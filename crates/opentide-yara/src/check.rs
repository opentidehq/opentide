//! The semantic pass over yara-x-parser's AST: the symbol table (imports,
//! rules, strings, loop variables), types, and every yara-1.0 code that is
//! not a syntax error. The language is YARA-X 1.x (#1225): each check
//! refuses what YARA-X's compiler refuses (`docs/engine/YARA.md`); the
//! warnings follow libyara's and YARA-X's.

use crate::atoms::{self, MaskedByte};
use crate::catalog::{self, Catalog, Kind, ProfileData};
use crate::{Context, Dialect, Finding, regexp};
use opentide_core::{Severity, codes};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use vstd::prelude::*;
use yara_x_parser::Span;
use yara_x_parser::ast::{
    AST, BinaryExpr, Expr, ForIn, ForOf, HexSubPattern, HexToken, Ident, IdentWithIndex, Iterable,
    MatchAnchor, MetaValue, NAryExpr, Of, OfItems, Pattern, PatternModifier, PatternSet,
    Quantifier, Rule, RuleFlags, UnaryExpr, With, WithSpan,
};

/// The integer readers libyara and YARA-X build in (`u?int(8|16|32)(be)?`).
const INTEGER_FUNCTIONS: &[&str] = &[
    "int8", "int16", "int32", "uint8", "uint16", "uint32", "int8be", "int16be", "int32be",
    "uint8be", "uint16be", "uint32be",
];

/// The readers only YARA-X builds in: 64-bit integers and floats.
const YARA_X_READERS: &[(&str, Ty)] = &[
    ("int64", Ty::Int),
    ("uint64", Ty::Int),
    ("int64be", Ty::Int),
    ("uint64be", Ty::Int),
    ("float32", Ty::Float),
    ("float64", Ty::Float),
    ("float32be", Ty::Float),
    ("float64be", Ty::Float),
];

/// libyara's `YR_STRING_CHAINING_THRESHOLD`: a string is split at a jump whose
/// upper bound is above it.
const CHAINING_THRESHOLD: u32 = 200;

#[derive(Debug, Clone, PartialEq)]
enum Ty {
    Bool,
    Int,
    Float,
    Str,
    Regexp,
    /// A module, or a structure in one: `path` is `""` for the module.
    Object {
        module: String,
        path: String,
    },
    Array {
        module: String,
        path: String,
        element: Kind,
    },
    Dict {
        module: String,
        path: String,
        element: Kind,
    },
    Func {
        module: String,
        path: String,
    },
    /// Not known; checks on it are skipped rather than guessed.
    Unknown,
}

impl Ty {
    fn letter(&self) -> char {
        match self {
            Ty::Int => 'i',
            Ty::Float => 'f',
            Ty::Str => 's',
            Ty::Regexp => 'r',
            Ty::Bool => 'b',
            _ => '?',
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Ty::Bool => "a boolean",
            Ty::Int => "an integer",
            Ty::Float => "a float",
            Ty::Str => "a string",
            Ty::Regexp => "a regular expression",
            Ty::Object { .. } => "a structure",
            Ty::Array { .. } => "an array",
            Ty::Dict { .. } => "a dictionary",
            Ty::Func { .. } => "a function",
            Ty::Unknown => "a value",
        }
    }

    fn is_numeric(&self) -> bool {
        matches!(self, Ty::Int | Ty::Float | Ty::Unknown)
    }

    fn is_int(&self) -> bool {
        matches!(self, Ty::Int | Ty::Unknown)
    }

    fn is_str(&self) -> bool {
        matches!(self, Ty::Str | Ty::Unknown)
    }
}

fn scalar(kind: Kind) -> Ty {
    match kind {
        Kind::Integer => Ty::Int,
        Kind::Float => Ty::Float,
        Kind::String => Ty::Str,
        Kind::Boolean => Ty::Bool,
        Kind::Regexp => Ty::Regexp,
        _ => Ty::Unknown,
    }
}

fn ret_ty(ret: &str) -> Ty {
    match ret {
        "integer" | "i" => Ty::Int,
        "float" | "f" => Ty::Float,
        "string" | "s" => Ty::Str,
        "boolean" | "b" => Ty::Bool,
        _ => Ty::Unknown,
    }
}

struct PatternInfo {
    name: String,
    span: (usize, usize),
    referenced: bool,
}

struct RuleState {
    patterns: Vec<PatternInfo>,
    /// Where each named string is in `patterns`, once the rule has more
    /// than a few: a scan of the strings per definition and per use made a
    /// rule of n strings O(n²) (16,000 took seconds). Anonymous `$` strings
    /// are not in it.
    named: foldhash::HashMap<String, usize>,
    /// `named` is in use: the rule has more than a few strings. Not
    /// `named.is_empty()`, which stays true for anonymous strings only.
    indexed: bool,
    uses_them: bool,
}

impl RuleState {
    /// Rules of at most this many strings scan them, as hashing costs more.
    const SCANNED: usize = 8;

    /// The named string `name` (sigil included).
    fn position(&self, name: &str) -> Option<usize> {
        if !self.indexed {
            return self.patterns.iter().position(|p| {
                visited();
                p.name == name
            });
        }
        visited();
        self.named.get(name).copied()
    }

    /// Index the string just pushed, building the index once the rule has
    /// more than [`Self::SCANNED`] strings.
    fn index_last(&mut self) {
        let len = self.patterns.len();
        if len <= Self::SCANNED {
            return;
        }
        let from = if self.indexed { len - 1 } else { 0 };
        self.indexed = true;
        for (i, p) in self.patterns.iter().enumerate().skip(from) {
            visited();
            if p.name != "$" {
                self.named.entry(p.name.clone()).or_insert(i);
            }
        }
    }
}

pub struct Checker<'a> {
    source: &'a str,
    ctx: &'a Context,
    catalog: &'static Catalog,
    /// Modules imported before the current rule: libyara reads a signature
    /// top to bottom, so a module used above its `import` is undefined.
    imports: BTreeSet<String>,
    /// Every import and where it is.
    import_at: Vec<(String, usize)>,
    /// Module calls and fields YARA-X types as boolean though libyara
    /// declares an integer (`pe.is_dll()`): not a non-boolean condition.
    yara_x_bool: BTreeSet<(usize, usize)>,
    /// Whether the last field `member` resolved is such a boolean.
    last_member_yara_x_bool: bool,
    /// Loop variables bound to what YARA-X types as boolean.
    yara_x_bool_vars: BTreeSet<String>,
    /// The parser's parenthesis pairs: `(` to its `)`, and back.
    paren_open: BTreeMap<usize, usize>,
    paren_close: BTreeMap<usize, usize>,
    /// Rules defined before the current one.
    earlier_rules: BTreeSet<String>,
    scopes: Vec<BTreeMap<String, Ty>>,
    /// Depth of `for … of` bodies, where the anonymous `$` is the current string.
    in_for_of: usize,
    rule: RuleState,
    pub findings: Vec<Finding>,
    /// Constant folds, one per node.
    folds: Folds,
}

fn span(s: &Span) -> (usize, usize) {
    (s.start(), s.end())
}

impl<'a> Checker<'a> {
    pub fn new(source: &'a str, ctx: &'a Context) -> Self {
        let pairs = crate::cst::paren_pairs(source);
        Self {
            paren_open: pairs.iter().copied().collect(),
            paren_close: pairs.iter().map(|&(o, c)| (c, o)).collect(),
            source,
            ctx,
            catalog: Catalog::cached(),
            imports: BTreeSet::new(),
            import_at: Vec::new(),
            yara_x_bool: BTreeSet::new(),
            last_member_yara_x_bool: false,
            yara_x_bool_vars: BTreeSet::new(),
            earlier_rules: BTreeSet::new(),
            scopes: Vec::new(),
            in_for_of: 0,
            rule: RuleState {
                patterns: Vec::new(),
                named: foldhash::HashMap::default(),
                indexed: false,
                uses_them: false,
            },
            findings: Vec::new(),
            folds: Folds::default(),
        }
    }

    /// `e`'s range as written: from its leftmost operand to its rightmost
    /// ([`start_of`]; the parser's span ends where the rightmost one does),
    /// widened to the enclosing parentheses it cuts through. The pairs are the
    /// parser's own `(` and `)` tokens, so a parenthesis in a string, a regexp
    /// or a comment is none, and a range only ever widens to a pair that
    /// matches.
    fn written(&self, e: &Expr) -> (usize, usize) {
        self.widened(start_of(e), e.span().end())
    }

    /// The range from where `first` starts to where `last` ends as written,
    /// widened as [`Checker::written`] does: `((1) - 5) .. ((1) - 7)` holds
    /// both bounds' own parentheses, not half of them.
    fn written_between(&self, first: &Expr, last: &Expr) -> (usize, usize) {
        self.widened(start_of(first), last.span().end())
    }

    fn widened(&self, mut start: usize, mut end: usize) -> (usize, usize) {
        loop {
            let open = self
                .paren_open
                .range(start..end)
                .filter_map(|(_, &c)| (c >= end).then_some(c + 1))
                .max();
            let close = self
                .paren_close
                .range(start..end)
                .filter_map(|(_, &o)| (o < start).then_some(o))
                .min();
            if open.is_none() && close.is_none() {
                return (start, end);
            }
            end = open.unwrap_or(end).max(end);
            start = close.unwrap_or(start).min(start);
        }
    }

    fn push(
        &mut self,
        code: &'static str,
        severity: Severity,
        message: String,
        at: (usize, usize),
    ) {
        self.findings
            .push(Finding::new(code, severity, message, at.0, at.1));
    }

    fn error(&mut self, code: &'static str, message: String, at: (usize, usize)) {
        self.push(code, Severity::Error, message, at);
    }

    /// A code the engine only ever warns about (`crate::WARNING_CODES`).
    fn warn(&mut self, code: &'static str, message: String, at: (usize, usize)) {
        debug_assert!(
            crate::always_warning(code),
            "{code} is not in WARNING_CODES"
        );
        self.push(code, Severity::Warning, message, at);
    }

    /// Syntax only YARA-X accepts: an error while the context refuses it
    /// (`yara_x_syntax`), naming the construct and the profile.
    fn yara_x_only(&mut self, feature: &str, at: (usize, usize)) {
        if self.ctx.yara_x_syntax == crate::YaraXSyntax::Refused {
            let refused = match self.ctx.profile {
                Some(profile) => {
                    let who = profile.display();
                    let engines = &Catalog::cached().profiles[profile.key()].engines;
                    match engines.split_last() {
                        Some((last, rest)) if !rest.is_empty() => format!(
                            "{who}'s agents refuse: they run YARA {} or {last}",
                            rest.join(", ")
                        ),
                        Some((only, _)) => {
                            format!("{who}'s agents refuse: they run YARA {only}")
                        }
                        None => format!("{who} refuses: its engine is libyara"),
                    }
                }
                None => "this context refuses".to_owned(),
            };
            self.error(
                codes::YARA_X_ONLY_SYNTAX,
                format!("{feature} is YARA-X syntax, which {refused}"),
                at,
            );
        }
    }

    /// What YARA added in `since` (`(4, 3)`): the warning
    /// `yara_engine_version` when the profile's oldest engine predates it.
    fn engine_feature(&mut self, feature: &str, since: (u32, u32), at: (usize, usize)) {
        let Some(profile) = self.ctx.profile else {
            return;
        };
        let data = &self.catalog.profiles[profile.key()];
        let Some(oldest) = data.oldest_engine() else {
            return;
        };
        if predates(oldest, since) {
            let message = format!(
                "{feature} needs YARA {}.{}: {}",
                since.0,
                since.1,
                lacking_agents(profile.display(), data, since)
            );
            self.warn(codes::YARA_ENGINE_VERSION, message, at);
        }
    }

    fn text(&self, at: (usize, usize)) -> &'a str {
        self.source.get(at.0..at.1).unwrap_or("")
    }

    // --- Signature level ---

    /// `parsed`: the text has no syntax error. A rule that does not parse is
    /// missing from the AST, so signature-wide counts are skipped then.
    pub fn signature(&mut self, ast: &AST, parsed: bool, broken: &dyn Fn((usize, usize)) -> bool) {
        for include in ast.items().filter_map(|i| match i {
            yara_x_parser::ast::Item::Include(include) => Some(include),
            _ => None,
        }) {
            let at = span(&include.span());
            self.error(
                codes::YARA_INCLUDE,
                format!(
                    "`include \"{}\"`: no platform resolves includes; write the included rules in the signature",
                    include.file_name
                ),
                at,
            );
        }
        let profile = self.ctx.profile.map(|p| &self.catalog.profiles[p.key()]);
        for import in ast.imports() {
            let at = span(&import.span());
            let name = import.module_name;
            if !self.catalog.known_modules.contains(name) {
                let known = self
                    .catalog
                    .known_modules
                    .iter()
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ");
                let message = match self.catalog.unsupported.get(name) {
                    Some(why) => format!(
                        "opentide does not support the YARA module `{name}`: {why}. The modules it knows are YARA-X's defaults, less `vt`: {known}"
                    ),
                    None => format!(
                        "YARA has no module `{name}`: the modules opentide knows are YARA-X's defaults, less `vt`: {known}"
                    ),
                };
                self.error(codes::YARA_UNKNOWN_MODULE, message, at);
                continue;
            }
            self.import_at.push((name.to_string(), at.0));
            if let Some(since) = module_since(name) {
                self.engine_feature(&format!("The `{name}` module"), since, at);
            }
            if let Some(p) = profile
                && !p.confirmed_modules.iter().any(|m| m == name)
            {
                self.warn(
                    codes::YARA_MODULE_UNCONFIRMED,
                    format!(
                        "`{name}` is not confirmed on {} agents, which load {}",
                        self.ctx.profile.map_or("", |p| p.display()),
                        p.confirmed_modules.join(", ")
                    ),
                    at,
                );
            }
        }
        let rules: Vec<&Rule> = ast.rules().collect();
        let mut seen_rules: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        let mut public = 0;
        for rule in &rules {
            let name = rule.identifier.name;
            let at = span(&rule.identifier.span());
            if seen_rules.contains_key(name) {
                self.error(
                    codes::YARA_DUPLICATE_RULE,
                    format!("a rule named `{name}` is already defined in this signature"),
                    at,
                );
            } else {
                seen_rules.insert(name, at);
            }
            if !rule.flags.contains(RuleFlags::Private) && !rule.flags.contains(RuleFlags::Global) {
                public += 1;
            }
            self.imports = self
                .import_at
                .iter()
                .filter(|(_, offset)| *offset < at.0)
                .map(|(m, _)| m.clone())
                .collect();
            if broken(at) {
                // A rule with a syntax error: the compiler stops there.
                self.earlier_rules.insert(name.to_string());
                continue;
            }
            self.rule(rule);
            self.earlier_rules.insert(name.to_string());
        }
        if public == 0 && parsed {
            let at = rules.first().map_or((0, 0), |r| span(&r.identifier.span()));
            self.error(
                codes::YARA_EMPTY_SIGNATURE,
                if rules.is_empty() {
                    "the signature has no YARA rule".to_string()
                } else {
                    "every rule is private or global, so the signature can never match".to_string()
                },
                at,
            );
        }
    }

    // --- Rule level ---

    /// A rule's name: not an imported module's, a keyword or an external
    /// variable's.
    fn rule_name(&mut self, name: &str, name_at: (usize, usize)) {
        if self.imports.contains(name) {
            self.error(
                codes::YARA_RULE_IDENTIFIER_CONFLICT,
                format!("a rule cannot be named like the imported module `{name}`"),
                name_at,
            );
        } else if self.catalog.keywords.contains(name) {
            self.error(
                codes::YARA_RULE_IDENTIFIER_CONFLICT,
                format!("`{name}` is a YARA keyword and cannot name a rule"),
                name_at,
            );
        } else if self.external(name).is_some() {
            self.error(
                codes::YARA_RULE_IDENTIFIER_CONFLICT,
                format!(
                    "a rule cannot be named like `{name}`, an external variable {} agents define",
                    self.ctx.profile.map_or("", |p| p.display())
                ),
                name_at,
            );
        }
    }

    fn rule(&mut self, rule: &Rule) {
        let name_at = span(&rule.identifier.span());
        self.rule_name(rule.identifier.name, name_at);
        if let Some(tags) = &rule.tags {
            let mut seen = BTreeSet::new();
            for tag in tags {
                if !seen.insert(tag.name) {
                    self.error(
                        codes::YARA_DUPLICATE_TAG,
                        format!("the tag `{}` is repeated", tag.name),
                        span(&tag.span()),
                    );
                }
            }
        }
        self.meta(rule, name_at);
        let findings_before = self.findings.len();
        self.rule = RuleState {
            patterns: Vec::new(),
            named: foldhash::HashMap::default(),
            indexed: false,
            uses_them: false,
        };
        if let Some(patterns) = &rule.patterns {
            for pattern in patterns {
                self.pattern(pattern);
            }
        }
        let ty = self.expr(&rule.condition);
        let cond_key = span(&rule.condition.span());
        let cond_at = self.written(&rule.condition);
        match ty {
            Ty::Regexp => self.error(
                codes::YARA_TYPE,
                "a regular expression is not a condition: match it against a string with `matches`"
                    .to_string(),
                cond_at,
            ),
            // YARA-X's non_bool_expr: a predicate it types as boolean is not one.
            Ty::Int | Ty::Float if self.yara_x_bool.contains(&cond_key) => {}
            Ty::Int | Ty::Float => self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                format!(
                    "the condition is {}, not a boolean: any non-zero value reads as true",
                    ty.name()
                ),
                cond_at,
            ),
            Ty::Str => self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                "the condition is a string, not a boolean: any non-empty string reads as true"
                    .to_string(),
                cond_at,
            ),
            _ => {}
        }
        // A condition naming a string the rule lacks is already an error;
        // the compiler stops there, so the strings it then leaves unused are not.
        let undefined = self.findings[findings_before..]
            .iter()
            .any(|f| f.code == codes::YARA_UNDEFINED_STRING);
        if !self.rule.uses_them && !undefined {
            let underscored: Vec<(usize, usize)> = self
                .rule
                .patterns
                .iter()
                .filter(|p| !p.referenced && p.name.starts_with("$_"))
                .map(|p| p.span)
                .collect();
            for at in underscored {
                self.engine_feature("A `$_` string the condition does not use", (4, 5), at);
            }
            let unreferenced: Vec<(String, (usize, usize))> = self
                .rule
                .patterns
                .iter()
                .filter(|p| !p.referenced && !p.name.starts_with("$_"))
                .map(|p| (p.name.clone(), p.span))
                .collect();
            for (name, at) in unreferenced {
                self.error(
                    codes::YARA_UNREFERENCED_STRING,
                    format!(
                        "the string `{name}` is never used in the condition; use it, use `them`, or start its name with `$_`"
                    ),
                    at,
                );
            }
        }
    }

    fn meta(&mut self, rule: &Rule, name_at: (usize, usize)) {
        let metas = rule.meta.as_deref().unwrap_or(&[]);
        for meta in metas {
            match &meta.value {
                MetaValue::Float((_, s)) => self.yara_x_only("A float meta value", span(s)),
                // The value is unescaped: the quotes are in the source text.
                MetaValue::String((_, s)) | MetaValue::Bytes((_, s))
                    if self.text(span(s)).starts_with("\"\"\"") =>
                {
                    self.yara_x_only("A `\"\"\"` string", span(s));
                }
                _ => {}
            }
        }
        let Some(profile) = self.ctx.profile else {
            return;
        };
        let data = &self.catalog.profiles[profile.key()];
        if rule.flags.contains(RuleFlags::Private) {
            return;
        }
        for key in &data.recommended_meta {
            if !metas.iter().any(|m| m.identifier.name == key) {
                self.warn(
                    codes::YARA_META_MISSING,
                    format!(
                        "{} recommends meta `{key}` on every non-private rule",
                        profile.display()
                    ),
                    name_at,
                );
            }
        }
        if profile == Dialect::Harfanglab {
            for meta in metas.iter().filter(|m| m.identifier.name == "context") {
                let (value, at) = match &meta.value {
                    MetaValue::String((raw, s)) => (raw.trim_matches('"').to_string(), span(s)),
                    MetaValue::Bytes((b, s)) => (b.to_string(), span(s)),
                    other => (other.to_string(), span(&meta.identifier.span())),
                };
                // A comma-joined list of known contexts (`file.pe,memory`).
                // A comma-joined list without blanks (harfanglab-1.0 1.3).
                if let Some(bad) = value
                    .split(',')
                    .find(|part| !data.context_values.iter().any(|v| v == part))
                {
                    // On the unknown part of the list, when it is there as written.
                    let written = self.text(at);
                    let part = bad.trim();
                    let at = match written.find(part).filter(|_| !part.is_empty()) {
                        Some(i) => (at.0 + i, at.0 + i + part.len()),
                        None => at,
                    };
                    self.warn(
                        codes::HARFANGLAB_YARA_CONTEXT,
                        format!(
                            "HarfangLab's YARA rules use contexts from {}, joined with commas and no blanks; `{bad}` is none of them",
                            data.context_values.join(", "),
                        ),
                        at,
                    );
                }
            }
        }
    }

    // --- Strings ---

    fn pattern(&mut self, pattern: &Pattern) {
        let ident = pattern.identifier();
        let at = span(&ident.span());
        let name = ident.name;
        if name != "$" && self.rule.position(name).is_some() {
            self.error(
                codes::YARA_DUPLICATE_STRING,
                format!("the string `{name}` is already defined in this rule"),
                at,
            );
        } else {
            self.rule.patterns.push(PatternInfo {
                name: name.to_string(),
                span: at,
                referenced: false,
            });
            self.rule.index_last();
        }
        self.modifiers(pattern, at);
        match pattern {
            Pattern::Text(text) => {
                let value: &[u8] = text.text.value.as_ref();
                let text_at = span(&text.text.span());
                if text.text.literal.starts_with("\"\"\"") {
                    self.yara_x_only("A `\"\"\"` string", text_at);
                }
                if crate::errors::is_empty_text(text) {
                    self.error(
                        codes::YARA_PARSE_ERROR,
                        crate::errors::EMPTY_TEXT_STRING.to_string(),
                        text_at,
                    );
                    return;
                }
                let base64 = pattern.modifiers().base64().is_some()
                    || pattern.modifiers().base64wide().is_some();
                if base64 && value.len() < 3 {
                    self.error(
                        codes::YARA_STRING_MODIFIER,
                        "`base64` and `base64wide` take a string of at least 3 bytes".to_string(),
                        text_at,
                    );
                }
                // libyara scores the atom before `wide` interleaves it.
                if !base64 && atoms::is_slow(&[atoms::text_run(value, false)]) {
                    self.slow(name, at);
                }
            }
            Pattern::Regexp(re) => {
                let re_at = span(&re.regexp.span());
                self.regexp_flags(re.regexp.literal, re_at);
                let check = regexp::check(re.regexp.src);
                if check.greedy && check.lazy {
                    self.error(
                        codes::YARA_REGEXP,
                        "greedy and ungreedy quantifiers can't be mixed in a regular expression"
                            .to_string(),
                        re_at,
                    );
                }
                if check.can_match_empty {
                    self.error(
                        codes::YARA_REGEXP,
                        "a string's regular expression cannot match the empty string".to_string(),
                        re_at,
                    );
                }
                if check.leading_unbounded_dot && re.regexp.dot_matches_new_line {
                    self.error(
                        codes::YARA_REGEXP,
                        "a string's regular expression cannot start with an arbitrary prefix (`.*`, `.+`, `.{n,}` under `/s`)".to_string(),
                        re_at,
                    );
                }
                if check.unbounded_dot {
                    self.warn(
                        codes::YARA_SLOW_PATTERN,
                        format!("libyara: {name} contains .*, .+ or .{{x,}}: consider .{{,N}}, .{{1,N}} or .{{x,N}} with a reasonable N"),
                        re_at,
                    );
                }
                self.regexp_findings(&check, re_at.0 + 1);
                if check.errors.is_empty() {
                    let q = check
                        .atoms
                        .best(&|r| atoms::best_quality(&[atoms::text_run(r, false)]));
                    if q.is_none_or(|q| q < atoms::WARNING_THRESHOLD) {
                        self.slow(name, at);
                    }
                }
            }
            Pattern::Hex(hex) => {
                self.hex(&hex.sub_patterns);
                // libyara splits a string at a long or unbounded jump and
                // needs an atom in every fragment.
                if hex_fragments(&hex.sub_patterns)
                    .iter()
                    .any(|runs| atoms::is_slow(runs))
                {
                    self.slow(name, at);
                }
            }
        }
    }

    fn slow(&mut self, name: &str, at: (usize, usize)) {
        self.warn(
            codes::YARA_SLOW_PATTERN,
            format!("libyara: string `{name}` may slow down scanning (it has no distinctive 2- to 4-byte atom)"),
            at,
        );
    }

    fn modifiers(&mut self, pattern: &Pattern, at: (usize, usize)) {
        let mods: Vec<&PatternModifier> = pattern.modifiers().iter().collect();
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for m in &mods {
            let name = m.as_text();
            let m_at = modifier_span(m);
            if !seen.insert(name) {
                self.error(
                    codes::YARA_STRING_MODIFIER,
                    format!("duplicated modifier `{name}`"),
                    m_at,
                );
            }
            let allowed = match pattern {
                Pattern::Text(_) => true,
                Pattern::Regexp(_) => matches!(
                    m,
                    PatternModifier::Ascii { .. }
                        | PatternModifier::Wide { .. }
                        | PatternModifier::Nocase { .. }
                        | PatternModifier::Fullword { .. }
                        | PatternModifier::Private { .. }
                ),
                Pattern::Hex(_) => matches!(m, PatternModifier::Private { .. }),
            };
            if !allowed {
                let kind = match pattern {
                    Pattern::Regexp(_) => "a regular expression",
                    _ => "a hex string",
                };
                self.error(
                    codes::YARA_STRING_MODIFIER,
                    format!("`{name}` does not apply to {kind}"),
                    m_at,
                );
            }
            if let PatternModifier::Xor { start, end, .. } = m
                && start > end
            {
                self.error(
                    codes::YARA_STRING_MODIFIER,
                    format!("invalid xor range: {start} is greater than {end}"),
                    m_at,
                );
            }
            if let PatternModifier::Base64 {
                alphabet: Some(a), ..
            }
            | PatternModifier::Base64Wide {
                alphabet: Some(a), ..
            } = m
            {
                let a_at = span(&a.span());
                let len = unescaped_len(self.text(a_at));
                if len != 64 {
                    self.error(
                        codes::YARA_STRING_MODIFIER,
                        format!("a base64 alphabet has 64 characters; this one has {len}"),
                        a_at,
                    );
                }
            }
        }
        let has = |n: &str| mods.iter().any(|m| m.as_text() == n);
        let base64 = has("base64") || has("base64wide");
        for (a, b) in [
            ("xor", "nocase"),
            ("base64", "nocase"),
            ("base64wide", "nocase"),
            ("base64", "fullword"),
            ("base64wide", "fullword"),
            ("base64", "xor"),
            ("base64wide", "xor"),
        ] {
            if has(a) && has(b) && matches!(pattern, Pattern::Text(_)) {
                self.error(
                    codes::YARA_STRING_MODIFIER,
                    format!("invalid modifier combination: {a} {b}"),
                    at,
                );
            }
        }
        if base64 {
            let alphabets: Vec<&str> = mods
                .iter()
                .filter_map(|m| match m {
                    PatternModifier::Base64 {
                        alphabet: Some(a), ..
                    }
                    | PatternModifier::Base64Wide {
                        alphabet: Some(a), ..
                    } => Some(self.text(span(&a.span()))),
                    _ => None,
                })
                .collect();
            if alphabets.len() == 2 && alphabets[0] != alphabets[1] {
                self.yara_x_only("Different alphabets for `base64` and `base64wide`", at);
            }
        }
    }

    /// A hex string's jump checks, and the YARA-X-only jump bounds.
    fn hex(&mut self, sub: &HexSubPattern) {
        for token in sub.iter() {
            match token {
                HexToken::Jump(jump) => {
                    let at = span(&jump.span());
                    let text = self.text(at);
                    if text.contains("0x") || text.contains("0o") {
                        self.yara_x_only("A hex or octal jump bound", at);
                    }
                    // A bound past `u32` is the parser's error. YARA-X takes
                    // any jump inside an alternative, unbounded or long.
                    match (jump.start, jump.end) {
                        (Some(0), Some(0)) => {
                            self.error(
                                codes::YARA_HEX_STRING,
                                format!("invalid jump length: `{text}` skips no byte"),
                                at,
                            );
                        }
                        (Some(a), Some(b)) if a > b => {
                            self.error(
                                codes::YARA_HEX_STRING,
                                format!("invalid jump range: {a} is greater than {b}"),
                                at,
                            );
                        }
                        _ => {}
                    }
                }
                HexToken::Alternative(alt) => {
                    for branch in &alt.alternatives {
                        self.hex(branch);
                    }
                }
                HexToken::NotByte(b) if b.mask == 0 => self.error(
                    codes::YARA_HEX_STRING,
                    "invalid not operator (~) in hex string: `~??` matches nothing".to_string(),
                    span(&b.span()),
                ),
                HexToken::NotByte(b) => {
                    self.engine_feature(
                        "The not operator `~` in a hex string",
                        (4, 3),
                        span(&b.span()),
                    );
                }
                HexToken::Byte(_) => {}
            }
        }
    }

    // --- Condition ---

    fn lookup_var(&self, name: &str) -> Option<Ty> {
        self.scopes.iter().rev().find_map(|s| s.get(name).cloned())
    }

    /// `$a`, `#a`, `@a`, `!a`: the string they name.
    fn use_pattern(&mut self, ident: &Ident) {
        let at = span(&ident.span());
        let name = format!("${}", crate::assist::unsigiled(ident.name));
        if name == "$" {
            if self.in_for_of == 0 {
                self.error(
                    codes::YARA_UNDEFINED_STRING,
                    format!(
                        "the anonymous `{}` names a string only inside `for … of`",
                        ident.name
                    ),
                    at,
                );
            }
            return;
        }
        match self.rule.position(&name) {
            Some(i) => self.rule.patterns[i].referenced = true,
            None => self.error(
                codes::YARA_UNDEFINED_STRING,
                format!("the rule defines no string `{name}`"),
                at,
            ),
        }
    }

    fn pattern_set(&mut self, set: &PatternSet) -> usize {
        match set {
            PatternSet::Them { span: s } => {
                self.rule.uses_them = true;
                if self.rule.patterns.is_empty() {
                    self.error(
                        codes::YARA_UNDEFINED_STRING,
                        "`them` names no string: the rule has none".to_string(),
                        span(s),
                    );
                }
                self.rule.patterns.len()
            }
            PatternSet::Set(items) => {
                let mut count = 0;
                for item in items {
                    let at = span(&item.span());
                    let id = item.identifier.trim_start_matches('$');
                    let mut matched = 0;
                    if item.wildcard || id.is_empty() || !self.rule.indexed {
                        for p in &mut self.rule.patterns {
                            visited();
                            let pid = p.name.trim_start_matches('$');
                            if (item.wildcard && pid.starts_with(id))
                                || (!item.wildcard && pid == id)
                            {
                                p.referenced = true;
                                matched += 1;
                            }
                        }
                    } else if let Some(&i) = {
                        visited();
                        self.rule.named.get(&format!("${id}"))
                    } {
                        // A named string is defined once (a second is an error
                        // and not kept), so the name matches one at most.
                        self.rule.patterns[i].referenced = true;
                        matched = 1;
                    }
                    if matched == 0 {
                        let shown = format!("${id}{}", if item.wildcard { "*" } else { "" });
                        self.error(
                            codes::YARA_UNDEFINED_STRING,
                            format!("no string of the rule matches `{shown}`"),
                            at,
                        );
                    }
                    count += matched;
                }
                count
            }
        }
    }

    fn expect(&mut self, ty: &Ty, ok: bool, what: &str, at: (usize, usize)) {
        if !ok {
            self.error(codes::YARA_TYPE, format!("{what}, not {}", ty.name()), at);
        }
    }

    /// An operand of `and`, `or`, `not`, or a loop's body.
    fn boolean_operand(&mut self, e: &Expr) {
        self.operand(e, true);
    }

    /// `e` where YARA takes any value as a truth value: a boolean
    /// operand, or (`non_bool` false) the operand of `defined`, which YARA-X
    /// does not call a non-boolean.
    fn operand(&mut self, e: &Expr, non_bool: bool) {
        let ty = self.expr(e);
        let at = self.written(e);
        if non_bool
            && matches!(ty, Ty::Int | Ty::Float | Ty::Str)
            && !matches!(e, Expr::LiteralString(_))
            && !self.yara_x_bool.contains(&span(&e.span()))
        {
            // YARA-X's non_bool_expr (any non-zero number, any non-empty
            // string, reads as true).
            self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                match &ty {
                    Ty::Str => {
                        "a string used as a boolean: any non-empty string reads as true".to_string()
                    }
                    other => format!(
                        "{} used as a boolean: any non-zero value reads as true",
                        other.name()
                    ),
                },
                at,
            );
        }
        if let Expr::LiteralString(s) = e {
            self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                format!(
                    "using the literal string {} in a boolean operation",
                    s.literal
                ),
                span(&s.span()),
            );
        } else if matches!(
            ty,
            Ty::Object { .. } | Ty::Array { .. } | Ty::Dict { .. } | Ty::Func { .. } | Ty::Regexp
        ) {
            self.error(
                codes::YARA_TYPE,
                format!("a boolean operand must be a value, not {}", ty.name()),
                span(&e.span()),
            );
        }
    }

    /// A member YARA-X types as boolean (`pe.is_dll()`) in arithmetic or an
    /// ordering.
    fn yara_x_bool_arithmetic(&mut self, e: &Expr) {
        self.yara_x_number(e, "in arithmetic or an ordering");
    }

    /// `e` where YARA-X needs an integer or a float (an operand of
    /// arithmetic, an ordering or `!=`, an offset, a range bound, an index,
    /// a quantifier, a function argument): a member YARA-X types as boolean
    /// is refused there.
    fn yara_x_number(&mut self, e: &Expr, place: &str) -> bool {
        let refused = self.yara_x_bool.contains(&span(&e.span()));
        if refused {
            let at = self.written(e);
            self.error(
                codes::YARA_TYPE,
                format!("`{}` is a boolean, not a number {place}", self.text(at)),
                at,
            );
        }
        refused
    }

    /// A comparison or arithmetic operand: YARA's `primary_expression`,
    /// which is never a syntactic boolean.
    fn primary(&mut self, e: &Expr) -> Ty {
        let ty = self.expr(e);
        if ty == Ty::Bool && is_syntactic_boolean(e) {
            self.error(
                codes::YARA_TYPE,
                "YARA compares and computes with integers, floats and strings; this operand is a boolean".to_string(),
                self.written(e),
            );
            return Ty::Unknown;
        }
        ty
    }

    /// An operand of `==`: [`Self::primary`], but the unparenthesised result
    /// of a comparison or a string operator is one YARA-X takes (a profile
    /// whose engine is libyara refuses it as YARA-X syntax).
    fn eq_operand(&mut self, e: &Expr) -> Ty {
        if is_comparison_result(e) {
            let ty = self.expr(e);
            self.yara_x_only("A comparison as an operand of `==`", self.written(e));
            return ty;
        }
        self.primary(e)
    }

    fn expr(&mut self, e: &Expr) -> Ty {
        // `key` is the parser's span, which `yara_x_bool` is keyed by; `at`
        // the range as written, which findings use.
        let key = span(&e.span());
        let at = self.written(e);
        match e {
            Expr::True { .. } | Expr::False { .. } => Ty::Bool,
            Expr::Filesize { .. } => Ty::Int,
            Expr::Entrypoint { .. } => self.entrypoint(at),
            Expr::LiteralString(s) => {
                if s.literal.starts_with("\"\"\"") {
                    self.yara_x_only("A `\"\"\"` string", at);
                }
                Ty::Str
            }
            Expr::LiteralInteger(i) => {
                if i.literal.contains('_') {
                    self.yara_x_only("A digit separator (`_`)", at);
                }
                Ty::Int
            }
            Expr::LiteralFloat(f) => {
                if f.literal.contains('_') {
                    self.yara_x_only("A digit separator (`_`)", at);
                }
                Ty::Float
            }
            Expr::Regexp(re) => {
                self.regexp_flags(re.literal, at);
                self.regexp_findings(&regexp::check(re.src), at.0 + 1);
                Ty::Regexp
            }
            Expr::Ident(ident) => self.ident(ident),
            Expr::PatternMatch(m) => {
                self.use_pattern(&m.identifier);
                self.anchor(m.anchor.as_ref());
                Ty::Bool
            }
            Expr::PatternCount(c) => {
                self.use_pattern(&c.identifier);
                if let Some(range) = &c.range {
                    self.range(range);
                }
                Ty::Int
            }
            Expr::PatternOffset(p) | Expr::PatternLength(p) => self.pattern_offset(p),
            Expr::Lookup(lookup) => {
                let base = self.expr(&lookup.primary);
                self.index(base, &lookup.index, at)
            }
            Expr::FieldAccess(access) => self.field_access(access, key, at),
            Expr::FuncCall(call) => self.call(call, at),
            Expr::Defined(u) => {
                self.operand(&u.operand, false);
                Ty::Bool
            }
            Expr::Not(u) => {
                self.boolean_operand(&u.operand);
                Ty::Bool
            }
            Expr::And(n) | Expr::Or(n) => {
                for operand in n.operands() {
                    self.boolean_operand(operand);
                }
                Ty::Bool
            }
            Expr::Minus(u) => self.minus(e, u, at),
            Expr::BitwiseNot(u) => self.bitwise_not(u),
            Expr::Add(n) | Expr::Sub(n) | Expr::Mul(n) | Expr::Div(n) => self.arithmetic(e, n, at),
            Expr::Mod(n) => self.modulo(e, n, at),
            Expr::Shl(b)
            | Expr::Shr(b)
            | Expr::BitwiseAnd(b)
            | Expr::BitwiseOr(b)
            | Expr::BitwiseXor(b) => self.bitwise(e, b, at),
            Expr::Eq(b) | Expr::Ne(b) | Expr::Lt(b) | Expr::Gt(b) | Expr::Le(b) | Expr::Ge(b) => {
                self.comparison(e, b, at)
            }
            Expr::Contains(b)
            | Expr::IContains(b)
            | Expr::StartsWith(b)
            | Expr::IStartsWith(b)
            | Expr::EndsWith(b)
            | Expr::IEndsWith(b)
            | Expr::IEquals(b) => self.string_operator(b),
            Expr::Matches(b) => self.matches_expr(b),
            Expr::Of(of) => self.of_expr(of),
            Expr::ForOf(f) => self.for_of(f),
            Expr::ForIn(f) => self.for_in(f),
            Expr::With(w) => self.with_expr(w, key, at),
        }
    }

    /// Unary `~`.
    fn bitwise_not(&mut self, u: &UnaryExpr<'_>) -> Ty {
        let ty = self.primary(&u.operand);
        self.yara_x_bool_arithmetic(&u.operand);
        self.expect(
            &ty,
            ty.is_int(),
            "`~` takes an integer",
            self.written(&u.operand),
        );
        Ty::Int
    }

    /// `contains`, `startswith`, `endswith`, `iequals` and their case-insensitive forms.
    fn string_operator(&mut self, b: &BinaryExpr<'_>) -> Ty {
        for operand in [&b.lhs, &b.rhs] {
            let ty = self.primary(operand);
            self.expect(
                &ty,
                ty.is_str(),
                "string operators take strings",
                self.written(operand),
            );
        }
        Ty::Bool
    }

    /// `matches`.
    fn matches_expr(&mut self, b: &BinaryExpr<'_>) -> Ty {
        let l = self.primary(&b.lhs);
        self.expect(
            &l,
            l.is_str(),
            "`matches` takes a string on its left",
            self.written(&b.lhs),
        );
        let r = self.expr(&b.rhs);
        self.expect(
            &r,
            matches!(r, Ty::Regexp | Ty::Unknown),
            "`matches` takes a regular expression on its right",
            self.written(&b.rhs),
        );
        Ty::Bool
    }

    /// `for n of (...): (...)`.
    fn for_of(&mut self, f: &ForOf<'_>) -> Ty {
        if let Quantifier::Percentage(e) = &f.quantifier {
            self.yara_x_only("A percentage in `for … of`", self.written(e));
        }
        let size = self.pattern_set(&f.pattern_set);
        self.quantifier(&f.quantifier, Some(size));
        self.in_for_of += 1;
        self.boolean_operand(&f.body);
        self.in_for_of -= 1;
        Ty::Bool
    }

    /// `entrypoint`: deprecated in libyara, refused by YARA-X.
    fn entrypoint(&mut self, at: (usize, usize)) -> Ty {
        self.warn(
            codes::YARA_ENTRYPOINT_DEPRECATED,
            "`entrypoint` is deprecated in libyara and refused by YARA-X: use `pe.entry_point` or `elf.entry_point`".to_string(),
            at,
        );
        self.error(
            codes::YARA_UNDEFINED_IDENTIFIER,
            "`entrypoint` is unsupported: use `pe.entry_point` or `elf.entry_point`".to_string(),
            at,
        );
        Ty::Int
    }

    /// `!s[i]` and `@s[i]`: the offset or length of a string's match.
    fn pattern_offset(&mut self, p: &IdentWithIndex<'_>) -> Ty {
        self.use_pattern(&p.identifier);
        if let Some(index) = &p.index {
            let ty = self.primary(index);
            self.yara_x_number(index, "as a string index");
            self.expect(
                &ty,
                ty.is_int(),
                "a string index is an integer",
                self.written(index),
            );
            if let Some(v) = self.folds.bits(index).filter(|&v| v < 1) {
                self.error(
                    codes::YARA_NUMBER_OUT_OF_RANGE,
                    format!("a string's matches are numbered from 1; `{v}` is no index"),
                    self.written(index),
                );
            }
        }
        Ty::Int
    }

    /// One part of a field access, on the value `ty` the parts before it
    /// reached: a field, a call, an indexed field, or the access that follows
    /// an index, which yara-x-parser nests (`pe.s[0].a.b` is `pe`, `s[0]` and
    /// the access `a.b`, #4283).
    fn field_step(&mut self, ty: Ty, operand: &Expr<'_>) -> Ty {
        match operand {
            Expr::Ident(ident) => self.member(ty, ident.name, span(&ident.span())),
            // `pe.signatures[0].valid_on(0)`: the call is on the
            // value the access has reached. In the access nested after an
            // index, a call's object is a part of it too
            // (`signer_info.foo()` in `pe.signatures[0].signer_info.foo()`,
            // #4320), resolved on that value.
            Expr::FuncCall(call) => {
                let base = match &call.object {
                    Some(object) => self.field_step(ty, object),
                    None => ty,
                };
                self.call_on(Some(base), call, span(&call.span()))
            }
            // `chain[0]` after `signer_info.`: the indexed field may itself be
            // an access of the parts before it.
            Expr::Lookup(lookup) => match &lookup.primary {
                Expr::Ident(_) | Expr::FieldAccess(_) => {
                    let base = self.field_step(ty, &lookup.primary);
                    self.index(
                        base,
                        &lookup.index,
                        self.written_between(&lookup.primary, &lookup.index),
                    )
                }
                other => {
                    self.expr(other);
                    Ty::Unknown
                }
            },
            Expr::FieldAccess(inner) => inner
                .operands()
                .fold(ty, |reached, part| self.field_step(reached, part)),
            other => {
                self.expr(other);
                Ty::Unknown
            }
        }
    }

    /// A dotted access: a module's member, an index or a call on it.
    fn field_access(
        &mut self,
        access: &NAryExpr<'_>,
        key: (usize, usize),
        at: (usize, usize),
    ) -> Ty {
        let mut operands = access.operands();
        let mut ty = match operands.next() {
            Some(first) => self.expr(first),
            None => Ty::Unknown,
        };
        for operand in operands {
            ty = self.field_step(ty, operand);
        }
        // The access is what its last part is: a field or a call
        // YARA-X types as boolean.
        let last_call_bool = match access.operands().last() {
            Some(Expr::FuncCall(call)) => self.yara_x_bool.contains(&span(&call.span())),
            _ => false,
        };
        if self.last_member_yara_x_bool || last_call_bool {
            self.yara_x_bool.insert(key);
        }
        if let Ty::Func { path, .. } = &ty {
            // A function named, not called (`pe.imphash`): "wrong
            // usage of identifier".
            let name = path.rsplit('.').next().unwrap_or(path);
            self.error(
                codes::YARA_UNDEFINED_IDENTIFIER,
                format!("wrong usage of identifier `{name}`: it is a function, call it"),
                at,
            );
            return Ty::Unknown;
        }
        ty
    }

    /// Unary `-`.
    fn minus(&mut self, e: &Expr, u: &UnaryExpr<'_>, at: (usize, usize)) -> Ty {
        self.fold(e, at);
        let ty = self.primary(&u.operand);
        self.yara_x_bool_arithmetic(&u.operand);
        self.expect(
            &ty,
            ty.is_numeric(),
            "`-` takes a number",
            span(&u.operand.span()),
        );
        if ty == Ty::Float { Ty::Float } else { Ty::Int }
    }

    /// `+`, `-`, `*` and `/`.
    fn arithmetic(&mut self, e: &Expr, n: &NAryExpr<'_>, at: (usize, usize)) -> Ty {
        self.fold(e, at);
        let mut float = false;
        for operand in n.operands() {
            let ty = self.primary(operand);
            self.yara_x_bool_arithmetic(operand);
            float |= ty == Ty::Float;
            self.expect(
                &ty,
                ty.is_numeric(),
                "arithmetic takes numbers",
                span(&operand.span()),
            );
        }
        if float { Ty::Float } else { Ty::Int }
    }

    /// `%`.
    fn modulo(&mut self, e: &Expr, n: &NAryExpr<'_>, at: (usize, usize)) -> Ty {
        self.fold(e, at);
        for operand in n.operands() {
            let ty = self.primary(operand);
            self.yara_x_bool_arithmetic(operand);
            self.expect(
                &ty,
                ty.is_int(),
                "`%` takes integers",
                self.written(operand),
            );
        }
        Ty::Int
    }

    /// Shifts and the bitwise operators.
    fn bitwise(&mut self, e: &Expr, b: &BinaryExpr<'_>, at: (usize, usize)) -> Ty {
        self.fold(e, at);
        for operand in [&b.lhs, &b.rhs] {
            let ty = self.primary(operand);
            self.yara_x_bool_arithmetic(operand);
            self.expect(
                &ty,
                ty.is_int(),
                "bitwise operators take integers",
                self.written(operand),
            );
        }
        Ty::Int
    }

    /// `==`, `!=`, `<`, `>`, `<=` and `>=`.
    fn comparison(&mut self, e: &Expr, b: &BinaryExpr<'_>, at: (usize, usize)) -> Ty {
        // YARA-X reads `a < b == c` as `(a < b) == c` and takes it: `==`, and
        // no other comparison, compares the result of a comparison with an
        // integer or another result (its type check, not its grammar, where
        // libyara has a syntax error).
        let (l, r) = if matches!(e, Expr::Eq(_)) {
            (self.eq_operand(&b.lhs), self.eq_operand(&b.rhs))
        } else {
            (self.primary(&b.lhs), self.primary(&b.rhs))
        };
        let op = match e {
            Expr::Eq(_) => Cmp::Eq,
            Expr::Ne(_) => Cmp::Ne,
            Expr::Lt(_) => Cmp::Lt,
            Expr::Gt(_) => Cmp::Gt,
            Expr::Le(_) => Cmp::Le,
            _ => Cmp::Ge,
        };
        // A YARA-X literal (`1_000`) is reported on its own.
        let separators = [&b.lhs, &b.rhs]
            .iter()
            .any(|e| self.text(span(&e.span())).contains('_'));
        if let Some(always) = constant_comparison(&self.folds, op, &b.lhs, &b.rhs)
            && !separators
        {
            self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                if always {
                    "this comparison is always true: it does not depend on the scanned data"
                        .to_string()
                } else {
                    "this comparison is always false: the rule can never match through it"
                        .to_string()
                },
                at,
            );
        }
        let comparable = (l.is_numeric() && r.is_numeric())
            || (l.is_str() && r.is_str())
            || l == Ty::Unknown
            || r == Ty::Unknown
            || (l == Ty::Bool && r == Ty::Bool);
        // A member YARA-X types as boolean (`pe.is_dll()`) is one here.
        let (lx, rx) = (
            self.yara_x_bool.contains(&span(&b.lhs.span())),
            self.yara_x_bool.contains(&span(&b.rhs.span())),
        );
        let (lb, rb) = (l == Ty::Bool || lx, r == Ty::Bool || rx);
        // YARA-X types the member as boolean: it orders no boolean,
        // has no `!=` on one, and compares one with no float.
        let float = l == Ty::Float || r == Ty::Float;
        let place = match op {
            Cmp::Lt | Cmp::Gt | Cmp::Le | Cmp::Ge => Some("in an ordering"),
            Cmp::Ne => Some("in `!=`"),
            Cmp::Eq if float => Some("compared with a float"),
            Cmp::Eq => None,
        };
        // Once per comparison, as YARA-X reports it.
        if let Some(place) = place
            && !self.yara_x_number(&b.lhs, place)
        {
            self.yara_x_number(&b.rhs, place);
        }
        // An ordering on one is refused above, not also suspicious.
        let refused = (lx || rx) && matches!(op, Cmp::Lt | Cmp::Gt | Cmp::Le | Cmp::Ge);
        // YARA-X compares a comparison's result with an integer or a result,
        // never with a float.
        let result_float = (is_comparison_result(&b.lhs) && r == Ty::Float)
            || (is_comparison_result(&b.rhs) && l == Ty::Float);
        if result_float {
            self.error(
                codes::YARA_TYPE,
                format!("type mismatch: {} compared with {}", l.name(), r.name()),
                at,
            );
        } else if !refused
            && ((lb && !rb && r.is_numeric() && r != Ty::Unknown)
                || (rb && !lb && l.is_numeric() && l != Ty::Unknown))
        {
            // yara-1.0: an integer (or float) compared with a boolean.
            self.warn(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                format!(
                    "{} compared with a boolean",
                    if float { "a float" } else { "an integer" }
                ),
                at,
            );
        } else if !comparable {
            self.error(
                codes::YARA_TYPE,
                format!("type mismatch: {} compared with {}", l.name(), r.name()),
                at,
            );
        }
        Ty::Bool
    }

    /// `n of (...)`.
    fn of_expr(&mut self, of: &Of<'_>) -> Ty {
        let size = match &of.items {
            OfItems::PatternSet(set) => Some(self.pattern_set(set)),
            OfItems::BoolExprTuple(items) => {
                for item in items {
                    self.of_item(item);
                }
                Some(items.len())
            }
        };
        if let Quantifier::Percentage(e) = &of.quantifier {
            if of.anchor.is_some() {
                self.yara_x_only("A percentage with `at` or `in`", self.written(e));
            } else if self.folds.exact(e) == Some(0) {
                // YARA-X compiles `0%`; libyara reads 1 to 100.
                self.yara_x_only("A percentage of 0", self.written(e));
            }
        }
        self.quantifier(&of.quantifier, size);
        if let (OfItems::PatternSet(_), Some(MatchAnchor::At(_))) = (&of.items, &of.anchor) {
            self.engine_feature(
                "A set of strings at an offset (`… of (…) at …`)",
                (4, 3),
                span(&of.span()),
            );
        }
        if let Some(MatchAnchor::At(a)) = &of.anchor {
            let many = match &of.quantifier {
                Quantifier::All { .. } => size.is_some_and(|s| s > 1),
                Quantifier::Expr(Expr::LiteralInteger(i)) => i.value > 1,
                _ => false,
            };
            if many {
                self.warn(
                    codes::YARA_SUSPICIOUS_EXPRESSION,
                    "multiple strings at an offset is usually false".to_string(),
                    self.written(&a.expr),
                );
            }
        }
        self.anchor(of.anchor.as_ref());
        Ty::Bool
    }

    /// The types a `for … in` loop binds, and whether its variables are what
    /// YARA-X types as boolean.
    fn for_in_bound(&mut self, iterable: &Iterable<'_>, vars: usize) -> (Vec<Ty>, bool) {
        let mut bool_vars = false;
        let bound: Vec<Ty> = match iterable {
            Iterable::Range(range) => {
                self.range(range);
                vec![Ty::Int]
            }
            Iterable::ExprTuple(items) => {
                let mut ty = Ty::Unknown;
                for item in items {
                    let t = self.primary(item);
                    self.expect(
                        &t,
                        t.is_numeric() || t.is_str(),
                        "a loop enumerates integers, floats or strings",
                        span(&item.span()),
                    );
                    // YARA-X's E003: one type for every item.
                    if t != Ty::Unknown && ty != Ty::Unknown && t != ty {
                        self.error(
                            codes::YARA_TYPE,
                            format!(
                                "a loop enumerates values of one type: this is {}, the first is {}",
                                t.name(),
                                ty.name()
                            ),
                            span(&item.span()),
                        );
                    }
                    if ty == Ty::Unknown {
                        ty = t;
                    }
                }
                // Text strings to iterate over are YARA 4.3's.
                if ty == Ty::Str
                    && let (Some(first), Some(last)) = (items.first(), items.last())
                {
                    self.engine_feature(
                        "A `for … in` loop over text strings",
                        (4, 3),
                        self.written_between(first, last),
                    );
                }
                // YARA-X types `pe.is_dll()` as boolean: it refuses
                // one among integers (E003); all booleans bind one.
                let booleans = items
                    .iter()
                    .filter(|i| self.yara_x_bool.contains(&span(&i.span())))
                    .count();
                if booleans == items.len() {
                    bool_vars = true;
                } else if booleans > 0 {
                    let first = items
                        .iter()
                        .find(|i| self.yara_x_bool.contains(&span(&i.span())))
                        .unwrap_or(&items[0]);
                    self.yara_x_number(first, "among integers in an enumeration");
                }
                vec![ty]
            }
            Iterable::Expr(expr) => match self.expr(expr) {
                Ty::Array {
                    module,
                    path,
                    element,
                } => vec![element_ty(module, format!("{path}[]"), element)],
                Ty::Dict {
                    module,
                    path,
                    element,
                } => vec![Ty::Str, element_ty(module, format!("{path}{{}}"), element)],
                Ty::Unknown => vec![Ty::Unknown; vars],
                other => {
                    self.error(
                        codes::YARA_TYPE,
                        format!(
                            "a `for … in` loop iterates over an array or a dictionary, not {}",
                            other.name()
                        ),
                        span(&expr.span()),
                    );
                    vec![Ty::Unknown; vars]
                }
            },
        };
        (bound, bool_vars)
    }

    /// `for n x in ...: (...)`.
    fn for_in(&mut self, f: &ForIn<'_>) -> Ty {
        if let Quantifier::Percentage(e) = &f.quantifier {
            self.yara_x_only("A percentage in `for … in`", self.written(e));
        }
        self.quantifier(&f.quantifier, None);
        let mut scope = BTreeMap::new();
        let vars: Vec<&Ident> = f.variables.iter().collect();
        let (bound, bool_vars) = self.for_in_bound(&f.iterable, vars.len());
        if bound.len() != vars.len() {
            self.error(
                codes::YARA_TYPE,
                format!(
                    "this loop binds {} variable(s); it has {}",
                    bound.len(),
                    vars.len()
                ),
                span(&vars[0].span()),
            );
        }
        for (i, var) in vars.iter().enumerate() {
            scope.insert(
                var.name.to_string(),
                bound.get(i).cloned().unwrap_or(Ty::Unknown),
            );
        }
        let saved = self.yara_x_bool_vars.clone();
        for var in &vars {
            if bool_vars {
                self.yara_x_bool_vars.insert(var.name.to_string());
            } else {
                self.yara_x_bool_vars.remove(var.name);
            }
        }
        self.scopes.push(scope);
        self.boolean_operand(&f.body);
        self.scopes.pop();
        self.yara_x_bool_vars = saved;
        Ty::Bool
    }

    /// YARA-X's `with x = ...: (...)`.
    fn with_expr(&mut self, w: &With<'_>, key: (usize, usize), at: (usize, usize)) -> Ty {
        self.yara_x_only("The `with` statement", at);
        // Each declaration sees the ones before it. A name bound to
        // a YARA-X module boolean stays one, as a loop variable does.
        self.scopes.push(BTreeMap::new());
        let saved = self.yara_x_bool_vars.clone();
        for decl in &w.declarations {
            let ty = self.expr(&decl.expression);
            let name = decl.identifier.name.to_string();
            if self.yara_x_bool.contains(&span(&decl.expression.span())) {
                self.yara_x_bool_vars.insert(name.clone());
            } else {
                self.yara_x_bool_vars.remove(&name);
            }
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(name, ty);
            }
        }
        let ty = self.expr(&w.body);
        // `with x = lnk.is_lnk : (x)` is a YARA-X boolean too.
        if self.yara_x_bool.contains(&span(&w.body.span())) {
            self.yara_x_bool.insert(key);
        }
        self.scopes.pop();
        self.yara_x_bool_vars = saved;
        ty
    }

    fn of_item(&mut self, item: &Expr) {
        let Expr::Ident(ident) = item else {
            self.yara_x_only("A boolean expression in an `of` tuple", span(&item.span()));
            self.expr(item);
            return;
        };
        let at = span(&ident.span());
        if !self.earlier_rules.contains(ident.name) && self.lookup_var(ident.name).is_none() {
            self.error(
                codes::YARA_UNDEFINED_IDENTIFIER,
                format!(
                    "`{}` is not a rule defined earlier in the signature",
                    ident.name
                ),
                at,
            );
        }
    }

    fn quantifier(&mut self, q: &Quantifier, size: Option<usize>) {
        // A percentage has a narrower range, checked below.
        if let Quantifier::Expr(e) = q
            && let Some(v) = self.folds.exact(e)
            && outside_offsets(v)
        {
            self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                format!("invalid value in condition: a quantifier of {v}"),
                self.written(e),
            );
        }
        match q {
            Quantifier::Percentage(e) => {
                let ty = self.primary(e);
                self.yara_x_number(e, "as a percentage");
                self.expect(
                    &ty,
                    ty.is_int(),
                    "a percentage is an integer",
                    self.written(e),
                );
                // A literal or computed: YARA-X and libyara fold it alike.
                if let Some(v) = self.folds.exact(e)
                    && !(0..=100).contains(&v)
                {
                    self.error(
                        codes::YARA_NUMBER_OUT_OF_RANGE,
                        format!("a percentage is between 0 and 100, not {v}"),
                        self.written(e),
                    );
                }
            }
            Quantifier::Expr(e) => {
                let ty = self.primary(e);
                self.yara_x_number(e, "as a quantifier");
                self.expect(
                    &ty,
                    ty.is_int(),
                    "a quantifier is an integer",
                    self.written(e),
                );
                if let Expr::LiteralInteger(i) = e {
                    if i.value == 0 {
                        self.warn(
                            codes::YARA_SUSPICIOUS_EXPRESSION,
                            "consider using \"none\" keyword, it is less ambiguous".to_string(),
                            span(&e.span()),
                        );
                    } else if let Some(size) = size
                        && !i.is_unsigned
                        && !usize::try_from(i.value).is_ok_and(|v| v <= size)
                    {
                        self.warn(
                            codes::YARA_SUSPICIOUS_EXPRESSION,
                            format!("expression always false - requesting {} of {size}", i.value),
                            span(&e.span()),
                        );
                    }
                }
            }
            Quantifier::None { .. } | Quantifier::All { .. } | Quantifier::Any { .. } => {}
        }
    }

    fn anchor(&mut self, anchor: Option<&MatchAnchor>) {
        match anchor {
            Some(MatchAnchor::At(a)) => {
                let ty = self.primary(&a.expr);
                self.yara_x_number(&a.expr, "as an offset");
                self.expect(
                    &ty,
                    ty.is_int(),
                    "`at` takes an integer offset",
                    self.written(&a.expr),
                );
                if self.folds.exact(&a.expr).is_some_and(outside_offsets) {
                    self.error(
                        codes::YARA_NUMBER_OUT_OF_RANGE,
                        "an offset is between 0 and 2^63 - 1".to_string(),
                        self.written(&a.expr),
                    );
                }
            }
            Some(MatchAnchor::In(i)) => self.range(&i.range),
            None => {}
        }
    }

    fn range(&mut self, range: &yara_x_parser::ast::Range) {
        for bound in [&range.lower_bound, &range.upper_bound] {
            let ty = self.primary(bound);
            self.yara_x_number(bound, "as a range bound");
            self.expect(
                &ty,
                ty.is_int(),
                "a range bound is an integer",
                self.written(bound),
            );
        }
        let at = self.written_between(&range.lower_bound, &range.upper_bound);
        let above = |e: &Expr| self.folds.exact(e).is_some_and(|v| v > I64_MAX);
        if above(&range.lower_bound) || above(&range.upper_bound) {
            self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                "a range bound is between 0 and 2^63 - 1".to_string(),
                at,
            );
            return;
        }
        match (
            self.folds.value(&range.lower_bound),
            self.folds.value(&range.upper_bound),
        ) {
            (Some(lo), _) if lo < 0 => self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                "invalid value in condition: a range lower bound can not be negative".to_string(),
                at,
            ),
            (Some(lo), Some(hi)) if lo > hi => self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                format!("invalid value in condition: the range lower bound {lo} is greater than its upper bound {hi}"),
                at,
            ),
            (None, Some(hi)) if hi < 0 => self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                "invalid value in condition: a range upper bound can not be negative".to_string(),
                at,
            ),
            _ => {}
        }
    }

    /// YARA-X folds constant integer arithmetic and refuses what overflows 64
    /// bits and a negative shift (a division by zero is `undefined`, no
    /// error). Reported on the operation that fails, not the ones around it.
    fn fold(&mut self, e: &Expr, at: (usize, usize)) {
        if let Err(problem) = self.folds.step(e).0 {
            let text = self.text(at).to_string();
            self.error(
                codes::YARA_NUMBER_OUT_OF_RANGE,
                format!("{problem} in `{text}`"),
                at,
            );
        }
    }

    /// Regexp modifiers libyara reads: `i`, `s`, `is`, in that order.
    fn regexp_flags(&mut self, literal: &str, at: (usize, usize)) {
        let flags = literal.rsplit_once('/').map_or("", |(_, f)| f);
        if !matches!(flags, "" | "i" | "s" | "is") {
            self.yara_x_only(
                &format!("The regexp modifiers `{flags}` (libyara reads `i`, `s` or `is`)"),
                at,
            );
        }
    }

    /// A regexp's findings, `base` the offset of its first byte.
    fn regexp_findings(&mut self, check: &regexp::Check, base: usize) {
        for f in &check.errors {
            self.error(
                codes::YARA_REGEXP,
                format!("invalid regular expression: {}", f.message),
                (base + f.start, base + f.end.max(f.start + 1)),
            );
        }
        for f in &check.refused {
            self.error(
                codes::YARA_REGEXP,
                format!("invalid regular expression: {}", f.message),
                (base + f.start, base + f.end),
            );
        }
        for f in &check.yara_x_only {
            self.yara_x_only(&f.message, (base + f.start, base + f.end));
        }
    }

    fn ident(&mut self, ident: &Ident) -> Ty {
        let name = ident.name;
        let at = span(&ident.span());
        if let Some(ty) = self.lookup_var(name) {
            if self.yara_x_bool_vars.contains(name) {
                self.yara_x_bool.insert(at);
            }
            return ty;
        }
        if self.imports.contains(name) {
            return Ty::Object {
                module: name.to_string(),
                path: String::new(),
            };
        }
        if self.earlier_rules.contains(name) {
            return Ty::Bool;
        }
        if let Some(kind) = self.external(name) {
            return scalar(kind);
        }
        if self.catalog.known_modules.contains(name) {
            self.error(
                codes::YARA_MODULE_NOT_IMPORTED,
                format!("`{name}` is a module: add `import \"{name}\"` to the signature"),
                at,
            );
        } else {
            self.error(
                codes::YARA_UNDEFINED_IDENTIFIER,
                format!("`{name}` is neither a rule defined earlier in the signature nor an imported module"),
                at,
            );
        }
        Ty::Unknown
    }

    /// The type of the profile's external variable `name` (`filepath` on
    /// HarfangLab), if the profile defines one.
    fn external(&self, name: &str) -> Option<Kind> {
        let profile = self.ctx.profile?;
        self.catalog.profiles[profile.key()]
            .variables
            .get(name)
            .copied()
    }

    fn member(&mut self, base: Ty, name: &str, at: (usize, usize)) -> Ty {
        let (module, path) = match base {
            Ty::Object { module, path } => (module, path),
            Ty::Unknown => return Ty::Unknown,
            other => {
                self.error(
                    codes::YARA_TYPE,
                    format!("`.{name}`: {} has no fields", other.name()),
                    at,
                );
                return Ty::Unknown;
            }
        };
        let child = if path.is_empty() {
            name.to_string()
        } else {
            format!("{path}.{name}")
        };
        let shown = format!(
            "{module}.{}",
            child.replace("[]", "[i]").replace("{}", "[k]")
        );
        let Some(m) = self.catalog.member(&module, &child) else {
            self.error(
                codes::YARA_UNKNOWN_MODULE_MEMBER,
                format!("the `{module}` module has no member `{shown}`"),
                at,
            );
            return Ty::Unknown;
        };
        if let Some(profile) = self.ctx.profile
            && self.catalog.profiles[profile.key()]
                .absent_members
                .iter()
                .any(|absent| {
                    absent
                        .strip_prefix(module.as_str())
                        .and_then(|p| p.strip_prefix('.'))
                        == Some(child.as_str())
                })
        {
            self.error(
                codes::YARA_UNKNOWN_MODULE_MEMBER,
                format!(
                    "{}'s `{module}` module has no member `{shown}`: its agents lack it",
                    profile.display()
                ),
                at,
            );
            return Ty::Unknown;
        }
        if let Some(since) = member_since(&module, &child) {
            self.engine_feature(&format!("`{shown}`"), since, at);
        }
        // YARA-X's module booleans compare with `==` like an integer but are
        // refused in arithmetic, an ordering and `!=` (checked against the
        // 1.23.0 wheel): an integer the checker tags as YARA-X's boolean.
        self.last_member_yara_x_bool = m.kind == Kind::Boolean;
        match m.kind {
            Kind::Boolean => Ty::Int,
            Kind::Struct => Ty::Object {
                module,
                path: child,
            },
            Kind::Array => Ty::Array {
                module,
                path: child,
                element: m.element.unwrap_or(Kind::Struct),
            },
            Kind::Dict => Ty::Dict {
                module,
                path: child,
                element: m.element.unwrap_or(Kind::Struct),
            },
            Kind::Function => Ty::Func {
                module,
                path: child,
            },
            other => scalar(other),
        }
    }

    fn index(&mut self, base: Ty, index: &Expr, at: (usize, usize)) -> Ty {
        let ty = self.primary(index);
        self.yara_x_number(index, "as an index");
        match base {
            Ty::Array {
                module,
                path,
                element,
            } => {
                self.expect(
                    &ty,
                    ty.is_int(),
                    "an array index is an integer",
                    self.written(index),
                );
                element_ty(module, format!("{path}[]"), element)
            }
            Ty::Dict {
                module,
                path,
                element,
            } => {
                self.expect(
                    &ty,
                    ty.is_str(),
                    "a dictionary key is a string",
                    self.written(index),
                );
                element_ty(module, format!("{path}{{}}"), element)
            }
            Ty::Unknown => Ty::Unknown,
            other => {
                self.error(
                    codes::YARA_TYPE,
                    format!(
                        "only arrays and dictionaries take `[…]`, not {}",
                        other.name()
                    ),
                    at,
                );
                Ty::Unknown
            }
        }
    }

    fn call(&mut self, call: &yara_x_parser::ast::FuncCall, at: (usize, usize)) -> Ty {
        let base = call.object.as_ref().map(|object| self.expr(object));
        self.call_on(base, call, at)
    }

    /// A call on `base`, the value its object (`pe`, or `pe.signatures[0]`
    /// inside a field access) resolved to; `None` for a bare call.
    fn call_on(
        &mut self,
        base: Option<Ty>,
        call: &yara_x_parser::ast::FuncCall,
        at: (usize, usize),
    ) -> Ty {
        let name = call.identifier.name;
        let name_at = span(&call.identifier.span());
        let args: Vec<Ty> = call.args.iter().map(|a| self.expr(a)).collect();
        let Some(base) = base else {
            let reader = YARA_X_READERS.iter().find(|(r, _)| *r == name);
            if reader.is_some() {
                self.yara_x_only(&format!("The reader `{name}`"), name_at);
            }
            if INTEGER_FUNCTIONS.contains(&name) || reader.is_some() {
                for a in &call.args {
                    self.yara_x_number(a, "as a function argument");
                }
                if args.len() != 1 || !args[0].is_int() {
                    self.error(
                        codes::YARA_TYPE,
                        format!("`{name}` takes one integer offset"),
                        at,
                    );
                }
                return reader.map_or(Ty::Int, |(_, ty)| ty.clone());
            }
            self.error(
                codes::YARA_UNDEFINED_IDENTIFIER,
                format!("`{name}` is not a function: call a module's function (`pe.imphash()`) or an integer reader (`uint16(0)`)"),
                name_at,
            );
            return Ty::Unknown;
        };
        if name == "len" && matches!(base, Ty::Array { .. } | Ty::Dict { .. }) {
            self.yara_x_only("`.len()` on an array or a dictionary", name_at);
            return Ty::Int;
        }
        let (module, path) = match self.member(base, name, name_at) {
            Ty::Func { module, path } => (module, path),
            Ty::Unknown => return Ty::Unknown,
            other => {
                // A field, not a function: "is not a function".
                self.error(
                    codes::YARA_UNDEFINED_IDENTIFIER,
                    format!("`{name}` is not a function: it is {}", other.name()),
                    name_at,
                );
                return Ty::Unknown;
            }
        };
        let Some(m) = self.catalog.member(&module, &path) else {
            return Ty::Unknown;
        };
        let candidates: Vec<_> = m.overloads.iter().collect();
        let found = candidates.iter().find(|o| {
            o.args.len() == args.len()
                && o.args.chars().zip(&args).all(|(want, got)| {
                    let have = got.letter();
                    have == '?' || have == want || (want == 'f' && have == 'i')
                })
        });
        match found {
            Some(o) => {
                // A YARA-X boolean in a number's place, unless a YARA-X
                // overload takes a boolean there (`console.log(pe.is_dll())`).
                for (k, (want, a)) in o.args.chars().zip(&call.args).enumerate() {
                    let boolean_overload = m.overloads.iter().any(|x| {
                        x.args.len() == call.args.len() && x.args.chars().nth(k) == Some('b')
                    });
                    if matches!(want, 'i' | 'f') && !boolean_overload {
                        self.yara_x_number(a, "as a function argument");
                    }
                }
                // A boolean YARA-X returns, as a field: an integer tagged as
                // YARA-X's boolean.
                if o.ret == "boolean" {
                    self.yara_x_bool.insert(span(&call.span()));
                    return Ty::Int;
                }
                ret_ty(&o.ret)
            }
            None => {
                let shown: Vec<String> = candidates
                    .iter()
                    .map(|o| format!("({})", signature(&o.args)))
                    .collect();
                let got: Vec<&str> = args.iter().map(Ty::name).collect();
                self.error(
                    codes::YARA_UNKNOWN_MODULE_MEMBER,
                    format!(
                        "`{module}.{}` takes {}; it is called with ({})",
                        path.replace("[]", "[i]"),
                        if shown.is_empty() {
                            "no arguments".to_string()
                        } else {
                            shown.join(" or ")
                        },
                        got.join(", ")
                    ),
                    at,
                );
                Ty::Unknown
            }
        }
    }
}

/// The modules YARA added after 4.2: `string`, 4.3 (libyara's
/// `modules/module_list`, v4.2.3 against v4.3.0).
const MODULES_SINCE: &[(&str, (u32, u32))] = &[("string", (4, 3))];

/// The module members YARA added after 4.2, as `module.path`: what libyara's
/// `modules/*/*.c` declare at v4.3.0 and not at v4.2.3, and at v4.4.0 and not
/// at v4.3.0 (`begin_declarations`; the docs' `versionadded` notes miss
/// some); v4.5.0 declares nothing v4.4.0 lacks. A structure stands for what is
/// under it, so a use warns once (`pe.delayed_import_details`, which 4.2.3
/// declares as `delay_import_details`, covers its `functions[].rva`).
/// `pe.is_signed` and the members 4.3 added to `pe.signatures[i]` are not
/// here: HarfangLab documents them absent (#4213); nor is 4.3's
/// `pe.rich_signature.version_data`, which YARA-X lacks
/// (`yara_unknown_module_member` everywhere).
pub(crate) const MEMBERS_SINCE: &[(&str, (u32, u32))] = &[
    ("dotnet.classes", (4, 3)),
    ("dotnet.number_of_classes", (4, 3)),
    ("elf.import_md5", (4, 3)),
    ("elf.telfhash", (4, 3)),
    ("math.to_string", (4, 3)),
    ("pe.delayed_import_details", (4, 3)),
    ("pe.delayed_import_rva", (4, 3)),
    ("pe.export_details[].rva", (4, 4)),
    ("pe.import_details[].functions[].rva", (4, 3)),
    ("pe.import_rva", (4, 3)),
];

/// Which of a profile's agents do not load a rule that needs YARA `since`:
/// those whose engine predates it, named by the agent versions `engine_agents`
/// records (`HarfangLab agents older than 3.7 run YARA 4.3 or 4.2 and do not
/// load the rule`), or, when other agents of those versions run an engine that
/// has it, `... older than 3.7 that run YARA 4.2 do not load the rule`. An
/// engine with no agents recorded is named by its version alone.
fn lacking_agents(display: &str, data: &ProfileData, since: (u32, u32)) -> String {
    let mut lacking: Vec<(&str, (u32, u32))> = data
        .engines
        .iter()
        .filter_map(|e| Some((e.as_str(), catalog::engine_version(e)?)))
        .filter(|(_, v)| predates(*v, since))
        .collect();
    lacking.sort_by_key(|(_, v)| std::cmp::Reverse(*v));
    let versions: Vec<&str> = lacking.iter().map(|(e, _)| *e).collect();
    let mut agents: Vec<&str> = Vec::new();
    for (engine, _) in &lacking {
        let Some(label) = data.engine_agents.get(*engine) else {
            return format!(
                "{display} agents on YARA {} do not load the rule",
                versions.join(" or ")
            );
        };
        if !agents.contains(&label.as_str()) {
            agents.push(label);
        }
    }
    // Some agents of those versions run an engine that has the feature.
    let some = data.engines.iter().any(|e| {
        !versions.contains(&e.as_str())
            && data
                .engine_agents
                .get(e)
                .is_some_and(|label| agents.contains(&label.as_str()))
    });
    let (agents, versions) = (agents.join(" or "), versions.join(" or "));
    if some {
        format!("{display} agents {agents} that run YARA {versions} do not load the rule")
    } else {
        format!("{display} agents {agents} run YARA {versions} and do not load the rule")
    }
}

/// Whether an engine of version `oldest` predates `since`, so lacks what it added.
fn predates(oldest: (u32, u32), since: (u32, u32)) -> bool {
    oldest < since
}

fn module_since(module: &str) -> Option<(u32, u32)> {
    MODULES_SINCE
        .iter()
        .find(|(name, _)| *name == module)
        .map(|(_, since)| *since)
}

fn member_since(module: &str, path: &str) -> Option<(u32, u32)> {
    MEMBERS_SINCE
        .iter()
        .find(|(name, _)| name.strip_prefix(module).and_then(|p| p.strip_prefix('.')) == Some(path))
        .map(|(_, since)| *since)
}

/// Where `e` starts as written: yara-x-parser spans a method call
/// (`pe.is_dll()`) from its name, and an expression whose left operand is
/// one (`pe.is_dll() == 1`) from there too.
fn start_of(e: &Expr) -> usize {
    let own = e.span().start();
    let left = match e {
        Expr::FuncCall(call) => call.object.as_ref().map(start_of),
        Expr::FieldAccess(access) => access.operands().next().map(start_of),
        Expr::Lookup(lookup) => Some(start_of(&lookup.primary)),
        Expr::And(n)
        | Expr::Or(n)
        | Expr::Add(n)
        | Expr::Sub(n)
        | Expr::Mul(n)
        | Expr::Div(n)
        | Expr::Mod(n) => n.operands().next().map(start_of),
        Expr::Eq(b)
        | Expr::Ne(b)
        | Expr::Lt(b)
        | Expr::Gt(b)
        | Expr::Le(b)
        | Expr::Ge(b)
        | Expr::Shl(b)
        | Expr::Shr(b)
        | Expr::BitwiseAnd(b)
        | Expr::BitwiseOr(b)
        | Expr::BitwiseXor(b)
        | Expr::Contains(b)
        | Expr::IContains(b)
        | Expr::StartsWith(b)
        | Expr::IStartsWith(b)
        | Expr::EndsWith(b)
        | Expr::IEndsWith(b)
        | Expr::IEquals(b)
        | Expr::Matches(b) => Some(start_of(&b.lhs)),
        _ => None,
    };
    left.map_or(own, |l| l.min(own))
}

fn element_ty(module: String, path: String, element: Kind) -> Ty {
    match element {
        Kind::Struct => Ty::Object { module, path },
        other => scalar(other),
    }
}

fn signature(args: &str) -> String {
    args.chars()
        .map(|c| match c {
            'i' => "integer",
            'f' => "float",
            's' => "string",
            'r' => "regexp",
            'b' => "boolean",
            _ => "?",
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Whether `e` is what a comparison or a string operator computes.
fn is_comparison_result(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Eq(_)
            | Expr::Ne(_)
            | Expr::Lt(_)
            | Expr::Gt(_)
            | Expr::Le(_)
            | Expr::Ge(_)
            | Expr::Contains(_)
            | Expr::IContains(_)
            | Expr::StartsWith(_)
            | Expr::IStartsWith(_)
            | Expr::EndsWith(_)
            | Expr::IEndsWith(_)
            | Expr::IEquals(_)
            | Expr::Matches(_)
    )
}

/// A boolean libyara's grammar builds, which is never a
/// `primary_expression`: `$a`, `true`, `a and b`, `x == y`, `any of them`.
fn is_syntactic_boolean(e: &Expr) -> bool {
    matches!(
        e,
        Expr::True { .. }
            | Expr::False { .. }
            | Expr::PatternMatch(_)
            | Expr::Not(_)
            | Expr::Defined(_)
            | Expr::And(_)
            | Expr::Or(_)
            | Expr::Eq(_)
            | Expr::Ne(_)
            | Expr::Lt(_)
            | Expr::Gt(_)
            | Expr::Le(_)
            | Expr::Ge(_)
            | Expr::Contains(_)
            | Expr::IContains(_)
            | Expr::StartsWith(_)
            | Expr::IStartsWith(_)
            | Expr::EndsWith(_)
            | Expr::IEndsWith(_)
            | Expr::IEquals(_)
            | Expr::Matches(_)
            | Expr::Of(_)
            | Expr::ForOf(_)
            | Expr::ForIn(_)
    )
}

fn modifier_span(m: &PatternModifier) -> (usize, usize) {
    match m {
        PatternModifier::Ascii { span: s }
        | PatternModifier::Wide { span: s }
        | PatternModifier::Nocase { span: s }
        | PatternModifier::Private { span: s }
        | PatternModifier::Fullword { span: s }
        | PatternModifier::Base64 { span: s, .. }
        | PatternModifier::Base64Wide { span: s, .. }
        | PatternModifier::Xor { span: s, .. } => span(s),
    }
}

/// The byte length of a YARA text literal (with its quotes) once its
/// escapes are read: `\"`, `\\`, `\t`, `\n`, `\r` one byte, `\xHH` one.
fn unescaped_len(literal: &str) -> usize {
    let inner = literal
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(literal);
    escaped_len(inner.as_bytes())
}

/// The entries of [`yara_escapes`].
#[verus_verify]
const YARA_NAMED: [(char, char); 5] = [
    ('"', '"'),
    ('\\', '\\'),
    ('\t', 't'),
    ('\n', 'n'),
    ('\r', 'r'),
];

/// YARA's escape table for a text string (`opentide_core::escape`).
///
/// Proved: the table is `yara_named` after `\`, and well formed. No writer
/// uses it yet; `lemma_yara_len_agrees` holds `escaped_len` to it.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the table escaped_len is proved against (#2927); no YARA writer yet"
    )
)]
#[verus_spec(t =>
    ensures
        t.escape == '\\',
        t.named@ == yara_named(),
        opentide_core::escape::well_formed(t),
)]
pub(crate) fn yara_escapes() -> opentide_core::escape::Escapes {
    let t = opentide_core::escape::Escapes {
        escape: '\\',
        named: &YARA_NAMED,
    };
    proof! {
        assert(t.named@ =~= yara_named());
        reveal_with_fuel(opentide_core::escape::code_of, 3);
    }
    t
}

/// [`unescaped_len`] of a literal's body: its byte length once its escapes
/// are read.
///
/// Proved (#2927): no panic or overflow, and the count is `len_from` of the
/// body from its start; on a body with nothing bare under YARA's table it is
/// the byte length of the table's reading (`lemma_yara_len_agrees`).
#[verus_spec(r => ensures r as nat == len_from(bytes@, 0))]
fn escaped_len(bytes: &[u8]) -> usize {
    let len = bytes.len();
    let mut i: usize = 0;
    let mut n: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            n <= i,
            len_from(bytes@, 0) == n + len_from(bytes@, i as int),
        decreases len - i,
    ))]
    while i < len {
        let step: usize = if bytes[i] == b'\\' && i + 1 < len && bytes[i + 1] == b'x' {
            4
        } else if bytes[i] == b'\\' {
            2
        } else {
            1
        };
        if step >= len - i {
            proof! {
                assert(len_from(bytes@, i + step as int) == 0);
            }
            n += 1;
            i = len;
        } else {
            n += 1;
            i += step;
        }
    }
    proof! {
        assert(len_from(bytes@, i as int) == 0);
    }
    n
}

// Constant folding and the comparisons it decides, proved with Verus
// (#2641): each operator over `i128`, exact or refused, and what a
// comparison of `filesize` with a constant says for every file size. The
// AST match stays in `Folds::compute` and `constant_comparison`. A normal
// build erases the specs and proofs.
/// An n-ary arithmetic operator YARA-X folds.
#[verus_verify]
#[derive(Clone, Copy)]
enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// `a op b` in `i128`: the exact result when it fits, `None` otherwise or
/// for a division by zero.
#[verus_spec(r =>
    requires
        a != i128::MIN,
    ensures
        match apply(op, a as int, b as int) {
            Some(v) => if i128::MIN <= v <= i128::MAX {
                r == Some(v as i128)
            } else {
                r is None
            },
            None => r is None,
        },
)]
fn apply_exec(op: Arith, a: i128, b: i128) -> Option<i128> {
    match op {
        Arith::Add => a.checked_add(b),
        Arith::Sub => a.checked_sub(b),
        Arith::Mul => a.checked_mul(b),
        Arith::Div => {
            let r = a.checked_div(b);
            proof! {
                if b != 0 {
                    lemma_rust_div_bound(a as int, b as int);
                }
            }
            r
        }
        Arith::Rem => {
            let r = a.checked_rem(b);
            proof! {
                if b != 0 {
                    lemma_rust_rem_bound(a as int, b as int);
                }
            }
            r
        }
    }
}

/// `first op rest[0] op rest[1] ...`, every partial result held to
/// `[lo, hi]`: the exact fold when each one fits (`fits`), and `None` as soon
/// as one does not.
#[verus_spec(r =>
    requires
        i128::MIN < lo <= hi,
    ensures
        (r is Some) == fits(op, first as int, rest@, lo as int, hi as int),
        r is Some ==> left_fold(op, first as int, rest@) == Some(r->Some_0 as int),
)]
fn fold(op: Arith, first: i128, rest: &[i128], lo: i128, hi: i128) -> Option<i128> {
    proof! {
        assert(rest@.take(0) =~= Seq::<i128>::empty());
    }
    if first < lo || first > hi {
        proof! {
            assert(left_fold(op, first as int, rest@.take(0)) == Some(first as int));
        }
        return None;
    }
    let mut acc = first;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i128::MIN < lo <= hi,
            0 <= i <= rest@.len(),
            lo <= acc <= hi,
            left_fold(op, first as int, rest@.take(i as int)) == Some(acc as int),
            forall|k: int|
                0 <= k <= i ==> match #[trigger] left_fold(op, first as int, rest@.take(k)) {
                    Some(v) => lo <= v <= hi,
                    None => false,
                },
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        let v = rest[i];
        proof! {
            assert(rest@.take(i + 1).drop_last() =~= rest@.take(i as int));
            assert(rest@.take(i + 1).last() == v);
        }
        match apply_exec(op, acc, v) {
            Some(n) if lo <= n && n <= hi => {
                acc = n;
            }
            _ => {
                proof! {
                    assert(!fits(op, first as int, rest@, lo as int, hi as int)) by {
                        let k = i + 1;
                        match left_fold(op, first as int, rest@.take(k)) {
                            Some(x) => assert(!(lo <= x <= hi)),
                            None => {},
                        }
                    }
                }
                return None;
            }
        }
        i += 1;
    }
    proof! {
        assert(rest@.take(rest@.len() as int) =~= rest@);
    }
    Some(acc)
}

/// A shift's direction.
#[verus_verify]
#[derive(Clone, Copy)]
enum Shift {
    Left,
    Right,
}

/// `a << s` or `a >> s` as YARA-X shifts the 64 bits `a`: `None` for a
/// negative shift (an error); a shift of 64 or more gives 0; below 64, `>>`
/// copies the sign bit of a signed `a` and shifts in zeros for an `unsigned`
/// one.
#[expect(clippy::cast_sign_loss, reason = "the same 64 bits, read unsigned")]
#[expect(clippy::cast_possible_wrap, reason = "the same 64 bits, read signed")]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a shift in `0..64`: proved"
)]
#[verus_spec(r =>
    ensures
        s < 0 <==> r is None,
        s >= 64 ==> r == Some(0i64),
        0 <= s < 64 ==> r == Some(if dir is Left {
            a << (s as i64)
        } else if unsigned {
            ((a as u64) >> (s as u64)) as i64
        } else {
            a >> (s as i64)
        }),
)]
fn shift(dir: Shift, a: i64, unsigned: bool, s: i128) -> Option<i64> {
    if s < 0 {
        None
    } else if s >= 64 {
        Some(0)
    } else {
        Some(match dir {
            Shift::Left => a << (s as i64),
            Shift::Right if unsigned => ((a as u64) >> (s as u64)) as i64,
            Shift::Right => a >> (s as i64),
        })
    }
}

/// The value of the 64 bits `bits` as YARA-X types them: signed, or
/// `unsigned`.
#[expect(clippy::cast_sign_loss, reason = "the same 64 bits, read unsigned")]
#[verus_spec(r =>
    ensures
        r == (if unsigned { (bits as u64) as i128 } else { bits as i128 }),
)]
fn typed(bits: i64, unsigned: bool) -> i128 {
    if unsigned {
        i128::from(bits as u64)
    } else {
        i128::from(bits)
    }
}

/// `-v`, when it lies in `[lo, hi]`.
#[verus_spec(r =>
    requires
        i128::MIN < lo,
    ensures
        r == (if lo <= -v <= hi { Some((-v) as i128) } else { None }),
)]
fn negate(v: i128, lo: i128, hi: i128) -> Option<i128> {
    if v == i128::MIN {
        return None;
    }
    let n = -v;
    if lo <= n && n <= hi { Some(n) } else { None }
}

/// `i64::MIN`, `i64::MAX` and `u64::MAX` as `i128`.
#[verus_verify]
const I64_MIN: i128 = -0x8000_0000_0000_0000;
#[verus_verify]
const I64_MAX: i128 = 0x7FFF_FFFF_FFFF_FFFF;
#[verus_verify]
const U64_MAX: i128 = 0xFFFF_FFFF_FFFF_FFFF;

/// `v` as YARA-X's `i64`: `None` outside its range.
#[expect(clippy::cast_possible_truncation, reason = "in `i64`'s range: proved")]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no spec of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == (if i64::MIN <= v <= i64::MAX { Some(v as i64) } else { None }))]
fn as_i64(v: i128) -> Option<i64> {
    if v < I64_MIN || v > I64_MAX {
        None
    } else {
        Some(v as i64)
    }
}

/// `v` as YARA-X stores it: an `i64`, or above `i64::MAX` and up to
/// `u64::MAX` the `i64` of the same bits (`v - 2^64`); `None` otherwise.
#[expect(clippy::cast_possible_truncation, reason = "in `i64`'s range: proved")]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no spec of `RangeInclusive::contains`"
)]
#[verus_spec(r =>
    ensures
        r == (if i64::MIN <= v <= i64::MAX {
            Some(v as i64)
        } else if i64::MAX < v <= u64::MAX {
            Some((v - 0x1_0000_0000_0000_0000) as i64)
        } else {
            None
        }),
)]
fn as_bits(v: i128) -> Option<i64> {
    if v < I64_MIN || v > U64_MAX {
        None
    } else if v <= I64_MAX {
        Some(v as i64)
    } else {
        Some((v - 0x1_0000_0000_0000_0000) as i64)
    }
}

/// A comparison operator.
#[verus_verify]
#[derive(Clone, Copy)]
enum Cmp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
}

#[verus_verify]
impl Cmp {
    /// `a op b`.
    #[verus_spec(r => ensures r == holds(self, a as int, b as int))]
    fn eval(self, a: i64, b: i64) -> bool {
        match self {
            Cmp::Eq => a == b,
            Cmp::Ne => a != b,
            Cmp::Lt => a < b,
            Cmp::Gt => a > b,
            Cmp::Le => a <= b,
            Cmp::Ge => a >= b,
        }
    }

    /// `b op a` as `a op' b`.
    #[verus_spec(r =>
        ensures
            forall|a: int, b: int| #[trigger] holds(r, a, b) == holds(self, b, a),
    )]
    fn swapped(self) -> Self {
        match self {
            Cmp::Lt => Cmp::Gt,
            Cmp::Gt => Cmp::Lt,
            Cmp::Le => Cmp::Ge,
            Cmp::Ge => Cmp::Le,
            other => other,
        }
    }
}

/// `filesize op c` for every file size (never negative): `Some(b)` when it
/// is `b` whatever the file, `None` when it depends on the file.
#[verus_spec(r => ensures decides(op, 0, c as int, r))]
fn filesize_decides(op: Cmp, c: i64) -> Option<bool> {
    let r = match op {
        Cmp::Lt if c <= 0 => Some(false),
        Cmp::Le if c < 0 => Some(false),
        Cmp::Eq if c < 0 => Some(false),
        Cmp::Gt if c < 0 => Some(true),
        Cmp::Ge if c <= 0 => Some(true),
        Cmp::Ne if c < 0 => Some(true),
        _ => None,
    };
    proof! {
        let c = c as int;
        if r is None {
            match op {
                Cmp::Lt | Cmp::Ge => assert(holds(op, 0, c) != holds(op, c, c)),
                Cmp::Le | Cmp::Eq | Cmp::Ne => assert(holds(op, c, c) != holds(op, c + 1, c)),
                Cmp::Gt => assert(holds(op, 0, c) != holds(op, c + 1, c)),
            }
        }
    }
    r
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// YARA's named escapes in a text string: `\"`, `\\`, `\t`, `\n`, `\r`
/// (`\xHH` is YARA's own, outside the table).
pub(crate) open spec fn yara_named() -> Seq<(char, char)> {
    seq![('"', '"'), ('\\', '\\'), ('\t', 't'), ('\n', 'n'), ('\r', 'r')]
}

/// How many bytes the text string body `t` holds from byte `i` once its
/// escapes are read: a backslash and an `x` start a `\xHH` of four bytes, a
/// backslash and any other byte an escape of two, and any other byte is
/// one. An escape cut short by the end still counts one.
pub(crate) open spec fn len_from(t: Seq<u8>, i: int) -> nat
    decreases t.len() + 4 - i,
{
    if i < 0 || i >= t.len() {
        0
    } else if t[i] == 92u8 && i + 1 < t.len() && t[i + 1] == 120u8 {
        1 + len_from(t, i + 4)
    } else if t[i] == 92u8 {
        1 + len_from(t, i + 2)
    } else {
        1 + len_from(t, i + 1)
    }
}

/// Bytes from `a` to `b` with no backslash among them count one each.
proof fn lemma_len_plain(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        len_from(t, a) == (b - a) + len_from(t, b),
    decreases b - a,
{
    if a < b {
        lemma_len_plain(t, a + 1, b);
    }
}

/// The code `k` names in YARA's table is ASCII, no `x`, and the character
/// it names is ASCII: one byte, written with two.
proof fn lemma_yara_named_by(k: char)
    ensures
        opentide_core::escape::named_by(yara_named(), k) matches Some(c) ==> (k as u32) < 0x80 && k
            != 'x' && (c as u32) < 0x80,
{
    reveal_with_fuel(opentide_core::escape::named_by, 6);
    let n = yara_named();
    assert(n.skip(1) =~= seq![('\\', '\\'), ('\t', 't'), ('\n', 'n'), ('\r', 'r')]);
    assert(n.skip(1).skip(1) =~= seq![('\t', 't'), ('\n', 'n'), ('\r', 'r')]);
    assert(n.skip(1).skip(1).skip(1) =~= seq![('\n', 'n'), ('\r', 'r')]);
    assert(n.skip(1).skip(1).skip(1).skip(1) =~= seq![('\r', 'r')]);
    assert(n.skip(1).skip(1).skip(1).skip(1).skip(1) =~= Seq::<(char, char)>::empty());
}

/// The count agrees with the table's canonical decoder (`escape::read`): a
/// body `b` with nothing bare under YARA's table, read by `escape::read` as
/// `v`, counts as many bytes as `v`'s UTF-8 has, in any body that holds
/// `b`'s bytes from byte `i`, whatever follows. A standalone theorem: the
/// agreement a language proves for its table (`opentide_core::escape`).
pub(crate) proof fn lemma_yara_len_agrees(
    t: opentide_core::escape::Escapes,
    b: Seq<char>,
    v: Seq<char>,
    body: Seq<u8>,
    i: int,
)
    requires
        t.escape == '\\',
        t.named@ == yara_named(),
        opentide_core::escape::no_bare(t, b),
        opentide_core::escape::read(t, b) == Some(v),
        0 <= i,
        i + vstd::utf8::encode_utf8(b).len() <= body.len(),
        body.subrange(i, i + vstd::utf8::encode_utf8(b).len()) == vstd::utf8::encode_utf8(b),
    ensures
        len_from(body, i) == vstd::utf8::encode_utf8(v).len() + len_from(
            body,
            i + vstd::utf8::encode_utf8(b).len(),
        ),
    decreases b.len(),
{
    let e = vstd::utf8::encode_utf8(b);
    if b.len() == 0 {
        assert(v =~= Seq::<char>::empty());
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
    } else if b[0] == '\\' {
        let k = b[1];
        let c = opentide_core::escape::named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = opentide_core::escape::read(t, rest)->Some_0;
        lemma_yara_named_by(k);
        opentide_spec::lemma_encode_scalar('\\');
        opentide_spec::lemma_encode_scalar(k);
        opentide_spec::lemma_encode_scalar(c);
        assert(b =~= seq!['\\', k] + rest);
        vstd::utf8::encode_utf8_concat(seq!['\\', k], rest);
        assert(seq!['\\', k] =~= seq!['\\'].push(k));
        vstd::utf8::encode_utf8_push(seq!['\\'], k);
        assert(seq!['\\'] =~= Seq::<char>::empty().push('\\'));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), '\\');
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        let er = vstd::utf8::encode_utf8(rest);
        assert(e =~= seq![92u8, (k as u32) as u8] + er);
        assert(body[i] == e[0]);
        assert(body[i + 1] == e[1]);
        assert((k as u32) as u8 != 120u8);
        assert(body.subrange(i + 2, i + 2 + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + 2,
                i + 2 + er.len(),
            )[m] == er[m] by {
                assert(body[i + 2 + m] == body.subrange(i, i + e.len())[2 + m]);
            }
        }
        lemma_yara_len_agrees(t, rest, w, body, i + 2);
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = opentide_core::escape::read(t, rest)->Some_0;
        let ec = vstd::utf8::encode_scalar(c as u32);
        let er = vstd::utf8::encode_utf8(rest);
        assert(b =~= seq![c] + rest);
        vstd::utf8::encode_utf8_concat(seq![c], rest);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(e =~= ec + er);
        opentide_spec::lemma_encode_scalar(c);
        assert forall|m: int| i <= m < i + ec.len() implies body[m] != 92u8 by {
            assert(body[m] == body.subrange(i, i + e.len())[m - i]);
            assert(e[m - i] == ec[m - i]);
            if m - i >= 1 {
                assert(vstd::utf8::is_continuation_byte(ec[m - i]));
            } else if (c as u32) >= 0x80 {
                assert(ec[0] >= 0x80u8);
            }
        }
        lemma_len_plain(body, i, i + ec.len());
        assert(body.subrange(i + ec.len(), i + ec.len() + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies body.subrange(
                i + ec.len(),
                i + ec.len() + er.len(),
            )[m] == er[m] by {
                assert(body[i + ec.len() + m] == body.subrange(i, i + e.len())[ec.len() + m]);
            }
        }
        lemma_yara_len_agrees(t, rest, w, body, i + ec.len());
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
    }
}

/// `|a|`.
spec fn abs(a: int) -> int {
    if a < 0 {
        -a
    } else {
        a
    }
}

/// `a op b` exactly, over the integers; `None` for a division or a
/// remainder by zero. Division and remainder truncate, as Rust's and C's do.
spec fn apply(op: Arith, a: int, b: int) -> Option<int> {
    match op {
        Arith::Add => Some(a + b),
        Arith::Sub => Some(a - b),
        Arith::Mul => Some(a * b),
        Arith::Div => if b == 0 {
            None
        } else {
            Some(vstd::arithmetic::div_mod::rust_div(a, b))
        },
        Arith::Rem => if b == 0 {
            None
        } else {
            Some(vstd::arithmetic::div_mod::rust_rem(a, b))
        },
    }
}

/// `first op rest[0] op rest[1] ...`, left to right and exact; `None` once
/// a step divides by zero.
spec fn left_fold(op: Arith, first: int, rest: Seq<i128>) -> Option<int>
    decreases rest.len(),
{
    if rest.len() == 0 {
        Some(first)
    } else {
        match left_fold(op, first, rest.drop_last()) {
            Some(a) => apply(op, a, rest.last() as int),
            None => None,
        }
    }
}

/// Whether every partial result of the fold (`first`, then each step) is
/// defined and lies in `[lo, hi]`.
spec fn fits(op: Arith, first: int, rest: Seq<i128>, lo: int, hi: int) -> bool {
    forall|k: int|
        0 <= k <= rest.len() ==> match #[trigger] left_fold(op, first, rest.take(k)) {
            Some(v) => lo <= v <= hi,
            None => false,
        }
}

/// A truncated quotient is no further from zero than the dividend.
proof fn lemma_rust_div_bound(a: int, b: int)
    requires
        b != 0,
    ensures
        -abs(a) <= vstd::arithmetic::div_mod::rust_div(a, b) <= abs(a),
{
    let n = abs(a);
    if b > 0 {
        assert(0 <= n / b <= n) by (nonlinear_arith)
            requires
                n >= 0,
                b > 0,
        ;
    } else {
        assert(-n <= n / b <= 0) by (nonlinear_arith)
            requires
                n >= 0,
                b < 0,
        ;
    }
}

/// A truncated remainder is no further from zero than the dividend.
proof fn lemma_rust_rem_bound(a: int, b: int)
    requires
        b != 0,
    ensures
        -abs(a) <= vstd::arithmetic::div_mod::rust_rem(a, b) <= abs(a),
{
    let n = abs(a);
    assert(0 <= n % b <= n) by (nonlinear_arith)
        requires
            n >= 0,
            b != 0,
    ;
}

/// `a op b`, over the integers.
spec fn holds(op: Cmp, a: int, b: int) -> bool {
    match op {
        Cmp::Eq => a == b,
        Cmp::Ne => a != b,
        Cmp::Lt => a < b,
        Cmp::Gt => a > b,
        Cmp::Le => a <= b,
        Cmp::Ge => a >= b,
    }
}

/// Whether `r` tells `x op c` for every `x` at or above `min`: `Some(b)`
/// when the comparison is `b` for every one of them, `None` when it holds
/// for one and fails for another.
spec fn decides(op: Cmp, min: int, c: int, r: Option<bool>) -> bool {
    match r {
        Some(b) => forall|x: int| x >= min ==> #[trigger] holds(op, x, c) == b,
        None => exists|x: int, y: int|
            x >= min && y >= min && #[trigger] holds(op, x, c) != #[trigger] holds(op, y, c),
    }
}

} // verus!

/// yara-1.0's invariant or unsatisfiable condition: a comparison of two
/// constants (`1 == 1`), or of `filesize`, never negative, with a constant
/// that decides it (`filesize < 0`, `filesize >= 0`). `Some(result)` when
/// the comparison does not depend on the scanned data (`filesize_decides`).
fn constant_comparison(folds: &Folds, op: Cmp, lhs: &Expr, rhs: &Expr) -> Option<bool> {
    if let (Some(a), Some(b)) = (folds.value(lhs), folds.value(rhs)) {
        return Some(op.eval(a, b));
    }
    match (lhs, rhs) {
        (Expr::Filesize { .. }, other) => filesize_decides(op, folds.value(other)?),
        (other, Expr::Filesize { .. }) => filesize_decides(op.swapped(), folds.value(other)?),
        _ => None,
    }
}

/// Whether a constant cannot be an offset or a count, which YARA-X holds to
/// `0 ..= i64::MAX`.
fn outside_offsets(v: i128) -> bool {
    !(0..=I64_MAX).contains(&v)
}

/// One folding step's result: `Ok(Some(v))` the value, `Ok(None)` not
/// constant (or an operand that fails on its own), `Err` this operation
/// fails; and whether YARA-X types the value as unsigned. A literal above
/// `i64::MAX` is, and so is what an operator other than a negation computes
/// from one (a shift: from its left operand).
type Folded = (Result<Option<i128>, &'static str>, bool);

/// Constant folding, as YARA-X folds, with each node folded once: the
/// checker folds at every arithmetic node, and each fold reads its
/// operands' folds, so without the memo a nested expression is folded
/// once per level above it (#1405 review). Keyed by node address: a
/// checker reads one AST, which outlives it.
#[derive(Default)]
struct Folds(RefCell<HashMap<usize, Folded>>);

#[cfg(test)]
thread_local! {
    static COMPUTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The strings of a rule the checker looked at, by scan or by name.
    static STRINGS_VISITED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// One more string of the rule looked at (a work count for the tests).
fn visited() {
    #[cfg(test)]
    STRINGS_VISITED.set(STRINGS_VISITED.get() + 1);
}

impl Folds {
    /// `e`'s constant value, when it is one of an `i64`'s.
    fn value(&self, e: &Expr) -> Option<i64> {
        self.exact(e).and_then(as_i64)
    }

    /// `e`'s constant value: an `i64`'s, or an unsigned one up to `u64::MAX`.
    fn exact(&self, e: &Expr) -> Option<i128> {
        self.step(e).0.ok().flatten()
    }

    /// `e`'s constant value as YARA-X stores it: an unsigned result above
    /// `i64::MAX` is the `i64` of the same bits (`0xFFFFFFFFFFFFFFFF` is
    /// `-1`), as YARA-X reads a string index.
    fn bits(&self, e: &Expr) -> Option<i64> {
        self.exact(e).and_then(as_bits)
    }

    /// One folding step, memoised. Values are exact (`i128`): a signed one
    /// is an `i64`'s, an unsigned one a `u64`'s.
    fn step(&self, e: &Expr) -> Folded {
        let key = std::ptr::from_ref(e) as usize;
        if let Some(done) = self.0.borrow().get(&key) {
            return *done;
        }
        let done = self.compute(e);
        self.0.borrow_mut().insert(key, done);
        done
    }

    fn compute(&self, e: &Expr) -> Folded {
        #[cfg(test)]
        COMPUTES.set(COMPUTES.get() + 1);
        const SIGNED: (i128, i128) = (I64_MIN, I64_MAX);
        const UNSIGNED: (i128, i128) = (0, U64_MAX);
        const EXACT: (i128, i128) = (-i128::MAX, i128::MAX);
        let range = |unsigned: bool| if unsigned { UNSIGNED } else { SIGNED };
        // An operand's 64 bits, and whether it is unsigned.
        let operand = |e: &Expr| {
            let (v, unsigned) = self.step(e);
            (v.ok().flatten().and_then(as_bits), unsigned)
        };
        // `+`, `-` and `*`: exact, and only the result has to fit its type
        // (`9223372036854775807 + 1 + -1` is a constant).
        let arithmetic = |operands: &[Expr], op: Arith| -> Folded {
            let folded: Vec<Folded> = operands.iter().map(|o| self.step(o)).collect();
            let unsigned = folded.iter().any(|f| f.1);
            let values: Option<Vec<i128>> = folded.iter().map(|f| f.0.ok().flatten()).collect();
            // yara-x-parser gives two operands or more; none is no constant.
            let Some((&first, rest)) = values.as_deref().and_then(<[i128]>::split_first) else {
                return (Ok(None), unsigned);
            };
            let (lo, hi) = range(unsigned);
            match fold(op, first, rest, EXACT.0, EXACT.1).filter(|v| (lo..=hi).contains(v)) {
                Some(v) => (Ok(Some(v)), unsigned),
                None => (Err("integer overflow"), unsigned),
            }
        };
        // `\` and `%`: one operation at a time, on 64 bits read as unsigned
        // once an operand so far is. A division by zero or `i64::MIN \ -1`
        // is `undefined`: no constant, and no error.
        let division = |operands: &[Expr], op: Arith| -> Folded {
            let folded: Vec<(Option<i64>, bool)> = operands.iter().map(operand).collect();
            let any = folded.iter().any(|f| f.1);
            let Some((first, rest)) = folded.split_first() else {
                return (Ok(None), any);
            };
            let (mut acc, mut unsigned) = *first;
            for &(bits, u) in rest {
                unsigned |= u;
                let (lo, hi) = range(unsigned);
                acc = acc
                    .zip(bits)
                    .and_then(|(a, b)| fold(op, typed(a, unsigned), &[typed(b, unsigned)], lo, hi))
                    .and_then(as_bits);
            }
            (Ok(acc.map(|bits| typed(bits, unsigned))), any)
        };
        let bitwise = |l: &Expr, r: &Expr, op: fn(i64, i64) -> i64| -> Folded {
            let ((a, ua), (b, ub)) = (operand(l), operand(r));
            let unsigned = ua || ub;
            (
                Ok(a.zip(b).map(|(a, b)| typed(op(a, b), unsigned))),
                unsigned,
            )
        };
        match e {
            Expr::LiteralInteger(i) if i.is_unsigned => (Ok(Some(typed(i.value, true))), true),
            Expr::LiteralInteger(i) => (Ok(Some(i128::from(i.value))), false),
            // Signed, whatever the operand is.
            Expr::Minus(u) => {
                let v = match self
                    .exact(&u.operand)
                    .map(|v| negate(v, SIGNED.0, SIGNED.1))
                {
                    Some(Some(v)) => Ok(Some(v)),
                    Some(None) => Err("integer overflow"),
                    None => Ok(None),
                };
                (v, false)
            }
            Expr::BitwiseNot(u) => {
                let (v, unsigned) = operand(&u.operand);
                (Ok(v.map(|v| typed(!v, unsigned))), unsigned)
            }
            Expr::Add(n) => arithmetic(n.as_slice(), Arith::Add),
            Expr::Sub(n) => arithmetic(n.as_slice(), Arith::Sub),
            Expr::Mul(n) => arithmetic(n.as_slice(), Arith::Mul),
            Expr::Div(n) => division(n.as_slice(), Arith::Div),
            Expr::Mod(n) => division(n.as_slice(), Arith::Rem),
            Expr::Shl(b) | Expr::Shr(b) => {
                let dir = if matches!(e, Expr::Shl(_)) {
                    Shift::Left
                } else {
                    Shift::Right
                };
                let (a, unsigned) = operand(&b.lhs);
                // A negative shift fails whatever is shifted.
                match self.exact(&b.rhs) {
                    Some(s) if s < 0 => (Err("a negative shift"), unsigned),
                    Some(s) => (
                        Ok(a.and_then(|a| shift(dir, a, unsigned, s))
                            .map(|v| typed(v, unsigned))),
                        unsigned,
                    ),
                    None => (Ok(None), unsigned),
                }
            }
            Expr::BitwiseAnd(b) => bitwise(&b.lhs, &b.rhs, |x, y| x & y),
            Expr::BitwiseOr(b) => bitwise(&b.lhs, &b.rhs, |x, y| x | y),
            Expr::BitwiseXor(b) => bitwise(&b.lhs, &b.rhs, |x, y| x ^ y),
            _ => (Ok(None), false),
        }
    }
}

/// A hex string's chain fragments, as libyara splits it at a jump that is
/// unbounded or whose upper bound is above `YR_STRING_CHAINING_THRESHOLD`,
/// whatever its lower bound: each fragment's runs of fixed or masked bytes.
#[expect(
    clippy::unwrap_used,
    reason = "`fragments` starts with one fragment and only grows"
)]
fn hex_fragments(sub: &HexSubPattern) -> Vec<Vec<Vec<MaskedByte>>> {
    let mut fragments = vec![Vec::new()];
    let mut current = Vec::new();
    for token in sub.iter() {
        match token {
            HexToken::Byte(b) => current.push((b.value, b.mask)),
            HexToken::NotByte(b) => current.push((b.value, 0x00)),
            HexToken::Jump(j) => {
                if !current.is_empty() {
                    fragments
                        .last_mut()
                        .unwrap()
                        .push(std::mem::take(&mut current));
                }
                let long = j.end.is_none_or(|end| end > CHAINING_THRESHOLD);
                if long {
                    fragments.push(Vec::new());
                }
            }
            HexToken::Alternative(_) => {
                if !current.is_empty() {
                    fragments
                        .last_mut()
                        .unwrap()
                        .push(std::mem::take(&mut current));
                }
            }
        }
    }
    if !current.is_empty() {
        fragments.last_mut().unwrap().push(current);
    }
    fragments
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A finding about an expression whose first operand is in parentheses
    /// shows the expression with them (`(1) + 1 < 2`, not `1) + 1 < 2`): the
    /// parser's span of `(1) + 1 < 2` starts at the `1` (#3953). One row per
    /// place the checker reports an expression: the condition, the text of the
    /// range of the one finding whose message holds the fragment.
    const PARENTHESISED_OPERANDS: [(&str, &str, &str); 25] = [
        // The issue: a comparison, a boolean operand of `!=` (`==` takes one), whose left
        // operand is parenthesised.
        (
            "(1) + 1 < 2 != 3",
            "(1) + 1 < 2",
            "this operand is a boolean",
        ),
        (
            "not ((1) + 1 < 2 != 3)",
            "(1) + 1 < 2",
            "this operand is a boolean",
        ),
        ("((1) + 1.5) % 2 == 1", "(1) + 1.5", "`%` takes integers"),
        (
            "((1) + 1.5) & 2 == 1",
            "(1) + 1.5",
            "bitwise operators take integers",
        ),
        ("~((1) + 1.5) == 1", "(1) + 1.5", "`~` takes an integer"),
        (
            "((1) + 1) contains \"a\"",
            "(1) + 1",
            "string operators take strings",
        ),
        (
            "((1) + 1) matches /a/",
            "(1) + 1",
            "`matches` takes a string on its left",
        ),
        (
            "\"a\" matches ((1) + 1)",
            "(1) + 1",
            "`matches` takes a regular expression",
        ),
        ("((1) - 5) of them", "(1) - 5", "a quantifier of -4"),
        (
            "((1) + 1.5) of them",
            "(1) + 1.5",
            "a quantifier is an integer",
        ),
        (
            "((1) + 1.5)% of them",
            "(1) + 1.5",
            "a percentage is an integer",
        ),
        (
            "$a at ((1) + 1.5)",
            "(1) + 1.5",
            "`at` takes an integer offset",
        ),
        ("$a at ((1) - 5)", "(1) - 5", "an offset is between"),
        (
            "$a in (((1) + 1.5) .. 10)",
            "(1) + 1.5",
            "a range bound is an integer",
        ),
        (
            "$a in (0 .. ((1) + 1.5))",
            "(1) + 1.5",
            "a range bound is an integer",
        ),
        // Both bounds' own parentheses, not half of them.
        (
            "$a in (((1) - 5) .. ((1) - 7))",
            "((1) - 5) .. ((1) - 7)",
            "can not be negative",
        ),
        (
            "@a[((1) + 1.5)] == 1",
            "(1) + 1.5",
            "a string index is an integer",
        ),
        ("@a[((1) - 5)] == 1", "(1) - 5", "numbered from 1"),
        (
            "pe.sections[((1) + 1.5)].name == \"a\"",
            "(1) + 1.5",
            "an array index is an integer",
        ),
        (
            "pe.version_info[((1) + 1)] == \"a\"",
            "(1) + 1",
            "a dictionary key is a string",
        ),
        (
            "pe.sections[0].name[((1) + 1)] == \"a\"",
            "name[((1) + 1)",
            "only arrays and dictionaries",
        ),
        (
            "2 of ($a) at ((1) + 1)",
            "(1) + 1",
            "multiple strings at an offset",
        ),
        (
            "((1) + 1)% of ($a) at 0",
            "(1) + 1",
            "A percentage with `at` or `in`",
        ),
        (
            "for ((1) + 1)% of ($a) : (true)",
            "(1) + 1",
            "A percentage in `for … of`",
        ),
        (
            "for ((1) + 1)% i in (0..1) : (true)",
            "(1) + 1",
            "A percentage in `for … in`",
        ),
    ];

    /// A bound of a range is not negative, whatever is known of the other one.
    #[test]
    fn a_negative_range_bound_is_an_error_beside_an_unknown_one() {
        let errors = |range: &str| {
            let source = format!("rule r {{ strings: $a = \"abc\" condition: $a in ({range}) }}");
            crate::diagnostics(&source, &crate::Context::default())
                .into_iter()
                .filter(|d| d.severity == opentide_core::Severity::Error)
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        for out in [
            "filesize..-1",
            "filesize..(0-5)",
            "(0-5)..filesize",
            "-2..-1",
        ] {
            assert_eq!(errors(out), [codes::YARA_NUMBER_OUT_OF_RANGE], "{out}");
        }
        for fine in ["filesize..0", "0..filesize", "filesize..filesize"] {
            assert!(errors(fine).is_empty(), "{fine}");
        }
    }

    /// A percentage out of range, literal or computed, is an error in every
    /// context; 0, which only YARA-X compiles, where the engine is libyara.
    #[test]
    fn a_percentage_is_held_to_its_range_whether_written_or_computed() {
        let found = |quantifier: &str, ctx: &crate::Context| {
            let source = format!(
                "rule r {{ strings: $a = \"abc\" $b = \"abd\" condition: {quantifier}% of them }}"
            );
            crate::diagnostics(&source, ctx)
                .into_iter()
                .filter(|d| d.severity == opentide_core::Severity::Error)
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        let libyara = [crate::Dialect::Harfanglab, crate::Dialect::Bitdefender]
            .map(crate::Context::for_profile);
        for ctx in libyara.iter().chain([&crate::Context::default()]) {
            for out in [
                "101",
                "(50+100)",
                "(0-1)",
                "(1<<7)",
                "(~0)",
                "0xFFFFFFFFFFFFFFFF",
            ] {
                assert_eq!(found(out, ctx), [codes::YARA_NUMBER_OUT_OF_RANGE], "{out}");
            }
            for within in ["1", "100", "(50+50)", "(filesize)", "(filesize+200)"] {
                assert!(found(within, ctx).is_empty(), "{within}");
            }
        }
        for zero in ["0", "(50-50)"] {
            assert!(found(zero, &crate::Context::default()).is_empty(), "{zero}");
            for ctx in &libyara {
                assert_eq!(found(zero, ctx), [codes::YARA_X_ONLY_SYNTAX], "{zero}");
            }
        }
    }

    #[test]
    fn yara_x_only_syntax_names_the_engines_that_refuse_it() {
        let source = "rule r { condition: with x = 1 : (x == 1) }";
        let message = |ctx: &crate::Context| {
            crate::diagnostics(source, ctx)
                .into_iter()
                .filter(|d| d.code == codes::YARA_X_ONLY_SYNTAX)
                .map(|d| d.message)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            message(&crate::Context::for_profile(Dialect::Harfanglab)),
            [
                "The `with` statement is YARA-X syntax, which HarfangLab's agents refuse: they run YARA 4.5, 4.3 or 4.2"
            ]
        );
        assert_eq!(
            message(&crate::Context::for_profile(Dialect::Bitdefender)),
            [
                "The `with` statement is YARA-X syntax, which Bitdefender refuses: its engine is libyara"
            ]
        );
        assert_eq!(
            message(&crate::Context {
                profile: None,
                yara_x_syntax: crate::YaraXSyntax::Refused,
            }),
            ["The `with` statement is YARA-X syntax, which this context refuses"]
        );
    }

    #[test]
    fn a_finding_about_an_expression_holds_the_parentheses_it_starts_in() {
        let ctx = crate::Context {
            profile: None,
            yara_x_syntax: crate::YaraXSyntax::Refused,
        };
        for (condition, text, fragment) in PARENTHESISED_OPERANDS {
            let source = format!(
                "import \"pe\" rule r {{ strings: $a = \"abcdefgh\" condition: $a and {condition} }}"
            );
            let shown: Vec<String> = crate::diagnostics(&source, &ctx)
                .iter()
                .filter(|d| d.message.contains(fragment))
                .map(|d| {
                    let (start, end) = (d.range.start.character, d.range.end.character);
                    source
                        .get(start as usize..end as usize)
                        .unwrap_or_default()
                        .to_string()
                })
                .collect();
            assert_eq!(shown, [text], "{condition}");
        }
    }

    /// A rule of n strings, used by name, by a set of names and by `them`,
    /// looks at a number of strings that grows with n: a scan of the rule's
    /// strings per definition and per use made 16,000 strings take seconds.
    /// A work count, not a clock (the rule of #1459).
    #[test]
    fn a_rule_of_many_strings_looks_at_each_about_once() {
        let rule = |n: usize, condition: &dyn Fn(&[String]) -> String| {
            let names: Vec<String> = (0..n).map(|i| format!("$s{i}")).collect();
            let strings: Vec<String> = names.iter().map(|s| format!("{s} = \"x{s}\"")).collect();
            format!(
                "rule r {{ strings: {} condition: {} }}",
                strings.join(" "),
                condition(&names)
            )
        };
        type Condition<'a> = &'a dyn Fn(&[String]) -> String;
        let conditions: [(&str, Condition); 3] = [
            ("`any of them`", &|_| "any of them".to_string()),
            ("each by name", &|names| names.join(" and ")),
            ("a set of names", &|names| {
                format!("all of ({})", names.join(", "))
            }),
        ];
        // Anonymous strings, which the index leaves out.
        let anonymous = |n: usize| {
            let strings = vec!["$ = \"x\""; n].join(" ");
            let source = format!("rule r {{ strings: {strings} condition: any of them }}");
            let before = STRINGS_VISITED.get();
            let _ = crate::diagnostics(&source, &crate::Context::default());
            STRINGS_VISITED.get() - before
        };
        let (small, large) = (anonymous(1_000), anonymous(2_000));
        assert!(
            large * 10 <= small * 21,
            "anonymous: {small} strings looked at for 1,000, {large} for 2,000"
        );
        for (name, condition) in conditions {
            let visited = |n: usize| {
                let source = rule(n, condition);
                let before = STRINGS_VISITED.get();
                let _ = crate::diagnostics(&source, &crate::Context::default());
                STRINGS_VISITED.get() - before
            };
            let (small, large) = (visited(1_000), visited(2_000));
            assert!(
                large * 10 <= small * 21,
                "{name}: {small} strings looked at for 1,000, {large} for 2,000"
            );
        }
    }

    /// Each arithmetic node is folded once, however deep it nests: the
    /// checker folds at every level, and folding read the whole subtree
    /// each time (a 4 KB condition took 1.6 s).
    #[test]
    fn a_nested_expression_is_folded_once_per_node() {
        let depth = 100;
        let condition = format!("{}1{} == 1", "(".repeat(depth), " + 1 - 1)".repeat(depth));
        let source = format!("rule a {{ condition: {condition} }}");
        let before = COMPUTES.get();
        let diagnostics = crate::diagnostics(&source, &crate::Context::default());
        let folds = COMPUTES.get() - before;
        // One `1` and one `+ 1 - 1` (an add, a sub, two literals) per level,
        // and the `== 1`.
        assert!(folds <= 4 * depth + 4, "{folds} folds");
        assert!(
            diagnostics
                .iter()
                .all(|d| d.severity != opentide_core::Severity::Error),
            "{diagnostics:?}"
        );
    }

    #[test]
    fn engine_versions_compare_as_numbers() {
        assert!(predates((4, 2), (4, 3)));
        assert!(predates((4, 3), (4, 5)));
        assert!(predates((3, 11), (4, 3)));
        assert!(!predates((4, 3), (4, 3)));
        assert!(!predates((4, 5), (4, 3)));
        assert!(!predates((5, 0), (4, 5)));
    }

    /// `yara_engine_version` names the agents whose engine predates the
    /// feature: all of them, or those of an agent range that run the older one.
    #[test]
    fn the_agents_lacking_a_feature_are_named() {
        let hl = &Catalog::cached().profiles["harfanglab"];
        assert_eq!(
            lacking_agents("HarfangLab", hl, (4, 3)),
            "HarfangLab agents older than 3.7 that run YARA 4.2 do not load the rule"
        );
        assert_eq!(
            lacking_agents("HarfangLab", hl, (4, 5)),
            "HarfangLab agents older than 3.7 run YARA 4.3 or 4.2 and do not load the rule"
        );
        let profile = |agents: &str| {
            toml::from_str::<ProfileData>(&format!(
                "yara_x_syntax = \"refused\"\nascii_only = false\nconfirmed_modules = []\n\
                 recommended_meta = []\nengines = [\"4.2\", \"4.5\", \"4.3\"]\n\
                 engine_agents = {{ {agents} }}\n"
            ))
            .expect("profile")
        };
        // Newest first, whatever the order recorded.
        let two = profile("\"4.5\" = \"2\", \"4.3\" = \"1\", \"4.2\" = \"1\"");
        assert_eq!(
            lacking_agents("P", &two, (4, 5)),
            "P agents 1 run YARA 4.3 or 4.2 and do not load the rule"
        );
        let each = profile("\"4.5\" = \"3\", \"4.3\" = \"2\", \"4.2\" = \"1\"");
        assert_eq!(
            lacking_agents("P", &each, (4, 5)),
            "P agents 2 or 1 run YARA 4.3 or 4.2 and do not load the rule"
        );
        // An engine with no agents recorded: its version alone.
        let none = profile("\"4.5\" = \"2\"");
        assert_eq!(
            lacking_agents("P", &none, (4, 5)),
            "P agents on YARA 4.3 or 4.2 do not load the rule"
        );
    }

    /// The tables of what YARA added after 4.2 name modules and members the
    /// catalogue has, each with the version that added it.
    #[test]
    fn what_yara_added_after_4_2_is_catalogued() {
        let catalog = Catalog::cached();
        assert_eq!(MODULES_SINCE, [("string", (4, 3))]);
        for (module, _) in MODULES_SINCE {
            assert!(catalog.known_modules.contains(*module), "{module}");
        }
        for (member, since) in MEMBERS_SINCE {
            let (module, path) = member.split_once('.').expect("module.path");
            assert!(catalog.member(module, path).is_some(), "{member}");
            assert_eq!(member_since(module, path), Some(*since), "{member}");
        }
        assert_eq!(MEMBERS_SINCE.len(), 10);
        // None is under another, so a use warns once.
        for (a, _) in MEMBERS_SINCE {
            for (b, _) in MEMBERS_SINCE {
                assert!(
                    a == b || !b.starts_with(&format!("{a}.")) && !b.starts_with(&format!("{a}[")),
                    "{b} is under {a}"
                );
            }
        }
        assert_eq!(member_since("pe", "import_rva"), Some((4, 3)));
        assert_eq!(member_since("pe", "imphash"), None);
        assert_eq!(member_since("math", "pe.import_rva"), None);
        assert_eq!(member_since("pex", "import_rva"), None);
        assert_eq!(module_since("string"), Some((4, 3)));
        assert_eq!(module_since("pe"), None);
    }

    #[test]
    fn unescaped_lengths() {
        assert_eq!(unescaped_len("\"abc\""), 3);
        assert_eq!(unescaped_len("\"a\\x09b\""), 3);
        assert_eq!(unescaped_len("\"a\\\"b\""), 3);
    }

    /// The byte loop `escaped_len` replaced (#2927).
    fn old_escaped_len(bytes: &[u8]) -> usize {
        let (mut i, mut n) = (0, 0);
        while i < bytes.len() {
            if bytes[i] == b'\\' {
                i += if bytes.get(i + 1) == Some(&b'x') {
                    4
                } else {
                    2
                };
            } else {
                i += 1;
            }
            n += 1;
        }
        n
    }

    /// Every body of up to six bytes from an alphabet of a backslash, `x`,
    /// hex digits, a quote and the bytes of `é` counts as it did.
    #[test]
    fn the_proved_count_is_the_old_one() {
        let alphabet = [b'\\', b'x', b'0', b'f', b'"', b'n', 0xC3, 0xA9];
        let mut bodies = vec![Vec::new()];
        let mut level = bodies.clone();
        for _ in 0..6 {
            level = level
                .iter()
                .flat_map(|b: &Vec<u8>| {
                    alphabet.iter().map(move |c| {
                        let mut longer = b.clone();
                        longer.push(*c);
                        longer
                    })
                })
                .collect();
            bodies.extend(level.iter().cloned());
        }
        assert_eq!(bodies.len(), (0..=6).map(|n| 8_usize.pow(n)).sum::<usize>());
        for body in &bodies {
            assert_eq!(escaped_len(body), old_escaped_len(body), "{body:?}");
        }
    }

    /// What YARA's table writes counts as many bytes as the text it wrote
    /// (`lemma_yara_len_agrees` with the kernel's round trip).
    #[test]
    fn a_text_written_with_the_table_counts_its_bytes() {
        let table = yara_escapes();
        for text in ["", "abc", "a\"b\\c", "tab\tnew\nline\r", "é😀"] {
            let written = opentide_core::escape::write(&table, text);
            assert_eq!(escaped_len(written.as_bytes()), text.len(), "{written:?}");
        }
    }
}
