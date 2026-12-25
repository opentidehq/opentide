//! The digests of `hash`: MD5, SHA-1, SHA-256 and SHA-512, each equal to its
//! standard as `opentide_semantics::digest` has it (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::digest as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::*;
use opentide_semantics::words::Algorithm;

use crate::write::hex;

/// The state of MD5.
type State4 = (u32, u32, u32, u32);
/// The state of SHA-1.
type State5 = (u32, u32, u32, u32, u32);
/// The state of SHA-256.
type State8 = (u32, u32, u32, u32, u32, u32, u32, u32);
/// The state of SHA-512.
type Wide8 = (u64, u64, u64, u64, u64, u64, u64, u64);

/// A sum without what is past 32 bits.
#[verus_spec(r =>
    ensures
        r == formal::plus(x, y),
)]
fn plus(x: u32, y: u32) -> u32 {
    x.wrapping_add(y)
}

/// A sum without what is past 64 bits.
#[verus_spec(r =>
    ensures
        r == formal::plus_wide(x, y),
)]
fn plus_wide(x: u64, y: u64) -> u64 {
    x.wrapping_add(y)
}

/// The bits turned to the left.
#[verus_spec(r =>
    requires
        0 < n < 32,
    ensures
        r == formal::left(x, n),
)]
#[expect(
    clippy::manual_rotate,
    reason = "Verus has no specification of a rotation"
)]
fn left(x: u32, n: u32) -> u32 {
    (x << n) | (x >> (32 - n))
}

/// The bits turned to the right.
#[verus_spec(r =>
    requires
        0 < n < 32,
    ensures
        r == formal::right(x, n),
)]
#[expect(
    clippy::manual_rotate,
    reason = "Verus has no specification of a rotation"
)]
fn right(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32 - n))
}

/// The bits of a wide word turned to the right.
#[verus_spec(r =>
    requires
        0 < n < 64,
    ensures
        r == formal::right_wide(x, n),
)]
#[expect(
    clippy::manual_rotate,
    reason = "Verus has no specification of a rotation"
)]
fn right_wide(x: u64, n: u64) -> u64 {
    (x >> n) | (x << (64 - n))
}

/// The number four bytes write, the first the highest.
#[verus_spec(r =>
    requires
        at + 4 <= s@.len() <= usize::MAX,
    ensures
        r == formal::word(s@, at as int),
)]
fn word(s: &[u8], at: usize) -> u32 {
    (u32::from(s[at]) << 24)
        | (u32::from(s[at + 1]) << 16)
        | (u32::from(s[at + 2]) << 8)
        | u32::from(s[at + 3])
}

/// The number four bytes write, the first the lowest.
#[verus_spec(r =>
    requires
        at + 4 <= s@.len() <= usize::MAX,
    ensures
        r == formal::word_low_first(s@, at as int),
)]
fn word_low_first(s: &[u8], at: usize) -> u32 {
    u32::from(s[at])
        | (u32::from(s[at + 1]) << 8)
        | (u32::from(s[at + 2]) << 16)
        | (u32::from(s[at + 3]) << 24)
}

/// The number eight bytes write, the first the highest.
#[verus_spec(r =>
    requires
        at + 8 <= s@.len() <= usize::MAX,
    ensures
        r == formal::wide(s@, at as int),
)]
fn wide(s: &[u8], at: usize) -> u64 {
    (u64::from(word(s, at)) << 32) | u64::from(word(s, at + 4))
}

/// The bytes of a word after some others, the highest first.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + bytes(x),
)]
fn put(out: &mut Vec<u8>, x: u32) {
    out.push((x >> 24) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push((x & 0xff) as u8);
    proof! { assert(out@ =~= old(out)@ + bytes(x)); }
}

/// The same, the lowest first.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + bytes_low_first(x),
)]
fn put_low_first(out: &mut Vec<u8>, x: u32) {
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push((x >> 24) as u8);
    proof! { assert(out@ =~= old(out)@ + bytes_low_first(x)); }
}

/// The bytes of a wide word, the highest first.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + bytes_wide(x),
)]
fn put_wide(out: &mut Vec<u8>, x: u64) {
    put(out, (x >> 32) as u32);
    put(out, (x & 0xffff_ffff) as u32);
    proof! { assert(out@ =~= old(out)@ + bytes_wide(x)); }
}

/// The bytes, 0x80, and zeros up to the place of the length.
#[verus_spec(r =>
    requires
        block == 64 && rest == 8 || block == 128 && rest == 16,
    ensures
        r@ == filled(s@, block as nat, rest as nat),
        (r@.len() + rest) % (block as int) == 0,
)]
fn fill(s: &[u8], block: usize, rest: usize) -> Vec<u8> {
    let over = s.len() % block;
    let zeros = if over + 1 + rest <= block {
        block - rest - 1 - over
    } else {
        2 * block - rest - 1 - over
    };
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(s);
    out.push(0x80);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= zeros < 256,
            out@ == s@.push(0x80) + Seq::new(i as nat, |i: int| 0u8),
        decreases zeros - i,
    ))]
    while i < zeros {
        out.push(0);
        i += 1;
        proof! { assert(out@ =~= s@.push(0x80) + Seq::new(i as nat, |i: int| 0u8)); }
    }
    proof! {
        assert(zeros == formal::zeros(s@.len(), block as nat, rest as nat));
        if block == 64 {
            assert((s@.len() + 1 + zeros + 8) % 64 == 0);
        } else {
            assert((s@.len() + 1 + zeros + 16) % 128 == 0);
        }
    }
    out
}

/// The number of bits.
#[verus_spec(r =>
    ensures
        r == bits(s@),
)]
fn bits_of(s: &[u8]) -> u64 {
    #[expect(clippy::cast_possible_truncation, reason = "the rest is below 2^64")]
    let r = ((s.len() as u128 * 8) % 0x1_0000_0000_0000_0000) as u64;
    r
}

/// MD5's table T.
#[verus_spec(r =>
    ensures
        r@ == sines(),
)]
fn sine_table() -> [u32; 64] {
    let r = [
        0xd76a_a478u32,
        0xe8c7_b756u32,
        0x2420_70dbu32,
        0xc1bd_ceeeu32,
        0xf57c_0fafu32,
        0x4787_c62au32,
        0xa830_4613u32,
        0xfd46_9501u32,
        0x6980_98d8u32,
        0x8b44_f7afu32,
        0xffff_5bb1u32,
        0x895c_d7beu32,
        0x6b90_1122u32,
        0xfd98_7193u32,
        0xa679_438eu32,
        0x49b4_0821u32,
        0xf61e_2562u32,
        0xc040_b340u32,
        0x265e_5a51u32,
        0xe9b6_c7aau32,
        0xd62f_105du32,
        0x0244_1453u32,
        0xd8a1_e681u32,
        0xe7d3_fbc8u32,
        0x21e1_cde6u32,
        0xc337_07d6u32,
        0xf4d5_0d87u32,
        0x455a_14edu32,
        0xa9e3_e905u32,
        0xfcef_a3f8u32,
        0x676f_02d9u32,
        0x8d2a_4c8au32,
        0xfffa_3942u32,
        0x8771_f681u32,
        0x6d9d_6122u32,
        0xfde5_380cu32,
        0xa4be_ea44u32,
        0x4bde_cfa9u32,
        0xf6bb_4b60u32,
        0xbebf_bc70u32,
        0x289b_7ec6u32,
        0xeaa1_27fau32,
        0xd4ef_3085u32,
        0x0488_1d05u32,
        0xd9d4_d039u32,
        0xe6db_99e5u32,
        0x1fa2_7cf8u32,
        0xc4ac_5665u32,
        0xf429_2244u32,
        0x432a_ff97u32,
        0xab94_23a7u32,
        0xfc93_a039u32,
        0x655b_59c3u32,
        0x8f0c_cc92u32,
        0xffef_f47du32,
        0x8584_5dd1u32,
        0x6fa8_7e4fu32,
        0xfe2c_e6e0u32,
        0xa301_4314u32,
        0x4e08_11a1u32,
        0xf753_7e82u32,
        0xbd3a_f235u32,
        0x2ad7_d2bbu32,
        0xeb86_d391u32,
    ];
    proof! {
        reveal(sines);
        assert(r@ =~= sines());
    }
    r
}

/// How far MD5 rotates.
#[verus_spec(r =>
    ensures
        r@ == turns(),
        forall|i: int| 0 <= i < 16 ==> 0 < #[trigger] r@[i] < 32,
)]
fn turn_table() -> [u32; 16] {
    let r = [
        7u32, 12u32, 17u32, 22u32, 5u32, 9u32, 14u32, 20u32, 4u32, 11u32, 16u32, 23u32, 6u32,
        10u32, 15u32, 21u32,
    ];
    proof! {
        reveal(turns);
        assert(r@ =~= turns());
    }
    r
}

/// One step of MD5.
#[verus_spec(r =>
    requires
        t < 64,
        k == sines()[t as int],
        by == turns()[(t as int / 16) * 4 + t as int % 4],
        0 < by < 32,
    ensures
        r == formal::step_md5(h, x, t as nat),
)]
#[expect(clippy::many_single_char_names, reason = "the names of the standard")]
fn step_md5(h: State4, x: u32, t: usize, k: u32, by: u32) -> State4 {
    proof! { reveal(formal::step_md5); }
    let (a, b, c, d) = h;
    let f = if t < 16 {
        (b & c) | (!b & d)
    } else if t < 32 {
        (b & d) | (c & !d)
    } else if t < 48 {
        b ^ c ^ d
    } else {
        c ^ (b | !d)
    };
    (d, plus(b, left(plus(plus(plus(a, f), x), k), by)), b, c)
}

/// The state after one block more.
#[verus_spec(r =>
    requires
        at + 64 <= s@.len() <= usize::MAX,
        k@ == sines(),
        by@ == turns(),
        forall|i: int| 0 <= i < 16 ==> 0 < #[trigger] by@[i] < 32,
    ensures
        r == steps_md5(h, s@, at as int, 64),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn block_md5(h: State4, s: &[u8], at: usize, k: &[u32; 64], by: &[u32; 16]) -> State4 {
    let mut v = h;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= 64,
            at + 64 <= s@.len() <= usize::MAX,
            k@ == sines(),
            by@ == turns(),
            forall|i: int| 0 <= i < 16 ==> 0 < #[trigger] by@[i] < 32,
            v == steps_md5(h, s@, at as int, t as nat),
        decreases 64 - t,
    ))]
    while t < 64 {
        let from = if t < 16 {
            t
        } else if t < 32 {
            (5 * t + 1) % 16
        } else if t < 48 {
            (3 * t + 5) % 16
        } else {
            (7 * t) % 16
        };
        v = step_md5(
            v,
            word_low_first(s, at + 4 * from),
            t,
            k[t],
            by[(t / 16) * 4 + t % 4],
        );
        t += 1;
    }
    v
}

/// The digest of MD5.
#[verus_spec(r =>
    ensures
        r@ == formal::md5(s@),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn md5(s: &[u8]) -> Vec<u8> {
    let mut p = fill(s, 64, 8);
    let n = bits_of(s);
    proof_decl! { let ghost before = p@; }
    let (low, high) = ((n & 0xffff_ffff) as u32, (n >> 32) as u32);
    put_low_first(&mut p, low);
    put_low_first(&mut p, high);
    proof! { assert(p@ =~= before + bytes_wide(n).reverse()); }
    let (k, by) = (sine_table(), turn_table());
    let mut h: State4 = (0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476);
    let size = p.len();
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size == p@.len(),
            at % 64 == 0,
            p@.len() % 64 == 0,
            k@ == sines(),
            by@ == turns(),
            forall|i: int| 0 <= i < 16 ==> 0 < #[trigger] by@[i] < 32,
            h == blocks_md5(p@, (at / 64) as nat),
        decreases size - at,
    ))]
    while at < size {
        let r = block_md5(h, p.as_slice(), at, &k, &by);
        proof! { assert(64 * ((at + 64) / 64 - 1) == at); }
        h = (
            plus(h.0, r.0),
            plus(h.1, r.1),
            plus(h.2, r.2),
            plus(h.3, r.3),
        );
        at += 64;
    }
    let mut out: Vec<u8> = Vec::new();
    put_low_first(&mut out, h.0);
    put_low_first(&mut out, h.1);
    put_low_first(&mut out, h.2);
    put_low_first(&mut out, h.3);
    proof! { assert(out@ =~= formal::md5(s@)); }
    out
}

/// One step of SHA-1.
#[verus_spec(r =>
    ensures
        r == formal::step_sha1(v, w, t as nat),
)]
#[expect(clippy::many_single_char_names, reason = "the names of the standard")]
fn step_sha1(v: State5, w: u32, t: usize) -> State5 {
    proof! { reveal(formal::step_sha1); }
    let (a, b, c, d, e) = v;
    let (f, k): (u32, u32) = if t < 20 {
        ((b & c) ^ (!b & d), 0x5a82_7999)
    } else if t < 40 {
        (b ^ c ^ d, 0x6ed9_eba1)
    } else if t < 60 {
        ((b & c) ^ (b & d) ^ (c & d), 0x8f1b_bcdc)
    } else {
        (b ^ c ^ d, 0xca62_c1d6)
    };
    (
        plus(plus(plus(plus(left(a, 5), f), e), k), w),
        a,
        left(b, 30),
        c,
        d,
    )
}

/// The state after the steps over one block.
#[verus_spec(r =>
    requires
        at + 64 <= s@.len() <= usize::MAX,
    ensures
        r == steps_sha1(h, s@, at as int, 80),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn block_sha1(h: State5, s: &[u8], at: usize) -> State5 {
    let mut w = [0u32; 80];
    let mut v = h;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= 80,
            at + 64 <= s@.len() <= usize::MAX,
            forall|i: int| 0 <= i < t ==> #[trigger] w@[i] == scheduled_sha1(s@, at as int, i),
            v == steps_sha1(h, s@, at as int, t as nat),
        decreases 80 - t,
    ))]
    while t < 80 {
        let x = if t < 16 {
            word(s, at + 4 * t)
        } else {
            left(w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16], 1)
        };
        proof! { reveal_with_fuel(scheduled_sha1, 2); }
        w[t] = x;
        v = step_sha1(v, x, t);
        t += 1;
    }
    v
}

/// The digest of SHA-1.
#[verus_spec(r =>
    ensures
        r@ == formal::sha1(s@),
)]
fn sha1(s: &[u8]) -> Vec<u8> {
    let mut p = fill(s, 64, 8);
    put_wide(&mut p, bits_of(s));
    let mut h: State5 = (
        0x6745_2301,
        0xefcd_ab89,
        0x98ba_dcfe,
        0x1032_5476,
        0xc3d2_e1f0,
    );
    let size = p.len();
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size == p@.len(),
            at % 64 == 0,
            p@.len() % 64 == 0,
            h == blocks_sha1(p@, (at / 64) as nat),
        decreases size - at,
    ))]
    while at < size {
        let r = block_sha1(h, p.as_slice(), at);
        proof! { assert(64 * ((at + 64) / 64 - 1) == at); }
        h = (
            plus(h.0, r.0),
            plus(h.1, r.1),
            plus(h.2, r.2),
            plus(h.3, r.3),
            plus(h.4, r.4),
        );
        at += 64;
    }
    let mut out: Vec<u8> = Vec::new();
    put(&mut out, h.0);
    put(&mut out, h.1);
    put(&mut out, h.2);
    put(&mut out, h.3);
    put(&mut out, h.4);
    proof! { assert(out@ =~= formal::sha1(s@)); }
    out
}

/// SHA-256's constants.
#[verus_spec(r =>
    ensures
        r@ == cubes_sha256(),
)]
fn table_sha256() -> [u32; 64] {
    let r = [
        0x428a_2f98u32,
        0x7137_4491u32,
        0xb5c0_fbcfu32,
        0xe9b5_dba5u32,
        0x3956_c25bu32,
        0x59f1_11f1u32,
        0x923f_82a4u32,
        0xab1c_5ed5u32,
        0xd807_aa98u32,
        0x1283_5b01u32,
        0x2431_85beu32,
        0x550c_7dc3u32,
        0x72be_5d74u32,
        0x80de_b1feu32,
        0x9bdc_06a7u32,
        0xc19b_f174u32,
        0xe49b_69c1u32,
        0xefbe_4786u32,
        0x0fc1_9dc6u32,
        0x240c_a1ccu32,
        0x2de9_2c6fu32,
        0x4a74_84aau32,
        0x5cb0_a9dcu32,
        0x76f9_88dau32,
        0x983e_5152u32,
        0xa831_c66du32,
        0xb003_27c8u32,
        0xbf59_7fc7u32,
        0xc6e0_0bf3u32,
        0xd5a7_9147u32,
        0x06ca_6351u32,
        0x1429_2967u32,
        0x27b7_0a85u32,
        0x2e1b_2138u32,
        0x4d2c_6dfcu32,
        0x5338_0d13u32,
        0x650a_7354u32,
        0x766a_0abbu32,
        0x81c2_c92eu32,
        0x9272_2c85u32,
        0xa2bf_e8a1u32,
        0xa81a_664bu32,
        0xc24b_8b70u32,
        0xc76c_51a3u32,
        0xd192_e819u32,
        0xd699_0624u32,
        0xf40e_3585u32,
        0x106a_a070u32,
        0x19a4_c116u32,
        0x1e37_6c08u32,
        0x2748_774cu32,
        0x34b0_bcb5u32,
        0x391c_0cb3u32,
        0x4ed8_aa4au32,
        0x5b9c_ca4fu32,
        0x682e_6ff3u32,
        0x748f_82eeu32,
        0x78a5_636fu32,
        0x84c8_7814u32,
        0x8cc7_0208u32,
        0x90be_fffau32,
        0xa450_6cebu32,
        0xbef9_a3f7u32,
        0xc671_78f2u32,
    ];
    proof! {
        reveal(cubes_sha256);
        assert(r@ =~= cubes_sha256());
    }
    r
}

/// One step of SHA-256.
#[verus_spec(r =>
    ensures
        r == formal::step_sha256(v, w, k),
)]
#[expect(clippy::many_single_char_names, reason = "the names of the standard")]
fn step_sha256(v: State8, w: u32, k: u32) -> State8 {
    proof! { reveal(formal::step_sha256); }
    let (a, b, c, d, e, f, g, h) = v;
    let one = right(e, 6) ^ right(e, 11) ^ right(e, 25);
    let ch = (e & f) ^ (!e & g);
    let t1 = plus(plus(plus(plus(h, one), ch), k), w);
    let zero = right(a, 2) ^ right(a, 13) ^ right(a, 22);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    (plus(t1, plus(zero, maj)), a, b, c, plus(d, t1), e, f, g)
}

/// The state after the steps over one block.
#[verus_spec(r =>
    requires
        at + 64 <= s@.len() <= usize::MAX,
        k@ == cubes_sha256(),
    ensures
        r == steps_sha256(h, s@, at as int, 64),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn block_sha256(h: State8, s: &[u8], at: usize, k: &[u32; 64]) -> State8 {
    let mut w = [0u32; 64];
    let mut v = h;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= 64,
            at + 64 <= s@.len() <= usize::MAX,
            k@ == cubes_sha256(),
            forall|i: int| 0 <= i < t ==> #[trigger] w@[i] == scheduled_sha256(s@, at as int, i),
            v == steps_sha256(h, s@, at as int, t as nat),
        decreases 64 - t,
    ))]
    while t < 64 {
        let x = if t < 16 {
            word(s, at + 4 * t)
        } else {
            let (x, y) = (w[t - 2], w[t - 15]);
            let one = right(x, 17) ^ right(x, 19) ^ (x >> 10);
            let zero = right(y, 7) ^ right(y, 18) ^ (y >> 3);
            plus(plus(plus(one, w[t - 7]), zero), w[t - 16])
        };
        proof! { reveal_with_fuel(scheduled_sha256, 2); }
        w[t] = x;
        v = step_sha256(v, x, k[t]);
        t += 1;
    }
    v
}

/// The digest of SHA-256.
#[verus_spec(r =>
    ensures
        r@ == formal::sha256(s@),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn sha256(s: &[u8]) -> Vec<u8> {
    let mut p = fill(s, 64, 8);
    put_wide(&mut p, bits_of(s));
    let k = table_sha256();
    let mut h: State8 = (
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    );
    let size = p.len();
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size == p@.len(),
            at % 64 == 0,
            p@.len() % 64 == 0,
            k@ == cubes_sha256(),
            h == blocks_sha256(p@, (at / 64) as nat),
        decreases size - at,
    ))]
    while at < size {
        let r = block_sha256(h, p.as_slice(), at, &k);
        proof! { assert(64 * ((at + 64) / 64 - 1) == at); }
        h = (
            plus(h.0, r.0),
            plus(h.1, r.1),
            plus(h.2, r.2),
            plus(h.3, r.3),
            plus(h.4, r.4),
            plus(h.5, r.5),
            plus(h.6, r.6),
            plus(h.7, r.7),
        );
        at += 64;
    }
    let mut out: Vec<u8> = Vec::new();
    put(&mut out, h.0);
    put(&mut out, h.1);
    put(&mut out, h.2);
    put(&mut out, h.3);
    put(&mut out, h.4);
    put(&mut out, h.5);
    put(&mut out, h.6);
    put(&mut out, h.7);
    proof! { assert(out@ =~= formal::sha256(s@)); }
    out
}

/// SHA-512's constants.
#[verus_spec(r =>
    ensures
        r@ == cubes_sha512(),
)]
fn table_sha512() -> [u64; 80] {
    let r = [
        0x428a_2f98_d728_ae22u64,
        0x7137_4491_23ef_65cdu64,
        0xb5c0_fbcf_ec4d_3b2fu64,
        0xe9b5_dba5_8189_dbbcu64,
        0x3956_c25b_f348_b538u64,
        0x59f1_11f1_b605_d019u64,
        0x923f_82a4_af19_4f9bu64,
        0xab1c_5ed5_da6d_8118u64,
        0xd807_aa98_a303_0242u64,
        0x1283_5b01_4570_6fbeu64,
        0x2431_85be_4ee4_b28cu64,
        0x550c_7dc3_d5ff_b4e2u64,
        0x72be_5d74_f27b_896fu64,
        0x80de_b1fe_3b16_96b1u64,
        0x9bdc_06a7_25c7_1235u64,
        0xc19b_f174_cf69_2694u64,
        0xe49b_69c1_9ef1_4ad2u64,
        0xefbe_4786_384f_25e3u64,
        0x0fc1_9dc6_8b8c_d5b5u64,
        0x240c_a1cc_77ac_9c65u64,
        0x2de9_2c6f_592b_0275u64,
        0x4a74_84aa_6ea6_e483u64,
        0x5cb0_a9dc_bd41_fbd4u64,
        0x76f9_88da_8311_53b5u64,
        0x983e_5152_ee66_dfabu64,
        0xa831_c66d_2db4_3210u64,
        0xb003_27c8_98fb_213fu64,
        0xbf59_7fc7_beef_0ee4u64,
        0xc6e0_0bf3_3da8_8fc2u64,
        0xd5a7_9147_930a_a725u64,
        0x06ca_6351_e003_826fu64,
        0x1429_2967_0a0e_6e70u64,
        0x27b7_0a85_46d2_2ffcu64,
        0x2e1b_2138_5c26_c926u64,
        0x4d2c_6dfc_5ac4_2aedu64,
        0x5338_0d13_9d95_b3dfu64,
        0x650a_7354_8baf_63deu64,
        0x766a_0abb_3c77_b2a8u64,
        0x81c2_c92e_47ed_aee6u64,
        0x9272_2c85_1482_353bu64,
        0xa2bf_e8a1_4cf1_0364u64,
        0xa81a_664b_bc42_3001u64,
        0xc24b_8b70_d0f8_9791u64,
        0xc76c_51a3_0654_be30u64,
        0xd192_e819_d6ef_5218u64,
        0xd699_0624_5565_a910u64,
        0xf40e_3585_5771_202au64,
        0x106a_a070_32bb_d1b8u64,
        0x19a4_c116_b8d2_d0c8u64,
        0x1e37_6c08_5141_ab53u64,
        0x2748_774c_df8e_eb99u64,
        0x34b0_bcb5_e19b_48a8u64,
        0x391c_0cb3_c5c9_5a63u64,
        0x4ed8_aa4a_e341_8acbu64,
        0x5b9c_ca4f_7763_e373u64,
        0x682e_6ff3_d6b2_b8a3u64,
        0x748f_82ee_5def_b2fcu64,
        0x78a5_636f_4317_2f60u64,
        0x84c8_7814_a1f0_ab72u64,
        0x8cc7_0208_1a64_39ecu64,
        0x90be_fffa_2363_1e28u64,
        0xa450_6ceb_de82_bde9u64,
        0xbef9_a3f7_b2c6_7915u64,
        0xc671_78f2_e372_532bu64,
        0xca27_3ece_ea26_619cu64,
        0xd186_b8c7_21c0_c207u64,
        0xeada_7dd6_cde0_eb1eu64,
        0xf57d_4f7f_ee6e_d178u64,
        0x06f0_67aa_7217_6fbau64,
        0x0a63_7dc5_a2c8_98a6u64,
        0x113f_9804_bef9_0daeu64,
        0x1b71_0b35_131c_471bu64,
        0x28db_77f5_2304_7d84u64,
        0x32ca_ab7b_40c7_2493u64,
        0x3c9e_be0a_15c9_bebcu64,
        0x431d_67c4_9c10_0d4cu64,
        0x4cc5_d4be_cb3e_42b6u64,
        0x597f_299c_fc65_7e2au64,
        0x5fcb_6fab_3ad6_faecu64,
        0x6c44_198c_4a47_5817u64,
    ];
    proof! {
        reveal(cubes_sha512);
        assert(r@ =~= cubes_sha512());
    }
    r
}

/// One step of SHA-512.
#[verus_spec(r =>
    ensures
        r == formal::step_sha512(v, w, k),
)]
#[expect(clippy::many_single_char_names, reason = "the names of the standard")]
fn step_sha512(v: Wide8, w: u64, k: u64) -> Wide8 {
    proof! { reveal(formal::step_sha512); }
    let (a, b, c, d, e, f, g, h) = v;
    let one = right_wide(e, 14) ^ right_wide(e, 18) ^ right_wide(e, 41);
    let ch = (e & f) ^ (!e & g);
    let t1 = plus_wide(plus_wide(plus_wide(plus_wide(h, one), ch), k), w);
    let zero = right_wide(a, 28) ^ right_wide(a, 34) ^ right_wide(a, 39);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    (
        plus_wide(t1, plus_wide(zero, maj)),
        a,
        b,
        c,
        plus_wide(d, t1),
        e,
        f,
        g,
    )
}

/// The state after the steps over one block.
#[verus_spec(r =>
    requires
        at + 128 <= s@.len() <= usize::MAX,
        k@ == cubes_sha512(),
    ensures
        r == steps_sha512(h, s@, at as int, 80),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn block_sha512(h: Wide8, s: &[u8], at: usize, k: &[u64; 80]) -> Wide8 {
    let mut w = [0u64; 80];
    let mut v = h;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= 80,
            at + 128 <= s@.len() <= usize::MAX,
            k@ == cubes_sha512(),
            forall|i: int| 0 <= i < t ==> #[trigger] w@[i] == scheduled_sha512(s@, at as int, i),
            v == steps_sha512(h, s@, at as int, t as nat),
        decreases 80 - t,
    ))]
    while t < 80 {
        let x = if t < 16 {
            wide(s, at + 8 * t)
        } else {
            let (x, y) = (w[t - 2], w[t - 15]);
            let one = right_wide(x, 19) ^ right_wide(x, 61) ^ (x >> 6);
            let zero = right_wide(y, 1) ^ right_wide(y, 8) ^ (y >> 7);
            plus_wide(plus_wide(plus_wide(one, w[t - 7]), zero), w[t - 16])
        };
        proof! { reveal_with_fuel(scheduled_sha512, 2); }
        w[t] = x;
        v = step_sha512(v, x, k[t]);
        t += 1;
    }
    v
}

/// The digest of SHA-512.
#[verus_spec(r =>
    ensures
        r@ == formal::sha512(s@),
)]
#[expect(clippy::many_single_char_names, reason = "the standard names them so")]
fn sha512(s: &[u8]) -> Vec<u8> {
    let mut p = fill(s, 128, 16);
    put_wide(&mut p, 0);
    put_wide(&mut p, bits_of(s));
    let k = table_sha512();
    let mut h: Wide8 = (
        0x6a09_e667_f3bc_c908,
        0xbb67_ae85_84ca_a73b,
        0x3c6e_f372_fe94_f82b,
        0xa54f_f53a_5f1d_36f1,
        0x510e_527f_ade6_82d1,
        0x9b05_688c_2b3e_6c1f,
        0x1f83_d9ab_fb41_bd6b,
        0x5be0_cd19_137e_2179,
    );
    let size = p.len();
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size == p@.len(),
            at % 128 == 0,
            p@.len() % 128 == 0,
            k@ == cubes_sha512(),
            h == blocks_sha512(p@, (at / 128) as nat),
        decreases size - at,
    ))]
    while at < size {
        let r = block_sha512(h, p.as_slice(), at, &k);
        proof! { assert(128 * ((at + 128) / 128 - 1) == at); }
        h = (
            plus_wide(h.0, r.0),
            plus_wide(h.1, r.1),
            plus_wide(h.2, r.2),
            plus_wide(h.3, r.3),
            plus_wide(h.4, r.4),
            plus_wide(h.5, r.5),
            plus_wide(h.6, r.6),
            plus_wide(h.7, r.7),
        );
        at += 128;
    }
    let mut out: Vec<u8> = Vec::new();
    put_wide(&mut out, h.0);
    put_wide(&mut out, h.1);
    put_wide(&mut out, h.2);
    put_wide(&mut out, h.3);
    put_wide(&mut out, h.4);
    put_wide(&mut out, h.5);
    put_wide(&mut out, h.6);
    put_wide(&mut out, h.7);
    proof! { assert(out@ =~= formal::sha512(s@)); }
    out
}

/// Bytes in lower-case hexadecimal.
#[verus_spec(r =>
    ensures
        r@ == formal::hexadecimal(s@),
)]
fn hexadecimal(s: &[u8]) -> String {
    let mut out = String::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            out@ == formal::hexadecimal(s@.take(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        out.push(hex(s[i] / 16));
        out.push(hex(s[i] % 16));
        i += 1;
        proof! {
            assert(out@ =~= formal::hexadecimal(s@.take(i as int)));
        }
    }
    proof! { assert(s@.take(i as int) =~= s@); }
    out
}

verus! {

/// Where an identity stands among others: the first 64 bits of its SHA-256
/// digest, so that nobody can choose many that stand in one place.
pub(crate) closed spec fn place_of(id: opentide_semantics::value::Text) -> u64 {
    formal::wide(formal::sha256(vstd::utf8::encode_utf8(id)), 0)
}

} // verus!

/// The same.
#[verus_spec(r =>
    ensures
        r == place_of(id@),
)]
pub(crate) fn place(id: &str) -> u64 {
    let made = sha256(id.as_bytes());
    proof! { assert(made@.len() == 32); }
    wide(made.as_slice(), 0)
}

/// "The digest of a text's UTF-8 bytes, in lower-case hexadecimal."
#[verus_spec(r =>
    ensures
        r@ == formal::hash(algorithm, s@),
)]
pub fn hash(algorithm: Algorithm, s: &str) -> String {
    proof! { reveal(formal::hash); }
    let s = s.as_bytes();
    let made = match algorithm {
        Algorithm::Md5 => md5(s),
        Algorithm::Sha1 => sha1(s),
        Algorithm::Sha256 => sha256(s),
        Algorithm::Sha512 => sha512(s),
    };
    hexadecimal(made.as_slice())
}
