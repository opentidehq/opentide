#### `opentide-kql`
- **A bracketed name parses as the value of any option** ([#5512](https://github.com/opentidehq/opentide/issues/5512)), as in Microsoft's parser: `summarize hint.shufflekey=['a b'] count() by ['a b']`. Where the option names no column (`getschema kind=['csl']`) the error is now the analysis's, and says to leave out the brackets.
