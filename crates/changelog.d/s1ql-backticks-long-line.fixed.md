#### `opentide-s1ql`
- **Many quoted names on one long line are read in linear time.** Each backtick read the rest of its line again, so a one-line query with thousands of them slowed down with the square of its length.
