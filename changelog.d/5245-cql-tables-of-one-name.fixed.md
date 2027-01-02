- **A CrowdStrike table that two parts of a query name is no longer guessed.** Where a saved search reads a table the query
  defines, the query reads one a saved search defines, or two `defineTable()` stages have one name, no page
  says which rows `match()` and `readFile()` read. `opentide explain query` took one of them, and now leaves that
  stage to CrowdStrike as a box. A lookup file is no longer read where the table of that name is defined later.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
