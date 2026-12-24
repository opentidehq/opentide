- **The language server gives back the memory of past configurations**: each saved change to a
  workspace's configuration that altered the fields the editor offers (a team, a tenant or a status,
  for example) kept about 2.4 MB until the server stopped. They are freed now once no folder uses them
  ([#4795](https://github.com/opentidehq/opentide/issues/4795)).
