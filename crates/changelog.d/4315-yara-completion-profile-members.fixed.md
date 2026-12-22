#### `opentide-yara`
- **Member completion reads the platform's profile** ([#4315](https://github.com/opentidehq/opentide/issues/4315)): `Engine::completions` passes the dialect its `Setting::platform` names to the new `assist::completions_for`, which leaves out a profile's `absent_members` and what is under them. `assist::completions` is `completions_for` with no profile.
