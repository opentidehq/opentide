#### `opentide-kql`
- **A KQL `union` of many tables is analysed in linear time** ([#2402](https://github.com/opentidehq/opentide/issues/2402)). The table check read the union's options again for each leg, so 4,000 legs took twelve times as long as 1,000; it reads each union's options once. The diagnostics are unchanged.
