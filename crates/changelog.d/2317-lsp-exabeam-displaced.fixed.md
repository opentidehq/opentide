#### `opentide-workspace`
- **`validate` narrowed to a displaced rule file reports `exabeam_name_duplicate`** ([opentide#2317](https://github.com/opentidehq/opentide/issues/2317)). With two rule files of one UUID, a run narrowed to the first file found nothing, though a run over every object reports the clash there. The two runs now agree.
