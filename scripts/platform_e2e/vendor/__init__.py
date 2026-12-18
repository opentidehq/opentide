"""Independent tenant access for the platform end-to-end tier.

Each module talks straight to a vendor's API, never through opentide, so a
test can check what a deploy really left on the tenant. Every function takes
`env`, the mapping of the variables the platform's `containers/<p>/start.sh`
exported (`os.environ` works), and uses the standard library only.
"""
