"""Overrides of R* on two small rings (gap-word form, canonical words; robot r sits between
g[r-1] and g[r]).  n = 10 (N = 3) and n = 13 (N = 6)."""
GAP_OVERRIDES = {
    (1, 0, 1, 0, 1, 0, 0): [(1, -1), (4, 1)],
    (1, 1, 1, 0, 0, 0, 0): [(1, -1), (2, 1)],
    (2, 0, 2, 0, 2, 0, 0): [(1, -1), (4, 1)],
}
def rule_with_overrides(g):
    import rules
    return GAP_OVERRIDES.get(g) or rules.rule_star(g)
