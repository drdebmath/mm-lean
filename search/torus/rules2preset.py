"""Convert a rule table (dict printed by search.py / tsearch, keys = representative
views in the representative's frame) to a tsearch -preset file."""
import sys, ast
rules = ast.literal_eval(open(sys.argv[1]).read() if len(sys.argv) > 1 else sys.stdin.read())
for v, (m, c) in sorted(rules.items()):
    print(' '.join(map(str, v)), -1 if m is None else m, c)
