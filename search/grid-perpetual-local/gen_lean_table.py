"""Print the Lean definition `tab` of the 30-view table found_6_10.txt (codes of theorem3_thin.c:
wt 0 open / 1 side / 2 corner; rel 0 alone, 1 tower, 2.. the other robot; own, oc colours;
action (colour, move code)).  Used to write MobilityMatters/Theorems/GridPerpetualTwoColourTable.lean."""
import sys
from validate_local import load
T = load(sys.argv[1] if len(sys.argv) > 1 else 'found_6_10.txt')
print('def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)')
for (wt, rel, own, oc), (col, mv) in sorted(T.items()):
    print('  | %d, %d, %d, %d => some (%d, %d)' % (wt, rel, own, oc, col, mv))
print('  | _, _, _, _ => none')
