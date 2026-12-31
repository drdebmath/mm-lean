"""The 3-node ring, outside the source's range (n >= 4): three robots with three colours a, b, c on
the three nodes, cyclic order a -> b -> c.  A robot follows the orientation the colours define.
Checked with every crash (any robot, any round, before or after Compute) and every choice."""
import alg1, small
NEXT = {'a': 'b', 'b': 'c', 'c': 'a'}
PREV = {v: k for k, v in NEXT.items()}
def decide3(cr, Cm, C0, Cp, variant):
    nx, pv = NEXT[cr], PREV[cr]
    tow = [j for j, Cj in ((-1, Cm), (1, Cp)) if nx in Cj]
    awy = [-j for j, Cj in ((-1, Cm), (1, Cp)) if pv in Cj]
    first, second = (tow, awy) if variant == 0 else (awy, tow)
    for opt in (first, second):
        if opt: return [(cr, j) for j in opt]
    return [(cr, 0)]
if __name__ == "__main__":
    for variant in (0, 1):
        alg1.decide = lambda cr, Cm, C0, Cp, v=variant: decide3(cr, Cm, C0, Cp, v)
        print("variant", variant, small.check_start(3, ((0, 1, 2), ('a', 'b', 'c'), None)),
              "n=2:", small.check_start(2, ((0, 1, 1), ('a', 'b', 'c'), None)))
