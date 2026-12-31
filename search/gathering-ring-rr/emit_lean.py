# Emit cert.json as the Lean term `RingRRFive.cert` (orientation 1 -> true, -1 -> false;
# moves 0 stay, 1 fwd, 2 bwd -> the children .node v stay fwd bwd).
import json, itertools
cert = json.load(open("cert.json"))
ORDERS = list(itertools.permutations(range(4)))
def b(o): return "true" if o == 1 else "false"
def em(c, ind):
    sp = "  " * ind
    if c[0] == "leaf":
        perm = ORDERS[c[1]]
        return "%s(.leaf ![%s] [%s]\n%s  [%s])" % (sp, ", ".join(map(str, perm)),
            ", ".join(map(b, c[2])), sp, ", ".join(map(b, c[3])))
    return "%s(.node %d\n%s)" % (sp, c[1], "\n".join(em(x, ind + 1) for x in c[2]))
out = "def cert : Cert :=\n" + em(cert, 1) + "\n"
open("cert.lean.txt", "w").write(out)
print(len(out), "chars")
