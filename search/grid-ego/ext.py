"""Algorithm 1 of [Nagahama2022Grid] (R1-R10) extended to every grid of the model (a, b >= 1):
two rules for the 2 x 2 grid only (R11, R12: their guards' walls occur only there), and a
designated start chosen per grid."""
import nagahama1 as N, smallgrids as S
G, W = 'G', 'W'
B = 'b'
R11 = ("R11", G, N.guard(G, {(-2,0):B, (-1,-1):B, (-1,0):B, (-1,1):B, (0,-2):B, (0,-1):B, (0,1):(W,),
        (0,2):B, (1,-1):B, (1,0):'w', (1,1):'w', (2,0):B}), G, N.D)
R12 = ("R12", W, N.guard(W, {(-2,0):B, (-1,-1):B, (-1,0):B, (-1,1):B, (0,-2):B, (0,-1):(G,), (0,1):B,
        (0,2):B, (1,-1):'w', (1,0):'w', (1,1):B, (2,0):B}), W, N.D)
N.RULES.extend([R11, R12])
def start(a, b):
    if a == 1 and b == 1: return (((0,0),G),((0,0),W))
    if b >= 3 or (b == 2 and a <= 2): return (((0,0),G),((0,1),W))
    if b == 2: return (((0,1),G),((1,1),W))
    return (((0,0),G),((1,0),W))      # one column, a >= 2
if __name__ == "__main__":
    bad = 0
    for a in range(1, 17):
        for b in range(1, 17):
            if not S.check_start(a, b, start(a, b)):
                bad += 1; print("fails", a, b)
    print("grids 1..16 x 1..16, bad:", bad)
