"""FOUR robots, terminating exploration of an m x n grid under ASYNC, phi = 1, no chirality, towers.
Colours a, b, c (the inchworm trio: tail, middle, head), m (marker), e (auxiliary).
The trio sweeps column x down and up as an aligned inchworm; the marker sits at (0, x-1) on the north wall
and tells the trio, when it comes back, which side is already explored.  See proof/grid-async-terminating.md.
usage: python alg4.py H   -> sequential (strict) check on all m x n grids, 3 <= m, n <= H"""
import sys
from model import sequential

G = ((), 'X')
GM = ((), 'X', ('m',))

def rule(own, node, nb):
    N, E, S, W = nb
    # ---- inchworm (main phase): tail a, middle b, head c; forward = direction of the head
    if own == 'a' and node == ('a',) and N == ('b',) and E in GM and S in GM and W in GM:
        return ('a', 1)                                   # A1 tail joins the middle
    if own == 'b' and node == ('a', 'b') and N == ('c',) and E in GM and S in GM and W in GM:
        return ('b', 1)                                   # B1 middle joins the head
    if own == 'c' and node == ('b', 'c') and S == ('a',) and N == () and E in G and W in G:
        return ('c', 1)                                   # C1 head leaves forward
    # ---- reversal at a wall (south wall, or north wall in no marker's sight)
    if own == 'c' and node == ('b', 'c') and S == ('a',) and N == 'X' and E in G and W in G:
        return ('a', 0)                                   # R1
    if own == 'a' and node == ('a',) and N == ('a', 'b') and E in G and S in GM and W in G:
        return ('c', 0)                                   # R2
    # ---- shift at the north wall, marker west (column x >= 1 -> x+1)
    if own == 'c' and node == ('b', 'c') and S == ('a',) and N == 'X' and W == ('m',) and E == ():
        return ('e', 0)                                   # G1
    if own == 'b' and node == ('b', 'e') and S == ('a',) and N == 'X' and W == ('m',) and E == ():
        return ('b', 2)                                   # G2
    if own == 'm' and node == ('m',) and N == 'X' and E == ('e',) and S == () and W in G:
        return ('m', 2)                                   # G3
    if own == 'm' and node == ('e', 'm') and N == 'X' and E == ('b',) and S == ('a',) and W in G:
        return ('m', 2)                                   # G4 marker joins b
    if own == 'b' and node == ('b', 'm') and N == 'X' and W == ('e',) and S == () and E in G:
        return ('b', 3)                                   # G5 b steps south
    if own == 'a' and node == ('a',) and N == ('e',) and E == ('b',) and W in G and S in G:
        return ('a', 2)                                   # G6 a joins b
    if own == 'e' and node == ('e',) and N == 'X' and E == ('m',) and S == () and W in G:
        return ('m', 0)                                   # G7 e becomes the new marker
    if own == 'm' and node == ('m',) and N == 'X' and W == ('m',) and S == ('a', 'b') and E in G:
        return ('a', 0)                                   # G8 old marker becomes the tail
    if own == 'a' and node == ('a', 'b') and N == ('a',) and S == () and E in G and W in G:
        return ('c', 0)                                   # G9 tower a becomes the head
    # ---- column 0 -> column 1 (the marker sits at the NW corner, ahead of the trio)
    if own == 'b' and node == ('b', 'c') and N == ('m',) and S == ('a',) and W == 'X' and E == ():
        return ('b', 2)                                   # H1 b leaves the tower eastwards
    if own == 'a' and node == ('a',) and N == ('c',) and W == 'X' and E == () and S in G:
        return ('a', 1)                                   # H2 a climbs onto c
    if own == 'c' and node == ('a', 'c') and N == ('m',) and E == ('b',) and W == 'X' and S in G:
        return ('c', 1)                                   # H3 c climbs onto the marker
    if own == 'm' and node == ('c', 'm') and S == ('a',) and E == () and N == 'X' and W == 'X':
        return ('m', 2)                                   # H4 marker steps east
    if own == 'a' and node == ('a',) and N == ('c',) and E == ('b',) and W == 'X' and S in G:
        return ('c', 0)                                   # H5 a recolours c
    if own == 'c' and node == ('c',) and N == ('c',) and E == ('b',) and W == 'X' and S in G:
        return ('c', 2)                                   # H6 c joins b
    if own == 'c' and node == ('c',) and E == ('m',) and S == () and N == 'X' and W == 'X':
        return ('m', 0)                                   # H7 corner robot becomes the new marker
    if own == 'm' and node == ('m',) and W == ('m',) and S == ('b', 'c') and N == 'X' and E in G:
        return ('a', 0)                                   # H8 old marker becomes the tail
    return None

INIT = ((0, 0, 'm'), (1, 0, 'a'), (1, 0, 'b'), (2, 0, 'c'))

if __name__ == '__main__':
    H = int(sys.argv[1]); bad = 0; tot = 0
    for m in range(3, H + 1):
        for n in range(3, H + 1):
            st, t, info, conf, tr = sequential(rule, INIT, m, n)
            tot += 1
            if st != 'OK':
                bad += 1
                if bad < 4: print(m, n, st, t, info, conf, tr[-4:])
    print('grids', tot, 'bad', bad)
