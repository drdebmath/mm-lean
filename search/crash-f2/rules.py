"""Rule table CAT3 (caterpillar team + pair), under design.
View key: (own colour, other colours on own node, A, B) with A <= B the two neighbour
multisets (as sorted tuples); move 'A' = towards the side holding A, 'B' = towards B, 0 = stay."""
E = ()
def T(*x): return tuple(sorted(x))
TABLE = {}
NAMES = {}
def put(c, own, A, B, nc, mv, name=''):
    A = T(*A); B = T(*B); own = T(*own)
    if A > B:
        A, B = B, A
        mv = {'A': 'B', 'B': 'A', 0: 0}[mv]
    k = (c, own, A, B)
    assert k not in TABLE or TABLE[k] == (nc, mv), (name, k, TABLE[k], (nc, mv))
    assert not (A == B and mv != 0), (name, k)
    if (nc, mv) == (c, 0) and k not in TABLE:
        NAMES[k] = name          # explicit no-op, recorded for documentation only
        return
    TABLE[k] = (nc, mv); NAMES[k] = name

# Team B: caterpillar, colours (back, mid, front): P0 (0,1,2), P1 (1,2,0), P2 (0,2,1); moves +.
put(0, [1], [], [2], 1, 0, 'P0b')        # P0: [b0,m1][f2]
put(1, [0], [], [2], 2, 'B', 'P0m')      #     mid joins front
put(2, [], [0, 1], [], 0, 0, 'P0f')
put(1, [], [], [0, 2], 0, 0, 'P1b')      # P1: [b1][m2,f0]
put(2, [0], [1], [], 2, 0, 'P1m')        #     (no-op)
put(0, [2], [1], [], 1, 'B', 'P1f')      #     front steps out
put(0, [], [], [2], 0, 'B', 'P2b')       # P2: [b0][m2][f1]; back joins mid  (= follower rule F)
put(2, [], [0], [1], 1, 0, 'P2m')
put(1, [], [2], [], 2, 0, 'P2f')
# Pair: leader 2 moves away from follower 0; follower 0 moves towards leader 2.
put(2, [], [], [0], 2, 'A', 'L')
put(0, [], [], [2], 0, 'B', 'F')

# Recovery after one crash in team B (situation numbers s1..s12 of the report).
put(0, [], [], [0, 2], 0, 'B', 's1/s7 single 0 joins the tower')
put(2, [0], [0], [], 2, 'B', 's1/s7 tower 2 steps out as leader')
put(0, [2], [0], [], 0, 0, 's1/s7 tower 0 waits (no-op)')
put(0, [0], [], [2], 0, 'B', 's7 live 0 leaves the crashed 0')
put(0, [], [0], [2], 0, 'B', 'follower passes a crashed 0')
put(1, [1], [], [0], 0, 'B', 's2 tower 1 follows')
put(0, [], [1, 1], [], 2, 'B', 's2 front becomes leader')
put(0, [], [1], [2], 0, 'B', 'follower passes a crashed 1')
put(1, [2], [], [0], 0, 0, 's3 tower 1 -> 0')
put(0, [], [1, 2], [], 2, 0, 's3/s8 single 0 -> 2')
put(2, [2], [1], [], 0, 'B', 's4 tower 2 steps out')
put(1, [], [], [2, 2], 1, 'B', 's4 single 1 joins the tower')
put(2, [], [1], [1], 0, 0, 's5 symmetric middle -> 0')
put(0, [2], [], [2], 1, 'B', 's11 live 0 steps forward as 1')
put(2, [], [0, 2], [], 1, 'B', 's11 front steps forward as 1')
put(1, [], [1], [2], 0, 'A', 'past a crashed 2: follower')
put(1, [], [1], [], 2, 'B', 'past a crashed 2: leader')
put(2, [1], [0], [], 0, 'B', 's8 tower 2 steps out as 0')
put(2, [], [], [1], 1, 'B', 's8/s9 a 2 joins a 1')
put(0, [], [1], [], 0, 0, 's8 front waits (no-op)')
put(1, [], [0], [2], 0, 0, 's9 middle -> 0')
put(1, [0], [0], [], 2, 'B', 's9 tower 1 steps out as leader')
put(0, [1], [0], [], 0, 0, 's9 tower 0 waits (no-op)')
put(1, [0], [], [1], 2, 'B', 's12 tower 1 onto the crashed front')
put(0, [1], [], [1], 0, 0, 's12 tower 0 waits (no-op)')

B_INIT = ([0, 0, 1], [0, 1, 2])

# Team A: the same pair (follower 0, leader 2), moving -, started next to team B in phase P2.
# Start: [-2: 2][-1: 0][0: 0][1: 2][2: 1]   (A leader, A follower, B back, B mid, B front)
START = ([-2, -1, 0, 1, 2], [2, 0, 0, 2, 1])
