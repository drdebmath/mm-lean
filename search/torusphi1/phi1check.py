"""A2 and c121 in the phi = 1 torus model of Assemble/LuminousTorusPhi1.lean: the view is the
four neighbours, frames = 8 symmetries (no chirality) or 4 rotations (chirality); exhaustive over
the adversary's frame choices.  Reuses the phi = 2 checker of search/torus3 with SLOT cut to 4."""
import sys, itertools
sys.path.insert(0, '../torus3')
import a2phi2 as M
import chiral2 as CH
M.SLOT[:] = M.SLOT[:4]
def runA2(frames, Cs):
    M.RULE_FRAMES[:] = list(range(8))
    M.A2[:] = A2SAVE
    pats = {}
    return [(C, [M.check(C, R, frames, pats) for R in Cs]) for C in Cs], pats
A2SAVE = list(M.A2)
if __name__ == '__main__':
    Cs = range(4, 13)
    for nm, fr in [('all', list(range(8))), ('rot', [0, 1, 2, 3])]:
        res, pats = runA2(fr, Cs)
        for C, row in res: print('A2', nm, C, row)
        print('A2', nm, 'patterns', len(pats))
    for C, row in CH.run('c121', [0, 1, 2, 3], Cs): print('c121 rot', C, row)
