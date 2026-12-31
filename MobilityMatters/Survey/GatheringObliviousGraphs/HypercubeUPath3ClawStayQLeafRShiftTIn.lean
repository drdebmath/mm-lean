module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GgInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HdestG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeGg
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ViewG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TwDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Flip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Inj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd4t
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Dir4Inj

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the claw leaf stays, z shifts, the apex moves inward (along a or e)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2037 (`path3_bad_clawStay_qLeaf_rShift`, `HypercubeUPath3ClawStayQLeafRShift.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`, `w = flipR y e`.  With one robot on each of `y, x, z`
in that order, `y` moves to `w` (`hC`), `x` to `x + f` (`hL`), and `z` along `a` (`hR`, the frame
swap `a f` fixes its view) to `x + b`.  The robots then form a triangle with distances `2, 3, 3`
whose apex (the far robot) is `w`, the next robot to be activated.  The apex answer `hT`: along `t ∈ {a, e}`, the coordinates common to both apex-base differences (the frame swap `a e` fixes the apex view, so the adversary picks either); the three robots then sit pairwise at distance 2, i.e. on a lone star (centre empty).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule (the apex moves inward (along a or e)) | `path3_bad_clawStay_qLeaf_rShift_tIn` | PROVED |

**Proof.**  Three robots on `y, x, z`, order `y, x, z`.  After the prefix every round is a known
query, transported by an automorphism of the subcube `y + span {a, b, e, f}` (a permutation of the
four directions followed by a translation): a leaf of a lone star moves out along the fourth
direction (`hL`), a base robot of a `2, 3, 3` triangle moves toward the apex (`hR`), the apex
moves inward (`hT`) back onto a lone star; the roles cycle with period three rounds.  For each of
the four combinations of the answers `r ∈ {a, f}` and `t ∈ {a, e}` a lasso of at most nine states
(tables `tabAA`, `tabAE`, `tabFA`, `tabFE`, checked by `decide`) gives a run in which the three
robots always stand on three distinct nodes.  The shared helpers come from
`Shared/Helpers07.lean`; the other helpers of §1-§4 are as in
`HypercubeUPath3ClawStayQLeafRShiftTStay.lean`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShiftTIn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3ClawStayQLeafRShiftTStay.lean`) -/

/-! ## 2. Nodes coded along four directions, and the frames permuting them -/

/-! ## 3. Translations: automorphisms of the subcube `y + span D` -/

/-! ## 4. Lassos of runs on the nodes coded along `a, b, e, f` -/

/-! ## 5. The codes, the canonical classes and the frames -/

/-- The code with only the fourth bit set: `nd4 y D cF` is `y` flipped along the fourth listed direction `D 3` (the direction `f`). -/
def cF : Code := ![false, false, false, true]

/-- The code with the first and second bits set: `nd4 y D cAB` is `y` flipped along the first listed direction `D 0` (the direction `a`) and the second listed direction `D 1` (the direction `b`). -/
def cAB : Code := ![true, true, false, false]

/-- The code with the second and fourth bits set: `nd4 y D cBF` is `y` flipped along the second listed direction `D 1` (the direction `b`) and the fourth listed direction `D 3` (the direction `f`). -/
def cBF : Code := ![false, true, false, true]

/-- The code with the first and third bits set: `nd4 y D cAE` is `y` flipped along the first listed direction `D 0` (the direction `a`) and the third listed direction `D 2` (the direction `e`). -/
def cAE : Code := ![true, false, true, false]

/-- The code with the third and fourth bits set: `nd4 y D cEF` is `y` flipped along the third listed direction `D 2` (the direction `e`) and the fourth listed direction `D 3` (the direction `f`). -/
def cEF : Code := ![false, false, true, true]

/-- The code with the first, third and fourth bits set: `nd4 y D cAEF` is `y` flipped along the first listed direction `D 0` (the direction `a`), the third listed direction `D 2` (the direction `e`) and the fourth listed direction `D 3` (the direction `f`). -/
def cAEF : Code := ![true, false, true, true]

/-- The code with the first, second and third bits set: `nd4 y D cABE` is `y` flipped along the first listed direction `D 0` (the direction `a`), the second listed direction `D 1` (the direction `b`) and the third listed direction `D 2` (the direction `e`). -/
def cABE : Code := ![true, true, true, false]

/-- The code with the second, third and fourth bits set: `nd4 y D cBEF` is `y` flipped along the second listed direction `D 1` (the direction `b`), the third listed direction `D 2` (the direction `e`) and the fourth listed direction `D 3` (the direction `f`). -/
def cBEF : Code := ![false, true, true, true]

/-- The canonical configurations: `0` the path `x, y, z` seen from the centre `y`, `1` the star
leaves `x, z, w` seen from `x`, `2` the triangle `x + f, z, w` seen from the base `z` (the view of
`hR`), `3` the triangle `x + f, x + b, w` seen from the apex `w` (the view of `hT`). -/
def ccT : Fin 4 → Fin 3 → Code :=
  ![![cA, cY, cB], ![cA, cB, cE], ![cAF, cB, cE], ![cAF, cAB, cE]]

/-- The canonical active node. -/
def cvT : Fin 4 → Code := ![cY, cA, cB, cE]

/-- The canonical destination (`D2` the base robot's, from `hR`; `D3` the apex's, from `hT`). -/
def cdT (D2 D3 : Code) : Fin 4 → Code := ![cE, cAF, D2, D3]

/-! ## 6. The lassos, one for each pair of answers `hR`, `hT` (suffix: `r`, then `t`) -/

/-- The identity permutation of `Fin 4`: built from the identity tables `![0, 1, 2, 3]` and its own inverse, so `pp0` sends every index `i` to itself. -/
def pp0 : Equiv.Perm (Fin 4) := pv ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)

/-- The permutation of `Fin 4` swapping the indices `0` and `3` (the directions `a` and `f`) and fixing `1` and `2`: its table is `![3, 1, 2, 0]`, which is its own inverse. -/
def pp1 : Equiv.Perm (Fin 4) := pv ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)

/-- The permutation of `Fin 4` given by the table `![3, 0, 1, 2]`, i.e. the cycle `0 ↦ 3 ↦ 2 ↦ 1 ↦ 0`; its inverse is the table `![1, 2, 3, 0]`. -/
def pp2 : Equiv.Perm (Fin 4) := pv ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)

/-- The permutation of `Fin 4` swapping the indices `0` and `2` (the directions `a` and `e`) and fixing `1` and `3`: its table is `![2, 1, 0, 3]`, which is its own inverse. -/
def pp3 : Equiv.Perm (Fin 4) := pv ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)

/-- The permutation of `Fin 4` given by the table `![2, 0, 3, 1]`, i.e. the cycle `0 ↦ 2 ↦ 3 ↦ 1 ↦ 0`; its inverse is the table `![1, 3, 0, 2]`. -/
def pp4 : Equiv.Perm (Fin 4) := pv ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)

/-- The permutation of `Fin 4` swapping the indices `2` and `3` (the directions `e` and `f`) and fixing `0` and `1`: its table is `![0, 1, 3, 2]`, which is its own inverse. -/
def pp5 : Equiv.Perm (Fin 4) := pv ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)

/-- The orbit table for the lasso with answers `r = a` and `t = a` (suffix `AA`): for each of the eight states `i`, the three robots' positions as codes along `a, b, e, f`, in robot order. The first state is `![cY, cA, cB]`, the path `y, x, z`. -/
def orbAA : Fin 8 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cAB], ![cAE, cAF, cAB], ![cAE, cF, cAB], ![cAE, cF, cB], ![cE, cF, cB]]

/-- The next-state function for the `AA` lasso: `nxAA` advances `i` to `i + 1` for `i < 7` and sends the last state `7` back to `2`, so the run cycles through states `2, …, 7`. -/
def nxAA : Fin 8 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7, 2]

/-- The active robot at each state of the `AA` lasso, in round-robin order: `acAA` cycles `0, 1, 2, 0, 1, 2, 0, 1` over the eight states. -/
def acAA : Fin 8 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1]

/-- The canonical class of each state of the `AA` lasso, an index into `ccT`, `cvT` and `cdT`: `clsAA` takes the values `0, 1, 2, 3, 1, 2, 3, 1` over the eight states. -/
def clsAA : Fin 8 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 1]

/-- The translation code for each state of the `AA` lasso, used by `actT (pmAA i) (trAA i)` to move the canonical class `clsAA i` onto `orbAA i`: `trAA` is `cY` in states `0, 1, 2, 3, 7` and `cA` in states `4, 5, 6`. -/
def trAA : Fin 8 → Code := ![cY, cY, cY, cY, cA, cA, cA, cY]

/-- The frame permutation of the four direction indices for each state of the `AA` lasso, used by `actT (pmAA i) (trAA i)`: `pmAA` is the identity `pp0` except in states `4` and `7`, where it is `pp1`, the swap of the indices `0` and `3` (the directions `a` and `f`). -/
def pmAA : Fin 8 → Equiv.Perm (Fin 4) := ![pp0, pp0, pp0, pp0, pp1, pp0, pp0, pp1]

/-- The `AA` lasso is valid: for every state `i`, the tables `orbAA`, `nxAA`, `acAA`, `clsAA`, `pmAA` and `trAA` satisfy `TabOk` against the canonical classes `ccT`, `cvT` and the destinations `cdT cAB cAE` (the base robot's answer `r = a`, giving `cAB`, and the apex's answer `t = a`, giving `cAE`). This is the `TabOk` hypothesis that `never_of` needs for this answer pair. -/
theorem tabAA : ∀ i, TabOk ccT cvT (cdT cAB cAE) orbAA nxAA acAA clsAA pmAA trAA i := by
  intro i; fin_cases i <;> decide

/-- The orbit table for the lasso with answers `r = a` and `t = e` (suffix `AE`): for each of the nine states `i`, the three robots' positions as codes along `a, b, e, f`, in robot order. The first state is `![cY, cA, cB]`, the path `y, x, z`. -/
def orbAE : Fin 9 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cAB], ![cY, cAF, cAB], ![cY, cAEF, cAB], ![cY, cAEF, cABE], ![cE, cAEF, cABE], ![cE, cAF, cABE]]

/-- The next-state function for the `AE` lasso: `nxAE` advances `i` to `i + 1` for `i < 8` and sends the last state `8` back to `3`, so the run cycles through states `3, …, 8`. -/
def nxAE : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 3]

/-- The active robot at each state of the `AE` lasso, in round-robin order: `acAE` cycles `0, 1, 2` over the nine states, starting with `0` in state `0`. -/
def acAE : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- The canonical class of each state of the `AE` lasso, an index into `ccT`, `cvT` and `cdT`:
`clsAE` takes the values `0, 1, 2, 3, 1, 2, 3, 1, 2` over the nine states. -/
def clsAE : Fin 9 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 1, 2]

/-- The translation code for each state of the `AE` lasso, used by `actT (pmAE i) (trAE i)` to move the
canonical class `clsAE i` onto `orbAE i`: `trAE` is `cY` in states `0, 1, 2, 3`, `cA` in states `4, 5`,
`cE` in state `6`, and `cAE` in states `7, 8`. -/
def trAE : Fin 9 → Code := ![cY, cY, cY, cY, cA, cA, cE, cAE, cAE]

/-- The frame permutation of the four direction indices for each state of the `AE` lasso, used by
`actT (pmAE i) (trAE i)`: `pmAE` is the identity `pp0` in states `0, 1, 2, 3, 6`, the cycle `pp2`
(`0 ↦ 3 ↦ 2 ↦ 1 ↦ 0`) in states `4, 7`, and the swap `pp3` of the indices `0` and `2` (the directions
`a` and `e`) in states `5, 8`. -/
def pmAE : Fin 9 → Equiv.Perm (Fin 4) := ![pp0, pp0, pp0, pp0, pp2, pp3, pp0, pp2, pp3]

/-- The `AE` lasso is valid: for every state `i`, the tables `orbAE`, `nxAE`, `acAE`, `clsAE`, `pmAE`
and `trAE` satisfy `TabOk` against the canonical classes `ccT`, `cvT` and the destinations `cdT cAB cY`
(the base robot answer `r = a`, giving `cAB`, and the apex answer `t = e`, giving `cY`). This is
the `TabOk` hypothesis that `never_of` needs for this answer pair. -/
theorem tabAE : ∀ i, TabOk ccT cvT (cdT cAB cY) orbAE nxAE acAE clsAE pmAE trAE i := by
  intro i; fin_cases i <;> decide

/-- The orbit table for the lasso with answers `r = f` and `t = a` (suffix `FA`): for each of the nine
states `i`, the three robots' positions as codes along `a, b, e, f`, in robot order. The first state
is `![cY, cA, cB]`, the path `y, x, z`. -/
def orbFA : Fin 9 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cBF], ![cY, cAF, cBF], ![cY, cAEF, cBF], ![cY, cAEF, cBEF], ![cE, cAEF, cBEF], ![cE, cAF, cBEF]]

/-- The next-state function for the `FA` lasso: `nxFA` advances `i` to `i + 1` for `i < 8` and sends
the last state `8` back to `3`, so the run cycles through states `3, 4, 5, 6, 7, 8`. -/
def nxFA : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 3]

/-- The active robot at each state of the `FA` lasso, in round-robin order: `acFA` cycles `0, 1, 2`
over the nine states, starting with `0` in state `0`. -/
def acFA : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- The canonical class of each state of the `FA` lasso, an index into `ccT`, `cvT` and `cdT`:
`clsFA` takes the values `0, 1, 2, 3, 1, 2, 3, 1, 2` over the nine states. -/
def clsFA : Fin 9 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 1, 2]

/-- The translation code for each state of the `FA` lasso, used by `actT (pmFA i) (trFA i)` to move the
canonical class `clsFA i` onto `orbFA i`: `trFA` is `cY` in states `0, 1, 2`, `cEF` in state `3`,
`cF` in states `4, 5, 6`, and `cEF` in states `7, 8`. -/
def trFA : Fin 9 → Code := ![cY, cY, cY, cEF, cF, cF, cF, cEF, cEF]

/-- The frame permutation of the four direction indices for each state of the `FA` lasso, used by
`actT (pmFA i) (trFA i)`: `pmFA` is the identity `pp0` in states `0, 1, 2`, the cycle `pp4`
(`0 ↦ 2 ↦ 3 ↦ 1 ↦ 0`) in states `3, 6`, and the swap `pp5` of the indices `2` and `3` (the directions
`e` and `f`) in states `4, 5, 7, 8`. -/
def pmFA : Fin 9 → Equiv.Perm (Fin 4) := ![pp0, pp0, pp0, pp4, pp5, pp5, pp4, pp5, pp5]

/-- The `FA` lasso is valid: for every state `i`, the tables `orbFA`, `nxFA`, `acFA`, `clsFA`, `pmFA`
and `trFA` satisfy `TabOk` against the canonical classes `ccT`, `cvT` and the destinations `cdT cBF cAE`
(the base robot answer `r = f`, giving `cBF`, and the apex answer `t = a`, giving `cAE`). This is
the `TabOk` hypothesis that `never_of` needs for this answer pair. -/
theorem tabFA : ∀ i, TabOk ccT cvT (cdT cBF cAE) orbFA nxFA acFA clsFA pmFA trFA i := by
  intro i; fin_cases i <;> decide

/-- The orbit table for the lasso with answers `r = f` and `t = e` (suffix `FE`): for each of the
seven states `i`, the three robots' positions as codes along `a, b, e, f`, in robot order. The first
state is `![cY, cA, cB]`, the path `y, x, z`. -/
def orbFE : Fin 7 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cBF], ![cEF, cAF, cBF], ![cEF, cA, cBF], ![cEF, cA, cB]]
def nxFE : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 1]
def acFE : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
def clsFE : Fin 7 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3]
def trFE : Fin 7 → Code := ![cY, cY, cY, cEF, cF, cF, cE]
def pmFE : Fin 7 → Equiv.Perm (Fin 4) := ![pp0, pp0, pp0, pp4, pp0, pp0, pp4]
theorem tabFE : ∀ i, TabOk ccT cvT (cdT cBF cY) orbFE nxFE acFE clsFE pmFE trFE i := by
  intro i; fin_cases i <;> decide

/-! ## 7. From the rule's answers to the lasso -/

theorem nd_AB {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAB = flipR (flipR y a) b := by
  rw [nd4_step hinj y cA cAB 1 (by decide), nd_A hinj]; rfl

theorem nd_BA {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAB = flipR (flipR y b) a := by
  rw [nd4_step hinj y cB cAB 0 (by decide), nd_B hinj]; rfl

theorem nd_EA {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAE = flipR (flipR y e) a := by
  rw [nd4_step hinj y cE cAE 0 (by decide), nd_E hinj]; rfl

theorem nd_BF {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cBF = flipR (flipR y b) f := by
  rw [nd4_step hinj y cB cBF 3 (by decide), nd_B hinj]; rfl

/-- **The lasso closes**: a table checked against the classes `ccT, cvT, cdT D2 D3` gives a run
that is never gathered, once the base robot's answer realises `D2` and the apex's `D3`. -/
theorem never_of (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b e f : Fin d}
    (hinj : Function.Injective (dir4 a b e f))
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (D2 : Code)
    (h2 : hdest (flipR y b) 1 (u.move d (hview .none
      ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1)) = nd4 y (dir4 a b e f) D2)
    (D3 : Code)
    (h3 : hdest (flipR y e) 1 (u.move d (hview .none
      ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e] (flipR y e) 1)) =
      nd4 y (dir4 a b e f) D3)
    {N : ℕ} (orb : Fin N → Fin 3 → Code) (nx : Fin N → Fin N) (ac : Fin N → Fin 3)
    (cls : Fin N → Fin 4) (pm : Fin N → Equiv.Perm (Fin 4)) (tr : Fin N → Code) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (horb0 : orb i0 = ![cY, cA, cB])
    (htab : ∀ i, TabOk ccT cvT (cdT D2 D3) orb nx ac cls pm tr i) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hNY := nd_Y (dir4 a b e f) y
  have hNA := nd_A hinj y
  have hNB := nd_B hinj y
  have hNE := nd_E hinj y
  have hNAF := nd_AF hinj y
  have hNAB := nd_AB hinj y
  have hc0 : (fun r => nd4 y (dir4 a b e f) (ccT 0 r)) = ![flipR y a, y, flipR y b] := by
    funext r; fin_cases r
    exacts [hNA, hNY, hNB]
  have hc1 : (fun r => nd4 y (dir4 a b e f) (ccT 1 r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r; fin_cases r
    exacts [hNA, hNB, hNE]
  have hc2 : (fun r => nd4 y (dir4 a b e f) (ccT 2 r)) =
      ![flipR (flipR y a) f, flipR y b, flipR y e] := by
    funext r; fin_cases r
    exacts [hNAF, hNB, hNE]
  have hc3 : (fun r => nd4 y (dir4 a b e f) (ccT 3 r)) =
      ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e] := by
    funext r; fin_cases r
    exacts [hNAF, hNAB, hNE]
  have hrule : ∀ j, hdest (nd4 y (dir4 a b e f) (cvT j)) 1 (u.move d (hview .none
      (fun r => nd4 y (dir4 a b e f) (ccT j r)) (nd4 y (dir4 a b e f) (cvT j)) 1)) =
      nd4 y (dir4 a b e f) (cdT D2 D3 j) := by
    intro j
    fin_cases j
    · show hdest (nd4 y (dir4 a b e f) cY) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccT 0 r)) (nd4 y (dir4 a b e f) cY) 1)) =
        nd4 y (dir4 a b e f) cE
      rw [hc0, hNY, hC, hdest_one, hNE]
    · show hdest (nd4 y (dir4 a b e f) cA) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccT 1 r)) (nd4 y (dir4 a b e f) cA) 1)) =
        nd4 y (dir4 a b e f) cAF
      rw [hc1, hNA, hL, hdest_one, hNAF]
    · show hdest (nd4 y (dir4 a b e f) cB) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccT 2 r)) (nd4 y (dir4 a b e f) cB) 1)) =
        nd4 y (dir4 a b e f) D2
      rw [hc2, hNB]; exact h2
    · show hdest (nd4 y (dir4 a b e f) cE) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccT 3 r)) (nd4 y (dir4 a b e f) cE) 1)) =
        nd4 y (dir4 a b e f) D3
      rw [hc3, hNE]; exact h3
  have hl := lasso_never4T u hd (by norm_num) y hinj ccT cvT (cdT D2 D3) hrule orb nx ac cls pm
    tr i0 hac0 htab
  refine ⟨3, by norm_num, fun r => nd4 y (dir4 a b e f) (orb i0 r), fun j => ?_,
    ⟨1, by simp only [horb0]; exact hNA⟩, ⟨0, by simp only [horb0]; exact hNY⟩,
    ⟨2, by simp only [horb0]; exact hNB⟩, hl⟩
  simp only [horb0]
  fin_cases j
  · exact Or.inr (Or.inl hNY)
  · exact Or.inl hNA
  · exact Or.inr (Or.inr hNB)

/-! ## 8. The main case -/

/-- The 2,3,3 triangle after the prefix: the apex moves inward (along a or e). -/
theorem path3_bad_clawStay_qLeaf_rShift_tIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = none)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (r : Fin d) (hr : r = a ∨ r = f)
    (hR : u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1) = some r)
    (t : Fin d) (ht : t = a ∨ t = e)
    (hT : u.move d (hview .none ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e] (flipR y e) 1) = some t) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := dir4_inj hab hea heb hfa hfb hfe
  have hR2 := fun (D2 : Code) (h2 : flipR (flipR y b) r = nd4 y (dir4 a b e f) D2) =>
    (show hdest (flipR y b) 1 (u.move d (hview .none
      ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1)) = nd4 y (dir4 a b e f) D2 by
      rw [hR, hdest_one, h2])
  have hT3 := fun (D3 : Code) (h3 : flipR (flipR y e) t = nd4 y (dir4 a b e f) D3) =>
    (show hdest (flipR y e) 1 (u.move d (hview .none
      ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e] (flipR y e) 1)) =
      nd4 y (dir4 a b e f) D3 by
      rw [hT, hdest_one, h3])
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
  · exact never_of u hd y hinj hC hL cAB (hR2 _ (nd_BA hinj y).symm) cAE (hT3 _ (nd_EA hinj y).symm)
      orbAA nxAA acAA clsAA pmAA trAA 0 rfl rfl tabAA
  · exact never_of u hd y hinj hC hL cAB (hR2 _ (nd_BA hinj y).symm) cY
      (hT3 _ (by rw [flipR_flipR, nd_Y])) orbAE nxAE acAE clsAE pmAE trAE 0 rfl rfl tabAE
  · exact never_of u hd y hinj hC hL cBF (hR2 _ (nd_BF hinj y).symm) cAE (hT3 _ (nd_EA hinj y).symm)
      orbFA nxFA acFA clsFA pmFA trFA 0 rfl rfl tabFA
  · exact never_of u hd y hinj hC hL cBF (hR2 _ (nd_BF hinj y).symm) cY
      (hT3 _ (by rw [flipR_flipR, nd_Y])) orbFE nxFE acFE clsFE pmFE trFE 0 rfl rfl tabFE

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShiftTIn
