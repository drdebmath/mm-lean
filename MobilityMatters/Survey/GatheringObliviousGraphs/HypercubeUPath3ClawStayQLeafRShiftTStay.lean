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
# Hypercubes, round robin: a three-node path, the claw leaf stays, z shifts, the apex stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2037 (`path3_bad_clawStay_qLeaf_rShift`, `HypercubeUPath3ClawStayQLeafRShift.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`, `w = flipR y e`.  With one robot on each of `y, x, z`
in that order, `y` moves to `w` (`hC`), `x` to `x + f` (`hL`), and `z` along `a` (`hR`, the frame
swap `a f` fixes its view) to `x + b`.  The robots then form a triangle with distances `2, 3, 3`
whose apex (the far robot) is `w`, the next robot to be activated.  The apex answer `hT`: stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule (the apex stays) | `path3_bad_clawStay_qLeaf_rShift_tStay` | PROVED |

**Proof.**  Three robots on `y, x, z`, order `y, x, z`.  After the prefix the robots form a
`2, 3, 3` triangle whose apex is the next robot.  From then on the activations alternate: the
apex stays (`hT`), then a base robot moves toward the apex (`hR`, transported by an automorphism
of the subcube `y + span {a, b, e, f}`: a permutation of the four directions followed by a
translation); the adversary picks one of its two possible coordinates.  The mover stays a base,
the other base becomes the apex, which is the next robot.  The run (codes along `a, b, e, f`)
`E,AF,B → E,AF,AB → E,F,AB → AE,F,AB → AE,F,B → AE,AF,B → E,AF,B` repeats every twelve rounds
(`tabA` when `hR` answers `a`, `tabF` when it answers `f`), and the three robots are always on
three distinct nodes.  The shared helpers come from `Shared/Helpers07.lean`; the
other helpers of §1-§3 are as in `HypercubeUPath3ClawStayQLeafRStay.lean`, with the frames generalised to permutations of the four directions followed by translations.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShiftTStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3ClawStayQLeafRStay.lean`) -/

/-! ## 2. Nodes coded along four directions, and the frames permuting them -/

/-! ## 3. Translations: automorphisms of the subcube `y + span D` -/

/-! ## 4. Lassos of runs on the nodes coded along `a, b, e, f` -/

/-! ## 5. The codes, the canonical classes and the frames -/

/-- The code of `y + f`. -/
def cF : Code := ![false, false, false, true]

/-- The code of `y + a + b`, the node `x + b`. -/
def cAB : Code := ![true, true, false, false]

/-- The code of `y + b + f`, the node `z + f`. -/
def cBF : Code := ![false, true, false, true]

/-- The code of `y + a + e`, the node `x + e`. -/
def cAE : Code := ![true, false, true, false]

/-- The canonical configurations: `0` the path `x, y, z` seen from the centre `y`, `1` the star
leaves `x, z, w` seen from `x`, `2` the triangle `x + f, z, w` seen from the base `z` (the view of
`hR`), `3` the triangle `x + f, x + b, w` seen from the apex `w` (the view of `hT`). -/
def ccT : Fin 4 → Fin 3 → Code :=
  ![![cA, cY, cB], ![cA, cB, cE], ![cAF, cB, cE], ![cAF, cAB, cE]]

/-- The canonical active node. -/
def cvT : Fin 4 → Code := ![cY, cA, cB, cE]

/-- The canonical destination (`D2` is the base robot's, from `hR`). -/
def cdT (D2 : Code) : Fin 4 → Code := ![cE, cAF, D2, cE]

/-- The identity frame on `a, b, e, f`. -/
def p0 : Equiv.Perm (Fin 4) := pv ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)

/-- A frame of the lasso, as the images of `a, b, e, f` (indices `0, 1, 2, 3`): `a ↦ a, b ↦ f, e ↦
b, f ↦ e`. -/
def p1 : Equiv.Perm (Fin 4) := pv ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)

/-- A frame of the lasso: the swap of `b` and `e`. -/
def p2 : Equiv.Perm (Fin 4) := pv ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)

/-- A frame of the lasso: `a ↦ a, b ↦ e, e ↦ f, f ↦ b`. -/
def p3 : Equiv.Perm (Fin 4) := pv ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)

/-- A frame of the lasso: the swap of `e` and `f`. -/
def p4 : Equiv.Perm (Fin 4) := pv ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)

/-- A frame of the lasso for `hR = f`: the swap of `a` and `f`. -/
def q0 : Equiv.Perm (Fin 4) := pv ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)

/-- A frame of the lasso for `hR = f`: `a ↦ e, b ↦ f, e ↦ b, f ↦ a`. -/
def q1 : Equiv.Perm (Fin 4) := pv ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)

/-- A frame of the lasso for `hR = f`: `a ↦ b, b ↦ e, e ↦ f, f ↦ a`. -/
def q3 : Equiv.Perm (Fin 4) := pv ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)

/-! ## 6. The lasso: the apex stays, the bases shift, period twelve rounds -/

/-- The states of the lasso: the codes of the nodes of robots `0, 1, 2` (start on `y, x, z`); the
states `2, …, 13` form the cycle. -/
def orbT : Fin 14 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cAB], ![cE, cAF, cAB],
    ![cE, cF, cAB], ![cE, cF, cAB], ![cAE, cF, cAB], ![cAE, cF, cAB], ![cAE, cF, cB],
    ![cAE, cF, cB], ![cAE, cAF, cB], ![cAE, cAF, cB], ![cE, cAF, cB]]

/-- The next state: `i ↦ i + 1`, and the last state `13` returns to `2`, which closes the cycle of
twelve rounds. -/
def nxT : Fin 14 → Fin 14 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2]

/-- The robot activated in each state (round robin `0, 1, 2`). -/
def acT : Fin 14 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]

/-- The canonical class (`ccT`, `cvT`, `cdT`) of each state: the prefix `0, 1`, then alternately a
base robot moving (`2`) and the apex staying (`3`). -/
def clsT : Fin 14 → Fin 4 := ![0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]

/-- The translation of each state: none, or along `a`. -/
def trT : Fin 14 → Code := ![cY, cY, cY, cY, cA, cA, cY, cY, cA, cA, cY, cY, cA, cA]

/-- Frames when the base robot's answer `hR` is `a`. -/
def pmA : Fin 14 → Equiv.Perm (Fin 4) := ![p0, p0, p0, p0, p1, p2, p3, p4, p0, p0, p1, p2, p3, p4]

/-- Frames when the base robot's answer `hR` is `f` (the frame swapping `a` and `f`). -/
def pmF : Fin 14 → Equiv.Perm (Fin 4) := ![p0, p0, q0, p0, q1, p2, q3, p4, q0, p0, q1, p2, q3, p4]

/-- **The table of the lasso when `hR` answers `a`** (the base robot moves to `x + b`), checked
state by state by `decide`. -/
theorem tabA : ∀ i, TabOk ccT cvT (cdT cAB) orbT nxT acT clsT pmA trT i := by
  intro i; fin_cases i <;> decide

/-- **The table of the lasso when `hR` answers `f`** (the base robot moves to `z + f`, frames
`pmF`), checked state by state by `decide`. -/
theorem tabF : ∀ i, TabOk ccT cvT (cdT cBF) orbT nxT acT clsT pmF trT i := by
  intro i; fin_cases i <;> decide

/-! ## 7. From the rule's answers to the lasso -/

/-- The code `cAB` is `flipR (flipR y a) b`. -/
theorem nd_AB {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAB = flipR (flipR y a) b := by
  rw [nd4_step hinj y cA cAB 1 (by decide), nd_A hinj]; rfl

/-- The code `cAB` is also `flipR (flipR y b) a`. -/
theorem nd_BA {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAB = flipR (flipR y b) a := by
  rw [nd4_step hinj y cB cAB 0 (by decide), nd_B hinj]; rfl

/-- The code `cBF` is `flipR (flipR y b) f`. -/
theorem nd_BF {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cBF = flipR (flipR y b) f := by
  rw [nd4_step hinj y cB cBF 3 (by decide), nd_B hinj]; rfl

/-- **The lasso closes**: a table checked against the classes `ccT, cvT, cdT D2` gives a run
that is never gathered, once the base robot's answer realises `D2`. -/
theorem never_of (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b e f : Fin d}
    (hinj : Function.Injective (dir4 a b e f))
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (D2 : Code)
    (h2 : hdest (flipR y b) 1 (u.move d (hview .none
      ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1)) = nd4 y (dir4 a b e f) D2)
    (hT : u.move d (hview .none ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e]
      (flipR y e) 1) = none)
    (pm : Fin 14 → Equiv.Perm (Fin 4))
    (htab : ∀ i, TabOk ccT cvT (cdT D2) orbT nxT acT clsT pm trT i) :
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
      nd4 y (dir4 a b e f) (cdT D2 j) := by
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
        nd4 y (dir4 a b e f) cE
      rw [hc3, hNE, hT]; rfl
  have hl := lasso_never4T u hd (by norm_num) y hinj ccT cvT (cdT D2) hrule orbT nxT acT clsT pm
    trT 0 rfl htab
  refine ⟨3, by norm_num, fun r => nd4 y (dir4 a b e f) (orbT 0 r), fun j => ?_,
    ⟨1, hNA⟩, ⟨0, hNY⟩, ⟨2, hNB⟩, hl⟩
  fin_cases j
  · exact Or.inr (Or.inl hNY)
  · exact Or.inl hNA
  · exact Or.inr (Or.inr hNB)

/-! ## 8. The main case -/

/-- The 2,3,3 triangle after the prefix: the apex stays. -/
theorem path3_bad_clawStay_qLeaf_rShift_tStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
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
    (hT : u.move d (hview .none ![flipR (flipR y a) f, flipR (flipR y a) b, flipR y e] (flipR y e) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := dir4_inj hab hea heb hfa hfb hfe
  rcases hr with rfl | rfl
  · exact never_of u hd y hinj hC hL cAB (by rw [hR, hdest_one, nd_BA hinj]) hT pmA tabA
  · exact never_of u hd y hinj hC hL cBF (by rw [hR, hdest_one, nd_BF hinj]) hT pmF tabF

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShiftTStay
