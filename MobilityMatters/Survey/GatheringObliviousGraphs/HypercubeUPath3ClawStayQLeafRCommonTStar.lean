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
# Hypercubes, round robin: a three-node path, the claw leaf stays, z flips b, the robot at w moves along a or f onto a lone star

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2038 (`path3_bad_clawStay_qLeaf_rCommon`, `HypercubeUPath3ClawStayQLeafRCommon.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`, `w = flipR y e`.  With one robot on each of `y, x, z` in that order, `y` moves to `w` (`hC`), `x` to `x + f` (`hL`) and `z` along `b` to `y` (`hR`). The robots occupy `x + f, y, w`: the edge `y w` and `x + f` at distance 2 from `y` and 3 from `w`; the next robot is the one at `w`. The robot at `w` moves along `t ∈ {a, f}` (the frame swap `a f` fixes its view, so the adversary may take `t = a`). Then `y, x + e, x + f` is a lone star centred at `x`; the robot at `x + f` leaves it along a fresh coordinate, chosen `b` (`hL`, frame sending `a,b,e` to `f,a,e`), giving the 2,3,3 triangle `y, x + e, x + f + b`; the robot at `y` (a base) moves to `x` (`hR`), and the robots occupy `x, x + e, x + f + b`, the image of `y, w, x + f` under `v ↦ x ⊕ π v` with `π = (a f b)`, `π e = e`; the robot at `x + e` is next, again in the role of `w`. That map has order 6, so the run is a lasso of 3 + 18 rounds inside `y + span{a, b, e, f}` with three occupied nodes for ever.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule (the robot at w moves along a or f onto a lone star) | `path3_bad_clawStay_qLeaf_rCommon_tStar` | PROVED |
| the lasso of 21 states, for either answer `t = a` or `t = f` | `tStar_of` | PROVED |

**Proof.**  Three robots `0, 1, 2` on `y, x, z`, round robin `0, 1, 2`.  The run is the lasso
`orbS` (21 states, the last returning to state 3) on the nodes `y ⊕ Σ e_{D i}` coded along
`D = (a, b, e, f)`.  Each state is one of four canonical views (`hC`, `hL`, `hR`, `hT`), seen
through the frame `sig (pm i)` and the translation `tr i` (an automorphism of `Q_d` that fixes
the subcube `y + span D`), so the active robot's move is the image of the canonical answer
(`lasso_never4T`, checked state by state with `decide` on the tables).  For `t = f` the frames
of the `hT` states are composed with the swap `a f`, which fixes the canonical view of `hT`, so
the positions are those of the case `t = a`.  `hA`, `hE`, `hK`, `hQ` are not used.  The shared
helpers come from `Shared/Helpers07.lean`; the other helpers of §1-§4 are as in
`HypercubeUPath3ClawStayQLeafRCommonTBack.lean`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRCommonTStar

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3ClawStayQLeafRCommonTBack.lean`) -/

/-! ## 2. Nodes coded along four directions, and the frames permuting them -/

/-! ## 3. Translations: automorphisms of the subcube `y + span D` -/

/-! ## 4. Lassos of runs on the nodes coded along `a, b, e, f` -/

/-! ## 5. The codes, the canonical classes and the lasso -/

/-- The code with the first (`a`) and third (`e`) bits `true`: along `D = (a, b, e, f)` it
codes `flipR (flipR y e) a`. -/
def cEA : Code := ![true, false, true, false]

/-- The code with the third (`e`) and fourth (`f`) bits `true`: along `D = (a, b, e, f)` it
codes `flipR (flipR y e) f`. -/
def cEF : Code := ![false, false, true, true]

/-- The code with the second (`b`) and fourth (`f`) bits `true`: along `D = (a, b, e, f)` it
codes the node obtained from `y` by flipping `b` and `f`. -/
def k0101 : Code := ![false, true, false, true]

/-- The code with the second (`b`) and third (`e`) bits `true`: along `D = (a, b, e, f)` it
codes the node obtained from `y` by flipping `b` and `e`. -/
def k0110 : Code := ![false, true, true, false]

/-- The code with the second (`b`), third (`e`) and fourth (`f`) bits `true`: along
`D = (a, b, e, f)` it codes the node obtained from `y` by flipping `b`, `e` and `f`. -/
def k0111 : Code := ![false, true, true, true]

/-- The code with the first (`a`), third (`e`) and fourth (`f`) bits `true`: along
`D = (a, b, e, f)` it codes the node obtained from `y` by flipping `a`, `e` and `f`. -/
def k1011 : Code := ![true, false, true, true]

/-- The code with the first (`a`), second (`b`) and fourth (`f`) bits `true`: along
`D = (a, b, e, f)` it codes the node obtained from `y` by flipping `a`, `b` and `f`. -/
def k1101 : Code := ![true, true, false, true]

/-- The code with every bit `true`: along `D = (a, b, e, f)` it codes the node obtained
from `y` by flipping all four directions `a`, `b`, `e` and `f`. -/
def k1111 : Code := ![true, true, true, true]

/-- The canonical configurations: `0` the path `x, y, z` seen from the centre `y` (`hC`), `1`
the star leaves `x, z, w` seen from `x` (`hL`), `2` the triangle `x + f, z, w` seen from the
base `z` (`hR`), `3` the triangle `x + f, y, w` seen from `w` (`hT`). -/
def ccS : Fin 4 → Fin 3 → Code :=
  ![![cA, cY, cB], ![cA, cB, cE], ![cAF, cB, cE], ![cAF, cY, cE]]

/-- The canonical active node. -/
def cvS : Fin 4 → Code := ![cY, cA, cB, cE]

/-- The canonical destination: `false` for `t = a`, `true` for `t = f`. -/
def cdS : Bool → Fin 4 → Code
  | false => ![cE, cAF, cY, cEA]
  | true => ![cE, cAF, cY, cEF]

/-- The identity permutation of `Fin 4`: it sends each index to itself. -/
def p0123 : Equiv.Perm (Fin 4) := pv ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)

/-- `π = (a f b)`. -/
def p3021 : Equiv.Perm (Fin 4) := pv ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)

/-- The permutation of `Fin 4` sending `0` to `1`, `1` to `3`, `3` to `0` and fixing `2`;
that is, along `D = (a, b, e, f)` it sends `a` to `b`, `b` to `f`, `f` to `a` and fixes `e`. -/
def p1320 : Equiv.Perm (Fin 4) := pv ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)

/-- The permutation of `Fin 4` swapping `0` and `3` and fixing `1` and `2`; that is, along
`D = (a, b, e, f)` it swaps `a` and `f` and fixes `b` and `e`. -/
def p3120 : Equiv.Perm (Fin 4) := pv ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)

/-- The permutation of `Fin 4` swapping `0` and `1` and fixing `2` and `3`; that is, along
`D = (a, b, e, f)` it swaps `a` and `b` and fixes `e` and `f`. -/
def p1023 : Equiv.Perm (Fin 4) := pv ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)
def p0321 : Equiv.Perm (Fin 4) := pv ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)

/-- Robots `0, 1, 2` on `y, x, z`: the prefix (three rounds), then six images of three rounds
under `v ↦ x ⊕ π v`. -/
def orbS : Fin 21 → Fin 3 → Code :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAF, cB], ![cE, cAF, cY], ![cEA, cAF, cY],
    ![cEA, k1101, cY], ![cEA, k1101, cA], ![k1011, k1101, cA], ![k1011, k0101, cA],
    ![k1011, k0101, cAF], ![k1111, k0101, cAF], ![k1111, cB, cAF], ![k1111, cB, k1101],
    ![k0111, cB, k1101], ![k0111, cY, k1101], ![k0111, cY, k0101], ![k0110, cY, k0101],
    ![k0110, cA, k0101], ![k0110, cA, cB], ![cE, cA, cB], ![cE, cAF, cB]]
def nxS : Fin 21 → Fin 21 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 3]
def acS : Fin 21 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
def clsS : Fin 21 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2]
def trS : Fin 21 → Code :=
  ![cY, cY, cY, cY, cA, cA, cA, cAF, cAF, cAF, k1101, k1101, k1101, k0101, k0101, k0101,
    cB, cB, cB, cY, cY]

/-- The frames: for `t = f` the `hT` states compose with the swap `a f`. -/
def pmS : Bool → Fin 21 → Equiv.Perm (Fin 4)
  | false => ![p0123, p0123, p0123, p0123, p3021, p3021, p3021, p1320, p1320, p1320, p0123,
      p0123, p0123, p3021, p3021, p3021, p1320, p1320, p1320, p0123, p0123]
  | true => ![p0123, p0123, p0123, p3120, p3021, p3021, p1023, p1320, p1320, p0321, p0123,
      p0123, p3120, p3021, p3021, p1023, p1320, p1320, p0321, p0123, p0123]

theorem tabS : ∀ tc i, TabOk ccS cvS (cdS tc) orbS nxS acS clsS (pmS tc) trS i := by
  intro tc i; cases tc <;> fin_cases i <;> decide

/-! ## 6. From the rule's answers to the lasso -/

theorem nd_EA {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cEA = flipR (flipR y e) a := by
  rw [nd4_step hinj y cE cEA 0 (by decide), nd_E hinj]; rfl

theorem nd_EF {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cEF = flipR (flipR y e) f := by
  rw [nd4_step hinj y cE cEF 3 (by decide), nd_E hinj]; rfl

/-- **The lasso**, for the answer at `w` coded by `tc` (`false`: along `a`, `true`: along `f`). -/
theorem tStar_of (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (hR : u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1) = some b)
    (tc : Bool)
    (hT' : hdest (flipR y e) 1
      (u.move d (hview .none ![flipR (flipR y a) f, y, flipR y e] (flipR y e) 1)) =
      nd4 y (dir4 a b e f) (cdS tc 3)) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := dir4_inj hab hea heb hfa hfb hfe
  have hNY := nd_Y (dir4 a b e f) y
  have hNA := nd_A hinj y
  have hNB := nd_B hinj y
  have hNE := nd_E hinj y
  have hNAF := nd_AF hinj y
  have hc0 : (fun r => nd4 y (dir4 a b e f) (ccS 0 r)) = ![flipR y a, y, flipR y b] := by
    funext r; fin_cases r
    exacts [hNA, hNY, hNB]
  have hc1 : (fun r => nd4 y (dir4 a b e f) (ccS 1 r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r; fin_cases r
    exacts [hNA, hNB, hNE]
  have hc2 : (fun r => nd4 y (dir4 a b e f) (ccS 2 r)) =
      ![flipR (flipR y a) f, flipR y b, flipR y e] := by
    funext r; fin_cases r
    exacts [hNAF, hNB, hNE]
  have hc3 : (fun r => nd4 y (dir4 a b e f) (ccS 3 r)) = ![flipR (flipR y a) f, y, flipR y e] := by
    funext r; fin_cases r
    exacts [hNAF, hNY, hNE]
  have hrule : ∀ j, hdest (nd4 y (dir4 a b e f) (cvS j)) 1 (u.move d (hview .none
      (fun r => nd4 y (dir4 a b e f) (ccS j r)) (nd4 y (dir4 a b e f) (cvS j)) 1)) =
      nd4 y (dir4 a b e f) (cdS tc j) := by
    intro j
    fin_cases j
    · show hdest (nd4 y (dir4 a b e f) cY) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccS 0 r)) (nd4 y (dir4 a b e f) cY) 1)) =
        nd4 y (dir4 a b e f) (cdS tc 0)
      cases tc <;> (rw [hc0, hNY, hC, hdest_one]; exact hNE.symm)
    · show hdest (nd4 y (dir4 a b e f) cA) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccS 1 r)) (nd4 y (dir4 a b e f) cA) 1)) =
        nd4 y (dir4 a b e f) (cdS tc 1)
      cases tc <;> (rw [hc1, hNA, hL, hdest_one]; exact hNAF.symm)
    · show hdest (nd4 y (dir4 a b e f) cB) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccS 2 r)) (nd4 y (dir4 a b e f) cB) 1)) =
        nd4 y (dir4 a b e f) (cdS tc 2)
      cases tc <;> (rw [hc2, hNB, hR, hdest_one, flipR_flipR]; exact hNY.symm)
    · show hdest (nd4 y (dir4 a b e f) cE) 1 (u.move d (hview .none
        (fun r => nd4 y (dir4 a b e f) (ccS 3 r)) (nd4 y (dir4 a b e f) cE) 1)) =
        nd4 y (dir4 a b e f) (cdS tc 3)
      rw [hc3, hNE]; exact hT'
  have hl := lasso_never4T u hd (by norm_num) y hinj ccS cvS (cdS tc) hrule orbS nxS acS clsS
    (pmS tc) trS 0 rfl (tabS tc)
  refine ⟨3, by norm_num, fun r => nd4 y (dir4 a b e f) (orbS 0 r), fun j => ?_,
    ⟨1, hNA⟩, ⟨0, hNY⟩, ⟨2, hNB⟩, hl⟩
  fin_cases j
  · exact Or.inr (Or.inl hNY)
  · exact Or.inl hNA
  · exact Or.inr (Or.inr hNB)

/-! ## 7. The main case -/

/-- The triangle `x + f, y, w` after the prefix: the robot at w moves along a or f onto a lone star. -/
theorem path3_bad_clawStay_qLeaf_rCommon_tStar (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = none)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hR : u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1) = some b)
    (t : Fin d) (ht : t = a ∨ t = f)
    (hT : u.move d (hview .none ![flipR (flipR y a) f, y, flipR y e] (flipR y e) 1) = some t) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := dir4_inj hab hea heb hfa hfb hfe
  rcases ht with ht | ht
  · rw [ht] at hT
    exact tStar_of u hd y a b e hab hea heb hC f hfa hfb hfe hL hR false
      (by rw [hT, hdest_one]; exact (nd_EA hinj y).symm)
  · rw [ht] at hT
    exact tStar_of u hd y a b e hab hea heb hC f hfa hfb hfe hL hR true
      (by rw [hT, hdest_one]; exact (nd_EF hinj y).symm)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRCommonTStar
