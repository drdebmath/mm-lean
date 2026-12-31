module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.NdTwo

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf out, claw centre onto a leaf, `hR` onto a leaf; in `T = y+b, y+e, y+a+g`: the robot at y+b stays; the pendant stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1589 (`path3_bad_clawOut_qLeaf_rLeaf`, `HypercubeUPath3ClawOutQLeafRLeaf.lean`).
`T = {y+b, y+e, y+a+g}`: the pair `y+b, y+e` (distance 2, midpoints `y` and `y+b+e`) and the
pendant `y+a+g` (distance 3 from both, 2 from `y`).  `hW` is the answer of a pair robot in `T`
(robot at `y+b`, frame `1`): the robot at y+b stays. `hX` is the pendant's answer in `T` (robot at `y+a+g`, frame `1`): the pendant stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qLeaf_rLeaf_wStay_xStay` | PROVED |
| the run freezing on `T` | `frozenT` | PROVED |

**Proof.**  Four robots on `y, x, y, z` (RR order `0, 1, 2, 3`): `y → y+e` (`hC`), the lone claw
leaf `x → y+a+g` (`hK`), the second robot at `y` moves to `y+r`, `r ∈ {b, e}` (`hR`), and the
occupied nodes are `T` from round 3 on.  In `T` every robot stays: the robot at `y+b` (`hW`), the
robot at `y+e` (`hW` in the frame `swap b e`, which fixes `T`), the pendant (`hX`).  A lasso of
period 4 (shared helpers from `Shared/Helpers07.lean`; the others from
`HypercubeUPath3ClawOutShared.lean`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQLeafRLeafWStayXStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN view_occ not_solves_of)
/-! ## The frozen configuration -/

/-- The node the second robot at `y` moves to: `y+b` (`true`) or `y+e` (`false`). -/
def cR (bb : Bool) : Cd := if bb then cB else cE

/-- Frames of the code cube: `1` and the swap of `b` and `e`. -/
def plC : Fin 2 → Equiv.Perm (Fin 4) := ![1, Equiv.swap 1 2]

/-- Classes: `0` the path seen from `y`, `1` the claw seen from `x`, `2` the configuration
`y, y+b, y+e, y+a+g` seen from `y`, `3` `T` seen from `y+b`, `4` `T` seen from `y+a+g`. -/
def ccC : Fin 5 → Fin 4 → Cd :=
  ![![cA, cY, cB, cB], ![cA, cY, cB, cE], ![cY, cB, cE, cAG], ![cB, cE, cAG, cAG],
    ![cB, cE, cAG, cAG]]
/-- The node of the active robot in each class: `y`, the claw leaf `y+a`, `y`, the pair robot
`y+b`, the pendant `y+a+g`. -/
def cvC : Fin 5 → Cd := ![cY, cA, cY, cB, cAG]
/-- Where the active robot goes in each class: from `y` to `y+e`, from `y+a` to `y+a+g`, and from
`y` to the leaf chosen by `bb` (`cR`). In the two classes of `T` it stays. -/
def cdC (bb : Bool) : Fin 5 → Cd := ![cE, cAG, cR bb, cB, cAG]

/-- The configurations of the run, as codes of the robots `0, 1, 2, 3`. Three moves lead from the
start (index `0`) to index `3`; from there on the occupied nodes are `T` and no robot moves. Robot
`2` ends on `y+b` or `y+e`, as `bb` says, together with another robot. -/
def orbC (bb : Bool) : Fin 7 → Fin 4 → Cd :=
  ![![cY, cA, cY, cB], ![cE, cA, cY, cB], ![cE, cAG, cY, cB], ![cE, cAG, cR bb, cB],
    ![cE, cAG, cR bb, cB], ![cE, cAG, cR bb, cB], ![cE, cAG, cR bb, cB]]
/-- The next index: `0, 1, 2` lead into the cycle `3, 4, 5, 6`, which closes from `6` to `3`. -/
def nxC : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 3]
/-- The active robot at each index, in round-robin order `0, 1, 2, 3`. -/
def acC : Fin 7 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2]
/-- The class (index into `ccC`) of the active robot's situation at each index. -/
def clsC : Fin 7 → Fin 5 := ![0, 1, 2, 3, 3, 4, 3]
/-- The frame of the code cube (index into `plC`) at each index. The swap of `b` and `e` is used
when the active robot is at `y+e`, so that it sees `T` as the robot at `y+b` does: at index `4`,
and at index `6` if robot `2` went to `y+e`. -/
def pmC (bb : Bool) : Fin 7 → Fin 2 := ![0, 0, 0, 0, 1, 0, if bb then 0 else 1]
/-- The translation at each index: none is needed, as all automorphisms of the run fix `y`. -/
def trC : Fin 7 → Cd := ![cY, cY, cY, cY, cY, cY, cY]

/-- The table of the run passes the check at all 7 indices, for both values of `bb`, by `decide`. -/
theorem tabC : ∀ bb : Bool, ∀ i,
    TabOk plC ccC cvC (cdC bb) (orbC bb) nxC acC clsC (pmC bb) trC i := by decide

/-- **The run freezes on `T`**: four robots on `y, x, y, z` (order `0, 1, 2, 3`). -/
theorem frozenT (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (r : Fin d) (bb : Bool) (hRr : (bb = true ∧ r = b) ∨ (bb = false ∧ r = e))
    (hR : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] y 1) = some r)
    (hW : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = none)
    (hX : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g]
      (flipR (flipR y a) g) 1) = none) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 4, by norm_num, ![y, flipR y a, y, flipR y b]⟩ := by
  have hinj : Function.Injective (dir4 a b e g) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [dir4, Ne.symm hab, Ne.symm hea, Ne.symm heb, Ne.symm hga, Ne.symm hgb, Ne.symm hge]
  have hT : ∀ (j : Fin 5), 3 ≤ j.val → ∀ p,
      hview .none (fun r => nd y (dir4 a b e g) (ccC j r)) p 1 =
        hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] p 1 := by
    intro j hj p
    have hc : ccC j = ![cB, cE, cAG, cAG] := by
      fin_cases j <;> first | rfl | (exfalso; simp at hj)
    rw [hc]
    refine view_occ _ _ _ _ (fun w => ?_)
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, (nd_B y).symm⟩
      · exact ⟨1, (nd_E y).symm⟩
      · exact ⟨2, (nd_AG y hga).symm⟩
      · exact ⟨2, (nd_AG y hga).symm⟩
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, nd_B y⟩
      · exact ⟨1, nd_E y⟩
      · exact ⟨2, nd_AG y hga⟩
  have hrule : ∀ j, hdest (nd y (dir4 a b e g) (cvC j)) ((fun _ => 1) j)
      (u.move d (hview .none (fun r => nd y (dir4 a b e g) (ccC j r)) (nd y (dir4 a b e g) (cvC j))
        ((fun _ => 1) j))) = nd y (dir4 a b e g) (cdC bb j) := by
    intro j
    fin_cases j
    · have hP : hview .none (fun r => nd y (dir4 a b e g) (ccC 0 r)) y 1 =
          hview .none ![flipR y a, y, flipR y b] y 1 := by
        refine view_occ _ _ _ _ (fun w => ?_)
        constructor
        · rintro ⟨r, rfl⟩
          fin_cases r
          · exact ⟨0, (nd_A y).symm⟩
          · exact ⟨1, (nd_Y y).symm⟩
          · exact ⟨2, (nd_B y).symm⟩
          · exact ⟨2, (nd_B y).symm⟩
        · rintro ⟨r, rfl⟩
          fin_cases r
          · exact ⟨0, nd_A y⟩
          · exact ⟨1, nd_Y y⟩
          · exact ⟨2, nd_B y⟩
      show hdest (nd y (dir4 a b e g) cY) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 0 r)) (nd y (dir4 a b e g) cY) 1)) =
        nd y (dir4 a b e g) cE
      rw [nd_Y, hP, nd_E, hC, hdest_some]; rfl
    · have hP : (fun r => nd y (dir4 a b e g) (ccC 1 r)) =
          ![flipR y a, y, flipR y b, flipR y e] := by
        funext r; fin_cases r
        · exact nd_A y
        · exact nd_Y y
        · exact nd_B y
        · exact nd_E y
      show hdest (nd y (dir4 a b e g) cA) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 1 r)) (nd y (dir4 a b e g) cA) 1)) =
        nd y (dir4 a b e g) cAG
      rw [hP, nd_A, nd_AG y hga, hK, hdest_some]; rfl
    · have hP : (fun r => nd y (dir4 a b e g) (ccC 2 r)) =
          ![y, flipR y b, flipR y e, flipR (flipR y a) g] := by
        funext r; fin_cases r
        · exact nd_Y y
        · exact nd_B y
        · exact nd_E y
        · exact nd_AG y hga
      show hdest (nd y (dir4 a b e g) cY) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 2 r)) (nd y (dir4 a b e g) cY) 1)) =
        nd y (dir4 a b e g) (cR bb)
      rw [hP, nd_Y, hR, hdest_some]
      rcases hRr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (nd_B y).symm
      · exact (nd_E y).symm
    · show hdest (nd y (dir4 a b e g) cB) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 3 r)) (nd y (dir4 a b e g) cB) 1)) =
        nd y (dir4 a b e g) cB
      rw [hT 3 (by decide), nd_B, hW]; rfl
    · show hdest (nd y (dir4 a b e g) cAG) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 4 r)) (nd y (dir4 a b e g) cAG) 1)) =
        nd y (dir4 a b e g) cAG
      rw [hT 4 (by decide), nd_AG y hga, hX]; rfl
  have hst : (fun r => nd y (dir4 a b e g) (orbC bb 0 r)) = ![y, flipR y a, y, flipR y b] := by
    funext r; fin_cases r
    · exact nd_Y y
    · exact nd_A y
    · exact nd_Y y
    · exact nd_B y
  have := lasso_never u hd (by norm_num) y hinj plC ccC cvC (cdC bb) (fun _ => 1) hrule
    (orbC bb) nxC acC clsC (pmC bb) trC 0 rfl (tabC bb)
  rwa [hst] at this

/-! ## The main case -/

/-- In `T = y+b, y+e, y+a+g`: the robot at y+b stays; the pendant stays. -/
theorem path3_bad_clawOut_qLeaf_rLeaf_wStay_xStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (r : Fin d) (hr : r = b ∨ r = e)
    (hR : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] y 1) = some r)
    (hW : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = none)
    (hX : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hRr : ((r = b ∨ r = e) → ∃ bb : Bool, (bb = true ∧ r = b) ∨ (bb = false ∧ r = e)) := by
    rintro (hb | he)
    · exact ⟨true, Or.inl ⟨rfl, hb⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, he⟩⟩
  obtain ⟨bb, hbb⟩ := hRr hr
  refine ⟨4, by norm_num, ![y, flipR y a, y, flipR y b], fun j => ?_, ⟨1, rfl⟩, ⟨0, rfl⟩,
    ⟨3, rfl⟩, frozenT u hd y a b e hab hea heb hC g hga hgb hge hK r bb hbb hR hW hX⟩
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQLeafRLeafWStayXStay
