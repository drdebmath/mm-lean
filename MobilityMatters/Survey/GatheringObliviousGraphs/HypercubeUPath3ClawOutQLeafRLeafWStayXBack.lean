module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.NdTwo

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf out, claw centre onto a leaf, `hR` onto a leaf; in `T = y+b, y+e, y+a+g`: the robot at y+b stays; the pendant moves back towards the pair, along s ∈ {a, g} (onto y+g or y+a, making a nice star; a and g are symmetric in X)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1589 (`path3_bad_clawOut_qLeaf_rLeaf`, `HypercubeUPath3ClawOutQLeafRLeaf.lean`).
`T = {y+b, y+e, y+a+g}`: the pair `y+b, y+e` (distance 2, midpoints `y` and `y+b+e`) and the
pendant `y+a+g` (distance 3 from both, 2 from `y`).  `hW` is the answer of a pair robot in `T`
(robot at `y+b`, frame `1`): the robot at y+b stays. `hX` is the pendant's answer in `T` (robot at `y+a+g`, frame `1`): the pendant moves back towards the pair, along s ∈ {a, g} (onto y+g or y+a, making a nice star; a and g are symmetric in X).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qLeaf_rLeaf_wStay_xBack` | PROVED |
| the star run: one round to the star, then period 12 | `starRun` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQLeafRLeafWStayXBack

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN not_solves_of flipR_flipR)
/-! ## The star run -/

/-- The automorphism that fixes `y` and permutes the coordinates by `σ` sends the neighbour of
`y` along `i` to the neighbour along `σ i`. -/
theorem gA_flip1 {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (i : Fin d) :
    gA σ y y (flipR y i) = flipR y (σ i) := by
  rw [gA_flipR, gA_self]

/-- If the automorphism that fixes `y` and permutes the coordinates by `σ` also fixes the position
of every robot (`hc`) and the node `p` (`hp`), then the view from `p` is the same in the frames
`σ` and `1`. `starRun` uses it to change the direction of a move: the adversary picks the frame
`swap f g` for a star leaf and, if `s = a`, `swap a g` for the pendant. -/
theorem view_fix {d k : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (c : Fin k → Wd d) (p : Wd d)
    (hc : ∀ r, gA σ y y (c r) = c r) (hp : gA σ y y p = p) :
    hview .none c p σ = hview .none c p 1 := by
  have := view_gA σ 1 y y c c p (fun w =>
    ⟨fun ⟨r, hr⟩ => ⟨r, by rw [hc]; exact hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [← hc]; exact hr⟩⟩)
  rwa [hp, mul_one] at this

/-- The code of `y+b+g`. -/
def cBG : Cd := ![false, true, false, true]
/-- The code of `y+e+g`. -/
def cEG : Cd := ![false, false, true, true]

/-- Frames of the code cube (permutations of `a, b, e`, fixing `g`). -/
def plC : Fin 6 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- Classes: `0` the path seen from `y`, `1` the nice star seen from the leaf `y+a`,
`2` `T` seen from `y+b`, `3` `T` seen from the pendant `y+a+g`. -/
def ccC : Fin 4 → Fin 3 → Cd := ![![cA, cY, cB], ![cA, cB, cE], ![cB, cE, cAG], ![cB, cE, cAG]]
/-- The node of the active robot in each class: `y`, the leaf `y+a`, the pair robot `y+b`, the
pendant `y+a+g`. -/
def cvC : Fin 4 → Cd := ![cY, cA, cB, cAG]
/-- Where the active robot goes in each class: from `y` to `y+e`, from the leaf `y+a` to `y+a+g`,
the pair robot stays at `y+b`, and the pendant returns to `y+a`. -/
def cdC : Fin 4 → Cd := ![cE, cAG, cB, cA]

/-- Base frames: the star leaf uses `swap f g` (it leaves along `g`), the pendant uses `1`
(`s = g`) or `swap a g` (`s = a`), so that it returns to `y+a`. -/
def bfC {d : ℕ} (f g a : Fin d) (ss : Bool) : Fin 4 → Equiv.Perm (Fin d) :=
  ![1, Equiv.swap f g, 1, cond ss 1 (Equiv.swap a g)]

/-- The configurations of the star run, as codes of the robots `0, 1, 2`. Index `0` is the path.
From index `1` on, the star `y+a, y+b, y+e` occurs at `1`, `5` and `9`; after each of these the
robots `1`, `2` and `0`, in this order, go out along `g` and come back. -/
def orbC : Fin 13 → Fin 3 → Cd :=
  ![![cY, cA, cB], ![cE, cA, cB], ![cE, cAG, cB], ![cE, cAG, cB], ![cE, cAG, cB],
    ![cE, cA, cB], ![cE, cA, cBG], ![cE, cA, cBG], ![cE, cA, cBG],
    ![cE, cA, cB], ![cEG, cA, cB], ![cEG, cA, cB], ![cEG, cA, cB]]
/-- The next index: `0` leads into the cycle `1, 2, …, 12`, which closes from `12` to `1`. -/
def nxC : Fin 13 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1]
/-- The active robot at each index, in round-robin order `0, 1, 2`. -/
def acC : Fin 13 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]
/-- The class (index into `ccC`) of the active robot's situation at each index. -/
def clsC : Fin 13 → Fin 4 := ![0, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3]
/-- The frame of the code cube (index into `plC`) that carries the class to the configuration at
each index. -/
def pmC : Fin 13 → Fin 6 := ![0, 0, 0, 1, 0, 2, 3, 2, 2, 4, 5, 4, 4]
/-- The translation at each index: none is needed, as all automorphisms of the run fix `y`. -/
def trC : Fin 13 → Cd := fun _ => cY

/-- The table of the star run passes the check at all 13 indices, by `decide`. -/
theorem tabC : ∀ i, TabOk plC ccC cvC cdC orbC nxC acC clsC pmC trC i := by decide

/-- **The star run never gathers**: three robots on `y, x, z` (order `0, 1, 2`); `y → y+e`
(`hC`) makes the nice star, a leaf leaves along `g` (`hL` in the frame `swap f g`), the pair
robots stay (`hW`), the pendant returns (`hX`), and the star is back after 4 rounds. The three
robots leave in turn, so after the first round the run has period 12 (`nxC`). -/
theorem starRun (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (hW : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = none)
    (s : Fin d) (ss : Bool) (hss : (ss = true ∧ s = g) ∨ (ss = false ∧ s = a))
    (hX : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = some s) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by norm_num, ![y, flipR y a, flipR y b]⟩ := by
  have hinj : Function.Injective (dir4 a b e g) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [dir4, Ne.symm hab, Ne.symm hea, Ne.symm heb, Ne.symm hga, Ne.symm hgb, Ne.symm hge]
  have hT : (fun r => nd y (dir4 a b e g) (ccC 3 r)) =
      ![flipR y b, flipR y e, flipR (flipR y a) g] := by
    funext r; fin_cases r
    · exact nd_B y
    · exact nd_E y
    · exact nd_AG y hga
  have hT2 : (fun r => nd y (dir4 a b e g) (ccC 2 r)) =
      ![flipR y b, flipR y e, flipR (flipR y a) g] := hT
  have hrule : ∀ j, hdest (nd y (dir4 a b e g) (cvC j)) (bfC f g a ss j)
      (u.move d (hview .none (fun r => nd y (dir4 a b e g) (ccC j r)) (nd y (dir4 a b e g) (cvC j))
        (bfC f g a ss j))) = nd y (dir4 a b e g) (cdC j) := by
    intro j
    fin_cases j
    · have hP : (fun r => nd y (dir4 a b e g) (ccC 0 r)) = ![flipR y a, y, flipR y b] := by
        funext r; fin_cases r
        · exact nd_A y
        · exact nd_Y y
        · exact nd_B y
      show hdest (nd y (dir4 a b e g) cY) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 0 r)) (nd y (dir4 a b e g) cY) 1)) =
        nd y (dir4 a b e g) cE
      rw [hP, nd_Y, nd_E, hC, hdest_some]; rfl
    · have hP : (fun r => nd y (dir4 a b e g) (ccC 1 r)) =
          ![flipR y a, flipR y b, flipR y e] := by
        funext r; fin_cases r
        · exact nd_A y
        · exact nd_B y
        · exact nd_E y
      have hc : ∀ r, gA (Equiv.swap f g) y y (![flipR y a, flipR y b, flipR y e] r) =
          ![flipR y a, flipR y b, flipR y e] r := by
        intro r; fin_cases r
        · show gA _ y y (flipR y a) = flipR y a
          rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hfa.symm hga.symm]
        · show gA _ y y (flipR y b) = flipR y b
          rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hfb.symm hgb.symm]
        · show gA _ y y (flipR y e) = flipR y e
          rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hfe.symm hge.symm]
      have hp : gA (Equiv.swap f g) y y (flipR y a) = flipR y a := by
        rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hfa.symm hga.symm]
      show hdest (nd y (dir4 a b e g) cA) (Equiv.swap f g) (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 1 r)) (nd y (dir4 a b e g) cA) (Equiv.swap f g))) =
        nd y (dir4 a b e g) cAG
      rw [hP, nd_A, view_fix (Equiv.swap f g) y _ _ hc hp, hL, hdest_some, Equiv.swap_apply_left,
        nd_AG y hga]
    · show hdest (nd y (dir4 a b e g) cB) 1 (u.move d (hview .none
        (fun r => nd y (dir4 a b e g) (ccC 2 r)) (nd y (dir4 a b e g) cB) 1)) =
        nd y (dir4 a b e g) cB
      rw [hT2, nd_B, hW]; rfl
    · rcases hss with ⟨rfl, hsg⟩ | ⟨rfl, hsa⟩
      · rw [hsg] at hX
        show hdest (nd y (dir4 a b e g) cAG) 1 (u.move d (hview .none
          (fun r => nd y (dir4 a b e g) (ccC 3 r)) (nd y (dir4 a b e g) cAG) 1)) =
          nd y (dir4 a b e g) cA
        rw [hT, nd_AG y hga, hX, hdest_some, nd_A]
        exact flipR_flipR (flipR y a) g
      · rw [hsa] at hX
        have hc : ∀ r, gA (Equiv.swap a g) y y
            (![flipR y b, flipR y e, flipR (flipR y a) g] r) =
            ![flipR y b, flipR y e, flipR (flipR y a) g] r := by
          intro r; fin_cases r
          · show gA _ y y (flipR y b) = flipR y b
            rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hab.symm hgb.symm]
          · show gA _ y y (flipR y e) = flipR y e
            rw [gA_flip1, Equiv.swap_apply_of_ne_of_ne hea hge.symm]
          · show gA _ y y (flipR (flipR y a) g) = flipR (flipR y a) g
            rw [gA_flipR, gA_flip1, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact flipR_comm y g a
        have hp : gA (Equiv.swap a g) y y (flipR (flipR y a) g) = flipR (flipR y a) g := hc 2
        show hdest (nd y (dir4 a b e g) cAG) (Equiv.swap a g) (u.move d (hview .none
          (fun r => nd y (dir4 a b e g) (ccC 3 r)) (nd y (dir4 a b e g) cAG) (Equiv.swap a g))) =
          nd y (dir4 a b e g) cA
        rw [hT, nd_AG y hga, view_fix (Equiv.swap a g) y _ _ hc hp, hX, hdest_some,
          Equiv.swap_apply_left, nd_A]
        exact flipR_flipR (flipR y a) g
  have hst : (fun r => nd y (dir4 a b e g) (orbC 0 r)) = ![y, flipR y a, flipR y b] := by
    funext r; fin_cases r
    · exact nd_Y y
    · exact nd_A y
    · exact nd_B y
  have := lasso_never u hd (by norm_num) y hinj plC ccC cvC cdC (bfC f g a ss) hrule
    orbC nxC acC clsC pmC trC 0 rfl tabC
  rwa [hst] at this

/-- In `T = y+b, y+e, y+a+g`: the robot at y+b stays; the pendant moves back towards the pair, along s ∈ {a, g} (onto y+g or y+a, making a nice star; a and g are symmetric in X). -/
theorem path3_bad_clawOut_qLeaf_rLeaf_wStay_xBack (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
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
    (s : Fin d) (hs : s = a ∨ s = g)
    (hX : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = some s) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  obtain ⟨ss, hss⟩ : ∃ ss : Bool, (ss = true ∧ s = g) ∨ (ss = false ∧ s = a) := by
    rcases hs with hs | hs
    · exact ⟨false, Or.inr ⟨rfl, hs⟩⟩
    · exact ⟨true, Or.inl ⟨rfl, hs⟩⟩
  refine ⟨3, by norm_num, ![y, flipR y a, flipR y b], fun j => ?_, ⟨1, rfl⟩, ⟨0, rfl⟩,
    ⟨2, rfl⟩, starRun u hd y a b e hab hea heb hC f hfa hfb hfe hL g hga hgb hge hW s ss hss hX⟩
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQLeafRLeafWStayXBack
