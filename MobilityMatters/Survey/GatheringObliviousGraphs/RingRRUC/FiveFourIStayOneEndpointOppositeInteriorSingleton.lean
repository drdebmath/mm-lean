module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStayOneEndpointOppositeInteriorSingleton` → PROVED.
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

The stub of hub task #1630 recorded STATED ONLY; the theorem is now proved.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), singleton endpoint, its interior repeated, opposite interior singleton | `fiveFour_iStayOneEndpointOppositeInteriorSingleton` | PROVED |

The adversary's run, in signed offsets `d` (node `y + sign b * d`) from the hole `y`.  Two
robots `a₁ ≠ a₂` of the repeated endpoint `1` are picked; the groups are `A'` (the other robots
at `1`), `C` (at `3`), `D` (at `4`), `B` (the robot at `2`), `a₁`, `a₂`, and the order activates
them in this sequence.  After `m` activations a robot of a group stands at
`A' 1,2,2,2`, `C 3,3,2,2`, `D 4,3,2,2`, `B 2,2,3,2`, `a₁ 1,0,1,1`, `a₂ 1,1,0,4` for `m = 0..3`,
and from `m = 3` on every robot moves one node backwards per activation (the shape of a pair
`{x - 1, x}` and the isolated node `x + 2` turns, using `V`, `D`, `E`).  The moves used are
`0` (inward), `I`, `S` (stay), `E`/`1` (outward), `V` and `D`; `A'` may be empty.  The table is
checked by `decide` (`oes_check`): every view is one of the rule's given answers, and at least
two nodes are occupied at every round, so the robots never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The base signed-offset table, indexed by group `g : Fin 6` and phase `i : Fin 4`. The entries give the offset `d` (node `y + sign b * d`) for the first three phases; phase `3` is used as the base value in `oes_V`, with the `M`-dependent adjustment made there. -/
def oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton : Fin 6 → Fin 4 → ZMod 5 :=
  ![![1, 2, 2, 2], ![3, 3, 2, 2], ![4, 3, 2, 2], ![2, 2, 3, 2], ![1, 0, 1, 1], ![1, 1, 0, 4]]
/-- The signed offset of a robot of group `g` in phase `i`, for the parameter `M : ZMod 5`. For `i.val < 3` this is the table entry `oes_T g i`; at the capped phase `3` it is `oes_T g 3 + 3 - M`, so the offset drifts with `M`. -/
def oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton (g : Fin 6) (i : Fin 4) (M : ZMod 5) : ZMod 5 :=
  if i.val < 3 then oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton g i else oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton g 3 + 3 - M
/-- The successor phase of `i : Fin 4`, capped at `3`: `⟨min (i.val + 1) 3, _⟩`. -/
def oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton (i : Fin 4) : Fin 4 := ⟨min (i.val + 1) 3, by omega⟩
/-- The sign-flag table, indexed by group `g : Fin 6` and phase `i : Fin 4`. Its entry `oes_U g i` is used through `sign (oes_U g i)` to orient the offsets `z` in the view and move characterisations in `oes_check`. -/
def oes_U_FiveFourIStayOneEndpointOppositeInteriorSingleton : Fin 6 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, false, false, false], ![false, false, false, false],
    ![false, false, false, false], ![false, true, false, false], ![true, false, false, false]]
/-- The pattern/move index table, indexed by group `g : Fin 6` and phase `i : Fin 4`. The entry `oes_H g i : Fin 7` selects both the view pattern `oes_pat (oes_H g i)` and the move `oes_mv (oes_H g i)` for that group and phase. -/
def oes_H_FiveFourIStayOneEndpointOppositeInteriorSingleton : Fin 6 → Fin 4 → Fin 7 :=
  ![![0, 1, 1, 5], ![1, 0, 1, 5], ![0, 0, 1, 5], ![2, 4, 0, 5], ![3, 0, 2, 6], ![1, 3, 3, 3]]
/-- The seven view patterns, indexed by `e : Fin 7`. For an offset `z : ZMod 5` relative to the acting robot, `oes_pat e z` is `1` when `z` is occupied under pattern `e` and `0` otherwise. -/
def oes_pat_FiveFourIStayOneEndpointOppositeInteriorSingleton : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = -1 then 0 else 1,
    fun z => if z = -2 then 0 else 1,
    fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 then 1 else 0]
/-- The move paired with each pattern index `e : Fin 7`: `.fwd`, `.stay`, `.stay`, `.fwd`, `.bwd`, `.fwd`, `.fwd` in order. In `oes_check`, `oes_V ga (oes_phs i) (M + 1)` is `oes_V ga i M` shifted by `sign (oes_U ga i) * (oes_mv (oes_H ga i)).delta`. -/
def oes_mv_FiveFourIStayOneEndpointOppositeInteriorSingleton : Fin 7 → Move := ![.fwd, .stay, .stay, .fwd, .bwd, .fwd, .fwd]
/-- Whether `x : ZMod 5` is occupied in the round described by acting group `ga`, phase `i` and parameter `M`. Either `x = oes_V ga i M`, the acting robot's own offset, or `x = oes_V h (oes_phs i) (M + 1)` for some `h ≠ 0` with `h < ga` (an earlier group that has already advanced), or `x = oes_V h i M` for some `h ≠ 0` with `h ≥ ga` (a group not yet advanced). -/
abbrev oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton (ga : Fin 6) (i : Fin 4) (M x : ZMod 5) : Prop :=
  x = oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M ∨
    ∃ h : Fin 6, h ≠ 0 ∧ x = (if h < ga then oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton h (oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton i) (M + 1) else oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton h i M)

/-- The phase after `m` activations, capped at `3`: `⟨min m 3, _⟩` as an element of `Fin 4`. -/
def oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (m : ℕ) : Fin 4 := ⟨min m 3, by omega⟩

/-- The signed offset of a robot of group `g` after `m` activations. -/
def oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (g : Fin 6) (m : ℕ) : ZMod 5 := oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton g (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m) (m : ZMod 5)

/-- Advancing the activation count by one advances the phase by one step under the cap: `oes_ph (m + 1) = oes_phs (oes_ph m)`. -/
private theorem oes_ph_succ (m : ℕ) : oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (m + 1) = oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m) := by
  apply Fin.ext
  show min (m + 1) 3 = min (min m 3 + 1) 3
  omega

/-- The signed offset after one more activation: `oes_val g (m + 1)` uses the successor phase `oes_phs (oes_ph m)` and the incremented parameter `(m : ZMod 5) + 1` in `oes_V`. -/
private theorem oes_val_succ (g : Fin 6) (m : ℕ) :
    oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton g (m + 1) = oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton g (oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m)) ((m : ZMod 5) + 1) := by
  unfold oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton; rw [oes_ph_succ]; push_cast; rfl

/-- When the hypothesis `h : (oes_ph m).val < 3` holds, the capped phase has not saturated, so `(oes_ph m).val` is `m` itself and the casts agree: `((m : ℕ) : ZMod 5) = (((oes_ph m).val : ℕ) : ZMod 5)`. -/
private theorem oes_cons (m : ℕ) (h : (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m).val < 3) :
    ((m : ℕ) : ZMod 5) = (((oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m).val : ℕ) : ZMod 5) := by
  have hv : (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton m).val = min m 3 := rfl
  rw [hv] at h ⊢
  rw [Nat.min_eq_left (by omega)]

private theorem oes_val_zero (g : Fin 6) : oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton g 0 = oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton g 0 := rfl


set_option maxRecDepth 100000 in
private theorem oes_check : ∀ ga : Fin 6, ∀ i : Fin 4, ∀ M : ZMod 5,
    (i.val < 3 → M = (i.val : ZMod 5)) →
    (∀ z : ZMod 5, oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M (oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M + sign (oes_U_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i) * z) ↔
        oes_pat_FiveFourIStayOneEndpointOppositeInteriorSingleton (oes_H_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i) z = 1) ∧
    oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton ga (oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton i) (M + 1) =
        oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M + sign (oes_U_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i) * (oes_mv_FiveFourIStayOneEndpointOppositeInteriorSingleton (oes_H_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i)).delta ∧
    (ga.val < 3 → oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M (oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton ga (oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton i) (M + 1))) ∧
    (ga ≠ 0 → oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M (oes_V_FiveFourIStayOneEndpointOppositeInteriorSingleton 0 (oes_phs_FiveFourIStayOneEndpointOppositeInteriorSingleton i) (M + 1))) ∧
    (∃ x y, x ≠ y ∧ oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M x ∧ oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton ga i M y) := by
  decide +kernel

private theorem oes_pat01 : ∀ e z, oes_pat_FiveFourIStayOneEndpointOppositeInteriorSingleton e z = 0 ∨ oes_pat_FiveFourIStayOneEndpointOppositeInteriorSingleton e z = 1 := by decide +kernel

private theorem oes_high : ∀ g : Fin 6, ¬ g.val < 3 → g = 3 ∨ g = 4 ∨ g = 5 := by decide

/-- The four occupied nodes have one singleton endpoint, its interior repeated, opposite interior singleton. -/
theorem fiveFour_iStayOneEndpointOppositeInteriorSingleton (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots)
    (y : ZMod w.n) (b : Bool)
    (hh : ∀ j, w.start alg.robots j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay)
    (h1 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 1})
    (h2 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 2})
    (h3 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  revert h1 h2 h3 h4
  intro hA hB _ _
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hh hpop hA hB h0 h1 hS hV hD hEf hI
  replace h0 : alg.move 5 (fun z : ZMod 5 => if z = -1 then 0 else 1) = .fwd := h0
  replace h1 : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd := h1
  replace hD : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 then 1 else 0) = .fwd := hD
  replace hS : alg.move 5 (fun z : ZMod 5 => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay := hS
  replace hV : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd := hV
  replace hEf : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd :=
    hEf
  replace hI : alg.move 5 (fun z : ZMod 5 => if z = -2 then 0 else 1) = .stay := hI
  have hmvAll : ∀ e : Fin 7, alg.move 5 (oes_pat_FiveFourIStayOneEndpointOppositeInteriorSingleton e) = oes_mv_FiveFourIStayOneEndpointOppositeInteriorSingleton e := by
    intro e
    fin_cases e
    exacts [h0, hI, hS, hEf, h1, hV, hD]
  have hkpos : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hsb : (sign b : ZMod 5) * sign b = 1 := sign_mul_self b
  -- Signed offsets from the hole.
  let s : Fin alg.robots → ZMod 5 := fun j => sign b * (start alg.robots j - y)
  have hstart (j : Fin alg.robots) : start alg.robots j = y + sign b * s j := by
    show _ = y + sign b * (sign b * (start alg.robots j - y))
    linear_combination (y - start alg.robots j) * hsb
  have hs0 (j : Fin alg.robots) : s j ≠ 0 := by
    intro h; apply hh j; rw [hstart j, h, mul_zero, add_zero]
  have hsx (j : Fin alg.robots) (x : ZMod 5) (hj : start alg.robots j = y + sign b * x) :
      s j = x := by
    show sign b * (start alg.robots j - y) = x
    rw [hj]; linear_combination x * hsb
  have hsocc (x : ZMod 5) (hx : x ≠ 0) : ∃ j, s j = x := by
    have hne : y + sign b * x ≠ y := by
      intro he; apply hx
      linear_combination (sign b : ZMod 5) * he - x * hsb
    obtain ⟨j, hj⟩ := hpop _ hne
    exact ⟨j, hsx j x hj⟩
  obtain ⟨ja1, ja2, h12, hja1, hja2⟩ : ∃ i j : Fin alg.robots, i ≠ j ∧ s i = 1 ∧ s j = 1 := by
    simp only [Set.Subsingleton, not_forall] at hA
    obtain ⟨i, hi, j, hj, hij⟩ := hA
    exact ⟨i, j, hij, hsx i 1 hi, hsx j 1 hj⟩
  obtain ⟨jB, hjB⟩ := hsocc 2 (by decide)
  obtain ⟨jC, hjC⟩ := hsocc 3 (by decide)
  obtain ⟨jD, hjD⟩ := hsocc 4 (by decide)
  have hBu (i j : Fin alg.robots) (hi : s i = 2) (hj : s j = 2) : i = j :=
    hB (show start alg.robots i = y + sign b * 2 by rw [hstart, hi])
      (show start alg.robots j = y + sign b * 2 by rw [hstart, hj])
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  -- The groups, in the order of activation: `A'`, `C`, `D`, `B`, `a₁`, `a₂`.
  let grp : Fin alg.robots → Fin 6 := fun j =>
    if j = ja1 then 4 else if j = ja2 then 5 else if s j = 1 then 0 else if s j = 3 then 1
      else if s j = 4 then 2 else 3
  have hgrp0 (j : Fin alg.robots) : oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) 0 = s j := by
    show oes_T_FiveFourIStayOneEndpointOppositeInteriorSingleton (if j = ja1 then 4 else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 3 then 1 else if s j = 4 then 2 else 3) 0 = s j
    by_cases e1 : j = ja1
    · rw [ite_eq_left e1, e1, hja1]; rfl
    rw [ite_eq_right e1]
    by_cases e2 : j = ja2
    · rw [ite_eq_left e2, e2, hja2]; rfl
    rw [ite_eq_right e2]
    rcases nodes (s j) with h | h | h | h | h
    · exact absurd h (hs0 j)
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide), h]
      rfl
    · rw [ite_eq_right (by rw [h]; decide), ite_eq_left h, h]; rfl
    · rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide), ite_eq_left h, h]; rfl
  have hg3 (j : Fin alg.robots) (h : grp j = 3) : s j = 2 := by
    have := hgrp0 j; rw [h] at this; exact this.symm
  have hg4 (j : Fin alg.robots) (h : grp j = 4) : j = ja1 := by
    by_contra e1
    have h' : (if j = ja1 then (4 : Fin 6) else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 3 then 1 else if s j = 4 then 2 else 3) = 4 := h
    rw [ite_eq_right e1] at h'
    split_ifs at h' <;> exact absurd h' (by decide)
  have hg5 (j : Fin alg.robots) (h : grp j = 5) : j = ja2 := by
    by_contra e2
    have h' : (if j = ja1 then (4 : Fin 6) else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 3 then 1 else if s j = 4 then 2 else 3) = 5 := h
    rw [ite_eq_right e2] at h'
    split_ifs at h' <;> exact absurd h' (by decide)
  have hwit : ∀ g : Fin 6, g ≠ 0 → ∃ l, grp l = g := by
    have ga1 : grp ja1 = 4 := ite_eq_left rfl
    have ga2 : grp ja2 = 5 := by
      show (if ja2 = ja1 then (4 : Fin 6) else if ja2 = ja2 then 5 else _) = 5
      rw [ite_eq_right (Ne.symm h12), ite_eq_left rfl]
    have hne1 (j : Fin alg.robots) (h : s j ≠ 1) : j ≠ ja1 := fun e => h (e ▸ hja1)
    have hne2 (j : Fin alg.robots) (h : s j ≠ 1) : j ≠ ja2 := fun e => h (e ▸ hja2)
    have gC : grp jC = 1 := by
      show (if jC = ja1 then (4 : Fin 6) else if jC = ja2 then 5 else if s jC = 1 then 0
        else if s jC = 3 then 1 else _) = 1
      rw [ite_eq_right (hne1 jC (by rw [hjC]; decide)), ite_eq_right (hne2 jC (by rw [hjC]; decide)),
        ite_eq_right (by rw [hjC]; decide), ite_eq_left hjC]
    have gD : grp jD = 2 := by
      show (if jD = ja1 then (4 : Fin 6) else if jD = ja2 then 5 else if s jD = 1 then 0
        else if s jD = 3 then 1 else if s jD = 4 then 2 else 3) = 2
      rw [ite_eq_right (hne1 jD (by rw [hjD]; decide)), ite_eq_right (hne2 jD (by rw [hjD]; decide)),
        ite_eq_right (by rw [hjD]; decide), ite_eq_right (by rw [hjD]; decide), ite_eq_left hjD]
    have gB : grp jB = 3 := by
      show (if jB = ja1 then (4 : Fin 6) else if jB = ja2 then 5 else if s jB = 1 then 0
        else if s jB = 3 then 1 else if s jB = 4 then 2 else 3) = 3
      rw [ite_eq_right (hne1 jB (by rw [hjB]; decide)), ite_eq_right (hne2 jB (by rw [hjB]; decide)),
        ite_eq_right (by rw [hjB]; decide), ite_eq_right (by rw [hjB]; decide),
        ite_eq_right (by rw [hjB]; decide)]
    intro g hg
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by revert g; decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [⟨jC, gC⟩, ⟨jD, gD⟩, ⟨jB, gB⟩, ⟨ja1, ga1⟩, ⟨ja2, ga2⟩]
  -- The order: by group.
  let key : Fin alg.robots → ℕ := fun j => (grp j).val
  let π := Tuple.sort key
  let rank (j : Fin alg.robots) : ℕ := (π.symm j).val
  let act (t : ℕ) : Fin alg.robots := π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩
  have rank_act (t : ℕ) : rank (act t) = t % alg.robots := by simp [rank, act]
  let f (t : ℕ) (j : Fin alg.robots) : ℕ := cv_flips alg.robots (rank j) t
  have f_lt (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots)
      (h : grp l < grp (act t)) : f t l = c + 1 := by
    have hr : rank l < t % alg.robots := by
      rw [← rank_act t]; exact cv_place_lt key l (act t) h
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c + 1
    rw [ite_eq_left hr, hc]
  have f_gt (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots)
      (h : grp (act t) < grp l) : f t l = c := by
    have hr : ¬ rank l < t % alg.robots := by
      rw [← rank_act t]; exact Nat.lt_asymm (cv_place_lt key (act t) l h)
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c
    rw [ite_eq_right hr, hc, Nat.add_zero]
  have f_self (t c : ℕ) (hc : t / alg.robots = c) : f t (act t) = c := by
    show t / alg.robots + (if rank (act t) < t % alg.robots then 1 else 0) = c
    rw [rank_act, ite_eq_right (lt_irrefl _), hc, Nat.add_zero]
  have f_any (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots) :
      f t l = c ∨ f t l = c + 1 := by
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c ∨
      t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c + 1
    rw [hc]; split_ifs <;> simp
  have f_next (t : ℕ) : f (t + 1) (act t) = f t (act t) + 1 := by
    show cv_flips alg.robots (rank (act t)) (t + 1) = cv_flips alg.robots (rank (act t)) t + 1
    rw [rank_act]; exact cv_flips_self _ _ hk1
  have f_idle (t : ℕ) (l : Fin alg.robots) (h : l ≠ act t) : f (t + 1) l = f t l := by
    apply cv_flips_other _ _ _ hk1 (π.symm l).isLt
    intro he; apply h
    apply π.symm.injective; apply Fin.ext
    exact he.trans (rank_act t).symm
  -- The run in signed offsets, the effective orientation, and the actual run.
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := oes_U_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (f t j))
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  -- The occupied offsets at round `t`.
  have hocc (t : ℕ) : ∀ x, (∃ l, q t l = x) ↔
      oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp (act t)) (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (t / alg.robots)) ((t / alg.robots : ℕ) : ZMod 5) x := by
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    rw [hc]
    have hcons := oes_cons c
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton c) (c : ZMod 5) hcons
    intro x
    constructor
    · rintro ⟨l, rfl⟩
      rcases lt_trichotomy (grp l) (grp (act t)) with h | h | h
      · show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton _ _ _ x}
        rw [f_lt t c hc l h, oes_val_succ]
        by_cases h0l : grp l = 0
        · rw [h0l]
          exact hchk.2.2.2.1 (fun e => by rw [e] at h; exact absurd h (Fin.not_lt_zero _))
        · exact Or.inr ⟨grp l, h0l, by rw [ite_eq_left h]⟩
      · rcases f_any t c hc l with hf | hf
        · show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton _ _ _ x}
          rw [hf, h]; exact Or.inl rfl
        · by_cases hlow : (grp (act t)).val < 3
          · show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton _ _ _ x}
            rw [hf, oes_val_succ, h]; exact hchk.2.2.1 hlow
          · exfalso
            have hla : l = act t := by
              rcases oes_high _ hlow with e | e | e
              · exact hBu l (act t) (hg3 l (h.trans e)) (hg3 _ e)
              · exact (hg4 l (h.trans e)).trans (hg4 _ e).symm
              · exact (hg5 l (h.trans e)).trans (hg5 _ e).symm
            rw [hla, f_self t c hc] at hf
            omega
      · show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayOneEndpointOppositeInteriorSingleton _ _ _ x}
        rw [f_gt t c hc l h]
        refine Or.inr ⟨grp l, fun e => ?_, by rw [ite_eq_right (lt_asymm h)]; rfl⟩
        rw [e] at h; exact absurd h (Fin.not_lt_zero _)
    · rintro (hx | ⟨g, hg0, hx⟩)
      · exact ⟨act t, by
          show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx]; rfl⟩
      · obtain ⟨l, hl⟩ := hwit g hg0
        rcases lt_trichotomy g (grp (act t)) with h | h | h
        · refine ⟨l, ?_⟩
          show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) = x
          rw [f_lt t c hc l (hl ▸ h), oes_val_succ, hl, hx, ite_eq_left h]
        · refine ⟨act t, ?_⟩
          show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx, h, ite_eq_right (lt_irrefl _)]; rfl
        · refine ⟨l, ?_⟩
          show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp l) (f t l) = x
          rw [f_gt t c hc l (hl ▸ h), hl, hx, ite_eq_right (lt_asymm h)]; rfl
  have step (t : ℕ) (p : ZMod 5) (hp : q t (act t) = p) (uu : Bool) (hu : u t (act t) = uu)
      (V : ZMod 5 → ℕ) (mv : Move) (hmv : alg.move 5 V = mv)
      (hV01 : ∀ z, V z = 0 ∨ V z = 1)
      (hP : ∀ z, (∃ l, q t l = p + sign uu * z) ↔ V z = 1)
      (hnext : q (t + 1) (act t) = p + sign uu * mv.delta) :
      pos (t + 1) (act t) = dest .none alg (pos t) (orient t (act t)) (act t) := by
    have hpos : pos t (act t) = y + sign b * p := by
      show y + sign b * q t (act t) = _; rw [hp]
    have hor : orient t (act t) = (b == uu) := by
      show (b == u t (act t)) = _; rw [hu]
    have hVeq : (fun z => if V z = 1 then 1 else 0) = V := by
      funext z; rcases hV01 z with h | h <;> simp [h]
    have hv : view .none (pos t) (y + sign b * p) (b == uu) = V := by
      refine (cv_view_of (pos t) (y + sign b * p) (b == uu) (fun z => V z = 1) ?_).trans hVeq
      intro z
      show (∃ l, pos t l = y + sign b * p + sign (b == uu) * z) ↔ V z = 1
      rw [← hP z, sign_beq]
      constructor
      · rintro ⟨l, hl⟩
        refine ⟨l, ?_⟩
        change y + sign b * q t l = y + sign b * p + sign b * sign uu * z at hl
        linear_combination (sign b : ZMod 5) * hl - (q t l - p - sign uu * z) * hsb
      · rintro ⟨l, hl⟩
        refine ⟨l, ?_⟩
        show y + sign b * q t l = y + sign b * p + sign b * sign uu * z
        rw [hl]; ring
    unfold dest
    rw [hor, hpos, hv, hmv, sign_beq]
    show y + sign b * q (t + 1) (act t) = _
    rw [hnext]; ring
  refine ⟨{ pos := pos
            active := cv_sched alg.robots hkpos π
            orient := orient
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := by
              rw [hs, ho]
              exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    have h0f : f 0 j = 0 := by simp [f, cv_flips]
    show y + sign b * oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) (f 0 j) = start alg.robots j
    rw [h0f, oes_val_zero, hgrp0 j, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    have hfs := f_self t c hc
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton c) (c : ZMod 5) (oes_cons c)
    have hoc := hocc t
    rw [hc] at hoc
    exact step t _ (by show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton _ (f t (act t)) = _; rw [hfs]; rfl) _
      (by show oes_U_FiveFourIStayOneEndpointOppositeInteriorSingleton _ (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (f t (act t))) = _; rw [hfs])
      _ _ (hmvAll _) (oes_pat01 _) (fun z => (hoc _).trans (hchk.1 z))
      (by
        show oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton _ (f (t + 1) (act t)) = _
        rw [f_next, hfs, oes_val_succ]
        exact hchk.2.1)
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    show y + sign b * oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) (f (t + 1) j) = y + sign b * oes_val_FiveFourIStayOneEndpointOppositeInteriorSingleton (grp j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayOneEndpointOppositeInteriorSingleton (t / alg.robots)) _ (oes_cons _)
    obtain ⟨x, x', hxx, hx, hx'⟩ := hchk.2.2.2.2
    obtain ⟨l, hl⟩ := (hocc t x).2 hx
    obtain ⟨l', hl'⟩ := (hocc t x').2 hx'
    apply hxx
    have he : pos t l = pos t l' := hg l l'
    change y + sign b * q t l = y + sign b * q t l' at he
    rw [← hl, ← hl']
    linear_combination (sign b : ZMod 5) * he - (q t l - q t l') * hsb

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
