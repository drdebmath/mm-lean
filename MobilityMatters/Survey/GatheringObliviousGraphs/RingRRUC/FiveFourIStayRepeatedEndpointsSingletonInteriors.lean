module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStayRepeatedEndpointsSingletonInteriors` → PROVED.
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

The stub of hub task #1632 recorded STATED ONLY; the theorem is now proved.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), both endpoints repeated, both interiors singleton | `fiveFour_iStayRepeatedEndpointsSingletonInteriors` | PROVED |

The adversary's run, in signed offsets `d` (node `y + sign b * d`) from the hole `y`.  A robot
`a₂` of the repeated endpoint `1` and two robots `d₁ ≠ d₂` of the repeated endpoint `4` are
picked; the groups are `D'` (the other robots at `4`, possibly none), `A` (the other robots at
`1`, at least one), `B` (the robot at `2`), `a₂`, `C` (the robot at `3`), `d₁`, `d₂`, and the
order activates them in this sequence.  After `m` activations a robot of a group stands at
`D' 4,3,3,3`, `A 1,2,3,3`, `B 2,2,3,3`, `a₂ 1,2,3,3`, `C 3,3,2,3`, `d₁ 4,0,4,4`, `d₂ 4,4,0,1`
for `m = 0..3`.  In the first round the endpoint `1` empties, so `d₁` leaves the triple `2,3,4`
outward to `0` and the support changes to the four nodes with hole `1`, where `d₂` stays (`I`).
From `m = 3` on every robot moves one node forwards per activation (the shape of a pair
`{x, x + 1}` and the isolated node `x - 2` turns, using `V'`, `D'`, `1`).  The moves used are `0`
(inward), `I`, `S` (stay), `E`/`1` (outward), `V'` and `D'`; `D'` may be empty.  The table is
checked by `decide` (`oes_check`): every view is one of the rule's given answers, and at least
two nodes are occupied at every round, so the robots never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The signed-offset table for the seven robot groups, in activation order `D'`, `A`, `B`, `a₂`, `C`, `d₁`, `d₂` (rows `0` through `6`), at phases `0` through `3`. Each entry is the group's signed offset from the hole `y` after that many activations, as listed in the module header. -/
def oes_T_FiveFourIStayRepeatedEndpointsSingletonInteriors : Fin 7 → Fin 4 → ZMod 5 :=
  ![![4, 3, 3, 3], ![1, 2, 3, 3], ![2, 2, 3, 3], ![1, 2, 3, 3], ![3, 3, 2, 3], ![4, 0, 4, 4],
    ![4, 4, 0, 1]]
/-- The signed offset of group `g` at phase `i` with round counter `M`. For `i.val < 3` it is the table entry `oes_T g i` and `M` is ignored; at phase `3` it is `oes_T g 3 + M - 3`, so the offset advances by one for each increment of `M` past the first three phases. -/
def oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors (g : Fin 7) (i : Fin 4) (M : ZMod 5) : ZMod 5 :=
  if i.val < 3 then oes_T_FiveFourIStayRepeatedEndpointsSingletonInteriors g i else oes_T_FiveFourIStayRepeatedEndpointsSingletonInteriors g 3 + M - 3
/-- The successor phase of `i`, capped at `3`: `⟨min (i.val + 1) 3, _⟩`. Thus phases `0`, `1`, `2` advance to `1`, `2`, `3`, and phase `3` stays at `3`. -/
def oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors (i : Fin 4) : Fin 4 := ⟨min (i.val + 1) 3, by omega⟩
/-- The orientation-sign table for the seven groups (rows `0` through `6`) at phases `0` through `3`, used through `sign (oes_U ga i)` when expressing a viewed offset relative to the robot's own position. -/
def oes_U_FiveFourIStayRepeatedEndpointsSingletonInteriors : Fin 7 → Fin 4 → Bool :=
  ![![false, true, true, false], ![true, true, true, false], ![true, true, true, false],
    ![true, true, true, false], ![false, false, true, false], ![false, false, false, false],
    ![false, false, false, false]]
/-- The view/move-table index for group `ga` at phase `i`: `oes_pat (oes_H ga i)` gives the occupancy pattern for that view and `oes_mv (oes_H ga i)` gives the move the rule makes from it. -/
def oes_H_FiveFourIStayRepeatedEndpointsSingletonInteriors : Fin 7 → Fin 4 → Fin 7 :=
  ![![0, 1, 1, 5], ![0, 0, 1, 5], ![1, 0, 1, 5], ![0, 0, 1, 5], ![2, 3, 0, 5], ![4, 0, 2, 6],
    ![1, 4, 4, 4]]
/-- The occupancy pattern for view entry `e`: for a signed relative offset `z`, `oes_pat e z` is `1` when the node at that offset is occupied in the corresponding view and `0` otherwise. -/
def oes_pat_FiveFourIStayRepeatedEndpointsSingletonInteriors : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = -1 then 0 else 1,
    fun z => if z = -2 then 0 else 1,
    fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = -2 then 1 else 0]
/-- The move for view entry `e`: `.fwd` for entries `0` and `3`, `.stay` for entries `1` and `2`, and `.bwd` for entries `4`, `5` and `6`. -/
def oes_mv_FiveFourIStayRepeatedEndpointsSingletonInteriors : Fin 7 → Move := ![.fwd, .stay, .stay, .fwd, .bwd, .bwd, .bwd]
/-- Whether `x` is occupied in the view of group `ga` at phase `i` with counter `M`. Either `x` is `ga`'s own current offset `oes_V ga i M`, or `x` is the offset of some group `h ≠ 0` (group `0`, `D'`, is left out because it may be empty): if `h < ga` then `h` has already been activated in this round, so its post-activation offset `oes_V h (oes_phs i) (M + 1)` is used; otherwise its current offset `oes_V h i M` is used. -/
abbrev oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors (ga : Fin 7) (i : Fin 4) (M x : ZMod 5) : Prop :=
  x = oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M ∨
    ∃ h : Fin 7, h ≠ 0 ∧ x = (if h < ga then oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors h (oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors i) (M + 1) else oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors h i M)

/-- The phase after `m` activations: `⟨min m 3, _⟩`, so phases `0`, `1`, `2`, `3` for `m = 0, 1, 2` and every `m ≥ 3`. -/
def oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (m : ℕ) : Fin 4 := ⟨min m 3, by omega⟩

/-- The signed offset of a robot of group `g` after `m` activations. -/
def oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (g : Fin 7) (m : ℕ) : ZMod 5 := oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors g (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m) (m : ZMod 5)

/-- Advancing the activation count by one advances the phase by `oes_phs`, including at the cap: `oes_ph (m + 1) = oes_phs (oes_ph m)` for every `m`. -/
private theorem oes_ph_succ (m : ℕ) : oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (m + 1) = oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m) := by
  apply Fin.ext
  show min (m + 1) 3 = min (min m 3 + 1) 3
  omega

/-- The offset of group `g` after `m + 1` activations, expressed from its state after `m` activations: the phase advances by `oes_phs` and the counter `(m : ZMod 5)` advances by `1`. -/
private theorem oes_val_succ (g : Fin 7) (m : ℕ) :
    oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors g (m + 1) = oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors g (oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m)) ((m : ZMod 5) + 1) := by
  unfold oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors; rw [oes_ph_succ]; push_cast; rfl

/-- When `(oes_ph m).val < 3`, the activation count `m` is below the phase cap, so `m` and `(oes_ph m).val` are equal as natural numbers and hence have the same image in `ZMod 5`. -/
private theorem oes_cons (m : ℕ) (h : (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m).val < 3) :
    ((m : ℕ) : ZMod 5) = (((oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m).val : ℕ) : ZMod 5) := by
  have hv : (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors m).val = min m 3 := rfl
  rw [hv] at h ⊢
  rw [Nat.min_eq_left (by omega)]

private theorem oes_val_zero (g : Fin 7) : oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors g 0 = oes_T_FiveFourIStayRepeatedEndpointsSingletonInteriors g 0 := rfl


set_option maxRecDepth 100000 in
private theorem oes_check : ∀ ga : Fin 7, ∀ i : Fin 4, ∀ M : ZMod 5,
    (i.val < 3 → M = (i.val : ZMod 5)) →
    (∀ z : ZMod 5, oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M (oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M + sign (oes_U_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i) * z) ↔
        oes_pat_FiveFourIStayRepeatedEndpointsSingletonInteriors (oes_H_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i) z = 1) ∧
    oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors ga (oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors i) (M + 1) =
        oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M + sign (oes_U_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i) * (oes_mv_FiveFourIStayRepeatedEndpointsSingletonInteriors (oes_H_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i)).delta ∧
    (ga.val < 2 → oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M (oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors ga (oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors i) (M + 1))) ∧
    (ga ≠ 0 → oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M (oes_V_FiveFourIStayRepeatedEndpointsSingletonInteriors 0 (oes_phs_FiveFourIStayRepeatedEndpointsSingletonInteriors i) (M + 1))) ∧
    (∃ x y, x ≠ y ∧ oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M x ∧ oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors ga i M y) := by
  decide +kernel

private theorem oes_pat01 : ∀ e z, oes_pat_FiveFourIStayRepeatedEndpointsSingletonInteriors e z = 0 ∨ oes_pat_FiveFourIStayRepeatedEndpointsSingletonInteriors e z = 1 := by decide +kernel

private theorem oes_high : ∀ g : Fin 7, ¬ g.val < 2 → g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by decide

/-- The four occupied nodes have both endpoints repeated and both interiors singleton. -/
theorem fiveFour_iStayRepeatedEndpointsSingletonInteriors (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (h3 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  revert h1 h2 h3 h4
  intro hA hB hC hDD
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hh hpop hA hB hC hDD h0 h1 hS hV' hD' hEf hI
  replace h0 : alg.move 5 (fun z : ZMod 5 => if z = -1 then 0 else 1) = .fwd := h0
  replace h1 : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd := h1
  replace hD' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -2 then 1 else 0) = .bwd := hD'
  replace hS : alg.move 5 (fun z : ZMod 5 => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay := hS
  replace hV' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd := hV'
  replace hEf : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd :=
    hEf
  replace hI : alg.move 5 (fun z : ZMod 5 => if z = -2 then 0 else 1) = .stay := hI
  have hmvAll : ∀ e : Fin 7, alg.move 5 (oes_pat_FiveFourIStayRepeatedEndpointsSingletonInteriors e) = oes_mv_FiveFourIStayRepeatedEndpointsSingletonInteriors e := by
    intro e
    fin_cases e
    exacts [h0, hI, hS, hEf, h1, hV', hD']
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
  obtain ⟨jd1, jd2, hd12, hjd1, hjd2⟩ : ∃ i j : Fin alg.robots, i ≠ j ∧ s i = 4 ∧ s j = 4 := by
    simp only [Set.Subsingleton, not_forall] at hDD
    obtain ⟨i, hi, j, hj, hij⟩ := hDD
    exact ⟨i, j, hij, hsx i 4 hi, hsx j 4 hj⟩
  obtain ⟨jB, hjB⟩ := hsocc 2 (by decide)
  obtain ⟨jC, hjC⟩ := hsocc 3 (by decide)
  have hBu (i j : Fin alg.robots) (hi : s i = 2) (hj : s j = 2) : i = j :=
    hB (show start alg.robots i = y + sign b * 2 by rw [hstart, hi])
      (show start alg.robots j = y + sign b * 2 by rw [hstart, hj])
  have hCu (i j : Fin alg.robots) (hi : s i = 3) (hj : s j = 3) : i = j :=
    hC (show start alg.robots i = y + sign b * 3 by rw [hstart, hi])
      (show start alg.robots j = y + sign b * 3 by rw [hstart, hj])
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  have hneq (i j : Fin alg.robots) (h : s i ≠ s j) : i ≠ j := fun e => h (by rw [e])
  -- The groups, in the order of activation: `D'`, `A`, `B`, `a₂`, `C`, `d₁`, `d₂`.
  let grp : Fin alg.robots → Fin 7 := fun j =>
    if j = ja2 then 3 else if j = jd1 then 5 else if j = jd2 then 6 else if s j = 1 then 1
      else if s j = 2 then 2 else if s j = 3 then 4 else 0
  have hgrp : ∀ j, grp j = (if j = ja2 then 3 else if j = jd1 then 5 else if j = jd2 then 6
      else if s j = 1 then 1 else if s j = 2 then 2 else if s j = 3 then 4 else 0) := fun _ => rfl
  have hgrp0 (j : Fin alg.robots) : oes_T_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) 0 = s j := by
    rw [hgrp]
    split_ifs with e1 e2 e3 e4 e5 e6
    · rw [e1, hja2]; rfl
    · rw [e2, hjd1]; rfl
    · rw [e3, hjd2]; rfl
    · rw [e4]; rfl
    · rw [e5]; rfl
    · rw [e6]; rfl
    · rcases nodes (s j) with h | h | h | h | h
      · exact absurd h (hs0 j)
      · exact absurd h e4
      · exact absurd h e5
      · exact absurd h e6
      · rw [h]; rfl
  have hg2 (j : Fin alg.robots) (h : grp j = 2) : s j = 2 := by
    have := hgrp0 j; rw [h] at this; exact this.symm
  have hg4 (j : Fin alg.robots) (h : grp j = 4) : s j = 3 := by
    have := hgrp0 j; rw [h] at this; exact this.symm
  have hg3 (j : Fin alg.robots) (h : grp j = 3) : j = ja2 := by
    by_contra e
    rw [hgrp] at h
    split_ifs at h <;> exact absurd h (by decide)
  have hg5 (j : Fin alg.robots) (h : grp j = 5) : j = jd1 := by
    by_contra e
    rw [hgrp] at h
    split_ifs at h <;> exact absurd h (by decide)
  have hg6 (j : Fin alg.robots) (h : grp j = 6) : j = jd2 := by
    by_contra e
    rw [hgrp] at h
    split_ifs at h <;> exact absurd h (by decide)
  have hwit : ∀ g : Fin 7, g ≠ 0 → ∃ l, grp l = g := by
    have g1 : grp ja1 = 1 := by
      rw [hgrp, ite_eq_right h12, ite_eq_right (hneq _ _ (by rw [hja1, hjd1]; decide)),
        ite_eq_right (hneq _ _ (by rw [hja1, hjd2]; decide)), ite_eq_left hja1]
    have g2 : grp jB = 2 := by
      rw [hgrp, ite_eq_right (hneq _ _ (by rw [hjB, hja2]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hjd1]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hjd2]; decide)), ite_eq_right (by rw [hjB]; decide),
        ite_eq_left hjB]
    have g3 : grp ja2 = 3 := by rw [hgrp, ite_eq_left rfl]
    have g4 : grp jC = 4 := by
      rw [hgrp, ite_eq_right (hneq _ _ (by rw [hjC, hja2]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjC, hjd1]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjC, hjd2]; decide)), ite_eq_right (by rw [hjC]; decide),
        ite_eq_right (by rw [hjC]; decide), ite_eq_left hjC]
    have g5 : grp jd1 = 5 := by
      rw [hgrp, ite_eq_right (hneq _ _ (by rw [hjd1, hja2]; decide)), ite_eq_left rfl]
    have g6 : grp jd2 = 6 := by
      rw [hgrp, ite_eq_right (hneq _ _ (by rw [hjd2, hja2]; decide)), ite_eq_right hd12.symm, ite_eq_left rfl]
    intro g hg
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by revert g; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨ja1, g1⟩, ⟨jB, g2⟩, ⟨ja2, g3⟩, ⟨jC, g4⟩, ⟨jd1, g5⟩, ⟨jd2, g6⟩]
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
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := oes_U_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (f t j))
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  -- The occupied offsets at round `t`.
  have hocc (t : ℕ) : ∀ x, (∃ l, q t l = x) ↔
      oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp (act t)) (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (t / alg.robots)) ((t / alg.robots : ℕ) : ZMod 5) x := by
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    rw [hc]
    have hcons := oes_cons c
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors c) (c : ZMod 5) hcons
    intro x
    constructor
    · rintro ⟨l, rfl⟩
      rcases lt_trichotomy (grp l) (grp (act t)) with h | h | h
      · show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors _ _ _ x}
        rw [f_lt t c hc l h, oes_val_succ]
        by_cases h0l : grp l = 0
        · rw [h0l]
          exact hchk.2.2.2.1 (fun e => by rw [e] at h; exact absurd h (Fin.not_lt_zero _))
        · exact Or.inr ⟨grp l, h0l, by rw [ite_eq_left h]⟩
      · rcases f_any t c hc l with hf | hf
        · show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors _ _ _ x}
          rw [hf, h]; exact Or.inl rfl
        · by_cases hlow : (grp (act t)).val < 2
          · show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors _ _ _ x}
            rw [hf, oes_val_succ, h]; exact hchk.2.2.1 hlow
          · exfalso
            have hla : l = act t := by
              rcases oes_high _ hlow with e | e | e | e | e
              · exact hBu l (act t) (hg2 l (h.trans e)) (hg2 _ e)
              · exact (hg3 l (h.trans e)).trans (hg3 _ e).symm
              · exact hCu l (act t) (hg4 l (h.trans e)) (hg4 _ e)
              · exact (hg5 l (h.trans e)).trans (hg5 _ e).symm
              · exact (hg6 l (h.trans e)).trans (hg6 _ e).symm
            rw [hla, f_self t c hc] at hf
            omega
      · show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) ∈ {x | oes_Occ_FiveFourIStayRepeatedEndpointsSingletonInteriors _ _ _ x}
        rw [f_gt t c hc l h]
        refine Or.inr ⟨grp l, fun e => ?_, by rw [ite_eq_right (lt_asymm h)]; rfl⟩
        rw [e] at h; exact absurd h (Fin.not_lt_zero _)
    · rintro (hx | ⟨g, hg0, hx⟩)
      · exact ⟨act t, by
          show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx]; rfl⟩
      · obtain ⟨l, hl⟩ := hwit g hg0
        rcases lt_trichotomy g (grp (act t)) with h | h | h
        · refine ⟨l, ?_⟩
          show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) = x
          rw [f_lt t c hc l (hl ▸ h), oes_val_succ, hl, hx, ite_eq_left h]
        · refine ⟨act t, ?_⟩
          show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx, h, ite_eq_right (lt_irrefl _)]; rfl
        · refine ⟨l, ?_⟩
          show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp l) (f t l) = x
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
    show y + sign b * oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) (f 0 j) = start alg.robots j
    rw [h0f, oes_val_zero, hgrp0 j, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    have hfs := f_self t c hc
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors c) (c : ZMod 5) (oes_cons c)
    have hoc := hocc t
    rw [hc] at hoc
    exact step t _ (by show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors _ (f t (act t)) = _; rw [hfs]; rfl) _
      (by show oes_U_FiveFourIStayRepeatedEndpointsSingletonInteriors _ (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (f t (act t))) = _; rw [hfs])
      _ _ (hmvAll _) (oes_pat01 _) (fun z => (hoc _).trans (hchk.1 z))
      (by
        show oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors _ (f (t + 1) (act t)) = _
        rw [f_next, hfs, oes_val_succ]
        exact hchk.2.1)
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    show y + sign b * oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) (f (t + 1) j) = y + sign b * oes_val_FiveFourIStayRepeatedEndpointsSingletonInteriors (grp j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have hchk := oes_check (grp (act t)) (oes_ph_FiveFourIStayRepeatedEndpointsSingletonInteriors (t / alg.robots)) _ (oes_cons _)
    obtain ⟨x, x', hxx, hx, hx'⟩ := hchk.2.2.2.2
    obtain ⟨l, hl⟩ := (hocc t x).2 hx
    obtain ⟨l', hl'⟩ := (hocc t x').2 hx'
    apply hxx
    have he : pos t l = pos t l' := hg l l'
    change y + sign b * q t l = y + sign b * q t l' at he
    rw [← hl, ← hl']
    linear_combination (sign b : ZMod 5) * he - (q t l - q t l') * hsb

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
