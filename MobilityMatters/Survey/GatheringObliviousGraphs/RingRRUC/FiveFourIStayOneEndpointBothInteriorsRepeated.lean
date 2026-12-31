module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStayOneEndpointBothInteriorsRepeated` → PROVED.
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

The stub of hub task #1631 recorded STATED ONLY; the theorem is now proved.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), one singleton endpoint, both interiors repeated | `fiveFour_iStayOneEndpointBothInteriorsRepeated` | PROVED |

The adversary's run, in signed offsets `d` (node `y + sign b * d`) from the hole `y`.  Two
robots `a₁ ≠ a₂` of the repeated endpoint `1` are picked; the groups, in the order of
activation, are `A'` (the other robots at `1`, possibly none), `B` (every robot at `2`), `D`
(the robot at `4`), `a₁`, `C` (every robot at `3`) and `a₂`.  At the starts of the epochs
`0..4` a robot of a group stands at
`A' 1,2,2,1,0`, `B 2,2,2,1,0`, `D 4,3,2,1,0`, `a₁ 1,0,4,0,1`, `C 3,2,1,1,0`, `a₂ 1,1,2,3,4`,
and epoch `4` leads to the positions of epoch `2` turned by `+3`, so epochs `2, 3, 4` repeat
forever, each round turned by `3`.  The moves used are `0` (inward), `I`, `S` (stay), `E`/`1`
(outward), `V`, `V'` and `W` (the isolated robot of a split shape; its view is symmetric, so
the orientation picks either physical direction whatever the rule answers).  The table is
checked by `decide` (`pf_check`), for both answers of `W`: every view is one of the rule's
given answers, the groups `A'`, `B`, `C` (of any size) move only onto occupied nodes, and at
least two nodes are occupied at every round, so the robots never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The signed offset, from the hole, of a robot of group `g` at the start of epoch phase `i`. The groups in index order are `A'` (the other robots at `1`), `B` (every robot at `2`), `D` (the robot at `4`), `a1`, `C` (every robot at `3`) and `a2`; the rows give, for `i = 0, 1, 2, 3, 4`, the offsets `1, 2, 2, 1, 0`, `2, 2, 2, 1, 0`, `4, 3, 2, 1, 0`, `1, 0, 4, 0, 1`, `3, 2, 1, 1, 0` and `1, 1, 2, 3, 4`. -/
def pf_T : Fin 6 → Fin 5 → ZMod 5 :=
  ![![1, 2, 2, 1, 0], ![2, 2, 2, 1, 0], ![4, 3, 2, 1, 0], ![1, 0, 4, 0, 1], ![3, 2, 1, 1, 0],
    ![1, 1, 2, 3, 4]]
/-- The base orientation for group `g` at epoch phase `i`, before the adjustment for a `W` view made by `pf_U`. Indexed by the same six groups and five phases as `pf_T`. -/
def pf_U0 : Fin 6 → Fin 5 → Bool :=
  ![![true, false, true, true, true], ![true, false, true, true, true],
    ![false, false, true, true, true], ![true, true, true, true, true],
    ![false, true, true, true, true], ![true, true, true, true, true]]
/-- The view index, in `Fin 12`, of a robot of group `g` at epoch phase `i`. The index selects the occupancy pattern in `pf_pat` and the move in `pf_mv`; index `11` is the `W` view. -/
def pf_H : Fin 6 → Fin 5 → Fin 12 :=
  ![![0, 1, 10, 10, 2], ![1, 1, 10, 10, 2], ![0, 0, 10, 10, 2], ![4, 4, 11, 5, 3],
    ![0, 10, 2, 10, 10], ![1, 5, 3, 11, 5]]
/-- The orientation: at a `W` view it follows the rule's answer `wf` (`W` moves forwards). -/
def pf_U (wf : Bool) (g : Fin 6) (i : Fin 5) : Bool :=
  if pf_H g i = 11 && !wf then !pf_U0 g i else pf_U0 g i
/-- The occupancy pattern for view index `e : Fin 12`: for a signed offset `z : ZMod 5`, `pf_pat e z` is `1` when offset `z` is occupied in that view and `0` otherwise. The patterns are the twelve views named in the hypotheses of `fiveFour_iStayOneEndpointBothInteriorsRepeated`. -/
def pf_pat : Fin 12 → ZMod 5 → ℕ :=
  ![fun z => if z = -1 then 0 else 1,
    fun z => if z = -2 then 0 else 1,
    fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 then 1 else 0,
    fun z => if z = 0 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0]
/-- The move answered by the rule for view index `e : Fin 12`, given whether the rule answers `W` forwards (`wf = true`) or backwards (`wf = false`). For indices `0` through `10` the move is fixed; index `11`, the `W` view, is `.fwd` when `wf` holds and `.bwd` otherwise. -/
def pf_mv (wf : Bool) : Fin 12 → Move :=
  ![.fwd, .stay, .stay, .fwd, .bwd, .fwd, .fwd, .fwd, .bwd, .bwd, .bwd,
    if wf then .fwd else .bwd]
/-- The groups that may hold several robots (`A'`, `B`, `C`). -/
def pf_mult : Fin 6 → Bool := ![true, true, false, false, true, false]
/-- The next epoch phase after phase `i : Fin 5`: `0` to `1`, `1` to `2`, `2` to `3`, `3` to `4` and `4` to `2`, so phases `2, 3, 4` repeat. -/
def pf_phs : Fin 5 → Fin 5 := ![1, 2, 3, 4, 2]
/-- A state: the epoch shape and the turn of the ring. -/
def pf_nxt (s : Fin 5 × ZMod 5) : Fin 5 × ZMod 5 :=
  (pf_phs s.1, s.2 + if s.1 = 4 then 3 else 0)
/-- The state after `m` epoch steps, starting from `(0, 0)`: the first component is the epoch phase and the second is the accumulated turn of the ring, advanced by `pf_nxt` at each step. -/
def pf_st : ℕ → Fin 5 × ZMod 5
  | 0 => (0, 0)
  | m + 1 => pf_nxt (pf_st m)
/-- The signed offset, from the hole, of a robot of group `g` in state `s`: the base offset `pf_T g s.1` for the state's epoch phase, shifted by the state's turn `s.2`. -/
def pf_V (g : Fin 6) (s : Fin 5 × ZMod 5) : ZMod 5 := pf_T g s.1 + s.2
/-- Whether offset `x` is occupied in state `s`, as seen for the group `ga` being activated. Either `x` is `ga`'s own current offset `pf_V ga s`, or `x` is the offset of some other group `h != 0`, taken at `pf_nxt s` when `h < ga` (that group has already been activated in this epoch) and at `s` otherwise. -/
abbrev pf_Occ (ga : Fin 6) (s : Fin 5 × ZMod 5) (x : ZMod 5) : Prop :=
  x = pf_V ga s ∨
    ∃ h : Fin 6, h ≠ 0 ∧ x = (if h < ga then pf_V h (pf_nxt s) else pf_V h s)

/-- The signed offset of a robot of group `g` after `m` activations. -/
def pf_val (g : Fin 6) (m : ℕ) : ZMod 5 := pf_V g (pf_st m)

/-- The offset of a robot of group `g` after `m + 1` activations is its offset in the next state `pf_nxt (pf_st m)`, by the definition of `pf_val`. -/
private theorem pf_val_succ (g : Fin 6) (m : ℕ) :
    pf_val g (m + 1) = pf_V g (pf_nxt (pf_st m)) := rfl

/-- At the initial state `pf_st 0 = (0, 0)`, a robot of group `g` stands at its phase-`0` base offset `pf_T g 0`. -/
private theorem pf_val_zero (g : Fin 6) : pf_val g 0 = pf_T g 0 := by
  show pf_T g 0 + 0 = _
  exact add_zero _


set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
/-- The finite check behind `pf_check`, for every answer `wf` to `W`, every activating group `ga`, every epoch phase `i` and every turn `M`. It records that the occupied offsets around `ga`'s position in state `(i, M)` are exactly `pf_pat (pf_H ga i)`; that the next position of `ga` is reached by the move `pf_mv wf (pf_H ga i)` under orientation `pf_U wf ga i`; that a multi-robot group (`pf_mult ga = true`) moves onto a node already occupied in `(i, M)`; that for `ga != 0` the next position of group `0` is occupied in `(i, M)`; and that at least two distinct nodes are occupied in `(i, M)`. Proved by `decide +kernel`. -/
private theorem pf_check0 : ∀ wf : Bool, ∀ ga : Fin 6, ∀ i : Fin 5, ∀ M : ZMod 5,
    (∀ z : ZMod 5, pf_Occ ga (i, M) (pf_V ga (i, M) + sign (pf_U wf ga i) * z) ↔
        pf_pat (pf_H ga i) z = 1) ∧
    pf_V ga (pf_nxt (i, M)) =
        pf_V ga (i, M) + sign (pf_U wf ga i) * (pf_mv wf (pf_H ga i)).delta ∧
    (pf_mult ga = true → pf_Occ ga (i, M) (pf_V ga (pf_nxt (i, M)))) ∧
    (ga ≠ 0 → pf_Occ ga (i, M) (pf_V 0 (pf_nxt (i, M)))) ∧
    (∃ x y, x ≠ y ∧ pf_Occ ga (i, M) x ∧ pf_Occ ga (i, M) y) := by
  decide +kernel

private theorem pf_check (wf : Bool) (ga : Fin 6) (s : Fin 5 × ZMod 5) :
    (∀ z : ZMod 5, pf_Occ ga s (pf_V ga s + sign (pf_U wf ga s.1) * z) ↔
        pf_pat (pf_H ga s.1) z = 1) ∧
    pf_V ga (pf_nxt s) =
        pf_V ga s + sign (pf_U wf ga s.1) * (pf_mv wf (pf_H ga s.1)).delta ∧
    (pf_mult ga = true → pf_Occ ga s (pf_V ga (pf_nxt s))) ∧
    (ga ≠ 0 → pf_Occ ga s (pf_V 0 (pf_nxt s))) ∧
    (∃ x y, x ≠ y ∧ pf_Occ ga s x ∧ pf_Occ ga s y) :=
  pf_check0 wf ga s.1 s.2

private theorem pf_pat01 : ∀ e z, pf_pat e z = 0 ∨ pf_pat e z = 1 := by decide +kernel

private theorem pf_high : ∀ g : Fin 6, pf_mult g ≠ true → g = 2 ∨ g = 3 ∨ g = 5 := by decide

/-- The four occupied nodes have one singleton endpoint and both interiors repeated. -/
theorem fiveFour_iStayOneEndpointBothInteriorsRepeated (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (h2 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 2})
    (h3 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  revert h1 h2 h3 h4
  intro hA _ _ h4s
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hh hpop hA h4s h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI
  replace h0 : alg.move 5 (fun z : ZMod 5 => if z = -1 then 0 else 1) = .fwd := h0
  replace h1 : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd := h1
  replace hT : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 then 1 else 0) = .fwd := hT
  replace hT' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0) = .bwd := hT'
  replace hD : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 then 1 else 0) = .fwd := hD
  replace hD' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -2 then 1 else 0) = .bwd := hD'
  replace hS : alg.move 5 (fun z : ZMod 5 => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay := hS
  replace hV : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd := hV
  replace hV' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd :=
    hV'
  replace hEf : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd :=
    hEf
  replace hW : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay :=
    hW
  replace hI : alg.move 5 (fun z : ZMod 5 => if z = -2 then 0 else 1) = .stay := hI
  obtain ⟨wf, hWf⟩ : ∃ wf : Bool,
      alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) =
        if wf then .fwd else .bwd := by
    cases hc : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0)
    · exact absurd hc hW
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have hmvAll : ∀ e : Fin 12, alg.move 5 (pf_pat e) = pf_mv wf e := by
    intro e
    fin_cases e
    exacts [h0, hI, hS, hEf, h1, hV, hD, hT, hT', hD', hV', hWf]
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
  have hDu (i j : Fin alg.robots) (hi : s i = 4) (hj : s j = 4) : i = j :=
    h4s (show start alg.robots i = y + sign b * 4 by rw [hstart, hi])
      (show start alg.robots j = y + sign b * 4 by rw [hstart, hj])
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  -- The groups, in the order of activation: `A'`, `B`, `D`, `a₁`, `C`, `a₂`.
  let grp : Fin alg.robots → Fin 6 := fun j =>
    if j = ja1 then 3 else if j = ja2 then 5 else if s j = 1 then 0 else if s j = 2 then 1
      else if s j = 3 then 4 else 2
  have hgrp0 (j : Fin alg.robots) : pf_T (grp j) 0 = s j := by
    show pf_T (if j = ja1 then 3 else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 2 then 1 else if s j = 3 then 4 else 2) 0 = s j
    split_ifs with e1 e2 e3 e4 e5
    · rw [e1, hja1]; rfl
    · rw [e2, hja2]; rfl
    · rw [e3]; rfl
    · rw [e4]; rfl
    · rw [e5]; rfl
    · rcases nodes (s j) with h | h | h | h | h
      · exact absurd h (hs0 j)
      · exact absurd h e3
      · exact absurd h e4
      · exact absurd h e5
      · rw [h]; rfl
  have hg2 (j : Fin alg.robots) (h : grp j = 2) : s j = 4 := by
    have := hgrp0 j; rw [h] at this; exact this.symm
  have hg3 (j : Fin alg.robots) (h : grp j = 3) : j = ja1 := by
    by_contra e1
    have h' : (if j = ja1 then (3 : Fin 6) else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 2 then 1 else if s j = 3 then 4 else 2) = 3 := h
    rw [ite_eq_right e1] at h'
    split_ifs at h' <;> exact absurd h' (by decide)
  have hg5 (j : Fin alg.robots) (h : grp j = 5) : j = ja2 := by
    by_contra e2
    have h' : (if j = ja1 then (3 : Fin 6) else if j = ja2 then 5 else if s j = 1 then 0
      else if s j = 2 then 1 else if s j = 3 then 4 else 2) = 5 := h
    rw [ite_eq_right e2] at h'
    split_ifs at h' <;> exact absurd h' (by decide)
  have hwit : ∀ g : Fin 6, g ≠ 0 → ∃ l, grp l = g := by
    have ga1 : grp ja1 = 3 := ite_eq_left rfl
    have ga2 : grp ja2 = 5 := by
      show (if ja2 = ja1 then (3 : Fin 6) else if ja2 = ja2 then 5 else _) = 5
      rw [ite_eq_right (Ne.symm h12), ite_eq_left rfl]
    have hrest (j : Fin alg.robots) (h : s j ≠ 1) :
        grp j = (if s j = 2 then 1 else if s j = 3 then 4 else 2) := by
      show (if j = ja1 then (3 : Fin 6) else if j = ja2 then 5 else if s j = 1 then 0
        else if s j = 2 then 1 else if s j = 3 then 4 else 2) = _
      have n1 : ¬ j = ja1 := fun e => h (by rw [e]; exact hja1)
      have n2 : ¬ j = ja2 := fun e => h (by rw [e]; exact hja2)
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right h]
    have gB : grp jB = 1 := by rw [hrest jB (by rw [hjB]; decide), hjB]; decide
    have gC : grp jC = 4 := by rw [hrest jC (by rw [hjC]; decide), hjC]; decide
    have gD : grp jD = 2 := by rw [hrest jD (by rw [hjD]; decide), hjD]; decide
    intro g hg
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by revert g; decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [⟨jB, gB⟩, ⟨jD, gD⟩, ⟨ja1, ga1⟩, ⟨jC, gC⟩, ⟨ja2, ga2⟩]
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
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := pf_val (grp j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := pf_U wf (grp j) (pf_st (f t j)).1
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  -- The occupied offsets at round `t`.
  have hocc (t : ℕ) : ∀ x, (∃ l, q t l = x) ↔
      pf_Occ (grp (act t)) (pf_st (t / alg.robots)) x := by
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    rw [hc]
    have hchk := pf_check wf (grp (act t)) (pf_st c)
    intro x
    constructor
    · rintro ⟨l, rfl⟩
      rcases lt_trichotomy (grp l) (grp (act t)) with h | h | h
      · show pf_val (grp l) (f t l) ∈ {x | pf_Occ _ _ x}
        rw [f_lt t c hc l h, pf_val_succ]
        by_cases h0l : grp l = 0
        · rw [h0l]
          exact hchk.2.2.2.1 (fun e => by rw [e] at h; exact absurd h (Fin.not_lt_zero _))
        · exact Or.inr ⟨grp l, h0l, by rw [ite_eq_left h]⟩
      · rcases f_any t c hc l with hf | hf
        · show pf_val (grp l) (f t l) ∈ {x | pf_Occ _ _ x}
          rw [hf, h]; exact Or.inl rfl
        · by_cases hlow : pf_mult (grp (act t)) = true
          · show pf_val (grp l) (f t l) ∈ {x | pf_Occ _ _ x}
            rw [hf, pf_val_succ, h]; exact hchk.2.2.1 hlow
          · exfalso
            have hla : l = act t := by
              rcases pf_high _ hlow with e | e | e
              · exact hDu l (act t) (hg2 l (h.trans e)) (hg2 _ e)
              · exact (hg3 l (h.trans e)).trans (hg3 _ e).symm
              · exact (hg5 l (h.trans e)).trans (hg5 _ e).symm
            rw [hla, f_self t c hc] at hf
            omega
      · show pf_val (grp l) (f t l) ∈ {x | pf_Occ _ _ x}
        rw [f_gt t c hc l h]
        refine Or.inr ⟨grp l, fun e => ?_, by rw [ite_eq_right (lt_asymm h)]; rfl⟩
        rw [e] at h; exact absurd h (Fin.not_lt_zero _)
    · rintro (hx | ⟨g, hg0, hx⟩)
      · exact ⟨act t, by
          show pf_val (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx]; rfl⟩
      · obtain ⟨l, hl⟩ := hwit g hg0
        rcases lt_trichotomy g (grp (act t)) with h | h | h
        · refine ⟨l, ?_⟩
          show pf_val (grp l) (f t l) = x
          rw [f_lt t c hc l (hl ▸ h), pf_val_succ, hl, hx, ite_eq_left h]
        · refine ⟨act t, ?_⟩
          show pf_val (grp (act t)) (f t (act t)) = x
          rw [f_self t c hc, hx, h, ite_eq_right (lt_irrefl _)]; rfl
        · refine ⟨l, ?_⟩
          show pf_val (grp l) (f t l) = x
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
    show y + sign b * pf_val (grp j) (f 0 j) = start alg.robots j
    rw [h0f, pf_val_zero, hgrp0 j, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    have hfs := f_self t c hc
    have hchk := pf_check wf (grp (act t)) (pf_st c)
    have hoc := hocc t
    rw [hc] at hoc
    exact step t _ (by show pf_val _ (f t (act t)) = _; rw [hfs]; rfl) _
      (by show pf_U wf _ (pf_st (f t (act t))).1 = _; rw [hfs])
      _ _ (hmvAll _) (pf_pat01 _) (fun z => (hoc _).trans (hchk.1 z))
      (by
        show pf_val _ (f (t + 1) (act t)) = _
        rw [f_next, hfs, pf_val_succ]
        exact hchk.2.1)
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    show y + sign b * pf_val (grp j) (f (t + 1) j) = y + sign b * pf_val (grp j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have hchk := pf_check wf (grp (act t)) (pf_st (t / alg.robots))
    obtain ⟨x, x', hxx, hx, hx'⟩ := hchk.2.2.2.2
    obtain ⟨l, hl⟩ := (hocc t x).2 hx
    obtain ⟨l', hl'⟩ := (hocc t x').2 hx'
    apply hxx
    have he : pos t l = pos t l' := hg l l'
    change y + sign b * q t l = y + sign b * q t l' at he
    rw [← hl, ← hl']
    linear_combination (sign b : ZMod 5) * he - (q t l - q t l') * hsb

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
