module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Five-ring tower start: three-consecutive end can move inward

Navarra2025Oblivious, Theorem III.3, p.5 → `fiveTowerMoveS_manyFwd_rest_endIn` → PROVED.
This branch uses the no-multiplicity sequential round-robin model and the normalized tower start.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 2406).  Let `P = {0, 1}` and `P' = {0, -1}` be the views of a robot of a
two-node configuration on adjacent nodes.

* If not both `P ↦ fwd` and `P' ↦ bwd` (some robot of an adjacent pair can stay or move away),
  the adversary only avoids gathering: one activation gathers only when all other robots are on
  one node `y` next to the active robot and both orientations send it to `y`, which is exactly
  `P ↦ fwd ∧ P' ↦ bwd`.  Any order works.
* Otherwise (every robot of an adjacent pair toggles), the cyclic order sorts the robots by the
  key: `A` (a robot on `3`) first, then the robots on `1`, then those on `0`, then the other robots
  on `3` (`Tuple.sort`).  In the first epoch `A` goes `3 → 4` (`h3`, either side), the robots on `1`
  go to `0` (`hF1`, hole `2` behind them), and then the support is `{3, 4, 0}`: every remaining
  robot is an end of three consecutive nodes and goes inward to `4` (`hIn`), while the former
  robots of `1` keep `0` occupied.  After the epoch the robots of `1` are on `0`, all others on `4`.
  From then on every activation toggles a robot between `4` and `0`.  For `A`, a robot `B` from `1`
  and a robot `C` from `0` (in this cyclic order), `A, B` have the same position exactly when the
  epoch position `ρ` satisfies `0 < ρ ≤ ι(B)`, and `B, C` exactly when `ι(B) < ρ ≤ ι(C)`: never
  both, so the run is never gathered. -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def mfei_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem mfei_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (mfei_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng

/-! ### Facts on the 5-ring -/

/-- On the 5-ring, if the two orientations move by the same nonzero displacement `d` — `sign true * (m1.delta : ZMod 5) = d` and `sign false * (m2.delta : ZMod 5) = d` — then either `d = 1`, `m1 = .fwd` and `m2 = .bwd`, or `d = -1`, `m1 = .bwd` and `m2 = .fwd`. -/
theorem mfei_d5 (m1 m2 : Move) : ∀ d : ZMod 5, d ≠ 0 → sign true * (m1.delta : ZMod 5) = d →
    sign false * (m2.delta : ZMod 5) = d →
    (d = 1 ∧ m1 = .fwd ∧ m2 = .bwd) ∨ (d = -1 ∧ m1 = .bwd ∧ m2 = .fwd) := by
  cases m1 <;> cases m2 <;> decide

/-- For a position `p` and displacement `z` on the 5-ring, the four equivalences characterise when `p + sign true * z` or `p + sign false * z` stays at `p` or moves to `p + 1` or `p + -1`: the forward orientation reaches `p + 1` exactly for `z = 0 ∨ z = 1` and `p + -1` exactly for `z = 0 ∨ z = -1`, while the backward orientation interchanges the two cases. -/
theorem mfei_vP : ∀ (p z : ZMod 5),
    ((p + sign true * z = p ∨ p + sign true * z = p + 1) ↔ (z = 0 ∨ z = 1)) ∧
    ((p + sign false * z = p ∨ p + sign false * z = p + 1) ↔ (z = 0 ∨ z = -1)) ∧
    ((p + sign true * z = p ∨ p + sign true * z = p + -1) ↔ (z = 0 ∨ z = -1)) ∧
    ((p + sign false * z = p ∨ p + sign false * z = p + -1) ↔ (z = 0 ∨ z = 1)) := by decide

/-- From position `3` on the 5-ring, either orientation moves by `z` to one of `0`, `1` or `3` exactly when `z = 0 ∨ z = 2 ∨ z = 3`; the admissible `z` do not depend on `o`. -/
theorem mfei_dV3 : ∀ (o : Bool) (z : ZMod 5),
    ((3 : ZMod 5) + sign o * z = 0 ∨ (3 : ZMod 5) + sign o * z = 1 ∨
      (3 : ZMod 5) + sign o * z = 3) ↔ (z = 0 ∨ z = 2 ∨ z = 3) := by decide

/-- From position `1`, the backward orientation moves by `z` to `2` exactly when `z = -1`: equivalently, `1 + sign false * z ≠ 2` holds exactly when `¬ z = -1`. -/
theorem mfei_dF : ∀ z : ZMod 5, (1 : ZMod 5) + sign false * z ≠ 2 ↔ ¬ z = -1 := by decide

/-- The four equivalences describe, from positions `0` and `3` in either orientation, when the destination lies in `{3, 4, 0}`: from `0` with `sign false` and from `3` with `sign true` this happens exactly for `z = 0 ∨ z = 1 ∨ z = 2`, and from `0` with `sign true` and from `3` with `sign false` exactly for `z = 0 ∨ z = -1 ∨ z = -2`. -/
theorem mfei_dE : ∀ z : ZMod 5,
    (((0 : ZMod 5) + sign false * z = 3 ∨ (0 : ZMod 5) + sign false * z = 4 ∨
      (0 : ZMod 5) + sign false * z = 0) ↔ (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    (((0 : ZMod 5) + sign true * z = 3 ∨ (0 : ZMod 5) + sign true * z = 4 ∨
      (0 : ZMod 5) + sign true * z = 0) ↔ (z = 0 ∨ z = -1 ∨ z = -2)) ∧
    (((3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4 ∨
      (3 : ZMod 5) + sign true * z = 0) ↔ (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    (((3 : ZMod 5) + sign false * z = 3 ∨ (3 : ZMod 5) + sign false * z = 4 ∨
      (3 : ZMod 5) + sign false * z = 0) ↔ (z = 0 ∨ z = -1 ∨ z = -2)) := by decide

/-- The forward orientation from `4` stays in `{4, 0}` exactly for `z = 0 ∨ z = 1`, and from `0` stays in `{4, 0}` exactly for `z = 0 ∨ z = -1`. -/
theorem mfei_dT : ∀ z : ZMod 5,
    (((4 : ZMod 5) + sign true * z = 4 ∨ (4 : ZMod 5) + sign true * z = 0) ↔ (z = 0 ∨ z = 1)) ∧
    (((0 : ZMod 5) + sign true * z = 4 ∨ (0 : ZMod 5) + sign true * z = 0) ↔
      (z = 0 ∨ z = -1)) := by decide

/-! ### The case where a robot of an adjacent pair can stay or move away -/

/-- Suppose `alg` does not make both greedy moves: `htog` excludes `alg.move 5` sending the view `{0, 1}` to `.fwd` and the view `{0, -1}` to `.bwd`. If the configuration `c` is not gathered (`¬ Gathered c`), then some orientation `o` keeps the one-step update `mfei_step alg c r o` ungathered. Thus an activation of `r` need not gather. -/
theorem mfei_greedy (alg : RingProgram)
    (htog : ¬ (alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd))
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (hc : ¬ Gathered c) :
    ∃ o, ¬ Gathered (mfei_step alg c r o) := by
  by_contra hall
  push Not at hall
  obtain ⟨l0, hl0⟩ : ∃ l, l ≠ r := by
    by_contra h
    push Not at h
    exact hc fun i j => by rw [h i, h j]
  have hoth : ∀ o, ∀ l, l ≠ r → c l = dest .none alg c o r := by
    intro o l hl
    have := hall o l r
    unfold mfei_step at this
    rwa [Function.update_of_ne hl, Function.update_self] at this
  have hdy : ∀ o, dest .none alg c o r = c l0 := fun o => (hoth o l0 hl0).symm
  have hyp : c l0 ≠ c r := by
    intro e
    apply hc
    have : ∀ l, c l = c l0 := fun l => by
      by_cases hl : l = r
      · rw [hl]; exact e.symm
      · rw [hoth true l hl, hdy true]
    intro i j
    rw [this i, this j]
  have hocc : ∀ q, (∃ l, c l = q) ↔ (q = c r ∨ q = c r + (c l0 - c r)) := by
    intro q
    rw [show c r + (c l0 - c r) = c l0 by ring]
    constructor
    · rintro ⟨l, rfl⟩
      by_cases hl : l = r
      · left; rw [hl]
      · right; rw [hoth true l hl, hdy true]
    · rintro (rfl | rfl)
      · exact ⟨r, rfl⟩
      · exact ⟨l0, rfl⟩
  have hd : ∀ o, sign o * ((alg.move 5 (view .none c (c r) o)).delta : ZMod 5) = c l0 - c r := by
    intro o
    have := hdy o
    unfold dest at this
    rw [← this]
    ring
  rcases mfei_d5 _ _ (c l0 - c r) (sub_ne_zero.mpr hyp) (hd true) (hd false) with
    ⟨h1, m1, m2⟩ | ⟨h1, m1, m2⟩
  · rw [h1] at hocc
    have v1 : view .none c (c r) true = fun z => if z = 0 ∨ z = 1 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 1)
        (fun z => by rw [hocc]; exact (mfei_vP (c r) z).1)
    have v2 : view .none c (c r) false = fun z => if z = 0 ∨ z = -1 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = -1)
        (fun z => by rw [hocc]; exact (mfei_vP (c r) z).2.1)
    exact htog ⟨by rw [← v1]; exact m1, by rw [← v2]; exact m2⟩
  · rw [h1] at hocc
    have v1 : view .none c (c r) true = fun z => if z = 0 ∨ z = -1 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = -1)
        (fun z => by rw [hocc]; exact (mfei_vP (c r) z).2.2.1)
    have v2 : view .none c (c r) false = fun z => if z = 0 ∨ z = 1 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 1)
        (fun z => by rw [hocc]; exact (mfei_vP (c r) z).2.2.2)
    exact htog ⟨by rw [← v2]; exact m2, by rw [← v1]; exact m1⟩

/-! ### The toggle case: the sorted order -/

/-- The sorting key of the order: `A` first, then the robots on `1`, on `0`, on `3`. -/
def mfei_key {k : ℕ} (A : Fin k) (s : Fin k → ZMod 5) (j : Fin k) : ℕ :=
  if j = A then 0 else if s j = 1 then 1 else if s j = 0 then 2 else 3

/-- Where a robot stands after its activation of the first epoch. -/
def mfei_tgt {k : ℕ} (s : Fin k → ZMod 5) (j : Fin k) : ZMod 5 := if s j = 1 then 0 else 4

/-- The configuration after `t` activations of the first epoch. -/
def mfei_ph {k : ℕ} (σ : Equiv.Perm (Fin k)) (s : Fin k → ZMod 5) (t : ℕ) (j : Fin k) :
    ZMod 5 :=
  if (σ.symm j).val < t then mfei_tgt s j else s j

/-- The invariant of the later epochs, at epoch position `ρ`. -/
def mfei_inv2 {k : ℕ} (A B C : Fin k) (iB iC ρ : ℕ) (c : Fin k → ZMod 5) : Prop :=
  (∀ j, c j = 4 ∨ c j = 0) ∧ (c A = c B ↔ (0 < ρ ∧ ρ ≤ iB)) ∧ (c B = c C ↔ (iB < ρ ∧ ρ ≤ iC))

/-- Under `hall`, every robot of `s` lies on `0`, `1` or `3`. The sorting key `mfei_key A s j` therefore classifies `j` as: `0` exactly when `j = A`; `1` when `j ≠ A` and `s j = 1`; `2` when `j ≠ A` and `s j = 0`; or `3` when `j ≠ A` and `s j = 3`. -/
theorem mfei_key_cases {k : ℕ} (A : Fin k) (s : Fin k → ZMod 5)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (j : Fin k) :
    (mfei_key A s j = 0 ∧ j = A) ∨ (mfei_key A s j = 1 ∧ j ≠ A ∧ s j = 1) ∨
    (mfei_key A s j = 2 ∧ j ≠ A ∧ s j = 0) ∨ (mfei_key A s j = 3 ∧ j ≠ A ∧ s j = 3) := by
  unfold mfei_key
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h3⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, h1, ?_⟩))
    rcases hall j with h | h | h
    · exact absurd h h3
    · exact absurd h h2
    · exact h

/-- The first-epoch target `mfei_tgt s j` is `0` when `s j = 1` and `4` otherwise, so its value is always `4` or `0`. -/
theorem mfei_tgt_vals {k : ℕ} (s : Fin k → ZMod 5) (j : Fin k) :
    mfei_tgt s j = 4 ∨ mfei_tgt s j = 0 := by
  unfold mfei_tgt
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- An end of the three consecutive nodes `3, 4, 0` can be sent to `4`. -/
theorem mfei_endIn (alg : RingProgram)
    (hIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = 3 ∨ y = 4 ∨ y = 0)) (hr : c r = 0 ∨ c r = 3) :
    ∃ o, dest .none alg c o r = 4 := by
  rcases hr with hr | hr <;> rcases hIn with hI | hI
  · refine ⟨false, ?_⟩
    have hv : view .none c (c r) false = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 1 ∨ z = 2)
        (fun z => by rw [hocc, hr]; exact (mfei_dE z).1)
    unfold dest
    rw [hv, hI, hr]
    decide
  · refine ⟨true, ?_⟩
    have hv : view .none c (c r) true = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = -1 ∨ z = -2)
        (fun z => by rw [hocc, hr]; exact (mfei_dE z).2.1)
    unfold dest
    rw [hv, hI, hr]
    decide
  · refine ⟨true, ?_⟩
    have hv : view .none c (c r) true = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 1 ∨ z = 2)
        (fun z => by rw [hocc, hr]; exact (mfei_dE z).2.2.1)
    unfold dest
    rw [hv, hI, hr]
    decide
  · refine ⟨false, ?_⟩
    have hv : view .none c (c r) false = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 :=
      view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = -1 ∨ z = -2)
        (fun z => by rw [hocc, hr]; exact (mfei_dE z).2.2.2)
    unfold dest
    rw [hv, hI, hr]
    decide

/-- One activation of the first epoch. -/
theorem mfei_phase1 (alg : RingProgram) (s : Fin alg.robots → ZMod 5)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (A D B C : Fin alg.robots) (hA : s A = 3) (hD : s D = 3) (hB : s B = 1) (hC : s C = 0)
    (kA : mfei_key A s A = 0) (kB : mfei_key A s B = 1) (kC : mfei_key A s C = 2)
    (kD : mfei_key A s D = 3)
    (σ : Equiv.Perm (Fin alg.robots))
    (hle : ∀ i j, i ≤ j → mfei_key A s (σ i) ≤ mfei_key A s (σ j))
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (t : ℕ) (ht : t < alg.robots) :
    ∃ o, mfei_step alg (mfei_ph σ s t) (σ ⟨t, ht⟩) o = mfei_ph σ s (t + 1) := by
  generalize hrdef : σ ⟨t, ht⟩ = r
  have hr : (σ.symm r).val = t := by rw [← hrdef]; simp
  have hphr : mfei_ph σ s t r = s r := by simp [mfei_ph, hr]
  have upd : ∀ o, dest .none alg (mfei_ph σ s t) o r = mfei_tgt s r →
      mfei_step alg (mfei_ph σ s t) r o = mfei_ph σ s (t + 1) := by
    intro o h
    unfold mfei_step
    rw [h]
    funext j
    by_cases hj : j = r
    · subst hj
      rw [Function.update_self]
      simp [mfei_ph, hr]
    · rw [Function.update_of_ne hj]
      have hne : (σ.symm j).val ≠ t := fun e =>
        hj ((σ.symm_apply_eq.mp (Fin.ext e)).trans hrdef)
      unfold mfei_ph
      split_ifs <;> first | rfl | omega
  have hdone : ∀ j, mfei_key A s j < mfei_key A s r → mfei_ph σ s t j = mfei_tgt s j := by
    intro j hj
    have : (σ.symm j).val < t := by
      by_contra h
      have h' := hle ⟨t, ht⟩ (σ.symm j) (Fin.le_iff_val_le_val.mpr (by simp at h ⊢; omega))
      rw [hrdef, Equiv.apply_symm_apply] at h'
      omega
    simp [mfei_ph, this]
  have hnd : ∀ j, mfei_key A s r < mfei_key A s j → mfei_ph σ s t j = s j := by
    intro j hj
    have : ¬ (σ.symm j).val < t := by
      intro h
      have h' := hle (σ.symm j) ⟨t, ht⟩ (Fin.le_iff_val_le_val.mpr (by simp; omega))
      rw [hrdef, Equiv.apply_symm_apply] at h'
      omega
    simp [mfei_ph, this]
  have tA : mfei_tgt s A = 4 := by
    unfold mfei_tgt; rw [hA]; decide
  have tB : mfei_tgt s B = 0 := by unfold mfei_tgt; rw [hB]; decide
  rcases mfei_key_cases A s hall r with ⟨k0, hrA⟩ | ⟨k1, -, hs1⟩ | ⟨k2, -, hs0⟩ | ⟨k3, -, hs3⟩
  · -- `A` steps from `3` to `4`
    have hph : mfei_ph σ s t = s := by
      funext j
      unfold mfei_ph
      rw [ite_eq_right_iff]
      intro hj
      exfalso
      have h' := hle (σ.symm j) ⟨t, ht⟩ (Fin.le_iff_val_le_val.mpr (by simp; omega))
      rw [hrdef, Equiv.apply_symm_apply] at h'
      have hjA : j = A := by
        rcases mfei_key_cases A s hall j with ⟨_, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        all_goals omega
      rw [hjA, ← hrA, hr] at hj
      omega
    have hocc : ∀ y, (∃ l, s l = y) ↔ (y = 0 ∨ y = 1 ∨ y = 3) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩; exact hall l
      · rintro (rfl | rfl | rfl)
        · exact ⟨C, hC⟩
        · exact ⟨B, hB⟩
        · exact ⟨A, hA⟩
    have hsr : s r = 3 := by rw [hrA]; exact hA
    obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ h3 (3 : ZMod 5) 4 (Or.inr (by decide))
    refine ⟨o, upd o ?_⟩
    have hv : view .none s (s r) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
      view_eq_ite_of_iff s (s r) o (fun z => z = 0 ∨ z = 2 ∨ z = 3)
        (fun z => by rw [hocc, hsr]; exact mfei_dV3 o z)
    unfold dest
    rw [hph, hv, hsr, ho, hrA, tA]
  · -- a robot of `1` steps to `0` (hole `2` behind it)
    have hocc : ∀ y, (∃ l, mfei_ph σ s t l = y) ↔ y ≠ 2 := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        unfold mfei_ph
        split_ifs
        · rcases mfei_tgt_vals s l with h | h <;> rw [h] <;> decide
        · rcases hall l with h | h | h <;> rw [h] <;> decide
      · intro hy
        have : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by revert y; decide
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨C, by rw [hnd C (by omega), hC]⟩
        · exact ⟨r, by rw [hphr, hs1]⟩
        · exact ⟨D, by rw [hnd D (by omega), hD]⟩
        · exact ⟨A, by rw [hdone A (by omega), tA]⟩
    refine ⟨false, upd false ?_⟩
    have hv : view .none (mfei_ph σ s t) (mfei_ph σ s t r) false =
        fun z => if z = -1 then 0 else 1 := by
      rw [view_eq_ite_of_iff (mfei_ph σ s t) _ false (fun z => ¬ z = -1)
        (fun z => by rw [hocc, hphr, hs1]; exact mfei_dF z)]
      funext z
      by_cases hz : z = -1 <;> simp [hz]
    unfold dest
    rw [hv, hF1, hphr, hs1]
    simp only [mfei_tgt, hs1, ↓reduceIte]
    decide
  · -- a robot of `0`: end of `3, 4, 0`
    have hocc : ∀ y, (∃ l, mfei_ph σ s t l = y) ↔ (y = 3 ∨ y = 4 ∨ y = 0) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        by_cases hl : mfei_key A s l < 2
        · rw [hdone l (by omega)]
          rcases mfei_tgt_vals s l with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · unfold mfei_ph
          split_ifs
          · rcases mfei_tgt_vals s l with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rcases mfei_key_cases A s hall l with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
            · omega
            · omega
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
      · rintro (rfl | rfl | rfl)
        · exact ⟨D, by rw [hnd D (by omega), hD]⟩
        · exact ⟨A, by rw [hdone A (by omega), tA]⟩
        · exact ⟨B, by rw [hdone B (by omega), tB]⟩
    obtain ⟨o, ho⟩ := mfei_endIn alg hIn _ r hocc (Or.inl (by rw [hphr, hs0]))
    refine ⟨o, upd o ?_⟩
    rw [ho]
    unfold mfei_tgt; rw [hs0]; decide
  · -- another robot of `3`: end of `3, 4, 0`
    have hocc : ∀ y, (∃ l, mfei_ph σ s t l = y) ↔ (y = 3 ∨ y = 4 ∨ y = 0) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        unfold mfei_ph
        split_ifs with hl
        · rcases mfei_tgt_vals s l with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · have hkl : ¬ mfei_key A s l < 3 := fun h => by
            have h' := hle ⟨t, ht⟩ (σ.symm l) (Fin.le_iff_val_le_val.mpr (by simp; omega))
            rw [hrdef, Equiv.apply_symm_apply] at h'
            omega
          rcases mfei_key_cases A s hall l with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
          · omega
          · omega
          · omega
          · exact Or.inl h
      · rintro (rfl | rfl | rfl)
        · exact ⟨r, by rw [hphr, hs3]⟩
        · exact ⟨A, by rw [hdone A (by omega), tA]⟩
        · exact ⟨B, by rw [hdone B (by omega), tB]⟩
    obtain ⟨o, ho⟩ := mfei_endIn alg hIn _ r hocc (Or.inr (by rw [hphr, hs3]))
    refine ⟨o, upd o ?_⟩
    rw [ho]
    unfold mfei_tgt; rw [hs3]; decide

/-- Toggling a two-valued position. -/
def mfei_fl (x : ZMod 5) : ZMod 5 := if x = 4 then 0 else 4

/-- For `a` and `b` each equal to `4` or `0`, conditionally applying the flip `mfei_fl` (which swaps `4` and `0`) under `P` and `Q` respectively gives equal results exactly when equality of the positions `a = b` matches equivalence of the conditions `P ↔ Q`. -/
theorem mfei_tog (a b : ZMod 5) (ha : a = 4 ∨ a = 0) (hb : b = 4 ∨ b = 0) (P Q : Prop)
    [Decidable P] [Decidable Q] :
    ((if P then mfei_fl a else a) = (if Q then mfei_fl b else b)) ↔ ((a = b) ↔ (P ↔ Q)) := by
  have h40 : (4 : ZMod 5) ≠ 0 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> by_cases hP : P <;>
    by_cases hQ : Q <;> simp [hP, hQ, mfei_fl, h40, h40.symm]

/-- One activation of a later epoch: the robot toggles. -/
theorem mfei_phase2 (alg : RingProgram)
    (hP : alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hP' : alg.move 5 (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (A B C r : Fin alg.robots) (iB iC ρ ρ' : ℕ) (hiB : 0 < iB) (hBC : iB < iC)
    (hCk : iC < alg.robots) (_hρ : ρ < alg.robots)
    (hρ' : (ρ + 1 < alg.robots ∧ ρ' = ρ + 1) ∨ (ρ + 1 = alg.robots ∧ ρ' = 0))
    (hrA : A = r ↔ ρ = 0) (hrB : B = r ↔ ρ = iB) (hrC : C = r ↔ ρ = iC)
    (c : Fin alg.robots → ZMod 5) (hc : mfei_inv2 A B C iB iC ρ c) :
    ∃ o, mfei_inv2 A B C iB iC ρ' (mfei_step alg c r o) := by
  obtain ⟨hv, hAB, hBCi⟩ := hc
  have h2 : ∀ x y, c x ≠ c y → (∃ l, c l = 4) ∧ (∃ l, c l = 0) := by
    intro x y hxy
    rcases hv x with hx | hx <;> rcases hv y with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    · exact absurd (hx.trans hy.symm) hxy
  have h40 : (∃ l, c l = 4) ∧ (∃ l, c l = 0) := by
    by_cases e1 : c A = c B
    · have e2 : c B ≠ c C := fun e => by
        have := hAB.1 e1
        have := hBCi.1 e
        omega
      exact h2 B C e2
    · exact h2 A B e1
  have hocc : ∀ y, (∃ l, c l = y) ↔ (y = 4 ∨ y = 0) := by
    intro y
    constructor
    · rintro ⟨l, rfl⟩; exact hv l
    · rintro (rfl | rfl)
      · exact h40.1
      · exact h40.2
  have hdst : dest .none alg c true r = mfei_fl (c r) := by
    rcases hv r with hr | hr
    · have hw : view .none c (c r) true = fun z => if z = 0 ∨ z = 1 then 1 else 0 :=
        view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 1)
          (fun z => by rw [hocc, hr]; exact (mfei_dT z).1)
      unfold dest
      rw [hw, hP, hr]
      decide
    · have hw : view .none c (c r) true = fun z => if z = 0 ∨ z = -1 then 1 else 0 :=
        view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = -1)
          (fun z => by rw [hocc, hr]; exact (mfei_dT z).2)
      unfold dest
      rw [hw, hP', hr]
      decide
  refine ⟨true, ?_⟩
  have hc' : ∀ x, mfei_step alg c r true x = if x = r then mfei_fl (c x) else c x := by
    intro x
    unfold mfei_step
    rw [hdst]
    by_cases hx : x = r
    · subst hx; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hx]; simp [hx]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [hc']
    split_ifs
    · unfold mfei_fl; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact hv j
  · rw [hc', hc', mfei_tog _ _ (hv A) (hv B), hAB, hrA, hrB]
    omega
  · rw [hc', hc', mfei_tog _ _ (hv B) (hv C), hBCi, hrB, hrC]
    omega

/-- The toggle case: the sorted order. -/
theorem mfei_toggle (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn3 : 3 ≤ 5) (st : (k : ℕ) → Fin k → ZMod 5)
    (hall : ∀ j, st alg.robots j = 0 ∨ st alg.robots j = 1 ∨ st alg.robots j = 3)
    (A D B C : Fin alg.robots) (hAD : A ≠ D) (hA : st alg.robots A = 3)
    (hD : st alg.robots D = 3) (hB : st alg.robots B = 1) (hC : st alg.robots C = 0)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hP : alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hP' : alg.move 5 (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd) :
    ∃ e : Execution axes ⟨5, hn3, st⟩ alg, ¬ Gathers e.pos := by
  set s := st alg.robots with hsdef
  have hk : 0 < alg.robots := A.pos
  have n31 : (3 : ZMod 5) ≠ 1 := by decide
  have n30 : (3 : ZMod 5) ≠ 0 := by decide
  have n10 : (1 : ZMod 5) ≠ 0 := by decide
  have kA : mfei_key A s A = 0 := by simp [mfei_key]
  have kB : mfei_key A s B = 1 := by
    have : B ≠ A := fun e => n31 (by rw [← hA, ← e, hB])
    simp [mfei_key, this, hB]
  have kC : mfei_key A s C = 2 := by
    have : C ≠ A := fun e => n30 (by rw [← hA, ← e, hC])
    simp [mfei_key, this, hC, n10.symm]
  have kD : mfei_key A s D = 3 := by
    simp [mfei_key, hAD.symm, hD, n31, n30]
  let σ := Tuple.sort (mfei_key A s)
  have hle : ∀ i j, i ≤ j → mfei_key A s (σ i) ≤ mfei_key A s (σ j) :=
    fun i j h => Tuple.monotone_sort (mfei_key A s) h
  have hσ : ∀ (x : Fin alg.robots) (ρ : ℕ) (h : ρ < alg.robots),
      x = σ ⟨ρ, h⟩ ↔ ρ = (σ.symm x).val := by
    intro x ρ h
    rw [eq_comm, ← Equiv.eq_symm_apply, Fin.ext_iff]
  have hσ0 : σ ⟨0, hk⟩ = A := by
    have h' := hle ⟨0, hk⟩ (σ.symm A) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    rw [Equiv.apply_symm_apply, kA] at h'
    rcases mfei_key_cases A s hall (σ ⟨0, hk⟩) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals omega
  have iA : (σ.symm A).val = 0 := by rw [← hσ0]; simp
  set iB := (σ.symm B).val with hiBdef
  set iC := (σ.symm C).val with hiCdef
  have hBC : iB < iC := by
    by_contra h
    have h' := hle (σ.symm C) (σ.symm B) (Fin.le_iff_val_le_val.mpr (by omega))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kB, kC] at h'
    omega
  have hiB : 0 < iB := by
    rcases Nat.eq_zero_or_pos iB with h | h
    · exfalso
      have : σ.symm B = σ.symm A := Fin.ext (by omega)
      have hBA := σ.symm.injective this
      rw [hBA, kA] at kB
      omega
    · exact h
  have hCk : iC < alg.robots := (σ.symm C).isLt
  let Inv : ℕ → (Fin alg.robots → ZMod 5) → Prop := fun t c =>
    (t < alg.robots ∧ c = mfei_ph σ s t) ∨
      (alg.robots ≤ t ∧ mfei_inv2 A B C iB iC (t % alg.robots) c)
  have tA : mfei_tgt s A = 4 := by
    unfold mfei_tgt; rw [hA]; decide
  have tB : mfei_tgt s B = 0 := by unfold mfei_tgt; rw [hB]; decide
  have tC : mfei_tgt s C = 4 := by
    unfold mfei_tgt; rw [hC]; decide
  have h0 : Inv 0 s := Or.inl ⟨hk, by funext j; simp [mfei_ph]⟩
  refine mfei_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk σ Inv h0 ?_ ?_
  · intro t c hc
    rcases hc with ⟨ht, rfl⟩ | ⟨ht, hinv⟩
    · have hfin : (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨t, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      rw [hfin]
      obtain ⟨o, ho⟩ := mfei_phase1 alg s hall A D B C hA hD hB hC kA kB kC kD σ hle h3 hF1 hIn
        t ht
      refine ⟨o, ?_⟩
      rw [ho]
      by_cases h1 : t + 1 < alg.robots
      · exact Or.inl ⟨h1, rfl⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rw [show t + 1 = alg.robots by omega, Nat.mod_self]
        have hph : ∀ j, mfei_ph σ s alg.robots j = mfei_tgt s j := fun j => by
          simp [mfei_ph, (σ.symm j).isLt]
        refine ⟨fun j => by rw [hph]; exact mfei_tgt_vals s j, ?_, ?_⟩
        · rw [hph, hph, tA, tB]
          constructor
          · intro h; exact absurd h (by decide : (4 : ZMod 5) ≠ 0)
          · intro h; omega
        · rw [hph, hph, tB, tC]
          constructor
          · intro h; exact absurd h (by decide : (0 : ZMod 5) ≠ 4)
          · intro h; omega
    · have hρ : t % alg.robots < alg.robots := Nat.mod_lt _ hk
      have hρ' : (t % alg.robots + 1 < alg.robots ∧ (t + 1) % alg.robots = t % alg.robots + 1) ∨
          (t % alg.robots + 1 = alg.robots ∧ (t + 1) % alg.robots = 0) := by
        have hk2 : 1 < alg.robots := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hk2]
        by_cases h : t % alg.robots + 1 < alg.robots
        · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
        · have he : t % alg.robots + 1 = alg.robots := by omega
          exact Or.inr ⟨he, by rw [he, Nat.mod_self]⟩
      obtain ⟨o, ho⟩ := mfei_phase2 alg hP hP' A B C (σ ⟨t % alg.robots, hρ⟩) iB iC
        (t % alg.robots) ((t + 1) % alg.robots) hiB hBC hCk hρ hρ'
        (by rw [hσ, iA]) (by rw [hσ]) (by rw [hσ]) c hinv
      exact ⟨o, Or.inr ⟨by omega, ho⟩⟩
  · intro t c hc hg
    rcases hc with ⟨ht, rfl⟩ | ⟨-, hv, hAB, hBCi⟩
    · by_cases hdB : (σ.symm B).val < t
      · have h1 : mfei_ph σ s t A = 4 := by simp [mfei_ph, iA, show 0 < t by omega, tA]
        have h2 : mfei_ph σ s t B = 0 := by simp [mfei_ph, hdB, tB]
        have := hg A B
        rw [h1, h2] at this
        exact absurd this (by decide : (4 : ZMod 5) ≠ 0)
      · have h2 : mfei_ph σ s t B = 1 := by simp [mfei_ph, hdB, hB]
        have h3' : mfei_ph σ s t C = 0 ∨ mfei_ph σ s t C = 4 := by
          unfold mfei_ph
          split_ifs
          · rw [tC]; exact Or.inr rfl
          · exact Or.inl hC
        have := hg B C
        rw [h2] at this
        rcases h3' with h | h <;> rw [h] at this
        · exact absurd this (by decide : (1 : ZMod 5) ≠ 0)
        · exact absurd this (by decide : (1 : ZMod 5) ≠ 4)
    · have := hAB.1 (hg A B)
      have := hBCi.1 (hg B C)
      omega

/-- The fixed-order adversary for this branch of the five-ring tower start. -/
theorem fiveTowerMoveS_manyFwd_rest_endIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .fwd) (hnS : alg.move w.n (fun z => if z = 1 then 0 else 1) ≠ .stay)
    (hnH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd → alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .stay ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst h5
  obtain ⟨hall, ⟨C, -, -, hC, -⟩, ⟨B, hB⟩, -⟩ := hn
  by_cases htog : alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd
  · obtain ⟨A, D, hAD, hA, hD⟩ := hc2
    exact mfei_toggle axes hm hs ho alg hn3 st hall A D B C hAD hA hD hB hC h3 hF1 hIn
      htog.1 htog.2
  · have hk : 0 < alg.robots := B.pos
    refine mfei_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Equiv.refl _)
      (fun _ c => ¬ Gathered c) ?_ (fun _ c hc => mfei_greedy alg htog c _ hc)
      (fun _ _ hc => hc)
    intro hg
    exact absurd ((hB.symm.trans (hg B C)).trans hC) (by decide : (1 : ZMod 5) ≠ 0)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
