module

public import MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel
public import MobilityMatters.Assemble.Plane.ProbabilisticGoalChoices
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# [Lechine2019Asynchronous] Theorems 2 and 5 on the ASYNC coin runs (hub task #7065)

Variant `scattering/async-rigid-blind`, at `model_async_rigid_blind_coins`
(`AsyncRigidBlindCoinModel.lean`). Source: arXiv 1905.09177.

## Status

Every theorem on runs has the premise `SeesConfigurations` (the scheduler does not read raw tapes),
which is part of `Allowed` in the model.

| Source | Lean name | Status |
|---|---|---|
| Lemma 3 (p. 8), bad destinations | `card_bad_two`, `card_bad_four`, `good_step` | PROVED, with G1 and G2 below |
| Theorem 2 (p. 9), every circle | `theorem2` | PROVED (over `SeesConfigurations` schedulers) |
| Theorem 5 (p. 16), the circle encloses the robot | `theorem5` | PROVED (over `SeesConfigurations` schedulers) |
| Theorem 5 (p. 16), every circle | `Theorem5AnyCircle` | STATED ONLY (gap G2); `expRounds_any_circle` gives `O(2^(4 n²))`, PROVED |
| row `obligation_Lechine2019Asynchronous_async_rigid_blind_0`, bound `2^(2 n²)` | `obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model`, by `row0_source` | PROVED (over `SeesConfigurations` schedulers) |
| row `obligation_optimal_colours_async_rigid_blind` | `optimal_colours_async_rigid_blind_at_model` | PROVED (over `SeesConfigurations` schedulers); the lower half is empty at 0 |

## Gaps of the source

* **G1** (Lemma 3, p. 8). Event (*) asks `q_i ∉ [p, q]` for every other robot. If another robot rests
  on `p`, then `q_i = p` and the event has probability 0. Here it is asked only when `q_i ≠ p` (`Bad`).
* **G2** (p. 8). "At most 2n points" are bad: two for each other robot if the circle encloses the robot
  (`card_bad_two`). For other circles the proof here gives four (`card_bad_four`).
* **G3** (p. 16). The proof reaches APART in one round after the good draws. *Looks* made before may
  be pending, so here it takes two (`apart_of_quiet`): a constant factor.

## The proof

A robot is *settled* if its target is on no other robot's remaining path and its pending *Look* saw it
alone. A draw is *active* if the *Look* saw another robot on the point. Events that are not active keep
the settled robots (`Passive.settled`); a good active draw adds one (`good_step`). Given the past, a draw
is good with probability at least `1/R`, `R = 2^(β (n-1) + 1)`, `β` the bad points for each other robot
(`exists_good`, `fresh_draw`). So the active draws made plus `ψ n - ψ s`, `s` the settled robots, do
not grow in expectation (`pot_step`), and the expected number of active draws is at most `ψ n`. This
replaces the restart argument of Lemma 1 (p. 5). Two whole cycles of every robot without an active draw
leave the robots apart for good (`apart_of_quiet`), which gives Theorem 2 and the count of rounds.
The history without the tapes is a function of the drawn indices (`sim_drawn`), a countable type; so no
measurability of the scheduler is assumed.
-/

namespace MobilityMatters.Survey.Scattering.AsyncRigidBlindCoins

open MeasureTheory Filter
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open AsyncRigidBlindCoinModel

open Classical

noncomputable section

/-! ## Geometry: which destinations are bad (Lemma 3, p. 8)

`Bad p x y q`: the destination `q` of a robot at `p` is on the remaining path `[x, y]` of another
robot, or the other robot's destination `y ≠ p` is on `[p, q]`. -/

/-- The negation of event (*) of p. 8 for one other robot, with the repair G1 (`y ≠ p`). -/
def Bad (p x y q : P) : Prop := q ∈ segment ℝ x y ∨ (y ≠ p ∧ y ∈ segment ℝ p q)

theorem dist_toGlobal (F : Frame) (u v : P) : dist (F.toGlobal u) (F.toGlobal v) = F.scale⁻¹ * dist u v := by
  have h := _root_.MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F (F.toGlobal u) (F.toGlobal v)
  rw [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ F.scale_pos.ne', one_mul]

theorem toGlobal_inj (F : Frame) : Function.Injective F.toGlobal :=
  Function.LeftInverse.injective (g := F.toLocal) F.toLocal_toGlobal

/-- The circle on a line, as a quadratic equation. -/
theorem circle_line {y v c : P} {r t : ℝ} (h : dist (y + t • v) c = r) :
    t * t * inner ℝ v v + 2 * t * inner ℝ (y - c) v + (inner ℝ (y - c) (y - c) - r * r) = 0 := by
  have e : y + t • v - c = (y - c) + t • v := by abel
  have h2 : inner ℝ (y + t • v - c) (y + t • v - c) = r * r := by
    rw [real_inner_self_eq_norm_mul_norm, ← dist_eq_norm, h]
  rw [e, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_left, real_inner_comm (y - c) v] at h2
  simp only [conj_trivial] at h2
  linarith

/-- At most two of the pairwise distinct points `q m` of a circle are on a line. -/
theorem card_line {q : ℕ → P} (hq : Function.Injective q) {c y v : P} {r : ℝ}
    (hc : ∀ m, dist (q m) c = r) (s : Finset ℕ) (hs : ∀ m ∈ s, ∃ t : ℝ, q m = y + t • v) :
    s.card ≤ 2 := by
  by_contra h
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
  obtain ⟨ta, ea⟩ := hs a ha
  obtain ⟨tb, eb⟩ := hs b hb
  obtain ⟨td, ed⟩ := hs d hd
  have ne : ∀ {m l : ℕ} {t t' : ℝ}, q m = y + t • v → q l = y + t' • v → m ≠ l → t - t' ≠ 0 := by
    intro m l t t' h1 h2 hml h0
    exact hml (hq (by rw [h1, h2, sub_eq_zero.1 h0]))
  have ka := circle_line (ea ▸ hc a)
  have kb := circle_line (eb ▸ hc b)
  have kd := circle_line (ed ▸ hc d)
  have nab := ne ea eb hab
  have nad := ne ea ed had
  have nbd := ne eb ed hbd
  have hv : v ≠ 0 := by
    rintro rfl
    exact hab (hq (by rw [ea, eb, smul_zero, smul_zero]))
  have h1 : (ta + tb) * inner ℝ v v + 2 * inner ℝ (y - c) v = 0 :=
    mul_left_cancel₀ nab (by linear_combination ka - kb)
  have h2 : (ta + td) * inner ℝ v v + 2 * inner ℝ (y - c) v = 0 :=
    mul_left_cancel₀ nad (by linear_combination ka - kd)
  have h3 : (tb - td) * inner ℝ v v = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact nbd h
  · exact hv (inner_self_eq_zero.1 h)

/-- At most one of them is on a ray that starts inside the circle. -/
theorem card_ray {q : ℕ → P} (hq : Function.Injective q) {c y v : P} {r : ℝ}
    (hc : ∀ m, dist (q m) c = r) (hy : dist y c < r) (s : Finset ℕ)
    (hs : ∀ m ∈ s, ∃ t : ℝ, 0 ≤ t ∧ q m = y + t • v) : s.card ≤ 1 := by
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h)
  obtain ⟨ta, h0a, ea⟩ := hs a ha
  obtain ⟨tb, h0b, eb⟩ := hs b hb
  have ka := circle_line (ea ▸ hc a)
  have kb := circle_line (eb ▸ hc b)
  have hne : ta - tb ≠ 0 := fun h0 => hab (hq (by rw [ea, eb, sub_eq_zero.1 h0]))
  have h1 : (ta + tb) * inner ℝ v v + 2 * inner ℝ (y - c) v = 0 :=
    mul_left_cancel₀ hne (by linear_combination ka - kb)
  have hC : inner ℝ (y - c) (y - c) - r * r < 0 := by
    rw [real_inner_self_eq_norm_mul_norm, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := y) (y := c)]
  have hA : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  have h2 : inner ℝ (y - c) (y - c) - r * r = ta * tb * inner ℝ v v := by
    linear_combination ka - ta * h1
  have := mul_nonneg (mul_nonneg h0a h0b) hA
  linarith

theorem seg_param {x y q : P} (h : q ∈ segment ℝ x y) : ∃ t : ℝ, 0 ≤ t ∧ q = y + t • (x - y) := by
  obtain ⟨a, b, ha, -, hab, rfl⟩ := h
  refine ⟨a, ha, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  module

theorem beyond_param {p y q : P} (hy : y ≠ p) (h : y ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ q = y + t • (y - p) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  obtain rfl : a = 1 - b := by linarith
  have hb0 : b ≠ 0 := by rintro rfl; exact hy (by simp)
  refine ⟨(1 - b) / b, div_nonneg ha hb, ?_⟩
  have e : (1 - b) • p + b • q - p = b • (q - p) := by module
  rw [e, smul_smul, div_mul_cancel₀ _ hb0]
  module

/-- **At most four bad destinations for each other robot**, for every circle. -/
theorem card_bad_four {q : ℕ → P} (hq : Function.Injective q) {c : P} {r : ℝ}
    (hc : ∀ m, dist (q m) c = r) (p x y : P) (s : Finset ℕ) (hs : ∀ m ∈ s, Bad p x y (q m)) :
    s.card ≤ 4 := by
  have h1 := card_line hq hc (y := y) (v := x - y) (s.filter fun m => q m ∈ segment ℝ x y)
    fun m hm => by
      obtain ⟨t, -, h⟩ := seg_param (Finset.mem_filter.1 hm).2
      exact ⟨t, h⟩
  have h2 := card_line hq hc (y := y) (v := y - p) (s.filter fun m => ¬ q m ∈ segment ℝ x y)
    fun m hm => by
      obtain ⟨hm, hn⟩ := Finset.mem_filter.1 hm
      obtain ⟨hy, h⟩ := (hs m hm).resolve_left hn
      obtain ⟨t, -, h⟩ := beyond_param hy h
      exact ⟨t, h⟩
  have := Finset.card_filter_add_card_filter_not (s := s) (fun m => q m ∈ segment ℝ x y)
  omega

/-- **At most two bad destinations for each other robot** (p. 8) if the circle encloses `p`. -/
theorem card_bad_two {q : ℕ → P} (hq : Function.Injective q) {c : P} {r : ℝ}
    (hc : ∀ m, dist (q m) c = r) {p : P} (hp : dist p c ≤ r) (x y : P) (s : Finset ℕ)
    (hs : ∀ m ∈ s, Bad p x y (q m)) : s.card ≤ 2 := by
  rcases lt_or_ge (dist y c) r with hy | hy
  · have h1 := card_ray hq hc hy (v := x - y) (s.filter fun m => q m ∈ segment ℝ x y)
      fun m hm => seg_param (Finset.mem_filter.1 hm).2
    have h2 := card_ray hq hc hy (v := y - p) (s.filter fun m => ¬ q m ∈ segment ℝ x y)
      fun m hm => by
        obtain ⟨hm, hn⟩ := Finset.mem_filter.1 hm
        obtain ⟨hy, h⟩ := (hs m hm).resolve_left hn
        exact beyond_param hy h
    have := Finset.card_filter_add_card_filter_not (s := s) (fun m => q m ∈ segment ℝ x y)
    omega
  · refine card_line hq hc (y := y) (v := x - y) s fun m hm => ?_
    rcases hs m hm with h | ⟨hyp, h⟩
    · obtain ⟨t, -, h⟩ := seg_param h
      exact ⟨t, h⟩
    · obtain ⟨t, ht, h⟩ := beyond_param hyp h
      have k := circle_line (h ▸ hc m)
      have hA : 0 < inner ℝ (y - p) (y - p) :=
        lt_of_le_of_ne real_inner_self_nonneg fun h0 =>
          hyp (sub_eq_zero.1 (inner_self_eq_zero.1 h0.symm))
      have hr : 0 ≤ r := dist_nonneg.trans (hc 0).le
      have hC : 0 ≤ inner ℝ (y - c) (y - c) - r * r := by
        rw [real_inner_self_eq_norm_mul_norm, ← dist_eq_norm]
        nlinarith
      have hP : inner ℝ (y - p) (y - p) - 2 * inner ℝ (y - c) (y - p) +
          (inner ℝ (y - c) (y - c) - r * r) ≤ 0 := by
        have e : p - c = (y - c) - (y - p) := by abel
        have h2 : inner ℝ (p - c) (p - c) ≤ r * r := by
          rw [real_inner_self_eq_norm_mul_norm, ← dist_eq_norm]
          exact mul_self_le_mul_self dist_nonneg hp
        rw [e, real_inner_sub_sub_self] at h2
        linarith
      refine ⟨0, ?_⟩
      rcases ht.eq_or_lt with h0 | h0
      · rw [h, ← h0]; simp
      · exfalso
        have k2 : t * inner ℝ (y - p) (y - p) + 2 * inner ℝ (y - c) (y - p) ≤ 0 := by
          by_contra hcon
          have := mul_pos h0 (not_le.1 hcon)
          nlinarith
        have := mul_pos h0 hA
        linarith

/-! ## One event: targets, settled robots, active draws -/

section steps

variable {k : ℕ}

/-- The end of the current move; the position itself for a robot that does not move. -/
def endOf : CPhase k → P → P
  | .moving _ fr γ _ _, _ => fr.toGlobal (γ.1 1)
  | _, p => p

/-- The target of robot `i`. -/
def target (S : CState k) (i : Fin k) : P := endOf (S.phase i) (S.pos i)

/-- The phase fits the position `p`: frames are centred, moves are straight. -/
def PhaseOK (p : P) : CPhase k → Prop
  | .idle => True
  | .looked fr _ => fr.origin = p
  | .moving _ fr γ s _ => ∃ b, γ = segCurve b ∧ s ≤ 1 ∧ p = fr.toGlobal (s • b)

/-- Every phase fits. -/
def WF (S : CState k) : Prop := ∀ i, PhaseOK (S.pos i) (S.phase i)

/-- An **active** event: a *Compute* of a robot whose *Look* saw another robot on its point. -/
def Active (S : CState k) (e : CEv k) : Prop :=
  ∃ i fr seen, e = .compute i ∧ S.phase i = .looked fr seen ∧ ∃ j, j ≠ i ∧ seen j = seen i

/-- Robot `j` is **settled**: its target is on no other robot's remaining path, and a pending
*Look* saw it alone. -/
def Settled (S : CState k) (j : Fin k) : Prop :=
  (∀ i, i ≠ j → target S j ∉ segment ℝ (S.pos i) (target S i)) ∧
    ∀ fr seen, S.phase j = .looked fr seen → ∀ i, i ≠ j → seen i ≠ seen j

/-- The event ends moves only at their end. -/
def EndsMoves (S : CState k) (e : CEv k) : Prop :=
  ∀ i, e = .arrive i → ∀ st fr γ s τ, S.phase i = .moving st fr γ s τ → s = 1

theorem crowded_iff (fr : Frame) (seen : Config k) (i : Fin k) :
    crowded (cview .weak fr seen i) = true ↔ ∃ j, j ≠ i ∧ seen j = seen i := by
  have hinj : Function.Injective fr.toLocal :=
    Function.LeftInverse.injective (g := fr.toGlobal) fr.toGlobal_toLocal
  unfold crowded
  rw [decide_eq_true_iff]
  show (fr.toLocal (seen i), Occupancy.multiple) ∈
    Multiplicity.observe .weak (visiblePositions .unlimited fr seen i) ↔ _
  rw [Multiplicity.observe_weak_multiple]
  simp only [visiblePositions, Multiset.count_cons_self]
  have : 2 ≤ Multiset.count (fr.toLocal (seen i))
      ((visibleRobots .unlimited seen i).val.map fun j => fr.toLocal (seen j)) + 1 ↔
      0 < Multiset.count (fr.toLocal (seen i))
        ((visibleRobots .unlimited seen i).val.map fun j => fr.toLocal (seen j)) := by omega
  rw [this, Multiset.count_pos, Multiset.mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [visibleRobots, Finset.mem_val, Finset.mem_filter] at hj
    exact ⟨j, hj.2.1, hinj h⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j, ?_, by rw [h]⟩
    simp only [visibleRobots, Finset.mem_val, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj, trivial⟩

/-- The algorithm stays when it is alone. -/
def Rests (A : BlindAlgo) : Prop := ∀ τ, A false τ = 0

variable {A : BlindAlgo} (ω : CoinOutcome k) {S : CState k}

theorem wf_step (hS : WF S) (e : CEv k) : WF (cstep A.program ω S e) := by
  cases e with
  | idle => exact hS
  | look i fr =>
    cases h : S.phase i with
    | idle =>
      rw [cstep_look_idle _ ω S fr h]
      intro l
      by_cases hl : l = i
      · subst hl; simp [PhaseOK]
      · simpa [Function.update_of_ne hl] using hS l
    | looked fr' seen => simpa only [cstep, h] using hS
    | moving st fr' γ s τ => simpa only [cstep, h] using hS
  | compute i =>
    cases h : S.phase i with
    | looked fr seen =>
      rw [cstep_compute_looked _ ω S h]
      intro l
      by_cases hl : l = i
      · subst hl
        have := hS l
        rw [h] at this
        simp only [Function.update_self, PhaseOK]
        refine ⟨_, rfl, zero_le_one, ?_⟩
        rw [zero_smul, Frame.toGlobal_zero]; exact this.symm
      · simpa [Function.update_of_ne hl] using hS l
    | idle => simpa only [cstep, h] using hS
    | moving st fr' γ s τ => simpa only [cstep, h] using hS
  | progress i s' =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ ω S s' h hc.1 hc.2]
        intro l
        by_cases hl : l = i
        · subst hl
          have := hS l
          rw [h] at this
          obtain ⟨b, rfl, -, -⟩ := this
          simp only [Function.update_self, PhaseOK]
          exact ⟨b, rfl, hc.2, rfl⟩
        · simpa [Function.update_of_ne hl] using hS l
      · simpa only [cstep, h, hc, ite_false] using hS
    | idle => simpa only [cstep, h] using hS
    | looked fr seen => simpa only [cstep, h] using hS
  | arrive i =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      rw [cstep_arrive_moving _ ω S h]
      intro l
      by_cases hl : l = i
      · subst hl; simp [PhaseOK]
      · simpa [Function.update_of_ne hl] using hS l
    | idle => simpa only [cstep, h] using hS
    | looked fr seen => simpa only [cstep, h] using hS

/-- What an event that is not active does: targets stay, robots move towards them, new *Looks* see
the present positions, and only a robot that saw itself alone starts a move. -/
structure Passive (S S' : CState k) : Prop where
  target_eq : ∀ i, target S' i = target S i
  pos_mem : ∀ i, S'.pos i ∈ segment ℝ (S.pos i) (target S i)
  looked_from : ∀ i fr seen, S'.phase i = .looked fr seen →
    S.phase i = .looked fr seen ∨ (S.phase i = .idle ∧ seen = S.pos)
  moving_from : ∀ i, (S'.phase i).IsMoving → (S.phase i).IsMoving ∨
    ∃ fr seen, S.phase i = .looked fr seen ∧ ¬ ∃ j, j ≠ i ∧ seen j = seen i

theorem Passive.refl (S : CState k) : Passive S S :=
  ⟨fun _ => rfl, fun _ => left_mem_segment _ _ _, fun _ _ _ h => .inl h, fun _ h => .inl h⟩

theorem passive_step (hA : Rests A) (hS : WF S) {e : CEv k} (hr : EndsMoves S e)
    (ha : ¬ Active S e) : Passive S (cstep A.program ω S e) := by
  cases e with
  | idle => exact .refl S
  | look i fr =>
    cases h : S.phase i with
    | idle =>
      rw [cstep_look_idle _ ω S fr h]
      refine ⟨fun l => ?_, fun l => left_mem_segment _ _ _, fun l fr' seen hl => ?_, fun l hl => ?_⟩ <;>
        by_cases hli : l = i
      · subst hli; simp [target, endOf, h]
      · simp [target, Function.update_of_ne hli]
      · subst hli
        simp only [Function.update_self, CPhase.looked.injEq] at hl
        exact .inr ⟨h, hl.2.symm⟩
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
      · subst hli; simp [CPhase.IsMoving] at hl
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
    | looked fr' seen => simp only [cstep, h]; exact .refl S
    | moving st fr' γ s τ => simp only [cstep, h]; exact .refl S
  | compute i =>
    cases h : S.phase i with
    | looked fr seen =>
      have hn : ¬ ∃ j, j ≠ i ∧ seen j = seen i := fun hc => ha ⟨i, fr, seen, rfl, h, hc⟩
      have hb : crowded (cview .weak fr seen i) = false :=
        Bool.eq_false_iff.2 fun hc => hn ((crowded_iff fr seen i).1 hc)
      rw [cstep_compute_looked _ ω S h]
      refine ⟨fun l => ?_, fun l => left_mem_segment _ _ _, fun l fr' seen' hl => ?_, fun l hl => ?_⟩ <;>
        by_cases hli : l = i
      · subst hli
        have := hS l
        rw [h] at this
        have h0 : A false (fun b => ω (S.cnt l, l, b)) = 0 := hA _
        simp only [target, Function.update_self, endOf, h, BlindAlgo.program, hb, segCurve, segFun]
        rw [h0, smul_zero, Frame.toGlobal_zero]
        exact this
      · simp [target, Function.update_of_ne hli]
      · subst hli; simp at hl
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
      · subst hli; exact .inr ⟨fr, seen, h, hn⟩
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
    | idle => simp only [cstep, h]; exact .refl S
    | moving st fr' γ s τ => simp only [cstep, h]; exact .refl S
  | progress i s' =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ ω S s' h hc.1 hc.2]
        refine ⟨fun l => ?_, fun l => ?_, fun l fr' seen' hl => ?_, fun l hl => ?_⟩ <;>
          by_cases hli : l = i
        · subst hli; simp [target, endOf, h]
        · simp [target, Function.update_of_ne hli]
        · subst hli
          have := hS l
          rw [h] at this
          obtain ⟨b, rfl, -, hp⟩ := this
          simp only [Function.update_self, target, h, endOf, segCurve, segFun]
          rw [hp, Frame.toGlobal_smul fr s', Frame.toGlobal_smul fr s, Frame.toGlobal_smul fr 1]
          exact mem_segment_param _ _ hc.1 hc.2
        · simp only [Function.update_of_ne hli]; exact left_mem_segment _ _ _
        · subst hli; simp at hl
        · simp only [Function.update_of_ne hli] at hl; exact .inl hl
        · subst hli; left; rw [h]; trivial
        · simp only [Function.update_of_ne hli] at hl; exact .inl hl
      · simp only [cstep, h, hc, ite_false]; exact .refl S
    | idle => simp only [cstep, h]; exact .refl S
    | looked fr seen => simp only [cstep, h]; exact .refl S
  | arrive i =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      have hs := hr i rfl _ _ _ _ _ h
      subst hs
      rw [cstep_arrive_moving _ ω S h]
      refine ⟨fun l => ?_, fun l => left_mem_segment _ _ _, fun l fr' seen' hl => ?_, fun l hl => ?_⟩ <;>
        by_cases hli : l = i
      · subst hli
        have := hS l
        rw [h] at this
        obtain ⟨b, rfl, -, hp⟩ := this
        simp only [target, Function.update_self, endOf, h, hp, segCurve, segFun]
      · simp [target, Function.update_of_ne hli]
      · subst hli; simp at hl
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
      · subst hli; simp [CPhase.IsMoving] at hl
      · simp only [Function.update_of_ne hli] at hl; exact .inl hl
    | idle => simp only [cstep, h]; exact .refl S
    | looked fr seen => simp only [cstep, h]; exact .refl S

/-- Settled robots stay settled under events that are not active. -/
theorem Passive.settled {S S' : CState k} (h : Passive S S') {j : Fin k} (hj : Settled S j) :
    Settled S' j := by
  refine ⟨fun i hi hm => hj.1 i hi ?_, fun fr seen hl i hi => ?_⟩
  · rw [h.target_eq, h.target_eq] at hm
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset (h.pos_mem i) (right_mem_segment _ _ _) hm
  · rcases h.looked_from j fr seen hl with h1 | ⟨h1, rfl⟩
    · exact hj.2 fr seen h1 i hi
    · intro he
      apply hj.1 i hi
      have : target S j = S.pos j := by simp [target, endOf, h1]
      rw [this, ← he]
      exact left_mem_segment _ _ _

/-- A robot at its target stays there. -/
theorem Passive.still {S S' : CState k} (h : Passive S S') {i : Fin k} (hi : target S i = S.pos i) :
    S'.pos i = S.pos i ∧ target S' i = S'.pos i := by
  have h1 := h.pos_mem i
  rw [hi, segment_same] at h1
  have h1 : S'.pos i = S.pos i := h1
  exact ⟨h1, by rw [h.target_eq, hi, h1]⟩

/-- An active robot is not settled. -/
theorem Active.not_settled {i : Fin k} {fr : Frame} {seen : Config k}
    (h : S.phase i = .looked fr seen) (hc : ∃ j, j ≠ i ∧ seen j = seen i) : ¬ Settled S i :=
  fun hs => by obtain ⟨j, hj, he⟩ := hc; exact hs.2 fr seen h j hj he

/-- **A good active draw settles its robot and keeps the settled ones** (Lemma 3, p. 8). -/
theorem good_step {i : Fin k} {fr : Frame} {seen : Config k}
    (h : S.phase i = .looked fr seen) (hc : ∃ j, j ≠ i ∧ seen j = seen i)
    (hg : ∀ l, l ≠ i → ¬ Bad (S.pos i) (S.pos l) (target S l)
      (fr.toGlobal (A true fun b => ω (S.cnt i, i, b)))) :
    Settled (cstep A.program ω S (.compute i)) i ∧
      ∀ j, Settled S j → Settled (cstep A.program ω S (.compute i)) j := by
  have hb := (crowded_iff fr seen i).2 hc
  have e := cstep_compute_looked A.program ω S h
  set q := fr.toGlobal (A true fun b => ω (S.cnt i, i, b)) with hq
  generalize cstep A.program ω S (.compute i) = S' at e ⊢
  have hpos : S'.pos = S.pos := by rw [e]
  have hphi : S'.phase i = .moving (S.pos i) fr
      (segCurve (A true fun b => ω (S.cnt i, i, b))) 0 fun b => ω (S.cnt i, i, b) := by
    rw [e]; simp only [Function.update_self, BlindAlgo.program, hb]
  have hph : ∀ l, l ≠ i → S'.phase l = S.phase l := fun l hl => by
    rw [e]; simp only [Function.update_of_ne hl]
  have t1 : target S' i = q := by
    simp only [target, hphi, endOf, segCurve, segFun, one_smul, hq]
  have t2 : ∀ l, l ≠ i → target S' l = target S l := fun l hl => by
    simp only [target, hph l hl, hpos]
  refine ⟨⟨fun l hl hm => hg l hl (.inl ?_), fun fr' seen' hl => ?_⟩, fun j hj => ?_⟩
  · rw [t1, t2 l hl, hpos] at hm; exact hm
  · rw [hphi] at hl; cases hl
  · have hji : j ≠ i := by rintro rfl; exact Active.not_settled h hc hj
    refine ⟨fun l hl hm => ?_, fun fr' seen' hl => ?_⟩
    · rw [t2 j hji, hpos] at hm
      by_cases hli : l = i
      · subst hli
        rw [t1] at hm
        refine hg j hji (.inr ⟨fun he => ?_, hm⟩)
        apply hj.1 l hl
        rw [he]; exact left_mem_segment _ _ _
      · rw [t2 l hli] at hm; exact hj.1 l hl hm
    · rw [hph j hji] at hl
      exact hj.2 fr' seen' hl

/-! ### The state without the tapes -/

theorem hide_phase_looked {i : Fin k} {fr : Frame} {seen : Config k} :
    (hideTape S).phase i = .looked fr seen ↔ S.phase i = .looked fr seen := by
  simp only [hideTape]
  cases S.phase i <;> simp [hidePhase]

theorem target_hide (S : CState k) (i : Fin k) : target (hideTape S) i = target S i := by
  simp only [target, hideTape]
  cases S.phase i <;> rfl

theorem settled_hide (S : CState k) (i : Fin k) : Settled (hideTape S) i ↔ Settled S i := by
  simp only [Settled, target_hide, hide_phase_looked]
  exact Iff.rfl

theorem active_hide (S : CState k) (e : CEv k) : Active (hideTape S) e ↔ Active S e := by
  simp only [Active, hide_phase_looked]

theorem wf_hide (S : CState k) : WF (hideTape S) ↔ WF S := by
  refine forall_congr' fun i => ?_
  simp only [hideTape]
  cases S.phase i <;> rfl

theorem endsMoves_hide {e : CEv k} (h : EndsMoves S e) : EndsMoves (hideTape S) e := by
  intro i he st fr γ s τ hp
  simp only [hideTape] at hp
  cases hp' : S.phase i with
  | idle => rw [hp'] at hp; cases hp
  | looked fr seen => rw [hp'] at hp; cases hp
  | moving st' fr' γ' s' τ' =>
    rw [hp'] at hp
    simp only [hidePhase, CPhase.moving.injEq] at hp
    rw [← hp.2.2.2.1]
    exact h i he _ _ _ _ _ hp'

theorem hide_hide (S : CState k) : hideTape (hideTape S) = hideTape S := by
  simp only [hideTape]
  congr 1
  funext i
  cases S.phase i <;> rfl

end steps

/-! ## Along one run: finitely many active draws scatter the robots -/

section path

variable {k : ℕ} {A : BlindAlgo} {adv : CAdv k} {s₀ : Config k} {ω : CoinOutcome k}

/-- The event at time `t` is active. -/
def ActiveAt (A : BlindAlgo) (adv : CAdv k) (s₀ : Config k) (ω : CoinOutcome k) (t : ℕ) : Prop :=
  Active (crun A.program adv s₀ ω t) (evAt A.program adv s₀ ω t)

/-- The number of active draws before time `t`. -/
def draws (A : BlindAlgo) (adv : CAdv k) (s₀ : Config k) (ω : CoinOutcome k) (t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if ActiveAt A adv s₀ ω r then 1 else 0

theorem draws_mono : Monotone (draws A adv s₀ ω) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem draws_lt {a t b : ℕ} (h1 : a ≤ t) (h2 : t < b) (h : ActiveAt A adv s₀ ω t) :
    draws A adv s₀ ω a < draws A adv s₀ ω b := by
  have e : draws A adv s₀ ω (t + 1) = draws A adv s₀ ω t + 1 := by
    simp only [draws]; rw [Finset.sum_range_succ, ite_eq_left h]
  have := draws_mono (A := A) (adv := adv) (s₀ := s₀) (ω := ω) h1
  have := draws_mono (A := A) (adv := adv) (s₀ := s₀) (ω := ω) (show t + 1 ≤ b from h2)
  omega

theorem wf_run (t : ℕ) : WF (crun A.program adv s₀ ω t) := by
  induction t with
  | zero => exact fun _ => trivial
  | succ t ih => rw [crun_succ]; exact wf_step ω ih _

theorem endsMoves_run (hr : Rigid A.program s₀ adv) (t : ℕ) :
    EndsMoves (crun A.program adv s₀ ω t) (evAt A.program adv s₀ ω t) :=
  fun i he st fr γ s τ hp => hr ω t i he st fr γ s τ hp

theorem passive_run (hA : Rests A) (hr : Rigid A.program s₀ adv) {t : ℕ}
    (h : ¬ ActiveAt A adv s₀ ω t) :
    Passive (crun A.program adv s₀ ω t) (crun A.program adv s₀ ω (t + 1)) := by
  rw [crun_succ]; exact passive_step ω hA (wf_run t) (endsMoves_run hr t) h

/-- A property kept by every event of `[a, b)` holds at `b` if it holds at `a`. -/
theorem run_keep {Q : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (h0 : Q a)
    (h : ∀ r, a ≤ r → r < b → Q r → Q (r + 1)) : Q b := by
  induction b, hab using Nat.le_induction with
  | base => exact h0
  | succ b hb ih => exact h b hb (Nat.lt_succ_self b) (ih fun r h1 h2 => h r h1 (by omega))

theorem idle_after_arrive {t : ℕ} {i : Fin k} (he : evAt A.program adv s₀ ω t = .arrive i)
    (hm : ((crun A.program adv s₀ ω t).phase i).IsMoving) :
    (crun A.program adv s₀ ω (t + 1)).phase i = .idle := by
  rw [crun_succ, he]
  cases h : (crun A.program adv s₀ ω t).phase i with
  | moving st fr γ s τ => rw [cstep_arrive_moving _ _ _ h]; simp
  | idle => rw [h] at hm; exact hm.elim
  | looked fr seen => rw [h] at hm; exact hm.elim

/-- A robot is at its target. -/
def StillAt (A : BlindAlgo) (adv : CAdv k) (s₀ : Config k) (ω : CoinOutcome k) (t : ℕ) (i : Fin k) :
    Prop :=
  target (crun A.program adv s₀ ω t) i = (crun A.program adv s₀ ω t).pos i

theorem still_of_idle {t : ℕ} {i : Fin k} (h : (crun A.program adv s₀ ω t).phase i = .idle) :
    StillAt A adv s₀ ω t i := by simp [StillAt, target, endOf, h]

/-- **Two whole cycles of every robot without an active draw**: the robots are apart for good after
the first of the two. -/
theorem apart_of_quiet (hA : Rests A) (hr : Rigid A.program s₀ adv) {s v u : ℕ}
    (hq : ∀ t, s ≤ t → t < u → ¬ ActiveAt A adv s₀ ω t) (hvu : v ≤ u)
    (h1 : ∀ i, FullCycle A.program s₀ adv ω s v i) (h2 : ∀ i, FullCycle A.program s₀ adv ω v u i) :
    ApartFrom (posRun A.program adv s₀ ω) v := by
  set R := crun A.program adv s₀ ω with hR
  have hstill : ∀ i, StillAt A adv s₀ ω v i := by
    intro i
    obtain ⟨t₁, t₂, fr, hs, h12, h2v, -, -, he, hm⟩ := h1 i
    exact run_keep (Q := fun t => StillAt A adv s₀ ω t i) h2v (still_of_idle (idle_after_arrive he hm))
      fun r hr1 hr2 h => ((passive_run hA hr (hq r (by omega) (by omega))).still h).2
  have hconst : ∀ t, v ≤ t → t ≤ u → ∀ i, StillAt A adv s₀ ω t i ∧ (R t).pos i = (R v).pos i := by
    intro t hvt htu i
    exact run_keep (Q := fun t => StillAt A adv s₀ ω t i ∧ (R t).pos i = (R v).pos i) hvt
      ⟨hstill i, rfl⟩ fun r hr1 hr2 h => by
        have := (passive_run hA hr (hq r (by have := h1 i; obtain ⟨_, _, _, _, _, _, _⟩ := this; omega)
          (by omega))).still h.1
        exact ⟨this.2, this.1.trans h.2⟩
  have hsv : ∀ _ : Fin k, s ≤ v := fun i => by
    obtain ⟨_, _, _, _, _, _, _⟩ := h1 i; omega
  have hinj : Function.Injective (R v).pos := by
    intro i j hij
    by_contra hne
    obtain ⟨t₁, t₂, fr, hs, h12, h2v, hl, hid, he, hm⟩ := h2 i
    have hstuck : ¬ ((R t₂).phase i).IsMoving ∧ ∀ fr seen, (R t₂).phase i = .looked fr seen →
        ∃ l, l ≠ i ∧ seen l = seen i := by
      refine run_keep (Q := fun t => ¬ ((R t).phase i).IsMoving ∧ ∀ fr seen,
        (R t).phase i = .looked fr seen → ∃ l, l ≠ i ∧ seen l = seen i) h12.le ?_ ?_
      · rw [hR, hid]
        exact ⟨fun h => h, fun _ _ h => by cases h⟩
      · rintro r hr1 hr2 ⟨a1, a2⟩
        have hp := passive_run (ω := ω) hA hr (hq r (by have := hsv i; omega) (by omega))
        refine ⟨fun hmv => ?_, fun fr seen hlk => ?_⟩
        · rcases hp.moving_from i hmv with h | ⟨fr, seen, h, hn⟩
          · exact a1 h
          · exact hn (a2 fr seen h)
        · rcases hp.looked_from i fr seen hlk with h | ⟨-, rfl⟩
          · exact a2 fr seen h
          · refine ⟨j, fun h => hne h.symm, ?_⟩
            rw [(hconst r (by omega) (by omega) j).2, (hconst r (by omega) (by omega) i).2, hij]
    exact hstuck.1 hm
  have hset : ∀ i, Settled (R u) i := by
    intro i
    obtain ⟨t₁, t₂, fr, hs, h12, h2v, hl, hid, he, hm⟩ := h2 i
    refine run_keep (Q := fun t => Settled (R t) i) h2v ⟨fun j hj hmem => ?_, fun fr seen h => ?_⟩
      fun r hr1 hr2 h => (passive_run hA hr (hq r (by have := hsv i; omega) (by omega))).settled h
    · obtain ⟨a1, a2⟩ := hconst (t₂ + 1) (by omega) (by omega) j
      obtain ⟨b1, b2⟩ := hconst (t₂ + 1) (by omega) (by omega) i
      simp only [StillAt] at a1 b1
      rw [hR, a1, b1, segment_same] at hmem
      have hmem : (R (t₂ + 1)).pos i = (R (t₂ + 1)).pos j := hmem
      rw [a2, b2] at hmem
      exact hj (hinj hmem).symm
    · rw [hR, idle_after_arrive he hm] at h; cases h
  have hlast : ∀ t, u ≤ t → ∀ i, Settled (R t) i ∧ StillAt A adv s₀ ω t i ∧
      (R t).pos i = (R v).pos i := by
    intro t hut
    refine run_keep (Q := fun t => ∀ i, Settled (R t) i ∧ StillAt A adv s₀ ω t i ∧
      (R t).pos i = (R v).pos i) hut (fun i => ⟨hset i, hconst u hvu le_rfl i⟩) fun r _ _ h i => ?_
    have hn : ¬ ActiveAt A adv s₀ ω r := by
      rintro ⟨j, fr, seen, -, hp, hc⟩
      exact Active.not_settled hp hc (h j).1
    have hp := passive_run (ω := ω) hA hr hn
    exact ⟨hp.settled (h i).1, (hp.still (h i).2.1).2, (hp.still (h i).2.1).1.trans (h i).2.2⟩
  refine ⟨hinj, fun t ht => ?_⟩
  funext i
  rcases le_total t u with h | h
  · exact (hconst t ht h i).2
  · exact (hlast t h i).2.2

theorem idle_step {S : CState k} {B : CurveProgram .weak} {i : Fin k} {e : CEv k}
    (h : S.phase i = .idle) (he : ∀ fr, e ≠ .look i fr) : (cstep B ω S e).phase i = .idle := by
  cases e with
  | idle => exact h
  | look j fr =>
    have hij : i ≠ j := by rintro rfl; exact he fr rfl
    cases hj : S.phase j with
    | idle => rw [cstep_look_idle _ _ _ _ hj]; simpa [Function.update_of_ne hij] using h
    | looked _ _ => simpa only [cstep, hj] using h
    | moving _ _ _ _ _ => simpa only [cstep, hj] using h
  | compute j =>
    cases hj : S.phase j with
    | looked _ _ =>
      have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
      rw [cstep_compute_looked _ _ _ hj]; simpa [Function.update_of_ne hij] using h
    | idle => simpa only [cstep, hj] using h
    | moving _ _ _ _ _ => simpa only [cstep, hj] using h
  | progress j s' =>
    cases hj : S.phase j with
    | moving st fr γ s τ =>
      have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ _ _ _ hj hc.1 hc.2]; simpa [Function.update_of_ne hij] using h
      · simpa only [cstep, hj, hc, ite_false] using h
    | idle => simpa only [cstep, hj] using h
    | looked _ _ => simpa only [cstep, hj] using h
  | arrive j =>
    cases hj : S.phase j with
    | moving st fr γ s τ =>
      have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
      rw [cstep_arrive_moving _ _ _ hj]; simpa [Function.update_of_ne hij] using h
    | idle => simpa only [cstep, hj] using h
    | looked _ _ => simpa only [cstep, hj] using h

/-- Under a fair scheduler every robot completes a whole cycle after every time. -/
theorem fullCycle_of_fair (hf : FairAt A.program s₀ adv ω) (s : ℕ) (i : Fin k) :
    ∃ u, FullCycle A.program s₀ adv ω s u i := by
  obtain ⟨a, ha, he, hm⟩ := hf i s
  obtain ⟨b, hb, he', hm'⟩ := hf i (a + 1)
  by_contra hcon
  have : (crun A.program adv s₀ ω b).phase i = .idle :=
    run_keep (Q := fun t => (crun A.program adv s₀ ω t).phase i = .idle) hb (idle_after_arrive he hm)
      fun r h1 h2 h => by
        rw [crun_succ]
        refine idle_step h fun fr hl => hcon ⟨b + 1, r, b, fr, by omega, h2, by omega, hl, h, he', hm'⟩
  rw [this] at hm'
  exact hm'

theorem fullCycles_of_fair (hf : FairAt A.program s₀ adv ω) (s : ℕ) :
    ∃ u, s ≤ u ∧ ∀ i, FullCycle A.program s₀ adv ω s u i := by
  choose u hu using fullCycle_of_fair hf s
  refine ⟨s + ∑ i, u i, by omega, fun i => ?_⟩
  obtain ⟨t₁, t₂, fr, h1, h2, h3, h4⟩ := hu i
  have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨t₁, t₂, fr, h1, h2, by omega, h4⟩

/-- **Finitely many active draws under a fair rigid scheduler scatter the robots.** -/
theorem apart_of_bounded (hA : Rests A) (hr : Rigid A.program s₀ adv)
    (hf : FairAt A.program s₀ adv ω) {M : ℕ} (hM : ∀ t, draws A adv s₀ ω t ≤ M) :
    ∃ T, ApartFrom (posRun A.program adv s₀ ω) T := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ t, draws A adv s₀ ω t ≤ draws A adv s₀ ω a := by
    have hb : BddAbove (Set.range (draws A adv s₀ ω)) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
    obtain ⟨a, ha⟩ := Nat.sSup_mem (Set.range_nonempty (draws A adv s₀ ω)) hb
    exact ⟨a, fun t => ha ▸ le_csSup hb ⟨t, rfl⟩⟩
  obtain ⟨v, hav, h1⟩ := fullCycles_of_fair hf a
  obtain ⟨u, hvu, h2⟩ := fullCycles_of_fair hf v
  refine ⟨v, apart_of_quiet hA hr (fun t h _ hact => ?_) hvu h1 h2⟩
  exact absurd (draws_lt h (Nat.lt_succ_self t) hact) (not_lt.2 (ha _))

theorem roundsFit_le {B : CurveProgram .weak} (m : ℕ) :
    ∀ {s u : ℕ}, RoundsFit B s₀ adv ω m s u → s ≤ u := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => rintro s u ⟨v, h1, h2, -⟩; exact h1.trans h2

/-- **Every two rounds before the robots are apart hold an active draw.** -/
theorem rounds_le (hA : Rests A) (hr : Rigid A.program s₀ adv) (i₀ : Fin k) {u : ℕ}
    (hu : ∀ v < u, ¬ ApartFrom (posRun A.program adv s₀ ω) v) :
    ∀ m s, RoundsFit A.program s₀ adv ω m s u →
      m + 2 * draws A adv s₀ ω s ≤ 2 * draws A adv s₀ ω u + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s h
    have hmono := draws_mono (A := A) (adv := adv) (s₀ := s₀) (ω := ω) (roundsFit_le m h)
    rcases m with _ | _ | m
    · omega
    · omega
    · obtain ⟨v, hsv, -, h1, w, hvw, hwu, h2, h3⟩ := h
      have hlt : draws A adv s₀ ω s < draws A adv s₀ ω w := by
        by_contra hcon
        refine hu v ?_ (apart_of_quiet hA hr (fun t a b hact => hcon (draws_lt a b hact)) hvw h1 h2)
        obtain ⟨t₁, t₂, _, a1, a2, a3, _⟩ := h2 i₀
        omega
      have := ih m (by omega) w h3
      omega

/-- **The rounds until the robots are apart**: at most twice the active draws, plus one. -/
theorem scatterRounds_le (hA : Rests A) {w : BlindWorld} {adv : CAdv w.n} {ω : CoinOutcome w.n}
    (hr : Rigid A.program w.start adv) (hT : ∃ T, ApartFrom (posRun A.program adv w.start ω) T) :
    ∃ T, scatterRounds A w adv ω ≤ ((2 * draws A adv w.start ω T + 1 : ℕ) : ℕ∞) := by
  refine ⟨Nat.find hT, (iInf₂_le (Nat.find hT) (Nat.find_spec hT)).trans ?_⟩
  norm_cast
  set T := Nat.find hT with hTd
  rcases Nat.eq_zero_or_pos T with h0 | hpos
  · rw [h0]; simp
  · have hn : 0 < w.n := by
      by_contra hn
      have : IsEmpty (Fin w.n) := by
        have : w.n = 0 := by omega
        rw [this]; infer_instance
      have h0 : ApartFrom (posRun A.program adv w.start ω) 0 :=
        ⟨fun i => isEmptyElim i, fun t _ => funext fun i => isEmptyElim i⟩
      have := Nat.find_min' hT h0
      omega
    have hspec : RoundsFit A.program w.start adv ω
        (Nat.findGreatest (fun m => RoundsFit A.program w.start adv ω m 0 T) T) 0 T :=
      Nat.findGreatest_spec (P := fun m => RoundsFit A.program w.start adv ω m 0 T) (Nat.zero_le T)
        (Nat.zero_le T)
    have := rounds_le hA hr ⟨0, hn⟩ (fun v hv => Nat.find_min hT hv) _ _ hspec
    simp only [draws, Finset.range_zero, Finset.sum_empty] at this
    simpa [draws] using this

end path

/-! ## The draws: the index read off a tape, and its law given the past -/

/-- The number of zeros before the first one; `none` for a tape without a one. -/
def idx (τ : Coin) : Option ℕ := if h : ∃ i, τ i = true then some (Nat.find h) else none

/-- A tape with the given index. -/
def tapeOf : Option ℕ → Coin
  | some m => fun b => decide (b = m)
  | none => fun _ => false

theorem idx_eq_some {τ : Coin} {m : ℕ} :
    idx τ = some m ↔ τ m = true ∧ ∀ b < m, τ b = false := by
  unfold idx
  split_ifs with h
  · rw [Option.some_inj, Nat.find_eq_iff]
    simp
  · simp only [false_iff, not_and]
    exact fun hm => absurd ⟨m, hm⟩ h

theorem idx_tapeOf (x : Option ℕ) : idx (tapeOf x) = x := by
  cases x with
  | none => simp [idx, tapeOf]
  | some m =>
    rw [idx_eq_some]
    exact ⟨by simp [tapeOf], fun b hb => by simp [tapeOf, hb.ne]⟩

theorem algorithm1_eq (D : Dests) (b : Bool) (τ : Coin) :
    algorithm1 D b τ = if b then (idx τ).elim 0 D.u else 0 := by
  unfold algorithm1 idx
  split_ifs <;> rfl

theorem algorithm1_rests (D : Dests) : Rests (algorithm1 D) := fun τ => by simp [algorithm1_eq]

theorem measurableSet_idx {k : ℕ} (c : ℕ) (i : Fin k) (x : Option ℕ) :
    MeasurableSet {ω : CoinOutcome k | idx (fun b => ω (c, i, b)) = x} := by
  have hv : ∀ q (v : Bool), MeasurableSet {ω : CoinOutcome k | ω q = v} := fun q v =>
    (measurable_pi_apply q : Measurable fun ω : CoinOutcome k => ω q) (measurableSet_singleton v)
  have h1 : ∀ m, MeasurableSet {ω : CoinOutcome k | idx (fun b => ω (c, i, b)) = some m} := by
    intro m
    simp only [idx_eq_some]
    have e : {ω : CoinOutcome k | ω (c, i, m) = true ∧ ∀ b < m, ω (c, i, b) = false} =
        {ω | ω (c, i, m) = true} ∩ ⋂ b, ⋂ (_ : b < m), {ω | ω (c, i, b) = false} := by
      ext ω; simp
    rw [e]
    exact (hv _ true).inter (.iInter fun b => .iInter fun _ => hv _ false)
  cases x with
  | some m => exact h1 m
  | none =>
    have e : {ω : CoinOutcome k | idx (fun b => ω (c, i, b)) = none} =
        (⋃ m, {ω | idx (fun b => ω (c, i, b)) = some m})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      cases idx (fun b => ω (c, i, b)) <;> simp
    rw [e]
    exact (MeasurableSet.iUnion h1).compl

/-- **A fresh draw is independent of the past**: if `B` depends on the tapes of the draws
`c < cn i` only, the next draw of `i` has the index `m` with probability `2⁻⁽ᵐ⁺¹⁾` given `B`. -/
theorem fresh_draw {k : ℕ} {B : Set (CoinOutcome k)} (hB : MeasurableSet B) (cn : Fin k → ℕ)
    (hd : ∀ ω ω' : CoinOutcome k, (∀ c i b, c < cn i → ω (c, i, b) = ω' (c, i, b)) → ω ∈ B → ω' ∈ B)
    (i : Fin k) (m : ℕ) :
    coinLaw k (B ∩ {ω | idx (fun b => ω (cn i, i, b)) = some m}) =
      coinLaw k B * (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
  have h : ProbabilityTheory.iIndepFun (fun (q : ℕ × Fin k × ℕ) (ω : CoinOutcome k) => ω q)
      (coinLaw k) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Fin k × ℕ =>
      MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract.fairCoin)
      (X := fun _ b => b) (fun _ => measurable_id)
  let past : Set (ℕ × Fin k × ℕ) := {q | q.1 < cn q.2.1}
  let T : Finset (ℕ × Fin k × ℕ) := (Finset.range (m + 1)).image fun b => (cn i, i, b)
  let σ : ℕ × Fin k × ℕ → MeasurableSpace (CoinOutcome k) := fun q =>
    MeasurableSpace.comap (fun ω : CoinOutcome k => ω q) (inferInstance : MeasurableSpace Bool)
  have hle : ∀ q, σ q ≤ (inferInstance : MeasurableSpace (CoinOutcome k)) := fun q => (measurable_pi_apply q).comap_le
  have hdis : Disjoint past (T : Set (ℕ × Fin k × ℕ)) := by
    rw [Set.disjoint_left]
    rintro q hq hq'
    simp only [T, Finset.coe_image, Set.mem_image] at hq'
    obtain ⟨b, -, rfl⟩ := hq'
    exact lt_irrefl (cn i) hq
  have hind := ProbabilityTheory.indep_iSup_of_disjoint (m := σ) (μ := coinLaw k) hle h hdis
  have hBm : MeasurableSet[⨆ q ∈ past, σ q] B := by
    let g : CoinOutcome k → CoinOutcome k := fun ω q => if q ∈ past then ω q else false
    have hg : @Measurable _ _ (⨆ q ∈ past, σ q) _ g := by
      refine @Measurable.of_eval _ _ _ (⨆ q ∈ past, σ q) _ g fun q => ?_
      by_cases hq : q ∈ past
      · simp only [g, hq, ite_true]
        exact Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ past) => σ q) q hq)
      · simp only [g, hq, ite_false]
        exact @measurable_const _ _ _ (⨆ q ∈ past, σ q) false
    have e : B = g ⁻¹' B := by
      ext ω
      refine ⟨hd ω (g ω) fun c j b hc => ?_, hd (g ω) ω fun c j b hc => ?_⟩
      · simp [g, past, hc]
      · simp [g, past, hc]
    rw [e]
    exact hg hB
  have eE : {ω : CoinOutcome k | idx (fun b => ω (cn i, i, b)) = some m} =
      Set.pi (T : Set (ℕ × Fin k × ℕ)) fun q => {decide (q.2.2 = m)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, idx_eq_some, Set.mem_pi, T, Finset.coe_image, Set.mem_image,
      Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff, forall_exists_index, and_imp]
    constructor
    · rintro ⟨h1, h2⟩ _ b hb rfl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
      · simp [h2 b h, h.ne]
      · simp [h1]
    · intro h
      refine ⟨by simpa using h _ m (Nat.lt_succ_self m) rfl, fun b hb => ?_⟩
      simpa [hb.ne] using h _ b (by omega) rfl
  have hEm : MeasurableSet[⨆ q ∈ (T : Set (ℕ × Fin k × ℕ)), σ q]
      {ω : CoinOutcome k | idx (fun b => ω (cn i, i, b)) = some m} := by
    rw [eE, Set.pi_def]
    refine @Finset.measurableSet_biInter _ _ (⨆ q ∈ (T : Set (ℕ × Fin k × ℕ)), σ q) _ T
      fun q hq => ?_
    exact le_iSup₂ (f := fun q (_ : q ∈ (T : Set (ℕ × Fin k × ℕ))) => σ q) q hq _
      ⟨_, measurableSet_singleton _, rfl⟩
  have hinj : Function.Injective fun b : ℕ => ((cn i, i, b) : ℕ × Fin k × ℕ) := fun a b h => by
    simpa using h
  have hE : coinLaw k {ω | idx (fun b => ω (cn i, i, b)) = some m} = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
    rw [eE]
    refine (Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)).trans ?_
    simp [MobilityMatters.Assemble.Plane.CoinRuns.fairCoin_face, T,
      Finset.card_image_of_injective _ hinj]
  rw [(ProbabilityTheory.Indep_iff _ _ _).1 hind B _ hBm hEm, hE]

/-! ## The run as a function of the drawn indices -/

section sim

variable (D : Dests) {k : ℕ} (adv : CAdv k) (s₀ : Config k)

/-- The index drawn by the event `e` in the state `S`; `none` if nothing is drawn. -/
def drawAt (S : CState k) (e : CEv k) (ω : CoinOutcome k) : Option ℕ :=
  match e with
  | .compute i =>
    match S.phase i with
    | .looked _ _ => idx fun b => ω (S.cnt i, i, b)
    | _ => none
  | _ => none

/-- One event on tape-free states, with the drawn index `x`. -/
def hstep (x : Option ℕ) (S : CState k) (e : CEv k) : CState k :=
  hideTape (cstep (algorithm1 D).program (fun q => tapeOf x q.2.2) S e)

/-- The tape-free history as a function of the drawn indices (newest first). -/
def sim : List (Option ℕ) → List (CState k)
  | [] => [cstart s₀]
  | x :: l => hstep D x ((sim l).headD (cstart s₀)) (adv l.length (sim l)) :: sim l

/-- The state after the draws `l`. -/
def simState (l : List (Option ℕ)) : CState k := (sim D adv s₀ l).headD (cstart s₀)

/-- The event after the draws `l`. -/
def simEv (l : List (Option ℕ)) : CEv k := adv l.length (sim D adv s₀ l)

/-- The indices drawn by the first `t` events. -/
def drawn : ℕ → CoinOutcome k → List (Option ℕ)
  | 0, _ => []
  | t + 1, ω => drawAt (simState D adv s₀ (drawn t ω)) (simEv D adv s₀ (drawn t ω)) ω :: drawn t ω

theorem drawn_length (t : ℕ) (ω : CoinOutcome k) : (drawn D adv s₀ t ω).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [drawn, ih]

theorem simState_cons (x : Option ℕ) (l : List (Option ℕ)) :
    simState D adv s₀ (x :: l) = hstep D x (simState D adv s₀ l) (simEv D adv s₀ l) := rfl

theorem drawAt_hide (S : CState k) (e : CEv k) (ω : CoinOutcome k) :
    drawAt (hideTape S) e ω = drawAt S e ω := by
  cases e with
  | compute i => simp only [drawAt, hideTape]; cases S.phase i <;> rfl
  | _ => rfl

theorem state_ext {S S' : CState k} (h1 : S.pos = S'.pos) (h2 : ∀ i, S.phase i = S'.phase i)
    (h3 : S.cnt = S'.cnt) : S = S' := by
  cases S; cases S'; simp only [CState.mk.injEq]; exact ⟨h1, funext h2, h3⟩

theorem hide_step (S : CState k) (e : CEv k) (ω : CoinOutcome k) :
    hideTape (cstep (algorithm1 D).program ω S e) = hstep D (drawAt S e ω) (hideTape S) e := by
  unfold hstep
  cases e with
  | idle => exact (hide_hide S).symm
  | look i fr =>
    cases h : S.phase i with
    | idle =>
      have h' : (hideTape S).phase i = .idle := by simp [hideTape, h, hidePhase]
      rw [cstep_look_idle _ _ _ _ h, cstep_look_idle _ _ _ _ h']
      refine state_ext rfl (fun l => ?_) rfl
      by_cases hl : l = i
      · subst hl; simp [hideTape, hidePhase]
      · simp only [hideTape, Function.update_of_ne hl]
        cases S.phase l <;> rfl
    | looked fr' seen =>
      have h' : (hideTape S).phase i = .looked fr' seen := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
    | moving st fr' γ s τ =>
      have h' : (hideTape S).phase i = .moving st fr' γ s fun _ => false := by
        simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
  | compute i =>
    cases h : S.phase i with
    | looked fr seen =>
      have h' : (hideTape S).phase i = .looked fr seen := by simp [hideTape, h, hidePhase]
      have hd : drawAt S (.compute i) ω = idx fun b => ω (S.cnt i, i, b) := by
        simp only [drawAt, h]
      rw [cstep_compute_looked _ _ _ h, cstep_compute_looked _ _ _ h', hd]
      refine state_ext rfl (fun l => ?_) rfl
      by_cases hl : l = i
      · subst hl
        simp only [hideTape, hidePhase, Function.update_self, BlindAlgo.program, algorithm1_eq]
        rw [show (fun b => tapeOf (idx fun b => ω (S.cnt l, l, b)) b) =
          tapeOf (idx fun b => ω (S.cnt l, l, b)) from rfl, idx_tapeOf]
      · simp only [hideTape, Function.update_of_ne hl]
        cases S.phase l <;> rfl
    | idle =>
      have h' : (hideTape S).phase i = .idle := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
    | moving st fr' γ s τ =>
      have h' : (hideTape S).phase i = .moving st fr' γ s fun _ => false := by
        simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
  | progress i s' =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      have h' : (hideTape S).phase i = .moving st fr γ s fun _ => false := by
        simp [hideTape, h, hidePhase]
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ _ _ _ h hc.1 hc.2, cstep_progress_moving _ _ _ _ h' hc.1 hc.2]
        refine state_ext rfl (fun l => ?_) rfl
        by_cases hl : l = i
        · subst hl; simp [hideTape, hidePhase]
        · simp only [hideTape, Function.update_of_ne hl]
          cases S.phase l <;> rfl
      · simp only [cstep, h, h', hc, ite_false]; exact (hide_hide S).symm
    | idle =>
      have h' : (hideTape S).phase i = .idle := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
    | looked fr' seen =>
      have h' : (hideTape S).phase i = .looked fr' seen := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
  | arrive i =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      have h' : (hideTape S).phase i = .moving st fr γ s fun _ => false := by
        simp [hideTape, h, hidePhase]
      rw [cstep_arrive_moving _ _ _ h, cstep_arrive_moving _ _ _ h']
      refine state_ext rfl (fun l => ?_) rfl
      by_cases hl : l = i
      · subst hl; simp [hideTape, hidePhase]
      · simp only [hideTape, Function.update_of_ne hl]
        cases S.phase l <;> rfl
    | idle =>
      have h' : (hideTape S).phase i = .idle := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm
    | looked fr' seen =>
      have h' : (hideTape S).phase i = .looked fr' seen := by simp [hideTape, h, hidePhase]
      simp only [cstep, h, h']; exact (hide_hide S).symm

variable {adv}

/-- **The tape-free history is a function of the drawn indices**, for a scheduler that sees
configurations. -/
theorem sim_drawn (hs : SeesConfigurations adv) (ω : CoinOutcome k) (t : ℕ) :
    (chist (algorithm1 D).program adv s₀ ω t).map hideTape = sim D adv s₀ (drawn D adv s₀ t ω) ∧
      hideTape (crun (algorithm1 D).program adv s₀ ω t) = simState D adv s₀ (drawn D adv s₀ t ω) ∧
      evAt (algorithm1 D).program adv s₀ ω t = simEv D adv s₀ (drawn D adv s₀ t ω) := by
  have key : ∀ t, (chist (algorithm1 D).program adv s₀ ω t).map hideTape =
      sim D adv s₀ (drawn D adv s₀ t ω) →
      hideTape (crun (algorithm1 D).program adv s₀ ω t) = simState D adv s₀ (drawn D adv s₀ t ω) ∧
      evAt (algorithm1 D).program adv s₀ ω t = simEv D adv s₀ (drawn D adv s₀ t ω) := by
    intro t h
    constructor
    · unfold crun simState
      rw [← h]
      cases chist (algorithm1 D).program adv s₀ ω t <;> rfl
    · unfold evAt simEv
      rw [drawn_length]
      refine hs t _ _ ?_
      rw [← h, List.map_map]
      exact List.map_congr_left fun S _ => (hide_hide S).symm
  have main : ∀ t, (chist (algorithm1 D).program adv s₀ ω t).map hideTape =
      sim D adv s₀ (drawn D adv s₀ t ω) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨h1, h2⟩ := key t ih
      show hideTape (cstep _ ω (crun (algorithm1 D).program adv s₀ ω t)
        (evAt (algorithm1 D).program adv s₀ ω t)) ::
          (chist (algorithm1 D).program adv s₀ ω t).map hideTape = _
      rw [hide_step, ih, ← drawAt_hide, h1, h2]
      rfl
  exact ⟨main t, key t (main t)⟩

theorem hstep_cnt_le (x : Option ℕ) (S : CState k) (e : CEv k) (i : Fin k) :
    S.cnt i ≤ (hstep D x S e).cnt i := cnt_le_cstep _ _ _ _ _

/-- The drawn indices depend on the tapes of the draws made only. -/
theorem drawn_past (t : ℕ) : ∀ (l : List (Option ℕ)) (ω ω' : CoinOutcome k),
    (∀ c i b, c < (simState D adv s₀ l).cnt i → ω (c, i, b) = ω' (c, i, b)) →
      drawn D adv s₀ t ω = l → drawn D adv s₀ t ω' = l := by
  induction t with
  | zero => intro l ω ω' _ h; exact h
  | succ t ih =>
    rintro l ω ω' hag rfl
    simp only [drawn] at hag ⊢
    set l' := drawn D adv s₀ t ω with hl'
    have h1 : drawn D adv s₀ t ω' = l' := ih l' ω ω' (fun c i b hc => hag c i b
      (lt_of_lt_of_le hc (by rw [simState_cons]; exact hstep_cnt_le D _ _ _ i))) rfl
    rw [h1]
    congr 1
    rw [simState_cons] at hag
    generalize simState D adv s₀ l' = S at hag ⊢
    generalize simEv D adv s₀ l' = e at hag ⊢
    cases e with
    | compute i =>
      cases h : S.phase i with
      | looked fr seen =>
        simp only [drawAt, h]
        congr 1
        funext b
        refine (hag _ i b ?_).symm
        simp only [hstep, hideTape]
        rw [cstep_compute_looked _ _ _ h]
        simp
      | idle => simp only [drawAt, h]
      | moving st fr γ s τ => simp only [drawAt, h]
    | _ => rfl

theorem measurableSet_drawn (t : ℕ) : ∀ l, MeasurableSet (drawn D adv s₀ t ⁻¹' {l}) := by
  induction t with
  | zero =>
    intro l
    exact MeasurableSet.const ([] ∈ ({l} : Set (List (Option ℕ))))
  | succ t ih =>
    intro l
    cases l with
    | nil =>
      convert MeasurableSet.empty
      ext ω; simp [drawn]
    | cons x l =>
      have e : drawn D adv s₀ (t + 1) ⁻¹' {x :: l} = drawn D adv s₀ t ⁻¹' {l} ∩
          {ω | drawAt (simState D adv s₀ l) (simEv D adv s₀ l) ω = x} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, drawn, List.cons.injEq, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
        · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩
      rw [e]
      refine (ih l).inter ?_
      generalize simState D adv s₀ l = S
      generalize simEv D adv s₀ l = e
      cases e with
      | compute i =>
        cases h : S.phase i with
        | looked fr seen => simp only [drawAt, h]; exact measurableSet_idx _ i x
        | idle => simp only [drawAt, h]; exact MeasurableSet.const _
        | moving st fr γ s τ => simp only [drawAt, h]; exact MeasurableSet.const _
      | _ => exact MeasurableSet.const (none = x)

theorem measurable_of_drawn {α : Type*} [MeasurableSpace α] (t : ℕ) (g : List (Option ℕ) → α) :
    Measurable fun ω => g (drawn D adv s₀ t ω) := by
  intro s _
  have e : (fun ω => g (drawn D adv s₀ t ω)) ⁻¹' s =
      ⋃ l ∈ {l | g l ∈ s}, drawn D adv s₀ t ⁻¹' {l} := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => measurableSet_drawn D s₀ t l

/-- An integral, split by the drawn indices. -/
theorem lintegral_drawn (t : ℕ) (G : CoinOutcome k → ℝ≥0∞) :
    ∫⁻ ω, G ω ∂(coinLaw k) = ∑' l, ∫⁻ ω in drawn D adv s₀ t ⁻¹' {l}, G ω ∂(coinLaw k) := by
  rw [← lintegral_iUnion (measurableSet_drawn D s₀ t)
    (fun a b hab => Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2))]
  have : ⋃ l, drawn D adv s₀ t ⁻¹' {l} = Set.univ := by ext ω; simp
  rw [this, setLIntegral_univ]

end sim

/-! ## The expected number of active draws -/

/-- `ψ 0 = 0`, `ψ (s+1) = R (ψ s + 1)`: the expected number of draws until `s` good ones in a row,
if a draw is good with probability `1/R`. -/
def psi (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => R * (psi R s + 1)

theorem psi_mono {R : ℕ} (hR : 1 ≤ R) : Monotone (psi R) :=
  monotone_nat_of_le_succ fun s => by
    simp only [psi]; nlinarith [Nat.zero_le (psi R s)]

theorem psi_le {R : ℕ} (hR : 2 ≤ R) (s : ℕ) : psi R s + 2 ≤ 2 * R ^ s := by
  induction s with
  | zero => simp [psi]
  | succ s ih =>
    simp only [psi, pow_succ]
    nlinarith

/-- For every frame and every other robot at most `β` indices are bad. -/
def BadAtMost (D : Dests) (β : ℕ) : Prop :=
  ∀ (fr : Frame) (x y : P) (s : Finset ℕ),
    (∀ m ∈ s, Bad fr.origin x y (fr.toGlobal (D.u m))) → s.card ≤ β

/-- Every circle: at most four bad indices for each other robot. -/
theorem badAtMost_four (D : Dests) : BadAtMost D 4 := fun fr x y s hs =>
  card_bad_four (q := fun m => fr.toGlobal (D.u m)) ((toGlobal_inj fr).comp D.inj)
    (fun m => by rw [dist_toGlobal, D.on_circle m]) fr.origin x y s hs

/-- A circle that encloses the robot: at most two (p. 8). -/
theorem badAtMost_two {D : Dests} (hD : D.Encloses) : BadAtMost D 2 := fun fr x y s hs =>
  card_bad_two (q := fun m => fr.toGlobal (D.u m)) ((toGlobal_inj fr).comp D.inj)
    (c := fr.toGlobal D.c) (fun m => by rw [dist_toGlobal, D.on_circle m])
    (by
      rw [← Frame.toGlobal_zero fr, dist_toGlobal]
      exact mul_le_mul_of_nonneg_left hD (inv_nonneg.2 fr.scale_pos.le)) x y s hs

section expect

variable {D : Dests} {β k : ℕ} {adv : CAdv k} {s₀ : Config k}

/-- **A good index among the first `β (n-1) + 1`.** -/
theorem exists_good (hβ : BadAtMost D β) (S : CState k) (fr : Frame) (i : Fin k)
    (ho : fr.origin = S.pos i) : ∃ m ≤ β * (k - 1), ∀ l, l ≠ i →
      ¬ Bad (S.pos i) (S.pos l) (target S l) (fr.toGlobal (D.u m)) := by
  by_contra hcon
  push Not at hcon
  let B : Fin k → Finset ℕ := fun l => (Finset.range (β * (k - 1) + 1)).filter fun m =>
    Bad (S.pos i) (S.pos l) (target S l) (fr.toGlobal (D.u m))
  have h1 : Finset.range (β * (k - 1) + 1) ⊆ (Finset.univ.erase i).biUnion B := by
    intro m hm
    obtain ⟨l, hl, hb⟩ := hcon m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩,
      Finset.mem_filter.2 ⟨hm, hb⟩⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ B β fun l _ =>
    hβ fr (S.pos l) (target S l) (B l) fun m hm => by
      rw [ho]; exact (Finset.mem_filter.1 hm).2)
  rw [Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, mul_comm (k - 1) β] at h2
  omega

/-- The number of settled robots. -/
def settledCount (S : CState k) : ℕ := (Finset.univ.filter fun i => Settled S i).card

theorem settledCount_mono {S S' : CState k} (h : ∀ i, Settled S i → Settled S' i) :
    settledCount S ≤ settledCount S' :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => h i)

theorem settledCount_lt {S S' : CState k} (h : ∀ i, Settled S i → Settled S' i) {i : Fin k}
    (h1 : ¬ Settled S i) (h2 : Settled S' i) : settledCount S < settledCount S' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.monotone_filter_right _ fun i _ => h i, fun he => h1 ?_⟩)
  have : i ∈ Finset.univ.filter fun i => Settled S' i := Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  rw [← he] at this
  exact (Finset.mem_filter.1 this).2

/-- The active draws among the drawn indices `l`. -/
def simDraws (D : Dests) (adv : CAdv k) (s₀ : Config k) : List (Option ℕ) → ℕ
  | [] => 0
  | _ :: l => simDraws D adv s₀ l +
      if Active (simState D adv s₀ l) (simEv D adv s₀ l) then 1 else 0

/-- The potential: the active draws so far, and the expected number still to come. -/
def pot (D : Dests) (adv : CAdv k) (s₀ : Config k) (R : ℕ) (l : List (Option ℕ)) : ℕ :=
  simDraws D adv s₀ l + (psi R k - psi R (settledCount (simState D adv s₀ l)))

theorem draws_eq (hs : SeesConfigurations adv) (ω : CoinOutcome k) (t : ℕ) :
    draws (algorithm1 D) adv s₀ ω t = simDraws D adv s₀ (drawn D adv s₀ t ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨-, h2, h3⟩ := sim_drawn D s₀ hs ω t
    have h4 : ActiveAt (algorithm1 D) adv s₀ ω t ↔ Active (simState D adv s₀ (drawn D adv s₀ t ω))
        (simEv D adv s₀ (drawn D adv s₀ t ω)) := by
      rw [← h2, ← h3, active_hide]; exact Iff.rfl
    have h5 : draws (algorithm1 D) adv s₀ ω (t + 1) = draws (algorithm1 D) adv s₀ ω t +
        if ActiveAt (algorithm1 D) adv s₀ ω t then 1 else 0 := by
      simp only [draws]; rw [Finset.sum_range_succ]
    rw [h5, ih]
    simp only [drawn, simDraws, h4]

/-- The average over a draw that is good with probability at least `1/R`. -/
theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B E : Set Ω}
    (hB : MeasurableSet B) (hE : MeasurableSet E) {m R a p q : ℕ} (hq : R * (p + 1) ≤ q)
    (hR : 2 ^ (m + 1) ≤ R) (hμ : μ (B ∩ E) = μ B * (1 / 2 : ℝ≥0∞) ^ (m + 1)) {G : Ω → ℕ}
    (h1 : ∀ ω ∈ B ∩ E, G ω ≤ a + 1 + (q - R * (p + 1))) (h0 : ∀ ω ∈ B \ E, G ω ≤ a + 1 + q) :
    ∫⁻ ω in B, (G ω : ℝ≥0∞) ∂μ ≤ ((a + (q - p) : ℕ) : ℝ≥0∞) * μ B := by
  set r : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (m + 1) with hr
  have hr1 : r ≤ 1 := pow_le_one₀ (by simp) (by simp)
  have hrr : r + (1 - r) = 1 := add_tsub_cancel_of_le hr1
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hd : μ (B \ E) = μ B * (1 - r) := by
    have e := measure_inter_add_sdiff (μ := μ) B hE
    have e2 : μ B * r + μ B * (1 - r) = μ B := by rw [← mul_add, hrr, mul_one]
    rw [hμ] at e
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top (measure_ne_top μ B) hrt)).1 (e.trans e2.symm)
  have hRr : (1 : ℝ≥0∞) ≤ (R : ℝ≥0∞) * r := by
    have : ((2 : ℝ≥0∞) ^ (m + 1)) * r = 1 := by
      rw [hr, ← mul_pow, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    rw [← this]
    gcongr
    exact_mod_cast hR
  set a1 : ℝ≥0∞ := ((a + 1 + (q - R * (p + 1)) : ℕ) : ℝ≥0∞) with ha1
  set a0 : ℝ≥0∞ := ((a + 1 + q : ℕ) : ℝ≥0∞) with ha0
  have hp : p + 1 ≤ q := by
    have : 1 ≤ R := (Nat.one_le_two_pow).trans hR
    nlinarith
  have k0 : a0 = a1 + (R : ℝ≥0∞) * ((p : ℝ≥0∞) + 1) := by
    rw [ha0, ha1]; norm_cast; omega
  have k1 : a0 = ((a + (q - p) : ℕ) : ℝ≥0∞) + ((p : ℝ≥0∞) + 1) := by
    rw [ha0]; norm_cast; omega
  have key : a1 * r + a0 * (1 - r) ≤ ((a + (q - p) : ℕ) : ℝ≥0∞) := by
    refine ENNReal.le_of_add_le_add_right (a := (p : ℝ≥0∞) + 1) (by finiteness) ?_
    rw [← k1]
    calc a1 * r + a0 * (1 - r) + ((p : ℝ≥0∞) + 1)
        ≤ a1 * r + a0 * (1 - r) + ((R : ℝ≥0∞) * r) * ((p : ℝ≥0∞) + 1) := by
          gcongr
          exact le_mul_of_one_le_left (zero_le) hRr
      _ = (a1 + (R : ℝ≥0∞) * ((p : ℝ≥0∞) + 1)) * r + a0 * (1 - r) := by ring
      _ = a0 := by rw [← k0, ← mul_add, hrr, mul_one]
  rw [← lintegral_inter_add_sdiff _ B hE]
  calc ∫⁻ ω in B ∩ E, (G ω : ℝ≥0∞) ∂μ + ∫⁻ ω in B \ E, (G ω : ℝ≥0∞) ∂μ
      ≤ ∫⁻ _ in B ∩ E, a1 ∂μ + ∫⁻ _ in B \ E, a0 ∂μ := by
        refine add_le_add (setLIntegral_mono' (hB.inter hE) fun ω hω => ?_)
          (setLIntegral_mono' (hB.diff hE) fun ω hω => ?_)
        · rw [ha1]; exact_mod_cast h1 ω hω
        · rw [ha0]; exact_mod_cast h0 ω hω
    _ = (a1 * r + a0 * (1 - r)) * μ B := by
        rw [setLIntegral_const, setLIntegral_const, hμ, hd]; ring
    _ ≤ _ := by gcongr

/-- **The potential does not grow in expectation.** -/
theorem pot_step (hβ : BadAtMost D β) (hs : SeesConfigurations adv)
    (hr : Rigid (algorithm1 D).program s₀ adv) (t : ℕ) :
    ∫⁻ ω, (pot D adv s₀ (2 ^ (β * (k - 1) + 1)) (drawn D adv s₀ (t + 1) ω) : ℝ≥0∞) ∂(coinLaw k) ≤
      ∫⁻ ω, (pot D adv s₀ (2 ^ (β * (k - 1) + 1)) (drawn D adv s₀ t ω) : ℝ≥0∞) ∂(coinLaw k) := by
  set R := 2 ^ (β * (k - 1) + 1) with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  rw [lintegral_drawn D (adv := adv) s₀ t, lintegral_drawn D (adv := adv) s₀ t]
  refine ENNReal.tsum_le_tsum fun l => ?_
  set B := drawn D adv s₀ t ⁻¹' {l} with hB
  have hBm : MeasurableSet B := measurableSet_drawn D s₀ t l
  have hrhs : ∫⁻ ω in B, (pot D adv s₀ R (drawn D adv s₀ t ω) : ℝ≥0∞) ∂(coinLaw k) =
      (pot D adv s₀ R l : ℝ≥0∞) * coinLaw k B := by
    rw [setLIntegral_congr_fun (g := fun _ => (pot D adv s₀ R l : ℝ≥0∞)) hBm fun ω hω => by
      have : drawn D adv s₀ t ω = l := hω
      simp only [this], setLIntegral_const]
  rw [hrhs]
  rcases B.eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
  · simp [he]
  have hω₀ : drawn D adv s₀ t ω₀ = l := hω₀
  obtain ⟨-, h2, h3⟩ := sim_drawn D s₀ hs ω₀ t
  rw [hω₀] at h2 h3
  have hwf : WF (simState D adv s₀ l) := by rw [← h2, wf_hide]; exact wf_run t
  have hem : EndsMoves (simState D adv s₀ l) (simEv D adv s₀ l) := by
    rw [← h2, ← h3]; exact endsMoves_hide (endsMoves_run hr t)
  have hnext : ∀ ω ∈ B, drawn D adv s₀ (t + 1) ω =
      drawAt (simState D adv s₀ l) (simEv D adv s₀ l) ω :: l := by
    intro ω hω
    have : drawn D adv s₀ t ω = l := hω
    simp only [drawn, this]
  by_cases hact : Active (simState D adv s₀ l) (simEv D adv s₀ l)
  · obtain ⟨i, fr, seen, he, hph, hc⟩ := id hact
    have ho : fr.origin = (simState D adv s₀ l).pos i := by
      have := hwf i; rw [hph] at this; exact this
    obtain ⟨m, hm, hgood⟩ := exists_good hβ (simState D adv s₀ l) fr i ho
    have hns := Active.not_settled hph hc
    have hlt : settledCount (simState D adv s₀ l) < k := by
      refine lt_of_lt_of_le (Finset.card_lt_card (Finset.filter_ssubset.2
        ⟨i, Finset.mem_univ _, hns⟩)) (by simp)
    have hdraw : ∀ ω, drawAt (simState D adv s₀ l) (simEv D adv s₀ l) ω =
        idx fun b => ω ((simState D adv s₀ l).cnt i, i, b) := fun ω => by
      rw [he]; simp only [drawAt, hph]
    refine average (p := psi R (settledCount (simState D adv s₀ l))) (q := psi R k)
      (m := m) (R := R) hBm (measurableSet_idx ((simState D adv s₀ l).cnt i) i (some m))
      ?_ ?_ ?_ ?_ ?_
    · exact psi_mono hR1 (Nat.succ_le_of_lt hlt)
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · exact fresh_draw hBm (simState D adv s₀ l).cnt
        (fun ω ω' h hω => drawn_past D s₀ t l ω ω' h hω) i m
    · rintro ω ⟨hω, hE⟩
      have hE : idx (fun b => ω ((simState D adv s₀ l).cnt i, i, b)) = some m := hE
      rw [hnext ω hω, hdraw, hE]
      simp only [pot, simDraws, hact, ite_true]
      refine Nat.add_le_add_left (Nat.sub_le_sub_left ?_ _) _
      refine psi_mono hR1 (a := settledCount (simState D adv s₀ l) + 1) ?_
      obtain ⟨g1, g2⟩ := good_step (A := algorithm1 D)
        (fun q : ℕ × Fin k × ℕ => tapeOf (some m) q.2.2) hph hc (fun j hj => by
          have : algorithm1 D true (fun b => tapeOf (some m) b) = D.u m := by
            rw [algorithm1_eq, show (fun b => tapeOf (some m) b) = tapeOf (some m) from rfl,
              idx_tapeOf]; rfl
          rw [this]; exact hgood j hj)
      rw [simState_cons, he]
      exact settledCount_lt (fun j hj => (settled_hide _ j).2 (g2 j hj)) hns ((settled_hide _ i).2 g1)
    · rintro ω ⟨hω, -⟩
      rw [hnext ω hω]
      simp only [pot, simDraws, hact, ite_true]
      omega
  · calc ∫⁻ ω in B, (pot D adv s₀ R (drawn D adv s₀ (t + 1) ω) : ℝ≥0∞) ∂(coinLaw k)
        ≤ ∫⁻ _ in B, (pot D adv s₀ R l : ℝ≥0∞) ∂(coinLaw k) := by
          refine setLIntegral_mono' hBm fun ω hω => ?_
          rw [hnext ω hω]
          norm_cast
          simp only [pot, simDraws, hact, ite_false, add_zero]
          refine Nat.add_le_add_left (Nat.sub_le_sub_left (psi_mono hR1 ?_) _) _
          rw [simState_cons]
          exact settledCount_mono fun j hj => (settled_hide _ j).2
            ((passive_step _ (algorithm1_rests D) hwf hem hact).settled hj)
      _ = _ := setLIntegral_const _ _

/-- **The expected number of active draws is at most `ψ n`**, `R = 2^(β (n-1) + 1)`. -/
theorem lintegral_draws_le (hβ : BadAtMost D β) (hs : SeesConfigurations adv)
    (hr : Rigid (algorithm1 D).program s₀ adv) :
    ∫⁻ ω, ⨆ t, (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) ∂(coinLaw k) ≤
      (psi (2 ^ (β * (k - 1) + 1)) k : ℝ≥0∞) := by
  have hmeas : ∀ t, Measurable fun ω => (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) := fun t => by
    simp only [draws_eq hs]
    exact measurable_of_drawn D s₀ t fun l => (simDraws D adv s₀ l : ℝ≥0∞)
  rw [lintegral_iSup hmeas fun a b h ω => Nat.cast_le.2 (draws_mono h)]
  refine iSup_le fun t => ?_
  have h1 : ∀ t, ∫⁻ ω, (pot D adv s₀ (2 ^ (β * (k - 1) + 1)) (drawn D adv s₀ t ω) : ℝ≥0∞)
      ∂(coinLaw k) ≤ (psi (2 ^ (β * (k - 1) + 1)) k : ℝ≥0∞) := by
    intro t
    induction t with
    | zero =>
      simp only [drawn, lintegral_const, measure_univ, mul_one]
      norm_cast
      simp only [pot, simDraws]
      omega
    | succ t ih => exact (pot_step hβ hs hr t).trans ih
  refine (lintegral_mono fun ω => ?_).trans (h1 t)
  have h2 : draws (algorithm1 D) adv s₀ ω t ≤
      pot D adv s₀ (2 ^ (β * (k - 1) + 1)) (drawn D adv s₀ t ω) := by
    rw [draws_eq hs]; exact Nat.le_add_right _ _
  exact Nat.cast_le.2 h2

/-- Almost surely the active draws are bounded. -/
theorem ae_draws_bounded (hs : SeesConfigurations adv) (hr : Rigid (algorithm1 D).program s₀ adv) :
    ∀ᵐ ω ∂(coinLaw k), ∃ M, ∀ t, draws (algorithm1 D) adv s₀ ω t ≤ M := by
  have hmeas : Measurable fun ω => ⨆ t, (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) :=
    Measurable.iSup fun t => by
      simp only [draws_eq hs]
      exact measurable_of_drawn D s₀ t fun l => (simDraws D adv s₀ l : ℝ≥0∞)
  have h := ae_lt_top hmeas (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (lintegral_draws_le (badAtMost_four D) hs hr))
  filter_upwards [h] with ω hω
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hω.ne
  refine ⟨M, fun t => ?_⟩
  exact_mod_cast (le_iSup (fun t => (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞)) t).trans hM.le

end expect

/-! ## Theorems 2 and 5 -/

theorem ae_of_probOne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → Prop} (h : ProbOne μ G) : ∀ᵐ ω ∂μ, G ω := by
  obtain ⟨S, hS, h1, hG⟩ := h
  filter_upwards [(prob_compl_eq_zero_iff hS).2 h1 |> compl_mem_ae_iff.2] with ω hω
  exact hG ω (by simpa using hω)

/-- Almost surely the robots are apart for good from some time on. -/
theorem ae_apart (D : Dests) {w : BlindWorld} {adv : CAdv w.n} (h : Allowed (algorithm1 D) w adv) :
    ∀ᵐ ω ∂(coinLaw w.n), ∃ T, ApartFrom (posRun (algorithm1 D).program adv w.start ω) T := by
  obtain ⟨hs, hr, hf⟩ := h
  filter_upwards [ae_draws_bounded hs hr, ae_of_probOne hf] with ω ⟨M, hM⟩ hω
  exact apart_of_bounded (algorithm1_rests D) hr hω hM

/-- **Theorem 2** (p. 9): Algorithm 1 solves asynchronous rigid scattering in the plane with
probability 1, for every team, every start, every circle and every allowed scheduler. -/
theorem theorem2 (D : Dests) (w : BlindWorld) :
    model_async_rigid_blind_coins.Solves (algorithm1 D) w := fun _ h =>
  MobilityMatters.Assemble.Plane.CoinRuns.ProbOne.of_ae (ae_apart D h)

/-- The expected number of rounds, from a bound `β` on the bad indices for each other robot. -/
theorem expRounds_of_bad {D : Dests} {β : ℕ} (hβ : BadAtMost D β) (w : BlindWorld) :
    ExpRoundsLe (algorithm1 D) w (2 * psi (2 ^ (β * (w.n - 1) + 1)) w.n + 1) := by
  intro adv h
  calc ∫⁻ ω, ((scatterRounds (algorithm1 D) w adv ω : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n)
      ≤ ∫⁻ ω, (2 * (⨆ t, (draws (algorithm1 D) adv w.start ω t : ℝ≥0∞)) + 1) ∂(coinLaw w.n) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_apart D h] with ω hω
        obtain ⟨T, hT⟩ := scatterRounds_le (algorithm1_rests D) h.2.1 hω
        have h1 : ((scatterRounds (algorithm1 D) w adv ω : ℕ∞) : ℝ≥0∞) ≤
            ((2 * draws (algorithm1 D) adv w.start ω T + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast ENat.toENNReal_le.2 hT
        refine h1.trans ?_
        push_cast
        gcongr
        exact le_iSup (fun t => (draws (algorithm1 D) adv w.start ω t : ℝ≥0∞)) T
    _ = 2 * ∫⁻ ω, ⨆ t, (draws (algorithm1 D) adv w.start ω t : ℝ≥0∞) ∂(coinLaw w.n) + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp)]
        simp
    _ ≤ _ := by
        push_cast
        gcongr
        exact lintegral_draws_le hβ h.1 h.2.1

/-- The arithmetic of Theorem 5: `n (2(n-1)+1) ≤ 2 n²`. -/
theorem psi_exponent (n : ℕ) : 2 * psi (2 ^ (2 * (n - 1) + 1)) n + 1 ≤ 4 * 2 ^ (2 * n ^ 2) := by
  have h1 := psi_le (R := 2 ^ (2 * (n - 1) + 1)) (by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 * (n - 1)); omega) n
  have h2 : (2 ^ (2 * (n - 1) + 1)) ^ n ≤ 2 ^ (2 * n ^ 2) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith
  omega

/-- **Theorem 5** (p. 16), for a circle that encloses the robot: Algorithm 1 scatters `n` robots in
expected `O(2^(2 n²))` rounds. -/
theorem theorem5 {D : Dests} (hD : D.Encloses) (w : BlindWorld) :
    ExpRoundsLe (algorithm1 D) w (4 * 2 ^ (2 * w.n ^ 2)) := fun adv h =>
  (expRounds_of_bad (badAtMost_two hD) w adv h).trans (Nat.cast_le.2 (psi_exponent w.n))

/-- What the proof gives for an arbitrary circle: expected `O(2^(4 n²))` rounds. -/
theorem expRounds_any_circle (D : Dests) (w : BlindWorld) :
    ExpRoundsLe (algorithm1 D) w (4 * 2 ^ (4 * w.n ^ 2)) := by
  intro adv h
  refine (expRounds_of_bad (badAtMost_four D) w adv h).trans (Nat.cast_le.2 ?_)
  have h1 := psi_le (R := 2 ^ (4 * (w.n - 1) + 1)) (by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := 4 * (w.n - 1)); omega) w.n
  have h2 : (2 ^ (4 * (w.n - 1) + 1)) ^ w.n ≤ 2 ^ (4 * w.n ^ 2) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    generalize w.n = n
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith
  omega

/-- **Theorem 5 as printed**, for every circle. A definition, NOT proved: the printed count of bad
points (p. 8) is not established for a circle that does not enclose the robot (gap G2). -/
def Theorem5AnyCircle : Prop :=
  ∀ D : Dests, ∃ C : ℕ, ∀ w : BlindWorld, ExpRoundsLe (algorithm1 D) w (C * 2 ^ (2 * w.n ^ 2) + C)

/-! ## The rows -/

/-- **Row 0 with the source's bound** `2^(2 n²)` (generator patch approved on #884): one blind
algorithm, no colours, with probability 1, in expected `O(2^(2 n²))` rounds. -/
theorem row0_source : ClaimT model_async_rigid_blind_coins .finite (.atMost fun _ => 0) .finite
    (.bigO fun w => 2 ^ (2 * (model_async_rigid_blind_coins.size w ^ 2))) := by
  have hb := theorem5 circleDests_encloses
  refine ⟨algorithm1 circleDests, 0, ⟨twinWorld, trivial, trivial⟩, fun _ _ => le_rfl, trivial,
    ⟨⟨4, fun w _ => ?_⟩, fun w _ => ⟨_, hb w⟩⟩, fun w _ => theorem2 _ w⟩
  exact (Nat.sInf_le (hb w)).trans (Nat.le_add_right _ _)

/-- **The survey's row of [Lechine2019Asynchronous] at the coin model**: `row0_source`, since the
generated row has the source's bound `2^(2 n²)` (hub task 884). -/
theorem obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model :
    Claims.scattering.obligation_Lechine2019Asynchronous_async_rigid_blind_0
      model_async_rigid_blind_coins model_async_rigid_blind_coins_assumptions :=
  row0_source

/-- **The optimality row `colours` at the model**: no colours; the lower half is empty at 0. -/
theorem optimal_colours_async_rigid_blind_at_model :
    Claims.scattering.obligation_optimal_colours_async_rigid_blind
      model_async_rigid_blind_coins model_async_rigid_blind_coins_assumptions :=
  ⟨⟨algorithm1 circleDests, 0, ⟨twinWorld, trivial, trivial⟩, fun _ _ => le_rfl, trivial, trivial,
    fun w _ => theorem2 _ w⟩, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Scattering.AsyncRigidBlindCoins
