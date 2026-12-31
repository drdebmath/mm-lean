module

public import MobilityMatters.Survey.Scattering.AsyncWeakCoinModel
public import MobilityMatters.Survey.Scattering.AsyncRigidBlindCoins
public import Mathlib.Data.Rat.Denumerable

@[expose] public section

/-!
# Scattering with dense random directions on the ASYNC coin runs (hub task #7070)

Variant `scattering/async-weak`, at `model_async_weak_coins` (`AsyncWeakCoinModel.lean`): ASYNC, flexible
moves (`δ > 0`), local weak multiplicity detection, frames chosen by the scheduler in every cycle.

**The algorithm is ours, not Algorithm 3 of [Lechine2019Asynchronous]** (arXiv 1905.09177). A robot that
is alone on its point stays. Otherwise it moves one local unit in the direction `u m`, where `m` is the
number of zeros before the first one on its tape and `u 0, u 1, …` is dense on the unit circle. This is
Algorithm 1 of the source (p. 7) with a dense sequence (`denseDests`), used with flexible moves. It
ignores the other points. The two survey rows ask for *some* algorithm.

## Status

`Allowed` is the scheduler class of the model: `SeesConfigurations`, `InstantCompute`, `Flexible`, and
fair with probability 1.

| Source | Lean name | Status |
|---|---|---|
| our algorithm scatters every team from every start with probability 1 | `dense_scatters` | PROVED (over `Allowed` schedulers) |
| the expected number of active draws is bounded by a number that depends on `n` only | `expected_draws_bounded` | PROVED (over `Allowed` schedulers); not in the source |
| row `obligation_Lechine2019Asynchronous_async_weak_0` | `obligation_Lechine2019Asynchronous_async_weak_0_at_model` | PROVED (over `Allowed` schedulers), by our algorithm; its time `finite` asks nothing |
| row `obligation_optimal_colours_async_weak` | `obligation_optimal_colours_async_weak_at_model` | PROVED (over `Allowed` schedulers), by our algorithm; the lower half is empty at 0 |
| Theorem 4 (p. 13), Algorithm 3, line 12 as printed | `AsyncWeakCoins.theorem4_printed_fails` | its NEGATION is PROVED there (#7066) |
| Theorem 4 (p. 13), Algorithm 3, line 12 repaired | `AsyncWeakCoins.Theorem4Repaired` | STATED ONLY; a scheduler that seems to defeat it is known numerically only (#7070, notes 34240 to 34243) |
| a bound on the expected number of rounds | none | NOT STATED; the source gives none |

## The proof

A draw is *active* if the robot shares its point (`Active`). `base` and `disp` are the origin and the
whole displacement of the pending move of a robot (`disp = 0` if it does not move).

* **Free interval** (`exists_free`). The pending moves of all `n` robots, also of those that later stop
  without a draw, have at most `n` slopes `dx/dy`. So one of the intervals `(κ, κ+1)`, `κ ≤ n`, holds
  none of them. `Cone κ` is the cone of upward vectors with a slope in it; `Band n κ i` is the `i`-th of
  its `n` parts. A draw of robot `i` is *good* if its global direction lies in `Band n κ i`.
* **Keys** (`Inv`). `F` holds the robots that made a good active draw. A good active draw of `i` on the
  point of `j` books the key `(i, j, j ∈ F)`. A linear functional (`Cert`) shows that `i` is not on the
  point of `j` again after its next stop: for `j ∉ F` it is constant along the whole pending line of
  `j`, not only at its stops, so a robot that passes is covered; for `j ∈ F` it separates the two bands.
  So every booked key is new (`Inv.good`), and there are at most `2 n²` keys.
* **Other events** (`go_step`, `Inv.go`). A robot that looks while it is alone makes a null move and does
  not enter `F`. Stops need only: a move does not end at its origin. `δ` is used for nothing else.
* **Probability** (`exists_goodWithin`). The circle is compact, so some `M`, which depends on `n` only,
  has a good index `m ≤ M` for every frame (rotation, reflection, unit), every `κ ≤ n` and every robot.
  Given the past, the draw is good with probability at least `2^-(M+1)` (`fresh_draw` of #7065); the
  scheduler does not see the tape before the draw. So the active draws made plus `ψ (2n²) - ψ (level)`
  do not grow in expectation (`pot_step`), where `level` is the largest number of booked keys.
* **End** (`apart_of_bounded`). After the last active draw every robot stops once and then makes null
  moves only. Two robots on one point would give one more active draw.
-/

namespace MobilityMatters.Survey.Scattering.AsyncWeakDense

open MeasureTheory Filter
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open AsyncRigidBlindCoinModel (BlindAlgo BlindWorld Dests algorithm1 crowded hideTape hidePhase
  SeesConfigurations FairAt FullCycle ApartFrom twinWorld)
open AsyncRigidBlindCoins
open AsyncWeakCoinModel (VisionAlgo InstantCompute Flexible Allowed model_async_weak_coins
  model_async_weak_coins_assumptions)

open Classical

noncomputable section

/-! ## Cones of directions and linear functionals -/

/-- The linear functional `a x + b y`. -/
def lin (a b : ℝ) : P →ₗ[ℝ] ℝ where
  toFun v := a * v 0 + b * v 1
  map_add' u v := by simp only [PiLp.add_apply]; ring
  map_smul' r v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem lin_apply (a b : ℝ) (v : P) : lin a b v = a * v 0 + b * v 1 := rfl

/-- Upward vectors whose slope `x / y` is strictly between `a` and `b`. -/
def Between (a b : ℝ) (v : P) : Prop := 0 < v 1 ∧ a * v 1 < v 0 ∧ v 0 < b * v 1

/-- The cone of the slopes in `(κ, κ+1)`. -/
def Cone (κ : ℕ) (v : P) : Prop := Between κ (κ + 1) v

/-- The border slopes of the bands. -/
def edge (n κ i : ℕ) : ℝ := κ + (i : ℝ) / n

/-- The band of robot `i`: the `i`-th of `n` equal parts of the slopes in `(κ, κ+1)`. -/
def Band (n κ i : ℕ) (v : P) : Prop := Between (edge n κ i) (edge n κ (i + 1)) v

theorem edge_mono (n κ : ℕ) {i j : ℕ} (h : i ≤ j) : edge n κ i ≤ edge n κ j := by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold edge
  gcongr

theorem Band.cone {n κ i : ℕ} (hi : i < n) {v : P} (h : Band n κ i v) : Cone κ v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have a1 : (κ : ℝ) ≤ edge n κ i := by unfold edge; have := div_nonneg (Nat.cast_nonneg (α := ℝ) i) hn.le; linarith
  have a2 : edge n κ (i + 1) ≤ κ + 1 := by
    have : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hi)
    unfold edge; linarith
  have b1 := mul_le_mul_of_nonneg_right a1 h1.le
  have b2 := mul_le_mul_of_nonneg_right a2 h1.le
  exact ⟨h1, by linarith, by linarith⟩

/-- **A pending line whose slope is not in `(κ, κ+1)`** is a level line of a functional that is positive
on the cone. -/
theorem exists_level_line {κ : ℕ} {d : P} (h : ⌊d 0 / d 1⌋₊ ≠ κ) :
    ∃ L : P →ₗ[ℝ] ℝ, L d = 0 ∧ ∀ v, Cone κ v → 0 < L v := by
  rcases eq_or_ne (d 1) 0 with h0 | h0
  · exact ⟨lin 0 1, by simp [lin_apply, h0], fun v hv => by simpa [lin_apply] using hv.1⟩
  · have hs : d 0 / d 1 ≤ κ ∨ (κ : ℝ) + 1 ≤ d 0 / d 1 := by
      by_contra hc
      push Not at hc
      exact h ((Nat.floor_eq_iff ((Nat.cast_nonneg κ).trans hc.1.le)).2 ⟨hc.1.le, hc.2⟩)
    have hd : d 0 / d 1 * d 1 = d 0 := div_mul_cancel₀ _ h0
    rcases hs with hs | hs
    · refine ⟨lin 1 (-(d 0 / d 1)), by rw [lin_apply]; linarith, fun v ⟨h1, h2, _⟩ => ?_⟩
      have := mul_le_mul_of_nonneg_right hs h1.le
      rw [lin_apply]; linarith
    · refine ⟨lin (-1) (d 0 / d 1), by rw [lin_apply]; linarith, fun v ⟨h1, _, h3⟩ => ?_⟩
      have := mul_le_mul_of_nonneg_right hs h1.le
      rw [lin_apply]; linarith

/-- **Two bands are separated** by a functional. -/
theorem exists_separator (n κ : ℕ) {i j : ℕ} (hij : i ≠ j) :
    ∃ L : P →ₗ[ℝ] ℝ, (∀ v, Band n κ i v → 0 < L v) ∧ ∀ v, Band n κ j v → L v ≤ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨lin (-1) (edge n κ (i + 1)), fun v ⟨_, _, h3⟩ => by rw [lin_apply]; linarith,
      fun v ⟨h1, h2, _⟩ => ?_⟩
    have := mul_le_mul_of_nonneg_right (edge_mono n κ (Nat.succ_le_of_lt h)) h1.le
    rw [lin_apply]; linarith
  · refine ⟨lin 1 (-edge n κ i), fun v ⟨_, h2, _⟩ => by rw [lin_apply]; linarith,
      fun v ⟨h1, _, h3⟩ => ?_⟩
    have := mul_le_mul_of_nonneg_right (edge_mono n κ (Nat.succ_le_of_lt h)) h1.le
    rw [lin_apply]; linarith

/-! ## Pending moves, and the events that are not active draws -/

section steps

variable {k : ℕ}

/-- The origin of the pending move in a phase; the position `p` if the robot does not move. -/
def baseOf : CPhase k → P → P
  | .moving _ fr _ _ _, _ => fr.origin
  | _, p => p

/-- The whole displacement of the pending move in a phase; 0 if the robot does not move. -/
def dispOf : CPhase k → P
  | .moving _ fr γ _ _ => fr.toGlobal (γ.1 1) - fr.origin
  | _ => 0

/-- The origin of the pending move of robot `i`. -/
def base (S : CState k) (i : Fin k) : P := baseOf (S.phase i) (S.pos i)

/-- The displacement of the pending move of robot `i`. -/
def disp (S : CState k) (i : Fin k) : P := dispOf (S.phase i)

/-- Every pending *Look* saw the present positions (from `InstantCompute`). -/
def Fresh (S : CState k) : Prop := ∀ i fr seen, S.phase i = .looked fr seen → seen = S.pos

/-- The event stops no move at its origin (from `Flexible`). -/
def Stops (S : CState k) (e : CEv k) : Prop :=
  ∀ i, e = .arrive i → ∀ st fr γ s τ, S.phase i = .moving st fr γ s τ → 0 < s

/-- What an event that is not active does to a robot: it goes on along its pending move, or it stops
after a positive part of it. -/
def Go (S S' : CState k) : Prop := ∀ i,
  (base S' i = base S i ∧ disp S' i = disp S i ∧ ∃ u : ℝ, 0 ≤ u ∧ S'.pos i = S.pos i + u • disp S i) ∨
  (base S' i = S.pos i ∧ disp S' i = 0 ∧ S'.pos i = S.pos i ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ S.pos i = base S i + s • disp S i)

theorem go_same {S S' : CState k} {i : Fin k} (h1 : S'.phase i = S.phase i) (h2 : S'.pos i = S.pos i) :
    base S' i = base S i ∧ disp S' i = disp S i ∧
      ∃ u : ℝ, 0 ≤ u ∧ S'.pos i = S.pos i + u • disp S i :=
  ⟨by simp only [base, h1, h2], by simp only [disp, h1], 0, le_rfl, by rw [h2]; simp⟩

theorem Go.refl (S : CState k) : Go S S := fun _ => .inl (go_same rfl rfl)

variable {A : BlindAlgo} (ω : CoinOutcome k) {S : CState k}

/-- **Every event that is not an active draw** lets the robots go on or stop. A robot that looked while
it was alone makes a null move. -/
theorem go_step (hA : Rests A) (hS : WF S) {e : CEv k} (hr : Stops S e) (ha : ¬ Active S e) :
    Go S (cstep A.program ω S e) := by
  cases e with
  | idle => exact .refl S
  | look i fr =>
    cases h : S.phase i with
    | idle =>
      rw [cstep_look_idle _ ω S fr h]
      intro l
      by_cases hli : l = i
      · subst hli
        exact .inl ⟨by simp [base, baseOf, h], by simp [disp, dispOf, h], 0, le_rfl, by simp⟩
      · exact .inl (go_same (by simp [Function.update_of_ne hli]) rfl)
    | looked fr' seen => simp only [cstep, h]; exact .refl S
    | moving st fr' γ s τ => simp only [cstep, h]; exact .refl S
  | compute i =>
    cases h : S.phase i with
    | looked fr seen =>
      have hn : ¬ ∃ j, j ≠ i ∧ seen j = seen i := fun hc => ha ⟨i, fr, seen, rfl, h, hc⟩
      have hb : crowded (cview .weak fr seen i) = false :=
        Bool.eq_false_iff.2 fun hc => hn ((crowded_iff fr seen i).1 hc)
      rw [cstep_compute_looked _ ω S h]
      intro l
      by_cases hli : l = i
      · subst hli
        have ho := hS l
        rw [h] at ho
        have ho : fr.origin = S.pos l := ho
        have h0 : A false (fun b => ω (S.cnt l, l, b)) = 0 := hA _
        refine .inl ⟨by simp [base, baseOf, h, ho], ?_, 0, le_rfl, by simp⟩
        simp only [disp, dispOf, Function.update_self, h, BlindAlgo.program, hb, segCurve, segFun]
        rw [h0, smul_zero, Frame.toGlobal_zero, sub_self]
      · exact .inl (go_same (by simp [Function.update_of_ne hli]) rfl)
    | idle => simp only [cstep, h]; exact .refl S
    | moving st fr' γ s τ => simp only [cstep, h]; exact .refl S
  | progress i s' =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ ω S s' h hc.1 hc.2]
        intro l
        by_cases hli : l = i
        · subst hli
          have hp := hS l
          rw [h] at hp
          obtain ⟨b, rfl, -, hp⟩ := hp
          refine .inl ⟨by simp [base, baseOf, h], by simp [disp, dispOf, h], s' - s, by linarith, ?_⟩
          simp only [Function.update_self, disp, dispOf, h, segCurve, segFun, one_smul]
          rw [hp, Frame.toGlobal_smul fr s', Frame.toGlobal_smul fr s]
          module
        · exact .inl (go_same (by simp [Function.update_of_ne hli]) (by simp [Function.update_of_ne hli]))
      · simp only [cstep, h, hc, ite_false]; exact .refl S
    | idle => simp only [cstep, h]; exact .refl S
    | looked fr seen => simp only [cstep, h]; exact .refl S
  | arrive i =>
    cases h : S.phase i with
    | moving st fr γ s τ =>
      have hs := hr i rfl _ _ _ _ _ h
      rw [cstep_arrive_moving _ ω S h]
      intro l
      by_cases hli : l = i
      · subst hli
        have hp := hS l
        rw [h] at hp
        obtain ⟨b, rfl, hs1, hp⟩ := hp
        refine .inr ⟨by simp [base, baseOf], by simp [disp, dispOf], rfl, s, hs, hs1, ?_⟩
        simp only [base, baseOf, disp, dispOf, h, segCurve, segFun, one_smul]
        rw [hp, Frame.toGlobal_smul fr s]
      · exact .inl (go_same (by simp [Function.update_of_ne hli]) rfl)
    | idle => simp only [cstep, h]; exact .refl S
    | looked fr seen => simp only [cstep, h]; exact .refl S

/-- A robot without a pending displacement stays where it is. -/
theorem Go.still {S S' : CState k} (h : Go S S') {i : Fin k} (hi : disp S i = 0) :
    disp S' i = 0 ∧ S'.pos i = S.pos i := by
  rcases h i with ⟨-, h2, u, -, h3⟩ | ⟨-, h2, h3, -⟩
  · exact ⟨h2.trans hi, by rw [h3, hi, smul_zero, add_zero]⟩
  · exact ⟨h2, h3⟩

/-- An active draw changes only the pending move of its robot. -/
theorem active_step {i : Fin k} {fr : Frame} {seen : Config k} (hS : WF S)
    (h : S.phase i = .looked fr seen) (hc : ∃ j, j ≠ i ∧ seen j = seen i) :
    (cstep A.program ω S (.compute i)).pos = S.pos ∧
      base (cstep A.program ω S (.compute i)) i = S.pos i ∧
      disp (cstep A.program ω S (.compute i)) i =
        fr.toGlobal (A true fun b => ω (S.cnt i, i, b)) - fr.origin ∧
      ∀ l, l ≠ i → base (cstep A.program ω S (.compute i)) l = base S l ∧
        disp (cstep A.program ω S (.compute i)) l = disp S l := by
  have hb := (crowded_iff fr seen i).2 hc
  have ho := hS i
  rw [h] at ho
  have ho : fr.origin = S.pos i := ho
  rw [cstep_compute_looked _ ω S h]
  refine ⟨rfl, by simp [base, baseOf, ho], ?_, fun l hl => ?_⟩
  · simp only [disp, dispOf, Function.update_self, BlindAlgo.program, hb, segCurve, segFun, one_smul]
  · simp [base, disp, Function.update_of_ne hl]

/-! ## The keys booked by a run of good active draws -/

/-- **The functional of a key** `(i, j)`: robot `i` is beyond robot `j` from its next stop on. The
position of `j` counts at every instant, also while `j` passes. -/
structure Cert (S : CState k) (κ : ℕ) (i j : Fin k) (L : P →ₗ[ℝ] ℝ) : Prop where
  own : ∀ v, Band k κ i v → 0 < L v
  other : L (disp S j) ≤ 0
  base_le : L (S.pos j) ≤ L (base S i)
  end_lt : L (S.pos j) < L (base S i) + L (disp S i)

/-- **The streak invariant**: `κ` is the free interval, `F` the robots that made a good active draw, `U`
the booked keys. -/
structure Inv (S : CState k) (κ : ℕ) (F : Finset (Fin k)) (U : Finset (Fin k × Fin k × Bool)) :
    Prop where
  old : ∀ j, j ∉ F → ∃ L : P →ₗ[ℝ] ℝ, L (disp S j) = 0 ∧ ∀ v, Cone κ v → 0 < L v
  new : ∀ j ∈ F, disp S j = 0 ∨ Band k κ j (disp S j)
  key_old : ∀ i j, (i, j, false) ∈ U → j ∉ F → ∃ L, Cert S κ i j L
  key_new : ∀ i j, (i, j, true) ∈ U → ∃ L, (∀ v, Band k κ j v → L v ≤ 0) ∧ Cert S κ i j L

theorem Cert.go {S S' : CState k} (h : Go S S') {κ : ℕ} {i j : Fin k} {L : P →ₗ[ℝ] ℝ}
    (hL : Cert S κ i j L) : Cert S' κ i j L := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have hj : L (disp S' j) ≤ 0 ∧ L (S'.pos j) ≤ L (S.pos j) := by
    rcases h j with ⟨-, e2, u, hu, e3⟩ | ⟨-, e2, e3, -⟩
    · rw [e2, e3, map_add, map_smul, smul_eq_mul]
      exact ⟨h2, by nlinarith⟩
    · rw [e2, e3, map_zero]; exact ⟨le_rfl, le_rfl⟩
  refine ⟨h1, hj.1, ?_, ?_⟩ <;> rcases h i with ⟨e1, e2, -⟩ | ⟨e1, e2, -, s, hs, hs1, e4⟩
  · rw [e1]; exact hj.2.trans h3
  · rw [e1, e4, map_add, map_smul, smul_eq_mul]
    nlinarith [hj.2]
  · rw [e1, e2]; exact hj.2.trans_lt h4
  · rw [e1, e2, e4, map_add, map_smul, smul_eq_mul, map_zero, add_zero]
    have := mul_pos hs (sub_pos.2 h4)
    nlinarith [hj.2]

/-- **The invariant holds through every event that is not an active draw.** -/
theorem Inv.go {S S' : CState k} (h : Go S S') {κ : ℕ} {F : Finset (Fin k)}
    {U : Finset (Fin k × Fin k × Bool)} (hI : Inv S κ F U) : Inv S' κ F U := by
  have hd : ∀ j, disp S' j = disp S j ∨ disp S' j = 0 := fun j => by
    rcases h j with ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact .inl e
    · exact .inr e
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i j hij hj => ?_, fun i j hij => ?_⟩
  · obtain ⟨L, h1, h2⟩ := hI.old j hj
    refine ⟨L, ?_, h2⟩
    rcases hd j with e | e <;> rw [e]
    · exact h1
    · exact map_zero L
  · rcases hd j with e | e
    · rw [e]; exact hI.new j hj
    · exact .inl e
  · obtain ⟨L, hL⟩ := hI.key_old i j hij hj
    exact ⟨L, hL.go h⟩
  · obtain ⟨L, h1, hL⟩ := hI.key_new i j hij
    exact ⟨L, h1, hL.go h⟩

/-- **A good active draw books a new key**: robot `i` rests on the point of robot `j ≠ i`, and its new
move lies in its band. -/
theorem Inv.good {S S' : CState k} {κ : ℕ} {F : Finset (Fin k)} {U : Finset (Fin k × Fin k × Bool)}
    (hI : Inv S κ F U) {i j : Fin k} (hji : j ≠ i) (hp : S.pos j = S.pos i)
    (hb : base S i = S.pos i) (hd : disp S i = 0) (e1 : S'.pos = S.pos) (e2 : base S' i = S.pos i)
    (e3 : Band k κ i (disp S' i)) (e4 : ∀ l, l ≠ i → base S' l = base S l ∧ disp S' l = disp S l) :
    (i, j, decide (j ∈ F)) ∉ U ∧ Inv S' κ (insert i F) (insert (i, j, decide (j ∈ F)) U) := by
  have keep : ∀ {a b : Fin k} {L : P →ₗ[ℝ] ℝ}, Cert S κ a b L → L (disp S' b) ≤ 0 →
      Cert S' κ a b L := by
    intro a b L hL ho
    refine ⟨hL.own, ho, ?_, ?_⟩ <;> rw [e1] <;> by_cases ha : a = i
    · subst ha; have := hL.base_le; rw [hb] at this; rw [e2]; exact this
    · rw [(e4 a ha).1]; exact hL.base_le
    · subst ha
      have h1 := hL.base_le
      have h2 := hL.own _ e3
      rw [hb] at h1
      rw [e2]; linarith
    · rw [(e4 a ha).1, (e4 a ha).2]; exact hL.end_lt
  have meet : ∀ L, ¬ Cert S κ i j L := fun L hL => by
    have := hL.end_lt
    rw [hb, hd, hp, map_zero, add_zero] at this
    exact lt_irrefl _ this
  have fresh : ∀ {L : P →ₗ[ℝ] ℝ}, (∀ v, Band k κ i v → 0 < L v) → L (disp S j) ≤ 0 →
      Cert S' κ i j L := fun {L} h1 h2 =>
    ⟨h1, by rw [(e4 j hji).2]; exact h2, by rw [e1, e2, hp], by
      rw [e1, e2, hp]; have := h1 _ e3; linarith⟩
  constructor
  · intro hU
    by_cases hj : j ∈ F
    · rw [decide_eq_true hj] at hU
      obtain ⟨L, -, hL⟩ := hI.key_new i j hU
      exact meet L hL
    · rw [decide_eq_false hj] at hU
      obtain ⟨L, hL⟩ := hI.key_old i j hU hj
      exact meet L hL
  · refine ⟨fun l hl => ?_, fun l hl => ?_, fun a b hab hbF => ?_, fun a b hab => ?_⟩
    · rw [Finset.mem_insert, not_or] at hl
      rw [(e4 l hl.1).2]; exact hI.old l hl.2
    · by_cases hli : l = i
      · subst hli; exact .inr e3
      · rw [(e4 l hli).2]; exact hI.new l ((Finset.mem_insert.1 hl).resolve_left hli)
    · rw [Finset.mem_insert, not_or] at hbF
      rcases Finset.mem_insert.1 hab with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        obtain ⟨L, h1, h2⟩ := hI.old b hbF.2
        exact ⟨L, fresh (fun v hv => h2 v (hv.cone a.isLt)) h1.le⟩
      · obtain ⟨L, hL⟩ := hI.key_old a b h hbF.2
        exact ⟨L, keep hL (by rw [(e4 b hbF.1).2]; exact hL.other)⟩
    · rcases Finset.mem_insert.1 hab with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, h⟩ := h
        have hbF : b ∈ F := of_decide_eq_true h.symm
        obtain ⟨L, h1, h2⟩ := exists_separator k κ (i := a) (j := b) fun h => hji (Fin.ext h.symm)
        refine ⟨L, h2, fresh h1 ?_⟩
        rcases hI.new b hbF with h0 | h0
        · rw [h0, map_zero]
        · exact h2 _ h0
      · obtain ⟨L, h1, hL⟩ := hI.key_new a b h
        refine ⟨L, h1, keep hL ?_⟩
        by_cases hbi : b = i
        · subst hbi; exact h1 _ e3
        · rw [(e4 b hbi).2]; exact hL.other

/-- **A free interval exists**: the pending moves of all `k` robots leave one of the `k + 1` intervals
free of slopes. So the invariant can start in every state, with no robot in `F` and no key. -/
theorem exists_free (S : CState k) : ∃ κ ≤ k, Inv S κ ∅ ∅ := by
  obtain ⟨κ, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image fun j => ⌊disp S j 0 / disp S j 1⌋₊) (t := Finset.range (k + 1))
    (lt_of_le_of_lt Finset.card_image_le (by simp))
  refine ⟨κ, Nat.lt_succ_iff.1 (Finset.mem_range.1 h1), fun j _ => exists_level_line fun h => h2 ?_,
    fun j hj => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩
  · simp at hj
  · simp at h
  · simp at h

/-- The number of possible keys, `2 k²`. -/
def keys (k : ℕ) : ℕ := k * (k * 2)

theorem card_le_keys (U : Finset (Fin k × Fin k × Bool)) : U.card ≤ keys k :=
  (Finset.card_le_univ U).trans (by simp [keys])

/-- **The level of a state**: the largest number of keys that the invariant allows. -/
def level (S : CState k) : ℕ :=
  Nat.findGreatest (fun u => ∃ κ ≤ k, ∃ F U, Inv S κ F U ∧ U.card = u) (keys k)

theorem le_level {κ : ℕ} (hκ : κ ≤ k) {F : Finset (Fin k)} {U : Finset (Fin k × Fin k × Bool)}
    (h : Inv S κ F U) : U.card ≤ level S :=
  Nat.le_findGreatest (card_le_keys U) ⟨κ, hκ, F, U, h, rfl⟩

theorem level_spec (S : CState k) : ∃ κ ≤ k, ∃ F U, Inv S κ F U ∧ U.card = level S := by
  obtain ⟨κ, hκ, h⟩ := exists_free S
  exact Nat.findGreatest_spec (P := fun u => ∃ κ ≤ k, ∃ F U, Inv S κ F U ∧ U.card = u)
    (Nat.zero_le (keys k)) ⟨κ, hκ, ∅, ∅, h, rfl⟩

theorem Go.level_le {S S' : CState k} (h : Go S S') : level S ≤ level S' := by
  obtain ⟨κ, hκ, F, U, hI, hU⟩ := level_spec S
  rw [← hU]
  exact le_level hκ (hI.go h)

/-! ### The state without the tapes -/

theorem base_hide (S : CState k) (i : Fin k) : base (hideTape S) i = base S i := by
  simp only [base, hideTape]
  cases S.phase i <;> rfl

theorem disp_hide (S : CState k) (i : Fin k) : disp (hideTape S) i = disp S i := by
  simp only [disp, hideTape]
  cases S.phase i <;> rfl

theorem go_hide (S : CState k) : Go S (hideTape S) := fun i =>
  .inl ⟨base_hide S i, disp_hide S i, 0, le_rfl, by simp [hideTape]⟩

theorem fresh_hide (h : Fresh S) : Fresh (hideTape S) := fun i fr seen hp =>
  h i fr seen (hide_phase_looked.1 hp)

theorem stops_hide {e : CEv k} (h : Stops S e) : Stops (hideTape S) e := by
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

end steps

/-! ## Along one run: finitely many active draws scatter the robots -/

section path

variable {k : ℕ} {A : BlindAlgo} {adv : CAdv k} {s₀ : Config k} {ω : CoinOutcome k}

/-- A pending *Look* after an event is an old one, or the event was that *Look*. -/
theorem looked_step {S : CState k} {B : CurveProgram .weak} {i : Fin k} {e : CEv k} {fr : Frame}
    {seen : Config k} (h : (cstep B ω S e).phase i = .looked fr seen) :
    (S.phase i = .looked fr seen ∧ e ≠ .compute i) ∨
      (S.phase i = .idle ∧ seen = S.pos ∧ (cstep B ω S e).pos = S.pos ∧ ∃ fr', e = .look i fr') := by
  cases e with
  | idle => exact .inl ⟨h, by simp⟩
  | look j fr' =>
    cases hj : S.phase j with
    | idle =>
      rw [cstep_look_idle _ _ _ _ hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, CPhase.looked.injEq] at h
        exact .inr ⟨hj, h.2.symm, rfl, fr', rfl⟩
      · simp only [Function.update_of_ne hij] at h; exact .inl ⟨h, by simp⟩
    | looked _ _ => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩
    | moving _ _ _ _ _ => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩
  | compute j =>
    cases hj : S.phase j with
    | looked _ _ =>
      rw [cstep_compute_looked _ _ _ hj] at h
      by_cases hij : i = j
      · subst hij; simp at h
      · simp only [Function.update_of_ne hij] at h
        exact .inl ⟨h, by simpa using fun h => hij h.symm⟩
    | idle =>
      simp only [cstep, hj] at h
      exact .inl ⟨h, by rintro ⟨⟩; rw [hj] at h; cases h⟩
    | moving _ _ _ _ _ =>
      simp only [cstep, hj] at h
      exact .inl ⟨h, by rintro ⟨⟩; rw [hj] at h; cases h⟩
  | progress j s' =>
    cases hj : S.phase j with
    | moving st fr γ s τ =>
      by_cases hc : s ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ _ _ _ hj hc.1 hc.2] at h
        by_cases hij : i = j
        · subst hij; simp at h
        · simp only [Function.update_of_ne hij] at h; exact .inl ⟨h, by simp⟩
      · simp only [cstep, hj, hc, ite_false] at h; exact .inl ⟨h, by simp⟩
    | idle => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩
    | looked _ _ => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩
  | arrive j =>
    cases hj : S.phase j with
    | moving st fr γ s τ =>
      rw [cstep_arrive_moving _ _ _ hj] at h
      by_cases hij : i = j
      · subst hij; simp at h
      · simp only [Function.update_of_ne hij] at h; exact .inl ⟨h, by simp⟩
    | idle => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩
    | looked _ _ => simp only [cstep, hj] at h; exact .inl ⟨h, by simp⟩

/-- **`InstantCompute`**: a pending *Look* saw the present positions, and its *Compute* is next. -/
theorem looked_run (hi : InstantCompute A.program s₀ adv) (t : ℕ) : ∀ i fr seen,
    (crun A.program adv s₀ ω t).phase i = .looked fr seen →
      seen = (crun A.program adv s₀ ω t).pos ∧ evAt A.program adv s₀ ω t = .compute i := by
  induction t with
  | zero => intro i fr seen h; simp [cstart] at h
  | succ t ih =>
    intro i fr seen h
    rw [crun_succ] at h
    rcases looked_step h with ⟨h1, h2⟩ | ⟨h1, h2, h3, fr', h4⟩
    · exact absurd (ih i fr seen h1).2 h2
    · exact ⟨by rw [crun_succ, h3]; exact h2, hi ω t i fr' h4 h1⟩

theorem fresh_run (hi : InstantCompute A.program s₀ adv) (t : ℕ) :
    Fresh (crun A.program adv s₀ ω t) := fun i fr seen h => (looked_run hi t i fr seen h).1

/-- **`Flexible`**: no move is stopped at its origin. -/
theorem stops_run (hf : Flexible A.program s₀ adv) (t : ℕ) :
    Stops (crun A.program adv s₀ ω t) (evAt A.program adv s₀ ω t) := by
  obtain ⟨δ, hδ, hf⟩ := hf
  intro i he st fr γ s τ hp
  rcases hf ω t i he st fr γ s τ hp with h | h
  · rw [h]; exact one_pos
  · by_contra hs
    rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge (not_lt.1 hs)), nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h
    exact absurd hδ (not_lt.2 h)

theorem go_run (hA : Rests A) (hf : Flexible A.program s₀ adv) {t : ℕ}
    (h : ¬ ActiveAt A adv s₀ ω t) :
    Go (crun A.program adv s₀ ω t) (crun A.program adv s₀ ω (t + 1)) := by
  rw [crun_succ]; exact go_step ω hA (wf_run t) (stops_run hf t) h

/-- **Finitely many active draws under a fair flexible scheduler scatter the robots.** -/
theorem apart_of_bounded (hA : Rests A) (hi : InstantCompute A.program s₀ adv)
    (hf : Flexible A.program s₀ adv) (hfair : FairAt A.program s₀ adv ω) {M : ℕ}
    (hM : ∀ t, draws A adv s₀ ω t ≤ M) : ∃ T, ApartFrom (posRun A.program adv s₀ ω) T := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ t, draws A adv s₀ ω t ≤ draws A adv s₀ ω a := by
    have hb : BddAbove (Set.range (draws A adv s₀ ω)) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
    obtain ⟨a, ha⟩ := Nat.sSup_mem (Set.range_nonempty (draws A adv s₀ ω)) hb
    exact ⟨a, fun t => ha ▸ le_csSup hb ⟨t, rfl⟩⟩
  have hq : ∀ t, a ≤ t → ¬ ActiveAt A adv s₀ ω t := fun t h hact =>
    absurd (draws_lt h (Nat.lt_succ_self t) hact) (not_lt.2 (ha _))
  obtain ⟨v, hav, h1⟩ := fullCycles_of_fair hfair a
  obtain ⟨u, hvu, h2⟩ := fullCycles_of_fair hfair v
  set R := crun A.program adv s₀ ω with hR
  have hstill : ∀ i, disp (R v) i = 0 := by
    intro i
    obtain ⟨t₁, t₂, fr, hs, h12, h2v, -, -, he, hm⟩ := h1 i
    refine run_keep (Q := fun t => disp (R t) i = 0) h2v ?_ fun r hr1 hr2 h =>
      ((go_run hA hf (hq r (by omega))).still h).1
    show dispOf ((R (t₂ + 1)).phase i) = 0
    rw [hR, idle_after_arrive he hm]; rfl
  have hconst : ∀ t, v ≤ t → ∀ i, disp (R t) i = 0 ∧ (R t).pos i = (R v).pos i := fun t hvt i =>
    run_keep (Q := fun t => disp (R t) i = 0 ∧ (R t).pos i = (R v).pos i) hvt ⟨hstill i, rfl⟩
      fun r hr1 hr2 h => by
        have := (go_run hA hf (hq r (by omega))).still h.1
        exact ⟨this.1, this.2.trans h.2⟩
  refine ⟨v, fun i j hij => ?_, fun t ht => funext fun i => (hconst t ht i).2⟩
  by_contra hne
  obtain ⟨t₁, t₂, fr, hs, h12, h2v, hl, hid, he, hm⟩ := h2 i
  refine hq (t₁ + 1) (by omega) ⟨i, { fr with origin := (R t₁).pos i }, (R t₁).pos,
    hi ω t₁ i fr hl hid, ?_, j, fun h => hne h.symm, ?_⟩
  · rw [crun_succ, hl, cstep_look_idle _ _ _ _ hid]; simp [hR]
  · rw [(hconst t₁ hs j).2, (hconst t₁ hs i).2]; exact hij.symm

end path

/-! ## A dense sequence of directions, and good indices for every frame -/

/-- The point of the unit circle with parameter `t`. -/
def ratPt (t : ℝ) : P := !₂[(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]

theorem ratPt_injective : Function.Injective ratPt := fun a b h => by
  have h0 : (1 - a ^ 2) / (1 + a ^ 2) = (1 - b ^ 2) / (1 + b ^ 2) := by
    simpa [ratPt] using congrArg (fun p : P => p 0) h
  have h1 : 2 * a / (1 + a ^ 2) = 2 * b / (1 + b ^ 2) := by
    simpa [ratPt] using congrArg (fun p : P => p 1) h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h0
  have h2 : a ^ 2 = b ^ 2 := by linarith
  rw [h2, div_left_inj' (by positivity)] at h1
  linarith

/-- The rational points of the unit circle about the robot, except `(-1, 0)`, in some order. -/
def denseDests : Dests where
  u m := ratPt (((Denumerable.eqv ℚ).symm m : ℚ) : ℝ)
  inj := ratPt_injective.comp (Rat.cast_injective.comp (Denumerable.eqv ℚ).symm.injective)
  c := 0
  r := 1
  on_circle := fun m => by
    generalize (((Denumerable.eqv ℚ).symm m : ℚ) : ℝ) = t
    rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [ratPt, Real.norm_eq_abs, sq_abs]
    have : (1 + t ^ 2) ≠ 0 := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- The destinations come close to every point of the unit circle. -/
def DenseOnCircle (D : Dests) : Prop := ∀ c : P, dist c 0 = 1 → ∀ ε > 0, ∃ m, dist (D.u m) c < ε

theorem continuous_ratPt : Continuous ratPt := by
  unfold ratPt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  fin_cases a
  · exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
  · exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity

/-- **The sequence is dense on the circle.** -/
theorem denseDests_dense : DenseOnCircle denseDests := by
  intro c hc ε hε
  have hsq : c 0 ^ 2 + c 1 ^ 2 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hc
    simpa only [Real.norm_eq_abs, sq_abs] using hc
  obtain ⟨t, ht⟩ : ∃ t : ℝ, dist (ratPt t) c < ε := by
    by_cases hx : 1 + c 0 = 0
    · have h0 : c 0 = -1 := by linarith
      have h1 : c 1 = 0 := by rw [h0] at hsq; nlinarith [sq_nonneg (c 1)]
      refine ⟨2 / ε, ?_⟩
      set t := 2 / ε with htd
      have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
      simp only [Real.dist_eq, sq_abs, h0, h1]
      have e : (ratPt t 0 - -1) ^ 2 + (ratPt t 1 - 0) ^ 2 = 4 / (1 + t ^ 2) := by
        simp only [ratPt, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      rw [e, div_lt_iff₀ hp]
      have : t * ε = 2 := div_mul_cancel₀ _ hε.ne'
      have h4 : ε ^ 2 * t ^ 2 = 4 := by rw [← mul_pow, mul_comm, this]; norm_num
      nlinarith [sq_pos_of_pos hε]
    · refine ⟨c 1 / (1 + c 0), ?_⟩
      have e : ratPt (c 1 / (1 + c 0)) = c := by
        have hy : c 1 ^ 2 = (1 - c 0) * (1 + c 0) := by linarith
        have hp : 1 + (c 1 / (1 + c 0)) ^ 2 = 2 / (1 + c 0) := by
          rw [div_pow, hy]; field_simp; ring
        have hm : 1 - (c 1 / (1 + c 0)) ^ 2 = 2 * c 0 / (1 + c 0) := by
          rw [div_pow, hy]; field_simp; ring
        ext a
        fin_cases a
        · simp only [ratPt, hp, hm]; simp; field_simp
        · simp only [ratPt, hp]; simp; field_simp
      rw [e, dist_self]; exact hε
  obtain ⟨q, hq⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.exists_mem_open
    (Metric.isOpen_ball.preimage continuous_ratPt) ⟨t, (show ratPt t ∈ Metric.ball c ε from ht)⟩
  refine ⟨Denumerable.eqv ℚ q, ?_⟩
  simpa [denseDests] using hq

theorem DenseOnCircle.cover {D : Dests} (hD : DenseOnCircle D) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ c : P, dist c 0 = 1 → ∃ m ≤ M, dist (D.u m) c < ε := by
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : P) 1).elim_finite_subcover
    (fun m => Metric.ball (D.u m) ε) (fun _ => Metric.isOpen_ball) fun c hc => by
      obtain ⟨m, hm⟩ := hD c hc ε hε
      exact Set.mem_iUnion.2 ⟨m, by rwa [Metric.mem_ball, dist_comm]⟩
  refine ⟨t.sup id, fun c hc => ?_⟩
  have h := ht (show c ∈ Metric.sphere (0 : P) 1 from hc)
  simp only [Set.mem_iUnion] at h
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, Finset.le_sup (f := id) hm, by rwa [Metric.mem_ball, dist_comm] at h⟩

theorem between_smul {a b r : ℝ} (hr : 0 < r) {v : P} (h : Between a b v) : Between a b (r • v) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Between, PiLp.smul_apply, smul_eq_mul]
  refine ⟨mul_pos hr h1, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left h2 hr; linarith
  · have := mul_lt_mul_of_pos_left h3 hr; linarith

theorem isOpen_between (a b : ℝ) : IsOpen {v : P | Between a b v} := by
  have h0 : Continuous fun v : P => v 0 := by fun_prop
  have h1 : Continuous fun v : P => v 1 := by fun_prop
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt (continuous_const.mul h1) h0).inter (isOpen_lt h0 (continuous_const.mul h1)))

/-- **For one cone the good index is bounded over all frames** (rotation, reflection and unit). -/
theorem DenseOnCircle.good {D : Dests} (hD : DenseOnCircle D) {a b : ℝ} (hab : a < b) :
    ∃ M, ∀ fr : Frame, ∃ m ≤ M, Between a b (fr.toGlobal (D.u m) - fr.origin) := by
  set w' : P := !₂[(a + b) / 2, 1] with hw'
  have hb : Between a b w' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hw'] <;> linarith
  have hne : w' ≠ 0 := fun h => by
    have := hb.1; rw [h] at this; simp at this
  have hn : 0 < ‖w'‖ := norm_pos_iff.2 hne
  set w : P := ‖w'‖⁻¹ • w' with hw
  have hwb : Between a b w := between_smul (inv_pos.2 hn) hb
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_between a b) w hwb
  obtain ⟨M, hM⟩ := hD.cover hε
  refine ⟨M, fun fr => ?_⟩
  have hs := fr.scale_pos
  set g : P := fr.origin + fr.scale⁻¹ • w with hg
  have hgl : fr.toGlobal (fr.toLocal g) = g := Frame.toGlobal_toLocal fr g
  have hc : dist (fr.toLocal g) 0 = 1 := by
    have h := dist_toGlobal fr (fr.toLocal g) 0
    rw [hgl, Frame.toGlobal_zero, hg, dist_eq_norm, add_sub_cancel_left, norm_smul, hw1, mul_one,
      norm_inv, Real.norm_of_nonneg hs.le] at h
    exact (mul_right_injective₀ (inv_ne_zero hs.ne') (by simpa using h)).symm
  obtain ⟨m, hm, hd⟩ := hM _ hc
  refine ⟨m, hm, ?_⟩
  have h2 : Between a b (fr.scale • (fr.toGlobal (D.u m) - fr.origin)) := by
    apply hball
    have h := dist_toGlobal fr (D.u m) (fr.toLocal g)
    rw [hgl, dist_eq_norm] at h
    have e : fr.scale • (fr.toGlobal (D.u m) - fr.origin) - w =
        fr.scale • (fr.toGlobal (D.u m) - g) := by
      rw [hg, ← sub_sub, smul_sub fr.scale (_ - _), smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [Metric.mem_ball, dist_eq_norm, e, norm_smul, h, Real.norm_of_nonneg hs.le, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
    exact hd
  have h3 := between_smul (inv_pos.2 hs) h2
  rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h3

/-- For every frame, every interval `κ ≤ n` and every robot some index `m ≤ M` is good. -/
def GoodWithin (D : Dests) (n M : ℕ) : Prop := ∀ κ ≤ n, ∀ (i : Fin n) (fr : Frame),
  ∃ m ≤ M, Band n κ i (fr.toGlobal (D.u m) - fr.origin)

/-- **The good index is bounded by a number that depends on `n` only.** -/
theorem exists_goodWithin {D : Dests} (hD : DenseOnCircle D) (n : ℕ) : ∃ M, GoodWithin D n M := by
  have h : ∀ (κ : ℕ) (i : Fin n), ∃ M, ∀ fr : Frame, ∃ m ≤ M,
      Band n κ i (fr.toGlobal (D.u m) - fr.origin) := fun κ i => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
    refine hD.good ?_
    unfold edge
    have : ((i : ℕ) : ℝ) / n < ((i + 1 : ℕ) : ℝ) / n := by
      gcongr; exact Nat.lt_succ_self _
    linarith
  choose M hM using h
  refine ⟨(Finset.range (n + 1)).sup fun κ => Finset.univ.sup fun i => M κ i, fun κ hκ i fr => ?_⟩
  obtain ⟨m, hm, h⟩ := hM κ i fr
  refine ⟨m, hm.trans ?_, h⟩
  exact (Finset.le_sup (f := fun i => M κ i) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun κ => Finset.univ.sup fun i => M κ i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hκ)))

/-! ## The expected number of active draws -/

section expect

variable {D : Dests} {M k : ℕ} {adv : CAdv k} {s₀ : Config k}

/-- The potential: the active draws so far, and the expected number still to come. -/
def pot (D : Dests) (adv : CAdv k) (s₀ : Config k) (R : ℕ) (l : List (Option ℕ)) : ℕ :=
  simDraws D adv s₀ l + (psi R (keys k) - psi R (level (simState D adv s₀ l)))

/-- **At an active draw some index `m ≤ M` raises the level.** -/
theorem exists_raise (hM : GoodWithin D k M) {S : CState k} (hS : WF S) (hF : Fresh S) {i : Fin k}
    {fr : Frame} {seen : Config k} (h : S.phase i = .looked fr seen)
    (hc : ∃ j, j ≠ i ∧ seen j = seen i) :
    ∃ m ≤ M, level S + 1 ≤ keys k ∧ level S + 1 ≤ level (hstep D (some m) S (.compute i)) := by
  obtain ⟨κ, hκ, F, U, hI, hU⟩ := level_spec S
  obtain ⟨m, hm, hg⟩ := hM κ hκ i fr
  refine ⟨m, hm, ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := active_step (A := algorithm1 D)
    (fun q : ℕ × Fin k × ℕ => tapeOf (some m) q.2.2) hS h hc
  have ht : algorithm1 D true (fun b => tapeOf (some m) b) = D.u m := by
    rw [algorithm1_eq, show (fun b => tapeOf (some m) b) = tapeOf (some m) from rfl, idx_tapeOf]; rfl
  rw [ht] at e3
  obtain ⟨j, hji, hp⟩ := hc
  rw [hF i fr seen h] at hp
  obtain ⟨g1, g2⟩ := hI.good hji hp (by simp [base, baseOf, h]) (by simp [disp, dispOf, h]) e1 e2
    (e3 ▸ hg) e4
  have hcard : (insert (i, j, decide (j ∈ F)) U).card = level S + 1 := by
    rw [Finset.card_insert_of_notMem g1, hU]
  refine ⟨hcard ▸ card_le_keys _, ?_⟩
  rw [← hcard]
  exact (le_level hκ g2).trans (go_hide _).level_le

/-- **The potential does not grow in expectation.** -/
theorem pot_step (hM : GoodWithin D k M) (hs : SeesConfigurations adv)
    (hi : InstantCompute (algorithm1 D).program s₀ adv)
    (hf : Flexible (algorithm1 D).program s₀ adv) (t : ℕ) :
    ∫⁻ ω, (pot D adv s₀ (2 ^ (M + 1)) (drawn D adv s₀ (t + 1) ω) : ℝ≥0∞) ∂(coinLaw k) ≤
      ∫⁻ ω, (pot D adv s₀ (2 ^ (M + 1)) (drawn D adv s₀ t ω) : ℝ≥0∞) ∂(coinLaw k) := by
  set R := 2 ^ (M + 1) with hRdef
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
  have hfr : Fresh (simState D adv s₀ l) := by rw [← h2]; exact fresh_hide (fresh_run hi t)
  have hst : Stops (simState D adv s₀ l) (simEv D adv s₀ l) := by
    rw [← h2, ← h3]; exact stops_hide (stops_run hf t)
  have hnext : ∀ ω ∈ B, drawn D adv s₀ (t + 1) ω =
      drawAt (simState D adv s₀ l) (simEv D adv s₀ l) ω :: l := by
    intro ω hω
    have : drawn D adv s₀ t ω = l := hω
    simp only [drawn, this]
  by_cases hact : Active (simState D adv s₀ l) (simEv D adv s₀ l)
  · obtain ⟨i, fr, seen, he, hph, hc⟩ := id hact
    obtain ⟨m, hm, hk, hup⟩ := exists_raise hM hwf hfr hph hc
    have hdraw : ∀ ω, drawAt (simState D adv s₀ l) (simEv D adv s₀ l) ω =
        idx fun b => ω ((simState D adv s₀ l).cnt i, i, b) := fun ω => by
      rw [he]; simp only [drawAt, hph]
    refine average (p := psi R (level (simState D adv s₀ l))) (q := psi R (keys k))
      (m := m) (R := R) hBm (measurableSet_idx ((simState D adv s₀ l).cnt i) i (some m))
      (psi_mono hR1 hk) (Nat.pow_le_pow_right (by norm_num) (by omega))
      (fresh_draw hBm (simState D adv s₀ l).cnt
        (fun ω ω' h hω => drawn_past D s₀ t l ω ω' h hω) i m) ?_ ?_
    · rintro ω ⟨hω, hE⟩
      have hE : idx (fun b => ω ((simState D adv s₀ l).cnt i, i, b)) = some m := hE
      rw [hnext ω hω, hdraw, hE]
      simp only [pot, simDraws, hact, ite_true]
      refine Nat.add_le_add_left (Nat.sub_le_sub_left ?_ _) _
      refine psi_mono hR1 (a := level (simState D adv s₀ l) + 1) ?_
      rw [simState_cons, he]
      exact hup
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
          exact (go_step _ (algorithm1_rests D) hwf hst hact).level_le.trans (go_hide _).level_le
      _ = _ := setLIntegral_const _ _

/-- **The expected number of active draws is at most `ψ (2 n²)`**, `R = 2^(M+1)`. -/
theorem lintegral_draws_le (hM : GoodWithin D k M) (hs : SeesConfigurations adv)
    (hi : InstantCompute (algorithm1 D).program s₀ adv)
    (hf : Flexible (algorithm1 D).program s₀ adv) :
    ∫⁻ ω, ⨆ t, (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) ∂(coinLaw k) ≤
      (psi (2 ^ (M + 1)) (keys k) : ℝ≥0∞) := by
  have hmeas : ∀ t, Measurable fun ω => (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) := fun t => by
    simp only [draws_eq hs]
    exact measurable_of_drawn D s₀ t fun l => (simDraws D adv s₀ l : ℝ≥0∞)
  rw [lintegral_iSup hmeas fun a b h ω => Nat.cast_le.2 (draws_mono h)]
  refine iSup_le fun t => ?_
  have h1 : ∀ t, ∫⁻ ω, (pot D adv s₀ (2 ^ (M + 1)) (drawn D adv s₀ t ω) : ℝ≥0∞)
      ∂(coinLaw k) ≤ (psi (2 ^ (M + 1)) (keys k) : ℝ≥0∞) := by
    intro t
    induction t with
    | zero =>
      simp only [drawn, lintegral_const, measure_univ, mul_one]
      norm_cast
      simp only [pot, simDraws]
      omega
    | succ t ih => exact (pot_step hM hs hi hf t).trans ih
  refine (lintegral_mono fun ω => ?_).trans (h1 t)
  have h2 : draws (algorithm1 D) adv s₀ ω t ≤
      pot D adv s₀ (2 ^ (M + 1)) (drawn D adv s₀ t ω) := by
    rw [draws_eq hs]; exact Nat.le_add_right _ _
  exact Nat.cast_le.2 h2

/-- Almost surely the active draws are bounded. -/
theorem ae_draws_bounded (hM : GoodWithin D k M) (hs : SeesConfigurations adv)
    (hi : InstantCompute (algorithm1 D).program s₀ adv)
    (hf : Flexible (algorithm1 D).program s₀ adv) :
    ∀ᵐ ω ∂(coinLaw k), ∃ C, ∀ t, draws (algorithm1 D) adv s₀ ω t ≤ C := by
  have hmeas : Measurable fun ω => ⨆ t, (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞) :=
    Measurable.iSup fun t => by
      simp only [draws_eq hs]
      exact measurable_of_drawn D s₀ t fun l => (simDraws D adv s₀ l : ℝ≥0∞)
  have h := ae_lt_top hmeas (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (lintegral_draws_le hM hs hi hf))
  filter_upwards [h] with ω hω
  obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hω.ne
  refine ⟨C, fun t => ?_⟩
  exact_mod_cast (le_iSup (fun t => (draws (algorithm1 D) adv s₀ ω t : ℝ≥0∞)) t).trans hC.le

end expect

/-! ## The result and the two rows -/

/-- A blind algorithm as an algorithm of the model of `async-weak`: it ignores the points seen. -/
def ofBlind (A : BlindAlgo) : VisionAlgo := fun _ b τ => A b τ

theorem ofBlind_program (A : BlindAlgo) : (ofBlind A).program = A.program := rfl

/-- **Our algorithm**: alone, stay; otherwise one local unit in the drawn direction of `denseDests`. -/
def denseAlgo : VisionAlgo := ofBlind (algorithm1 denseDests)

/-- **The algorithm scatters** every team from every start with probability 1, against every allowed
scheduler. -/
theorem dense_scatters (w : BlindWorld) : model_async_weak_coins.Solves denseAlgo w := by
  rintro adv ⟨hs, hi, hf, hfair⟩
  obtain ⟨M, hM⟩ := exists_goodWithin denseDests_dense w.n
  refine MobilityMatters.Assemble.Plane.CoinRuns.ProbOne.of_ae ?_
  filter_upwards [ae_draws_bounded hM hs hi hf, ae_of_probOne hfair] with ω ⟨C, hC⟩ hω
  exact apart_of_bounded (algorithm1_rests denseDests) hi hf hω hC

/-- **The expected number of active draws is bounded by a number that depends on `n` only**: not on the
start, on `δ`, on the scheduler or on its frames. -/
theorem expected_draws_bounded : ∃ f : ℕ → ℕ, ∀ (w : BlindWorld) (adv : CAdv w.n),
    Allowed denseAlgo w adv →
      ∫⁻ ω, ⨆ t, (draws (algorithm1 denseDests) adv w.start ω t : ℝ≥0∞) ∂(coinLaw w.n) ≤ f w.n := by
  choose M hM using exists_goodWithin denseDests_dense
  exact ⟨fun n => psi (2 ^ (M n + 1)) (keys n), fun w adv ⟨hs, hi, hf, _⟩ =>
    lintegral_draws_le (hM w.n) hs hi hf⟩

/-- **The survey's row of [Lechine2019Asynchronous] at the coin model**, by our algorithm `denseAlgo`
and not by Algorithm 3 of the source. -/
theorem obligation_Lechine2019Asynchronous_async_weak_0_at_model :
    Claims.scattering.obligation_Lechine2019Asynchronous_async_weak_0
      model_async_weak_coins model_async_weak_coins_assumptions :=
  ⟨denseAlgo, 0, ⟨twinWorld, trivial, trivial⟩, fun _ _ => le_rfl, trivial, trivial,
    fun w _ => dense_scatters w⟩

/-- **The optimality row `colours` at the coin model**: no colours; the lower half is empty at 0. -/
theorem obligation_optimal_colours_async_weak_at_model :
    Claims.scattering.obligation_optimal_colours_async_weak
      model_async_weak_coins model_async_weak_coins_assumptions :=
  ⟨obligation_Lechine2019Asynchronous_async_weak_0_at_model,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Scattering.AsyncWeakDense
