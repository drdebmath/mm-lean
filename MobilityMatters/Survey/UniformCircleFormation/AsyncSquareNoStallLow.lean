module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass2
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass4
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MemRest
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Square formation in ASYNC: no fair run stays in Thin Hexagon, Non-Convex or Pinwheel

This is about OUR OWN repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves `NoStallAt k` for `k = 2, 3, 4`, for the
intended vocabulary `squareVocab` only. It books no survey row.

## Sources

[Mamino2016Square] §4 p. 4 (the classes Thin Hexagon, Non-Convex and Pinwheel and their moves), §5
pp. 5-6 (that every class is left is part of the proof there).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| `NoStallAt squareVocab 2` (Thin Hexagon), own rule and invariant | `squareVocab_noStall_two` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |
| `NoStallAt squareVocab 3` (Non-Convex), own rule and invariant | `squareVocab_noStall_three` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |
| `NoStallAt squareVocab 4` (Pinwheel), own rule and invariant | `squareVocab_noStall_four` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |

`GoodRun` says that the program computes waypoints of the rule at distinct positions, that the
positions stay distinct, and that every reservation is `Held`. No `StepAt`, `KeepAt` or `WayAt`
statement is assumed. The classes 5, 6 and 7 are not treated here.

## Route

1. Runs. Every late reservation belongs to a cycle whose Look was late (`booked_since`), and
   every cycle ends (`cycle_ends`). A stop before the waypoint uses up a distance of at least
   `1`. So if the waypoints of a robot lie towards a fixed point, its late cycles end exactly at
   their waypoints (`exact_to`).
2. Class 3. Only the inner robot moves, towards the nearest altitude foot. The distance to the
   set of feet drops by the length of the way. An exact cycle ends where the class changes.
3. Class 2, in coordinates along the main diagonal (`TwRun`). A robot on the diagonal leaves it.
   On opposite sides the robots move towards their havens. If their feet straddle the middle, one
   of them reaches its haven, then the other one does, and the class is `1`. If not, the first
   one ends above or below its partner, and the class is `1`. On the same side the strict order
   of the gaps is kept, so the robots reach the two beacons, which is not class `2`. Equal gaps
   do not last.
4. Class 4, in the normal form `pinNf` (`PinRun`). While `0` and `2` are on their way, `1` and
   `3` rest. A blocked or hindered robot reaches its obstacle, and the class changes. If none is,
   `0` and `2` arrive or are both in the hexagon, which is class `2`. When `0` and `2` have
   arrived, each exact move of `3` or `1` ends at the target or at the half-way stop. The
   distances converge, so from some time on both wait, and then the class is `2`.
-/

@[expose] public section

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion

/-! ## Runs: bookings, cycles and exact arrivals -/

private theorem seg_rest {a p q w : P} (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) :
    p ∈ segment ℝ q w :=
  ucf_segment_rest hp hq

private theorem seg_in {a b p q : P} (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) {z : P}
    (hz : z ∈ segment ℝ p q) : z ∈ segment ℝ a b :=
  (convex_segment a b).segment_subset hp hq hz

section Run

variable {act : Finset P → P} (r : MotionRun act)

/-- The part of one step that concerns robot `i`: its cycle ends, or its reservation stays, or it
books. -/
private theorem robot_step (i : Fin 4) (t : ℕ) :
    ((r.state (t + 1)).pending i = none ∧ r.completed t = some i ∧
      ∃ p, (r.state t).pending i = some p ∧ r.pos (t + 1) i = p) ∨
    ((r.state (t + 1)).pending i = (r.state t).pending i ∧ r.completed t ≠ some i ∧
      (r.pos (t + 1) i = r.pos t i ∨
        ∃ p, (r.state t).pending i = some p ∧ r.pos (t + 1) i ∈ segment ℝ (r.pos t i) p)) ∨
    (r.completed t ≠ some i ∧ r.pos (t + 1) i = r.pos t i ∧ (r.state t).pending i = none ∧
      ∃ (F : Frame) (τ : ℝ),
      (r.state (t + 1)).pending i =
        some (stopPoint (r.pos t i) (worldTarget act F (r.pos t) i) τ 1)) := by
  have hs := r.step t
  unfold MotionRun.pos
  generalize r.state t = s at hs ⊢
  generalize r.state (t + 1) = s' at hs ⊢
  generalize r.completed t = c at hs ⊢
  cases hs with
  | idle => exact Or.inr (Or.inl ⟨rfl, by simp, Or.inl rfl⟩)
  | book j F τ h =>
    by_cases hj : i = j
    · subst hj
      exact Or.inr (Or.inr ⟨by simp, rfl, h, F, τ, by simp⟩)
    · exact Or.inr (Or.inl ⟨by simp [hj], by simp, Or.inl rfl⟩)
  | progress j p q h hq =>
    by_cases hj : i = j
    · subst hj
      exact Or.inr (Or.inl ⟨rfl, by simp, Or.inr ⟨p, h, by simpa using hq⟩⟩)
    · exact Or.inr (Or.inl ⟨rfl, by simp, Or.inl (by simp [hj])⟩)
  | arrive j p h =>
    by_cases hj : i = j
    · subst hj
      exact Or.inl ⟨by simp, rfl, p, h, by simp⟩
    · exact Or.inr (Or.inl ⟨by simp [hj], by simpa using fun h => hj h.symm, Or.inl (by simp [hj])⟩)

/-- At time `t` robot `i` is in the cycle whose Look was at time `σ`, with waypoint `w` and
booked endpoint `p`. -/
structure InCycle (i : Fin 4) (σ t : ℕ) (w p : P) : Prop where
  lt : σ < t
  way : Way squareVocab (r.pos σ) i w
  mem : p ∈ segment ℝ (r.pos σ i) w
  far : p = w ∨ 1 ≤ dist (r.pos σ i) p
  stay : ∀ n, σ < n → n ≤ t → (r.state n).pending i = some p ∧
    r.pos n i ∈ segment ℝ (r.pos σ i) p

variable {r}
variable (hg : ∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
  Way squareVocab x i (worldTarget act F x i)) (hinj : ∀ t, Function.Injective (r.pos t))
  (hf : r.Fair)
include hg hinj hf

/-- From some time on every reservation of robot `i` was booked after `T`. -/
private theorem booked_since (i : Fin 4) (T : ℕ) : ∃ U ≥ T, ∀ t ≥ U, ∀ p,
    (r.state t).pending i = some p → ∃ σ w, T ≤ σ ∧ InCycle r i σ t w p := by
  obtain ⟨u, hu, hc⟩ := hf i T
  refine ⟨u + 1, by omega, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    intro p hp
    rcases robot_step r i u with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [h] at hp; cases hp
    · exact absurd hc h
    · exact absurd hc h
  | succ t ht ih =>
    intro p hp
    rcases robot_step r i t with ⟨h, -⟩ | ⟨h, -, hm⟩ | ⟨-, hm, -, F, τ, h⟩
    · rw [h] at hp; cases hp
    · rw [h] at hp
      obtain ⟨σ, w, h1, h2⟩ := ih p hp
      refine ⟨σ, w, h1, by have := h2.lt; omega, h2.way, h2.mem, h2.far, fun n n1 n2 => ?_⟩
      rcases Nat.lt_or_ge t n with n3 | n3
      · obtain rfl : n = t + 1 := by omega
        refine ⟨h.trans hp, ?_⟩
        have h3 := (h2.stay t h2.lt le_rfl).2
        rcases hm with hm | ⟨p', hp', hm⟩
        · rw [hm]; exact h3
        · rw [hp, Option.some.injEq] at hp'
          subst hp'
          exact seg_in h3 (right_mem_segment ℝ _ _) hm
      · exact h2.stay n n1 n3
    · rw [h, Option.some.injEq] at hp
      subst hp
      refine ⟨t, _, by omega, by omega, hg _ F i (hinj t), stopPoint_mem_segment _ _ _ _,
        stopPoint_reaches_or_far _ _ _ _, fun n n1 n2 => ?_⟩
      obtain rfl : n = t + 1 := by omega
      exact ⟨h, by rw [hm]; exact left_mem_segment ℝ _ _⟩

/-- After any time robot `i` does a whole cycle. -/
private theorem whole_cycle (i : Fin 4) (T : ℕ) : ∃ σ ≥ T, ∃ u w p, InCycle r i σ u w p ∧
    r.pos (u + 1) i = p := by
  obtain ⟨U, hU, h⟩ := booked_since hg hinj hf i T
  obtain ⟨u, hu, hc⟩ := hf i U
  rcases robot_step r i u with ⟨-, -, p, h1, h2⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨σ, w, h3, h4⟩ := h u hu p h1
    exact ⟨σ, h3, u, w, p, h4, h2⟩
  · exact absurd hc h1
  · exact absurd hc h1

omit hg hinj hf in
/-- A nonincreasing nonnegative sequence drops by less than `1` from some time on. -/
private theorem small_drop {f : ℕ → ℝ} {T : ℕ} (h0 : ∀ t, 0 ≤ f t)
    (h : ∀ t ≥ T, f (t + 1) ≤ f t) :
    ∃ N ≥ T, ∀ a ≥ N, ∀ b ≥ a, f b ≤ f a ∧ f a - f b < 1 := by
  have anti : ∀ a ≥ T, ∀ b ≥ a, f b ≤ f a := by
    intro a ha b hb
    induction b, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (h n (le_trans ha hn)).trans ih
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ t ≥ T, f t ≤ f T - k := by
    intro k
    induction k with
    | zero => exact ⟨T, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht, h1⟩ := ih
      obtain ⟨a, ha, b, hb, h2⟩ := hcon t ht
      have h3 := h2 (anti a (le_trans ht ha) b hb)
      have h4 := anti t ht a ha
      refine ⟨b, le_trans ht (le_trans ha hb), ?_⟩
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (f T)
  obtain ⟨t, -, ht⟩ := key k
  linarith [h0 t]

/-- If the waypoints of robot `i` bring it down a potential by the length of the way, then from
some time on its cycles end at their waypoints. -/
private theorem exact_cycles {i : Fin 4} {T : ℕ} (Φ : P → ℝ) (h0 : ∀ p, 0 ≤ Φ p)
    (h : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) i w → ∀ q ∈ segment ℝ (r.pos σ i) w,
      ∀ q' ∈ segment ℝ q w, Φ q' + dist q q' ≤ Φ q) :
    ∃ U ≥ T, ∀ σ ≥ U, ∀ u w p, InCycle r i σ u w p → r.pos (u + 1) i = p → p = w := by
  obtain ⟨U, hU, hbk⟩ := booked_since hg hinj hf i T
  have down : ∀ t ≥ U, Φ (r.pos (t + 1) i) ≤ Φ (r.pos t i) := by
    intro t ht
    have key : ∀ p, (r.state t).pending i = some p →
        r.pos (t + 1) i ∈ segment ℝ (r.pos t i) p → Φ (r.pos (t + 1) i) ≤ Φ (r.pos t i) := by
      intro p hp hm
      obtain ⟨σ, w, h1, h2⟩ := hbk t ht p hp
      have h3 := (h2.stay t h2.lt le_rfl).2
      have h4 := seg_rest h2.mem h3
      have := h σ h1 w h2.way _ (seg_in (left_mem_segment ℝ _ _) h2.mem h3) _
        (seg_in (left_mem_segment ℝ _ _) h4 hm)
      linarith [dist_nonneg (x := r.pos t i) (y := r.pos (t + 1) i)]
    rcases robot_step r i t with ⟨-, -, p, hp, hm⟩ | ⟨-, -, hm | ⟨p, hp, hm⟩⟩ | ⟨-, hm, -⟩
    · exact key p hp (hm ▸ right_mem_segment ℝ _ _)
    · rw [hm]
    · exact key p hp hm
    · rw [hm]
  obtain ⟨N, hN, hd⟩ := small_drop (f := fun t => Φ (r.pos t i)) (fun t => h0 _) down
  refine ⟨N, le_trans hU hN, fun σ hσ u w p h1 h2 => ?_⟩
  rcases h1.far with h3 | h3
  · exact h3
  · exfalso
    have h4 := (hd σ hσ (u + 1) (by have := h1.lt; omega)).2
    have h5 := h σ (by omega) w h1.way _ (left_mem_segment ℝ _ _) p h1.mem
    simp only [h2] at h4
    linarith

/-- The case of a fixed point `A` towards which all waypoints of robot `i` lie. -/
private theorem exact_to {i : Fin 4} {T : ℕ} (A : P)
    (h : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) i w → w ∈ segment ℝ (r.pos σ i) A) :
    ∃ U ≥ T, ∀ σ ≥ U, ∀ u w p, InCycle r i σ u w p → r.pos (u + 1) i = p → p = w := by
  refine exact_cycles hg hinj hf (fun p => dist p A) (fun _ => dist_nonneg) ?_
  intro σ hσ w hw q hq q' hq'
  have h1 := seg_rest (h σ hσ w hw) hq
  have h2 := seg_in (left_mem_segment ℝ _ _) h1 hq'
  have := dist_add_dist_of_mem_segment h2
  linarith

/-- If all waypoints of robot `i` lie towards `A`, then from some time on it only moves
towards `A`. -/
private theorem moves_to {i : Fin 4} {T : ℕ} (A : P)
    (h : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) i w → w ∈ segment ℝ (r.pos σ i) A) :
    ∃ U ≥ T, ∀ t ≥ U, r.pos (t + 1) i ∈ segment ℝ (r.pos t i) A := by
  obtain ⟨U, hU, hbk⟩ := booked_since hg hinj hf i T
  refine ⟨U, hU, fun t ht => ?_⟩
  have key : ∀ p, (r.state t).pending i = some p →
      r.pos (t + 1) i ∈ segment ℝ (r.pos t i) p →
      r.pos (t + 1) i ∈ segment ℝ (r.pos t i) A := by
    intro p hp hm
    obtain ⟨σ, w, h1, h2⟩ := hbk t ht p hp
    have h3 := seg_in (left_mem_segment ℝ _ _) (h σ h1 w h2.way) h2.mem
    exact seg_in (left_mem_segment ℝ _ _) (seg_rest h3 (h2.stay t h2.lt le_rfl).2) hm
  rcases robot_step r i t with ⟨-, -, p, hp, hm⟩ | ⟨-, -, hm | ⟨p, hp, hm⟩⟩ | ⟨-, hm, -⟩
  · exact key p hp (hm ▸ right_mem_segment ℝ _ _)
  · rw [hm]; exact left_mem_segment ℝ _ _
  · exact key p hp hm
  · rw [hm]; exact left_mem_segment ℝ _ _

omit hg hinj hf in
private theorem stays_put {i : Fin 4} {A : P} {U : ℕ}
    (h : ∀ t ≥ U, r.pos (t + 1) i ∈ segment ℝ (r.pos t i) A) {n : ℕ} (hn : U ≤ n)
    (hA : r.pos n i = A) : ∀ t ≥ n, r.pos t i = A := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hA
  | succ t ht ih =>
    have := h t (le_trans hn ht)
    rwa [ih, segment_same] at this

/-- If all waypoints of robot `i` are `A`, then it arrives at `A` and stays there. -/
private theorem reach_fixed {i : Fin 4} {T : ℕ} (A : P)
    (h : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) i w → w = A) :
    ∃ U ≥ T, ∀ t ≥ U, r.pos t i = A := by
  have h' : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) i w → w ∈ segment ℝ (r.pos σ i) A :=
    fun σ hσ w hw => h σ hσ w hw ▸ right_mem_segment ℝ _ _
  obtain ⟨U, hU, h1⟩ := exact_to hg hinj hf A h'
  obtain ⟨U', -, h2⟩ := moves_to hg hinj hf A h'
  obtain ⟨σ, hσ, u, w, p, h3, h4⟩ := whole_cycle hg hinj hf i (max U U')
  have hs := h3.lt
  refine ⟨u + 1, by omega, stays_put h2 (by omega) ?_⟩
  rw [h4, h1 σ (by omega) u w p h3 h4]
  exact h σ (by omega) w h3.way

omit hg hinj in
/-- A cycle in progress is completed. -/
private theorem cycle_ends {i : Fin 4} {σ t : ℕ} {w p : P} (h : InCycle r i σ t w p) :
    ∃ u ≥ t, InCycle r i σ u w p ∧ r.pos (u + 1) i = p := by
  classical
  have hex : ∃ u, t ≤ u ∧ r.completed u = some i := hf i t
  have hmin := fun m => Nat.find_min hex (m := m)
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  generalize Nat.find hex = u at hmin h1 h2
  have key : ∀ n ≥ t, n ≤ u → InCycle r i σ n w p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => h
    | succ n hn ih =>
      intro hu
      have c := ih (by omega)
      have hp := c.stay n c.lt le_rfl
      refine ⟨by have := c.lt; omega, c.way, c.mem, c.far, fun m m1 m2 => ?_⟩
      rcases Nat.lt_or_ge n m with m3 | m3
      swap
      · exact c.stay m m1 m3
      obtain rfl : m = n + 1 := by omega
      have hne : r.completed n ≠ some i := fun hc => hmin n (by omega) ⟨hn, hc⟩
      rcases robot_step r i n with ⟨-, h3, -⟩ | ⟨h3, -, h4⟩ | ⟨-, -, h3, -⟩
      · exact absurd h3 hne
      · refine ⟨h3.trans hp.1, ?_⟩
        rcases h4 with h4 | ⟨p', h5, h4⟩
        · rw [h4]; exact hp.2
        · rw [hp.1, Option.some.injEq] at h5
          subst h5
          exact seg_in hp.2 (right_mem_segment ℝ _ _) h4
      · rw [hp.1] at h3; cases h3
  have c := key u h1 le_rfl
  refine ⟨u, h1, c, ?_⟩
  rcases robot_step r i u with ⟨-, -, p', h3, h4⟩ | ⟨-, h3, -⟩ | ⟨h3, -⟩
  · rw [(c.stay u c.lt le_rfl).1, Option.some.injEq] at h3
    rw [h4, h3]
  · exact absurd h2 h3
  · exact absurd h2 h3

/-- If all cycles of robot `i` end where they began, then the robot rests from some time on. -/
private theorem frozen {i : Fin 4} {T : ℕ}
    (h : ∀ σ ≥ T, ∀ u w p, InCycle r i σ u w p → r.pos (u + 1) i = p → p = r.pos σ i) :
    ∃ U ≥ T, ∀ n ≥ U, r.pos n i = r.pos U i := by
  obtain ⟨U, hU, hbk⟩ := booked_since hg hinj hf i T
  have key : ∀ n ≥ U, ∀ p, (r.state n).pending i = some p → p = r.pos n i := by
    intro n hn p hp
    obtain ⟨σ, w, h1, c⟩ := hbk n hn p hp
    obtain ⟨u, -, c', hu⟩ := cycle_ends hf c
    obtain rfl := h σ h1 u w p c' hu
    have := (c.stay n c.lt le_rfl).2
    rw [segment_same] at this
    exact this.symm
  refine ⟨U, hU, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    rcases robot_step r i n with ⟨-, -, p, hp, hm⟩ | ⟨-, -, hm | ⟨p, hp, hm⟩⟩ | ⟨-, hm, -⟩
    · rw [hm, key n hn p hp]
    · exact hm
    · rw [← key n hn p hp, segment_same] at hm
      rw [hm, key n hn p hp]
    · exact hm

end Run

/-- The reservations of a good run are held, so a step moves at most one robot, and along a held
reservation. -/
private theorem good_step {act : Finset P → P} {r : MotionRun act}
    (hb : ∀ t, BookedTwo squareVocab (r.state t)) (t : ℕ) :
    r.pos (t + 1) = r.pos t ∨ ∃ (j : Fin 4) (p q : P), Held squareVocab (r.pos t) j p ∧
      q ∈ segment ℝ (r.pos t j) p ∧ r.pos (t + 1) = Function.update (r.pos t) j q :=
  step_held (r.step t) (hb t)

private theorem way_down {x : Config 4} (e : Fin 4 ≃ Fin 4) {i : Fin 4} {w : P}
    (h : Way squareVocab x (e i) w) : Way squareVocab (x ∘ e) i w := by
  have h' := way_perm squareVocab_ok (x ∘ e) e.symm (e i) w (by
    have : (x ∘ e) ∘ e.symm = x := by funext k; simp
    rw [this]; exact h)
  simpa using h'

/-! ## Class 3: Non-Convex -/

/-- No fair run stays Non-Convex for ever. -/
theorem squareVocab_noStall_three : NoStallAt squareVocab 3 := by
  rintro act r ⟨hg, hinj, hb⟩ hf T hT
  have hT : ∀ t ≥ T, classOf (r.pos t) = 3 := hT
  obtain ⟨e, he, -⟩ := label_three (hinj T) (hT T le_rfl)
  have hcl : ∀ t ≥ T, classOf (r.pos t ∘ e) = 3 := fun t ht =>
    (squareVocab_ok.cls_perm (r.pos t) e).trans (hT t ht)
  have hyi : ∀ t, Function.Injective (r.pos t ∘ e) := fun t => (hinj t).comp e.injective
  have inv : ∀ t ≥ T, NonConvex (r.pos t ∘ e) ∧
      ∀ m : Fin 4, m ≠ 3 → r.pos t (e m) = r.pos T (e m) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨he, fun _ _ => rfl⟩
    | succ t ht ih =>
      rcases good_step hb t with h | ⟨j, p, q, hp, hq, h⟩
      · rw [h]; exact ih
      obtain ⟨k, rfl⟩ := e.surjective j
      obtain ⟨w, hw, hpw⟩ := (held_three (hT t ht)).1 hp
      have hr := (way_rule (hyi t) ih.1 (hcl t ht)).1 (way_down e hw)
      rcases hr with ⟨-, rfl⟩ | ⟨rfl, f, hf', -, hch⟩
      · rw [Function.comp_apply, segment_same] at hpw
        obtain rfl : p = _ := hpw
        rw [segment_same] at hq
        obtain rfl : q = _ := hq
        rw [Function.update_eq_self] at h
        rw [h]; exact ih
      · have hat := at_of (hyi t) ih.1
        have hq3 : ThreeAt (r.pos t ∘ e) q := ⟨hat.1, in_convex hat.2 (foot_at hat hf').2
          (seg_in (left_mem_segment ℝ _ _) hch.1 (seg_in (left_mem_segment ℝ _ _) hpw hq))⟩
        have hu : r.pos (t + 1) ∘ e = Function.update (r.pos t ∘ e) 3 q := by
          rw [h]; simpa using Function.update_comp_equiv (r.pos t) e (e 3) q
        refine ⟨hu ▸ nonConvex_of (at_up hq3), fun m hm => ?_⟩
        rw [h, Function.update_of_ne (e.injective.ne hm)]
        exact ih.2 m hm
  set S : Set P := {f | AltitudeFoot (r.pos T ∘ e) f} with hS
  have hfoot : ∀ t ≥ T, ∀ f, AltitudeFoot (r.pos t ∘ e) f ↔ f ∈ S := fun t ht f =>
    ⟨foot_congr fun m hm => ((inv t ht).2 m hm).symm, foot_congr fun m hm => (inv t ht).2 m hm⟩
  obtain ⟨U, hU, hc⟩ := exact_cycles hg hinj hf (i := e 3) (T := T)
    (fun p => Metric.infDist p S) (fun _ => Metric.infDist_nonneg) (by
      intro σ hσ w hw q hq q' hq'
      rcases (way_rule (hyi σ) (inv σ hσ).1 (hcl σ hσ)).1 (way_down e hw) with
        ⟨h, -⟩ | ⟨-, f, hf', hmin, hch⟩
      · exact absurd rfl h
      have hfS := (hfoot σ hσ f).1 hf'
      have h1 : dist (r.pos σ (e 3)) f ≤ Metric.infDist (r.pos σ (e 3)) S :=
        (Metric.le_infDist ⟨f, hfS⟩).2 fun f' h' => hmin f' ((hfoot σ hσ f').2 h')
      have h2 := Metric.infDist_le_infDist_add_dist (s := S) (x := r.pos σ (e 3)) (y := q)
      have h3 := Metric.infDist_le_dist_of_mem (x := q') hfS
      have hq1 := seg_in (left_mem_segment ℝ _ _) hch.1 hq
      have h4 := dist_add_dist_of_mem_segment hq1
      have h5 := dist_add_dist_of_mem_segment
        (seg_in (left_mem_segment ℝ _ _) (seg_rest hch.1 hq) hq')
      simp only [Function.comp_apply] at h4
      linarith)
  obtain ⟨σ, hσ, u, w, p, h1, h2⟩ := whole_cycle hg hinj hf (e 3) U
  obtain rfl : w = p := (hc σ hσ u w p h1 h2).symm
  have hσT : T ≤ σ := le_trans hU hσ
  have huT : T ≤ u + 1 := by have := h1.lt; omega
  have hu : r.pos (u + 1) ∘ e = Function.update (r.pos σ ∘ e) 3 w := by
    funext m
    by_cases hm : m = 3
    · subst hm; simpa using h2
    · rw [Function.update_of_ne hm, Function.comp_apply, Function.comp_apply,
        (inv _ huT).2 m hm, (inv σ hσT).2 m hm]
  have h3 := hcl _ huT
  rw [hu] at h3
  rcases (way_rule (hyi σ) (inv σ hσT).1 (hcl σ hσT)).1 (way_down e h1.way) with
    ⟨h, -⟩ | ⟨-, f, hf', -, -, -, rfl | h⟩
  · exact absurd rfl h
  · exact (stop_iff (hyi σ) (foot_at (at_of (hyi σ) (inv σ hσT).1) hf')).1 (stop_foot hf') h3
  · exact h (h3.trans (hcl σ hσT).symm)

/-! ## Class 2: Thin Hexagon -/

/-- The robot at `(s, h)` goes: its partner at `(t, k)` is at its haven, or it is first. -/
def twGo (s h t k : ℝ) : Prop := (t = 1 / 2 ∧ |k| = thinSin) ∨ twFirst s |h| t |k|

/-- What the proof needs of a waypoint `(σ, η)` of the inner robot at `(s, h)`, its partner being
at `(t, k)`. -/
def twWay (s h t k σ η : ℝ) : Prop :=
  (h = 0 → ¬ (σ = s ∧ η = h)) ∧
  (h * k < 0 → (twGo s h t k ∧ ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ σ = s + l * (1 / 2 - s) ∧
      η = h + l * (twTop h - h) ∧ (l = 1 ∨ s + l * (1 / 2 - s) = t)) ∨
    (¬ twGo s h t k ∧ σ = s ∧ η = h)) ∧
  (0 < h * k → (∃ n, twPick n s h t k ∧ σ = twCol n ∧ η = twTop h) ∨
    (twGap s |h| = twGap t |k| ∧ ¬ |h| < |k| ∧ σ = s ∧ η = h))

/-- A part of a held move of the robot at `(s, h)`. -/
def twMove (s h t k S H : ℝ) : Prop :=
  ∃ s' h' m, twHold s h t k s' h' ∧ 0 ≤ m ∧ m ≤ 1 ∧ S = s + m * (s' - s) ∧ H = h + m * (h' - h)

private theorem twPt_inj {a b : P} (hab : a ≠ b) {s h t k : ℝ} :
    twPt a b s h = twPt a b t k ↔ s = t ∧ h = k := by
  constructor
  · intro e
    have e1 := congrArg (foot a b) e
    have e2 := congrArg (orient a b) e
    rw [foot_pt hab, foot_pt hab] at e1
    rw [orient_pt, orient_pt] at e2
    exact ⟨e1, mul_right_cancel₀ (dot_self_pos (sub_ne_zero.2 hab.symm)).ne' e2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem top_iff {k : ℝ} : k = twTop k ↔ |k| = thinSin := by
  constructor
  · intro h
    rw [h, top_abs]
  · intro h
    unfold twTop
    split_ifs with h0
    · rw [← h, abs_of_pos h0]
    · rw [← h, abs_of_nonpos (not_lt.1 h0), neg_neg]

private theorem top_neg {h : ℝ} (h0 : h ≠ 0) : twTop (-h) = -twTop h := by
  unfold twTop
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
  · rw [ite_eq_right (by linarith), ite_eq_left h0]

private theorem top_congr {h h' : ℝ} (H : 0 < h * h') : twTop h = twTop h' := by
  unfold twTop
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos H with ⟨a, b⟩ | ⟨a, b⟩
  · rw [ite_eq_left a, ite_eq_left b]
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem first_total (s y t v : ℝ) : twFirst s y t v ∨ twFirst t v s y := by
  unfold twFirst
  rcases lt_trichotomy (twHav s y) (twHav t v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total |s - 1 / 2| |t - 1 / 2| with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private theorem first_turn {s y t v : ℝ} : twFirst (1 - s) y (1 - t) v ↔ twFirst s y t v := by
  unfold twFirst
  rw [hav_refl, hav_refl, show 1 - s - 1 / 2 = -(s - 1 / 2) by ring,
    show 1 - t - 1 / 2 = -(t - 1 / 2) by ring, abs_neg, abs_neg]

private theorem go_turn {s h t k : ℝ} : twGo (1 - s) (-h) (1 - t) (-k) ↔ twGo s h t k := by
  unfold twGo
  rw [abs_neg, abs_neg, first_turn]
  exact or_congr (and_congr ⟨fun h => by linarith, fun h => by linarith⟩ Iff.rfl) Iff.rfl

private theorem way_turn {s h t k σ η : ℝ} (H : twWay s h t k σ η) :
    twWay (1 - s) (-h) (1 - t) (-k) (1 - σ) (-η) := by
  obtain ⟨H0, H1, H2⟩ := H
  refine ⟨fun h0 hh => H0 (by linarith) ⟨by linarith [hh.1], by linarith [hh.2]⟩, fun hk => ?_,
    fun hk => ?_⟩
  · have hk' : h * k < 0 := by linarith
    rw [go_turn, top_neg (left_ne_zero_of_mul hk'.ne)]
    rcases H1 hk' with ⟨g, l, l0, l1, e1, e2, e3⟩ | ⟨g, e1, e2⟩
    · exact Or.inl ⟨g, l, l0, l1, by rw [e1]; ring, by rw [e2]; ring,
        e3.imp id fun e3 => by linarith⟩
    · exact Or.inr ⟨g, by rw [e1], by rw [e2]⟩
  · have hk' : 0 < h * k := by linarith
    rw [top_neg (left_ne_zero_of_mul hk'.ne')]
    simp only [abs_neg, gap_refl]
    rcases H2 hk' with ⟨n, g, e1, e2⟩ | ⟨g, g', e1, e2⟩
    · refine Or.inl ⟨!n, ?_, ?_, by rw [e2]⟩
      · unfold twPick at g ⊢
        simp only [abs_neg, gap_refl]
        cases n <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          at g ⊢ <;> rcases g with g | g
        · left; linarith
        · right; exact ⟨by linarith, g.2⟩
        · left; linarith
        · right; exact ⟨by linarith, g.2⟩
      · rw [e1]
        cases n <;> simp [twCol]
    · exact Or.inr ⟨by rw [g], g', by rw [e1], by rw [e2]⟩

private theorem inner_way {a b : P} (hab : a ≠ b) {s h t k σ η : ℝ}
    (H : InnerWay squareVocab a b (twPt a b s h) (twPt a b t k) (twPt a b σ η)) :
    twWay s h t k σ η := by
  have hz : ∀ {hk : h = 0 ∨ k = 0}, (h = 0 → ¬ (σ = s ∧ η = h)) → twWay s h t k σ η := by
    intro hk h1
    have : h * k = 0 := mul_eq_zero.2 hk
    exact ⟨h1, fun h2 => absurd this h2.ne, fun h2 => absurd this h2.ne'⟩
  rcases H with ⟨o1, -, o3, -⟩ | ⟨o1, -, o3, -⟩ | ⟨o1, o2, -⟩ | ⟨hk, H⟩ | ⟨hk, H⟩
  · exact hz (hk := Or.inl ((o_zero hab).1 o1)) fun _ hh => o3 ((twPt_inj hab).2 hh)
  · exact hz (hk := Or.inl ((o_zero hab).1 o1)) fun _ hh => o3 ((twPt_inj hab).2 hh)
  · exact hz (hk := Or.inr ((o_zero hab).1 o2)) fun h0 => absurd ((o_zero hab).2 h0) o1
  · rw [o_lt hab] at hk
    have hG : (twPt a b t k = havenOf squareVocab a b (twPt a b t k) ∨
        HavenFirst squareVocab a b (twPt a b s h) (twPt a b t k)) ↔ twGo s h t k := by
      rw [haven_pt hab, twPt_inj hab, first_pt hab, top_iff]; exact Iff.rfl
    rw [hG] at H
    refine ⟨fun h0 => absurd h0 (left_ne_zero_of_mul hk.ne), fun _ => ?_, fun h' =>
      absurd h' hk.asymm⟩
    rcases H with ⟨g, H'⟩ | ⟨g, H⟩
    · rw [haven_pt hab] at H'
      obtain ⟨f1, -, f3⟩ := H'
      obtain ⟨l, l0, l1, f⟩ := seg_pt.1 f1
      obtain ⟨e1, e2⟩ := (twPt_inj hab).1 f
      by_cases hl : l = 1
      · exact Or.inl ⟨g, l, l0, l1, e1, e2, Or.inl hl⟩
      refine Or.inl ⟨g, ?_⟩
      rcases f3 with f3 | f3
      · obtain ⟨e3, e4⟩ := (twPt_inj hab).1 f3
        exact ⟨1, zero_le_one, le_rfl, by rw [e3]; ring, by rw [e4]; ring, Or.inl rfl⟩
      · have f3 : foot a b _ = foot a b _ := f3
        rw [foot_pt hab, foot_pt hab] at f3
        exact ⟨l, l0, l1, e1, e2, Or.inr (e1 ▸ f3)⟩
    · exact Or.inr ⟨g, (twPt_inj hab).1 H⟩
  · rw [o_gt hab] at hk
    refine ⟨fun h0 => absurd h0 (left_ne_zero_of_mul hk.ne'), fun h' => absurd h' hk.asymm,
      fun _ => ?_⟩
    rcases (same_pt hab hk _).1 H with ⟨n, G, f⟩ | ⟨g, g', f⟩
    · exact Or.inl ⟨n, G, (twPt_inj hab).1 f⟩
    · exact Or.inr ⟨g, g', (twPt_inj hab).1 f⟩

/-- Held reservations, in the coordinates of one labelling. -/
private theorem held_fix {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (hx : Function.Injective x) (h2 : squareVocab.cls x = 2) (c : TwCfg x e s h t k)
    {i : Fin 4} {p : P} (H : Held squareVocab x i p) : p = x i ∨
      (i = e 2 ∧ ∃ s' h', p = twPt (x (e 0)) (x (e 1)) s' h' ∧ twHold s h t k s' h') ∨
      (i = e 3 ∧ ∃ s' h', p = twPt (x (e 0)) (x (e 1)) s' h' ∧ twHold t k s h s' h') := by
  rcases held_split hx h2 H with h | ⟨e', s1, h1, t1, k1, s', h', c', rfl, rfl, H'⟩
  · exact Or.inl h
  · by_cases hh : e' 2 = e 2
    · have hn : e' 2 ≠ twSwap e 2 := by
        rw [hh, sw2]; exact e.injective.ne (by decide)
      obtain ⟨-, s'', h'', f, H''⟩ := hold_transfer (cfg_swap c) c' hn H'
      exact Or.inr (Or.inl ⟨hh, s'', h'', f, H''⟩)
    · obtain ⟨f0, s'', h'', f, H''⟩ := hold_transfer c c' hh H'
      exact Or.inr (Or.inr ⟨f0, s'', h'', f, H''⟩)

/-- Waypoints, in the coordinates of one labelling. -/
private theorem way_fix {x : Config 4} {e : Fin 4 ≃ Fin 4} {s h t k : ℝ}
    (hx : Function.Injective x) (h2 : squareVocab.cls x = 2) (c : TwCfg x e s h t k) {w : P}
    (H : Way squareVocab x (e 2) w) :
    ∃ σ η, w = twPt (x (e 0)) (x (e 1)) σ η ∧ twWay s h t k σ η := by
  have key : ∀ e' : Fin 4 ≃ Fin 4, LabelledClass 2 (x ∘ e') → e 2 = e' 2 →
      InnerWay squareVocab (x (e' 0)) (x (e' 1)) (x (e' 2)) (x (e' 3)) w →
      ∃ σ η, w = twPt (x (e 0)) (x (e 1)) σ η ∧ twWay s h t k σ η := by
    intro e' hl hi hw
    obtain ⟨s1, h1, t1, k1, c'⟩ := cfg_of hx hl
    obtain ⟨σ, η, rfl⟩ := pt_ex c'.ab w
    have hE := ends_eq c c'
    have h3 : e' 3 = e 3 := by
      obtain ⟨m, hm⟩ := e.surjective (e' 3)
      have n0 : e' 3 ≠ e' 0 := e'.injective.ne (by decide)
      have n1 : e' 3 ≠ e' 1 := e'.injective.ne (by decide)
      have n2 : e' 3 ≠ e' 2 := e'.injective.ne (by decide)
      rw [← hi] at n2
      rw [← hm] at n0 n1 n2 ⊢
      rcases hE with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at n0 <;> rw [b] at n1 <;> fin_cases m <;>
        first | rfl | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2
    have hz := c'.z
    have hu := c'.u
    have hW := hw
    rw [hz, hu] at hW
    have hW := inner_way c'.ab hW
    rw [← hi, c.z] at hz
    rw [h3, c.u] at hu
    rcases hE with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hz hu ⊢
    · obtain ⟨rfl, rfl⟩ := (twPt_inj c.ab).1 hz
      obtain ⟨rfl, rfl⟩ := (twPt_inj c.ab).1 hu
      exact ⟨σ, η, rfl, hW⟩
    · rw [pt_turn (a := x (e 0)) (b := x (e 1))] at hz hu ⊢
      obtain ⟨rfl, rfl⟩ := (twPt_inj c.ab).1 hz
      obtain ⟨rfl, rfl⟩ := (twPt_inj c.ab).1 hu
      exact ⟨_, _, rfl, way_turn hW⟩
  rcases H with ⟨h1, -⟩ | ⟨-, e', hl, hr⟩
  · exact absurd (h1.symm.trans h2) (by decide)
  rw [h2] at hl hr
  rcases hr with ⟨hi, -⟩ | ⟨hi, hw⟩ | ⟨hi, hw⟩
  · exfalso
    obtain ⟨s1, h1, t1, k1, c'⟩ := cfg_of hx hl
    have n0 : e 2 ≠ e 0 := e.injective.ne (by decide)
    have n1 : e 2 ≠ e 1 := e.injective.ne (by decide)
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq] at hi
    rcases ends_eq c c' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hi <;> rcases hi with hi | hi <;>
      first | exact n0 hi | exact n1 hi
  · rw [Equiv.symm_apply_eq] at hi
    exact key e' hl hi hw
  · rw [Equiv.symm_apply_eq] at hi
    exact key (twSwap e') (lab_swap hl) hi hw

/-- A run that stays in the Thin Hexagon class, in the coordinates of one labelling. -/
structure TwRun {act : Finset P → P} (r : MotionRun act) (T : ℕ) (e : Fin 4 ≃ Fin 4) (a b : P)
    (s h t k : ℕ → ℝ) : Prop where
  cfg : ∀ n ≥ T, TwCfg (r.pos n) e (s n) (h n) (t n) (k n)
  ea : ∀ n ≥ T, r.pos n (e 0) = a
  eb : ∀ n ≥ T, r.pos n (e 1) = b
  cls : ∀ n ≥ T, squareVocab.cls (r.pos n) = 2
  step : ∀ n ≥ T, ((s (n + 1) = s n ∧ h (n + 1) = h n) ∧ t (n + 1) = t n ∧ k (n + 1) = k n) ∨
    (twMove (s n) (h n) (t n) (k n) (s (n + 1)) (h (n + 1)) ∧ t (n + 1) = t n ∧
      k (n + 1) = k n) ∨
    ((s (n + 1) = s n ∧ h (n + 1) = h n) ∧
      twMove (t n) (k n) (s n) (h n) (t (n + 1)) (k (n + 1)))

private theorem twRun_exists {act : Finset P → P} {r : MotionRun act}
    (hinj : ∀ t, Function.Injective (r.pos t)) (hb : ∀ t, BookedTwo squareVocab (r.state t))
    {T : ℕ} (hT : ∀ t ≥ T, squareVocab.cls (r.pos t) = 2) :
    ∃ e a b s h t k, TwRun r T e a b s h t k := by
  obtain ⟨e, s0, h0, t0, k0, -, c0⟩ := cfg_two (hinj T) (hT T le_rfl)
  have inv : ∀ n ≥ T, ∃ s h t k, TwCfg (r.pos n) e s h t k ∧ r.pos n (e 0) = r.pos T (e 0) ∧
      r.pos n (e 1) = r.pos T (e 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨s0, h0, t0, k0, c0, rfl, rfl⟩
    | succ n hn ih =>
      obtain ⟨s, h, t, k, c, ea, eb⟩ := ih
      rcases good_step hb n with f | ⟨j, p, q, hp, hq, f⟩
      · rw [f]; exact ⟨s, h, t, k, c, ea, eb⟩
      have n02 : e 0 ≠ e 2 := e.injective.ne (by decide)
      have n12 : e 1 ≠ e 2 := e.injective.ne (by decide)
      have n03 : e 0 ≠ e 3 := e.injective.ne (by decide)
      have n13 : e 1 ≠ e 3 := e.injective.ne (by decide)
      rcases held_fix (hinj n) (hT n hn) c hp with rfl | ⟨rfl, s', h', rfl, H⟩ |
        ⟨rfl, s', h', rfl, H⟩
      · rw [segment_same] at hq
        obtain rfl : q = _ := hq
        rw [Function.update_eq_self] at f
        rw [f]; exact ⟨s, h, t, k, c, ea, eb⟩
      · rw [c.z] at hq
        obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
        refine ⟨_, _, _, _, f ▸ move_cfg c (not_ortho c (hT n hn)) H m0 m1, ?_, ?_⟩
        · rw [f, Function.update_of_ne n02, ea]
        · rw [f, Function.update_of_ne n12, eb]
      · have c' := cfg_swap c
        rw [c.u] at hq
        obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
        have c2 := cfg_swap (move_cfg c' (not_ortho c' (hT n hn)) H m0 m1)
        have ee : twSwap (twSwap e) = e := by ext i; fin_cases i <;> rfl
        rw [ee] at c2
        refine ⟨_, _, _, _, f ▸ c2, ?_, ?_⟩
        · rw [f, Function.update_of_ne n03, ea]
        · rw [f, Function.update_of_ne n13, eb]
  choose! s h t k hc hea heb using inv
  refine ⟨e, r.pos T (e 0), r.pos T (e 1), s, h, t, k, hc, hea, heb, hT, fun n hn => ?_⟩
  have c := hc n hn
  have c1 := hc (n + 1) (by omega)
  have z1 := c1.z
  have u1 := c1.u
  have hab := c1.ab
  have ea : r.pos (n + 1) (e 0) = r.pos n (e 0) := (hea _ (by omega)).trans (hea n hn).symm
  have eb : r.pos (n + 1) (e 1) = r.pos n (e 1) := (heb _ (by omega)).trans (heb n hn).symm
  rw [ea, eb] at z1 u1 hab
  have n23 : e 2 ≠ e 3 := e.injective.ne (by decide)
  have same : r.pos (n + 1) = r.pos n → (s (n + 1) = s n ∧ h (n + 1) = h n) ∧
      t (n + 1) = t n ∧ k (n + 1) = k n := fun f => by
    rw [f, c.z, twPt_inj hab] at z1
    rw [f, c.u, twPt_inj hab] at u1
    exact ⟨⟨z1.1.symm, z1.2.symm⟩, u1.1.symm, u1.2.symm⟩
  rcases good_step hb n with f | ⟨j, p, q, hp, hq, f⟩
  · exact Or.inl (same f)
  rcases held_fix (hinj n) (hT n hn) c hp with rfl | ⟨rfl, s', h', rfl, H⟩ |
    ⟨rfl, s', h', rfl, H⟩
  · rw [segment_same] at hq
    obtain rfl : q = _ := hq
    rw [Function.update_eq_self] at f
    exact Or.inl (same f)
  · rw [c.z] at hq
    obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
    rw [f, Function.update_self, twPt_inj hab] at z1
    rw [f, Function.update_of_ne n23.symm, c.u, twPt_inj hab] at u1
    exact Or.inr (Or.inl ⟨⟨s', h', m, H, m0, m1, z1.1.symm, z1.2.symm⟩, u1.1.symm, u1.2.symm⟩)
  · rw [c.u] at hq
    obtain ⟨m, m0, m1, rfl⟩ := seg_pt.1 hq
    rw [f, Function.update_self, twPt_inj hab] at u1
    rw [f, Function.update_of_ne n23, c.z, twPt_inj hab] at z1
    exact Or.inr (Or.inr ⟨⟨z1.1.symm, z1.2.symm⟩, s', h', m, H, m0, m1, u1.1.symm, u1.2.symm⟩)

/-! ### Single moves -/

/-- A robot off the main diagonal stays on its side. -/
private theorem move_sign {s h t k S H : ℝ} (hx : twHex s h) (h0 : h ≠ 0)
    (M : twMove s h t k S H) : 0 < h * H := by
  obtain ⟨s', h', m, M, m0, m1, -, rfl⟩ := M
  have hh : 0 < h * h := mul_self_pos.2 h0
  have fin : 0 < h * h' → 0 < h * (h + m * (h' - h)) := by
    intro h1
    rcases m0.lt_or_eq with m0 | m0
    · nlinarith [mul_pos m0 h1, mul_nonneg (sub_nonneg.2 m1) hh.le]
    · rw [← m0]; simpa using hh
  rcases M with ⟨-, M⟩ | ⟨-, l, l0, -, -, e2, -⟩ | ⟨-, n, l, l0, -, -, e2, -⟩
  · exact fin (lt_of_le_of_ne M.2.1 (mul_ne_zero h0 M.1).symm)
  · exact fin (e2 ▸ (abs_top h0 hx.2.2.1 l0).2.1)
  · exact fin (e2 ▸ (abs_top h0 hx.2.2.1 l0).2.1)

/-- With both inner robots on one side, a held move keeps a strict order of the gaps, and there is
no real move of a robot without a strict order afterwards. -/
private theorem move_gap {s h t k S H : ℝ} (hx : twHex s h) (hk : 0 < h * k)
    (M : twMove s h t k S H) :
    (twGap s |h| < twGap t |k| → twGap S |H| < twGap t |k|) ∧
      (twGap t |k| < twGap s |h| → twGap t |k| < twGap S |H|) ∧
      (S = s ∧ H = h ∨ twGap s |h| ≠ twGap t |k| ∨ twGap S |H| ≠ twGap t |k|) := by
  obtain ⟨s', h', m, M, m0, m1, rfl, rfl⟩ := M
  have h0 := left_ne_zero_of_mul hk.ne'
  rcases M with ⟨rfl, M⟩ | ⟨hk', -⟩ | ⟨-, n, l, l0, l1, rfl, rfl, G⟩
  · rw [show s' + m * (s' - s') = s' by ring]
    obtain ⟨a1, a2, -, -⟩ := abs_vert M.1 M.2.1 M.2.2.1 m0 m1
    have ht := esc_top' M
    have bt := gap_btw (s := s') a1 a2 ht
    have h1 : 0 ≤ k * h' := by
      have h2 : 0 < h * h' := lt_of_le_of_ne M.2.1 (mul_ne_zero h0 M.1).symm
      exact (sgn_pos hk h2).le
    rcases M.2.2.2.2.1 h1 with ⟨g, g'⟩ | ⟨g, g'⟩
    · refine ⟨fun _ => ?_, fun g2 => absurd g2 g.asymm, Or.inr (Or.inl g.ne)⟩
      rcases bt with bt | bt <;> linarith
    · refine ⟨fun g2 => absurd g2 g.asymm, fun _ => ?_, Or.inr (Or.inl g.ne')⟩
      rcases bt with bt | bt <;> linarith
  · exact absurd hk' hk.asymm
  · have ml0 : 0 ≤ m * l := mul_nonneg m0 l0
    have ml1 : m * l ≤ 1 := by nlinarith
    rw [show s + m * (s + l * (twCol n - s) - s) = s + m * l * (twCol n - s) by ring,
      show h + m * (h + l * (twTop h - h) - h) = h + m * l * (twTop h - h) by ring]
    rcases gap_move hx h0 ml0 ml1 n with ⟨g1, g2⟩ | g
    · rw [g1, g2]
      exact ⟨id, id, Or.inl ⟨rfl, rfl⟩⟩
    · unfold twPick at G
      cases n
      · simp only [Bool.false_eq_true, ↓reduceIte] at g G
        have : twGap t |k| ≤ twGap s |h| := by rcases G with G | G <;> linarith
        exact ⟨fun g2 => absurd g2 (not_lt.2 this), fun g2 => g2.trans g,
          Or.inr (Or.inr (this.trans_lt g).ne')⟩
      · simp only [↓reduceIte] at g G
        have : twGap s |h| ≤ twGap t |k| := by rcases G with G | G <;> linarith
        exact ⟨fun g2 => g.trans g2, fun g2 => absurd g2 (not_lt.2 this),
          Or.inr (Or.inr (g.trans_le this).ne)⟩

/-- On one height the gap increases strictly with the abscissa. -/
private theorem gap_strict {s t y : ℝ} (hy : y ≤ thinSin)
    (hS : y = thinSin → thinCos ≤ s ∧ t ≤ 1 - thinCos) (hst : s < t) :
    twGap s y < twGap t y := by
  rcases hy.lt_or_eq with hy | hy
  · have hc := cb
    have hD : 0 < t - s + (1 - 2 * thinCos) := by linarith [hc.2.1]
    obtain ⟨l, hl⟩ : ∃ l, l = (t - s) / (t - s + (1 - 2 * thinCos)) := ⟨_, rfl⟩
    have l0 : 0 < l := by rw [hl]; exact div_pos (by linarith) hD
    have l1 : l < 1 := by rw [hl, div_lt_one hD]; linarith [hc.2.1]
    have hl' : l * (t - s + (1 - 2 * thinCos)) = t - s := by
      rw [hl]; exact div_mul_cancel₀ _ hD.ne'
    have hcr : ∀ x y' x' : ℝ, x - x' ≠ 0 → y' ≠ 0 → ∀ u v : ℝ, 0 < u → 0 < v →
        twLen (u * x + v * x') (u * y' + v * y') < u * twLen x y' + v * twLen x' y' := by
      intro x y' x' h1 h2 u v hu hv
      rw [← len_smul hu.le, ← len_smul hv.le]
      refine len_tri (len_cross ?_)
      have : u * x * (v * y') - u * y' * (v * x') = u * v * y' * (x - x') := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu.ne' hv.ne') h2) h1
    have hy0 : thinSin - y ≠ 0 := by linarith
    have hd : s - (1 - thinCos) - (t - thinCos) ≠ 0 := by linarith
    have a1 := hcr _ _ _ hd hy0 l (1 - l) l0 (by linarith)
    have a2 := hcr _ _ _ hd hy0 (1 - l) l (by linarith) l0
    rw [show l * (s - (1 - thinCos)) + (1 - l) * (t - thinCos) = s - thinCos by
        linear_combination -hl',
      show l * (thinSin - y) + (1 - l) * (thinSin - y) = thinSin - y by ring] at a1
    rw [show (1 - l) * (s - (1 - thinCos)) + l * (t - thinCos) = t - (1 - thinCos) by
        linear_combination hl',
      show (1 - l) * (thinSin - y) + l * (thinSin - y) = thinSin - y by ring] at a2
    unfold twGap
    linarith
  · obtain ⟨h1, h2⟩ := hS hy
    unfold twGap
    rw [hy, sub_self, len_x, len_x, len_x, len_x, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith

private theorem gap_inj {s h t k : ℝ} (hz : twHex s h) (hu : twHex t k) (hk : |h| = |k|)
    (hg : twGap s |h| = twGap t |k|) : s = t := by
  rw [hk] at hg
  have a1 : |k| = thinSin → _ := hex_top hu
  have a2 : |k| = thinSin → _ := fun h' => hex_top hz (hk.trans h')
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd hg (gap_strict hu.2.2.1 (fun q => ⟨(a2 q).1, (a1 q).2⟩) h').ne
  · exact h'
  · exact absurd hg (gap_strict hu.2.2.1 (fun q => ⟨(a1 q).1, (a2 q).2⟩) h').ne'

section Phases

variable {act : Finset P → P} {r : MotionRun act} {T : ℕ} {e : Fin 4 ≃ Fin 4} {a b : P}
  {s h t k : ℕ → ℝ}

private theorem TwRun.swap (R : TwRun r T e a b s h t k) : TwRun r T (twSwap e) a b t k s h where
  cfg n hn := cfg_swap (R.cfg n hn)
  ea := R.ea
  eb := R.eb
  cls := R.cls
  step n hn := by
    rcases R.step n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)

private theorem TwRun.late (R : TwRun r T e a b s h t k) {N : ℕ} (hN : T ≤ N) :
    TwRun r N e a b s h t k where
  cfg n hn := R.cfg n (hN.trans hn)
  ea n hn := R.ea n (hN.trans hn)
  eb n hn := R.eb n (hN.trans hn)
  cls n hn := R.cls n (hN.trans hn)
  step n hn := R.step n (hN.trans hn)

private theorem TwRun.ab (R : TwRun r T e a b s h t k) : a ≠ b := by
  have := (R.cfg T le_rfl).ab
  rwa [R.ea T le_rfl, R.eb T le_rfl] at this

private theorem TwRun.z (R : TwRun r T e a b s h t k) {n : ℕ} (hn : T ≤ n) :
    r.pos n (e 2) = twPt a b (s n) (h n) := by
  have := (R.cfg n hn).z
  rwa [R.ea n hn, R.eb n hn] at this

private theorem TwRun.apart (R : TwRun r T e a b s h t k) {n : ℕ} (hn : T ≤ n) :
    ¬ (s n = t n ∧ h n * k n ≤ 0) := not_ortho (R.cfg n hn) (R.cls n hn)

private theorem TwRun.way (R : TwRun r T e a b s h t k) (hinj : ∀ t, Function.Injective (r.pos t))
    {n : ℕ} (hn : T ≤ n) {w : P} (hw : Way squareVocab (r.pos n) (e 2) w) :
    ∃ σ η, w = twPt a b σ η ∧ twWay (s n) (h n) (t n) (k n) σ η := by
  have := way_fix (hinj n) (R.cls n hn) (R.cfg n hn) hw
  rwa [R.ea n hn, R.eb n hn] at this

/-- The end of an exact cycle, in coordinates. -/
private theorem TwRun.arrive (R : TwRun r T e a b s h t k)
    (hinj : ∀ t, Function.Injective (r.pos t)) {σ u : ℕ} {w : P} (hσ : T ≤ σ)
    (c : InCycle r (e 2) σ u w w) (hu : r.pos (u + 1) (e 2) = w) :
    twWay (s σ) (h σ) (t σ) (k σ) (s (u + 1)) (h (u + 1)) := by
  obtain ⟨x, y, hw, H⟩ := R.way hinj hσ c.way
  have := c.lt
  rw [hw, R.z (by omega), twPt_inj R.ab] at hu
  rw [hu.1, hu.2]
  exact H

private theorem TwRun.sign_step (R : TwRun r T e a b s h t k) {n : ℕ} (hn : T ≤ n)
    (h0 : h n ≠ 0) : 0 < h n * h (n + 1) := by
  rcases R.step n hn with ⟨⟨-, h1⟩, -⟩ | ⟨h1, -⟩ | ⟨⟨-, h1⟩, -⟩
  · rw [h1]; exact mul_self_pos.2 h0
  · exact move_sign (R.cfg n hn).hz h0 h1
  · rw [h1]; exact mul_self_pos.2 h0

private theorem TwRun.sign (R : TwRun r T e a b s h t k) (h0 : h T ≠ 0) :
    ∀ n ≥ T, 0 < h T * h n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact mul_self_pos.2 h0
  | succ n hn ih =>
    have h1 := R.sign_step hn (right_ne_zero_of_mul ih.ne')
    rw [mul_comm] at ih
    exact sgn_pos ih h1

variable (hg : ∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
  Way squareVocab x i (worldTarget act F x i)) (hinj : ∀ t, Function.Injective (r.pos t))
  (hf : r.Fair)
include hg hinj hf

/-- Phase A: every inner robot leaves the main diagonal. -/
private theorem TwRun.leaves (R : TwRun r T e a b s h t k) : ∃ N ≥ T, h N ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hs : ∀ n ≥ T, s n = s T := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rcases R.step n hn with ⟨⟨h1, -⟩, -⟩ | ⟨⟨s', h', m, M, -, -, h1, -⟩, -⟩ | ⟨⟨h1, -⟩, -⟩
      · rw [h1, ih]
      · rw [hcon n hn] at M
        rcases M with ⟨rfl, -⟩ | ⟨M, -⟩ | ⟨M, -⟩
        · rw [h1, sub_self, mul_zero, add_zero, ih]
        · simp at M
        · simp at M
      · rw [h1, ih]
  obtain ⟨σ, hσ, u, w, p, c, hu⟩ := whole_cycle hg hinj hf (e 2) T
  have hl := c.lt
  have hp : p = r.pos σ (e 2) := by
    rw [← hu, R.z hσ, R.z (by omega), hs σ hσ, hs (u + 1) (by omega), hcon σ hσ,
      hcon (u + 1) (by omega)]
  rcases c.far with rfl | h1
  · have := (R.arrive hinj hσ c hu).1 (hcon σ hσ)
    exact this ⟨by rw [hs σ hσ, hs (u + 1) (by omega)],
      by rw [hcon σ hσ, hcon (u + 1) (by omega)]⟩
  · rw [hp, dist_self] at h1
    linarith

/-! ### Phase B: opposite sides -/

/-- On opposite sides the robots move towards their havens. -/
private theorem TwRun.to_haven (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, h n * k n < 0) :
    ∃ U ≥ T, (∀ σ ≥ U, ∀ u w p, InCycle r (e 2) σ u w p → r.pos (u + 1) (e 2) = p → p = w) ∧
      ∀ n ≥ U, ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s (n + 1) = s n + l * (1 / 2 - s n) ∧
        h (n + 1) = h n + l * (twTop (h n) - h n) := by
  have hS := R.sign (left_ne_zero_of_mul (hh T le_rfl).ne)
  have hw : ∀ σ ≥ T, ∀ w, Way squareVocab (r.pos σ) (e 2) w →
      w ∈ segment ℝ (r.pos σ (e 2)) (twPt a b (1 / 2) (twTop (h T))) := by
    intro σ hσ w hw
    obtain ⟨x, y, rfl, -, H, -⟩ := R.way hinj hσ hw
    rw [R.z hσ, top_congr (hS σ hσ)]
    rcases H (hh σ hσ) with ⟨-, l, l0, l1, rfl, rfl, -⟩ | ⟨-, rfl, rfl⟩
    · exact seg_pt.2 ⟨l, l0, l1, rfl⟩
    · exact left_mem_segment ℝ _ _
  obtain ⟨U, hU, h1⟩ := exact_to hg hinj hf _ hw
  obtain ⟨U', hU', h2⟩ := moves_to hg hinj hf _ hw
  refine ⟨max U U', by omega, fun σ hσ => h1 σ (by omega), fun n hn => ?_⟩
  have hn' : T ≤ n := by omega
  have := h2 n (by omega)
  rw [R.z hn', R.z (by omega), top_congr (hS n hn')] at this
  obtain ⟨l, l0, l1, f⟩ := seg_pt.1 this
  exact ⟨l, l0, l1, (twPt_inj R.ab).1 f⟩

/-- On opposite sides one of the robots goes again and again. -/
private theorem TwRun.some_go (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, h n * k n < 0)
    (hz : ∀ σ ≥ T, ∀ u w p, InCycle r (e 2) σ u w p → r.pos (u + 1) (e 2) = p →
      p = w ∧ ¬ twGo (s σ) (h σ) (t σ) (k σ))
    (hu : ∀ σ ≥ T, ∀ u w p, InCycle r (e 3) σ u w p → r.pos (u + 1) (e 3) = p →
      p = w ∧ ¬ twGo (t σ) (k σ) (s σ) (h σ)) : False := by
  have one : ∀ {e : Fin 4 ≃ Fin 4} {s h t k : ℕ → ℝ}, TwRun r T e a b s h t k →
      (∀ n ≥ T, h n * k n < 0) →
      (∀ σ ≥ T, ∀ u w p, InCycle r (e 2) σ u w p → r.pos (u + 1) (e 2) = p →
        p = w ∧ ¬ twGo (s σ) (h σ) (t σ) (k σ)) →
      ∃ U ≥ T, ∀ n ≥ U, s n = s U ∧ h n = h U := by
    intro e s h t k R hh hz
    obtain ⟨U, hU, h1⟩ := frozen hg hinj hf (i := e 2) (T := T) (by
      intro σ hσ u w p c hp
      have hl := c.lt
      obtain ⟨rfl, hng⟩ := hz σ hσ u w p c hp
      rcases (R.arrive hinj hσ c hp).2.1 (hh σ hσ) with ⟨g, -⟩ | ⟨-, e1, e2⟩
      · exact absurd g hng
      · rw [← hp, R.z hσ, R.z (by omega), e1, e2])
    refine ⟨U, hU, fun n hn => ?_⟩
    have := h1 n hn
    rwa [R.z (by omega), R.z hU, twPt_inj R.ab] at this
  obtain ⟨U, hU, h1⟩ := one R hh hz
  obtain ⟨U', hU', h2⟩ := one R.swap (fun n hn => by rw [mul_comm]; exact hh n hn) hu
  have key : ∀ n ≥ max U U', s n = s (max U U') ∧ h n = h (max U U') ∧
      t n = t (max U U') ∧ k n = k (max U U') := fun n hn =>
    ⟨(h1 n (by omega)).1.trans (h1 _ (by omega)).1.symm,
      (h1 n (by omega)).2.trans (h1 _ (by omega)).2.symm,
      (h2 n (by omega)).1.trans (h2 _ (by omega)).1.symm,
      (h2 n (by omega)).2.trans (h2 _ (by omega)).2.symm⟩
  rcases first_total (s (max U U')) |h (max U U')| (t (max U U')) |k (max U U')| with f | f
  · obtain ⟨σ, hσ, u, w, p, c, hp⟩ := whole_cycle hg hinj hf (e 2) (max U U')
    obtain ⟨a1, a2, a3, a4⟩ := key σ hσ
    refine (hz σ (by omega) u w p c hp).2 (Or.inr ?_)
    rw [a1, a2, a3, a4]; exact f
  · obtain ⟨σ, hσ, u, w, p, c, hp⟩ := whole_cycle hg hinj hf (e 3) (max U U')
    obtain ⟨a1, a2, a3, a4⟩ := key σ hσ
    refine (hu σ (by omega) u w p c hp).2 (Or.inr ?_)
    rw [a1, a2, a3, a4]; exact f

omit hg hf in
/-- Without a straddle, an exact cycle of a robot that goes ends above or below its partner: this
is impossible in the class. -/
private theorem TwRun.no_go (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, h n * k n < 0)
    (hs : ∀ n ≥ T, 0 < (s n - 1 / 2) * (t n - 1 / 2))
    (hm : ∀ n ≥ T, ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s (n + 1) = s n + l * (1 / 2 - s n) ∧
        h (n + 1) = h n + l * (twTop (h n) - h n))
    {σ u : ℕ} {w : P} (hσ : T ≤ σ) (c : InCycle r (e 2) σ u w w)
    (hu : r.pos (u + 1) (e 2) = w) : ¬ twGo (s σ) (h σ) (t σ) (k σ) := by
  intro g
  have hl := c.lt
  rcases (R.arrive hinj hσ c hu).2.1 (hh σ hσ) with ⟨-, l, l0, l1, e1, -, e3⟩ | ⟨g', -⟩
  swap
  · exact g' g
  have h1 := hs (u + 1) (by omega)
  rcases e3 with rfl | e3
  · rw [show s (u + 1) - 1 / 2 = 0 by rw [e1]; ring, zero_mul] at h1
    exact lt_irrefl _ h1
  have g : twFirst (s σ) |h σ| (t σ) |k σ| := by
    refine g.resolve_left fun g => ?_
    have := hs σ hσ
    rw [g.1, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  have key : ∀ n ≥ σ, t n = t σ ∧ twFirst (s n) |h n| (t n) |k n| := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨rfl, g⟩
    | succ n hn ih =>
      have hn' : T ≤ n := by omega
      obtain ⟨ih, f⟩ := ih
      have hk := hh n hn'
      have cf := R.cfg n hn'
      have hno : ¬ twFirst (t n) |k n| (s n) |h n| := by
        intro f'
        rcases first_both f f' with q | q
        · exact R.apart hn' ⟨q, hk.le⟩
        · exact absurd (hs n hn') (not_lt.2 q)
      rcases R.step n hn' with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨-, a3, a4⟩ | ⟨⟨a1, a2⟩, M⟩
      · rw [a1, a2, a3, a4]; exact ⟨ih, f⟩
      · obtain ⟨m, m0, m1, a1, a2⟩ := hm n hn'
        rw [a1, a2, a3, a4]
        refine ⟨ih, first_mono f ?_ ?_⟩
        · rw [(abs_top (left_ne_zero_of_mul hk.ne) cf.hz.2.2.1 m0).1, hav_step m1]
          have := len_nn (s n - 1 / 2) (thinSin - |h n|)
          change _ ≤ twLen _ _
          unfold twHav
          nlinarith
        · rw [show s n + m * (1 / 2 - s n) - 1 / 2 = (1 - m) * (s n - 1 / 2) by ring, abs_mul,
            abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg (s n - 1 / 2)]
      · obtain ⟨t', k', m, M, m0, m1, a3, a4⟩ := M
        rw [a1, a2, a3, a4]
        rcases M with ⟨rfl, M⟩ | ⟨-, m', -, -, -, -, M⟩ | ⟨M, -⟩
        · have a5 : t n + m * (t n - t n) = t n := by ring
          rw [a5]
          obtain ⟨b1, b2, -, -⟩ := abs_vert M.1 M.2.1 M.2.2.1 m0 m1
          have b3 : h n * k' ≤ 0 := by
            have k0 := right_ne_zero_of_mul hk.ne
            have : 0 < k n * k' := lt_of_le_of_ne M.2.1 (mul_ne_zero k0 M.1).symm
            have := sgn_neg this (by linarith : k n * h n < 0)
            linarith
          refine ⟨ih, Or.inl ?_⟩
          rcases M.2.2.2.2.2 b3 with q | q | q
          · exact absurd (hs n hn') (not_lt.2 (by linarith))
          · exact absurd q hno
          · exact q.trans_le (hav_vert b2 (esc_top' M))
        · exfalso
          rcases M with q | ⟨q | q, -⟩
          · exact absurd (hs n hn') (not_lt.2 (by linarith))
          · have := hs n hn'
            rw [q.1, sub_self, zero_mul] at this
            exact lt_irrefl _ this
          · exact hno q
        · exact absurd hk (not_lt.2 (by linarith))
  exact R.apart (n := u + 1) (by omega) ⟨by rw [e1, e3, (key (u + 1) (by omega)).1],
    (hh _ (by omega)).le⟩

/-- A robot at its haven brings the other one to its haven. -/
private theorem TwRun.no_haven (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, h n * k n < 0)
    (hm : ∀ n ≥ T, ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s (n + 1) = s n + l * (1 / 2 - s n) ∧
        h (n + 1) = h n + l * (twTop (h n) - h n)) (h1 : s T = 1 / 2) (h2 : |h T| = thinSin) :
    False := by
  have key : ∀ n ≥ T, s n = 1 / 2 ∧ |h n| = thinSin := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨h1, h2⟩
    | succ n hn ih =>
      obtain ⟨l, -, -, e1, e2⟩ := hm n hn
      rw [e1, e2, ← top_iff.2 ih.2, ih.1]
      exact ⟨by ring, by rw [sub_self, mul_zero, add_zero]; exact ih.2⟩
  have hS := R.swap.sign (right_ne_zero_of_mul (hh T le_rfl).ne)
  obtain ⟨U, hU, h3⟩ := reach_fixed hg hinj hf (i := e 3) (T := T)
    (twPt a b (1 / 2) (twTop (k T))) (by
      intro σ hσ w hw
      obtain ⟨x, y, rfl, -, H, -⟩ := R.swap.way hinj hσ hw
      rw [top_congr (hS σ hσ)]
      rcases H (by rw [mul_comm]; exact hh σ hσ) with ⟨-, l, l0, l1, rfl, rfl, H'⟩ | ⟨H, -⟩
      · rcases H' with rfl | H'
        · rw [twPt_inj R.ab]; constructor <;> ring
        · rw [(key σ hσ).1] at H'
          have h4 : (1 - l) * (1 / 2 - t σ) = 0 := by linear_combination -H'
          rcases mul_eq_zero.1 h4 with h4 | h4
          · obtain rfl : l = 1 := by linarith
            rw [twPt_inj R.ab]; constructor <;> ring
          · exact absurd ⟨by rw [(key σ hσ).1]; linarith, (hh σ hσ).le⟩ (R.apart hσ)
      · exact absurd (Or.inl (key σ hσ)) H)
  have h4 := h3 U le_rfl
  have h5 := R.swap.z hU
  rw [sw2, h4, twPt_inj R.ab] at h5
  exact R.apart hU ⟨by rw [(key U hU).1, h5.1], (hh U hU).le⟩

private theorem TwRun.not_opposite (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, h n * k n < 0) :
    False := by
  have hh' : ∀ n ≥ T, k n * h n < 0 := fun n hn => by rw [mul_comm]; exact hh n hn
  obtain ⟨U, hU, x1, m1⟩ := R.to_haven hg hinj hf hh
  obtain ⟨U', hU', x2, m2⟩ := R.swap.to_haven hg hinj hf hh'
  have hV : ∃ V, V = max U U' := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ := hV
  have x1 := fun σ (hσ : σ ≥ V) => x1 σ (by omega)
  have x2 := fun σ (hσ : σ ≥ V) => x2 σ (by omega)
  have m1 := fun σ (hσ : σ ≥ V) => m1 σ (by omega)
  have m2 := fun σ (hσ : σ ≥ V) => m2 σ (by omega)
  have hTV : T ≤ V := by omega
  by_cases hst : ∃ n ≥ V, (s n - 1 / 2) * (t n - 1 / 2) ≤ 0
  · obtain ⟨N, hN, h0⟩ := hst
    have hTN : T ≤ N := by omega
    have str : ∀ n ≥ N, (s n - 1 / 2) * (t n - 1 / 2) ≤ 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact h0
      | succ n hn ih =>
        obtain ⟨l, l0, l1, e1, -⟩ := m1 n (by omega)
        obtain ⟨l', l0', l1', e2, -⟩ := m2 n (by omega)
        rw [e1, e2, show (s n + l * (1 / 2 - s n) - 1 / 2) * (t n + l' * (1 / 2 - t n) - 1 / 2) =
          (1 - l) * (1 - l') * ((s n - 1 / 2) * (t n - 1 / 2)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) ih
    have one : ∀ {e : Fin 4 ≃ Fin 4} {s h t k : ℕ → ℝ}, TwRun r T e a b s h t k →
        (∀ n ≥ T, h n * k n < 0) →
        (∀ n ≥ N, (s n - 1 / 2) * (t n - 1 / 2) ≤ 0) →
        (∀ n ≥ V, ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ s (n + 1) = s n + l * (1 / 2 - s n) ∧
          h (n + 1) = h n + l * (twTop (h n) - h n)) →
        ∀ σ ≥ N, ∀ u w, InCycle r (e 2) σ u w w → r.pos (u + 1) (e 2) = w →
          ¬ twGo (s σ) (h σ) (t σ) (k σ) := by
      intro e s h t k R hh str hm σ hσ u w c hu g
      have hl := c.lt
      have hσ' : T ≤ σ := by omega
      rcases (R.arrive hinj hσ' c hu).2.1 (hh σ hσ') with ⟨-, l, l0, l1, e1, e2, e3⟩ | ⟨g', -⟩
      swap
      · exact g' g
      have hl1 : l = 1 := by
        rcases e3 with e3 | e3
        · exact e3
        by_contra hne
        have q := str σ hσ
        rw [← e3, show (s σ - 1 / 2) * (s σ + l * (1 / 2 - s σ) - 1 / 2) =
          (1 - l) * ((s σ - 1 / 2) * (s σ - 1 / 2)) by ring] at q
        have q1 : 0 < 1 - l := by
          rcases l1.lt_or_eq with q | q
          · linarith
          · exact absurd q hne
        have q2 : (s σ - 1 / 2) * (s σ - 1 / 2) = 0 :=
          le_antisymm (by
            by_contra q3
            exact absurd q (not_le.2 (mul_pos q1 (not_le.1 q3)))) (mul_self_nonneg _)
        have q3 := mul_self_eq_zero.1 q2
        refine R.apart hσ' ⟨?_, (hh σ hσ').le⟩
        rw [← e3]
        linear_combination l * q3
      subst hl1
      refine (R.late (N := u + 1) (by omega)).no_haven hg hinj hf (fun n hn => hh n (by omega))
        (fun n hn => hm n (by omega)) (by rw [e1]; ring) ?_
      rw [e2, one_mul, add_sub_cancel, top_abs]
    refine (R.late hTN).some_go hg hinj hf (fun n hn => hh n (by omega)) ?_ ?_
    · intro σ hσ u w p c hp
      obtain rfl := x1 σ (by omega) u w p c hp
      exact ⟨rfl, one R hh str m1 σ hσ u _ c hp⟩
    · intro σ hσ u w p c hp
      obtain rfl := x2 σ (by omega) u w p c hp
      exact ⟨rfl, one R.swap hh' (fun n hn => by rw [mul_comm]; exact str n hn) m2 σ hσ u _ c hp⟩
  · push Not at hst
    refine (R.late hTV).some_go hg hinj hf (fun n hn => hh n (by omega)) ?_ ?_
    · intro σ hσ u w p c hp
      obtain rfl := x1 σ hσ u w p c hp
      exact ⟨rfl, (R.late hTV).no_go hinj (fun n hn => hh n (by omega)) hst m1 hσ c hp⟩
    · intro σ hσ u w p c hp
      obtain rfl := x2 σ hσ u w p c hp
      exact ⟨rfl, (R.late hTV).swap.no_go hinj (fun n hn => hh' n (by omega))
        (fun n hn => by rw [mul_comm]; exact hst n hn) m2 hσ c hp⟩

/-! ### Phase C: the same side -/

/-- A strict order of the gaps brings the robots to the two beacons of their side. -/
private theorem TwRun.no_strict (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, 0 < h n * k n)
    (h0 : twGap (s T) |h T| < twGap (t T) |k T|) : False := by
  have key : ∀ n ≥ T, twGap (s n) |h n| < twGap (t n) |k n| := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      have c := R.cfg n hn
      rcases R.step n hn with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨M, a3, a4⟩ | ⟨⟨a1, a2⟩, M⟩
      · rw [a1, a2, a3, a4]; exact ih
      · rw [a3, a4]; exact (move_gap c.hz (hh n hn) M).1 ih
      · rw [a1, a2]; exact (move_gap c.hu (by rw [mul_comm]; exact hh n hn) M).2.1 ih
  have hS := R.sign (left_ne_zero_of_mul (hh T le_rfl).ne')
  have hS' := R.swap.sign (right_ne_zero_of_mul (hh T le_rfl).ne')
  obtain ⟨U, hU, h1⟩ := reach_fixed hg hinj hf (i := e 2) (T := T)
    (twPt a b (twCol true) (twTop (h T))) (by
      intro σ hσ w hw
      obtain ⟨x, y, rfl, -, -, H⟩ := R.way hinj hσ hw
      have g := key σ hσ
      rcases H (hh σ hσ) with ⟨n, G, rfl, rfl⟩ | ⟨g', -⟩
      · rw [top_congr (hS σ hσ)]
        cases n
        · unfold twPick at G
          simp only [Bool.false_eq_true, ↓reduceIte] at G
          rcases G with G | G <;> linarith [G]
        · rfl
      · exact absurd g' g.ne)
  obtain ⟨U', hU', h2⟩ := reach_fixed hg hinj hf (i := e 3) (T := T)
    (twPt a b (twCol false) (twTop (k T))) (by
      intro σ hσ w hw
      obtain ⟨x, y, rfl, -, -, H⟩ := R.swap.way hinj hσ hw
      have g := key σ hσ
      rcases H (by rw [mul_comm]; exact hh σ hσ) with ⟨n, G, rfl, rfl⟩ | ⟨g', -⟩
      · rw [top_congr (hS' σ hσ)]
        cases n
        · rfl
        · unfold twPick at G
          simp only [↓reduceIte] at G
          rcases G with G | G <;> linarith [G]
      · exact absurd g' g.ne')
  have hN : T ≤ max U U' := by omega
  have h1 := h1 (max U U') (by omega)
  have h2 := h2 (max U U') (by omega)
  have cl := R.cls _ hN
  rcases cfg_cls (R.cfg _ hN) with ⟨q, -⟩ | ⟨-, -, q⟩ | ⟨q, -⟩
  · exact absurd (q.symm.trans cl) (by decide)
  · refine q.2.2 ⟨true, decide (0 < h T), ?_, ?_⟩
    · change r.pos _ (e 2) = squareVocab.beacon (r.pos _ (e 0)) (r.pos _ (e 1)) true _
      rw [h1, beacon_pt, R.ea _ hN, R.eb _ hN]
      unfold twTop
      simp only [decide_eq_true_eq]
    · change r.pos _ (e 3) = squareVocab.beacon (r.pos _ (e 0)) (r.pos _ (e 1)) false _
      rw [h2, beacon_pt, R.ea _ hN, R.eb _ hN, ← top_congr (hh T le_rfl)]
      unfold twTop
      simp only [decide_eq_true_eq]
  · exact absurd (q.symm.trans cl) (by decide)

/-- Equal gaps do not last. -/
private theorem TwRun.no_tie (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, 0 < h n * k n)
    (h0 : ∀ n ≥ T, twGap (s n) |h n| = twGap (t n) |k n|) : False := by
  have key : ∀ n ≥ T, (s n = s T ∧ h n = h T) ∧ t n = t T ∧ k n = k T := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | succ n hn ih =>
      have c := R.cfg n hn
      have g := h0 n hn
      have g' := h0 (n + 1) (by omega)
      rcases R.step n hn with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨M, a3, a4⟩ | ⟨⟨a1, a2⟩, M⟩
      · rw [a1, a2, a3, a4]; exact ih
      · rw [a3, a4] at g'
        rcases (move_gap c.hz (hh n hn) M).2.2 with ⟨a1, a2⟩ | q | q
        · rw [a1, a2, a3, a4]; exact ih
        · exact absurd g q
        · exact absurd g' q
      · rw [a1, a2] at g'
        rcases (move_gap c.hu (by rw [mul_comm]; exact hh n hn) M).2.2 with ⟨a3, a4⟩ | q | q
        · rw [a1, a2, a3, a4]; exact ih
        · exact absurd g.symm q
        · exact absurd g'.symm q
  have one : ∀ {e : Fin 4 ≃ Fin 4} {s h t k : ℕ → ℝ}, TwRun r T e a b s h t k →
      (∀ n ≥ T, 0 < h n * k n) → (∀ n ≥ T, twGap (s n) |h n| = twGap (t n) |k n|) →
      (∀ n ≥ T, (s n = s T ∧ h n = h T) ∧ t n = t T ∧ k n = k T) → ¬ |h T| < |k T| := by
    intro e s h t k R hh h0 key hlt
    obtain ⟨σ, hσ, u, w, p, c, hu⟩ := whole_cycle hg hinj hf (e 2) T
    have hl := c.lt
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key σ hσ
    obtain ⟨⟨b1, b2⟩, -, -⟩ := key (u + 1) (by omega)
    have hp : p = r.pos σ (e 2) := by
      rw [← hu, R.z hσ, R.z (by omega), a1, a2, b1, b2]
    rcases c.far with rfl | h1
    · have H := (R.arrive hinj hσ c hu).2.2 (hh σ hσ)
      rw [a1, a2, a3, a4, b1, b2] at H
      rcases H with ⟨n, -, -, H⟩ | ⟨-, H, -⟩
      · have := (R.cfg T le_rfl).hu.2.2.1
        rw [top_iff.1 H] at hlt
        linarith
      · exact H hlt
    · rw [hp, dist_self] at h1
      linarith
  have c := R.cfg T le_rfl
  have h1 := one R hh h0 key
  have h2 := one R.swap (fun n hn => by rw [mul_comm]; exact hh n hn) (fun n hn => (h0 n hn).symm)
    (fun n hn => ⟨(key n hn).2, (key n hn).1⟩)
  have h3 : |h T| = |k T| := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  refine c.ne ⟨gap_inj c.hz c.hu h3 (h0 T le_rfl), ?_⟩
  rcases abs_eq_abs.1 h3 with q | q
  · exact q
  · have := hh T le_rfl
    rw [q] at this
    nlinarith [mul_self_nonneg (k T)]

private theorem TwRun.not_same (R : TwRun r T e a b s h t k) (hh : ∀ n ≥ T, 0 < h n * k n) :
    False := by
  by_cases h1 : ∃ n ≥ T, twGap (s n) |h n| ≠ twGap (t n) |k n|
  · obtain ⟨n, hn, h1⟩ := h1
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact (R.late hn).no_strict hg hinj hf (fun m hm => hh m (by omega)) h1
    · exact (R.late hn).swap.no_strict hg hinj hf
        (fun m hm => by rw [mul_comm]; exact hh m (by omega)) h1
  · push Not at h1
    exact R.no_tie hg hinj hf hh h1

end Phases

/-- No fair run stays in the Thin Hexagon class for ever. -/
theorem squareVocab_noStall_two : NoStallAt squareVocab 2 := by
  rintro act r ⟨hg, hinj, hb⟩ hf T hT
  obtain ⟨e, a, b, s, h, t, k, R⟩ := twRun_exists hinj hb hT
  obtain ⟨N, hN, h1⟩ := R.leaves hg hinj hf
  obtain ⟨N', hN', h2⟩ := (R.late hN).swap.leaves hg hinj hf
  have R' := R.late (hN.trans hN')
  have h3 := (R.late hN).sign h1 N' hN'
  have s1 := R'.sign (right_ne_zero_of_mul h3.ne')
  have s2 := R'.swap.sign h2
  rcases lt_or_gt_of_ne (mul_ne_zero (right_ne_zero_of_mul h3.ne') h2) with q | q
  · refine R'.not_opposite hg hinj hf fun n hn => ?_
    have a1 := sgn_neg (s1 n hn) q
    have a2 := sgn_neg (s2 n hn) (by rw [mul_comm]; exact a1)
    rwa [mul_comm]
  · refine R'.not_same hg hinj hf fun n hn => ?_
    have a1 := sgn_pos (s1 n hn) q
    have a2 := sgn_pos (s2 n hn) (by rw [mul_comm]; exact a1)
    rwa [mul_comm]

/-! ## Class 4: Pinwheel -/

section Pinwheel

open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit

/-! ### Changes of coordinates -/

private theorem nfPt_inj {u v u' v' : ℝ} : pt u v = pt u' v' ↔ u = u' ∧ v = v' :=
  ⟨fun h => ⟨by simpa [pt0] using congrArg (fun p : P => p 0) h,
    by simpa [pt1] using congrArg (fun p : P => p 1) h⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩

private theorem pinAbs_two {b e : ℝ} : |b - e| < 2 ↔ e - b < 2 ∧ b - e < 2 := by
  rw [abs_lt]
  exact ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩

private theorem relabel_upd (x : Config 4) (σ : Fin 4 ≃ Fin 4) (j : Fin 4) (q : P) :
    Function.update (x ∘ σ) j q = Function.update x (σ j) q ∘ σ :=
  ucf_update_relabel x σ.injective j q

/-- A map of the plane that carries positions, waypoints and reservations over. -/
structure PinMap (τ : P → P) : Prop where
  inj : ∀ {p q}, τ p = τ q ↔ p = q
  surj : Function.Surjective τ
  seg : ∀ {a b p}, τ p ∈ segment ℝ (τ a) (τ b) ↔ p ∈ segment ℝ a b
  cls : ∀ x : Config 4, squareVocab.cls (fun j => τ (x j)) = squareVocab.cls x
  way : ∀ {x : Config 4}, Function.Injective x → ∀ i w,
    Way squareVocab (fun j => τ (x j)) i (τ w) ↔ Way squareVocab x i w
  held : ∀ {x : Config 4}, Function.Injective x → ∀ i p,
    PinHeld (fun j => τ (x j)) i (τ p) ↔ PinHeld x i p

private theorem pinMap_frame (F : Frame) (o : P) : PinMap (fun p => F.toLocal p - o) where
  inj := Tm_eq (fun _ => rfl)
  surj := Tm_surj (fun _ => rfl)
  seg := Tm_seg (fun _ => rfl)
  cls := Tm_cls (fun _ => rfl)
  way hx := Tm_way (fun _ => rfl) hx
  held hx := Tm_held (fun _ => rfl) hx

private theorem PinMap.injective {τ : P → P} (h : PinMap τ) : Function.Injective τ :=
  fun _ _ h' => h.inj.1 h'

private theorem PinMap.comp {τ τ' : P → P} (h : PinMap τ) (h' : PinMap τ') :
    PinMap (fun p => τ (τ' p)) where
  inj := h.inj.trans h'.inj
  surj := h.surj.comp h'.surj
  seg := h.seg.trans h'.seg
  cls x := (h.cls fun j => τ' (x j)).trans (h'.cls x)
  way hx i w := (h.way (h'.injective.comp hx) i (τ' w)).trans (h'.way hx i w)
  held hx i w := (h.held (h'.injective.comp hx) i (τ' w)).trans (h'.held hx i w)

/-- The half turn about the centre. -/
noncomputable def pinHalf (p : P) : P :=
  (tFrame (pt 0 0) (-1) 0 1 one_pos (by norm_num) true).toLocal p - pt 0 0

private theorem half_map : PinMap pinHalf := pinMap_frame _ _

private theorem half_pt (u v : ℝ) : pinHalf (pt u v) = pt (-u) (-v) :=
  (frame_id (-1) 0 (by norm_num) true u v).trans (nfPt_inj.2 ⟨by ring, by simp [sgn]⟩)

private theorem half_nf (a b c e : ℝ) (j : Fin 4) :
    pinHalf (pinNf a b c e j) = pinNf c e a b (j + 2) :=
  congrFun (half_turn a b c e) j

private theorem cls_half (a b c e : ℝ) :
    squareVocab.cls (pinNf a b c e) = squareVocab.cls (pinNf c e a b) := by
  rw [← half_map.cls, ← cls_comp (pinNf c e a b) (Equiv.addRight (2 : Fin 4))]
  exact congrArg _ (half_turn a b c e)

private theorem seg_2 {c s : ℝ} (hs : s ≤ c) {q : P}
    (hq : q ∈ segment ℝ (pt (-c) 1) (pt (-s) 1)) : ∃ t, s ≤ t ∧ t ≤ c ∧ q = pt (-t) 1 := by
  have h := half_map.seg.2 hq
  rw [half_pt, half_pt, neg_neg, neg_neg, seg_h hs] at h
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨t, h1, h2, half_map.inj.1 ?_⟩
  rw [h3, half_pt, neg_neg]

private theorem seg_1 {b s : ℝ} (hs : s ≤ b) {q : P}
    (hq : q ∈ segment ℝ (pt 1 b) (pt 1 s)) : ∃ t, s ≤ t ∧ t ≤ b ∧ q = pt 1 t := by
  have h := half_map.seg.2 hq
  rw [half_pt, half_pt, seg_v hs] at h
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨t, h1, h2, half_map.inj.1 ?_⟩
  rw [h3, half_pt]

private theorem nf_upd2 (a b c e t : ℝ) :
    Function.update (pinNf a b c e) 2 (pt (-t) 1) = pinNf a b t e := by
  funext j; fin_cases j <;> simp [pinNf]

private theorem nf_eq {a b c e a' b' c' e' : ℝ} (h : pinNf a b c e = pinNf a' b' c' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by
  refine ⟨(nfPt_inj.1 (congrFun h 0)).1, (nfPt_inj.1 (congrFun h 1)).2, ?_, ?_⟩
  · have : -c = -c' := (nfPt_inj.1 (congrFun h 2)).1
    linarith
  · have : -e = -e' := (nfPt_inj.1 (congrFun h 3)).2
    linarith

/-- The waypoints of a Pinwheel in normal form are those of its rule. -/
private theorem way_nf {a b c e : ℝ} (h : PinNorm a b c e)
    (h4 : squareVocab.cls (pinNf a b c e) = 4) {i : Fin 4} {w : P}
    (hw : Way squareVocab (pinNf a b c e) i w) : PinwheelRule squareVocab (pinNf a b c e) i w := by
  rcases hw with ⟨h1, -⟩ | ⟨-, σ, hl, hr⟩
  · omega
  rw [h4] at hl hr
  have ho := nf_perm h hl.1
  have h0 : σ 0 = 0 ∨ σ 0 = 2 := by
    have hd := hr.1
    simp only [Function.comp_apply] at hd
    have h2 : σ 2 = σ 0 + 2 := by simpa using ho 0
    have h3 : σ 3 = σ 1 + 2 := by simpa using ho 1
    have n1 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
    have n2 := σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide)
    rw [h2] at n2 hd
    rw [h3] at hd
    by_contra hcon
    have hc1 : (σ 0 = 1 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 2) := by
      revert n1 n2 hcon
      generalize σ 0 = u
      generalize σ 1 = v
      revert u v
      decide
    have d13 : dist (pinNf a b c e 0) (pinNf a b c e 2) < dist (pinNf a b c e 1)
        (pinNf a b c e 3) := nf_dist h
    obtain ⟨q1, q2⟩ := hc1
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rw [q1, q2] at hd
    · exact lt_asymm hd d13
    · rw [show (2 : Fin 4) + 2 = 0 by decide, dist_comm (pinNf a b c e 2)] at hd
      exact lt_asymm hd d13
    · rw [show (3 : Fin 4) + 2 = 1 by decide, dist_comm (pinNf a b c e 3)] at hd
      exact lt_asymm hd d13
    · rw [show (3 : Fin 4) + 2 = 1 by decide, show (2 : Fin 4) + 2 = 0 by decide,
        dist_comm (pinNf a b c e 3), dist_comm (pinNf a b c e 2)] at hd
      exact lt_asymm hd d13
  have := rule_comp (nf_strict h) hl.1 ho h0 hr
  simpa using this

/-! ### Steps in normal form -/

/-- One step of a run in the class: nothing moves, or one robot moves on along a reservation. -/
def pinStep (a b c e a' b' c' e' : ℝ) : Prop :=
  (a' = a ∧ b' = b ∧ c' = c ∧ e' = e) ∨
  ((∃ t, 0 ≤ t ∧ t ≤ a' ∧ a' < a ∧ PinMoveA a b c e t) ∧ b' = b ∧ c' = c ∧ e' = e) ∨
  ((∃ t, 0 ≤ t ∧ t ≤ c' ∧ c' < c ∧ PinMoveA c e a b t) ∧ a' = a ∧ b' = b ∧ e' = e) ∨
  ((∃ t, 0 ≤ t ∧ t ≤ e' ∧ e' < e ∧ PinMoveB a b c e t) ∧ a' = a ∧ b' = b ∧ c' = c) ∨
  ((∃ t, 0 ≤ t ∧ t ≤ b' ∧ b' < b ∧ PinMoveB c e a b t) ∧ a' = a ∧ c' = c ∧ e' = e)

private theorem step_turn {a b c e a' b' c' e' : ℝ} (h : pinStep a b c e a' b' c' e') :
    pinStep c e a b c' e' a' b' := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h, h2, h3, h4⟩ | ⟨h, h1, h2, h4⟩ | ⟨h, h1, h2, h3⟩ |
    ⟨h, h1, h3, h4⟩
  · exact Or.inl ⟨h3, h4, h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h, h3, h4, h2⟩))
  · exact Or.inr (Or.inl ⟨h, h4, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h3, h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h3, h4, h1⟩)))

private theorem step_le {a b c e a' b' c' e' : ℝ} (h : pinStep a b c e a' b' c' e') :
    a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ e' ≤ e := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨⟨t, -, -, h, -⟩, h2, h3, h4⟩ | ⟨⟨t, -, -, h, -⟩, h1, h2, h4⟩ |
    ⟨⟨t, -, -, h, -⟩, h1, h2, h3⟩ | ⟨⟨t, -, -, h, -⟩, h1, h3, h4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem norm_of_low {a b c e : ℝ} (h4 : squareVocab.cls (pinNf a b c e) = 4)
    (h : PinNorm a b c e ∨ PinLow (pinNf a b c e)) : PinNorm a b c e ∧ ¬ PinBoth a b c e := by
  rcases h with h | h
  · exact ⟨h, (cls_iff h).1 h4⟩
  · have := h.1
    omega

private theorem stepA {a b c e t s : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (hm : PinMoveA a b c e t) (ht : 0 ≤ t) (hts : t ≤ s) (hsa : s < a)
    (h4 : squareVocab.cls (pinNf s b c e) = 4) : PinNorm s b c e ∧ ¬ PinBoth s b c e := by
  rcases keepA h hn hm ht hts hsa with ⟨h1, h2, -⟩ | ⟨-, -, h1⟩
  · exact ⟨h1, h2⟩
  · exact norm_of_low h4 h1

private theorem stepB {a b c e t s : ℝ} (h : PinNorm a b c e)
    (hm : PinMoveB a b c e t) (ht : 0 ≤ t) (hts : t ≤ s) (hse : s < e)
    (h4 : squareVocab.cls (pinNf a b c s) = 4) : PinNorm a b c s ∧ ¬ PinBoth a b c s := by
  have hm' := hm
  rcases hm with rfl | ⟨⟨rfl, rfl⟩, -⟩
  · linarith
  rcases keepB h hm' ht hts hse with ⟨h1, h2, -⟩ | ⟨-, -, h1 | h1 | ⟨rfl, rfl⟩⟩
  · exact ⟨h1, h2⟩
  · exact norm_of_low h4 (Or.inl h1)
  · exact norm_of_low h4 (Or.inr h1)
  · have := low_square.1
    omega

private theorem both_turn {a b c e : ℝ} (h : ¬ PinBoth a b c e) : ¬ PinBoth c e a b :=
  fun h' => h ⟨h'.2, h'.1⟩

private theorem nf_step {a b c e : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e) {i : Fin 4}
    {p q : P} (hp : PinHeld (pinNf a b c e) i p) (hq : q ∈ segment ℝ (pinNf a b c e i) p)
    (h4 : squareVocab.cls (Function.update (pinNf a b c e) i q) = 4) :
    ∃ a' b' c' e', Function.update (pinNf a b c e) i q = pinNf a' b' c' e' ∧
      PinNorm a' b' c' e' ∧ ¬ PinBoth a' b' c' e' ∧ pinStep a b c e a' b' c' e' := by
  match i with
  | 0 =>
    obtain ⟨t, rfl, t0, t1, hm⟩ := (held0 h hn p).1 hp
    rw [nf0, seg_h t1] at hq
    obtain ⟨s, s0, s1, rfl⟩ := hq
    rw [nf_upd0] at h4 ⊢
    rcases s1.lt_or_eq with s1 | rfl
    · obtain ⟨h1, h2⟩ := stepA h hn hm t0 s0 s1 h4
      exact ⟨_, _, _, _, rfl, h1, h2, Or.inr (Or.inl ⟨⟨t, t0, s0, s1, hm⟩, rfl, rfl, rfl⟩)⟩
    · exact ⟨_, _, _, _, rfl, h, hn, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | 1 =>
    obtain ⟨t, rfl, t0, t1, hm⟩ := (held1 h hn p).1 hp
    rw [nf1] at hq
    obtain ⟨s, s0, s1, rfl⟩ := seg_1 t1 hq
    rw [nf_upd1] at h4 ⊢
    rcases s1.lt_or_eq with s1 | rfl
    · obtain ⟨h1, h2⟩ := stepB h.symm hm t0 s0 s1 ((cls_half _ _ _ _).symm.trans h4)
      exact ⟨_, _, _, _, rfl, h1.symm, both_turn h2,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨t, t0, s0, s1, hm⟩, rfl, rfl, rfl⟩)))⟩
    · exact ⟨_, _, _, _, rfl, h, hn, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | 2 =>
    obtain ⟨t, rfl, t0, t1, hm⟩ := (held2 h hn p).1 hp
    rw [nf2] at hq
    obtain ⟨s, s0, s1, rfl⟩ := seg_2 t1 hq
    rw [nf_upd2] at h4 ⊢
    rcases s1.lt_or_eq with s1 | rfl
    · obtain ⟨h1, h2⟩ := stepA h.symm (both_turn hn) hm t0 s0 s1
        ((cls_half _ _ _ _).symm.trans h4)
      exact ⟨_, _, _, _, rfl, h1.symm, both_turn h2,
        Or.inr (Or.inr (Or.inl ⟨⟨t, t0, s0, s1, hm⟩, rfl, rfl, rfl⟩))⟩
    · exact ⟨_, _, _, _, rfl, h, hn, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | 3 =>
    obtain ⟨t, rfl, t0, t1, hm⟩ := (held3 h hn p).1 hp
    rw [nf3, seg_v t1] at hq
    obtain ⟨s, s0, s1, rfl⟩ := hq
    rw [nf_upd3] at h4 ⊢
    rcases s1.lt_or_eq with s1 | rfl
    · obtain ⟨h1, h2⟩ := stepB h hm t0 s0 s1 h4
      exact ⟨_, _, _, _, rfl, h1, h2,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨t, t0, s0, s1, hm⟩, rfl, rfl, rfl⟩)))⟩
    · exact ⟨_, _, _, _, rfl, h, hn, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A run that stays in the Pinwheel class, in normal coordinates. -/
structure PinRun {act : Finset P → P} (r : MotionRun act) (T : ℕ) (τ : P → P)
    (ρ : Fin 4 ≃ Fin 4) (a b c e : ℕ → ℝ) : Prop where
  map : PinMap τ
  nf : ∀ n ≥ T, (fun j => τ (r.pos n (ρ j))) = pinNf (a n) (b n) (c n) (e n)
  norm : ∀ n ≥ T, PinNorm (a n) (b n) (c n) (e n)
  nb : ∀ n ≥ T, ¬ PinBoth (a n) (b n) (c n) (e n)
  step : ∀ n ≥ T, pinStep (a n) (b n) (c n) (e n) (a (n + 1)) (b (n + 1)) (c (n + 1)) (e (n + 1))

private theorem pin_coords {x : Config 4} (hx : Function.Injective x)
    (h4 : squareVocab.cls x = 4) : ∃ (τ : P → P) (ρ : Fin 4 ≃ Fin 4) (a b c e : ℝ), PinMap τ ∧
      (fun j => τ (x (ρ j))) = pinNf a b c e ∧ PinNorm a b c e ∧ ¬ PinBoth a b c e := by
  refine pin_reduce (Φ := fun x => ∃ (τ : P → P) (ρ : Fin 4 ≃ Fin 4) (a b c e : ℝ), PinMap τ ∧
    (fun j => τ (x (ρ j))) = pinNf a b c e ∧ PinNorm a b c e ∧ ¬ PinBoth a b c e) ?_ ?_ ?_ hx h4
  · rintro x σ ⟨τ, ρ, a, b, c, e, h1, h2, h3⟩
    exact ⟨τ, ρ.trans σ, a, b, c, e, h1, h2, h3⟩
  · rintro F o x - ⟨τ, ρ, a, b, c, e, h1, h2, h3⟩
    exact ⟨_, ρ, a, b, c, e, h1.comp (pinMap_frame F o), h2, h3⟩
  · intro a b c e h hn
    exact ⟨id, Equiv.refl _, a, b, c, e, ⟨Iff.rfl, Function.surjective_id, Iff.rfl, fun _ => rfl,
      fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, rfl, h, hn⟩

private theorem pinRun_exists {act : Finset P → P} {r : MotionRun act}
    (hinj : ∀ t, Function.Injective (r.pos t)) (hb : ∀ t, BookedTwo squareVocab (r.state t))
    {T : ℕ} (hT : ∀ t ≥ T, squareVocab.cls (r.pos t) = 4) :
    ∃ τ ρ a b c e, PinRun r T τ ρ a b c e := by
  obtain ⟨τ, ρ, a0, b0, c0, e0, hτ, f0, n0, m0⟩ := pin_coords (hinj T) (hT T le_rfl)
  have one : ∀ n ≥ T, ∀ a b c e, (fun j => τ (r.pos n (ρ j))) = pinNf a b c e →
      PinNorm a b c e → ¬ PinBoth a b c e → ∃ a' b' c' e',
        (fun j => τ (r.pos (n + 1) (ρ j))) = pinNf a' b' c' e' ∧ PinNorm a' b' c' e' ∧
          ¬ PinBoth a' b' c' e' ∧ pinStep a b c e a' b' c' e' := by
    intro n hn a b c e f hN hB
    rcases good_step hb n with g | ⟨j, p, q, hp, hq, g⟩
    · exact ⟨a, b, c, e, by rw [g]; exact f, hN, hB, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨i, rfl⟩ := ρ.surjective j
    have hp1 := (held_perm_iff ρ i p).2 (hp.pin (hT n hn))
    have hp2 := (hτ.held ((hinj n).comp ρ.injective) i p).2 hp1
    have hq2 := hτ.seg.2 hq
    have e1 : (fun j => τ (r.pos (n + 1) (ρ j))) =
        Function.update (pinNf a b c e) i (τ q) := by
      rw [← f, g]
      have := Tm_upd τ (r.pos n ∘ ρ) i q
      rw [relabel_upd] at this
      exact this.symm
    have h4 : squareVocab.cls (Function.update (pinNf a b c e) i (τ q)) = 4 := by
      rw [← e1]
      exact (hτ.cls (r.pos (n + 1) ∘ ρ)).trans ((cls_comp _ ρ).trans (hT _ (by omega)))
    rw [e1]
    refine nf_step hN hB (p := τ p) ?_ ?_ h4
    · rw [← f]; exact hp2
    · rw [← f]; exact hq2
  have inv : ∀ n ≥ T, ∃ a b c e, (fun j => τ (r.pos n (ρ j))) = pinNf a b c e ∧
      PinNorm a b c e ∧ ¬ PinBoth a b c e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨a0, b0, c0, e0, f0, n0, m0⟩
    | succ n hn ih =>
      obtain ⟨a, b, c, e, h1, h2, h3⟩ := ih
      obtain ⟨a', b', c', e', g1, g2, g3, -⟩ := one n hn a b c e h1 h2 h3
      exact ⟨a', b', c', e', g1, g2, g3⟩
  choose! a b c e h1 h2 h3 using inv
  refine ⟨τ, ρ, a, b, c, e, hτ, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨a', b', c', e', g1, -, -, g4⟩ := one n hn _ _ _ _ (h1 n hn) (h2 n hn) (h3 n hn)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := nf_eq (g1.symm.trans (h1 (n + 1) (by omega)))
  exact g4

/-! ### Waypoints in normal form -/

/-- The end of a way of robot `0` while `0` and `2` are not both at their targets. -/
private theorem way0 {a b c e t : ℝ} (h : PinNorm a b c e) (hn : ¬ PinBoth a b c e)
    (hf : ¬ (a = 0 ∧ c = 0)) (hw : PinwheelRule squareVocab (pinNf a b c e) 0 (pt t (-1))) :
    (2 ≤ e - b ∧ squareVocab.cls (pinNf t b c e) ≠ 4) ∨
    (|b - e| < 2 ∧ 2 ≤ c * (1 - e) ∧ squareVocab.cls (pinNf t b c e) ≠ 4) ∨
    (2 ≤ b - e ∨ |b - e| < 2 ∧ 2 ≤ a * (1 - b)) ∨
    (|b - e| < 2 ∧ c * (1 - e) < 2 ∧ ((¬ PinHex a b e ∧ (t = 0 ∨ PinHex t b e)) ∨
      (PinHex a b e ∧ c = 0 ∧ (t = 0 ∨ squareVocab.cls (pinNf t b c e) ≠ 4)) ∨
      (PinHex a b e ∧ c ≠ 0 ∧ t = a))) := by
  obtain ⟨t', ht', t0, ta, hm⟩ := rule0 h hn hw (right_mem_segment ℝ _ _)
  obtain rfl := (nfPt_inj.1 ht').1
  have own : ∀ {z}, z = a → pt t (-1) = pinNf a b c e 0 → t = z := fun hz h' =>
    (nfPt_inj.1 h').1.trans hz.symm
  have change : ∀ d, FirstChange squareVocab (pinNf a b c e) 0 d (pt t (-1)) →
      pt t (-1) = d ∨ squareVocab.cls (pinNf t b c e) ≠ 4 := by
    intro d hd
    refine hd.2.2.imp id fun h' => ?_
    rwa [nf_upd0, cls_four h hn] at h'
  have low : t < a → ¬ PinNorm t b c e → squareVocab.cls (pinNf t b c e) ≠ 4 := by
    intro hlt h' h4
    exact h' (stepA h hn hm t0 le_rfl hlt h4).1
  have b0 := h.b0
  have e0 := h.e0
  obtain ⟨-, ⟨f0, f2, -⟩ | ⟨-, ⟨hi, -⟩ | ⟨-, hr⟩⟩⟩ := hw
  · exact absurd ⟨(at0 h).1 f0, (at2 h).1 f2⟩ hf
  · exact absurd hi (by decide)
  have e02 : (0 : Fin 4) + 2 = 2 := rfl
  rw [e02] at hr
  rcases hr with ⟨d, hd, hw⟩ | ⟨-, hx, -⟩ | ⟨hb, hr⟩
  · refine Or.inl ⟨(ex_blocked0 h).1 ⟨d, hd⟩, ?_⟩
    rcases change d hw with rfl | h'
    · obtain ⟨s, -, -, h1, hs⟩ := (blocked0 h).1 hd
      obtain rfl := (nfPt_inj.1 h1).1
      refine low (lt_of_le_of_ne ta ?_) fun h' => ?_
      · rintro rfl
        linarith [h.k0]
      · linarith [h'.k0]
    · exact h'
  · exact Or.inr (Or.inr (Or.inl (Or.inl ((ex_blocked2 h).1 hx))))
  have n0 : e - b < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_blocked0 h).2 (not_lt.1 h')
    exact (hb p).1 hp
  have n2 : b - e < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_blocked2 h).2 (not_lt.1 h')
    exact (hb p).2 hp
  have hd := pinAbs_two.2 ⟨n0, n2⟩
  rcases hr with ⟨d, hd', hw⟩ | ⟨-, hx, -⟩ | ⟨hh, hr⟩
  · refine Or.inr (Or.inl ⟨hd, (ex_hindered0 h).1 ⟨d, hd'⟩, ?_⟩)
    rcases change d hw with rfl | h'
    · obtain ⟨s, -, -, h1, hs⟩ := (hindered0 h).1 hd'
      obtain rfl := (nfPt_inj.1 h1).1
      refine low (lt_of_le_of_ne ta ?_) fun h' => ?_
      · rintro rfl
        linarith [h.k3]
      · linarith [h'.k3]
    · exact h'
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hd, (ex_hindered2 h).1 hx⟩)))
  have m0 : c * (1 - e) < 2 := by
    by_contra h'
    obtain ⟨p, hp⟩ := (ex_hindered0 h).2 (not_lt.1 h')
    exact (hh p).1 hp
  refine Or.inr (Or.inr (Or.inr ⟨hd, m0, ?_⟩))
  rcases hr with ⟨hx, -, -, hw⟩ | ⟨hx, hc, hw⟩ | ⟨hx, hc, hw⟩
  · refine Or.inl ⟨fun h' => hx ((hexp0 a b c e a).2 h'), ?_⟩
    rw [nf_target h] at hw
    exact hw.imp (fun h' => (nfPt_inj.1 h').1) (hexp0 a b c e t).1
  · refine Or.inr (Or.inl ⟨(hexp0 a b c e a).1 hx, (at2 h).1 hc, ?_⟩)
    have := change _ hw
    rw [nf_target h] at this
    exact this.imp (fun h' => (nfPt_inj.1 h').1) id
  · exact Or.inr (Or.inr ⟨(hexp0 a b c e a).1 hx, fun h' => hc ((at2 h).2 h'), own rfl hw⟩)

/-- The end of a way of robot `3` when `0` and `2` are at their targets. -/
private theorem way3 {b e t : ℝ} (h : PinNorm 0 b 0 e) (hn : ¬ PinBoth 0 b 0 e)
    (hw : PinwheelRule squareVocab (pinNf 0 b 0 e) 3 (pt (-1) (-t))) :
    ((e = 0 ∨ PinHex 0 e b) ∧ t = e) ∨
    (e ≠ 0 ∧ ¬ PinHex 0 e b ∧ (t = pinStop b e ∨ PinBoth 0 b 0 t)) := by
  obtain ⟨-, ⟨-, -, ⟨hc, hw⟩ | ⟨hc, hw⟩⟩ | ⟨hf, -⟩⟩ := hw
  · have ht : -t = -e := (nfPt_inj.1 hw).2
    refine Or.inl ⟨?_, by linarith⟩
    rcases hc with hc | hc | hc | hc
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact Or.inl ((at3 h).1 hc)
    · by_cases he : e = 0
      · exact Or.inl he
      · exact Or.inr ((wait3 (lt_of_le_of_ne h.e0 (Ne.symm he))).1 hc)
  · simp only [not_or] at hc
    obtain ⟨-, -, c3, cx⟩ := hc
    rw [at3 h] at c3
    rw [wait3 (lt_of_le_of_ne h.e0 (Ne.symm c3))] at cx
    refine Or.inr ⟨c3, cx, ?_⟩
    rw [show (3 : Fin 4) + 2 = 1 from rfl, halfway3 h c3] at hw
    obtain ⟨hw1, -, hw3⟩ := hw
    rw [nf3, seg_v (stop_range h).2] at hw1
    obtain ⟨v, v1, v2, hv⟩ := hw1
    have : -t = -v := (nfPt_inj.1 hv).2
    obtain rfl : t = v := by linarith
    rcases v1.lt_or_eq with v1 | v1
    · right
      rcases hw3 with hw3 | hw3
      · have : -t = -pinStop b e := (nfPt_inj.1 hw3).2
        linarith
      · rw [nf_upd3, cls_four h hn, ne_eq, cls_iff (stop_facts h v1 v2), not_not] at hw3
        exact hw3
    · exact Or.inl v1.symm
  · exact absurd ⟨(at0 h).2 rfl, (at2 h).2 rfl⟩ hf

/-- If the target of robot `0` is in the hexagon, then also for a farther robot `3`. -/
private theorem hex_grow {b e t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hte : t ≤ e) (hd : e - b < 2)
    (h : PinHex 0 b t) : PinHex 0 b e := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  obtain ⟨h1, h2, h3⟩ := h
  unfold PinHex
  rw [abs_of_nonneg (by linarith)] at h1 h2 h3 ⊢
  have m : ∀ x y : ℝ, x ≤ y → thinSin * x ≤ thinSin * y :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (by linarith)
  have k : thinCos * (2 - e + b + 0 * (b + e)) =
      thinCos * (2 - t + b + 0 * (b + t)) - thinCos * (e - t) := by ring
  have k' : 0 ≤ thinCos * (e - t) := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have := m (4 + (b + t) ^ 2) (4 + (b + e) ^ 2) (by nlinarith)
    linarith
  · have := m (2 - 2 * 0 + (b + t) * (1 + b)) (2 - 2 * 0 + (b + e) * (1 + b)) (by nlinarith)
    linarith
  · have q : thinSin * (2 + 2 * 0 + (b + e) * (e - 1)) = thinSin * (2 + 2 * 0 + (b + t) * (t - 1)) +
        thinSin * ((e - t) * (e + t + b)) - thinSin * (e - t) := by ring
    have q1 : 0 ≤ thinSin * ((e - t) * (e + t + b)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have q2 : thinSin * (e - t) ≤ thinCos * (e - t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

private theorem not_hex_zero {e : ℝ} (he : 0 ≤ e) : ¬ PinHex 0 e 0 := by
  obtain ⟨c1, -, s1, s2⟩ := cs_bounds
  rintro ⟨-, -, h⟩
  rw [abs_of_nonneg (by linarith)] at h
  nlinarith

private theorem hex_close {b e : ℝ} (he : 0 ≤ e) (hb : 2 < b) (h1 : b - e < 2)
    (h2 : e - b + 2 < 1 / 5) : PinHex 0 e b := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  unfold PinHex
  rw [abs_of_nonneg (by linarith)]
  have m : ∀ x : ℝ, 2 ≤ x → 0.2 ≤ thinSin * x := fun x hx => by nlinarith
  have k : thinCos * (2 - b + e + 0 * (e + b)) ≤ 0.05 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · linarith [m (4 + (e + b) ^ 2) (by nlinarith)]
  · linarith [m (2 - 2 * 0 + (e + b) * (1 + e)) (by nlinarith)]
  · linarith [m (2 + 2 * 0 + (e + b) * (b - 1)) (by nlinarith)]

section Stages

variable {act : Finset P → P} {r : MotionRun act} {T : ℕ} {τ : P → P} {ρ : Fin 4 ≃ Fin 4}
  {a b c e : ℕ → ℝ}

private theorem PinRun.swap (R : PinRun r T τ ρ a b c e) :
    PinRun r T (fun p => pinHalf (τ p)) ((Equiv.addRight (2 : Fin 4)).trans ρ) c e a b where
  map := half_map.comp R.map
  nf n hn := by
    funext j
    have := congrFun (R.nf n hn) (j + 2)
    change pinHalf (τ (r.pos n (ρ (j + 2)))) = _
    rw [show τ (r.pos n (ρ (j + 2))) = _ from this, half_nf]
    congr 1
    exact (by decide : ∀ j : Fin 4, j + 2 + 2 = j) j
  norm n hn := (R.norm n hn).symm
  nb n hn := both_turn (R.nb n hn)
  step n hn := step_turn (R.step n hn)

private theorem PinRun.late (R : PinRun r T τ ρ a b c e) {N : ℕ} (hN : T ≤ N) :
    PinRun r N τ ρ a b c e where
  map := R.map
  nf n hn := R.nf n (hN.trans hn)
  norm n hn := R.norm n (hN.trans hn)
  nb n hn := R.nb n (hN.trans hn)
  step n hn := R.step n (hN.trans hn)

private theorem PinRun.cls (R : PinRun r T τ ρ a b c e) {n : ℕ} (hn : T ≤ n) :
    squareVocab.cls (pinNf (a n) (b n) (c n) (e n)) = 4 := cls_four (R.norm n hn) (R.nb n hn)

private theorem PinRun.at (R : PinRun r T τ ρ a b c e) {n : ℕ} (hn : T ≤ n) (i : Fin 4) :
    τ (r.pos n (ρ i)) = pinNf (a n) (b n) (c n) (e n) i := congrFun (R.nf n hn) i

private theorem PinRun.anti (R : PinRun r T τ ρ a b c e) {m : ℕ} (hm : T ≤ m) :
    ∀ n ≥ m, a n ≤ a m ∧ b n ≤ b m ∧ c n ≤ c m ∧ e n ≤ e m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ n hn ih =>
    obtain ⟨h1, h2, h3, h4⟩ := step_le (R.step n (hm.trans hn))
    exact ⟨h1.trans ih.1, h2.trans ih.2.1, h3.trans ih.2.2.1, h4.trans ih.2.2.2⟩

private theorem PinRun.rule (R : PinRun r T τ ρ a b c e) (hinj : ∀ t, Function.Injective (r.pos t))
    {n : ℕ} (hn : T ≤ n) {i : Fin 4} {w : P} (hw : Way squareVocab (r.pos n) (ρ i) w) :
    PinwheelRule squareVocab (pinNf (a n) (b n) (c n) (e n)) i (τ w) := by
  have h1 := (R.map.way ((hinj n).comp ρ.injective) i w).2 (way_down ρ hw)
  have h2 : (fun j => τ ((r.pos n ∘ ρ) j)) = _ := R.nf n hn
  rw [h2] at h1
  exact way_nf (R.norm n hn) (R.cls hn) h1

/-- The end of an exact cycle is a waypoint, in normal form. -/
private theorem PinRun.arrive (R : PinRun r T τ ρ a b c e)
    (hinj : ∀ t, Function.Injective (r.pos t)) {σ u : ℕ} {i : Fin 4} {w : P} (hσ : T ≤ σ)
    (cy : InCycle r (ρ i) σ u w w) (hu : r.pos (u + 1) (ρ i) = w) :
    PinwheelRule squareVocab (pinNf (a σ) (b σ) (c σ) (e σ)) i
      (pinNf (a (u + 1)) (b (u + 1)) (c (u + 1)) (e (u + 1)) i) := by
  have := cy.lt
  rw [← R.at (n := u + 1) (by omega) i, hu]
  exact R.rule hinj hσ cy.way

/-- The cycles of robot `i` that begin after `T` end at their waypoints. -/
def PinExact (r : MotionRun act) (T : ℕ) (i : Fin 4) : Prop :=
  ∀ σ ≥ T, ∀ u w p, InCycle r i σ u w p → r.pos (u + 1) i = p → p = w

private theorem PinExact.late {i : Fin 4} (h : PinExact r T i) {N : ℕ} (hN : T ≤ N) :
    PinExact r N i :=
  fun σ hσ => h σ (hN.trans hσ)

/-! ### Stage I: `0` and `2` are on their way -/

/-- While `0` and `2` are not both at their targets, `1` and `3` rest. -/
private theorem PinRun.rest (R : PinRun r T τ ρ a b c e)
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) {m : ℕ} (hm : T ≤ m) :
    ∀ n ≥ m, b n = b m ∧ e n = e m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n hn ih =>
    have hn' : T ≤ n := hm.trans hn
    rcases R.step n hn' with ⟨-, h2, -, h4⟩ | ⟨-, h2, -, h4⟩ | ⟨-, -, h2, h4⟩ |
      ⟨⟨t, -, h5, h6, hM⟩, -⟩ | ⟨⟨t, -, h5, h6, hM⟩, -⟩
    · rw [h2, h4]; exact ih
    · rw [h2, h4]; exact ih
    · rw [h2, h4]; exact ih
    · rcases hM with hM | ⟨hM, -⟩
      · linarith
      · exact absurd hM (hI n hn')
    · rcases hM with hM | ⟨hM, -⟩
      · linarith
      · exact absurd hM.symm (hI n hn')

/-- Robot `0` is blocked or hindered. -/
def PinStuck (b c e : ℝ) : Prop := 2 ≤ e - b ∨ |b - e| < 2 ∧ 2 ≤ c * (1 - e)

private theorem not_stuck_both {a b c e : ℝ} (h : PinNorm a b c e) (h1 : PinStuck b c e) :
    ¬ PinStuck e a b := by
  have a0 := h.a0
  have b0 := h.b0
  have c0 := h.c0
  have e0 := h.e0
  have lt := h.lt
  rintro h2
  rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩
  · linarith
  · linarith [(pinAbs_two.1 h2).2]
  · linarith [(pinAbs_two.1 h1).2]
  · have e1 : e < 1 := by
      by_contra h
      nlinarith [mul_nonneg c0 (sub_nonneg.2 (not_lt.1 h))]
    have b1 : b < 1 := by
      by_contra h
      nlinarith [mul_nonneg a0 (sub_nonneg.2 (not_lt.1 h))]
    nlinarith [mul_nonneg c0 e0, mul_nonneg a0 b0]

/-- While robot `0` is blocked or hindered, robot `2` rests. -/
private theorem PinRun.stuck (R : PinRun r T τ ρ a b c e)
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) {m : ℕ} (hm : T ≤ m)
    (hs : PinStuck (b m) (c m) (e m)) :
    ∀ n ≥ m, c n = c m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : T ≤ n := hm.trans hn
    have hs' : PinStuck (b n) (c n) (e n) := by
      obtain ⟨h1, h2⟩ := R.rest hI hm n hn
      rw [h1, h2, ih]; exact hs
    have hn2 := not_stuck_both (R.norm n hn') hs'
    rcases R.step n hn' with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨⟨t, -, h5, h6, hM⟩, -⟩ |
      ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · rw [h, ih]
    · rw [h, ih]
    · exfalso
      rcases hM with hM | ⟨hM, -⟩ | ⟨hM, hM', -⟩ | ⟨hM, -, hM', -⟩
      · linarith
      · exact hn2 (Or.inl hM)
      · exact hn2 (Or.inr ⟨hM, hM'⟩)
      · rcases hs' with q | ⟨-, q⟩
        · linarith [(pinAbs_two.1 hM).2]
        · linarith
    · rw [h, ih]
    · rw [h, ih]

variable (hg : ∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
  Way squareVocab x i (worldTarget act F x i)) (hinj : ∀ t, Function.Injective (r.pos t))
  (hf : r.Fair)
include hg hinj hf

/-- An exact cycle after a given time. -/
private theorem PinExact.cycle {i : Fin 4} (h : PinExact r T i) {N : ℕ} (hN : T ≤ N) :
    ∃ σ ≥ N, ∃ u w, InCycle r i σ u w w ∧ r.pos (u + 1) i = w := by
  obtain ⟨σ, hσ, u, w, p, h1, h2⟩ := whole_cycle hg hinj hf i N
  obtain rfl : w = p := (h σ (hN.trans hσ) u w p h1 h2).symm
  exact ⟨σ, hσ, u, w, h1, h2⟩

private theorem PinRun.exact0 (R : PinRun r T τ ρ a b c e) : ∃ U ≥ T, PinExact r U (ρ 0) := by
  obtain ⟨A, hA⟩ := R.map.surj (pt 0 (-1))
  obtain ⟨U, hU, h⟩ := exact_to hg hinj hf (i := ρ 0) (T := T) A (by
    intro σ hσ w hw
    obtain ⟨t, h1, h2, h3, -⟩ := rule0 (R.norm σ hσ) (R.nb σ hσ) (R.rule hinj hσ hw)
      (right_mem_segment ℝ _ _)
    rw [← R.map.seg, hA, R.at hσ, h1, nf0, seg_h (R.norm σ hσ).a0]
    exact ⟨t, h2, h3, rfl⟩)
  exact ⟨U, hU, h⟩

private theorem PinRun.exact3 (R : PinRun r T τ ρ a b c e) : ∃ U ≥ T, PinExact r U (ρ 3) := by
  obtain ⟨A, hA⟩ := R.map.surj (pt (-1) (-0))
  obtain ⟨U, hU, h⟩ := exact_to hg hinj hf (i := ρ 3) (T := T) A (by
    intro σ hσ w hw
    obtain ⟨t, h1, h2, h3, -⟩ := rule3 (R.norm σ hσ) (R.nb σ hσ) (R.rule hinj hσ hw)
      (right_mem_segment ℝ _ _)
    rw [← R.map.seg, hA, R.at hσ, h1, nf3, seg_v (R.norm σ hσ).e0]
    exact ⟨t, h2, h3, rfl⟩)
  exact ⟨U, hU, h⟩

private theorem PinRun.not_stuck (R : PinRun r T τ ρ a b c e) (hx : PinExact r T (ρ 0))
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) : ∀ n ≥ T, ¬ PinStuck (b n) (c n) (e n) := by
  intro n hn hs
  obtain ⟨σ, hσ, u, w, cy, hu⟩ := hx.cycle hg hinj hf hn
  have hl := cy.lt
  have hσT : T ≤ σ := hn.trans hσ
  have hs' : PinStuck (b σ) (c σ) (e σ) := by
    obtain ⟨h1, h2⟩ := R.rest hI hn σ hσ
    rw [h1, h2, R.stuck hI hn hs σ hσ]; exact hs
  have h4 := R.cls (n := u + 1) (by omega)
  obtain ⟨h1, h2⟩ := R.rest hI hσT (u + 1) (by omega)
  rw [h1, h2, R.stuck hI hσT hs' (u + 1) (by omega)] at h4
  have hn2 := not_stuck_both (R.norm σ hσT) hs'
  rcases way0 (R.norm σ hσT) (R.nb σ hσT) (hI σ hσT) (R.arrive hinj hσT cy hu) with
    ⟨-, h⟩ | ⟨-, -, h⟩ | h | ⟨h, h', -⟩
  · exact h h4
  · exact h h4
  · exact hn2 (h.imp id fun h => ⟨by rw [abs_sub_comm]; exact h.1, h.2⟩)
  · rcases hs' with q | ⟨-, q⟩
    · linarith [(pinAbs_two.1 h).1]
    · linarith

omit hg hf in
/-- With both robots `0` and `2` free, a cycle of robot `0` brings it into the hexagon, or it
waits there. -/
private theorem PinRun.hex_cycle (R : PinRun r T τ ρ a b c e)
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) (hs : ∀ n ≥ T, ¬ PinStuck (b n) (c n) (e n))
    (hs' : ∀ n ≥ T, ¬ PinStuck (e n) (a n) (b n)) {σ u : ℕ} {w : P} (hσ : T ≤ σ)
    (cy : InCycle r (ρ 0) σ u w w) (hu : r.pos (u + 1) (ρ 0) = w) :
    (¬ PinHex (a σ) (b σ) (e σ) ∧ (a (u + 1) = 0 ∨ PinHex (a (u + 1)) (b σ) (e σ))) ∨
      (PinHex (a σ) (b σ) (e σ) ∧ c σ ≠ 0 ∧ a (u + 1) = a σ) := by
  have hl := cy.lt
  have h4 := R.cls (n := u + 1) (by omega)
  obtain ⟨h1, h2⟩ := R.rest hI hσ (u + 1) (by omega)
  rw [h1, h2] at h4
  rcases way0 (R.norm σ hσ) (R.nb σ hσ) (hI σ hσ) (R.arrive hinj hσ cy hu) with
    ⟨h, -⟩ | ⟨h, h', -⟩ | h | ⟨-, -, h | ⟨-, hc, h⟩ | h⟩
  · exact absurd (Or.inl h) (hs σ hσ)
  · exact absurd (Or.inr ⟨h, h'⟩) (hs σ hσ)
  · exact absurd (h.imp id fun h => ⟨by rw [abs_sub_comm]; exact h.1, h.2⟩) (hs' σ hσ)
  · exact Or.inl h
  · exfalso
    have hc' : c (u + 1) = 0 := le_antisymm
      (hc ▸ (R.anti hσ (u + 1) (by omega)).2.2.1) (R.norm (u + 1) (by omega)).c0
    rcases h with h | h
    · exact hI (u + 1) (by omega) ⟨h, hc'⟩
    · rw [hc'] at h4
      rw [hc] at h
      exact h h4
  · exact Or.inr h

/-- Robot `2` does not arrive while robot `0` is still on its way. -/
private theorem PinRun.not_alone (R : PinRun r T τ ρ a b c e) (hx : PinExact r T (ρ 0))
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) (hs : ∀ n ≥ T, ¬ PinStuck (b n) (c n) (e n))
    (hs' : ∀ n ≥ T, ¬ PinStuck (e n) (a n) (b n)) : ∀ n ≥ T, c n ≠ 0 := by
  intro n hn hc
  have hc' : ∀ m ≥ n, c m = 0 := fun m hm => le_antisymm (hc ▸ (R.anti hn m hm).2.2.1)
    (R.norm m (by omega)).c0
  have ha : ∀ m ≥ n, a m ≠ 0 := fun m hm h => hI m (by omega) ⟨h, hc' m hm⟩
  obtain ⟨σ, hσ, u, w, cy, hu⟩ := hx.cycle hg hinj hf hn
  have hl := cy.lt
  obtain ⟨σ', hσ', u', w', cy', hu'⟩ := hx.cycle hg hinj hf (N := u + 1) (by omega)
  have hl' := cy'.lt
  have k1 := R.rest hI hn σ (by omega)
  have k2 := R.rest hI hn σ' (by omega)
  rcases R.hex_cycle hinj hI hs hs' (by omega) cy hu with ⟨-, h⟩ | ⟨-, h, -⟩
  swap
  · exact h (hc' σ (by omega))
  rcases R.hex_cycle hinj hI hs hs' (by omega) cy' hu' with ⟨g, h'⟩ | ⟨-, h', -⟩
  swap
  · exact h' (hc' σ' (by omega))
  have h := h.resolve_left (ha _ (by omega))
  have h' := h'.resolve_left (ha _ (by omega))
  rw [k1.1, k1.2] at h
  rw [k2.1, k2.2] at h' g
  exact g (hex_convex h' h (R.anti (m := σ') (by omega) (u' + 1) (by omega)).1
    (R.anti (m := u + 1) (by omega) σ' (by omega)).1)

/-- Robot `0` comes into the hexagon and waits there. -/
private theorem PinRun.enters (R : PinRun r T τ ρ a b c e) (hx : PinExact r T (ρ 0))
    (hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0)) (hs : ∀ n ≥ T, ¬ PinStuck (b n) (c n) (e n))
    (hs' : ∀ n ≥ T, ¬ PinStuck (e n) (a n) (b n)) (ha : ∀ n ≥ T, a n ≠ 0) (hc : ∀ n ≥ T, c n ≠ 0) :
    ∃ N ≥ T, ∀ n ≥ N, PinHex (a n) (b n) (e n) := by
  obtain ⟨σ, hσ, u, w, cy, hu⟩ := hx.cycle hg hinj hf le_rfl
  have hl := cy.lt
  have k1 := R.rest hI hσ (u + 1) (by omega)
  refine ⟨u + 1, by omega, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    rw [k1.1, k1.2]
    rcases R.hex_cycle hinj hI hs hs' hσ cy hu with ⟨-, h⟩ | ⟨h, -, h'⟩
    · exact h.resolve_left (ha _ (by omega))
    · rw [h']; exact h
  | succ n hn ih =>
    have hn' : T ≤ n := by omega
    obtain ⟨h1, h2⟩ := R.rest hI hn' (n + 1) (by omega)
    rw [h1, h2]
    rcases R.step n hn' with ⟨h, -⟩ | ⟨⟨t, -, h5, h6, hM⟩, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h]; exact ih
    · exfalso
      rcases hM with hM | ⟨hM, -⟩ | ⟨hM, hM', -⟩ | ⟨-, -, -, hM | ⟨-, hM⟩⟩
      · linarith
      · exact hs n hn' (Or.inl hM)
      · exact hs n hn' (Or.inr ⟨hM, hM'⟩)
      · exact hM (a n) (by linarith) le_rfl ih
      · exact hc n hn' hM
    · rw [h]; exact ih
    · rw [h]; exact ih
    · rw [h]; exact ih

/-- Stage I ends. -/
private theorem PinRun.stage_one (R : PinRun r T τ ρ a b c e) :
    ∃ n ≥ T, a n = 0 ∧ c n = 0 := by
  by_contra hcon
  push Not at hcon
  have hI : ∀ n ≥ T, ¬ (a n = 0 ∧ c n = 0) := fun n hn h => hcon n hn h.1 h.2
  obtain ⟨U, hU, x0⟩ := R.exact0 hg hinj hf
  obtain ⟨U', hU', x2⟩ := R.swap.exact0 hg hinj hf
  have hV : T ≤ max U U' := by omega
  have x0 := x0.late (N := max U U') (by omega)
  have x2 := x2.late (N := max U U') (by omega)
  have R := R.late hV
  have hI := fun n (hn : n ≥ max U U') => hI n (hV.trans hn)
  have hI' := fun n (hn : n ≥ max U U') (h : c n = 0 ∧ a n = 0) => hI n hn h.symm
  have hs := R.not_stuck hg hinj hf x0 hI
  have hs' := R.swap.not_stuck hg hinj hf x2 hI'
  have hc := R.not_alone hg hinj hf x0 hI hs hs'
  have ha := R.swap.not_alone hg hinj hf x2 hI' hs' hs
  obtain ⟨N, hN, h1⟩ := R.enters hg hinj hf x0 hI hs hs' ha hc
  obtain ⟨N', hN', h2⟩ := R.swap.enters hg hinj hf x2 hI' hs' hs hc ha
  exact R.nb (max N N') (by omega) ⟨h1 _ (by omega), h2 _ (by omega)⟩

/-! ### Stage II: `0` and `2` are at their targets -/

omit hg hf in
/-- A cycle of robot `3`: it waits, or it ends at the booked point. -/
private theorem PinRun.cycle3 (R : PinRun r T τ ρ a b c e) (h0 : ∀ n ≥ T, a n = 0 ∧ c n = 0)
    {σ u : ℕ} {w : P} (hσ : T ≤ σ) (cy : InCycle r (ρ 3) σ u w w)
    (hu : r.pos (u + 1) (ρ 3) = w) :
    ((e σ = 0 ∨ PinHex 0 (e σ) (b σ)) ∧ e (u + 1) = e σ) ∨
      (e σ ≠ 0 ∧ ¬ PinHex 0 (e σ) (b σ) ∧ e (u + 1) = pinStop (b σ) (e σ)) := by
  have hl := cy.lt
  have nn : ∀ n ≥ T, PinNorm 0 (b n) 0 (e n) ∧ ¬ PinBoth 0 (b n) 0 (e n) := by
    intro n hn
    have h1 := R.norm n hn
    have h2 := R.nb n hn
    rw [(h0 n hn).1, (h0 n hn).2] at h1 h2
    exact ⟨h1, h2⟩
  have hw := R.arrive hinj hσ cy hu
  rw [(h0 σ hσ).1, (h0 σ hσ).2, nf3] at hw
  rcases way3 (nn σ hσ).1 (nn σ hσ).2 hw with h | ⟨h1, h2, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h⟩
  exfalso
  -- robot `1` waits during the cycle
  have key : ∀ n ≥ σ, n ≤ u + 1 → b n = b σ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n hn ih =>
      intro hnu
      have hn' : T ≤ n := by omega
      have ih := ih (by omega)
      have hle : e (u + 1) ≤ e n := (R.anti hn' (u + 1) (by omega)).2.2.2
      rcases R.step n hn' with ⟨-, h', -⟩ | ⟨-, h', -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ |
        ⟨⟨t, t0, h5, h6, hM⟩, -⟩
      · rw [h', ih]
      · rw [h', ih]
      · rw [h', ih]
      · rw [h', ih]
      · exfalso
        obtain ⟨q1, q2⟩ := nn n hn'
        have e0 := (R.norm (u + 1) (by omega)).e0
        rw [← ih] at h
        rcases hM with hM | ⟨-, ⟨hM, -⟩ | hM⟩
        · linarith
        · exact hM (hex_grow q1.b0 e0 hle (by linarith [q1.k0]) h.1)
        · exact (hM (e (u + 1)) (b n) e0 hle (by linarith) le_rfl).2 (both_swap.1 h)
  have h3 := (nn (u + 1) (by omega)).2
  rw [key (u + 1) (by omega) le_rfl] at h3
  exact h3 h

private theorem PinRun.pos1 (R : PinRun r T τ ρ a b c e) (h0 : ∀ n ≥ T, a n = 0 ∧ c n = 0)
    (hx : PinExact r T (ρ 3)) : ∀ n ≥ T, b n ≠ 0 := by
  intro n hn hb
  have hb' : ∀ m ≥ n, b m = 0 := fun m hm => le_antisymm (hb ▸ (R.anti hn m hm).2.1)
    (R.norm m (by omega)).b0
  have he : ∀ m ≥ n, 0 < e m := fun m hm => by
    have h1 := (R.norm m (by omega)).lt
    rw [hb' m hm, (h0 m (by omega)).1, (h0 m (by omega)).2] at h1
    linarith
  obtain ⟨σ, hσ, u, w, cy, hu⟩ := hx.cycle hg hinj hf hn
  have hl := cy.lt
  rcases R.cycle3 hinj h0 (by omega) cy hu with ⟨h | h, -⟩ | ⟨-, -, h⟩
  · exact (he σ hσ).ne' h
  · rw [hb' σ hσ] at h
    exact not_hex_zero (he σ hσ).le h
  · rw [hb' σ hσ] at h
    unfold pinStop at h
    rw [ite_eq_right (by norm_num)] at h
    exact (he (u + 1) (by omega)).ne' h

/-- After some time robot `3` only waits. -/
private theorem PinRun.waits3 (R : PinRun r T τ ρ a b c e) (h0 : ∀ n ≥ T, a n = 0 ∧ c n = 0)
    (hx : PinExact r T (ρ 3)) (he : ∀ n ≥ T, e n ≠ 0) :
    ∃ N ≥ T, (∀ n ≥ N, e n = e N) ∧ ∀ M ≥ N, ∃ n ≥ M, PinHex 0 (e n) (b n) := by
  obtain ⟨N, hN, hd⟩ := small_drop (f := fun n => 10 * e (max T n)) (T := T)
    (fun n => mul_nonneg (by norm_num) (R.norm _ (by omega)).e0) (fun n hn => by
      have := (R.anti hn (n + 1) (by omega)).2.2.2
      simp only [max_eq_right hn, max_eq_right (show T ≤ n + 1 by omega)]
      linarith)
  have wait : ∀ σ ≥ N, ∀ u w p, InCycle r (ρ 3) σ u w p → r.pos (u + 1) (ρ 3) = p →
      PinHex 0 (e σ) (b σ) ∧ e (u + 1) = e σ := by
    intro σ hσ u w p cy hu
    have hl := cy.lt
    have hσT : T ≤ σ := hN.trans hσ
    obtain rfl : w = p := (hx σ hσT u w p cy hu).symm
    rcases R.cycle3 hinj h0 hσT cy hu with ⟨h | h, h'⟩ | ⟨-, h, h'⟩
    · exact absurd h (he σ hσT)
    · exact ⟨h, h'⟩
    · exfalso
      unfold pinStop at h'
      split_ifs at h' with hb
      · have h1 := (hd σ hσ (u + 1) (by omega)).2
        simp only [max_eq_right hσT, max_eq_right (show T ≤ u + 1 by omega)] at h1
        have h2 := R.norm σ hσT
        have k2 := h2.k2
        rw [(h0 σ hσT).2] at k2
        exact h (hex_close h2.e0 hb (by linarith) (by linarith))
      · exact he (u + 1) (by omega) h'
  obtain ⟨U, hU, h1⟩ := frozen hg hinj hf (i := ρ 3) (T := N) (by
    intro σ hσ u w p cy hu
    have hl := cy.lt
    have h1 := (wait σ hσ u w p cy hu).2
    refine R.map.inj.1 ?_
    rw [← hu, R.at (by omega), R.at (by omega), nf3, nf3, h1])
  have h2 : ∀ n ≥ U, e n = e U := by
    intro n hn
    have := congrArg τ (h1 n hn)
    rw [R.at (by omega), R.at (by omega), nf3, nf3] at this
    have : -e n = -e U := (nfPt_inj.1 this).2
    linarith
  refine ⟨U, by omega, h2, fun M hM => ?_⟩
  obtain ⟨σ, hσ, u, w, p, cy, hu⟩ := whole_cycle hg hinj hf (ρ 3) M
  exact ⟨σ, hσ, (wait σ (by omega) u w p cy hu).1⟩

/-- Stage II ends. -/
private theorem PinRun.stage_two (R : PinRun r T τ ρ a b c e)
    (h0 : ∀ n ≥ T, a n = 0 ∧ c n = 0) : False := by
  obtain ⟨U, hU, x3⟩ := R.exact3 hg hinj hf
  obtain ⟨U', hU', x1⟩ := R.swap.exact3 hg hinj hf
  have hV : T ≤ max U U' := by omega
  have x3 := x3.late (N := max U U') (by omega)
  have x1 := x1.late (N := max U U') (by omega)
  have R := R.late hV
  have h0 := fun n (hn : n ≥ max U U') => h0 n (hV.trans hn)
  have h0' := fun n (hn : n ≥ max U U') => (h0 n hn).symm
  have hb := R.pos1 hg hinj hf h0 x3
  have he := R.swap.pos1 hg hinj hf h0' x1
  obtain ⟨N, hN, h1, h2⟩ := R.waits3 hg hinj hf h0 x3 he
  obtain ⟨N', hN', h3, h4⟩ := R.swap.waits3 hg hinj hf h0' x1 hb
  obtain ⟨n, hn, g⟩ := h2 (max N N') (by omega)
  obtain ⟨m, hm, g'⟩ := h4 (max N N') (by omega)
  rw [h1 m (by omega), h3 m (by omega), ← h1 n (by omega), ← h3 n (by omega)] at g'
  have := R.nb n (by omega)
  rw [(h0 n (by omega)).1, (h0 n (by omega)).2] at this
  exact this ⟨g', g⟩

end Stages

end Pinwheel

/-- No fair run stays in the Pinwheel class for ever. -/
theorem squareVocab_noStall_four : NoStallAt squareVocab 4 := by
  rintro act r ⟨hg, hinj, hb⟩ hf T hT
  obtain ⟨τ, ρ, a, b, c, e, R⟩ := pinRun_exists hinj hb hT
  obtain ⟨n, hn, h1, h2⟩ := R.stage_one hg hinj hf
  refine (R.late hn).stage_two hg hinj hf fun m hm => ?_
  have h3 := R.anti hn m hm
  have h4 := R.norm m (hn.trans hm)
  exact ⟨le_antisymm (h1 ▸ h3.1) h4.a0, le_antisymm (h2 ▸ h3.2.2.1) h4.c0⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
