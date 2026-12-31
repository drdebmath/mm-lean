module

public import MobilityMatters.Survey.Separation.Async.SevenLowLooks
public import MobilityMatters.Survey.Separation.Async.SevenLateLooks
public import MobilityMatters.Survey.Separation.Async.SevenEvenClimb

@[expose] public section

/-!
# Seventh revision for `separation/async`: what a repeated lowering costs, and `Span` with free constants

Hub task 7200.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The question of the task, 'can a run repeat the lowering of task 7190 for ever', is NOT decided here.**  No endless drift
was found for even `n`.  Proved is what each lowering costs, and that `Span` with some constants needs a lower bound for the
followers' targets only.

`κ` is the number of colours; heights are in grid units.

| source | Lean | status |
|---|---|---|
| ours, S2 of task 7113 with free constants: no target is more than `C₁ κ + C₂` below the start before the first clean state | `SevenDrift.SpanWide C₁ C₂` | STATED ONLY, OPEN for large constants |
| with the constants `3, 3` this is `Span`, which is false | `SevenDrift.spanWide_three`, `SevenDrift.not_spanWide_three` | PROVED, no hypothesis (by `SevenLowLooks.not_span`) |
| ours, S5 of task 7113 with free constants | `SevenDrift.RowOverWide C₁ C₂` | STATED ONLY, OPEN for large constants; `rowOverWide_three`: with `3, 3` it is `RowOver`, false by `SevenRowInside.not_rowOver` (not imported here) |
| the followers' half: before the first clean state and the first complete break no follower's target is more than `C₁ κ + C₂` below the start | `SevenDrift.LowWide C₁ C₂` | STATED ONLY, OPEN for large constants |
| `SpanWide` holds for some constants if and only if `LowWide` does | `SevenDrift.spanWide_of`, `SevenDrift.spanWide_iff` | PROVED, no hypothesis (with `highLooks` and `trueBreaks`) |
| the same for one run | `SevenDrift.span_run` | PROVED (the bound for the followers' targets of that run is a premise) |
| ours, on p. 188: one new target below the robot is at most `κ + 1/2` below **every** follower | `SevenDrift.drop` | PROVED; premises: `Framed`, the break is not complete |
| **the price of a lowering**: a follower's target more than `(k + 1) (κ + 1/2)` below the start needs `k` earlier new targets of **every** follower | `SevenDrift.turns`, `SevenDrift.turns_card` | PROVED, every `n ≥ 5`, up to the first complete break |
| if one follower takes at most `k` new targets before the first complete break, all targets stay within `(k + 2) (κ + 1/2) + 2 κ + 21/10` below the start | `SevenDrift.few_span` | PROVED, no hypothesis, every `n ≥ 5` |
| the signal point of the farthest follower for the last rank is at least `√3/6 > 1/4` deep, `n ≥ 6` | `SevenDrift.far_depth`, `SevenDrift.quarter_lt` | PROVED |
| `PhiDrops`, `FewReturns`, `RowOver` (all false), `StartEnds`, `StartLength` | | not used here |

## What the price says

A second lowering is not free: each step of `κ + 1/2` needs a new target of every follower of both halves, and at that
moment every follower is already below the last step.  So a run with a deep drift has to serve the whole team again and
again.  One idle follower, or one that keeps an old target, bounds the run.  This gives **no** constant for all runs: the
number of new targets before the first complete break is not bounded here.

## Why no endless drift is expected for even `n` (by hand, NOT in Lean)

1. A leader in a view that is not sound goes *down* only if no follower is more than `3/4` below it, and *out* only if one
   is.  In sound places such a low follower is on its row, and it does not rise.  So after a leader has gone out, it goes down
   again only if the whole team is on one level again.
2. A target below the row of the true rank comes from a signal for a wrong rank, and that needs a leader that has just gone
   down.  Without it the later lowerings use up the old targets.
3. The team comes to one level again only at the row of the last rank, by calls of the leaders.  Then the old targets
   end on this level exactly.  With three colours and `n = 6` one order of calls leaves a rest of `1/4`; but the leader
   that gave the last wrong signal is then `√3/6` lower on its base, and `1/4 < √3/6` (`far_depth`).  **The margin is only
   `0.039`.**  Not every order of events was examined, so this is no proof.

## Search: evidence, not a proof

Own C++ port of the literal rule, long double, tolerance `10⁻¹²`, **not exact arithmetic**, about 24 CPU-minutes.  Besides
single events it has the move 'all pending followers sink together to a common `Ξ`'.  Starts: the end of
`SevenLowLooks.bad_run`; idle frames with leaders at the abscissae of signal points, `n = 6` (two and three colours) and
`n = 8` (two).  Lowest target of a follower: `3.039` below the start of `bad_run`, `3.75` with three colours.  No chain of
lowerings.  Control: from the state with old targets of task 7191 (`n = 5`) it finds that drift for more than one round,
but slowly.  **The control on the fault of task 7160 was not run.**  So the silence is weak evidence.

## What is left (a flat list)

1. `LowWide` for some constants, even `n`: by `turns` it is enough to bound the new targets of one follower.  The step that
   is missing: the history of a leader between two levels, items 1 to 3 above.
2. `LowWide` for odd `n`: not examined here (task 7202).
3. `RowOverWide`: its distance and its time.  Nothing is proved about it here but `rowOverWide_three`.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenDrift

open SevenSpan (Look plc tgt)

/-! ## The statements with free constants -/

/-- `Span` with free constants: before the first clean state no target is more than `C₁ κ + C₂` grid units below the lowest
robot of the start, or more than `κ + 1` above the highest one.  STATED ONLY. -/
def SpanWide (C₁ C₂ : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
    lo - (C₁ * (palette w.1.col).card + C₂) * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α

/-- `RowOver` with free constants: from a level row in a frame the start is over in time, within `C₁ κ + C₂` grid units of
the row.  STATED ONLY. -/
def RowOverWide (C₁ C₂ : ℝ) : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
  2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧
    ∀ i, |r.posAt u i 1 - r.posAt s i 1| ≤ (C₁ * (palette w.1.col).card + C₂) * α ∧
      |aimAt r u i 1 - r.posAt s i 1| ≤ (C₁ * (palette w.1.col).card + C₂) * α

/-- The followers' half: before the first clean state and the first complete break no target of a follower is more than
`C₁ κ + C₂` grid units below the lowest robot of the start.  STATED ONLY. -/
def LowWide (C₁ C₂ : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo : ℝ, (∀ i, lo ≤ w.1.start i 1) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
    ∀ f, Inner w.1.n (plc r α c t f).1 → lo - (C₁ * (palette w.1.col).card + C₂) * α ≤ aimAt r t f 1

theorem spanWide_three : SpanWide 3 3 ↔ Span := Iff.rfl
theorem rowOverWide_three : RowOverWide 3 3 ↔ RowOver := Iff.rfl
theorem not_spanWide_three : ¬ SpanWide 3 3 := fun h => SevenLowLooks.not_span (spanWide_three.1 h)

/-! ## The depth of the last signal -/

/-- **The signal point of the farthest follower for the last rank** is at the angle `π/2 - π/n`, so at least `√3/6` deep. -/
theorem far_depth {n κ : ℕ} (hn : 6 ≤ n) (hκ : 1 ≤ κ) {b u : ℝ} (h : |u - b| = (n : ℝ) / 2 - 1) :
    √3 / 6 ≤ Real.sin (ang n κ b u κ) / 3 := by
  have n0 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have n1 : (n : ℝ) ≠ 0 := by linarith
  have k1 : (κ : ℝ) ≠ 0 := by linarith
  have e : ang n κ b u κ = Real.pi / 2 - Real.pi / n := by
    unfold ang; rw [h]; field_simp; ring
  have pp := Real.pi_pos
  have a : Real.pi / n ≤ Real.pi / 6 := div_le_div_of_nonneg_left pp.le (by norm_num) n0
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / n) (y := Real.pi / 6) (by positivity) (by linarith) a
  rw [Real.cos_pi_div_six] at c
  rw [e, Real.sin_pi_div_two_sub]
  linarith

/-- A last signal lifts a follower by `1/4` only. -/
theorem quarter_lt : (1 : ℝ) / 4 < √3 / 6 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- The first time of a property that does not hold at the start. -/
theorem first_time {p : ℕ → Prop} (h0 : ¬ p 0) {T : ℕ} (hT : p T) : ∃ s < T, (∀ v ≤ s, ¬ p v) ∧ p (s + 1) := by
  have ex : ∃ n, p n := ⟨T, hT⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find ex := ⟨_, rfl⟩
  have h1 : p u := hu ▸ Nat.find_spec ex
  have h2 : ∀ v < u, ¬ p v := fun v hv => Nat.find_min ex (hu ▸ hv)
  have h3 : u ≤ T := hu ▸ Nat.find_min' ex hT
  cases u with
  | zero => exact absurd h1 h0
  | succ s => exact ⟨s, by omega, fun v hv => h2 v (by omega), h1⟩

/-! ## One event -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The robot `f` or its target is below the height `L` at time `t`. -/
def Low (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) (L : ℝ) (t : ℕ) : Prop :=
  (plc r α c t f).2 < L ∨ (tgt r α c t f).2 < L

/-- A robot gets below a height only by a *Look* with a target below it, from a place that is not below it. -/
theorem cross (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {f : Fin w.1.n} {L : ℝ} (h0 : ¬ Low r α c f L t) (h1 : Low r α c f L (t + 1)) :
    tgt r α c (t + 1) f ≠ tgt r α c t f ∧ Look w.1.col (plc r α c t) f (tgt r α c (t + 1) f) ∧
      (tgt r α c (t + 1) f).2 < L ∧ L ≤ (plc r α c t f).2 := by
  obtain ⟨p0, p1⟩ := not_or.1 h0
  unfold Low at h1
  rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, -, hx, hy, hK⟩
  · rw [hx, hy] at h1; exact absurd h1 h0
  · exfalso
    rw [hy] at h1
    refine h1.elim (fun h => ?_) p1
    by_cases hfi : f = i
    · subst hfi
      rw [hx] at h
      change (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) < L at h
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 p1)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 p0))]
    · rw [hj f hfi] at h; exact p0 h
  · rw [hx] at h1
    have h := h1.resolve_left p0
    by_cases hfi : f = i
    · subst hfi
      exact ⟨fun e => p1 (e ▸ h), hK, h, not_lt.1 p0⟩
    · rw [hy f hfi] at h; exact absurd h p1

/-- **A new target below the robot is at most `κ + 1/2` below every follower**, while the break is not complete. -/
theorem drop (hn : 5 ≤ w.1.n) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (hW : ¬ SevenSpan.Complete r α c t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c t i).1) {z : ℝ × ℝ} (hK : Look w.1.col (plc r α c t) i z) (hz : z.2 < (plc r α c t i).2)
    (g : Fin w.1.n) (hg : Inner w.1.n (plc r α c t g).1) : (plc r α c t g).2 ≤ z.2 + (palette w.1.col).card + 1 / 2 := by
  obtain ⟨-, e, he⟩ := id hFr
  rcases SevenFirstTargets.follower_look (x := plc r α c t) hn (fun j => (he j).1) hi hK hW with
    e1 | ⟨-, -, Ξ, -, -, -, a3, a4, -⟩ | ⟨-, -, Ξ, a3, a4⟩
  · rw [e1] at hz; exact absurd hz (lt_irrefl _)
  · linarith [a3 g hg]
  · have := a4.resolve_left (not_le.2 hz)
    linarith [a3 g hg]

/-- A follower stays a follower, in both directions of time. -/
theorem inner_iff (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) (f : Fin w.1.n) (t : ℕ) :
    Inner w.1.n (plc r α c t f).1 ↔ Inner w.1.n (plc r α c 0 f).1 := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF t (Nat.zero_le t)
    obtain ⟨-, e, he⟩ := id hFr
    have hc : ∀ j, FCol w.1.n (e j) (plc r α c t j).1 := fun j => (he j).1
    have hc' := SevenSpan.cells_succ hr hn hFr he
    exact ⟨fun h => ih.1 (SevenSpan.inner_same hn hc' hc h), fun h => SevenSpan.inner_same hn hc hc' (ih.2 h)⟩

/-! ## The price of a lowering -/

/-- **The price of a lowering.**  Before the first complete break, a follower's target more than `(k + 1) (κ + 1/2)` below the
start needs `k` earlier *Looks* of every follower `f`, at the times `τ 0 < τ 1 < …`, each with a new target below `f`. -/
theorem turns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) (hg0 : aimAt r 0 = r.posAt 0) {L : ℝ} (h0 : ∀ j, L ≤ (plc r α c 0 j).2) {T : ℕ}
    (hW : ∀ s < T, ¬ SevenSpan.Complete r α c s) {k : ℕ} {g f : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1)
    (hf : Inner w.1.n (plc r α c 0 f).1)
    (hlow : (tgt r α c T g).2 < L - ((k : ℝ) + 1) * ((palette w.1.col).card + 1 / 2)) :
    ∃ τ : ℕ → ℕ, (∀ j < k, τ j < T ∧ tgt r α c (τ j + 1) f ≠ tgt r α c (τ j) f ∧
      (tgt r α c (τ j + 1) f).2 < (plc r α c (τ j) f).2) ∧ ∀ i j, i < j → j < k → τ i < τ j := by
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t => p2_frame δ hδ w r hr hn h2 α c 0 hF t (Nat.zero_le t)
  have inn : ∀ {j : Fin w.1.n}, Inner w.1.n (plc r α c 0 j).1 → ∀ t, Inner w.1.n (plc r α c t j).1 :=
    fun {j} h t => (inner_iff hδ hr hn h2 hF j t).2 h
  have hd := fun {t : ℕ} (ht : ¬ SevenSpan.Complete r α c t) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) {z : ℝ × ℝ}
    (hK : Look w.1.col (plc r α c t) i z) (hz : z.2 < (plc r α c t i).2) (g : Fin w.1.n)
    (hg : Inner w.1.n (plc r α c 0 g).1) => drop hn (hFr t) ht (inn hi t) hK hz g (inn hg t)
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = (palette w.1.col).card + 1 / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hdd]; positivity
  rw [← hdd] at hlow
  have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg0]
  -- nothing is low at the start
  have start : ∀ (j : Fin w.1.n) (a : ℕ), ¬ Low r α c j (L - ((a : ℝ) + 1) * d) 0 := fun j a h => by
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    unfold Low at h
    rw [ta, or_self] at h
    nlinarith [h0 j]
  have mono : ∀ {a a' : ℕ}, a ≤ a' → L - ((a' : ℝ) + 1) * d ≤ L - ((a : ℝ) + 1) * d := fun h => by
    have : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h
    nlinarith
  -- the first target below the step `k + 1`: then every follower is below the step `k`
  obtain ⟨u, huT, hu0, hu1⟩ := first_time (p := Low r α c g (L - ((k : ℝ) + 1) * d)) (start g k) (.inr hlow)
  obtain ⟨-, uK, u1, u2⟩ := cross hr hn h2 (hFr u) (hu0 u le_rfl) hu1
  have all := hd (hW u huT) hg uK (u1.trans_le u2) f hf
  have fT : ∀ j < k, Low r α c f (L - ((j : ℝ) + 1) * d) u := fun j hj => .inl (by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    nlinarith)
  -- the first time below each step
  have ex : ∀ j, ∃ s, j < k → s < u ∧ (∀ v ≤ s, ¬ Low r α c f (L - ((j : ℝ) + 1) * d) v) ∧
      Low r α c f (L - ((j : ℝ) + 1) * d) (s + 1) := fun j => by
    by_cases hj : j < k
    · obtain ⟨s, a, b⟩ := first_time (p := Low r α c f (L - ((j : ℝ) + 1) * d)) (start f j) (fT j hj)
      exact ⟨s, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose τ hτ using ex
  have cr : ∀ j (hj : j < k), _ := fun j hj => cross hr hn h2 (hFr (τ j)) ((hτ j hj).2.1 _ le_rfl) (hτ j hj).2.2
  refine ⟨τ, fun j hj => ⟨(hτ j hj).1.trans huT, (cr j hj).1, (cr j hj).2.2.1.trans_le (cr j hj).2.2.2⟩, fun i j hij hj => ?_⟩
  have hi := hij.trans hj
  by_contra hle
  rw [not_lt] at hle
  rcases hle.lt_or_eq with h | h
  · -- the step `j` is not passed before the step `i`
    refine (hτ i hi).2.1 (τ j + 1) h ?_
    exact (hτ j hj).2.2.imp (fun a => a.trans_le (mono hij.le)) fun a => a.trans_le (mono hij.le)
  · -- one *Look* does not pass two steps
    obtain ⟨-, K1, z1, z2⟩ := cr j hj
    rw [h] at K1 z1 z2
    have p := (cr i hi).2.2.2
    have q := hd (hW _ ((hτ i hi).1.trans huT)) hf K1 (z1.trans_le z2) f hf
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith

/-- A height in the plane, in grid units. -/
theorem unit_height (n : ℕ) (α c : ℝ) (q : P) : (spot n α c 0 q).2 = q 1 / α := by
  show (q 1 - 0) / α = _; rw [sub_zero]

/-- **The price of a lowering, counted**: if the target of some follower is more than `(k + 1) (κ + 1/2)` grid units below the
start, no break having been complete, then every follower has taken at least `k` new targets. -/
theorem turns_card (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1) {T : ℕ}
    (hW : ∀ s < T, ¬ SevenSpan.Complete r α c s) {k : ℕ} {g f : Fin w.1.n} (hg : Inner w.1.n (plc r α c T g).1)
    (hf : Inner w.1.n (plc r α c T f).1)
    (hlow : aimAt r T g 1 < lo - ((k : ℝ) + 1) * ((palette w.1.col).card + 1 / 2) * α) :
    k ≤ ((Finset.range T).filter fun t => aimAt r (t + 1) f ≠ aimAt r t f).card := by
  have hα := hF.1
  obtain ⟨hFr0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  have l1 : lo / α * α = lo := div_mul_cancel₀ _ hα.ne'
  obtain ⟨τ, a, b⟩ := turns (L := lo / α) hδ hr hn h2 hFr0 h00 (fun j => by
      show _ ≤ (spot w.1.n α c 0 (r.posAt 0 j)).2
      rw [unit_height, start_at hr, div_le_div_iff_of_pos_right hα]; exact h0 j) hW
    ((inner_iff hδ hr hn h2 hFr0 g T).1 hg) ((inner_iff hδ hr hn h2 hFr0 f T).1 hf) (k := k) (by
      show (spot w.1.n α c 0 (aimAt r T g)).2 < _
      rw [unit_height, div_lt_iff₀ hα, sub_mul, l1]; exact hlow)
  have inj : Set.InjOn τ (Finset.range k : Finset ℕ) := fun i hi j hj e => by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (b i j h hj).ne
    · exact h
    · exact absurd e (b j i h hi).ne'
  have := Finset.card_le_card_of_injOn (t := (Finset.range T).filter fun t => aimAt r (t + 1) f ≠ aimAt r t f) τ
    (fun j hj => by
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨(a j hj).1, fun e => (a j hj).2.1 (congrArg (spot w.1.n α c 0) e)⟩) inj
  rwa [Finset.card_range] at this

/-! ## From the followers' targets to all targets -/

/-- **One run**: if up to time `T`, before the first clean state and the first complete break, the followers' targets are at most
`D` grid units below the start, then up to the first clean state all targets are at most `D + 2 κ + 21/10` below it, and none is
more than `κ + 1` above it. -/
theorem span_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo hi : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi)
    {D : ℝ} (hD : 0 ≤ D) {T : ℕ}
    (hT : ∀ t ≤ T, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
      ∀ f, Inner w.1.n (plc r α c t f).1 → lo - D * α ≤ aimAt r t f 1)
    (hC : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) (i : Fin w.1.n) :
    lo - (D + 2 * (palette w.1.col).card + 21 / 10) * α ≤ aimAt r T i 1 ∧
      aimAt r T i 1 ≤ hi + ((palette w.1.col).card + 1) * α := by
  have hα := hF.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  obtain ⟨hF0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  have l1 : lo / α * α = lo := div_mul_cancel₀ _ hα.ne'
  have l2 : hi / α * α = hi := div_mul_cancel₀ _ hα.ne'
  obtain ⟨A, hA⟩ : ∃ A, A = lo / α - D := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = hi / α + 1 / 2 := ⟨_, rfl⟩
  -- the range of the followers' targets before the first complete break
  have fol : ∀ t ≤ T, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
      ∀ f, Inner w.1.n (plc r α c t f).1 → A ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ B := by
    intro t htT ht f hf
    have a1 := hT t htT ht f hf
    have a2 := SevenFirstTargets.high_run hδ hr hn h2 hF (fun i => (h0 i).2) ht (fun t' ht' i hin hch hs =>
      SevenLateLooks.highLooks δ hδ w hn h2 r hr α c hF hi (fun i => (h0 i).2) t' (fun s hs => ht s (by omega)) i hin hch hs) f hf
    have e1 : (tgt r α c t f).2 = aimAt r t f 1 / α := unit_height _ _ _ _
    rw [e1, le_div_iff₀ hα, div_le_iff₀ hα, hA, hB]
    constructor <;> nlinarith [a1, a2]
  have key : ∀ t ≤ T, (SevenSpan.Early r α c A B t ∧ ∀ s < t, ¬ SevenSpan.Complete r α c s) ∨ ∃ V, A - 2 * κ - 2 - 1 / 10 ≤ V ∧
      SevenSpan.Calm V (plc r α c t) (tgt r α c t) ∧
        ∀ j, (plc r α c t j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c t j).2 ≤ B + κ + 1 / 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      have pl : ∀ j, lo / α ≤ (plc r α c 0 j).2 ∧ (plc r α c 0 j).2 ≤ hi / α := fun j => by
        have e1 : (plc r α c 0 j).2 = r.posAt 0 j 1 / α := unit_height _ _ _ _
        rw [e1, start_at hr, div_le_div_iff_of_pos_right hα, div_le_div_iff_of_pos_right hα]
        exact h0 j
      have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [h00]
      refine .inl ⟨⟨fun f _ => ?_, fun b l _ => ?_⟩, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
      · have := pl f; rw [ta]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have := pl l; rw [ta, ← hκ]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    | succ t ih =>
      intro htT
      have step : ∀ V, A - 2 * κ - 2 - 1 / 10 ≤ V → SevenSpan.Calm V (plc r α c t) (tgt r α c t) →
          (∀ j, (plc r α c t j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c t j).2 ≤ B + κ + 1 / 2) →
          ∃ V, A - 2 * κ - 2 - 1 / 10 ≤ V ∧ SevenSpan.Calm V (plc r α c (t + 1)) (tgt r α c (t + 1)) ∧
            ∀ j, (plc r α c (t + 1) j).2 ≤ B + κ + 1 / 2 ∧ (tgt r α c (t + 1) j).2 ≤ B + κ + 1 / 2 :=
        fun V hV hc hM => by
          have := SevenSpan.calm_succ hr hn h2 (hFr t) hc (hC t (by omega))
          exact ⟨V, hV, this.1, this.2 _ hM⟩
      rcases ih (by omega) with ⟨hE, hW⟩ | ⟨V, hV, hc, hM⟩
      swap
      · exact .inr (step V hV hc hM)
      by_cases hN : SevenSpan.Complete r α c t
      · -- the first complete break
        obtain ⟨V, hR⟩ := SevenEvenClimb.trueBreaks δ hδ w hn h2 r hr α c hF t (fun s hs => hC s (by omega)) hW hN
        obtain ⟨b, l, hl, hv⟩ := hR.low
        have a := (hE.2 b l hl).1.1
        rw [← hκ] at a
        refine .inr (step V (by linarith) (.inl hR) fun j => ?_)
        rcases SevenSpan.lead_or (plc r α c t) j with hj | ⟨b, hj⟩
        · have := hE.1 j hj; constructor <;> linarith [this.1.2, this.2.2]
        · have := hE.2 b j hj; rw [← hκ] at this; exact ⟨this.1.2, this.2.2⟩
      · have hW' : ∀ s < t + 1, ¬ SevenSpan.Complete r α c s := fun s hs => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
          · exact hW s h
          · exact hN
        exact .inl ⟨SevenSpan.early_succ hr hn h2 (hFr t) hE
          (fol (t + 1) htT fun s hs => ⟨hC s (by omega), hW' s hs⟩), hW'⟩
  -- back to the plane
  have fin : A - 2 * κ - 2 - 1 / 10 ≤ (tgt r α c T i).2 ∧ (tgt r α c T i).2 ≤ B + κ + 1 / 2 := by
    rcases key T le_rfl with ⟨hE, -⟩ | ⟨V, hV, hc, hM⟩
    · rcases SevenSpan.lead_or (plc r α c T) i with hj | ⟨b, hj⟩
      · have := (hE.1 i hj).2; constructor <;> linarith
      · have := (hE.2 b i hj).2; rw [← hκ] at this; constructor <;> linarith
    · exact ⟨hV.trans (hc.floor i).2, (hM i).2⟩
  have e1 : (tgt r α c T i).2 = aimAt r T i 1 / α := unit_height _ _ _ _
  rw [e1, hA, hB, le_div_iff₀ hα, div_le_iff₀ hα] at fin
  rw [← hκ]
  constructor <;> nlinarith [fin.1, fin.2]

/-- **One follower with few new targets bounds the whole run**, no open statement used: if the follower `f` takes at most `k`
new targets before the first complete break, then up to the first clean state every target is at most
`(k + 2) (κ + 1/2) + 2 κ + 21/10` grid units below the start. -/
theorem few_span (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo hi : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi)
    {T k : ℕ} {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1)
    (hk : ∀ t ≤ T, (∀ s < t, ¬ SevenSpan.Complete r α c s) →
      ((Finset.range t).filter fun s => aimAt r (s + 1) f ≠ aimAt r s f).card ≤ k)
    (hC : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) (i : Fin w.1.n) :
    lo - (((k : ℝ) + 2) * ((palette w.1.col).card + 1 / 2) + 2 * (palette w.1.col).card + 21 / 10) * α ≤ aimAt r T i 1 ∧
      aimAt r T i 1 ≤ hi + ((palette w.1.col).card + 1) * α := by
  have hF0 := (SevenFirstTargets.start_framed hr hn hF).1
  refine span_run hδ hr hn h2 hF h0 (by positivity) (fun t ht hE g hg => ?_) hC i
  by_contra hlt
  rw [not_le] at hlt
  have hW : ∀ s < t, ¬ SevenSpan.Complete r α c s := fun s hs => (hE s hs).2
  have a := turns_card (k := k + 1) hδ hr hn h2 hF (fun i => (h0 i).1) hW hg
    ((inner_iff hδ hr hn h2 hF0 f t).2 hf) (by
      push_cast
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      exact hlt)
  have b := hk t ht hW
  omega

end runs

/-- **`SpanWide` from the followers' half.** -/
theorem spanWide_of {C₁ C₂ : ℝ} (h1 : 0 ≤ C₁) (h3 : 0 ≤ C₂) (h : LowWide C₁ C₂) : SpanWide (C₁ + 2) (C₂ + 21 / 10) := by
  intro δ hδ w hn h2 r hr α c hF lo hi h0 t hC i
  have := span_run hδ hr hn h2 hF h0 (D := C₁ * (palette w.1.col).card + C₂) (by positivity)
    (fun t' _ hE f hf => h δ hδ w hn h2 r hr α c hF lo (fun i => (h0 i).1) t' hE f hf) hC i
  refine ⟨le_trans (le_of_eq ?_) this.1, this.2⟩
  ring

/-- **`Span` holds with some constants if and only if the followers' targets have such a bound before the first complete
break.** -/
theorem spanWide_iff : (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ SpanWide C₁ C₂) ↔ ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ LowWide C₁ C₂ := by
  constructor
  · rintro ⟨C₁, C₂, h1, h3, h⟩
    refine ⟨C₁, C₂, h1, h3, fun δ hδ w hn h2 r hr α c hF lo h0 t hE f _ => ?_⟩
    obtain ⟨_a, b, hb⟩ := SevenFirstTargets.heights_bound w.1.start
    exact (h δ hδ w hn h2 r hr α c hF lo b (fun j => ⟨h0 j, (hb j).2⟩) t (fun s hs => (hE s hs).1) f).1
  · rintro ⟨C₁, C₂, h1, h3, h⟩
    exact ⟨C₁ + 2, C₂ + 21 / 10, by linarith, by linarith, spanWide_of h1 h3 h⟩

end SevenDrift

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
