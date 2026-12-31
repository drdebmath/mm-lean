module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Near-gathering, SSYNC, disoriented robots, S4: `O(Δ₀²)` epochs by the midpoint inequality

Hub task 6834, step S4 of the plan in `Survey/NearGathering/SsyncDisorientedModel.lean` (contract of
hub task 6827, items E and F, approved on 23 Dec 2026).  It is the time part of
[Castenow2022Unifying] Theorem 18 (p. 23:13; precise form p. 23:42), over an abstract run: positions
`x t`, active robots `A t`, and the hypothesis that every round is a `ContractingRound`.  The file
does not import the model or the engine, and **no survey row is proved here**.

| source | Lean name | status |
|---|---|---|
| midpoint inequality (not in the paper) | `dist_midpoint_sq_le` | PROVED |
| hypotheses on a round (Definitions 1, 2, p. 23:8; stop rule, pp. 23:5-6) | `ContractingRound` | DEFINED |
| the same from the view of each active robot | `ContractingRound.of_local` | PROVED |
| replaces Lemma 41, p. 23:39: where an active robot lands | `ContractingRound.active_lands` | PROVED |
| a robot in the smaller disc does not leave it | `ContractingRound.smaller_disc_kept` | PROVED |
| replaces Lemma 22, p. 23:24: the decrease in one epoch | `epoch_shrinks` | PROVED |
| Lemma 20, pp. 23:16, 23:39: `O(Δ₀²)` epochs, with another constant | `near_gathered_after`, `near_gathered_after_bigO`, `near_gathered_after_boundaries` | PROVED (CONDITIONAL: every round is a `ContractingRound`) |
| Lemma 20 with its own constant `32 π Δ² / (λ² τ)` | none | NOT STATED (see below) |
| sanity: a round with moving robots that meets the hypotheses | `pair_round` | PROVED |

## The argument

**Approved deviation (ruling on Q4 of #6827).**  The paper bounds the decrease of the radius of the
smallest enclosing disc by the height of a circular segment (Lemmas 22 and 41) and concludes in
Lemma 20.  This file uses the midpoint inequality instead: if `a` and `b` lie in the disc `(o, R)`,
then `|mid(a, b) - o|² ≤ R² - |a - b|² / 4`.  While the diameter exceeds `τ`, an active robot moves
to the midpoint of a segment of length at least `ℓ = λ τ` in the convex hull of the team, so it lands
in the disc of squared radius `R² - ℓ² / 4`; a robot in this disc does not leave it.  So `R²` falls by
`ℓ² / 4` in every epoch.  The centre `o` is fixed for the whole run (the start of one robot, with
`R = Δ₀`), so neither the smallest enclosing disc nor Jung's theorem is needed.  More than
`4 Δ₀² / (λ τ)²` epochs suffice.

## For the assembly (S5)

* `idle` is the schedule and `stop` the stop rule (remark 4 of the model file).
* `move` follows by `of_local` from the λ-contraction of the protocol (S1 to S3) with `d` the diameter
  of the robot's view; `d > τ` is Lemma 19 (`local_diameter` of the model file), which needs the
  connected `UBG_1` in that round.
* The hypotheses `h0`, `hsucc` on `Ep` hold by definition for `Ep = EpochsBetween σ`.
* `near_gathered_after_bigO` has the form `C D² + C` of `Bound.bigO`.

## Remark on the source text (no counterexample is claimed)

The proof of Lemma 20 (p. 23:39) takes the height of the segment `S_{λτ}` to be `τ h'`, where `h'` is
the height for `S_λ`, because the chord from `b` is shorter by the factor `τ`.  The bound of Lemma 22
(p. 23:24) is `λ² / (64 π R)`, quadratic in the chord, so for the chord `λ τ / 8` it gives `τ² h'`,
and the same computation yields `32 π Δ² / (λ² τ²)` epochs.  The constant `32 π Δ² / (λ² τ)` of
Lemma 20 and Theorem 18 is therefore not derived for small `τ` (in units `V = 1`).  The order `O(Δ²)`
for a constant `τ` is not affected.  The bound proved here, `4 Δ² / (λ τ)²` and one more epoch, also
has `τ²`; the paper's constant is not claimed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.NearGathering.Contracting.Epochs

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The midpoint inequality -/

/-- **The midpoint inequality**: if `a` and `b` lie in the disc of squared radius `Q` about `o`, their
midpoint lies in the concentric disc of squared radius `Q - |a - b|² / 4`. -/
theorem dist_midpoint_sq_le {a b o : E} {Q : ℝ} (ha : dist a o ^ 2 ≤ Q) (hb : dist b o ^ 2 ≤ Q) :
    dist (midpoint ℝ a b) o ^ 2 ≤ Q - dist a b ^ 2 / 4 := by
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq o a b
  rw [dist_comm o a, dist_comm o b, dist_comm o (midpoint ℝ a b)] at h
  nlinarith

/-- A disc that contains all robots contains the convex hull of their positions. -/
theorem dist_sq_le_of_mem_hull {x : ι → E} {o a : E} {Q : ℝ} (hx : ∀ j, dist (x j) o ^ 2 ≤ Q)
    (ha : a ∈ convexHull ℝ (Set.range x)) : dist a o ^ 2 ≤ Q := by
  obtain ⟨_, j, rfl⟩ := convexHull_nonempty_iff.1 ⟨a, ha⟩
  have hQ : 0 ≤ Q := (sq_nonneg _).trans (hx j)
  have hsub : convexHull ℝ (Set.range x) ⊆ Metric.closedBall o (√Q) := by
    refine convexHull_min ?_ (convex_closedBall o _)
    rintro _ ⟨k, rfl⟩
    exact Metric.mem_closedBall.2 (Real.le_sqrt_of_sq_le (hx k))
  exact (Real.le_sqrt dist_nonneg hQ).1 (Metric.mem_closedBall.1 (hsub ha))

/-! ## One round -/

/-- **What a round has to satisfy.**  `x` are the positions before the round, `y` after it, `A` is the
set of active robots.  `τ` is the diameter at which the robots stop, and `ℓ` (`= λ τ` for a
λ-contracting protocol) is a lower bound on the length of the segment whose midpoint is the target. -/
structure ContractingRound (ℓ τ : ℝ) (A : Set ι) (x y : ι → E) : Prop where
  /-- An inactive robot does not move. -/
  idle : ∀ i, i ∉ A → y i = x i
  /-- While two robots are further apart than `τ`, an active robot moves to the midpoint of a segment
  of length at least `ℓ` in the convex hull of the team. -/
  move : (∃ j k, τ < dist (x j) (x k)) → ∀ i ∈ A, ∃ a ∈ convexHull ℝ (Set.range x),
    ∃ b ∈ convexHull ℝ (Set.range x), ℓ ≤ dist a b ∧ y i = midpoint ℝ a b
  /-- Once the diameter is at most `τ`, nobody moves. -/
  stop : (∀ j k, dist (x j) (x k) ≤ τ) → ∀ i, y i = x i

/-- **The local form.**  It is enough that, while two robots are further apart than `τ`, the target of an
active robot is the midpoint of a segment of length at least `lam * d` in the convex hull of the
robots in some set `N` (those it sees), with some `d > τ` (the diameter of its view, by Lemma 19). -/
theorem ContractingRound.of_local {lam τ : ℝ} (hlam : 0 ≤ lam) {A : Set ι} {x y : ι → E}
    (idle : ∀ i, i ∉ A → y i = x i)
    (move : (∃ j k, τ < dist (x j) (x k)) → ∀ i ∈ A, ∃ N : Set ι, ∃ d : ℝ, τ < d ∧
      ∃ a ∈ convexHull ℝ (x '' N), ∃ b ∈ convexHull ℝ (x '' N),
        lam * d ≤ dist a b ∧ y i = midpoint ℝ a b)
    (stop : (∀ j k, dist (x j) (x k) ≤ τ) → ∀ i, y i = x i) :
    ContractingRound (lam * τ) τ A x y where
  idle := idle
  move hs i hi := by
    obtain ⟨N, d, hd, a, ha, b, hb, hab, hy⟩ := move hs i hi
    have hN := convexHull_mono (𝕜 := ℝ) (Set.image_subset_range x N)
    exact ⟨a, hN ha, b, hN hb, (mul_le_mul_of_nonneg_left hd.le hlam).trans hab, hy⟩
  stop := stop

namespace ContractingRound

variable {ℓ τ Q : ℝ} {A : Set ι} {x y : ι → E} {o : E}

/-- An active robot lands in the smaller disc, of squared radius `Q - ℓ² / 4`. -/
theorem active_lands (h : ContractingRound ℓ τ A x y) (hℓ : 0 ≤ ℓ)
    (hs : ∃ j k, τ < dist (x j) (x k)) (hx : ∀ j, dist (x j) o ^ 2 ≤ Q) {i : ι} (hi : i ∈ A) :
    dist (y i) o ^ 2 ≤ Q - ℓ ^ 2 / 4 := by
  obtain ⟨a, ha, b, hb, hab, hy⟩ := h.move hs i hi
  have h1 := dist_midpoint_sq_le (dist_sq_le_of_mem_hull hx ha) (dist_sq_le_of_mem_hull hx hb)
  have h2 := pow_le_pow_left₀ hℓ hab 2
  rw [hy]
  linarith

/-- A robot in the smaller disc does not leave it, active or not. -/
theorem smaller_disc_kept (h : ContractingRound ℓ τ A x y) (hℓ : 0 ≤ ℓ)
    (hs : ∃ j k, τ < dist (x j) (x k)) (hx : ∀ j, dist (x j) o ^ 2 ≤ Q) {i : ι}
    (hi : dist (x i) o ^ 2 ≤ Q - ℓ ^ 2 / 4) : dist (y i) o ^ 2 ≤ Q - ℓ ^ 2 / 4 := by
  by_cases hA : i ∈ A
  · exact h.active_lands hℓ hs hx hA
  · rwa [h.idle i hA]

/-- No robot leaves a disc that contains the team. -/
theorem disc_kept (h : ContractingRound ℓ τ A x y) (hℓ : 0 ≤ ℓ)
    (hs : ∃ j k, τ < dist (x j) (x k)) (hx : ∀ j, dist (x j) o ^ 2 ≤ Q) (i : ι) :
    dist (y i) o ^ 2 ≤ Q := by
  by_cases hA : i ∈ A
  · have := h.active_lands hℓ hs hx hA
    nlinarith [sq_nonneg ℓ]
  · rw [h.idle i hA]
    exact hx i

end ContractingRound

/-! ## Runs -/

section Run

variable {ℓ τ Q : ℝ} {A : ℕ → Set ι} {x : ℕ → ι → E} {o : E}

/-- Once the diameter is at most `τ`, the positions never change again. -/
theorem stays_of_diam_le (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) {s t : ℕ}
    (hst : s ≤ t) (hs : ∀ j k, dist (x s j) (x s k) ≤ τ) : x t = x s := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [← ih] at hs ⊢
    exact funext ((h t).stop hs)

/-- If the diameter exceeds `τ` in round `t`, it did so in every earlier round. -/
theorem spread_of_le (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) {s t : ℕ}
    (hst : s ≤ t) (ht : ∃ j k, τ < dist (x t j) (x t k)) : ∃ j k, τ < dist (x s j) (x s k) := by
  by_contra hs
  push Not at hs
  obtain ⟨j, k, hjk⟩ := ht
  rw [stays_of_diam_le h hst hs] at hjk
  exact absurd (hs j k) (not_le.2 hjk)

/-- **One epoch**: if every robot is active in some round of `s, …, u - 1` and the diameter exceeds `τ`
in these rounds, the squared radius of an enclosing disc falls by `ℓ² / 4`; the centre is kept. -/
theorem epoch_shrinks (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) (hℓ : 0 ≤ ℓ)
    {s u : ℕ} (hsu : s ≤ u) (hact : ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ A r)
    (hs : ∀ t, s ≤ t → t < u → ∃ j k, τ < dist (x t j) (x t k))
    (hx : ∀ j, dist (x s j) o ^ 2 ≤ Q) (i : ι) : dist (x u i) o ^ 2 ≤ Q - ℓ ^ 2 / 4 := by
  have key : ∀ t, s ≤ t → t ≤ u → (∀ j, dist (x t j) o ^ 2 ≤ Q) ∧
      ∀ j, (∃ r, s ≤ r ∧ r < t ∧ j ∈ A r) → dist (x t j) o ^ 2 ≤ Q - ℓ ^ 2 / 4 := by
    intro t hst
    induction t, hst using Nat.le_induction with
    | base => exact fun _ => ⟨hx, fun j ⟨r, h1, h2, _⟩ => absurd h1 (by omega)⟩
    | succ t hst ih =>
      intro htu
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hsp := hs t hst (by omega)
      refine ⟨(h t).disc_kept hℓ hsp h1, ?_⟩
      rintro j ⟨r, hr1, hr2, hr3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr2 with hlt | rfl
      · exact (h t).smaller_disc_kept hℓ hsp h1 (h2 j ⟨r, hr1, hlt, hr3⟩)
      · exact (h r).active_lands hℓ hsp h1 hr3
  exact (key u hsu le_rfl).2 i (hact i)

/-! ## Counting epochs

The epochs are read through a predicate `Ep m s T`, "the rounds `s, …, T - 1` contain `m` consecutive
epochs", of which only the two unfolding rules are used.  For the engine's
`Assemble.Plane.EpochsBetween σ` they hold by definition; this file must not import the engine. -/

variable {Ep : ℕ → ℕ → ℕ → Prop}

/-- Rounds that contain epochs are an interval. -/
theorem epochs_le (h0 : ∀ s T, Ep 0 s T → s ≤ T)
    (hsucc : ∀ m s T, Ep (m + 1) s T →
      ∃ u, (s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ A r) ∧ Ep m u T) :
    ∀ m s T, Ep m s T → s ≤ T
  | 0, s, T, h => h0 s T h
  | m + 1, s, T, h => by
    obtain ⟨u, hu, hr⟩ := hsucc m s T h
    exact hu.1.trans (epochs_le h0 hsucc m u T hr)

/-- **The potential argument**: if the diameter still exceeds `τ` after `m` epochs, then
`m ℓ² / 4 ≤ Q`, where `Q` is the squared radius of any disc that contains the team at the start. -/
theorem epochs_mul_le (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) (hℓ : 0 ≤ ℓ)
    (h0 : ∀ s T, Ep 0 s T → s ≤ T)
    (hsucc : ∀ m s T, Ep (m + 1) s T →
      ∃ u, (s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ A r) ∧ Ep m u T)
    {T : ℕ} (hT : ∃ j k, τ < dist (x T j) (x T k)) :
    ∀ (m s : ℕ) (Q : ℝ), Ep m s T → (∀ j, dist (x s j) o ^ 2 ≤ Q) → m * (ℓ ^ 2 / 4) ≤ Q
  | 0, s, Q, _, hx => by
    obtain ⟨j, -⟩ := hT
    simpa using (sq_nonneg _).trans (hx j)
  | m + 1, s, Q, hE, hx => by
    obtain ⟨u, hu, hr⟩ := hsucc m s T hE
    have huT := epochs_le h0 hsucc m u T hr
    have h1 := epoch_shrinks h hℓ hu.1 hu.2
      (fun t _ ht => spread_of_le h (by omega) hT) hx
    have h2 := epochs_mul_le h hℓ h0 hsucc hT m u _ hr h1
    push_cast
    linarith

/-- **Lemma 20, with the constant of the midpoint inequality**: if the team has diameter at most `D` in
round `s`, then after any `m > 4 D² / ℓ²` epochs the diameter is at most `τ`, and nobody moves any
more. -/
theorem near_gathered_after (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) (hℓ : 0 < ℓ)
    (h0 : ∀ s T, Ep 0 s T → s ≤ T)
    (hsucc : ∀ m s T, Ep (m + 1) s T →
      ∃ u, (s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ A r) ∧ Ep m u T)
    {s T m : ℕ} {D : ℝ} (hD : ∀ j k, dist (x s j) (x s k) ≤ D) (hm : 4 * D ^ 2 < m * ℓ ^ 2)
    (hE : Ep m s T) : ∀ t, T ≤ t → (∀ j k, dist (x t j) (x t k) ≤ τ) ∧ x t = x T := by
  have hT : ∀ j k, dist (x T j) (x T k) ≤ τ := by
    by_contra hc
    push Not at hc
    obtain ⟨j, -⟩ := id hc
    have := epochs_mul_le (o := x s j) h hℓ.le h0 hsucc hc m s (D ^ 2) hE
      fun k => pow_le_pow_left₀ dist_nonneg (hD k j) 2
    linarith
  intro t ht
  have he := stays_of_diam_le h ht hT
  exact ⟨he ▸ hT, he⟩

/-- The constant of the `O(Δ₀²)` bound; it depends on `ℓ` only (`ℓ = λ τ`). -/
noncomputable def epochConst (ℓ : ℝ) : ℕ := ⌊4 / ℓ ^ 2⌋₊ + 1

/-- `C D² + C` epochs are more than `4 D² / ℓ²`, for `C = epochConst ℓ`. -/
theorem epochConst_spec (hℓ : 0 < ℓ) (D : ℕ) :
    4 * (D : ℝ) ^ 2 < ((epochConst ℓ * D ^ 2 + epochConst ℓ : ℕ) : ℝ) * ℓ ^ 2 := by
  have h2 : 0 < ℓ ^ 2 := by positivity
  have h1 : 4 / ℓ ^ 2 < (epochConst ℓ : ℝ) := by
    simpa [epochConst] using Nat.lt_floor_add_one (4 / ℓ ^ 2)
  rw [div_lt_iff₀ h2] at h1
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h1.le (sq_nonneg (D : ℝ))]

/-- **`O(Δ₀²)` epochs, in the form of the survey's bound**: one constant `C`, the same for all teams,
starts and schedules, such that after `C D² + C` epochs the diameter is at most `τ` and nobody
moves; `D` is any natural number that bounds the diameter in round `s` (`⌈Δ₀⌉` for `s = 0`). -/
theorem near_gathered_after_bigO (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1)))
    (hℓ : 0 < ℓ) (h0 : ∀ s T, Ep 0 s T → s ≤ T)
    (hsucc : ∀ m s T, Ep (m + 1) s T →
      ∃ u, (s ≤ u ∧ ∀ i, ∃ r, s ≤ r ∧ r < u ∧ i ∈ A r) ∧ Ep m u T)
    {s T D : ℕ} (hD : ∀ j k, dist (x s j) (x s k) ≤ D)
    (hE : Ep (epochConst ℓ * D ^ 2 + epochConst ℓ) s T) :
    ∀ t, T ≤ t → (∀ j k, dist (x t j) (x t k) ≤ τ) ∧ x t = x T :=
  near_gathered_after h hℓ h0 hsucc hD (epochConst_spec hℓ D) hE

/-- The same with the epochs given by their boundaries: epoch `m` consists of the rounds
`e m, …, e (m + 1) - 1`, and every robot is active in each epoch. -/
theorem near_gathered_after_boundaries
    (h : ∀ t, ContractingRound ℓ τ (A t) (x t) (x (t + 1))) (hℓ : 0 < ℓ) {e : ℕ → ℕ}
    (he : Monotone e) (hact : ∀ m i, ∃ r, e m ≤ r ∧ r < e (m + 1) ∧ i ∈ A r) {m : ℕ} {D : ℝ}
    (hD : ∀ j k, dist (x (e 0) j) (x (e 0) k) ≤ D) (hm : 4 * D ^ 2 < m * ℓ ^ 2) :
    ∀ t, e m ≤ t → (∀ j k, dist (x t j) (x t k) ≤ τ) ∧ x t = x (e m) := by
  refine near_gathered_after (Ep := fun m s T => ∃ j, s = e j ∧ e (j + m) ≤ T) h hℓ ?_ ?_ hD hm
    ⟨0, rfl, by simp⟩
  · rintro _ T ⟨j, rfl, hj⟩
    exact hj
  · rintro m _ T ⟨j, rfl, hj⟩
    exact ⟨e (j + 1), ⟨he (Nat.le_succ j), hact j⟩, j + 1, rfl,
      by rwa [show j + 1 + m = j + (m + 1) by omega]⟩

end Run

/-! ## Sanity: the hypotheses can be met by robots that move -/

/-- Two robots further apart than `τ`, both active, that meet at their midpoint make a round
as required, with `ℓ` their distance. -/
theorem pair_round {τ : ℝ} (a b : E) (hab : τ < dist a b) :
    ContractingRound (dist a b) τ Set.univ ![a, b] (fun _ => midpoint ℝ a b) where
  idle i hi := absurd (Set.mem_univ i) hi
  move _ _ _ := ⟨a, subset_convexHull ℝ _ ⟨0, rfl⟩, b, subset_convexHull ℝ _ ⟨1, rfl⟩, le_rfl, rfl⟩
  stop hs := absurd (hs 0 1) (not_le.2 (by simpa using hab))

end MobilityMatters.Survey.NearGathering.Contracting.Epochs
