module

public import MobilityMatters.Survey.Separation.Opaque.FiveGoal
public import MobilityMatters.Survey.Separation.Opaque.FiveRelays

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the first step towards `Goal3`

Hub task #7428 (continues #7420, `Opaque/FiveLevelStart.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**Whether six robots reach `Goal3` in a bounded number of epochs (`FiveCircleFlagGoal χ 6 K`) stays OPEN.**  A search found no livelock.  Proved here for every number `n` of robots: how the robots
between the ends move in one round, and that level ends follow in `(2 n + 3) (D + 1)` epochs IF one of the two ends goes inwards in at most `D` rounds.  This condition is open for six robots or more.
Proved for six robots: the lemma `FiveGoal.fiveGoal_start` of the proof for five robots is false for six.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.  `Departure p q`: an end goes inwards in this round; `FiveLosses.DepartsAt o p q`: the end of
the side `o` does.  A top robot is one on the highest level.  "Round" as a hypothesis means: `Chooser χ`, distinct positions, `Broad`, and every robot has its view as it is or turned over (`s i = ±1`).

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the lemma for five robots that fails for six: `fiveGoal_start`** | `sixGoal_noWait` | PROVED (a run of six robots with two colours as counterexample), hypothesis: `Chooser χ` |
| nobody between the ends passes a top robot | `sixGoal_behind`; with the ends: `sixGoal_side`; in a run: `sixGoal_sides` | PROVED for every `n`, hypotheses: Round (`sixGoal_behind` without `Broad`); in a run `Run` and `Broad (c r)`, and the robot rests on the top level |
| no robot between the ends comes to the top level | `sixGoal_inner` | PROVED for every `n`, hypotheses: Round |
| a top robot next to a top end sinks when it is active | `sixGoal_sink` | PROVED for every `n`, hypotheses: Round, no other top robot between the two |
| the robot next to a top robot rests or sinks | `sixGoal_nearest` | PROVED for every `n`, hypotheses: Round, it is lower and in the next column, and another robot is not further out than the top robot |
| only ends are on the top level: this lasts, and no end goes inwards | `sixGoal_clearNext`, `sixGoal_noDeparture` | PROVED for every `n`, hypotheses: Round, not `Level`, `SixGoalClear` |
| the same: level ends within `2 n + 2` epochs | `sixGoal_clear` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`, `SixGoalClear` at the start |
| before level ends each end goes inwards in every `2 n + 3` epochs | `sixGoal_departs` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, not `Level` in these epochs |
| fewer than `(2 n + 3) (D + 1)` epochs before level ends | `sixGoal_epochs` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, not `Level`, and ONE end goes inwards in at most `D` rounds |
| two robots on a side of a top robot, after a climb: the end does not go inwards again | `SixGoalTwo.arrive`, `SixGoalTwo.stay`, `SixGoalTwo.next_round`; in a run: `sixGoal_twoStays` | PROVED for every `n`, hypotheses: Round or `Run` with `Broad`, not `Level`, the top robot rests on the top level, only two robots are further out; `sixGoal_twoStays` assumes `SixGoalTwo` at the start of the window (`SixGoalTwo.arrive` gives it after a climb; no run theorem joins the two) |
| one end goes inwards in at most `D` rounds before level ends | `SixGoalFew χ n D` | OPEN (a definition), not proved here for any `n`; a bound for all `n` in Theorem 1 needs a `D` that does not depend on the run, and a linear one needs `D` independent of `n` |
| **the first step: from every start level ends within `(2 n + 3) (D + 1)` epochs** | `sixGoal_level` | PROVED ONLY FROM the open `SixGoalFew χ n D`; other hypotheses: `Chooser χ`, `0 < n` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## Which lemmas of the proof for five robots hold for every number

*Stated for every `n` in the library:* `fiveGoal_turn`, `fiveGoal_low`, `fiveGoal_high`, `fiveGoal_go`, `fiveGoal_far`, `fiveGoal_level`, and `FiveLosses.one_sided` (level ends in `2 n + 2` epochs if one
end never goes inwards).
*Stated for five, true for every `n`:* `fiveGoal_behind`; the general form is `sixGoal_behind`.  A robot that comes down on the arc over the two ends of its view would have to cross a chord to pass the
top robot (`sixGoal_chord`).
*Stated for five, false for six:* `fiveGoal_start`.  In `sixGoalStart` the left end goes inwards from a partner in the middle, and two robots besides the right end are to the right of the only top robot
between the ends.  `FiveGoalWait` allows one robot there (its field `one`).
*Proved with the number five, not decided here for six:* `fiveGoal_end_lt`, `fiveGoal_inside`, `fiveGoal_reach`, `fiveGoal_epochs`, `FiveEndRounds.fiveEndRounds_over`.

## The search before the proof

A scratch program in Python (about 5.5 CPU-minutes, NOT exact: 1500 bits, two numbers count as equal when they agree to 250 digits; the free places of the program are samples), with adversarial fair
schedules and starts in general and in special position (level ends, a false flag, steep sides, robots on common lines).  30018 runs of six robots and 8562 of seven: every run came to `Goal3`, after at most
7 epochs (six robots) and 6 (seven).  No run had two rounds in which an end goes inwards before the ends are level.  This is no proof, and no theorem uses it.

## What is left, as a flat list

1. `SixGoalFew χ 6 D` for some `D`.  By hand, NOT in Lean: with six robots a top robot has at most two robots strictly on one of its two sides; `sixGoal_twoStays` is the case of two robots while
   the top robot rests.  Not covered: a round in which the highest level drops (all top robots between the ends sink) while an end climbs or goes inwards, and a side with three robots.
2. From level ends to `Goal3` for six robots.
3. `OpaqueModel.Theorem1`: it asks for one program and one linear bound for every number of robots.  For four and five robots `FiveCircleFlagGoal` holds (`fiveCircleFlag_four`,
   `fiveLevelStart_all`); for more than five it is open.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoal

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 dest5_kind)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal

noncomputable section

open Classical

/-! ## One round, every number of robots -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {a e f i j k z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

theorem sixGoal_cols {a b x y : ℝ} (hab : a < b) (h : y ^ 2 = (x - a) * (b - x)) (hy : y ≠ 0) : a < x ∧ x < b := by
  have h1 : 0 < (x - a) * (b - x) := by rw [← h]; positivity
  constructor
  · by_contra h'
    linarith [mul_nonneg (show 0 ≤ a - x by linarith) (show 0 ≤ b - x by linarith)]
  · by_contra h'
    linarith [mul_nonneg (show 0 ≤ x - a by linarith) (show 0 ≤ x - b by linarith)]

/-- On the way from a place of the lower semicircle to a place that is not lower than the diameter, in the columns of the disc, there is no other place of the lower semicircle. -/
theorem sixGoal_chord {xa xb xj xc L yj yc t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (hj : (yj - L) ^ 2 = (xj - xa) * (xb - xj)) (lc : L ≤ yc)
    (c1 : xa < xc) (c2 : xc < xb) (hk : (yj + t * (yc - yj) - L) ^ 2 = (xj + t * (xc - xj) - xa) * (xb - (xj + t * (xc - xj))))
    (lk : yj + t * (yc - yj) < L) : False := by
  have h1 : 0 < t * ((xc - xa) * (xb - xc)) := mul_pos t0 (mul_pos (by linarith) (by linarith))
  have h2 : 0 ≤ t * (1 - t) * (xc - xj) ^ 2 := mul_nonneg (mul_nonneg t0.le (by linarith)) (sq_nonneg _)
  have h3 : (xj + t * (xc - xj) - xa) * (xb - (xj + t * (xc - xj))) = (1 - t) * (yj - L) ^ 2 + t * ((xc - xa) * (xb - xc)) + t * (1 - t) * (xc - xj) ^ 2 := by
    rw [hj]; ring
  have h4 : L - (yj + t * (yc - yj)) ≤ (1 - t) * (L - yj) := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 lc)]
  have h5 : (L - (yj + t * (yc - yj))) ^ 2 ≤ ((1 - t) * (L - yj)) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  have h6 : ((1 - t) * (L - yj)) ^ 2 ≤ (1 - t) * (yj - L) ^ 2 := by
    have : 0 ≤ t * (1 - t) * (yj - L) ^ 2 := mul_nonneg (mul_nonneg t0.le (by linarith)) (sq_nonneg _)
    nlinarith
  have h7 : (L - (yj + t * (yc - yj))) ^ 2 = (yj + t * (yc - yj) - L) ^ 2 := by ring
  linarith

/-- **Nobody between the ends passes a top robot, for every number of robots**, whether the ends are level or not (`FiveGoal.fiveGoal_behind` is this for five robots and ends
that are not level).  `z` is on the highest level. -/
theorem sixGoal_behind (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (h : o * p j 0 < o * p z 0) :
    o * step5 χ n m col τ s p j 0 < o * p z 0 := by
  by_cases hσ : j ∈ τ
  swap
  · rw [show step5 χ n m col τ s p j = p j from ite_eq_right hσ]; exact h
  have e : step5 χ n m col τ s p j = destOf (revisedFive χ) col (s j) p j := ite_eq_left hσ
  have K := dest5_kind (col := col) (Fin.pos (col j)) hχ hp (hs j) j
  rw [← e] at K
  generalize step5 χ n m col τ s p j = x at K
  have ne : p z 0 ≠ p j 0 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
  rcases K with h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, -, -, -⟩
  · rw [h1]; exact h
  · refine absurd (fun k hk => ?_) n2
    rcases h1 k hk with h2 | ⟨h2, h3⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h2, lt_of_le_of_ne h3 fun h4 => hk (hp (P_ext h2 h4.symm))⟩
  · refine absurd (fun k hk => ?_) n1
    rcases h1 k hk with h2 | ⟨h2, h3⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h2, lt_of_le_of_ne h3 fun h4 => hk (hp (P_ext h2 h4.symm))⟩
  · linarith [(fiveGoal_abs ho (h1 z ne) h).1]
  · by_contra hno
    have hno := not_lt.1 hno
    obtain ⟨x1, x2⟩ := sixGoal_cols hab ((onCirc_iff hab).1 hx) (by linarith)
    have low : ∀ k, k ≠ a → k ≠ b → OnCirc (p a) (p b) (p k) → p k 1 < p a 1 := fun k h1 h2 h3 => hlow k (mem_bod.2 ⟨h1, h2, h3⟩)
    have hj0 : p a 0 ≤ p j 0 ∧ p j 0 ≤ p b 0 := by
      by_cases ja : j = a
      · rw [ja]; exact ⟨le_rfl, hab.le⟩
      by_cases jb : j = b
      · rw [jb]; exact ⟨hab.le, le_rfl⟩
      obtain ⟨h1, h2⟩ := sixGoal_cols hab ((onCirc_iff hab).1 hi) (by linarith [low j ja jb hi])
      exact ⟨h1.le, h2.le⟩
    have hz : p a 0 < p z 0 ∧ p z 0 < p b 0 := by
      rcases ho with rfl | rfl <;> constructor <;> linarith
    obtain ⟨k, kj, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp (i := j) (j := z) fun h' => ne (by rw [h'])
    have ck := si k kj hv
    have k0 : p k 0 = p j 0 + t * (p z 0 - p j 0) := by linarith
    have k1 : p k 1 = p j 1 + t * (p z 1 - p j 1) := by linarith
    have ka : k ≠ a := fun h' => by
      rw [h'] at k0 kj
      have : p a 0 < p j 0 := lt_of_le_of_ne hj0.1 fun h2 => by
        rw [← h2] at k0
        nlinarith [mul_pos t0 (sub_pos.2 hz.1)]
      nlinarith [mul_pos t0 (sub_pos.2 hz.1), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hj0.1)]
    have kb : k ≠ b := fun h' => by
      rw [h'] at k0
      nlinarith [mul_pos t0 (sub_pos.2 hz.2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hj0.2)]
    have lk := low k ka kb ck
    by_cases lj : p j 1 < p a 1
    · refine sixGoal_chord t0 t1 ((onCirc_iff hab).1 hi) (top a) hz.1 hz.2 ?_ (by rw [← k1]; exact lk)
      rw [← k0, ← k1]; exact (onCirc_iff hab).1 ck
    · nlinarith [mul_nonneg t0.le (sub_nonneg.2 (top j)), top j]

/-- **Nobody passes a top robot that is no end, the ends included**: who is on the side `o` of `z` before the round is there after it.  For every number of robots. -/
theorem sixGoal_side (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (ho : o = 1 ∨ o = -1) (h : o * p z 0 < o * p j 0) : o * p z 0 < o * step5 χ n m col τ s p j 0 := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  obtain ⟨b, hB⟩ := exists_outer hp j ho
  obtain ⟨e, hE⟩ := exists_outer hp j (fiveInside_neg ho)
  by_cases je : j = e
  · rw [← je] at hE; linarith [hE.le z]
  by_cases jb : j = b
  · rw [← jb] at hB
    by_cases hσ : j ∈ τ
    swap
    · rw [R.idle j hσ]; exact h
    by_cases hov : Over p j
    · linarith [(R.climb o j ho hb hB hσ hov).1]
    · rcases R.top o j ho hb hB hov with h1 | ⟨h1, -⟩ | ⟨-, c, -, h1, -, hA⟩
      · rw [h1]; exact h
      · linarith
      · have zj : z ≠ j := fun h' => by rw [h'] at h; exact lt_irrefl _ h
        have lz : p z 1 = p j 1 := le_antisymm (not_lt.1 fun h' => hov ⟨z, h'⟩) (top j)
        linarith [FiveRelays.row_partner hp hA zj lz (hB.le z)]
  · obtain ⟨n1, n2⟩ := fiveGoal_mid ho hB hE jb je
    have := sixGoal_behind (τ := τ) (col := col) hχ hp hs top n1 n2 (fiveInside_neg ho) (by linarith)
    linarith

/-- A robot between the ends keeps its place or ends the round below the top level: **no robot between the ends comes to the top level**, for every number of robots. -/
theorem sixGoal_inner (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) : step5 χ n m col τ s p j = p j ∨ step5 χ n m col τ s p j 1 < p z 1 := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have K := fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ (Or.inl rfl)
  rcases (top j).lt_or_eq with h | h
  · exact Or.inr (fiveGoal_low K top h)
  · obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := fiveGoal_high K (by rw [h]; exact top)
    · exact Or.inl h1
    · exact Or.inr (by rw [← h]; exact h1.1)

/-- **A top robot `z` between the ends sinks when it is active, if an end is on the top level and no other top robot is between the two**, for every number of robots. -/
theorem sixGoal_sink (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z) (hσ : z ∈ τ) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (le : p e 1 = p z 1)
    (next : ∀ k, k ≠ e → p k 1 = p z 1 → o * p k 0 ≤ o * p z 0) : FiveFirstPairSunk p z (step5 χ n m col τ s p z) := by
  have ez : e ≠ z := fun h => by
    rw [h] at he
    rcases ho with rfl | rfl
    · exact n1 he
    · exact n2 he
  have lt : o * p z 0 < o * p e 0 := by
    rcases he z ez.symm with h | ⟨-, h⟩
    · exact h
    · rw [le] at h; exact absurd h (lt_irrefl _)
  have hv : SeesOpaque p z e := by
    by_contra h
    obtain ⟨l, -, l2, ⟨t, t0, -, e0, e1⟩, -⟩ := StageInside.nearest hp h
    have h1 := next l l2 (by rw [e1, le]; ring)
    have h2 : o * p l 0 = o * p z 0 + t * (o * p e 0 - o * p z 0) := by rw [e0]; ring
    linarith [mul_pos t0 (sub_pos.2 lt)]
  obtain ⟨a, b, K, ⟨-, -, h1⟩ | ⟨h1, -⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho) top
  · rw [fiveGoal_hull_outer K he ez hv, le] at h1; exact absurd h1 (lt_irrefl _)
  · exact h1

/-- **The robot next to a top robot rests**, for every number of robots, or it sinks from the common level of the two ends of its view.  `z` is on the top level, `a` is a robot
that is not further on the side `o`, and `j` is lower than `z` and in the next column on the side `o`. -/
theorem sixGoal_nearest (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (az : a ≠ z) (ha : o * p a 0 ≤ o * p z 0) (hj : o * p z 0 < o * p j 0)
    (lj : p j 1 < p z 1) (near : ∀ k, o * p z 0 < o * p k 0 → ¬ o * p k 0 < o * p j 0) :
    step5 χ n m col τ s p j = p j ∨ (FiveFirstPairSunk p j (step5 χ n m col τ s p j) ∧
      ∃ a' b', a' ≠ j ∧ b' ≠ j ∧ p a' 1 = p j 1 ∧ p b' 1 = p j 1 ∧ ∀ i, o * p j 0 < o * p i 0 → o * p j 0 < o * p b' 0) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have zj : z ≠ j := fun h => by rw [h] at lj; exact lt_irrefl _ lj
  have hv : SeesOpaque p j z := by
    by_contra h
    obtain ⟨l, -, -, ⟨t, t0, t1, e0, -⟩, -⟩ := StageInside.nearest hp h
    have h2 : o * p l 0 = o * p j 0 + t * (o * p z 0 - o * p j 0) := by rw [e0]; ring
    exact near l (by nlinarith) (by nlinarith)
  have ray : ∀ i, i ≠ j → ∃ k, k ≠ j ∧ SeesOpaque p j k ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ o * p k 0 = o * p j 0 + t * (o * p i 0 - o * p j 0) ∧
      p k 1 = p j 1 + t * (p i 1 - p j 1) := fun i hi => by
    obtain ⟨k, kj, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp hi
    exact ⟨k, kj, hk, t, t0, t1, by linear_combination o * e0, by linarith⟩
  obtain ⟨k, kj, hk, t, t0, t1, k0, k1⟩ := ray a fun h => by rw [h] at ha; linarith
  have xk : o * p k 0 ≤ o * p z 0 := not_lt.1 fun h => near k h (by nlinarith)
  have kz : k ≠ z := fun h => by
    rw [h] at k0 k1
    rcases t1.lt_or_eq with t1 | t1
    · nlinarith [top a]
    · rw [t1] at k0 k1
      refine az (hp (P_ext ?_ (by linarith)))
      rcases ho with rfl | rfl <;> linarith
  obtain ⟨a', b', K, h⟩ := fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho
  have far : a' ≠ z := fun h => by
    rcases K.left k kj hk with h1 | ⟨h1, h2⟩
    · rw [h] at h1; linarith
    · rw [h] at h1 h2; exact kz (hp (P_ext h1 (le_antisymm (top k) h2)))
  have out : ∀ i, o * p j 0 < o * p i 0 → o * p j 0 < o * p b' 0 := fun i hi => by
    obtain ⟨k, kj, hk, t, t0, -, k0, -⟩ := ray i fun h => by rw [h] at hi; exact lt_irrefl _ hi
    have h1 := mul_pos t0 (sub_pos.2 hi)
    rcases K.right k kj hk with h2 | ⟨h2, -⟩
    · linarith
    · rw [← h2]; linarith
  have bz : (∃ i, o * p j 0 < o * p i 0) → b' ≠ z := fun ⟨i, hi⟩ h => by
    have := out i hi; rw [h] at this; linarith
  rcases h with ⟨h1, h2, h3⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -, -, h2⟩
  · exact Or.inr ⟨h1, a', b', K.na, K.nb, h2.symm, h3.symm, out⟩
  · linarith [h1 z zj hv]
  · exact Or.inl h1
  · obtain ⟨b, hB⟩ := exists_outer hp j ho
    have jb : j ≠ b := fun h => by
      rw [← h] at hB
      rcases ho with rfl | rfl
      · exact n1 hB
      · exact n2 hB
    rcases h2 z zj hv with h3 | h3 | h3
    · exact absurd h3.symm far
    · rcases hB j jb with h4 | ⟨h4, h5⟩
      · exact absurd h3.symm (bz ⟨b, h4⟩)
      · -- the end is below `j` in its column, and `j` sees somebody there
        obtain ⟨k, kj, hk, t, -, -, k0, -⟩ := ray b (Ne.symm jb)
        rw [h4, sub_self, mul_zero, add_zero] at k0
        rw [h4] at hj
        rcases K.right k kj hk with h6 | ⟨h6, -⟩
        · rw [k0, ← h3] at h6; linarith
        · rw [← h3] at h6; rw [h6] at k0; linarith
    · linarith [top a']

/-- **Only ends are on the top level**, and `f`, the end of the side `o`, is one of them. -/
structure SixGoalClear (o : ℝ) (p : Config n) (f : Fin n) : Prop where
  out : Outer o p f
  top : ∀ i, p i 1 ≤ p f 1
  low : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → p i 1 < p f 1

/-- In such a state no end goes inwards, unless the ends are level. -/
theorem sixGoal_noDeparture {q : Config n} (R : Round τ p q) (hb : Broad p) (hL : ¬ Level p) (H : SixGoalClear o p f) : ¬ Departure p q := by
  rintro ⟨o', e, ho', he, hlt⟩
  have hσ : e ∈ τ := by
    by_contra h; rw [R.idle e h] at hlt; exact lt_irrefl _ hlt
  have hov : ¬ Over p e := fun h => lt_asymm hlt (R.climb o' e ho' hb he hσ h).1
  have te : ∀ i, p i 1 ≤ p e 1 := fun i => not_lt.1 fun h => hov ⟨i, h⟩
  rcases R.top o' e ho' hb he hov with h | ⟨h, -⟩ | ⟨-, c, ce, -, lc, -⟩
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact lt_asymm h hlt
  have hc : Outer 1 p c ∨ Outer (-1) p c := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    linarith [H.low c h1 h2, te f]
  have hc' : Outer (-o') p c := by
    rcases ho' with rfl | rfl <;> rcases hc with h | h
    · exact absurd (outer_unique h he) ce
    · exact h
    · rw [neg_neg]; exact h
    · exact absurd (outer_unique h he) ce
  exact hL (fiveGoal_level ho' he hc' ce te lc)

/-- **Such a state lasts until the ends are level.** -/
theorem sixGoal_clearNext (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (H : SixGoalClear o p f) : SixGoalClear o (step5 χ n m col τ s p) f := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have hd := sixGoal_noDeparture R hb hL H
  have hov : ¬ Over p f := fun ⟨i, h⟩ => not_lt.2 (H.top i) h
  have lf : step5 χ n m col τ s p f 1 = p f 1 := by
    rcases R.top o f ho hb H.out hov with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact h
    · exact absurd ⟨o, f, ho, H.out, h⟩ hd
  obtain ⟨e, hE⟩ := exists_outer hp f (fiveInside_neg ho)
  have mid : ∀ i, i ≠ f → i ≠ e → step5 χ n m col τ s p i 1 < p f 1 := fun i h1 h2 => by
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.out hE h1 h2
    rcases sixGoal_inner (τ := τ) (col := col) hχ hp hb hs H.top n1 n2 with h | h
    · rw [h]; exact H.low i n1 n2
    · exact h
  have le : step5 χ n m col τ s p e 1 ≤ p f 1 := by
    by_cases hσ : e ∈ τ
    swap
    · rw [R.idle e hσ]; exact H.top e
    by_cases h : Over p e
    · obtain ⟨-, ⟨j, -, h1⟩, -⟩ := R.climb (-o) e (fiveInside_neg ho) hb hE hσ h
      rw [h1]; exact H.top j
    · rcases R.top (-o) e (fiveInside_neg ho) hb hE h with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1]; exact H.top e
      · rw [h1]; exact H.top e
      · exact absurd ⟨-o, e, fiveInside_neg ho, hE, h1⟩ hd
  refine ⟨R.outer hb hd ho H.out, fun i => ?_, fun i n1 n2 => ?_⟩
  · rw [lf]
    by_cases h1 : i = f
    · rw [h1, lf]
    by_cases h2 : i = e
    · rw [h2]; exact le
    exact (mid i h1 h2).le
  · rw [lf]
    have q1 := R.outer hb hd ho H.out
    have q2 := R.outer hb hd (fiveInside_neg ho) hE
    refine mid i (fun h => ?_) fun h => ?_
    · rw [h] at n1 n2
      rcases ho with rfl | rfl
      · exact n1 q1
      · exact n2 q1
    · rw [h] at n1 n2
      rcases ho with rfl | rfl
      · exact n2 q2
      · rw [neg_neg] at q2; exact n1 q2

/-- A robot between the ends keeps its place, or ends the round strictly further in than the old place of the end. -/
theorem sixGoal_strict {q : Config n} (R : Round τ p q) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    q j = p j ∨ o * q j 0 < o * p e 0 := by
  rcases R.mid j n1 n2 with h | ⟨h1, -, h3⟩ | ⟨a, b, -, -, -, xa, xb, -, -⟩
  · exact Or.inl h
  · right
    by_cases hc : p e 0 = p j 0
    · have := h3 o ho fun r => by rw [← hc]; exact he.le r
      rw [hc]; exact this
    · have lt : o * p j 0 < o * p e 0 := lt_of_le_of_ne (he.le j) fun h => hc (by rcases ho with rfl | rfl <;> linarith)
      linarith [(fiveGoal_abs ho (h1 e hc) lt).1]
  · right
    have h1 := he.le a
    have h2 := he.le b
    rcases ho with rfl | rfl <;> linarith

theorem sixGoal_within {q : Config n} (R : Round τ p q) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    o * q j 0 ≤ o * p e 0 := by
  rcases sixGoal_strict R n1 n2 ho he with h | h
  · rw [h]; exact he.le j
  · exact h.le

/-- **The end of a side stays the end, if it does not go inwards**, whatever the other end does. -/
theorem sixGoal_outer {q : Config n} (R : Round τ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (h : ¬ FiveLosses.DepartsAt o p q) :
    Outer o q e ∧ o * p e 0 ≤ o * q e 0 := by
  have h1 : o * p e 0 ≤ o * q e 0 := not_lt.1 fun h' => h ⟨e, he, h'⟩
  refine ⟨fun k ke => ?_, h1⟩
  have h2 : q e = p e ∨ o * p e 0 < o * q e 0 := by
    by_cases hσ : e ∈ τ
    swap
    · exact Or.inl (R.idle e hσ)
    by_cases hov : Over p e
    · exact Or.inr (R.climb o e ho hb he hσ hov).1
    · rcases R.top o e ho hb he hov with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inl h3
      · exact Or.inr h3
      · linarith
  by_cases ha : Outer (-o) p k
  · have xk := outer_opp hb ho he ha
    left
    refine lt_of_lt_of_le ?_ h1
    by_cases hσ : k ∈ τ
    swap
    · rw [R.idle k hσ]; exact xk
    by_cases hov : Over p k
    · linarith [(R.climb (-o) k (fiveInside_neg ho) hb ha hσ hov).1]
    · rcases R.top (-o) k (fiveInside_neg ho) hb ha hov with h3 | ⟨h3, -⟩ | ⟨-, c, -, h3, -⟩
      · rw [h3]; exact xk
      · linarith
      · linarith [he.le c]
  · have n : ¬ Outer 1 p k ∧ ¬ Outer (-1) p k := by
      have h3 : ¬ Outer o p k := fun h' => ke (outer_unique h' he)
      rcases ho with rfl | rfl
      · exact ⟨h3, ha⟩
      · exact ⟨by rwa [neg_neg] at ha, h3⟩
    rcases sixGoal_strict R n.1 n.2 ho he with h3 | h3
    · rw [h3]
      rcases h2 with h2 | h2
      · rw [h2]; exact he k ke
      · exact Or.inl (by linarith [he.le k])
    · exact Or.inl (h3.trans_le h1)

/-- **A side with two robots**: `e` is the end of the side `o` and on the top level, `z` is the next top robot, `j` is the only other robot further out than `z`, and it is in the
third of the way next to `z`. -/
structure SixGoalTwo (o : ℝ) (p : Config n) (e z j : Fin n) : Prop where
  he : Outer o p e
  top : ∀ i, p i 1 ≤ p z 1
  le : p e 1 = p z 1
  next : ∀ k, k ≠ e → p k 1 = p z 1 → o * p k 0 ≤ o * p z 0
  je : j ≠ e
  gap : o * p z 0 < o * p j 0
  near : 3 * (o * p j 0 - o * p z 0) ≤ o * p e 0 - o * p z 0

/-- **From a side with two robots the end does not go inwards**, for every number of robots. -/
theorem SixGoalTwo.stay (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (H : SixGoalTwo o p e z j) (two : ∀ k, o * p z 0 < o * p k 0 → k = e ∨ k = j) : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := by
  rintro ⟨e', he', hlt⟩
  rw [outer_unique he' H.he] at hlt
  obtain ⟨c, h, G⟩ := fiveGoal_go hχ hp hb hs hL ho H.he hlt
  have h1 := H.next c G.ce (by rw [G.lc, H.le])
  have h2 := H.gap
  have h3 := H.he.le j
  have h4 : o * p c 0 = o * p z 0 := by
    refine le_antisymm h1 (not_lt.1 fun h' => ?_)
    exact fiveGoal_level_block ho h' (by linarith) (by rw [G.lc, H.le]) G.lc.symm (StageInside.sees_symm G.sc)
  have h5 := G.x1
  have h6 := G.x2
  have h7 := H.near
  rcases two h (by linarith) with h8 | h8
  · exact G.he h8
  · rw [h8] at h6; linarith

/-- **Such a side stays as it is while `z` rests**: the robot `j` rests. -/
theorem SixGoalTwo.next_round (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (H : SixGoalTwo o p e z j) (two : ∀ k, o * p z 0 < o * p k 0 → k = e ∨ k = j) (hz : step5 χ n m col τ s p z = p z)
    (top : ∀ i, step5 χ n m col τ s p i 1 ≤ p z 1) :
    SixGoalTwo o (step5 χ n m col τ s p) e z j := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have hd := H.stay (col := col) (τ := τ) hχ hp hb hs hL ho two
  have g := H.gap
  have hn := H.near
  have ze : z ≠ e := fun h => by rw [← h] at hn; linarith
  have zj : z ≠ j := fun h => by rw [h] at g; exact lt_irrefl _ g
  have lj : p j 1 < p z 1 := lt_of_le_of_ne (H.top j) fun h => not_lt.2 (H.next j H.je h) g
  have xe : o * p j 0 < o * p e 0 := by linarith
  obtain ⟨a, ha⟩ := exists_outer hp z (fiveInside_neg ho)
  have az : a ≠ z := fun h => hL (by rw [h] at ha; exact fiveGoal_level ho H.he ha ze (by rw [H.le]; exact H.top) H.le.symm)
  have ja : j ≠ a := fun h => by rw [← h] at ha; linarith [ha.le z]
  have ea : e ≠ a := fun h => by rw [← h] at ha; linarith [ha.le z]
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he ha H.je ja
  have hj : step5 χ n m col τ s p j = p j := by
    rcases sixGoal_nearest (τ := τ) (col := col) hχ hp hb hs H.top n1 n2 ho az (by linarith [ha.le z]) g lj (fun k k1 k2 => by
        rcases two k k1 with h | h
        · rw [h] at k2; exact lt_asymm k2 xe
        · rw [h] at k2; exact lt_irrefl _ k2) with h | ⟨-, a', b', -, h1, -, h2, h3⟩
    · exact h
    · have h4 := h3 e xe
      rcases two b' (by linarith) with h | h
      · rw [h, H.le] at h2; exact absurd h2 lj.ne'
      · exact absurd h h1
  have hov : ¬ Over p e := fun ⟨i, h⟩ => not_lt.2 (H.top i) (by rw [← H.le]; exact h)
  have h1 : o * p e 0 ≤ o * step5 χ n m col τ s p e 0 := not_lt.1 fun h => hd ⟨e, H.he, h⟩
  have h2 : step5 χ n m col τ s p e 1 = p e 1 := by
    rcases R.top o e ho hb H.he hov with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact h
    · linarith
  have old : ∀ k, k ≠ e → step5 χ n m col τ s p k 1 = p z 1 → k ≠ a → step5 χ n m col τ s p k = p k := fun k k1 k2 k3 => by
    obtain ⟨m1, m2⟩ := fiveGoal_mid ho H.he ha k1 k3
    exact (sixGoal_inner (τ := τ) (col := col) hχ hp hb hs H.top m1 m2).resolve_right (by rw [k2]; exact lt_irrefl _)
  have side : ∀ k, o * p k 0 ≤ o * p e 0 → k ≠ e → o * step5 χ n m col τ s p k 0 ≤ o * p e 0 ∧ (k = a → o * step5 χ n m col τ s p k 0 ≤ o * p z 0) := fun k _ ke => by
    by_cases ka : k = a
    · have za : o * p a 0 ≤ o * p z 0 := by linarith [ha.le z]
      suffices h : o * step5 χ n m col τ s p a 0 ≤ o * p z 0 by rw [ka]; exact ⟨h.trans (by linarith), fun _ => h⟩
      by_cases h' : a ∈ τ
      swap
      · rw [R.idle a h']; exact za
      by_cases h3 : Over p a
      · linarith [(R.climb (-o) a (fiveInside_neg ho) hb ha h' h3).1]
      · exact absurd (fiveGoal_level ho H.he ha ea.symm (by rw [H.le]; exact H.top) (le_antisymm (by rw [H.le]; exact H.top a)
          (not_lt.1 fun h4 => h3 ⟨e, h4⟩))) hL
    · obtain ⟨m1, m2⟩ := fiveGoal_mid ho H.he ha ke ka
      exact ⟨sixGoal_within R m1 m2 ho H.he, fun h => absurd h ka⟩
  refine ⟨fun k ke => ?_, fun i => by rw [hz]; exact top i, by rw [h2, hz, H.le], fun k k1 k2 => ?_, H.je, by rw [hz, hj]; exact g, by rw [hz, hj]; linarith⟩
  · by_cases hc : o * step5 χ n m col τ s p k 0 < o * step5 χ n m col τ s p e 0
    · exact Or.inl hc
    exfalso
    by_cases ka : k = a
    · linarith [(side k (H.he.le k) ke).2 ka]
    obtain ⟨m1, m2⟩ := fiveGoal_mid ho H.he ha ke ka
    have h3 : o * p k 0 < o * p e 0 := by
      rcases H.he k ke with h | ⟨-, h⟩
      · exact h
      · rw [H.le] at h; exact absurd h (not_lt.2 (H.top k))
    have h4 := sixGoal_behind (τ := τ) (col := col) hχ hp hs (z := e) (by rw [H.le]; exact H.top) m1 m2 ho h3
    linarith
  · rw [hz] at k2 ⊢
    by_cases ka : k = a
    · exact (side k (H.he.le k) k1).2 ka
    · have h3 := old k k1 k2 ka
      rw [h3] at k2 ⊢; exact H.next k k1 k2

/-- **The state after a climb**: the end `e` of the side `o` climbs to the top level, and no top robot is further out than `z`: it goes out by at least twice its distance from `z`. -/
theorem sixGoal_arrive (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hσ : e ∈ τ)
    (low : p e 1 < p z 1) (next : ∀ k, p k 1 = p z 1 → o * p k 0 ≤ o * p z 0) (up : step5 χ n m col τ s p e 1 = p z 1) :
    3 * (o * p e 0 - o * p z 0) ≤ o * step5 χ n m col τ s p e 0 - o * p z 0 := by
  obtain ⟨k, sk, lk⟩ : ∃ k, SeesOpaque p e k ∧ p k 1 = p z 1 := by
    have ze : z ≠ e := fun h => by rw [h] at low; exact lt_irrefl _ low
    rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) hp hb ho he ze (τ := τ) hs with h | ⟨-, h⟩ | ⟨⟨y, hy, h⟩, -⟩
    · rw [h] at up; exact absurd up low.ne
    · exact absurd h (lt_asymm ((round5 (col := col) hχ hp (σ := τ) hs).climb o e ho hb he hσ ⟨z, low⟩).1)
    · rcases hy with rfl | ⟨-, hy⟩
      · exact absurd (h.symm.trans up) low.ne
      · exact ⟨y, hy, h.symm.trans up⟩
  have h1 := (fiveGoal_far (col := col) (χ := χ) hp hb hs ho he hσ ⟨z, low⟩ (Or.inr sk)).2.2
  linarith [next k lk, he.le z]

/-- **After such a climb the side is in the state `SixGoalTwo`**, for every number of robots. -/
theorem SixGoalTwo.arrive (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) (hσ : e ∈ τ) (top : ∀ i, p i 1 ≤ p z 1) (low : p e 1 < p z 1) (next : ∀ k, p k 1 = p z 1 → o * p k 0 ≤ o * p z 0) (je : j ≠ e)
    (gap : o * p z 0 < o * p j 0) (hz : step5 χ n m col τ s p z = p z) (top' : ∀ i, step5 χ n m col τ s p i 1 ≤ p z 1) (up : step5 χ n m col τ s p e 1 = p z 1) :
    SixGoalTwo o (step5 χ n m col τ s p) e z j := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have out := (R.climb o e ho hb he hσ ⟨z, low⟩).1
  have hd : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := by
    rintro ⟨e', he', hlt⟩
    rw [outer_unique he' he] at hlt; exact lt_asymm hlt out
  obtain ⟨a, ha⟩ := exists_outer hp z (fiveInside_neg ho)
  have za := ha.le z
  have xj := he.le j
  have ja : j ≠ a := fun h => by rw [← h] at za; linarith
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he ha je ja
  have far := sixGoal_arrive (col := col) hχ hp hb hs ho he hσ low next up
  have qj := sixGoal_within R n1 n2 ho he
  have pj := sixGoal_side (τ := τ) (col := col) hχ hp hb hs top ho gap
  refine ⟨(sixGoal_outer R hb ho he hd).1, fun i => by rw [hz]; exact top' i, by rw [up, hz], fun k ke hk => ?_, je, by rw [hz]; exact pj, by rw [hz]; linarith⟩
  rw [hz] at hk ⊢
  by_cases ka : k = a
  · rw [ka] at hk ⊢
    by_cases h' : a ∈ τ
    swap
    · rw [R.idle a h']; linarith
    by_cases h3 : Over p a
    · linarith [(R.climb (-o) a (fiveInside_neg ho) hb ha h' h3).1]
    · refine not_lt.1 fun h4 => ?_
      obtain ⟨c, h, G⟩ := fiveGoal_go (col := col) (τ := τ) hχ hp hb hs hL (fiveInside_neg ho) ha (by linarith)
      linarith [G.dep, G.xc, top a]
  · obtain ⟨m1, m2⟩ := fiveGoal_mid ho he ha ke ka
    have h3 := (sixGoal_inner (τ := τ) (col := col) hχ hp hb hs top m1 m2).resolve_right (by rw [hk]; exact lt_irrefl _)
    rw [h3] at hk ⊢; exact next k hk

end Round

/-! ## Runs -/

section Runs

variable {n m N D : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {e f j z : Fin n} {χ : Choice} {t u : ℕ → ℕ} {r r' T : ℕ}

/-- **The two sides of a top robot are fixed**: as long as `z` keeps its place on the top level, whoever is on one side of it stays on this side. -/
theorem sixGoal_sides (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hrr : r ≤ r') (hz : ∀ k, r ≤ k → k ≤ r' → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ r' → ∀ i, c k i 1 ≤ c r z 1) (ho : o = 1 ∨ o = -1) (h : o * c r z 0 < o * c r j 0) : o * c r z 0 < o * c r' j 0 := by
  induction r', hrr using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have h1 := ih (fun l a b => hz l a (by omega)) fun l a b => top l a (by omega)
    have e := hz k hk (by omega)
    obtain ⟨s, hs, es⟩ := hr.step k
    have := sixGoal_side (z := z) (j := j) (col := col) (τ := σ k) hχ (hr.inj k) (run_broad hχ hr hb k hk) hs (by rw [e]; exact top k hk (by omega)) ho (by rw [e]; exact h1)
    rw [← es, e] at this
    exact this

/-- **When only ends are on the top level, the ends are level after at most `2 n + 1` epochs**, for every number of robots. -/
theorem sixGoal_over (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hE : Epochs σ N t u) (hb : Broad (c (t 0))) (H : SixGoalClear o (c (t 0)) f)
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r)) : N ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have key : ∀ r, t 0 ≤ r → r ≤ t N → SixGoalClear o (c r) f := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => H
    | succ r h ih =>
      intro h'
      obtain ⟨s, hs, es⟩ := hr.step r
      rw [es]
      exact sixGoal_clearNext hχ (hr.inj r) (run_broad hχ hr hb r h) hs (hL r h (by omega)) ho (ih (by omega))
  have h1 := epochs_before_level hχ hr f hN hE hL
  have h2 : departures c (t 1) (t N) = ∅ := Finset.filter_eq_empty_iff.2 fun r h => by
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h
    have h5 := (hE.mono (Nat.zero_le 1) hN).trans h3
    exact sixGoal_noDeparture (run_rounds hχ hr r) (run_broad hχ hr hb r h5) (hL r h5 h4) (key r h5 h4.le)
  unfold leaveCost at h1
  rw [h2, Finset.sum_empty] at h1
  exact h1

/-- **Before the ends are level, each of the two ends goes inwards in every `2 n + 3` epochs**, for every number of robots. -/
theorem sixGoal_departs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (f : Fin n) (hE : Epochs σ N t u) (hN : 2 * n + 3 ≤ N)
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r)) (ho : o = 1 ∨ o = -1) : ∃ r, t 1 ≤ r ∧ r < t N ∧ FiveLosses.DepartsAt o (c r) (c (r + 1)) := by
  by_contra hno
  push Not at hno
  have := FiveLosses.one_sided hχ hr f hE hL ho hno
  omega

/-- The rounds from `s` to `T - 1` in which the end of the side `o` goes inwards. -/
def sixGoalRounds (o : ℝ) (c : ℕ → Config n) (s T : ℕ) : Finset ℕ := (Finset.Ico s T).filter fun r => FiveLosses.DepartsAt o (c r) (c (r + 1))

/-- **At most `(2 n + 3) (D + 1)` epochs before the ends are level, if ONE of the two ends goes inwards in at most `D` rounds**, for every number of robots. -/
theorem sixGoal_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (f : Fin n) (hE : Epochs σ N t u) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r))
    (ho : o = 1 ∨ o = -1) (hD : (sixGoalRounds o c (t 0) (t N)).card ≤ D) : N < (2 * n + 3) * (D + 1) := by
  by_contra hN
  have hN := not_lt.1 hN
  have hK : ∀ i, i < D + 1 → (2 * n + 3) * (i + 1) ≤ N := fun i hi => (Nat.mul_le_mul_left _ (by omega : i + 1 ≤ D + 1)).trans hN
  have key : ∀ i, i < D + 1 → ∃ r, t ((2 * n + 3) * i) ≤ r ∧ r < t ((2 * n + 3) * (i + 1)) ∧ FiveLosses.DepartsAt o (c r) (c (r + 1)) := fun i hi => by
    have h0 := hK i hi
    rw [Nat.mul_succ] at h0 ⊢
    have hE' : Epochs σ (2 * n + 3) (fun l => t ((2 * n + 3) * i + l)) fun l => u ((2 * n + 3) * i + l) := fun l hl => hE _ (by omega)
    obtain ⟨r, h1, h2, h3⟩ := sixGoal_departs hχ hr f hE' le_rfl (fun r a b => hL r ((hE.mono (Nat.zero_le _) (by omega)).trans a) (b.trans_le (hE.mono h0 le_rfl))) ho
    exact ⟨r, (hE.mono (by omega) (by omega)).trans h1, h2, h3⟩
  choose! g hg using key
  have h1 : (Finset.range (D + 1)).card ≤ (sixGoalRounds o c (t 0) (t N)).card := by
    refine Finset.card_le_card_of_injOn g (fun i hi => ?_) fun i hi l hl hil => ?_
    · have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      obtain ⟨a, b, d⟩ := hg i hi
      have := hK i hi
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(hE.mono (Nat.zero_le _) ((Nat.mul_le_mul_left _ (Nat.le_succ i)).trans this)).trans a,
        b.trans_le (hE.mono this le_rfl)⟩, d⟩)
    · have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hl := Finset.mem_range.1 (Finset.mem_coe.1 hl)
      have lt : ∀ i l, i < l → l < D + 1 → g i < g l := fun i l h h' =>
        (hg i (h.trans h')).2.1.trans_le ((hE.mono (Nat.mul_le_mul_left _ h) ((Nat.mul_le_mul_left _ (Nat.le_succ l)).trans (hK l h'))).trans (hg l h').1)
      rcases lt_trichotomy i l with h | h | h
      · exact absurd hil (lt i l h hl).ne
      · exact h
      · exact absurd hil (lt l i h hi).ne'
  rw [Finset.card_range] at h1
  omega

/-- **What is left of the first step**: in every window without level ends one of the two ends goes inwards in at most `D` rounds.  A definition; OPEN for six robots or more. -/
def SixGoalFew (χ : Choice) (n D : ℕ) : Prop :=
  ∀ (m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c → ∀ s T, (∀ r, s ≤ r → r < T → ¬ Level (c r)) →
    ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ (sixGoalRounds o c s T).card ≤ D

/-- **From every start the ends are level within `(2 n + 3) (D + 1)` epochs, if `SixGoalFew χ n D`.** -/
theorem sixGoal_level (hχ : Chooser χ) (hn : 0 < n) (h : SixGoalFew χ n D) : FiveCircleFlagLeads χ n ((2 * n + 3) * (D + 1)) (fun _ _ _ _ => True) fun _ _ _ p => Level p := by
  intro m col σ c hr s T _ hT
  obtain ⟨t, t0, hN, hE⟩ := epochs_of_between hT
  by_contra hno
  push Not at hno
  have hL : ∀ r, t 0 ≤ r → r < t ((2 * n + 3) * (D + 1)) → ¬ Level (c r) := fun r h h' => hno r (t0 ▸ h) (by omega)
  obtain ⟨o, ho, hD⟩ := h m col σ c hr _ _ hL
  exact lt_irrefl _ (sixGoal_epochs hχ hr ⟨0, hn⟩ hE hL ho hD)

/-- **From a state in which only ends are on the top level, level ends within `2 n + 2` epochs**, for every number of robots. -/
theorem sixGoal_clear (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hb : Broad (c r)) (H : SixGoalClear o (c r) f)
    (hT : EpochsBetween σ (2 * n + 2) r T) : ∃ v, r ≤ v ∧ v ≤ T ∧ Level (c v) := by
  obtain ⟨t, t0, hN, hE⟩ := epochs_of_between hT
  by_contra hno
  push Not at hno
  have := sixGoal_over hχ hr ho hE (by rw [t0]; exact hb) (by rw [t0]; exact H) fun r h h' => hno r (t0 ▸ h) (by omega)
  omega

/-- **A side with two robots after a climb does not lose its end again**, for every number of robots: while `z` rests on the top level and the ends are not level.  The hypothesis `two` is about the end
of the window: only `e` and `j` are further out than `z` there, so it is so in the whole window (`sixGoal_sides`). -/
theorem sixGoal_twoStays (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c r z 1) (ho : o = 1 ∨ o = -1) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) (H : SixGoalTwo o (c r) e z j)
    (two : ∀ l, o * c r z 0 < o * c T l 0 → l = e ∨ l = j) :
    ∀ k, r ≤ k → k ≤ T → SixGoalTwo o (c k) e z j ∧ (k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1))) := by
  have hB := run_broad hχ hr hb
  have two' : ∀ k, r ≤ k → k ≤ T → ∀ l, o * c k z 0 < o * c k l 0 → l = e ∨ l = j := fun k h1 h2 l h => by
    refine two l ?_
    have h3 := sixGoal_sides (r := k) (r' := T) (z := z) (j := l) hχ hr (hB k h1) h2 (fun a b d => by rw [hz a (h1.trans b) d, hz k h1 h2])
      (fun a b d => by rw [hz k h1 h2]; exact top a (h1.trans b) d) ho h
    rwa [hz k h1 h2] at h3
  have go : ∀ k, r ≤ k → k < T → SixGoalTwo o (c k) e z j → SixGoalTwo o (c (k + 1)) e z j ∧ ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := fun k h1 h2 h => by
    obtain ⟨s, hs, es⟩ := hr.step k
    have zk := hz k h1 h2.le
    have zk' := hz (k + 1) (by omega) h2
    have tw := two' k h1 h2.le
    rw [es]
    exact ⟨h.next_round hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho tw (by rw [← es, zk, zk']) (by rw [← es, zk]; exact top (k + 1) (by omega) h2),
      h.stay hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho tw⟩
  have all : ∀ k, r ≤ k → k ≤ T → SixGoalTwo o (c k) e z j := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => H
    | succ k hk ih => exact fun h => (go k hk h (ih (by omega))).1
  exact fun k h1 h2 => ⟨all k h1 h2, fun h3 => (go k h1 h3 (all k h1 h2)).2⟩

end Runs

/-! ## Six robots: the state after an end went inside is another one -/

section Example

open FourRise (brk_two)

variable {χ : Choice}

/-- **The start of the example**: a false pair on top, robots `0` and `1`; robot `2` on the heir place of robot `0`; and three robots behind it on one line, as seen from robot `0`. -/
def sixGoalStart : Config 6 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[3 - 4 * Real.cos (brk 2), -4 * Real.sin (brk 2)],
    !₂[4 - 5 * Real.cos (brk 2), -5 * Real.sin (brk 2)], !₂[5 - 6 * Real.cos (brk 2), -6 * Real.sin (brk 2)]]

/-- What robot `0` sees of it. -/
def sixGoalView : Config 3 := ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)]]

/-- **`FiveGoal.fiveGoal_start` fails for six robots**, for every `Chooser χ`: a run of `step5 χ` in which the ends are not level and the left end goes inside in round `0`,
and round `0` is no state `FiveGoalWait`, for no side, no top robot and no end.  With five robots `fiveGoal_start` gives this state in every such round. -/
theorem sixGoal_noWait (hχ : Chooser χ) : ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧ Broad (c 0) ∧ ¬ Level (c 0) ∧
    Departure (c 0) (c 1) ∧ ∀ (o : ℝ) (u b : Fin 6), (o = 1 ∨ o = -1) → ¬ FiveGoalWait o (c 0) u b := by
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos (m := 2) (by norm_num)
  have h3 := brk_two.2.2
  have six : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by intro i; fin_cases i <;> simp
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by intro i; fin_cases i <;> simp
  have q0 : sixGoalStart 0 0 = -1 ∧ sixGoalStart 0 1 = 0 := by simp [sixGoalStart]
  have q1 : sixGoalStart 1 0 = 1 ∧ sixGoalStart 1 1 = 0 := by simp [sixGoalStart]
  have q2 : sixGoalStart 2 0 = -Real.cos (brk 2) ∧ sixGoalStart 2 1 = -Real.sin (brk 2) := by simp [sixGoalStart]
  have q3 : sixGoalStart 3 0 = 3 - 4 * Real.cos (brk 2) ∧ sixGoalStart 3 1 = -4 * Real.sin (brk 2) := by simp [sixGoalStart]
  have q4 : sixGoalStart 4 0 = 4 - 5 * Real.cos (brk 2) ∧ sixGoalStart 4 1 = -5 * Real.sin (brk 2) := by simp [sixGoalStart]
  have q5 : sixGoalStart 5 0 = 5 - 6 * Real.cos (brk 2) ∧ sixGoalStart 5 1 = -6 * Real.sin (brk 2) := by simp [sixGoalStart]
  have v0 : sixGoalView 0 = sixGoalStart 0 := rfl
  have v1 : sixGoalView 1 = sixGoalStart 1 := rfl
  have v2 : sixGoalView 2 = sixGoalStart 2 := rfl
  generalize hC : Real.cos (brk 2) = C at *
  generalize hS : Real.sin (brk 2) = S at *
  have inj : Function.Injective sixGoalStart := by
    intro i j h
    have g0 := congrArg (fun q : P => q 0) h
    have g1 := congrArg (fun q : P => q 1) h
    simp only at g0 g1
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six j with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2] at g0 g1; linarith)
  have injv : Function.Injective sixGoalView := by
    intro i j h
    have g0 := congrArg (fun q : P => q 0) h
    simp only at g0
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [v0, v1, v2, q0.1, q1.1, q2.1] at g0; linarith)
  have left : ∀ i, i ≠ 0 → sixGoalStart 0 0 < sixGoalStart i 0 := fun i hi => by
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    all_goals simp only [q0.1, q1.1, q2.1, q3.1, q4.1, q5.1]; linarith
  have right : ∀ i, i ≠ 5 → sixGoalStart i 0 < sixGoalStart 5 0 := fun i hi => by
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hi
      | (simp only [q0.1, q1.1, q2.1, q3.1, q4.1, q5.1]; linarith)
  have hid : ∀ (i : Fin 6) (t : ℝ), i ≠ 0 → i ≠ 2 → 1 < t → sixGoalStart i 0 = -1 + t * (1 - C) → sixGoalStart i 1 = -t * S → ¬ SeesOpaque sixGoalStart 0 i := fun i t i0 i2 ht e0 e1 h => by
    have t0 : t ≠ 0 := by linarith
    refine h 2 (by decide) (fun h => i2 h.symm) ⟨1 - 1 / t, 1 / t, by rw [sub_pos, div_lt_one (by linarith)]; exact ht, by positivity, by ring, ?_⟩
    refine P_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q0.1, e0, q2.1]; field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q0.2, e1, q2.2]; field_simp; ring
  have s01 : SeesOpaque sixGoalStart 0 1 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [q0.2, q1.2] at e1
    rcases six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact l1 rfl
    · exact l2 rfl
    all_goals simp only [q2.2, q3.2, q4.2, q5.2] at e1; linarith
  have s02 : SeesOpaque sixGoalStart 0 2 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [q0.2, q2.2] at e1
    rcases six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact l1 rfl
    · rw [q1.2] at e1; nlinarith
    · exact l2 rfl
    all_goals simp only [q3.2, q4.2, q5.2] at e1; nlinarith
  have w01 : SeesOpaque sixGoalView 0 1 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [v0, v1, q0.2, q1.2] at e1
    rcases three l with rfl | rfl | rfl
    · exact l1 rfl
    · exact l2 rfl
    · rw [v2, q2.2] at e1; linarith
  have w02 : SeesOpaque sixGoalView 0 2 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [v0, v2, q0.2, q2.2] at e1
    rcases three l with rfl | rfl | rfl
    · exact l1 rfl
    · rw [v1, q1.2] at e1; nlinarith
    · exact l2 rfl
  let col : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 1]
  let col' : Fin 3 → Fin 2 := ![0, 0, 1]
  have V : globalView col sixGoalStart 0 = globalView col' sixGoalView 0 := by
    ext x
    constructor
    · intro h
      obtain ⟨l, h1, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h1
      rcases six l with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide, w01⟩, rfl⟩
      · exact Finset.mem_image.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide, w02⟩, rfl⟩
      · exact absurd h2 (hid 3 4 (by decide) (by decide) (by norm_num) (by rw [q3.1]; ring) (by rw [q3.2]))
      · exact absurd h2 (hid 4 5 (by decide) (by decide) (by norm_num) (by rw [q4.1]; ring) (by rw [q4.2]))
      · exact absurd h2 (hid 5 6 (by decide) (by decide) (by norm_num) (by rw [q5.1]; ring) (by rw [q5.2]))
    · intro h
      obtain ⟨l, h1, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 h1
      rcases three l with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide, s01⟩, rfl⟩
      · exact Finset.mem_image.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide, s02⟩, rfl⟩
  have G : sixGoalStart 0 0 < rule5By χ (sixGoalStart 0) (globalView col sixGoalStart 0) 0 := by
    rw [V, ← v0]
    have rad : radius (sixGoalView 0) (sixGoalView 1) = 1 := by
      rw [radius_of (by rw [v0, v1, q0.1, q1.1]; norm_num), v0, v1, q0.1, q1.1]; norm_num
    refine fiveNextPair_goes (col := col') χ (a := 0) (b := 1) (j := 2) (by rw [v0, v1, q0.2, q1.2]) (fun i hi => ?_) (fun i hi => ?_) (by decide) w01
      (fun i i0 i1 _ => ?_) (by decide) w02 ?_ ⟨1, 2, by decide, by decide, w01, w02, by decide⟩
    · rcases three i with rfl | rfl | rfl
      · exact absurd rfl hi
      · rw [v0, v1, q0.1, q1.1]; norm_num
      · rw [v0, v2, q0.1, q2.1]; linarith
    · rcases three i with rfl | rfl | rfl
      · rw [v0, v1, q0.1, q1.1]; norm_num
      · exact absurd rfl hi
      · rw [v1, v2, q1.1, q2.1]; linarith
    · rcases three i with rfl | rfl | rfl
      · exact absurd rfl i0
      · exact absurd rfl i1
      · refine ⟨by rw [v2, v0, q2.2, q0.2]; linarith, ?_⟩
        unfold OnCirc midX
        rw [rad, v0, v1, v2, q0.1, q0.2, q1.1, q2.1, q2.2]
        linear_combination h3
    · refine Prod.ext ?_ ?_
      · simp only [Program.unit, polar]
        rw [rad]; unfold midX
        rw [v0, v1, v2, q0.1, q1.1, q2.1, hC]; norm_num
      · simp only [Program.unit, polar]
        rw [rad, v0, v2, q0.2, q2.2, hS]; norm_num
  have tw : Twice col := by unfold Twice; decide
  have hs : ∀ i : Fin 6, (fun _ => 1 : Fin 6 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 6 → ℝ) i = -1 := fun _ => Or.inl rfl
  have hr := fiveNextPair_isRun (col := col) hχ tw (fiveNextPair_sched (A := {0}) ⟨0, by simp⟩) (s := fun _ _ => 1) (fun _ => hs) inj
  have O0 : Outer (-1) sixGoalStart 0 := fun i hi => Or.inl (by linarith [left i hi])
  have O5 : Outer 1 sixGoalStart 5 := fun i hi => Or.inl (by linarith [right i hi])
  refine ⟨col, _, _, hr, ⟨0, 1, left 1 (by decide)⟩, ?_, ⟨-1, 0, Or.inr rfl, O0, ?_⟩, ?_⟩
  · rintro ⟨a, b, ⟨h1, h2⟩, h4⟩
    have ha : a = 0 := by
      by_contra ha
      by_cases hb : b = 0
      · rw [hb] at h1; exact lt_asymm h1 (left a ha)
      · exact lt_asymm (h2 0 (Ne.symm ha) (Ne.symm hb)).1 (left a ha)
    have hb : b = 5 := by
      by_contra hb
      by_cases ha : a = 5
      · rw [ha] at h1; exact lt_asymm h1 (right b hb)
      · exact lt_asymm (h2 5 (Ne.symm ha) (Ne.symm hb)).2 (right b hb)
    rw [ha, hb] at h4
    change sixGoalStart 0 1 = sixGoalStart 5 1 at h4
    rw [q0.2, q5.2] at h4; linarith
  · have efl : fl 1 sixGoalStart = sixGoalStart := by
      funext i; exact P_ext (by rw [flip_zero', one_mul]) (by rw [flip_one'])
    have e1 : fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) sixGoalStart 1 0 = Program.flip 1 (rule5By χ (fl 1 sixGoalStart 0)
        (globalView col (fl 1 sixGoalStart) 0)) := by
      rw [← dest5 (Or.inl rfl)]; exact ite_eq_left (by simp [fiveNextPairSched])
    show -1 * fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) sixGoalStart 1 0 0 < -1 * sixGoalStart 0 0
    rw [e1, flip_zero', one_mul, efl]
    linarith
  · intro o u b ho H
    have H : FiveGoalWait o sixGoalStart u b := H
    have t0 := H.top 0
    rcases ho with rfl | rfl
    · have hb : b = 5 := outer_unique H.hb O5
      rcases six u with rfl | rfl | rfl | rfl | rfl | rfl
      · have h1 := H.low 1 (by decide) (by rw [hb]; decide) (by rw [q0.1, q1.1]; norm_num)
        rw [q0.2, q1.2] at h1; exact lt_irrefl _ h1
      · exact absurd (H.one 3 4 (by decide) (by rw [hb]; decide) (by decide) (by rw [hb]; decide) (by rw [q1.1, q3.1]; linarith) (by rw [q1.1, q4.1]; linarith)) (by decide)
      all_goals simp only [q0.2, q2.2, q3.2, q4.2, q5.2] at t0; linarith
    · have hb : b = 0 := outer_unique H.hb O0
      have h1 := H.lt
      rw [hb, q0.2] at h1
      rcases six u with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2] at h1; linarith

end Example

end

end MobilityMatters.Survey.Separation.Opaque.SixGoal
