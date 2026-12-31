module

public import MobilityMatters.Survey.Separation.Opaque.FivePairRounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: after both ends went inside in one round

Hub task #7259 (continues #7242, item 2 of its list), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and the ends that go inside belong to Lemma 3, pp. 18-19).
**(1), (2) and (3) of the task are proved; the state of (3) depends on the number `N` of rounds in which robots that are no ends move, and no bound on `N` is given.**
No survey row is booked.  `Leaves5` stays OPEN; `Widenings5` is refuted for every `k` by #7859 (see the table).

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.
`Pair o p e f`: `e`, `f` are the two ends, level, all others strictly lower; `e` is the end of the side `o`.  **`u`** and **`u'`** are the outermost of the other robots
before the round, on the side of `e` and of `f` (`FiveAfterBothNext`).  "Both go inside" is the pair of hypotheses `he`, `hf`: both ends go inwards in round `r`.
`N` is `fiveInsideMoves c (r + 1) v`.

| source | Lean name | status |
|---|---|---|
| an end that goes inside sees only the other end and robots of the circle over the two | `fiveAfterBoth_sight` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Pair`, signs `1` or `-1`, the end goes inwards |
| so every robot is on this circle, or outside it behind a robot of the circle | `fiveAfterBoth_shield`, `fiveAfterBoth_outside` | PROVED, hypotheses: distinct robots, `Pair`, what `fiveAfterBoth_sight` says |
| two robots of the circle see each other | `fiveAfterBoth_chord` | PROVED, hypotheses: distinct robots, `Pair`, nobody inside the circle |
| a robot of the circle stays or makes a short move along it, away from the middle | `fiveAfterBoth_circle` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Pair`, signs, nobody inside the circle, a robot on a heir place |
| **(1): the ends after both went inside are exactly `u` and `u'`** | `fiveAfterBoth_who` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, both go inside |
| (1) if only `e` is known to go inside: the end of its side is exactly `u` | `fiveAfterBoth_one` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, `e` goes inside |
| all robots but `u`, `u'` are strictly lower than the higher one of the two | `fiveAfterBoth_below` | PROVED, hypothesis: `FiveAfterBothRound` (one step with `Chooser χ`, distinct robots, `Pair`, signs, both go inside) |
| **(2): the next pair comes within `2 n + 2` epochs, and no end goes inside before it** | `fiveAfterBoth_never` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, both go inside |
| (3): the state over the higher one, right after the round | `fiveAfterBoth_high` | PROVED, hypotheses: those of (2), `FiveBillsState` with `B ≥ 0`, `δ ≥ 1 / 2`, and `u` lower than `u'` |
| (3): `u`, `u'` are the next pair at once, with a state, if they are level | `fiveAfterBoth_level` | PROVED, hypotheses: those of (2), `FiveBillsState` with `A, B ≥ 0`, `δ ≥ 1 / 2` |
| **(3): the state of the next pair** | `fiveAfterBoth_comes`, `FiveAfterBothAt` | PROVED, hypotheses: those of (2), `FiveBillsState` with `A, B ≥ 0`, `δ ≥ 1 / 2`; the state is given in terms of `N` |
| every pair has a state with some `A`, `B`, `δ` | `fiveAfterBoth_some` | PROVED, hypothesis: `Pair`; no bound on them is given |
| a bound on `N` | no name | OPEN (the question of an endless run, #7242) |
| the other open statements | `Leaves5`, `Wides5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## (1)

An end goes inside only if it sees nobody but the other end and robots of the semicircle over the two (`FiveLifts.Departs`).  A robot that it does not see is behind one
of these, so it is outside the disc and further from the column of this end than the robot that hides it.  So the outermost of the others, `u`, is on the
semicircle and alone in its column.  A robot hidden from the end can be further out than the robot on the heir place, but not further out than `u`.

Nobody is inside the disc, so each robot of the semicircle sees both ends and the robot on the heir place.  By `HeirIn` it stays or makes a small shift,
outwards.  A robot outside the disc does not see the end.  It makes a short move, or a long move between two level robots, and these are not `e` and `f`, since it
would be on the circle.  So nobody comes out as far as `u`.

## (2)

The semicircle is highest at its two outermost robots, and the robots outside it are lower still.  So after the round all others are strictly below the
higher one of `u`, `u'`.  If the two are level, they are the next pair at once.  Otherwise the higher one is alone on top and an end, and then no end goes inside
until the ends are level (`FiveNextPair.fiveNextPair_quiet`).  **So the second case of `FivePairRounds.fivePairRounds_level` does not occur after both ends went inside.**

## (3)

With `γ = cos (brk m)`, `m` the number of colours, let `D = (max A B 1 + 2) / √γ` and `E = (δ + 1 / 2) / γ`.  At the next pair, at `v`, the state is (`FiveAfterBothAt.state`):
`B' = D + 2 N + 1`, `δ' = E + N / 2` and `A' = max (D + 2 N + 1) √(1 + 4/3 (E + N / 2)²)`.  **So the new `A` depends on the old `δ` too**, which itself grows by the factor `1 / γ`; whoever
puts several pairs in a row needs this formula.  The `+ 1` comes with the next pair, at once or later.  Each round in which a robot that is no end moves costs `2` and `1 / 2`, as in
`FiveInside.fiveInside_round`.  The distance of the
ends at `v` is at least `γ` times the old one.  So a new end cannot have a robot deep below it and near its column, more than the old state allows: a robot on the line from `e` through `u`
is as far below `u` as the disc over `e` lets it be (`fiveAfterBoth_transfer`).  Whether these losses are needed is not said.

The hypotheses of (1) and (2) have an instance: the run of `FiveNextPair.fiveNextPair_run_both`, with four robots; by `fiveAfterBoth_some` its pair has a state for (3).

## What is left, as a flat list

1. A bound on `N`, here and after one end went inside (`FivePairRounds.fivePairRounds_bound_iff`).
2. `Leaves5`: how often an end goes inside, over all pairs.  When both go inside, the distance of the ends can fall, but not below `γ` times the old one.
3. A start with more than two robots on the highest level, where `Pair` fails.

No search was run for this task; the arguments above are proved in this file.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth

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
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveSeries (series_bd)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds

noncomputable section

open Classical

/-! ## The circle over the two ends -/

section Disc

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i j u h : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **How far a place is inside the circle over the ends `e`, `f`**: positive inside, zero on the circle, negative outside. -/
def fiveAfterBothIn (o : ℝ) (p : Config n) (e f : Fin n) (x : P) : ℝ :=
  (o * p e 0 - o * x 0) * (o * x 0 - o * p f 0) - (x 1 - p e 1) ^ 2

theorem fiveAfterBoth_swap (H : Pair o p e f) (x : P) : fiveAfterBothIn (-o) p f e x = fiveAfterBothIn o p e f x := by
  unfold fiveAfterBothIn; rw [H.lev]; ring

theorem fiveAfterBoth_ends (H : Pair o p e f) : fiveAfterBothIn o p e f (p e) = 0 ∧ fiveAfterBothIn o p e f (p f) = 0 := by
  unfold fiveAfterBothIn; rw [H.lev]; constructor <;> ring

/-- A robot on the heir place is on the circle, in the half of its side. -/
theorem fiveAfterBoth_heir (H : Pair o p e f) (hm : 0 < m) (hh : FivePairRoundsHeir m o p e f h) :
    fiveAfterBothIn o p e f (p h) = 0 ∧ (o * p e 0 + o * p f 0) / 2 < o * p h 0 := by
  obtain ⟨h1, h2⟩ := hh
  have h3 := mul_pos (fiveFarWidth_pos H) (fiveNextPair_cos hm).1
  refine ⟨?_, by linarith⟩
  unfold fiveAfterBothIn
  rw [h1, h2]
  unfold fiveFarWidth
  have := Real.sin_sq_add_cos_sq (brk m)
  linear_combination -((o * p e 0 - o * p f 0) ^ 2 / 4) * this

/-- **An end that goes inside sees, besides the other end, only robots on the circle over the two.** -/
theorem fiveAfterBoth_sight (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (he : o * step5 χ n m col τ s p e 0 < o * p e 0) : ∀ j, j ≠ e → SeesOpaque p e j → fiveAfterBothIn o p e f (p j) = 0 := by
  intro j je sj
  have top : ¬ Over p e := fun ⟨k, hk⟩ => absurd (series_bd H k).2.2 (not_le.2 hk)
  rcases (round5 (m := m) (col := col) hχ hp (σ := τ) hs).top o e H.ho (fiveInside_broad H) H.he top with h | ⟨h, -⟩ | ⟨-, c, ce, -, hl, -, hA⟩
  · rw [h] at he; exact absurd he (lt_irrefl _)
  · linarith
  · obtain rfl : c = f := by
      by_contra cf; exact absurd hl (H.low c ce cf).ne
    have K := hA j je sj
    unfold OnCirc midX radius at K
    rw [div_pow, sq_abs] at K
    unfold fiveAfterBothIn
    have o2 : o ^ 2 = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
    linear_combination -K + (p e 0 - p j 0) * (p j 0 - p c 0) * o2

/-- **Everybody is on the circle or hidden behind a robot of the circle**, seen from an end that goes inside. -/
theorem fiveAfterBoth_shield (hp : Function.Injective p) (H : Pair o p e f)
    (S : ∀ j, j ≠ e → SeesOpaque p e j → fiveAfterBothIn o p e f (p j) = 0) (je : j ≠ e) (jf : j ≠ f) :
    fiveAfterBothIn o p e f (p j) = 0 ∨ fiveAfterBothIn o p e f (p j) < 0 ∧ ∃ w, w ≠ e ∧ w ≠ f ∧ fiveAfterBothIn o p e f (p w) = 0 ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ o * p e 0 - o * p w 0 = t * (o * p e 0 - o * p j 0) ∧ p e 1 - p w 1 = t * (p e 1 - p j 1) := by
  by_cases sj : SeesOpaque p e j
  · exact Or.inl (S j je sj)
  right
  obtain ⟨w, w1, -, ⟨t, t0, t1, e0, e1⟩, w3⟩ := StageInside.nearest hp sj
  have hl := H.low j je jf
  have wf : w ≠ f := fun h => by
    rw [h, H.lev] at e1
    have : t * (p j 1 - p e 1) < 0 := mul_neg_of_pos_of_neg t0 (by linarith)
    linarith
  have hw := S w w1 w3
  have a0 : o * p e 0 - o * p w 0 = t * (o * p e 0 - o * p j 0) := by rw [e0]; ring
  have a1 : p e 1 - p w 1 = t * (p e 1 - p j 1) := by rw [e1]; ring
  refine ⟨?_, w, w1, wf, hw, t, t0, t1, a0, a1⟩
  have hX := (H.strict je jf).2
  unfold fiveAfterBothIn at hw ⊢
  rw [show (p w 1 - p e 1) ^ 2 = (p e 1 - p w 1) ^ 2 by ring, a1, a0,
    show o * p w 0 - o * p f 0 = (o * p e 0 - o * p f 0) - t * (o * p e 0 - o * p j 0) by linarith] at hw
  have hW := H.lt
  obtain ⟨X, eX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ X, X = o * p e 0 - o * p f 0 := ⟨_, rfl⟩
  rw [show o * p j 0 - o * p f 0 = W - X by rw [eW, eX]; ring, show (p j 1 - p e 1) ^ 2 = (p e 1 - p j 1) ^ 2 by ring, ← eX]
  rw [← eX, ← eW] at hw
  have X0 : 0 < X := by linarith
  have W0 : 0 < W := by linarith
  have h1 : t * (t * (p e 1 - p j 1) ^ 2) = t * (X * (W - t * X)) := by linarith
  have h2 := mul_left_cancel₀ t0.ne' h1
  have h3 : 0 < (1 - t) * (X * W) := mul_pos (by linarith) (mul_pos X0 W0)
  have h4 : t * (X * (W - X) - (p e 1 - p j 1) ^ 2) = -((1 - t) * (X * W)) := by linear_combination -h2
  by_contra hno
  have := mul_nonneg t0.le (not_lt.1 hno)
  linarith

theorem fiveAfterBoth_outside (hp : Function.Injective p) (H : Pair o p e f)
    (S : ∀ j, j ≠ e → SeesOpaque p e j → fiveAfterBothIn o p e f (p j) = 0) (j : Fin n) : fiveAfterBothIn o p e f (p j) ≤ 0 := by
  by_cases je : j = e
  · rw [je]; exact (fiveAfterBoth_ends H).1.le
  by_cases jf : j = f
  · rw [jf]; exact (fiveAfterBoth_ends H).2.le
  rcases fiveAfterBoth_shield hp H S je jf with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- **If nobody is inside the circle, two robots of the circle see each other.** -/
theorem fiveAfterBoth_chord (hp : Function.Injective p) (H : Pair o p e f) (hall : ∀ l, fiveAfterBothIn o p e f (p l) ≤ 0)
    (hi : fiveAfterBothIn o p e f (p i) = 0) (hj : fiveAfterBothIn o p e f (p j) = 0) (ij : i ≠ j) : SeesOpaque p i j :=
  Distinct.sees_of fun l _ _ b b0 b1 e0 e1 => by
    have h1 := hall l
    unfold fiveAfterBothIn at h1 hi hj
    rw [← e0, ← e1] at h1
    have o2 : o ^ 2 = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
    have h2 : 0 < (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := by
      by_contra hno
      have a0 : p i 0 - p j 0 = 0 := by nlinarith [sq_nonneg (p i 0 - p j 0), sq_nonneg (p i 1 - p j 1)]
      have a1 : p i 1 - p j 1 = 0 := by nlinarith [sq_nonneg (p i 0 - p j 0), sq_nonneg (p i 1 - p j 1)]
      exact ij (hp (P_ext (by linarith) (by linarith)))
    have h3 := mul_pos (mul_pos b0 (show 0 < 1 - b by linarith)) h2
    have key : (o * p e 0 - o * (p i 0 + b * (p j 0 - p i 0))) * (o * (p i 0 + b * (p j 0 - p i 0)) - o * p f 0) -
        (p i 1 + b * (p j 1 - p i 1) - p e 1) ^ 2 = b * (1 - b) * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by
      linear_combination (1 - b) * hi + b * hj + b * (1 - b) * (p i 0 - p j 0) ^ 2 * o2
    linarith

/-- `u` is the outermost robot of the side `o` besides the ends `e`, `f`. -/
structure FiveAfterBothNext (o : ℝ) (p : Config n) (e f u : Fin n) : Prop where
  ne : u ≠ e
  nf : u ≠ f
  le : ∀ j, j ≠ e → j ≠ f → o * p j 0 ≤ o * p u 0

theorem fiveAfterBoth_exists (o : ℝ) (p : Config n) (he : h ≠ e) (hf : h ≠ f) : ∃ u, FiveAfterBothNext o p e f u := by
  obtain ⟨u, hu, hm⟩ := (Finset.univ.filter fun j => j ≠ e ∧ j ≠ f).exists_max_image (fun j => o * p j 0) ⟨h, by simp [he, hf]⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
  exact ⟨u, h1, h2, fun j a b => hm j (by simp [a, b])⟩

/-- **The outermost of the others is on the circle and alone in its column.** -/
theorem fiveAfterBoth_next (hp : Function.Injective p) (H : Pair o p e f)
    (S : ∀ j, j ≠ e → SeesOpaque p e j → fiveAfterBothIn o p e f (p j) = 0) (U : FiveAfterBothNext o p e f u) :
    fiveAfterBothIn o p e f (p u) = 0 ∧ ∀ j, j ≠ e → j ≠ f → j ≠ u → o * p j 0 < o * p u 0 := by
  have key : ∀ j, j ≠ e → j ≠ f → fiveAfterBothIn o p e f (p j) = 0 ∨ o * p j 0 < o * p u 0 := fun j je jf => by
    rcases fiveAfterBoth_shield hp H S je jf with h | ⟨-, w, w1, w2, -, t, t0, t1, h, -⟩
    · exact Or.inl h
    · right
      have h1 := U.le w w1 w2
      have h2 := (H.strict je jf).2
      have h3 : t * (o * p e 0 - o * p j 0) < 1 * (o * p e 0 - o * p j 0) := mul_lt_mul_of_pos_right t1 (by linarith)
      linarith
  have hu := (key u U.ne U.nf).resolve_right (lt_irrefl _)
  refine ⟨hu, fun j je jf ju => (key j je jf).elim (fun hj => ?_) id⟩
  refine lt_of_le_of_ne (U.le j je jf) fun h => ju (hp ?_)
  have l1 := H.low j je jf
  have l2 := H.low u U.ne U.nf
  unfold fiveAfterBothIn at hu hj
  rw [h] at hj
  have h3 : (p e 1 - p j 1) ^ 2 = (p e 1 - p u 1) ^ 2 := by linarith
  have h4 := (pow_left_inj₀ (by linarith : 0 ≤ p e 1 - p j 1) (by linarith : 0 ≤ p e 1 - p u 1) two_ne_zero).1 h3
  refine P_ext ?_ (by linarith)
  rcases H.ho with ho | ho <;> rw [ho] at h <;> linarith

end Disc

/-! ## The robots of the circle -/

section Circle

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i j a b h : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **On a semicircle with a robot on a heir place, itself or in sight, a robot stays or makes a small shift**, for every choice. -/
theorem fiveAfterBoth_core (hχ : Chooser χ) (hm : 0 < m) {A B z : P} {V : Finset (P × Fin m)} (hl : A 1 = B 1) (hab : A 0 < B 0)
    (hC : OnCirc A B z) (hlt : z 1 < A 1) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hh : Program.unit A B z = polar d (brk m) 1 ∨ ∃ y ∈ V, Program.unit A B y.1 = polar d (brk m) 1) :
    midRule5By χ A B z V (V.image Prod.fst) = z ∨ ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      midRule5By χ A B z V (V.image Prod.fst) = lower A B (z 0 + away A B z * w * slideStep A B z (V.image Prod.fst)) := by
  have hH : HeirIn (chart (viewAt A B z V)) := by
    refine ⟨d, hd, hh.imp (fun hu => ?_) fun ⟨y, hy, hu⟩ => ?_⟩
    · show bend (unwarp (viewAt A B z V)) (Program.unit A B z) = _
      rw [hu]; exact FourRise.heir_plane hm _ hd
    · have e1 : bend (unwarp (viewAt A B z V)) (Program.unit A B y.1) = heirPt (chart (viewAt A B z V)) d := by
        rw [hu]; exact FourRise.heir_plane hm _ hd
      refine ⟨(bend (unwarp (viewAt A B z V)) (Program.unit A B y.1), y.2), Finset.mem_filter.2 ⟨?_, ?_⟩, e1⟩
      · exact Finset.mem_image.2 ⟨(Program.unit A B y.1, y.2), Finset.mem_image.2 ⟨y, hy, rfl⟩, rfl⟩
      · obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := chart (viewAt A B z V)) hm
        have h1 : 0 < Real.sin ((chart (viewAt A B z V)).alpha / 2) := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith [Real.pi_pos])
        have h2 : (heirPt (chart (viewAt A B z V)) d).2 ≠ 0 := by
          unfold heirPt Program.polar; simp only; linarith
        simp only [e1]
        exact ⟨fun h => h2 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
  have hact : ∀ g, act3 (chart (viewAt A B z V)) g = .stay := fun g => by
    unfold act3
    by_cases hk : (chart (viewAt A B z V)).k ≤ 1
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_left hH]
  have hslide : ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      slide5By χ A B z (V.image Prod.fst) = lower A B (z 0 + away A B z * w * slideStep A B z (V.image Prod.fst)) := by
    unfold slide5By
    obtain ⟨w, hw, ew⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ
      fun w => lower A B (z 0 + away A B z * w.1 * slideStep A B z (V.image Prod.fst))
    exact ⟨w.1, hw.1.1, hw.1.2, ew⟩
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne]
  split_ifs
  · exact Or.inl rfl
  · unfold circleRule5By
    split_ifs
    · rw [hact]; exact Or.inl rfl
    · exact Or.inr hslide
    · exact Or.inl rfl
    · exact Or.inr hslide
    · exact Or.inl rfl

/-- The same for a robot that sees its two ends `a`, `b`: a shift is short and goes away from the middle. -/
theorem fiveAfterBoth_shift (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (ha : leftEnd ((globalView col q j).image Prod.fst) = q a) (hb : rightEnd ((globalView col q j).image Prod.fst) = q b)
    (hA : q a ∈ (globalView col q j).image Prod.fst) (hB : q b ∈ (globalView col q j).image Prod.fst)
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)))
    (hC : OnCirc (q a) (q b) (q j)) (hlt : q j 1 < q a 1) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hh : j = h ∨ SeesOpaque q j h) (hu : Program.unit (q a) (q b) (q h) = polar d (brk m) 1) {x : P}
    (hx : x = rule5By χ (q j) (globalView col q j)) :
    x = q j ∨ (OnCirc (q a) (q b) x ∧ x 1 < q a 1 ∧ FiveFarBrief q j x ∧ (midX (q a) (q b) < q j 0 → q j 0 < x 0) ∧
      (q j 0 < midX (q a) (q b) → x 0 < q j 0)) := by
  have hm : 0 < m := Fin.pos (col j)
  have hown := own_not (col := col) (i := j) hq
  unfold rule5By at hx
  rw [ite_eq_right hT, ha, hb] at hx
  have hh' : Program.unit (q a) (q b) (q j) = polar d (brk m) 1 ∨
      ∃ y ∈ globalView col q j, Program.unit (q a) (q b) y.1 = polar d (brk m) 1 := by
    by_cases jh : j = h
    · left; rw [jh]; exact hu
    · right
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (mem_vis (col := col).2 ⟨h, Ne.symm jh, hh.resolve_left jh, rfl⟩)
      exact ⟨y, hy, by rw [e]; exact hu⟩
  rcases fiveAfterBoth_core hχ hm hl hab hC hlt hd hh' with h1 | ⟨w, w0, w1, h1⟩
  · left; rw [hx, h1]
  right
  rw [h1] at hx
  obtain ⟨p1, p2⟩ := FourRise.slide_place hab hA hB hown hC hlt w0 w1
  have h4 := slideStep_pos hab hA hown (RevisedThree.circ_between hab hC hlt).1 hlt
  have h5 : slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) ≤ horiz (q j) ((globalView col q j).image Prod.fst) / 3 :=
    min_le_left _ _
  have x0 : x 0 = q j 0 + away (q a) (q b) (q j) * (w * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst)) := by
    rw [hx]; simp [lower]; ring
  rw [← hx] at p1 p2
  have hw := mul_pos w0 h4
  have hw' : w * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) <
      slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) := by nlinarith
  refine ⟨p1, p2, fun r hr => ?_, fun h => ?_, fun h => ?_⟩
  · have h6 := horiz_all (col := col) hq r hr
    have h7 : |x 0 - q j 0| = w * slideStep (q a) (q b) (q j) ((globalView col q j).image Prod.fst) := by
      rw [x0, add_sub_cancel_left, abs_mul, abs_of_pos hw]
      unfold away; split_ifs <;> norm_num
    rw [h7]; linarith
  · rw [x0]; unfold away; rw [ite_eq_right (by linarith)]; linarith
  · rw [x0]; unfold away; rw [ite_eq_left h]; linarith

/-- **A robot of the circle over the ends, with a robot on a heir place and nobody inside the circle**, for every choice: it stays, or it goes along the circle
away from the middle, by less than a third of the way to any other column. -/
theorem fiveAfterBoth_circle (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (hall : ∀ l, fiveAfterBothIn o p e f (p l) ≤ 0) (hj : fiveAfterBothIn o p e f (p j) = 0) (hh : FivePairRoundsHeir m o p e f h) :
    step5 χ n m col τ s p j = p j ∨ (fiveAfterBothIn o p e f (step5 χ n m col τ s p j) = 0 ∧ step5 χ n m col τ s p j 1 < p e 1 ∧
      FiveFarBrief p j (step5 χ n m col τ s p j) ∧
      ((o * p e 0 + o * p f 0) / 2 < o * p j 0 → o * p j 0 < o * step5 χ n m col τ s p j 0) ∧
      (o * p j 0 < (o * p e 0 + o * p f 0) / 2 → o * step5 χ n m col τ s p j 0 < o * p j 0)) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hm := Fin.pos (col j)
  have hhC := (fiveAfterBoth_heir H hm hh).1
  have se := fiveAfterBoth_chord hp H hall hj (fiveAfterBoth_ends H).1 je
  have sf := fiveAfterBoth_chord hp H hall hj (fiveAfterBoth_ends H).2 jf
  have sh : j = h ∨ SeesOpaque p j h := or_iff_not_imp_left.2 fun jh => fiveAfterBoth_chord hp H hall hj hhC jh
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hq := fl_inj (hs j) hp
  have K := H.flip (hs j)
  have hh' := (fivePairRounds_heir_flip (hs j) H.ho).2 hh
  have se : SeesOpaque (fl (s j) p) j e := (sees_flip (hs j) p j e).2 se
  have sf : SeesOpaque (fl (s j) p) j f := (sees_flip (hs j) p j f).2 sf
  have sh : j = h ∨ SeesOpaque (fl (s j) p) j h := sh.imp_right (sees_flip (hs j) p j h).2
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) H.ho).2]
  have gg : ∀ x : P, fiveAfterBothIn (o * s j) (fl (s j) p) e f (Program.flip (s j) x) = fiveAfterBothIn o p e f x := fun x => by
    unfold fiveAfterBothIn; simp only [flip_zero', flip_one', e2]
  have hj' : fiveAfterBothIn (o * s j) (fl (s j) p) e f (fl (s j) p j) = 0 := by rw [gg]; exact hj
  obtain ⟨y, hy⟩ : ∃ y, y = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := ⟨_, rfl⟩
  suffices M : y = fl (s j) p j ∨ (fiveAfterBothIn (o * s j) (fl (s j) p) e f y = 0 ∧ y 1 < fl (s j) p e 1 ∧ FiveFarBrief (fl (s j) p) j y ∧
      ((o * s j * fl (s j) p e 0 + o * s j * fl (s j) p f 0) / 2 < o * s j * fl (s j) p j 0 → o * s j * fl (s j) p j 0 < o * s j * y 0) ∧
      (o * s j * fl (s j) p j 0 < (o * s j * fl (s j) p e 0 + o * s j * fl (s j) p f 0) / 2 → o * s j * y 0 < o * s j * fl (s j) p j 0)) by
    rw [← hy] at e1
    have ey : y = Program.flip (s j) (step5 χ n m col τ s p j) := by rw [e1]; exact (Program.flip_flip (hs j) _).symm
    rcases M with M | ⟨m1, m2, m3, m4, m5⟩
    · left; rw [e1, M]; exact Program.flip_flip (hs j) _
    · right
      rw [ey, gg] at m1
      rw [ey, flip_one', flip_one'] at m2
      rw [ey] at m4 m5
      simp only [flip_zero', e2] at m4 m5
      refine ⟨m1, m2, fun r hr => ?_, m4, m5⟩
      have h2 : fl (s j) p r 0 ≠ fl (s j) p j 0 := fun h => hr (by
        simp only [flip_zero'] at h
        rcases hs j with h' | h' <;> rw [h'] at h <;> linarith)
      have h3 := m3 r h2
      rw [ey] at h3
      simp only [flip_zero', ← mul_sub, abs_mul] at h3
      rcases hs j with h' | h' <;> rw [h'] at h3 <;> simpa using h3
  clear e1 gg e2 n1 n2 hall hj hhC
  generalize o * s j = o at K hh' hj' ⊢
  generalize fl (s j) p = q at K hh' hj' hT hq se sf sh hy ⊢
  have he : q e ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨e, je.symm, se, rfl⟩
  have hf : q f ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨f, jf.symm, sf, rfl⟩
  have hall : ∀ y ∈ (globalView col q j).image Prod.fst, (o * q f 0 ≤ o * y 0 ∧ o * y 0 ≤ o * q e 0) ∧ (o * y 0 = o * q f 0 → y = q f) ∧
      (o * y 0 = o * q e 0 → y = q e) := fun y hy => by
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hy
    have hlt := K.lt
    by_cases le : l = e
    · rw [le]; exact ⟨⟨hlt.le, le_rfl⟩, fun h => by linarith, fun _ => rfl⟩
    by_cases lf : l = f
    · rw [lf]; exact ⟨⟨le_rfl, hlt.le⟩, fun _ => rfl, fun h => by linarith⟩
    obtain ⟨s1, s2⟩ := K.strict le lf
    exact ⟨⟨s1.le, s2.le⟩, fun h => by linarith, fun h => by linarith⟩
  obtain ⟨haS, haL⟩ := left_mem ⟨_, he⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, he⟩
  have hlow := K.low j je jf
  have hlt := K.lt
  have hlev := K.lev
  obtain ⟨g1, g2⟩ := hh'
  unfold fiveFarWidth at g1 g2
  unfold fiveAfterBothIn at hj' ⊢
  rcases K.ho with rfl | rfl
  · have ha : leftEnd ((globalView col q j).image Prod.fst) = q f := by
      have := haL _ hf; exact (hall _ haS).2.1 (by linarith [(hall _ haS).1.1])
    have hb : rightEnd ((globalView col q j).image Prod.fst) = q e := by
      have := hbL _ he; exact (hall _ hbS).2.2 (by linarith [(hall _ hbS).1.2])
    have hab : q f 0 < q e 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q f) (q e) (q h) = polar 1 (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2, hlev]; ring
    rcases fiveAfterBoth_shift hχ hq hlev hab ha hb hf he hT ((onCirc_iff hab).2 (by rw [hlev]; linarith)) (by rw [hlev]; exact hlow)
      (Or.inl rfl) sh hu hy with h1 | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl h1
    · rw [onCirc_iff hab, hlev] at h1
      rw [hlev] at h2
      unfold midX at h4 h5
      exact Or.inr ⟨by linarith, h2, h3, fun h => by linarith [h4 (by linarith)], fun h => by linarith [h5 (by linarith)]⟩
  · have ha : leftEnd ((globalView col q j).image Prod.fst) = q e := by
      have := haL _ he; exact (hall _ haS).2.2 (by linarith [(hall _ haS).1.2])
    have hb : rightEnd ((globalView col q j).image Prod.fst) = q f := by
      have := hbL _ hf; exact (hall _ hbS).2.1 (by linarith [(hall _ hbS).1.1])
    have hab : q e 0 < q f 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q e) (q f) (q h) = polar (-1) (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2]; ring
    rcases fiveAfterBoth_shift hχ hq hlev.symm hab ha hb he hf hT ((onCirc_iff hab).2 (by linarith)) hlow
      (Or.inr rfl) sh hu hy with h1 | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl h1
    · rw [onCirc_iff hab] at h1
      unfold midX at h4 h5
      exact Or.inr ⟨by linarith, h2, h3, fun h => by linarith [h5 (by linarith)], fun h => by linarith [h4 (by linarith)]⟩

end Circle

/-! ## (1) One round in which ends go inside -/

section Arith

/-- Between two places of the circle a place that is not inside it is deeper than one of them. -/
theorem fiveAfterBoth_arc {W a x b va v vb : ℝ} (h1 : a < x) (h2 : x < b) (ha : va ^ 2 = a * (W - a)) (hb : vb ^ 2 = b * (W - b))
    (hv : x * (W - x) ≤ v ^ 2) (v0 : 0 ≤ v) : va < v ∨ vb < v := by
  rcases lt_or_ge (x + a) W with h | h
  · left
    refine lt_of_pow_lt_pow_left₀ 2 v0 ?_
    nlinarith [mul_pos (sub_pos.2 h1) (show 0 < W - x - a by linarith)]
  · right
    refine lt_of_pow_lt_pow_left₀ 2 v0 ?_
    nlinarith [mul_pos (sub_pos.2 h2) (show 0 < x + b - W by linarith)]

/-- On the circle, away from the middle is up. -/
theorem fiveAfterBoth_rise {W x x' v v' : ℝ} (h1 : x' ≤ x) (h2 : 2 * x ≤ W) (hv : v ^ 2 = x * (W - x)) (hv' : v' ^ 2 = x' * (W - x')) (v0 : 0 ≤ v) :
    v' ≤ v := by
  refine le_of_sq_le_sq ?_ v0
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ W - x - x' by linarith)]

/-- Two places of the circle, the higher one nearer to the end. -/
theorem fiveAfterBoth_two {W Z V Zt Vt : ℝ} (hV : V ^ 2 = Z * (W - Z)) (hT : Vt ^ 2 = Zt * (W - Zt)) (Z0 : 0 ≤ Zt) (h1 : Zt ≤ Z) (Vt0 : 0 ≤ Vt)
    (h2 : Vt ≤ V) : (V - Vt) ^ 2 ≤ W * (Z - Zt) := by
  have h3 : (V - Vt) * (V - Vt) ≤ (V - Vt) * (V + Vt) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (V - Vt) * (V + Vt) = (Z - Zt) * (W - Z - Zt) := by linear_combination hV - hT
  have h5 : (Z - Zt) * (W - Z - Zt) ≤ (Z - Zt) * W := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **From the end `f` to the new end**: `(Z, V)` is a robot, at the distance `Z` and the depth `V` from `f`; `t (Z, V)` is on the circle (the robot that hides it, or
itself); `(Zt, Vt)` is a place of the circle nearer to `f` and higher.  The bound that `V` had over `f` holds over this place. -/
theorem fiveAfterBoth_transfer {W Z V t Zt Vt b : ℝ} (W0 : 0 < W) (t0 : 0 < t) (t1 : t ≤ 1) (hw : (t * V) ^ 2 = t * Z * (W - t * Z))
    (hT : Vt ^ 2 = Zt * (W - Zt)) (Z0 : 0 < Zt) (h1 : Zt ≤ t * Z) (Vt0 : 0 ≤ Vt) (h2 : Vt ≤ V) (hS : V ^ 2 ≤ b ^ 2 * W * Z) :
    (V - Vt) ^ 2 ≤ b ^ 2 * W * (Z - Zt) := by
  have Zp : 0 < Z := by
    by_contra h
    have := mul_nonneg t0.le (show 0 ≤ -Z by linarith)
    linarith
  have hZ : Zt ≤ Z := h1.trans (by nlinarith)
  have hw' : t * V ^ 2 = Z * (W - t * Z) := mul_left_cancel₀ t0.ne' (by linear_combination hw)
  have h3 : V * Zt ≤ Vt * Z := by
    refine le_of_sq_le_sq (?_ : (V * Zt) ^ 2 ≤ (Vt * Z) ^ 2) (mul_nonneg Vt0 Zp.le)
    have h4 : t * (Vt * Z) ^ 2 - t * (V * Zt) ^ 2 = Zt * Z * W * (t * Z - Zt) := by
      rw [mul_pow, mul_pow, hT, show t * (V ^ 2 * Zt ^ 2) = t * V ^ 2 * Zt ^ 2 by ring, hw']; ring
    have h5 : 0 ≤ Zt * Z * W * (t * Z - Zt) := mul_nonneg (by positivity) (by linarith)
    by_contra hno
    have := mul_lt_mul_of_pos_left (not_le.1 hno) t0
    linarith
  have h6 : (V - Vt) * Z ≤ V * (Z - Zt) := by linarith
  have h7 : ((V - Vt) * Z) ^ 2 ≤ (V * (Z - Zt)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) Zp.le) h6 2
  have K0 : 0 ≤ b ^ 2 * W * Z := by positivity
  have h8 : (V * (Z - Zt)) ^ 2 ≤ b ^ 2 * W * Z * (Z * (Z - Zt)) := by
    rw [mul_pow]
    refine mul_le_mul hS ?_ (sq_nonneg _) K0
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h9 : Z ^ 2 * (V - Vt) ^ 2 ≤ Z ^ 2 * (b ^ 2 * W * (Z - Zt)) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by positivity)

end Arith

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i j a b h u u' : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **(1) The new end after the end `e` went inside**, for every choice, whatever `f` and the others do: the robot `u` that was the outermost of the others.  It
stays on the circle over `e`, `f`, or goes outwards along it. -/
theorem fiveAfterBoth_outer (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (he : o * step5 χ n m col τ s p e 0 < o * p e 0) (U : FiveAfterBothNext o p e f u) :
    (fiveAfterBothIn o p e f (step5 χ n m col τ s p u) = 0 ∧ o * p u 0 ≤ o * step5 χ n m col τ s p u 0 ∧
      o * step5 χ n m col τ s p u 0 < o * p e 0 ∧ step5 χ n m col τ s p u 1 < p e 1 ∧ (o * p e 0 + o * p f 0) / 2 < o * p u 0) ∧
      ∀ j, j ≠ u → o * step5 χ n m col τ s p j 0 < o * step5 χ n m col τ s p u 0 := by
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have hall := fiveAfterBoth_outside hp H S
  obtain ⟨u0, ulast⟩ := fiveAfterBoth_next hp H S U
  obtain ⟨h, h1, h2, -, hh, h3⟩ := fivePairRounds_heirs hp H hs he
  have hm := Fin.pos (col e)
  have hmid := (fiveAfterBoth_heir H hm hh).2
  have hu := U.le h h1 h2
  have su := (H.strict U.ne U.nf).2
  have R := round5 (m := m) (col := col) hχ hp (σ := τ) hs
  have hlt := H.lt
  have ups : fiveAfterBothIn o p e f (step5 χ n m col τ s p u) = 0 ∧ o * p u 0 ≤ o * step5 χ n m col τ s p u 0 ∧
      o * step5 χ n m col τ s p u 0 < o * p e 0 ∧ step5 χ n m col τ s p u 1 < p e 1 := by
    rcases fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs U.ne U.nf hall u0 hh with k | ⟨k1, k2, k3, k4, -⟩
    · rw [k]; exact ⟨u0, le_rfl, su, H.low u U.ne U.nf⟩
    · have := tame_of_near k3 o H.ho e su
      exact ⟨k1, (k4 (by linarith)).le, by linarith, k2⟩
  refine ⟨⟨ups.1, ups.2.1, ups.2.2.1, ups.2.2.2, by linarith⟩, fun j ju => lt_of_lt_of_le ?_ ups.2.1⟩
  by_cases je : j = e
  · rw [je]; exact h3.trans_le hu
  by_cases jf : j = f
  · rw [jf]
    rcases lt_or_ge (-o * step5 χ n m col τ s p f 0) (-o * p f 0) with k | k
    · have := (fiveInside_lands hp (Pair.swap H) hs k).1
      linarith
    · linarith
  have hj := ulast j je jf ju
  rcases fiveAfterBoth_shield hp H S je jf with j0 | ⟨j0, -⟩
  · rcases fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs je jf hall j0 hh with k | ⟨-, -, k3, -⟩
    · rw [k]; exact hj
    · have := tame_of_near k3 o H.ho u hj; linarith
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  cases R.mid j n1 n2 with
  | stay k => rw [k]; exact hj
  | short k _ _ => have := tame_of_near k o H.ho u hj; linarith
  | long a b hl ha hb xa xb _ hA =>
    have hab : p a 0 < p b 0 := ha.trans hb
    have hC := (onCirc_iff hab).1 hA.1
    have bound : ∀ F N, F ≠ N → p F 1 = p N 1 → (F = e → N = f → False) → o * step5 χ n m col τ s p j 0 < o * p F 0 →
        o * step5 χ n m col τ s p j 0 < o * p u 0 := fun F N FN hl' hno hx => by
      by_cases Fe : F = e
      · refine absurd (hno Fe ?_) id
        by_contra Nf
        have := H.low N (fun h => FN (Fe.trans h.symm)) Nf
        rw [← hl', Fe] at this; exact lt_irrefl _ this
      by_cases Ff : F = f
      · rw [Ff] at hx; linarith
      · exact hx.trans_le (U.le F Fe Ff)
    have nab : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    unfold fiveAfterBothIn at j0
    rcases H.ho with rfl | rfl
    · refine bound b a nab.symm hl.symm (fun h h' => ?_) (by linarith)
      rw [h, h'] at hC; rw [H.lev] at hC; linarith
    · refine bound a b nab hl (fun h h' => ?_) (by linarith)
      rw [h, h'] at hC; linarith

/-- **Where a robot that is no end goes, in height**, in its frame: it stays, or it ends strictly below its old level or that of a robot in sight. -/
theorem fiveAfterBoth_rule (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)))
    (hL : ∃ r, q r 0 < q i 0) :
    rule5By χ (q i) (globalView col q i) = q i ∨
      ∃ r, (r = i ∨ r ≠ i ∧ SeesOpaque q i r) ∧ rule5By χ (q i) (globalView col q i) 1 < q r 1 := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨y, hy, hy0.ne⟩
  unfold rule5By
  rw [ite_eq_right hT]
  obtain ⟨haS, -⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, -⟩ := right_mem ⟨y, hy⟩
  obtain ⟨a, a1, a2, ha⟩ := mem_vis.1 haS
  obtain ⟨b, b1, -, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS ⊢
  rw [← hb] at hbS ⊢
  have sink := (sink_low (a := q a) (b := q b) hχ hc hown).1
  have own : ∀ {x : P}, x 1 < q i 1 → ∃ r, (r = i ∨ r ≠ i ∧ SeesOpaque q i r) ∧ x 1 < q r 1 := fun h => ⟨i, Or.inl rfl, h⟩
  have oth : ∀ {x : P}, x 1 < q a 1 → ∃ r, (r = i ∨ r ≠ i ∧ SeesOpaque q i r) ∧ x 1 < q r 1 := fun h => ⟨a, Or.inr ⟨a1, a2⟩, h⟩
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (own sink)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr (own sink)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr (own sink)
    · exact Or.inr (own (down_low hχ hc hab d1 c5 hlt).2)
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have hS : slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 1 < q a 1 :=
    lt_of_le_of_ne (lower_le _ _ _) ((slide5_good5 hχ hab haS hbS hown c5 hlt).2.1 _ haS).symm
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project =>
      exact Or.inr (oth (lt_of_le_of_ne (lower_le _ _ _) ((slide_good hab haS hbS hown c5 hlt).2.1 _ haS).symm))
    | jump r =>
      exact Or.inr (oth (lt_of_le_of_ne (lower_le _ _ _) ((dive_short hm hab (globalView col q i) haS hbS c6 c5 hlt h).1.2.1 _ haS).symm))
    | go w =>
      exact (fiveInside_go hq hm hl hab a1.symm b1.symm hlt c5 (long_circ (globalView col q i) hab c6 d1 h) h).imp id fun h => oth h
  · exact Or.inr (oth hS)
  · exact Or.inl rfl
  · exact Or.inr (oth hS)
  · exact Or.inl rfl

/-- **The same for a round**, for every choice and every sign of the frame. -/
theorem fiveAfterBoth_height (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j)
    (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0) :
    step5 χ n m col τ s p j = p j ∨ ∃ r, (r = j ∨ r ≠ j ∧ SeesOpaque p j r) ∧ step5 χ n m col τ s p j 1 < p r 1 := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  rcases fiveAfterBoth_rule (fl_inj (hs j) hp) (Fin.pos (col j)) hχ (fivePairRounds_mid (col := col) (hs j) hp n1 n2) (by
    simp only [flip_zero']
    rcases hs j with h | h <;> rw [h]
    · obtain ⟨r, hr⟩ := hL; exact ⟨r, by linarith⟩
    · obtain ⟨r, hr⟩ := hR; exact ⟨r, by linarith⟩) with K | ⟨r, h1, h2⟩
  · left; rw [e1, K]; exact Program.flip_flip (hs j) _
  · right
    refine ⟨r, h1.imp_right fun h => ⟨h.1, (sees_flip (hs j) p j r).1 h.2⟩, ?_⟩
    rw [e1, flip_one']
    simpa only [flip_one'] using h2

variable (χ col τ s) in
/-- **A round in which both ends `e`, `f` go inside**; `u` and `u'` are the outermost of the others on the sides of `e` and `f`. -/
structure FiveAfterBothRound (o : ℝ) (p : Config n) (e f u u' : Fin n) : Prop where
  choose : Chooser χ
  inj : Function.Injective p
  pair : Pair o p e f
  sign : ∀ i, s i = 1 ∨ s i = -1
  goE : o * step5 χ n m col τ s p e 0 < o * p e 0
  goF : -o * step5 χ n m col τ s p f 0 < -o * p f 0
  nextE : FiveAfterBothNext o p e f u
  nextF : FiveAfterBothNext (-o) p f e u'

theorem fiveAfterBoth_mirror (T : FiveAfterBothRound col χ τ s o p e f u u') : FiveAfterBothRound col χ τ s (-o) p f e u' u :=
  ⟨T.choose, T.inj, Pair.swap T.pair, T.sign, T.goF, by rw [neg_neg]; exact T.goE, T.nextF, by rw [neg_neg]; exact T.nextE⟩

/-- **After this round every other robot is strictly lower than the higher one of `u`, `u'`**; and before it all but the ends were not above it. -/
theorem fiveAfterBoth_below (T : FiveAfterBothRound col χ τ s o p e f u u') :
    (∀ a, a ≠ e → a ≠ f → p a 1 ≤ step5 χ n m col τ s p u 1 ∨ p a 1 ≤ step5 χ n m col τ s p u' 1) ∧
      ∀ j, j ≠ u → j ≠ u' → step5 χ n m col τ s p j 1 < step5 χ n m col τ s p u 1 ∨ step5 χ n m col τ s p j 1 < step5 χ n m col τ s p u' 1 := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have hall := fiveAfterBoth_outside hp H S
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp (Pair.swap H) hs hf U'
  obtain ⟨u0, ul⟩ := fiveAfterBoth_next hp H S U
  have S' := fiveAfterBoth_sight (m := m) (col := col) hχ hp (Pair.swap H) hs hf
  obtain ⟨u0', ul'⟩ := fiveAfterBoth_next hp (Pair.swap H) S' U'
  rw [fiveAfterBoth_swap H] at b1 u0'
  obtain ⟨h, -, -, -, hh, -⟩ := fivePairRounds_heirs hp H hs he
  have lu := H.low u U.ne U.nf
  have lu' := H.low u' U'.nf U'.ne
  rw [H.lev] at b4
  -- a place not inside the circle, strictly between the columns of two places of the circle
  have key : ∀ x y y' : P, fiveAfterBothIn o p e f x ≤ 0 → x 1 ≤ p e 1 → fiveAfterBothIn o p e f y = 0 → fiveAfterBothIn o p e f y' = 0 →
      o * x 0 < o * y 0 → o * y' 0 < o * x 0 → x 1 < y 1 ∨ x 1 < y' 1 := fun x y y' hx hx1 hy hy' h1 h2 => by
    unfold fiveAfterBothIn at hx hy hy'
    refine (fiveAfterBoth_arc (W := o * p e 0 - o * p f 0) (a := o * p e 0 - o * y 0) (x := o * p e 0 - o * x 0) (b := o * p e 0 - o * y' 0)
      (va := p e 1 - y 1) (v := p e 1 - x 1) (vb := p e 1 - y' 1) (by linarith) (by linarith) ?_ ?_ ?_ (by linarith)).imp
      (fun h => by linarith) fun h => by linarith
    · linear_combination -hy
    · linear_combination -hy'
    · linarith
  have r1 : p u 1 ≤ step5 χ n m col τ s p u 1 := by
    unfold fiveAfterBothIn at a1 u0
    have := fiveAfterBoth_rise (W := o * p e 0 - o * p f 0) (x := o * p e 0 - o * p u 0) (x' := o * p e 0 - o * step5 χ n m col τ s p u 0)
      (v := p e 1 - p u 1) (v' := p e 1 - step5 χ n m col τ s p u 1) (by linarith) (by linarith) (by linear_combination -u0) (by linear_combination -a1)
      (by linarith)
    linarith
  have r2 : p u' 1 ≤ step5 χ n m col τ s p u' 1 := by
    unfold fiveAfterBothIn at b1 u0'
    have := fiveAfterBoth_rise (W := o * p e 0 - o * p f 0) (x := o * p u' 0 - o * p f 0) (x' := o * step5 χ n m col τ s p u' 0 - o * p f 0)
      (v := p e 1 - p u' 1) (v' := p e 1 - step5 χ n m col τ s p u' 1) (by linarith) (by linarith) (by linear_combination -u0') (by linear_combination -b1)
      (by linarith)
    linarith
  have old : ∀ a, a ≠ e → a ≠ f → a ≠ u → a ≠ u' → p a 1 < step5 χ n m col τ s p u 1 ∨ p a 1 < step5 χ n m col τ s p u' 1 := fun a ae af au au' =>
    (key (p a) (p u) (p u') (hall a) (H.low a ae af).le u0 u0' (ul a ae af au) (by linarith [ul' a af ae au'])).imp
      (fun h => h.trans_le r1) fun h => h.trans_le r2
  have old' : ∀ a, a ≠ e → a ≠ f → p a 1 ≤ step5 χ n m col τ s p u 1 ∨ p a 1 ≤ step5 χ n m col τ s p u' 1 := fun a ae af => by
    by_cases au : a = u
    · rw [au]; exact Or.inl r1
    by_cases au' : a = u'
    · rw [au']; exact Or.inr r2
    exact (old a ae af au au').imp le_of_lt le_of_lt
  refine ⟨old', fun j ju ju' => ?_⟩
  have circ : fiveAfterBothIn o p e f (step5 χ n m col τ s p j) = 0 → step5 χ n m col τ s p j 1 ≤ p e 1 →
      step5 χ n m col τ s p j 1 < step5 χ n m col τ s p u 1 ∨ step5 χ n m col τ s p j 1 < step5 χ n m col τ s p u' 1 := fun h1 h2 =>
    key _ _ _ h1.le h2 a1 b1 (a6 j ju) (by linarith [b6 j ju'])
  by_cases je : j = e
  · subst je
    obtain ⟨-, k1, k2⟩ := fiveInside_lands hp H hs he
    exact circ (by unfold fiveAfterBothIn; linarith) k1.le
  by_cases jf : j = f
  · subst jf
    obtain ⟨-, k1, k2⟩ := fiveInside_lands hp (Pair.swap H) hs hf
    rw [H.lev] at k1 k2
    exact circ (by unfold fiveAfterBothIn; linarith) k1.le
  rcases fiveAfterBoth_shield hp H S je jf with j0 | ⟨j0, -⟩
  · rcases fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs je jf hall j0 hh with k | ⟨k1, k2, -⟩
    · rw [k]; exact old j je jf ju ju'
    · exact circ k1 k2.le
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  rcases fiveAfterBoth_height (m := m) (col := col) (τ := τ) hχ hp hs n1 n2
    (by rcases H.ho with ho | ho <;> rw [ho] at s1 s2
        · exact ⟨f, by linarith⟩
        · exact ⟨e, by linarith⟩)
    (by rcases H.ho with ho | ho <;> rw [ho] at s1 s2
        · exact ⟨e, by linarith⟩
        · exact ⟨f, by linarith⟩) with k | ⟨a, k1, k2⟩
  · rw [k]; exact old j je jf ju ju'
  · have ae : a ≠ e := fun h => by
      rcases k1 with k1 | ⟨-, k1⟩
      · exact je (k1.symm.trans h)
      · rw [h] at k1; exact j0.ne (S j je (StageInside.sees_symm k1))
    have af : a ≠ f := fun h => by
      rcases k1 with k1 | ⟨-, k1⟩
      · exact jf (k1.symm.trans h)
      · rw [h] at k1
        have := S' j jf (StageInside.sees_symm k1)
        rw [fiveAfterBoth_swap H] at this; exact j0.ne this
    exact (old' a ae af).imp (fun h => k2.trans_le h) fun h => k2.trans_le h

/-- **(3) The disc of the higher new end**, here `u'` on the side of `f`, in one round: if over `f` the depths were at most `b` times the root of the distance `W` of the
old ends times the distance to the column of `f`, they are at most `b + 2` times this root over `u'`. -/
theorem fiveAfterBoth_state (T : FiveAfterBothRound col χ τ s o p e f u u') (ht : step5 χ n m col τ s p u 1 ≤ step5 χ n m col τ s p u' 1) {b δ : ℝ}
    (b1 : 1 ≤ b) (hS : FiveInsideState o p f (fiveFarWidth o p e f) b δ) (hju : j ≠ u') :
    (step5 χ n m col τ s p u' 1 - step5 χ n m col τ s p j 1) ^ 2 ≤
      (b + 2) ^ 2 * fiveFarWidth o p e f * (o * step5 χ n m col τ s p j 0 - o * step5 χ n m col τ s p u' 0) := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have hW := fiveFarWidth_pos H
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have hall := fiveAfterBoth_outside hp H S
  obtain ⟨⟨a1, a2, a3, a4, -⟩, -⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp (Pair.swap H) hs hf U'
  have S' := fiveAfterBoth_sight (m := m) (col := col) hχ hp (Pair.swap H) hs hf
  obtain ⟨-, ul'⟩ := fiveAfterBoth_next hp (Pair.swap H) S' U'
  rw [fiveAfterBoth_swap H] at c1
  rw [H.lev] at c4
  obtain ⟨h, -, -, -, hh, -⟩ := fivePairRounds_heirs hp H hs he
  obtain ⟨B1, B2⟩ := fiveAfterBoth_below T
  have top : step5 χ n m col τ s p j 1 ≤ step5 χ n m col τ s p u' 1 := by
    by_cases ju : j = u
    · rw [ju]; exact ht
    · rcases B2 j ju hju with h | h <;> linarith
  have old : ∀ a, a ≠ e → a ≠ f → p a 1 ≤ step5 χ n m col τ s p u' 1 := fun a ae af => by
    rcases B1 a ae af with h | h <;> linarith
  have hjt := c6 j hju
  obtain ⟨W, eW⟩ : ∃ W, W = fiveFarWidth o p e f := ⟨_, rfl⟩
  have eW' : W = o * p e 0 - o * p f 0 := eW
  rw [← eW] at hW hS ⊢
  obtain ⟨Zt, eZ⟩ : ∃ Z, Z = o * step5 χ n m col τ s p u' 0 - o * p f 0 := ⟨_, rfl⟩
  obtain ⟨Vt, eV⟩ : ∃ V, V = p f 1 - step5 χ n m col τ s p u' 1 := ⟨_, rfl⟩
  have Zt0 : 0 < Zt := by linarith
  have Vt0 : 0 ≤ Vt := by rw [eV, H.lev]; linarith
  have hT : Vt ^ 2 = Zt * (W - Zt) := by
    unfold fiveAfterBothIn at c1; rw [eV, eZ, eW', H.lev]; linear_combination -c1
  -- the robots of the circle
  have circ : fiveAfterBothIn o p e f (step5 χ n m col τ s p j) = 0 → (step5 χ n m col τ s p u' 1 - step5 χ n m col τ s p j 1) ^ 2 ≤
      (b + 2) ^ 2 * W * (o * step5 χ n m col τ s p j 0 - o * step5 χ n m col τ s p u' 0) := fun h1 => by
    unfold fiveAfterBothIn at h1
    have h2 := fiveAfterBoth_two (W := W) (Z := o * step5 χ n m col τ s p j 0 - o * p f 0) (V := p f 1 - step5 χ n m col τ s p j 1)
      (by rw [eW', H.lev]; linear_combination -h1) hT Zt0.le (by linarith) Vt0 (by linarith)
    have h3 : 0 ≤ W * (o * step5 χ n m col τ s p j 0 - o * step5 χ n m col τ s p u' 0) := mul_nonneg hW.le (by linarith)
    have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (show 1 ≤ b + 2 by linarith)) h3
    have e1 : p f 1 - step5 χ n m col τ s p j 1 - Vt = step5 χ n m col τ s p u' 1 - step5 χ n m col τ s p j 1 := by rw [eV]; ring
    have e2 : o * step5 χ n m col τ s p j 0 - o * p f 0 - Zt = o * step5 χ n m col τ s p j 0 - o * step5 χ n m col τ s p u' 0 := by rw [eZ]; ring
    rw [e1, e2] at h2
    linarith
  by_cases je : j = e
  · subst je
    obtain ⟨-, -, k2⟩ := fiveInside_lands hp H hs he
    exact circ (by unfold fiveAfterBothIn; linarith)
  by_cases jf : j = f
  · subst jf
    obtain ⟨-, -, k2⟩ := fiveInside_lands hp (Pair.swap H) hs hf
    rw [H.lev] at k2
    exact circ (by unfold fiveAfterBothIn; linarith)
  -- the old places, seen from the new place of `u'`
  have cols : ∀ a, a ≠ e → a ≠ f → Zt ≤ o * p a 0 - o * p f 0 := fun a ae af => by
    have := U'.le a af ae; linarith
  have trans : ∀ a, a ≠ e → a ≠ f → (step5 χ n m col τ s p u' 1 - p a 1) ^ 2 ≤ b ^ 2 * W * (o * p a 0 - o * p f 0 - Zt) := fun a ae af => by
    have h2 := old a ae af
    have hSa := (hS a).2.1
    have e1 : step5 χ n m col τ s p u' 1 - p a 1 = p f 1 - p a 1 - Vt := by rw [eV]; ring
    rw [e1]
    rcases fiveAfterBoth_shield hp (Pair.swap H) S' af ae with a0 | ⟨-, w, w1, w2, w0, t, t0, t1, w3, w4⟩
    · rw [fiveAfterBoth_swap H] at a0
      unfold fiveAfterBothIn at a0
      refine fiveAfterBoth_transfer hW one_pos le_rfl ?_ hT Zt0 (by linarith [cols a ae af]) Vt0 (by linarith) hSa
      rw [H.lev, eW']; linear_combination -a0
    · rw [fiveAfterBoth_swap H] at w0
      unfold fiveAfterBothIn at w0
      have w3' : o * p w 0 - o * p f 0 = t * (o * p a 0 - o * p f 0) := by linarith
      refine fiveAfterBoth_transfer hW t0 t1.le ?_ hT Zt0 (by rw [← w3']; exact cols w w2 w1) Vt0 (by linarith) hSa
      rw [← w3', ← w4, H.lev, eW']; linear_combination -w0
  rcases fiveAfterBoth_shield hp H S je jf with j0 | ⟨j0, -⟩
  · rcases fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs je jf hall j0 hh with k | ⟨k1, -⟩
    · exact circ (by rw [k]; exact j0)
    · exact circ k1
  obtain ⟨s1, s2⟩ := H.strict je jf
  have stay : step5 χ n m col τ s p j = p j → (step5 χ n m col τ s p u' 1 - step5 χ n m col τ s p j 1) ^ 2 ≤
      (b + 2) ^ 2 * W * (o * step5 χ n m col τ s p j 0 - o * step5 χ n m col τ s p u' 0) := fun k => by
    rw [k]
    refine fiveInside_mono (trans j je jf) (by linarith) (by linarith) hW.le le_rfl (by linarith [cols j je jf]) (by linarith)
  rcases fiveBills_dest (m := m) (col := col) hχ hp (τ := τ) hs
    (by rcases H.ho with ho | ho <;> rw [ho] at s1 s2
        · exact ⟨f, by linarith⟩
        · exact ⟨e, by linarith⟩)
    (by rcases H.ho with ho | ho <;> rw [ho] at s1 s2
        · exact ⟨e, by linarith⟩
        · exact ⟨f, by linarith⟩) ⟨e, H.low j je jf⟩ with k | ⟨a, a', -, -, sa, sa', hl, xa, xb, K⟩
  · exact stay k
  have vis : ∀ a, SeesOpaque p j a → a ≠ e ∧ a ≠ f := fun a k1 => ⟨fun h => by
      rw [h] at k1; exact j0.ne (S j je (StageInside.sees_symm k1)), fun h => by
      rw [h] at k1
      have := S' j jf (StageInside.sees_symm k1)
      rw [fiveAfterBoth_swap H] at this; exact j0.ne this⟩
  have jt := ul' j jf je hju
  clear stay circ
  generalize step5 χ n m col τ s p j = x at K top hjt ⊢
  -- the two ends in sight, the one nearer to `f` first
  obtain ⟨N, F, Ne, Nf, hN, hF, K⟩ : ∃ N F, N ≠ e ∧ N ≠ f ∧ o * p N 0 < o * p j 0 ∧ o * p j 0 < o * p F 0 ∧
      ((x 1 - p N 1) ^ 2 = (o * x 0 - o * p N 0) * (o * p F 0 - o * x 0) ∨
        ((p j 1 - p N 1) ^ 2 ≤ (o * p j 0 - o * p N 0) * (o * p F 0 - o * p j 0) ∧ FiveFarBrief p j x ∧
          ∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3)) := by
    have hpos : 0 ≤ (p j 0 - p a 0) * (p a' 0 - p j 0) := mul_nonneg (by linarith) (by linarith)
    rcases H.ho with rfl | rfl
    · refine ⟨a, a', (vis a sa).1, (vis a sa).2, by linarith, by linarith, ?_⟩
      cases K with
      | circ _ _ h => left; rw [h]; ring
      | inner _ _ h h1 h2 => right; exact ⟨by linarith, h1, h2⟩
      | level h h1 h2 => right; exact ⟨by rw [h, sub_self]; linarith, h1, h2⟩
    · refine ⟨a', a, (vis a' sa').1, (vis a' sa').2, by linarith, by linarith, ?_⟩
      rw [← hl]
      cases K with
      | circ _ _ h => left; rw [h]; ring
      | inner _ _ h h1 h2 => right; exact ⟨by linarith, h1, h2⟩
      | level h h1 h2 => right; exact ⟨by rw [h, sub_self]; linarith, h1, h2⟩
  have tN := trans N Ne Nf
  have oN := old N Ne Nf
  have cN := cols N Ne Nf
  have wF := (hS F).2.2
  have g5 : 0 ≤ W * (o * x 0 - o * step5 χ n m col τ s p u' 0) := mul_nonneg hW.le (by linarith)
  have eN : o * p N 0 - o * p f 0 - Zt = o * p N 0 - o * step5 χ n m col τ s p u' 0 := by rw [eZ]; ring
  rw [eN] at tN
  rcases K with K | ⟨K1, K2, K3⟩
  · -- onto the circle over them
    have K' : (x 1 - p N 1) ^ 2 = (o * p N 0 - o * x 0) * (o * x 0 - o * p F 0) := by rw [K]; ring
    obtain ⟨g1, g2⟩ := arc_between K' (by linarith)
    have g4 : (o * x 0 - o * p N 0) * (o * p F 0 - o * x 0) ≤ (o * x 0 - o * step5 χ n m col τ s p u' 0) * W :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    rw [mul_assoc]
    refine fiveInside_sum (u := step5 χ n m col τ s p u' 1 - p N 1) (v := p N 1 - x 1) (w := 0) g5 (by linarith) (by linarith) (by linarith)
      (tN.trans ?_) (by rw [show (p N 1 - x 1) ^ 2 = (x 1 - p N 1) ^ 2 by ring, K]; linarith) (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hW.le) (sq_nonneg b)
  · -- a short move
    have t1 := tame_of_near K2 (-o) (Pair.swap H).ho u' jt
    have t2 := tame_of_near K2 (-o) (Pair.swap H).ho N (by linarith)
    have ne : p N 0 ≠ p j 0 := fun h => by rw [h] at hN; exact lt_irrefl _ hN
    have b4 := K3 N ne
    have ab : |p N 0 - p j 0| = o * p j 0 - o * p N 0 := by
      rcases H.ho with ho | ho <;> rw [ho] at hN ⊢
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    rw [ab] at b4
    rcases top.lt_or_eq with htop | htop
    · exact fiveInside_short (N := p N 1) (h := p j 1) (YN := o * p N 0 - o * step5 χ n m col τ s p u' 0) (YF := o * p F 0 - o * step5 χ n m col τ s p u' 0)
        (Yj := o * p j 0 - o * step5 χ n m col τ s p u' 0) hW.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) htop
        (by linarith) (by linarith) (by linarith)
        (by rw [show (p N 1 - p j 1) ^ 2 = (p j 1 - p N 1) ^ 2 by ring]; refine K1.trans (le_of_eq ?_); ring) tN
    · rw [htop, sub_self, mul_assoc]
      have := mul_nonneg (sq_nonneg (b + 2)) g5
      simpa using this

end Round

/-! ## (2), (3) The rounds after it -/

section Rounds

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j u u' : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {r t : ℕ} {A B δ W : ℝ}

theorem fiveAfterBoth_billsSwap (H : Pair o p e f) (hS : FiveBillsState o p e f A B δ) : FiveBillsState (-o) p f e B A δ := fun i h1 h2 => by
  obtain ⟨h3, h4⟩ := hS i h2 h1
  rw [neg_neg, fiveBills_width_swap, H.lev]
  exact ⟨h3.imp (fiveBills_cap_swap H _).2 fun h => ⟨h.2, h.1⟩, h4⟩

theorem fiveAfterBoth_billsMono (H : Pair o p e f) (hS : FiveBillsState o p e f A B δ) {A' B' δ' : ℝ} (A0 : 0 ≤ A) (hA : A ≤ A') (B0 : 0 ≤ B)
    (hB : B ≤ B') (hδ : δ ≤ δ') : FiveBillsState o p e f A' B' δ' := fun i h1 h2 => by
  obtain ⟨h3, h4⟩ := hS i h1 h2
  have hW := fiveFarWidth_pos H
  exact ⟨h3.imp id fun h => ⟨fiveBills_grow h.1 hW.le A0 hA, fiveBills_grow h.2 hW.le B0 hB⟩,
    h4.trans (mul_le_mul_of_nonneg_right hδ hW.le)⟩

/-- The two numbers `A`, `B` of the state after both ends went inside, before the next pair: the loss is a term `2` and the factor `1 / √cos (brk m)`. -/
def fiveAfterBothDisc (m : ℕ) (A B : ℝ) : ℝ := (max (max A B) 1 + 2) / √(Real.cos (brk m))

/-- The depth of the state after both ends went inside. -/
def fiveAfterBothDepth (m : ℕ) (δ : ℝ) : ℝ := (δ + 1 / 2) / Real.cos (brk m)

theorem fiveAfterBoth_disc (hm : 0 < m) (A B : ℝ) : 0 ≤ fiveAfterBothDisc m A B ∧
    fiveAfterBothDisc m A B ^ 2 * Real.cos (brk m) = (max (max A B) 1 + 2) ^ 2 := by
  have hc := (fiveNextPair_cos hm).1
  have h1 : (1 : ℝ) ≤ max (max A B) 1 := le_max_right _ _
  unfold fiveAfterBothDisc
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hc.le, div_mul_cancel₀ _ hc.ne']

theorem fiveAfterBoth_depth (hm : 0 < m) (hδ : 1 / 2 ≤ δ) : 1 ≤ fiveAfterBothDepth m δ := by
  obtain ⟨h1, -, h2⟩ := fiveNextPair_cos hm
  unfold fiveAfterBothDepth
  rw [le_div_iff₀ h1]; linarith

/-- A round of a run in which both ends go inside. -/
theorem fiveAfterBoth_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (U : FiveAfterBothNext o (c r) e f u) (U' : FiveAfterBothNext (-o) (c r) f e u') :
    ∃ s, c (r + 1) = step5 χ n m col (σ r) s (c r) ∧ FiveAfterBothRound col χ (σ r) s o (c r) e f u u' := by
  obtain ⟨s, hs, es⟩ := hr.step r
  refine ⟨s, es, hχ, hr.inj r, H, hs, by rw [← es]; exact he, by rw [← es]; linarith, U, U'⟩

/-- **(1) Which robots are the ends after both ends went inside in one round**, for every choice, whoever else moves: exactly the two robots that were the outermost of the
others before the round. -/
theorem fiveAfterBoth_who (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) :
    ∃ u u', FiveAfterBothNext o (c r) e f u ∧ FiveAfterBothNext (-o) (c r) f e u' ∧ u ≠ u' ∧
      (∀ j, Outer o (c (r + 1)) j ↔ j = u) ∧ ∀ j, Outer (-o) (c (r + 1)) j ↔ j = u' := by
  obtain ⟨h, h1, h2, -⟩ := fivePairRounds_heir_after hχ hr H he
  obtain ⟨u, U⟩ := fiveAfterBoth_exists o (c r) h1 h2
  obtain ⟨u', U'⟩ := fiveAfterBoth_exists (-o) (c r) h2 h1
  obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H he hf U U'
  have K := (fiveAfterBoth_outer hχ (hr.inj r) H T.sign T.goE U).2
  have K' := (fiveAfterBoth_outer hχ (hr.inj r) (Pair.swap H) T.sign T.goF U').2
  rw [← es] at K K'
  have O : Outer o (c (r + 1)) u := fun j hj => Or.inl (K j hj)
  have O' : Outer (-o) (c (r + 1)) u' := fun j hj => Or.inl (K' j hj)
  exact ⟨u, u', U, U', (fivePairRounds_both hχ hr H he hf O O').2.2.1, fun j => ⟨fun h => outer_unique h O, fun h => h ▸ O⟩,
    fun j => ⟨fun h => outer_unique h O', fun h => h ▸ O'⟩⟩

/-- **(1) The new end if only `e` is known to go inside**, for every choice: the robot that was the outermost of the others on its side. -/
theorem fiveAfterBoth_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) :
    ∃ u, FiveAfterBothNext o (c r) e f u ∧ ∀ j, Outer o (c (r + 1)) j ↔ j = u := by
  obtain ⟨h, h1, h2, -⟩ := fivePairRounds_heir_after hχ hr H he
  obtain ⟨u, U⟩ := fiveAfterBoth_exists o (c r) h1 h2
  obtain ⟨s, hs, es⟩ := hr.step r
  have K := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) H (τ := σ r) hs (by rw [← es]; exact he) U).2
  rw [← es] at K
  have O : Outer o (c (r + 1)) u := fun j hj => Or.inl (K j hj)
  exact ⟨u, U, fun j => ⟨fun h => outer_unique h O, fun h => h ▸ O⟩⟩

/-- What both cases of the next theorems use: the bounds over the new end `u'`, if `u` is not higher. -/
theorem fiveAfterBoth_over (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (U : FiveAfterBothNext o (c r) e f u) (U' : FiveAfterBothNext (-o) (c r) f e u') (B0 : 0 ≤ B)
    (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) (ht : c (r + 1) u 1 ≤ c (r + 1) u' 1) :
    0 < fiveFarWidth o (c (r + 1)) u u' ∧ ∀ j, c (r + 1) u' 1 - c (r + 1) j 1 ≤ fiveAfterBothDepth m δ * fiveFarWidth o (c (r + 1)) u u' ∧
      (j ≠ u' → o * c (r + 1) u' 0 < o * c (r + 1) j 0 ∧ (j ≠ u → c (r + 1) j 1 < c (r + 1) u' 1)) ∧
      (c (r + 1) u' 1 - c (r + 1) j 1) ^ 2 ≤
        fiveAfterBothDisc m A B ^ 2 * fiveFarWidth o (c (r + 1)) u u' * (o * c (r + 1) j 0 - o * c (r + 1) u' 0) := by
  have hm := Fin.pos (col e)
  have hc := (fiveNextPair_cos hm).1
  obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H he hf U U'
  have K := (fiveAfterBoth_outer hχ (hr.inj r) H T.sign T.goE U).2
  have K' := (fiveAfterBoth_outer hχ (hr.inj r) (Pair.swap H) T.sign T.goF U').2
  have L := (fiveAfterBoth_below T).2
  have b1 : (1 : ℝ) ≤ max (max A B) 1 := le_max_right _ _
  have hS' : FiveInsideState o (c r) f (fiveFarWidth o (c r) e f) (max (max A B) 1) δ := fun j => by
    obtain ⟨h1, h2, h3⟩ := fiveInside_state H B0 δ0 hS j
    have h4 := H.hf.le j
    exact ⟨h1, fiveInside_mono h2 (by positivity) (max_le_max_right 1 (le_max_right A B)) (fiveFarWidth_pos H).le le_rfl (by linarith) le_rfl, h3⟩
  have St := fun j (hj : j ≠ u') => fiveAfterBoth_state T (by rw [← es]; exact ht) b1 hS' hj
  rw [← es] at K K' L St
  have O : Outer o (c (r + 1)) u := fun j hj => Or.inl (K j hj)
  have O' : Outer (-o) (c (r + 1)) u' := fun j hj => Or.inl (K' j hj)
  obtain ⟨-, -, -, h5, h6⟩ := fivePairRounds_both hχ hr H he hf O O'
  have D := (fivePairRounds_depth hχ hr H he hf B0 δ0 hS).1
  have hW := fiveFarWidth_pos H
  have hW' : 0 < fiveFarWidth o (c (r + 1)) u u' := (mul_pos hc hW).trans_le h6
  refine ⟨hW', fun j => ⟨?_, fun hj => ⟨by linarith [K' j hj], fun ju => ?_⟩, ?_⟩⟩
  · have h7 := D j
    have h8 := h5 u'
    have h9 : (δ + 1 / 2) * fiveFarWidth o (c r) e f ≤ fiveAfterBothDepth m δ * fiveFarWidth o (c (r + 1)) u u' := by
      unfold fiveAfterBothDepth
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · rcases L j ju hj with h | h <;> linarith
  · by_cases hj : j = u'
    · rw [hj]; simp
    refine (St j hj).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [K' j hj]))
    rw [← (fiveAfterBoth_disc hm A B).2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)

/-- **After both ends went inside, the higher new end is alone on top**, if the two are not level, with a state for the rounds after it. -/
theorem fiveAfterBoth_high (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (U : FiveAfterBothNext o (c r) e f u) (U' : FiveAfterBothNext (-o) (c r) f e u') (B0 : 0 ≤ B)
    (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) (ht : c (r + 1) u 1 < c (r + 1) u' 1) :
    FiveInsideHigh o (c (r + 1)) u' (fiveFarWidth o (c (r + 1)) u u') (fiveAfterBothDisc m A B) (fiveAfterBothDepth m δ) := by
  obtain ⟨h1, h2⟩ := fiveAfterBoth_over hχ hr H he hf U U' B0 δ0 hS ht.le
  obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H he hf U U'
  have K := (fiveAfterBoth_outer hχ (hr.inj r) H T.sign T.goE U).2
  rw [← es] at K
  refine ⟨H.ho, fun j hj => Or.inl (by linarith [((h2 j).2.1 hj).1]), fun j hj => ?_, h1, fun j => ⟨(h2 j).1, (h2 j).2.2, ?_⟩, u, ?_⟩
  · by_cases ju : j = u
    · rw [ju]; exact ht
    · exact ((h2 j).2.1 hj).2 ju
  · unfold fiveFarWidth
    by_cases ju : j = u
    · rw [ju]
    · linarith [K j ju]
  · unfold fiveFarWidth at h1 ⊢; linarith

/-- **If the two new ends are level, they are the next pair at once**, with this state. -/
theorem fiveAfterBoth_level (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (U : FiveAfterBothNext o (c r) e f u) (U' : FiveAfterBothNext (-o) (c r) f e u') (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) (ht : c (r + 1) u 1 = c (r + 1) u' 1) :
    Pair o (c (r + 1)) u u' ∧
      FiveBillsState o (c (r + 1)) u u' (fiveAfterBothDisc m A B + 1) (fiveAfterBothDisc m A B + 1) (fiveAfterBothDepth m δ) := by
  obtain ⟨h1, h2⟩ := fiveAfterBoth_over hχ hr H he hf U U' B0 δ0 hS ht.le
  obtain ⟨-, h3⟩ := fiveAfterBoth_over hχ hr (Pair.swap H) (by linarith) (by linarith) U' (by rw [neg_neg]; exact U) A0 δ0
    (fiveAfterBoth_billsSwap H hS) ht.ge
  rw [fiveBills_width_swap, show fiveAfterBothDisc m B A = fiveAfterBothDisc m A B by unfold fiveAfterBothDisc; rw [max_comm B A]] at h3
  have b0 := (fiveAfterBoth_disc (Fin.pos (col e)) A B).1
  have hne : u ≠ u' := fun h => by unfold fiveFarWidth at h1; rw [h] at h1; linarith
  refine ⟨⟨H.ho, fun j hj => Or.inl (by linarith [((h3 j).2.1 hj).1]), fun j hj => Or.inl (by linarith [((h2 j).2.1 hj).1]),
    ((h2 u).2.1 hne).1, ht.symm, fun j ju ju' => by rw [ht]; exact ((h2 j).2.1 ju').2 ju⟩, fun j ju ju' => ⟨Or.inr ⟨?_, ?_⟩, by rw [ht]; exact (h2 j).1⟩⟩
  · obtain ⟨-, k1, k2⟩ := h3 j
    have k1 := (k1 ju).1
    have k3 := ((h2 j).2.1 ju').1
    unfold InD
    unfold fiveFarWidth at h1 k2 ⊢
    have k4 : 0 ≤ o * c (r + 1) u 0 - o * c (r + 1) j 0 := by linarith
    have k5 : 0 ≤ 2 * fiveAfterBothDisc m A B * (o * c (r + 1) u 0 - o * c (r + 1) u' 0) := by positivity
    have k6 := mul_nonneg k4 k5
    have k7 := mul_nonneg k4 (show 0 ≤ o * c (r + 1) j 0 - o * c (r + 1) u' 0 by linarith)
    nlinarith
  · obtain ⟨-, k1, k2⟩ := h2 j
    have k1 := (k1 ju').1
    have k3 := ((h3 j).2.1 ju).1
    unfold InD
    unfold fiveFarWidth at h1 k2 ⊢
    have k4 : 0 ≤ o * c (r + 1) j 0 - o * c (r + 1) u' 0 := by linarith
    have k5 : 0 ≤ 2 * fiveAfterBothDisc m A B * (o * c (r + 1) u 0 - o * c (r + 1) u' 0) := by positivity
    have k6 := mul_nonneg k4 k5
    have k7 := mul_nonneg k4 (show 0 ≤ o * c (r + 1) u 0 - o * c (r + 1) j 0 by linarith)
    nlinarith

/-- `f` is the end of the side `-o` and alone on the highest level in round `k`, on its level of round `t`. -/
def FiveAfterBothAlone (o : ℝ) (c : ℕ → Config n) (f : Fin n) (t k : ℕ) : Prop :=
  Outer (-o) (c k) f ∧ c k f 1 = c t f 1 ∧ ∀ j, j ≠ f → c k j 1 < c k f 1

/-- **From a state with `f` alone on top to the next pair**, for every choice: `FiveInside.fiveInside_round` round after round.  No end goes inside in these rounds, so nothing
is asked of them. -/
theorem fiveAfterBoth_rounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (K : FiveInsideHigh o (c t) f W B δ) (B0 : 0 ≤ B) (δ0 : 0 ≤ δ) :
    ∀ T, t ≤ T → ((∀ k, t ≤ k → k ≤ T → FiveAfterBothAlone o c f t k) ∧
        ∃ W', W ≤ W' ∧ FiveInsideHigh o (c T) f W' (B + 2 * fiveInsideMoves c t T) (δ + fiveInsideMoves c t T / 2)) ∨
      ∃ v g, t < v ∧ v ≤ T ∧ (∀ k, t ≤ k → k < v → FiveAfterBothAlone o c f t k) ∧ Pair o (c v) g f ∧ 3 / 2 * W ≤ fiveFarWidth o (c v) g f ∧
        FiveBillsState o (c v) g f √(1 + 4 / 3 * (δ + fiveInsideMoves c t v / 2) ^ 2) (B + 2 * fiveInsideMoves c t v + 1)
          (max (2 / 3 * (δ + fiveInsideMoves c t v / 2)) (1 / 2)) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base =>
    have e0 : (fiveInsideMoves c t t : ℝ) = 0 := by simp [fiveInsideMoves]
    refine Or.inl ⟨fun k a b => ?_, W, le_rfl, by rw [e0]; simpa using K⟩
    obtain rfl : k = t := le_antisymm b a
    exact ⟨K.out, rfl, K.low⟩
  | succ T h ih =>
    rcases ih with ⟨h1, W', h2, h3⟩ | ⟨v, g, a1, a2, a3⟩
    · have N0 : (0 : ℝ) ≤ fiveInsideMoves c t T := Nat.cast_nonneg _
      have e1 := fiveInside_moves_succ c h
      have hb : Broad (c T) := by
        obtain ⟨i, hi⟩ := h3.reach
        have := h3.pos
        rcases h3.ho with ho | ho <;> rw [ho] at hi
        · exact ⟨f, i, by linarith⟩
        · exact ⟨i, f, by linarith⟩
      obtain ⟨h4, h5⟩ := fiveInside_round hχ hr h3 (by linarith) (by linarith) (fun g hg => fiveNextPair_out hχ hr hb h3.ho h3.out h3.low hg)
        (b := B + 2 * fiveInsideMoves c t (T + 1)) (d := δ + fiveInsideMoves c t (T + 1) / 2) (by rw [e1]; ring) (by rw [e1]; ring)
      have h6 : c (T + 1) f 1 = c t f 1 := h4.trans (h1 T h le_rfl).2.1
      rcases h5 with ⟨W'', h7, h8⟩ | ⟨g, h7, h8, h9⟩
      · refine Or.inl ⟨fun k a b => ?_, W'', h2.trans h7, h8⟩
        rcases Nat.lt_or_ge T k with hk | hk
        · obtain rfl : k = T + 1 := by omega
          exact ⟨h8.out, h6, h8.low⟩
        · exact h1 k a hk
      · exact Or.inr ⟨T + 1, g, by omega, le_rfl, fun k a b => h1 k a (by omega), h7, by linarith, h9⟩
    · exact Or.inr ⟨v, g, a1, by omega, a3⟩

/-- **The next pair at `v`, after both ends went inside in round `r`.**  `h` is the higher of the two new ends and stays an end, alone on top before `v`; `g` comes to its
level.  No end goes inside between.  The state at `v` is given by the old one, the number `m` of colours, and the number of rounds in which robots that are no ends moved. -/
structure FiveAfterBothAt (m : ℕ) (o : ℝ) (c : ℕ → Config n) (e f : Fin n) (A B δ : ℝ) (r v : ℕ) (o' : ℝ) (g h : Fin n) : Prop where
  late : r + 1 ≤ v
  alone : ∀ k, r + 1 ≤ k → k < v → FiveAfterBothAlone o' c h (r + 1) k
  quiet : ∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))
  pair : Pair o' (c v) g h
  wide : Real.cos (brk m) * fiveFarWidth o (c r) e f ≤ fiveFarWidth o' (c v) g h
  state : FiveBillsState o' (c v) g h
    (max (fiveAfterBothDisc m A B + 2 * fiveInsideMoves c (r + 1) v + 1) √(1 + 4 / 3 * (fiveAfterBothDepth m δ + fiveInsideMoves c (r + 1) v / 2) ^ 2))
    (fiveAfterBothDisc m A B + 2 * fiveInsideMoves c (r + 1) v + 1) (fiveAfterBothDepth m δ + fiveInsideMoves c (r + 1) v / 2)

/-- The case in which `u'` is the higher one. -/
theorem fiveAfterBoth_side (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (U : FiveAfterBothNext o (c r) e f u) (U' : FiveAfterBothNext (-o) (c r) f e u') (B0 : 0 ≤ B)
    (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) (ht : c (r + 1) u 1 < c (r + 1) u' 1) :
    ∃ v g, FiveAfterBothAt m o c e f A B δ r v o g u' ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  have K := fiveAfterBoth_high hχ hr H he hf U U' B0 δ0 hS ht
  have hm := Fin.pos (col e)
  have b0 := (fiveAfterBoth_disc hm A B).1
  have d1 := fiveAfterBoth_depth hm δ0
  have hb := fiveInside_broad H
  have O : Outer o (c (r + 1)) u := by
    obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H he hf U U'
    have K := (fiveAfterBoth_outer hχ (hr.inj r) H T.sign T.goE U).2
    rw [← es] at K
    exact fun j hj => Or.inl (K j hj)
  have w0 := (fivePairRounds_both hχ hr H he hf O K.out).2.2.2.2
  have key : ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → ∃ v g, v ≤ T ∧ FiveAfterBothAt m o c e f A B δ r v o g u' := fun T hE => by
    have hT : r + 1 ≤ T := by
      obtain ⟨t, h0, h1, h2⟩ := epochs_of_between hE
      have := Epochs.mono h2 (Nat.zero_le (2 * n + 2)) le_rfl
      omega
    rcases fiveAfterBoth_rounds hχ hr K b0 (by linarith) T hT with ⟨h1, -⟩ | ⟨v, g, h1, h2, h3, h4, h5, h6⟩
    · have := fiveNextPair_epochs hχ hr hb H.ho (fun k a b => ⟨(h1 k a b).1, (h1 k a b).2.2⟩) hE
      omega
    · have N0 : (0 : ℝ) ≤ fiveInsideMoves c (r + 1) v := Nat.cast_nonneg _
      refine ⟨v, g, h2, h1.le, h3, fun k a b => fiveNextPair_quiet hχ hr (run_broad hχ hr hb k (by omega)) H.ho (h3 k a b).1 (h3 k a b).2.2, h4, ?_,
        fiveAfterBoth_billsMono h4 h6 (Real.sqrt_nonneg _) (le_max_right _ _) (by linarith) le_rfl (max_le (by linarith) (by linarith))⟩
      have := K.pos
      linarith
  obtain ⟨T, hT⟩ := exists_epochsBetween hr.ssync.2 (2 * n + 2) (r + 1)
  obtain ⟨v, g, -, hv⟩ := key T hT
  refine ⟨v, g, hv, fun T hT => ?_⟩
  obtain ⟨v', g', h1, h2⟩ := key T hT
  by_contra hno
  have h3 := (hv.alone v' h2.late (by omega)).2.2 g' h2.pair.ne.symm
  rw [h2.pair.lev] at h3
  exact lt_irrefl _ h3

/-- **(2), (3) After both ends went inside in round `r`, the next pair comes within `2 n + 2` epochs, and no end goes inside before it**, for every choice.  Its robot `h` was,
before round `r`, the outermost of the others on one side. -/
theorem fiveAfterBoth_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    ∃ v o' g h, (o' = o ∧ FiveAfterBothNext (-o) (c r) f e h ∨ o' = -o ∧ FiveAfterBothNext o (c r) e f h) ∧
      FiveAfterBothAt m o c e f A B δ r v o' g h ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  obtain ⟨u, u', U, U', -, h1, h2⟩ := fiveAfterBoth_who hχ hr H he hf
  rcases lt_trichotomy (c (r + 1) u 1) (c (r + 1) u' 1) with ht | ht | ht
  · obtain ⟨v, g, h3, h4⟩ := fiveAfterBoth_side hχ hr H he hf U U' B0 δ0 hS ht
    exact ⟨v, o, g, u', Or.inl ⟨rfl, U'⟩, h3, h4⟩
  · obtain ⟨h3, h4⟩ := fiveAfterBoth_level hχ hr H he hf U U' A0 B0 δ0 hS ht
    have b0 := (fiveAfterBoth_disc (Fin.pos (col e)) A B).1
    have e0 : (fiveInsideMoves c (r + 1) (r + 1) : ℝ) = 0 := by simp [fiveInsideMoves]
    refine ⟨r + 1, o, u, u', Or.inl ⟨rfl, U'⟩, ⟨le_rfl, fun k a b => by omega, fun k a b => by omega, h3,
      (fivePairRounds_both hχ hr H he hf ((h1 u).2 rfl) ((h2 u').2 rfl)).2.2.2.2, ?_⟩, fun T hE => ?_⟩
    · rw [e0]
      exact fiveAfterBoth_billsMono h3 h4 (by linarith) ((by linarith : _ ≤ _).trans (le_max_left _ _)) (by linarith) (by linarith) (by linarith)
    · obtain ⟨t, k0, k1, k2⟩ := epochs_of_between hE
      have := Epochs.mono k2 (Nat.zero_le (2 * n + 2)) le_rfl
      omega
  · obtain ⟨v, g, h3, h4⟩ := fiveAfterBoth_side hχ hr (Pair.swap H) (by linarith) (by linarith) U' (by rw [neg_neg]; exact U) A0 δ0
      (fiveAfterBoth_billsSwap H hS) ht
    have e1 : fiveAfterBothDisc m B A = fiveAfterBothDisc m A B := by unfold fiveAfterBothDisc; rw [max_comm B A]
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h3
    rw [fiveBills_width_swap] at k5
    rw [e1] at k6
    exact ⟨v, -o, g, u, Or.inr ⟨rfl, U⟩, ⟨k1, k2, k3, k4, k5, k6⟩, h4⟩

/-- **Every pair of ends has a state**, with some numbers `A`, `B`, `δ`. -/
theorem fiveAfterBoth_some (H : Pair o p e f) : ∃ A B δ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 1 / 2 ≤ δ ∧ FiveBillsState o p e f A B δ := by
  have hW := fiveFarWidth_pos H
  have one : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ (i ≠ e → i ≠ f → InD o (p e) (M * fiveFarWidth o p e f) (p i) ∧
      InD (-o) (p f) (M * fiveFarWidth o p e f) (p i) ∧ p e 1 - p i 1 ≤ M * fiveFarWidth o p e f) := fun i => by
    by_cases ie : i = e
    · exact ⟨0, le_rfl, fun h => absurd ie h⟩
    by_cases jf : i = f
    · exact ⟨0, le_rfl, fun _ h => absurd jf h⟩
    obtain ⟨s1, s2⟩ := H.strict ie jf
    have hl := H.low i ie jf
    have X0 : 0 < o * p e 0 - o * p i 0 := by linarith
    have Y0 : 0 < o * p i 0 - o * p f 0 := by linarith
    obtain ⟨M, hM⟩ : ∃ M, M = ((p i 1 - p e 1) ^ 2 / (o * p e 0 - o * p i 0) + (p i 1 - p e 1) ^ 2 / (o * p i 0 - o * p f 0) +
      fiveFarWidth o p e f + (p e 1 - p i 1)) / fiveFarWidth o p e f := ⟨_, rfl⟩
    have a1 : 0 ≤ (p i 1 - p e 1) ^ 2 / (o * p e 0 - o * p i 0) := by positivity
    have a2 : 0 ≤ (p i 1 - p e 1) ^ 2 / (o * p i 0 - o * p f 0) := by positivity
    have e1 : M * fiveFarWidth o p e f = (p i 1 - p e 1) ^ 2 / (o * p e 0 - o * p i 0) + (p i 1 - p e 1) ^ 2 / (o * p i 0 - o * p f 0) +
      fiveFarWidth o p e f + (p e 1 - p i 1) := by rw [hM, div_mul_cancel₀ _ hW.ne']
    have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
    refine ⟨M, by rw [hM]; exact div_nonneg (by linarith) hW.le, fun _ _ => ⟨?_, ?_, by rw [e1]; linarith⟩⟩
    · unfold InD
      have := mul_le_mul_of_nonneg_left (show (p i 1 - p e 1) ^ 2 / (o * p e 0 - o * p i 0) ≤ M * fiveFarWidth o p e f - (o * p e 0 - o * p i 0) by
        rw [e1]; linarith) X0.le
      rwa [mul_div_cancel₀ _ X0.ne'] at this
    · unfold InD
      rw [H.lev, show -o * p f 0 - -o * p i 0 = o * p i 0 - o * p f 0 by ring]
      have := mul_le_mul_of_nonneg_left (show (p i 1 - p e 1) ^ 2 / (o * p i 0 - o * p f 0) ≤ M * fiveFarWidth o p e f - (o * p i 0 - o * p f 0) by
        rw [e1]; linarith) Y0.le
      rwa [mul_div_cancel₀ _ Y0.ne'] at this
  choose M M0 hM using one
  have M1 : ∀ i, M i ≤ ∑ k, M k := fun i => Finset.single_le_sum (fun k _ => M0 k) (Finset.mem_univ i)
  have S0 : 0 ≤ ∑ k, M k := Finset.sum_nonneg fun k _ => M0 k
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, M k + 1 := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by linarith
  refine ⟨S, S, S, by linarith, by linarith, by linarith, fun i ie jf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM i ie jf
  have h4 : M i ≤ S := by linarith [M1 i]
  have h5 : M i * fiveFarWidth o p e f ≤ S ^ 2 * fiveFarWidth o p e f := mul_le_mul_of_nonneg_right (by nlinarith) hW.le
  obtain ⟨s1, s2⟩ := H.strict ie jf
  unfold InD at h1 h2
  refine ⟨Or.inr ⟨h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)), h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))⟩,
    h3.trans (mul_le_mul_of_nonneg_right h4 hW.le)⟩

/-- **(2) How often an end goes inside again before the next pair: never**, without a state in the hypotheses. -/
theorem fiveAfterBoth_never (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) : ∃ v o' g h, r + 1 ≤ v ∧ Pair o' (c v) g h ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧
      ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  obtain ⟨A, B, δ, A0, B0, δ0, hS⟩ : ∃ A B δ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 1 / 2 ≤ δ ∧ FiveBillsState o (c r) e f A B δ := fiveAfterBoth_some H
  obtain ⟨v, o', g, h, -, h1, h2⟩ := fiveAfterBoth_comes hχ hr H he hf A0 B0 δ0 hS
  exact ⟨v, o', g, h, h1.late, h1.pair, h1.quiet, h2⟩

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
