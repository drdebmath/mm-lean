module

public import MobilityMatters.Survey.Separation.Opaque.FiveLifts
public import MobilityMatters.Survey.Separation.Opaque.FourRise

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: level ends from the bound on the lifts

Hub task #7099, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute `∃ d, FromLifts5 d`
(Lemma 1, p. 16, from the bound `Lifts5` on the epochs in which an end moves).

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, for the flag `false` | `level_of_endEpochs` | PROVED, hypotheses: `Chooser χ`, a run, the bound `EndEpochs` with `c`, and `c n + 2` epochs |
| the flag `true` is still set when the ends are level for the first time | `FlagKept5`, `flagKept_of_shallow` | PROVED (CONDITIONAL: `Shallow5`); for at least two colours also PROVED unconditionally: `FiveShallow.flagKept5_two` (`FiveShallow.lean`, #7115), hypotheses: those of `FlagKept5` and `2 ≤ m` colours |
| what is left: in the round that first makes the ends level, nobody is deep, if one end was alone on top | `Shallow5` | STATED ONLY, not formalised; still open (the one-colour case of `FlagKept5` is open with it) |
| Lemma 1, p. 16, from the bound | `fromLifts5_of_shallow`, `fromLifts5_of_flagKept` | PROVED (CONDITIONAL: `Shallow5`, or `FlagKept5`), gives `FromLifts5 1` |
| Lemma 1, p. 16, from the bound on the lifts | `FromLifts5` | OPEN (partial result above: `FromLifts5 1` conditional on `Shallow5` or `FlagKept5`) |
| the moves of rule 5 before level ends | `acts5` | PROVED, hypotheses: `Chooser χ`, distinct robots, frames with signs `1` or `-1` |
| level ends keep the flag, for every step rule | `flag_of` | PROVED, hypotheses: unique ends of one colour, level; bounds on the depth seen from both ends |
| first phase: one end on the top level, at most one other robot moved | `Near.next`, `Near.final` | PROVED, hypotheses: `OneCircle`, distinct robots, `hT : ∀ i, q i 1 ≤ T`, `Acts`, `MidMove`, and `next` also `hf : p' f = p f`; `final` has `G : Goes (-o) p f (p' f)` and the ends have equal colours (`col e = col f`) |
| second phase: an end that has moved is alone on top | `Alone.next` | PROVED, hypotheses: distinct robots, `Acts`, `MidMove`, the ends have equal colours (`col e = col f`), the depth bound of `Shallow5` in this round |
| the epochs, for every step rule with such rounds | `epoch_end_moves` | PROVED, hypotheses: distinct robots, `Round` in every round, not in one column at the start, no level ends |
| a heir place is deep, seen from both of its ends (our repair G9) | `heir_deep` | PROVED, hypotheses: signs `1` or `-1`, the ends in two columns |
| on one circle: a robot on the circle over two level robots puts everybody between them | `circle_between` | PROVED, hypotheses: `OneCircle`, the robot is lower than the two |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`FlagKept5` for at least two colours is `FiveShallow.flagKept5_two` (hypotheses: those of `FlagKept5` and `2 ≤ m`); the one-colour case (`FiveShallow.FlagKept5One`) and `Shallow5` stay open.

No survey row is booked.

## Search for `FlagKept5` (own program, 70 digits, **not exact arithmetic**; numbers in the notes of #7099)

About 38000 runs from robots on one circle, 3277 of them from starts in which one end hides from the other: the ends never
changed and an end moved at most three times.  In the last 11563 runs the depth was measured in the first round with level ends,
for two level robots and a third one of which at least one has moved: at most `0.33` of the distance to the farther of the two,
and `heir_deep` asks for `0.4`.  If the ends go out only by a small step, the same measure goes far above `0.4` (control).

For `Shallow5`: 13044 more runs, 5363 of them with a first level round of the kind it speaks of; the largest depth was `0.23` of
the distance of the ends, and `Shallow5` allows `1.2`.  This is no proof: the search has few robots, and a chain of ever deeper
false semicircles, each hanging on two robots of the one before, is not excluded by hand for many robots.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLevel

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts

noncomputable section

open Classical

/-! ## Every epoch before level ends is one in which an end moves -/

section Epochs

variable {n : ℕ} {σ : RoundSchedule (Fin n)}

/-- An outermost robot is an extreme one. -/
theorem extreme_of_outer {p : Config n} {o : ℝ} {e : Fin n} (ho : o = 1 ∨ o = -1) (h : Outer o p e) : Extreme p e := by
  rcases ho with rfl | rfl
  · exact Or.inr fun i hi => (h i hi).imp (fun h => by linarith) id
  · exact Or.inl fun i hi => (h i hi).imp (fun h => by linarith) id

/-- **In an epoch before level ends an end moves**, for every step rule whose rounds are `Round`s. -/
theorem epoch_end_moves {p : ℕ → Config n} {s u : ℕ} (hp : ∀ t, Function.Injective (p t))
    (hR : ∀ t, Round (σ t) (p t) (p (t + 1))) (hσ : RoundEpoch σ s u) (hb : Broad (p s))
    (hL : ∀ r, s ≤ r → r < u → ¬ Level (p r)) :
    ∃ r, s ≤ r ∧ r < u ∧ ∃ e, Extreme (p r) e ∧ p (r + 1) e ≠ p r e := by
  obtain ⟨r, h1, h2, h⟩ := epoch_climbs hp hR hσ hb hL
  refine ⟨r, h1, h2, ?_⟩
  rcases h with ⟨o, e, ho, he, hs, hov⟩ | ⟨o, e, ho, he, h⟩
  · refine ⟨e, extreme_of_outer ho he, fun h' => ?_⟩
    have h3 := ((hR r).climb o e ho (broad_from hp hR hb hL r h1 h2.le) he hs hov).1
    rw [h'] at h3; exact lt_irrefl _ h3
  · refine ⟨e, extreme_of_outer ho he, fun h' => ?_⟩
    rw [h'] at h; exact lt_irrefl _ h

/-- Consecutive epochs as a sequence of rounds. -/
theorem epochs_seq : ∀ {m s t : ℕ}, EpochsBetween σ m s t →
    ∃ v : ℕ → ℕ, v 0 = s ∧ (∀ i, i < m → RoundEpoch σ (v i) (v (i + 1))) ∧ v m ≤ t
  | 0, s, _, h => ⟨fun _ => s, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | m + 1, s, t, h => by
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨v, h0, h1, h2⟩ := epochs_seq h
    refine ⟨fun i => Nat.casesOn i s v, rfl, fun i hi => ?_, h2⟩
    cases i with
    | zero => change RoundEpoch σ s (v 0); rw [h0]; exact hu
    | succ i => exact h1 i (by omega)

end Epochs

/-! ## Lemma 1 -/

section Lemma1

variable {n m c : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

/-- **Lemma 1 for the flag `false`**: if an end moves in at most `c n` epochs before level ends, then the ends are level
within `c n + 2` epochs. -/
theorem level_of_endEpochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ p)
    (hc : EndEpochs (step5 χ) c (fun _ _ _ _ => True) fun _ _ _ p => Level p) {t T : ℕ}
    (hE : EpochsBetween σ (c * n + 2) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ Level (p u) := by
  by_contra hno
  push Not at hno
  have hR := run_rounds hχ hr
  obtain ⟨v, h0, hv, hvT⟩ := epochs_seq hE
  have mono : ∀ j, j ≤ c * n + 2 → t ≤ v j ∧ ∀ i, i ≤ j → v i ≤ v j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨h0.ge, fun i hi => by rw [Nat.le_zero.1 hi]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := (hv j (by omega)).1
      refine ⟨h1.trans h3, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact (h2 i (by omega)).trans h3
      · rw [le_antisymm hi h]
  have hL : ∀ r, t ≤ r → r < v (c * n + 2) → ¬ Level (p r) := fun r h1 h2 => hno r h1 (h2.le.trans hvT)
  obtain ⟨e, -⟩ := hr.ssync.1 t
  have hb1 : Broad (p (v 1)) := broad_of_epoch hr.inj hR (hv 0 (by omega)) (two_robots hr e) fun r h1 h2 =>
    hL r (h0 ▸ h1) (h2.trans_le ((mono (c * n + 2) le_rfl).2 1 (by omega)))
  have hb : ∀ i, 1 ≤ i → i ≤ c * n + 2 → Broad (p (v i)) := fun i h1 h2 =>
    broad_from hr.inj hR hb1 (u := v i)
      (fun r h h' => hL r ((mono 1 (by omega)).1.trans h) (h'.trans_le ((mono (c * n + 2) le_rfl).2 i h2))) _
      ((mono i h2).2 1 h1) le_rfl
  have key := hc n m col σ p hr (c * n + 1) (fun i => v (i + 1)) (fun i => v (i + 2)) trivial (fun i hi => ?_)
    fun r h1 h2 => hL r ((mono 1 (by omega)).1.trans h1) h2
  · omega
  · refine ⟨hv (i + 1) (by omega), le_rfl, ?_⟩
    exact epoch_end_moves hr.inj hR (hv (i + 1) (by omega)) (hb (i + 1) (by omega) (by omega)) fun r h1 h2 =>
      hL r ((mono (i + 1) (by omega)).1.trans h1) (h2.trans_le ((mono (c * n + 2) le_rfl).2 (i + 2) (by omega)))

/-- **What is left of `FromLifts5`**: from ends of one colour, nobody on a heir place, and all robots on one circle, the flag
is still set in the first round in which the ends are level.  This is a safety statement, without any bound on the time.
NOT PROVED. -/
def FlagKept5 : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
  Run (step5 χ) col σ p → ∀ t u, t ≤ u → SameExt3 col (p t) → OneCircle (p t) → (∀ r, t ≤ r → r < u → ¬ Level (p r)) →
    Level (p u) → SameExt3 col (p u)

/-- **Lemma 1 (p. 16) from the bound on the lifts and `FlagKept5`**, with the constant `1`. -/
theorem fromLifts5_of_flagKept (h : FlagKept5) : FromLifts5 1 := by
  intro χ hχ c hc f n m col σ p hr t T hA hE
  obtain ⟨e, -⟩ := hr.ssync.1 t
  have hn : 2 ≤ n := by
    obtain ⟨i, j, hij⟩ := two_robots hr e
    have h1 := i.isLt; have h2 := j.isLt
    have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    omega
  have hE' : ∃ T' ≤ T, EpochsBetween σ (c * n + 2) t T' := by
    have e1 : (c + 1) * n = c * n + 2 + (n - 2) := by rw [add_mul, one_mul]; omega
    rw [e1] at hE
    obtain ⟨T', h1, h2⟩ := Counting.epochsBetween_split hE
    exact ⟨T', h2.le, h1⟩
  obtain ⟨T', hT, hE'⟩ := hE'
  have hex : ∃ u, t ≤ u ∧ Level (p u) := by
    obtain ⟨u, h1, -, h2⟩ := level_of_endEpochs hχ hr hc hE'
    exact ⟨u, h1, h2⟩
  obtain ⟨u, h1, h2, h3⟩ := level_of_endEpochs hχ hr hc hE'
  obtain ⟨h4, h5⟩ := Nat.find_spec hex
  have h6 : Nat.find hex ≤ u := Nat.find_min' hex ⟨h1, h3⟩
  refine ⟨Nat.find hex, h4, h6.trans (h2.trans hT), h5, fun hf => ?_⟩
  obtain ⟨h7, h8⟩ := hA hf
  exact h χ hχ n m col σ p hr t _ h4 h7 h8 (fun r h9 h10 h11 => Nat.find_min hex h10 ⟨h9, h11⟩) h5

end Lemma1

/-! ## Towards `FlagKept5`: where a heir place is -/

section Heir

/-- The angle of the heir place is between `π / 4` and `π / 2`, for every palette. -/
theorem brk_bounds (m : ℕ) : Real.pi / 4 ≤ brk m ∧ brk m ≤ Real.pi / 2 := by
  have hpi := Real.pi_pos
  unfold brk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, div_zero, sub_zero]
    exact ⟨by linarith, le_rfl⟩
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : Real.pi / (4 * m) ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
    have h3 : 0 ≤ Real.pi / (4 * m) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- **A heir place is deep, seen from both of its ends**: its depth is at least `2 / 5` of its horizontal distance from
each of the two. -/
theorem heir_deep {a b q : P} {m : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hab : a 0 < b 0)
    (h : Program.unit a b q = Program.polar s (brk m) 1) :
    2 * (q 0 - a 0) ≤ 5 * (a 1 - q 1) ∧ 2 * (b 0 - q 0) ≤ 5 * (a 1 - q 1) ∧ OnCirc a b q ∧ q 1 < a 1 := by
  obtain ⟨h1, h2⟩ := brk_bounds m
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos (brk m) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
  have hle : Real.cos (brk m) ≤ Real.sin (brk m) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 (by linarith)
  have hsq := Real.sin_sq_add_cos_sq (brk m)
  generalize hx : Real.cos (brk m) = x at hc hle hsq
  generalize hy : Real.sin (brk m) = y at hle hsq h
  have hy2 : 2 / 3 ≤ y := by nlinarith
  have hx1 : 2 * (1 + x) ≤ 5 * y := by linarith
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hr0 : 0 < radius a b := by rw [hr]; linarith
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [Program.unit, Program.polar, hx, hy] at e1 e2
  rw [div_eq_iff hr0.ne'] at e1 e2
  have hm : midX a b = a 0 + radius a b := by rw [hr]; unfold midX; ring
  have hb : b 0 = a 0 + 2 * radius a b := by rw [hr]; ring
  have key := mul_le_mul_of_nonneg_left hx1 hr0.le
  have hxr := mul_nonneg hr0.le hc
  have hyr : 0 < radius a b * y := mul_pos hr0 (by linarith)
  refine ⟨?_, ?_, ?_, by nlinarith⟩
  · rcases hs with rfl | rfl <;> nlinarith
  · rcases hs with rfl | rfl <;> nlinarith
  · unfold OnCirc
    rw [e1, e2]
    rcases hs with rfl | rfl <;> linear_combination radius a b ^ 2 * hsq

/-- **Robots that have not moved give no heir place outside the ends**: if all of `p` is on one circle, two robots `e`, `e'`
are level, and a lower robot `i` is on the circle over them, then this is the one circle, and everybody is between them. -/
theorem circle_between {n : ℕ} {p : Config n} (hO : OneCircle p) {e e' i : Fin n} (h0 : p e 0 < p e' 0)
    (h1 : p e 1 = p e' 1) (hi : OnCirc (p e) (p e') (p i)) (hl : p i 1 < p e 1) (j : Fin n) :
    p e 0 ≤ p j 0 ∧ p j 0 ≤ p e' 0 := by
  obtain ⟨c, r, hc⟩ := hO
  have he := hc e; have he' := hc e'; have hci := hc i; have hj := hc j
  rw [← h1] at he'
  have hr : radius (p e) (p e') = (p e' 0 - p e 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hc0 : c 0 = (p e 0 + p e' 0) / 2 := by
    have h : (p e' 0 - p e 0) * (p e 0 + p e' 0 - 2 * c 0) = 0 := by linear_combination he' - he
    rcases mul_eq_zero.1 h with h | h <;> linarith
  unfold OnCirc midX at hi
  rw [hr] at hi
  have hc1 : c 1 = p e 1 := by
    have h : (p e 1 - c 1) * (p i 1 - p e 1) = 0 := by
      rw [hc0] at he hci
      linear_combination (hci - he - hi) / 2
    rcases mul_eq_zero.1 h with h | h <;> linarith
  rw [hc1, hc0] at hj
  rw [hc1, hc0] at he
  have h2 : (p j 0 - (p e 0 + p e' 0) / 2) ^ 2 ≤ ((p e' 0 - p e 0) / 2) ^ 2 := by
    nlinarith [sq_nonneg (p j 1 - p e 1)]
  have h3 := abs_le_of_sq_le_sq' h2 (by linarith)
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

end Heir

/-! ## The moves of rule 5, as far as `FlagKept5` needs them -/

section Kinds

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i e : Fin n} {χ : Choice} {o : ℝ} {x : P}

/-- A short move down of robot `i` to `x`: by less than a third of the way to any other column, to the level of nobody in
sight, and on no line through two robots in sight. -/
def Sunk (p : Config n) (i : Fin n) (x : P) : Prop :=
  x 1 < p i 1 ∧ (∀ j, p j 0 ≠ p i 0 → 3 * |x 0 - p i 0| < |p j 0 - p i 0| ∧ 3 * (p i 1 - x 1) < |p j 0 - p i 0|) ∧
    (∀ j, j ≠ i → SeesOpaque p i j → p j 1 ≠ x 1) ∧
    ∀ j k, j ≠ i → k ≠ i → j ≠ k → SeesOpaque p i j → SeesOpaque p i k → turn (p j) (p k) x ≠ 0

/-- **When a robot that is no end moves**: it is on the highest level of all, with an end in sight on this level, and sinks;
or the two ends in sight are level, and it is on their level, or lower with nobody higher than them in sight. -/
def MidKind (p : Config n) (i : Fin n) (x : P) : Prop :=
  x = p i ∨
  ((∀ j, p j 1 ≤ p i 1) ∧ Sunk p i x ∧ ∃ c, c ≠ i ∧ SeesOpaque p i c ∧ p c 1 = p i 1 ∧
    ((∀ j, j ≠ i → SeesOpaque p i j → p c 0 ≤ p j 0) ∨ ∀ j, j ≠ i → SeesOpaque p i j → p j 0 ≤ p c 0)) ∨
  ∃ l r, l ≠ i ∧ r ≠ i ∧ SeesOpaque p i l ∧ SeesOpaque p i r ∧ p l 1 = p r 1 ∧ p l 0 < p r 0 ∧
    (∀ j, j ≠ i → SeesOpaque p i j → p l 0 ≤ p j 0 ∧ p j 0 ≤ p r 0) ∧
    (p i 1 = p l 1 ∨ (p i 1 < p l 1 ∧ ∀ j, j ≠ i → SeesOpaque p i j → p j 1 ≤ p l 1))

/-- **Where an end goes that has somebody above it**: to the highest level in sight, and out by twice the way to a robot in
sight, and by three times width and height if it sees two robots. -/
def Goes (o : ℝ) (p : Config n) (e : Fin n) (x : P) : Prop :=
  (∃ j, j ≠ e ∧ SeesOpaque p e j ∧ x 1 = p j 1) ∧ (∀ j, j ≠ e → SeesOpaque p e j → p j 1 ≤ x 1) ∧
    (∀ j, j ≠ e → SeesOpaque p e j → 2 * |p j 0 - p e 0| ≤ o * x 0 - o * p e 0) ∧
    ∀ j k, j ≠ e → k ≠ e → j ≠ k → SeesOpaque p e j → SeesOpaque p e k →
      3 * (|p j 0 - p e 0| + |p j 1 - p k 1|) ≤ o * x 0 - o * p e 0

/-- **What an end on the highest level does**: it stays, or the other end in sight is on its level; then it goes further out,
or it sees a robot that is deep, measured by the distance of the columns. -/
def Tops (o : ℝ) (p : Config n) (e : Fin n) (x : P) : Prop :=
  x = p e ∨ ∃ c, c ≠ e ∧ SeesOpaque p e c ∧ p c 1 = p e 1 ∧ (∀ j, j ≠ e → SeesOpaque p e j → o * p c 0 ≤ o * p j 0) ∧
    ((o * p e 0 < o * x 0 ∧ x 1 = p e 1) ∨
      ∃ h, h ≠ e ∧ SeesOpaque p e h ∧ p h 1 < p e 1 ∧ 2 * (o * p e 0 - o * p h 0) ≤ 5 * (p e 1 - p h 1))

/-- What `FlagKept5` needs of a round. -/
structure Acts (p p' : Config n) : Prop where
  mid : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidKind p i (p' i)
  goes : ∀ o e, o = 1 ∨ o = -1 → Broad p → Outer o p e → Over p e → p' e = p e ∨ Goes o p e (p' e)
  tops : ∀ o e, o = 1 ∨ o = -1 → Broad p → Outer o p e → ¬ Over p e → Tops o p e (p' e)

theorem sunk_sink (hq : Function.Injective q) (hχ : Chooser χ)
    (hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) (a b : P) :
    Sunk q i (sinkBy χ a b (q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨h1, h2⟩ := sink_low (a := a) (b := b) hχ hc hown
  have hG := sink_good5 (a := a) (b := b) hχ hc hown
  have hh := horiz_pos hc
  have hv : ∀ j, j ≠ i → SeesOpaque q i j → q j ∈ (globalView col q i).image Prod.fst := fun j h h' =>
    mem_vis.2 ⟨j, h, h', rfl⟩
  have hall := fun r hr => horiz_all (col := col) (i := i) hq r hr
  set S := (globalView col q i).image Prod.fst
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧
      sinkBy χ a b (q i) S 0 - q i 0 = w * (inward a b (q i) * (horiz (q i) S / 3)) := by
    unfold sinkBy
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := q i) hχ fun w => !₂[q i 0 + w.1 * (inward a b (q i) * (horiz (q i) S / 3)),
      q i 1 - w.2 * (min (near (q i) S) (horiz (q i) S) / 3)]
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp
  have hpos : 0 < w * (horiz (q i) S / 3) := mul_pos hw.1 (by positivity)
  have hlt : w * (horiz (q i) S / 3) < horiz (q i) S / 3 := by nlinarith [hw.2]
  have h3 : |sinkBy χ a b (q i) S 0 - q i 0| < horiz (q i) S / 3 := by
    rw [e]
    rcases inward_cases a b (q i) with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hpos]; exact hlt
    · rw [neg_one_mul, mul_neg, abs_neg, abs_of_pos hpos]; exact hlt
  have h4 := min_le_right (near (q i) S) (horiz (q i) S)
  refine ⟨h1, fun j hj => ?_, fun j j1 j2 => hG.2.1 _ (hv j j1 j2), fun j k j1 k1 jk j2 k2 =>
    hG.2.2 _ (hv j j1 j2) _ (hv k k1 k2) (hq.ne jk)⟩
  have := hall j hj
  constructor <;> linarith

/-- **The rule of a robot between the ends in sight**, in its frame. -/
theorem mid_kind (hq : Function.Injective q) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    MidKind q i (midRule5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
      (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  obtain ⟨hL, hR⟩ := not_or.1 hT
  unfold LeftTerm at hL
  unfold RightTerm at hR
  push Not at hL hR
  obtain ⟨y, hy, y0, y1⟩ := hL
  obtain ⟨y', hy', y0', y1'⟩ := hR
  obtain ⟨haS, haL⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨y, hy⟩
  have hal := fun y hy => left_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  have hbl := fun y hy => right_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  obtain ⟨a, a1, a2, ha⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL hal ⊢
  rw [← hb] at hbS hbL hbl ⊢
  have vis : ∀ j, j ≠ i → SeesOpaque q i j → q j ∈ (globalView col q i).image Prod.fst := fun j h h' =>
    mem_vis.2 ⟨j, h, h', rfl⟩
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with c2
    · refine Or.inr (Or.inl ⟨fun j => ?_, sunk_sink hq hχ ?_ _ _, ?_⟩)
      · by_cases hj : j = i
        · rw [hj]
        obtain ⟨z, hz, t, t0, -, -, e1⟩ := ray_vis (col := col) hq hj
        have h1 := c2.2 z hz
        by_contra h
        have := mul_pos t0 (sub_pos.2 (not_le.1 h))
        linarith
      · by_contra hno
        push Not at hno
        have h1 := y1 (hno y hy)
        have h2 := y1' (hno y' hy')
        have h3 := hal y hy (by rw [hno y hy, hno _ haS])
        have h4 := hbl y' hy' (by rw [hno y' hy', hno _ hbS])
        rcases c2.1 with h | h <;> linarith
      · rcases c2.1 with h | h
        · exact ⟨a, a1, a2, h.symm, Or.inl fun j j1 j2 => haL _ (vis j j1 j2)⟩
        · exact ⟨b, b1, b2, h.symm, Or.inr fun j j1 j2 => hbL _ (vis j j1 j2)⟩
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  have pair : ∀ x : P, (q i 1 = q a 1 ∨ (q i 1 < q a 1 ∧ ∀ j, j ≠ i → SeesOpaque q i j → q j 1 ≤ q a 1)) → MidKind q i x :=
    fun x h => Or.inr (Or.inr ⟨a, b, a1, b1, a2, b2, hl, hab, fun j j1 j2 => ⟨haL _ (vis j j1 j2), hbL _ (vis j j1 j2)⟩, h⟩)
  by_cases c3 : q i 1 = q a 1
  · exact pair _ (Or.inl c3)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ x, Above (q a) (q b) ((globalView col q i).image Prod.fst) x
  · rw [ite_eq_left c4]; exact Or.inl rfl
  · obtain ⟨c4, c6⟩ := not_or.1 c4
    refine pair _ (Or.inr ⟨lt_of_le_of_ne (not_lt.1 c4) c3, fun j j1 j2 => ?_⟩)
    by_contra h
    have h := not_le.1 h
    refine c6 ⟨q j, vis j j1 j2, fun h' => ?_, fun h' => ?_, h.le⟩
    · rw [h'] at h; exact lt_irrefl _ h
    · rw [h', hl] at h; exact lt_irrefl _ h

/-! ### The ends -/

theorem far_out {A : Finset P} {y z u v : P} (hy : y ∈ A) (hz : z ∈ A) (hu : u ∈ A) (hv : v ∈ A) {N : ℝ} (hN : N ≤ A.card) :
    N * (|y 0 - z 0| + |u 1 - v 1|) ≤ A.card * span A := by
  have a1 := Distinct.lowOf_le hy fun q : P => q 0
  have a2 := Distinct.lowOf_le hz fun q : P => q 0
  have a3 := Distinct.le_highOf hy fun q : P => q 0
  have a4 := Distinct.le_highOf hz fun q : P => q 0
  have b1 := Distinct.lowOf_le hu fun q : P => q 1
  have b2 := Distinct.lowOf_le hv fun q : P => q 1
  have b3 := Distinct.le_highOf hu fun q : P => q 1
  have b4 := Distinct.le_highOf hv fun q : P => q 1
  simp only at a1 a2 a3 a4 b1 b2 b3 b4
  have h1 : |y 0 - z 0| ≤ highOf A (fun q => q 0) - lowOf A fun q => q 0 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |u 1 - v 1| ≤ highOf A (fun q => q 1) - lowOf A fun q => q 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := abs_nonneg (y 0 - z 0)
  have h4 := abs_nonneg (u 1 - v 1)
  have h5 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_right hN (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ h5)
  unfold span; linarith

theorem goes5 (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hov : Over q e) :
    Goes o q e (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) := by
  have hown := own_not (col := col) (i := e) hq
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ (globalView col q e).image Prod.fst, q e 1 < y 1 := by
    obtain ⟨j, hj⟩ := hov
    obtain ⟨y, hy, t, t0, -, -, e1⟩ := ray_vis (col := col) hq (i := e) (r := j) fun h => by
      rw [h] at hj; exact lt_irrefl _ hj
    have := mul_pos t0 (sub_pos.2 hj)
    exact ⟨y, hy, by linarith⟩
  have hc : ¬ ((∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1) := fun h => not_lt.2 (h.2 y hy) hy1
  have vis : ∀ j, j ≠ e → SeesOpaque q e j → q j ∈ (globalView col q e).image Prod.fst := fun j h h' =>
    mem_vis.2 ⟨j, h, h', rfl⟩
  have key : ∀ x : P, ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) *
        span (insert (q e) ((globalView col q e).image Prod.fst)) ≤ o * x 0 - o * q e 0 →
      x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun y => y 1) → Goes o q e x := by
    intro x h1 h2
    have hle : ∀ z ∈ (globalView col q e).image Prod.fst, z 1 ≤ x 1 := fun z hz => by
      rw [h2]; exact Distinct.le_highOf (Finset.mem_insert_of_mem hz) fun y : P => y 1
    refine ⟨?_, fun j j1 j2 => hle _ (vis j j1 j2), fun j j1 j2 => ?_, fun j k j1 k1 jk j2 k2 => ?_⟩
    · obtain ⟨z, hz, hz1⟩ := highOf_mem ⟨_, hz⟩ fun y => y 1
      rcases Finset.mem_insert.1 hz with h | h
      · have h3 := hle y hy
        rw [h2, ← hz1, h] at h3
        exact absurd hy1 (not_lt.2 h3)
      · obtain ⟨j, j1, j2, rfl⟩ := mem_vis.1 h
        exact ⟨j, j1, j2, by rw [h2, ← hz1]⟩
    · have hv := vis j j1 j2
      have hN : (2 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
        rw [Finset.card_insert_of_notMem hown]
        have : 1 ≤ ((globalView col q e).image Prod.fst).card := Finset.card_pos.2 ⟨_, hv⟩
        exact_mod_cast Nat.succ_le_succ this
      have := far_out (Finset.mem_insert_of_mem hv) hz hz hz hN
      rw [sub_self, abs_zero, add_zero] at this
      exact this.trans h1
    · have hv := vis j j1 j2
      have hw := vis k k1 k2
      have hN : (3 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
        rw [Finset.card_insert_of_notMem hown]
        have : 1 < ((globalView col q e).image Prod.fst).card := Finset.one_lt_card.2 ⟨_, hv, _, hw, hq.ne jk⟩
        exact_mod_cast Nat.succ_le_succ this
      exact (far_out (Finset.mem_insert_of_mem hv) hz (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw) hN).trans h1
  have a1 := Distinct.lowOf_le hz fun y : P => y 0
  have a2 := Distinct.le_highOf hz fun y : P => y 0
  simp only at a1 a2
  unfold endRule5
  rw [ite_eq_right hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · rw [ite_eq_left h]
    refine key _ ?_ rfl
    show _ ≤ -1 * (lowOf _ _ - _ * _) - _
    linarith
  · rw [ite_eq_right h]
    refine key _ ?_ rfl
    show _ ≤ 1 * (highOf _ _ + _ * _) - _
    linarith

/-- Who makes an end go inside is deep. -/
theorem heir_seen (hm : 0 < m) {a b : Fin n} {s : ℝ} (hs : s = 1 ∨ s = -1) (hab : q a 0 < q b 0)
    (hL : Leaves3 (q a) (q b) (q e) (globalView col q e) ((globalView col q e).image Prod.fst) s) :
    ∃ h, h ≠ e ∧ SeesOpaque q e h ∧ 2 * (q h 0 - q a 0) ≤ 5 * (q a 1 - q h 1) ∧
      2 * (q b 0 - q h 0) ≤ 5 * (q a 1 - q h 1) ∧ q h 1 < q a 1 := by
  obtain ⟨-, -, -, y, hy, hy'⟩ := hL
  obtain ⟨hy, -, -⟩ := Finset.mem_filter.1 hy
  obtain ⟨_, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨_, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨-, je, sj⟩ := Finset.mem_filter.1 hj
  simp only at hy'
  have h1 := congrArg (bend (warp (viewAt (q a) (q b) (q e) (globalView col q e))))
    (hy'.trans (FourRise.heir_plane hm (viewAt (q a) (q b) (q e) (globalView col q e)) hs).symm)
  rw [bend_back hm, bend_back hm] at h1
  obtain ⟨h2, h3, -, h4⟩ := heir_deep hs hab h1
  exact ⟨j, je, sj, h2, h3, h4⟩

theorem tops5 (hm : 0 < m) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty) (he : Outer o q e) (hov : ¬ Over q e) :
    Tops o q e (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) := by
  have hown := own_not (col := col) (i := e) hq
  have hsp := span_pos hown hS
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 < q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ < _
    simp only at this; linarith
  have hR0 : q e 0 < farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ < highOf _ _ + _ * _
    simp only at this; linarith
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
    exact not_lt.1 fun h => hov ⟨j, h⟩
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    refine ⟨fun y hy h => ?_, hle⟩
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · exact hov ⟨j, h'⟩
  have hh : highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun y => y 1) = q e 1 := by
    obtain ⟨y, hy, hy1⟩ := highOf_mem ⟨_, hz⟩ fun y => y 1
    refine le_antisymm ?_ (Distinct.le_highOf hz fun y : P => y 1)
    rw [← hy1]
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
    · exact hle y h
  have vis : ∀ j, j ≠ e → SeesOpaque q e j → q j ∈ (globalView col q e).image Prod.fst := fun j h h' =>
    mem_vis.2 ⟨j, h, h', rfl⟩
  unfold endRule5
  rw [ite_eq_left hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, hr, h⟩
  · rw [ite_eq_left h]
    obtain ⟨hbS, hbL⟩ := right_mem hS
    obtain ⟨b, b1, b2, hb⟩ := mem_vis.1 hbS
    rw [← hb] at hbS hbL ⊢
    have hab : q e 0 < q b 0 := by
      rcases h _ hbS with h | ⟨h, -⟩
      · exact h
      · exact absurd h (hc.1 _ hbS)
    have out : ∀ j, j ≠ e → SeesOpaque q e j → -1 * q b 0 ≤ -1 * q j 0 := fun j j1 j2 => by linarith [hbL _ (vis j j1 j2)]
    by_cases hW : Wide5 (q e) (q b) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      exact Or.inr ⟨b, b1, b2, hW.1.symm, out, Or.inl ⟨by linarith, hh⟩⟩
    rw [ite_eq_right hW]
    unfold endDest3
    split_ifs with d
    · obtain ⟨j, j1, j2, j3, -, j4⟩ := heir_seen hm (Or.inr rfl) hab d
      exact Or.inr ⟨b, b1, b2, d.1.symm, out, Or.inr ⟨j, j1, j2, j4, by linarith⟩⟩
    · exact Or.inl rfl
  · rw [ite_eq_right h]
    obtain ⟨haS, haL⟩ := left_mem hS
    obtain ⟨a, a1, a2, ha⟩ := mem_vis.1 haS
    rw [← ha] at haS haL ⊢
    have hab : q a 0 < q e 0 := by
      rcases hr _ haS with h | ⟨h, -⟩
      · exact h
      · exact absurd h (hc.1 _ haS)
    have out : ∀ j, j ≠ e → SeesOpaque q e j → 1 * q a 0 ≤ 1 * q j 0 := fun j j1 j2 => by linarith [haL _ (vis j j1 j2)]
    by_cases hW : Wide5 (q a) (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      exact Or.inr ⟨a, a1, a2, hW.1, out, Or.inl ⟨by linarith, hh⟩⟩
    rw [ite_eq_right hW]
    unfold endDest3
    split_ifs with d
    · have hl : q a 1 = q e 1 := d.1
      obtain ⟨j, j1, j2, -, j3, j4⟩ := heir_seen hm (Or.inl rfl) hab d
      exact Or.inr ⟨a, a1, a2, hl, out, Or.inr ⟨j, j1, j2, by linarith, by linarith⟩⟩
    · exact Or.inl rfl

/-! ### Back to the plane -/

theorem midKind_back {s : ℝ} (hs : s = 1 ∨ s = -1) (h : MidKind (fl s p) i x) : MidKind p i (Program.flip s x) := by
  rcases hs with rfl | rfl
  · rw [fl_one] at h; rw [flip_one_eq]; exact h
  have hv : ∀ j, SeesOpaque (fl (-1) p) i j ↔ SeesOpaque p i j := fun j => sees_flip (Or.inr rfl) p i j
  rcases h with h | ⟨h1, ⟨h2, h3, h4, h5⟩, c, c1, c2, c3, c4⟩ | ⟨l, r, l1, r1, l2, r2, h1, h2, h3, h4⟩
  · left; rw [h]; exact Program.flip_flip (Or.inr rfl) _
  · simp only [flip_zero', flip_one'] at h1 h2 h3 h4 c3 c4
    refine Or.inr (Or.inl ⟨h1, ⟨by rw [flip_one']; exact h2, fun j hj => ?_, fun j j1 j2 => by
      rw [flip_one']; exact h4 j j1 ((hv j).2 j2), fun j k j1 k1 jk j2 k2 h => ?_⟩, c, c1, (hv c).1 c2, c3, ?_⟩)
    · have := h3 j fun h => hj (by linarith)
      rw [flip_zero', flip_one', show -1 * x 0 - p i 0 = -(x 0 - -1 * p i 0) by ring, abs_neg,
        show p j 0 - p i 0 = -(-1 * p j 0 - -1 * p i 0) by ring, abs_neg]
      exact this
    · refine h5 j k j1 k1 jk ((hv j).2 j2) ((hv k).2 k2) ?_
      unfold turn at h ⊢
      simp only [flip_zero', flip_one'] at h ⊢
      linear_combination -h
    · rcases c4 with h | h
      · exact Or.inr fun j j1 j2 => by linarith [h j j1 ((hv j).2 j2)]
      · exact Or.inl fun j j1 j2 => by linarith [h j j1 ((hv j).2 j2)]
  · simp only [flip_zero', flip_one'] at h1 h2 h3 h4
    refine Or.inr (Or.inr ⟨r, l, r1, l1, (hv r).1 r2, (hv l).1 l2, h1.symm, by linarith, fun j j1 j2 => ?_, ?_⟩)
    · obtain ⟨u, v⟩ := h3 j j1 ((hv j).2 j2)
      constructor <;> linarith
    · rcases h4 with h | ⟨h, h'⟩
      · exact Or.inl (h.trans h1)
      · exact Or.inr ⟨by linarith, fun j j1 j2 => (h' j j1 ((hv j).2 j2)).trans h1.le⟩

theorem goes_back {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Goes (o * s) (fl s p) e x) : Goes o p e (Program.flip s x) := by
  have hv : ∀ j, SeesOpaque (fl s p) e j ↔ SeesOpaque p e j := fun j => sees_flip hs p e j
  have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
  have e3 : ∀ u v : ℝ, |s * u - s * v| = |u - v| := fun u v => by
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [show -1 * u - -1 * v = -(u - v) by ring, abs_neg]
  have e4 : o * s * x 0 = o * (s * x 0) := by ring
  obtain ⟨⟨j, j1, j2, j3⟩, h1, h2, h3⟩ := h
  simp only [flip_zero', flip_one', e2, e3, e4] at j3 h1 h2 h3
  refine ⟨⟨j, j1, (hv j).1 j2, by rw [flip_one']; exact j3⟩, fun k k1 k2 => by rw [flip_one']; exact h1 k k1 ((hv k).2 k2),
    fun k k1 k2 => by rw [flip_zero']; exact h2 k k1 ((hv k).2 k2),
    fun k l k1 l1 kl k2 l2 => by rw [flip_zero']; exact h3 k l k1 l1 kl ((hv k).2 k2) ((hv l).2 l2)⟩

theorem tops_back {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Tops (o * s) (fl s p) e x) : Tops o p e (Program.flip s x) := by
  have hv : ∀ j, SeesOpaque (fl s p) e j ↔ SeesOpaque p e j := fun j => sees_flip hs p e j
  have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
  have e4 : o * s * x 0 = o * (s * x 0) := by ring
  rcases h with h | ⟨c, c1, c2, c3, c4, h⟩
  · left; rw [h]; exact Program.flip_flip hs _
  simp only [flip_zero', flip_one', e2, e4] at c3 c4 h
  refine Or.inr ⟨c, c1, (hv c).1 c2, c3, fun j j1 j2 => c4 j j1 ((hv j).2 j2), ?_⟩
  rcases h with h | ⟨j, j1, j2, h⟩
  · exact Or.inl ⟨by rw [flip_zero']; exact h.1, by rw [flip_one']; exact h.2⟩
  · exact Or.inr ⟨j, j1, (hv j).1 j2, h⟩

/-- **The rounds of rule 5 have these moves**, for every choice. -/
theorem acts5 (hχ : Chooser χ) (hp : Function.Injective p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Acts p (step5 χ n m col σ s p) := by
  have st : ∀ i, i ∈ σ → step5 χ n m col σ s p i =
      Program.flip (s i) (rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i)) := fun i h => by
    rw [← dest5 (hs i)]; exact ite_eq_left h
  have id' : ∀ i, i ∉ σ → step5 χ n m col σ s p i = p i := fun i h => ite_eq_right h
  have hq := fun i => fl_inj (hs i) hp
  have back : ∀ {o i}, Outer o (fl (s i) p) i → Outer (o * s i) p i := fun {o i} h => by
    have := outer_fl (hs i) h
    have e : fl (s i) (fl (s i) p) = p := by funext j; exact Program.flip_flip (hs i) _
    rwa [e] at this
  have view : ∀ {o e}, (o = 1 ∨ o = -1) → Broad p → Outer o p e →
      ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
        (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
          ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) := fun {o e} ho hb he => by
    have h := outer_fl (hs e) he
    rcases (sg_mul (hs e) ho).1 with h1 | h1
    · rw [h1] at h
      refine Or.inr ⟨h1, (term_iff (hq e)).2.2 h, fun h' => ?_⟩
      have h2 := (term_iff (hq e)).1.1 h'
      obtain ⟨i, j, hij⟩ := hb
      have a1 := h.le i; have a2 := h.le j; have a3 := h2.le i; have a4 := h2.le j
      simp only [flip_zero'] at a1 a2 a3 a4
      rcases hs e with e' | e' <;> rw [e'] at a1 a2 a3 a4 <;> linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff (hq e)).1.2 h⟩
  have ovr : ∀ {e : Fin n}, Over (fl (s e) p) e ↔ Over p e := fun {e} => by unfold Over; simp only [flip_one']
  have rl : ∀ {o e}, ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
        (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
          ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) →
      rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e) =
        endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) :=
    fun {o e} h => by
      unfold rule5By
      exact ite_eq_left (h.imp (fun h => h.2) fun h => h.2.1)
  refine ⟨fun i h1 h2 => ?_, fun o e ho hb he hov => ?_, fun o e ho hb he hov => ?_⟩
  · by_cases h : i ∈ σ
    · rw [st i h]
      have hT : ¬ (LeftTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst) ∨
          RightTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst)) := by
        rw [(term_iff (hq i)).1, (term_iff (hq i)).2]
        rintro (h | h) <;> have := back h <;> rcases hs i with e | e <;> rw [e] at this
        · exact h2 (by simpa using this)
        · exact h1 (by simpa using this)
        · exact h1 (by simpa using this)
        · exact h2 (by simpa using this)
      unfold rule5By
      rw [ite_eq_right hT]
      exact midKind_back (hs i) (mid_kind (hq i) hχ hT)
    · exact Or.inl (id' i h)
  · by_cases hσ : e ∈ σ
    · have hv := view ho hb he
      rw [st e hσ, rl hv]
      exact Or.inr (goes_back (hs e) (goes5 (hq e) hv (ovr.2 hov)))
    · exact Or.inl (id' e hσ)
  · by_cases hσ : e ∈ σ
    · have hv := view ho hb he
      rw [st e hσ, rl hv]
      have hne : ∃ j, j ≠ e := by
        obtain ⟨i, j, h⟩ := hb
        by_cases h' : i = e
        · exact ⟨j, fun h2 => by rw [h', h2] at h; exact lt_irrefl _ h⟩
        · exact ⟨i, h'⟩
      obtain ⟨j, hj⟩ := hne
      obtain ⟨y, hy, -⟩ := ray_vis (col := col) (hq e) hj
      exact tops_back (hs e) (tops5 (col e).pos (hq e) hv ⟨y, hy⟩ (outer_fl (hs e) he) fun h => hov (ovr.1 h))
    · exact Or.inl (id' e hσ)

end Kinds

/-! ## Two ends, and what they need when they are level -/

section Ext

variable {n m : ℕ} {p p' q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i : Fin n} {x : P}

theorem abs_o {u v : ℝ} (ho : o = 1 ∨ o = -1) (h : o * u ≤ o * v) : |u - v| = o * v - o * u := by
  rcases ho with rfl | rfl
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

theorem o_near (ho : o = 1 ∨ o = -1) (u v : ℝ) : o * u - o * v ≤ |u - v| ∧ o * v - o * u ≤ |u - v| := by
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  rcases ho with rfl | rfl <;> constructor <;> linarith

/-- `e` is the only outermost robot on the side `o`, and `f` the only one on the other side. -/
structure Ext (o : ℝ) (p : Config n) (e f : Fin n) : Prop where
  top : ∀ i, i ≠ e → o * p i 0 < o * p e 0
  bot : ∀ i, i ≠ f → o * p f 0 < o * p i 0
  ne : e ≠ f

theorem Ext.outer (h : Ext o p e f) : Outer o p e := fun j hj => Or.inl (h.top j hj)

theorem Ext.outer' (h : Ext o p e f) : Outer (-o) p f := fun j hj => Or.inl (by linarith [h.bot j hj])

theorem Ext.flip (h : Ext o p e f) : Ext (-o) p f e :=
  ⟨fun i hi => by linarith [h.bot i hi], fun i hi => by linarith [h.top i hi], h.ne.symm⟩

theorem Ext.broad (ho : o = 1 ∨ o = -1) (h : Ext o p e f) : Broad p := by
  have := h.top f h.ne.symm
  rcases ho with rfl | rfl
  · exact ⟨f, e, by linarith⟩
  · exact ⟨e, f, by linarith⟩

theorem Ext.mid (ho : o = 1 ∨ o = -1) (h : Ext o p e f) (hi : i ≠ e) (hf : i ≠ f) : ¬ Outer 1 p i ∧ ¬ Outer (-1) p i := by
  have h1 := h.outer
  have h2 := h.outer'
  rcases ho with rfl | rfl
  · exact ⟨fun h' => hi (outer_unique h' h1), fun h' => hf (outer_unique h' h2)⟩
  · rw [neg_neg] at h2
    exact ⟨fun h' => hf (outer_unique h' h2), fun h' => hi (outer_unique h' h1)⟩

theorem Ext.ends_eq (ho : o = 1 ∨ o = -1) (h : Ext o p e f) {a b : Fin n} (hE : Ends p a b) :
    (o = 1 ∧ a = f ∧ b = e) ∨ (o = -1 ∧ a = e ∧ b = f) := by
  obtain ⟨h1, h2⟩ := hE
  rcases ho with rfl | rfl
  · refine Or.inl ⟨rfl, ?_, ?_⟩ <;> by_contra hne
    · have h3 := h.bot a hne
      by_cases h4 : f = b
      · rw [h4] at h3; linarith
      · linarith [(h2 f (Ne.symm hne) h4).1]
    · have h3 := h.top b hne
      by_cases h4 : e = a
      · rw [h4] at h3; linarith
      · linarith [(h2 e h4 (Ne.symm hne)).2]
  · refine Or.inr ⟨rfl, ?_, ?_⟩ <;> by_contra hne
    · have h3 := h.top a hne
      by_cases h4 : e = b
      · rw [h4] at h3; linarith
      · linarith [(h2 e (Ne.symm hne) h4).1]
    · have h3 := h.bot b hne
      by_cases h4 : f = a
      · rw [h4] at h3; linarith
      · linarith [(h2 f h4 (Ne.symm hne)).2]

theorem Ext.ends (ho : o = 1 ∨ o = -1) (h : Ext o p e f) : (o = 1 ∧ Ends p f e) ∨ (o = -1 ∧ Ends p e f) := by
  have h1 := h.top f h.ne.symm
  rcases ho with rfl | rfl
  · exact Or.inl ⟨rfl, by linarith, fun i h2 h3 => ⟨by linarith [h.bot i h2], by linarith [h.top i h3]⟩⟩
  · exact Or.inr ⟨rfl, by linarith, fun i h2 h3 => ⟨by linarith [h.top i h2], by linarith [h.bot i h3]⟩⟩

theorem Ext.level (ho : o = 1 ∨ o = -1) (h : Ext o p e f) : Level p ↔ p e 1 = p f 1 := by
  constructor
  · rintro ⟨a, b, hE, hl⟩
    rcases h.ends_eq ho hE with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hl.symm
    · exact hl
  · intro hl
    rcases h.ends ho with ⟨-, hE⟩ | ⟨-, hE⟩
    · exact ⟨f, e, hE, hl.symm⟩
    · exact ⟨e, f, hE, hl⟩

/-- A robot between the ends stays strictly between them. -/
theorem Ext.inside (ho : o = 1 ∨ o = -1) (h : Ext o p e f) (hi : i ≠ e) (hf : i ≠ f) (hM : MidMove p i x) :
    o * p f 0 < o * x 0 ∧ o * x 0 < o * p e 0 := by
  have a1 := h.top i hi
  have a2 := h.bot i hf
  cases hM with
  | stay h => rw [h]; exact ⟨a2, a1⟩
  | short h1 _ _ =>
    have n1 : p e 0 ≠ p i 0 := fun h' => by rw [h'] at a1; exact lt_irrefl _ a1
    have n2 : p f 0 ≠ p i 0 := fun h' => by rw [h'] at a2; exact lt_irrefl _ a2
    have b1 := h1 e n1
    have b2 := h1 f n2
    rw [abs_sub_comm (p e 0), abs_o ho a1.le] at b1
    rw [abs_o ho a2.le] at b2
    obtain ⟨c1, c2⟩ := o_near ho (x 0) (p i 0)
    constructor <;> linarith
  | long a b _ _ _ xa xb _ _ =>
    have b1 := h.outer.le a; have b2 := h.outer.le b
    have b3 := h.outer'.le a; have b4 := h.outer'.le b
    rcases ho with rfl | rfl <;> constructor <;> linarith

theorem Ext.step (ho : o = 1 ∨ o = -1) (h : Ext o p e f)
    (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i))
    (he : o * p e 0 ≤ o * p' e 0) (hf : o * p' f 0 ≤ o * p f 0) : Ext o p' e f := by
  have h0 := h.top f h.ne.symm
  have key : ∀ i, i ≠ e → i ≠ f → o * p f 0 < o * p' i 0 ∧ o * p' i 0 < o * p e 0 := fun i h1 h2 =>
    h.inside ho h1 h2 (hM i (h.mid ho h1 h2).1 (h.mid ho h1 h2).2)
  refine ⟨fun i hi => ?_, fun i hi => ?_, h.ne⟩
  · by_cases h1 : i = f
    · rw [h1]; linarith
    · linarith [(key i hi h1).2]
  · by_cases h1 : i = e
    · rw [h1]; linarith
    · linarith [(key i h1 hi).1]

/-- **When the ends are level, the flag is set** if `f` is far out, measured by the depths, and if no robot is on a heir place
of `e` and a third robot of its level. -/
theorem flag_of (ho : o = 1 ∨ o = -1) (h : Ext o p e f) (hcol : col e = col f) (hl : p e 1 = p f 1)
    (hf : ∀ i, i ≠ e → i ≠ f → 5 * (p f 1 - p i 1) < 2 * (o * p i 0 - o * p f 0))
    (he : ∀ c i, c ≠ e → c ≠ f → p c 1 = p e 1 → i ≠ e → i ≠ f → i ≠ c → p i 1 < p e 1 →
      2 * (o * p e 0 - o * p i 0) ≤ 5 * (p e 1 - p i 1) →
      ((o = 1 ∧ OnCirc (p c) (p e) (p i)) ∨ (o = -1 ∧ OnCirc (p e) (p c) (p i))) → False) : SameExt3 col p := by
  constructor
  · rcases h.ends ho with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨f, e, h1, hcol.symm, h2⟩
    · exact ⟨e, f, h1, hcol, h2⟩
  · intro a b hE hab u v huv hlv i iu iv s hs hh
    have hh : Program.unit (p u) (p v) (p i) = Program.polar s (brk m) 1 := hh
    rcases h.ends_eq ho hE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · obtain ⟨d1, -, -, d4⟩ := heir_deep hs (by linarith [h.bot v hv]) hh
        by_cases h1 : i = b
        · rw [h1, hl] at d4; exact lt_irrefl _ d4
        · linarith [hf i h1 iu]
      · obtain ⟨d1, d2, d3, d4⟩ := heir_deep hs (by linarith [h.top u hu]) hh
        by_cases h1 : i = a
        · rw [h1, hlv, hl] at d4; exact lt_irrefl _ d4
        by_cases h2 : u = a
        · rw [h2] at d1; linarith [hf i iv h1]
        · exact he u i hu h2 hlv iv h1 iu (by linarith) (by linarith) (Or.inl ⟨rfl, d3⟩)
    · rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · obtain ⟨d1, d2, d3, d4⟩ := heir_deep hs (by linarith [h.top v hv]) hh
        by_cases h1 : i = b
        · rw [h1, hl] at d4; exact lt_irrefl _ d4
        by_cases h2 : v = b
        · rw [h2] at d2; linarith [hf i iu h1]
        · exact he v i hv h2 hlv.symm iu h1 iv d4 (by linarith) (Or.inr ⟨rfl, d3⟩)
      · obtain ⟨-, d2, -, d4⟩ := heir_deep hs (by linarith [h.bot u hu]) hh
        by_cases h1 : i = a
        · rw [h1, hlv, hl] at d4; exact lt_irrefl _ d4
        · linarith [hf i h1 iv]

end Ext

/-! ## From robots on one circle to the first level ends -/

section Phases

variable {n m : ℕ} {p p' q : Config n} {col : Fin n → Fin m} {o T : ℝ} {e f i : Fin n} {x : P}

theorem turn_cyc (a b c : P) : turn a b c = turn b c a := by unfold turn; ring

/-- Three robots of one circle are not on one line. -/
theorem circ_turn (hO : OneCircle q) (hq : Function.Injective q) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    turn (q i) (q j) (q k) ≠ 0 := by
  obtain ⟨c, r, hc⟩ := hO
  intro h
  have ne : ∀ {a b : Fin n}, a ≠ b → ((q a 0 - c 0, q a 1 - c 1) : ℝ × ℝ) ≠ (q b 0 - c 0, q b 1 - c 1) := fun {a b} hab h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact hab (hq (P_ext (by linarith) (by linarith)))
  refine InnerPoint.circle_not_coll (R := r ^ 2) (a := (q i 0 - c 0, q i 1 - c 1)) (b := (q j 0 - c 0, q j 1 - c 1))
    (c := (q k 0 - c 0, q k 1 - c 1)) (hc i) (hc j) (hc k) (ne hij) (ne hik) (ne hjk) ?_
  unfold Program.Coll
  unfold turn at h
  linear_combination h

theorem no_three_level (hO : OneCircle q) (hq : Function.Injective q) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : q j 1 = q i 1) (h2 : q k 1 = q i 1) : False :=
  circ_turn hO hq hij hik hjk (by unfold turn; rw [h1, h2]; ring)

/-- Who is on no line through two others is hidden by nobody and hides nobody. -/
theorem sees_of_turn {i j : Fin n} (h : ∀ l, l ≠ i → l ≠ j → turn (p i) (p j) (p l) ≠ 0) : SeesOpaque p i j :=
  Distinct.sees_of fun l hl hl' b _ _ e0 e1 => h l hl hl' (by unfold turn; rw [← e0, ← e1]; ring)

/-- Robot `i` came from the top level of `q` by one short move down. -/
def LowOne (T : ℝ) (q p : Config n) (e f i : Fin n) : Prop :=
  p i 1 < T ∧ 3 * (T - p i 1) < |q f 0 - q i 0| ∧ 3 * |p i 0 - q i 0| < |q f 0 - q i 0| ∧
    (∀ j, j ≠ e → j ≠ i → q j 1 ≠ p i 1) ∧
    ∀ j k, j ≠ i → k ≠ i → j ≠ k → ((j ≠ e ∧ k ≠ e) ∨ p e = q e) → turn (q j) (q k) (p i) ≠ 0

/-- The end `e` has gone out, far enough for all depths of `q`. -/
def FarOne (o T : ℝ) (q p : Config n) (e f : Fin n) : Prop :=
  o * q e 0 < o * p e 0 ∧ (∀ i, i ≠ e → q i 1 < T → 3 * (T - q i 1) ≤ o * p e 0 - o * q i 0) ∧
    ∀ i, i ≠ e → 3 * |q f 0 - q i 0| ≤ o * p e 0 - o * q i 0

/-- **The first phase**: `e` is on the top level `T`; nobody has moved but `e`, and at most one other robot, which was on the
top level.  If `e` has moved, a third robot is still on the top level. -/
structure Near (o T : ℝ) (q p : Config n) (e f : Fin n) : Prop where
  qext : Ext o q e f
  ext : Ext o p e f
  eT : p e 1 = T
  pf : p f = q f
  fT : q f 1 < T
  mid : ∀ i, i ≠ e → i ≠ f → p i = q i ∨ (q i 1 = T ∧ LowOne T q p e f i)
  src : p e = q e ∨ (FarOne o T q p e f ∧ ∃ t, t ≠ e ∧ t ≠ f ∧ q t 1 = T ∧ p t = q t)

/-- **The second phase**: `e` has moved, and is alone on the top level. -/
structure Alone (o : ℝ) (q p : Config n) (e f : Fin n) : Prop where
  ext : Ext o p e f
  moved : p e ≠ q e
  low : ∀ i, i ≠ e → p i 1 < p e 1

variable (hO : OneCircle q) (hq : Function.Injective q) (ho : o = 1 ∨ o = -1) (hT : ∀ i, q i 1 ≤ T)

namespace Near

variable (N : Near o T q p e f)

include N

include hT in
theorem le (i : Fin n) : p i 1 ≤ T := by
  by_cases h1 : i = e
  · rw [h1, N.eT]
  by_cases h2 : i = f
  · rw [h2, N.pf]; exact hT f
  · rcases N.mid i h1 h2 with h | ⟨-, h, -⟩
    · rw [h]; exact hT i
    · exact h.le

theorem lowOne (h1 : i ≠ e) (h2 : p i ≠ q i) : q i 1 = T ∧ LowOne T q p e f i :=
  (N.mid i h1 fun h => h2 (by rw [h]; exact N.pf)).resolve_left h2

include hO hq in
theorem uniq {j : Fin n} (h1 : i ≠ e) (h2 : p i ≠ q i) (h3 : j ≠ e) (h4 : p j ≠ q j) : i = j := by
  by_contra hne
  have a1 := (N.lowOne h1 h2).1
  have a2 := (N.lowOne h3 h4).1
  rcases N.src with h | ⟨-, t, t1, t2, t3, t4⟩
  · have a3 : q e 1 = T := by rw [← h]; exact N.eT
    exact no_three_level hO hq (i := e) h1.symm h3.symm hne (by rw [a1, a3]) (by rw [a2, a3])
  · exact no_three_level hO hq (i := t) (j := i) (k := j) (fun h => h2 (h ▸ t4)) (fun h => h4 (h ▸ t4)) hne
      (by rw [a1, t3]) (by rw [a2, t3])

include hO hq in
theorem turn3 {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : (i ≠ e ∧ j ≠ e ∧ k ≠ e) ∨ p e = q e) : turn (p i) (p j) (p k) ≠ 0 := by
  have hne : ∀ x, (x ≠ e ∨ p e = q e) → p x ≠ q x → x ≠ e := fun x h h' hx => by
    rcases h with h | h
    · exact h hx
    · exact h' (by rw [hx]; exact h)
  have ci : i ≠ e ∨ p e = q e := h.imp (fun h => h.1) id
  have cj : j ≠ e ∨ p e = q e := h.imp (fun h => h.2.1) id
  have ck : k ≠ e ∨ p e = q e := h.imp (fun h => h.2.2) id
  by_cases hi : p i = q i
  · by_cases hj : p j = q j
    · by_cases hk : p k = q k
      · rw [hi, hj, hk]; exact circ_turn hO hq hij hik hjk
      · rw [hi, hj]
        exact (N.lowOne (hne k ck hk) hk).2.2.2.2.2 i j hik hjk hij (h.imp (fun h => ⟨h.1, h.2.1⟩) id)
    · have hk : p k = q k := by_contra fun hk => hjk (N.uniq hO hq (hne j cj hj) hj (hne k ck hk) hk)
      rw [turn_cyc, turn_cyc, hi, hk]
      exact (N.lowOne (hne j cj hj) hj).2.2.2.2.2 k i hjk.symm hij hik.symm (h.imp (fun h => ⟨h.2.2, h.1⟩) id)
  · have hj : p j = q j := by_contra fun hj => hij (N.uniq hO hq (hne i ci hi) hi (hne j cj hj) hj)
    have hk : p k = q k := by_contra fun hk => hik (N.uniq hO hq (hne i ci hi) hi (hne k ck hk) hk)
    rw [turn_cyc, hj, hk]
    exact (N.lowOne (hne i ci hi) hi).2.2.2.2.2 j k hij.symm hik.symm hjk (h.imp (fun h => ⟨h.2.1, h.2.2⟩) id)

include hO hq in
/-- **In the first phase all see each other**, except perhaps the end `e` and the others. -/
theorem sees {i j : Fin n} (hij : i ≠ j) (h : (i ≠ e ∧ j ≠ e) ∨ p e = q e) : SeesOpaque p i j := by
  refine Distinct.sees_of fun l hl hl' b b0 b1 e0 e1 => ?_
  by_cases hle : l = e
  · have h1 := mul_pos (sub_pos.2 b1) (sub_pos.2 (N.ext.top i fun h => hl (hle.trans h.symm)))
    have h2 := mul_pos b0 (sub_pos.2 (N.ext.top j fun h => hl' (hle.trans h.symm)))
    have h3 : o * p e 0 = (1 - b) * (o * p i 0) + b * (o * p j 0) := by rw [← hle, ← e0]; ring
    nlinarith
  · exact N.turn3 hO hq hij hl.symm hl'.symm (h.imp (fun h => ⟨h.1, h.2, hle⟩) id)
      (by unfold turn; rw [← e0, ← e1]; ring)

include hO hq in
/-- Everybody but `e` is on the top level, or sees somebody there. -/
theorem tau (hi : i ≠ e) : ∃ t, t ≠ f ∧ p t 1 = T ∧ (t = i ∨ (t ≠ i ∧ SeesOpaque p i t)) := by
  rcases N.src with h | ⟨-, t, t1, t2, t3, t4⟩
  · exact ⟨e, N.ext.ne, N.eT, Or.inr ⟨hi.symm, N.sees hO hq hi (Or.inr h)⟩⟩
  · refine ⟨t, t2, by rw [t4]; exact t3, ?_⟩
    by_cases h : t = i
    · exact Or.inl h
    · exact Or.inr ⟨h, N.sees hO hq (Ne.symm h) (Or.inl ⟨hi, t1⟩)⟩

include hO hq ho hT in
/-- **In the first phase only robots of the top level move**, by one short move down. -/
theorem mid_step (A : Acts p p') (hi : i ≠ e) (hf : i ≠ f) : p' i = p i ∨ (p i 1 = T ∧ Sunk p i (p' i)) := by
  rcases A.mid i (N.ext.mid ho hi hf).1 (N.ext.mid ho hi hf).2 with
    h | ⟨h1, h2, -⟩ | ⟨l, r, l1, r1, l2, r2, hl, hlt, hr, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_antisymm (N.le hT i) (by rw [← N.eT]; exact h1 e), h2⟩
  · exfalso
    obtain ⟨f1, f2⟩ := hr f hf.symm (N.sees hO hq hf (Or.inl ⟨hi, N.ext.ne.symm⟩))
    have hpf : p f 1 < T := by rw [N.pf]; exact N.fT
    obtain ⟨g, g1, g2, g3⟩ : ∃ g, g ≠ i ∧ g ≠ f ∧ p g 1 = p f 1 ∧ p l 1 = p f 1 := by
      by_cases h1 : l = f
      · exact ⟨r, r1, fun h => by rw [h1, h] at hlt; exact lt_irrefl _ hlt, by rw [← hl, h1], by rw [h1]⟩
      by_cases h2 : r = f
      · exact ⟨l, l1, h1, by rw [hl, h2], by rw [hl, h2]⟩
      · have a1 := N.ext.bot l h1
        have a2 := N.ext.bot r h2
        rcases ho with rfl | rfl <;> exfalso <;> linarith
    rcases h4 with h4 | ⟨h4, h5⟩
    · have ge : g ≠ e := fun h => by rw [h, N.eT] at g3; exact absurd g3.1 hpf.ne'
      refine N.turn3 hO hq (i := i) (j := f) (k := g) hf g1.symm g2.symm (Or.inl ⟨hi, N.ext.ne.symm, ge⟩) ?_
      unfold turn
      rw [g3.1, h4, g3.2]; ring
    · obtain ⟨t, -, t2, rfl | ⟨t3, t4⟩⟩ := N.tau hO hq hi
      · rw [t2, g3.2] at h4; exact lt_asymm h4 hpf
      · have := h5 t t3 t4
        rw [t2, g3.2] at this; exact not_lt.2 this hpf

/-- Once `e` has gone out, nobody is deep, measured by the distance to `e`. -/
theorem far_no (F : FarOne o T q p e f) (ho : o = 1 ∨ o = -1) (hi : i ≠ e) (h1 : p i 1 < T) :
    5 * (T - p i 1) < 2 * (o * p e 0 - o * p i 0) := by
  by_cases h : p i = q i
  · rw [h] at h1 ⊢; linarith [F.2.1 i hi h1]
  · obtain ⟨-, -, a, b, -⟩ := N.lowOne hi h
    have h2 := F.2.2 i hi
    have h3 := (o_near ho (p i 0) (q i 0)).1
    have h4 := abs_nonneg (p i 0 - q i 0)
    linarith

include hO hq ho hT in
/-- **In the first phase the end `e` stays, or goes further out**; it does not go inside. -/
theorem e_step (A : Acts p p') :
    p' e = p e ∨ (FarOne o T q p e f ∧ o * p e 0 < o * p' e 0 ∧ p' e 1 = T) := by
  have hov : ¬ Over p e := fun ⟨j, hj⟩ => by rw [N.eT] at hj; exact not_lt.2 (N.le hT j) hj
  rcases A.tops o e ho (N.ext.broad ho) N.ext.outer hov with h | ⟨c, c1, c2, c3, c4, h⟩
  · exact Or.inl h
  right
  rcases N.src with h' | ⟨F, -⟩
  · exfalso
    have h1 := c4 f N.ext.ne.symm (N.sees hO hq N.ext.ne (Or.inr h'))
    have h2 : c = f := by_contra fun h => not_lt.2 h1 (N.ext.bot c h)
    rw [h2, N.eT, N.pf] at c3
    exact absurd c3 N.fT.ne
  · refine ⟨F, ?_⟩
    rcases h with h | ⟨j, j1, -, j2, j3⟩
    · exact ⟨h.1, h.2.trans N.eT⟩
    · rw [N.eT] at j2 j3
      exact absurd j3 (not_le.2 (N.far_no F ho j1 j2))

theorem e_out (h : p' e = p e ∨ (FarOne o T q p e f ∧ o * p e 0 < o * p' e 0 ∧ p' e 1 = T)) :
    o * p e 0 ≤ o * p' e 0 ∧ p' e 1 = T := by
  rcases h with h | ⟨-, h1, h2⟩
  · rw [h]; exact ⟨le_rfl, N.eT⟩
  · exact ⟨h1.le, h2⟩

include hO hq ho hT in
/-- **The first phase goes on, or the second one begins**, as long as `f` does not move. -/
theorem next (A : Acts p p') (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) (hf : p' f = p f) :
    Near o T q p' e f ∨ Alone o q p' e f := by
  have E := N.e_step hO hq ho hT A
  obtain ⟨E1, E2⟩ := N.e_out E
  have X := N.ext.step ho hM E1 (by rw [hf])
  have M := fun i hi hf => N.mid_step hO hq ho hT (i := i) A hi hf
  have hback : p' e = q e → p e = q e := fun h => by
    rcases E with h' | ⟨F, h1, -⟩
    · rw [← h', h]
    · rw [h] at h1; exact absurd h1 (lt_asymm F.1)
  -- as long as a second robot keeps the top level, who sinks is the first one to do so
  have keep : (p' e = q e ∨ ∃ t, t ≠ e ∧ t ≠ f ∧ q t 1 = T ∧ p' t = q t) →
      ∀ i, i ≠ e → i ≠ f → p' i = q i ∨ (q i 1 = T ∧ LowOne T q p' e f i) := by
    intro K i hi hif
    rcases M i hi hif with h | ⟨h1, s1, s2, s3, s4⟩
    · rcases N.mid i hi hif with h' | ⟨h1, a1, a2, a3, a4, a5⟩
      · exact Or.inl (h.trans h')
      · refine Or.inr ⟨h1, ?_⟩
        unfold LowOne
        rw [h]
        exact ⟨a1, a2, a3, a4, fun j k j1 k1 jk c => a5 j k j1 k1 jk (c.imp id hback)⟩
    · right
      have hpi : p i = q i := by_contra fun h => (N.lowOne hi h).2.1.ne h1
      have hqi : q i 1 = T := by rw [← hpi]; exact h1
      have all : ∀ j, j ≠ e → p j = q j := fun j hj => by
        by_contra hne
        have hj1 := (N.lowOne hj hne).1
        have hij : i ≠ j := fun h => hne (h ▸ hpi)
        rcases K with K | ⟨t, t1, t2, t3, t4⟩
        · have h3 : q e 1 = T := by rw [← hback K]; exact N.eT
          exact no_three_level hO hq (i := e) hi.symm hj.symm hij (by rw [hqi, h3]) (by rw [hj1, h3])
        · have ti : t ≠ i := fun h => by rw [← h, t4, h, h1, ← hqi, ← h] at s1; exact lt_irrefl _ s1
          have tj : t ≠ j := fun h => by
            rw [h] at t1 t2 t4
            rcases M j t1 t2 with h' | ⟨h', -⟩
            · exact hne (h'.symm.trans t4)
            · exact (N.lowOne hj hne).2.1.ne h'
          exact no_three_level hO hq (i := t) ti tj hij (by rw [hqi, t3]) (by rw [hj1, t3])
      have nf : p f 0 ≠ p i 0 := fun h => by have := N.ext.bot i hif; rw [h] at this; exact lt_irrefl _ this
      obtain ⟨b1, b2⟩ := s2 f nf
      rw [N.pf, hpi] at b1 b2
      rw [hqi] at b2
      refine ⟨hqi, by rw [← h1]; exact s1, b2, b1, fun j hj hji => ?_, fun j k hji hki hjk c => ?_⟩
      · rw [← all j hj]
        exact s3 j hji (N.sees hO hq hji.symm (Or.inl ⟨hi, hj⟩))
      · have c := c.imp id hback
        have aj : p j = q j := by
          by_cases h : j = e
          · rw [h]; exact c.resolve_left fun h' => h'.1 h
          · exact all j h
        have ak : p k = q k := by
          by_cases h : k = e
          · rw [h]; exact c.resolve_left fun h' => h'.2 h
          · exact all k h
        rw [← aj, ← ak]
        exact s4 j k hji hki hjk (N.sees hO hq hji.symm (c.imp (fun h => ⟨hi, h.1⟩) id))
          (N.sees hO hq hki.symm (c.imp (fun h => ⟨hi, h.2⟩) id))
  by_cases K : p e = q e
  · have h : p' e = q e := by
      rcases E with h | ⟨F, -⟩
      · exact h.trans K
      · have := F.1; rw [K] at this; exact absurd this (lt_irrefl _)
    exact Or.inl ⟨N.qext, X, E2, hf.trans N.pf, N.fT, keep (Or.inl h), Or.inl h⟩
  have F := (N.src.resolve_left K).1
  have F' : FarOne o T q p' e f := ⟨F.1.trans_le E1, fun i hi h => (F.2.1 i hi h).trans (by linarith),
    fun i hi => (F.2.2 i hi).trans (by linarith)⟩
  by_cases K' : ∃ t, t ≠ e ∧ t ≠ f ∧ q t 1 = T ∧ p' t = q t
  · exact Or.inl ⟨N.qext, X, E2, hf.trans N.pf, N.fT, keep (Or.inr K'), Or.inr ⟨F', K'⟩⟩
  · refine Or.inr ⟨X, fun h => K (hback h), fun i hi => ?_⟩
    rw [E2]
    by_cases hif : i = f
    · rw [hif, hf, N.pf]; exact N.fT
    rcases M i hi hif with h | ⟨h, h', -⟩
    · by_cases h2 : p i = q i
      · refine lt_of_le_of_ne (by rw [h]; exact N.le hT i) fun h3 => K' ⟨i, hi, hif, ?_, h.trans h2⟩
        rw [← h2, ← h]; exact h3
      · rw [h]; exact (N.lowOne hi h2).2.1
    · rw [← h]; exact h'

include hO hq ho hT in
/-- **If `f` moves in the first phase, the ends are level and the flag is set.** -/
theorem final (A : Acts p p') (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i))
    (hcol : col e = col f) (G : Goes (-o) p f (p' f)) : SameExt3 col p' := by
  have E := N.e_step hO hq ho hT A
  obtain ⟨E1, E2⟩ := N.e_out E
  have M := fun i hi hf => N.mid_step hO hq ho hT (i := i) A hi hf
  obtain ⟨⟨j, j1, j2, j3⟩, g1, g2, g3⟩ := G
  have fe := N.ext.ne.symm
  obtain ⟨t, t1, t2, t3⟩ := N.tau hO hq fe
  obtain ⟨-, t3⟩ := t3.resolve_left t1
  have F1 : p' f 1 = T := le_antisymm (by rw [j3]; exact N.le hT j) (by rw [← t2]; exact g1 t t1 t3)
  have bf := fun i hi => N.ext.bot i hi
  have hout : o * p' f 0 ≤ o * p f 0 := by linarith [g2 t t1 t3, abs_nonneg (p t 0 - p f 0)]
  have X := N.ext.step ho hM E1 hout
  have w : ∀ i, i ≠ f → |p f 0 - p i 0| = o * p i 0 - o * p f 0 := fun i hi => abs_o ho (bf i hi).le
  have wq : ∀ i, i ≠ f → |q f 0 - q i 0| = o * q i 0 - o * q f 0 := fun i hi => abs_o ho (N.qext.bot i hi).le
  -- the short move down of this round
  have now : ∀ i, i ≠ e → i ≠ f → Sunk p i (p' i) →
      3 * |p' i 0 - p i 0| < o * p i 0 - o * p f 0 ∧ 3 * (p i 1 - p' i 1) < o * p i 0 - o * p f 0 := fun i hi hf s => by
    rw [← w i hf]
    exact s.2.1 f fun h => by have := bf i hf; rw [h] at this; exact lt_irrefl _ this
  refine flag_of ho X hcol (E2.trans F1.symm) (fun i hi hif => ?_) fun c i hc hcf hcT hi hif hic hlow hdeep hcirc => ?_
  · have sf := N.sees hO hq hif.symm (Or.inl ⟨fe, hi⟩)
    have b1 := g2 i hif sf
    have b2 := bf i hif
    rw [abs_sub_comm, w i hif] at b1
    rw [F1]
    rcases M i hi hif with h | ⟨h, s⟩
    · rw [h]
      by_cases h1 : p i = q i
      · by_cases h2 : p i 1 = T
        · rw [h2]; linarith
        · have h3 := lt_of_le_of_ne (N.le hT i) h2
          have b3 := g3 i t hif t1 (fun h => h2 (by rw [h]; exact t2)) sf t3
          rw [abs_sub_comm (p i 0), w i hif, t2] at b3
          linarith [neg_le_abs (p i 1 - T)]
      · obtain ⟨-, -, a, b, -⟩ := N.lowOne hi h1
        rw [wq i hif] at a b
        rw [N.pf] at b1 b2
        have b3 := (o_near ho (p i 0) (q i 0)).2
        linarith
    · obtain ⟨a, b⟩ := now i hi hif s
      rw [h] at b
      have b3 := (o_near ho (p' i 0) (p i 0)).2
      linarith
  · rw [E2] at hlow hdeep hcT
    rcases N.src with h | ⟨F, -⟩
    · -- `e` never moved: then nobody of the three did
      have he : p' e = q e := by
        rcases E with h' | ⟨F, -⟩
        · exact h'.trans h
        · have := F.1; rw [h] at this; exact absurd this (lt_irrefl _)
      have hqe : q e 1 = T := by rw [← h]; exact N.eT
      have orig : ∀ k, k ≠ e → k ≠ f → q k 1 ≠ T → p' k = q k := fun k hk hkf h1 => by
        have h2 : p k = q k := by_contra fun h => h1 (N.lowOne hk h).1
        rcases M k hk hkf with h3 | ⟨h3, -⟩
        · exact h3.trans h2
        · rw [h2] at h3; exact absurd h3 h1
      have hqc : p' c = q c ∧ q c 1 = T := by
        rcases M c hc hcf with h3 | ⟨h3, h4, -⟩
        · have h2 : p c = q c := by_contra fun h => (N.lowOne hc h).2.1.ne (by rw [← h3]; exact hcT)
          exact ⟨h3.trans h2, by rw [← h2, ← h3]; exact hcT⟩
        · rw [h3, hcT] at h4; exact absurd h4 (lt_irrefl _)
      have hqi : p' i = q i := orig i hi hif fun h1 =>
        no_three_level hO hq (i := e) hc.symm hi.symm hic.symm (by rw [hqc.2, hqe]) (by rw [h1, hqe])
      rw [hqi] at hlow
      have a1 := N.qext.top c hc
      have a2 := N.qext.bot c hcf
      rcases hcirc with ⟨rfl, hcirc⟩ | ⟨rfl, hcirc⟩
      · rw [hqc.1, he, hqi] at hcirc
        have := circle_between hO (by linarith) (by rw [hqc.2, hqe]) hcirc (by rw [hqc.2]; exact hlow) f
        linarith [this.1]
      · rw [hqc.1, he, hqi] at hcirc
        have := circle_between hO (by linarith) (by rw [hqc.2, hqe]) hcirc (by rw [hqe]; exact hlow) f
        linarith [this.2]
    · rcases M i hi hif with h | ⟨h, s⟩
      · rw [h] at hlow hdeep
        linarith [N.far_no F ho hi hlow]
      · have hpi : p i = q i := by_contra fun h' => (N.lowOne hi h').2.1.ne h
        have b1 := F.2.2 i hi
        obtain ⟨a, b⟩ := now i hi hif s
        rw [← hpi, ← N.pf, w i hif] at b1
        rw [h] at b
        have b3 := (o_near ho (p' i 0) (p i 0)).1
        have b4 := bf i hif
        linarith

end Near

namespace Alone

variable (N : Alone o q p e f)

include N ho

/-- **In the second phase `e` stays, and nobody but `f` comes to its level.** -/
theorem stays (A : Acts p p') (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) :
    p' e = p e ∧ ∀ i, i ≠ e → i ≠ f → p' i 1 < p e 1 := by
  constructor
  · have hov : ¬ Over p e := fun ⟨j, hj⟩ => by
      by_cases h : j = e
      · rw [h] at hj; exact lt_irrefl _ hj
      · exact lt_asymm hj (N.low j h)
    rcases A.tops o e ho (N.ext.broad ho) N.ext.outer hov with h | ⟨c, c1, -, c3, -⟩
    · exact h
    · exact absurd c3 (N.low c c1).ne
  · intro i hi hf
    have a1 := N.ext.top i hi
    cases hM i (N.ext.mid ho hi hf).1 (N.ext.mid ho hi hf).2 with
    | stay h => rw [h]; exact N.low i hi
    | short _ h _ =>
      rcases h with h | h
      · exact h.trans_lt (N.low i hi)
      · obtain ⟨c, h1, h2⟩ := h (-o) (by rcases ho with rfl | rfl <;> norm_num)
        exact h2.trans_lt (N.low c fun h => by rw [h] at h1; linarith)
    | long a b hl ha hb _ _ h _ =>
      by_cases h1 : a = e
      · have h2 := N.low b fun h => by rw [h1] at ha; rw [h] at hb; exact lt_asymm ha hb
        rw [← h1, hl] at h2; exact absurd h2 (lt_irrefl _)
      · exact h.trans (N.low a h1)

theorem next (hp : Function.Injective p) (A : Acts p p')
    (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) (hcol : col e = col f)
    (hS : Level p' → ∀ i, i ≠ e → i ≠ f → 5 * (p e 1 - p' i 1) ≤ 6 * |p e 0 - p f 0|) :
    (Level p' → SameExt3 col p') ∧ (¬ Level p' → Alone o q p' e f) := by
  obtain ⟨S1, S2⟩ := N.stays ho A hM
  have fe := N.ext.ne.symm
  have G := A.goes (-o) f (by rcases ho with rfl | rfl <;> norm_num) (N.ext.broad ho) N.ext.outer' ⟨e, N.low f fe⟩
  have hf : o * p' f 0 ≤ o * p f 0 ∧ p' f 1 ≤ p e 1 := by
    rcases G with h | ⟨⟨j, j1, j2, j3⟩, -, g2, -⟩
    · rw [h]; exact ⟨le_rfl, (N.low f fe).le⟩
    · refine ⟨by linarith [g2 j j1 j2, abs_nonneg (p j 0 - p f 0)], ?_⟩
      rw [j3]
      by_cases h : j = e
      · rw [h]
      · exact (N.low j h).le
  have X := N.ext.step ho hM (by rw [S1]) hf.1
  refine ⟨fun hL => ?_, fun hL => ⟨X, by rw [S1]; exact N.moved, fun i hi => ?_⟩⟩
  · have hl := (X.level ho).1 hL
    rw [S1] at hl
    have hS := hS hL
    rcases G with h | ⟨⟨j, j1, j2, j3⟩, -, -, g3⟩
    · rw [h] at hl; exact absurd hl (N.low f fe).ne'
    have hje : j = e := by_contra fun h => (N.low j h).ne (by rw [← j3, ← hl])
    rw [hje] at j2
    refine flag_of ho X hcol (by rw [S1]; exact hl) (fun i hi hif => ?_) fun c i hc hcf hcT _ _ _ _ _ _ => ?_
    · obtain ⟨k, k1, k2, t, t0, t1, k3, -⟩ := Distinct.exists_sees hp hif
      have a1 := N.ext.top i hi
      have a2 := N.ext.bot i hif
      have ke : k ≠ e := fun h => by
        have h1 : o * p k 0 - o * p f 0 = t * (o * p i 0 - o * p f 0) := by linear_combination o * k3
        rw [h] at h1
        nlinarith
      have b1 := g3 e k fe.symm k1 ke.symm j2 k2
      have b2 := (N.ext.inside ho hi hif (hM i (N.ext.mid ho hi hif).1 (N.ext.mid ho hi hif).2)).1
      have b3 := hS i hi hif
      rw [← hl]
      linarith [abs_nonneg (p e 1 - p k 1)]
    · rw [S1] at hcT; exact (S2 c hc hcf).ne hcT
  · rw [S1]
    by_cases h : i = f
    · rw [h]
      refine lt_of_le_of_ne hf.2 fun h' => hL ((X.level ho).2 ?_)
      rw [S1]; exact h'.symm
    · exact S2 i hi h

end Alone

/-! ### The first moves -/

include hO hq in
theorem circ_sees {i j : Fin n} (hij : i ≠ j) : SeesOpaque q i j :=
  sees_of_turn fun _ h1 h2 => circ_turn hO hq hij h1.symm h2.symm

include hO hq ho in
/-- On one circle, with both ends below the top level, no other robot moves. -/
theorem start_mid (X : Ext o q e f) {t : Fin n} (het : q e 1 < q t 1) (hft : q f 1 < q t 1) (hl : q e 1 ≠ q f 1)
    (hi : i ≠ e) (hf : i ≠ f) (h : MidKind q i x) : x = q i := by
  have se := circ_sees hO hq hi
  have sf := circ_sees hO hq hf
  rcases h with h | ⟨h1, -, c, -, -, c3, c4⟩ | ⟨l, r, -, -, -, -, h1, h2, h3, -⟩
  · exact h
  · exfalso
    have hc : c = e ∨ c = f := by
      by_contra h
      obtain ⟨h2, h3⟩ := not_or.1 h
      have a1 := X.top c h2
      have a2 := X.bot c h3
      rcases c4 with c4 | c4 <;> have b1 := c4 e hi.symm se <;> have b2 := c4 f hf.symm sf <;>
        rcases ho with rfl | rfl <;> linarith
    have := h1 t
    rcases hc with rfl | rfl <;> linarith
  · exfalso
    obtain ⟨b1, b2⟩ := h3 e hi.symm se
    obtain ⟨b3, b4⟩ := h3 f hf.symm sf
    have h4 : l = e ∨ r = e := by
      by_contra h
      obtain ⟨h5, h6⟩ := not_or.1 h
      have a1 := X.top l h5
      have a2 := X.top r h6
      rcases ho with rfl | rfl <;> linarith
    have h5 : l = f ∨ r = f := by
      by_contra h
      obtain ⟨h5, h6⟩ := not_or.1 h
      have a1 := X.bot l h5
      have a2 := X.bot r h6
      rcases ho with rfl | rfl <;> linarith
    rcases h4 with rfl | rfl <;> rcases h5 with h5 | h5
    · exact X.ne h5
    · rw [h5] at h1; exact hl h1
    · rw [h5] at h1; exact hl h1.symm
    · exact X.ne h5

include hO hq ho hT in
/-- The first move of an end, from one circle. -/
theorem start_goes (X : Ext o q e f) {t : Fin n} (ht : q t 1 = T) (het : t ≠ e) (hft : t ≠ f) (G : Goes o q e (p e)) :
    p e 1 = T ∧ FarOne o T q p e f := by
  obtain ⟨⟨j, -, -, j3⟩, g1, -, g3⟩ := G
  have se : ∀ j, j ≠ e → SeesOpaque q e j := fun j hj => circ_sees hO hq hj.symm
  have b1 := g3 f t X.ne.symm het hft.symm (se f X.ne.symm) (se t het)
  have a0 := X.top f X.ne.symm
  have b2 := abs_nonneg (q f 1 - q t 1)
  rw [abs_o ho a0.le] at b1
  refine ⟨le_antisymm (by rw [j3]; exact hT j) (by rw [← ht]; exact g1 t het (se t het)), by linarith,
    fun i hi h => ?_, fun i hi => ?_⟩
  · have b3 := g3 i t hi het (fun h' => by rw [h', ht] at h; exact lt_irrefl _ h) (se i hi) (se t het)
    rw [ht] at b3
    linarith [neg_le_abs (q i 1 - T), abs_nonneg (q i 0 - q e 0), X.top i hi]
  · have a1 : o * q f 0 ≤ o * q i 0 := by
      by_cases h : i = f
      · rw [h]
      · exact (X.bot i h).le
    rw [abs_o ho a1]
    linarith [X.top i hi]

include hO hq ho hT in
/-- One end moves first. -/
theorem start_one (X : Ext o q e f) {t : Fin n} (ht : q t 1 = T) (het : t ≠ e) (hf : q f 1 < T)
    (hM : ∀ i, ¬ Outer 1 q i → ¬ Outer (-1) q i → MidMove q i (p i)) (hmid : ∀ i, i ≠ e → p i = q i)
    (G : Goes o q e (p e)) : Near o T q p e f := by
  have hft : t ≠ f := fun h => by rw [← h, ht] at hf; exact lt_irrefl _ hf
  obtain ⟨h1, F⟩ := start_goes hO hq ho hT (p := p) X ht het hft G
  exact ⟨X, X.step ho hM F.1.le (by rw [hmid f X.ne.symm]), h1, hmid f X.ne.symm, hf, fun i hi _ => Or.inl (hmid i hi),
    Or.inr ⟨F, t, het, hft, ht, hmid t het⟩⟩

/-- **The state before level ends**: nobody has moved, and no end is on the top level; or one of the two phases. -/
def Before (T : ℝ) (col : Fin n → Fin m) (q p : Config n) : Prop :=
  ∃ (o : ℝ) (e f : Fin n), (o = 1 ∨ o = -1) ∧ col e = col f ∧
    ((p = q ∧ Ext o q e f ∧ q e 1 < T ∧ q f 1 < T) ∨ Near o T q p e f ∨ Alone o q p e f)

include hO hq hT in
/-- **One round before level ends.** -/
theorem before_step (hp : Function.Injective p) {t : Fin n} (ht : q t 1 = T) (A : Acts p p')
    (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) (hL : ¬ Level p)
    (hS : Level p' → ∀ e f, Ends p e f ∨ Ends p f e → p e ≠ q e → (∀ j, j ≠ e → p j 1 < p e 1) →
      ∀ i, i ≠ e → i ≠ f → 5 * (p e 1 - p' i 1) ≤ 6 * |p e 0 - p f 0|)
    (h : Before T col q p) : (Level p' → SameExt3 col p') ∧ (¬ Level p' → Before T col q p') := by
  obtain ⟨o, e, f, ho, hcol, ⟨rfl, X, he, hf⟩ | N | N⟩ := h
  · have ho' : -o = 1 ∨ -o = -1 := by rcases ho with rfl | rfl <;> norm_num
    have het : t ≠ e := fun h => by rw [← h, ht] at he; exact lt_irrefl _ he
    have hft : t ≠ f := fun h => by rw [← h, ht] at hf; exact lt_irrefl _ hf
    have hl : p e 1 ≠ p f 1 := fun h => hL ((X.level ho).2 h)
    have mid : ∀ i, i ≠ e → i ≠ f → p' i = p i := fun i h1 h2 =>
      start_mid hO hq ho X (t := t) (by rw [ht]; exact he) (by rw [ht]; exact hf) hl h1 h2
        (A.mid i (X.mid ho h1 h2).1 (X.mid ho h1 h2).2)
    have G1 := A.goes o e ho (X.broad ho) X.outer ⟨t, by rw [ht]; exact he⟩
    have G2 := A.goes (-o) f ho' (X.broad ho) X.outer' ⟨t, by rw [ht]; exact hf⟩
    have nl : ∀ {o : ℝ} {e f : Fin n}, (o = 1 ∨ o = -1) → Near o T p p' e f → ¬ Level p' := fun ho N h => by
      have := (N.ext.level ho).1 h
      rw [N.eT, N.pf] at this
      exact N.fT.ne' this
    rcases G1 with h1 | G1
    · rcases G2 with h2 | G2
      · have e' : p' = p := by
          funext i
          by_cases i1 : i = e
          · rw [i1]; exact h1
          by_cases i2 : i = f
          · rw [i2]; exact h2
          · exact mid i i1 i2
        rw [e']
        exact ⟨fun h => absurd h hL, fun _ => ⟨o, e, f, ho, hcol, Or.inl ⟨rfl, X, he, hf⟩⟩⟩
      · have N := start_one hO hq ho' hT (p := p') X.flip ht hft he hM (fun i hi => by
          by_cases i1 : i = e
          · rw [i1]; exact h1
          · exact mid i i1 hi) G2
        exact ⟨fun h => absurd h (nl ho' N), fun _ => ⟨-o, f, e, ho', hcol.symm, Or.inr (Or.inl N)⟩⟩
    · rcases G2 with h2 | G2
      · have N := start_one hO hq ho hT (p := p') X ht het hf hM (fun i hi => by
          by_cases i1 : i = f
          · rw [i1]; exact h2
          · exact mid i hi i1) G1
        exact ⟨fun h => absurd h (nl ho N), fun _ => ⟨o, e, f, ho, hcol, Or.inr (Or.inl N)⟩⟩
      · obtain ⟨a1, F1⟩ := start_goes hO hq ho hT (p := p') X ht het hft G1
        obtain ⟨a2, F2⟩ := start_goes hO hq ho' hT (p := p') X.flip ht hft het G2
        have X' := X.step ho hM F1.1.le (by linarith [F2.1])
        have hl' : p' e 1 = p' f 1 := a1.trans a2.symm
        refine ⟨fun _ => flag_of ho X' hcol hl' (fun i i1 i2 => ?_) fun c i _ _ _ i1 i2 _ h1 h2 _ => ?_,
          fun h => absurd ((X'.level ho).2 hl') h⟩
        · have h3 := X'.bot i i2
          rw [a2]
          rw [mid i i1 i2] at h3 ⊢
          rcases (hT i).lt_or_eq with h | h
          · linarith [F2.2.1 i i2 h]
          · rw [h]; linarith
        · rw [a1, mid i i1 i2] at h1 h2
          linarith [F1.2.1 i i1 h1]
  · have hfT : p f 1 < p e 1 := by rw [N.pf, N.eT]; exact N.fT
    rcases A.goes (-o) f (by rcases ho with rfl | rfl <;> norm_num) (N.ext.broad ho) N.ext.outer' ⟨e, hfT⟩ with h | G
    · have K := N.next hO hq ho hT A hM h
      refine ⟨fun hl => ?_, fun _ => ⟨o, e, f, ho, hcol, Or.inr K⟩⟩
      exfalso
      rcases K with K | K
      · have := (K.ext.level ho).1 hl
        rw [K.eT, K.pf] at this
        exact K.fT.ne' this
      · exact (K.low f K.ext.ne.symm).ne' ((K.ext.level ho).1 hl)
    · refine ⟨fun _ => N.final hO hq ho hT A hM hcol G, fun h => absurd ?_ h⟩
      obtain ⟨E1, E2⟩ := N.e_out (N.e_step hO hq ho hT A)
      obtain ⟨⟨j, j1, j2, j3⟩, g1, g2, -⟩ := G
      obtain ⟨t', t1, t2, t3⟩ := N.tau hO hq N.ext.ne.symm
      obtain ⟨-, t3⟩ := t3.resolve_left t1
      have X := N.ext.step ho hM E1 (by linarith [g2 j j1 j2, abs_nonneg (p j 0 - p f 0)])
      refine (X.level ho).2 (E2.trans (le_antisymm ?_ ?_))
      · rw [← t2]; exact g1 t' t1 t3
      · rw [j3]; exact N.le hT j
  · obtain ⟨h1, h2⟩ := N.next ho hp A hM hcol fun hl => hS hl e f ((N.ext.ends ho).symm.imp (fun h => h.2) fun h => h.2)
      N.moved N.low
    exact ⟨h1, fun h => ⟨o, e, f, ho, hcol, Or.inr (Or.inr (h2 h))⟩⟩

end Phases

/-! ## The reduction -/

section Reduction

/-- **What is left of `FlagKept5`**: the runs start with ends of one colour, nobody on a heir place, and all robots on one
circle.  Take the round that makes the ends level for the first time, and let one end `e` be alone on the highest level before it,
having moved before.  Then no robot between the ends is deeper below `e`, after the round, than `6 / 5` of the distance of the two
ends before it.  NOT PROVED. -/
def Shallow5 : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
  Run (step5 χ) col σ p → ∀ t r, t ≤ r → SameExt3 col (p t) → OneCircle (p t) → (∀ k, t ≤ k → k ≤ r → ¬ Level (p k)) →
    Level (p (r + 1)) → ∀ e f, Ends (p r) e f ∨ Ends (p r) f e → p r e ≠ p t e → (∀ j, j ≠ e → p r j 1 < p r e 1) →
      ∀ i, i ≠ e → i ≠ f → 5 * (p r e 1 - p (r + 1) i 1) ≤ 6 * |p r e 0 - p r f 0|

/-- **`FlagKept5` from the bound on the depth.** -/
theorem flagKept_of_shallow (h : Shallow5) : FlagKept5 := by
  intro χ hχ n m col σ p hr t u htu hS hO hno hL
  obtain ⟨a, b, hab, hcol, hE⟩ := hS.1
  have X : Ext 1 (p t) b a := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun h => by rw [h] at hab; exact lt_irrefl _ hab⟩
    · by_cases h : i = a
      · rw [h]; linarith
      · linarith [(hE i h hi).2]
    · by_cases h : i = b
      · rw [h]; linarith
      · linarith [(hE i hi h).1]
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => p t i 1) ⟨a, Finset.mem_univ a⟩
  have hT : ∀ i, p t i 1 ≤ p t k 1 := fun i => hk i (Finset.mem_univ _)
  have key : ∀ r, t ≤ r → r ≤ u → (Level (p r) → SameExt3 col (p r)) ∧ (¬ Level (p r) → Before (p t k 1) col (p t) (p r)) := by
    intro r htr
    induction r, htr using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun _ => hS, fun hn => ?_⟩
      have hl : p t b 1 ≠ p t a 1 := fun h => hn ((X.level (Or.inl rfl)).2 h)
      have near : ∀ {o : ℝ} {e f : Fin n}, Ext o (p t) e f → p t e 1 = p t k 1 → p t f 1 ≠ p t e 1 →
          Near o (p t k 1) (p t) (p t) e f := fun X h1 h2 =>
        ⟨X, X, h1, rfl, lt_of_le_of_ne (hT _) (h1 ▸ h2), fun _ _ _ => Or.inl rfl, Or.inl rfl⟩
      by_cases h1 : p t b 1 = p t k 1
      · exact ⟨1, b, a, Or.inl rfl, hcol.symm, Or.inr (Or.inl (near X h1 hl.symm))⟩
      by_cases h2 : p t a 1 = p t k 1
      · exact ⟨-1, a, b, Or.inr rfl, hcol, Or.inr (Or.inl (near X.flip h2 hl))⟩
      · exact ⟨1, b, a, Or.inl rfl, hcol.symm,
          Or.inl ⟨rfl, X, lt_of_le_of_ne (hT _) h1, lt_of_le_of_ne (hT _) h2⟩⟩
    | succ r htr ih =>
      intro hru
      have hn : ¬ Level (p r) := hno r htr hru
      have B := (ih (by omega)).2 hn
      obtain ⟨s, hs, e⟩ := hr.step r
      have A : Acts (p r) (p (r + 1)) := by rw [e]; exact acts5 hχ (hr.inj r) hs
      exact before_step hO (hr.inj t) hT (hr.inj r) rfl A (run_rounds hχ hr r).mid hn (fun hl e f hE hm hlow i hi hif =>
        h χ hχ n m col σ p hr t r htr hS hO (fun k h1 h2 => hno k h1 (by omega)) hl e f hE hm hlow i hi hif) B
  exact (key u htu le_rfl).1 hL

/-- **Lemma 1 (p. 16) from the bound on the lifts**, with the constant `1`, if `Shallow5` holds. -/
theorem fromLifts5_of_shallow (h : Shallow5) : FromLifts5 1 := fromLifts5_of_flagKept (flagKept_of_shallow h)

end Reduction

end

end MobilityMatters.Survey.Separation.Opaque.FiveLevel
