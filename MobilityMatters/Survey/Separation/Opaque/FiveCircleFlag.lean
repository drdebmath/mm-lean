module

public import MobilityMatters.Survey.Separation.Opaque.FiveFourAfter

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the flag after the return G9, for every number of robots

Hub task #7353 (continues #7346, `Opaque/FiveFlagFive.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the flag belongs to Lemma 3, pp. 18-19, as used after the return G9).
**From the states that G9 leaves, the flag is set on the first full semicircle, for every number of robots.  So the refuted `FlagBack5` is not needed: the final state
follows from one bound alone, on the epochs to `Goal3`.**  For five robots the bound is proved later, in `Opaque/FiveLevelStart.lean` (#7420, `fiveLevelStart_all`, `K = 23676`); for six robots it fails for the one constructed choice of #7859 for every `K` (other choices, and `n > 6`, are not refuted there), and Theorem 1 itself is not refuted by that file, so it stays open; no survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; `Run` is a fair SSYNC run with distinct positions and every colour on two robots.  `Circle`: all robots are on one
full semicircle.  `Last3`: the end phase.  `Goal3`: `Circle`, or two colours and `Last3`.  `Done`: the final state.  `NoHeir3`: nobody is on a heir place over two level
robots one of which is an end; `SameExt3`, the flag: `NoHeir3` and ends of one colour.  `OneCircle`: all robots are on one circle.

**Half** (`FiveCircleFlagHalf`): all robots are on the closed lower half of one circle, the leftmost one strictly left and the rightmost one strictly right of its
middle column.  This is the state `FiveFresh.Fall`, and it is what G9 leaves.  It gives `OneCircle`; the converse is false.

| source | Lean name | status |
|---|---|---|
| the starts, the two states of a run from them, with fixed ends | `FiveCircleFlagHalf`, `FiveCircleFlagState` | DEFINED |
| one round keeps these states, and the two ends are the same robots | `fiveCircleFlag_next`, `fiveCircleFlag_state` | PROVED, hypotheses: `Chooser χ`, distinct robots (`Run` for the second), no `Circle` before the round |
| on a full semicircle such a state has the flag | `fiveCircleFlag_end` | PROVED, hypotheses: the state, its two ends have one colour, `Circle` |
| **(1), (2) the flag comes back on the first full semicircle**, for every number of robots and of colours | `fiveCircleFlag_back` | PROVED, hypotheses: `Chooser χ`, `Run`, `FiveCircleFlagHalf` and `SameExt3` in round `t`, no `Circle` from `t` to `u - 1`, `Circle` in round `u` |
| the same for five robots and two colours, as the task asks | `fiveCircleFlag_five` | PROVED, the same hypotheses |
| the same from every start on one circle, five robots, two colours | `FiveCircleFlagAny` | STATED ONLY, OPEN; not needed below |
| a full semicircle is a half start; a semicircle that opens because of a heir leaves one | `fiveCircleFlag_circle`, `fiveCircleFlag_opened` | PROVED, hypotheses: `Circle`; `Run`, two colours, `Circle` and not `NoHeir3` in round `t` |
| within `k` epochs from `A` to `B`, for `n` robots | `FiveCircleFlagLeads`, `fiveCircleFlag_of`, `fiveCircleFlag_imp`, `fiveCircleFlag_trans` | DEFINED, PROVED |
| the bound that is left: `Goal3` within `K` epochs from every start of `n` robots | `FiveCircleFlagGoal` | DEFINED; for `n = 4`, `K = 108` it is `fiveFourAfter_goal`; for `n = 5`, `K = 23676` it is `fiveLevelStart_all` (`FiveLevelStart.lean`); for `n = 6`, for the one `χ` in `SixGoalEndsThree.sixGoalEndsThree_goal` (#7859) `¬ FiveCircleFlagGoal χ 6 K` for every `K` (no hypothesis); OPEN for other `χ` at `n = 6` and for all `χ` at `n > 6` |
| after an opening because of a heir: a clean full semicircle, `K` epochs | `fiveCircleFlag_rebuild` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypotheses: `Chooser χ`, `Run`, two colours, the opening |
| Lemma 4, p. 20, `1 + K + 2 n` epochs | `fiveCircleFlag_lemma4` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypothesis: `Chooser χ` |
| **(2) the return G9 leaves a half start with the flag**, `K + 2 n + 8` epochs | `fiveCircleFlag_return` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypothesis: `Chooser χ` |
| **(3) `fiveFourAfter_flagged` for `n` robots**, `K` epochs | `fiveCircleFlag_flagged` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypothesis: `Chooser χ` |
| **(3) `fiveFourAfter_grid` for `n` robots** | `fiveCircleFlag_grid` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypothesis: `Chooser χ` |
| **(3) `fiveFourAfter_done` for `n` robots**, `4 K + 97 n + 9` epochs | `fiveCircleFlag_done` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypothesis: `Chooser χ` |
| (3) in the model of Theorem 1, for `n` robots | `fiveCircleFlag_separate` | PROVED (CONDITIONAL: `FiveCircleFlagGoal`), hypotheses: `Chooser χ`, an admitted world |
| Theorem 1 from a linear bound on the epochs to `Goal3` | `fiveCircleFlag_theorem1` | PROVED (CONDITIONAL: this bound), hypothesis: `Chooser χ` |
| this bound from the open statements about the ends | `fiveCircleFlag_goal` | PROVED (CONDITIONAL: `Lifts5 c`, `Leaves5 k`, `Wides5 w`, `Quiet5 d`), hypothesis: `Chooser χ` |
| **Theorem 1 from these four, without `FlagBack5`** | `fiveCircleFlag_open` | PROVED (CONDITIONAL: `Lifts5 c`, `Leaves5 k`, `Wides5 w`, `Quiet5 d`; by `SixGoalEndsThree.sixGoalEndsThree_goal`, #7859, these four cannot all hold) |
| `FlagBack5` | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`), not used |
| the other open statements | `Relays5`, `Answers5` | OPEN, not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

A row marked CONDITIONAL is an implication; its hypothesis is not proved in this file for five robots or more (`FiveCircleFlagGoal` for five robots: see the table).

## The argument

**(1), (2)**  The accepted proof of `FiveFresh.fresh5` follows a run from a semicircle that has just opened, through two states.  `Fall`: all robots are on the old half
circle and the ends are not level; all see all, only the lower end moves, and it goes up to the other one and far out.  `Hang`: the ends are level, and every other robot
is still on the old half circle, strictly inside the new disc, or on the new semicircle at no rational point; the ends stay.  In both states the leftmost and the
rightmost robot stay the same robots.  This is all that is added here: with the names of the ends fixed, their colours are fixed.  A heir place is a rational point, so
nobody is on one when all are on the new semicircle.

Why the run of `FiveFlagFive` is no obstacle: there the first end that moves does not see two robots.  In a half start all see all.

**(3)**  The steps of `FiveFourAfter` use four robots in two places only: the bound of 108 epochs to `Goal3`, and the flag.  The second is (1), and the first becomes the
hypothesis `FiveCircleFlagGoal`.  With `n = 4` and `K = 108` the number of epochs is `829`, as there.

In the list (3) of `FiveFlagFive.lean` (a reading) item 7 asks for the flag from all states on one circle.  It is enough to have it from half starts, since G9 leaves
no others.  Items 3 and 5 of that list are confirmed: what was missing for five robots is the bound on the epochs (now `fiveLevelStart_all`).  Lemma 1 (item 4) is not treated here; it is not
needed, since the flag is followed from the half start in one piece.

## The search before the proof

Scratch program in the notes of #7353 (not in the repository), about 3 CPU-minutes; exact arithmetic; the free places of the moves are samples, and a robot with a
complete view is not moved.  All starts are at rest, with five robots on one circle.  Random: 3258 half starts, 4265 half starts with level ends, 2730 anywhere on the
circle.  Planted, with one equation between the places (after the first move of an end a robot hides it from another one): 2207 half starts, 1873 anywhere on the
circle.  No robot on a heir place, no departure, and all come to a full semicircle.  Controls: the start of `FiveFlagFive` is replayed, and the heir is seen.  The depth
of a robot that has not moved, over half the distance of the level ends, is at most `0.18` (half) and `0.37` (circle) after an end went out; a heir place needs `0.92`;
with ends that go out much less far this number exceeds it.  This is evidence, no proof, and no theorem uses it.

## What is left, as a flat list

1. `FiveCircleFlagGoal` for six robots or more (five robots: `fiveLevelStart_all`): a bound on the epochs from every start to `Goal3` — refuted for `n = 6` for the one `χ` of `SixGoalEndsThree.sixGoalEndsThree_goal` for every `K`; open for other `χ` at `n = 6` and for all `χ` at `n > 6`.
2. `FiveCircleFlagAny`: not needed for Theorem 1.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split holdsFrom_monotone)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (Silent3 hat unit_hat noHeir3_iff grid3_iff gw_sameExt3)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (diam_ends ends_unique)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveShallow (lemma1_two)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (distinct5)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh

noncomputable section

open Classical

/-! ## (1), (2) The flag from a half start -/

section Half

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : P} {ρ : ℝ} {L R : Fin n} {χ : Choice} {t u : ℕ}

/-- **A half start**: all robots are on the closed lower half of one circle, the leftmost one left and the rightmost one right of its middle column. -/
def FiveCircleFlagHalf (p : Config n) : Prop := ∃ (o : P) (ρ : ℝ) (L R : Fin n), Fall o ρ p L R

/-- The states of a run from a half start, with the leftmost robot `L` and the rightmost robot `R`: the ends are not level and all are on the old half circle; or the
ends are level, and the others are on the old half circle or on the new one. -/
def FiveCircleFlagState (o : P) (ρ : ℝ) (p : Config n) (L R : Fin n) : Prop := (Fall o ρ p L R ∧ p L 1 ≠ p R 1) ∨ Hang o ρ p L R

/-- **One round keeps these states, with the same ends** (`FiveFresh.Between5.next` with fixed names). -/
theorem fiveCircleFlag_next (h : FiveCircleFlagState o ρ p L R) (hχ : Chooser χ) (hp : Function.Injective p) (hC : ¬ Circle p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : FiveCircleFlagState o ρ (step5 χ n m col τ s p) L R := by
  obtain ⟨q, hq⟩ : ∃ q, q = step5 χ n m col τ s p := ⟨_, rfl⟩
  rw [← hq]
  have hin : ∀ i, i ∈ τ → q i = destOf (revisedFive χ) col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ τ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  rcases h with ⟨F, hl⟩ | H
  · have h1 : ∀ i, q i = p i ∨ Rises p L R i (q i) := fun i => by
      by_cases hi : i ∈ τ
      · rw [hin i hi]; exact F.dest hp hl (hs i) i
      · exact Or.inl (hout i hi)
    by_cases h2 : ∃ i, Rises p L R i (q i)
    swap
    · have e : q = p := funext fun i => (h1 i).resolve_right fun h => h2 ⟨i, h⟩
      rw [e]; exact Or.inl ⟨F, hl⟩
    obtain ⟨i, ⟨rfl, h3, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩⟩ := h2
    · have h6 : ∀ j, j ≠ i → q j = p j := fun j hj => (h1 j).resolve_right fun h => by
        rcases h with h | h
        · exact hj h.1
        · exact lt_asymm h3 h.2.1
      exact Or.inr (F.rise hp h3 h6 h4 h5).1
    · have h6 : ∀ j, j ≠ i → q j = p j := fun j hj => (h1 j).resolve_right fun h => by
        rcases h with h | h
        · exact lt_asymm h3 h.2.1
        · exact hj h.1
      have H := (F.mirror.rise (q' := fun j => Program.flip (-1) (q j)) ((Distinct.flip_injective neg_pm).comp hp) (by simp only [flip_snd]; exact h3)
        (fun j hj => by simp only [h6 j hj]) (by simp only [flip_snd]; exact h4) (by simp only [flip_fst]; linarith)).1.mirror
      simp only [flip_neg] at H
      exact Or.inr H
  · refine Or.inr (H.next fun i => ?_)
    by_cases hi : i ∈ τ
    · rw [hin i hi]; exact H.dest hp hχ (H.not_all hC) (hs i) i
    · exact Or.inl (hout i hi)

/-- The states are kept until the first full semicircle. -/
theorem fiveCircleFlag_state (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : FiveCircleFlagState o ρ (c t) L R) (htu : t ≤ u)
    (hno : ∀ r, t ≤ r → r < u → ¬ Circle (c r)) : FiveCircleFlagState o ρ (c u) L R := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u h1 ih =>
    obtain ⟨s, hs, e⟩ := hr.step u
    rw [e]
    exact fiveCircleFlag_next (ih fun r h2 h3 => hno r h2 (by omega)) hχ (hr.inj u) (hno u h1 (Nat.lt_succ_self u)) hs

/-- **On a full semicircle such a state has the flag**, if its two ends have one colour. -/
theorem fiveCircleFlag_end (h : FiveCircleFlagState o ρ p L R) (hcol : col L = col R) (hC : Circle p) : SameExt3 col p := by
  have hm : 0 < m := (col L).pos
  obtain ⟨a, b, hD, hon⟩ := hC
  rcases h with ⟨F, hl⟩ | H
  · obtain ⟨h3, h4⟩ := ends_unique (p := p) (a := L) (b := R) ⟨F.lt, fun i iL iR => ⟨F.ext i iL, F.ext' i iR⟩⟩ (diam_ends hD)
    exact absurd (by rw [← h3, ← h4]; exact hD.level) hl
  · obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique H.diam hD
    refine ⟨(sameExt_iff H.diam).2 hcol, (noHeir3_iff hm ⟨H.diam, hon⟩).2 fun j ja jb e he h3 => ?_⟩
    have hT : Target (unitOf (hat m p a b) a b j) := by rw [h3]; exact target_heir hm he
    rw [unit_hat H.diam] at hT
    exact ((H.kind j ja jb).resolve_right fun h => h.2.2 ((unit_onC H.base.lt).1 (hon j))).2 (rat_of_cp hm H.base.lt hT)

/-- **(1), (2) The flag comes back on the first full semicircle**, from every half start with the flag, for every number of robots and of colours and every choice.  The hypothesis
`FiveCircleFlagHalf` is what `FiveWidenings.FlagBack5`, which is false, does not have. -/
theorem fiveCircleFlag_back (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htu : t ≤ u) (hH : FiveCircleFlagHalf (c t)) (hF : SameExt3 col (c t))
    (hno : ∀ r, t ≤ r → r < u → ¬ Circle (c r)) (hC : Circle (c u)) : SameExt3 col (c u) := by
  rcases Nat.eq_or_lt_of_le htu with rfl | hlt
  · exact hF
  obtain ⟨o, ρ, L, R, F⟩ := hH
  have hcol : col L = col R := by
    obtain ⟨a, b, hab, hcol, hE⟩ := hF.1
    obtain ⟨h1, h2⟩ := ends_unique (p := c t) (a := L) (b := R) ⟨F.lt, fun i iL iR => ⟨F.ext i iL, F.ext' i iR⟩⟩ ⟨hab, hE⟩
    rw [← h1, ← h2]; exact hcol
  have h0 : FiveCircleFlagState o ρ (c t) L R := by
    by_cases hl : c t L 1 = c t R 1
    · exact Or.inr (F.level hl (hno t le_rfl hlt)).1
    · exact Or.inl ⟨F, hl⟩
  exact fiveCircleFlag_end (fiveCircleFlag_state hχ hr h0 htu hno) hcol hC

/-- (1), (2) for five robots with two colours in the palette. -/
theorem fiveCircleFlag_five (hχ : Chooser χ) {col : Fin 5 → Fin 2} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} (hr : Run (step5 χ) col σ c) (htu : t ≤ u)
    (hH : FiveCircleFlagHalf (c t)) (hF : SameExt3 col (c t)) (hno : ∀ r, t ≤ r → r < u → ¬ Circle (c r)) (hC : Circle (c u)) : SameExt3 col (c u) :=
  fiveCircleFlag_back hχ hr htu hH hF hno hC

/-- **The same from every start on one circle, for five robots with two colours in the palette.**  NOT PROVED and not refuted.  Nothing below needs it. -/
def FiveCircleFlagAny : Prop := ∀ χ, Chooser χ → ∀ (col : Fin 5 → Fin 2) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c → ∀ t u, t ≤ u →
  SameExt3 col (c t) → OneCircle (c t) → (∀ r, t ≤ r → r < u → ¬ Circle (c r)) → Circle (c u) → SameExt3 col (c u)

/-! ## The starts that G9 leaves -/

/-- A half start is on one circle. -/
theorem fiveCircleFlag_oneCircle (h : FiveCircleFlagHalf p) : OneCircle p := by
  obtain ⟨o, ρ, L, R, F⟩ := h
  exact ⟨o, ρ, fun i => (F.arc i).1⟩

/-- A full semicircle is a half start. -/
theorem fiveCircleFlag_circle (h : Circle p) : FiveCircleFlagHalf p := by
  obtain ⟨a, b, H, hC⟩ := h
  have E := diam_ends H
  have hlt := H.left
  refine ⟨!₂[midX (p a) (p b), p a 1], radius (p a) (p b), a, b, fun i => ⟨?_, ?_⟩, ?_, ?_, fun i ia => ?_, fun i ib => ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (unit_onC hlt).1 (hC i)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases ia : i = a
    · rw [ia]
    by_cases ib : i = b
    · rw [ib, H.level]
    · exact (H.below i ia ib).1.le
  · simp only [Matrix.cons_val_zero]; unfold midX; linarith
  · simp only [Matrix.cons_val_zero]; unfold midX; linarith
  · by_cases ib : i = b
    · rw [ib]; exact hlt
    · exact (E.2 i ia ib).1
  · by_cases ia : i = a
    · rw [ia]; exact hlt
    · exact (E.2 i ia ib).2

/-- **The round after a full semicircle with a robot on a heir place is a half start**, whoever is active. -/
theorem fiveCircleFlag_opened (hr : Run (step5 χ) col σ c) (h2 : TwoColours col) (hC : Circle (c t)) (hN : ¬ NoHeir3 m (c t)) : FiveCircleFlagHalf (c (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [onCircle_step5 χ n m col (σ t) s (c t) (hr.inj t) hC hs] at e
  obtain ⟨a, b, hD, hon⟩ := hC
  obtain ⟨o, ρ, hA, hl, hr', -⟩ := first_round hr.twice h2 hs (hr.inj t) ⟨hD, hon⟩ hN e
  obtain ⟨L, R, F⟩ := exists_fall (hr.inj (t + 1)) hA hl hr'
  exact ⟨o, ρ, L, R, F⟩

end Half

/-! ## (3) The stages for `n` robots, from one bound on the epochs -/

section Epochs

variable {χ : Choice} {A B C D : Stage} {n j k K : ℕ}

/-- **Within `k` epochs from `A` to `B`, for `n` robots** and the choice `χ`. -/
def FiveCircleFlagLeads (χ : Choice) (n k : ℕ) (A B : Stage) : Prop :=
  ∀ (m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c → ∀ t T, A n m col (c t) → EpochsBetween σ k t T →
    ∃ u, t ≤ u ∧ u ≤ T ∧ B n m col (c u)

/-- **The bound that is left**: from every start of `n` robots, `Goal3` within `K` epochs.  A hypothesis below; for `n = 4` it holds with `K = 108`, for `n = 5` with `K = 23676`
(`FiveLevelStart.fiveLevelStart_all`).  For `n = 6` it fails for every `K` for the one `χ` of `SixGoalEndsThree.sixGoalEndsThree_goal` (#7859); for other `χ` at `n = 6`, and for `n > 6`, it is open. -/
def FiveCircleFlagGoal (χ : Choice) (n K : ℕ) : Prop := FiveCircleFlagLeads χ n K (fun _ _ _ _ => True) Goal3

/-- For four robots the bound is known (#7335). -/
theorem fiveCircleFlag_four (hχ : Chooser χ) : FiveCircleFlagGoal χ 4 108 := fun m col σ c hr t T hA hT =>
  FiveFourAfter.fiveFourAfter_goal hχ 4 m col σ c hr rfl t T hA hT

theorem fiveCircleFlag_of (h : LeadsTo (step5 χ) k A B) : FiveCircleFlagLeads χ n (k * n) A B := fun m col σ c hr t T hA hT => h n m col σ c hr t T hA hT

theorem fiveCircleFlag_imp (h : FiveCircleFlagLeads χ n k A B) (h' : ∀ m col p, B n m col p → C n m col p) : FiveCircleFlagLeads χ n k A C := fun m col σ c hr t T hA hT => by
  obtain ⟨u, h1, h2, h3⟩ := h m col σ c hr t T hA hT
  exact ⟨u, h1, h2, h' _ _ _ h3⟩

/-- Two parts one after the other; the goal `D` may be reached in the first part already. -/
theorem fiveCircleFlag_trans (h : FiveCircleFlagLeads χ n j A fun n m col p => D n m col p ∨ B n m col p) (h' : FiveCircleFlagLeads χ n k B D) :
    FiveCircleFlagLeads χ n (j + k) A D := fun m col σ c hr t T hA hT => by
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨u, h1, h2, h3 | h3⟩ := h m col σ c hr t v hA hT1
  · exact ⟨u, h1, h2.trans hT2.le, h3⟩
  · obtain ⟨w, h4, h5, h6⟩ := h' m col σ c hr u T h3 (epochsBetween_start h2 hT2)
    exact ⟨w, h1.trans h4, h5, h6⟩

/-- **(3) The flag from a half start to the first full semicircle**, or the end phase, within `K` epochs (`fiveFourAfter_flagged` for `n` robots). -/
theorem fiveCircleFlag_flagged (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) :
    FiveCircleFlagLeads χ n K (fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ FiveCircleFlagHalf p)
      fun _ _ col p => (TwoColours col ∧ Last3 col p) ∨ (TwoColours col ∧ Circle p ∧ SameExt3 col p) := by
  intro m col σ c hr t T ⟨h2, hF, hO⟩ hT
  obtain ⟨u, h3, h4, h5 | h5⟩ := G m col σ c hr t T trivial hT
  · have hex : ∃ u, t ≤ u ∧ Circle (c u) := ⟨u, h3, h5⟩
    obtain ⟨h6, h7⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, h6, (Nat.find_min' hex ⟨h3, h5⟩).trans h4, Or.inr ⟨h2, h7,
      fiveCircleFlag_back hχ hr h6 hO hF (fun r h8 h9 h10 => Nat.find_min hex h9 ⟨h8, h10⟩) h7⟩⟩
  · exact ⟨u, h3, h4, Or.inl h5⟩

/-- After an opening because of a robot on a heir place: within `K` epochs a full semicircle, with nobody on a heir place and without codes. -/
theorem fiveCircleFlag_rebuild (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) {m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}
    (hr : Run (step5 χ) col σ c) (h2 : TwoColours col) {t v T : ℕ} (hC : Circle (c t)) (hN : ¬ NoHeir3 m (c t)) (hO : ¬ Circle (c (t + 1))) (hv : t + 1 ≤ v)
    (hT : EpochsBetween σ K v T) : ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Circle (c u) ∧ NoHeir3 m (c u) ∧ Silent3 m (c u) := by
  obtain ⟨u, h5, h6, h7⟩ := G m col σ c hr (t + 1) T trivial (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (c u) ∨ Last3 col (c u)) := ⟨u, h5, h6, h7.imp_right fun h => h.2⟩
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h8, h9, fresh5 χ hχ n m col σ c hr h2 t _ h8 hC hN hO (fun w h11 h12 => ?_) h10⟩
  exact not_or.1 fun h => Nat.find_min hex h12 ⟨h11, h12.le.trans h9, h⟩

/-- Lemma 4 (p. 20) for `n` robots, without the flag: from one full semicircle to the grid points. -/
theorem fiveCircleFlag_lemma4 (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) :
    FiveCircleFlagLeads χ n (1 + K + 2 * n) (fun _ _ col p => TwoColours col ∧ Circle p) fun _ _ col p => TwoColours col ∧ Grid3 col p := by
  have hS := onCircle_step5 χ
  intro m col σ c hr t T ⟨h2, hC⟩ hT
  have e0 := fiveCircleFlag_of (n := n) (to_grid_noHeir_of hS)
  by_cases hN : NoHeir3 m (c t)
  · obtain ⟨u, h3, h4, h5⟩ := e0 m col σ c hr t T ⟨h2, hC, hN⟩ (hT.mono (by omega))
    exact ⟨u, h3, h4, h2, h5.1⟩
  obtain ⟨a, b, hD, hC⟩ := hC
  have hm : 0 < m := (col a).pos
  have h : Ring (c t) a b := ⟨hD, hC⟩
  have hN' := hN
  rw [noHeir3_iff hm h] at hN'
  unfold TwoGrid.NoH at hN'
  push Not at hN'
  obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
  obtain ⟨v', hT, hT3⟩ := epochsBetween_split hT
  obtain ⟨v, ⟨u, hu, hu'⟩, hT2⟩ := epochsBetween_split hT
  have hu' : u ≤ v := hu'
  obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
  obtain ⟨w, h9, h10, h11, h12, -⟩ := fiveCircleFlag_rebuild hχ G hr h2 (by rw [h7]; exact h.circle) (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT2
  obtain ⟨x, h13, h14, h15⟩ := e0 m col σ c hr w T ⟨h2, h11, h12⟩ (epochsBetween_start h10 hT3)
  exact ⟨x, by omega, h14, h2, h15.1⟩

/-- **(2) The return G9 leaves a half start with the flag**: from grid points, whatever the colours of the ends are. -/
theorem fiveCircleFlag_return (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) :
    FiveCircleFlagLeads χ n (4 + K + (2 * n + 4)) (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ FiveCircleFlagHalf p := by
  have hS := onCircle_step5 χ
  refine fiveCircleFlag_trans (B := fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p) ?_
    (fiveCircleFlag_trans (B := fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p)
      (fiveCircleFlag_imp (fiveCircleFlag_of (to_grid_silent_of hS)) fun _ _ _ h => Or.inr h) ?_)
  · rintro m col σ c hr t T ⟨h2, hG⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (c t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, Or.inl ⟨h2, (gw_sameExt3 h hgw hab).1, fiveCircleFlag_circle h.circle⟩⟩
    obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
    obtain ⟨r, h4, h5, h6, h7, h8, -⟩ := grid_run_of (X := False) hS hr h hab hgw (fun h => h.elim) hT1
    obtain ⟨w, h9, h10, h11⟩ := fiveCircleFlag_rebuild hχ G hr h2 h6.circle (fun h' => h7 ((noHeir3_iff hm h6).1 h')) h8.2 h5 hT2
    exact ⟨w, by omega, h10, Or.inr ⟨h2, h11⟩⟩
  · rintro m col σ c hr t T ⟨h2, hG, hs⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (c t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, h2, (gw_sameExt3 h hgw hab).1, fiveCircleFlag_circle h.circle⟩
    obtain ⟨r, h4, h5, h6, h7, -, h8⟩ := grid_run_of (X := True) hS hr h hab hgw (fun _ => hs.honest h.circle a b hD) hT
    exact ⟨r + 1, by omega, h5, h2, (h8 trivial).1, fiveCircleFlag_opened hr h2 h6.circle fun h' => h7 ((noHeir3_iff hm h6).1 h')⟩

/-- **(3) From grid points to the final state** (`fiveFourAfter_grid` for `n` robots). -/
theorem fiveCircleFlag_grid (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) :
    FiveCircleFlagLeads χ n (4 + K + (2 * n + 4) + (K + (2 * n + (90 * n + 1 * n)))) (fun _ _ col p => TwoColours col ∧ Grid3 col p) (Done (step5 χ)) := by
  have e6 : FiveCircleFlagLeads χ n (1 * n) (fun _ _ col p => TwoColours col ∧ Last3 col p) (Done (step5 χ)) := fiveCircleFlag_of (lemma6R_step5 χ)
  have e5 : FiveCircleFlagLeads χ n (90 * n + 1 * n) (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ SameExt3 col p) (Done (step5 χ)) :=
    fiveCircleFlag_trans (fiveCircleFlag_of (lemma5R_step5 hχ)) e6
  refine fiveCircleFlag_trans (B := fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ FiveCircleFlagHalf p)
    (fiveCircleFlag_imp (fiveCircleFlag_return hχ G) fun _ _ _ h => Or.inr h) ?_
  -- the end phase may come before the semicircle
  intro m col σ c hr t T hA hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨u, h1, h2, h3 | ⟨h3, h4, h5⟩⟩ := fiveCircleFlag_flagged hχ G m col σ c hr t v hA hT1
  · obtain ⟨w, h6, h7, h8⟩ := e6 m col σ c hr u T h3 (epochsBetween_start h2 (hT2.mono (by omega)))
    exact ⟨w, h1.trans h6, h7, h8⟩
  · have e4 : FiveCircleFlagLeads χ n (2 * n) (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 true col p) fun _ _ col p => Grid3 col p ∧ Flag3 true col p :=
      fiveCircleFlag_of (lemma4_flag_of (onCircle_step5 χ))
    obtain ⟨v', hT3, hT4⟩ := epochsBetween_split hT2
    obtain ⟨w, h6, h7, h8, h9⟩ := e4 m col σ c hr u v' ⟨h3, h4, fun _ => h5⟩ (epochsBetween_start h2 hT3)
    obtain ⟨x, h10, h11, h12⟩ := e5 m col σ c hr w T ⟨h3, h8, h9 rfl⟩ (epochsBetween_start h7 hT4)
    exact ⟨x, by omega, h11, h12⟩

/-- **(3) The final state within `4 K + 97 n + 9` epochs from every start of `n` robots**, if `Goal3` comes within `K` epochs from every start. -/
theorem fiveCircleFlag_done (hχ : Chooser χ) (G : FiveCircleFlagGoal χ n K) : FiveCircleFlagLeads χ n (4 * K + 97 * n + 9) (fun _ _ _ _ => True) (Done (step5 χ)) := by
  intro m col σ c hr t T _ hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split (a := K) (b := 1 + K + 2 * n + (4 + K + (2 * n + 4) + (K + (2 * n + (90 * n + 1 * n))))) (hT.mono (by omega))
  obtain ⟨u, h1, h2, h3⟩ := G m col σ c hr t v trivial hT1
  have hT2 := epochsBetween_start h2 hT2
  by_cases hc : TwoColours col
  · rcases h3 with h3 | h3
    · obtain ⟨w, h4, h5, h6⟩ := fiveCircleFlag_trans (B := fun _ _ col p => TwoColours col ∧ Grid3 col p)
        (fiveCircleFlag_imp (fiveCircleFlag_lemma4 hχ G) fun _ _ _ h => Or.inr h) (fiveCircleFlag_grid hχ G) m col σ c hr u T ⟨hc, h3⟩ hT2
      exact ⟨w, h1.trans h4, h5, h6⟩
    · obtain ⟨w, h4, h5, h6⟩ := fiveCircleFlag_of (n := n) (lemma6R_step5 χ) m col σ c hr u T h3 (hT2.mono (by omega))
      exact ⟨w, h1.trans h4, h5, h6⟩
  · exact ⟨u, h1, hT2.le, oneColour_step5 χ n m col (c u) hr.twice hc (hr.inj u) (h3.resolve_right fun h => hc h.1)⟩

/-- The final state, once reached, holds from then on: the last step of the two assemblies below. -/
theorem fiveCircleFlag_holds (hχ : Chooser χ) (w : model_v_opaque.World) (G : FiveCircleFlagGoal χ w.1.n K) (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ)
    (p : ℕ → Config w.1.n) (hσ : IsSSync σ) (hs : ∀ t i, s t i = 1 ∨ s t i = -1) (h0 : p 0 = w.1.start)
    (hp : ∀ t, p (t + 1) = step5 χ w.1.n w.1.m w.1.col (σ t) (s t) (p t)) (T : ℕ) (hT : EpochsBetween σ (4 * K + 97 * w.1.n + 9) 0 T) :
    opaqueGoal.holdsFrom w.1.col p T := by
  obtain ⟨-, hinj, htw⟩ := w.2
  have hr : Run (step5 χ) w.1.col σ p := by
    refine ⟨htw, hσ, fun t => ?_, fun t => ⟨s t, hs t, hp t⟩⟩
    induction t with
    | zero => rw [h0]; exact hinj
    | succ t ih => rw [hp t]; exact distinct5 χ hχ _ _ _ htw _ _ _ (hs t) ih
  obtain ⟨u, -, huT, hsep, hfix⟩ := fiveCircleFlag_done hχ G _ _ _ _ hr 0 T trivial hT
  refine holdsFrom_monotone w.1.col p huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- **(3) In the model of Theorem 1** (p. 23): an admitted world separates within `4 K + 97 n + 9` epochs, if `Goal3` comes within `K` epochs from every start of its number `n` of
robots. -/
theorem fiveCircleFlag_separate (hχ : Chooser χ) (w : model_v_opaque.World) (G : FiveCircleFlagGoal χ w.1.n K) :
    TimeBound axes_v_opaque opaqueGoal (program5 χ) w.1 w.junk (4 * K + 97 * w.1.n + 9) := by
  intro e he T hT
  obtain ⟨s, hs, h0, hp⟩ := run_eq_step5 χ w.1 _ e he
  exact fiveCircleFlag_holds hχ w G e.sched s e.pos he.2.1 hs h0 hp T hT

/-- **Theorem 1 (p. 23) from a linear bound on the epochs to `Goal3`.**  The hypothesis `G` is about one `χ` and all `n`.  It is false for the `χ` of
`SixGoalEndsThree.sixGoalEndsThree_goal` (#7859, `n = 6`); for other choices it is open. -/
theorem fiveCircleFlag_theorem1 (hχ : Chooser χ) (G : LeadsTo (step5 χ) k (fun _ _ _ _ => True) Goal3) : Theorem1 :=
  theorem1_of_rule (revisedFive_equivariant χ) (4 * k + 106) fun w σ s p hσ hs h0 hp T hT => by
    have hn : 1 ≤ w.1.n := by obtain ⟨i, -⟩ := hσ.1 0; exact i.pos
    refine fiveCircleFlag_holds hχ w (fiveCircleFlag_of G) σ s p hσ hs h0 hp T (hT.mono ?_)
    have e : (4 * k + 106) * w.1.n = 4 * (k * w.1.n) + 97 * w.1.n + 9 * w.1.n := by ring
    omega

/-- **`Goal3` from every start, from the four open statements about the ends**: the part of `FiveWidenings.lemma3R_of` that does not need `FlagBack5`, after Lemma 1. -/
theorem fiveCircleFlag_goal (hχ : Chooser χ) {c w d : ℕ} (h0 : Lifts5 c) (h1 : Leaves5 k) (h2 : Wides5 w) (h3 : Quiet5 d) :
    LeadsTo (step5 χ) (c + 1 + (k + w + d + 3)) (fun _ _ _ _ => True) Goal3 := by
  intro n m col σ p hr t T _ hT
  rw [Nat.add_mul (c + 1)] at hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨t', t1, t2, hL, -⟩ := lemma1_two hχ (h0 χ hχ) false n m col σ p hr t v ⟨fun h => (by cases h), fun h => (by cases h)⟩ hT1
  have hE := epochsBetween_start t2 hT2
  have hn : 0 < n := by obtain ⟨a, -⟩ := hL; exact a.pos
  obtain ⟨u, u0, hN, hE⟩ := epochs_of_between hE
  by_contra hno
  push Not at hno
  have hG : ∀ r, u 0 ≤ r → r < u ((k + w + d + 3) * n) → ¬ Goal3 n m col (p r) := fun r h h' => hno r (t1.trans (u0 ▸ h)) (by omega)
  have h5 : ((Finset.range ((k + w + d + 3) * n)).filter fun i => Moving p (u i) (u (i + 1))).card ≤ (k + w + 2) * n :=
    moving_epochs h1 h2 χ hχ n m col σ p hr _ u _ hE (by rw [u0]; exact hL) hG
  have h6 : ((Finset.range ((k + w + d + 3) * n)).filter fun i => ¬ Moving p (u i) (u (i + 1))).card ≤ d * n := by
    have h := h3 χ hχ n m col σ p hr _ u _ hE (by rw [u0]; exact hL) hG
    convert h
  have h7 := Finset.card_filter_add_card_filter_not (s := Finset.range ((k + w + d + 3) * n)) fun i => Moving p (u i) (u (i + 1))
  rw [Finset.card_range] at h7
  have h8 : (k + w + d + 3) * n = (k + w + 2) * n + d * n + n := by ring
  omega

/-- **Theorem 1 (p. 23) from the four open statements about the ends, without `FlagBack5`.**  All four hypotheses are proved nowhere; Theorem 1 stays open.
They cannot all hold, for any constants: each is a statement for every `Chooser χ`, so by `fiveCircleFlag_goal` they would give the bound to `Goal3` for the `χ` of `SixGoalEndsThree.sixGoalEndsThree_goal` (#7859), where it fails.
So this implication cannot lead to Theorem 1.  Which of the four is false is not known. -/
theorem fiveCircleFlag_open {c w d : ℕ} (h0 : Lifts5 c) (h1 : Leaves5 k) (h2 : Wides5 w) (h3 : Quiet5 d) : Theorem1 :=
  fiveCircleFlag_theorem1 FourLevel.chooser_chooseTwo (fiveCircleFlag_goal FourLevel.chooser_chooseTwo h0 h1 h2 h3)

end Epochs

end

end MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
