module

public import MobilityMatters.Survey.Separation.Async.RevisedFour
public import MobilityMatters.Survey.Separation.Async.ThreeKeep
public import MobilityMatters.Survey.Separation.Shared.DupStepUnits
public import MobilityMatters.Survey.Separation.Shared.RuleCases

@[expose] public section

/-!
# Fourth revision for `separation/async`: `StartLeads` is false

Hub task 7007.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own fourth revision** (`Async/RevisedFour.lean`, task
7002), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| our statement on pp. 187-189: a start that is a frame comes to a clean state, a level row or a break in `O(epochs)` | `not_start_leads : ¬ StartLeads` | REFUTED: the negation is PROVED, no hypothesis |
| ours, Theorem 2 for the fourth revision, with its time | `not_P7_main : ¬ P7_main` | REFUTED: the negation is PROVED, no hypothesis |
| for every `K`, an admitted run with `K` epochs in which no state is clean, a level row or a break | `Dodge.bad_run` | PROVED, `n = 6`, two colours, `δ = 1/8` |
| p. 187, the grid rules of a run in folded units, for the fourth revision (ours) | `step_units` | PROVED (CONDITIONAL: `5 ≤ n`, two colours, `Framed`, no uneven row, no complete break) |
| one admitted run that never gets there | | NOT STATED |
| the same for odd `n`, where one robot leads | | NOT STATED |

`not_P7_main` refutes the time bound.  It does not say that the program fails to separate some world in the end: the
runs of `Dodge.bad_run` depend on the number of epochs.

## The run

Six robots, colours `0,1,1,1,1,0` from left to right, spacing `1`; the robots `2` and `3` lead.  The robots `1` and `4`
are at the height `0`, the robots `0` and `5` at `-3/2`: this is a service under `Ξ = 0` in which `1` and `4` are not
on their rows yet.  **The followers never move.**  A leader is at one of four places, given by the distance inside its
base and the height:

`M = (1/8, -√3/24)`, on the way to its signal point; `U = (1/8, 3)`; `H = (0, 3)`; `L = (0, 0)`.

At the start one leader `A` is at `M`, the other one, `B`, at `H`.

1. `A` looks.  `B` is not in place for the service (`SideOK`), so `A` is not `Ready`.  It is off its base column, so
   it breaks: first up, with the target `U`.
2. `B` looks.  It is on its base column, so it goes to `L` (rule D4).
3. `B` looks again.  `A` is still at `M`, so both leaders are in place: `B` goes to its signal point and is stopped at `M`.
4. `A` arrives at `U`, looks, and goes outside, to `2/5`.  It is stopped **on its base column**, at `H`.

Now `A` is at `H` and `B` at `M`: the start with `A` and `B` exchanged.  So the states repeat.  No leader is ever
outside, and there is always a leader whose place or target has the height `3`, so no state is clean.

**Cause.**  The way out of a leader that starts inside crosses its base column, and there the break is forgotten (D1
has no memory); and each leader takes away the other one's `Ready` in turn.

A C++ search over schedules in which a leader outside ends the run found cycles of this kind.  The run was checked with
a second program for the rules before the proof.  This is evidence only; the proof does not use it.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## One *Look* in folded units, for the fourth revision -/

/-- With distinct abscissae, two colours and at least five robots, one of three rules applies. -/
theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) :=
  MobilityMatters.Survey.Separation.Shared.rule_cases_of hn hv h2 hx h (fun {_ _ _ _} => Iff.rfl)

/-- **The grid rules in folded units, heights from `0`**, for the fourth revision.  In a frame that is no level row
before rule C has ended and no complete break, the destination of robot `i` is the grid step for its view. -/
theorem step_units {w : SepWorld}
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  exact step_units_of (w := w) Step GridStep (by
    intro p col i O hv h2 hx σ D hD
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, hR⟩⟩
    · exact .inl ⟨hu, hL⟩
    · obtain ⟨α', c', hin', z, hz, hu⟩ := hG
      exact .inr (.inl ⟨α', c', hin', z, hz, hu⟩)
    · exact .inr (.inr ⟨hno, hR⟩)) gridStep_cell hn h2 hFr he hv hσ hun hB hD

namespace Dodge

/-! ## The columns

The names of `Spoil` in `Async/ThreeBreakRefuted.lean` for the same six columns.  They are repeated here because an
import of that file would make the import closure larger than 66 files. -/

/-- The abscissae in the plane: robots `2` and `3` lead and are `s` and `s'` outside their columns `-1/2`, `1/2`. -/
def spotX (s s' : ℝ) : Fin 6 → ℝ := ![-(5 / 2), -(3 / 2), -(1 / 2) - s, 1 / 2 + s', 3 / 2, 5 / 2]

/-- The same abscissae, folded. -/
def foldX (s s' : ℝ) : Fin 6 → ℝ := ![-(1 / 2), -(3 / 2), -(5 / 2) - s, 5 / 2 + s', 3 / 2, 1 / 2]

theorem half_six : half 6 = 5 / 2 := by unfold half; norm_num

theorem not_odd_six : ¬ Odd 6 := by decide

theorem base_six (b : ℝ) : Base 6 b ↔ b = 5 / 2 ∨ b = -(5 / 2) := by rw [base_even not_odd_six, half_six]

/-- The cell of every robot. -/
def cellOf : Fin 6 ≃ Fin 6 := ⟨![2, 1, 0, 5, 4, 3], ![2, 1, 0, 5, 4, 3], by decide, by decide⟩

theorem fold_near {u : ℝ} (h : |u| ≤ 1) : fold 6 u = u + Real.sign u * 2 := by
  unfold fold; rw [ite_eq_right not_odd_six, ite_eq_left h]; norm_num

theorem fold_mid {u : ℝ} (h : 1 < |u|) (h' : |u| < 3) : fold 6 u = Real.sign u * 3 - u := by
  unfold fold
  rw [ite_eq_right not_odd_six, ite_eq_right (not_le.2 h), ite_eq_left (by push_cast; linarith)]; norm_num

/-- The abscissae in the view in which a leader far outside stands on its base. -/
def baseX : Fin 6 → ℝ := ![-(1 / 2), -(3 / 2), -(5 / 2), 5 / 2, 3 / 2, 1 / 2]

/-- The four followers. -/
def IsFoll (j : Fin 6) : Prop := j ≠ 2 ∧ j ≠ 3

theorem baseX_foll {j : Fin 6} (hj : IsFoll j) : |baseX j| ≤ 3 / 2 ∧ OnCol 6 (baseX j) := by
  obtain ⟨h1, h3⟩ := hj
  fin_cases j
  · refine ⟨?_, 2, by norm_num, ?_⟩
    · show |(-(1 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]
    · rw [half_six]; show -(1 / 2 : ℝ) = _; norm_num
  · refine ⟨?_, 1, by norm_num, ?_⟩
    · show |(-(3 / 2) : ℝ)| ≤ _; norm_num [abs_of_pos]
    · rw [half_six]; show -(3 / 2 : ℝ) = _; norm_num
  · exact absurd rfl h1
  · exact absurd rfl h3
  · refine ⟨?_, 4, by norm_num, ?_⟩
    · show |(3 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]
    · rw [half_six]; show (3 / 2 : ℝ) = _; norm_num
  · refine ⟨?_, 3, by norm_num, ?_⟩
    · show |(1 / 2 : ℝ)| ≤ _; norm_num [abs_of_pos]
    · rw [half_six]; show (1 / 2 : ℝ) = _; norm_num

theorem foldX_foll {j : Fin 6} (hj : IsFoll j) (s s' : ℝ) : foldX s s' j = baseX j := by
  obtain ⟨h1, h3⟩ := hj
  fin_cases j <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h3

theorem inner_of {u : ℝ} (hu : |u| ≤ 3 / 2) : Inner 6 u := by
  intro b hb h
  have a := abs_le.1 hu
  rcases (base_six _).1 hb with rfl | rfl
  · rw [wide_half (by norm_num)] at h; linarith [h.1]
  · rw [wide_neg_half (by norm_num)] at h; linarith [h.1]

/-! ## The places

A leader is `s` outside its column; here `s ≤ 0`, so it is inside or on the column. -/

/-- The leader is in its cell. -/
def Ok (s : ℝ) : Prop := -(1 / 3) < s ∧ s ≤ 1 / 2

/-- The leader is on its base column or less than `1/6` inside: nearer than every signal point. -/
def In (s : ℝ) : Prop := -(1 / 6) < s ∧ s ≤ 0

theorem In.ok {s : ℝ} (h : In s) : Ok s := ⟨by linarith [h.1], by linarith [h.2]⟩
theorem in_zero : In 0 := ⟨by norm_num, le_rfl⟩
theorem in_eighth : In (-(1 / 8)) := ⟨by norm_num, by norm_num⟩

theorem lead_cases {j : Fin 6} (h : ¬ IsFoll j) : j = 2 ∨ j = 3 := by
  by_contra hc; exact h (not_or.1 hc)

variable {s s' : ℝ}

theorem spotX_mono (h : Ok s) (h' : Ok s') : StrictMono (spotX s s') := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  apply strictMono6
  · show -(5 / 2 : ℝ) < -(3 / 2); norm_num
  · show -(3 / 2 : ℝ) < -(1 / 2) - s; linarith
  · show -(1 / 2 : ℝ) - s < 1 / 2 + s'; linarith
  · show (1 / 2 : ℝ) + s' < 3 / 2; linarith
  · show (3 / 2 : ℝ) < 5 / 2; norm_num

theorem fold_l (h : Ok s) : fold 6 (-(1 / 2) - s) = -(5 / 2) - s := by
  obtain ⟨a, b⟩ := h
  rw [fold_near (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_neg (by linarith)]; ring

theorem fold_r (h : Ok s) : fold 6 (1 / 2 + s) = 5 / 2 + s := by
  obtain ⟨a, b⟩ := h
  rw [fold_near (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_pos (by linarith)]; ring

theorem fold_at (h : Ok s) (h' : Ok s') (j : Fin 6) : fold 6 (spotX s s' j) = foldX s s' j := by
  by_cases hj : IsFoll j
  · obtain ⟨h1, h3⟩ := hj
    fin_cases j
    · show fold 6 (-(5 / 2)) = -(1 / 2)
      rw [fold_mid (by rw [abs_neg, abs_of_pos] <;> norm_num) (by rw [abs_neg, abs_of_pos] <;> norm_num),
        Real.sign_of_neg (by norm_num)]; norm_num
    · show fold 6 (-(3 / 2)) = -(3 / 2)
      rw [fold_mid (by rw [abs_neg, abs_of_pos] <;> norm_num) (by rw [abs_neg, abs_of_pos] <;> norm_num),
        Real.sign_of_neg (by norm_num)]; norm_num
    · exact absurd rfl h1
    · exact absurd rfl h3
    · show fold 6 (3 / 2) = 3 / 2
      rw [fold_mid (by rw [abs_of_pos] <;> norm_num) (by rw [abs_of_pos] <;> norm_num),
        Real.sign_of_pos (by norm_num)]; norm_num
    · show fold 6 (5 / 2) = 1 / 2
      rw [fold_mid (by rw [abs_of_pos] <;> norm_num) (by rw [abs_of_pos] <;> norm_num),
        Real.sign_of_pos (by norm_num)]; norm_num
  · rcases lead_cases hj with rfl | rfl
    · exact fold_l h
    · exact fold_r h'

theorem wide_l (h : Ok s) : Wide (-(5 / 2) - s) (-(5 / 2)) := by
  obtain ⟨a, b⟩ := h
  rw [wide_neg_half (by norm_num)]; constructor <;> linarith

theorem wide_r (h : Ok s) : Wide (5 / 2 + s) (5 / 2) := by
  obtain ⟨a, b⟩ := h
  rw [wide_half (by norm_num)]; constructor <;> linarith

theorem cell_at (h : Ok s) (h' : Ok s') (j : Fin 6) : FCol 6 (cellOf j) (foldX s s' j) := by
  by_cases hj : IsFoll j
  · have col : ∀ (i : ℕ) (v : ℝ), v = i - 5 / 2 → v ≠ 5 / 2 → v ≠ -(5 / 2) → FCol 6 i v := by
      rintro i v e h1 h3
      refine .inr ⟨?_, by rw [half_six, e]⟩
      rw [half_six, ← e, base_six]
      rintro (e' | e')
      · exact h1 e'
      · exact h3 e'
    obtain ⟨h1, h3⟩ := hj
    fin_cases j
    · exact col 2 _ (by show -(1 / 2 : ℝ) = _; norm_num) (by show -(1 / 2 : ℝ) ≠ _; norm_num)
        (by show -(1 / 2 : ℝ) ≠ _; norm_num)
    · exact col 1 _ (by show -(3 / 2 : ℝ) = _; norm_num) (by show -(3 / 2 : ℝ) ≠ _; norm_num)
        (by show -(3 / 2 : ℝ) ≠ _; norm_num)
    · exact absurd rfl h1
    · exact absurd rfl h3
    · exact col 4 _ (by show (3 / 2 : ℝ) = _; norm_num) (by show (3 / 2 : ℝ) ≠ _; norm_num)
        (by show (3 / 2 : ℝ) ≠ _; norm_num)
    · exact col 3 _ (by show (1 / 2 : ℝ) = _; norm_num) (by show (1 / 2 : ℝ) ≠ _; norm_num)
        (by show (1 / 2 : ℝ) ≠ _; norm_num)
  · rcases lead_cases hj with rfl | rfl
    · refine .inl ?_
      have e : (((cellOf 2 : Fin 6) : ℕ) : ℝ) - half 6 = -(5 / 2) := by
        rw [half_six]; show ((0 : ℕ) : ℝ) - 5 / 2 = _; norm_num
      show Base 6 ((((cellOf 2 : Fin 6) : ℕ) : ℝ) - half 6) ∧
        Wide (-(5 / 2) - s) ((((cellOf 2 : Fin 6) : ℕ) : ℝ) - half 6)
      rw [e]
      exact ⟨(base_six _).2 (.inr rfl), wide_l h⟩
    · refine .inl ?_
      have e : (((cellOf 3 : Fin 6) : ℕ) : ℝ) - half 6 = 5 / 2 := by
        rw [half_six]; show ((5 : ℕ) : ℝ) - 5 / 2 = _; norm_num
      show Base 6 ((((cellOf 3 : Fin 6) : ℕ) : ℝ) - half 6) ∧
        Wide (5 / 2 + s') ((((cellOf 3 : Fin 6) : ℕ) : ℝ) - half 6)
      rw [e]
      exact ⟨(base_six _).2 (.inl rfl), wide_r h'⟩

theorem cell_pos (h : Ok s) (h' : Ok s') (y : Fin 6 → ℝ) (j : Fin 6) :
    FCol 6 (cellOf j) (fold 6 ((cexPos (spotX s s') y j 0 - 0) / 1)) := by
  rw [sub_zero, div_one]
  show FCol 6 _ (fold 6 (pt (spotX s s' j) (y j) 0))
  rw [pt_zero, fold_at h h']
  exact cell_at h h' j

theorem frame_at (h : Ok s) (h' : Ok s') (y : Fin 6 → ℝ) :
    IsFrame 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := by
  refine ⟨one_pos, fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (cellOf.symm ⟨i, hi⟩)), ?_⟩⟩
  have := cell_pos h h' y (cellOf.symm ⟨i, hi⟩)
  rwa [Equiv.apply_symm_apply] at this

theorem shape_at (h : Ok s) (h' : Ok s') (y : Fin 6 → ℝ) (j : Fin 6) :
    shape 6 1 0 (cexPos (spotX s s') y) j = (foldX s s' j, y j) := by
  show (fold 6 ((pt (spotX s s' j) (y j) 0 - 0) / 1), (pt (spotX s s' j) (y j) 1 - 0) / 1) = _
  rw [pt_zero, pt_one, sub_zero, div_one, sub_zero, div_one, fold_at h h']

/-! ## The heights and the world -/

/-- The height of the place `M` below `Ξ = 0`. -/
def dip : ℝ := √3 / 24

theorem three_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem three_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
theorem three_lt : √3 < 2 := by nlinarith [three_sq, three_pos]
theorem three_gt : 1 < √3 := by nlinarith [three_sq, three_pos]
theorem dip_pos : 0 < dip := div_pos three_pos (by norm_num)
theorem dip_sq : dip ^ 2 = 1 / 192 := by
  unfold dip; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The heights: the followers stay at `-3/2`, `0`, `0`, `-3/2`, the leaders are at `a` and `b`. -/
def ht (a b : ℝ) : Fin 6 → ℝ := ![-(3 / 2), 0, a, b, 0, -(3 / 2)]

/-- The pending targets of the leaders. -/
def pd (v w : Option P) : Fin 6 → Option P := ![none, none, v, w, none, none]

/-- The start: leader `2` at `M`, leader `3` at `H`. -/
def world : ColouredWorld := ⟨6, 2, col6, cexPos (spotX (-(1 / 8)) 0) (ht (-dip) 3)⟩

theorem world_wf : world.WellFormed :=
  ⟨by decide, cexPos_inj (spotX_mono in_eighth.ok in_zero.ok), by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def wd : SepWorld := ⟨world, world_wf⟩

theorem two_colours : ∃ i j : Fin 6, col6 i ≠ col6 j := by decide

/-- The event runs of the fourth revision on this world. -/
abbrev Run := SepERun (axesAt (1 / 8)) program wd.1 wd.junk

/-- The algorithm of these runs. -/
abbrev alg := progAlg (axesAt (1 / 8)) program 6 2 wd.junk

/-- The paths of these runs. -/
abbrev ways := colouredPaths (axesAt (1 / 8)) 6 2

/-! ## The states of the run -/

/-- No leader is outside, the followers are at their places, and a leader has a place or a target of height `3`. -/
def Calm (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  ∃ s s' a b, In s ∧ In s' ∧ x = spotX s s' ∧ y = ht a b ∧
    ∃ j, ¬ IsFoll j ∧ (y j = 3 ∨ ∃ c, t j = some (pt c 3))

/-- The same for a state of a run. -/
def Stray (s : CexState (1 / 8)) : Prop :=
  ∃ x y t, Calm x y t ∧ (∀ i, (s.conf i).1.1 = cexPos x y i) ∧ ∀ i z, t i = some z → s.phase i = .moving z

theorem Calm.stray {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Calm x y t) : Stray (stateOf (1 / 8) x y t) :=
  ⟨x, y, t, h, fun _ => rfl, fun i z hz => by show phaseOf _ (t i) = _; rw [hz]; rfl⟩

theorem Calm.aim {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Calm x y t) {i : Fin 6} (hi : t i = none)
    (q : P) : Calm x y (Function.update t i (some q)) := by
  obtain ⟨s, s', a, b, h1, h2, h3, h4, j, hj, h5⟩ := h
  refine ⟨s, s', a, b, h1, h2, h3, h4, j, hj, h5.imp_right fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  rw [Function.update_of_ne, hc]
  rintro rfl
  rw [hi] at hc; cases hc

/-- The state `s` occurs after `K` epochs; since then the robots of `L` have looked, and those of `M` have completed
the cycle.  Before, every state was `Stray`. -/
def Occ (K : ℕ) (L M : Finset (Fin 6)) (s : CexState (1 / 8)) : Prop :=
  ∃ r : Run, r.c₀ = startConf (axesAt (1 / 8)) world ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧ (∀ u < N, Stray (r.state u)) ∧
      (∀ i ∈ L, ∃ a, N0 ≤ a ∧ a < N ∧ r.Looks a i) ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occ.congr {K : ℕ} {L M : Finset (Fin 6)} {s s' : CexState (1 / 8)} (h : Occ K L M s) (e : s' = s) :
    Occ K L M s' := e ▸ h

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occ.epoch {K : ℕ} {L : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L Finset.univ s) :
    Occ (K + 1) ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3, hb, by simp,
    by simp⟩

/-- The run up to `N`, and then other events. -/
abbrev paste (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) : Run :=
  glue (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e a

theorem paste_keeps (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) :
    (∀ k ≤ N, (paste r N e a).state k = r.state k) ∧ (∀ k < N, (paste r N e a).ev k = r.ev k) :=
  ⟨glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e a,
    fun _ hk => ite_eq_left hk⟩

theorem paste_stray {r : Run} {N u : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} (hu : u ≤ N)
    (h : Stray (r.state u)) : Stray ((paste r N e a).state u) :=
  (congrArg Stray ((paste_keeps r N e a).1 u hu)).mpr h

/-- One more event. -/
theorem Occ.step {K : ℕ} {L M L' M' : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L M s)
    (hs : Stray s) (τ : ℝ) (e : Ev 6 P)
    (hL : ∀ i ∈ L', i ∈ L ∨ (e = .look i ∧ s.phase i = .idle))
    (hM : ∀ i ∈ M', i ∈ M ∨ (i ∈ L ∧ e = .arrive i ∧ ∃ y, s.phase i = .moving y)) :
    Occ K L' M' (s.run alg ways (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, h3, h4⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N (fun _ => e) (fun _ => stopAdv τ)
  have hN : (paste r N (fun _ => e) (fun _ => stopAdv τ)).ev N = e := ite_eq_right (lt_irrefl N)
  have look : ∀ {a i}, a < N → r.Looks a i → (paste r N (fun _ => e) (fun _ => stopAdv τ)).Looks a i := by
    intro a i ha hl; unfold ERun.Looks; rw [hev a ha, hst a ha.le]; exact hl
  have comp : ∀ {a i}, a < N → r.Completes a i →
      (paste r N (fun _ => e) (fun _ => stopAdv τ)).Completes a i := by
    intro a i ha hl; unfold ERun.Completes; rw [hev a ha, hst a ha.le]; exact hl
  refine ⟨paste r N (fun _ => e) (fun _ => stopAdv τ), h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ, N0, N + 1, epochs_congr hev hst h2 h1, by omega,
    glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e (stopAdv τ),
    fun u hu => paste_stray (by omega) ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_ge u N with hu' | hu'
    · exact hb u hu'
    · obtain rfl : u = N := by omega
      exact hs
  · rcases hL i hi with hi | ⟨he, hp⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, a1, by omega, look a2 a3⟩
    · exact ⟨N, h2, by omega, hN.trans he, by rw [hst N le_rfl]; exact hp⟩
  · rcases hM i hi with hi | ⟨hi, he, hp⟩
    · obtain ⟨a, b, a1, a2, a3, a4, a5⟩ := h4 i hi
      exact ⟨a, b, a1, a2, by omega, look (by omega) a4, comp a3 a5⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, N, a1, a2.le, by omega, look a2 a3, hN.trans he, by rw [hst N le_rfl]; exact hp⟩

/-- A state that occurs, occurs in an admitted run. -/
theorem Occ.admitted {K : ℕ} {L M : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L M s) (hs : Stray s) :
    ∃ r : Run, EAdmitted (axesAt (1 / 8)) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧
      (∀ u ≤ N, Stray (r.state u)) ∧ r.state N = s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, -, -⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N tailEv (fun _ => stopAdv 1)
  refine ⟨paste r N tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 1⟩, N, epochs_mono h2 (epochs_congr hev hst h2 h1),
    fun u hu => paste_stray hu ?_, hst N le_rfl⟩
  rcases Nat.lt_or_ge u N with hu' | hu'
  · exact hb u hu'
  · obtain rfl : u = N := by omega
    exact hs

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Go (K : ℕ) (L M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occ K L M (stateOf (1 / 8) x y t)

theorem Go.start : Go 0 ∅ ∅ (spotX (-(1 / 8)) 0) (ht (-dip) 3) (pd none none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 8)) program world wd.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, fun u hu => absurd hu (Nat.not_lt_zero u), by simp,
    by simp⟩
  have e : pd none none = fun _ => none := by funext j; fin_cases j <;> rfl
  rw [e]
  show (⟨r.c₀, fun _ => .idle⟩ : CexState (1 / 8)) = _
  rw [hr.1]
  rfl

section moves

variable {K : ℕ} {L M L' M' : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- *Look* and *Compute*; the move ends at `q`, the destination or a stop on the way. -/
theorem Go.look (h : Go K L M x y t) (hc : Calm x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Go K (insert i L) M x y t' := by
  subst ht
  have hp : (stateOf (1 / 8) x y t).phase i = .idle := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e0 := run_look (alg := alg) (paths := ways) (stateOf (1 / 8) x y t) (stopAdv τ) i hp
  have h1 := Occ.step (L' := insert i L) (M' := M) h hc.stray τ (.look i) (fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact .inr ⟨rfl, hp⟩
    · exact .inl hj) (fun j hj => .inl hj)
  have hs' : Stray ((stateOf (1 / 8) x y t).run alg ways (stopAdv τ) (.look i)) := by
    refine (congrArg Stray e0).mpr ⟨x, y, t, hc, fun _ => rfl, fun j z hj => ?_⟩
    have hne : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
    refine (Function.update_of_ne hne _ _).trans ?_
    show phaseOf _ (t j) = _
    rw [hj]; rfl
  have h3 := h1.step (L' := insert i L) (M' := M) hs' τ (.compute i) (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_look_compute (alg := alg) (paths := ways) _ (stopAdv τ) (stopAdv τ) i hp
  refine h3.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseOf _ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf _ (Function.update t i (some q) j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot ends its *Move*. -/
theorem Go.arrive (h : Go K L M x y t) (hc : Calm x y t) (i : Fin 6) (a b : ℝ)
    (hi : t i = some (pt a b)) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) (hM : M' = if i ∈ L then insert i M else M) :
    Go K L M' x' y' t' := by
  subst hx hy ht hM
  have hp : (stateOf (1 / 8) x y t).phase i = .moving (pt a b) := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := if i ∈ L then insert i M else M) h hc.stray 1 (.arrive i)
    (fun j hj => .inl hj) (fun j hj => by
      split_ifs at hj with hL
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact .inr ⟨hL, rfl, _, hp⟩
        · exact .inl hj
      · exact .inl hj)
  have e := run_arrive (alg := alg) (paths := ways) _ (stopAdv 1) i (pt a b) hp
  refine h3.congr ((EState.ext' (conf_update _ x y t i a b) (update_ext ?_ fun j hj => ?_)).trans e.symm)
  · show phaseOf _ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf _ (Function.update t i none j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A complete cycle of a robot that stays. -/
theorem Go.stay (h : Go K L M x y t) (hc : Calm x y t) (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = cexPos x y i) :
    Go K (insert i L) (insert i M) x y t := by
  have h1 := h.look hc i hi 1 hD (.inl ⟨rfl, rfl⟩) rfl
  refine h1.arrive (hc.aim hi _) i (x i) (y i) (Function.update_self ..) (Function.update_eq_self ..).symm
    (Function.update_eq_self ..).symm (t' := t) ?_ (ite_eq_left (Finset.mem_insert_self i L)).symm
  rw [Function.update_idem, ← hi, Function.update_eq_self]

end moves

/-! ## What a robot sees: no signal, no reading, the service under the height of robot `1` -/

theorem card_two : (Finset.univ : Finset (Fin 2)).card = 2 := by simp

theorem rk0 : rk (Finset.univ : Finset (Fin 2)) 0 = 1 := by unfold rk; decide

/-- **A signal point is at least `1/6` off the base column.** -/
theorem signal_far {Q : GridView 2} {b Ξ : ℝ} {l T : ℝ × ℝ} {k : ℕ} (hb : Base 6 b)
    (hT : OnCol 6 T.1) (h : Signals 6 Finset.univ Q b l Ξ T k) : 1 / 6 ≤ |l.1 - b| := by
  obtain ⟨e, h1, h3, ho, hf, -⟩ := h
  rw [card_two] at e h3
  obtain ⟨i, σ, hi, hin, hσ, eT⟩ := col_offset hb hT ho hf
  rw [eT, sig_eval 6 2 b Ξ k hi hσ] at e
  have hc : 1 / 2 ≤ Real.cos (theta 6 2 i k) := by
    rw [← Real.cos_pi_div_three]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hi2 : (i : ℝ) ≤ 2 := by exact_mod_cast (by omega : i ≤ 2)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast h3
    have e1 : theta 6 2 i k = (((i : ℝ) - 1) * 2 + k) * (Real.pi / 12) := by
      unfold theta; push_cast; norm_num
    have hp : 0 < Real.pi / 12 := by positivity
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ (by linarith [Real.pi_pos]) ?_
    · rw [e1]; exact mul_nonneg (by linarith) hp.le
    · rw [e1]
      calc _ ≤ 4 * (Real.pi / 12) := mul_le_mul_of_nonneg_right (by linarith) hp.le
        _ = Real.pi / 3 := by ring
  have e2 : l.1 - b = σ * (Real.cos (theta 6 2 i k) / 3) := by rw [e]; ring
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e2, abs_mul, hσ1, one_mul, abs_of_nonneg (by linarith)]; linarith

/-- The view of a leader at the height `z`, on the side `ε`; it is `s` outside its base, the other leader is `s'`
outside, at the height `z'`. -/
structure View (ε s s' z z' : ℝ) (Q : GridView 2) : Prop where
  side : ε = 1 ∨ ε = -1
  hs : In s
  hs' : In s'
  mem : ∀ q, q ∈ Q ↔ q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∨ q = ((ε * (3 / 2), 0 - z), 1) ∨
    q = ((ε * (1 / 2), -(3 / 2) - z), 0) ∨ q = ((-(ε * (3 / 2)), 0 - z), 1) ∨ q = ((-(ε * (1 / 2)), -(3 / 2) - z), 0)

namespace View

variable {ε z z' : ℝ} {Q : GridView 2} {t : ℝ × ℝ}

theorem abs_side (V : View ε s s' z z' Q) (x : ℝ) : |ε * x| = |x| := by
  rcases V.side with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

theorem hb (V : View ε s s' z z' Q) : Base 6 (ε * (5 / 2)) := by
  rw [base_six]; rcases V.side with rfl | rfl
  · left; norm_num
  · right; norm_num

theorem hb' (V : View ε s s' z z' Q) : Base 6 (-(ε * (5 / 2))) := by
  rw [base_six]; rcases V.side with rfl | rfl
  · right; norm_num
  · left; norm_num

theorem sgn (V : View ε s s' z z' Q) : Real.sign (ε * (5 / 2)) = ε ∧ ε * (5 / 2) ≠ 0 := by
  rcases V.side with rfl | rfl
  · exact ⟨Real.sign_of_pos (by norm_num), by norm_num⟩
  · exact ⟨Real.sign_of_neg (by norm_num), by norm_num⟩

theorem sgn' (V : View ε s s' z z' Q) : Real.sign (-(ε * (5 / 2))) = -ε := by
  rcases V.side with rfl | rfl
  · exact Real.sign_of_neg (by norm_num)
  · rw [Real.sign_of_pos (by norm_num)]; norm_num

theorem sq_side (V : View ε s s' z z' Q) : ε * ε = 1 := by rcases V.side with rfl | rfl <;> norm_num

theorem inner3 (V : View ε s s' z z' Q) : Inner 6 (ε * (3 / 2)) ∧ Inner 6 (-(ε * (3 / 2))) := by
  constructor <;> refine inner_of ?_ <;> (try rw [abs_neg]) <;> rw [V.abs_side] <;> norm_num [abs_of_pos]

theorem inner1 (V : View ε s s' z z' Q) : Inner 6 (ε * (1 / 2)) ∧ Inner 6 (-(ε * (1 / 2))) := by
  constructor <;> refine inner_of ?_ <;> (try rw [abs_neg]) <;> rw [V.abs_side] <;> norm_num [abs_of_pos]

theorem near' (V : View ε s s' z z' Q) : Near (-(ε * (5 / 2)) - ε * s') (-(ε * (5 / 2))) := by
  unfold Near
  rw [sub_sub_cancel_left, abs_neg, V.abs_side, abs_lt]
  constructor <;> linarith [V.hs'.1, V.hs'.2]

theorem near (V : View ε s s' z z' Q) : Near (ε * (5 / 2) + ε * s) (ε * (5 / 2)) := by
  unfold Near
  rw [add_sub_cancel_left, V.abs_side, abs_lt]
  constructor <;> linarith [V.hs.1, V.hs.2]

/-- The other leader, or a follower at one of the two heights. -/
theorem cases (V : View ε s s' z z' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) :
    q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∨ (Inner 6 q.1.1 ∧ OnCol 6 q.1.1 ∧
      ((q.1.2 = 0 - z ∧ q.2 = 1) ∨ (q.1.2 = -(3 / 2) - z ∧ q.2 = 0))) := by
  have on : ∀ {v : ℝ}, (v = 3 / 2 ∨ v = -(3 / 2) ∨ v = 1 / 2 ∨ v = -(1 / 2)) → OnCol 6 v := by
    rintro v (rfl | rfl | rfl | rfl)
    · exact ⟨4, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨1, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨3, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨2, by norm_num, by rw [half_six]; norm_num⟩
  have h := V.side
  rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨V.inner3.1, on (by rcases h with rfl | rfl <;> norm_num), .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨V.inner1.1, on (by rcases h with rfl | rfl <;> norm_num), .inr ⟨rfl, rfl⟩⟩
  · exact .inr ⟨V.inner3.2, on (by rcases h with rfl | rfl <;> norm_num), .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨V.inner1.2, on (by rcases h with rfl | rfl <;> norm_num), .inr ⟨rfl, rfl⟩⟩

theorem mem' (V : View ε s s' z z' Q) : (((-(ε * (5 / 2)) - ε * s', z' - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inl rfl)
theorem mem3 (V : View ε s s' z z' Q) : (((ε * (3 / 2), 0 - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inr (.inl rfl))
theorem mem1 (V : View ε s s' z z' Q) : (((ε * (1 / 2), -(3 / 2) - z), 0) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inr (.inr (.inl rfl)))

/-- A follower of the view, by its height and colour. -/
theorem foll (V : View ε s s' z z' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) (hf : Foll 6 q.1.1) :
    OnCol 6 q.1.1 ∧ ((q.1.2 = 0 - z ∧ q.2 = 1) ∨ (q.1.2 = -(3 / 2) - z ∧ q.2 = 0)) := by
  rcases V.cases hq with rfl | ⟨-, h⟩
  · exact absurd V.near' (hf _ V.hb')
  · exact h

/-- A leader of the view is the other leader. -/
theorem lead (V : View ε s s' z z' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) {b : ℝ} (hb : Base 6 b)
    (hw : Wide q.1.1 b) : q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∧ b = -(ε * (5 / 2)) := by
  rcases V.cases hq with rfl | ⟨h, -⟩
  · exact ⟨rfl, wide_unique (by norm_num) hb V.hb' hw (wide_of_near V.near')⟩
  · exact absurd hw (h b hb)

theorem tidy (V : View ε s s' z z' Q) : tidy 6 Q = Q := by
  refine tidy_eq fun q hq b hb hw => ?_
  obtain ⟨rfl, rfl⟩ := V.lead hq hb hw
  exact V.near'

theorem no_live (V : View ε s s' z z' Q) (Ξ : ℝ) :
    ¬ Two.Live 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s, 0) Ξ := by
  rintro ⟨q, hq, k, hS, -⟩
  have h := signal_far V.hb (V.foll hq hS.2.2.2.2.1).1 hS
  simp only [add_sub_cancel_left] at h
  rw [V.abs_side, abs_of_nonpos V.hs.2] at h
  linarith [V.hs.1]

theorem no_other (V : View ε s s' z z' Q) (Ξ : ℝ) : ¬ OtherLive 6 Finset.univ Q (ε * (5 / 2)) Ξ := by
  rintro ⟨b, hb, -, l, hl, hn, q, hq, k, hS, -⟩
  obtain ⟨rfl, rfl⟩ := V.lead hl hb (wide_of_near hn)
  have h := signal_far hb (V.foll hq hS.2.2.2.2.1).1 hS
  simp only [sub_sub_cancel_left] at h
  rw [abs_neg, V.abs_side, abs_of_nonpos V.hs'.2] at h
  linarith [V.hs'.1]

theorem not_out (V : View ε s s' z z' Q) : ¬ Outside (ε * (5 / 2)) (ε * (5 / 2) + ε * s) := by
  unfold Outside
  rw [ite_eq_right V.sgn.2, V.sgn.1, add_sub_cancel_left, ← mul_assoc, V.sq_side, one_mul]
  exact not_lt.2 V.hs.2

theorem no_break (V : View ε s s' z z' Q) : ¬ Breaks 6 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) := by
  rintro (h | ⟨l, hl, b, hb, -, hw, ho⟩)
  · exact V.not_out h
  · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
    unfold Outside at ho
    rw [ite_eq_right (neg_ne_zero.2 V.sgn.2), V.sgn'] at ho
    simp only [sub_sub_cancel_left] at ho
    have : -ε * -(ε * s') = s' := by
      calc _ = ε * ε * s' := by ring
        _ = s' := by rw [V.sq_side, one_mul]
    rw [this] at ho
    linarith [V.hs'.2]

theorem no_reading (V : View ε s s' z z' Q) (Ξ : ℝ) : ¬ Reading 6 Finset.univ Q Ξ := by
  rintro ⟨⟨⟨-, h, -⟩, -⟩, -⟩
  have h3 := abs_le.1 (h _ V.mem3 V.inner3.1.foll).1
  have h1 := abs_le.1 (h _ V.mem1 V.inner1.1.foll).1
  unfold off row at h3 h1
  simp only [rk1', rk0] at h3 h1
  push_cast at h3 h1
  linarith [h3.1, h1.2, h3.2, h1.1]

theorem good (V : View ε s s' z z' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) (hf : Foll 6 q.1.1) :
    Good Finset.univ (0 - z) q := by
  rcases (V.foll hq hf).2 with ⟨e, -⟩ | ⟨e, c⟩
  · exact .inl e
  · refine .inr ?_
    unfold Right row
    rw [e, c, rk0]; push_cast; ring

theorem not_right (_ : View ε s s' z z' Q) : ¬ Right Finset.univ (0 - z) (((ε * (3 / 2), 0 - z), 1) : (ℝ × ℝ) × Fin 2) := by
  intro h
  unfold Right row at h
  simp only [rk1'] at h
  push_cast at h; linarith

theorem servable (V : View ε s s' z z' Q) : Servable 6 Finset.univ Q (0 - z) :=
  ⟨fun _ hq hf => V.good hq hf, _, V.mem3, V.inner3.1.foll, V.not_right⟩

theorem serve_at (V : View ε s s' z z' Q) {Ξ : ℝ} (h : Servable 6 Finset.univ Q Ξ) : Ξ = 0 - z := by
  have h3 := h.1 _ V.mem3 V.inner3.1.foll
  have h1 := h.1 _ V.mem1 V.inner1.1.foll
  unfold Good Right row at h3 h1
  simp only [rk1', rk0] at h3 h1
  push_cast at h3 h1
  rcases h3 with e | e <;> rcases h1 with e' | e' <;> linarith

/-- **What a leader does in these states**: the service, or home on the base column, or a break. -/
theorem step (V : View ε s s' z z' Q) (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) :
    Sel (Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z))
      (SignalStep 1 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z) t)
      (Sel (ε * (5 / 2) + ε * s = ε * (5 / 2)) (t = (ε * (5 / 2), 0 - z))
        (BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t)) := by
  have hw := wide_of_near V.near
  rcases hg with ⟨h, -⟩ | ⟨-, b, hb, hw', h⟩
  · exact absurd hw (h _ V.hb)
  obtain rfl := wide_unique (by norm_num) hb V.hb hw' hw
  unfold LeaderStep at h
  rw [V.tidy, card_two] at h
  rcases h with ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨⟨Ξ, h, -⟩, -⟩ | ⟨-, ⟨-, Ξ, hS, h⟩ | ⟨h, -⟩⟩⟩⟩⟩
  · exact absurd h (V.no_live Ξ)
  · exact absurd h V.no_break
  · exact absurd h (V.no_other Ξ)
  · exact absurd h (V.no_reading Ξ)
  · obtain rfl := V.serve_at hS
    exact h
  · exact absurd ⟨fun ⟨Ξ, h⟩ => V.no_reading Ξ h, _, V.servable⟩ h

/-- The break from inside: up to the height `3`, then out. -/
theorem breaks (V : View ε s s' z z' Q)
    (h : BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t) :
    ((ε * (5 / 2) + ε * s ≠ ε * (5 / 2) ∧ z < 3) ∧ t = (ε * (5 / 2) + ε * s, 3 - z)) ∨
      (¬ (ε * (5 / 2) + ε * s ≠ ε * (5 / 2) ∧ z < 3) ∧ t = (ε * (5 / 2) + ε * (2 / 5), 0)) := by
  obtain ⟨v, ⟨⟨q, hq, hf, e⟩, hv⟩, h⟩ := h
  rw [V.tidy] at hq hv
  have h3 := hv _ V.mem3 V.inner3.1.foll
  simp only at h3
  have ev : v = 0 - z := by rcases (V.foll hq hf).2 with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith
  subst ev
  have eo : outward 1 (ε * (5 / 2)) (ε * (5 / 2) + ε * s) = ε := by
    unfold outward; rw [ite_eq_right V.sgn.2, V.sgn.1]
  have e3 : (0 - z + ((2 : ℕ) : ℝ) + 1) = 3 - z := by push_cast; ring
  unfold BreakAt at h
  rw [eo, e3, sub_pos] at h
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd V.not_out h

end View

/-- The four steps of a leader at `s`, `z`, when the other one is at `s'`, `z'`: to `r` outside, height `h`. -/
inductive Goes (s z s' z' : ℝ) : ℝ → ℝ → Prop
  | climb : s < 0 → z < 3 → 0 < z' → Goes s z s' z' s 3
  | drop : s = 0 → 0 < z → Goes s z s' z' 0 0
  | signal : s = 0 → z = 0 → s' = -(1 / 8) → z' = -dip → Goes s z s' z' (-(√3 / 6)) (-(1 / 6))
  | leave : s < 0 → z = 3 → Goes s z s' z' (2 / 5) 3

theorem Goes.ok {z z' r h : ℝ} (hs : In s) (g : Goes s z s' z' r h) : Ok r := by
  cases g
  · exact hs.ok
  · exact in_zero.ok
  · exact ⟨by linarith [three_lt], by linarith [three_pos]⟩
  · exact ⟨by norm_num, by norm_num⟩

theorem View.goes {ε z z' r h : ℝ} {Q : GridView 2} {t : ℝ × ℝ} (V : View ε s s' z z' Q) (g : Goes s z s' z' r h)
    (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) : t = (ε * (5 / 2) + ε * r, h - z) := by
  have hε : ε ≠ 0 := by rcases V.side with rfl | rfl <;> norm_num
  have off_ : s < 0 → ε * (5 / 2) + ε * s ≠ ε * (5 / 2) := fun h0 e =>
    mul_ne_zero hε h0.ne (by linarith)
  have high : 0 < z → ¬ Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z) := fun h0 hR => by
    have : (0 : ℝ) ≤ 0 - z := hR.1.2.1
    linarith
  have hne : -(ε * (5 / 2)) ≠ ε * (5 / 2) := fun e => mul_ne_zero hε (by norm_num : (5 / 2 : ℝ) ≠ 0) (by linarith)
  have h := V.step hg
  cases g with
  | climb h1 h2 h3 =>
    rcases h with ⟨hR, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, h⟩⟩
    · exfalso
      have : z' - z ≤ 0 - z := (hR.2 _ V.hb' hne _ V.mem' (wide_of_near V.near')).2.1
      linarith
    · exact absurd e (off_ h1)
    · rcases V.breaks h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ⟨off_ h1, h2⟩ h
  | drop h1 h2 =>
    subst h1
    rcases h with ⟨hR, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hR (high h2)
    · rw [h, mul_zero, add_zero]
    · exact absurd (by rw [mul_zero, add_zero]) h
  | leave h1 h2 =>
    rcases h with ⟨hR, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, h⟩⟩
    · exact absurd hR (high (by linarith))
    · exact absurd e (off_ h1)
    · rcases V.breaks h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h.2 (by linarith)
      · rw [h, h2, sub_self]
  | signal h1 h2 h3 h4 =>
    subst h1 h2 h3 h4
    rw [mul_zero, add_zero] at h
    have hR : Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2)) (0 - 0) := by
      refine ⟨⟨fun q hq hf _ => ?_, by norm_num, by norm_num, fun _ => by norm_num⟩, fun b hb hb1 l hl hw => ?_⟩
      · rw [V.tidy] at hq; exact V.good hq hf
      · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
        refine ⟨fun q hq hf _ => ?_, ?_, ?_, fun e => ?_⟩
        · rw [V.tidy] at hq; exact V.good hq hf
        · show -dip - 0 ≤ 0 - 0
          linarith [dip_pos]
        · show |-(ε * (5 / 2)) - ε * -(1 / 8) - -(ε * (5 / 2))| ^ 2 + (-dip - 0 - (0 - 0)) ^ 2 ≤ _
          have e1 : (-(ε * (5 / 2)) - ε * -(1 / 8) - -(ε * (5 / 2))) = ε * (1 / 8) := by ring
          have e2 : (-dip - 0 - (0 - 0)) ^ 2 = dip ^ 2 := by ring
          rw [e1, V.abs_side, e2, dip_sq, abs_of_pos (by norm_num)]; norm_num
        · exfalso
          have e : -(ε * (5 / 2)) - ε * -(1 / 8) = -(ε * (5 / 2)) := e
          exact mul_ne_zero hε (by norm_num : (1 / 8 : ℝ) ≠ 0) (by linarith)
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    swap
    · exact absurd hR h
    have hT : Todo 6 Finset.univ (ε * (5 / 2)) (0 - 0) (((ε * (3 / 2), 0 - 0), 1) : (ℝ × ℝ) × Fin 2) :=
      ⟨V.inner3.1.foll, by unfold Own; nlinarith [V.sq_side], V.not_right⟩
    rcases h with ⟨-, ⟨-, q, hq, ⟨hf, ho, hr⟩, -, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
    · have eq : q = ((ε * (3 / 2), 0 - 0), 1) := by
        unfold Own at ho
        rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
        · exact absurd V.near' (hf _ V.hb')
        · rfl
        · refine absurd ?_ hr
          unfold Right row; simp only [rk0]; push_cast; norm_num
        · exfalso; simp only at ho; nlinarith [V.sq_side]
        · exfalso; simp only at ho; nlinarith [V.sq_side]
      subst eq
      have hσ : -ε = 1 ∨ -ε = -1 := by rcases V.side with rfl | rfl <;> norm_num
      have h := sig_eval 6 2 (ε * (5 / 2)) (0 - 0) (i := 1) 2 le_rfl hσ
      have e : theta 6 2 1 2 = Real.pi / 6 := by unfold theta; push_cast; ring
      rw [e, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
      unfold sigOf
      rw [card_two]
      simp only [rk1']
      rw [show ε * (3 / 2) = ε * (5 / 2) + -ε * ((1 : ℕ) : ℝ) by push_cast; ring, h]
      refine Prod.ext ?_ ?_
      · show _ + -ε * (√3 / 2 / 3) = _ + ε * -(√3 / 6); ring
      · show (0 - 0 - 1 / 2 / 3 : ℝ) = -(1 / 6) - 0; norm_num
    · exact absurd ⟨_, V.mem3, hT⟩ h
    · exact absurd ⟨rfl, by norm_num⟩ h

/-! ## The destinations in the plane -/

theorem pal6 : palette col6 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun c => Finset.mem_image.2 ?_
  fin_cases c
  · exact ⟨0, Finset.mem_univ _, rfl⟩
  · exact ⟨1, Finset.mem_univ _, rfl⟩

/-- The destination of robot `i`, if every grid step of its view goes to the folded point of `(r, h)`. -/
theorem dest_of (hs : In s) (hs' : In s') (a b : ℝ) (i : Fin 6) {r h : ℝ} (hc : FCol 6 (cellOf i) (fold 6 r))
    (H : ∀ Q t, Sight (fun j => (foldX s s' j, ht a b j - ht a b i)) col6 i Q →
      GridStep 1 6 Finset.univ Q (foldX s s' i) t → t = (fold 6 r, h - ht a b i)) :
    worldDest 1 (cexPos (spotX s s') (ht a b) i) (sees (spotX s s') (ht a b) i) = pt r h := by
  have hinj : Function.Injective (cexPos (spotX s s') (ht a b)) := cexPos_inj (spotX_mono hs.ok hs'.ok)
  have hv : Two.ViewOf (cexPos (spotX s s') (ht a b)) col6 i (sees (spotX s s') (ht a b) i) :=
    Two.viewOf hinj wd.2.2.2 i
  have hD : Step 1 (cexPos (spotX s s') (ht a b) i) (sees (spotX s s') (ht a b) i)
      (worldDest 1 (cexPos (spotX s s') (ht a b) i) (sees (spotX s s') (ht a b) i)) :=
    worldDest_spec (.inl rfl) (scene_of_world wd.2 hinj i)
  generalize worldDest 1 (cexPos (spotX s s') (ht a b) i) (sees (spotX s s') (ht a b) i) = D at hD
  have hF := frame_at hs.ok hs'.ok (ht a b)
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') (ht a b))) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (-(5 / 2)) ((base_six _).2 (.inr rfl)) (by
      rw [sub_zero, div_one]
      show Wide (fold 6 (pt (-(1 / 2) - s) (ht a b 2) 0)) _
      rw [pt_zero, fold_l hs.ok]; exact wide_l hs.ok)).1
    rw [sub_zero, div_one] at h1
    change |fold 6 (pt (-(1 / 2) - s) (ht a b 2) 0) - _| = _ at h1
    rw [pt_zero, fold_l hs.ok, show -(5 / 2) - s - -(5 / 2) = -s by ring, abs_neg, abs_of_nonpos hs.2] at h1
    linarith [hs.1]
  have hun : ¬ Two.Uneven 6 (cexPos (spotX s s') (ht a b)) := fun hu => by
    have := hu.1 0 1
    simp only [cexPos, pt_one] at this
    change (-(3 / 2) : ℝ) = 0 at this
    norm_num at this
  obtain ⟨Q, t, hQ, hg, e, hcD⟩ := step_units (w := wd) (α := 1) (c := 0) (e := cellOf) (i := i) (by decide)
    two_colours (framed_of_vert (by decide) hF fun _ => rfl) (cell_pos hs.ok hs'.ok (ht a b)) hv (.inl rfl) hun
    hbr hD
  have ex := shape_at hs.ok hs'.ok (ht a b)
  have hQ' : Sight (fun j => (foldX s s' j, ht a b j - ht a b i)) col6 i Q := by
    have : lower (shape 6 1 0 (cexPos (spotX s s') (ht a b)) i).2 (shape 6 1 0 (cexPos (spotX s s') (ht a b))) =
        fun j => (foldX s s' j, ht a b j - ht a b i) := by
      funext j; unfold lower; rw [ex, ex]
    rw [← this]; exact hQ
  have hg' : GridStep 1 6 Finset.univ Q (foldX s s' i) t := by
    have e1 : (shape 6 1 0 (cexPos (spotX s s') (ht a b)) i).1 = foldX s s' i := by rw [ex]
    have hg : GridStep (m := 2) 1 6 (palette col6) Q (shape 6 1 0 (cexPos (spotX s s') (ht a b)) i).1 t := hg
    rw [pal6, e1] at hg; exact hg
  rw [H Q t hQ' hg'] at e
  have e0 : fold 6 ((D 0 - 0) / 1) = fold 6 r := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX s s' i) (ht a b i) 1) / 1 = h - ht a b i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have hcD' : FCol 6 (cellOf i) (fold 6 (D 0)) := by rw [e0]; exact hc
  refine eq_pt ?_ (by linarith)
  rw [← unfold_fold (by norm_num) (cellOf i).isLt hcD', e0, unfold_fold (by norm_num) (cellOf i).isLt hc]

variable {a b : ℝ}

theorem view_2 (hs : In s) (hs' : In s') {Q : GridView 2}
    (hQ : Sight (fun j => (foldX s s' j, ht a b j - a)) col6 2 Q) : View (-1) s s' a b Q := by
  have e0 : (((foldX s s' 0, ht a b 0 - a), col6 0) : (ℝ × ℝ) × Fin 2) = ((-1 * (1 / 2), -(3 / 2) - a), 0) :=
    Prod.ext (Prod.ext (by show -(1 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e1 : (((foldX s s' 1, ht a b 1 - a), col6 1) : (ℝ × ℝ) × Fin 2) = ((-1 * (3 / 2), 0 - a), 1) :=
    Prod.ext (Prod.ext (by show -(3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e3 : (((foldX s s' 3, ht a b 3 - a), col6 3) : (ℝ × ℝ) × Fin 2) =
      ((-(-1 * (5 / 2)) - -1 * s', b - a), 1) :=
    Prod.ext (Prod.ext (by show 5 / 2 + s' = _; ring) rfl) rfl
  have e4 : (((foldX s s' 4, ht a b 4 - a), col6 4) : (ℝ × ℝ) × Fin 2) = ((-(-1 * (3 / 2)), 0 - a), 1) :=
    Prod.ext (Prod.ext (by show (3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e5 : (((foldX s s' 5, ht a b 5 - a), col6 5) : (ℝ × ℝ) × Fin 2) = ((-(-1 * (1 / 2)), -(3 / 2) - a), 0) :=
    Prod.ext (Prod.ext (by show (1 / 2 : ℝ) = _; norm_num) rfl) rfl
  refine ⟨.inr rfl, hs, hs', fun q => (hQ q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact .inr (.inr (.inl e0))
    · exact .inr (.inl e1)
    · exact absurd rfl hj
    · exact .inl e3
    · exact .inr (.inr (.inr (.inl e4)))
    · exact .inr (.inr (.inr (.inr e5)))
  · rintro (h | h | h | h | h)
    · exact ⟨3, by decide, h.trans e3.symm⟩
    · exact ⟨1, by decide, h.trans e1.symm⟩
    · exact ⟨0, by decide, h.trans e0.symm⟩
    · exact ⟨4, by decide, h.trans e4.symm⟩
    · exact ⟨5, by decide, h.trans e5.symm⟩

theorem view_3 (hs : In s) (hs' : In s') {Q : GridView 2}
    (hQ : Sight (fun j => (foldX s s' j, ht a b j - b)) col6 3 Q) : View 1 s' s b a Q := by
  have e0 : (((foldX s s' 0, ht a b 0 - b), col6 0) : (ℝ × ℝ) × Fin 2) = ((-(1 * (1 / 2)), -(3 / 2) - b), 0) :=
    Prod.ext (Prod.ext (by show -(1 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e1 : (((foldX s s' 1, ht a b 1 - b), col6 1) : (ℝ × ℝ) × Fin 2) = ((-(1 * (3 / 2)), 0 - b), 1) :=
    Prod.ext (Prod.ext (by show -(3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e2 : (((foldX s s' 2, ht a b 2 - b), col6 2) : (ℝ × ℝ) × Fin 2) =
      ((-(1 * (5 / 2)) - 1 * s, a - b), 1) :=
    Prod.ext (Prod.ext (by show -(5 / 2) - s = _; ring) rfl) rfl
  have e4 : (((foldX s s' 4, ht a b 4 - b), col6 4) : (ℝ × ℝ) × Fin 2) = ((1 * (3 / 2), 0 - b), 1) :=
    Prod.ext (Prod.ext (by show (3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e5 : (((foldX s s' 5, ht a b 5 - b), col6 5) : (ℝ × ℝ) × Fin 2) = ((1 * (1 / 2), -(3 / 2) - b), 0) :=
    Prod.ext (Prod.ext (by show (1 / 2 : ℝ) = _; norm_num) rfl) rfl
  refine ⟨.inl rfl, hs', hs, fun q => (hQ q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact .inr (.inr (.inr (.inr e0)))
    · exact .inr (.inr (.inr (.inl e1)))
    · exact .inl e2
    · exact absurd rfl hj
    · exact .inr (.inl e4)
    · exact .inr (.inr (.inl e5))
  · rintro (h | h | h | h | h)
    · exact ⟨2, by decide, h.trans e2.symm⟩
    · exact ⟨4, by decide, h.trans e4.symm⟩
    · exact ⟨5, by decide, h.trans e5.symm⟩
    · exact ⟨1, by decide, h.trans e1.symm⟩
    · exact ⟨0, by decide, h.trans e0.symm⟩

/-- Leader `2` looks. -/
theorem dest_2 (hs : In s) (hs' : In s') {r h : ℝ} (g : Goes s a s' b r h) :
    worldDest 1 (cexPos (spotX s s') (ht a b) 2) (sees (spotX s s') (ht a b) 2) = pt (-(1 / 2) - r) h := by
  refine dest_of hs hs' a b 2 ?_ fun Q t hQ hg => ?_
  · rw [fold_l (g.ok hs)]; exact cell_at (g.ok hs) hs'.ok 2
  · have e : foldX s s' 2 = -1 * (5 / 2) + -1 * s := by show -(5 / 2) - s = _; ring
    rw [e] at hg
    rw [(view_2 hs hs' hQ).goes g hg, fold_l (g.ok hs)]
    exact Prod.ext (by show -1 * (5 / 2) + -1 * r = -(5 / 2) - r; ring) rfl

/-- Leader `3` looks. -/
theorem dest_3 (hs : In s) (hs' : In s') {r h : ℝ} (g : Goes s' b s a r h) :
    worldDest 1 (cexPos (spotX s s') (ht a b) 3) (sees (spotX s s') (ht a b) 3) = pt (1 / 2 + r) h := by
  refine dest_of hs hs' a b 3 ?_ fun Q t hQ hg => ?_
  · rw [fold_r (g.ok hs')]; exact cell_at hs.ok (g.ok hs') 3
  · have e : foldX s s' 3 = 1 * (5 / 2) + 1 * s' := by show 5 / 2 + s' = _; ring
    rw [e] at hg
    rw [(view_3 hs hs' hQ).goes g hg, fold_r (g.ok hs')]
    exact Prod.ext (by show 1 * (5 / 2) + 1 * r = 5 / 2 + r; ring) rfl

/-- **A follower stays** while leader `2` is off its base column. -/
theorem dest_foll (hs : In s) (h0 : s < 0) (hs' : In s') {i : Fin 6} (hi : IsFoll i) :
    worldDest 1 (cexPos (spotX s s') (ht a b) i) (sees (spotX s s') (ht a b) i) =
      cexPos (spotX s s') (ht a b) i := by
  refine dest_of hs hs' a b i (by rw [fold_at hs.ok hs'.ok]; exact cell_at hs.ok hs'.ok i) fun Q t hQ hg => ?_
  rw [fold_at hs.ok hs'.ok, sub_self]
  have hu := foldX_foll hi s s'
  have hin : Inner 6 (foldX s s' i) := by rw [hu]; exact inner_of (baseX_foll hi).1
  -- a leader of the view is less than `1/6` off its base column
  have lead : ∀ q ∈ Q, ∀ b, Base 6 b → Wide q.1.1 b → |q.1.1 - b| < 1 / 6 := by
    intro q hq b hb hw
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    simp only at hw ⊢
    by_cases hj : IsFoll j
    · rw [foldX_foll hj] at hw
      exact absurd hw (inner_of (baseX_foll hj).1 b hb)
    · rcases lead_cases hj with rfl | rfl
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inr rfl)) hw (wide_l hs.ok)
        show |-(5 / 2) - s - -(5 / 2)| < 1 / 6
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonpos hs.2]; linarith [hs.1]
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inl rfl)) hw (wide_r hs'.ok)
        show |5 / 2 + s' - 5 / 2| < 1 / 6
        rw [add_sub_cancel_left, abs_of_nonpos hs'.2]; linarith [hs'.1]
  have hT : tidy 6 Q = Q := tidy_eq fun q hq b hb hw => (lead q hq b hb hw).trans (by norm_num)
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd hin h
  unfold FollowerStep at hg
  rw [hT] at hg
  rcases hg with ⟨⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · have h1 := signal_far hb (by show OnCol 6 (foldX s s' i); rw [hu]; exact (baseX_foll hi).2) hS
    exact absurd (lead l hl b hb (wide_of_near hn)) (not_lt.2 h1)
  · exact h
  · refine absurd ⟨-(5 / 2), (base_six _).2 (.inr rfl), _, hQ.mem (j := 2) (Ne.symm hi.1), wide_l hs.ok, ?_⟩ h
    show -(5 / 2) - s ≠ -(5 / 2)
    linarith

/-! ## One round -/

theorem dist_zero (p q : P) : |p 0 - q 0| ≤ dist p q := by
  have := PiLp.norm_apply_le (p - q) 0
  rwa [← dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] at this

/-- A stop on the way, at least `1/8` from the start. -/
theorem stop_at {p D : P} {τ u v : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (e0 : p 0 + τ * (D 0 - p 0) = u)
    (e1 : p 1 + τ * (D 1 - p 1) = v) (hd : 1 / 8 ≤ τ * |p 0 - D 0|) :
    pt u v = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist p D ∧ pt u v = p + τ • (D - p) := by
  refine .inr ⟨h0, h1, hd.trans (mul_le_mul_of_nonneg_left (dist_zero p D) h0), (eq_pt ?_ ?_).symm⟩
  · simpa using e0
  · simpa using e1

theorem out_2 (s s' z : ℝ) : spotX z s' = Function.update (spotX s s') 2 (-(1 / 2) - z) := by
  funext j; fin_cases j <;> rfl
theorem out_3 (s s' z : ℝ) : spotX s z = Function.update (spotX s s') 3 (1 / 2 + z) := by
  funext j; fin_cases j <;> rfl
theorem set_2 (a b z : ℝ) : ht z b = Function.update (ht a b) 2 z := by funext j; fin_cases j <;> rfl
theorem set_3 (a b z : ℝ) : ht a z = Function.update (ht a b) 3 z := by funext j; fin_cases j <;> rfl
theorem aim_2 (v w o : Option P) : pd o w = Function.update (pd v w) 2 o := by funext j; fin_cases j <;> rfl
theorem aim_3 (v w o : Option P) : pd v o = Function.update (pd v w) 3 o := by funext j; fin_cases j <;> rfl

/-- Some leader has a place or a target of height `3`. -/
def Up (a b : ℝ) (v w : Option P) : Prop := a = 3 ∨ b = 3 ∨ (∃ c, v = some (pt c 3)) ∨ ∃ c, w = some (pt c 3)

theorem Up.calm {v w : Option P} (h : Up a b v w) (hs : In s) (hs' : In s') :
    Calm (spotX s s') (ht a b) (pd v w) := by
  refine ⟨s, s', a, b, hs, hs', rfl, rfl, ?_⟩
  rcases h with h | h | h | h
  · exact ⟨2, fun h => h.1 rfl, .inl h⟩
  · exact ⟨3, fun h => h.2 rfl, .inl h⟩
  · exact ⟨2, fun h => h.1 rfl, .inr h⟩
  · exact ⟨3, fun h => h.2 rfl, .inr h⟩

section turns

variable {K : ℕ} {L M : Finset (Fin 6)} {v w : Option P} {r h₁ : ℝ}

theorem Go.look2 (h : Go K L M (spotX s s') (ht a b) (pd none w)) (hs : In s) (hs' : In s')
    (hc : Up a b none w) (g : Goes s a s' b r h₁) (τ : ℝ) {q : P}
    (hq : q = pt (-(1 / 2) - r) h₁ ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧
      1 / 8 ≤ τ * dist (pt (-(1 / 2) - s) a) (pt (-(1 / 2) - r) h₁) ∧
      q = pt (-(1 / 2) - s) a + τ • (pt (-(1 / 2) - r) h₁ - pt (-(1 / 2) - s) a)) :
    Go K (insert 2 L) M (spotX s s') (ht a b) (pd (some q) w) :=
  h.look (hc.calm hs hs') 2 rfl τ (dest_2 hs hs' g) hq (aim_2 ..)

theorem Go.look3 (h : Go K L M (spotX s s') (ht a b) (pd v none)) (hs : In s) (hs' : In s')
    (hc : Up a b v none) (g : Goes s' b s a r h₁) (τ : ℝ) {q : P}
    (hq : q = pt (1 / 2 + r) h₁ ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧
      1 / 8 ≤ τ * dist (pt (1 / 2 + s') b) (pt (1 / 2 + r) h₁) ∧
      q = pt (1 / 2 + s') b + τ • (pt (1 / 2 + r) h₁ - pt (1 / 2 + s') b)) :
    Go K (insert 3 L) M (spotX s s') (ht a b) (pd v (some q)) :=
  h.look (hc.calm hs hs') 3 rfl τ (dest_3 hs hs' g) hq (aim_3 ..)

theorem Go.end2 (h : Go K L M (spotX s s') (ht a b) (pd (some (pt (-(1 / 2) - r) h₁)) w)) (hs : In s)
    (hs' : In s') (hc : Up a b (some (pt (-(1 / 2) - r) h₁)) w) :
    Go K L (if 2 ∈ L then insert 2 M else M) (spotX r s') (ht h₁ b) (pd none w) :=
  h.arrive (hc.calm hs hs') 2 _ _ rfl (out_2 ..) (set_2 ..) (aim_2 ..) rfl

theorem Go.end3 (h : Go K L M (spotX s s') (ht a b) (pd v (some (pt (1 / 2 + r) h₁)))) (hs : In s)
    (hs' : In s') (hc : Up a b v (some (pt (1 / 2 + r) h₁))) :
    Go K L (if 3 ∈ L then insert 3 M else M) (spotX s r) (ht a h₁) (pd v none) :=
  h.arrive (hc.calm hs hs') 3 _ _ rfl (out_3 ..) (set_3 ..) (aim_3 ..) rfl

end turns

theorem frac_sig : 0 ≤ √3 / 4 ∧ √3 / 4 < 1 := ⟨by linarith [three_pos], by linarith [three_lt]⟩

/-- The way to the signal point is stopped at `M`. -/
theorem stop_sig2 : pt (-(1 / 2) - -(1 / 8)) (-dip) = pt (-(1 / 2) - -(√3 / 6)) (-(1 / 6)) ∧ √3 / 4 = 1 ∨
    0 ≤ √3 / 4 ∧ √3 / 4 < 1 ∧ 1 / 8 ≤ √3 / 4 * dist (pt (-(1 / 2) - 0) 0) (pt (-(1 / 2) - -(√3 / 6)) (-(1 / 6))) ∧
      pt (-(1 / 2) - -(1 / 8)) (-dip) =
        pt (-(1 / 2) - 0) 0 + (√3 / 4) • (pt (-(1 / 2) - -(√3 / 6)) (-(1 / 6)) - pt (-(1 / 2) - 0) 0) := by
  refine stop_at frac_sig.1 frac_sig.2 ?_ ?_ ?_ <;> simp only [pt_zero, pt_one]
  · linear_combination (1 / 24) * three_sq
  · unfold dip; ring
  · rw [show (-(1 / 2) - 0 - (-(1 / 2) - -(√3 / 6)) : ℝ) = -(√3 / 6) by ring, abs_neg,
      abs_of_pos (by linarith [three_pos])]
    linarith [three_sq]

theorem stop_sig3 : pt (1 / 2 + -(1 / 8)) (-dip) = pt (1 / 2 + -(√3 / 6)) (-(1 / 6)) ∧ √3 / 4 = 1 ∨
    0 ≤ √3 / 4 ∧ √3 / 4 < 1 ∧ 1 / 8 ≤ √3 / 4 * dist (pt (1 / 2 + 0) 0) (pt (1 / 2 + -(√3 / 6)) (-(1 / 6))) ∧
      pt (1 / 2 + -(1 / 8)) (-dip) =
        pt (1 / 2 + 0) 0 + (√3 / 4) • (pt (1 / 2 + -(√3 / 6)) (-(1 / 6)) - pt (1 / 2 + 0) 0) := by
  refine stop_at frac_sig.1 frac_sig.2 ?_ ?_ ?_ <;> simp only [pt_zero, pt_one]
  · linear_combination (-(1 / 24)) * three_sq
  · unfold dip; ring
  · rw [show (1 / 2 + 0 - (1 / 2 + -(√3 / 6)) : ℝ) = √3 / 6 by ring, abs_of_pos (by linarith [three_pos])]
    linarith [three_sq]

/-- The way out from `U` is stopped on the base column. -/
theorem stop_out2 : pt (-(1 / 2) - 0) 3 = pt (-(1 / 2) - 2 / 5) 3 ∧ (5 / 21 : ℝ) = 1 ∨
    0 ≤ (5 / 21 : ℝ) ∧ (5 / 21 : ℝ) < 1 ∧
      1 / 8 ≤ 5 / 21 * dist (pt (-(1 / 2) - -(1 / 8)) 3) (pt (-(1 / 2) - 2 / 5) 3) ∧
      pt (-(1 / 2) - 0) 3 =
        pt (-(1 / 2) - -(1 / 8)) 3 + (5 / 21 : ℝ) • (pt (-(1 / 2) - 2 / 5) 3 - pt (-(1 / 2) - -(1 / 8)) 3) := by
  refine stop_at (by norm_num) (by norm_num) ?_ ?_ ?_ <;> simp only [pt_zero, pt_one]
  · norm_num
  · norm_num
  · rw [show (-(1 / 2) - -(1 / 8) - (-(1 / 2) - 2 / 5) : ℝ) = 21 / 40 by norm_num, abs_of_pos (by norm_num)]
    norm_num

theorem stop_out3 : pt (1 / 2 + 0) 3 = pt (1 / 2 + 2 / 5) 3 ∧ (5 / 21 : ℝ) = 1 ∨
    0 ≤ (5 / 21 : ℝ) ∧ (5 / 21 : ℝ) < 1 ∧
      1 / 8 ≤ 5 / 21 * dist (pt (1 / 2 + -(1 / 8)) 3) (pt (1 / 2 + 2 / 5) 3) ∧
      pt (1 / 2 + 0) 3 =
        pt (1 / 2 + -(1 / 8)) 3 + (5 / 21 : ℝ) • (pt (1 / 2 + 2 / 5) 3 - pt (1 / 2 + -(1 / 8)) 3) := by
  refine stop_at (by norm_num) (by norm_num) ?_ ?_ ?_ <;> simp only [pt_zero, pt_one]
  · norm_num
  · norm_num
  · rw [show (1 / 2 + -(1 / 8) - (1 / 2 + 2 / 5) : ℝ) = -(21 / 40) by norm_num, abs_neg, abs_of_pos (by norm_num)]
    norm_num

/-- The state at the beginning of a round: leader `2` at `M`, leader `3` at `H`, nobody moves. -/
def Round (K : ℕ) : Prop := Go K ∅ ∅ (spotX (-(1 / 8)) 0) (ht (-dip) 3) (pd none none)

/-- **One round** is one epoch, and it ends in the state in which it begins. -/
theorem Round.next {K : ℕ} (h : Round K) : Round (K + 1) := by
  have i1 := in_eighth
  have i0 := in_zero
  have n8 : (-(1 / 8) : ℝ) < 0 := by norm_num
  have p3 : (0 : ℝ) < 3 := by norm_num
  have d3 : -dip < 3 := by linarith [dip_pos]
  have B : ∀ {a v w}, Up a 3 v w := .inr (.inl rfl)
  have A : ∀ {b v w}, Up 3 b v w := .inl rfl
  have V : ∀ {a b c w}, Up a b (some (pt c 3)) w := .inr (.inr (.inl ⟨_, rfl⟩))
  have W : ∀ {a b c v}, Up a b v (some (pt c 3)) := .inr (.inr (.inr ⟨_, rfl⟩))
  have c0 : Calm (spotX (-(1 / 8)) 0) (ht (-dip) 3) (pd none none) := B.calm i1 i0
  -- the followers look and stay
  have h := Go.stay h c0 0 rfl (dest_foll i1 n8 i0 ⟨by decide, by decide⟩)
  have h := h.stay c0 1 rfl (dest_foll i1 n8 i0 ⟨by decide, by decide⟩)
  have h := h.stay c0 4 rfl (dest_foll i1 n8 i0 ⟨by decide, by decide⟩)
  have h := h.stay c0 5 rfl (dest_foll i1 n8 i0 ⟨by decide, by decide⟩)
  -- leader `2` starts a break; leader `3` drops, signals, and is stopped at `M`
  have h := h.look2 i1 i0 B (.climb n8 d3 p3) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.look3 i1 i0 B (.drop rfl p3) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.end3 i1 i0 B
  have h := h.look3 i1 i0 V (.signal rfl rfl rfl rfl) (√3 / 4) stop_sig3
  have h := h.end3 i1 i0 V
  -- leader `2` arrives above and goes out, but only to its base column
  have h := h.end2 i1 i1 V
  have h := h.look2 i1 i1 A (.leave n8 rfl) (5 / 21) stop_out2
  have h := h.end2 i1 i1 A
  -- the same with the leaders exchanged
  have h := h.look3 i0 i1 A (.climb n8 d3 p3) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.look2 i0 i1 A (.drop rfl p3) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.end2 i0 i1 A
  have h := h.look2 i0 i1 W (.signal rfl rfl rfl rfl) (√3 / 4) stop_sig2
  have h := h.end2 i0 i1 W
  have h := h.end3 i1 i1 W
  have h := h.look3 i1 i1 B (.leave n8 rfl) (5 / 21) stop_out3
  have h := h.end3 i1 i1 B
  have key : ∀ {L M}, M = Finset.univ →
      Go K L M (spotX (-(1 / 8)) 0) (ht (-dip) 3) (pd none none) → Round (K + 1) := by
    rintro L M rfl h
    exact Occ.epoch h
  refine key ?_ h
  decide

theorem round_all : ∀ K : ℕ, Round K
  | 0 => Go.start
  | K + 1 => (round_all K).next

/-- **For every number of epochs there is an admitted run with only `Stray` states.** -/
theorem bad_run (K : ℕ) :
    ∃ r : Run, EAdmitted (axesAt (1 / 8)) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧ (∀ u ≤ N, Stray (r.state u)) ∧
      r.posAt N = cexPos (spotX (-(1 / 8)) 0) (ht (-dip) 3) := by
  have hc : Calm (spotX (-(1 / 8)) 0) (ht (-dip) 3) (pd none none) :=
    Up.calm (.inr (.inl rfl)) in_eighth in_zero
  obtain ⟨r, hr, N, hE, hb, e⟩ := Occ.admitted (round_all K) hc.stray
  exact ⟨r, hr, N, hE, hb, congrArg (fun s : CexState (1 / 8) => fun i => (s.conf i).1.1) e⟩

/-! ## What these states exclude -/

theorem row_0 (Ξ : ℝ) : rowOf col6 Ξ 0 = Ξ - 3 / 2 := by
  unfold rowOf row
  rw [pal6, show col6 0 = 0 from rfl, rk0]; push_cast; ring

theorem row_1 (Ξ : ℝ) : rowOf col6 Ξ 1 = Ξ - 5 / 2 := by
  unfold rowOf row
  rw [pal6, show col6 1 = 1 from rfl, rk1']; push_cast; ring

theorem onWay_low (b Ξ v β : ℝ) (k : ℕ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hΞ : Ξ ≤ 0) :
    (onWay b Ξ (sig 6 (palette col6).card b Ξ v k) β).2 ≠ 3 := by
  intro h
  have h : Ξ + β * (Ξ - Real.sin (ang 6 (palette col6).card b v k) / 3 - Ξ) = 3 := h
  have := Real.neg_one_le_sin (ang 6 (palette col6).card b v k)
  nlinarith

/-- **Such a state is not clean**: under every possible `Ξ` a leader is, or goes, too high. -/
theorem Stray.not_clean {S : CexState (1 / 8)} (h : Stray S) :
    ¬ Clean 1 0 (fun i => (S.conf i).1.1) (Two.aimBy program S) col6 := by
  obtain ⟨x, y, t, ⟨s, s', a, b, hs, hs', rfl, rfl, j, hj, hw⟩, hp, hm⟩ := h
  obtain hp : (fun i => (S.conf i).1.1) = cexPos (spotX s s') (ht a b) := funext hp
  rw [hp]
  have ex := shape_at hs.ok hs'.ok (ht a b)
  have f0 : Foll 6 (shape 6 1 0 (cexPos (spotX s s') (ht a b)) 0).1 := by
    rw [ex]
    have h0 : IsFoll 0 := ⟨by decide, by decide⟩
    show Foll 6 (foldX s s' 0)
    rw [foldX_foll h0]; exact (inner_of (baseX_foll h0).1).foll
  have f1 : Foll 6 (shape 6 1 0 (cexPos (spotX s s') (ht a b)) 1).1 := by
    rw [ex]
    have h1 : IsFoll 1 := ⟨by decide, by decide⟩
    show Foll 6 (foldX s s' 1)
    rw [foldX_foll h1]; exact (inner_of (baseX_foll h1).1).foll
  have y0 : (shape 6 1 0 (cexPos (spotX s s') (ht a b)) 0).2 = -(3 / 2) := by rw [ex]; rfl
  have y1 : (shape 6 1 0 (cexPos (spotX s s') (ht a b)) 1).2 = 0 := by rw [ex]; rfl
  rintro ⟨-, -, Ξ, hS | hF⟩
  · have hΞ : Ξ ≤ 0 := by
      have h0 := (hS.foll 0 f0).2
      rw [y0, row_0] at h0
      rcases h0 with ⟨-, h0 | h0⟩ | ⟨h1, h2, -⟩ <;> linarith
    obtain ⟨b₀, hl⟩ : ∃ b₀, Leads (shape 6 1 0 (cexPos (spotX s s') (ht a b))) b₀ j := by
      rcases lead_cases hj with rfl | rfl
      · exact ⟨-(5 / 2), (base_six _).2 (.inr rfl), by rw [ex]; exact wide_l hs.ok⟩
      · exact ⟨5 / 2, (base_six _).2 (.inl rfl), by rw [ex]; exact wide_r hs'.ok⟩
    obtain ⟨f, -, -, β, β', h0, h1, h0', h1', e1, e2, -⟩ := hS.lead b₀ j hl
    rcases hw with hw | ⟨c, hw⟩
    · refine onWay_low _ _ _ _ _ h0 h1 hΞ ((congrArg Prod.snd e1).symm.trans ?_)
      rw [ex]; exact hw
    · refine onWay_low _ _ _ _ _ h0' h1' hΞ ((congrArg Prod.snd e2).symm.trans ?_)
      have e : Two.aimBy program S j = pt c 3 := by unfold Two.aimBy; rw [hm j _ hw]
      show (Two.aimBy program S j 1 - 0) / 1 = 3
      rw [e, pt_one, sub_zero, div_one]
  · have h0 := abs_le.1 (hF.foll 0 f0).2.1
    have h1 := abs_le.1 (hF.foll 1 f1).2.1
    unfold gap at h0 h1
    rw [y0, row_0] at h0
    rw [y1, row_1] at h1
    linarith [h0.1, h0.2, h1.1, h1.2]

theorem Stray.not_row {S : CexState (1 / 8)} (h : Stray S) (g : Fin 6 → P) :
    ¬ RowPhase (fun i => (S.conf i).1.1) g := by
  obtain ⟨x, y, t, ⟨s, s', a, b, -, -, -, rfl, -⟩, hp, -⟩ := h
  rintro ⟨_, _, _, hr⟩
  have := hr.row 0 1
  simp only [hp, cexPos, pt_one] at this
  change (-(3 / 2) : ℝ) = 0 at this
  norm_num at this

theorem Stray.not_breaking {S : CexState (1 / 8)} (h : Stray S) :
    ¬ Breaking (n := 6) 1 0 (fun i => (S.conf i).1.1) := by
  obtain ⟨x, y, t, ⟨s, s', a, b, hs, hs', rfl, rfl, -⟩, hp, -⟩ := h
  obtain hp : (fun i => (S.conf i).1.1) = cexPos (spotX s s') (ht a b) := funext hp
  rw [hp]
  rintro ⟨b₀, l, ⟨hb, hw⟩, ho⟩
  rw [shape_at hs.ok hs'.ok] at hw ho
  simp only at hw ho
  by_cases hl : IsFoll l
  · rw [foldX_foll hl] at hw
    exact inner_of (baseX_foll hl).1 b₀ hb hw
  · unfold Outside at ho
    rcases lead_cases hl with rfl | rfl
    · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inr rfl)) hw (wide_l hs.ok)
      rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at ho
      change 0 < -1 * (-(5 / 2) - s - -(5 / 2)) at ho
      linarith [hs.2]
    · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inl rfl)) hw (wide_r hs'.ok)
      rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)] at ho
      change 0 < 1 * (5 / 2 + s' - 5 / 2) at ho
      linarith [hs'.2]

end Dodge

/-- **`StartLeads` is false**: from a start that is a frame the run need not come to a clean state, a level row or a
break in any number of epochs. -/
theorem not_start_leads : ¬ StartLeads := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, -⟩ := Dodge.bad_run (C * epochs (1 / 8) Dodge.wd.1)
  obtain ⟨u, hu, (h | h) | h⟩ := h (1 / 8) (by norm_num) Dodge.wd (by decide) Dodge.two_colours r hr 1 0
    (Dodge.frame_at Dodge.in_eighth.ok Dodge.in_zero.ok _) N hE
  · exact (hb u hu).not_clean h
  · exact (hb u hu).not_row _ h
  · exact (hb u hu).not_breaking h

/-- `P7_main` is false: no bound `O(epochs)` holds for the fourth revision. -/
theorem not_P7_main : ¬ P7_main := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, -, hy⟩ := Dodge.bad_run (C * epochs (1 / 8) Dodge.wd.1)
  obtain ⟨a, ha, -, _, R, hR, -, hin⟩ := (h (1 / 8) (by norm_num) Dodge.wd).2 r hr N hE
  -- the robots `1`, `3` and `4` have the colour `1`, so they are on one line
  obtain ⟨b, hR⟩ := hR (1 : Fin 2)
  have on : ∀ i : Fin 6, col6 i = 1 → a 0 * r.posAt N i 0 + a 1 * r.posAt N i 1 = b := by
    intro i hi
    have h1 : r.posAt N i ∈ R (col6 i) := hin i
    rw [hi, hR] at h1
    exact h1
  have h1 := on 1 rfl
  have h3 := on 3 rfl
  have h4 := on 4 rfl
  rw [hy] at h1 h3 h4
  simp only [cexPos, pt_zero, pt_one] at h1 h3 h4
  change a 0 * (-(3 / 2)) + a 1 * 0 = _ at h1
  change a 0 * (1 / 2 + 0) + a 1 * 3 = _ at h3
  change a 0 * (3 / 2) + a 1 * 0 = _ at h4
  have a0 : a 0 = 0 := by linarith
  have a1 : a 1 = 0 := by rw [a0] at h1 h3; linarith
  exact ha (funext fun k => by fin_cases k <;> assumption)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four
