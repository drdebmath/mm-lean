module

public import MobilityMatters.Survey.Separation.Async.ThreeStart

@[expose] public section

/-!
# Third revision for `separation/async`: a break need not end

Hub task 6994, a piece of 6969.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925), in which the two middle robots lead if `n` is even.  It is never the printed
one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| our statement on pp. 187-189, a break ends in `O(epochs)` epochs | `not_break_ends : ¬ BreakEnds` | PROVED, no hypothesis |
| ours, from a frame that stays to a grid that stays | `not_P5_settle : ¬ P5_settle` | PROVED, no hypothesis |
| ours, from any start to a grid that stays | `not_P5_grid : ¬ P5_grid` | PROVED, no hypothesis |
| ours, Theorem 2 for the third revision, with its time | `not_P7_main : ¬ P7_main` | PROVED, no hypothesis |
| for every `K`, an admitted run in the break for `K` epochs | `Spoil.bad_run` | PROVED, `n = 6`, two colours, `δ = 1` |
| one admitted run in which the break never ends | | NOT STATED |
| the same for odd `n`, where one robot leads | | NOT STATED |

`not_P7_main` refutes the time bound.  It does not say that the program fails to separate some world in the end:
the runs of `Spoil.bad_run` depend on the number of epochs.

## The run

Six robots, colours `0,1,1,1,1,0` from left to right, spacing `1`.  The robots `2` and `3` lead, `4` and `5` wait far
below, `0` and `1` play `A` and `B` in turn.  When a round begins, the leaders are `2/5` outside at the height `Y`,
`A` waits at a height of at most `Y - 1/4`, and `B` is at `Y - 1/4` with the target `Y`.

1. Leader `2` rises to `1` above the followers, `Y + 3/4`; leader `3` follows; leader `2` goes out to `1/2`.
   Leader `3` looks and has the target `1/2`.
2. `B` arrives at `Y`.  Now the leaders are less than `1` above the followers.  Leader `2` looks: the break is
   not complete, as leader `3` is still at `2/5`, so it has the target `2/5`.
3. Leader `3` arrives at `1/2`: the break is complete.  `A` looks and has the target `Y + 3/4`.
4. Leader `2` arrives at `2/5`, its **outdated target**: the break is not complete any more.  Leader `3` goes back too.
5. `A` is seen at `Y + 1/2`.  This is the first state again, `3/4` higher, with `A` and `B` exchanged.

Every robot completes a cycle in every round.  The heights grow for ever, so no state occurs twice; a search for a
cycle of states does not find this run.  All moves are vertical or between `2/5` and `1/2`, and no robot is
stopped early, so the minimum move does not matter for the idea; the proof takes `δ = 1`.

## The proof

`step_units` (`Async/ThreeStart.lean`, the rules in grid units) gives the destinations; `Spoil.Ready.next`
is one round and one epoch.  A prefix with `K` epochs is continued by a fair run, so it is admitted.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Spoil

/-! ## The places -/

/-- The abscissae in the plane: robots `2` and `3` lead and are `s` and `s'` outside their columns `-1/2`, `1/2`. -/
def spotX (s s' : ℝ) : Fin 6 → ℝ := ![-(5 / 2), -(3 / 2), -(1 / 2) - s, 1 / 2 + s', 3 / 2, 5 / 2]

/-- The same abscissae, folded. -/
def foldX (s s' : ℝ) : Fin 6 → ℝ := ![-(1 / 2), -(3 / 2), -(5 / 2) - s, 5 / 2 + s', 3 / 2, 1 / 2]

/-- The heights: the followers `4` and `5` stay low. -/
def highs (p q a b : ℝ) : Fin 6 → ℝ := ![p, q, a, b, -3, -3]

/-- A leader is `2/5` to `1/2` outside its column. -/
def Far (s : ℝ) : Prop := 2 / 5 ≤ s ∧ s ≤ 1 / 2

theorem far_two : Far (2 / 5) := ⟨le_rfl, by norm_num⟩
theorem far_half : Far (1 / 2) := ⟨by norm_num, le_rfl⟩

theorem spotX_mono {s s' : ℝ} (h : Far s) (h' : Far s') : StrictMono (spotX s s') := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  apply strictMono6
  · show -(5 / 2 : ℝ) < -(3 / 2); norm_num
  · show -(3 / 2 : ℝ) < -(1 / 2) - s; linarith
  · show -(1 / 2 : ℝ) - s < 1 / 2 + s'; linarith
  · show (1 / 2 : ℝ) + s' < 3 / 2; linarith
  · show (3 / 2 : ℝ) < 5 / 2; norm_num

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

theorem fold_left {s : ℝ} (h : Far s) : fold 6 (-(1 / 2) - s) = -(5 / 2) - s := by
  obtain ⟨a, b⟩ := h
  rw [fold_near (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_neg (by linarith)]; ring

theorem fold_right {s : ℝ} (h : Far s) : fold 6 (1 / 2 + s) = 5 / 2 + s := by
  obtain ⟨a, b⟩ := h
  rw [fold_near (abs_le.2 ⟨by linarith, by linarith⟩), Real.sign_of_pos (by linarith)]; ring

theorem fold_spot {s s' : ℝ} (h : Far s) (h' : Far s') (j : Fin 6) :
    fold 6 (spotX s s' j) = foldX s s' j := by
  fin_cases j
  · show fold 6 (-(5 / 2)) = -(1 / 2)
    rw [fold_mid (by rw [abs_neg, abs_of_pos] <;> norm_num) (by rw [abs_neg, abs_of_pos] <;> norm_num),
      Real.sign_of_neg (by norm_num)]; norm_num
  · show fold 6 (-(3 / 2)) = -(3 / 2)
    rw [fold_mid (by rw [abs_neg, abs_of_pos] <;> norm_num) (by rw [abs_neg, abs_of_pos] <;> norm_num),
      Real.sign_of_neg (by norm_num)]; norm_num
  · exact fold_left h
  · exact fold_right h'
  · show fold 6 (3 / 2) = 3 / 2
    rw [fold_mid (by rw [abs_of_pos] <;> norm_num) (by rw [abs_of_pos] <;> norm_num),
      Real.sign_of_pos (by norm_num)]; norm_num
  · show fold 6 (5 / 2) = 1 / 2
    rw [fold_mid (by rw [abs_of_pos] <;> norm_num) (by rw [abs_of_pos] <;> norm_num),
      Real.sign_of_pos (by norm_num)]; norm_num

theorem wide_l {s : ℝ} (h : Far s) : Wide (-(5 / 2) - s) (-(5 / 2)) := by
  obtain ⟨a, b⟩ := h
  rw [wide_neg_half (by norm_num)]; constructor <;> linarith

theorem wide_r {s : ℝ} (h : Far s) : Wide (5 / 2 + s) (5 / 2) := by
  obtain ⟨a, b⟩ := h
  rw [wide_half (by norm_num)]; constructor <;> linarith

theorem cell_spot {s s' : ℝ} (h : Far s) (h' : Far s') (j : Fin 6) :
    FCol 6 (cellOf j) (foldX s s' j) := by
  have col : ∀ (i : ℕ) (v : ℝ), v = i - 5 / 2 → v ≠ 5 / 2 → v ≠ -(5 / 2) → FCol 6 i v := by
    rintro i v e h1 h3
    refine .inr ⟨?_, by rw [half_six, e]⟩
    rw [half_six, ← e, base_six]
    rintro (e' | e')
    · exact h1 e'
    · exact h3 e'
  fin_cases j
  · exact col 2 _ (by show -(1 / 2 : ℝ) = _; norm_num) (by show -(1 / 2 : ℝ) ≠ _; norm_num)
      (by show -(1 / 2 : ℝ) ≠ _; norm_num)
  · exact col 1 _ (by show -(3 / 2 : ℝ) = _; norm_num) (by show -(3 / 2 : ℝ) ≠ _; norm_num)
      (by show -(3 / 2 : ℝ) ≠ _; norm_num)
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
  · exact col 4 _ (by show (3 / 2 : ℝ) = _; norm_num) (by show (3 / 2 : ℝ) ≠ _; norm_num)
      (by show (3 / 2 : ℝ) ≠ _; norm_num)
  · exact col 3 _ (by show (1 / 2 : ℝ) = _; norm_num) (by show (1 / 2 : ℝ) ≠ _; norm_num)
      (by show (1 / 2 : ℝ) ≠ _; norm_num)

theorem cell_pos {s s' : ℝ} (h : Far s) (h' : Far s') (y : Fin 6 → ℝ) (j : Fin 6) :
    FCol 6 (cellOf j) (fold 6 ((cexPos (spotX s s') y j 0 - 0) / 1)) := by
  rw [sub_zero, div_one]
  show FCol 6 _ (fold 6 (pt (spotX s s' j) (y j) 0))
  rw [pt_zero, fold_spot h h']
  exact cell_spot h h' j

theorem frame_spot {s s' : ℝ} (h : Far s) (h' : Far s') (y : Fin 6 → ℝ) :
    IsFrame 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := by
  refine ⟨one_pos, fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (cellOf.symm ⟨i, hi⟩)), ?_⟩⟩
  have := cell_pos h h' y (cellOf.symm ⟨i, hi⟩)
  rwa [Equiv.apply_symm_apply] at this

/-! ## The world and its runs, for the minimum move `1` -/

/-- The start: leader `2` is complete at the height `0`, leader `3` is `1/4` lower. -/
def world : ColouredWorld := ⟨6, 2, col6, cexPos (spotX (1 / 2) (2 / 5)) (highs (-1) (-1) 0 (-(1 / 4)))⟩

theorem world_wf : world.WellFormed :=
  ⟨by decide, cexPos_inj (spotX_mono far_half far_two), by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def wd : SepWorld := ⟨world, world_wf⟩

theorem two_colours : ∃ i j : Fin 6, col6 i ≠ col6 j := by decide

/-- The event runs of the third revision on this world. -/
abbrev Run := SepERun (axesAt 1) program wd.1 wd.junk

/-- The algorithm of these runs. -/
abbrev alg := progAlg (axesAt 1) program 6 2 wd.junk

/-- The paths of these runs. -/
abbrev ways := colouredPaths (axesAt 1) 6 2

/-- Robot `2` leads and is at least `2/5` outside its column, and the robots are not on one row. -/
def Bad (p : Fin 6 → P) : Prop := (∃ s, Far s ∧ p 2 0 = -(1 / 2) - s) ∧ p 4 1 ≠ p 2 1

/-- The state `s` occurs after `K` epochs; since then the robots of `L` have looked, and those of `M` have completed
the cycle.  Before, the places were always bad. -/
def Occ (K : ℕ) (L M : Finset (Fin 6)) (s : CexState 1) : Prop :=
  ∃ r : Run, r.c₀ = startConf (axesAt 1) world ∧
    (∀ t, FramesOk (framesValue (axesAt 1).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧ (∀ u < N, Bad (r.posAt u)) ∧
      (∀ i ∈ L, ∃ a, N0 ≤ a ∧ a < N ∧ r.Looks a i) ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occ.congr {K : ℕ} {L M : Finset (Fin 6)} {s s' : CexState 1} (h : Occ K L M s) (e : s' = s) :
    Occ K L M s' := e ▸ h

theorem Occ.forget {K : ℕ} {L M : Finset (Fin 6)} {s : CexState 1} (h : Occ K L M s) : Occ K ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, -⟩ := h
  exact ⟨r, h0, hf, N0, N, h1, h2, h3, hb, by simp, by simp⟩

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occ.epoch {K : ℕ} {L : Finset (Fin 6)} {s : CexState 1} (h : Occ K L Finset.univ s) :
    Occ (K + 1) ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3, hb, by simp,
    by simp⟩

/-- The run up to `N`, and then other events. -/
abbrev paste (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) : Run :=
  glue (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N e a

theorem paste_keeps (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) :
    (∀ k ≤ N, (paste r N e a).state k = r.state k) ∧ (∀ k < N, (paste r N e a).ev k = r.ev k) :=
  ⟨glue_state (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N e a,
    fun _ hk => ite_eq_left hk⟩

theorem paste_bad {r : Run} {N u : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} (hu : u ≤ N)
    (h : Bad (r.posAt u)) : Bad ((paste r N e a).posAt u) := by
  have e1 := (paste_keeps r N e a).1 u hu
  have h' : Bad fun i => ((r.state u).conf i).1.1 := h
  exact (congrArg (fun s : CexState 1 => Bad fun i => (s.conf i).1.1) e1).mpr h'

/-- One more event. -/
theorem Occ.step {K : ℕ} {L M L' M' : Finset (Fin 6)} {s : CexState 1} (h : Occ K L M s)
    (hs : Bad fun i => (s.conf i).1.1) (e : Ev 6 P)
    (hL : ∀ i ∈ L', i ∈ L ∨ (e = .look i ∧ s.phase i = .idle))
    (hM : ∀ i ∈ M', i ∈ M ∨ (i ∈ L ∧ e = .arrive i ∧ ∃ y, s.phase i = .moving y)) :
    Occ K L' M' (s.run alg ways (stopAdv 1) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, h3, h4⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N (fun _ => e) (fun _ => stopAdv 1)
  have hN : (paste r N (fun _ => e) (fun _ => stopAdv 1)).ev N = e := ite_eq_right (lt_irrefl N)
  have look : ∀ {a i}, a < N → r.Looks a i → (paste r N (fun _ => e) (fun _ => stopAdv 1)).Looks a i := by
    intro a i ha hl; unfold ERun.Looks; rw [hev a ha, hst a ha.le]; exact hl
  have comp : ∀ {a i}, a < N → r.Completes a i →
      (paste r N (fun _ => e) (fun _ => stopAdv 1)).Completes a i := by
    intro a i ha hl; unfold ERun.Completes; rw [hev a ha, hst a ha.le]; exact hl
  refine ⟨paste r N (fun _ => e) (fun _ => stopAdv 1), h0,
    glue_adv (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok 1 1, N0, N + 1, epochs_congr hev hst h2 h1, by omega,
    glue_succ (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N e (stopAdv 1),
    fun u hu => paste_bad (by omega) ?_, fun i hi => ?_, fun i hi => ?_⟩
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
theorem Occ.admitted {K : ℕ} {L M : Finset (Fin 6)} {s : CexState 1} (h : Occ K L M s)
    (hs : Bad fun i => (s.conf i).1.1) :
    ∃ r : Run, EAdmitted (axesAt 1) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧ (∀ u ≤ N, Bad (r.posAt u)) ∧
      r.posAt N = fun i => (s.conf i).1.1 := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, -, -⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N tailEv (fun _ => stopAdv 1)
  refine ⟨paste r N tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N _,
    glue_adv (sys := colouredSystem (axesAt 1) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok 1 1⟩, N, epochs_mono h2 (epochs_congr hev hst h2 h1), fun u hu => paste_bad hu ?_,
    congrArg (fun s : CexState 1 => fun i => (s.conf i).1.1) (hst N le_rfl)⟩
  rcases Nat.lt_or_ge u N with hu' | hu'
  · exact hb u hu'
  · obtain rfl : u = N := by omega
    exact hs

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Go (K : ℕ) (L M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occ K L M (stateOf 1 x y t)

section moves

variable {K : ℕ} {L M L' M' : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

theorem Go.start : Go 0 ∅ ∅ (spotX (1 / 2) (2 / 5)) (highs (-1) (-1) 0 (-(1 / 4))) (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt 1) program world wd.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, fun u hu => absurd hu (Nat.not_lt_zero u), by simp,
    by simp⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState 1) = _
  rw [hr.1]
  rfl

/-- *Look* and *Compute*; the aim is the destination. -/
theorem Go.look (h : Go K L M x y t) (hs : Bad (cexPos x y)) (i : Fin 6) (hi : t i = none) {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = pt a b) (hL : L' = insert i L)
    (ht : t' = Function.update t i (some (pt a b))) : Go K L' M x y t' := by
  subst ht hL
  have hp : (stateOf 1 x y t).phase i = .idle := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have hl := program_look 1 (stopAdv 1) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok 1 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e0 := run_look (alg := alg) (paths := ways) (stateOf 1 x y t) (stopAdv 1) i hp
  have h1 := Occ.step (L' := insert i L) (M' := M) h hs (.look i) (fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact .inr ⟨rfl, hp⟩
    · exact .inl hj) (fun j hj => .inl hj)
  have h3 := h1.step (L' := insert i L) (M' := M)
    ((congrArg (fun s : CexState 1 => Bad fun i => (s.conf i).1.1) e0).mpr hs) (.compute i)
    (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_look_compute (alg := alg) (paths := ways) _ (stopAdv 1) (stopAdv 1) i hp
  refine h3.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseOf _ (Function.update t i (some (pt a b)) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq (δ := 1) (τ := 1) (p := cexPos x y i) (D := pt a b) (.inl ⟨rfl, rfl⟩), ← hD, ← hl]
    rfl
  · show phaseOf _ (Function.update t i (some (pt a b)) j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot is seen on its way. -/
theorem Go.progress (h : Go K L M x y t) (hs : Bad (cexPos x y)) (i : Fin 6) {z : P} (hi : t i = some z)
    (a b : ℝ) (hq : pt a b ∈ segment ℝ (cexPos x y i) z) (hx : x' = Function.update x i a)
    (hy : y' = Function.update y i b) : Go K L M x' y' t := by
  subst hx hy
  have hp : (stateOf 1 x y t).phase i = .moving z := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := M) h hs (.progress i (pt a b)) (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_progress (alg := alg) (paths := ways) _ (stopAdv 1) i z (pt a b) hp hq
  exact (h3.congr e.symm).congr (EState.ext' (conf_update _ x y t i a b) rfl)

/-- A moving robot ends its *Move*. -/
theorem Go.arrive (h : Go K L M x y t) (hs : Bad (cexPos x y)) (i : Fin 6) (a b : ℝ)
    (hi : t i = some (pt a b)) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) (hM : M' = if i ∈ L then insert i M else M) :
    Go K L M' x' y' t' := by
  subst hx hy ht hM
  have hp : (stateOf 1 x y t).phase i = .moving (pt a b) := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := if i ∈ L then insert i M else M) h hs (.arrive i)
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

/-- A complete cycle. -/
theorem Go.turn (h : Go K L M x y t) (hs : Bad (cexPos x y)) (i : Fin 6) (hi : t i = none) {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = pt a b) (hx : x' = Function.update x i a)
    (hy : y' = Function.update y i b) (hL : L' = insert i L) (hM : M' = insert i M) : Go K L' M' x' y' t := by
  subst hL
  have h1 := h.look hs i hi hD rfl rfl
  refine h1.arrive hs i a b (Function.update_self ..) hx hy (t' := t) ?_ (M' := M') ?_
  · rw [Function.update_idem, ← hi, Function.update_eq_self]
  · rw [hM, ite_eq_left (Finset.mem_insert_self i L)]

end moves

/-! ## The destinations -/

/-- The abscissae in the view in which a leader far outside stands on its base. -/
def baseX : Fin 6 → ℝ := ![-(1 / 2), -(3 / 2), -(5 / 2), 5 / 2, 3 / 2, 1 / 2]

theorem snap_foll {u h : ℝ} (hu : |u| ≤ 3 / 2) : snap 6 (u, h) = (u, h) := by
  unfold snap
  refine ite_eq_right fun ⟨h1, h3⟩ => ?_
  have hb := home_base h3
  have a := abs_le.1 hu
  simp only at h1 hb
  rcases (base_six _).1 hb with e | e <;> rw [e] at h1
  · rw [wide_half (by norm_num)] at h1; linarith [h1.1]
  · rw [wide_neg_half (by norm_num)] at h1; linarith [h1.1]

theorem snap_l {s h : ℝ} (hs : Far s) : snap 6 (-(5 / 2) - s, h) = (-(5 / 2), h) := by
  have hb : Base 6 (-(5 / 2)) := (base_six _).2 (.inr rfl)
  unfold snap
  rw [home_of_wide (by norm_num) hb (wide_l hs)]
  refine ite_eq_left ⟨wide_l hs, fun hn => ?_⟩
  have := (abs_lt.1 hn).1
  simp only at this
  linarith [hs.1]

theorem snap_r {s h : ℝ} (hs : Far s) : snap 6 (5 / 2 + s, h) = (5 / 2, h) := by
  have hb : Base 6 (5 / 2) := (base_six _).2 (.inl rfl)
  unfold snap
  rw [home_of_wide (by norm_num) hb (wide_r hs)]
  refine ite_eq_left ⟨wide_r hs, fun hn => ?_⟩
  have := (abs_lt.1 hn).2
  simp only at this
  linarith [hs.1]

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

theorem snap_fold {s s' h : ℝ} (hs : Far s) (hs' : Far s') (j : Fin 6) :
    snap 6 (foldX s s' j, h) = (baseX j, h) := by
  by_cases hj : IsFoll j
  · rw [foldX_foll hj]; exact snap_foll (baseX_foll hj).1
  · by_cases h2 : j = 2
    · subst h2; exact snap_l hs
    · have h3 : j = 3 := by by_contra h3; exact hj ⟨h2, h3⟩
      subst h3; exact snap_r hs'

theorem inner_of {u : ℝ} (hu : |u| ≤ 3 / 2) : Inner 6 u := by
  intro b hb h
  have a := abs_le.1 hu
  rcases (base_six _).1 hb with rfl | rfl
  · rw [wide_half (by norm_num)] at h; linarith [h.1]
  · rw [wide_neg_half (by norm_num)] at h; linarith [h.1]

theorem not_foll_base {b : ℝ} (hb : Base 6 b) : ¬ Foll 6 b := fun h =>
  h b hb (by unfold Near; rw [sub_self, abs_zero]; norm_num)

theorem baseX_lead {j : Fin 6} (hj : ¬ IsFoll j) : Base 6 (baseX j) := by
  unfold IsFoll at hj
  by_cases h : j = 2
  · subst h; exact (base_six _).2 (.inr rfl)
  · by_cases h3 : j = 3
    · subst h3; exact (base_six _).2 (.inl rfl)
    · exact absurd ⟨h, h3⟩ hj

/-- The tidy view: every leader is on its base. -/
theorem mem_tidy {s s' : ℝ} (hs : Far s) (hs' : Far s') {y : Fin 6 → ℝ} {i : Fin 6} {Q : GridView 2}
    (hQ : Sight (fun j => (foldX s s' j, y j)) col6 i Q) (q : (ℝ × ℝ) × Fin 2) :
    q ∈ tidy 6 Q ↔ ∃ j, j ≠ i ∧ q = ((baseX j, y j), col6 j) := by
  unfold tidy
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q', hq', rfl⟩
    obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
    exact ⟨j, hj, Prod.ext (snap_fold hs hs' j) rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hQ.mem hj, Prod.ext (snap_fold hs hs' j) rfl⟩

/-- A signal comes from a point less than `1/3`, but not `0`, off the base column. -/
theorem signal_off {K : Finset (Fin 2)} {Q : GridView 2} {b Ξ : ℝ} {l T : ℝ × ℝ} {k : ℕ} (hb : Base 6 b)
    (hT : OnCol 6 T.1) (h : Signals 6 K Q b l Ξ T k) : l.1 ≠ b ∧ |l.1 - b| < 1 / 3 := by
  obtain ⟨e, h1, h3, ho, hf, -⟩ := h
  obtain ⟨σ, a, d, hσ, ha, hd, h9, -, hs⟩ := sig_form hb hT ho hf h1 h3
  rw [hs] at e
  have e1 : l.1 - b = σ * a := by rw [e]; ring
  have ha' : a < 1 / 3 := by nlinarith
  rcases hσ with rfl | rfl
  · refine ⟨fun h => by rw [h] at e1; linarith, ?_⟩
    rw [e1, one_mul, abs_of_pos ha]; exact ha'
  · refine ⟨fun h => by rw [h] at e1; linarith, ?_⟩
    rw [e1, neg_one_mul, abs_neg, abs_of_pos ha]; exact ha'

theorem on_col_base (j : Fin 6) : OnCol 6 (baseX j) := by
  by_cases h : IsFoll j
  · exact (baseX_foll h).2
  · obtain ⟨i, hi, e⟩ := base_index (by norm_num) (baseX_lead h)
    exact ⟨i, hi, e⟩

/-- **A follower stays** while the leaders are out. -/
theorem foll_stays {s s' σ : ℝ} (hs : Far s) (hs' : Far s') {y : Fin 6 → ℝ} {i : Fin 6} (hi : IsFoll i)
    {K : Finset (Fin 2)} {Q : GridView 2} (hQ : Sight (fun j => (foldX s s' j, y j)) col6 i Q) {t : ℝ × ℝ}
    (ht : GridStep σ 6 K Q (foldX s s' i) t) : t = (foldX s s' i, 0) := by
  have hu := foldX_foll hi s s'
  have hin : Inner 6 (foldX s s' i) := by rw [hu]; exact inner_of (baseX_foll hi).1
  rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
  swap
  · exact absurd hin h
  rcases ht with ⟨⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exfalso
    obtain ⟨j, -, rfl⟩ := (mem_tidy hs hs' hQ l).1 hl
    refine (signal_off hb (by show OnCol 6 (foldX s s' i); rw [hu]; exact (baseX_foll hi).2) hS).1 ?_
    by_cases hj : IsFoll j
    · exact absurd (wide_of_near hn) (inner_of (baseX_foll hj).1 b hb)
    · exact base_unique (by norm_num) (baseX_lead hj) hb (u := baseX j)
        (by unfold Near; rw [sub_self, abs_zero]; norm_num) hn
  · exact h
  · refine absurd ⟨-(5 / 2), (base_six _).2 (.inr rfl), _, hQ.mem (j := 2) (Ne.symm hi.1), wide_l hs, ?_⟩ h
    show -(5 / 2) - s ≠ -(5 / 2)
    linarith [hs.1]

/-- The two leaders, seen from one of them: its base `b`, its side `ε`, its abscissa `u`, and the other leader `o`. -/
structure Pair (b ε u r u' r' : ℝ) : Prop where
  far : Far r
  far' : Far r'
  side : (ε = 1 ∧ b = 5 / 2) ∨ (ε = -1 ∧ b = -(5 / 2))
  at_ : u = b + ε * r
  other : u' = -b - ε * r'

namespace Pair

variable {b ε u r u' r' : ℝ}

theorem base (h : Pair b ε u r u' r') : Base 6 b := (base_six b).2 (h.side.imp And.right And.right)

theorem sgn (h : Pair b ε u r u' r') : Real.sign b = ε ∧ b ≠ 0 := by
  rcases h.side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Real.sign_of_pos (by norm_num), by norm_num⟩
  · exact ⟨Real.sign_of_neg (by norm_num), by norm_num⟩

theorem out (h : Pair b ε u r u' r') : Outside b u := by
  unfold Outside
  rw [ite_eq_right h.sgn.2, h.sgn.1, h.at_]
  have := h.far.1
  rcases h.side with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith

theorem dist (h : Pair b ε u r u' r') : |u - b| = r := by
  have := h.far.1
  rw [h.at_, add_sub_cancel_left]
  rcases h.side with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [one_mul, abs_of_pos (by linarith)]
  · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]

theorem way (h : Pair b ε u r u' r') (σ : ℝ) : outward σ b u = ε := by
  unfold outward; rw [ite_eq_right h.sgn.2, h.sgn.1]

theorem out' (h : Pair b ε u r u' r') {v : ℝ} {c : Fin 2} : OutAt 6 b ((u', v), c) := by
  have h1 := h.far'
  rcases h.side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-(5 / 2), (base_six _).2 (.inr rfl), by norm_num, ?_, ?_⟩
    · rw [h.other]; simpa using wide_l h1
    · unfold Outside
      rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num), h.other]
      simp only; linarith [h1.1]
  · refine ⟨5 / 2, (base_six _).2 (.inl rfl), by norm_num, ?_, ?_⟩
    · rw [h.other]; simpa using wide_r h1
    · unfold Outside
      rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num), h.other]
      simp only; linarith [h1.1]

end Pair

/-- **A leader breaks**: it applies `BreakAt` with the greatest height `T` of the followers. -/
theorem lead_breaks {s s' σ b ε r u' r' T : ℝ} (hs : Far s) (hs' : Far s') {y : Fin 6 → ℝ} {i o : Fin 6}
    (hi : ¬ IsFoll i) (ho : ∀ j, j = i ∨ j = o ∨ IsFoll j) (hp : Pair b ε (foldX s s' i) r u' r')
    (hu' : foldX s s' o = u') (hoi : o ≠ i) (hio : ¬ IsFoll o)
    {K : Finset (Fin 2)} {Q : GridView 2} (hQ : Sight (fun j => (foldX s s' j, y j)) col6 i Q)
    (htop : (∃ j, IsFoll j ∧ y j = T) ∧ ∀ j, IsFoll j → y j ≤ T)
    (hne : ∃ j j', IsFoll j ∧ IsFoll j' ∧ y j ≠ y j') {t : ℝ × ℝ}
    (ht : GridStep σ 6 K Q (foldX s s' i) t) :
    BreakAt σ 6 Q b (foldX s s' i) T t ∧ (((u', y o), col6 o) : (ℝ × ℝ) × Fin 2) ∈ Q ∧
      ∀ l ∈ Q, Other 6 b l → l = ((u', y o), col6 o) := by
  have hw : Wide (foldX s s' i) b := by
    have h1 := hp.far
    rw [hp.at_]
    rcases hp.side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using wide_r h1
    · have := wide_l h1; rwa [sub_eq_add_neg, ← neg_one_mul r] at this
  have ne : ∀ {j}, IsFoll j → j ≠ i := fun hj e => hi (e ▸ hj)
  have mem : ∀ {j}, IsFoll j → (((baseX j, y j), col6 j) : (ℝ × ℝ) × Fin 2) ∈ tidy 6 Q := fun hj =>
    (mem_tidy hs hs' hQ _).2 ⟨_, ne hj, rfl⟩
  have foll : ∀ {j}, IsFoll j → Foll 6 (baseX j) := fun hj => (inner_of (baseX_foll hj).1).foll
  refine ⟨?_, by have := hQ.mem hoi; simp only [hu'] at this; exact this, fun l hl hO => ?_⟩
  swap
  · obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    rcases ho j with rfl | rfl | hf
    · exact absurd rfl hj
    · simp only [hu']
    · obtain ⟨b', hb', -, hw'⟩ := hO
      simp only [foldX_foll hf] at hw'
      exact absurd hw' (inner_of (baseX_foll hf).1 b' hb')
  rcases ht with ⟨hin, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hw (hin b hp.base)
  obtain rfl := wide_unique (by norm_num) hp.base hb' hw hw'
  rcases ht with ⟨⟨Ξ, q, hq, k, hS, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hB, -⟩⟩
  · exfalso
    obtain ⟨j, -, rfl⟩ := (mem_tidy hs hs' hQ q).1 hq
    have := (signal_off hb' (on_col_base j) hS).2
    simp only at this
    rw [hp.dist] at this
    linarith [hp.far.1]
  · obtain ⟨v, ⟨⟨q, hq, hf, rfl⟩, hv⟩, ht⟩ := ht
    obtain ⟨j, -, rfl⟩ := (mem_tidy hs hs' hQ q).1 hq
    have hj : IsFoll j := by
      by_contra hj; exact not_foll_base (baseX_lead hj) hf
    obtain ⟨⟨m, hm, rfl⟩, hT⟩ := htop
    have e : y j = y m := le_antisymm (hT j hj) (hv _ (mem hm) (foll hm))
    simp only [e] at ht
    exact ht
  · refine absurd ⟨fun hL => ?_, .inl hp.out⟩ hB
    obtain ⟨j, j', hj, hj', hne⟩ := hne
    exact hne (hL _ (mem hj) _ (mem hj') (foll hj) (foll hj'))

section breakAt

variable {σ b ε u r u' r' T v : ℝ} {Q : GridView 2} {c : Fin 2} {t : ℝ × ℝ}

theorem break_done (hp : Pair b ε u r u' r')
    (hall : ∀ l ∈ Q, Other 6 b l → l = ((u', v), c)) (ht : BreakAt σ 6 Q b u T t) (h1 : T + 1 ≤ 0) (h3 : v = 0) :
    t = (b + ε * (1 / 2), 0) := by
  rcases ht with ⟨-, e⟩ | ⟨h, -⟩
  · rw [e, hp.way]; congr 1; ring
  · exact absurd ⟨hp.out, h1, fun l hl hO => by rw [hall l hl hO]; exact ⟨hp.out', h3⟩⟩ h

theorem break_back (hp : Pair b ε u (1 / 2) u' r') (hmem : ((u', v), c) ∈ Q)
    (ht : BreakAt σ 6 Q b u T t) (h : 0 < T + 1 ∨ v ≠ 0) :
    t = (b + ε * (2 / 5), 0) := by
  rcases ht with ⟨⟨-, h1, h3⟩, -⟩ | ⟨-, ⟨-, e⟩ | ⟨h1, -⟩⟩
  · exfalso
    rcases h with h | h
    · linarith
    · refine h (h3 _ hmem ?_).2
      obtain ⟨b', h1, h3, h4, -⟩ := hp.out' (v := v) (c := c)
      exact ⟨b', h1, h3, h4⟩
  · rw [e, hp.way]
  · refine absurd (fun hh => ?_) h1
    rw [hp.dist] at hh; norm_num at hh

theorem break_rise (hp : Pair b ε u (2 / 5) u' r') (hall : ∀ l ∈ Q, Other 6 b l → l = ((u', v), c))
    (ht : BreakAt σ 6 Q b u T t) (h : 0 < T + 1) (h3 : v ≤ 0) : t = (u, T + 1) := by
  rcases ht with ⟨⟨-, h1, -⟩, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, ⟨⟨l, hl, hO, -, h4⟩, -⟩ | ⟨-, ⟨-, e⟩ | ⟨h1, -⟩⟩⟩⟩
  · linarith
  · exact absurd ⟨hp.out, hp.dist⟩ h1
  · exfalso
    obtain ⟨b', a1, a3, a4, -⟩ := hO
    rw [hall l hl ⟨b', a1, a3, a4⟩] at h4
    exact absurd h4 (not_lt.2 h3)
  · exact e
  · exact absurd h h1

theorem break_join (hp : Pair b ε u (2 / 5) u' r') (hmem : ((u', v), c) ∈ Q)
    (hall : ∀ l ∈ Q, Other 6 b l → l = ((u', v), c)) (ht : BreakAt σ 6 Q b u T t) (h : T + 1 ≤ v) (h3 : 0 < v) :
    t = (u, v) := by
  have ho := hp.out' (v := v) (c := c)
  have hO : Other 6 b ((u', v), c) := by
    obtain ⟨b', a1, a3, a4, -⟩ := ho; exact ⟨b', a1, a3, a4⟩
  rcases ht with ⟨⟨-, -, h4⟩, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, ⟨-, l, hl, ⟨hOl, -, -⟩, e⟩ | ⟨h1, -⟩⟩⟩
  · exact absurd (h4 _ hmem hO).2 h3.ne'
  · exact absurd ⟨hp.out, hp.dist⟩ h1
  · obtain ⟨b', a1, a3, a4, -⟩ := hOl
    rw [e, hall l hl ⟨b', a1, a3, a4⟩]
  · exact absurd ⟨_, hmem, ho, h, h3⟩ h1

end breakAt

/-! ## From the grid step to the destination in the plane -/

variable {s s' : ℝ} {y : Fin 6 → ℝ}

theorem not_level {j j' : Fin 6} (h : y j ≠ y j') : ¬ Two.Uneven 6 (cexPos (spotX s s') y) := fun hu =>
  h (by simpa [cexPos] using hu.1 j j')

/-- The destination of robot `i`, if every grid step of its view goes to the folded point of `(a, z)`. -/
theorem dest_of (hs : Far s) (hs' : Far s') (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (hlev : ∃ j j', y j ≠ y j') (i : Fin 6)
    {a z : ℝ} (hc : FCol 6 (cellOf i) (fold 6 a))
    (h : ∀ Q t, Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q →
      GridStep 1 6 (palette col6) Q (foldX s s' i) t → t = (fold 6 a, z - y i)) :
    worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = pt a z := by
  have hinj : Function.Injective (cexPos (spotX s s') y) := cexPos_inj (spotX_mono hs hs')
  have hv : Two.ViewOf (cexPos (spotX s s') y) col6 i (sees (spotX s s') y i) :=
    Two.viewOf hinj wd.2.2.2 i
  have hD : Step 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)
      (worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)) :=
    worldDest_spec (.inl rfl) (scene_of_world wd.2 hinj i)
  generalize worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = D at hD
  have hF := frame_spot hs hs' y
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := by
    intro hB'
    rcases hB with hB | hB
    · have h1 := (hB' _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (-(5 / 2)) ((base_six _).2 (.inr rfl)) (by
        rw [sub_zero, div_one]
        show Wide (fold 6 (pt (-(1 / 2) - s) (y 2) 0)) _
        rw [pt_zero, fold_left hs]; exact wide_l hs)).1
      rw [sub_zero, div_one] at h1
      change |fold 6 (pt (-(1 / 2) - s) (y 2) 0) - _| = _ at h1
      rw [pt_zero, fold_left hs, show -(5 / 2) - s - -(5 / 2) = -s by ring, abs_neg,
        abs_of_pos (by linarith [hs.1])] at h1
      exact hB h1
    · have h1 := (hB' _ (Finset.mem_image_of_mem _ (Finset.mem_univ 3)) (5 / 2) ((base_six _).2 (.inl rfl)) (by
        rw [sub_zero, div_one]
        show Wide (fold 6 (pt (1 / 2 + s') (y 3) 0)) _
        rw [pt_zero, fold_right hs']; exact wide_r hs')).1
      rw [sub_zero, div_one] at h1
      change |fold 6 (pt (1 / 2 + s') (y 3) 0) - _| = _ at h1
      rw [pt_zero, fold_right hs', add_sub_cancel_left, abs_of_pos (by linarith [hs'.1])] at h1
      exact hB h1
  obtain ⟨j, j', hj⟩ := hlev
  obtain ⟨Q, t, hQ, ht, e, hcD⟩ := step_units (w := wd) (α := 1) (c := 0) (e := cellOf) (i := i) (by decide)
    two_colours (framed_of_vert (by decide) hF fun _ => rfl) (cell_pos hs hs' y) hv (.inl rfl) (not_level hj) hbr hD
  have ex : ∀ j, shape 6 1 0 (cexPos (spotX s s') y) j = (foldX s s' j, y j) := fun j => by
    show (fold 6 ((pt (spotX s s' j) (y j) 0 - 0) / 1), (pt (spotX s s' j) (y j) 1 - 0) / 1) = _
    rw [pt_zero, pt_one, sub_zero, div_one, sub_zero, div_one, fold_spot hs hs']
  have hQ' : Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q := by
    have : lower (shape 6 1 0 (cexPos (spotX s s') y) i).2 (shape 6 1 0 (cexPos (spotX s s') y)) =
        fun j => (foldX s s' j, y j - y i) := by
      funext j; unfold lower; rw [ex, ex]
    rw [← this]; exact hQ
  have ht' : GridStep 1 6 (palette col6) Q (foldX s s' i) t := by
    have : (shape 6 1 0 (cexPos (spotX s s') y) i).1 = foldX s s' i := by rw [ex]
    rw [← this]; exact ht
  have key := h Q t hQ' ht'
  rw [key] at e
  have e0 : fold 6 ((D 0 - 0) / 1) = fold 6 a := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX s s' i) (y i) 1) / 1 = z - y i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have hcD' : FCol 6 (cellOf i) (fold 6 (D 0)) := by rw [e0]; exact hc
  refine eq_pt ?_ (by linarith)
  rw [← unfold_fold (by norm_num) (cellOf i).isLt hcD', e0, unfold_fold (by norm_num) (cellOf i).isLt hc]

/-- A follower stays while the leaders are out and the break is not complete. -/
theorem dest_foll (hs : Far s) (hs' : Far s') (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (hlev : ∃ j j', y j ≠ y j') {i : Fin 6}
    (hi : IsFoll i) :
    worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = pt (spotX s s' i) (y i) := by
  refine dest_of hs hs' hB hlev i (by rw [fold_spot hs hs']; exact cell_spot hs hs' i) fun Q t hQ ht => ?_
  rw [foll_stays hs hs' (y := fun j => y j - y i) hi hQ ht, fold_spot hs hs', sub_self]

/-- When the break is complete, everybody goes to the row of the leaders. -/
theorem dest_rise (h : y 2 = y 3) (htop : ∀ j, y j ≤ y 2) (hlev : ∃ j j', y j ≠ y j') (i : Fin 6) :
    worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (sees (spotX (1 / 2) (1 / 2)) y i) =
      pt (spotX (1 / 2) (1 / 2) i) (y 2) := by
  have hx := spotX_mono far_half far_half
  have hinj : Function.Injective (cexPos (spotX (1 / 2) (1 / 2)) y) := cexPos_inj hx
  have hv : Two.ViewOf (cexPos (spotX (1 / 2) (1 / 2)) y) col6 i (sees (spotX (1 / 2) (1 / 2)) y i) :=
    Two.viewOf hinj wd.2.2.2 i
  have hD : Step 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (sees (spotX (1 / 2) (1 / 2)) y i)
      (worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (sees (spotX (1 / 2) (1 / 2)) y i)) :=
    worldDest_spec (.inl rfl) (scene_of_world wd.2 hinj i)
  generalize worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (sees (spotX (1 / 2) (1 / 2)) y i) = D at hD
  have hF := frame_spot far_half far_half y
  obtain ⟨j, j', hj⟩ := hlev
  rcases rule_cases (by norm_num) hv two_colours
    (fun a b e => hx.injective (by simpa [cexPos] using e)) hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α, c, hI, hno⟩, -⟩ | ⟨-, hD⟩⟩
  · exact absurd hu (not_level hj)
  · exfalso
    obtain ⟨rfl, rfl⟩ := frame_same (by norm_num) hF hI
    refine hno fun p hp b hb hw => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    rw [sub_zero, div_one] at hw ⊢
    have ek : fold 6 (cexPos (spotX (1 / 2) (1 / 2)) y k 0) = foldX (1 / 2) (1 / 2) k := by
      show fold 6 (pt (spotX (1 / 2) (1 / 2) k) (y k) 0) = _
      rw [pt_zero, fold_spot far_half far_half]
    rw [ek] at hw ⊢
    have top : y k = y 2 → ∀ q ∈ Finset.univ.image (cexPos (spotX (1 / 2) (1 / 2)) y),
        q 1 ≤ cexPos (spotX (1 / 2) (1 / 2)) y k 1 := by
      intro e q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      simp only [cexPos, pt_one, e]; exact htop j
    by_cases hk : IsFoll k
    · rw [foldX_foll hk] at hw
      exact absurd hw (inner_of (baseX_foll hk).1 b hb)
    · by_cases h2 : k = 2
      · subst h2
        have := wide_unique (by norm_num) ((base_six _).2 (.inr rfl)) hb (wide_l far_half) hw
        subst this
        refine ⟨?_, top rfl⟩
        show |-(5 / 2) - 1 / 2 - -(5 / 2)| = (1 / 2 : ℝ)
        rw [show (-(5 / 2) - 1 / 2 - -(5 / 2) : ℝ) = -(1 / 2) by ring, abs_neg, abs_of_pos] ; norm_num
      · have h3 : k = 3 := by by_contra h3; exact hk ⟨h2, h3⟩
        subst h3
        have := wide_unique (by norm_num) ((base_six _).2 (.inl rfl)) hb (wide_r far_half) hw
        subst this
        refine ⟨?_, top h.symm⟩
        show |(5 / 2 + 1 / 2 - 5 / 2 : ℝ)| = 1 / 2
        rw [add_sub_cancel_left, abs_of_pos]; norm_num
  · obtain ⟨d0, ⟨q, hq, d1⟩, hle⟩ := hD
    rw [hv.pos_eq] at hq hle
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    have h2 := hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2))
    have hk := htop k
    simp only [cexPos, pt_one, pt_zero] at d0 d1 h2
    exact eq_pt d0 (by linarith)


/-! ## One round of the run

`c` tells which of the robots `0` and `1` is `A`, the one that waits below; the other one is `B`. -/

/-- The robot `A`. -/
def rA (c : Bool) : Fin 6 := cond c 0 1

/-- The robot `B`. -/
def rB (c : Bool) : Fin 6 := cond c 1 0

/-- The abscissa of `A`. -/
def xA (c : Bool) : ℝ := cond c (-(5 / 2)) (-(3 / 2))

/-- The heights: `A` at `p`, `B` at `q`, the leaders at `a` and `b`. -/
def lev (c : Bool) (p q a b : ℝ) : Fin 6 → ℝ := cond c (highs p q a b) (highs q p a b)

/-- The pending targets of `A`, `B` and the leaders. -/
def pend (c : Bool) (t u v w : Option P) : Fin 6 → Option P :=
  cond c ![t, u, v, w, none, none] ![u, t, v, w, none, none]

section updates

variable (c : Bool) (p q a b z s s' : ℝ) (t u v w o : Option P)

theorem x_A : spotX s s' (rA c) = xA c := by cases c <;> rfl
theorem x_B : spotX s s' (rB c) = xA (!c) := by cases c <;> rfl
theorem y_A : lev c p q a b (rA c) = p := by cases c <;> rfl
theorem y_B : lev c p q a b (rB c) = q := by cases c <;> rfl
theorem y_2 : lev c p q a b 2 = a := by cases c <;> rfl
theorem y_3 : lev c p q a b 3 = b := by cases c <;> rfl
theorem y_4 : lev c p q a b 4 = -3 := by cases c <;> rfl
theorem y_5 : lev c p q a b 5 = -3 := by cases c <;> rfl
theorem t_A : pend c t u v w (rA c) = t := by cases c <;> rfl
theorem t_B : pend c t u v w (rB c) = u := by cases c <;> rfl
theorem t_2 : pend c t u v w 2 = v := by cases c <;> rfl
theorem t_3 : pend c t u v w 3 = w := by cases c <;> rfl
theorem t_4 : pend c t u v w 4 = none := by cases c <;> rfl
theorem t_5 : pend c t u v w 5 = none := by cases c <;> rfl

theorem set_A : lev c z q a b = Function.update (lev c p q a b) (rA c) z := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem set_B : lev c p z a b = Function.update (lev c p q a b) (rB c) z := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem set_2 : lev c p q z b = Function.update (lev c p q a b) 2 z := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem set_3 : lev c p q a z = Function.update (lev c p q a b) 3 z := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem aim_A : pend c o u v w = Function.update (pend c t u v w) (rA c) o := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem aim_B : pend c t o v w = Function.update (pend c t u v w) (rB c) o := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem aim_2 : pend c t u o w = Function.update (pend c t u v w) 2 o := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem aim_3 : pend c t u v o = Function.update (pend c t u v w) 3 o := by
  cases c <;> funext j <;> fin_cases j <;> rfl
theorem out_2 : spotX z s' = Function.update (spotX s s') 2 (-(1 / 2) - z) := by
  funext j; fin_cases j <;> rfl
theorem out_3 : spotX s z = Function.update (spotX s s') 3 (1 / 2 + z) := by
  funext j; fin_cases j <;> rfl
theorem stay_x (i : Fin 6) (h : spotX s s' i = z) : spotX s s' = Function.update (spotX s s') i z := by
  rw [← h, Function.update_eq_self]
theorem stay_y (i : Fin 6) (h : lev c p q a b i = z) :
    lev c p q a b = Function.update (lev c p q a b) i z := by
  rw [← h, Function.update_eq_self]
theorem lev_swap : lev c p q a b = lev (!c) q p a b := by cases c <;> rfl
theorem pend_swap : pend c t u v w = pend (!c) u t v w := by cases c <;> rfl

end updates

theorem foll_A (c : Bool) : IsFoll (rA c) := by cases c <;> exact ⟨by decide, by decide⟩
theorem foll_B (c : Bool) : IsFoll (rB c) := by cases c <;> exact ⟨by decide, by decide⟩

theorem foll_all {c : Bool} {j : Fin 6} (hj : IsFoll j) : j = rA c ∨ j = rB c ∨ j = 4 ∨ j = 5 := by
  obtain ⟨h1, h3⟩ := hj
  revert j; cases c <;> decide

theorem all_cases {c : Bool} (j : Fin 6) : j = rA c ∨ j = rB c ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  revert j; cases c <;> decide

theorem far_ends {s : ℝ} (h : s = 2 / 5 ∨ s = 1 / 2) : Far s := by
  rcases h with rfl | rfl
  · exact far_two
  · exact far_half

variable {c : Bool} {p q a b s s' T : ℝ}

theorem bad_lev (hs : Far s) (ha : -3 < a) : Bad (cexPos (spotX s s') (lev c p q a b)) := by
  refine ⟨⟨s, hs, pt_zero _ _⟩, ?_⟩
  simp only [cexPos, pt_one, y_4, y_2]
  exact ha.ne

theorem uneven_lev (ha : -3 < a) : ∃ j j', lev c p q a b j ≠ lev c p q a b j' :=
  ⟨4, 2, by rw [y_4, y_2]; exact ha.ne⟩

/-- `T` is the height of the highest follower. -/
def TopF (p q T : ℝ) : Prop := (p = T ∨ q = T) ∧ p ≤ T ∧ q ≤ T ∧ -3 < T

theorem top_lev (h : TopF p q T) (z : ℝ) :
    ((∃ j, IsFoll j ∧ lev c p q a b j - z = T - z) ∧ ∀ j, IsFoll j → lev c p q a b j - z ≤ T - z) ∧
      ∃ j j', IsFoll j ∧ IsFoll j' ∧ lev c p q a b j - z ≠ lev c p q a b j' - z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have f4 : IsFoll 4 := ⟨by decide, by decide⟩
  obtain ⟨j, hj, e⟩ : ∃ j, IsFoll j ∧ lev c p q a b j = T := by
    rcases h1 with e | e
    · exact ⟨_, foll_A c, (y_A ..).trans e⟩
    · exact ⟨_, foll_B c, (y_B ..).trans e⟩
  refine ⟨⟨⟨j, hj, by rw [e]⟩, fun k hk => ?_⟩, j, 4, hj, f4, ?_⟩
  · rcases foll_all (c := c) hk with rfl | rfl | rfl | rfl
    · rw [y_A]; linarith
    · rw [y_B]; linarith
    · rw [y_4]; linarith
    · rw [y_5]; linarith
  · rw [e, y_4]; intro h; linarith

theorem pair_2 (hs : Far s) (hs' : Far s') : Pair (-(5 / 2)) (-1) (foldX s s' 2) s (5 / 2 + s') s' :=
  ⟨hs, hs', .inr ⟨rfl, rfl⟩, by show -(5 / 2) - s = _; ring, by ring⟩

theorem pair_3 (hs : Far s) (hs' : Far s') : Pair (5 / 2) 1 (foldX s s' 3) s' (-(5 / 2) - s) s :=
  ⟨hs', hs, .inl ⟨rfl, rfl⟩, by show 5 / 2 + s' = _; ring, by ring⟩

/-- The four steps of a leader that breaks; `z` is its height, `v` that of the other leader. -/
inductive Goes (r z v T : ℝ) : ℝ → ℝ → Prop
  | done : T + 1 ≤ z → v = z → Goes r z v T (1 / 2) z
  | back : r = 1 / 2 → z < T + 1 ∨ v ≠ z → Goes r z v T (2 / 5) z
  | rise : r = 2 / 5 → z < T + 1 → v ≤ z → Goes r z v T (2 / 5) (T + 1)
  | join : r = 2 / 5 → T + 1 ≤ v → z < v → Goes r z v T (2 / 5) v

theorem Goes.far {r z v r' z' : ℝ} (h : Goes r z v T r' z') : Far r' := by
  cases h
  · exact far_half
  all_goals exact far_two

/-- The grid step of a leader that breaks. -/
theorem goes_step {σ e ε u r u' r' v z r₁ z₁ : ℝ} {Q : GridView 2} {k : Fin 2} {t : ℝ × ℝ} (g : Goes r z v T r₁ z₁)
    (hp : Pair e ε u r u' r') (hmem : ((u', v - z), k) ∈ Q)
    (hall : ∀ l ∈ Q, Other 6 e l → l = ((u', v - z), k)) (ht : BreakAt σ 6 Q e u (T - z) t) :
    t = (e + ε * r₁, z₁ - z) := by
  cases g with
  | done h1 h3 => rw [break_done hp hall ht (by linarith) (by linarith), sub_self]
  | back h1 h3 =>
    subst h1
    rw [break_back hp hmem ht (h3.imp (fun h => by linarith) fun h h' => h (by linarith)), sub_self]
  | rise h1 h3 h4 =>
    subst h1
    rw [break_rise hp hall ht (by linarith) (by linarith), hp.at_]; congr 1; ring
  | join h1 h3 h4 =>
    subst h1
    rw [break_join hp hmem hall ht (by linarith) (by linarith), hp.at_]

/-- Leader `2` breaks. -/
theorem dest_2 (hs : Far s) (hs' : Far s') (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T)
    {r₁ z₁ : ℝ} (g : Goes s a b T r₁ z₁) :
    worldDest 1 (cexPos (spotX s s') (lev c p q a b) 2) (sees (spotX s s') (lev c p q a b) 2) =
      pt (-(1 / 2) - r₁) z₁ := by
  refine dest_of hs hs' hB (uneven_lev ha) 2 ?_ fun Q t hQ ht => ?_
  · rw [fold_left g.far]; exact cell_spot g.far hs' 2
  · obtain ⟨h1, h3, h4⟩ := lead_breaks hs hs' (o := 3) (fun h => h.1 rfl) (by unfold IsFoll; decide)
      (pair_2 hs hs') rfl (by decide) (fun h => h.2 rfl) hQ (top_lev hT _).1 (top_lev hT _).2 ht
    rw [fold_left g.far]
    simp only [y_2, y_3] at h1 h3 h4 ⊢
    rw [goes_step g (pair_2 hs hs') h3 h4 h1]; congr 1; ring

/-- Leader `3` breaks. -/
theorem dest_3 (hs : Far s) (hs' : Far s') (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T)
    {r₁ z₁ : ℝ} (g : Goes s' b a T r₁ z₁) :
    worldDest 1 (cexPos (spotX s s') (lev c p q a b) 3) (sees (spotX s s') (lev c p q a b) 3) =
      pt (1 / 2 + r₁) z₁ := by
  refine dest_of hs hs' hB (uneven_lev ha) 3 ?_ fun Q t hQ ht => ?_
  · rw [fold_right g.far]; exact cell_spot hs g.far 3
  · obtain ⟨h1, h3, h4⟩ := lead_breaks hs hs' (o := 2) (fun h => h.2 rfl) (by unfold IsFoll; decide)
      (pair_3 hs hs') rfl (by decide) (fun h => h.1 rfl) hQ (top_lev hT _).1 (top_lev hT _).2 ht
    rw [fold_right g.far]
    simp only [y_2, y_3] at h1 h3 h4 ⊢
    rw [goes_step g (pair_3 hs hs') h3 h4 h1]; congr 1; ring

theorem dest_all (hp : p ≤ a) (hq : q ≤ a) (ha : -3 < a) (i : Fin 6) :
    worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) (lev c p q a a) i)
      (sees (spotX (1 / 2) (1 / 2)) (lev c p q a a) i) = pt (spotX (1 / 2) (1 / 2) i) a := by
  have h := dest_rise (y := lev c p q a a) (by rw [y_2, y_3]) (fun j => ?_) (uneven_lev ha) i
  · rwa [y_2] at h
  · rw [y_2]
    rcases all_cases (c := c) j with rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [y_A]
    · rwa [y_B]
    · rw [y_2]
    · rw [y_3]
    · rw [y_4]; exact ha.le
    · rw [y_5]; exact ha.le

section turns

variable {K : ℕ} {L M : Finset (Fin 6)} {t u v w : Option P} {r₁ z₁ : ℝ}

theorem Go.stay (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u v w)) (hs : Far s) (hs' : Far s')
    (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (i : Fin 6) (hi : IsFoll i) (h0 : pend c t u v w i = none) :
    Go K (insert i L) (insert i M) (spotX s s') (lev c p q a b) (pend c t u v w) :=
  h.turn (bad_lev hs ha) i h0 (dest_foll hs hs' hB (uneven_lev ha) hi) (stay_x _ _ _ _ rfl)
    (stay_y _ _ _ _ _ _ _ rfl) rfl rfl

theorem Go.turn2 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u none w)) (hs : Far s) (hs' : Far s')
    (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T) (g : Goes s a b T r₁ z₁) :
    Go K (insert 2 L) (insert 2 M) (spotX r₁ s') (lev c p q z₁ b) (pend c t u none w) :=
  h.turn (bad_lev hs ha) 2 (t_2 ..) (dest_2 hs hs' hB ha hT g) (out_2 ..) (set_2 ..) rfl rfl

theorem Go.turn3 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u v none)) (hs : Far s) (hs' : Far s')
    (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T) (g : Goes s' b a T r₁ z₁) :
    Go K (insert 3 L) (insert 3 M) (spotX s r₁) (lev c p q a z₁) (pend c t u v none) :=
  h.turn (bad_lev hs ha) 3 (t_3 ..) (dest_3 hs hs' hB ha hT g) (out_3 ..) (set_3 ..) rfl rfl

theorem Go.look2 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u none w)) (hs : Far s) (hs' : Far s')
    (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T) (g : Goes s a b T r₁ z₁) :
    Go K (insert 2 L) M (spotX s s') (lev c p q a b) (pend c t u (some (pt (-(1 / 2) - r₁) z₁)) w) :=
  h.look (bad_lev hs ha) 2 (t_2 ..) (dest_2 hs hs' hB ha hT g) rfl (aim_2 ..)

theorem Go.look3 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u v none)) (hs : Far s) (hs' : Far s')
    (hB : s ≠ 1 / 2 ∨ s' ≠ 1 / 2) (ha : -3 < a) (hT : TopF p q T) (g : Goes s' b a T r₁ z₁) :
    Go K (insert 3 L) M (spotX s s') (lev c p q a b) (pend c t u v (some (pt (1 / 2 + r₁) z₁))) :=
  h.look (bad_lev hs ha) 3 (t_3 ..) (dest_3 hs hs' hB ha hT g) rfl (aim_3 ..)

theorem Go.end2 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u (some (pt (-(1 / 2) - r₁) z₁)) w))
    (hs : Far s) (ha : -3 < a) :
    Go K L (if 2 ∈ L then insert 2 M else M) (spotX r₁ s') (lev c p q z₁ b) (pend c t u none w) :=
  h.arrive (bad_lev hs ha) 2 _ _ (t_2 ..) (out_2 ..) (set_2 ..) (aim_2 ..) rfl

theorem Go.end3 (h : Go K L M (spotX s s') (lev c p q a b) (pend c t u v (some (pt (1 / 2 + r₁) z₁))))
    (hs : Far s) (ha : -3 < a) :
    Go K L (if 3 ∈ L then insert 3 M else M) (spotX s r₁) (lev c p q a z₁) (pend c t u v none) :=
  h.arrive (bad_lev hs ha) 3 _ _ (t_3 ..) (out_3 ..) (set_3 ..) (aim_3 ..) rfl

/-- `B` ends its *Move*. -/
theorem Go.endB (h : Go K L M (spotX s s') (lev c p q a b) (pend c t (some (pt (xA (!c)) z₁)) v w))
    (hs : Far s) (ha : -3 < a) :
    Go K L (if rB c ∈ L then insert (rB c) M else M) (spotX s s') (lev c p z₁ a b) (pend c t none v w) :=
  h.arrive (bad_lev hs ha) (rB c) _ _ (t_B ..) (stay_x _ _ _ _ (x_B ..)) (set_B ..) (aim_B ..) rfl

/-- The break is complete: `A` looks and starts to rise. -/
theorem Go.riseA (h : Go K L M (spotX (1 / 2) (1 / 2)) (lev c p q a a) (pend c none u v w)) (hp : p ≤ a)
    (hq : q ≤ a) (ha : -3 < a) :
    Go K (insert (rA c) L) M (spotX (1 / 2) (1 / 2)) (lev c p q a a) (pend c (some (pt (xA c) a)) u v w) :=
  h.look (bad_lev far_half ha) (rA c) (t_A ..) ((dest_all hp hq ha _).trans (by rw [x_A])) rfl (aim_A ..)

/-- `A` is seen on its way up. -/
theorem Go.wayA (h : Go K L M (spotX s s') (lev c p q a b) (pend c (some (pt (xA c) z₁)) u v w)) (hs : Far s)
    (ha : -3 < a) {y : ℝ} (h1 : p ≤ y) (h3 : y < z₁) :
    Go K L M (spotX s s') (lev c y q a b) (pend c (some (pt (xA c) z₁)) u v w) := by
  refine h.progress (bad_lev hs ha) (rA c) (t_A ..) (xA c) y ?_ (stay_x _ _ _ _ (x_A ..)) (set_A ..)
  have h4 : 0 < z₁ - p := by linarith
  rw [segment_eq_image']
  refine ⟨(y - p) / (z₁ - p), ⟨div_nonneg (by linarith) h4.le, (div_le_one h4).2 (by linarith)⟩, ?_⟩
  refine eq_pt ?_ ?_
  · simp [cexPos, x_A]
  · simp only [cexPos, y_A, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt_one, smul_eq_mul]
    field_simp; ring

end turns

/-- The state at the beginning of a round: the leaders are `2/5` out at the height `Y`; `A` waits at `a`; `B` is
`1/4` below the leaders, on its way to their height. -/
def Ready (K : ℕ) (c : Bool) (Y a : ℝ) : Prop :=
  Go K ∅ ∅ (spotX (2 / 5) (2 / 5)) (lev c a (Y - 1 / 4) Y Y) (pend c none (some (pt (xA (!c)) Y)) none none)

theorem two_ne : (2 / 5 : ℝ) ≠ 1 / 2 := by norm_num

/-- **One round.**  The break is complete for a moment, only `A` sees it, and an outdated aim of leader `2` spoils
it.  Then everything is as before, `3/4` higher and with `A` and `B` exchanged; one more epoch is over. -/
theorem Ready.next {K : ℕ} {c : Bool} {Y a : ℝ} (h : Ready K c Y a) (ha : -1 ≤ a) (haY : a ≤ Y - 1 / 4) :
    Ready (K + 1) (!c) (Y + 3 / 4) Y := by
  have hY : -3 < Y := by linarith
  have hZ : -3 < Y + 3 / 4 := by linarith
  have T1 : TopF a (Y - 1 / 4) (Y - 1 / 4) := ⟨.inr rfl, haY, le_rfl, by linarith⟩
  have T2 : TopF a Y Y := ⟨.inr rfl, by linarith, le_rfl, hY⟩
  have eZ : Y - 1 / 4 + 1 = Y + 3 / 4 := by ring
  have h := Go.stay h far_two far_two (.inl two_ne) hY (rA c) (foll_A c) (t_A ..)
  have h := h.stay far_two far_two (.inl two_ne) hY 4 ⟨by decide, by decide⟩ (t_4 ..)
  have h := h.stay far_two far_two (.inl two_ne) hY 5 ⟨by decide, by decide⟩ (t_5 ..)
  have h := h.turn2 far_two far_two (.inl two_ne) hY T1 (.rise rfl (by linarith) le_rfl)
  rw [eZ] at h
  have h := h.turn3 far_two far_two (.inl two_ne) hZ T1 (.join rfl eZ.le (by linarith))
  have h := h.turn2 far_two far_two (.inl two_ne) hZ T1 (.done eZ.le rfl)
  have h := h.look3 far_half far_two (.inr two_ne) hZ T1 (.done eZ.le rfl)
  have h := h.endB far_half hZ
  have h := h.stay far_half far_two (.inr two_ne) hZ (rB c) (foll_B c) (t_B ..)
  have h := h.look2 far_half far_two (.inr two_ne) hZ T2 (.back rfl (.inl (by linarith)))
  have h := h.end3 far_half hZ
  have h := h.riseA (by linarith) (by linarith) hZ
  have h := h.end2 far_half hZ
  have h := h.turn3 far_two far_half (.inl two_ne) hZ T2 (.back rfl (.inl (by linarith)))
  have h := h.wayA far_two hZ (y := Y + 3 / 4 - 1 / 4) (by linarith) (by linarith)
  rw [lev_swap, pend_swap] at h
  have key : ∀ {L M}, M = Finset.univ → Go K L M (spotX (2 / 5) (2 / 5))
      (lev (!c) Y (Y + 3 / 4 - 1 / 4) (Y + 3 / 4) (Y + 3 / 4))
      (pend (!c) none (some (pt (xA c) (Y + 3 / 4))) none none) → Ready (K + 1) (!c) (Y + 3 / 4) Y := by
    rintro L M rfl h
    unfold Ready
    rw [Bool.not_not]
    exact Occ.epoch h
  refine key ?_ h
  cases c <;> decide

/-- **The run enters the rounds.** -/
theorem ready_zero : Ready 0 true 0 (-1) := by
  have h0 : Go 0 ∅ ∅ (spotX (1 / 2) (2 / 5)) (lev true (-1) (-1) 0 (-(1 / 4))) (pend true none none none none) := by
    have e : pend true none none none none = fun _ => none := by funext j; fin_cases j <;> rfl
    rw [e]; exact Go.start
  have h3 : (-3 : ℝ) < 0 := by norm_num
  have T1 : TopF (-1) (-1) (-1) := ⟨.inl rfl, le_rfl, le_rfl, by norm_num⟩
  have T2 : TopF (-1) (-(1 / 4)) (-(1 / 4)) := ⟨.inr rfl, by norm_num, le_rfl, by norm_num⟩
  have h := h0.look2 far_half far_two (.inr two_ne) h3 T1 (.back rfl (.inr (by norm_num)))
  have h := h.turn3 far_half far_two (.inr two_ne) h3 T1 (.join rfl (by norm_num) (by norm_num))
  have h := h.turn3 far_half far_two (.inr two_ne) h3 T1 (.done (by norm_num) rfl)
  -- robot `1` is `A` of the next step
  rw [lev_swap, pend_swap] at h
  have h := h.riseA (by norm_num) (by norm_num) h3
  have h := h.end2 far_half h3
  have h := h.wayA far_two h3 (y := -(1 / 4)) (by norm_num) (by norm_num)
  rw [lev_swap, pend_swap] at h
  have h := h.turn3 far_two far_half (.inl two_ne) h3 T2 (.back rfl (.inl (by norm_num)))
  have h := Occ.forget h
  unfold Ready
  rw [zero_sub]
  exact h

/-- The rounds go on for ever. -/
theorem ready_all : ∀ K : ℕ, ∃ c Y a, -1 ≤ a ∧ a ≤ Y - 1 / 4 ∧ Ready K c Y a
  | 0 => ⟨true, 0, -1, le_rfl, by norm_num, ready_zero⟩
  | K + 1 => by
    obtain ⟨c, Y, a, h1, h3, h⟩ := ready_all K
    exact ⟨_, _, _, by linarith, by linarith, h.next h1 h3⟩

/-- **For every number of epochs an admitted run is in the break all the time.** -/
theorem bad_run (K : ℕ) :
    ∃ r : Run, EAdmitted (axesAt 1) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧ (∀ u ≤ N, Bad (r.posAt u)) ∧
      ∃ y : Fin 6 → ℝ, y 3 = y 2 ∧ r.posAt N = cexPos (spotX (2 / 5) (2 / 5)) y := by
  obtain ⟨c, Y, a, h1, h3, h⟩ := ready_all K
  obtain ⟨r, hr, N, hE, hb, e⟩ := Occ.admitted h (bad_lev far_two (by linarith))
  exact ⟨r, hr, N, hE, hb, _, (y_3 ..).trans (y_2 ..).symm, e⟩

/-! ## What the bad places exclude -/

theorem bad_lead {p : Fin 6 → P} (h : Bad p) :
    ∃ s, Far s ∧ fold 6 ((p 2 0 - 0) / 1) = -(5 / 2) - s := by
  obtain ⟨⟨s, hs, e⟩, -⟩ := h
  exact ⟨s, hs, by rw [sub_zero, div_one, e, fold_left hs]⟩

theorem not_near {s : ℝ} (hs : Far s) : ¬ Near (-(5 / 2) - s) (-(5 / 2)) := fun h => by
  have := (abs_lt.1 h).1
  linarith [hs.1]

theorem Bad.not_clean {p g : Fin 6 → P} (h : Bad p) : ¬ Clean 1 0 p g col6 := fun hc => by
  obtain ⟨s, hs, e⟩ := bad_lead h
  have e' : (shape 6 1 0 p 2).1 = -(5 / 2) - s := e
  have := hc.2.1 (-(5 / 2)) 2 ⟨(base_six _).2 (.inr rfl), by rw [e']; exact wide_l hs⟩
  rw [e'] at this
  exact not_near hs this

theorem Bad.not_row {p g : Fin 6 → P} (h : Bad p) : ¬ RowPhase p g := fun ⟨_, _, _, hr⟩ => h.2 (hr.row 4 2)

theorem Bad.not_grid {p : Fin 6 → P} (h : Bad p) (hF : IsFrame 6 1 0 (Finset.univ.image p)) :
    ¬ IsGrid 6 1 0 (Finset.univ.image p) := fun hG => by
  obtain ⟨s, hs, e⟩ := bad_lead h
  obtain ⟨k, hk⟩ := frame_cells (by norm_num) hF
  obtain ⟨q, hq, hc⟩ := hG.2 0 (by norm_num)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hb : ((0 : ℕ) : ℝ) - half 6 = -(5 / 2) := by rw [half_six]; norm_num
  have hB : Base 6 (-(5 / 2)) := (base_six _).2 (.inr rfl)
  rcases hc with ⟨-, hn⟩ | ⟨h1, -⟩
  · rw [hb] at hn
    have c1 : FCol 6 0 (fold 6 ((p j 0 - 0) / 1)) := .inl ⟨by rw [hb]; exact hB, by rw [hb]; exact wide_of_near hn⟩
    have c2 : FCol 6 0 (fold 6 ((p 2 0 - 0) / 1)) := .inl ⟨by rw [hb]; exact hB, by rw [hb, e]; exact wide_l hs⟩
    have : j = 2 := k.injective (Fin.ext (((hk j).index (by norm_num) c1).trans
      ((hk 2).index (by norm_num) c2).symm))
    rw [this, e] at hn
    exact not_near hs hn
  · exact h1 (by rw [hb]; exact hB)

theorem start_frame : IsFrame wd.1.n 1 0 (Finset.univ.image wd.1.start) := frame_spot far_half far_two _

theorem run_framed {r : Run} (hr : EAdmitted (axesAt 1) wd.1 r) (t : ℕ) :
    Framed 1 0 (r.posAt t) (aimAt r t) :=
  framed_from hr (by decide) two_colours
    (p2_enter 1 one_pos wd r hr (by decide) two_colours 1 0 0 (by rw [(run_start hr).1]; exact start_frame))
    t (Nat.zero_le t)

theorem start_breaks {r : Run} (hr : EAdmitted (axesAt 1) wd.1 r) : Breaking 1 0 (r.posAt 0) := by
  rw [(run_start hr).1]
  have ex : ∀ j, (shape 6 1 0 (cexPos (spotX (1 / 2) (2 / 5)) (highs (-1) (-1) 0 (-(1 / 4)))) j).1 =
      foldX (1 / 2) (2 / 5) j := fun j => by
    show fold 6 ((pt _ _ 0 - 0) / 1) = _
    rw [pt_zero, sub_zero, div_one, fold_spot far_half far_two]
  have hp := pair_2 far_half far_two
  refine ⟨⟨-(5 / 2), (2 : Fin 6), ⟨hp.base, ?_⟩, ?_⟩, (0 : Fin 6), (4 : Fin 6), ?_, ?_, ?_⟩
  · refine (ex 2).symm ▸ wide_l far_half
  · refine (ex 2).symm ▸ hp.out
  · refine (ex 0).symm ▸ inner_of (baseX_foll (j := 0) ⟨by decide, by decide⟩).1
  · refine (ex 4).symm ▸ inner_of (baseX_foll (j := 4) ⟨by decide, by decide⟩).1
  · show pt _ (-1) 1 ≠ pt _ (-3) 1
    rw [pt_one, pt_one]; norm_num

end Spoil

/-- **`BreakEnds` is false**: a break need not end in any number of epochs. -/
theorem not_break_ends : ¬ BreakEnds := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, -⟩ := Spoil.bad_run (C * epochs 1 Spoil.wd.1)
  obtain ⟨u, -, hu, h | h⟩ := h 1 one_pos Spoil.wd (by decide) Spoil.two_colours r hr 1 0 Spoil.start_frame 0
    (Spoil.start_breaks hr) N hE
  · exact (hb u hu).not_clean h
  · exact (hb u hu).not_row h

/-- `P5_settle` is false. -/
theorem not_P5_settle : ¬ P5_settle := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, -⟩ := Spoil.bad_run (C * epochs 1 Spoil.wd.1)
  exact (hb N le_rfl).not_grid (Spoil.run_framed hr N).isFrame
    (h 1 one_pos Spoil.wd (by decide) Spoil.two_colours r hr 0 1 0
      (fun t _ => (Spoil.run_framed hr t).isFrame) N hE N le_rfl)

/-- `P5_grid` is false. -/
theorem not_P5_grid : ¬ P5_grid := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, -⟩ := Spoil.bad_run (C * epochs 1 Spoil.wd.1)
  obtain ⟨α, c, h⟩ := h 1 one_pos Spoil.wd (by decide) Spoil.two_colours r hr N hE
  have hG := h N le_rfl
  have hF := (Spoil.run_framed hr N).isFrame
  have hF' : IsFrame Spoil.wd.1.n α c (Finset.univ.image (r.posAt N)) := by
    refine ⟨hG.1, fun i hi => ?_⟩
    obtain ⟨q, hq, hc⟩ := hG.2 i hi
    refine ⟨q, hq, ?_⟩
    rcases hc with ⟨hb, hn⟩ | hc
    · exact .inl ⟨hb, wide_of_near hn⟩
    · exact .inr hc
  obtain ⟨rfl, rfl⟩ := frame_same (by decide) hF hF'
  exact (hb N le_rfl).not_grid hF hG

/-- `P7_main` is false: no bound `O(epochs)` holds for the third revision. -/
theorem not_P7_main : ¬ P7_main := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, y, e, hy⟩ := Spoil.bad_run (C * epochs 1 Spoil.wd.1)
  obtain ⟨a, ha, -, _, R, hR, -, hin⟩ := (h 1 one_pos Spoil.wd).2 r hr N hE
  have hne := (hb N le_rfl).2
  -- the robots `2`, `3` and `4` have the colour `1`, so they are on one line
  obtain ⟨b, hR⟩ := hR (1 : Fin 2)
  have on : ∀ i : Fin 6, col6 i = 1 → a 0 * r.posAt N i 0 + a 1 * r.posAt N i 1 = b := by
    intro i hi
    have h1 : r.posAt N i ∈ R (col6 i) := hin i
    rw [hi, hR] at h1
    exact h1
  have h2 := on 2 rfl
  have h3 := on 3 rfl
  have h4 := on 4 rfl
  rw [hy] at h2 h3 h4 hne
  simp only [cexPos, pt_zero, pt_one] at h2 h3 h4 hne
  change a 0 * (-(1 / 2) - 2 / 5) + _ = _ at h2
  change a 0 * (1 / 2 + 2 / 5) + _ = _ at h3
  rw [e] at h3
  have a0 : a 0 = 0 := by linarith
  rw [a0] at h2 h4
  have a1 : a 1 = 0 := by
    have : a 1 * (y 4 - y 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  exact ha (funext fun k => by fin_cases k <;> assumption)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
