module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair

@[expose] public section

/-!
# "Centre first" cannot be completed as it stands: robots without a dominator stay for ever

Hub task 7035, after `SteeringForced.lean` (#7008) and `HiddenPair.lean` (#7028).  Source of the survey row:
[Pramanick2026Mutual], publisher PDF, Theorem 1, p. 486; mobility faults at arbitrary times, pp. 472, 474.
The rule "centre first" is our own, not the printed algorithm, and nothing here speaks for or against
Theorem 1.  No survey row is booked.

**The question.**  The task asks for a program that realises steps 1 to 5 of the rule with the clauses
`BoundedHops` of #7028, and an assembly to the row.

**Answer: no such program solves the variant.**  Step 4 says that a robot which does not see the stuck
centre hops perpendicular to its line to the `block` robot that *dominates all others it sees*, and
*stays if there is none* (`DominatorHop.best`).  Dominators need not exist: two block robots at a large
angle do not dominate each other.  In the start `stuckStart` (nine robots, integer coordinates)
* robot 0 is balanced, and faulty from time 0 like all robots except 3 and 4;
* the robots 3 and 4 are not faulty, do not see robot 0 and do not see each other;
* each of them sees three block robots, and none of these dominates the other two.

The start is admitted for every program (`stuck_admitted`).  In every run from it that obeys `BoundedLevels`,
nobody ever moves (`stuck_stays`): so 3 and 4 stay hidden from each other for ever, whatever the colours, the
number of levels, the stopping rule, the frames and the schedule are.

| robot | point | | robot | point | |
|---|---|---|---|---|---|
| 0 | (0, 0) | centre | 5 | (5, 4) | block, opposite to 6 |
| 1 | (4, 0) | block, hides 0 from 3 | 6 | (-10, -8) | block |
| 2 | (-5, 0) | block, hides 0 from 4 | 7 | (15, 12) | behind 5 |
| 3 | (10, 0) | not faulty | 8 | (-30, -24) | behind 6 |
| 4 | (-13, 0) | not faulty | | | |

**What a repair must do.**  In a solver one of the robots 3 and 4 moves in every admitted run from this start
that has these faults (`solver_moves`), although it has no dominator.  The clause `best` cannot
simply be dropped, by `not_hiddenSafe` of `HiddenPair.lean`.  So a robot without a dominator needs another
rule, for example a direction chosen in another way, or a signal which block robot hides the centre.
`LevelStep` alone, with `HiddenHop`, is *not* refuted here: it allows robot 3 to hop perpendicular to its line
to robot 1.  But robot 3 cannot tell from the positions alone that robot 1 is the right one (argued).

## Status

| source | Lean name | status |
|---|---|---|
| own, the start | `stuckInt`, `stuckStart` | DEFINED |
| own, robot 0 is balanced; 3 and 4 do not see it nor each other | `stuck_balanced`, `stuck_hidden`, `stuck_pair` | PROVED |
| own, 3 and 4 have no dominator | `stuck_no_dominator` | PROVED (hypothesis: the robots other than 3 and 4 are at their places) |
| own, the bounded rule never moves a robot | `stuck_stays` | PROVED (hypotheses: `BoundedLevels`, the first two clauses of `Levels`, the robots other than 3 and 4 stand still) |
| own, a fair run for every program, team, start and fault data | `exists_syncRun` | PROVED (generalises `exists_syncRun3` of the model file) |
| own, the start with these faults is admitted for every program | `stuck_admitted` | PROVED |
| own, in a solver robot 3 or robot 4 moves | `solver_moves` | PROVED (hypothesis: the goal is reached) |
| own, a family that obeys the bounded rule does not solve the variant | `not_bounded_and_goal`, `not_bounded_and_spread` | PROVED |
| #7035, the colour table, the stopping rule, the number of levels | none | NOT STATED (no table for the rule as given can work) |
| #7035, assembly to the row | none | NOT STATED (its hypotheses would contradict each other, `not_bounded_and_goal`) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.CentreFirst

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair

noncomputable section

/-! ## The start -/

/-- The start in integers; robot 0 is the centre, 3 and 4 are the robots without a dominator. -/
def stuckInt : Fin 9 → ℤ × ℤ :=
  ![(0, 0), (4, 0), (-5, 0), (10, 0), (-13, 0), (5, 4), (-10, -8), (15, 12), (-30, -24)]

/-- The start. -/
def stuckStart : Config 9 := ipc stuckInt

/-- The robot on the other side of robot 0. -/
def stuckOpp : Fin 9 → Fin 9 := ![0, 2, 1, 4, 3, 6, 5, 8, 7]

theorem stuckInt_injective : Function.Injective stuckInt := by
  have : ∀ i j, stuckInt i = stuckInt j → i = j := by decide +kernel
  exact fun i j => this i j

theorem stuckStart_injective : Function.Injective stuckStart := ip_injective.comp stuckInt_injective

/-- Robot 0 is balanced. -/
theorem stuck_balanced : Balanced stuckStart 0 := by
  have inv : Function.Involutive stuckOpp := by
    have : ∀ i, stuckOpp (stuckOpp i) = i := by decide +kernel
    exact this
  have h : ∀ i, i ≠ 0 → IB (stuckInt i) (stuckInt 0) (stuckInt (stuckOpp i)) := by decide +kernel
  exact ⟨inv.toPerm stuckOpp, fun i hi => sbtw_int.2 (h i hi)⟩

/-- The robots 3 and 4 do not see robot 0. -/
theorem stuck_hidden {z : Fin 9} (hz : z = 3 ∨ z = 4) : ¬ SeesOpaque stuckStart z 0 := by
  have h : ∀ z : Fin 9, z = 3 ∨ z = 4 → ∃ l, IB (stuckInt z) (stuckInt l) (stuckInt 0) := by
    decide +kernel
  obtain ⟨l, hl⟩ := h z hz
  exact not_sees_of_sbtw (s := ipc stuckInt) (sbtw_int.2 hl)

/-- The robots 3 and 4 do not see each other. -/
theorem stuck_pair : ¬ SeesOpaque stuckStart 3 4 := by
  have h : IB (stuckInt 3) (stuckInt 0) (stuckInt 4) := by decide +kernel
  exact not_sees_of_sbtw (s := ipc stuckInt) (sbtw_int.2 h)

/-- No robot is the midpoint of two others. -/
theorem stuck_no_midpoint {a b c : Fin 9} (hab : a ≠ b) :
    stuckStart c ≠ Equiv.pointReflection (stuckStart b) (stuckStart a) := by
  have h : ∀ a b c : Fin 9, a ≠ b → ¬ ((stuckInt c).1 = (stuckInt b).1 + (stuckInt b).1 - (stuckInt a).1 ∧
      (stuckInt c).2 = (stuckInt b).2 + (stuckInt b).2 - (stuckInt a).2) := by decide +kernel
  intro e
  rw [pointReflection_eq] at e
  have e0 := congrArg (fun p : P => p 0) e
  have e1 := congrArg (fun p : P => p 1) e
  simp only [stuckStart, ipc, ip, PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
  exact h a b c hab ⟨by exact_mod_cast e0, by exact_mod_cast e1⟩

/-- **The robots 3 and 4 have no dominator**: for every block robot `b` that such a robot `z` sees there
is another one, `b₁`, which `b` does not dominate.  In integers. -/
theorem stuck_none : ∀ z : Fin 9, z = 3 ∨ z = 4 → ∀ b : Fin 9,
    (∀ l, ¬ IB (stuckInt z) (stuckInt l) (stuckInt b)) →
    (∀ l, ¬ IB (stuckInt b) (stuckInt l) (stuckInt 0)) →
    (∃ x, IB (stuckInt x) (stuckInt b) (stuckInt 0)) →
    ∃ b₁ : Fin 9, (b₁ ≠ 3 ∧ b₁ ≠ 4) ∧ (∀ l, ¬ IB (stuckInt z) (stuckInt l) (stuckInt b₁)) ∧
      (∀ l, ¬ IB (stuckInt b₁) (stuckInt l) (stuckInt 0)) ∧
      (∃ x, IB (stuckInt x) (stuckInt b₁) (stuckInt 0)) ∧ b₁ ≠ b ∧ ¬ 0 < idom stuckInt z b b₁ := by
  decide +kernel

/-- **No hop of the bounded rule starts at 3 or 4**, wherever it would lead, as long as the other robots
are at their places. -/
theorem stuck_no_dominator {s' : Config 9} (hs : ∀ j, j ≠ 3 → j ≠ 4 → s' j = stuckStart j) {z : Fin 9}
    (hz : z = 3 ∨ z = 4) (b : Fin 9) : ¬ DominatorHop stuckStart s' stuckStart 0 z b := by
  intro hb
  have inj := stuckInt_injective
  obtain ⟨b₁, x1, x2, x3, x4, x5, x6⟩ := stuck_none z hz b ((sees_int inj).1 hb.seen.2)
    ((sees_int inj).1 hb.block.1) (hb.block.2.2.imp fun _ => sbtw_int.1)
  have hne : b₁ ≠ z := by
    rcases hz with e | e
    · rw [e]; exact x1.1
    · rw [e]; exact x1.2
  rcases hb.best b₁ ⟨stuckStart_injective.ne hne, (sees_int inj).2 x2⟩
    ⟨(sees_int inj).2 x3, hs b₁ x1.1 x1.2, x4.imp fun _ => sbtw_int.2⟩ with e | e
  · exact x5 e
  · exact x6 (dominates_int.1 e)

/-! ## The bounded rule never moves a robot -/

/-- **Nobody ever moves.**  Positions that are cut into levels with bounded hops, begin at `stuckStart`, and in
which all robots except 3 and 4 stand still, are constant. -/
theorem stuck_stays {pos : ℕ → Config 9} {T : ℕ → ℕ} (h0 : T 0 = 0)
    (hc : ∀ t, ∃ h, T h ≤ t ∧ t ≤ T (h + 1)) (hB : BoundedLevels pos T) (hs : pos 0 = stuckStart)
    (hd : ∀ t i, i ≠ 3 → i ≠ 4 → pos t i = pos 0 i) : ∀ t, pos t = pos 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rfl
    -- a level that begins before `t`
    obtain ⟨h, h1, h2⟩ : ∃ h, t ≤ T (h + 1) ∧ T h < t := by
      classical
      have ex : ∃ h, t ≤ T (h + 1) := (hc t).imp fun _ h => h.2
      refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
      · rw [e, h0]; exact ht
      · have h3 := Nat.find_min ex (Nat.sub_lt e one_pos)
        rw [show Nat.find ex - 1 + 1 = Nat.find ex from Nat.sub_add_cancel e] at h3
        exact not_le.1 h3
    obtain ⟨τ, B⟩ := hB h t h2.le h1
    have ha : pos (T h) = stuckStart := (ih _ h2).trans hs
    have hf : ∀ j, j ≠ 3 → j ≠ 4 → pos t j = stuckStart j := fun j h3 h4 => by rw [hd t j h3 h4, hs]
    funext i
    by_contra hm
    have hm' : pos t i ≠ pos (T h) i := by rwa [ha, ← hs]
    obtain ⟨t1, t2⟩ := B.time i hm'
    have t3 : τ i ≠ t := fun e => hm' (by
      have := B.still i _ hm' t1 le_rfl
      rwa [e] at this)
    have hq : pos (τ i) = stuckStart := (ih _ (lt_of_le_of_ne t2 t3)).trans hs
    have hi : i = 3 ∨ i = 4 := by
      by_contra hn
      rw [not_or] at hn
      exact hm (hd t i hn.1 hn.2)
    have hR := B.hidden 0 i (by rw [ha]; exact stuck_balanced)
      (by rw [ha]; exact hf 0 (by decide) (by decide)) (by rw [ha]; exact stuck_hidden hi) hm'
    obtain ⟨b, hb⟩ := hR.hop
    rw [ha, hq] at hb
    exact stuck_no_dominator hf hi b hb

/-! ## The start is admitted for every program -/

/-- The synchronous configurations of a program (every robot active in every round, compass frames). -/
def syncConf {k : ℕ} {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)
  | 0 => c₀
  | t + 1 => step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
      Set.univ (Compose.compassAdv k) (syncConf alg c₀ t)

/-- **A fair mobility run exists for every program, start and fault data**: the events of the synchronous
rounds, with the given faults.  (For three robots: `exists_syncRun3`.) -/
theorem exists_syncRun {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes_mobility_async k) (w : PlaneInstance k)
    (d : PlaneEvents.MobilityData k) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg,
      r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w ∧
      parts_mobility_async.framesOkRun axes_mobility_async alg r.adv ∧ r.data = d ∧
      PlaneEvents.MRun.Fair r := by
  let axes := axes_mobility_async
  let c₀ := PlaneInstance.initialConf axes alg rfl w
  let ex : Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) :=
    { conf := syncConf alg c₀, sched := fun _ => Set.univ,
      adv := fun _ => Compose.compassAdv k, step_eq := fun _ => rfl }
  let wex := ex.toW (Assemble.PlaneEvents.planePaths_plain (alg.noKeep_of_axes rfl))
  have hfair : ex.sched.Fair := fun i t => ⟨t, le_rfl, Set.mem_univ i⟩
  have hframes : parts_mobility_async.framesOkRun axes alg ex.adv :=
    fun _ _ => Compose.framesOf_compassFrame_mem axes.frames
  obtain ⟨hc0, hfr, -, hfairE, -⟩ := parts_mobility_async.eventAdmitted_wrun (axes := axes)
    hk rfl (alg.noHalt_of_axes rfl) (c₀ := c₀) wex rfl hfair hframes
  let r : PlaneMobilityRun axes alg := { toERun := wex.run, data := d }
  refine ⟨r, hc0, hfr, rfl, fun i T => ?_⟩
  have hnh : ¬ PlaneEventRun.Halts wex.run i := by
    rintro ⟨t, h, -⟩
    exact absurd h (by decide)
  obtain ⟨t, ht, he, y, hy⟩ := hfairE i (Set.notMem_empty i) hnh T
  refine ⟨t, ht, he, ?_⟩
  have hk : phaseKind ((r.state t).phase i) = 2 := by
    rw [mrun_phaseKind r t i]
    exact (congrArg phaseKind hy).trans rfl
  cases hp : (r.state t).phase i with
  | idle => rw [hp] at hk; simp [phaseKind] at hk
  | looked a cf => rw [hp] at hk; simp [phaseKind] at hk
  | moving z => exact ⟨z, rfl⟩

/-- The instance with the start `stuckStart`. -/
def stuckInstance : PlaneInstance 9 := ⟨stuckStart, 0⟩

/-- All robots except 3 and 4 are faulty from time 0. -/
def stuckFaults : PlaneEvents.MobilityData 9 := ⟨{3, 4}ᶜ, fun _ => 0⟩

/-- **None of the excluded shapes E1, E2, E0, E3 occurs in the start**, about any robot. -/
theorem stuck_not_excluded {pos : ℕ → Config 9} (h0 : pos 0 = stuckStart) (d : PlaneEvents.MobilityData 9) :
    ¬ MobilityExcluded pos d := by
  have half : ∀ b, ¬ HalfTurnAbout stuckStart b := by
    intro b h
    obtain ⟨a, ha⟩ : ∃ a : Fin 9, a ≠ b := exists_ne b
    obtain ⟨j, hj⟩ := h a
    exact stuck_no_midpoint ha hj
  rintro ⟨b, -, h⟩
  rw [h0] at h
  rcases h with ⟨h, -⟩ | ⟨h, ρ, -, θ, e⟩ | ⟨h, -⟩ |
    ⟨T, -, -, -, a, c, -, -, -, h, -, -, e, -⟩
  · omega
  · exact half b (halfTurn_of_even_polygon h (by decide) e)
  · exact half b h
  · obtain ⟨hab, t, ht, e'⟩ := sbtw_iff_opp.1 h
    have hn : 0 < ‖stuckStart a - stuckStart b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have h1 : t = 1 := by
      rw [dist_comm (stuckStart b), dist_eq_norm, dist_eq_norm, e', norm_neg, norm_smul,
        Real.norm_of_nonneg ht.le] at e
      exact mul_right_cancel₀ hn.ne' (by rw [one_mul]; exact e.symm)
    refine stuck_no_midpoint (a := a) (b := b) (c := c) (fun e => hab (by rw [e])) ?_
    rw [h1, one_smul] at e'
    rw [pointReflection_eq, sub_eq_iff_eq_add.1 e']
    abel

/-- **The start is admitted for every program**, with all robots except 3 and 4 faulty from time 0. -/
theorem stuck_admitted (alg : PlaneAlgo axes_mobility_async 9) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg, r.data = stuckFaults ∧ r.posAt 0 = stuckStart ∧
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async alg rfl stuckInstance) r := by
  obtain ⟨r, hc0, hfr, hd, hfair⟩ := exists_syncRun (by norm_num) alg stuckInstance stuckFaults
  have h0 : r.posAt 0 = stuckStart := by
    funext i
    show ((r.c₀ i).1.1 : P) = _
    rw [hc0]
    rfl
  refine ⟨r, hd, h0, hc0, hfr, ?_, stuck_not_excluded h0 _, hfair⟩
  rw [hd]
  have h1 : (({3, 4}ᶜ : Set (Fin 9))).ncard < (Set.univ : Set (Fin 9)).ncard := by
    refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 fun e => ?_)
    have h3 : (3 : Fin 9) ∈ ({3, 4}ᶜ : Set (Fin 9)) := e ▸ Set.mem_univ _
    simp at h3
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  exact h1

/-! ## The result -/

/-- The robots other than 3 and 4 never move. -/
theorem stuck_dead {alg : PlaneAlgo axes_mobility_async 9} {r : PlaneMobilityRun axes_mobility_async alg}
    (hd : r.data = stuckFaults) (t : ℕ) (i : Fin 9) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    r.posAt t i = r.posAt 0 i := by
  have hi : i ∈ r.data.faulty := by rw [hd]; simp [stuckFaults, h3, h4]
  have h0 : r.data.faultAt i = 0 := by rw [hd]; rfl
  have h1 : r.posAt t i = r.posAt (r.data.faultAt i) i :=
    PlaneEvents.MRun.immobile hi t (by rw [h0]; exact Nat.zero_le t)
  rw [h1, h0]

/-- **In a run that reaches the goal, robot 3 or robot 4 moves**, although neither has a dominator. -/
theorem solver_moves {alg : PlaneAlgo axes_mobility_async 9} {r : PlaneMobilityRun axes_mobility_async alg}
    (hd : r.data = stuckFaults) (h0 : r.posAt 0 = stuckStart) {T : ℕ} (hT : MobilityGoalFrom r T) :
    ∃ t z, (z = 3 ∨ z = 4) ∧ r.posAt t z ≠ stuckStart z := by
  by_contra hn
  push Not at hn
  have h1 : r.posAt T = stuckStart := by
    funext i
    by_cases h3 : i = 3
    · exact hn T i (.inl h3)
    by_cases h4 : i = 4
    · exact hn T i (.inr h4)
    rw [stuck_dead hd T i h3 h4, h0]
  have m : ∀ z : Fin 9, z = 3 ∨ z = 4 → z ∈ correctSet r.data := by
    rintro z (rfl | rfl) <;> simp [correctSet, hd, stuckFaults]
  have h2 := hT.2.2 T le_rfl 3 (m 3 (.inl rfl)) 4 (m 4 (.inr rfl)) (by decide)
  rw [h1] at h2
  exact stuck_pair h2

/-- **Every program has an admitted run that either breaks the bounded rule or never reaches the goal.** -/
theorem bounded_run_fails (alg : PlaneAlgo axes_mobility_async 9) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg,
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async alg rfl stuckInstance) r ∧
      ((∃ T, Levels r.posAt T ∧ BoundedLevels r.posAt T) → ∀ T, ¬ MobilityGoalFrom r T) := by
  obtain ⟨r, hd, h0, hr⟩ := stuck_admitted alg
  refine ⟨r, hr, ?_⟩
  rintro ⟨T, HL, HB⟩ T' hT'
  obtain ⟨t, z, -, hz⟩ := solver_moves hd h0 hT'
  refine hz ?_
  rw [stuck_stays HL.1 HL.2.1 HB h0 (stuck_dead hd) t, h0]

/-- The obligation of #7035 on the hops: in every admitted run the program obeys the rule, with the clauses of
#7028. -/
def RealisesBounded (A : Family) : Prop :=
  InRuns A fun r => ∃ T, Levels r.posAt T ∧ BoundedLevels r.posAt T

/-- **No family of programs obeys the bounded rule and reaches the goal**, with any number of colours, any
number of levels and any stopping rule. -/
theorem not_bounded_and_goal (A : Family) :
    ¬ (RealisesBounded A ∧ InRuns A fun r => ∃ T, MobilityGoalFrom r T) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, hr, h3⟩ := bounded_run_fails (A 9)
  obtain ⟨T, hT⟩ := h2 9 (by norm_num) stuckInstance stuckStart_injective r hr
  exact h3 (h1 9 (by norm_num) stuckInstance stuckStart_injective r hr) T hT

/-- **`SpreadStmt` is false for every family that obeys the bounded rule**: its runs are never steered
(`noSteering_of_bounded`), and one of them never reaches the goal. -/
theorem not_bounded_and_spread (A : Family) : ¬ (RealisesBounded A ∧ SpreadStmt A) := by
  rintro ⟨h1, h2⟩
  refine not_bounded_and_goal A ⟨h1, fun k hk w hw r hr => h2 k hk w hw r hr ?_⟩
  obtain ⟨T, HL, HB⟩ := h1 k hk w hw r hr
  exact noSteering_of_bounded hk HL HB

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.CentreFirst
