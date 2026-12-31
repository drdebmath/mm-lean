module

public import MobilityMatters.Survey.ObliviousExploration.Models.Grid
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Grid

@[expose] public section

/-!
# The grid lower bound of `oblivious-exploration`, over the generated model

Row 22 of `verify/survey/oblivious-exploration.md`,
`Claims.oblivious_exploration.obligation_lb_Devismes2012Grid_grid_0` (corrected shape of
24 Oct: `QuestionOn True (agents ≤ 2)`), is Theorem 1 of [Devismes2012Grid]: no exploration
protocol with at most two oblivious robots explores a grid of at least three nodes and stops.

**The argument (the paper's, made explicit).**  Run the program under a *sequential* schedule
(one robot per round, round robin; it is a fair round schedule, so a run of the generated
`async` value).  If the run explores and stops at time `T`, look at the **last tower-free
configuration** `D` before `T`.  After `D`, with at most two robots and one mover per round,
the configuration is a tower that never moves (a robot leaving a tower of two breaks it), and
the tower stands on a node of `D`.  So the run from `D` visits only the (at most two) nodes of
`D`.  But `D` is tower-free, so it is a start the adversary may choose, and a grid of at least
three nodes is then not explored.  (If the final configuration is itself tower-free, `D` is it.)

The engine part (`confined_after_last_towerFree`) is stated for an **arbitrary** `System`: it
uses neither the view nor the frames, only that an inactive robot does not move.  So it holds
for every view; since 5 Nov 2026 the generated model gives the robots the paper's full view
(`Assemble/ObliviousGridFull.lean`: the hop view of range `a + b`, the whole grid).

| statement | theorem |
|---|---|
| row 22: no team of `≤ 2` explores every grid it admits | `lb_devismes_grid` |
| every algorithm with `≤ 2` robots fails on **every** grid of `≥ 3` nodes | `grid_fails` |
| the lower half of row 23 (`AgentComplexityIs 3`): a solver of every admitted grid has `≥ 3` robots | `optimal_grid_lower_half` |
| not vacuous: one robot on the one-node grid (the trivial case `k = n` of the paper) | `grid_met` |
| the smaller values exist on a grid of the class | `grid_small_admitted` |

**Qualifiers.**  (1) The generated grid model gives the robots the full view of
[Devismes2012Grid] with exact counts (it gave them a `φ = 1` view before 5 Nov 2026).  The proof
does not read the view, so it held for both.  (2) The generated `async` value is a fair round schedule (atomic
rounds); the counterexecution is sequential, which every ATOM/CORDA adversary may produce.
(3) The non-vacuity witness here is the trivial case `k = n` ("straightforward for `k = n`",
[Devismes2012Grid] §2); a non-degenerate one -- three robots exploring the `(1,4)`-grid by moves
-- is `GridFull.grid_met_nondegenerate`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.GeneratedGrid

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots

/-! ## The engine part: any system, at most two robots, one mover per round -/

section Engine

variable {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}

/-- The node of robot `i` at time `t` of an execution. -/
def posAt (e : Execution sys alg) (t : ℕ) (i : ι) : sys.Pos := (e.conf t i).1.1

/-- The **execution from a configuration**, with a schedule and the adversary's choices. -/
noncomputable def runFrom (c0 : Configuration sys S) (σ : RoundSchedule ι)
    (adv : ℕ → sys.Adv) : Execution sys alg where
  conf := fun t => Nat.rec c0 (fun t c => step sys alg (σ t) (adv t) c) t
  sched := σ
  adv := adv
  step_eq := fun _ => rfl

/-- The **suffix** of an execution from time `t0`: an execution again. -/
def shiftExec (e : Execution sys alg) (t0 : ℕ) : Execution sys alg where
  conf := fun t => e.conf (t0 + t)
  sched := fun t => e.sched (t0 + t)
  adv := fun t => e.adv (t0 + t)
  step_eq := fun t => e.step_eq (t0 + t)

/-- **One mover per round, a tower of two**: if the configuration after a round with at most
one active robot has a tower and there are at most two robots, then every robot stands on the
node of an inactive robot, which has not moved. -/
theorem tower_after_round (e : Execution sys alg) (t : ℕ) (h1 : (e.sched t).Subsingleton)
    (h2 : ∀ i j l : ι, i ≠ j → l = i ∨ l = j)
    (hni : ¬ Function.Injective (posAt e (t + 1))) :
    ∃ b, posAt e (t + 1) b = posAt e t b ∧ ∀ i, posAt e (t + 1) i = posAt e (t + 1) b := by
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  have hstay : ∀ x, x ∉ e.sched t → posAt e (t + 1) x = posAt e t x := by
    intro x hx
    simp only [posAt, e.inactive_unchanged hx]
  have hall : ∀ b, (b = i ∨ b = j) → ∀ l, posAt e (t + 1) l = posAt e (t + 1) b := by
    intro b hb l
    rcases h2 i j l hne with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij]
  by_cases hi : i ∈ e.sched t
  · have hj : j ∉ e.sched t := fun hj => hne (h1 hi hj)
    exact ⟨j, hstay j hj, hall j (Or.inr rfl)⟩
  · exact ⟨i, hstay i hi, hall i (Or.inl rfl)⟩

/-- **Confinement after the last tower-free configuration.**  In an execution with at most one
active robot per round and at most two robots, which starts tower-free and is constant from
time `T` on, there is a tower-free time `t0` after which every robot stands on a node occupied
at `t0`. -/
theorem confined_after_last_towerFree (e : Execution sys alg)
    (h1 : ∀ t, (e.sched t).Subsingleton) (h2 : ∀ i j l : ι, i ≠ j → l = i ∨ l = j)
    (h0 : Function.Injective (posAt e 0)) (T : ℕ) (hT : ∀ t ≥ T, e.conf t = e.conf T) :
    ∃ t0, Function.Injective (posAt e t0) ∧
      ∀ t ≥ t0, ∀ i, ∃ j, posAt e t i = posAt e t0 j := by
  classical
  have hTpos : ∀ t ≥ T, ∀ i, posAt e t i = posAt e T i := by
    intro t ht i
    simp only [posAt, hT t ht]
  by_cases hTi : Function.Injective (posAt e T)
  · exact ⟨T, hTi, fun t ht i => ⟨i, hTpos t ht i⟩⟩
  set t0 := Nat.findGreatest (fun t => Function.Injective (posAt e t)) T with ht0
  have hP0 : Function.Injective (posAt e t0) :=
    Nat.findGreatest_spec (P := fun t => Function.Injective (posAt e t)) (Nat.zero_le T) h0
  have hgt : ∀ t, t0 < t → t ≤ T → ¬ Function.Injective (posAt e t) :=
    fun t h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hle : t0 ≤ T := Nat.findGreatest_le T
  have hlt : t0 < T := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (h ▸ hP0) hTi
  -- the tower node after `t0`
  have htower : ∀ t, t0 < t → t ≤ T → ∃ j, ∀ i, posAt e t i = posAt e t0 j := by
    intro t ht htT
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨b, hb, hall⟩ := tower_after_round e t0 (h1 t0) h2 (hgt _ (Nat.lt_succ_self _) htT)
      exact ⟨b, fun i => (hall i).trans hb⟩
    | succ t ht ih =>
      obtain ⟨j, hj⟩ := ih (by omega)
      obtain ⟨b, hb, hall⟩ := tower_after_round e t (h1 t) h2 (hgt _ (by omega) htT)
      exact ⟨j, fun i => (hall i).trans (hb.trans (hj b))⟩
  refine ⟨t0, hP0, fun t ht i => ?_⟩
  rcases Nat.lt_or_eq_of_le ht with ht' | rfl
  · by_cases htT : t ≤ T
    · obtain ⟨j, hj⟩ := htower t ht' htT
      exact ⟨j, hj i⟩
    · obtain ⟨j, hj⟩ := htower T hlt le_rfl
      exact ⟨j, (hTpos t (by omega) i).trans (hj i)⟩
  · exact ⟨i, rfl⟩

/-- A fair round execution satisfies the `async` value of the scheduler axis, also with no
robot at all.  Stated (since 13 Nov 2026, stage 3 of the split by assumption) by the clause that
the old engine's `Scheduler.holdsRun .async` unfolds to, which is also the run condition of the
value file `Family/Scheduler/Async.lean` (`Async.meaning.run`), so the file no longer needs the
old engine. -/
theorem holdsRun_async_of_fair [Fintype ι] (e : Execution sys alg) (h : e.sched.Fair) :
    e.sched.Fair ∧ (NoFaults e.toRelaxed → Async.IsFairTrace alg e.conf) := by
  refine ⟨h, fun _ => ?_⟩
  by_cases hne : Nonempty ι
  · exact AsyncRun.of_fair e h
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨⟨e.conf 0, fun _ => .idle, fun _ => e.adv 0⟩, fun i => isEmptyElim i, fun t => ?_⟩
    funext i
    exact isEmptyElim i

end Engine

/-! ## The sequential schedule on `Fin k` -/

/-- The **round-robin sequential schedule**: robot `t mod k` in round `t`. -/
def seqSched (k : ℕ) : RoundSchedule (Fin k) := fun t => {i | i.val = t % k}

theorem seqSched_subsingleton (k t : ℕ) : (seqSched k t).Subsingleton := by
  intro i hi j hj
  exact Fin.ext (hi.trans hj.symm)

theorem seqSched_fair (k : ℕ) : (seqSched k).Fair := by
  intro a t
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  refine ⟨k * t + a.val, ?_, ?_⟩
  · nlinarith
  · show a.val = (k * t + a.val) % k
    rw [Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt a.isLt).symm

/-- The shifted round-robin schedule is a one-mover fair schedule. -/
theorem seqSched_shift_fair (k t0 : ℕ) : RoundSchedule.Fair (fun t => seqSched k (t0 + t)) := by
  intro a t
  obtain ⟨t', ht', hm⟩ := seqSched_fair k a (t0 + t)
  refine ⟨t' - t0, by omega, ?_⟩
  show a ∈ seqSched k (t0 + (t' - t0))
  rw [show t0 + (t' - t0) = t' by omega]
  exact hm

theorem two_robots (k : ℕ) (hk : k ≤ 2) : ∀ i j l : Fin k, i ≠ j → l = i ∨ l = j := by
  intro i j l hij
  have hi := i.isLt; have hj := j.isLt; have hl := l.isLt
  have : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases (show l.val = i.val ∨ l.val = j.val by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-! ## The grid instances -/

/-- A start for a team of `k` robots, extended to every team (the instance carries one). -/
def extendStart {V : Type*} (k : ℕ) (p : Fin k → V) (d : V) : ∀ k' : ℕ, Fin k' → V :=
  fun _ i => if h : i.val < k then p ⟨i.val, h⟩ else d

theorem extendStart_self {V : Type*} (k : ℕ) (p : Fin k → V) (d : V) :
    extendStart k p d k = p := by
  funext i
  simp [extendStart, i.isLt]

/-- The grid of `a` rows and `b` columns with the start `p` for the team of `k`. -/
def gridWith (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) (p : Fin k → Fin a × Fin b) :
    GridRobotInstance :=
  ⟨a, b, ha, hb, extendStart k p (⟨0, ha⟩, ⟨0, hb⟩)⟩

theorem fin_eq_of_one {n : ℕ} (h : n = 1) (x y : Fin n) : x = y := by
  apply Fin.ext
  have := x.isLt; have := y.isLt; omega

/-! ## The failure on every grid of at least three nodes -/

/-- **Theorem 1 of [Devismes2012Grid] in `Models.model_grid`**: an algorithm with at most two
oblivious robots does not explore every grid of at least three nodes from every tower-free
start: on the grid of `a` rows and `b` columns some admitted start fails. -/
theorem grid_fails (alg : Models.model_grid.Algo) (hk : Models.model_grid.agents alg ≤ 2)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a * b) :
    ∃ w : Models.model_grid.World, Models.model_grid.admits alg w ∧ w.a = a ∧ w.b = b ∧
      ¬ Models.model_grid.Solves alg w := by
  classical
  obtain ⟨A, hA⟩ := alg
  have hk' : A.program.robots ≤ 2 := hk
  have hmem : A.colours = 1 ∧ A.states = 1 := hA
  set k := A.program.robots with hkdef
  -- a tower-free start
  have hcard : k ≤ Fintype.card (Fin a × Fin b) := by simp; omega
  let s0 : Fin k ↪ Fin a × Fin b :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin (Fin a × Fin b)).symm.toEmbedding
  -- configurations are their positions
  have hconf : ∀ (c : Configuration (gridSystem a b (a + b) (Fin A.colours) k) (Fin A.states))
      (p : Fin k → Fin a × Fin b), (∀ i, (c i).1.1 = p i) →
      c = initialConfiguration (gridSystem a b (a + b) (Fin A.colours) k)
        (A.program.toAlgorithm a b (a + b)) p := by
    intro c p hp
    funext i
    refine Prod.ext (Prod.ext (hp i) (fin_eq_of_one hmem.1 _ _)) (fin_eq_of_one hmem.2 _ _)
  by_contra hcon
  push Not at hcon
  have hsol : ∀ p : Fin k → Fin a × Fin b, Function.Injective p →
      Models.model_grid.Solves ⟨A, hA⟩ (gridWith a b ha hb k p) := by
    intro p hp
    exact hcon _ (by show Function.Injective (extendStart k p _ k); rw [extendStart_self]; exact hp)
      rfl rfl
  -- the round-robin run from `s0`
  let adv : ℕ → (gridSystem a b (a + b) (Fin A.colours) k).Adv :=
    fun _ _ => Graphs.Frame.identity _
  let e : Execution (gridSystem a b (a + b) (Fin A.colours) k) (A.program.toAlgorithm a b (a + b)) :=
    runFrom (initialConfiguration _ (A.program.toAlgorithm a b (a + b)) s0) (seqSched k) adv
  -- a run of the model from a start `p`, with a one-mover fair schedule, meets the goal
  have hgoal : ∀ (p : Fin k → Fin a × Fin b), Function.Injective p →
      ∀ e' : Execution (gridSystem a b (a + b) (Fin A.colours) k) (A.program.toAlgorithm a b (a + b)),
      e'.conf 0 = initialConfiguration _ (A.program.toAlgorithm a b (a + b)) p →
      e'.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e'.conf := by
    intro p hp e' h0 hf
    have hs := hsol p hp
    have := hs e'.toRelaxed (by
        show e'.conf 0 = initialConfiguration _ _ (extendStart k p _ k)
        rw [extendStart_self]; exact h0)
      ⟨fun _ _ h => False.elim h, trivial, e'.noFaults, trivial, trivial, trivial⟩
      (holdsRun_async_of_fair e' hf)
    exact this
  obtain ⟨_, T, hT⟩ := hgoal s0 s0.injective e rfl (seqSched_fair k)
  have h0 : Function.Injective (posAt e 0) := by
    intro i j hij
    exact s0.injective hij
  obtain ⟨t0, hinj, hconfine⟩ := confined_after_last_towerFree e
    (fun t => seqSched_subsingleton k t) (two_robots k hk') h0 T (fun t ht => hT t ht)
  -- the run from the last tower-free configuration
  let e1 := shiftExec e t0
  have he1 : e1.conf 0 = initialConfiguration _ (A.program.toAlgorithm a b (a + b)) (posAt e t0) :=
    hconf _ _ (fun _ => rfl)
  obtain ⟨hexp, -⟩ := hgoal (posAt e t0) hinj e1 he1 (seqSched_shift_fair k t0)
  -- a node that no robot of `posAt e t0` stands on
  have hnot : ∃ v : Fin a × Fin b, ∀ j, posAt e t0 j ≠ v := by
    by_contra hall
    push Not at hall
    let f : Fin k → Fin a × Fin b := posAt e t0
    have hsurj : Function.Surjective f := fun v => hall v
    have h1 : Fintype.card (Fin a × Fin b) ≤ Fintype.card (Fin k) :=
      Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    omega
  obtain ⟨v, hv⟩ := hnot
  obtain ⟨t, r, hr⟩ := hexp v
  obtain ⟨j, hj⟩ := hconfine (t0 + t) (Nat.le_add_right _ _) r
  exact hv j (hj.symm.trans hr)

/-! ## The obligations -/

/-- **Row 22 — PROVED over the generated model `grid`**: no algorithm with at most two
oblivious robots explores every grid it admits and stops (it fails on every grid of at least
three nodes; Theorem 1 of [Devismes2012Grid]). -/
theorem lb_devismes_grid :
    Claims.oblivious_exploration.obligation_lb_Devismes2012Grid_grid_0
      Models.model_grid Models.model_grid_assumptions := by
  rintro ⟨alg, hk, -, -, -, -, hall⟩
  obtain ⟨w, hw, -, -, hns⟩ := grid_fails alg (hk ⟨1, 3, le_rfl, by norm_num, fun _ _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩) 1 3 le_rfl (by norm_num) (by norm_num)
  exact hns (hall w hw trivial)

/-- **The lower half of row 23** (`AgentComplexityIs 3`): an algorithm that explores every grid
it admits and stops has at least three robots.  (The upper half — one three-robot algorithm on
every admitted grid — is false as stated: the `(2,2)`- and `(3,3)`-grids need four and five
robots, Theorems 2 and 4 of [Devismes2012Grid]; see the report.) -/
theorem optimal_grid_lower_half (alg : Models.model_grid.Algo)
    (hall : ∀ w, Models.model_grid.admits alg w → Models.model_grid.Solves alg w) :
    3 ≤ Models.model_grid.agents alg := by
  by_contra h
  obtain ⟨w, hw, -, -, hns⟩ := grid_fails alg (by omega) 1 3 le_rfl (by norm_num) (by norm_num)
  exact hns (hall w hw)

/-- The **idle one-robot algorithm** of the oblivious grid model. -/
def idleOne : Models.model_grid.Algo :=
  ⟨{ colours := 1, states := 1,
     program :=
      { robots := 1
        initPos := fun _ _ ha hb _ => (⟨0, ha⟩, ⟨0, hb⟩)
        init := 0
        initLight := 0
        compute := fun _ _ s _ => (s, 0, .stay)
        stopped := fun _ => True
        staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩ } },
    ⟨rfl, rfl⟩⟩

theorem fin_one_eq (i j : Fin 1) : i = j := Subsingleton.elim i j

/-- The grid of one node, with its only start. -/
def oneNode : GridRobotInstance := ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩

/-- **The generated grid model is not degenerate**: one robot explores the grid of one node
and stops (the trivial case `k = n`). -/
theorem grid_met : QuestionOn.Met Models.model_grid (fun _ => True) := by
  refine ⟨idleOne, oneNode, fun i j _ => fin_one_eq i j, trivial, ?_⟩
  intro e _ _ _
  refine ⟨fun v => ⟨0, ⟨0, Nat.one_pos⟩, ?_⟩, 0, fun t _ => ?_⟩
  · exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)
  · funext i
    exact Subsingleton.elim (α := ((Fin 1 × Fin 1) × Fin 1) × Fin 1) _ _

/-- **The smaller values exist on a grid of the class**: the idle one-robot algorithm is
admitted on a grid of three nodes (and fails there, `grid_fails`). -/
theorem grid_small_admitted :
    Models.model_grid.admits idleOne
      ⟨1, 3, le_rfl, by norm_num, fun _ _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩ :=
  fun i j _ => fin_one_eq i j

end MobilityMatters.Survey.ObliviousExploration.GeneratedGrid

#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedGrid.lb_devismes_grid
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedGrid.grid_fails
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedGrid.optimal_grid_lower_half
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedGrid.grid_met
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedGrid.grid_small_admitted
