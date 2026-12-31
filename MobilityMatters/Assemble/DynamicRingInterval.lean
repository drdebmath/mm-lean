module

public import MobilityMatters.Assemble.DynamicRing
public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# T-interval connected, δ-recurrent dynamic rings over `Assemble.DynamicRing`

Hub task 394 (follow-up of audit #235, ruling of 20 Nov 2026, item a1).  The engine
`Assemble.DynamicRing` lets the adversary remove at most one ring edge in each round, with no
further constraint (1-interval connectivity).  [Ilcinkas2018Ring] (Section 2, Defs. 3-4,
p. 1148) restricts the evolving ring by two parameters:

* **T-interval connectivity** (Def. 3): for every `i`, the edges present throughout
  `[i, i + T)` form a connected spanning graph (`Graphs.IntervalConnected T`);
* **δ-recurrence** (Def. 4): every edge of the underlying ring `C_n` is present at least once
  in every `δ` consecutive time steps (`Recurrent δ`); `δ = ∞` (`none`) is no constraint.

This file builds that adversary class on the engine (the engine is imported, not edited):
an instance `IWorld` is a `DynamicRing.World` together with `T` and `δ`, and an edge schedule is
admitted when it satisfies both properties (`Admissible`).  The rounds, the views, the
arbitration and the run are the engine's (`DynamicRing.run`); time counts completed rounds.

Goals.  The source's agent explores when it "visits all the nodes" (p. 1148; the source
studies the general version, without stop, footnote 1 p. 1146), so the model of the file
(`assemble`) uses the visiting goal `Explores` and its uniform time `explorationTime`.
The engine's terminating goal (`DynamicRing.Solves`, `UniformBound`, `UniformDecision`) is
restricted to the admitted schedules as `SolvesI`, `UniformBoundI` and `UniformDecisionI`.

Proved here:
* `stubborn_explores`: the agent that always takes its port 0 (STUBBORN-TRAVERSAL, Algorithm 1)
  explores every one-agent instance with finite `δ`, within `(n + 2) · δ` rounds on a ring of
  `n + 3` nodes; `exists_explorer`: some agent explores every such admitted instance;
* `stay_not_explores`: the always-stay agent explores no one-agent instance with `δ ≥ 1`
  (nor solves it with stop, `stay_not_solvesI`);
* `admissible_one_none`, `solvesI_one_none_iff`, `uniformBoundI_one_none_iff`,
  `uniformDecisionI_one_none_iff`: at `T = 1`, `δ = ∞` every schedule is admitted, and the goals
  are the engine's.

The rows of [Ilcinkas2018Ring] over the class are the statements `IlcinkasUpper` (Thm 3
p. 1158) and `IlcinkasLower` (Thm 4 p. 1158); they are stated, not proved.
-/

namespace MobilityMatters.Assemble.DynamicRingInterval

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Formalization

/-! ## The adversary class -/

/-- The evolving ring of an edge schedule: the snapshot of round `t`. -/
def evolving (w : World) (schedule : ℕ → Deletion w) : Graphs.TemporalGraph (Fin (w.n + 3)) :=
  fun t => snapshot w (schedule t)

/-- **δ-recurrence** ([Ilcinkas2018Ring] Def. 4 p. 1148): every edge of the underlying graph `U`
is present at least once in every `δ` consecutive time steps. -/
def Recurrent {V : Type*} (δ : ℕ) (G : Graphs.TemporalGraph V) (U : SimpleGraph V) : Prop :=
  ∀ t x y, U.Adj x y → ∃ s, t ≤ s ∧ s < t + δ ∧ (G s).Adj x y

/-- δ-recurrence with `δ = ∞` read as no constraint. -/
def RecurrentUpTo {V : Type*} : Option ℕ → Graphs.TemporalGraph V → SimpleGraph V → Prop
  | none, _, _ => True
  | some δ, G, U => Recurrent δ G U

/-- An instance of the class: a world of the engine together with the interval-connectivity
parameter `T` and the recurrence parameter `δ` (`none` is `δ = ∞`).  The source's bounds take
`T ≥ 1` and `δ ≥ 1` (Thms 3-4 p. 1158); `T = 0` admits as much as `T = 1`, and `δ = 0` admits no
schedule. -/
structure IWorld where
  base : World
  T : ℕ
  δ : Option ℕ

/-- **The admitted schedules**: T-interval connected ([Ilcinkas2018Ring] Def. 3) and
δ-recurrent (Def. 4) evolving rings based on `C_{n+3}`. -/
def Admissible (w : IWorld) (schedule : ℕ → Deletion w.base) : Prop :=
  Graphs.IntervalConnected w.T (evolving w.base schedule) ∧
    RecurrentUpTo w.δ (evolving w.base schedule) (SimpleGraph.cycleGraph (w.base.n + 3))

variable {State : Type}

/-! ## Goals and time -/

/-- Every node is visited by configuration `T` (the source's exploration, p. 1148). -/
def ExploredBy (a : Algorithm State) (w : IWorld) (h : w.base.team = a.k)
    (schedule : ℕ → Deletion w.base) (arbs : ArbitrationSchedule a w.base) (T : ℕ) : Prop :=
  ∀ v, ∃ t ≤ T, ∃ i, (run a w.base h schedule arbs t).pos i = v

/-- Every admitted execution visits every node by configuration `T`. -/
def UniformExplore (a : Algorithm State) (w : IWorld) (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a w.base, ExploredBy a w h schedule arbs T

/-- Every admitted execution visits every node. -/
def Explores (a : Algorithm State) (w : IWorld) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a w.base, ∃ T, ExploredBy a w h schedule arbs T

/-- The worst-case exploration time over the admitted executions (`0` when unbounded, the
library's convention, guarded by `timeBounded` in `assemble`). -/
noncomputable def explorationTime (a : Algorithm State) (w : IWorld) : ℕ := by
  classical
  exact if h : ∃ T, UniformExplore a w T then Nat.find h else 0

theorem explores_of_uniformExplore (a : Algorithm State) (w : IWorld) (T : ℕ)
    (h : UniformExplore a w T) : Explores a w :=
  fun hk s hs arbs => ⟨T, h hk s hs arbs⟩

theorem explorationTime_le (a : Algorithm State) (w : IWorld) (T : ℕ)
    (h : UniformExplore a w T) : explorationTime a w ≤ T := by
  classical
  have hex : ∃ T, UniformExplore a w T := ⟨T, h⟩
  simp only [explorationTime, dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.find_min' hex h

theorem explorationTime_spec (a : Algorithm State) (w : IWorld)
    (h : ∃ T, UniformExplore a w T) : UniformExplore a w (explorationTime a w) := by
  classical
  simp only [explorationTime, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

/-- The engine's terminating goal over the admitted schedules. -/
def SolvesI (a : Algorithm State) (w : IWorld) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a w.base, ∃ T, CoveredBy a w.base h schedule arbs T

/-- The engine's uniform bound (stop recorded) over the admitted schedules. -/
def UniformBoundI (a : Algorithm State) (w : IWorld) (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a w.base, CoveredBy a w.base h schedule arbs T

/-- The engine's uniform decision bound over the admitted schedules. -/
def UniformDecisionI (a : Algorithm State) (w : IWorld) (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule, Admissible w schedule →
    ∀ arbs : ArbitrationSchedule a w.base, DecidedBy a w.base h schedule arbs T

/-- Solving with stop includes visiting every node. -/
theorem explores_of_solvesI (a : Algorithm State) (w : IWorld) (h : SolvesI a w) :
    Explores a w := by
  intro hk s hs arbs
  obtain ⟨T, hc, _⟩ := h hk s hs arbs
  exact ⟨T, hc⟩

/-! ## `T = 1`, `δ = ∞` is the engine's class -/

/-- At `T = 1` and `δ = ∞` every schedule of the engine is admitted. -/
theorem admissible_one_none (b : World) (schedule : ℕ → Deletion b) :
    Admissible ⟨b, 1, none⟩ schedule := by
  refine ⟨?_, trivial⟩
  rw [Graphs.intervalConnected_one_iff]
  intro t
  exact snapshot_connected b (schedule t)

theorem solvesI_one_none_iff (a : Algorithm State) (b : World) :
    SolvesI a ⟨b, 1, none⟩ ↔ Solves a b :=
  ⟨fun h hk s arbs => h hk s (admissible_one_none b s) arbs,
    fun h hk s _ arbs => h hk s arbs⟩

theorem uniformBoundI_one_none_iff (a : Algorithm State) (b : World) (T : ℕ) :
    UniformBoundI a ⟨b, 1, none⟩ T ↔ UniformBound a b T :=
  ⟨fun h hk s arbs => h hk s (admissible_one_none b s) arbs,
    fun h hk s _ arbs => h hk s arbs⟩

theorem uniformDecisionI_one_none_iff (a : Algorithm State) (b : World) (T : ℕ) :
    UniformDecisionI a ⟨b, 1, none⟩ T ↔ UniformDecision a b T :=
  ⟨fun h hk s arbs => h hk s (admissible_one_none b s) arbs,
    fun h hk s _ arbs => h hk s arbs⟩

/-- The full ring in every round is admitted whenever `δ ≥ 1`, for every `T`. -/
theorem fullRing_admissible (w : IWorld) (hδ : ∀ d, w.δ = some d → 1 ≤ d) :
    Admissible w (fun _ => none) := by
  refine ⟨fun t => ?_, ?_⟩
  · change (⨅ i : Fin w.T, SimpleGraph.cycleGraph (w.base.n + 3)).Connected
    exact SimpleGraph.Connected.mono (le_iInf fun _ => le_rfl) SimpleGraph.cycleGraph_connected
  · cases hw : w.δ with
    | none => trivial
    | some d =>
      have hd := hδ d hw
      intro t x y hxy
      exact ⟨t, le_rfl, by omega, hxy⟩

/-! ## The stubborn agent explores -/

/-- **STUBBORN-TRAVERSAL** ([Ilcinkas2018Ring] Algorithm 1 p. 1157): one agent that always tries
its port 0 and never stops; the direction is its private orientation. -/
def stubborn : Algorithm ℕ where
  k := 1
  initial := fun _ => 0
  program := fun _ s => (s, .port0)

/-- The node after `p` in the stubborn agent's direction. -/
def nextNode (b : World) (p : Fin (b.n + 3)) : Fin (b.n + 3) :=
  if b.reversed 0 then p - 1 else p + 1

theorem cycle_adj_nextNode (b : World) (p : Fin (b.n + 3)) :
    (SimpleGraph.cycleGraph (b.n + 3)).Adj p (nextNode b p) := by
  unfold nextNode
  split
  · exact request_is_cycle_edge p (p - 1) .port1 rfl
  · exact request_is_cycle_edge p (p + 1) .port0 rfl

theorem fin_one_val (i : Fin 1) : i.val = 0 := Nat.lt_one_iff.mp i.isLt

instance : Subsingleton (Fin stubborn.k) := inferInstanceAs (Subsingleton (Fin 1))

theorem stubborn_proposed (b : World) (c : Config stubborn b) (i : Fin stubborn.k)
    (hs : c.stopped i = false) : (proposed stubborn b c i).2 = .port0 := by
  unfold proposed
  simp [hs, stubborn]

theorem stubborn_stopped (b : World) (h : b.team = stubborn.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stubborn b) (t : ℕ) (i : Fin stubborn.k) :
    (run stubborn b h s arbs t).stopped i = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, ih, stubborn_proposed _ _ _ ih]
    rfl

theorem stubborn_granted (b : World) (c : Config stubborn b) (arb : Arbitration stubborn b c)
    (i : Fin stubborn.k) (hs : c.stopped i = false) : granted stubborn b c arb i := by
  have hprop : (proposed stubborn b c i).2 = .port0 := stubborn_proposed b c i hs
  have helig : eligible stubborn b c (c.pos i) (b.reversed i.val) i :=
    ⟨rfl, by rw [hprop]; rfl, fun j hj => absurd (Subsingleton.elim j i) hj⟩
  exact ⟨b.reversed i.val, by rw [hprop]; rfl,
    arbitration_of_unique stubborn b c arb _ _ i helig (fun j _ => Subsingleton.elim j i)⟩

theorem stubborn_step (b : World) (h : b.team = stubborn.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stubborn b) (t : ℕ) (i : Fin stubborn.k) :
    (run stubborn b h s arbs (t + 1)).pos i =
      move (snapshot b (s t)) ((run stubborn b h s arbs t).pos i)
        (.move (nextNode b ((run stubborn b h s arbs t).pos i))) := by
  have hs := stubborn_stopped b h s arbs t i
  have hg := stubborn_granted b _ (arbs t (run stubborn b h s arbs t)) i hs
  have hprop : (proposed stubborn b (run stubborn b h s arbs t) i).2 = .port0 :=
    stubborn_proposed b _ i hs
  rw [run, step_pos_granted _ _ _ _ _ _ hg, hprop]
  congr 1
  have hi : i.val = 0 := fin_one_val i
  unfold agentRequest nextNode
  rw [hi]
  split <;> rfl

theorem stubborn_step_cases (b : World) (h : b.team = stubborn.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stubborn b) (t : ℕ) (i : Fin stubborn.k) :
    (run stubborn b h s arbs (t + 1)).pos i = (run stubborn b h s arbs t).pos i ∨
      (run stubborn b h s arbs (t + 1)).pos i = nextNode b ((run stubborn b h s arbs t).pos i) := by
  rw [stubborn_step]
  by_cases hadj : (snapshot b (s t)).Adj ((run stubborn b h s arbs t).pos i)
      (nextNode b ((run stubborn b h s arbs t).pos i))
  · right; simp [move, hadj]
  · left; simp [move, hadj]

theorem stubborn_step_adj (b : World) (h : b.team = stubborn.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stubborn b) (t : ℕ) (i : Fin stubborn.k)
    (hadj : (snapshot b (s t)).Adj ((run stubborn b h s arbs t).pos i)
      (nextNode b ((run stubborn b h s arbs t).pos i))) :
    (run stubborn b h s arbs (t + 1)).pos i = nextNode b ((run stubborn b h s arbs t).pos i) := by
  rw [stubborn_step]
  simp [move, hadj]

/-- Within `δ` rounds of being at `x`, the stubborn agent reaches the next node. -/
theorem stubborn_progress (w : IWorld) (δ : ℕ) (hδ : w.δ = some δ)
    (h : w.base.team = stubborn.k) (s : ℕ → Deletion w.base) (hs : Admissible w s)
    (arbs : ArbitrationSchedule stubborn w.base) (i : Fin stubborn.k) (t : ℕ)
    (x : Fin (w.base.n + 3)) (hx : (run stubborn w.base h s arbs t).pos i = x) :
    ∃ t' ≤ t + δ, (run stubborn w.base h s arbs t').pos i = nextNode w.base x := by
  have hrec : Recurrent δ (evolving w.base s) (SimpleGraph.cycleGraph (w.base.n + 3)) := by
    have := hs.2
    rw [hδ] at this
    exact this
  obtain ⟨u, htu, hut, hadj⟩ := hrec t x (nextNode w.base x) (cycle_adj_nextNode w.base x)
  have key : ∀ r, t + r ≤ u → (run stubborn w.base h s arbs (t + r)).pos i = x ∨
      ∃ t' ≤ t + r, (run stubborn w.base h s arbs t').pos i = nextNode w.base x := by
    intro r
    induction r with
    | zero => intro _; exact Or.inl hx
    | succ r ih =>
      intro hr
      rcases ih (by omega) with hr' | ⟨t', ht', hp⟩
      · rcases stubborn_step_cases w.base h s arbs (t + r) i with hc | hc
        · left; rw [← Nat.add_assoc, hc, hr']
        · right; exact ⟨t + r + 1, by omega, by rw [hc, hr']⟩
      · exact Or.inr ⟨t', by omega, hp⟩
  rcases key (u - t) (by omega) with hu | ⟨t', ht', hp⟩
  · have hu' : (run stubborn w.base h s arbs u).pos i = x := by
      rw [show u = t + (u - t) by omega]; exact hu
    refine ⟨u + 1, by omega, ?_⟩
    rw [stubborn_step_adj w.base h s arbs u i (by rw [hu']; exact hadj), hu']
  · exact ⟨t', by omega, hp⟩

section casts
open Fin.NatCast Fin.CommRing

theorem iterate_nextNode (b : World) (p : Fin (b.n + 3)) (j : ℕ) :
    (nextNode b)^[j] p = if b.reversed 0 then p - (j : Fin (b.n + 3)) else p + (j : Fin (b.n + 3)) := by
  induction j with
  | zero => split <;> simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold nextNode
    split <;> simp only [Nat.cast_succ] <;> ring

theorem exists_iterate_nextNode (b : World) (p v : Fin (b.n + 3)) :
    ∃ j ≤ b.n + 2, (nextNode b)^[j] p = v := by
  by_cases hr : b.reversed 0
  · refine ⟨(p - v).val, by have := (p - v).isLt; omega, ?_⟩
    rw [iterate_nextNode, Fin.cast_val_eq_self]
    simp [hr]
  · refine ⟨(v - p).val, by have := (v - p).isLt; omega, ?_⟩
    rw [iterate_nextNode, Fin.cast_val_eq_self]
    simp [hr]

end casts

/-- **Sanity fact 1**: the stubborn agent explores every one-agent instance with finite `δ`,
within `(n + 2) · δ` rounds on a ring of `n + 3` nodes (for every `T`). -/
theorem stubborn_explores (w : IWorld) (δ : ℕ) (hδ : w.δ = some δ) :
    UniformExplore stubborn w ((w.base.n + 2) * δ) := by
  intro h s hs arbs v
  let i : Fin stubborn.k := ⟨0, by decide⟩
  have reach : ∀ j, ∃ t ≤ j * δ, (run stubborn w.base h s arbs t).pos i =
      (nextNode w.base)^[j] ((run stubborn w.base h s arbs 0).pos i) := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp, rfl⟩
    | succ j ih =>
      obtain ⟨t, ht, hp⟩ := ih
      obtain ⟨t', ht', hp'⟩ := stubborn_progress w δ hδ h s hs arbs i t _ hp
      refine ⟨t', ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [hp', Function.iterate_succ_apply']
  obtain ⟨j, hj, hjv⟩ := exists_iterate_nextNode w.base ((run stubborn w.base h s arbs 0).pos i) v
  obtain ⟨t, ht, hp⟩ := reach j
  exact ⟨t, le_trans ht (Nat.mul_le_mul_right δ hj), i, hp.trans hjv⟩

/-- **Sanity fact 1** (existence form): every one-agent instance with finite `δ` is admitted by,
and explored by, some agent. -/
theorem exists_explorer (w : IWorld) (hteam : w.base.team = 1) (δ : ℕ) (hδ : w.δ = some δ) :
    ∃ a : Algorithm ℕ, w.base.team = a.k ∧ ∃ T, UniformExplore a w T :=
  ⟨stubborn, hteam, _, stubborn_explores w δ hδ⟩

/-! ## The always-stay agent does not explore -/

/-- The agent that never moves. -/
def stay : Algorithm ℕ where
  k := 1
  initial := fun _ => 0
  program := fun _ s => (s, .stay)

instance : Subsingleton (Fin stay.k) := inferInstanceAs (Subsingleton (Fin 1))

theorem stay_step (b : World) (d : Deletion b) (c : Config stay b) (arb : Arbitration stay b c)
    (i : Fin stay.k) : (step stay b d c arb).pos i = c.pos i := by
  have hprop : (proposed stay b c i).2 = .stay := by
    unfold proposed; split <;> rfl
  have hreq : agentRequest b i (c.pos i) (proposed stay b c i).2 = .wait := by
    rw [hprop]; unfold agentRequest; split <;> rfl
  have hmove : move (snapshot b d) (c.pos i) (agentRequest b i (c.pos i) (proposed stay b c i).2)
      = c.pos i := by rw [hreq]; rfl
  by_cases hg : granted stay b c arb i
  · rw [step_pos_granted _ _ _ _ _ _ hg, hmove]
  · classical
    simp [step, hg]

theorem stay_pos (b : World) (h : b.team = stay.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stay b) (t : ℕ) (i : Fin stay.k) :
    (run stay b h s arbs t).pos i = b.start (Fin.cast h.symm i) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, stay_step, ih]

/-- **Sanity fact 2**: the always-stay agent explores no one-agent instance with `δ ≥ 1`
(the full ring in every round is admitted, and the agent never leaves its start). -/
theorem stay_not_explores (w : IWorld) (hteam : w.base.team = 1)
    (hδ : ∀ d, w.δ = some d → 1 ≤ d) : ¬ Explores stay w := by
  intro hex
  have h : w.base.team = stay.k := hteam
  let i : Fin stay.k := ⟨0, by decide⟩
  obtain ⟨T, hT⟩ := hex h (fun _ => none) (fullRing_admissible w hδ) (prioritySchedule stay w.base)
  obtain ⟨t, _, j, hj⟩ := hT (w.base.start (Fin.cast h.symm i) + 1)
  have hji : j = i := Subsingleton.elim j i
  rw [hji, stay_pos] at hj
  have hne : (1 : Fin (w.base.n + 3)) ≠ 0 := by
    intro h1
    have := congrArg Fin.val h1
    simp at this
  exact hne (by simpa using hj.symm)

theorem stay_not_solvesI (w : IWorld) (hteam : w.base.team = 1)
    (hδ : ∀ d, w.δ = some d → 1 ≤ d) : ¬ SolvesI stay w :=
  fun h => stay_not_explores w hteam hδ (explores_of_solvesI stay w h)

/-! ## The model and the rows of [Ilcinkas2018Ring] -/

/-- The model over the class: one engine run per admitted schedule; the goal is the source's
(visit every node, no stop) and the time is the worst-case exploration time.  The assumptions
are those of the variant that uses the model (supplied by the generated model file). -/
noncomputable def assemble (State : Type) (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := IWorld
  Algo := Algorithm State
  goal := Explores
  Solves := Explores
  team := fun w => w.base.team
  size := fun w => w.base.n + 3
  edges := fun w => w.base.n + 3
  degree := fun _ => 2
  agents := Algorithm.k
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := explorationTime
  timeBounded := fun a w => ∃ T, UniformExplore a w T
  admits := fun a w => w.base.team = a.k
  knownBound := fun w => w.base.n + 3 + w.base.boundSlack

/-- `T = 1`, `δ = ∞` admit the instances `DynamicRing.assemble` admits. -/
theorem assemble_admits_one_none (State : Type) (assumptions : Assumptions)
    (a : Algorithm State) (b : World) :
    (assemble State assumptions).admits a ⟨b, 1, none⟩ ↔ b.team = a.k := Iff.rfl

/-- `max{1, T - 1}` of the source. -/
def gap (T : ℕ) : ℕ := max 1 (T - 1)

/-- [Ilcinkas2018Ring] Thm 3 p. 1158: `n − 1 + ⌈(n − 1) / max{1, T − 1}⌉ (δ − 1)` on `C_n`. -/
def upperTime (N T δ : ℕ) : ℕ := (N - 1) + ((N - 1) + gap T - 1) / gap T * (δ - 1)

/-- [Ilcinkas2018Ring] Thm 4 p. 1158: `n − 1 + ⌊(n − 3) / max{1, T − 1}⌋ (δ − 1)` on `C_n`. -/
def lowerTime (N T δ : ℕ) : ℕ := (N - 1) + (N - 3) / gap T * (δ - 1)

/-- **Upper row** ([Ilcinkas2018Ring] Thm 3 p. 1158): one agent, knowing nothing, explores
every δ-recurrent T-interval-connected ring `C_N` (`N = n + 3 ≥ 3`, `T ≥ 1`, `δ ≥ 1`) within
`upperTime N T δ` rounds.  Stated, not proved here. -/
def IlcinkasUpper (State : Type) : Prop :=
  ∃ a : Algorithm State, a.k = 1 ∧ ∀ w : IWorld, w.base.team = 1 → 1 ≤ w.T →
    ∀ δ, 1 ≤ δ → w.δ = some δ → UniformExplore a w (upperTime (w.base.n + 3) w.T δ)

/-- **Lower row** ([Ilcinkas2018Ring] Thm 4 p. 1158): for every `N = n + 3`, `T ≥ 1`, `δ ≥ 1`
and every single agent (which may depend on `n`, `T`, `δ`, and reads `N` exactly:
`boundSlack = 0`), some start, orientation and admitted schedule keep a node unvisited until
configuration `lowerTime N T δ - 1`.  Stated, not proved here. -/
def IlcinkasLower (State : Type) : Prop :=
  ∀ n T δ : ℕ, 1 ≤ T → 1 ≤ δ → ∀ a : Algorithm State, a.k = 1 →
    ∃ w : IWorld, w.base.n = n ∧ w.base.team = 1 ∧ w.base.boundSlack = 0 ∧ w.T = T ∧
      w.δ = some δ ∧ ¬ UniformExplore a w (lowerTime (n + 3) T δ - 1)


end MobilityMatters.Assemble.DynamicRingInterval
