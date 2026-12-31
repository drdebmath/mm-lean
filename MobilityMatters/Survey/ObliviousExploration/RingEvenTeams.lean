module

public import MobilityMatters.Survey.ObliviousExploration.RingSmallTeamsBridge
public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Even teams cannot explore a ring exclusively and perpetually

Ilcinkas2019Exploration, Section 4.1, records the symmetry obstruction for
every positive even team smaller than the ring, already under FSYNC. The
construction below uses the actual native whole-ring view and `Common.step`.
Each pair starts at opposite reflected nodes j+1 and -(j+1), with opposite
frames. Private states may differ between pairs but agree within each pair.
The source assumes oblivious robots; this proof also permits arbitrary common
private memory with uniform initialization.

The source safety requirement is a goal. A reflected robot can visit node
zero only simultaneously with its distinct twin, violating node safety.
Otherwise node zero is never visited. No safe-run hypothesis removes these
counterexecutions. The old collision-filtering assembled task is not used.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingEvenTeams

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
open MobilityMatters.Survey.ObliviousExploration.RingSmallTeamsBridge (advance)

variable {n r : ℕ}

/-- A robot's hidden pair index and side; neither enters its view. -/
def coordinates (r : ℕ) : Fin (r * 2) ≃ Fin r × Fin 2 := finProdFinEquiv.symm

def pairIndex (i : Fin (r * 2)) : Fin r := (coordinates r i).1
def pairSide (i : Fin (r * 2)) : Fin 2 := (coordinates r i).2

/-- Permuting the two members of every pair. -/
def twin (r : ℕ) : Equiv.Perm (Fin (r * 2)) :=
  (coordinates r).trans ((Equiv.prodCongr (Equiv.refl (Fin r))
    (Equiv.swap (0 : Fin 2) 1)).trans (coordinates r).symm)

theorem coordinates_twin (i : Fin (r * 2)) :
    coordinates r (twin r i) =
      ((coordinates r i).1, Equiv.swap (0 : Fin 2) 1 ((coordinates r i).2)) := by
  simp [twin, Prod.map]

theorem twin_ne (i : Fin (r * 2)) : twin r i ≠ i := by
  intro he
  have hs := congrArg (fun j => (coordinates r j).2) he
  rw [coordinates_twin] at hs
  generalize (coordinates r i).2 = s at hs
  fin_cases s <;> simp at hs

def pairedPositions (base : Fin r → ZMod n) (i : Fin (r * 2)) : ZMod n :=
  if pairSide i = 0 then base (pairIndex i) else -base (pairIndex i)

def pairedFrames (i : Fin (r * 2)) : Bool := if pairSide i = 0 then true else false

theorem pairedPositions_twin (base : Fin r → ZMod n) (i : Fin (r * 2)) :
    pairedPositions base (twin r i) = -pairedPositions base i := by
  simp only [pairedPositions, pairSide, pairIndex, coordinates_twin]
  have hf : ∀ s : Fin 2,
      (if Equiv.swap (0 : Fin 2) 1 s = 0 then base (coordinates r i).1
        else -base (coordinates r i).1) =
      -(if s = 0 then base (coordinates r i).1 else -base (coordinates r i).1) := by
    intro s
    fin_cases s <;> simp
  exact hf (coordinates r i).2

/-- Reindexing the hidden robots does not change a native count. -/
theorem ringCount_equiv {k : ℕ} (pos : Fin k → ZMod n)
    (e : Equiv.Perm (Fin k)) (y : ZMod n) :
    ringCount (fun i => pos (e i)) y = ringCount pos y := by
  classical
  have hm : ((Finset.univ.filter fun i => pos (e i) = y).map e.toEmbedding) =
      Finset.univ.filter (fun i => pos i = y) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩
  have hc := congrArg Finset.card hm
  simpa only [Finset.card_map, ringCount] using hc

/-- Global reflection preserves exact counts, even if a later unsafe move
creates a tower. There is no exclusion hypothesis. -/
theorem paired_count_neg (base : Fin r → ZMod n) (y : ZMod n) :
    ringCount (pairedPositions base) (-y) = ringCount (pairedPositions base) y := by
  calc
    ringCount (pairedPositions base) (-y) =
        ringCount (fun i => pairedPositions base (twin r i)) (-y) :=
      (ringCount_equiv (pairedPositions base) (twin r) (-y)).symm
    _ = ringCount (fun i => -pairedPositions base i) (-y) := by
      congr 1
      funext i
      exact pairedPositions_twin base i
    _ = ringCount (pairedPositions base) y := by
      simp only [ringCount, neg_inj]

/-- Common actual view of the two robots in pair j. Different pairs can have
different views and internal states. -/
def pairedView (base : Fin r → ZMod n) (j : Fin r) : RingView n :=
  fun x => ringCount (pairedPositions base) (base j + x)

theorem paired_look (base : Fin r → ZMod n) (light : Unit) (i : Fin (r * 2)) :
    (obliviousRingSystem n (r * 2) .strong).look pairedFrames
      (fun j => (pairedPositions base j, light)) i = pairedView base (pairIndex i) := by
  funext x
  by_cases hs : pairSide i = 0
  · have hp : pairedPositions base i = base (pairIndex i) := by simp [pairedPositions, hs]
    have hf : pairedFrames i = true := by simp [pairedFrames, hs]
    change ringCount (pairedPositions base)
      (pairedPositions base i + ringSign n (pairedFrames i) * x) =
        ringCount (pairedPositions base) (base (pairIndex i) + x)
    rw [hp, hf]
    change ringCount (pairedPositions base) (base (pairIndex i) + 1 * x) = _
    rw [one_mul]
  · have hp : pairedPositions base i = -base (pairIndex i) := by simp [pairedPositions, hs]
    have hf : pairedFrames i = false := by simp [pairedFrames, hs]
    change ringCount (pairedPositions base)
      (pairedPositions base i + ringSign n (pairedFrames i) * x) =
        ringCount (pairedPositions base) (base (pairIndex i) + x)
    rw [hp, hf]
    change ringCount (pairedPositions base) (-base (pairIndex i) + (-1) * x) = _
    rw [show -base (pairIndex i) + (-1) * x = -(base (pairIndex i) + x) by ring]
    exact paired_count_neg base (base (pairIndex i) + x)

theorem paired_move (base : Fin r → ZMod n) (light : Unit)
    (act : Fin r → RingStep) (i : Fin (r * 2)) :
    (obliviousRingSystem n (r * 2) .strong).move pairedFrames
      (fun j => (pairedPositions base j, light)) i (act (pairIndex i)) =
      pairedPositions (fun j => advance (base j) (act j)) i := by
  by_cases hs : pairSide i = 0 <;> cases ha : act (pairIndex i) <;>
    simp [obliviousRingSystem, pairedPositions, pairedFrames, hs, ringSign, ha, advance] <;> ring

/-- Positive coordinates on one side of the axis. -/
def initialBases (r : ℕ) (j : Fin r) : ZMod n := (j.val + 1 : ℕ)

private theorem initial_cast_injective (hsize : r * 2 < n)
    (a b : Fin r) (he : initialBases r a = (initialBases r b : ZMod n)) : a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff' (a.val + 1) (b.val + 1) n).mp he
  have ha : a.val + 1 < n := by omega
  have hb : b.val + 1 < n := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact Fin.ext (by omega)

private theorem initial_cast_ne_neg (hsize : r * 2 < n) (a b : Fin r) :
    initialBases r a ≠ -(initialBases r b : ZMod n) := by
  intro he
  have heq : (initialBases r a : ZMod n) + initialBases r b = 0 := by
    rw [he, neg_add_cancel]
  have hz : (((a.val + 1) + (b.val + 1) : ℕ) : ZMod n) = 0 := by
    simpa only [Nat.cast_add, initialBases] using heq
  have hd := (ZMod.natCast_eq_zero_iff ((a.val + 1) + (b.val + 1)) n).mp hz
  have hle := Nat.le_of_dvd (by omega : 0 < (a.val + 1) + (b.val + 1)) hd
  omega

/-- The start is genuinely tower-free for every positive even team smaller
than the ring, rather than a symmetry hypothesis on an unspecified placement. -/
theorem initialPositions_injective (hsize : r * 2 < n) :
    Function.Injective (pairedPositions (initialBases r : Fin r → ZMod n)) := by
  intro i j hij
  apply (coordinates r).injective
  rcases hi : coordinates r i with ⟨a, s⟩
  rcases hj : coordinates r j with ⟨b, t⟩
  have he : (if s = 0 then initialBases r a else -(initialBases r a : ZMod n)) =
      (if t = 0 then initialBases r b else -(initialBases r b : ZMod n)) := by
    simpa only [pairedPositions, pairIndex, pairSide, hi, hj] using hij
  fin_cases s <;> fin_cases t
  · have hab := initial_cast_injective hsize a b (by simpa using he)
    subst b
    rfl
  · exact (initial_cast_ne_neg hsize a b (by simpa using he)).elim
  · exact (initial_cast_ne_neg hsize b a (by simpa using he.symm)).elim
  · have hab := initial_cast_injective hsize a b
      (neg_injective (by simpa using he))
    subst b
    rfl

variable {S : Type*}

def pairedConfiguration (base : Fin r → ZMod n) (state : Fin r → S) (light : Unit) :
    Configuration (obliviousRingSystem n (r * 2) .strong) S :=
  fun i => ((pairedPositions base i, light), state (pairIndex i))

/-- The controller records a distinct private state per pair, updating it by
the actual common program and actual view of that pair. -/
def controller (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ℕ → (Fin r → ZMod n) × (Fin r → S)
  | 0 => (initialBases r, fun _ => alg.init)
  | t + 1 =>
    let old := controller alg t
    let out := fun j => alg.compute (old.2 j) (pairedView old.1 j)
    (fun j => advance (old.1 j) (out j).2.2, fun j => (out j).1)

theorem pairedConfiguration_step
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S)
    (base : Fin r → ZMod n) (state : Fin r → S) :
    step (obliviousRingSystem n (r * 2) .strong) alg Set.univ pairedFrames
      (pairedConfiguration base state alg.initLight) =
      pairedConfiguration
        (fun j => advance (base j) (alg.compute (state j) (pairedView base j)).2.2)
        (fun j => (alg.compute (state j) (pairedView base j)).1) alg.initLight := by
  funext i
  have hlook := paired_look base alg.initLight i
  simp only [step, Set.mem_univ, ite_true]
  change ((_, _), _) = ((_, _), _)
  rw [show (obliviousRingSystem n (r * 2) .strong).look pairedFrames
      (fun j => (pairedConfiguration base state alg.initLight j).1) i =
      pairedView base (pairIndex i) from hlook]
  apply Prod.ext
  · apply Prod.ext
    · exact paired_move base alg.initLight
        (fun j => (alg.compute (state j) (pairedView base j)).2.2) i
    · exact @Subsingleton.elim Unit inferInstance _ _
  · rfl

def execution (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    Execution (obliviousRingSystem n (r * 2) .strong) alg where
  conf := fun t => pairedConfiguration (controller alg t).1 (controller alg t).2 alg.initLight
  sched := fun _ => Set.univ
  adv := fun _ => pairedFrames
  step_eq := by
    intro t
    exact (pairedConfiguration_step alg (controller alg t).1 (controller alg t).2).symm

@[simp] theorem execution_initial
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    (execution alg).conf 0 = initialConfiguration (obliviousRingSystem n (r * 2) .strong)
      alg (pairedPositions (initialBases r)) := rfl

theorem execution_fsync (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    IsFSync (execution alg).sched := fun _ => rfl

theorem execution_fair (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    (execution alg).sched.Fair := by
  intro i t
  exact ⟨t, le_rfl, Set.mem_univ i⟩

/-- A visit to the reflection-axis node forces a collision with a distinct twin. -/
theorem axis_collision (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S)
    (t : ℕ) (i : Fin (r * 2))
    (hz : ((execution alg).conf t i).1.1 = (0 : ZMod n)) :
    ((execution alg).conf t (twin r i)).1.1 = ((execution alg).conf t i).1.1 := by
  change pairedPositions (controller alg t).1 (twin r i) =
    pairedPositions (controller alg t).1 i
  rw [pairedPositions_twin]
  change pairedPositions (controller alg t).1 i = (0 : ZMod n) at hz
  rw [hz, neg_zero]

/-- All source-goal conjuncts are discharged operationally: no external
safe-run, equal-view, memory-symmetry or failed-goal certificate is assumed. -/
theorem execution_not_source_goal (hr : 0 < r)
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ¬ ExclusivePerpetualGoal (execution alg).conf (SourceExclusive (execution alg)) := by
  intro hgoal
  let i : Fin (r * 2) := ⟨0, by omega⟩
  obtain ⟨t, _ht, hz⟩ := hgoal.1 i (0 : ZMod n) 0
  have hcollision := axis_collision alg t i hz
  have heq : twin r i = i := hgoal.2.1 t hcollision
  exact twin_ne i heq

/-- The even-team source obstruction for every applicable fixed ring and
positive even team, with a concrete tower-free start and fair counterexecution.
The proof permits arbitrary private memory in addition to the source's
oblivious specialization. -/
theorem source_even_team_counterexample (_hn : 3 ≤ n) (hr : 0 < r)
    (hsize : r * 2 < n)
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ∃ start : Fin (r * 2) → ZMod n, Function.Injective start ∧
      ∃ e : Execution (obliviousRingSystem n (r * 2) .strong) alg,
        e.conf 0 = initialConfiguration (obliviousRingSystem n (r * 2) .strong) alg start ∧
        IsFSync e.sched ∧ e.sched.Fair ∧
        ¬ ExclusivePerpetualGoal e.conf (SourceExclusive e) :=
  ⟨pairedPositions (initialBases r), initialPositions_injective hsize, execution alg,
    execution_initial alg, execution_fsync alg, execution_fair alg,
    execution_not_source_goal hr alg⟩

/-! ## Exact source tasks: safety is part of success

These endpoints quantify over every tower-free start and every actual allowed
round execution. They are unconditional impossibilities, not numerical team
minima or assertions that a uniform solver exists in the impossible class.
-/

theorem source_two_robot_impossible_fsync (hn : 3 ≤ n)
    (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  obtain ⟨start, hstart, e, hi, hfs, _hfair, hfail⟩ :=
    RingSmallTeamsBridge.source_two_robot_counterexample hn alg
  exact SourceOperational.not_algorithmRoundTask_of_counterexample
    (scheduler := IsFSync) (kind := .exclusivePerpetual) start hstart e hi hfs hfail

theorem source_two_robot_impossible_ssync (hn : 3 ≤ n)
    (alg : Algorithm (obliviousRingSystem n 2 .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsSSync .exclusivePerpetual alg := by
  intro h
  exact source_two_robot_impossible_fsync hn alg
    (SourceOperational.AlgorithmRoundTask.fsync_of_ssync (by decide) h)

theorem source_even_impossible_fsync (hn : 3 ≤ n) (hr : 0 < r)
    (hsize : r * 2 < n)
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  obtain ⟨start, hstart, e, hi, hfs, _hfair, hfail⟩ :=
    source_even_team_counterexample hn hr hsize alg
  exact SourceOperational.not_algorithmRoundTask_of_counterexample
    (scheduler := IsFSync) (kind := .exclusivePerpetual) start hstart e hi hfs hfail

theorem source_even_impossible_ssync (hn : 3 ≤ n) (hr : 0 < r)
    (hsize : r * 2 < n)
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsSSync .exclusivePerpetual alg := by
  intro h
  exact source_even_impossible_fsync hn hr hsize alg
    (SourceOperational.AlgorithmRoundTask.fsync_of_ssync (by omega) h)

/-- The source's original fixed-n, fixed-k wording, with no division or
factored-team restriction hidden in the exported proposition. -/
theorem source_even_team_impossible_fsync {k : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (heven : Even k) (hsize : k < n)
    (alg : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  obtain ⟨r, hr⟩ := heven
  have hkr : k = r * 2 := by omega
  clear hr
  subst k
  exact source_even_impossible_fsync (r := r) hn (by omega) hsize alg

theorem source_even_team_impossible_ssync {k : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (heven : Even k) (hsize : k < n)
    (alg : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ SourceOperational.AlgorithmRoundTask IsSSync .exclusivePerpetual alg := by
  intro h
  exact source_even_team_impossible_fsync hn hk heven hsize alg
    (SourceOperational.AlgorithmRoundTask.fsync_of_ssync hk h)

end MobilityMatters.Survey.ObliviousExploration.RingEvenTeams
