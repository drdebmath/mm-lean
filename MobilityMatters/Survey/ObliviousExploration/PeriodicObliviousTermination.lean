module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicCoverage

@[expose] public section

/-!
# The full divisibility obstruction to oblivious terminating ring exploration

Flocchini, Ilcinkas, Pelc and Santoro (Algorithmica 2013), Lemma 2.1,
printed page 7 / local PDF page 8: if `k < n` and `k | n`, no deterministic
oblivious team explores an `n`-node ring with termination from every tower-free
start. The source's model is Section 2.1 (printed pages 5--7): anonymous,
unoriented ring, identical oblivious robots, full visibility, weak multiplicity
detection, adversarial choice of identical-looking incident edges, and ASYNC
instantaneous moves. The synchronous adversary in the proof is allowed.

This native proof permits the stronger full count view and uses the previously
constructed initialized FSYNC trace. Every robot's action is constant because
its native view stays fixed and it has no private state. If that action is stay,
node one is never visited. Otherwise every robot moves at every round, so the
trace cannot stabilize. This includes spacing two, which the arbitrary-memory
collective-coverage obstruction intentionally excludes.

The adversary here alternates direction on moves instead of using the source's
fixed direction; both preserve the same native view and defeat termination.
The fixed-size/team source and actual assembled ASYNC/SSYNC model endpoints are
proved with no equal-view, simulation, failure, or correctness premise. The
source positive algorithm and logarithmic resource bound are separate results.
-/

namespace MobilityMatters.Survey.ObliviousExploration.PeriodicObliviousTermination

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open PeriodicGeometry PeriodicControl ExclusiveContracts

/-- Exact fixed parameters of Flocchini Lemma 2.1. -/
structure DivisibilityParameters (n k : ℕ) : Prop where
  ring : 3 ≤ n
  positive : 0 < k
  divides : k ∣ n
  smaller : k < n

theorem DivisibilityParameters.spacing {n k : ℕ} (h : DivisibilityParameters n k) :
    ∃ m : ℕ, 2 ≤ m ∧ k*m = n := by
  obtain ⟨m, hm⟩ := h.divides
  refine ⟨m, ?_, hm.symm⟩
  by_contra hsmall
  have hm1 : m ≤ 1 := by omega
  have hle := Nat.mul_le_mul_left k hm1
  rw [← hm] at hle
  have hs := h.smaller
  omega

/-- An oblivious program has exactly the same action in every controller round;
the native geometry has already proved that its view stays fixed. -/
theorem action_constant (p : ObliviousRingProgram) (n : ℕ) (v : RingView n) (t : ℕ) :
    action (p.toAlgorithm n .strong) v t = p.compute n v := rfl

/-- A program choosing stay never changes the shared position offset. -/
theorem phase_stay (p : ObliviousRingProgram) (n : ℕ) (v : RingView n)
    (hs : p.compute n v = .stay) (t : ℕ) :
    phase (p.toAlgorithm n .strong) v t = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [phase, action_constant, hs, nextPhase, ih]

/-- Any nonstay command toggles the offset on every round, not just infinitely
often; obliviousness prevents a later state-based change to stay. -/
theorem phase_nonstay (p : ObliviousRingProgram) (n : ℕ) (v : RingView n)
    (hs : p.compute n v ≠ .stay) (t : ℕ) :
    phase (p.toAlgorithm n .strong) v (t+1) = !(phase (p.toAlgorithm n .strong) v t) := by
  rw [phase, action_constant]
  cases hc : p.compute n v with
  | stay => exact (hs hc).elim
  | forward => rfl
  | backward => rfl

private theorem one_ne_zero (n : ℕ) (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro hz
  have hdiv : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp
    (by simpa only [Nat.cast_one] using hz)
  have hle : n ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

/-- The two possible offsets designate distinct ring nodes. -/
theorem offset_toggle_ne (n : ℕ) (hn : 2 ≤ n) (b : Bool) :
    offset n (!b) ≠ offset n b := by
  have h10 := one_ne_zero n hn
  cases b <;> simp [offset, h10, Ne.symm h10]

/-- Under a nonstay command every actual robot changes node every round. -/
theorem execution_moves_every_round (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 0 < m) (hn : 3 ≤ p.robots*m)
    (hs : p.compute (p.robots*m) (view p.robots m) ≠ .stay)
    (t : ℕ) (i : Fin p.robots) :
    ((PeriodicBridge.execution hk hm (p.toAlgorithm (p.robots*m) .strong)).conf (t+1) i).1.1 ≠
      ((PeriodicBridge.execution hk hm (p.toAlgorithm (p.robots*m) .strong)).conf t i).1.1 := by
  change PeriodicGeometry.positions p.robots m i +
      offset (p.robots*m) (phase (p.toAlgorithm (p.robots*m) .strong) (view p.robots m) (t+1)) ≠
    PeriodicGeometry.positions p.robots m i +
      offset (p.robots*m) (phase (p.toAlgorithm (p.robots*m) .strong) (view p.robots m) t)
  rw [phase_nonstay p (p.robots*m) (view p.robots m) hs t]
  intro heq
  exact offset_toggle_ne (p.robots*m) (by omega) _ (add_left_cancel heq)

/-- A moving oblivious periodic execution fails the stopping part of the actual
terminating goal, including when spacing two makes collective coverage possible. -/
theorem nonstay_execution_not_terminating (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 0 < m) (hn : 3 ≤ p.robots*m)
    (hs : p.compute (p.robots*m) (view p.robots m) ≠ .stay) :
    ¬ TerminatingGoal (PeriodicBridge.execution hk hm (p.toAlgorithm (p.robots*m) .strong)).conf := by
  rintro ⟨_hcover, T, hT⟩
  let i : Fin p.robots := ⟨0, hk⟩
  have heq := congrArg (fun cfg => (cfg i).1.1) (hT (T+1) (by omega))
  exact execution_moves_every_round p m hk hm hn hs T i heq

/-- If the common action is stay, every robot remains at its original residue
zero node, while node one has nonzero residue modulo the spacing. -/
theorem stay_execution_not_teamExplores (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 2 ≤ m)
    (hs : p.compute (p.robots*m) (view p.robots m) = .stay) :
    ¬ TeamExplores (PeriodicBridge.execution hk (by omega)
      (p.toAlgorithm (p.robots*m) .strong)).conf := by
  intro hgoal
  obtain ⟨t, i, hi⟩ := hgoal (1 : ZMod (p.robots*m))
  change PeriodicGeometry.positions p.robots m i + offset (p.robots*m)
    (phase (p.toAlgorithm (p.robots*m) .strong) (view p.robots m) t) = 1 at hi
  rw [phase_stay p (p.robots*m) (view p.robots m) hs t] at hi
  have hi' : PeriodicGeometry.positions p.robots m i = 1 := by simpa [offset] using hi
  have hred := congrArg (spacingReduction p.robots m) hi'
  rw [spacingReduction_positions, map_one] at hred
  exact one_ne_zero m hm hred.symm

/-- Every oblivious program's actual periodic trace fails termination, for all
spacings at least two. This is a conclusion, not a premise on the program. -/
theorem execution_not_terminating (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 2 ≤ m) (hn : 3 ≤ p.robots*m) :
    ¬ TerminatingGoal (PeriodicBridge.execution hk (by omega)
      (p.toAlgorithm (p.robots*m) .strong)).conf := by
  by_cases hs : p.compute (p.robots*m) (view p.robots m) = .stay
  · intro hgoal
    exact stay_execution_not_teamExplores p m hk hm hs hgoal.teamExplores
  · exact nonstay_execution_not_terminating p m hk (by omega) hn hs

/-- Concrete initialized, tower-free, fair FSYNC counterexecution, with actual
node and opposite-edge safety. It need not fail coverage when it moves. -/
def TerminatingCounterexample {n k : ℕ}
    (alg : Algorithm (obliviousRingSystem n k .strong) Unit) : Prop :=
  ∃ start : Fin k → ZMod n, Function.Injective start ∧
    ∃ e : Execution (obliviousRingSystem n k .strong) alg,
      e.conf 0 = initialConfiguration (obliviousRingSystem n k .strong) alg start ∧
      IsFSync e.sched ∧ e.sched.Fair ∧ SourceExclusive e ∧ ¬ TerminatingGoal e.conf

theorem spacing_terminating_counterexample (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 2 ≤ m) (hn : 3 ≤ p.robots*m) :
    TerminatingCounterexample (p.toAlgorithm (p.robots*m) .strong) := by
  have hmpos : 0 < m := by omega
  exact ⟨PeriodicGeometry.positions p.robots m,
    PeriodicGeometry.positions_injective hk hmpos,
    PeriodicBridge.execution hk hmpos (p.toAlgorithm (p.robots*m) .strong),
    PeriodicBridge.execution_initial hk hmpos (p.toAlgorithm (p.robots*m) .strong),
    PeriodicBridge.execution_fsync hk hmpos (p.toAlgorithm (p.robots*m) .strong),
    PeriodicBridge.execution_fair hk hmpos (p.toAlgorithm (p.robots*m) .strong),
    PeriodicBridge.execution_sourceExclusive hk hmpos hn (p.toAlgorithm (p.robots*m) .strong),
    execution_not_terminating p m hk hm hn⟩

/-- Flocchini Lemma 2.1 in the native count-view engine, retaining every fixed
applicable `n,k` before quantifying over programs. -/
theorem source_divisibility_obstruction :
    ∀ n k, DivisibilityParameters n k → ∀ p : ObliviousRingProgram, p.robots = k →
      TerminatingCounterexample (p.toAlgorithm n .strong) := by
  intro n k h p hp
  subst k
  obtain ⟨m, hm, hsize⟩ := h.spacing
  subst n
  exact spacing_terminating_counterexample p m h.positive hm h.ring

/-- Actual native task failure, with every allowed initial start quantified by
the model. A particular initialized FSYNC run supplies its counterexample. -/
theorem native_terminating_task_fails (scheduler : Assumptions.Family.Scheduler.Meaning)
    (hs : scheduler.AdmitsFSync)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (h : DivisibilityParameters w.n p.robots) :
    ¬ Assumptions.Model.Topology.RingWholeView.task
        { Models.parts_ring with scheduler := scheduler } p w := by
  obtain ⟨m, hm, hsize⟩ := h.spacing
  cases w with
  | mk n hn =>
    dsimp at hsize
    subst n
    have hmpos : 0 < m := by omega
    let e := PeriodicBridge.execution h.positive hmpos (p.toAlgorithm (p.robots*m) .strong)
    let : Nonempty (Fin p.robots) := ⟨⟨0, h.positive⟩⟩
    intro htask
    have hstart : Function.Injective (PeriodicGeometry.positions p.robots m) :=
      PeriodicGeometry.positions_injective h.positive hmpos
    have hgoal := htask (PeriodicGeometry.positions p.robots m) hstart e.toRelaxed
      (PeriodicBridge.execution_initial h.positive hmpos (p.toAlgorithm (p.robots*m) .strong))
      (PeriodicCoverage.terminating_execution_env scheduler p m h.positive hmpos)
      (hs e
        (PeriodicBridge.execution_fsync h.positive hmpos (p.toAlgorithm (p.robots*m) .strong)))
    exact execution_not_terminating p m h.positive hm hn hgoal

/-- Fixed-size/team impossibility shape for the complete source parameter range. -/
def ModelDivisibilityImpossibility (M : Formalization.Model) : Prop :=
  ∀ n k, DivisibilityParameters n k →
    Formalization.ScopedQuestion M (fixedScope M n k) .finite .finite .finite .finite

/-- The assembled ASYNC terminating model satisfies the full divisibility bound. -/
theorem model_ring_divisibility_impossibility : ModelDivisibilityImpossibility Models.model_ring := by
  intro n k hparams
  apply Formalization.ScopedQuestion.of_counterexamples
  intro p hp _ha _hc _hb _ht hi
  obtain ⟨w, hw⟩ := hi
  have hpteam : p.robots = k := hp
  have hwsize : w.n = n := hw.2
  have hfixed : DivisibilityParameters w.n p.robots := by
    rw [hpteam, hwsize]
    exact hparams
  exact ⟨w, hw, native_terminating_task_fails Assumptions.Family.Scheduler.Async.meaning
    Assumptions.Family.Scheduler.Async.admitsFSync p w hfixed⟩

/-- The assembled SSYNC terminating model satisfies the same full bound. -/
theorem model_ring_ssync_divisibility_impossibility :
    ModelDivisibilityImpossibility Models.model_ring_ssync := by
  intro n k hparams
  apply Formalization.ScopedQuestion.of_counterexamples
  intro p hp _ha _hc _hb _ht hi
  obtain ⟨w, hw⟩ := hi
  have hpteam : p.robots = k := hp
  have hwsize : w.n = n := hw.2
  have hfixed : DivisibilityParameters w.n p.robots := by
    rw [hpteam, hwsize]
    exact hparams
  exact ⟨w, hw, native_terminating_task_fails Assumptions.Family.Scheduler.SSync.meaning
    Assumptions.Family.Scheduler.SSync.admitsFSync p w hfixed⟩

/-- Both source classes contain genuine admitted algorithms and worlds for
every applicable fixed pair. No solver for an impossible class is required. -/
theorem fixed_scopes_inhabited (n k : ℕ) (h : DivisibilityParameters n k) :
    (∃ p : Models.model_ring.Algo,
      (fixedScope Models.model_ring n k).programs p ∧
      (fixedScope Models.model_ring n k).inhabitedFor p) ∧
    (∃ p : Models.model_ring_ssync.Algo,
      (fixedScope Models.model_ring_ssync n k).programs p ∧
      (fixedScope Models.model_ring_ssync n k).inhabitedFor p) := by
  let p : ObliviousRingProgram :=
    { robots := k, initPos := fun _ _ _ => 0, compute := fun _ _ => .stay }
  have hr : ∃ p : Models.model_ring.Algo,
      (fixedScope Models.model_ring n k).programs p ∧
      (fixedScope Models.model_ring n k).inhabitedFor p := by
    refine ⟨p, rfl, ⟨⟨n, h.ring⟩, ?_, rfl⟩⟩
    exact ⟨h.positive, h.smaller⟩
  exact ⟨hr, hr⟩

end MobilityMatters.Survey.ObliviousExploration.PeriodicObliviousTermination
