module

public import MobilityMatters.Survey.ObliviousExploration.RingBatchCache

@[expose] public section

/-!
# Fair completed cycles force fresh observations and physical progress

Cofinality of Look and Compute is derived from the actual batch phase control
and the source fairness definition (infinitely many completed Move phases).
The second endpoint excludes an eventually constant physical configuration
whenever some robot must move from every orientation of that configuration.
It finishes any old cycle, takes a fresh Look, computes and moves; no
fair-progress or source-algorithm correctness certificate is assumed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots

section Phases

variable {n k : ℕ} {d : Multiplicity} {S : Type*}
variable (alg : Algorithm (obliviousRingSystem n k d) S)
  (cfg : Configuration (obliviousRingSystem n k d) S)
  (active : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool)

theorem fair_active (hf : Fair alg cfg active frames) : active.Fair := by
  intro i T
  obtain ⟨t,ht,ha,_hp⟩ := hf i T
  exact ⟨t,ht,ha⟩

/-- A robot's own phase remains unchanged until its next activation,
regardless of all other robots' interleaved operations. -/
theorem phase_eq_of_inactive (i : Fin k) (T u : ℕ) (hu : T≤u)
    (hnone : ∀ t, T≤t → t<u → i∉active t) :
    (trace alg cfg active frames u).phase i = (trace alg cfg active frames T).phase i := by
  revert hnone
  induction u, hu using Nat.le_induction with
  | base => intro _; rfl
  | succ u hu ih =>
    intro hnone
    have hia : i∉active u := hnone u hu (by omega)
    change (step alg (active u) (frames u) (trace alg cfg active frames u)).phase i = _
    rw [phase_step, ite_eq_right hia]
    apply ih
    intro t ht htu
    exact hnone t ht (by omega)

theorem exists_next_activation (hf : active.Fair) (i : Fin k) (T : ℕ) :
    ∃ t≥T, i∈active t ∧
      (trace alg cfg active frames t).phase i = (trace alg cfg active frames T).phase i ∧
      (trace alg cfg active frames (t+1)).phase i =
        ((trace alg cfg active frames T).phase i).next := by
  have he : ∃ t, T≤t ∧ i∈active t := hf i T
  let t := Nat.find he
  have ht : T≤t ∧ i∈active t := Nat.find_spec he
  have hnone : ∀ u, T≤u → u<t → i∉active u := by
    intro u hu hut hia
    have hmin : t≤u := Nat.find_min' he ⟨hu,hia⟩
    omega
  have hphase := phase_eq_of_inactive alg cfg active frames i T t ht.1 hnone
  refine ⟨t,ht.1,ht.2,hphase,?_⟩
  change (step alg (active t) (frames t) (trace alg cfg active frames t)).phase i = _
  rw [phase_step, ite_eq_left ht.2, hphase]

theorem Phase.orbit_three (p desired : Phase) :
    desired=p ∨ desired=p.next ∨ desired=p.next.next := by
  cases p <;> cases desired <;> simp [Phase.next]

/-- Every phase is reached in a selected activation arbitrarily late. Only
the actual phase successor equation and active fairness are used. -/
theorem phase_activations_cofinal (hf : active.Fair) (i : Fin k) (desired : Phase) (T : ℕ) :
    ∃ t≥T, i∈active t ∧ (trace alg cfg active frames t).phase i=desired := by
  obtain ⟨u,hu,hua,hup,hun⟩ := exists_next_activation alg cfg active frames hf i T
  obtain ⟨v,hv,hva,hvp,hvn⟩ := exists_next_activation alg cfg active frames hf i (u+1)
  obtain ⟨w,hw,hwa,hwp,_hwn⟩ := exists_next_activation alg cfg active frames hf i (v+1)
  rcases Phase.orbit_three ((trace alg cfg active frames T).phase i) desired with hp|hp|hp
  · exact ⟨u,hu,hua,hup.trans hp.symm⟩
  · refine ⟨v,by omega,hva,?_⟩
    rw [hvp,hun]
    exact hp.symm
  · refine ⟨w,by omega,hwa,?_⟩
    rw [hwp,hvn,hun]
    exact hp.symm

theorem fair_phase_cofinal (hf : Fair alg cfg active frames) (i : Fin k)
    (desired : Phase) (T : ℕ) :
    ∃ t≥T, i∈active t ∧ (trace alg cfg active frames t).phase i=desired :=
  phase_activations_cofinal alg cfg active frames (fair_active alg cfg active frames hf) i desired T

theorem fair_of_active (hf : active.Fair) : Fair alg cfg active frames := by
  intro i T
  exact phase_activations_cofinal alg cfg active frames hf i .move T

/-- Completed-cycle fairness agrees exactly with ordinary fair activation for
the actual ordered batch engine; it introduces no stronger scheduler premise. -/
theorem fair_iff_active : Fair alg cfg active frames ↔ active.Fair :=
  ⟨fair_active alg cfg active frames, fair_of_active alg cfg active frames⟩

end Phases

section Oblivious

variable (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}

/-- A particular saved global observation is current whenever this robot has
a pending Compute or Move. No obligation is imposed in its Look phase. -/
def SeenAt (s : State n p.robots d Unit) (i : Fin p.robots)
    (cf : Fin p.robots → ZMod n × Unit) : Prop :=
  s.phase i≠.look → s.core.seen i=some cf

theorem step_seenAt (s : State n p.robots d Unit) (active : Set (Fin p.robots))
    (frames : Fin p.robots → Bool) (i : Fin p.robots)
    (cf : Fin p.robots → ZMod n × Unit)
    (hcur : (fun j => (s.core.conf j).1)=cf) (hs : SeenAt p s i cf) :
    SeenAt p (step (p.toAlgorithm n d) active frames s) i cf := by
  intro hnew
  by_cases hi : i∈active
  · cases hp : s.phase i with
    | look =>
      change (step (p.toAlgorithm n d) active frames s).core.seen i=some cf
      simpa [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, Function.update,
        obliviousRingSystem] using
        congrArg (fun q : Fin p.robots → ZMod n × Unit => some q) hcur
    | compute =>
      have hold := hs (by simp [hp])
      cases hsnap : s.core.snap i <;>
        simpa [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, hsnap] using hold
    | move =>
      exfalso
      apply hnew
      simp [step, hi, hp, Phase.next]
  · have hold := hs (by
      intro hlook
      apply hnew
      simpa [step, hi] using hlook)
    simpa [step, hi] using hold

/-- A nonstay held command changes the current node on a ring with at least
three nodes, for either orientation of the robot's saved Look frame. -/
theorem applyCommand_ne_self (hn : 3≤n) (origin : ZMod n) (frame : Bool)
    (a : RingStep) (ha : a≠.stay) : applyCommand origin frame a≠origin := by
  have h1 : (1 : ZMod n)≠0 := by
    intro hz
    have hdiv : n∣1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using hz)
    have hle : n≤1 := Nat.le_of_dvd (by decide : 0<1) hdiv
    omega
  cases a <;> cases frame <;> simp_all [applyCommand,ringSign]

/-- Under source fairness an eventually constant configuration cannot have a
robot that computes nonstay in every frame. Fresh observations and a subsequent
held move are derived from actual phase control and cache coherence. -/
theorem fair_not_static (hn : 3≤n)
    (cfg : Configuration (obliviousRingSystem n p.robots d) Unit)
    (active : RoundSchedule (Fin p.robots)) (frames : ℕ → Fin p.robots → Bool)
    (hf : Fair (p.toAlgorithm n d) cfg active frames) (T : ℕ) (i : Fin p.robots)
    (hen : ∀ b : Bool, p.compute n ((obliviousRingSystem n p.robots d).look
      (fun _ => b) (fun j => (trace (p.toAlgorithm n d) cfg active frames T).core.conf j |>.1) i)≠.stay)
    (hstatic : ∀ u≥T, (trace (p.toAlgorithm n d) cfg active frames u).core.conf =
      (trace (p.toAlgorithm n d) cfg active frames T).core.conf) : False := by
  let e := trace (p.toAlgorithm n d) cfg active frames
  let cf : Fin p.robots → ZMod n × Unit := fun j => (e T).core.conf j |>.1
  obtain ⟨l,hl,_hia,hlook⟩ := fair_phase_cofinal (p.toAlgorithm n d) cfg active frames hf i .look T
  have hseen : ∀ u≥l, SeenAt p (e u) i cf := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro hne; exact (hne hlook).elim
    | succ u hu ih =>
      apply step_seenAt p (e u) (active u) (frames u) i cf _ ih
      funext j
      change ((e u).core.conf j).1=((e T).core.conf j).1
      rw [hstatic u (by omega)]
  obtain ⟨u,hu,hmove,hphase⟩ := hf i (l+1)
  have hc := trace_cacheValid p cfg active frames u i
  simp only [CacheAt,hphase] at hc
  obtain ⟨old,hseenOld,_hsnap,_hown,hact⟩ := hc
  have hnotlook : (e u).phase i ≠ .look := by
    change (trace (p.toAlgorithm n d) cfg active frames u).phase i ≠ .look
    rw [hphase]
    decide
  have hseenFixed := hseen u (by omega) hnotlook
  have heq : old=cf := Option.some.inj (hseenOld.symm.trans hseenFixed)
  subst old
  obtain ⟨a,ha,hnew⟩ := move_current_origin p (e u) (active u) (frames u)
    (trace_cacheValid p cfg active frames u) i hmove hphase
  have haeq : a=p.compute n ((obliviousRingSystem n p.robots d).look (e u).lookFrame cf i) :=
    Option.some.inj (ha.symm.trans hact)
  have hnonstay : a≠.stay := by
    rw [haeq]
    have hh := hen ((e u).lookFrame i)
    change p.compute n ((obliviousRingSystem n p.robots d).look
      (fun _ => (e u).lookFrame i) cf i)≠.stay at hh
    exact hh
  have hnext : ((step (p.toAlgorithm n d) (active u) (frames u) (e u)).core.conf i).1.1 =
      ((e u).core.conf i).1.1 := by
    change ((e (u+1)).core.conf i).1.1=((e u).core.conf i).1.1
    rw [hstatic (u+1) (by omega),hstatic u (by omega)]
  exact applyCommand_ne_self hn ((e u).core.conf i).1.1 ((e u).lookFrame i) a hnonstay
    (hnew.symm.trans hnext)

end Oblivious
end MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
