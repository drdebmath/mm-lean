module

public import MobilityMatters.Assemble.DynamicRing

@[expose] public section

/-! Timing and coverage reductions for the known-bound dynamic-ring algorithm. -/

namespace MobilityMatters.Assemble.DynamicRing

variable {State : Type}

theorem knownNRule_not_terminate_before_bound (v : View) (phase : KnownNPhase)
    (elapsed blocked : ℕ) (h : elapsed < 3 * v.upperBound - 6) :
    (knownNRule v phase elapsed blocked).2 ≠ .terminate := by
  simp only [knownNRule, Nat.not_le_of_gt h, ↓reduceIte]
  cases phase <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem knownNProgram_not_terminate_before_bound (v : View) (s : ℕ)
    (h : (Nat.unpair s).1 < 3 * v.upperBound - 6) :
    (knownNProgram v s).2 ≠ .terminate := by
  exact knownNRule_not_terminate_before_bound v _ _ _ h

/-- No agent has stopped at any configuration through the decision time. -/
theorem knownN_not_stopped_before_decision (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w) (t : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6) :
    (run knownNAlgorithm w h schedule arbs t).stopped i = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := ih (by omega)
    have hc := (knownN_clock w h schedule arbs t i).resolve_left (by simp [hs])
    have hnt : (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
        ((run knownNAlgorithm w h schedule arbs t).state i)).2 ≠ .terminate := by
      apply knownNProgram_not_terminate_before_bound
      simpa [observation, hc] using (show t < 3 * (w.n + 3 + w.boundSlack) - 6 by omega)
    change (step knownNAlgorithm w (schedule t) (run knownNAlgorithm w h schedule arbs t) (arbs t _)).stopped i = false
    have hp : (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).2 ≠ .terminate := by
      simp only [proposed, hs, Bool.false_eq_true, ↓reduceIte]
      change (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
        ((run knownNAlgorithm w h schedule arbs t).state i)).2 ≠ .terminate
      exact hnt
    simp only [step, hs, Bool.false_or, decide_eq_false_iff_not, hp, not_false_eq_true]

/-- Both agents stop at exactly the same configuration, one after the paper's
completed-round decision time. -/
theorem knownN_stopped_iff (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w) (t : ℕ) (i : Fin 2) :
    (run knownNAlgorithm w h schedule arbs t).stopped i = true ↔
      3 * (w.n + 3 + w.boundSlack) - 6 + 1 ≤ t := by
  constructor
  · intro hs
    by_contra ht
    have hf := knownN_not_stopped_before_decision w h schedule arbs t i (by omega)
    simp [hf] at hs
  · intro ht
    let T := 3 * (w.n + 3 + w.boundSlack) - 6 + 1
    have hbase := knownN_stops_by_succ_bound w h schedule arbs i
    have hp : ∀ k, (run knownNAlgorithm w h schedule arbs (T + k)).stopped i = true := by
      intro k
      induction k with
      | zero => simpa [T] using hbase
      | succ k ih =>
        change (step knownNAlgorithm w (schedule (T + k))
          (run knownNAlgorithm w h schedule arbs (T + k)) (arbs (T + k) _)).stopped i = true
        simp [step, ih]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hp k

/-- Coverage by the decision configuration suffices for the full model goal:
stopping is recorded one configuration later and cannot occur sooner. -/
theorem knownN_coveredBy_of_coverage (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (coverage : ∀ v, ∃ t ≤ 3 * (w.n + 3 + w.boundSlack) - 6,
      ∃ i, (run knownNAlgorithm w h schedule arbs t).pos i = v) :
    CoveredBy knownNAlgorithm w h schedule arbs (3 * (w.n + 3 + w.boundSlack) - 6 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨t, ht, i, hi⟩ := coverage v
    exact ⟨t, by omega, i, hi⟩
  · intro i
    exact ⟨_, le_rfl, knownN_stops_by_succ_bound w h schedule arbs i⟩
  · intro t i hi v
    have ht := (knownN_stopped_iff w h schedule arbs t i).mp hi
    obtain ⟨s, hs, j, hj⟩ := coverage v
    exact ⟨s, by omega, j, hj⟩

/-- A single uninterrupted traversal of `n - 1` edges in the reference
positive direction visits every node. This is a geometric lemma about the
actual execution; it does not assert that such a traversal occurs. -/
theorem coverage_of_full_forward_run (a : Algorithm State) (w : World)
    (h : w.team = a.k) (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (T : ℕ)
    (hT : w.n + 2 ≤ T)
    (hpath : ∀ (t : ℕ) (ht : t ≤ w.n + 2), (run a w h schedule arbs t).pos i =
      (run a w h schedule arbs 0).pos i + ⟨t, by omega⟩) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ j, (run a w h schedule arbs t).pos j = v := by
  intro v
  let d : Fin (w.n + 3) := v - (run a w h schedule arbs 0).pos i
  have hd : d.val ≤ w.n + 2 := by have := d.isLt; omega
  refine ⟨d.val, le_trans hd hT, i, ?_⟩
  rw [hpath d.val hd]
  have hcast : (⟨d.val, by omega⟩ : Fin (w.n + 3)) = d := Fin.ext rfl
  rw [hcast]
  dsimp [d]
  simp

/-- A counter that starts at zero and grows by at most one attains every
integer up to its current value. -/
theorem unit_progress_attains (steps : ℕ → ℕ) (hzero : steps 0 = 0)
    (hstep : ∀ t, steps (t + 1) = steps t ∨ steps (t + 1) = steps t + 1)
    (T x : ℕ) (hx : x ≤ steps T) :
    ∃ t ≤ T, steps t = x := by
  induction T with
  | zero =>
    have : x = 0 := by omega
    exact ⟨0, le_rfl, by simpa [this] using hzero⟩
  | succ T ih =>
    by_cases he : x = steps (T + 1)
    · exact ⟨T + 1, le_rfl, he.symm⟩
    · have hx' : x ≤ steps T := by rcases hstep T with h | h <;> omega
      obtain ⟨t, ht, hval⟩ := ih hx'
      exact ⟨t, by omega, hval⟩

/-- Even with waits between moves, `n - 1` forward edge traversals by one
agent suffice for coverage. The counter and position hypotheses describe the
execution and must be established separately from the algorithm and schedule. -/
theorem coverage_of_forward_progress (a : Algorithm State) (w : World)
    (h : w.team = a.k) (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (T : ℕ)
    (steps : ℕ → ℕ) (hzero : steps 0 = 0)
    (hstep : ∀ t, steps (t + 1) = steps t ∨ steps (t + 1) = steps t + 1)
    (hprogress : w.n + 2 ≤ steps T)
    (hpath : ∀ t ≤ T, (run a w h schedule arbs t).pos i =
      (run a w h schedule arbs 0).pos i +
        ⟨steps t % (w.n + 3), Nat.mod_lt _ (by omega)⟩) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ j, (run a w h schedule arbs t).pos j = v := by
  intro v
  let d : Fin (w.n + 3) := v - (run a w h schedule arbs 0).pos i
  have hd : d.val ≤ w.n + 2 := by have := d.isLt; omega
  obtain ⟨t, ht, hval⟩ := unit_progress_attains steps hzero hstep T d.val (le_trans hd hprogress)
  refine ⟨t, ht, i, ?_⟩
  rw [hpath t ht, hval]
  have hcast : (⟨d.val % (w.n + 3), Nat.mod_lt _ (by omega)⟩ : Fin (w.n + 3)) = d := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt d.isLt]
  rw [hcast]
  dsimp [d]
  simp

/-- The remaining geometric assertion, stated uniformly over all starts,
private orientations, upper-bound slack, and deletion schedules. -/
def KnownNDecisionCoverage : Prop :=
  ∀ (w : World) (h : w.team = knownNAlgorithm.k) (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (v : Fin (w.n + 3)),
    ∃ t ≤ 3 * (w.n + 3 + w.boundSlack) - 6,
      ∃ i, (run knownNAlgorithm w h schedule arbs t).pos i = v

theorem knownN_uniformBound_of_decisionCoverage (coverage : KnownNDecisionCoverage)
    (w : World) :
    UniformBound knownNAlgorithm w (3 * (w.n + 3 + w.boundSlack) - 6 + 1) := by
  intro h schedule arbs
  exact knownN_coveredBy_of_coverage w h schedule arbs (coverage w h schedule arbs)

theorem knownN_solves_of_decisionCoverage (coverage : KnownNDecisionCoverage)
    (w : World) : Solves knownNAlgorithm w := by
  intro h schedule arbs
  exact ⟨_, knownN_uniformBound_of_decisionCoverage coverage w h schedule arbs⟩

/-- For two agents, seeing the other on one's local port 0 is reciprocal:
the occupant sees the first agent in the node. If their private orientations
agree, the occupant is itself on local port 0. -/
theorem knownN_catch_reciprocal (w : World) (c : Config knownNAlgorithm w)
    (i j : Fin 2) (hne : i ≠ j) (hpos : c.pos i = c.pos j)
    (hi : c.port i = none) (hj : c.port j = some (w.reversed i.val)) :
    (observation knownNAlgorithm w c i).ownPort = none ∧
    (observation knownNAlgorithm w c i).onPort0 = 1 ∧
    (observation knownNAlgorithm w c j).atNode = 1 ∧
    (w.reversed i.val = w.reversed j.val →
      (observation knownNAlgorithm w c j).ownPort = some false) := by
  dsimp only [knownNAlgorithm] at *
  fin_cases i <;> fin_cases j <;>
    simp_all [observation, localPort, Finset.univ_fin2]
  all_goals simp_all [Finset.filter_insert, Finset.filter_singleton]


/-- In the reciprocal catch configuration, equal orientations give opposite
subsequent roles, provided the caught agent does not first trigger the higher
priority blocked-streak or failed-access tests. -/
theorem knownN_catch_roles (w : World) (c : Config knownNAlgorithm w)
    (i j : Fin 2) (hne : i ≠ j) (hpos : c.pos i = c.pos j)
    (hi : c.port i = none) (hj : c.port j = some (w.reversed i.val))
    (horient : w.reversed i.val = w.reversed j.val)
    (elapsed blockedi blockedj : ℕ)
    (ht : elapsed < 3 * (w.n + 3 + w.boundSlack) - 6)
    (hblocked : ¬ (elapsed ≥ 2 * (w.n + 3 + w.boundSlack) - 4 ∧
      blockedj ≥ (w.n + 3 + w.boundSlack) - 1))
    (hfailed : c.lastFailed j = false) :
    knownNRule (observation knownNAlgorithm w c i) .init elapsed blockedi = (.bounce, .port1) ∧
    knownNRule (observation knownNAlgorithm w c j) .init elapsed blockedj = (.forward, .port0) := by
  obtain ⟨hiport, hicatch, hjnode, hjport⟩ := knownN_catch_reciprocal w c i j hne hpos hi hj
  have hjport := hjport horient
  have htI : elapsed < 3 * (observation knownNAlgorithm w c i).upperBound - 6 := ht
  have htJ : elapsed < 3 * (observation knownNAlgorithm w c j).upperBound - 6 := ht
  have hbJ : ¬ (elapsed ≥ 2 * (observation knownNAlgorithm w c j).upperBound - 4 ∧
      blockedj ≥ (observation knownNAlgorithm w c j).upperBound - 1) := hblocked
  have hfJ : (observation knownNAlgorithm w c j).lastFailed = false := hfailed
  constructor
  · simp [knownNRule, Nat.not_le_of_gt htI, hiport, hicatch]
  · simp [knownNRule, Nat.not_le_of_gt htJ, hfJ, hjport, hjnode]
    omega


#print axioms unit_progress_attains
#print axioms coverage_of_forward_progress
#print axioms coverage_of_full_forward_run
#print axioms knownN_catch_roles

#print axioms knownN_uniformBound_of_decisionCoverage
#print axioms knownN_solves_of_decisionCoverage
#print axioms knownN_catch_reciprocal
#print axioms knownN_not_stopped_before_decision
#print axioms knownN_stopped_iff
#print axioms knownN_coveredBy_of_coverage

end MobilityMatters.Assemble.DynamicRing
