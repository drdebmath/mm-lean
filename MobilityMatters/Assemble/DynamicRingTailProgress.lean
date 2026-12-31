module

public import MobilityMatters.Assemble.DynamicRingOpposingProgress

@[expose] public section

/-! Opposite-direction progress from an arbitrary co-located configuration. -/
namespace MobilityMatters.Assemble.DynamicRing

variable {State : Type}

/-- A request's physical port determines its physical destination. -/
theorem agentRequest_of_desired (w : World) (i : Fin k) (v : Fin (w.n + 3))
    (act : Action) (p : Bool) (hp : desiredPort w i act = some p) :
    agentRequest w i v act = .move (if p then v - 1 else v + 1) := by
  cases act <;> cases hr : w.reversed i.val <;> cases p <;>
    simp_all [desiredPort, agentRequest, request]

/-- On any round, a physical-port request either stays or follows that port. -/
theorem step_physical_displacement (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (p : Bool)
    (hp : desiredPort w i (proposed a w c i).2 = some p) :
    (step a w d c arb).pos i = c.pos i ∨
      (step a w d c arb).pos i = (if p then c.pos i - 1 else c.pos i + 1) := by
  classical
  by_cases hg : granted a w c arb i
  · rw [step_pos_granted a w d c arb i hg, agentRequest_of_desired w i _ _ p hp]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, MobilityMatters.Assemble.DynamicGraph.move] <;>
      split <;> simp_all
  · left
    simp [step, hg]

/-- The number of node-to-node moves in a suffix of an execution. -/
noncomputable def tailMoveCount (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k)
    (base length : ℕ) : ℕ := by
  classical
  exact ∑ s ∈ Finset.range length, if (run a w h schedule arbs (base+s+1)).pos i =
      (run a w h schedule arbs (base+s)).pos i then 0 else 1

theorem tailMoveCount_zero (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (base : ℕ) :
    tailMoveCount a w h schedule arbs i base 0 = 0 := by
  simp [tailMoveCount]

theorem tailMoveCount_succ (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (base t : ℕ) :
    tailMoveCount a w h schedule arbs i base (t+1) = tailMoveCount a w h schedule arbs i base t +
      if (run a w h schedule arbs (base+t+1)).pos i = (run a w h schedule arbs (base+t)).pos i then 0 else 1 := by
  classical
  simp [tailMoveCount, Finset.sum_range_succ]

theorem tailMoveCount_unit_step (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (base t : ℕ) :
    tailMoveCount a w h schedule arbs i base (t+1) = tailMoveCount a w h schedule arbs i base t ∨
      tailMoveCount a w h schedule arbs i base (t+1) = tailMoveCount a w h schedule arbs i base t + 1 := by
  classical
  rw [tailMoveCount_succ]
  split <;> simp

/-- If every round in a suffix requests the same physical port, its actual
positions follow the corresponding contiguous explored arc. -/
theorem tail_physical_arc (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k)
    (base U : ℕ) (p : Bool)
    (hport : ∀ t < U, desiredPort w i
      (proposed a w (run a w h schedule arbs (base+t)) i).2 = some p) :
    ∀ t ≤ U, (run a w h schedule arbs (base+t)).pos i =
      if p then (run a w h schedule arbs base).pos i -
        Fin.ofNat (w.n + 3) (tailMoveCount a w h schedule arbs i base t)
      else (run a w h schedule arbs base).pos i +
        Fin.ofNat (w.n + 3) (tailMoveCount a w h schedule arbs i base t) := by
  intro t ht
  induction t with
  | zero =>
    rw [tailMoveCount_zero a w h schedule arbs i base]
    cases p <;> simp [Fin.ofNat]
  | succ t ih =>
    have ha := hport t (by omega)
    have hdis := step_physical_displacement a w (schedule (base+t))
      (run a w h schedule arbs (base+t)) (arbs (base+t) _) i p ha
    change (run a w h schedule arbs (base+t+1)).pos i =
      (run a w h schedule arbs (base+t)).pos i ∨
      (run a w h schedule arbs (base+t+1)).pos i =
        if p then (run a w h schedule arbs (base+t)).pos i - 1
        else (run a w h schedule arbs (base+t)).pos i + 1 at hdis
    have hi := ih (by omega)
    change (run a w h schedule arbs (base+t+1)).pos i = _
    cases hp : p with
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hdis hi ⊢
      rcases hdis with he | he
      · rw [he, tailMoveCount_succ a w h schedule arbs i base t]
        simp [he, hi]
      · have hne : (run a w h schedule arbs (base+t+1)).pos i ≠
            (run a w h schedule arbs (base+t)).pos i := by
          rw [he]
          exact add_ne_left.mpr one_ne_zero
        rw [he, hi, tailMoveCount_succ a w h schedule arbs i base t]
        simp only [Nat.add_assoc] at hne
        simp [hne, add_assoc]
        simpa using (Fin.ofNat_add (tailMoveCount a w h schedule arbs i base t)
          (1 : Fin (w.n + 3)))
    | true =>
      simp only [hp, ↓reduceIte] at hdis hi ⊢
      rcases hdis with he | he
      · rw [he, tailMoveCount_succ a w h schedule arbs i base t]
        simp [he, hi]
      · have hne : (run a w h schedule arbs (base+t+1)).pos i ≠
            (run a w h schedule arbs (base+t)).pos i := by
          rw [he]
          exact fun hx => one_ne_zero (sub_eq_self.mp hx)
        rw [he, hi, tailMoveCount_succ a w h schedule arbs i base t]
        simp [hne, sub_sub]
        simpa using (Fin.ofNat_add (tailMoveCount a w h schedule arbs i base t)
          (1 : Fin (w.n + 3)))

private theorem tail_fin2_other (i j k : Fin 2) (hij : i ≠ j) (hki : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Opposite physical requests are both granted when any retained port is
consistent with its occupant's request. -/
theorem opposite_physical_granted (w : World) (c : Config knownNAlgorithm w)
    (arb : Arbitration knownNAlgorithm w c) (i j : Fin 2) (hij : i ≠ j)
    (hi : desiredPort w i (proposed knownNAlgorithm w c i).2 = some false)
    (hj : desiredPort w j (proposed knownNAlgorithm w c j).2 = some true)
    (hpi : c.port i = none ∨ c.port i = some false)
    (hpj : c.port j = none ∨ c.port j = some true) :
    granted knownNAlgorithm w c arb i ∧ granted knownNAlgorithm w c arb j := by
  constructor
  · apply uncontested_port_granted knownNAlgorithm w c arb i false hi
    · intro k hki _
      have he := tail_fin2_other i j k hij hki
      subst k
      rcases hpj with hpj | hpj <;> simp [hpj]
    · intro k hki _
      have he := tail_fin2_other i j k hij hki
      subst k
      intro hbad
      have hh := hj.symm.trans hbad
      cases Option.some.inj hh
  · apply uncontested_port_granted knownNAlgorithm w c arb j true hj
    · intro k hkj _
      have he := tail_fin2_other j i k (Ne.symm hij) hkj
      subst k
      rcases hpi with hpi | hpi <;> simp [hpi]
    · intro k hkj _
      have he := tail_fin2_other j i k (Ne.symm hij) hkj
      subst k
      intro hbad
      have hh := hi.symm.trans hbad
      cases Option.some.inj hh

/-- For distinct physical edges, two opposite physical requests with
consistent occupied ports cannot both fail to move. -/
theorem opposite_physical_one_moves (w : World) (d : Deletion w)
    (c : Config knownNAlgorithm w) (arb : Arbitration knownNAlgorithm w c)
    (i j : Fin 2) (hij : i ≠ j)
    (hi : desiredPort w i (proposed knownNAlgorithm w c i).2 = some false)
    (hj : desiredPort w j (proposed knownNAlgorithm w c j).2 = some true)
    (hpi : c.port i = none ∨ c.port i = some false)
    (hpj : c.port j = none ∨ c.port j = some true)
    (hedges : ¬ ((c.pos i = c.pos j ∧ c.pos i + 1 = c.pos j - 1) ∨
      (c.pos i = c.pos j - 1 ∧ c.pos i + 1 = c.pos j))) :
    (step knownNAlgorithm w d c arb).pos i = c.pos i + 1 ∨
      (step knownNAlgorithm w d c arb).pos j = c.pos j - 1 := by
  obtain ⟨hgi, hgj⟩ := opposite_physical_granted w c arb i j hij hi hj hpi hpj
  have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i + 1) :=
    request_is_cycle_edge (c.pos i) (c.pos i + 1) .port0 rfl
  have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j - 1) :=
    request_is_cycle_edge (c.pos j) (c.pos j - 1) .port1 rfl
  rcases snapshot_one_of_two_edges w d (c.pos i) (c.pos i + 1) (c.pos j) (c.pos j - 1)
      hei hej hedges with hfree | hfree
  · left
    rw [step_pos_granted knownNAlgorithm w d c arb i hgi,
      agentRequest_of_desired (k := knownNAlgorithm.k) w i _ _ false hi]
    simp [MobilityMatters.Assemble.DynamicGraph.move, hfree]
  · right
    rw [step_pos_granted knownNAlgorithm w d c arb j hgj,
      agentRequest_of_desired (k := knownNAlgorithm.k) w j _ _ true hj]
    simp [MobilityMatters.Assemble.DynamicGraph.move, hfree]

/-- Consistency of a fixed physical port persists for the whole suffix. -/
theorem tail_physical_port_consistent (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k)
    (base U : ℕ) (p : Bool)
    (hport : ∀ t < U, desiredPort w i
      (proposed a w (run a w h schedule arbs (base+t)) i).2 = some p)
    (hbase : (run a w h schedule arbs base).port i = none ∨
      (run a w h schedule arbs base).port i = some p) :
    ∀ t ≤ U, (run a w h schedule arbs (base+t)).port i = none ∨
      (run a w h schedule arbs (base+t)).port i = some p := by
  intro t ht
  cases t with
  | zero => simpa using hbase
  | succ t =>
    change (step a w (schedule (base+t)) (run a w h schedule arbs (base+t))
      (arbs (base+t) _)).port i = none ∨
      (step a w (schedule (base+t)) (run a w h schedule arbs (base+t))
      (arbs (base+t) _)).port i = some p
    exact step_port_is_requested_or_none a w (schedule (base+t))
      (run a w h schedule arbs (base+t)) (arbs (base+t) _) i p (hport t (by omega))

/-- A sufficient total of opposite arc moves covers the ring within the
suffix. -/
theorem tail_opposite_coverage_of_progress (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (i j : Fin 2) (base T : ℕ)
    (hstart : (run knownNAlgorithm w h schedule arbs base).pos i =
      (run knownNAlgorithm w h schedule arbs base).pos j)
    (hi : ∀ t < T, desiredPort w i
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+t)) i).2 = some false)
    (hj : ∀ t < T, desiredPort w j
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+t)) j).2 = some true)
    (hprogress : w.n + 2 ≤ tailMoveCount knownNAlgorithm w h schedule arbs i base T +
      tailMoveCount knownNAlgorithm w h schedule arbs j base T) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs (base+t)).pos k = v := by
  intro v
  have ha := tail_physical_arc knownNAlgorithm w h schedule arbs i base T false hi
  have hb := tail_physical_arc knownNAlgorithm w h schedule arbs j base T true hj
  have hc : w.n + 3 - 1 ≤ tailMoveCount knownNAlgorithm w h schedule arbs i base T +
      tailMoveCount knownNAlgorithm w h schedule arbs j base T := by omega
  rcases opposing_arc_covers (w.n+3) (by omega)
      ((run knownNAlgorithm w h schedule arbs base).pos i) v
      (tailMoveCount knownNAlgorithm w h schedule arbs i base T)
      (tailMoveCount knownNAlgorithm w h schedule arbs j base T) hc with hl | hr
  · obtain ⟨d, hd, hv⟩ := hl
    obtain ⟨t, ht, he⟩ := unit_progress_attains
      (tailMoveCount knownNAlgorithm w h schedule arbs i base)
      (tailMoveCount_zero _ _ _ _ _ _ _)
      (tailMoveCount_unit_step _ _ _ _ _ _ _) T d hd
    refine ⟨t, ht, i, ?_⟩
    have hh := ha t ht
    simp only [Bool.false_eq_true, ↓reduceIte, he, Fin.ofNat] at hh
    exact hh.trans hv
  · obtain ⟨d, hd, hv⟩ := hr
    obtain ⟨t, ht, he⟩ := unit_progress_attains
      (tailMoveCount knownNAlgorithm w h schedule arbs j base)
      (tailMoveCount_zero _ _ _ _ _ _ _)
      (tailMoveCount_unit_step _ _ _ _ _ _ _) T d hd
    refine ⟨t, ht, j, ?_⟩
    have hh := hb t ht
    simp only [↓reduceIte, he, Fin.ofNat] at hh
    rw [← hstart] at hh
    exact hh.trans hv

/-- Opposite fixed physical directions make joint progress while the two
suffix arcs have fewer than `n - 1` edges. -/
theorem tail_opposite_progress_succ (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (i j : Fin 2) (hij : i ≠ j) (base T t : ℕ) (ht : t < T)
    (hstart : (run knownNAlgorithm w h schedule arbs base).pos i =
      (run knownNAlgorithm w h schedule arbs base).pos j)
    (hi : ∀ s < T, desiredPort w i
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+s)) i).2 = some false)
    (hj : ∀ s < T, desiredPort w j
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+s)) j).2 = some true)
    (hpi : (run knownNAlgorithm w h schedule arbs base).port i = none ∨
      (run knownNAlgorithm w h schedule arbs base).port i = some false)
    (hpj : (run knownNAlgorithm w h schedule arbs base).port j = none ∨
      (run knownNAlgorithm w h schedule arbs base).port j = some true)
    (hpartial : tailMoveCount knownNAlgorithm w h schedule arbs i base t +
      tailMoveCount knownNAlgorithm w h schedule arbs j base t ≤ w.n + 1) :
    tailMoveCount knownNAlgorithm w h schedule arbs i base t +
      tailMoveCount knownNAlgorithm w h schedule arbs j base t + 1 ≤
      tailMoveCount knownNAlgorithm w h schedule arbs i base (t+1) +
      tailMoveCount knownNAlgorithm w h schedule arbs j base (t+1) := by
  have hxi := tail_physical_arc knownNAlgorithm w h schedule arbs i base T false hi t (by omega)
  have hxj := tail_physical_arc knownNAlgorithm w h schedule arbs j base T true hj t (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hxi
  simp only [↓reduceIte] at hxj
  have hpi' := tail_physical_port_consistent knownNAlgorithm w h schedule arbs i base T false hi hpi t (by omega)
  have hpj' := tail_physical_port_consistent knownNAlgorithm w h schedule arbs j base T true hj hpj t (by omega)
  have hedges : ¬ (((run knownNAlgorithm w h schedule arbs (base+t)).pos i =
          (run knownNAlgorithm w h schedule arbs (base+t)).pos j ∧
        (run knownNAlgorithm w h schedule arbs (base+t)).pos i + 1 =
          (run knownNAlgorithm w h schedule arbs (base+t)).pos j - 1) ∨
      ((run knownNAlgorithm w h schedule arbs (base+t)).pos i =
          (run knownNAlgorithm w h schedule arbs (base+t)).pos j - 1 ∧
        (run knownNAlgorithm w h schedule arbs (base+t)).pos i + 1 =
          (run knownNAlgorithm w h schedule arbs (base+t)).pos j)) := by
    rw [hxi, hxj, ← hstart]
    exact opposing_frontiers_distinct w _ _ _ hpartial
  have hm := opposite_physical_one_moves w (schedule (base+t))
    (run knownNAlgorithm w h schedule arbs (base+t)) (arbs (base+t) _) i j hij
    (hi t ht) (hj t ht) hpi' hpj' hedges
  change (run knownNAlgorithm w h schedule arbs (base+t+1)).pos i =
      (run knownNAlgorithm w h schedule arbs (base+t)).pos i + 1 ∨
    (run knownNAlgorithm w h schedule arbs (base+t+1)).pos j =
      (run knownNAlgorithm w h schedule arbs (base+t)).pos j - 1 at hm
  rw [tailMoveCount_succ knownNAlgorithm w h schedule arbs i base t,
    tailMoveCount_succ knownNAlgorithm w h schedule arbs j base t]
  rcases hm with hmi | hmj
  · have hne : (run knownNAlgorithm w h schedule arbs (base+t+1)).pos i ≠
        (run knownNAlgorithm w h schedule arbs (base+t)).pos i := by
      rw [hmi]
      exact add_ne_left.mpr one_ne_zero
    simp only [hne, ↓reduceIte]
    split <;> omega
  · have hne : (run knownNAlgorithm w h schedule arbs (base+t+1)).pos j ≠
        (run knownNAlgorithm w h schedule arbs (base+t)).pos j := by
      rw [hmj]
      exact fun hx => one_ne_zero (sub_eq_self.mp hx)
    simp only [hne, ↓reduceIte]
    split <;> omega

/-- Two agents that start a suffix co-located and keep opposite physical
requests, with consistent retained ports, visit every node within `n-1`
rounds of that configuration. -/
theorem tail_opposite_coverage (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (i j : Fin 2) (hij : i ≠ j) (base T : ℕ) (hbig : w.n + 2 ≤ T)
    (hstart : (run knownNAlgorithm w h schedule arbs base).pos i =
      (run knownNAlgorithm w h schedule arbs base).pos j)
    (hi : ∀ s < T, desiredPort w i
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+s)) i).2 = some false)
    (hj : ∀ s < T, desiredPort w j
      (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (base+s)) j).2 = some true)
    (hpi : (run knownNAlgorithm w h schedule arbs base).port i = none ∨
      (run knownNAlgorithm w h schedule arbs base).port i = some false)
    (hpj : (run knownNAlgorithm w h schedule arbs base).port j = none ∨
      (run knownNAlgorithm w h schedule arbs base).port j = some true) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs (base+t)).pos k = v := by
  let count := fun t => tailMoveCount knownNAlgorithm w h schedule arbs i base t +
    tailMoveCount knownNAlgorithm w h schedule arbs j base t
  have hcover : ∀ t ≤ T, w.n + 2 ≤ count t →
      ∀ v : Fin (w.n + 3), ∃ s ≤ t, ∃ k, (run knownNAlgorithm w h schedule arbs (base+s)).pos k = v := by
    intro t ht hc
    apply tail_opposite_coverage_of_progress w h schedule arbs i j base t hstart
    · intro s hs; exact hi s (by omega)
    · intro s hs; exact hj s (by omega)
    · exact hc
  have hdich : ∀ t ≤ T,
      (∀ v : Fin (w.n + 3), ∃ s ≤ t, ∃ k, (run knownNAlgorithm w h schedule arbs (base+s)).pos k = v) ∨
        t ≤ count t := by
    intro t ht
    induction t with
    | zero => right; omega
    | succ t ih =>
      rcases ih (by omega) with hc | hp
      · left
        intro v
        obtain ⟨s, hs, k, hk⟩ := hc v
        exact ⟨s, by omega, k, hk⟩
      · by_cases hlarge : w.n + 2 ≤ count t
        · left
          intro v
          obtain ⟨s, hs, k, hk⟩ := hcover t (by omega) hlarge v
          exact ⟨s, by omega, k, hk⟩
        · right
          have hs : count t + 1 ≤ count (t+1) :=
            tail_opposite_progress_succ w h schedule arbs i j hij base T t (by omega)
              hstart hi hj hpi hpj (by dsimp [count] at hlarge; omega)
          omega
  rcases hdich (w.n + 2) (by omega) with hc | hp
  · intro v
    obtain ⟨s, hs, k, hk⟩ := hc v
    exact ⟨s, by omega, k, hk⟩
  · intro v
    obtain ⟨s, hs, k, hk⟩ := hcover (w.n + 2) (by omega) hp v
    exact ⟨s, by omega, k, hk⟩

end MobilityMatters.Assemble.DynamicRing
