module

public import MobilityMatters.Assemble.DynamicRingDecisionCoverageProof

@[expose] public section

/-! Progress lemmas for two arcs growing in opposite directions. -/
namespace MobilityMatters.Assemble.DynamicRing

/-- Before two opposite arcs have jointly traversed `n - 1` edges, their
frontier requests are on distinct undirected edges. -/
theorem opposing_frontiers_distinct (w : World) (o : Fin (w.n + 3)) (a b : ℕ)
    (hab : a + b ≤ w.n + 1) :
    ¬ ((o + Fin.ofNat (w.n + 3) a = o - Fin.ofNat (w.n + 3) b ∧
          (o + Fin.ofNat (w.n + 3) a) + 1 = (o - Fin.ofNat (w.n + 3) b) - 1) ∨
       (o + Fin.ofNat (w.n + 3) a = (o - Fin.ofNat (w.n + 3) b) - 1 ∧
          (o + Fin.ofNat (w.n + 3) a) + 1 = o - Fin.ofNat (w.n + 3) b)) := by
  let m := w.n + 3
  let x := o + Fin.ofNat m a
  let y := o - Fin.ofNat m b
  change ¬ ((x = y ∧ x + 1 = y - 1) ∨ (x = y - 1 ∧ x + 1 = y))
  have htwo : (1 : Fin m) + 1 ≠ 0 := by
    intro hh
    have hv := congrArg Fin.val hh
    have hh' : (2 : ℕ) = 0 := by
      simpa [Fin.val_add, m, Nat.mod_eq_of_lt (show 2 < w.n + 3 by omega)] using hv
    omega
  intro he
  rcases he with ⟨hxy, hmove⟩ | ⟨_, hmove⟩
  · rw [← hxy] at hmove
    apply htwo
    apply add_left_cancel (a := x)
    have h := congrArg (fun z : Fin m => z + 1) hmove
    simpa [add_assoc] using h
  · have hzero : Fin.ofNat m a + Fin.ofNat m b + 1 = 0 := by
      have hh := congrArg (fun z : Fin m => z + Fin.ofNat m b - o) hmove
      dsimp [x, y] at hh
      simp only [Fin.ofNat_eq_cast] at hh ⊢
      convert hh using 1 <;> abel
    have hsum : Fin.ofNat m a + Fin.ofNat m b + 1 = Fin.ofNat m (a + b + 1) := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_ofNat]
      simp [Nat.add_mod, Nat.mod_mod, m]
    have hzero' : Fin.ofNat m (a + b + 1) = 0 := by rw [← hsum]; exact hzero
    have hv := congrArg Fin.val hzero'
    have hlt : a+b+1 < m := by dsimp [m]; omega
    have hv' : a+b+1 = 0 := by simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] using hv
    omega

/-- Distinct positive progress below `n` leaves the two opposite frontiers at
different nodes. -/
theorem opposing_frontiers_separated (w : World) (o : Fin (w.n + 3)) (a b : ℕ)
    (hpos : 0 < a+b) (hab : a+b ≤ w.n + 1) :
    o + Fin.ofNat (w.n + 3) a ≠ o - Fin.ofNat (w.n + 3) b := by
  let m := w.n + 3
  intro he
  have hzero : Fin.ofNat m a + Fin.ofNat m b = 0 := by
    have hh := congrArg (fun z : Fin m => z + Fin.ofNat m b - o) he
    simp only [Fin.ofNat_eq_cast] at hh ⊢
    convert hh using 1 <;> abel
  have hsum : Fin.ofNat m a + Fin.ofNat m b = Fin.ofNat m (a+b) := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    simp [Nat.add_mod, m]
  have hzero' : Fin.ofNat m (a+b) = 0 := by rw [← hsum]; exact hzero
  have hv := congrArg Fin.val hzero'
  have hlt : a+b < m := by dsimp [m]; omega
  have hv' : a+b = 0 := by simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] using hv
  omega

/-- If nobody else occupies or requests a physical port at the agent's node,
the request is granted by every legal arbitration. -/
theorem uncontested_port_granted {State : Type} (a : Algorithm State) (w : World)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k) (p : Bool)
    (hp : desiredPort w i (proposed a w c i).2 = some p)
    (hfree : ∀ j, j ≠ i → c.pos j = c.pos i → c.port j ≠ some p)
    (hunique : ∀ j, j ≠ i → c.pos j = c.pos i →
      desiredPort w j (proposed a w c j).2 ≠ some p) : granted a w c arb i := by
  refine ⟨p, hp, ?_⟩
  apply arbitration_of_unique
  · exact ⟨rfl, hp, hfree⟩
  · intro j hj
    by_contra hji
    exact hunique j hji hj.1 hj.2.1

/-- After requesting a port, an agent is either in the node or on that same
port. -/
theorem step_port_is_requested_or_none {State : Type} (a : Algorithm State)
    (w : World) (d : Deletion w) (c : Config a w) (arb : Arbitration a w c)
    (i : Fin a.k) (p : Bool) (hp : desiredPort w i (proposed a w c i).2 = some p) :
    (step a w d c arb).port i = none ∨ (step a w d c arb).port i = some p := by
  classical
  by_cases hg : granted a w c arb i
  · by_cases hm : MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos i)
        (agentRequest w i (c.pos i) (proposed a w c i).2) = c.pos i
    · simp [step, hp, hg, hm]
    · simp [step, hp, hg, hm]
  · simp [step, hp, hg]

/-- While still in `init`, an agent's port is empty or its private port 0. -/
theorem knownN_init_port_consistent (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = .init) :
    (run knownNAlgorithm w h schedule arbs t).port i = none ∨
      (run knownNAlgorithm w h schedule arbs t).port i = some (w.reversed i.val) := by
  cases t with
  | zero => left; rfl
  | succ t =>
    have ha := knownN_init_step_action w h schedule arbs t i ht hinit
    have hp : desiredPort w i
        (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).2 =
          some (w.reversed i.val) := by simp [ha, desiredPort]
    exact step_port_is_requested_or_none knownNAlgorithm w (schedule t)
      (run knownNAlgorithm w h schedule arbs t) (arbs t _) i (w.reversed i.val) hp

private theorem fin2_other (i j k : Fin 2) (hij : i ≠ j) (hki : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Oppositely oriented agents whose occupied ports are consistent with their
requests both obtain access, even when they share a node. -/
theorem opposite_port0_granted (w : World) (c : Config knownNAlgorithm w)
    (arb : Arbitration knownNAlgorithm w c) (i j : Fin 2) (hij : i ≠ j)
    (hi : (proposed knownNAlgorithm w c i).2 = .port0)
    (hj : (proposed knownNAlgorithm w c j).2 = .port0)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = true)
    (hpi : c.port i = none ∨ c.port i = some false)
    (hpj : c.port j = none ∨ c.port j = some true) :
    granted knownNAlgorithm w c arb i ∧ granted knownNAlgorithm w c arb j := by
  constructor
  · apply uncontested_port_granted knownNAlgorithm w c arb i false
    · simp [desiredPort, hi, hdi]
    · intro k hki _
      have he := fin2_other i j k hij hki
      subst k
      rcases hpj with hpj | hpj <;> simp [hpj]
    · intro k hki _
      have he := fin2_other i j k hij hki
      subst k
      simp [desiredPort, hj, hdj]
  · apply uncontested_port_granted knownNAlgorithm w c arb j true
    · simp [desiredPort, hj, hdj]
    · intro k hkj _
      have he := fin2_other j i k (Ne.symm hij) hkj
      subst k
      rcases hpi with hpi | hpi <;> simp [hpi]
    · intro k hkj _
      have he := fin2_other j i k (Ne.symm hij) hkj
      subst k
      simp [desiredPort, hi, hdi]

/-- Oppositely oriented agents with distinct requested edges cannot both be
blocked, including when co-located. -/
theorem opposite_port0_one_moves (w : World) (d : Deletion w)
    (c : Config knownNAlgorithm w) (arb : Arbitration knownNAlgorithm w c)
    (i j : Fin 2) (hij : i ≠ j)
    (hi : (proposed knownNAlgorithm w c i).2 = .port0)
    (hj : (proposed knownNAlgorithm w c j).2 = .port0)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = true)
    (hpi : c.port i = none ∨ c.port i = some false)
    (hpj : c.port j = none ∨ c.port j = some true)
    (hedges : ¬ ((c.pos i = c.pos j ∧ c.pos i + 1 = c.pos j - 1) ∨
      (c.pos i = c.pos j - 1 ∧ c.pos i + 1 = c.pos j))) :
    (step knownNAlgorithm w d c arb).pos i = c.pos i + 1 ∨
      (step knownNAlgorithm w d c arb).pos j = c.pos j - 1 := by
  obtain ⟨hgi, hgj⟩ := opposite_port0_granted w c arb i j hij hi hj hdi hdj hpi hpj
  have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i + 1) :=
    request_is_cycle_edge (c.pos i) (c.pos i + 1) .port0 rfl
  have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j - 1) :=
    request_is_cycle_edge (c.pos j) (c.pos j - 1) .port1 rfl
  rcases snapshot_one_of_two_edges w d (c.pos i) (c.pos i + 1) (c.pos j) (c.pos j - 1)
      hei hej hedges with hfree | hfree
  · left
    rw [step_pos_granted knownNAlgorithm w d c arb i hgi, hi]
    simp [agentRequest, request, hdi, MobilityMatters.Assemble.DynamicGraph.move, hfree]
  · right
    rw [step_pos_granted knownNAlgorithm w d c arb j hgj, hj]
    simp [agentRequest, request, hdj, MobilityMatters.Assemble.DynamicGraph.move, hfree]

/-- In the co-located opposite-orientation case, before the explored arcs
cover the ring, at least one agent advances in a round while both remain in
`init`. -/
theorem knownN_colocated_opposite_init_progress_succ
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T t : ℕ) (i j : Fin 2) (hij : i ≠ j)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6) (ht : t < T)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i = (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = true)
    (hpartial : moveCount knownNAlgorithm w h schedule arbs i t +
      moveCount knownNAlgorithm w h schedule arbs j t ≤ w.n + 1) :
    moveCount knownNAlgorithm w h schedule arbs i t +
      moveCount knownNAlgorithm w h schedule arbs j t + 1 ≤
      moveCount knownNAlgorithm w h schedule arbs i (t+1) +
      moveCount knownNAlgorithm w h schedule arbs j (t+1) := by
  have hi0 := knownN_run_init_before w h schedule arbs t T i (by omega) hi
  have hj0 := knownN_run_init_before w h schedule arbs t T j (by omega) hj
  have hi1 := knownN_run_init_before w h schedule arbs (t+1) T i (by omega) hi
  have hj1 := knownN_run_init_before w h schedule arbs (t+1) T j (by omega) hj
  have hai := knownN_init_step_action w h schedule arbs t i (by omega) hi1
  have haj := knownN_init_step_action w h schedule arbs t j (by omega) hj1
  have hpi := knownN_init_port_consistent w h schedule arbs t i (by omega) hi0
  have hpj := knownN_init_port_consistent w h schedule arbs t j (by omega) hj0
  simp only [hdi] at hpi
  simp only [hdj] at hpj
  have hxi := knownN_init_moveCount_arc w h schedule arbs T i hT hi t (by omega)
  have hxj := knownN_init_moveCount_arc w h schedule arbs T j hT hj t (by omega)
  simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hxi
  simp only [hdj, ↓reduceIte] at hxj
  have hedges : ¬ (((run knownNAlgorithm w h schedule arbs t).pos i =
          (run knownNAlgorithm w h schedule arbs t).pos j ∧
        (run knownNAlgorithm w h schedule arbs t).pos i + 1 =
          (run knownNAlgorithm w h schedule arbs t).pos j - 1) ∨
      ((run knownNAlgorithm w h schedule arbs t).pos i =
          (run knownNAlgorithm w h schedule arbs t).pos j - 1 ∧
        (run knownNAlgorithm w h schedule arbs t).pos i + 1 =
          (run knownNAlgorithm w h schedule arbs t).pos j)) := by
    rw [hxi, hxj, ← hstart]
    exact opposing_frontiers_distinct w _ _ _ hpartial
  have hm := opposite_port0_one_moves w (schedule t)
      (run knownNAlgorithm w h schedule arbs t) (arbs t _) i j hij
      hai haj hdi hdj hpi hpj hedges
  change (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
      (run knownNAlgorithm w h schedule arbs t).pos i + 1 ∨
    (run knownNAlgorithm w h schedule arbs (t+1)).pos j =
      (run knownNAlgorithm w h schedule arbs t).pos j - 1 at hm
  rw [moveCount_succ knownNAlgorithm w h schedule arbs i t,
    moveCount_succ knownNAlgorithm w h schedule arbs j t]
  rcases hm with hmi | hmj
  · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos i ≠
        (run knownNAlgorithm w h schedule arbs t).pos i := by
      rw [hmi]
      exact add_ne_left.mpr one_ne_zero
    simp only [hne, ↓reduceIte]
    split <;> omega
  · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos j ≠
        (run knownNAlgorithm w h schedule arbs t).pos j := by
      rw [hmj]
      exact fun hx => one_ne_zero (sub_eq_self.mp hx)
    simp only [hne, ↓reduceIte]
    split <;> omega

/-- If a co-located, oppositely oriented pair remains in `init` for `n-1`
rounds, it covers the ring by then under every legal deletion and arbitration. -/
theorem knownN_colocated_opposite_init_coverage
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i j : Fin 2) (hij : i ≠ j)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6) (hbig : w.n + 2 ≤ T)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i = (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = true) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  let count := fun t => moveCount knownNAlgorithm w h schedule arbs i t +
    moveCount knownNAlgorithm w h schedule arbs j t
  have hcover : ∀ t ≤ T, w.n + 2 ≤ count t →
      ∀ v : Fin (w.n + 3), ∃ s ≤ t, ∃ k, (run knownNAlgorithm w h schedule arbs s).pos k = v := by
    intro t ht hc
    exact knownN_colocated_opposite_init_coverage_of_progress w h schedule arbs t i j (by omega)
      (knownN_run_init_before w h schedule arbs t T i ht hi)
      (knownN_run_init_before w h schedule arbs t T j ht hj) hstart hdi hdj hc
  have hdich : ∀ t ≤ T,
      (∀ v : Fin (w.n + 3), ∃ s ≤ t, ∃ k, (run knownNAlgorithm w h schedule arbs s).pos k = v) ∨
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
            knownN_colocated_opposite_init_progress_succ w h schedule arbs T t i j hij
              hT (by omega) hi hj hstart hdi hdj (by dsimp [count] at hlarge; omega)
          omega
  rcases hdich (w.n + 2) (by omega) with hc | hp
  · intro v
    obtain ⟨s, hs, k, hk⟩ := hc v
    exact ⟨s, by omega, k, hk⟩
  · intro v
    obtain ⟨s, hs, k, hk⟩ := hcover (w.n + 2) (by omega) hp v
    exact ⟨s, by omega, k, hk⟩

/-- Before the late threshold, an agent in `init` with neither failed access
nor a catch/caught observation stays in `init` and requests port 0. -/
theorem knownNRule_init_no_event (v : View) (elapsed blocked : ℕ)
    (hbound : 3 ≤ v.upperBound) (ht : elapsed < 2 * v.upperBound - 4)
    (hf : v.lastFailed = false) (hc : v.onPort0 = 0)
    (hown : v.ownPort = none ∨ v.atNode = 0) :
    knownNRule v .init elapsed blocked = (.init, .port0) := by
  have hstop : ¬ 3 * v.upperBound - 6 ≤ elapsed := by omega
  have hlate : ¬ 2 * v.upperBound - 4 ≤ elapsed := by omega
  rcases hown with hown | hown <;>
    simp [knownNRule, hstop, hlate, hf, hc, hown]

/-- State and action form of the no-event rule. -/
theorem knownNProgram_init_no_event (v : View) (s : ℕ)
    (hbound : 3 ≤ v.upperBound)
    (ht : (Nat.unpair s).1 < 2 * v.upperBound - 4)
    (hi : knownNStatePhase s = .init)
    (hf : v.lastFailed = false) (hc : v.onPort0 = 0)
    (hown : v.ownPort = none ∨ v.atNode = 0) :
    knownNStatePhase (knownNProgram v s).1 = .init ∧ (knownNProgram v s).2 = .port0 := by
  have hr := knownNRule_init_no_event v (Nat.unpair s).1
    (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)
    hbound ht hf hc hown
  constructor
  · simp only [knownNProgram, knownNStatePhase_encode]
    change (knownNRule v (knownNStatePhase s) (Nat.unpair s).1
      (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)).1 = .init
    rw [hi, hr]
  · change (knownNRule v (knownNStatePhase s) (Nat.unpair s).1
      (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)).2 = .port0
    rw [hi, hr]

/-- A separated two-agent configuration contains no other agent on either
port or in the node. -/
theorem knownN_separated_observation (w : World) (c : Config knownNAlgorithm w)
    (i j : Fin 2) (hij : i ≠ j) (hpos : c.pos i ≠ c.pos j) :
    (observation knownNAlgorithm w c i).onPort0 = 0 ∧
      (observation knownNAlgorithm w c i).atNode = 0 := by
  dsimp only [knownNAlgorithm] at *
  fin_cases i <;> fin_cases j <;>
    simp_all [observation, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]
  all_goals simp [Ne.symm hpos]

/-- Initially every port is empty, so nobody catches or is caught. -/
theorem knownN_initial_observation (w : World) (h : w.team = knownNAlgorithm.k)
    (i : Fin 2) :
    (observation knownNAlgorithm w (initialConfig knownNAlgorithm w h) i).onPort0 = 0 ∧
    (observation knownNAlgorithm w (initialConfig knownNAlgorithm w h) i).ownPort = none := by
  simp [observation, initialConfig, localPort]

/-- The no-event rule updates an active agent to `init` and requests port 0. -/
theorem knownN_step_init_no_event (w : World) (d : Deletion w)
    (c : Config knownNAlgorithm w) (arb : Arbitration knownNAlgorithm w c) (i : Fin 2)
    (hactive : c.stopped i = false) (hi : knownNStatePhase (c.state i) = .init)
    (ht : (Nat.unpair (c.state i)).1 < 2 * (w.n + 3 + w.boundSlack) - 4)
    (hf : c.lastFailed i = false)
    (hc : (observation knownNAlgorithm w c i).onPort0 = 0)
    (hown : (observation knownNAlgorithm w c i).ownPort = none ∨
      (observation knownNAlgorithm w c i).atNode = 0) :
    knownNStatePhase ((step knownNAlgorithm w d c arb).state i) = .init ∧
      (proposed knownNAlgorithm w c i).2 = .port0 := by
  have hh := knownNProgram_init_no_event (observation knownNAlgorithm w c i) (c.state i)
    (by simp [observation]; omega) (by simpa [observation] using ht) hi
    (by simpa [observation] using hf) hc hown
  constructor
  · change knownNStatePhase (proposed knownNAlgorithm w c i).1 = .init
    simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
    exact hh.1
  · simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
    exact hh.2

/-- A granted request does not register failed port access. -/
theorem step_lastFailed_of_granted {State : Type} (a : Algorithm State) (w : World)
    (d : Deletion w) (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k)
    (hg : granted a w c arb i) : (step a w d c arb).lastFailed i = false := by
  classical
  simp [step, hg]

/-- If either of two agents moves one edge, their combined move count rises. -/
theorem moveCount_opposite_progress (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i j : Fin 2)
    (hm : (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
        (run knownNAlgorithm w h schedule arbs t).pos i + 1 ∨
      (run knownNAlgorithm w h schedule arbs (t+1)).pos j =
        (run knownNAlgorithm w h schedule arbs t).pos j - 1) :
    moveCount knownNAlgorithm w h schedule arbs i t +
      moveCount knownNAlgorithm w h schedule arbs j t + 1 ≤
      moveCount knownNAlgorithm w h schedule arbs i (t+1) +
      moveCount knownNAlgorithm w h schedule arbs j (t+1) := by
  rw [moveCount_succ knownNAlgorithm w h schedule arbs i t,
    moveCount_succ knownNAlgorithm w h schedule arbs j t]
  rcases hm with hmi | hmj
  · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos i ≠
        (run knownNAlgorithm w h schedule arbs t).pos i := by
      rw [hmi]
      exact add_ne_left.mpr one_ne_zero
    simp only [hne, ↓reduceIte]
    split <;> omega
  · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos j ≠
        (run knownNAlgorithm w h schedule arbs t).pos j := by
      rw [hmj]
      exact fun hx => one_ne_zero (sub_eq_self.mp hx)
    simp only [hne, ↓reduceIte]
    split <;> omega

/-- Co-located agents with opposing orientations explore by `n - 1` rounds,
without any hypothesis about future phases or adversarial choices. -/
theorem knownN_colocated_opposite_coverage
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (i j : Fin 2) (hij : i ≠ j)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i = (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = true) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ w.n + 2, ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  let U := w.n + 2
  let count := fun t => moveCount knownNAlgorithm w h schedule arbs i t +
    moveCount knownNAlgorithm w h schedule arbs j t
  have hU : U ≤ 3 * (w.n + 3 + w.boundSlack) - 6 := by dsimp [U]; omega
  have hinv : ∀ t ≤ U,
      (∀ v : Fin (w.n + 3), ∃ s ≤ t, ∃ k, (run knownNAlgorithm w h schedule arbs s).pos k = v) ∨
      (knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = .init ∧
       knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state j) = .init ∧
       (run knownNAlgorithm w h schedule arbs t).lastFailed i = false ∧
       (run knownNAlgorithm w h schedule arbs t).lastFailed j = false ∧ t ≤ count t) := by
    intro t ht
    induction t with
    | zero =>
      right
      simp [run, initialConfig, knownNAlgorithm, knownNStatePhase_encode]
    | succ t ih =>
      rcases ih (by omega) with hcovered | ⟨hi, hj, hfi, hfj, hcount⟩
      · left
        intro v
        obtain ⟨s, hs, k, hk⟩ := hcovered v
        exact ⟨s, by omega, k, hk⟩
      · by_cases hlarge : w.n + 2 ≤ count t
        · left
          intro v
          have hc := knownN_colocated_opposite_init_coverage_of_progress w h schedule arbs t i j
            (by omega) hi hj hstart hdi hdj hlarge
          obtain ⟨s, hs, k, hk⟩ := hc v
          exact ⟨s, by omega, k, hk⟩
        · have hpartial : count t ≤ w.n + 1 := by omega
          have hxi := knownN_init_moveCount_arc w h schedule arbs t i (by omega) hi t le_rfl
          have hxj := knownN_init_moveCount_arc w h schedule arbs t j (by omega) hj t le_rfl
          simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hxi
          simp only [hdj, ↓reduceIte] at hxj
          have hobsI : (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).onPort0 = 0 ∧
              ((observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).ownPort = none ∨
                (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).atNode = 0) := by
            by_cases ht0 : t = 0
            · subst t
              obtain ⟨ha, hb⟩ := knownN_initial_observation w h i
              exact ⟨ha, Or.inl hb⟩
            · have hsep : (run knownNAlgorithm w h schedule arbs t).pos i ≠
                    (run knownNAlgorithm w h schedule arbs t).pos j := by
                rw [hxi, hxj, ← hstart]
                apply opposing_frontiers_separated
                · dsimp [count] at hcount
                  omega
                · exact hpartial
              obtain ⟨ha, hb⟩ := knownN_separated_observation w _ i j hij hsep
              exact ⟨ha, Or.inr hb⟩
          have hobsJ : (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) j).onPort0 = 0 ∧
              ((observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) j).ownPort = none ∨
                (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) j).atNode = 0) := by
            by_cases ht0 : t = 0
            · subst t
              obtain ⟨ha, hb⟩ := knownN_initial_observation w h j
              exact ⟨ha, Or.inl hb⟩
            · have hsep : (run knownNAlgorithm w h schedule arbs t).pos i ≠
                    (run knownNAlgorithm w h schedule arbs t).pos j := by
                rw [hxi, hxj, ← hstart]
                apply opposing_frontiers_separated
                · dsimp [count] at hcount
                  omega
                · exact hpartial
              obtain ⟨ha, hb⟩ := knownN_separated_observation w _ j i (Ne.symm hij) (Ne.symm hsep)
              exact ⟨ha, Or.inr hb⟩
          have hai := knownN_not_stopped_before_decision w h schedule arbs t i (by omega)
          have haj := knownN_not_stopped_before_decision w h schedule arbs t j (by omega)
          have hci := (knownN_clock w h schedule arbs t i).resolve_left (by simp [hai])
          have hcj := (knownN_clock w h schedule arbs t j).resolve_left (by simp [haj])
          have hlate : t < 2 * (w.n + 3 + w.boundSlack) - 4 := by dsimp [U] at ht; omega
          have hnexti := knownN_step_init_no_event w (schedule t)
            (run knownNAlgorithm w h schedule arbs t) (arbs t _) i hai hi
              (by simpa [hci] using hlate) hfi hobsI.1 hobsI.2
          have hnextj := knownN_step_init_no_event w (schedule t)
            (run knownNAlgorithm w h schedule arbs t) (arbs t _) j haj hj
              (by simpa [hcj] using hlate) hfj hobsJ.1 hobsJ.2
          have hpi := knownN_init_port_consistent w h schedule arbs t i (by omega) hi
          have hpj := knownN_init_port_consistent w h schedule arbs t j (by omega) hj
          simp only [hdi] at hpi
          simp only [hdj] at hpj
          have hgranted := opposite_port0_granted w (run knownNAlgorithm w h schedule arbs t)
            (arbs t _) i j hij hnexti.2 hnextj.2 hdi hdj hpi hpj
          have hedges : ¬ (((run knownNAlgorithm w h schedule arbs t).pos i =
                  (run knownNAlgorithm w h schedule arbs t).pos j ∧
                (run knownNAlgorithm w h schedule arbs t).pos i + 1 =
                  (run knownNAlgorithm w h schedule arbs t).pos j - 1) ∨
              ((run knownNAlgorithm w h schedule arbs t).pos i =
                  (run knownNAlgorithm w h schedule arbs t).pos j - 1 ∧
                (run knownNAlgorithm w h schedule arbs t).pos i + 1 =
                  (run knownNAlgorithm w h schedule arbs t).pos j)) := by
            rw [hxi, hxj, ← hstart]
            exact opposing_frontiers_distinct w _ _ _ hpartial
          have hm := opposite_port0_one_moves w (schedule t)
            (run knownNAlgorithm w h schedule arbs t) (arbs t _) i j hij
            hnexti.2 hnextj.2 hdi hdj hpi hpj hedges
          change (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
              (run knownNAlgorithm w h schedule arbs t).pos i + 1 ∨
            (run knownNAlgorithm w h schedule arbs (t+1)).pos j =
              (run knownNAlgorithm w h schedule arbs t).pos j - 1 at hm
          have hprogress := moveCount_opposite_progress w h schedule arbs t i j hm
          right
          refine ⟨hnexti.1, hnextj.1, ?_, ?_, ?_⟩
          · exact step_lastFailed_of_granted knownNAlgorithm w (schedule t)
              (run knownNAlgorithm w h schedule arbs t) (arbs t _) i hgranted.1
          · exact step_lastFailed_of_granted knownNAlgorithm w (schedule t)
              (run knownNAlgorithm w h schedule arbs t) (arbs t _) j hgranted.2
          · dsimp [count] at hcount ⊢
            omega
  rcases hinv U le_rfl with hcovered | ⟨hi, hj, _, _, hcount⟩
  · exact hcovered
  · exact knownN_colocated_opposite_init_coverage_of_progress w h schedule arbs U i j
      hU hi hj hstart hdi hdj (by dsimp [count, U] at hcount; exact hcount)

end MobilityMatters.Assemble.DynamicRing
