module

public import MobilityMatters.Assemble.DynamicRingCoverage

@[expose] public section

/-! Geometric reductions for the known-bound dynamic-ring coverage proof.

These lemmas do not assert progress of the algorithm. -/

namespace MobilityMatters.Assemble.DynamicRing

variable {State : Type}

/-- A single deleted edge cannot block two distinct undirected cycle edges. -/
theorem snapshot_one_of_two_edges (w : World) (d : Deletion w)
    (u v x y : Fin (w.n + 3))
    (hu : (SimpleGraph.cycleGraph (w.n + 3)).Adj u v)
    (hx : (SimpleGraph.cycleGraph (w.n + 3)).Adj x y)
    (hdistinct : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    (snapshot w d).Adj u v ∨ (snapshot w d).Adj x y := by
  cases d with
  | none => exact Or.inl hu
  | some e =>
    rcases e with ⟨a, b⟩
    change ((SimpleGraph.cycleGraph (w.n + 3)).Adj u v ∧
      ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) ∨
      ((SimpleGraph.cycleGraph (w.n + 3)).Adj x y ∧
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    by_cases hdel : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · right
      refine ⟨hx, ?_⟩
      intro hdel2
      apply hdistinct
      rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hdel2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact Or.inl ⟨hu, hdel⟩

/-- On a ring of at least three nodes, distinct nodes' reference-positive
requests are requests for distinct undirected edges. -/
theorem same_direction_edges_distinct (w : World) (u v : Fin (w.n + 3)) (hne : u ≠ v) :
    ¬ ((u = v ∧ u + 1 = v + 1) ∨ (u = v + 1 ∧ u + 1 = v)) := by
  intro he
  rcases he with ⟨he, _⟩ | ⟨he, he'⟩
  · exact hne he
  · rw [he] at he'
    have htwo : (1 : Fin (w.n + 3)) + 1 = 0 := by
      apply add_left_cancel (a := v)
      simpa [add_assoc] using he'
    have hv := congrArg Fin.val htwo
    have hv' : (2 : ℕ) = 0 := by
      simpa [Fin.val_add, Nat.mod_eq_of_lt (show 2 < w.n + 3 by omega)] using hv
    omega

/-- Two oppositely directed arcs from the same node cover a ring once their
combined lengths reach the number of edges of a spanning path. -/
theorem opposing_arc_covers (m : ℕ) (hm : 0 < m) (origin v : Fin m)
    (left right : ℕ) (hcover : m - 1 ≤ left + right) :
    (∃ d ≤ left, origin + ⟨d % m, Nat.mod_lt _ hm⟩ = v) ∨
    (∃ d ≤ right, origin - ⟨d % m, Nat.mod_lt _ hm⟩ = v) := by
  letI : NeZero m := ⟨by omega⟩
  let x : Fin m := v - origin
  by_cases hl : x.val ≤ left
  · left
    refine ⟨x.val, hl, ?_⟩
    have hx : (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) = x := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt x.isLt
    rw [hx]
    dsimp [x]
    simp
  · right
    have hxpos : 0 < x.val := by omega
    have hxle : m - x.val ≤ right := by have := x.isLt; omega
    refine ⟨m - x.val, hxle, ?_⟩
    have hx : (⟨(m - x.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = -x := by
      apply Fin.ext
      have hh : m - x.val < m := by omega
      have hx0 : x ≠ 0 := by
        intro h
        have hv : x.val = 0 := by
          simpa only [Fin.val_zero] using congrArg Fin.val h
        exact (Nat.ne_of_gt hxpos) hv
      simp [Fin.val_neg, Nat.mod_eq_of_lt hh, hx0]
    rw [hx]
    dsimp [x]
    simp

/-- If two clockwise arcs begin at distinct nodes and each has `m - 2`
edges, their union covers the `m`-node ring. -/
theorem distinct_long_forward_arcs_cover (m : ℕ) (hm : 2 ≤ m)
    (a b v : Fin m) (hne : a ≠ b) :
    (∃ d ≤ m-2, a + ⟨d % m, Nat.mod_lt _ (by omega)⟩ = v) ∨
    (∃ d ≤ m-2, b + ⟨d % m, Nat.mod_lt _ (by omega)⟩ = v) := by
  letI : NeZero m := ⟨by omega⟩
  let x := v - a
  let y := v - b
  have hxlt : x.val < m := x.isLt
  have hylt : y.val < m := y.isLt
  have hxy : x ≠ y := by
    intro he
    apply hne
    have : v - a = v - b := he
    exact sub_right_inj.mp this
  have hxyval : x.val ≠ y.val := fun he => hxy (Fin.ext he)
  have hor : x.val ≤ m-2 ∨ y.val ≤ m-2 := by omega
  rcases hor with hx | hy
  · left
    refine ⟨x.val, hx, ?_⟩
    have he : (⟨x.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = x := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt x.isLt
    rw [he]
    dsimp [x]
    simp
  · right
    refine ⟨y.val, hy, ?_⟩
    have he : (⟨y.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = y := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt y.isLt
    rw [he]
    dsimp [y]
    simp

/-- Conditional co-located, opposite-direction case. If each agent's progress
counter records its arc from the common start and their total progress reaches
`n - 1`, the visited union is the whole ring. No claim of such progress is made. -/
theorem coverage_of_opposing_progress (a : Algorithm State) (w : World)
    (h : w.team = a.k) (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w)
    (i j : Fin a.k) (T : ℕ) (forward backward : ℕ → ℕ)
    (hf0 : forward 0 = 0) (hb0 : backward 0 = 0)
    (hfstep : ∀ t, forward (t+1) = forward t ∨ forward (t+1) = forward t + 1)
    (hbstep : ∀ t, backward (t+1) = backward t ∨ backward (t+1) = backward t + 1)
    (hstart : (run a w h schedule arbs 0).pos i = (run a w h schedule arbs 0).pos j)
    (hforward : ∀ t ≤ T, (run a w h schedule arbs t).pos i =
      (run a w h schedule arbs 0).pos i +
        ⟨forward t % (w.n + 3), Nat.mod_lt _ (by omega)⟩)
    (hbackward : ∀ t ≤ T, (run a w h schedule arbs t).pos j =
      (run a w h schedule arbs 0).pos j -
        ⟨backward t % (w.n + 3), Nat.mod_lt _ (by omega)⟩)
    (hprogress : w.n + 2 ≤ forward T + backward T) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run a w h schedule arbs t).pos k = v := by
  intro v
  have hc : w.n + 3 - 1 ≤ forward T + backward T := by omega
  rcases opposing_arc_covers (w.n + 3) (by omega)
      ((run a w h schedule arbs 0).pos i) v (forward T) (backward T) hc with hf | hb
  · obtain ⟨d, hd, hv⟩ := hf
    obtain ⟨t, ht, heq⟩ := unit_progress_attains forward hf0 hfstep T d hd
    exact ⟨t, ht, i, by rw [hforward t ht, heq]; exact hv⟩
  · obtain ⟨d, hd, hv⟩ := hb
    obtain ⟨t, ht, heq⟩ := unit_progress_attains backward hb0 hbstep T d hd
    refine ⟨t, ht, j, ?_⟩
    rw [hbackward t ht, heq, ← hstart]
    exact hv

/-- Conditional separated-start, same-direction case: either one agent makes
`n - 1` steps, or two distinct arcs of `n - 2` steps cover the ring. -/
theorem coverage_of_separated_forward_progress (a : Algorithm State) (w : World)
    (h : w.team = a.k) (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w)
    (i j : Fin a.k) (T : ℕ) (first second : ℕ → ℕ)
    (hf0 : first 0 = 0) (hs0 : second 0 = 0)
    (hfstep : ∀ t, first (t+1) = first t ∨ first (t+1) = first t + 1)
    (hsstep : ∀ t, second (t+1) = second t ∨ second (t+1) = second t + 1)
    (hstart : (run a w h schedule arbs 0).pos i ≠ (run a w h schedule arbs 0).pos j)
    (hfirst : ∀ t ≤ T, (run a w h schedule arbs t).pos i =
      (run a w h schedule arbs 0).pos i +
        ⟨first t % (w.n + 3), Nat.mod_lt _ (by omega)⟩)
    (hsecond : ∀ t ≤ T, (run a w h schedule arbs t).pos j =
      (run a w h schedule arbs 0).pos j +
        ⟨second t % (w.n + 3), Nat.mod_lt _ (by omega)⟩)
    (hprogress : 2 * (w.n + 1) ≤ first T + second T) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run a w h schedule arbs t).pos k = v := by
  by_cases hf : w.n + 2 ≤ first T
  · exact coverage_of_forward_progress a w h schedule arbs i T first hf0 hfstep hf hfirst
  by_cases hs : w.n + 2 ≤ second T
  · exact coverage_of_forward_progress a w h schedule arbs j T second hs0 hsstep hs hsecond
  have hf' : w.n + 1 ≤ first T := by omega
  have hs' : w.n + 1 ≤ second T := by omega
  intro v
  rcases distinct_long_forward_arcs_cover (w.n + 3) (by omega)
      ((run a w h schedule arbs 0).pos i) ((run a w h schedule arbs 0).pos j) v hstart with hi | hj
  · obtain ⟨d, hd, hv⟩ := hi
    have hd' : d ≤ first T := by omega
    obtain ⟨t, ht, he⟩ := unit_progress_attains first hf0 hfstep T d hd'
    exact ⟨t, ht, i, by rw [hfirst t ht, he]; exact hv⟩
  · obtain ⟨d, hd, hv⟩ := hj
    have hd' : d ≤ second T := by omega
    obtain ⟨t, ht, he⟩ := unit_progress_attains second hs0 hsstep T d hd'
    exact ⟨t, ht, j, by rw [hsecond t ht, he]; exact hv⟩

/-- The blocked streak observed at configuration `t`, including the outcome
of the preceding round. The state stores the value computed one round earlier. -/
def observedBlocked (c : Config knownNAlgorithm w) (i : Fin 2) : ℕ :=
  if c.lastBlocked i then (Nat.unpair (Nat.unpair (c.state i)).2).2 + 1 else 0

theorem knownNProgram_blocked_component (v : View) (s : ℕ) :
    (Nat.unpair (Nat.unpair (knownNProgram v s).1).2).2 =
      if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0 := by
  simp [knownNProgram, knownNState, Nat.unpair_pair]

/-- The counter update is independent of deletion and arbitration choices. -/
theorem observedBlocked_step (w : World) (d : Deletion w)
    (c : Config knownNAlgorithm w) (arb : Arbitration knownNAlgorithm w c)
    (i : Fin 2) (hactive : c.stopped i = false) :
    observedBlocked (step knownNAlgorithm w d c arb) i =
      if (step knownNAlgorithm w d c arb).lastBlocked i then observedBlocked c i + 1 else 0 := by
  unfold observedBlocked
  have hs : (Nat.unpair (Nat.unpair ((step knownNAlgorithm w d c arb).state i)).2).2 =
      if c.lastBlocked i then (Nat.unpair (Nat.unpair (c.state i)).2).2 + 1 else 0 := by
    change (Nat.unpair (Nat.unpair (proposed knownNAlgorithm w c i).1).2).2 = _
    simpa [proposed, hactive, knownNAlgorithm, observation] using
      knownNProgram_blocked_component (observation knownNAlgorithm w c i) (c.state i)
  rw [hs]

/-- In every admitted execution, before the decision, the observed blocked
counter increments on a blocked round and resets otherwise. -/
theorem observedBlocked_run_succ (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2) (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6) :
    observedBlocked (run knownNAlgorithm w h schedule arbs (t+1)) i =
      if (run knownNAlgorithm w h schedule arbs (t+1)).lastBlocked i then
        observedBlocked (run knownNAlgorithm w h schedule arbs t) i + 1 else 0 := by
  exact observedBlocked_step w (schedule t) _ (arbs t _) i
    (knownN_not_stopped_before_decision w h schedule arbs t i ht)

/-- The streak cannot exceed the number of completed rounds. -/
theorem observedBlocked_run_le_time (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2) (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6 + 1) :
    observedBlocked (run knownNAlgorithm w h schedule arbs t) i ≤ t := by
  induction t with
  | zero => simp [observedBlocked, run, initialConfig]
  | succ t ih =>
    rw [observedBlocked_run_succ w h schedule arbs t i (by omega)]
    split <;> simp_all <;> omega

/-- A positive blocked counter certifies a contiguous suffix of blocked
rounds, independently of arbitration and the deleted edges. -/
theorem observedBlocked_certifies_suffix (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t k s : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6 + 1)
    (hk : k ≤ observedBlocked (run knownNAlgorithm w h schedule arbs t) i)
    (hkt : k ≤ t) (hslo : t - k < s) (hshi : s ≤ t) :
    (run knownNAlgorithm w h schedule arbs s).lastBlocked i = true := by
  induction t generalizing k s with
  | zero => omega
  | succ t ih =>
    have hp : 0 < k := by omega
    have hupdate := observedBlocked_run_succ w h schedule arbs t i (by omega)
    have hlast : (run knownNAlgorithm w h schedule arbs (t+1)).lastBlocked i = true := by
      cases hv : (run knownNAlgorithm w h schedule arbs (t+1)).lastBlocked i with
      | false => simp [hv] at hupdate; omega
      | true => rfl
    by_cases he : s = t+1
    · simpa [he] using hlast
    · have hprev : k-1 ≤ observedBlocked (run knownNAlgorithm w h schedule arbs t) i := by
        simp [hlast] at hupdate
        omega
      exact ih (k-1) s (by omega) hprev (by omega) (by omega) (by omega)

/-- A blocked round leaves its agent at the same node. -/
theorem lastBlocked_step_pos (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k)
    (hb : (step a w d c arb).lastBlocked i = true) :
    (step a w d c arb).pos i = c.pos i := by
  classical
  change (decide (granted a w c arb i) &&
    decide ((if decide (granted a w c arb i) then
      MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos i)
        (agentRequest w i (c.pos i) (proposed a w c i).2) else c.pos i) = c.pos i)) = true at hb
  simp only [Bool.and_eq_true] at hb
  exact of_decide_eq_true hb.2

/-- The observed streak certifies a fixed node throughout its entire suffix.
This is the positional invariant needed for the blocked/catching cases. -/
theorem observedBlocked_suffix_same_node (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t k : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6 + 1)
    (hk : k ≤ observedBlocked (run knownNAlgorithm w h schedule arbs t) i)
    (hkt : k ≤ t) :
    ∀ s, t-k ≤ s → s ≤ t →
      (run knownNAlgorithm w h schedule arbs s).pos i =
      (run knownNAlgorithm w h schedule arbs (t-k)).pos i := by
  intro s hslo hshi
  induction s with
  | zero =>
    have he : t-k = 0 := by omega
    simp [he]
  | succ s ih =>
    by_cases he : s+1 = t-k
    · rw [he]
    · have hs' : t-k ≤ s := by omega
      have hb := observedBlocked_certifies_suffix w h schedule arbs t k (s+1) i ht hk hkt
        (by omega) (by omega)
      have hp := lastBlocked_step_pos knownNAlgorithm w (schedule s)
        (run knownNAlgorithm w h schedule arbs s) (arbs s _) i hb
      change (run knownNAlgorithm w h schedule arbs (s+1)).pos i =
        (run knownNAlgorithm w h schedule arbs s).pos i at hp
      rw [hp]
      exact ih hs' (by omega)

/-- An agent blocked in the completed round occupies the port it requested. -/
theorem lastBlocked_step_port (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k)
    (hb : (step a w d c arb).lastBlocked i = true) :
    ∃ p, desiredPort w i (proposed a w c i).2 = some p ∧
      (step a w d c arb).port i = some p := by
  classical
  change (decide (granted a w c arb i) &&
    decide ((if decide (granted a w c arb i) then
      MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos i)
        (agentRequest w i (c.pos i) (proposed a w c i).2) else c.pos i) = c.pos i)) = true at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨p, hp, _⟩ := hb.1
  have hm : MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos i)
      (agentRequest w i (c.pos i) (proposed a w c i).2) = c.pos i := by
    simpa [hb.1] using hb.2
  exact ⟨p, hp, by simp [step, hp, hb.1, hm]⟩

/-- The phase decoded from an agent's internal state. -/
def knownNStatePhase (s : ℕ) : KnownNPhase :=
  knownNPhaseOfCode (Nat.unpair (Nat.unpair s).2).1

theorem knownNStatePhase_encode (t b : ℕ) (p : KnownNPhase) :
    knownNStatePhase (knownNState t p b) = p := by
  cases p <;> simp [knownNStatePhase, knownNState, Nat.unpair_pair,
    knownNPhaseCode, knownNPhaseOfCode]

/-- Once an agent enters either motion phase, the program never changes it. -/
theorem knownNProgram_motion_phase_absorbs (v : View) (s : ℕ) (p : KnownNPhase)
    (hp : p = .bounce ∨ p = .forward) (hs : knownNStatePhase s = p) :
    knownNStatePhase (knownNProgram v s).1 = p := by
  simp only [knownNProgram, knownNStatePhase_encode]
  change (knownNRule v (knownNStatePhase s) (Nat.unpair s).1
    (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)).1 = p
  rw [hs]
  rcases hp with rfl | rfl <;> simp only [knownNRule] <;> split <;> rfl

/-- Motion phases remain fixed in an execution, including after stopping. -/
theorem knownN_run_motion_phase_succ (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2) (p : KnownNPhase)
    (hp : p = .bounce ∨ p = .forward)
    (hs : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = p) :
    knownNStatePhase ((run knownNAlgorithm w h schedule arbs (t+1)).state i) = p := by
  change knownNStatePhase (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).1 = p
  cases hstop : (run knownNAlgorithm w h schedule arbs t).stopped i with
  | true => simpa [proposed, hstop] using hs
  | false =>
    simp only [proposed, hstop, Bool.false_eq_true, ↓reduceIte]
    exact knownNProgram_motion_phase_absorbs
        (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
        ((run knownNAlgorithm w h schedule arbs t).state i) p hp hs

theorem knownN_run_motion_phase_persists (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t u : ℕ) (i : Fin 2) (p : KnownNPhase)
    (hp : p = .bounce ∨ p = .forward) (htu : t ≤ u)
    (hs : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = p) :
    knownNStatePhase ((run knownNAlgorithm w h schedule arbs u).state i) = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htu
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    change knownNStatePhase ((run knownNAlgorithm w h schedule arbs ((t+k)+1)).state i) = p
    exact knownN_run_motion_phase_succ w h schedule arbs (t+k) i p hp (ih (by omega))

/-- An agent that is still in `init` has never entered either motion phase. -/
theorem knownN_run_init_before (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t u : ℕ) (i : Fin 2) (htu : t ≤ u)
    (hu : knownNStatePhase ((run knownNAlgorithm w h schedule arbs u).state i) = .init) :
    knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = .init := by
  cases he : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) with
  | init => rfl
  | bounce =>
    have hp := knownN_run_motion_phase_persists w h schedule arbs t u i .bounce (Or.inl rfl) htu he
    rw [hu] at hp
    cases hp
  | forward =>
    have hp := knownN_run_motion_phase_persists w h schedule arbs t u i .forward (Or.inr rfl) htu he
    rw [hu] at hp
    cases hp

/-- Before the deadline, remaining in `init` means requesting local port 0. -/
theorem knownNRule_init_continue (v : View) (elapsed blocked : ℕ)
    (ht : elapsed < 3 * v.upperBound - 6)
    (hi : (knownNRule v .init elapsed blocked).1 = .init) :
    (knownNRule v .init elapsed blocked).2 = .port0 := by
  by_cases h1 : (elapsed ≥ 2 * v.upperBound - 4 ∧ blocked ≥ v.upperBound - 1) ∨
      v.lastFailed = true ∨ (v.ownPort = none ∧ v.onPort0 > 0)
  · simp only [knownNRule, Nat.not_le_of_gt ht, ↓reduceIte, h1] at hi
    cases hi
  · by_cases h2 : (v.ownPort = some false ∧ v.atNode > 0) ∨
        elapsed ≥ 2 * v.upperBound - 4
    · simp only [knownNRule, Nat.not_le_of_gt ht, ↓reduceIte, h1, h2] at hi
      cases hi
    · simp only [knownNRule, Nat.not_le_of_gt ht, ↓reduceIte, h1, h2]

theorem knownNProgram_init_continue (v : View) (s : ℕ)
    (ht : (Nat.unpair s).1 < 3 * v.upperBound - 6)
    (hi : knownNStatePhase s = .init)
    (hn : knownNStatePhase (knownNProgram v s).1 = .init) :
    (knownNProgram v s).2 = .port0 := by
  have hr := hn
  simp only [knownNProgram, knownNStatePhase_encode] at hr
  change (knownNRule v (knownNStatePhase s) (Nat.unpair s).1
    (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)).1 = .init at hr
  rw [hi] at hr
  have hh := knownNRule_init_continue v _ _ ht hr
  change (knownNRule v (knownNStatePhase s) (Nat.unpair s).1
    (if v.lastBlocked then (Nat.unpair (Nat.unpair s).2).2 + 1 else 0)).2 = .port0
  rw [hi]
  exact hh

/-- Before the decision, an agent still in `init` with a positive blocked
streak is on its local port 0. Together with the suffix theorem this ties
the algorithm's counter to the fixed node and port in the catching cases. -/
theorem observedBlocked_init_port (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = .init)
    (hb : 0 < observedBlocked (run knownNAlgorithm w h schedule arbs t) i) :
    (run knownNAlgorithm w h schedule arbs t).port i = some (w.reversed i.val) := by
  cases t with
  | zero => simp [observedBlocked, run, initialConfig] at hb
  | succ t =>
    have hprev := knownN_run_init_before w h schedule arbs t (t+1) i (by omega) hinit
    have hactive := knownN_not_stopped_before_decision w h schedule arbs t i (by omega)
    have hclock := (knownN_clock w h schedule arbs t i).resolve_left (by simp [hactive])
    have hnext : knownNStatePhase
        (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
          ((run knownNAlgorithm w h schedule arbs t).state i)).1 = .init := by
      change knownNStatePhase (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).1 = .init at hinit
      simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte] at hinit
      exact hinit
    have htime : (Nat.unpair ((run knownNAlgorithm w h schedule arbs t).state i)).1 <
        3 * (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).upperBound - 6 := by
      simpa only [hclock, observation] using (show t < 3 * (w.n + 3 + w.boundSlack) - 6 by omega)
    have haction : (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).2 = .port0 := by
      simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
      exact knownNProgram_init_continue _ _ htime hprev hnext
    have hlast : (run knownNAlgorithm w h schedule arbs (t+1)).lastBlocked i = true := by
      cases hv : (run knownNAlgorithm w h schedule arbs (t+1)).lastBlocked i with
      | false => simp [observedBlocked, hv] at hb
      | true => rfl
    obtain ⟨p, hp, hport⟩ := lastBlocked_step_port knownNAlgorithm w (schedule t)
      (run knownNAlgorithm w h schedule arbs t) (arbs t _) i hlast
    simp only [haction, desiredPort, Option.some.injEq] at hp
    subst p
    exact hport

/-- During a blocked suffix ending in `init`, the agent stays at one node,
and after each blocked round occupies local port 0. -/
theorem init_blocked_suffix_invariant (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t k : ℕ) (i : Fin 2)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state i) = .init)
    (hk : k ≤ observedBlocked (run knownNAlgorithm w h schedule arbs t) i)
    (hkt : k ≤ t) :
    (∀ s, t-k ≤ s → s ≤ t →
      (run knownNAlgorithm w h schedule arbs s).pos i =
        (run knownNAlgorithm w h schedule arbs (t-k)).pos i) ∧
    (∀ s, t-k < s → s ≤ t →
      (run knownNAlgorithm w h schedule arbs s).port i = some (w.reversed i.val)) := by
  constructor
  · exact observedBlocked_suffix_same_node w h schedule arbs t k i (by omega) hk hkt
  · intro s hslo hshi
    have hsinit := knownN_run_init_before w h schedule arbs s t i hshi hinit
    have hsblocked := observedBlocked_certifies_suffix w h schedule arbs t k s i
      (by omega) hk hkt hslo hshi
    apply observedBlocked_init_port w h schedule arbs s i (by omega) hsinit
    simp [observedBlocked, hsblocked]

/-- In the first round both agents request their own local port 0. -/
theorem knownN_initial_request (w : World) (h : w.team = knownNAlgorithm.k) (i : Fin 2) :
    (proposed knownNAlgorithm w (initialConfig knownNAlgorithm w h) i).2 = .port0 := by
  have ht : ¬ 3 * (w.n + 3 + w.boundSlack) - 6 ≤ 0 := by omega
  have hb : ¬ 2 * (w.n + 3 + w.boundSlack) - 4 ≤ 0 := by omega
  simp [proposed, initialConfig, knownNAlgorithm, knownNProgram, knownNState,
    knownNPhaseOfCode, knownNPhaseCode, knownNRule, Nat.unpair_pair, observation,
    localPort, ht, hb]

/-- A first-round requester with no competing request at its physical port is
granted access, for every legal arbitration. This covers both separated
starts and co-located starts with opposite private orientations. -/
theorem knownN_initial_uncontested_granted (w : World) (h : w.team = knownNAlgorithm.k)
    (arb : Arbitration knownNAlgorithm w (initialConfig knownNAlgorithm w h)) (i : Fin 2)
    (hno : ∀ j : Fin 2, j ≠ i →
      (initialConfig knownNAlgorithm w h).pos j ≠ (initialConfig knownNAlgorithm w h).pos i ∨
        w.reversed j.val ≠ w.reversed i.val) :
    granted knownNAlgorithm w (initialConfig knownNAlgorithm w h) arb i := by
  refine ⟨w.reversed i.val, ?_, ?_⟩
  · rw [knownN_initial_request]
    rfl
  · apply arbitration_of_unique
    · refine ⟨rfl, ?_, ?_⟩
      · rw [knownN_initial_request]
        rfl
      · intro j hj hpos
        simp [initialConfig]
    · intro j hj
      by_contra hne
      rcases hno j hne with hpos | hor
      · exact hpos hj.1
      · apply hor
        have hreq := hj.2.1
        have h0 := knownN_initial_request w h (show Fin 2 from j)
        change (proposed knownNAlgorithm w (initialConfig knownNAlgorithm w h) j).2 = .port0 at h0
        rw [h0] at hreq
        simpa [desiredPort] using hreq

/-- An isolated agent requesting a port is granted access under every legal
arbitration. -/
theorem isolated_port_granted (a : Algorithm State) (w : World) (c : Config a w)
    (arb : Arbitration a w c) (i : Fin a.k) (p : Bool)
    (hp : desiredPort w i (proposed a w c i).2 = some p)
    (hisolated : ∀ j, j ≠ i → c.pos j ≠ c.pos i) : granted a w c arb i := by
  refine ⟨p, hp, ?_⟩
  apply arbitration_of_unique
  · refine ⟨rfl, hp, ?_⟩
    intro j hji hpos
    exact False.elim (hisolated j hji hpos)
  · intro j hj
    by_contra hji
    exact hisolated j hji hj.1

/-- A local-port-0 request either stays in place or advances one edge in the
agent's fixed private orientation. -/
theorem step_port0_displacement (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (i : Fin a.k)
    (ha : (proposed a w c i).2 = .port0) :
    (step a w d c arb).pos i = c.pos i ∨
      (step a w d c arb).pos i =
        if w.reversed i.val then c.pos i - 1 else c.pos i + 1 := by
  classical
  by_cases hg : granted a w c arb i
  · rw [step_pos_granted a w d c arb i hg, ha]
    cases hd : w.reversed i.val <;>
      simp only [agentRequest, hd, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, request,
        MobilityMatters.Assemble.DynamicGraph.move] <;>
      split <;> simp_all
  · left
    simp [step, hg]

/-- Two separated agents both requesting the reference-positive edge cannot
both be blocked in one round. -/
theorem separated_same_direction_one_moves (w : World) (d : Deletion w)
    (c : Config knownNAlgorithm w) (arb : Arbitration knownNAlgorithm w c)
    (i j : Fin 2) (hpos : c.pos i ≠ c.pos j)
    (hi : (proposed knownNAlgorithm w c i).2 = .port0)
    (hj : (proposed knownNAlgorithm w c j).2 = .port0)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = false) :
    (step knownNAlgorithm w d c arb).pos i = c.pos i + 1 ∨
      (step knownNAlgorithm w d c arb).pos j = c.pos j + 1 := by
  have hia : ∀ k : Fin 2, k ≠ i → c.pos k ≠ c.pos i := by
    intro k hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    all_goals exact Ne.symm hpos
  have hja : ∀ k : Fin 2, k ≠ j → c.pos k ≠ c.pos j := by
    intro k hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hgi : granted knownNAlgorithm w c arb i := by
    apply isolated_port_granted knownNAlgorithm w c arb i false
    · simp [desiredPort, hi, hdi]
    · exact hia
  have hgj : granted knownNAlgorithm w c arb j := by
    apply isolated_port_granted knownNAlgorithm w c arb j false
    · simp [desiredPort, hj, hdj]
    · exact hja
  have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i + 1) :=
    request_is_cycle_edge (c.pos i) (c.pos i + 1) .port0 rfl
  have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j + 1) :=
    request_is_cycle_edge (c.pos j) (c.pos j + 1) .port0 rfl
  rcases snapshot_one_of_two_edges w d (c.pos i) (c.pos i + 1) (c.pos j) (c.pos j + 1)
      hei hej (same_direction_edges_distinct w _ _ hpos) with hfree | hfree
  · left
    rw [step_pos_granted knownNAlgorithm w d c arb i hgi, hi]
    simp [agentRequest, request, hdi, MobilityMatters.Assemble.DynamicGraph.move, hfree]
  · right
    rw [step_pos_granted knownNAlgorithm w d c arb j hgj, hj]
    simp [agentRequest, request, hdj, MobilityMatters.Assemble.DynamicGraph.move, hfree]

/-- If the next configuration is `init`, this round requested port 0. -/
theorem knownN_init_step_action (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2)
    (ht : t+1 ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs (t+1)).state i) = .init) :
    (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).2 = .port0 := by
  have hprev := knownN_run_init_before w h schedule arbs t (t+1) i (by omega) hinit
  have hactive := knownN_not_stopped_before_decision w h schedule arbs t i (by omega)
  have hclock := (knownN_clock w h schedule arbs t i).resolve_left (by simp [hactive])
  have hnext : knownNStatePhase
      (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
        ((run knownNAlgorithm w h schedule arbs t).state i)).1 = .init := by
    change knownNStatePhase (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).1 = .init at hinit
    simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte] at hinit
    exact hinit
  have htime : (Nat.unpair ((run knownNAlgorithm w h schedule arbs t).state i)).1 <
      3 * (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).upperBound - 6 := by
    simpa only [hclock, observation] using (show t < 3 * (w.n + 3 + w.boundSlack) - 6 by omega)
  simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
  exact knownNProgram_init_continue _ _ htime hprev hnext

/-- If the next configuration is still `init`, the preceding round requested
port 0; consequently its displacement is zero or one step in the private
orientation. -/
theorem knownN_init_step_displacement (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (i : Fin 2)
    (ht : t+1 ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs (t+1)).state i) = .init) :
    (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
      (run knownNAlgorithm w h schedule arbs t).pos i ∨
    (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
      if w.reversed i.val then (run knownNAlgorithm w h schedule arbs t).pos i - 1
      else (run knownNAlgorithm w h schedule arbs t).pos i + 1 := by
  have hprev := knownN_run_init_before w h schedule arbs t (t+1) i (by omega) hinit
  have hactive := knownN_not_stopped_before_decision w h schedule arbs t i (by omega)
  have hclock := (knownN_clock w h schedule arbs t i).resolve_left (by simp [hactive])
  have hnext : knownNStatePhase
      (knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i)
        ((run knownNAlgorithm w h schedule arbs t).state i)).1 = .init := by
    change knownNStatePhase (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).1 = .init at hinit
    simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte] at hinit
    exact hinit
  have htime : (Nat.unpair ((run knownNAlgorithm w h schedule arbs t).state i)).1 <
      3 * (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).upperBound - 6 := by
    simpa only [hclock, observation] using (show t < 3 * (w.n + 3 + w.boundSlack) - 6 by omega)
  have haction : (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) i).2 = .port0 := by
    simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
    exact knownNProgram_init_continue _ _ htime hprev hnext
  exact step_port0_displacement knownNAlgorithm w (schedule t)
    (run knownNAlgorithm w h schedule arbs t) (arbs t _) i haction

/-- Number of successful node-to-node moves in the first `t` rounds. -/
noncomputable def moveCount (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (t : ℕ) : ℕ := by
  classical
  exact ∑ s ∈ Finset.range t, if (run a w h schedule arbs (s+1)).pos i =
      (run a w h schedule arbs s).pos i then 0 else 1

theorem moveCount_zero (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) :
    moveCount a w h schedule arbs i 0 = 0 := by
  simp [moveCount]

theorem moveCount_succ (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (t : ℕ) :
    moveCount a w h schedule arbs i (t+1) = moveCount a w h schedule arbs i t +
      if (run a w h schedule arbs (t+1)).pos i = (run a w h schedule arbs t).pos i then 0 else 1 := by
  classical
  simp [moveCount, Finset.sum_range_succ]

theorem moveCount_unit_step (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (i : Fin a.k) (t : ℕ) :
    moveCount a w h schedule arbs i (t+1) = moveCount a w h schedule arbs i t ∨
      moveCount a w h schedule arbs i (t+1) = moveCount a w h schedule arbs i t + 1 := by
  classical
  rw [moveCount_succ]
  split <;> simp

/-- While an agent remains in `init`, its actual positions form the contiguous
arc from its start, with length given by its number of successful moves. -/
theorem knownN_init_moveCount_arc (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i : Fin 2)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hinit : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init) :
    ∀ t ≤ T, (run knownNAlgorithm w h schedule arbs t).pos i =
      if w.reversed i.val then
        (run knownNAlgorithm w h schedule arbs 0).pos i - Fin.ofNat (w.n + 3) (moveCount knownNAlgorithm w h schedule arbs i t)
      else (run knownNAlgorithm w h schedule arbs 0).pos i + Fin.ofNat (w.n + 3) (moveCount knownNAlgorithm w h schedule arbs i t) := by
  intro t ht
  induction t with
  | zero =>
    rw [moveCount_zero knownNAlgorithm w h schedule arbs i]
    cases w.reversed i.val <;> simp [Fin.ofNat]
  | succ t ih =>
    have hstepinit := knownN_run_init_before w h schedule arbs (t+1) T i ht hinit
    have hdis := knownN_init_step_displacement w h schedule arbs t i (by omega) hstepinit
    have hi := ih (by omega)
    cases hr : w.reversed i.val with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdis hi ⊢
      rcases hdis with he | he
      · rw [he, moveCount_succ knownNAlgorithm w h schedule arbs i t]
        simp [he, hi]
      · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos i ≠
            (run knownNAlgorithm w h schedule arbs t).pos i := by
          rw [he]
          exact add_ne_left.mpr one_ne_zero
        rw [he, hi, moveCount_succ knownNAlgorithm w h schedule arbs i t]
        simp [hne, add_assoc]
        simpa using (Fin.ofNat_add (moveCount knownNAlgorithm w h schedule arbs i t)
          (1 : Fin (w.n + 3)))
    | true =>
      simp only [hr, ↓reduceIte] at hdis hi ⊢
      rcases hdis with he | he
      · rw [he, moveCount_succ knownNAlgorithm w h schedule arbs i t]
        simp [he, hi]
      · have hne : (run knownNAlgorithm w h schedule arbs (t+1)).pos i ≠
            (run knownNAlgorithm w h schedule arbs t).pos i := by
          rw [he]
          exact fun hx => one_ne_zero (sub_eq_self.mp hx)
        rw [he, hi, moveCount_succ knownNAlgorithm w h schedule arbs i t]
        simp [hne, sub_sub]
        simpa using (Fin.ofNat_add (moveCount knownNAlgorithm w h schedule arbs i t)
          (1 : Fin (w.n + 3)))

/-- Co-located, oppositely oriented agents cover the ring once their actual
move counts sum to `n - 1`, provided both are still in `init`. -/
theorem knownN_colocated_opposite_init_coverage_of_progress
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i j : Fin 2)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i = (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hiDir : w.reversed i.val = false) (hjDir : w.reversed j.val = true)
    (hprogress : w.n + 2 ≤ moveCount knownNAlgorithm w h schedule arbs i T +
      moveCount knownNAlgorithm w h schedule arbs j T) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  apply coverage_of_opposing_progress knownNAlgorithm w h schedule arbs i j T
    (moveCount knownNAlgorithm w h schedule arbs i) (moveCount knownNAlgorithm w h schedule arbs j)
  · exact moveCount_zero _ _ _ _ _ _
  · exact moveCount_zero _ _ _ _ _ _
  · exact moveCount_unit_step _ _ _ _ _ _
  · exact moveCount_unit_step _ _ _ _ _ _
  · exact hstart
  · intro t ht
    have hh := knownN_init_moveCount_arc w h schedule arbs T i hT hi t ht
    simpa [hiDir, Fin.ofNat] using hh
  · intro t ht
    have hh := knownN_init_moveCount_arc w h schedule arbs T j hT hj t ht
    simpa [hjDir, Fin.ofNat] using hh
  · exact hprogress

/-- Separated agents with the same reference-positive orientation and still in
`init` cover the ring once their actual move counts total `2(n - 2)`. -/
theorem knownN_separated_same_init_coverage_of_progress
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i j : Fin 2)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i ≠ (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hiDir : w.reversed i.val = false) (hjDir : w.reversed j.val = false)
    (hprogress : 2 * (w.n + 1) ≤ moveCount knownNAlgorithm w h schedule arbs i T +
      moveCount knownNAlgorithm w h schedule arbs j T) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  apply coverage_of_separated_forward_progress knownNAlgorithm w h schedule arbs i j T
    (moveCount knownNAlgorithm w h schedule arbs i) (moveCount knownNAlgorithm w h schedule arbs j)
  · exact moveCount_zero _ _ _ _ _ _
  · exact moveCount_zero _ _ _ _ _ _
  · exact moveCount_unit_step _ _ _ _ _ _
  · exact moveCount_unit_step _ _ _ _ _ _
  · exact hstart
  · intro t ht
    have hh := knownN_init_moveCount_arc w h schedule arbs T i hT hi t ht
    simpa [hiDir, Fin.ofNat] using hh
  · intro t ht
    have hh := knownN_init_moveCount_arc w h schedule arbs T j hT hj t ht
    simpa [hjDir, Fin.ofNat] using hh
  · exact hprogress

/-- While two reference-positive agents stay separated and in `init`, at
least one moves in every round. -/
theorem knownN_separated_same_init_progress
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i j : Fin 2)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = false)
    (hsep : ∀ t < T, (run knownNAlgorithm w h schedule arbs t).pos i ≠
      (run knownNAlgorithm w h schedule arbs t).pos j) :
    T ≤ moveCount knownNAlgorithm w h schedule arbs i T +
      moveCount knownNAlgorithm w h schedule arbs j T := by
  have hprogress : ∀ t ≤ T, t ≤ moveCount knownNAlgorithm w h schedule arbs i t +
      moveCount knownNAlgorithm w h schedule arbs j t := by
    intro t ht
    induction t with
    | zero => simp [moveCount_zero]
    | succ t ih =>
      have hi' := knownN_run_init_before w h schedule arbs (t+1) T i ht hi
      have hj' := knownN_run_init_before w h schedule arbs (t+1) T j ht hj
      have hai := knownN_init_step_action w h schedule arbs t i (by omega) hi'
      have haj := knownN_init_step_action w h schedule arbs t j (by omega) hj'
      have hm := separated_same_direction_one_moves w (schedule t)
        (run knownNAlgorithm w h schedule arbs t) (arbs t _) i j (hsep t (by omega))
        hai haj hdi hdj
      change (run knownNAlgorithm w h schedule arbs (t+1)).pos i =
        (run knownNAlgorithm w h schedule arbs t).pos i + 1 ∨
        (run knownNAlgorithm w h schedule arbs (t+1)).pos j =
        (run knownNAlgorithm w h schedule arbs t).pos j + 1 at hm
      have ih' := ih (by omega)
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
          exact add_ne_left.mpr one_ne_zero
        simp only [hne, ↓reduceIte]
        split <;> omega
  exact hprogress T le_rfl

/-- The separated, agreeing-orientation case is completely covered if the
agents remain in `init` and separated for `2(n−2)` rounds. -/
theorem knownN_separated_same_init_coverage
    (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (T : ℕ) (i j : Fin 2)
    (hT : T ≤ 3 * (w.n + 3 + w.boundSlack) - 6)
    (hbig : 2 * (w.n + 1) ≤ T)
    (hi : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state i) = .init)
    (hj : knownNStatePhase ((run knownNAlgorithm w h schedule arbs T).state j) = .init)
    (hstart : (run knownNAlgorithm w h schedule arbs 0).pos i ≠ (run knownNAlgorithm w h schedule arbs 0).pos j)
    (hdi : w.reversed i.val = false) (hdj : w.reversed j.val = false)
    (hsep : ∀ t < T, (run knownNAlgorithm w h schedule arbs t).pos i ≠
      (run knownNAlgorithm w h schedule arbs t).pos j) :
    ∀ v : Fin (w.n + 3), ∃ t ≤ T, ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  apply knownN_separated_same_init_coverage_of_progress w h schedule arbs T i j
    hT hi hj hstart hdi hdj
  exact le_trans hbig (knownN_separated_same_init_progress w h schedule arbs T i j
    hT hi hj hdi hdj hsep)

end MobilityMatters.Assemble.DynamicRing
