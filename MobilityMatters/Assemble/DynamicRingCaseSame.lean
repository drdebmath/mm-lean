module

public import MobilityMatters.Assemble.DynamicRingCounting

@[expose] public section

/-! # Coverage for agents with the same private orientation (Cases C and D)

The first part collects round-level facts about `knownNAlgorithm` that are
shared by all cases: the phase and action computed in a round
(`kn_round`), the two-agent observation (`obs_two`), the rule in each phase,
the outcome of a round in which two agents ask for opposite physical ports
(`opp_round`) or for the same physical direction at distinct nodes
(`same_round`), the persistence of motion phases (`motion_tail`) and the
engine form of G3 (`tail_apart_engine`).

The second part proves Case C (co-located start, same orientation) and Case D
(separated start, same orientation). -/

namespace MobilityMatters.Assemble.DynamicRing

open Fin.NatCast Fin.CommRing

/-! ## Round-level facts -/

theorem kn_round (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (t : ℕ) (ht : t < 3 * (w.n + 3 + w.boundSlack) - 6) (k : Fin 2) :
    knownNStatePhase ((run knownNAlgorithm w h schedule arbs (t + 1)).state k) =
      (knownNRule (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k)
        (knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k)) t
        (observedBlocked (run knownNAlgorithm w h schedule arbs t) k)).1 ∧
    (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k).2 =
      (knownNRule (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k)
        (knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k)) t
        (observedBlocked (run knownNAlgorithm w h schedule arbs t) k)).2 := by
  have hactive := knownN_not_stopped_before_decision w h schedule arbs t k ht.le
  have hclock := (knownN_clock w h schedule arbs t k).resolve_left (by simp [hactive])
  have hprop : proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k =
      knownNProgram (observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k)
        ((run knownNAlgorithm w h schedule arbs t).state k) := by
    simp only [proposed, hactive, Bool.false_eq_true, ↓reduceIte]
    rfl
  constructor
  · change knownNStatePhase (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k).1 = _
    rw [hprop]
    simp only [knownNProgram, knownNStatePhase_encode]
    rw [hclock]
    rfl
  · rw [hprop]
    simp only [knownNProgram]
    rw [hclock]
    rfl

theorem obs_two (w : World) (c : Config knownNAlgorithm w) (i j : Fin 2) (hij : i ≠ j) :
    (observation knownNAlgorithm w c i).lastFailed = c.lastFailed i ∧
    (observation knownNAlgorithm w c i).ownPort = localPort w i (c.port i) ∧
    (observation knownNAlgorithm w c i).upperBound = w.n + 3 + w.boundSlack ∧
    ((observation knownNAlgorithm w c i).atNode = 0 ↔ ¬ (c.pos j = c.pos i ∧ c.port j = none)) ∧
    ((observation knownNAlgorithm w c i).onPort0 = 0 ↔
      ¬ (c.pos j = c.pos i ∧ localPort w i (c.port j) = some false)) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [knownNAlgorithm] at *
    fin_cases i <;> fin_cases j <;>
      simp_all [observation, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Fin.forall_fin_two]
  · dsimp only [knownNAlgorithm] at *
    fin_cases i <;> fin_cases j <;>
      simp_all [observation, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Fin.forall_fin_two]


theorem rule_bounce (v : View) (e b : ℕ) (he : e < 3 * v.upperBound - 6) :
    knownNRule v .bounce e b = (.bounce, .port1) := by
  simp [knownNRule, Nat.not_le_of_gt he]

theorem rule_forward (v : View) (e b : ℕ) (he : e < 3 * v.upperBound - 6) :
    knownNRule v .forward e b = (.forward, .port0) := by
  simp [knownNRule, Nat.not_le_of_gt he]

/-- Before the late threshold an `init` agent without failed access and without
a catch asks for local port 0 and does not bounce. -/
theorem rule_init_early (v : View) (e b : ℕ) (hN : 3 ≤ v.upperBound)
    (he : e < 2 * v.upperBound - 4) (hf : v.lastFailed = false)
    (hc : v.ownPort ≠ none ∨ v.onPort0 = 0) :
    (knownNRule v .init e b).2 = .port0 ∧ (knownNRule v .init e b).1 ≠ .bounce := by
  have h1 : ¬ 3 * v.upperBound - 6 ≤ e := by omega
  have h3 : ¬ ((e ≥ 2 * v.upperBound - 4 ∧ b ≥ v.upperBound - 1) ∨
      v.lastFailed = true ∨ (v.ownPort = none ∧ v.onPort0 > 0)) := by
    rcases hc with hc | hc <;> simp_all <;> omega
  simp only [knownNRule, h1, ↓reduceIte, h3]
  split <;> simp

/-- At or after the late threshold an `init` agent without failed access and
without a catch bounces exactly when its blocked streak reaches `N - 1`. -/
theorem rule_init_late (v : View) (e b : ℕ) (he1 : 2 * v.upperBound - 4 ≤ e)
    (he2 : e < 3 * v.upperBound - 6) (hf : v.lastFailed = false)
    (hc : v.ownPort ≠ none ∨ v.onPort0 = 0) :
    knownNRule v .init e b =
      if v.upperBound - 1 ≤ b then (.bounce, .port1) else (.forward, .port0) := by
  have h1 : ¬ 3 * v.upperBound - 6 ≤ e := by omega
  by_cases hb : v.upperBound - 1 ≤ b
  · simp [knownNRule, h1, hb, he1]
  · rcases hc with hc | hc <;> simp [knownNRule, h1, hb, he1, hf, hc]

theorem rule_init_catch (v : View) (e b : ℕ) (he : e < 3 * v.upperBound - 6)
    (ho : v.ownPort = none) (hc : v.onPort0 ≠ 0) :
    knownNRule v .init e b = (.bounce, .port1) := by
  have h1 : ¬ 3 * v.upperBound - 6 ≤ e := by omega
  have h3 : (e ≥ 2 * v.upperBound - 4 ∧ b ≥ v.upperBound - 1) ∨
      v.lastFailed = true ∨ (v.ownPort = none ∧ v.onPort0 > 0) := by
    right; right; exact ⟨ho, Nat.pos_of_ne_zero hc⟩
  simp only [knownNRule, h1, ↓reduceIte, h3]

theorem rule_init_caught (v : View) (e b : ℕ) (he : e < 2 * v.upperBound - 4)
    (hf : v.lastFailed = false) (ho : v.ownPort = some false) (ha : v.atNode ≠ 0) :
    knownNRule v .init e b = (.forward, .port0) := by
  have h1 : ¬ 3 * v.upperBound - 6 ≤ e := by omega
  have h3 : ¬ ((e ≥ 2 * v.upperBound - 4 ∧ b ≥ v.upperBound - 1) ∨
      v.lastFailed = true ∨ (v.ownPort = none ∧ v.onPort0 > 0)) := by
    simp_all <;> omega
  have h4 : (v.ownPort = some false ∧ v.atNode > 0) ∨ e ≥ 2 * v.upperBound - 4 :=
    Or.inl ⟨ho, Nat.pos_of_ne_zero ha⟩
  simp only [knownNRule, h1, ↓reduceIte, h3, h4]

variable {State : Type}

/-- A refused request leaves the agent in its node with failed access. -/
theorem step_refused (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (k : Fin a.k) (p : Bool)
    (hp : desiredPort w k (proposed a w c k).2 = some p) (hg : ¬ granted a w c arb k) :
    (step a w d c arb).pos k = c.pos k ∧ (step a w d c arb).port k = none ∧
    (step a w d c arb).lastFailed k = true ∧ (step a w d c arb).lastBlocked k = false := by
  classical
  simp [step, hg, hp]

/-- A granted agent that did not move is blocked on the requested port. -/
theorem step_granted_stay (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (k : Fin a.k) (p : Bool)
    (hp : desiredPort w k (proposed a w c k).2 = some p) (hg : granted a w c arb k)
    (hs : (step a w d c arb).pos k = c.pos k) :
    (step a w d c arb).port k = some p ∧ (step a w d c arb).lastBlocked k = true := by
  classical
  have hs' : MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos k)
      (agentRequest w k (c.pos k) (proposed a w c k).2) = c.pos k := by
    rw [← step_pos_granted a w d c arb k hg]
    exact hs
  simp [step, hg, hp, hs']

/-- A granted agent that moved is in the node it entered. -/
theorem step_granted_move (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (k : Fin a.k) (p : Bool)
    (hp : desiredPort w k (proposed a w c k).2 = some p) (hg : granted a w c arb k)
    (hs : (step a w d c arb).pos k ≠ c.pos k) :
    (step a w d c arb).port k = none ∧ (step a w d c arb).lastBlocked k = false := by
  classical
  have hs' : MobilityMatters.Assemble.DynamicGraph.move (snapshot w d) (c.pos k)
      (agentRequest w k (c.pos k) (proposed a w c k).2) ≠ c.pos k := by
    rw [← step_pos_granted a w d c arb k hg]
    exact hs
  simp [step, hg, hp, hs']

/-- A granted agent moves exactly when the requested edge is present. -/
theorem step_granted_iff_adj (a : Algorithm State) (w : World) (d : Deletion w)
    (c : Config a w) (arb : Arbitration a w c) (k : Fin a.k) (p : Bool)
    (hp : desiredPort w k (proposed a w c k).2 = some p) (hg : granted a w c arb k) :
    (step a w d c arb).pos k = (if p then c.pos k - 1 else c.pos k + 1) ↔
      (snapshot w d).Adj (c.pos k) (if p then c.pos k - 1 else c.pos k + 1) := by
  classical
  rw [step_pos_granted a w d c arb k hg, agentRequest_of_desired w k _ _ p hp]
  simp only [MobilityMatters.Assemble.DynamicGraph.move]
  constructor
  · intro he
    by_contra hadj
    simp only [hadj, ↓reduceIte] at he
    cases p
    · exact fin_add_one_ne _ he.symm
    · exact fin_sub_one_ne _ he.symm
  · intro hadj
    simp only [hadj, ↓reduceIte]

/-- Two granted agents asking for opposite physical ports: each moves only in
its direction; unless face to face at least one moves; face to face both move
or neither does. -/
theorem opp_round (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (i j : Fin a.k)
    (hi : desiredPort w i (proposed a w c i).2 = some false)
    (hj : desiredPort w j (proposed a w c j).2 = some true)
    (hgi : granted a w c arb i) (hgj : granted a w c arb j) :
    ((step a w d c arb).pos i = c.pos i ∨ (step a w d c arb).pos i = c.pos i + 1) ∧
    ((step a w d c arb).pos j = c.pos j ∨ (step a w d c arb).pos j = c.pos j - 1) ∧
    (c.pos i + 1 ≠ c.pos j →
      (step a w d c arb).pos i = c.pos i + 1 ∨ (step a w d c arb).pos j = c.pos j - 1) ∧
    (c.pos i + 1 = c.pos j →
      ((step a w d c arb).pos i = c.pos i + 1 ↔ (step a w d c arb).pos j = c.pos j - 1)) := by
  have hai := step_granted_iff_adj a w d c arb i false hi hgi
  have haj := step_granted_iff_adj a w d c arb j true hj hgj
  simp only [Bool.false_eq_true, ↓reduceIte] at hai haj
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using step_physical_displacement a w d c arb i false hi
  · simpa using step_physical_displacement a w d c arb j true hj
  · intro hne
    have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i + 1) :=
      request_is_cycle_edge (c.pos i) (c.pos i + 1) .port0 rfl
    have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j - 1) :=
      request_is_cycle_edge (c.pos j) (c.pos j - 1) .port1 rfl
    have hdist : ¬ ((c.pos i = c.pos j ∧ c.pos i + 1 = c.pos j - 1) ∨
        (c.pos i = c.pos j - 1 ∧ c.pos i + 1 = c.pos j)) := by
      rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · rw [h1] at h2
        exact fin_add_one_ne_sub_one _ h2
      · exact hne h2
    rcases snapshot_one_of_two_edges w d _ _ _ _ hei hej hdist with hf | hf
    · exact Or.inl (hai.mpr hf)
    · exact Or.inr (haj.mpr hf)
  · intro he
    rw [hai, haj, ← he, add_sub_cancel_right]
    exact SimpleGraph.adj_comm _ _ _

/-- Two granted agents at distinct nodes asking for the same physical
direction: at least one moves. -/
theorem same_round (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (i j : Fin a.k) (p : Bool)
    (hi : desiredPort w i (proposed a w c i).2 = some p)
    (hj : desiredPort w j (proposed a w c j).2 = some p)
    (hgi : granted a w c arb i) (hgj : granted a w c arb j) (hne : c.pos i ≠ c.pos j) :
    (step a w d c arb).pos i = (if p then c.pos i - 1 else c.pos i + 1) ∨
      (step a w d c arb).pos j = (if p then c.pos j - 1 else c.pos j + 1) := by
  have hai := step_granted_iff_adj a w d c arb i p hi hgi
  have haj := step_granted_iff_adj a w d c arb j p hj hgj
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte] at hai haj ⊢
    have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i + 1) :=
      request_is_cycle_edge (c.pos i) (c.pos i + 1) .port0 rfl
    have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j + 1) :=
      request_is_cycle_edge (c.pos j) (c.pos j + 1) .port0 rfl
    rcases snapshot_one_of_two_edges w d _ _ _ _ hei hej
        (same_direction_edges_distinct w _ _ hne) with hf | hf
    · exact Or.inl (hai.mpr hf)
    · exact Or.inr (haj.mpr hf)
  · simp only [↓reduceIte] at hai haj ⊢
    have hei : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos i) (c.pos i - 1) :=
      request_is_cycle_edge (c.pos i) (c.pos i - 1) .port1 rfl
    have hej : (SimpleGraph.cycleGraph (w.n + 3)).Adj (c.pos j) (c.pos j - 1) :=
      request_is_cycle_edge (c.pos j) (c.pos j - 1) .port1 rfl
    have hdist : ¬ ((c.pos i = c.pos j ∧ c.pos i - 1 = c.pos j - 1) ∨
        (c.pos i = c.pos j - 1 ∧ c.pos i - 1 = c.pos j)) := by
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact hne h1
      · rw [h1] at h2
        have h3 : c.pos j + 1 = c.pos j - 1 := by
          linear_combination (-1 : Fin (w.n + 3)) * h2
        exact fin_add_one_ne_sub_one _ h3
    rcases snapshot_one_of_two_edges w d _ _ _ _ hei hej hdist with hf | hf
    · exact Or.inl (hai.mpr hf)
    · exact Or.inr (haj.mpr hf)

theorem fin2_other' (i j k : Fin 2) (hij : i ≠ j) (hki : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Two agents at different nodes are each alone at their node. -/
theorem isolated_two (w : World) (c : Config knownNAlgorithm w) (i j : Fin 2) (hij : i ≠ j)
    (hne : c.pos i ≠ c.pos j) : ∀ k : Fin knownNAlgorithm.k, k ≠ i → c.pos k ≠ c.pos i := by
  intro k hk
  have := fin2_other' i j k hij hk
  subst this
  exact Ne.symm hne

/-! ## Phases and requests in an execution -/

section Run

variable (w : World) (h : w.team = knownNAlgorithm.k)
  (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)

/-- An agent in a motion phase whose fixed physical port is `p`. -/
def MovesPhys (k : Fin 2) (ph : KnownNPhase) (p : Bool) : Prop :=
  (ph = .forward ∧ w.reversed k.val = p) ∨ (ph = .bounce ∧ w.reversed k.val = !p)

/-- A motion phase is kept and its physical port requested. -/
theorem motion_request (t : ℕ) (ht : t < 3 * (w.n + 3 + w.boundSlack) - 6) (k : Fin 2) (p : Bool)
    (hm : MovesPhys w k (knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k)) p) :
    knownNStatePhase ((run knownNAlgorithm w h schedule arbs (t + 1)).state k) =
      knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k) ∧
    desiredPort w k (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k).2 =
      some p := by
  obtain ⟨hph, hact⟩ := kn_round w h schedule arbs t ht k
  have hb : t < 3 * (observation knownNAlgorithm w
      (run knownNAlgorithm w h schedule arbs t) k).upperBound - 6 := ht
  rcases hm with ⟨hf, hr⟩ | ⟨hf, hr⟩
  · rw [hf, rule_forward _ _ _ hb] at hph hact
    rw [hph, hf, hact]
    simp [desiredPort, hr]
  · rw [hf, rule_bounce _ _ _ hb] at hph hact
    rw [hph, hf, hact]
    simp [desiredPort, hr]

/-- Two agents in motion phases with opposite physical ports and consistent
ports keep requesting them and are granted, until the decision. -/
theorem motion_tail (P M : Fin 2) (hPM : P ≠ M) (b : ℕ)
    (hP : MovesPhys w P (knownNStatePhase ((run knownNAlgorithm w h schedule arbs b).state P)) false)
    (hM : MovesPhys w M (knownNStatePhase ((run knownNAlgorithm w h schedule arbs b).state M)) true)
    (hpP : (run knownNAlgorithm w h schedule arbs b).port P = none ∨
      (run knownNAlgorithm w h schedule arbs b).port P = some false)
    (hpM : (run knownNAlgorithm w h schedule arbs b).port M = none ∨
      (run knownNAlgorithm w h schedule arbs b).port M = some true) :
    ∀ s, b + s < 3 * (w.n + 3 + w.boundSlack) - 6 →
      desiredPort w P (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s)) P).2
        = some false ∧
      desiredPort w M (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s)) M).2
        = some true ∧
      granted knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s))
        (arbs (b + s) (run knownNAlgorithm w h schedule arbs (b + s))) P ∧
      granted knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s))
        (arbs (b + s) (run knownNAlgorithm w h schedule arbs (b + s))) M := by
  have inv : ∀ s, b + s ≤ 3 * (w.n + 3 + w.boundSlack) - 6 →
      MovesPhys w P (knownNStatePhase ((run knownNAlgorithm w h schedule arbs (b + s)).state P))
        false ∧
      MovesPhys w M (knownNStatePhase ((run knownNAlgorithm w h schedule arbs (b + s)).state M))
        true ∧
      ((run knownNAlgorithm w h schedule arbs (b + s)).port P = none ∨
        (run knownNAlgorithm w h schedule arbs (b + s)).port P = some false) ∧
      ((run knownNAlgorithm w h schedule arbs (b + s)).port M = none ∨
        (run knownNAlgorithm w h schedule arbs (b + s)).port M = some true) := by
    intro s hs
    induction s with
    | zero => exact ⟨hP, hM, hpP, hpM⟩
    | succ s ih =>
      obtain ⟨h1, h2, _, _⟩ := ih (by omega)
      obtain ⟨hph1, hreq1⟩ := motion_request w h schedule arbs (b + s) (by omega) P false h1
      obtain ⟨hph2, hreq2⟩ := motion_request w h schedule arbs (b + s) (by omega) M true h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show b + (s + 1) = b + s + 1 by omega, hph1]
        exact h1
      · rw [show b + (s + 1) = b + s + 1 by omega, hph2]
        exact h2
      · exact step_port_is_requested_or_none knownNAlgorithm w (schedule (b + s))
          (run knownNAlgorithm w h schedule arbs (b + s)) (arbs (b + s) _) P false hreq1
      · exact step_port_is_requested_or_none knownNAlgorithm w (schedule (b + s))
          (run knownNAlgorithm w h schedule arbs (b + s)) (arbs (b + s) _) M true hreq2
  intro s hs
  obtain ⟨h1, h2, h3, h4⟩ := inv s hs.le
  have hreq1 := (motion_request w h schedule arbs (b + s) hs P false h1).2
  have hreq2 := (motion_request w h schedule arbs (b + s) hs M true h2).2
  obtain ⟨hg1, hg2⟩ := opposite_physical_granted w (run knownNAlgorithm w h schedule arbs (b + s))
    (arbs (b + s) _) P M hPM hreq1 hreq2 h3 h4
  exact ⟨hreq1, hreq2, hg1, hg2⟩

/-- **G3 in the engine.** If from configuration `b`, for `U` rounds, agent `P`
asks for physical port `false` and agent `M` for `true`, both granted, and
initially `P` is `g ≤ 1` steps ahead of `M`, then every node is visited
within `U ≥ R - 1 - g` rounds. -/
theorem tail_apart_engine (P M : Fin 2) (b U g : ℕ) (hg : g ≤ 1) (hU : w.n + 2 ≤ U + g)
    (h0 : (run knownNAlgorithm w h schedule arbs b).pos P =
      (run knownNAlgorithm w h schedule arbs b).pos M + (g : Fin (w.n + 3)))
    (hreq : ∀ s < U,
      desiredPort w P (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s)) P).2
        = some false ∧
      desiredPort w M (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s)) M).2
        = some true ∧
      granted knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s))
        (arbs (b + s) (run knownNAlgorithm w h schedule arbs (b + s))) P ∧
      granted knownNAlgorithm w (run knownNAlgorithm w h schedule arbs (b + s))
        (arbs (b + s) (run knownNAlgorithm w h schedule arbs (b + s))) M) :
    ∀ v, ∃ t ≤ U, ∃ k, (run knownNAlgorithm w h schedule arbs (b + t)).pos k = v := by
  have hround := fun s (hs : s < U) =>
    opp_round knownNAlgorithm w (schedule (b + s)) (run knownNAlgorithm w h schedule arbs (b + s))
      (arbs (b + s) _) P M (hreq s hs).1 (hreq s hs).2.1 (hreq s hs).2.2.1 (hreq s hs).2.2.2
  have hc := apart_cover (fun s => (run knownNAlgorithm w h schedule arbs (b + s)).pos P)
    (fun s => (run knownNAlgorithm w h schedule arbs (b + s)).pos M) U g hg hU h0
    (fun s hs => (hround s hs).1) (fun s hs => (hround s hs).2.1)
    (fun s hs => (hround s hs).2.2.1)
  intro v
  obtain ⟨t, ht, hv⟩ := hc v
  rcases hv with hv | hv
  · exact ⟨t, ht, P, hv⟩
  · exact ⟨t, ht, M, hv⟩

/-- Blocked rounds accumulate in the observed counter. -/
theorem observedBlocked_ge (k : Fin 2) (t L : ℕ)
    (ht : t ≤ 3 * (w.n + 3 + w.boundSlack) - 6) (hL : L ≤ t)
    (hb : ∀ s, t - L ≤ s → s < t →
      (run knownNAlgorithm w h schedule arbs (s + 1)).lastBlocked k = true) :
    L ≤ observedBlocked (run knownNAlgorithm w h schedule arbs t) k := by
  induction L generalizing t with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [observedBlocked_run_succ w h schedule arbs t' k (by omega), hb t' (by omega) (by omega)]
    simp only [↓reduceIte]
    have := ih t' (by omega) (by omega) (fun s h1 h2 => hb s (by omega) (by omega))
    omega

end Run

/-! ## Directed forms of the tail lemmas -/

theorem opp_granted_dir (w : World) (c : Config knownNAlgorithm w)
    (arb : Arbitration knownNAlgorithm w c) (i j : Fin 2) (hij : i ≠ j) (p : Bool)
    (hi : desiredPort w i (proposed knownNAlgorithm w c i).2 = some p)
    (hj : desiredPort w j (proposed knownNAlgorithm w c j).2 = some (!p))
    (hpi : c.port i = none ∨ c.port i = some p) (hpj : c.port j = none ∨ c.port j = some (!p)) :
    granted knownNAlgorithm w c arb i ∧ granted knownNAlgorithm w c arb j := by
  cases p
  · exact opposite_physical_granted w c arb i j hij hi hj hpi hpj
  · obtain ⟨h1, h2⟩ := opposite_physical_granted w c arb j i (Ne.symm hij) hj hi hpj hpi
    exact ⟨h2, h1⟩

section Cases

variable (w : World) (h : w.team = knownNAlgorithm.k)
  (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)

set_option hygiene false in
local notation "CF" t:max => run knownNAlgorithm w h schedule arbs t
set_option hygiene false in
local notation "ACT" t:max k:max =>
  (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k).2
set_option hygiene false in
local notation "PH" t:max k:max => knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k)
set_option hygiene false in
local notation "ARB" t:max => arbs t (run knownNAlgorithm w h schedule arbs t)
set_option hygiene false in
local notation "OBS" t:max k:max => observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k

/-- `tail_apart_engine` with the forward agent `F` asking for physical port `r`
and the other for `!r`. -/
theorem tail_apart_dir (F B : Fin 2) (r : Bool) (b U g : ℕ) (hg : g ≤ 1)
    (hU : w.n + 2 ≤ U + g)
    (h0 : (CF b).pos F = if r then (CF b).pos B - (g : Fin (w.n + 3))
      else (CF b).pos B + (g : Fin (w.n + 3)))
    (hreq : ∀ s < U, desiredPort w F (ACT (b + s) F) = some r ∧
      desiredPort w B (ACT (b + s) B) = some (!r) ∧
      granted knownNAlgorithm w (CF (b + s)) (ARB (b + s)) F ∧
      granted knownNAlgorithm w (CF (b + s)) (ARB (b + s)) B) :
    ∀ v, ∃ t ≤ U, ∃ k, (CF (b + t)).pos k = v := by
  cases r
  · exact tail_apart_engine w h schedule arbs F B b U g hg hU (by simpa using h0)
      (fun s hs => hreq s hs)
  · apply tail_apart_engine w h schedule arbs B F b U g hg hU
    · simp only [↓reduceIte] at h0
      rw [h0]
      ring
    · intro s hs
      obtain ⟨a1, a2, a3, a4⟩ := hreq s hs
      exact ⟨a2, a1, a4, a3⟩

/-- `motion_tail` with the forward agent `F` on physical port `r`. -/
theorem motion_tail_dir (F B : Fin 2) (hFB : F ≠ B) (r : Bool) (b : ℕ)
    (hF : MovesPhys w F (PH b F) r) (hB : MovesPhys w B (PH b B) (!r))
    (hpF : (CF b).port F = none ∨ (CF b).port F = some r)
    (hpB : (CF b).port B = none ∨ (CF b).port B = some (!r)) :
    ∀ s, b + s < 3 * (w.n + 3 + w.boundSlack) - 6 →
      desiredPort w F (ACT (b + s) F) = some r ∧
      desiredPort w B (ACT (b + s) B) = some (!r) ∧
      granted knownNAlgorithm w (CF (b + s)) (ARB (b + s)) F ∧
      granted knownNAlgorithm w (CF (b + s)) (ARB (b + s)) B := by
  cases r
  · exact motion_tail w h schedule arbs F B hFB b hF hB hpF hpB
  · intro s hs
    obtain ⟨a1, a2, a3, a4⟩ := motion_tail w h schedule arbs B F (Ne.symm hFB) b hB hF hpB hpF s hs
    exact ⟨a2, a1, a4, a3⟩

/-- Every agent is still in `init` after the first round. -/
theorem phase_one_init (k : Fin 2) : PH 1 k = .init := by
  have hr := (kn_round w h schedule arbs 0 (by omega) k).1
  have hi : PH 0 k = .init := by
    change knownNStatePhase (knownNState 0 .init 0) = .init
    exact knownNStatePhase_encode _ _ _
  obtain ⟨ho, hn⟩ := knownN_initial_observation w h k
  have hq := knownNRule_init_no_event (OBS 0 k) 0 (observedBlocked (CF 0) k)
    (by show 3 ≤ w.n + 3 + w.boundSlack; omega)
    (by show 0 < 2 * (w.n + 3 + w.boundSlack) - 4; omega) rfl ho (Or.inl hn)
  rw [hr, hi]
  change (knownNRule (OBS 0 k) .init 0 (observedBlocked (CF 0) k)).1 = .init
  rw [hq]

theorem obs_upperBound (c : Config knownNAlgorithm w) (k : Fin 2) :
    (observation knownNAlgorithm w c k).upperBound = w.n + 3 + w.boundSlack := rfl

theorem obs_lastFailed (c : Config knownNAlgorithm w) (k : Fin 2) :
    (observation knownNAlgorithm w c k).lastFailed = c.lastFailed k := rfl

/-- The physical port of a request for local port 0 or 1. -/
theorem desiredPort_port0 (k : Fin 2) : desiredPort w k .port0 = some (w.reversed k.val) := rfl

theorem desiredPort_port1 (k : Fin 2) : desiredPort w k .port1 = some (!w.reversed k.val) := rfl

theorem localPort_some (k : Fin 2) (p : Bool) :
    localPort w k (some p) = some (xor p (w.reversed k.val)) := rfl

/-! ## Case C: co-located start, same orientation -/

/-- In Case C, after the first round the loser of the contention is in its node
with failed access and the winner either moved or is blocked on the common
physical port. -/
theorem caseC_round0 (i j : Fin 2) (hij : i ≠ j) (hstart : (CF 0).pos i = (CF 0).pos j)
    (hor : w.reversed i.val = w.reversed j.val) :
    ∃ W L : Fin 2, W ≠ L ∧ w.reversed W.val = w.reversed i.val ∧
      w.reversed L.val = w.reversed i.val ∧
      (CF 1).pos L = (CF 0).pos i ∧ (CF 1).port L = none ∧ (CF 1).lastFailed L = true ∧
      (CF 1).lastFailed W = false ∧
      (((CF 1).pos W = (CF 0).pos i ∧ (CF 1).port W = some (w.reversed i.val)) ∨
       ((CF 1).pos W = (if w.reversed i.val then (CF 0).pos i - 1 else (CF 0).pos i + 1) ∧
        (CF 1).port W = none)) := by
  have hact0 : ∀ k : Fin 2, ACT 0 k = .port0 := fun k => knownN_initial_request w h k
  have hrev : ∀ k : Fin 2, w.reversed k.val = w.reversed i.val := by
    intro k
    by_cases hk : k = i
    · rw [hk]
    · rw [fin2_other' i j k hij hk, hor]
  have hpos : ∀ k : Fin 2, (CF 0).pos k = (CF 0).pos i := by
    intro k
    by_cases hk : k = i
    · rw [hk]
    · rw [fin2_other' i j k hij hk, hstart]
  have hdes : ∀ k : Fin 2, desiredPort w k (ACT 0 k) = some (w.reversed i.val) := by
    intro k
    rw [hact0, desiredPort_port0, hrev]
  have hel : eligible knownNAlgorithm w (CF 0) ((CF 0).pos i) (w.reversed i.val) i := by
    refine ⟨rfl, hdes i, ?_⟩
    intro k _ _
    simp [run, initialConfig]
  obtain ⟨W, hW⟩ : ∃ W : Fin 2, (ARB 0).select ((CF 0).pos i) (w.reversed i.val) = some W :=
    (ARB 0).select_of_nonempty ((CF 0).pos i) (w.reversed i.val) ⟨i, hel⟩
  obtain ⟨L, hLW⟩ : ∃ L : Fin 2, L ≠ W := by
    fin_cases W
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hgW : granted knownNAlgorithm w (CF 0) (ARB 0) W := by
    refine ⟨w.reversed i.val, hdes W, ?_⟩
    rw [hpos W]
    exact hW
  have hgL : ¬ granted knownNAlgorithm w (CF 0) (ARB 0) L := by
    rintro ⟨p, hp, hsel⟩
    have hp' : desiredPort w L (ACT 0 L) = some p := hp
    rw [hdes L] at hp'
    cases Option.some.inj hp'
    rw [hpos L, hW] at hsel
    exact hLW (Option.some.inj hsel).symm
  obtain ⟨hL1, hL2, hL3, _⟩ := step_refused knownNAlgorithm w (schedule 0) (CF 0) (ARB 0) L _
    (hdes L) hgL
  refine ⟨W, L, Ne.symm hLW, hrev W, hrev L, ?_, hL2, hL3, ?_, ?_⟩
  · change (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).pos L = _
    rw [hL1, hpos L]
  · exact step_lastFailed_of_granted knownNAlgorithm w (schedule 0) (CF 0) (ARB 0) W hgW
  · change (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).pos W = _ ∧
      (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).port W = _ ∨
      (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).pos W = _ ∧
      (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).port W = _
    rcases step_physical_displacement knownNAlgorithm w (schedule 0) (CF 0) (ARB 0) W _ (hdes W)
      with hs | hs
    · left
      refine ⟨by rw [hs, hpos W], ?_⟩
      exact (step_granted_stay knownNAlgorithm w (schedule 0) (CF 0) (ARB 0) W _ (hdes W) hgW hs).1
    · right
      refine ⟨by rw [hs, hpos W], ?_⟩
      have hne : (step knownNAlgorithm w (schedule 0) (CF 0) (ARB 0)).pos W ≠ (CF 0).pos W := by
        rw [hs]
        cases w.reversed i.val
        · exact fin_add_one_ne _
        · exact fin_sub_one_ne _
      exact (step_granted_move knownNAlgorithm w (schedule 0) (CF 0) (ARB 0) W _ (hdes W) hgW
        hne).1

/-- The loser of the first contention bounces in the second round. -/
theorem caseC_loser_round1 (L : Fin 2) (hL : (CF 1).lastFailed L = true) :
    PH 2 L = .bounce ∧ ACT 1 L = .port1 := by
  obtain ⟨hph, hact⟩ := kn_round w h schedule arbs 1 (by omega) L
  have hq := knownNRule_bounces_on_refusal (OBS 1 L) 1 (observedBlocked (CF 1) L)
    (by show _ < 3 * (w.n + 3 + w.boundSlack) - 6; omega) hL
  rw [phase_one_init w h schedule arbs L, hq] at hph hact
  exact ⟨hph, hact⟩

/-- **Case C.** Co-located start, same private orientation. -/
theorem caseC_coverage (i j : Fin 2) (hij : i ≠ j) (hstart : (CF 0).pos i = (CF 0).pos j)
    (hor : w.reversed i.val = w.reversed j.val) :
    ∀ v, ∃ t ≤ 3 * (w.n + 3 + w.boundSlack) - 6, ∃ k, (CF t).pos k = v := by
  obtain ⟨W, L, hWL, hrW, hrL, hL1, hLp, hLf, hWf, hW⟩ :=
    caseC_round0 w h schedule arbs i j hij hstart hor
  generalize hr : w.reversed i.val = r at hrW hrL hW
  obtain ⟨hLph, hLact⟩ := caseC_loser_round1 w h schedule arbs L hLf
  have hLdes : desiredPort w L (ACT 1 L) = some (!r) := by
    rw [hLact, desiredPort_port1, hrL]
  rcases hW with ⟨hW1, hWp⟩ | ⟨hW1, hWp⟩
  · -- the winner is blocked: it is caught and goes forward
    obtain ⟨hph, hact⟩ := kn_round w h schedule arbs 1 (by omega) W
    obtain ⟨o1, o2, o3, o4, _⟩ := obs_two w (CF 1) W L hWL
    have hq := rule_init_caught (OBS 1 W) 1 (observedBlocked (CF 1) W)
      (by rw [o3]; omega) (by rw [o1]; exact hWf)
      (by rw [o2, hWp, localPort_some, hrW]; simp)
      (by rw [Ne, o4]; simp [hL1, hW1, hLp])
    rw [phase_one_init w h schedule arbs W, hq] at hph hact
    have hWdes : desiredPort w W (ACT 1 W) = some r := by
      rw [hact, desiredPort_port0, hrW]
    obtain ⟨hgW, hgL⟩ := opp_granted_dir w (CF 1) (ARB 1) W L hWL r hWdes hLdes
      (Or.inr hWp) (Or.inl hLp)
    have hpW2 := step_port_is_requested_or_none knownNAlgorithm w (schedule 1) (CF 1) (ARB 1) W r
      hWdes
    have hpL2 := step_port_is_requested_or_none knownNAlgorithm w (schedule 1) (CF 1) (ARB 1) L
      (!r) hLdes
    have hmt := motion_tail_dir w h schedule arbs W L hWL r 2
      (Or.inl ⟨hph, hrW⟩) (Or.inr ⟨hLph, by rw [hrL]; simp⟩) hpW2 hpL2
    have hc := tail_apart_dir w h schedule arbs W L r 1 (w.n + 2) 0 (by omega) (by omega)
      (by rw [hW1, hL1]; cases r <;> simp)
      (by
        intro s hs
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · subst hs0
          exact ⟨hWdes, hLdes, hgW, hgL⟩
        · have := hmt (s - 1) (by omega)
          rw [show 2 + (s - 1) = 1 + s by omega] at this
          exact this)
    intro v
    obtain ⟨t, ht, k, hk⟩ := hc v
    exact ⟨1 + t, by omega, k, hk⟩
  · -- the winner moved: it stays in `init` and walks away from the loser
    have inv : ∀ t, 1 ≤ t → t ≤ w.n + 1 →
        (PH t L = .bounce ∨ (PH t L = .init ∧ (CF t).lastFailed L = true)) ∧
        PH t W ≠ .bounce ∧ (CF t).lastFailed W = false ∧
        ((CF t).port W = none ∨ (CF t).port W = some r) ∧
        ((CF t).port L = none ∨ (CF t).port L = some (!r)) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with ht0 | ht0
        · subst ht0
          refine ⟨Or.inr ⟨phase_one_init w h schedule arbs L, hLf⟩, ?_, hWf, Or.inl hWp,
            Or.inl hLp⟩
          rw [phase_one_init w h schedule arbs W]
          simp
        · obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega) (by omega)
          -- the round `t`
          obtain ⟨hLph', hLact'⟩ := kn_round w h schedule arbs t (by omega) L
          obtain ⟨hWph', hWact'⟩ := kn_round w h schedule arbs t (by omega) W
          have hLr : PH (t + 1) L = .bounce ∧ ACT t L = .port1 := by
            rcases i1 with hb | ⟨hi, hf⟩
            · rw [hb, rule_bounce _ _ _ (by show _ < 3 * (w.n + 3 + w.boundSlack) - 6; omega)] at hLph' hLact'
              exact ⟨hLph', hLact'⟩
            · rw [hi, knownNRule_bounces_on_refusal _ _ _ (by show _ < 3 * (w.n + 3 + w.boundSlack) - 6; omega)
                (by rw [obs_lastFailed]; exact hf)] at hLph' hLact'
              exact ⟨hLph', hLact'⟩
          have hWr : PH (t + 1) W ≠ .bounce ∧ ACT t W = .port0 := by
            obtain ⟨o1, o2, o3, _, o5⟩ := obs_two w (CF t) W L hWL
            cases hph : PH t W with
            | bounce => exact absurd hph i2
            | forward =>
              rw [hph, rule_forward _ _ _ (by rw [o3]; omega)] at hWph' hWact'
              exact ⟨by rw [hWph']; simp, hWact'⟩
            | init =>
              have hq := rule_init_early (OBS t W) t (observedBlocked (CF t) W)
                (by rw [o3]; omega) (by rw [o3]; omega) (by rw [o1]; exact i3)
                (Or.inr (by
                  rw [o5]
                  rintro ⟨_, hl⟩
                  rcases i5 with hp | hp
                  · rw [hp] at hl
                    simp [localPort] at hl
                  · rw [hp, localPort_some, hrW] at hl
                    cases r <;> simp at hl))
              rw [hph] at hWph' hWact'
              exact ⟨by rw [hWph']; exact hq.2, by rw [hWact']; exact hq.1⟩
          have hWdes : desiredPort w W (ACT t W) = some r := by
            rw [hWr.2, desiredPort_port0, hrW]
          have hLdes' : desiredPort w L (ACT t L) = some (!r) := by
            rw [hLr.2, desiredPort_port1, hrL]
          obtain ⟨hgW, hgL⟩ := opp_granted_dir w (CF t) (ARB t) W L hWL r hWdes hLdes' i4 i5
          refine ⟨Or.inl hLr.1, hWr.1, ?_, ?_, ?_⟩
          · exact step_lastFailed_of_granted knownNAlgorithm w (schedule t) (CF t) (ARB t) W hgW
          · exact step_port_is_requested_or_none knownNAlgorithm w (schedule t) (CF t) (ARB t) W
              r hWdes
          · exact step_port_is_requested_or_none knownNAlgorithm w (schedule t) (CF t) (ARB t) L
              (!r) hLdes'
    have hc := tail_apart_dir w h schedule arbs W L r 1 (w.n + 1) 1 le_rfl (by omega)
      (by rw [hW1, hL1]; cases r <;> simp)
      (by
        intro s hs
        obtain ⟨i1, i2, i3, i4, i5⟩ := inv (1 + s) (by omega) (by omega)
        obtain ⟨hLph', hLact'⟩ := kn_round w h schedule arbs (1 + s) (by omega) L
        obtain ⟨hWph', hWact'⟩ := kn_round w h schedule arbs (1 + s) (by omega) W
        have hLa : ACT (1 + s) L = .port1 := by
          rcases i1 with hb | ⟨hi, hf⟩
          · rw [hb, rule_bounce _ _ _ (by show _ < 3 * (w.n + 3 + w.boundSlack) - 6; omega)] at hLact'
            exact hLact'
          · rw [hi, knownNRule_bounces_on_refusal _ _ _ (by show _ < 3 * (w.n + 3 + w.boundSlack) - 6; omega)
              (by rw [obs_lastFailed]; exact hf)] at hLact'
            exact hLact'
        have hWa : ACT (1 + s) W = .port0 := by
          obtain ⟨o1, o2, o3, _, o5⟩ := obs_two w (CF (1 + s)) W L hWL
          cases hph : PH (1 + s) W with
          | bounce => exact absurd hph i2
          | forward =>
            rw [hph, rule_forward _ _ _ (by rw [o3]; omega)] at hWact'
            exact hWact'
          | init =>
            have hq := rule_init_early (OBS (1 + s) W) (1 + s) (observedBlocked (CF (1 + s)) W)
              (by rw [o3]; omega) (by rw [o3]; omega) (by rw [o1]; exact i3)
              (Or.inr (by
                rw [o5]
                rintro ⟨_, hl⟩
                rcases i5 with hp | hp
                · rw [hp] at hl
                  simp [localPort] at hl
                · rw [hp, localPort_some, hrW] at hl
                  cases r <;> simp at hl))
            rw [hph] at hWact'
            rw [hWact']
            exact hq.1
        have hWdes : desiredPort w W (ACT (1 + s) W) = some r := by
          rw [hWa, desiredPort_port0, hrW]
        have hLdes' : desiredPort w L (ACT (1 + s) L) = some (!r) := by
          rw [hLa, desiredPort_port1, hrL]
        obtain ⟨hgW, hgL⟩ := opp_granted_dir w (CF (1 + s)) (ARB (1 + s)) W L hWL r hWdes hLdes'
          i4 i5
        exact ⟨hWdes, hLdes', hgW, hgL⟩)
    intro v
    obtain ⟨t, ht, k, hk⟩ := hc v
    exact ⟨1 + t, by omega, k, hk⟩

/-! ## Case D: separated start, same orientation -/

theorem phase_zero_init (k : Fin 2) : PH 0 k = .init := by
  change knownNStatePhase (knownNState 0 .init 0) = .init
  exact knownNStatePhase_encode _ _ _

/-- Two separated `init` agents without failed access, before the late
threshold: both stay in `init`, ask for local port 0 and are granted. -/
theorem sep_init_round (i j : Fin 2) (hij : i ≠ j) (t : ℕ)
    (ht : t < 2 * (w.n + 3 + w.boundSlack) - 4)
    (hsep : (CF t).pos i ≠ (CF t).pos j)
    (hi : PH t i = .init) (hj : PH t j = .init)
    (hfi : (CF t).lastFailed i = false) (hfj : (CF t).lastFailed j = false) :
    PH (t + 1) i = .init ∧ PH (t + 1) j = .init ∧ ACT t i = .port0 ∧ ACT t j = .port0 ∧
    granted knownNAlgorithm w (CF t) (ARB t) i ∧ granted knownNAlgorithm w (CF t) (ARB t) j := by
  have one : ∀ a b : Fin 2, a ≠ b → (CF t).pos a ≠ (CF t).pos b → PH t a = .init →
      (CF t).lastFailed a = false →
      PH (t + 1) a = .init ∧ ACT t a = .port0 ∧ granted knownNAlgorithm w (CF t) (ARB t) a := by
    intro a b hab hne ha hfa
    obtain ⟨hph, hact⟩ := kn_round w h schedule arbs t (by omega) a
    obtain ⟨o1, _, o3, o4, o5⟩ := obs_two w (CF t) a b hab
    have hq := knownNRule_init_no_event (OBS t a) t (observedBlocked (CF t) a)
      (by rw [o3]; omega) (by rw [o3]; omega) (by rw [o1]; exact hfa)
      (o5.mpr (by rintro ⟨h1, _⟩; exact hne h1.symm))
      (Or.inr (o4.mpr (by rintro ⟨h1, _⟩; exact hne h1.symm)))
    rw [ha, hq] at hph hact
    refine ⟨hph, hact, ?_⟩
    apply isolated_port_granted knownNAlgorithm w (CF t) (ARB t) a (w.reversed a.val)
    · change desiredPort w a (ACT t a) = _
      rw [hact]
      rfl
    · exact isolated_two w (CF t) a b hab hne
  obtain ⟨a1, a2, a3⟩ := one i j hij hsep hi hfi
  obtain ⟨b1, b2, b3⟩ := one j i (Ne.symm hij) (Ne.symm hsep) hj hfj
  exact ⟨a1, b1, a2, b2, a3, b3⟩

/-- While the agents have stayed separated, both are in `init` without failed
access. -/
theorem sep_init_upto (i j : Fin 2) (hij : i ≠ j) (t : ℕ)
    (ht : t ≤ 2 * (w.n + 3 + w.boundSlack) - 4)
    (hsep : ∀ s < t, (CF s).pos i ≠ (CF s).pos j) :
    PH t i = .init ∧ PH t j = .init ∧ (CF t).lastFailed i = false ∧
      (CF t).lastFailed j = false := by
  induction t with
  | zero => exact ⟨phase_zero_init w h schedule arbs i, phase_zero_init w h schedule arbs j, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) (fun s hs => hsep s (by omega))
    obtain ⟨a1, a2, _, _, g1, g2⟩ :=
      sep_init_round w h schedule arbs i j hij t (by omega) (hsep t (by omega)) h1 h2 h3 h4
    exact ⟨a1, a2,
      step_lastFailed_of_granted knownNAlgorithm w (schedule t) (CF t) (ARB t) i g1,
      step_lastFailed_of_granted knownNAlgorithm w (schedule t) (CF t) (ARB t) j g2⟩

theorem caseD_time (n sl t0 t : ℕ) (h1 : t0 + 1 < 2 * (n + 3 + sl) - 4) (h2 : t ≤ n + 2) :
    t0 + 1 + t ≤ 3 * (n + 3 + sl) - 6 := by
  omega

/-- **Case D.** Separated start, same private orientation. -/
theorem caseD_coverage (i j : Fin 2) (hij : i ≠ j) (hsep0 : (CF 0).pos i ≠ (CF 0).pos j)
    (hor : w.reversed i.val = w.reversed j.val) :
    ∀ v, ∃ t ≤ 3 * (w.n + 3 + w.boundSlack) - 6, ∃ k, (CF t).pos k = v := by
  have hreqs : ∀ t < 2 * (w.n + 3 + w.boundSlack) - 4,
      (∀ s ≤ t, (CF s).pos i ≠ (CF s).pos j) →
      desiredPort w i (ACT t i) = some (w.reversed i.val) ∧
      desiredPort w j (ACT t j) = some (w.reversed i.val) ∧
      granted knownNAlgorithm w (CF t) (ARB t) i ∧ granted knownNAlgorithm w (CF t) (ARB t) j := by
    intro t ht hsep
    obtain ⟨h1, h2, h3, h4⟩ := sep_init_upto w h schedule arbs i j hij t ht.le
      (fun s hs => hsep s hs.le)
    obtain ⟨_, _, a3, a4, g1, g2⟩ :=
      sep_init_round w h schedule arbs i j hij t ht (hsep t le_rfl) h1 h2 h3 h4
    refine ⟨?_, ?_, g1, g2⟩
    · rw [a3]
      rfl
    · rw [a4, desiredPort_port0, ← hor]
  generalize hr : w.reversed i.val = r at hreqs
  have hrj : w.reversed j.val = r := by rw [← hor, hr]
  have hmove_ne : ∀ u : Fin (w.n + 3), (if r then u - 1 else u + 1) ≠ u := by
    intro u
    cases r
    · exact fin_add_one_ne u
    · exact fin_sub_one_ne u
  by_cases hall : ∀ t < 2 * (w.n + 3 + w.boundSlack) - 4, (CF t).pos i ≠ (CF t).pos j
  · -- D1 and D3: no shared node before the late threshold
    have hrd := fun t (ht : t < 2 * (w.n + 3 + w.boundSlack) - 4) =>
      hreqs t ht (fun s hs => hall s (by omega))
    have hdi : ∀ t < 2 * (w.n + 3 + w.boundSlack) - 4, (CF (t + 1)).pos i = (CF t).pos i ∨
        (CF (t + 1)).pos i = (if r then (CF t).pos i - 1 else (CF t).pos i + 1) := fun t ht =>
      step_physical_displacement knownNAlgorithm w (schedule t) (CF t) (ARB t) i r (hrd t ht).1
    have hdj : ∀ t < 2 * (w.n + 3 + w.boundSlack) - 4, (CF (t + 1)).pos j = (CF t).pos j ∨
        (CF (t + 1)).pos j = (if r then (CF t).pos j - 1 else (CF t).pos j + 1) := fun t ht =>
      step_physical_displacement knownNAlgorithm w (schedule t) (CF t) (ARB t) j r (hrd t ht).2.1
    have hpg : ∀ t < 2 * (w.n + 3 + w.boundSlack) - 4,
        (CF (t + 1)).pos i = (if r then (CF t).pos i - 1 else (CF t).pos i + 1) ∨
        (CF (t + 1)).pos j = (if r then (CF t).pos j - 1 else (CF t).pos j + 1) := fun t ht =>
      same_round knownNAlgorithm w (schedule t) (CF t) (ARB t) i j r (hrd t ht).1 (hrd t ht).2.1
        (hrd t ht).2.2.1 (hrd t ht).2.2.2 (hall t ht)
    have hc : ∀ v, ∃ s ≤ 2 * (w.n + 3 + w.boundSlack) - 4, (CF s).pos i = v ∨ (CF s).pos j = v := by
      cases r
      · exact same_cover (fun s => (CF s).pos i) (fun s => (CF s).pos j) _ (by omega) hsep0
          (fun s hs => by simpa using hdi s hs) (fun s hs => by simpa using hdj s hs)
          (fun s hs => by simpa using hpg s hs)
      · exact same_cover_minus (fun s => (CF s).pos i) (fun s => (CF s).pos j) _ (by omega) hsep0
          (fun s hs => by simpa using hdi s hs) (fun s hs => by simpa using hdj s hs)
          (fun s hs => by simpa using hpg s hs)
    intro v
    obtain ⟨s, hs, hv⟩ := hc v
    rcases hv with hv | hv
    · exact ⟨s, by omega, i, hv⟩
    · exact ⟨s, by omega, j, hv⟩
  · -- D2: a first shared node before the late threshold
    classical
    push Not at hall
    have htc := Nat.find_spec hall
    have hmin : ∀ s < Nat.find hall, (CF s).pos i ≠ (CF s).pos j := by
      intro s hs heq
      exact Nat.find_min hall hs ⟨by omega, heq⟩
    generalize Nat.find hall = tc at htc hmin
    obtain ⟨htcT, hco⟩ := htc
    obtain ⟨t0, rfl⟩ : ∃ t0, tc = t0 + 1 := by
      rcases Nat.eq_zero_or_pos tc with h0 | h0
      · subst h0
        exact absurd hco hsep0
      · exact ⟨tc - 1, by omega⟩
    obtain ⟨si, sj, sfi, sfj⟩ := sep_init_upto w h schedule arbs i j hij (t0 + 1) (by omega) hmin
    have hr0 := hreqs t0 (by omega) (fun s hs => hmin s (by omega))
    have hdi := step_physical_displacement knownNAlgorithm w (schedule t0) (CF t0) (ARB t0) i r
      hr0.1
    have hdj := step_physical_displacement knownNAlgorithm w (schedule t0) (CF t0) (ARB t0) j r
      hr0.2.1
    change (CF (t0 + 1)).pos i = (CF t0).pos i ∨ (CF (t0 + 1)).pos i = _ at hdi
    change (CF (t0 + 1)).pos j = (CF t0).pos j ∨ (CF (t0 + 1)).pos j = _ at hdj
    have hne0 := hmin t0 (by omega)
    -- exactly one of them moved in the last round
    obtain ⟨X, Y, hXY, hXm, hYs, hcoXY⟩ : ∃ X Y : Fin 2, X ≠ Y ∧
        (CF (t0 + 1)).pos X ≠ (CF t0).pos X ∧ (CF (t0 + 1)).pos Y = (CF t0).pos Y ∧
        (CF (t0 + 1)).pos X = (CF (t0 + 1)).pos Y := by
      rcases hdi with hi' | hi' <;> rcases hdj with hj' | hj'
      · exact absurd (by rw [← hi', ← hj', hco]) hne0
      · exact ⟨j, i, Ne.symm hij, by rw [hj']; exact hmove_ne _, hi', hco.symm⟩
      · exact ⟨i, j, hij, by rw [hi']; exact hmove_ne _, hj', hco⟩
      · exfalso
        apply hne0
        rw [hi', hj'] at hco
        cases r
        · simpa using hco
        · simpa using hco
    have hgr : ∀ k : Fin 2, desiredPort w k (ACT t0 k) = some r ∧
        granted knownNAlgorithm w (CF t0) (ARB t0) k := by
      intro k
      by_cases hk : k = i
      · subst hk
        exact ⟨hr0.1, hr0.2.2.1⟩
      · rw [fin2_other' i j k hij hk]
        exact ⟨hr0.2.1, hr0.2.2.2⟩
    have hrk : ∀ k : Fin 2, w.reversed k.val = r := by
      intro k
      by_cases hk : k = i
      · rw [hk, hr]
      · rw [fin2_other' i j k hij hk, hrj]
    have hinit : ∀ k : Fin 2, PH (t0 + 1) k = .init ∧ (CF (t0 + 1)).lastFailed k = false := by
      intro k
      by_cases hk : k = i
      · subst hk
        exact ⟨si, sfi⟩
      · rw [fin2_other' i j k hij hk]
        exact ⟨sj, sfj⟩
    -- after the round the stayer is blocked on its port, the mover is in the node
    have hpY : (CF (t0 + 1)).port Y = some r :=
      (step_granted_stay knownNAlgorithm w (schedule t0) (CF t0) (ARB t0) Y r (hgr Y).1
        (hgr Y).2 hYs).1
    have hpX : (CF (t0 + 1)).port X = none :=
      (step_granted_move knownNAlgorithm w (schedule t0) (CF t0) (ARB t0) X r (hgr X).1
        (hgr X).2 hXm).1
    -- the next round: `X` catches and bounces, `Y` is caught and goes forward
    obtain ⟨hXph, hXact⟩ := kn_round w h schedule arbs (t0 + 1) (by omega) X
    obtain ⟨hYph, hYact⟩ := kn_round w h schedule arbs (t0 + 1) (by omega) Y
    obtain ⟨_, x2, x3, _, x5⟩ := obs_two w (CF (t0 + 1)) X Y hXY
    obtain ⟨y1, y2, y3, y4, _⟩ := obs_two w (CF (t0 + 1)) Y X (Ne.symm hXY)
    have hqX := rule_init_catch (OBS (t0 + 1) X) (t0 + 1) (observedBlocked (CF (t0 + 1)) X)
      (by rw [x3]; omega) (by rw [x2, hpX]; rfl)
      (by
        rw [Ne, x5, not_not]
        exact ⟨hcoXY.symm, by rw [hpY, localPort_some, hrk X]; simp⟩)
    have hqY := rule_init_caught (OBS (t0 + 1) Y) (t0 + 1) (observedBlocked (CF (t0 + 1)) Y)
      (by rw [y3]; omega) (by rw [y1]; exact (hinit Y).2)
      (by rw [y2, hpY, localPort_some, hrk Y]; simp)
      (by
        rw [Ne, y4, not_not]
        exact ⟨hcoXY, hpX⟩)
    rw [(hinit X).1, hqX] at hXph hXact
    rw [(hinit Y).1, hqY] at hYph hYact
    have hXdes : desiredPort w X (ACT (t0 + 1) X) = some (!r) := by
      rw [hXact, desiredPort_port1, hrk X]
    have hYdes : desiredPort w Y (ACT (t0 + 1) Y) = some r := by
      rw [hYact, desiredPort_port0, hrk Y]
    obtain ⟨hgY, hgX⟩ := opp_granted_dir w (CF (t0 + 1)) (ARB (t0 + 1)) Y X (Ne.symm hXY) r
      hYdes hXdes (Or.inr hpY) (Or.inl hpX)
    have hpY2 := step_port_is_requested_or_none knownNAlgorithm w (schedule (t0 + 1))
      (CF (t0 + 1)) (ARB (t0 + 1)) Y r hYdes
    have hpX2 := step_port_is_requested_or_none knownNAlgorithm w (schedule (t0 + 1))
      (CF (t0 + 1)) (ARB (t0 + 1)) X (!r) hXdes
    have hmt := motion_tail_dir w h schedule arbs Y X (Ne.symm hXY) r (t0 + 1 + 1)
      (Or.inl ⟨hYph, hrk Y⟩) (Or.inr ⟨hXph, by rw [hrk X]; simp⟩) hpY2 hpX2
    have hreqD : ∀ s < w.n + 2, desiredPort w Y (ACT (t0 + 1 + s) Y) = some r ∧
        desiredPort w X (ACT (t0 + 1 + s) X) = some (!r) ∧
        granted knownNAlgorithm w (CF (t0 + 1 + s)) (ARB (t0 + 1 + s)) Y ∧
        granted knownNAlgorithm w (CF (t0 + 1 + s)) (ARB (t0 + 1 + s)) X := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · subst hs0
        exact ⟨hYdes, hXdes, hgY, hgX⟩
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hlt : t0 + 1 + 1 + s' < 3 * (w.n + 3 + w.boundSlack) - 6 := by
          clear hmt hdi hdj hco hcoXY hXm hYs hne0
          omega
        have := hmt s' hlt
        rw [show t0 + 1 + 1 + s' = t0 + 1 + (s' + 1) by omega] at this
        exact this
    have h0D : (CF (t0 + 1)).pos Y = if r then (CF (t0 + 1)).pos X - ((0 : ℕ) : Fin (w.n + 3))
        else (CF (t0 + 1)).pos X + ((0 : ℕ) : Fin (w.n + 3)) := by
      rw [hcoXY]
      cases r <;> simp
    have hc := tail_apart_dir w h schedule arbs Y X r (t0 + 1) (w.n + 2) 0 (by omega) (by omega)
      h0D hreqD
    intro v
    obtain ⟨t, ht, k, hk⟩ := hc v
    exact ⟨t0 + 1 + t, caseD_time w.n w.boundSlack t0 t htcT ht, k, hk⟩

end Cases

end MobilityMatters.Assemble.DynamicRing
