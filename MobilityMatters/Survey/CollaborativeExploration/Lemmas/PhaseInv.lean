module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseSched

@[expose] public section

/-!
# The invariant of the phase adversary (hub task #3024, P4d-inv)

Contract #1180, rulings (a)-(c) (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18). In the run of the phase
adversary (`PhaseSched.phaseSeq`) on a good tree instance (`TreeEmb.Good`), as long as every earlier
round was a phase round (before the cut-off `m`, phase `< len`), every robot stands on `E.node u` for a
node `u` of `I`, and no node of `L(q + 1)` is a strict prefix of `u`, `q` the phase state of the
round. In particular no robot is on the sentinel (`Good`: `E.node u ≠ E.sentinel`).

| Lean | content | status |
|---|---|---|
| `phase_inv` | the robots stay in `I`, never strictly below `L(q + 1)` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PhaseInv

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed
open MobilityMatters.Survey.CollaborativeExploration.PhaseSched

/-! ## Helpers -/

/-- `Nat.find_spec` for any decidability instance. -/
theorem find_spec_any {p : ℕ → Prop} (inst : DecidablePred p) (H : ∃ n, p n) :
    p (@Nat.find p inst H) :=
  Nat.find_spec H

/-- `Nat.find_min` for any decidability instance. -/
theorem find_min_any {p : ℕ → Prop} (inst : DecidablePred p) (H : ∃ n, p n) {j : ℕ}
    (hj : j < @Nat.find p inst H) : ¬ p j :=
  Nat.find_min H hj

/-- Specification of `advance`: the phase state `advance I P q` is at least `q`, and either it has reached the length `I.len` of the layered tree or some robot position `P i` lies outside the layer `L(advance I P q + 1)`. Used in `inv_core` to show the phase state never decreases. -/
theorem advance_spec (I : Instance) {ι : Type*} (P : ι → Node) (q : ℕ) :
    q ≤ advance I P q ∧ (I.len ≤ advance I P q ∨ ∃ i, P i ∉ I.layer (advance I P q + 1)) := by
  unfold advance
  exact find_spec_any (p := fun q' => q ≤ q' ∧ (I.len ≤ q' ∨ ∃ i, P i ∉ I.layer (q' + 1))) _
    (advance_exists I P q)

/-- Minimality of `advance`: no `j` with `q ≤ j < advance I P q` satisfies the stopping condition (`I.len ≤ j` or some `P i ∉ L(j + 1)`). Used in `inv_core` to show that all robots lie in the layer `L(q')` when the phase state jumps from `q` to `q' > q`. -/
theorem advance_min (I : Instance) {ι : Type*} (P : ι → Node) (q : ℕ) {j : ℕ}
    (hj : j < advance I P q) : ¬ (q ≤ j ∧ (I.len ≤ j ∨ ∃ i, P i ∉ I.layer (j + 1))) := by
  unfold advance at hj
  exact find_min_any _ _ hj

/-- `back` inverts the embedding on `I`: if `E.node` is injective on the nodes of `I`, then `back E (E.node u) = u` for every node `u` of `I`. Used in `inv_core` to identify the tree position `posN` of a robot standing on `E.node u` with `u`. -/
theorem back_node {w : ℕ} {I : Instance} (E : TreeEmb w I)
    (hinj : ∀ u ∈ I.nodes, ∀ v ∈ I.nodes, E.node u = E.node v → u = v) {u : Node}
    (hu : u ∈ I.nodes) : back E (E.node u) = u := by
  have hex : ∃ u' ∈ I.nodes, E.node u' = E.node u := ⟨u, hu, rfl⟩
  unfold back
  split_ifs
  exact hinj _ hex.choose_spec.1 _ hu hex.choose_spec.2

/-- Any robot selected by `pick L P` stands outside `L`, i.e. `P i ∉ L`. Used in `inv_core` to show the activated robot is not at or below a node of the layer `L(q' + 1)`. -/
theorem pick_not_mem {L : Finset Node} {n : ℕ} {P : Fin n → Node} {i : Fin n}
    (hi : i ∈ pick L P) : P i ∉ L := by
  unfold pick at hi
  split_ifs at hi with hne
  · rw [Set.mem_singleton_iff] at hi
    have hm := Finset.min'_mem _ hne
    rw [← hi] at hm
    simp only [Finset.mem_filter] at hm
    exact hm.2
  · exact absurd hi (Set.notMem_empty _)

/-- Antisymmetry of the prefix order on nodes (lists): if `a` is a prefix of `b` and `b` is a prefix of `a`, then `a = b`. Used in `inv_core` to conclude a layer node equals `u` when it is both a prefix and an extension of `u`. -/
theorem pfx_antisymm {a b : Node} (h1 : a <+: b) (h2 : b <+: a) : a = b := by
  obtain ⟨t, rfl⟩ := h1
  have h3 := h2.length_le
  rw [List.length_append] at h3
  have h4 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [h4, List.append_nil]

/-- A move of the global system: stay where it is, or go through a port. -/
theorem gmove (al : GraphAgentAlgorithm) (x : GraphAgentInstance)
    (env : (graphAgentSystemG true x al.program).Adv)
    (c : Fin al.program.agents →
      (graphAgentSystemG true x al.program).Pos × (graphAgentSystemG true x al.program).Light)
    (i : Fin al.program.agents) (a : (graphAgentSystemG true x al.program).Act) :
    (graphAgentSystemG true x al.program).move env c i a = (c i).1 ∨
      ∃ p : Fin x.D, (graphAgentSystemG true x al.program).move env c i a = x.G.nbr (c i).1 p := by
  cases a with
  | stay => exact Or.inl rfl
  | leave p =>
    by_cases hp : p.val < x.G.degree (c i).1
    · exact Or.inr ⟨p, if_pos hp⟩
    · exact Or.inl (if_neg hp)
  | terminate => exact Or.inl rfl

/-- An activated robot stays or goes through a port. -/
theorem gstep_pos {w : ℕ} {I : Instance} (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k)
    (al : GraphAgentAlgorithm) (S : Set (Fin al.program.agents)) (c : Conf al (E.inst k hk))
    (i : Fin al.program.agents) (hi : i ∈ S) :
    (gstep al (E.inst k hk) S c i).1.1 = (c i).1.1 ∨
      ∃ p : Fin (w + 2), (gstep al (E.inst k hk) S c i).1.1 = E.G.nbr (c i).1.1 p := by
  have h1 : (gstep al (E.inst k hk) S c i).1.1 = _ :=
    Common.step_active_position (graphAgentSystemG true (E.inst k hk) al.program)
      (al.program.toAlgorithmG (E.inst k hk) true) S (env0 al (E.inst k hk)) c hi
  rcases gmove al (E.inst k hk) (env0 al (E.inst k hk)) (fun j => (c j).1) i
      ((al.program.toAlgorithmG (E.inst k hk) true).compute (c i).2
        ((graphAgentSystemG true (E.inst k hk) al.program).look (env0 al (E.inst k hk))
          (fun j => (c j).1) i)).2.2 with h2 | ⟨p, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inr ⟨p, h1.trans h2⟩

/-- **One phase round** keeps the invariant (phase state `q` before, `q'` after). -/
theorem inv_core (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (c : Conf al (E.inst k hk)) (q q' : ℕ)
    (hadv : q' = advance I (posN E k hk c) q) (hql : q' < I.len)
    (ih : ∀ j, ∃ u ∈ I.nodes, (c j).1.1 = E.node u ∧ ∀ ℓ ∈ I.layer (q + 1), ℓ <+: u → ℓ = u)
    (i : Fin al.program.agents) :
    ∃ u ∈ I.nodes, (gstep al (E.inst k hk) (pick (I.layer (q' + 1)) (posN E k hk c)) c i).1.1 =
      E.node u ∧ ∀ ℓ ∈ I.layer (q' + 1), ℓ <+: u → ℓ = u := by
  obtain ⟨-, -, -, hinj, -, -, hinv, ustar, hustar, hnbr⟩ := hE
  have hpos : ∀ j u, u ∈ I.nodes → (c j).1.1 = E.node u → posN E k hk c j = u := by
    intro j u hu hj
    show back E (c j).1.1 = u
    rw [hj]
    exact back_node E hinj hu
  -- (A) every robot keeps the property at the new phase `q'`
  have hA : ∀ j, ∃ u ∈ I.nodes, (c j).1.1 = E.node u ∧ posN E k hk c j = u ∧
      ∀ ℓ ∈ I.layer (q' + 1), ℓ <+: u → ℓ = u := by
    intro j
    obtain ⟨u, hu, hj, hpre⟩ := ih j
    refine ⟨u, hu, hj, hpos j u hu hj, ?_⟩
    have hle : q ≤ q' := by rw [hadv]; exact (advance_spec I (posN E k hk c) q).1
    rcases Nat.eq_or_lt_of_le hle with hqq | hlt
    · rw [← hqq]; exact hpre
    · have hmin := advance_min I (posN E k hk c) q (j := q' - 1) (by rw [← hadv]; omega)
      have hall : ∀ i', posN E k hk c i' ∈ I.layer q' := by
        intro i'
        by_contra hni
        apply hmin
        refine ⟨by omega, Or.inr ⟨i', ?_⟩⟩
        rwa [show q' - 1 + 1 = q' by omega]
      have huq : u ∈ I.layer q' := by rw [← hpos j u hu hj]; exact hall j
      intro ℓ hℓ hℓu
      obtain ⟨a, ha, hal⟩ := I.mono q' hql ℓ hℓ
      have hau : a = u := I.isLayer q' hql.le a ha u huq (hal.trans hℓu)
      rw [hau] at hal
      exact pfx_antisymm hℓu hal
  obtain ⟨u, hu, hcu, hpu, hA'⟩ := hA i
  by_cases hi : i ∈ pick (I.layer (q' + 1)) (posN E k hk c)
  · -- (B) the activated robot is not at or below a node of `L(q' + 1)`
    have hnot : ∀ ℓ ∈ I.layer (q' + 1), ¬ ℓ <+: u := by
      intro ℓ hℓ hℓu
      have hlu := hA' ℓ hℓ hℓu
      exact pick_not_mem hi (by rw [hpu, ← hlu]; exact hℓ)
    rcases gstep_pos E k hk al _ c i hi with hst | ⟨p, hst⟩
    · exact ⟨u, hu, hst.trans hcu, hA'⟩
    · rw [hcu] at hst
      by_cases hdeg : E.G.degree (E.node u) ≤ p.val
      · exact ⟨u, hu, hst.trans (hinv _ p hdeg), hA'⟩
      · rcases hnbr u hu p (Nat.lt_of_not_le hdeg) with ⟨-, hus⟩ | ⟨v, hv, hnv, hadj⟩
        · exfalso
          obtain ⟨a, ha, hau⟩ :=
            layer_anc I (s := q' + 1) (s' := I.len) (by omega) le_rfl ustar hustar
          exact hnot a ha (by rw [hus]; exact hau)
        · refine ⟨v, hv, hst.trans hnv, ?_⟩
          intro ℓ hℓ hℓv
          have hadj' : (∃ p : ℕ, v = u ++ [p]) ∨ ∃ p : ℕ, u = v ++ [p] := hadj
          rcases hadj' with ⟨p', rfl⟩ | ⟨p', rfl⟩
          · rcases List.prefix_concat_iff.mp hℓv with h1 | h1
            · exact h1
            · exact absurd h1 (hnot ℓ hℓ)
          · exact absurd (hℓv.trans (List.prefix_append _ _)) (hnot ℓ hℓ)
  · have h0 : gstep al (E.inst k hk) (pick (I.layer (q' + 1)) (posN E k hk c)) c i = c i :=
      Common.step_inactive (graphAgentSystemG true (E.inst k hk) al.program)
        (al.program.toAlgorithmG (E.inst k hk) true) _ (env0 al (E.inst k hk)) c hi
    exact ⟨u, hu, by rw [h0]; exact hcu, hA'⟩

/-- **The invariant of the phase rounds.** -/
theorem phase_inv (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (m : ℕ) (h : al.program.agents = k) (r : ℕ)
    (hr : ∀ r' < r, r' < m ∧ phaseAt E k hk al m h r' < I.len) (i : Fin al.program.agents) :
    ∃ u ∈ I.nodes, ((phaseSeq E k hk al m h r).1 i).1.1 = E.node u ∧
      ∀ ℓ ∈ I.layer ((phaseSeq E k hk al m h r).2 + 1), ℓ <+: u → ℓ = u := by
  have key : ∀ n, (∀ r' < n, r' < m ∧ phaseAt E k hk al m h r' < I.len) →
      ∀ j : Fin al.program.agents, ∃ u ∈ I.nodes, ((phaseSeq E k hk al m h n).1 j).1.1 = E.node u ∧
        ∀ ℓ ∈ I.layer ((phaseSeq E k hk al m h n).2 + 1), ℓ <+: u → ℓ = u := by
    intro n
    induction n with
    | zero =>
      intro _ j
      refine ⟨[], root_mem I, rfl, ?_⟩
      intro ℓ _ hℓ
      exact List.prefix_nil.mp hℓ
    | succ n ih =>
      intro hn j
      have hnm : n < m := (hn n (Nat.lt_succ_self n)).1
      have hql : phaseAt E k hk al m h n < I.len := (hn n (Nat.lt_succ_self n)).2
      have hS : (phaseRun E k hk al m h).sched n =
          pick (I.layer (phaseAt E k hk al m h n + 1)) (posN E k hk (phaseSeq E k hk al m h n).1) := by
        have hno : ¬ (m ≤ n ∨ I.len ≤ phaseAt E k hk al m h n) := by omega
        rw [phaseRun_sched]
        split_ifs
        rfl
      rw [phaseSeq_succ, hS]
      exact inv_core al w k hk I E hE (phaseSeq E k hk al m h n).1 (phaseSeq E k hk al m h n).2
        (phaseAt E k hk al m h n) rfl hql (ih (fun r' hr' => hn r' (by omega))) j
  exact key r hr i

end MobilityMatters.Survey.CollaborativeExploration.PhaseInv
