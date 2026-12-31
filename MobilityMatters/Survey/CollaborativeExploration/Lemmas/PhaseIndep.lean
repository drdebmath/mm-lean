module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseSched
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseInv
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.RunTransport

@[expose] public section

/-!
# The start of phase `t` depends only on the history `L(≤ t)` (hub task #3024, P4d-indep)

Contract #1180, ruling (c) (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18). For two width-`w` instances
`I`, `J` with the same history `I.hist t = J.hist t` and good tree instances `E I`, `E J` of a family
that agrees at settled nodes (`TreeEmbed.AgreeFamily`), the phase adversary's runs of the same
program, each with its own cut-off, put the robots on the same nodes at the start of phase `t`
(when both reach it within their cut-off). Before that round every round is a phase round of a
phase `< t`, which reads only the layers `L(≤ t)`, and every activated robot stands on a node
settled at time `t` (`PhaseInv.phase_inv`), where the two instances agree (degree, ports, arrival
ports, node label, neighbours); `RunTransport.prefix_transport` (with
`graphAgentSystemG_eq_coCount`) carries the run, by induction on the rounds together with the
schedules. Note: `prefix_transport` asks for a globally injective node map, and
`E J ∘ back (E I)` is injective only on `I.nodes ∩ J.nodes`: a variant with injectivity on the
robots' nodes (proved here as a helper) is the expected route.

The helper route taken: `Corr` relates two configurations robot by robot (both on the node `u` of
`I.nodes ∩ J.nodes`, same light, same state); `look_eq` is the one-round Look of the global system
(injectivity only on the robots' nodes, co-located counts compared through `u`), `step_corr` the
one-round step, `adv_agree` the phase advance below `t`, `settled_of_pick` the settledness of the
activated robot's node, and `core` the induction on the rounds (the two start rounds are equal).

| Lean | content | status |
|---|---|---|
| `Ag`, `Corr` | agreement at a node; corresponding configurations | definition |
| `look_eq`, `step_corr` | one Look, one round carried between the two instances | PROVED |
| `adv_agree`, `settled_of_pick` | phase advance below `t`; the activated robot's node is settled | PROVED |
| `core` | the induction on the rounds | PROVED |
| `phaseStart_indep` | the robots' nodes at the start of phase `t` depend only on `L(≤ t)` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PhaseIndep

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed
open MobilityMatters.Survey.CollaborativeExploration.PhaseSched

/-- `EI`, `EJ` agree at the node `u`. -/
def Ag  {w : ℕ} {I J : Instance} (EI : TreeEmb w I) (EJ : TreeEmb w J) (u : Node) : Prop :=
  EJ.G.degree (EJ.node u) = EI.G.degree (EI.node u) ∧
  EJ.G.rev (EJ.node u) = EI.G.rev (EI.node u) ∧
  EJ.nodeLabel (EJ.node u) = EI.nodeLabel (EI.node u) ∧
  ∀ p : Fin (w + 2), ∃ v, v ∈ I.nodes ∧ v ∈ J.nodes ∧
    EI.G.nbr (EI.node u) p = EI.node v ∧ EJ.G.nbr (EJ.node u) p = EJ.node v

/-- Corresponding configurations. -/
def Corr  {w : ℕ} {I J : Instance} (EI : TreeEmb w I) (EJ : TreeEmb w J) (k : ℕ) (hk : 1 ≤ k) {al : GraphAgentAlgorithm}
    (cI : Conf al (EI.inst k hk)) (cJ : Conf al (EJ.inst k hk)) : Prop :=
  ∀ i, ∃ u ∈ I.nodes, u ∈ J.nodes ∧ (cI i).1.1 = EI.node u ∧ (cJ i).1.1 = EJ.node u ∧
    (cJ i).1.2 = (cI i).1.2 ∧ (cJ i).2 = (cI i).2

/-- One-round Look agrees across the two instances: if robot `i` stands on the node `u` of `I.nodes` and the embeddings agree at `u` (`Ag`), then the global system's Look in `EJ.inst` equals the one in `EI.inst`. Needs injectivity only on the robots' nodes, so co-located counts are compared through the common node. Used by `step_corr`. -/
theorem look_eq  {w : ℕ} {I J : Instance} (EI : TreeEmb w I) (EJ : TreeEmb w J) (k : ℕ) (hk : 1 ≤ k)
    (al : GraphAgentAlgorithm)
    (hinjI : ∀ u ∈ I.nodes, ∀ v ∈ I.nodes, EI.node u = EI.node v → u = v)
    (hinjJ : ∀ u ∈ J.nodes, ∀ v ∈ J.nodes, EJ.node u = EJ.node v → u = v)
    (cI : Conf al (EI.inst k hk)) (cJ : Conf al (EJ.inst k hk)) (hc : Corr EI EJ k hk cI cJ)
    (i : Fin al.program.agents) (u : Node) (hu : u ∈ I.nodes) (hci : (cI i).1.1 = EI.node u)
    (hag : Ag EI EJ u) :
    (graphAgentSystemG true (EJ.inst k hk) al.program).look (env0 al (EJ.inst k hk))
        (fun j => (cJ j).1) i =
      (graphAgentSystemG true (EI.inst k hk) al.program).look (env0 al (EI.inst k hk))
        (fun j => (cI j).1) i := by
  obtain ⟨u', hu'I, hu'J, hcI, hcJ, hl, -⟩ := hc i
  have huu : u' = u := hinjI _ hu'I _ hu (hcI.symm.trans hci)
  subst huu
  obtain ⟨hdeg, hrev, hlab, -⟩ := hag
  have hco : ∀ a, (cJ a).1.1 = (cJ i).1.1 ↔ (cI a).1.1 = (cI i).1.1 := by
    intro a
    obtain ⟨ua, haI, haJ, haI', haJ', -, -⟩ := hc a
    rw [haI', haJ', hcI, hcJ]
    constructor
    · intro h; rw [hinjJ _ haJ _ hu'J h]
    · intro h; rw [hinjI _ haI _ hu'I h]
  have hlt : ∀ a, (cJ a).1.2 = (cI a).1.2 := fun a => (hc a).choose_spec.2.2.2.2.1
  simp only [graphAgentSystemG, MobilityMatters.Graphs.AgentsRound.labelledAgentSystemG, cond, env0, TreeEmb.inst]
  rw [hcJ, hcI, hdeg, hrev, hlab, hl]
  congr 1
  · funext a
    split_ifs <;> simp [hlt a]
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hcJ, ← hcI]; exact hco a


/-- One round carried between the two instances: corresponding configurations (`Corr`) stay corresponding after the same activated set `S` moves, provided every activated robot stands on a node where the embeddings agree. Uses `look_eq`; the induction step of `core`. -/
theorem step_corr  {w : ℕ} {I J : Instance} (EI : TreeEmb w I) (EJ : TreeEmb w J) (k : ℕ) (hk : 1 ≤ k)
    (al : GraphAgentAlgorithm)
    (hinjI : ∀ u ∈ I.nodes, ∀ v ∈ I.nodes, EI.node u = EI.node v → u = v)
    (hinjJ : ∀ u ∈ J.nodes, ∀ v ∈ J.nodes, EJ.node u = EJ.node v → u = v)
    (S : Set (Fin al.program.agents))
    (cI : Conf al (EI.inst k hk)) (cJ : Conf al (EJ.inst k hk)) (hc : Corr EI EJ k hk cI cJ)
    (hS : ∀ i ∈ S, ∀ u ∈ I.nodes, (cI i).1.1 = EI.node u → Ag EI EJ u) :
    Corr EI EJ k hk (gstep al (EI.inst k hk) S cI) (gstep al (EJ.inst k hk) S cJ) := by
  intro i
  obtain ⟨u, huI, huJ, hcI, hcJ, hl, hs⟩ := hc i
  by_cases hi : i ∈ S
  · have hag := hS i hi u huI hcI
    have hlook := look_eq EI EJ k hk al hinjI hinjJ cI cJ hc i u huI hcI hag
    obtain ⟨hdeg, -, -, hnbr⟩ := hag
    simp only [gstep, Common.step, hi, ↓reduceIte]
    rw [hlook, hs]
    have hcomp : (al.program.toAlgorithmG (EJ.inst k hk) true).compute (cI i).2
        ((graphAgentSystemG true (EI.inst k hk) al.program).look (env0 al (EI.inst k hk))
          (fun j => (cI j).1) i) =
        (al.program.toAlgorithmG (EI.inst k hk) true).compute (cI i).2
        ((graphAgentSystemG true (EI.inst k hk) al.program).look (env0 al (EI.inst k hk))
          (fun j => (cI j).1) i) := rfl
    rw [hcomp]
    generalize (al.program.toAlgorithmG (EI.inst k hk) true).compute _ _ = o
    obtain ⟨s', l', a⟩ := o
    cases a with
    | stay =>
      exact ⟨u, huI, huJ, hcI, hcJ, rfl, rfl⟩
    | terminate =>
      exact ⟨u, huI, huJ, hcI, hcJ, rfl, rfl⟩
    | leave p =>
      show ∃ v ∈ I.nodes, v ∈ J.nodes ∧
        (if p.val < EI.G.degree (cI i).1.1 then EI.G.nbr (cI i).1.1 p else (cI i).1.1) = EI.node v ∧
        (if p.val < EJ.G.degree (cJ i).1.1 then EJ.G.nbr (cJ i).1.1 p else (cJ i).1.1) = EJ.node v ∧
        _
      rw [hcI, hcJ, hdeg]
      by_cases hp : p.val < EI.G.degree (EI.node u)
      · obtain ⟨v, hvI, hvJ, h1, h2⟩ := hnbr p
        rw [if_pos hp, if_pos hp]
        exact ⟨v, hvI, hvJ, h1, h2, rfl, rfl⟩
      · rw [if_neg hp, if_neg hp]
        exact ⟨u, huI, huJ, rfl, rfl, rfl, rfl⟩
  · have h0I : gstep al (EI.inst k hk) S cI i = cI i :=
      Common.step_inactive (graphAgentSystemG true (EI.inst k hk) al.program)
        (al.program.toAlgorithmG (EI.inst k hk) true) _ (env0 al (EI.inst k hk)) cI hi
    have h0J : gstep al (EJ.inst k hk) S cJ i = cJ i :=
      Common.step_inactive (graphAgentSystemG true (EJ.inst k hk) al.program)
        (al.program.toAlgorithmG (EJ.inst k hk) true) _ (env0 al (EJ.inst k hk)) cJ hi
    rw [h0I, h0J]
    exact ⟨u, huI, huJ, hcI, hcJ, hl, hs⟩

/-- The phase advance below `t` is the same in `I` and `J`: if the layers agree up to `t` and `advance I P q < t`, then `advance J P q = advance I P q`. Used in `core` to show both runs are in the same phase. -/
theorem adv_agree {I J : Instance} {ι : Type*} (t : ℕ) (htI : t ≤ I.len) (htJ : t ≤ J.len)
    (hL : ∀ s ≤ t, I.layer s = J.layer s) (P : ι → Node) (q : ℕ) (ha : advance I P q < t) :
    advance J P q = advance I P q := by
  have hsI := PhaseInv.advance_spec I P q
  have hsJ := PhaseInv.advance_spec J P q
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    apply PhaseInv.advance_min J P q hlt
    refine ⟨hsI.1, Or.inr ?_⟩
    rcases hsI.2 with h1 | ⟨i, hi⟩
    · omega
    · exact ⟨i, by rw [← hL _ (by omega)]; exact hi⟩
  · by_contra hlt
    rw [not_le] at hlt
    apply PhaseInv.advance_min I P q hlt
    refine ⟨hsJ.1, Or.inr ?_⟩
    rcases hsJ.2 with h1 | ⟨i, hi⟩
    · omega
    · exact ⟨i, by rw [hL _ (by omega)]; exact hi⟩


/-- The node `P i` of a robot activated by the phase schedule (`pick`), in a phase `advance I P q < t`, is settled at time `t`. This lets `core` apply agreement (`Ag`) at the activated robots' nodes. -/
theorem settled_of_pick {ι : Type*} (I : Instance) (t : ℕ) (ht : t ≤ I.len) (P : ι → Node)
    (q : ℕ) (hql : advance I P q < t) (i : ι) (hu : P i ∈ I.nodes)
    (hpre : ∀ ℓ ∈ I.layer (q + 1), ℓ <+: P i → ℓ = P i)
    (hnot : P i ∉ I.layer (advance I P q + 1)) : Settled I t (P i) := by
  have hA : ∀ ℓ ∈ I.layer (advance I P q + 1), ¬ ℓ <+: P i := by
    intro ℓ hℓ hℓu
    have hle : q ≤ advance I P q := (PhaseInv.advance_spec I P q).1
    rcases Nat.eq_or_lt_of_le hle with hqq | hlt
    · rw [← hqq] at hℓ hnot
      have := hpre ℓ hℓ hℓu
      exact hnot (this ▸ hℓ)
    · have hmin := PhaseInv.advance_min I P q (j := advance I P q - 1) (by omega)
      have huq : P i ∈ I.layer (advance I P q) := by
        by_contra hni
        apply hmin
        refine ⟨by omega, Or.inr ⟨i, ?_⟩⟩
        rwa [show advance I P q - 1 + 1 = advance I P q by omega]
      obtain ⟨a, ha, hal⟩ := I.mono (advance I P q) (by omega) ℓ hℓ
      have hau : a = P i := I.isLayer _ (by omega) a ha (P i) huq (hal.trans hℓu)
      rw [hau] at hal
      have := PhaseInv.pfx_antisymm hℓu hal
      exact hnot (this ▸ hℓ)
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hus⟩ := mem_nodes'.mp hu
    by_cases hst : s ≤ t
    · exact ⟨s, hst, hus⟩
    · obtain ⟨ℓ, hℓ, huℓ⟩ := mem_active'.mp hus
      obtain ⟨a, ha, haℓ⟩ := layer_anc I (s := t) (s' := s) (by omega) hs ℓ hℓ
      rcases List.prefix_or_prefix_of_prefix huℓ haℓ with h1 | h1
      · exact ⟨t, le_rfl, mem_active'.mpr ⟨a, ha, h1⟩⟩
      · exfalso
        obtain ⟨b, hb, hba⟩ := layer_anc I (s := advance I P q + 1) (s' := t) (by omega) ht a ha
        exact hA b hb (hba.trans h1)
  · intro ℓ hℓ hℓu
    obtain ⟨b, hb, hbℓ⟩ := layer_anc I (s := advance I P q + 1) (s' := t) (by omega) ht ℓ hℓ
    exact hA b hb (hbℓ.trans hℓu)

theorem core  {w : ℕ} {I J : Instance} (al : GraphAgentAlgorithm) (k : ℕ) (hk : 1 ≤ k) (h : al.program.agents = k)
    (EI : TreeEmb w I) (EJ : TreeEmb w J) (hgI : EI.Good k hk) (hgJ : EJ.Good k hk) (t : ℕ)
    (hag : ∀ u, Settled I t u → Ag EI EJ u) (htI : t ≤ I.len) (htJ : t ≤ J.len)
    (hL : ∀ s ≤ t, I.layer s = J.layer s) (mI mJ : ℕ) (hrI : Reached EI k hk al mI h t)
    (hrJ : Reached EJ k hk al mJ h t) :
    phaseStart EI k hk al mI h t = phaseStart EJ k hk al mJ h t := by
  have hinjI := hgI.2.2.2.1
  have hinjJ := hgJ.2.2.2.1
  have hbI : ∀ u ∈ I.nodes, back EI (EI.node u) = u := fun u hu => PhaseInv.back_node EI hinjI hu
  have hbJ : ∀ u ∈ J.nodes, back EJ (EJ.node u) = u := fun u hu => PhaseInv.back_node EJ hinjJ hu
  have hpos : ∀ (cI : Conf al (EI.inst k hk)) (cJ : Conf al (EJ.inst k hk)),
      Corr EI EJ k hk cI cJ → posN EI k hk cI = posN EJ k hk cJ := by
    intro cI cJ hc
    funext i
    obtain ⟨u, huI, huJ, h1, h2, -⟩ := hc i
    show back EI _ = back EJ _
    rw [h1, h2, hbI u huI, hbJ u huJ]
  have hspI := startRound_spec EI k hk al mI h hrI
  have hspJ := startRound_spec EJ k hk al mJ h hrJ
  show (fun i => posN EI k hk (phaseSeq EI k hk al mI h (startRound EI k hk al mI h t)).1
      (Fin.cast h.symm i)) =
    (fun i => posN EJ k hk (phaseSeq EJ k hk al mJ h (startRound EJ k hk al mJ h t)).1
      (Fin.cast h.symm i))
  generalize startRound EI k hk al mI h t = nI at hspI ⊢
  generalize startRound EJ k hk al mJ h t = nJ at hspJ ⊢
  have key : ∀ r, r ≤ nI → r ≤ nJ →
      Corr EI EJ k hk (phaseSeq EI k hk al mI h r).1 (phaseSeq EJ k hk al mJ h r).1 ∧
        (phaseSeq EI k hk al mI h r).2 = (phaseSeq EJ k hk al mJ h r).2 := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact ⟨fun _ => ⟨[], root_mem I, root_mem J, rfl, rfl, rfl, rfl⟩, rfl⟩
    | succ r ih =>
      intro h1 h2
      obtain ⟨hc, hq⟩ := ih (by omega) (by omega)
      have hp := hpos _ _ hc
      have hltI : phaseAt EI k hk al mI h r < t := hspI.2.2 r (by omega)
      have hltJ : phaseAt EJ k hk al mJ h r < t := hspJ.2.2 r (by omega)
      have hph : phaseAt EJ k hk al mJ h r = phaseAt EI k hk al mI h r := by
        show advance J (posN EJ k hk (phaseSeq EJ k hk al mJ h r).1) (phaseSeq EJ k hk al mJ h r).2 =
          advance I (posN EI k hk (phaseSeq EI k hk al mI h r).1) (phaseSeq EI k hk al mI h r).2
        rw [← hp, ← hq]
        exact adv_agree t htI htJ hL _ _ hltI
      have hsI : (phaseRun EI k hk al mI h).sched r =
          pick (I.layer (phaseAt EI k hk al mI h r + 1)) (posN EI k hk (phaseSeq EI k hk al mI h r).1) := by
        have := hspI.1
        rw [phaseRun_sched]
        split_ifs with hcnd
        · exfalso; omega
        · rfl
      have hsJ : (phaseRun EJ k hk al mJ h).sched r =
          pick (J.layer (phaseAt EJ k hk al mJ h r + 1)) (posN EJ k hk (phaseSeq EJ k hk al mJ h r).1) := by
        have := hspJ.1
        rw [phaseRun_sched]
        split_ifs with hcnd
        · exfalso; omega
        · rfl
      have hS : (phaseRun EJ k hk al mJ h).sched r = (phaseRun EI k hk al mI h).sched r := by
        rw [hsI, hsJ, hph, ← hp, hL _ (by omega)]
      rw [phaseSeq_succ, phaseSeq_succ]
      refine ⟨?_, hph.symm⟩
      rw [hS]
      apply step_corr EI EJ k hk al hinjI hinjJ _ _ _ hc
      intro i hi u hu hcu
      apply hag
      rw [hsI] at hi
      obtain ⟨u0, hu0, hc0, hpre⟩ := PhaseInv.phase_inv al w k hk I EI hgI mI h r
        (fun r' hr' => ⟨by have := hspI.1; omega, by have := hspI.2.2 r' (by omega); omega⟩) i
      have hu0u : u0 = u := hinjI _ hu0 _ hu (hc0.symm.trans hcu)
      subst hu0u
      have hP : posN EI k hk (phaseSeq EI k hk al mI h r).1 i = u0 := by
        show back EI _ = _
        rw [hc0, hbI u0 hu0]
      rw [← hP] at hpre hu0 ⊢
      exact settled_of_pick I t htI _ _ hltI i hu0 hpre (PhaseInv.pick_not_mem hi)
  have hn : nI = nJ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨hc, hq⟩ := key nI le_rfl hlt.le
      have hltJ := hspJ.2.2 nI hlt
      have hph : phaseAt EI k hk al mI h nI = phaseAt EJ k hk al mJ h nI := by
        show advance I (posN EI k hk (phaseSeq EI k hk al mI h nI).1) (phaseSeq EI k hk al mI h nI).2 =
          advance J (posN EJ k hk (phaseSeq EJ k hk al mJ h nI).1) (phaseSeq EJ k hk al mJ h nI).2
        rw [hpos _ _ hc, hq]
        exact adv_agree t htJ htI (fun s hs => (hL s hs).symm) _ _ hltJ
      have := hspI.2.1
      omega
    · obtain ⟨hc, hq⟩ := key nJ hlt.le le_rfl
      have hltI := hspI.2.2 nJ hlt
      have hph : phaseAt EJ k hk al mJ h nJ = phaseAt EI k hk al mI h nJ := by
        show advance J (posN EJ k hk (phaseSeq EJ k hk al mJ h nJ).1) (phaseSeq EJ k hk al mJ h nJ).2 =
          advance I (posN EI k hk (phaseSeq EI k hk al mI h nJ).1) (phaseSeq EI k hk al mI h nJ).2
        rw [← hpos _ _ hc, ← hq]
        exact adv_agree t htI htJ hL _ _ hltI
      have := hspJ.2.1
      omega
  subst hn
  obtain ⟨hc, -⟩ := key nI le_rfl le_rfl
  rw [hpos _ _ hc]

/-- **Indistinguishability** (ruling (c)): the start of phase `t` depends only on `L(≤ t)`. -/
theorem phaseStart_indep (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k)
    (h : al.program.agents = k) (E : ∀ I : Instance, I.WidthLe w → TreeEmb w I)
    (hgood : ∀ I hI, (E I hI).Good k hk) (hagree : AgreeFamily w E) (I J : Instance)
    (hI : I.WidthLe w) (hJ : J.WidthLe w) (t : ℕ) (htI : t ≤ I.len) (htJ : t ≤ J.len)
    (hh : I.hist t = J.hist t) (mI mJ : ℕ) (hrI : Reached (E I hI) k hk al mI h t)
    (hrJ : Reached (E J hJ) k hk al mJ h t) :
    phaseStart (E I hI) k hk al mI h t = phaseStart (E J hJ) k hk al mJ h t :=
  core al k hk h (E I hI) (E J hJ) (hgood I hI) (hgood J hJ) t
    (fun u hu => hagree I J hI hJ t htI htJ hh u hu) htI htJ (hist_layer hh) mI mJ hrI hrJ

end MobilityMatters.Survey.CollaborativeExploration.PhaseIndep
