module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: a closed fragment of the root is every agent (subtask of hub task 3175)

An agent stamped with the root's id descends to a root of that id along `GvStamp`; that root's id is its label, so it is the root (labels distinct), and closure under stamped children puts the agent in the set; closure under neighbours and connectivity of `H` give every node, and the start is a bijection.

| source | Lean name | status |
|---|---|---|
| H connected, ids are labels | `gvSucc_all` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- What an admitted instance gives here: a connected graph, an injective start, `k = n` and
distinct labels. -/
theorem gvSuccAll_adm {w : GraphAgentInstance} (hw : Admitted w) :
    w.H.Connected ∧ Function.Injective w.start ∧ w.team = w.n ∧
      Function.Injective w.labels := by
  obtain ⟨⟨-, hlab, -, -, hinit, htop, -⟩, hteam⟩ := hw
  exact ⟨htop, hinit, hteam, hlab⟩

/-- A set of stamped agents of the root's id, closed under stamped children and under neighbours, is every agent. -/
theorem gvSucc_all (hS : GvStamp) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ)
    (hL : 0 < L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B) (r : Fin w.team)
    (hr : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fst = ph + 1)
    (hrp : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).par = none)
    (U : Finset (Fin w.team)) (hrU : r ∈ U)
    (hU : ∀ i ∈ U, (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fid =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fid)
    (hcl : ∀ i j, j ∈ U → (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 →
      GvPar w L B (ph * gvPhi B + gvE3 L B) i j → i ∈ U)
    (hnb : ∀ i ∈ U, ∀ (p : Fin w.D) (j : Fin w.team), p.val < w.G.degree (w.start i) →
      w.G.nbr (w.start i) p = w.start j →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fid =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fid) :
    U = Finset.univ := by
  obtain ⟨hc, hinj, hteam, hlab⟩ := gvSuccAll_adm hw
  have hE : gvE3 L B < gvPhi B := by
    have h := hfit
    simp only [gvFit, gvE5, gvE4] at h
    omega
  have hpos : 0 < gvPhi B := by omega
  have hdiv : (ph * gvPhi B + gvE3 L B) / gvPhi B = ph := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hE, Nat.zero_add]
  have hmod : (ph * gvPhi B + gvE3 L B) % gvPhi B = gvE3 L B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hE]
  have hS' := fun (i : Fin w.team)
      (hi : (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1) =>
    hS w hw L B hL hfit (ph * gvPhi B + gvE3 L B) i (by rw [hdiv]; exact hph)
      (by rw [hmod]; simp only [gvE5, gvE4]; omega) (by rw [hdiv]; exact hi)
  have hroot : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fid = w.labels r := by
    rcases (hS' r hr).2 with ⟨-, h, -⟩ | ⟨p, j, hp, -⟩
    · exact h
    · rw [hrp] at hp
      cases hp
  -- (1) every agent stamped `ph + 1` with the root's id is in `U`
  have hdesc : ∀ d (j : Fin w.team), (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fst = ph + 1 →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) j).fid =
        (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fid →
      (gvSt w L B (ph * gvPhi B + gvE3 L B) j).dep = d → j ∈ U := by
    intro d
    induction d with
    | zero =>
      intro j hj hf hd
      rcases (hS' j hj).2 with ⟨-, h, -⟩ | ⟨p, j', -, -, -, -, -, hdep⟩
      · have : j = r := hlab (h.symm.trans (hf.trans hroot))
        rw [this]
        exact hrU
      · omega
    | succ d ih =>
      intro j hj hf hd
      rcases (hS' j hj).2 with ⟨-, h, -⟩ | ⟨p, j', hp, hpd, hnbr, hj', hf', hdep⟩
      · have : j = r := hlab (h.symm.trans (hf.trans hroot))
        rw [this]
        exact hrU
      · rw [hdiv] at hj'
        have hj'U : j' ∈ U := ih j' hj' (hf'.trans hf) (by omega)
        exact hcl j j' hj'U hj ⟨p, hp, hpd, hnbr⟩
  -- (2) closure along the edges of `H`, connectivity and the bijective start
  have hbij : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_fin, hteam]⟩
  have hstep : ∀ u v, w.H.Adj u v → (∃ i ∈ U, w.start i = u) → ∃ i ∈ U, w.start i = v := by
    rintro u v hadj ⟨i, hi, rfl⟩
    obtain ⟨p, hp, hn⟩ := (w.compat _ _).1 hadj
    obtain ⟨j, rfl⟩ := hbij.2 v
    obtain ⟨h1, h2⟩ := hnb i hi p j hp hn
    exact ⟨j, hdesc _ j h1 (h2.trans (hU i hi).2) rfl, rfl⟩
  have key : ∀ {a b : Fin w.n} (q : w.H.Walk a b),
      (∃ i ∈ U, w.start i = a) → ∃ i ∈ U, w.start i = b := by
    intro a b q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun ha => ih (hstep _ _ h ha)
  refine Finset.eq_univ_iff_forall.2 fun i => ?_
  obtain ⟨q⟩ := hc.preconnected (w.start r) (w.start i)
  obtain ⟨j, hj, he⟩ := key q ⟨r, hrU, rfl⟩
  rw [hinj he] at hj
  exact hj

end MobilityMatters.Survey.BfsAgents.DispersedAbs
