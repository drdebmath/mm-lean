module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp

@[expose] public section

/-!
# bfs-agents / dispersed: stage S1 of a gvProg phase stamps every agent (GuessVisitPhaseS1.lean, gvPhase_s1) (piece of hub task 3178)

Proves `gvPhase_s1`: from a good start of an active phase (any number of fragments), at the end of `S1` (offset `T`) every agent is stamped `ph + 1`, keeps its parent port, has `lopen = false`, a root carries its own label at depth `0`, and an agent carries its parent's id at the parent's depth `+ 1`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 2, fragment identity (S1) | `gvPhase_s1` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Offsets inside a phase. -/
theorem ps1_div {Φ ph t : ℕ} (h : t < Φ) : (ph * Φ + t) / Φ = ph ∧ (ph * Φ + t) % Φ = t := by
  have hΦ : 0 < Φ := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΦ, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- The tree stage is shorter than a phase. -/
theorem ps1_T {L B : ℕ} (hfit : gvFit L B) : gvT B < gvPhi B := by
  have h := hfit
  unfold gvFit gvE5 gvE4 gvE3 gvE2 at h
  omega

/-- The basic fields in round `ph * Φ + t`. -/
def Ps1B (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) : Prop :=
  (gvSt w L B (ph * gvPhi B + t) i).ok = false ∧ (gvSt w L B (ph * gvPhi B + t) i).L = L ∧
  (gvSt w L B (ph * gvPhi B + t) i).B = B ∧
  (gvSt w L B (ph * gvPhi B + t) i).clk = ph * gvPhi B + t

/-- In `S1` an active agent visits its parent exactly when it is unstamped. -/
theorem ps1_act (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) (hfit : gvFit L B)
    (hph : ph < gvP B) (ht : t < gvT B) (hl : w.labels i < 2 ^ L) (hb : Ps1B w L B ph t i) :
    gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B (ph * gvPhi B + t) i) =
      if (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1 then none
      else (gvSt w L B (ph * gvPhi B + t) i).par := by
  obtain ⟨hd, hm⟩ := ps1_div (ph := ph) (lt_trans ht (ps1_T hfit))
  obtain ⟨h1, h2, h3, h4⟩ := hb
  unfold gvAct gvOn
  rw [h2, h3, h4, hd, hm]
  simp [hl, h1, hfit, hph, ht]

/-- One round of `S1` is the update `gvS1` with the clock advanced. -/
theorem ps1_step (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) (hfit : gvFit L B)
    (hph : ph < gvP B) (ht : t < gvT B) (hl : w.labels i < 2 ^ L) (hb : Ps1B w L B ph t i) :
    gvSt w L B (ph * gvPhi B + (t + 1)) i =
      { gvS1 (w.G.degree (w.start i)) (w.labels i) (gvSt w L B (ph * gvPhi B + t) i) (ph + 1)
          (vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
          (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i) with
        clk := ph * gvPhi B + t + 1 } := by
  obtain ⟨hd, hm⟩ := ps1_div (ph := ph) (lt_trans ht (ps1_T hfit))
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hon : gvOn (gvSt w L B (ph * gvPhi B + t) i) = true := by
    unfold gvOn; rw [h2, h3, h4, hd]; simp [hfit, hph]
  rw [← Nat.add_assoc, gvStamp_st_succ, ite_eq_left ⟨by rw [h2]; exact hl, h1⟩, ite_eq_left hon]
  unfold gvStage
  rw [h3, h4, hm, hd, ite_eq_left ht]

/-- The other fields of `S1`. -/
theorem ps1_s1_more (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    (gvS1 d l x st me obs).ok = x.ok ∧ (gvS1 d l x st me obs).dst = x.dst ∧
    (gvS1 d l x st me obs).lopen = decide (gvK x.L x.B < d) := by
  unfold gvS1
  rcases hp : x.par with _ | q
  · simp
  · by_cases hf : x.fst = st
    · simp [hf]
    · simp only [hf, ite_false]
      rcases me with _ | m
      · simp
      · rcases hh : gvHostSt x.L obs with _ | h
        · simp
        · by_cases h2 : h.2.fst = st <;> simp [h2]

/-- If the program action of agent `i` at round `k` is `none`, then the agent takes no port in the
run `gvRun`: `vPort` is `none`. Used in `ps1_copy` for a stamped parent that stays home. -/
theorem ps1_vPort_none (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team)
    (ha : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) = none) :
    vPort gvProg w (gvRun w L B k) i = none := by
  have : gvProg.act (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i) = none := ha
  unfold vPort
  rw [this]

/-- If the program action of agent `i` at round `k` is the port number `p.val`, below the degree of
its start node, then `vPort` is `some p`. Used in `ps1_copy` for an agent visiting its parent. -/
theorem ps1_vPort_some (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team) (p : Fin w.D)
    (hp : p.val < w.G.degree (w.start i))
    (ha : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) = some p.val) :
    vPort gvProg w (gvRun w L B k) i = some p := by
  have : gvProg.act (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i) = some p.val := ha
  unfold vPort
  rw [this]
  exact dite_eq_left (⟨p.isLt, hp⟩ : p.val < w.D ∧ p.val < w.G.degree (w.start i))

/-- Only `j` itself stays home at the home of `j`. -/
theorem ps1_home (w : GraphAgentInstance) (hinj : Function.Injective w.start)
    (s : Fin w.team → ℕ) (j j' : Fin w.team) (hloc : vLoc gvProg w s j' = w.start j)
    (harr : vArr gvProg w s j' = none) : j' = j := by
  have hv : vPort gvProg w s j' = none := by
    cases hv : vPort gvProg w s j' with
    | none => rfl
    | some q => simp [vArr, hv] at harr
  apply hinj
  rw [← hloc]
  unfold vLoc
  rw [hv]

/-- A host met at the home of `j` is `j`. -/
theorem ps1_host_of (w : GraphAgentInstance) (hinj : Function.Injective w.start)
    (s : Fin w.team → ℕ) (L : ℕ) (i j : Fin w.team) (p : Fin w.D)
    (hpi : vPort gvProg w s i = some p) (hnb : w.G.nbr (w.start i) p = w.start j)
    (h : ℕ × GvState) (hh : gvHostSt L (vObs gvProg w s i) = some h) :
    h = (w.labels j, gvView (s j)) := by
  obtain ⟨j', hl', ha', rfl⟩ := gvStamp_host w s i L h hh
  have hloc : vLoc gvProg w s i = w.start j := by
    unfold vLoc; rw [hpi]; exact hnb
  rw [ps1_home w hinj s j j' (hl'.trans hloc) ha']

/-- When `j` stays home, the visitor `i` of its home meets it as the host. -/
theorem ps1_host_eq (w : GraphAgentInstance) (hinj : Function.Injective w.start)
    (s : Fin w.team → ℕ) (L : ℕ) (i j : Fin w.team) (p : Fin w.D)
    (hpi : vPort gvProg w s i = some p) (hnb : w.G.nbr (w.start i) p = w.start j)
    (hj : vArr gvProg w s j = none) (hji : j ≠ i) (hlj : w.labels j < 2 ^ L) :
    gvHostSt L (vObs gvProg w s i) = some (w.labels j, gvView (s j)) := by
  have hloci : vLoc gvProg w s i = w.start j := by
    unfold vLoc; rw [hpi]; exact hnb
  have hvj : vPort gvProg w s j = none := by
    cases hv : vPort gvProg w s j with
    | none => rfl
    | some q => simp [vArr, hv] at hj
  have hlocj : vLoc gvProg w s j = w.start j := by
    unfold vLoc; rw [hvj]
  have hmem : (w.labels j, s j) ∈
      ((vObs gvProg w s i).filter fun o => o.2.2 = none).map fun o => (o.1, o.2.1) := by
    rw [Multiset.mem_map]
    refine ⟨(w.labels j, s j, none), ?_, rfl⟩
    rw [Multiset.mem_filter]
    refine ⟨?_, rfl⟩
    unfold vObs
    rw [Multiset.mem_map]
    refine ⟨j, ?_, by rw [hj]⟩
    simp [hji, hlocj, hloci]
  have hall : ∀ a ∈ ((vObs gvProg w s i).filter fun o => o.2.2 = none).map
      (fun o => (o.1, o.2.1)), a = (w.labels j, s j) := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    rw [Multiset.mem_filter] at ho
    obtain ⟨ho, hnone⟩ := ho
    unfold vObs at ho
    rw [Multiset.mem_map] at ho
    obtain ⟨j', hj', rfl⟩ := ho
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    rw [ps1_home w hinj s j j' (hj'.2.trans hloci) hnone]
  have hhost : gvHost (vObs gvProg w s i) = some (w.labels j, s j) := by
    unfold gvHost
    generalize ((vObs gvProg w s i).filter fun o => o.2.2 = none).map
      (fun o => (o.1, o.2.1)) = M at hmem hall
    cases hl : M.toList with
    | nil => rw [← Multiset.mem_toList, hl] at hmem; simp at hmem
    | cons a as =>
      have ha : a ∈ M := by rw [← Multiset.mem_toList, hl]; simp
      simp [hall a ha]
  unfold gvHostSt
  rw [hhost]
  simp [hlj]

/-- An unstamped non-root agent meeting a stamped host copies it. -/
theorem ps1_s1_copy (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (hp : x.par ≠ none) (hf : x.fst ≠ st) (hme : me ≠ none)
    (lab : ℕ) (y : GvState) (hh : gvHostSt x.L obs = some (lab, y)) (hy : y.fst = st) :
    (gvS1 d l x st me obs).fst = st ∧ (gvS1 d l x st me obs).fid = y.fid ∧
      (gvS1 d l x st me obs).dep = y.dep + 1 := by
  unfold gvS1
  rcases hq : x.par with _ | q
  · exact absurd hq hp
  · simp only [hf, ite_false]
    rcases me with _ | m
    · exact absurd rfl hme
    · simp only [hh]
      simp [hy]

/-- An unstamped agent visiting its parent `j`: it keeps its fields or copies `j`'s, and it
copies them when `j` is stamped. -/
theorem ps1_copy (w : GraphAgentInstance) (hinj : Function.Injective w.start) (L B ph t : ℕ)
    (hfits : Fits w L) (hfit : gvFit L B) (hph : ph < gvP B) (ht : t < gvT B)
    (i j : Fin w.team) (hbi : Ps1B w L B ph t i) (hbj : Ps1B w L B ph t j) (p : Fin w.D)
    (hpar : (gvSt w L B (ph * gvPhi B + t) i).par = some p.val)
    (hpd : p.val < w.G.degree (w.start i)) (hnb : w.G.nbr (w.start i) p = w.start j)
    (hnf : (gvSt w L B (ph * gvPhi B + t) i).fst ≠ ph + 1) :
    (((gvSt w L B (ph * gvPhi B + (t + 1)) i).fid = (gvSt w L B (ph * gvPhi B + t) i).fid ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) i).fst = (gvSt w L B (ph * gvPhi B + t) i).fst ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) i).dep = (gvSt w L B (ph * gvPhi B + t) i).dep) ∨
      ((gvSt w L B (ph * gvPhi B + (t + 1)) i).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) i).fid = (gvSt w L B (ph * gvPhi B + t) j).fid ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) i).dep =
          (gvSt w L B (ph * gvPhi B + t) j).dep + 1 ∧
        (gvSt w L B (ph * gvPhi B + t) j).fst = ph + 1)) ∧
    ((gvSt w L B (ph * gvPhi B + t) j).fst = ph + 1 →
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).fid = (gvSt w L B (ph * gvPhi B + t) j).fid ∧
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).dep =
        (gvSt w L B (ph * gvPhi B + t) j).dep + 1) := by
  have hai : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B (ph * gvPhi B + t) i) =
      some p.val := by
    rw [ps1_act w L B ph t i hfit hph ht (hfits i) hbi, ite_eq_right hnf, hpar]
  have hpi := ps1_vPort_some w L B _ i p hpd hai
  rw [ps1_step w L B ph t i hfit hph ht (hfits i) hbi]
  obtain ⟨-, -, -, -, -, h5⟩ := gvStamp_s1 (w.G.degree (w.start i)) (w.labels i)
    (gvSt w L B (ph * gvPhi B + t) i) (ph + 1)
    (vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
    (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
  have hne : (gvSt w L B (ph * gvPhi B + t) i).par ≠ none := by simp [hpar]
  refine ⟨?_, ?_⟩
  · rcases h5 hne hnf with h | ⟨-, h, hh, hf, e1, e2, e3⟩
    · exact Or.inl h
    · rw [hbi.2.1] at hh
      have := ps1_host_of w hinj _ L i j p hpi hnb h hh
      subst this
      exact Or.inr ⟨e2, e1, e3, hf⟩
  · intro hjf
    have haj : gvAct (w.G.degree (w.start j)) (w.labels j)
        (gvSt w L B (ph * gvPhi B + t) j) = none := by
      rw [ps1_act w L B ph t j hfit hph ht (hfits j) hbj, ite_eq_left hjf]
    have hvj := ps1_vPort_none w L B _ j haj
    have harr : vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) j = none := by
      unfold vArr; rw [hvj]; rfl
    have hji : j ≠ i := by rintro rfl; exact hnf hjf
    have hh := ps1_host_eq w hinj _ L i j p hpi hnb harr hji (hfits j)
    have hh' : gvHostSt (gvSt w L B (ph * gvPhi B + t) i).L
        (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i) =
        some (w.labels j, gvSt w L B (ph * gvPhi B + t) j) := by
      rw [hbi.2.1]; exact hh
    have hme : vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i =
        some (w.G.rev (w.start i) p).val := by
      unfold vArr; rw [hpi]; rfl
    exact ps1_s1_copy _ _ _ _ _ _ (by simp [hpar]) hnf (by simp [hme]) _ _ hh' hjf

/-- A stamped agent keeps its fields for one round of `S1`. -/
theorem ps1_keep (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) (hfit : gvFit L B)
    (hph : ph < gvP B) (ht : t < gvT B) (hl : w.labels i < 2 ^ L) (hb : Ps1B w L B ph t i)
    (hf : (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1)
    (hroot : (gvSt w L B (ph * gvPhi B + t) i).par = none →
      (gvSt w L B (ph * gvPhi B + t) i).fid = w.labels i ∧
      (gvSt w L B (ph * gvPhi B + t) i).dep = 0) :
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).fid = (gvSt w L B (ph * gvPhi B + t) i).fid ∧
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).dep = (gvSt w L B (ph * gvPhi B + t) i).dep := by
  rw [ps1_step w L B ph t i hfit hph ht hl hb]
  obtain ⟨-, -, -, h3, h4, -⟩ := gvStamp_s1 (w.G.degree (w.start i)) (w.labels i)
    (gvSt w L B (ph * gvPhi B + t) i) (ph + 1)
    (vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
    (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
  rcases hp : (gvSt w L B (ph * gvPhi B + t) i).par with _ | q
  · obtain ⟨a, b, c⟩ := h3 hp
    obtain ⟨d, e⟩ := hroot hp
    exact ⟨b, a.trans d.symm, c.trans e.symm⟩
  · obtain ⟨a, b, c⟩ := h4 (by simp [hp]) hf
    exact ⟨b.trans hf, a, c⟩

/-- The fields of one round of `S1` that do not depend on the neighbours. -/
theorem ps1_basic (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) (hfit : gvFit L B)
    (hph : ph < gvP B) (ht : t < gvT B) (hl : w.labels i < 2 ^ L) (hb : Ps1B w L B ph t i)
    (hK : maxDeg w ≤ gvK L B) :
    Ps1B w L B ph (t + 1) i ∧
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).par = (gvSt w L B (ph * gvPhi B + t) i).par ∧
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).dst = (gvSt w L B (ph * gvPhi B + t) i).dst ∧
    (gvSt w L B (ph * gvPhi B + (t + 1)) i).lopen = false ∧
    ((gvSt w L B (ph * gvPhi B + t) i).par = none →
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).fid = w.labels i ∧
      (gvSt w L B (ph * gvPhi B + (t + 1)) i).dep = 0) := by
  have he := ps1_step w L B ph t i hfit hph ht hl hb
  have hdeg : w.G.degree (w.start i) ≤ maxDeg w := by
    unfold maxDeg; exact Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ _)
  obtain ⟨hp', hL', hB', h3, -, -⟩ := gvStamp_s1 (w.G.degree (w.start i)) (w.labels i)
    (gvSt w L B (ph * gvPhi B + t) i) (ph + 1)
    (vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
    (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
  obtain ⟨ho, hd, hlo⟩ := ps1_s1_more (w.G.degree (w.start i)) (w.labels i)
    (gvSt w L B (ph * gvPhi B + t) i) (ph + 1)
    (vArr gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
    (vObs gvProg w (gvRun w L B (ph * gvPhi B + t)) i)
  unfold Ps1B
  rw [he]
  refine ⟨⟨ho.trans hb.1, hL'.trans hb.2.1, hB'.trans hb.2.2.1, ?_⟩, hp', hd, ?_, fun hn => ⟨(h3 hn).2.1, (h3 hn).1, (h3 hn).2.2⟩⟩
  · show ph * gvPhi B + t + 1 = ph * gvPhi B + (t + 1)
    omega
  · rw [hlo, hb.2.1, hb.2.2.1]
    simp only [decide_eq_false_iff_not, not_lt]
    exact le_trans hdeg hK

/-- The invariant of `S1` at offset `t`. -/
def Ps1Inv (w : GraphAgentInstance) (L B ph : ℕ) (dp : Fin w.team → ℕ) (t : ℕ) : Prop :=
  ∀ i : Fin w.team, Ps1B w L B ph t i ∧
    (gvSt w L B (ph * gvPhi B + t) i).par = (gvSt w L B (ph * gvPhi B) i).par ∧
    (gvSt w L B (ph * gvPhi B + t) i).dst = (gvSt w L B (ph * gvPhi B) i).dst ∧
    (0 < t → (gvSt w L B (ph * gvPhi B + t) i).lopen = false) ∧
    ((gvSt w L B (ph * gvPhi B + t) i).par = none → 0 < t →
      (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + t) i).fid = w.labels i ∧
      (gvSt w L B (ph * gvPhi B + t) i).dep = 0) ∧
    (∀ j, GvPar w L B (ph * gvPhi B) i j → (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1 →
      (gvSt w L B (ph * gvPhi B + t) j).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + t) j).fid = (gvSt w L B (ph * gvPhi B + t) i).fid ∧
      (gvSt w L B (ph * gvPhi B + t) j).dep + 1 = (gvSt w L B (ph * gvPhi B + t) i).dep) ∧
    (dp i < t → (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1)

/-- The invariant `Ps1Inv` holds at every offset `t ≤ gvT B` of stage `S1`, from a good start `hG`
of phase `ph`, by induction on `t`. The depth bound `dp` (each agent one deeper than its parent)
gives that every agent is stamped once `t` exceeds its depth. Used in `gvPhase_s1` at `t = gvT B`. -/
theorem ps1_inv (w : GraphAgentInstance) (hinj : Function.Injective w.start) (L B : ℕ)
    (hfits : Fits w L) (hK : maxDeg w ≤ gvK L B) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (hG : GvGood w L B ph) (dp : Fin w.team → ℕ)
    (hdp : ∀ i : Fin w.team, dp i < w.n ∧ ∀ j, GvPar w L B (ph * gvPhi B) i j → dp i = dp j + 1) :
    ∀ t, t ≤ gvT B → Ps1Inv w L B ph dp t
  | 0, _ => by
    intro i
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hG.1 i
    refine ⟨⟨h1, h2, h3, h4⟩, rfl, rfl, fun h => absurd h (lt_irrefl 0), fun _ h => absurd h
      (lt_irrefl 0), fun j _ hf => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
    exact absurd hf (by change (gvSt w L B (ph * gvPhi B) i).fst ≠ ph + 1; omega)
  | t + 1, htT => by
    have ht : t < gvT B := htT
    have I := ps1_inv w hinj L B hfits hK hfit ph hph hG dp hdp t (le_of_lt ht)
    -- a stamped agent keeps its fields
    have keep : ∀ j, (gvSt w L B (ph * gvPhi B + t) j).fst = ph + 1 →
        (gvSt w L B (ph * gvPhi B + (t + 1)) j).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) j).fid = (gvSt w L B (ph * gvPhi B + t) j).fid ∧
        (gvSt w L B (ph * gvPhi B + (t + 1)) j).dep = (gvSt w L B (ph * gvPhi B + t) j).dep := by
      intro j hjf
      refine ps1_keep w L B ph t j hfit hph ht (hfits j) (I j).1 hjf fun hp => ?_
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have := (hG.1 j).2.2.2.2.1
        change (gvSt w L B (ph * gvPhi B) j).fst = ph + 1 at hjf
        omega
      · exact ((I j).2.2.2.2.1 hp htp).2
    intro i
    obtain ⟨hb, hpar, hdst, -, -, hgp, hdep⟩ := I i
    obtain ⟨hb', hp', hd', hlo', hroot'⟩ := ps1_basic w L B ph t i hfit hph ht (hfits i) hb hK
    refine ⟨hb', hp'.trans hpar, hd'.trans hdst, fun _ => hlo',
      fun hn _ => hroot' (hp'.symm.trans hn), ?_, ?_⟩
    · intro j hj hyf
      by_cases hxf : (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1
      · obtain ⟨a, b, c⟩ := hgp j hj hxf
        obtain ⟨-, ki2, ki3⟩ := keep i hxf
        obtain ⟨kj1, kj2, kj3⟩ := keep j a
        exact ⟨kj1, by rw [kj2, ki2, b], by rw [kj3, ki3]; exact c⟩
      · obtain ⟨p, hp, hpd, hnb⟩ := hj
        rcases (ps1_copy w hinj L B ph t hfits hfit hph ht i j hb (I j).1 p (hpar.trans hp)
          hpd hnb hxf).1 with ⟨-, e, -⟩ | ⟨-, e2, e3, hjf⟩
        · exact absurd (e.symm.trans hyf) hxf
        · obtain ⟨kj1, kj2, kj3⟩ := keep j hjf
          exact ⟨kj1, by rw [kj2, e2], by rw [kj3, e3]⟩
    · intro hlt
      by_cases hxf : (gvSt w L B (ph * gvPhi B + t) i).fst = ph + 1
      · exact (keep i hxf).1
      · have hdt : dp i = t := by
          by_contra hne
          exact hxf (hdep (by omega))
        rcases (hG.1 i).2.2.2.2.2.2 with hn | ⟨j, hj⟩
        · exact (hroot' (hpar.trans hn)).1
        · have hji := (hdp i).2 j hj
          have hjf := (I j).2.2.2.2.2.2 (by omega)
          obtain ⟨p, hp, hpd, hnb⟩ := hj
          exact ((ps1_copy w hinj L B ph t hfits hfit hph ht i j hb (I j).1 p (hpar.trans hp)
            hpd hnb hxf).2 hjf).1

/-- Stage `S1` of a phase: every agent stamped, ids and depths copied down the parent ports. -/
theorem gvPhase_s1 (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hK : maxDeg w ≤ gvK L B) (hT : 2 * w.n + 2 ≤ gvT B) (hfit : gvFit L B)
    (ph : ℕ) (hph : ph < gvP B) (hG : GvGood w L B ph) (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvT B) i).ok = false ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).L = L ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).B = B ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).clk = ph * gvPhi B + gvT B ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).dst ≤ ph ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).par = (gvSt w L B (ph * gvPhi B) i).par ∧
    (gvSt w L B (ph * gvPhi B + gvT B) i).lopen = false ∧
    ((gvSt w L B (ph * gvPhi B + gvT B) i).par = none →
      (gvSt w L B (ph * gvPhi B + gvT B) i).fid = w.labels i ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).dep = 0) ∧
    (∀ j, GvPar w L B (ph * gvPhi B) i j →
      (gvSt w L B (ph * gvPhi B + gvT B) j).fid = (gvSt w L B (ph * gvPhi B + gvT B) i).fid ∧
      (gvSt w L B (ph * gvPhi B + gvT B) j).dep + 1 =
        (gvSt w L B (ph * gvPhi B + gvT B) i).dep) := by
  obtain ⟨⟨-, -, -, -, hinj, -, -⟩, -⟩ := hw
  obtain ⟨dp, hdp⟩ := hG.2
  obtain ⟨⟨h1, h2, h3, h4⟩, hpar, hdst, hlo, hroot, hgp, hdep⟩ :=
    ps1_inv w hinj L B hfits hK hfit ph hph hG dp hdp (gvT B) le_rfl i
  have hTp : 0 < gvT B := by omega
  have hf : (gvSt w L B (ph * gvPhi B + gvT B) i).fst = ph + 1 := hdep (by have := (hdp i).1; omega)
  refine ⟨h1, h2, h3, h4, hf, ?_, hpar, hlo hTp, fun hn => (hroot hn hTp).2, fun j hj => ?_⟩
  · rw [hdst]; exact (hG.1 i).2.2.2.2.2.1
  · obtain ⟨-, b, c⟩ := hgp j hj hf
    exact ⟨b, c⟩


end MobilityMatters.Survey.BfsAgents.DispersedAbs
