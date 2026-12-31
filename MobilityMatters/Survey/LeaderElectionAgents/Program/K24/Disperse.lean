module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Unique
public import MobilityMatters.Techniques.GraphDFS.IDDFSInv

@[expose] public section

/-!
# The K24 program: dispersion (hub task 2006, contract file (g), dispersion part)

The paper's dispersion (Lemmas 9-11 of [Kshemkalyani2024AgentLE]) is replaced by the ID-DFS
walker `IDDFS.rule`, which a dispersal walker (`init`) runs in slot 0 (`dispStep`).  This file
proves that the agents disperse.  The proof is a simulation, as for `disperseMIS`
(`MisAgents/Program/Projection.lean`, piece P4 of hub task 2007).

* **Relabelling by rank.**  The labels lie below `k + k²`, while `IDDFS.IRun` asks for labels
  below `k`.  The walker only compares labels and stores them as bits of `vis`, so we relabel by
  rank (`vrk`) and relate the records through `VRel`.  `vrk`, `VRel` and the commutation
  `rule_vrel` are copied from P4.  Here `rule_vrel` is stated for two observations that agree
  on what the rule reads: the settled label (`sLab`) and the settling test.
* **The virtual run** `KRun.toIRun` iterates the walker rule on rank labels.  Its round `t` is
  round `3 t` of the K24 run (`KRun.vsim`):
  - a dispersal walker is on the same node, with a related record;
  - an agent out of the dispersion is a settled walker on its K24 home.

  The settled agent a dispersal walker reads in the virtual run is the owner of the node's home.
  In K24 the walker reads it as the node's identity, and `Unique.lean` proves that this reading
  is right (`KRun.ident_home`, `KRun.ident_none_home`, with `KRun.hm_ok`).  So both runs feed
  the rule the same input (`KRun.obs_rel`).
* **Dispersion.**  `IRun.settled_by` and `IRun.sum_bound_deg` give the virtual round
  `3 + 4 (∑ deg + k + 1)`.  So by round `TD = 3 (3 + 4 (∑ deg + k + 1))` of the K24 run, every
  agent is out of the dispersion (`KRun.dispersed`).  This stays true from then on, and since
  `k = n` the homes are one per node (`KRun.disperse`).

The candidates (Lemmas 5-8) are in `Cand.lean`.

| source | Lean name | status |
|---|---|---|
| relabelling by rank (from `MisAgents/Program/Projection.lean`) | `vrk`, `VRel`, `rule_vrel` | DEFINED / PROVED |
| a dispersal walker's step: the walker rule in slot 0, idle otherwise | `dispStep_cases`, `step_init_zero`, `step_init_idle`, `KRun.init_idle` | PROVED |
| the K24 view of a node feeds the rule as the virtual run's view | `KRun.obs_rel` | PROVED |
| the virtual walker run and the simulation | `KRun.toIRun`, `KRun.VSim`, `KRun.vsim` | DEFINED / PROVED |
| dispersion by round `TD = 12 (∑ deg + k) + 21` (Lemmas 9-11, replaced) | `KRun.TD`, `KRun.dispersed` | DEFINED / PROVED |
| after `TD`: all out of the dispersion, homes one per node and fixed | `KRun.home_bij`, `KRun.disperse` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv)

variable {n D k : ℕ}

/-! ## Relabelling by rank (as in `MisAgents/Program/Projection.lean`) -/

/-- The rank of the label of `a` among the labels. -/
noncomputable def vrk (lab : Fin k → ℕ) (a : Fin k) : ℕ :=
  (Finset.univ.filter (fun b => lab b < lab a)).card

theorem vrk_lt_vrk {lab : Fin k → ℕ} {a b : Fin k} (h : lab a < lab b) :
    vrk lab a < vrk lab b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega)]
  exact ⟨a, by simp [h], by simp⟩

theorem vrk_lt_iff {lab : Fin k → ℕ} (hl : Function.Injective lab) {a b : Fin k} :
    vrk lab a < vrk lab b ↔ lab a < lab b := by
  refine ⟨fun h => ?_, vrk_lt_vrk⟩
  by_contra hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h2 | h2
  · exact absurd (vrk_lt_vrk h2) (by omega)
  · rw [hl h2] at h
    exact lt_irrefl _ h

theorem vrk_inj {lab : Fin k → ℕ} (hl : Function.Injective lab) {a b : Fin k}
    (h : vrk lab a = vrk lab b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun e => hne (hl e)) with h2 | h2
  · exact absurd (vrk_lt_vrk h2) (by omega)
  · exact absurd (vrk_lt_vrk h2) (by omega)

theorem vrk_lt_k (lab : Fin k → ℕ) (a : Fin k) : vrk lab a < k := by
  have : vrk lab a < (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨a, Finset.mem_univ _, by simp⟩
  simpa using this

/-- Two walker records that agree up to the relabelling of the `vis` bits. -/
structure VRel (lab : Fin k → ℕ) (s s' : IDDFS.St) : Prop where
  set : s'.set = s.set
  par : s'.par = s.par
  md : s'.md = s.md
  rp : s'.rp = s.rp
  nx : s'.nx = s.nx
  stk : s'.stk = s.stk
  vis : ∀ a, s'.vis.testBit (vrk lab a) = s.vis.testBit (lab a)

theorem vrel_flip {lab : Fin k → ℕ} {s s' : IDDFS.St} (hr : VRel lab s s') :
    VRel lab (IDDFS.flip s) (IDDFS.flip s') :=
  ⟨hr.set, by simp [IDDFS.flip, hr.par], hr.md, hr.rp, hr.nx, hr.stk, hr.vis⟩

/-- **The walker's rule commutes with the relabelling**, for two observations that agree on what
the rule reads: the settled label, and (with none) the settling test. -/
theorem rule_vrel {deg : ℕ} {arr : ℕ → ℕ} {lab : Fin k → ℕ} (hl : Function.Injective lab)
    {i : Fin k} {s s' : IDDFS.St} (hr : VRel lab s s') {O O' : Multiset (ℕ × IDDFS.St)}
    (hO : (∃ c, IDDFS.sLab O = some (lab c) ∧ IDDFS.sLab O' = some (vrk lab c)) ∨
      (IDDFS.sLab O = none ∧ IDDFS.sLab O' = none ∧
        ((∀ m ∈ O, m.2.par = s.par → lab i < m.1) ↔
          (∀ m ∈ O', m.2.par = s'.par → vrk lab i < m.1)))) :
    VRel lab (IDDFS.rule deg arr (lab i, s) O).1 (IDDFS.rule deg arr (vrk lab i, s') O').1 ∧
      (IDDFS.rule deg arr (vrk lab i, s') O').2 = (IDDFS.rule deg arr (lab i, s) O).2 := by
  by_cases hset : s.set = true
  · rw [IDDFS.rule_settled (me := (lab i, s)) hset,
      IDDFS.rule_settled (me := (vrk lab i, s')) (hr.set.trans hset)]
    exact ⟨vrel_flip hr, rfl⟩
  have hs : s.set = false := by simpa using hset
  have hs' : s'.set = false := hr.set.trans hs
  rcases hO with ⟨c, h1, h2⟩ | ⟨h1, h2, hiff⟩
  · by_cases hm : s.md = true
    · have hm' : s'.md = true := hr.md.trans hm
      by_cases hn : s.nx < deg
      · have hn' : s'.nx < deg := by rw [hr.nx]; exact hn
        rw [IDDFS.rule_probe (me := (lab i, s)) hs h1 hm hn,
          IDDFS.rule_probe (me := (vrk lab i, s')) hs' h2 hm' hn']
        refine ⟨⟨hr.set, by simp [IDDFS.flip, hr.par], rfl, by simp [hr.nx], by simp [hr.nx],
          hr.stk, hr.vis⟩, by simp [hr.nx]⟩
      · have hn' : ¬ s'.nx < deg := by rw [hr.nx]; exact hn
        rcases hst : s.stk with _ | ⟨p, rest⟩
        · rw [IDDFS.rule_root (me := (lab i, s)) hs h1 hm hn hst,
            IDDFS.rule_root (me := (vrk lab i, s')) hs' h2 hm' hn' (hr.stk.trans hst)]
          exact ⟨vrel_flip hr, rfl⟩
        · rw [IDDFS.rule_pop (me := (lab i, s)) hs h1 hm hn hst,
            IDDFS.rule_pop (me := (vrk lab i, s')) hs' h2 hm' hn' (hr.stk.trans hst)]
          exact ⟨⟨hr.set, by simp [IDDFS.flip, hr.par], hr.md, hr.rp, rfl, rfl, hr.vis⟩, rfl⟩
    · have hmf : s.md = false := by simpa using hm
      have hm' : s'.md = false := hr.md.trans hmf
      by_cases hv : s.vis.testBit (lab c) = true
      · have hv' : s'.vis.testBit (vrk lab c) = true := (hr.vis c).trans hv
        rcases hrp : s.rp with _ | p
        · rw [IDDFS.rule_back_none (me := (lab i, s)) hs h1 hmf hv hrp,
            IDDFS.rule_back_none (me := (vrk lab i, s')) hs' h2 hm' hv' (hr.rp.trans hrp)]
          exact ⟨vrel_flip hr, rfl⟩
        · rw [IDDFS.rule_back (me := (lab i, s)) hs h1 hmf hv hrp,
            IDDFS.rule_back (me := (vrk lab i, s')) hs' h2 hm' hv' (hr.rp.trans hrp)]
          exact ⟨⟨hr.set, by simp [IDDFS.flip, hr.par], rfl, hr.rp, hr.nx, hr.stk, hr.vis⟩, rfl⟩
      · have hvf : s.vis.testBit (lab c) = false := by simpa using hv
        have hv' : s'.vis.testBit (vrk lab c) = false := (hr.vis c).trans hvf
        rw [IDDFS.rule_new (me := (lab i, s)) hs h1 hmf hvf,
          IDDFS.rule_new (me := (vrk lab i, s')) hs' h2 hm' hv']
        refine ⟨⟨hr.set, by simp [IDDFS.newRec, IDDFS.flip, hr.par], rfl, hr.rp, rfl,
          by simp [IDDFS.newRec, hr.rp, hr.stk], fun a => ?_⟩, rfl⟩
        simp only [IDDFS.newRec, IDDFS.flip, IDDFS.testBit_or_pow, hr.vis a]
        congr 1
        exact decide_eq_decide.2 ⟨fun e => by rw [vrk_inj hl e], fun e => by rw [hl e]⟩
  · by_cases hc : ∀ m ∈ O, m.2.par = s.par → lab i < m.1
    · rw [IDDFS.rule_settle (me := (lab i, s)) hs h1 hc,
        IDDFS.rule_settle (me := (vrk lab i, s')) hs' h2 (hiff.1 hc)]
      exact ⟨⟨rfl, by simp [IDDFS.flip, hr.par], hr.md, hr.rp, hr.nx, hr.stk, hr.vis⟩, rfl⟩
    · rw [IDDFS.rule_wait (me := (lab i, s)) hs h1 hc,
        IDDFS.rule_wait (me := (vrk lab i, s')) hs' h2 (fun h => hc (hiff.2 h))]
      exact ⟨vrel_flip hr, rfl⟩

/-! ## The step of a dispersal walker -/

/-- **A dispersal walker's step in slot 0** is the walker rule on `dispO`: either the rule
settles it (it becomes a candidate and stays), or it stays a dispersal walker with the rule's
record and move. -/
theorem dispStep_cases (G : PortGraph (Fin n) D) (v : Fin n) (x : ℕ) (s : St)
    (O : Multiset (ℕ × St)) (hs : s.sts = .init) :
    ((IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).1.set = true ∧
      (dispStep (G.degree v) (rv G v) x s O).1.sts = .survey ∧
      (dispStep (G.degree v) (rv G v) x s O).2 = .stay) ∨
    ((IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).1.set = false ∧
      (dispStep (G.degree v) (rv G v) x s O).1.sts = .init ∧
      (dispStep (G.degree v) (rv G v) x s O).1.dd =
        (IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).1 ∧
      mv G v (dispStep (G.degree v) (rv G v) x s O).2 =
        mv G v (IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).2) := by
  by_cases hset : (IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s)).1.set = true
  · refine Or.inl ⟨hset, ?_⟩
    dsimp only [dispStep]
    rw [ite_eq_left hset]
    exact ⟨rfl, rfl⟩
  · refine Or.inr ⟨by simpa using hset, ?_⟩
    dsimp only [dispStep]
    rw [ite_eq_right hset]
    rcases hq : IDDFS.rule (G.degree v) (rv G v) (x, s.dd) (dispO O s) with ⟨d', a⟩
    cases a with
    | leave p => exact ⟨hs, rfl, rfl⟩
    | stay => exact ⟨hs, rfl, rfl⟩
    | terminate => exact ⟨hs, rfl, rfl⟩

section step

variable (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St))

/-- In slot 0 a dispersal walker takes the dispersal step. -/
theorem step_init_zero (h : me.2.sts = .init) (hr : me.2.rd % 3 = 0) :
    step deg arr me O = dispStep deg arr me.1 me.2 O := by
  have hs : step deg arr me O =
      if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
    unfold step
    rw [h]
  rw [hs, ite_eq_left hr]

/-- Outside slot 0 a dispersal walker idles. -/
theorem step_init_idle (h : me.2.sts = .init) (hr : me.2.rd % 3 ≠ 0) :
    step deg arr me O = (me.2, .stay) := by
  have hs : step deg arr me O =
      if me.2.rd % 3 = 0 then dispStep deg arr me.1 me.2 O else (me.2, .stay) := by
    unfold step
    rw [h]
  rw [hs, ite_eq_right hr]

end step

/-! ## The virtual walker run -/

/-- The walker run with rank labels, from the start of the K24 run. -/
noncomputable def KRun.vx (R : KRun n D k) : ℕ → (Fin k → Fin n) × (Fin k → IDDFS.St)
  | 0 => (R.pos 0, fun _ => {})
  | t + 1 =>
    ((fun i => mv R.G ((KRun.vx R t).1 i)
        (IDDFS.out R.G (vrk R.lab) (KRun.vx R t).1 (KRun.vx R t).2 i).2),
     (fun i => (IDDFS.out R.G (vrk R.lab) (KRun.vx R t).1 (KRun.vx R t).2 i).1))

/-- **The virtual walker run**: an `IDDFS.IRun` with rank labels and no crash. -/
noncomputable def KRun.toIRun (R : KRun n D k) : IDDFS.IRun n D k where
  G := R.G
  pos t := (R.vx t).1
  rc t := (R.vx t).2
  lab := vrk R.lab
  hlab := fun _ _ h => vrk_inj R.hlab h
  hlabk := vrk_lt_k R.lab
  crashed := ∅
  hsub := Set.subsingleton_empty
  tc := fun _ => 0
  hstep := fun _ _ _ => ⟨rfl, rfl⟩
  hfrozen := fun _ _ hi => by simp at hi
  hinit := fun _ => rfl
  hkn := R.hkn.le
  hconn := R.hconn

namespace KRun

variable (R : KRun n D k)

/-- A dispersal walker outside slot 0 keeps its status, its walker record and its node. -/
theorem init_idle {t : ℕ} {i : Fin k} (h : (R.rc t i).sts = .init) (hsl : t % 3 ≠ 0) :
    (R.rc (t + 1) i).sts = .init ∧ (R.rc (t + 1) i).dd = (R.rc t i).dd ∧
      R.pos (t + 1) i = R.pos t i := by
  have hr : (R.rc t i).rd % 3 ≠ 0 := by
    rw [R.rd_eq t i (nf_of_init h)]
    exact hsl
  have hs : step (R.G.degree (R.pos t i)) (rv R.G (R.pos t i)) (R.lab i, R.rc t i)
      (kobs R.lab (R.pos t) (R.rc t) i) = (R.rc t i, .stay) :=
    step_init_idle _ _ _ _ h hr
  refine ⟨?_, ?_, ?_⟩
  · rw [R.sts_succ, hs]
    exact h
  · rw [R.dd_succ, hs]
  · rw [R.pos_succ', hs]
    rfl

/-- The members of `dispO` with a settled record come from the identity read. -/
theorem dispO_set {t : ℕ} {i : Fin k} {m : ℕ × IDDFS.St}
    (hm : m ∈ dispO (kobs R.lab (R.pos t) (R.rc t) i) (R.rc t i)) (hms : m.2.set = true) :
    ident (kobs R.lab (R.pos t) (R.rc t) i) (R.rc t i) = some m.1 := by
  unfold dispO at hm
  rcases Multiset.mem_add.1 hm with h | h
  · rcases hid : ident (kobs R.lab (R.pos t) (R.rc t) i) (R.rc t i) with _ | y
    · rw [hid] at h
      simp at h
    · rw [hid] at h
      rw [Multiset.mem_singleton.1 h]
  · exfalso
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨hb1, hb2⟩ := Multiset.mem_filter.1 hb
    obtain ⟨j, -, -, rfl⟩ := mem_kobs.1 hb1
    have h1 : (R.rc t j).dd.set = true := hms
    rw [(R.init_rec t j hb2).2.2] at h1
    exact absurd h1 (by decide)

/-- How round `3 t` of the K24 run stands to round `t` of the virtual walker run: a dispersal
walker is on the same node with a related record; an agent out of the dispersion is a settled
walker on its home. -/
def VSim (t : ℕ) (a : Fin k) : Prop :=
  ((R.rc (3 * t) a).sts = .init ∧ R.pos (3 * t) a = R.toIRun.pos t a ∧
      VRel R.lab (R.rc (3 * t) a).dd (R.toIRun.rc t a)) ∨
    ((R.rc (3 * t) a).sts ≠ .init ∧ R.toIRun.pos t a = R.home (3 * t) a ∧
      (R.toIRun.rc t a).set = true)

theorem sim_init {t : ℕ} (hS : ∀ a, R.VSim t a) {a : Fin k} (h : (R.rc (3 * t) a).sts = .init) :
    R.pos (3 * t) a = R.toIRun.pos t a ∧ VRel R.lab (R.rc (3 * t) a).dd (R.toIRun.rc t a) := by
  rcases hS a with ⟨-, h1, h2⟩ | ⟨h1, -, -⟩
  · exact ⟨h1, h2⟩
  · exact absurd h h1

theorem sim_set {t : ℕ} (hS : ∀ a, R.VSim t a) {a : Fin k} (h : (R.toIRun.rc t a).set = true) :
    (R.rc (3 * t) a).sts ≠ .init ∧ R.toIRun.pos t a = R.home (3 * t) a := by
  rcases hS a with ⟨h0, -, h2⟩ | ⟨h1, h2, -⟩
  · exfalso
    have e := h2.set
    rw [h, (R.init_rec _ a h0).2.2] at e
    exact absurd e (by decide)
  · exact ⟨h1, h2⟩

theorem mem_vobs {t : ℕ} {i : Fin k} {m : ℕ × IDDFS.St} :
    m ∈ IDDFS.obs (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i ↔
      ∃ a, a ≠ i ∧ R.toIRun.pos t a = R.toIRun.pos t i ∧ (vrk R.lab a, R.toIRun.rc t a) = m :=
  R.toIRun.mem_obs

/-- **The K24 view of a node feeds the rule as the virtual run's view**: in slot 0 a dispersal
walker reads as settled label the label of the agent whose home is its node (the virtual run
reads the rank of that label), and with no such agent both see the same co-located walkers. -/
theorem obs_rel {t : ℕ} (hS : ∀ a, R.VSim t a) {i : Fin k} (hi : (R.rc (3 * t) i).sts = .init) :
    (∃ c, IDDFS.sLab (dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i)) =
        some (R.lab c) ∧
      IDDFS.sLab (IDDFS.obs (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i) = some (vrk R.lab c)) ∨
    (IDDFS.sLab (dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i)) = none ∧
      IDDFS.sLab (IDDFS.obs (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i) = none ∧
      ((∀ m ∈ dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i),
          m.2.par = (R.rc (3 * t) i).dd.par → R.lab i < m.1) ↔
        (∀ m ∈ IDDFS.obs (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i,
          m.2.par = (R.toIRun.rc t i).par → vrk R.lab i < m.1))) := by
  obtain ⟨hpi, hri⟩ := R.sim_init hS hi
  by_cases hu : ∃ u, (R.rc (3 * t) u).sts ≠ .init ∧ R.home (3 * t) u = R.pos (3 * t) i
  · obtain ⟨u, hu1, hu2⟩ := hu
    have hid := R.ident_home (Or.inl hi) (by omega) hu1 hu2
    have hsu : (R.toIRun.rc t u).set = true := by
      rcases hS u with ⟨h0, -, -⟩ | ⟨-, -, h2⟩
      · exact absurd h0 hu1
      · exact h2
    refine Or.inl ⟨u, ?_, ?_⟩
    · refine IDDFS.sLab_some ⟨(R.lab u, { set := true }), ?_, rfl⟩ ?_
      · unfold dispO
        rw [hid]
        exact Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self _))
      · intro m hm hms
        have e := R.dispO_set hm hms
        rw [hid] at e
        exact (Option.some.inj e).symm
    · refine IDDFS.sLab_some ⟨(vrk R.lab u, R.toIRun.rc t u), R.mem_vobs.2 ⟨u, ?_, ?_, rfl⟩, hsu⟩ ?_
      · intro h
        rw [h] at hu1
        exact hu1 hi
      · rw [(R.sim_set hS hsu).2, hu2, hpi]
      · intro m hm hms
        obtain ⟨a, -, hpa, rfl⟩ := R.mem_vobs.1 hm
        obtain ⟨ha1, ha2⟩ := R.sim_set hS (a := a) hms
        have hau : a = u := R.home_inj ha1 hu1 (by rw [← ha2, hpa, ← hpi, hu2])
        rw [hau]
  · have hid : ident (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i) = none := by
      rcases ho : owner (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) with _ | a
      · rw [ident_none ho]
        by_cases h0 : (R.rc (3 * t) i).hm = 0
        · rw [ite_eq_left h0]
        · exfalso
          obtain ⟨u, hu1, -, hu3⟩ := R.hm_ok (3 * t) i (Or.inl hi) h0
          exact hu ⟨u, hu1, hu3⟩
      · exfalso
        obtain ⟨o, -, -, -, hno, hho⟩ := R.owner_at (owner_spec ho).1 (owner_spec ho).2
        exact hu ⟨o, hno, hho⟩
    have hnone : ∀ a, (R.toIRun.rc t a).set = true → R.toIRun.pos t a ≠ R.toIRun.pos t i := by
      intro a ha he
      obtain ⟨ha1, ha2⟩ := R.sim_set hS ha
      exact hu ⟨a, ha1, by rw [← ha2, he, ← hpi]⟩
    have hmemD : ∀ m, m ∈ dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i) →
        ∃ j, j ≠ i ∧ R.pos (3 * t) j = R.pos (3 * t) i ∧ (R.rc (3 * t) j).sts = .init ∧
          m = (R.lab j, (R.rc (3 * t) j).dd) := by
      intro m hm
      unfold dispO at hm
      rw [hid] at hm
      rcases Multiset.mem_add.1 hm with h | h
      · simp at h
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨hb1, hb2⟩ := Multiset.mem_filter.1 hb
        obtain ⟨j, hji, hpj, rfl⟩ := mem_kobs.1 hb1
        exact ⟨j, hji, hpj, hb2, rfl⟩
    have hmemD' : ∀ j, j ≠ i → R.pos (3 * t) j = R.pos (3 * t) i → (R.rc (3 * t) j).sts = .init →
        (R.lab j, (R.rc (3 * t) j).dd) ∈
          dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i) := by
      intro j hji hpj hj
      unfold dispO
      rw [hid]
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map.2
        ⟨(R.lab j, R.rc (3 * t) j), Multiset.mem_filter.2 ⟨mem_kobs.2 ⟨j, hji, hpj, rfl⟩, hj⟩, rfl⟩))
    refine Or.inr ⟨IDDFS.sLab_none ?_, IDDFS.sLab_none ?_, ⟨fun hL => ?_, fun hR => ?_⟩⟩
    · rintro ⟨m, hm, hms⟩
      have e := R.dispO_set hm hms
      rw [hid] at e
      cases e
    · rintro ⟨m, hm, hms⟩
      obtain ⟨a, -, hpa, rfl⟩ := R.mem_vobs.1 hm
      exact hnone a hms hpa
    · intro m hm hp
      obtain ⟨j, hji, hpj, rfl⟩ := R.mem_vobs.1 hm
      have hj : (R.rc (3 * t) j).sts = .init := by
        by_contra hj
        rcases hS j with ⟨h0, -, -⟩ | ⟨-, -, h2⟩
        · exact hj h0
        · exact hnone j h2 hpj
      obtain ⟨hpj', hrj⟩ := R.sim_init hS hj
      have hp' : (R.toIRun.rc t j).par = (R.toIRun.rc t i).par := hp
      have hpar : (R.rc (3 * t) j).dd.par = (R.rc (3 * t) i).dd.par := by
        rw [← hrj.par, ← hri.par]
        exact hp'
      have hlt := hL _ (hmemD' j hji (by rw [hpj', hpj, hpi]) hj) hpar
      show vrk R.lab i < vrk R.lab j
      exact vrk_lt_vrk hlt
    · intro m hm hp
      obtain ⟨j, hji, hpj, hj, rfl⟩ := hmemD m hm
      obtain ⟨hpj', hrj⟩ := R.sim_init hS hj
      have hp' : (R.rc (3 * t) j).dd.par = (R.rc (3 * t) i).dd.par := hp
      have hpar : (R.toIRun.rc t j).par = (R.toIRun.rc t i).par := by
        rw [hrj.par, hri.par]
        exact hp'
      have hlt := hR _ (R.mem_vobs.2 ⟨j, hji, by rw [← hpj', ← hpi, hpj], rfl⟩) hpar
      show R.lab i < R.lab j
      exact (vrk_lt_iff R.hlab).1 hlt

/-- The simulation from one round of the virtual run to the next (three K24 rounds). -/
theorem sim_succ {t : ℕ} (hS : ∀ a, R.VSim t a) (i : Fin k) : R.VSim (t + 1) i := by
  have e3 : 3 * (t + 1) = 3 * t + 1 + 1 + 1 := by omega
  unfold VSim
  rw [e3]
  have hx1 : R.toIRun.pos (t + 1) i =
      mv R.G (R.toIRun.pos t i) (IDDFS.out R.G (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i).2 :=
    rfl
  have hx2 : R.toIRun.rc (t + 1) i =
      (IDDFS.out R.G (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i).1 := rfl
  rcases hS i with ⟨hi, hpi, hri⟩ | ⟨hi, hpi, hsi⟩
  · have hrd : (R.rc (3 * t) i).rd % 3 = 0 := by
      rw [R.rd_eq _ i (nf_of_init hi)]
      omega
    have hstep : step (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
        (R.lab i, R.rc (3 * t) i) (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) =
        dispStep (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i)) (R.lab i)
          (R.rc (3 * t) i) (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) :=
      step_init_zero _ _ _ _ hi hrd
    obtain ⟨hv1, hv2⟩ := rule_vrel (deg := R.G.degree (R.pos (3 * t) i))
      (arr := rv R.G (R.pos (3 * t) i)) R.hlab hri (R.obs_rel hS hi)
    have hout : IDDFS.out R.G (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i =
        IDDFS.rule (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
          (vrk R.lab i, R.toIRun.rc t i)
          (IDDFS.obs (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i) := by
      unfold IDDFS.out
      rw [← hpi]
    rcases dispStep_cases R.G (R.pos (3 * t) i) (R.lab i) (R.rc (3 * t) i)
        (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) hi with
      ⟨hset, hsv, -⟩ | ⟨-, hsi', hdd, hmv⟩
    · have h1 : (R.rc (3 * t + 1) i).sts ≠ .init := by
        rw [R.sts_succ, hstep, hsv]
        decide
      obtain ⟨-, hhome, -, -⟩ := R.settle_at hi h1
      have hstay := (IDDFS.IRun.rule_set_true (me := (R.lab i, (R.rc (3 * t) i).dd))
        (R.init_rec _ i hi).2.2 hset).2.2
      refine Or.inr ⟨R.ne_init_le h1 (3 * t + 1 + 1 + 1) (by omega), ?_, ?_⟩
      · rw [R.home_le h1 (3 * t + 1 + 1 + 1) (by omega), hhome, hx1, hout, hv2, hstay, ← hpi]
        rfl
      · rw [hx2, hout]
        exact hv1.set.trans hset
    · have hs1 : (R.rc (3 * t + 1) i).sts = .init := by
        rw [R.sts_succ, hstep]
        exact hsi'
      have hd1 : (R.rc (3 * t + 1) i).dd = (IDDFS.rule (R.G.degree (R.pos (3 * t) i))
          (rv R.G (R.pos (3 * t) i)) (R.lab i, (R.rc (3 * t) i).dd)
          (dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i))).1 := by
        rw [R.dd_succ, hstep]
        exact hdd
      have hp1 : R.pos (3 * t + 1) i = mv R.G (R.pos (3 * t) i)
          (IDDFS.rule (R.G.degree (R.pos (3 * t) i)) (rv R.G (R.pos (3 * t) i))
            (R.lab i, (R.rc (3 * t) i).dd)
            (dispO (kobs R.lab (R.pos (3 * t)) (R.rc (3 * t)) i) (R.rc (3 * t) i))).2 := by
        rw [R.pos_succ', hstep]
        exact hmv
      obtain ⟨hs2, hd2, hp2⟩ := R.init_idle hs1 (by omega)
      obtain ⟨hs3, hd3, hp3⟩ := R.init_idle hs2 (by omega)
      refine Or.inl ⟨hs3, ?_, ?_⟩
      · rw [hp3, hp2, hp1, hx1, hout, hv2, ← hpi]
      · rw [hd3, hd2, hd1, hx2, hout]
        exact hv1
  · have hout : IDDFS.out R.G (vrk R.lab) (R.toIRun.pos t) (R.toIRun.rc t) i =
        (IDDFS.flip (R.toIRun.rc t i), .stay) := by
      unfold IDDFS.out
      exact IDDFS.rule_settled hsi
    refine Or.inr ⟨R.ne_init_le hi (3 * t + 1 + 1 + 1) (by omega), ?_, ?_⟩
    · rw [hx1, hout, R.home_le hi (3 * t + 1 + 1 + 1) (by omega)]
      exact hpi
    · rw [hx2, hout]
      exact hsi

/-- **The simulation**: round `t` of the virtual walker run stands to round `3 t` of the K24
run as `VSim` says. -/
theorem vsim : ∀ t a, R.VSim t a
  | 0, a => by
    unfold VSim
    left
    refine ⟨by rw [Nat.mul_zero, R.hinit], rfl, ?_⟩
    show VRel R.lab (R.rc 0 a).dd {}
    rw [R.hinit]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp⟩
  | t + 1, a => R.sim_succ (fun b => vsim t b) a

/-- The round by which every agent is out of the dispersion: `12 (∑ deg + k) + 21`. -/
def TD : ℕ := 3 * (3 + 4 * (∑ v, R.G.degree v + k + 1))

/-- **The agents disperse** (the paper's Lemmas 9-11, replaced): in round `TD` every agent is
out of the dispersion. -/
theorem dispersed (a : Fin k) : (R.rc R.TD a).sts ≠ .init := by
  have hset : (R.toIRun.rc (3 + 4 * (∑ v, R.G.degree v + k + 1)) a).set = true :=
    R.toIRun.settled_by (i := a) (by simp [KRun.toIRun]) (∑ v, R.G.degree v + k)
      (fun _ _ _ _ _ hI => R.toIRun.sum_bound_deg hI)
  exact (R.sim_set (fun b => R.vsim _ b) hset).1

/-- With every agent out of the dispersion (and `k = n`), the homes are one per node. -/
theorem home_bij {t : ℕ} (h : ∀ a, (R.rc t a).sts ≠ .init) : Function.Bijective (R.home t) :=
  (Fintype.bijective_iff_injective_and_card (R.home t)).2
    ⟨fun a b hab => R.home_inj (h a) (h b) hab, by simp [R.hkn]⟩

/-- **Dispersion, for good**: from round `TD` on, every agent is out of the dispersion, the
homes are one per node, and they never change. -/
theorem disperse {t : ℕ} (ht : R.TD ≤ t) :
    (∀ a, (R.rc t a).sts ≠ .init) ∧ Function.Bijective (R.home t) ∧
      ∀ s, t ≤ s → R.home s = R.home t := by
  have h : ∀ a, (R.rc t a).sts ≠ .init := fun a => R.ne_init_le (R.dispersed a) t ht
  exact ⟨h, R.home_bij h, fun s hs => funext fun a => R.home_le (h a) s hs⟩

end KRun

end MobilityMatters.Survey.LeaderElectionAgents.K24
