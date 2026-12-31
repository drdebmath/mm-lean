module

public import MobilityMatters.Techniques.GraphDFS.IDDFS
public import MobilityMatters.Techniques.GraphWalks.TourWalkTree

@[expose] public section

/-!
# The ID-DFS walker: the abstract run, with at most one crash

`IRun` is a synchronous run of `IDDFS.rule` on a port-labelled graph, from any start, with at
most one crashed agent (it follows the rule until its crash round `tc` and is frozen afterwards:
same node, same record, still visible).  This file proves the facts that do not depend on the
DFS of a walker:

* the parity bit of an agent that follows the rule is `bodd t` (`par_eq`); the crashed agent
  shows the parity of its crash round forever (`ghost_par`);
* a settled agent never moves and stays settled (`set_le`); at most one settled agent per node
  (`uniq`);
* **a walker waits at most two rounds on a node without a settled agent** (`probe_res`): in one of
  two consecutive rounds every co-located agent that shows the current parity follows the rule,
  and the smallest of them settles (`fill`).

Moved verbatim (same namespace, same names) on 18 Dec 2026 from `MobilityMatters/Survey/Dispersion/IDDFSRun.lean` (hub task 4674,
technique layer): more than one family uses it.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFS

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)
open MobilityMatters.Survey.Dispersion.CoverDFS (arrN toAct)

variable {n D k : ℕ}

/-! ## Ports as numbers -/

/-- The neighbour through the port `q` (a number). -/
def nb (G : PortGraph (Fin n) D) (v : Fin n) (q : ℕ) : Fin n :=
  if h : q < D then G.nbr v ⟨q, h⟩ else v

/-- The arrival port of the port `q` (a number). -/
def rv (G : PortGraph (Fin n) D) (v : Fin n) (q : ℕ) : ℕ := arrN D (G.rev v) q

/-- The node an action leads to. -/
def mv (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct ℕ → Fin n
  | .leave q => nb G v q
  | _ => v

/-- Going through a port `q` below the degree of `v` and then through the arrival port `rv G v q` leads back to `v`, and the arrival port is below the degree of the neighbour. -/
theorem nb_back (G : PortGraph (Fin n) D) (v : Fin n) {q : ℕ} (hq : q < G.degree v) :
    nb G (nb G v q) (rv G v q) = v ∧ rv G v q < G.degree (nb G v q) := by
  have hqD : q < D := lt_of_lt_of_le hq (G.degree_le v)
  have hv := G.rev_valid v ⟨q, hqD⟩ hq
  have hrD : (G.rev v ⟨q, hqD⟩).val < D := (G.rev v ⟨q, hqD⟩).isLt
  simp only [nb, rv, arrN, dif_pos hqD, dif_pos hrD]
  exact ⟨G.rev_spec v ⟨q, hqD⟩ hq, hv⟩

/-- The arrival port of the arrival port is the original port: for `q` below the degree of `v`, `rv G (nb G v q) (rv G v q) = q`. -/
theorem rv_rv (G : PortGraph (Fin n) D) (v : Fin n) {q : ℕ} (hq : q < G.degree v) :
    rv G (nb G v q) (rv G v q) = q := by
  have hqD : q < D := lt_of_lt_of_le hq (G.degree_le v)
  have hrD : (G.rev v ⟨q, hqD⟩).val < D := (G.rev v ⟨q, hqD⟩).isLt
  simp only [nb, rv, arrN, dif_pos hqD, dif_pos hrD]
  rw [TourWalkTree.rev_rev G v ⟨q, hqD⟩ hq]

/-- Two ports `p`, `q` below the degree of `v` that lead to the same neighbour are equal (the port numbering is injective on the ports in use). -/
theorem nb_inj (G : PortGraph (Fin n) D) (v : Fin n) {p q : ℕ} (hp : p < G.degree v)
    (hq : q < G.degree v) (h : nb G v p = nb G v q) : p = q := by
  have hpD : p < D := lt_of_lt_of_le hp (G.degree_le v)
  have hqD : q < D := lt_of_lt_of_le hq (G.degree_le v)
  simp only [nb, dif_pos hpD, dif_pos hqD] at h
  by_contra hne
  exact G.nbr_inj v ⟨p, hpD⟩ ⟨q, hqD⟩ hp hq (fun h' => hne (by simpa using h')) h

/-- If `b` is port-adjacent to `a` (`PAdj G a b`), then some port `q` below the degree of `a` leads to `b`, that is `nb G a q = b`. -/
theorem padj_nb {G : PortGraph (Fin n) D} {a b : Fin n} (h : PAdj G a b) :
    ∃ q, q < G.degree a ∧ nb G a q = b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.val, hq, by simp [nb, q.isLt]⟩

/-! ## The run -/

/-- What an agent reads of the co-located agents: their labels and records. -/
noncomputable def obs (lab : Fin k → ℕ) (pos : Fin k → Fin n) (rc : Fin k → St) (i : Fin k) :
    Multiset (ℕ × St) :=
  (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i)).val.map (fun a => (lab a, rc a))

/-- The outcome of the rule for the agent `i`. -/
noncomputable def out (G : PortGraph (Fin n) D) (lab : Fin k → ℕ) (pos : Fin k → Fin n)
    (rc : Fin k → St) (i : Fin k) : St × AgentAct ℕ :=
  rule (G.degree (pos i)) (rv G (pos i)) (lab i, rc i) (obs lab pos rc i)

/-- **A synchronous run of the rule, with at most one crash.** -/
structure IRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → St
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabk : ∀ a, lab a < k
  crashed : Set (Fin k)
  hsub : crashed.Subsingleton
  tc : Fin k → ℕ
  hstep : ∀ t i, (i ∉ crashed ∨ t < tc i) →
    pos (t + 1) i = mv G (pos t i) (out G lab (pos t) (rc t) i).2 ∧
    rc (t + 1) i = (out G lab (pos t) (rc t) i).1
  hfrozen : ∀ t i, i ∈ crashed → tc i ≤ t → pos (t + 1) i = pos t i ∧ rc (t + 1) i = rc t i
  hinit : ∀ i, rc 0 i = {}
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace IRun

variable (R : IRun n D k)

/-- The agent follows the rule in round `t`. -/
def Fol (t : ℕ) (i : Fin k) : Prop := i ∉ R.crashed ∨ t < R.tc i

/-- In every round an agent either follows the rule, or it is the crashed agent and its crash round has passed (`tc i ≤ t`). -/
theorem fol_or_frozen (t : ℕ) (i : Fin k) : R.Fol t i ∨ (i ∈ R.crashed ∧ R.tc i ≤ t) := by
  unfold Fol
  by_cases h : i ∈ R.crashed
  · by_cases h2 : t < R.tc i
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h, by omega⟩
  · exact Or.inl (Or.inl h)

/-- Membership in what agent `i` reads in round `t`: a pair `m` is read exactly when it is `(label, record)` of some other agent `a ≠ i` on the node of `i`. -/
theorem mem_obs {t : ℕ} {i : Fin k} {m : ℕ × St} :
    m ∈ obs R.lab (R.pos t) (R.rc t) i ↔
      ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ (R.lab a, R.rc t a) = m := by
  unfold obs
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

/-! ## Parity -/

/-- Parity invariant: in round `t`, an agent that is not crashed, or whose crash round is not before `t` (`t ≤ tc i`), has the parity bit `Nat.bodd t` in its record. -/
theorem par_eq : ∀ t i, (i ∉ R.crashed ∨ t ≤ R.tc i) → (R.rc t i).par = Nat.bodd t := by
  intro t
  induction t with
  | zero => intro i _; rw [R.hinit i]; rfl
  | succ t ih =>
    intro i h
    have hf : R.Fol t i := h.imp id (fun h => by omega)
    rw [(R.hstep t i hf).2, out, rule_par, ih i (h.imp id (fun h => by omega)), Nat.bodd_succ]

/-- A crashed agent `i` keeps, from its crash round `tc i` on, the same node and the same record it had in round `tc i`. -/
theorem frozen_le {i : Fin k} (hi : i ∈ R.crashed) {t : ℕ} (ht : R.tc i ≤ t) :
    R.pos t i = R.pos (R.tc i) i ∧ R.rc t i = R.rc (R.tc i) i := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t ht ih =>
    obtain ⟨h1, h2⟩ := R.hfrozen t i hi ht
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- A crashed agent shows, from its crash round on, the parity bit of its crash round, `Nat.bodd (tc i)`, forever. -/
theorem ghost_par {i : Fin k} (hi : i ∈ R.crashed) {t : ℕ} (ht : R.tc i ≤ t) :
    (R.rc t i).par = Nat.bodd (R.tc i) := by
  rw [(R.frozen_le hi ht).2]; exact R.par_eq _ i (Or.inr le_rfl)

/-! ## Settled agents -/

/-- The agent is settled. -/
def IsSet (t : ℕ) (a : Fin k) : Prop := (R.rc t a).set = true

/-- One round: a settled agent stays settled and does not move (whether it follows the rule or is frozen by its crash). -/
theorem set_step {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.IsSet (t + 1) a ∧ R.pos (t + 1) a = R.pos t a := by
  rcases R.fol_or_frozen t a with hf | ⟨hc, ht⟩
  · obtain ⟨h1, h2⟩ := R.hstep t a hf
    rw [out, rule_settled (me := (R.lab a, R.rc t a)) h] at h1 h2
    exact ⟨by unfold IsSet; rw [h2]; exact h, h1⟩
  · obtain ⟨h1, h2⟩ := R.hfrozen t a hc ht
    exact ⟨by unfold IsSet; rw [h2]; exact h, h1⟩

/-- A settled agent stays settled and at the same node in every later round `s ≥ t`. -/
theorem set_le {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    ∀ s, t ≤ s → R.IsSet s a ∧ R.pos s a = R.pos t a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2⟩ := R.set_step ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- Contrapositive of `set_le`: an agent that is not settled in round `t` was not settled in any earlier round `s ≤ t`. -/
theorem nset_le {t : ℕ} {a : Fin k} (h : ¬ R.IsSet t a) {s : ℕ} (hs : s ≤ t) :
    ¬ R.IsSet s a := fun h' => h (R.set_le h' t hs).1

/-- **What the rule does when it settles an agent.** -/
theorem rule_set_true {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × St} {O : Multiset (ℕ × St)}
    (hme : me.2.set = false) (h : (rule deg arr me O).1.set = true) :
    sLab O = none ∧ (∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1) ∧
      (rule deg arr me O).2 = .stay := by
  rcases hs : sLab O with _ | x
  · by_cases hc : ∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1
    · exact ⟨rfl, hc, by rw [rule_settle hme hs hc]⟩
    · rw [rule_wait hme hs hc] at h; simp [flip, hme] at h
  · exfalso
    cases hm : me.2.md
    case true =>
      by_cases hn : me.2.nx < deg
      · rw [rule_probe hme hs hm hn] at h; simp [flip, hme] at h
      · rcases hst : me.2.stk with _ | ⟨p, rest⟩
        · rw [rule_root hme hs hm hn hst] at h; simp [flip, hme] at h
        · rw [rule_pop hme hs hm hn hst] at h; simp [flip, hme] at h
    case false =>
      cases hv : me.2.vis.testBit x
      case true =>
        rcases hr : me.2.rp with _ | p
        · rw [rule_back_none hme hs hm hv hr] at h; simp [flip, hme] at h
        · rw [rule_back hme hs hm hv hr] at h; simp [flip, hme] at h
      case false => rw [rule_new hme hs hm hv] at h; simp [newRec, flip, hme] at h

/-- Agent `i` reads a record that shows settled among the co-located agents exactly when some other agent `a ≠ i` on the node of `i` is settled. -/
theorem obs_set_iff {t : ℕ} {i : Fin k} :
    (∃ m ∈ obs R.lab (R.pos t) (R.rc t) i, m.2.set = true) ↔
      ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ R.IsSet t a := by
  constructor
  · rintro ⟨m, hm, hs⟩
    obtain ⟨a, h1, h2, rfl⟩ := R.mem_obs.1 hm
    exact ⟨a, h1, h2, hs⟩
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨_, R.mem_obs.2 ⟨a, h1, h2, rfl⟩, h3⟩

/-- **A walker that settles** followed the rule, saw no settled agent, was the smallest of the
agents showing its parity, and stayed. -/
theorem settles {t : ℕ} {a : Fin k} (hn : ¬ R.IsSet t a) (hs : R.IsSet (t + 1) a) :
    R.Fol t a ∧ (¬ ∃ b, b ≠ a ∧ R.pos t b = R.pos t a ∧ R.IsSet t b) ∧
      (∀ b, b ≠ a → R.pos t b = R.pos t a → (R.rc t b).par = (R.rc t a).par →
        R.lab a < R.lab b) ∧ R.pos (t + 1) a = R.pos t a := by
  rcases R.fol_or_frozen t a with hf | ⟨hc, ht⟩
  · obtain ⟨h1, h2⟩ := R.hstep t a hf
    have hset : (R.rc t a).set = false := by
      unfold IsSet at hn; simpa using hn
    have h3 : (out R.G R.lab (R.pos t) (R.rc t) a).1.set = true := by
      unfold IsSet at hs; rw [h2] at hs; exact hs
    obtain ⟨hl, hc, hact⟩ := rule_set_true (me := (R.lab a, R.rc t a)) hset h3
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro hex
      have := (R.obs_set_iff).2 hex
      unfold sLab at hl
      rw [dif_pos this] at hl
      cases hl
    · intro b hb hp hpar
      exact hc _ (R.mem_obs.2 ⟨b, hb, hp, rfl⟩) hpar
    · rw [h1]
      have : (out R.G R.lab (R.pos t) (R.rc t) a).2 = .stay := hact
      rw [this]; rfl
  · exfalso
    obtain ⟨-, h2⟩ := R.hfrozen t a hc ht
    unfold IsSet at hn hs; rw [h2] at hs; exact hn hs

/-- **At most one settled agent per node.** -/
theorem uniq (t : ℕ) : ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b := by
  induction t with
  | zero =>
    intro a _ ha
    exfalso
    unfold IsSet at ha
    rw [R.hinit a] at ha
    exact absurd ha (by decide)
  | succ t ih =>
    intro a b ha hb hab
    by_cases ha0 : R.IsSet t a <;> by_cases hb0 : R.IsSet t b
    · rw [(R.set_step ha0).2, (R.set_step hb0).2] at hab
      exact ih a b ha0 hb0 hab
    · obtain ⟨-, hno, -, hp⟩ := R.settles hb0 hb
      rw [(R.set_step ha0).2, hp] at hab
      by_contra hne
      exact hno ⟨a, hne, hab, ha0⟩
    · obtain ⟨-, hno, -, hp⟩ := R.settles ha0 ha
      rw [(R.set_step hb0).2, hp] at hab
      by_contra hne
      exact hno ⟨b, fun h => hne h.symm, hab.symm, hb0⟩
    · obtain ⟨hfa, -, hca, hpa⟩ := R.settles ha0 ha
      obtain ⟨hfb, -, hcb, hpb⟩ := R.settles hb0 hb
      rw [hpa, hpb] at hab
      by_contra hne
      have hpar : (R.rc t b).par = (R.rc t a).par := by
        rw [R.par_eq t b (hfb.imp id le_of_lt), R.par_eq t a (hfa.imp id le_of_lt)]
      have h1 := hca b (fun h => hne h.symm) hab.symm hpar
      have h2 := hcb a hne hab hpar.symm
      omega

/-- The label of the settled agent at the node of `i`, read by the rule. -/
theorem sLab_obs {t : ℕ} {i a : Fin k} (hai : a ≠ i) (hp : R.pos t a = R.pos t i)
    (ha : R.IsSet t a) : sLab (obs R.lab (R.pos t) (R.rc t) i) = some (R.lab a) := by
  apply sLab_some ((R.obs_set_iff).2 ⟨a, hai, hp, ha⟩)
  intro m hm hs
  obtain ⟨b, -, hbp, rfl⟩ := R.mem_obs.1 hm
  rw [R.uniq t b a hs ha (hbp.trans hp.symm)]

/-- If no other agent on the node of `i` is settled in round `t`, the rule reads no settled label there: `sLab` of the observation is `none`. -/
theorem sLab_obs_none {t : ℕ} {i : Fin k}
    (h : ¬ ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ R.IsSet t a) :
    sLab (obs R.lab (R.pos t) (R.rc t) i) = none :=
  sLab_none (fun hex => h ((R.obs_set_iff).1 hex))

/-! ## Waiting on an empty node -/

/-- The record without its parity bit. -/
def core (s : St) : St := { s with par := false }

/-- Flipping the parity bit does not change the record without its parity bit: `core (flip s) = core s`. -/
@[simp] theorem core_flip (s : St) : core (flip s) = core s := by cases s; rfl

/-- **One round on a node without a settled agent**: the walker settles, or it stays with the
same record (up to the parity bit). -/
theorem wait_step {r : ℕ} {i : Fin k} (hi : i ∉ R.crashed) (hn : ¬ R.IsSet r i)
    (hno : ¬ ∃ a, a ≠ i ∧ R.pos r a = R.pos r i ∧ R.IsSet r a) :
    R.IsSet (r + 1) i ∨ (R.pos (r + 1) i = R.pos r i ∧ R.rc (r + 1) i = flip (R.rc r i)) := by
  obtain ⟨h1, h2⟩ := R.hstep r i (Or.inl hi)
  have hset : (R.rc r i).set = false := by unfold IsSet at hn; simpa using hn
  have hl := R.sLab_obs_none hno
  by_cases hc : ∀ a ∈ obs R.lab (R.pos r) (R.rc r) i, a.2.par = (R.rc r i).par → R.lab i < a.1
  · left
    unfold IsSet
    rw [h2, out, rule_settle (me := (R.lab i, R.rc r i)) hset hl hc]
  · right
    rw [out, rule_wait (me := (R.lab i, R.rc r i)) hset hl hc] at h1 h2
    exact ⟨h1, h2⟩

/-- **The smallest agent showing the current parity settles**, in a round where all of them
follow the rule. -/
theorem fill {r : ℕ} {i : Fin k} {u : Fin n} (hi : i ∉ R.crashed) (hpos : R.pos r i = u)
    (hni : ¬ R.IsSet r i) (hnone : ∀ a, R.pos r a = u → ¬ R.IsSet r a)
    (hclean : ∀ a, R.pos r a = u → (R.rc r a).par = Nat.bodd r → R.Fol r a) :
    ∃ a, R.pos (r + 1) a = u ∧ R.IsSet (r + 1) a := by
  let T := Finset.univ.filter (fun a => R.pos r a = u ∧ (R.rc r a).par = Nat.bodd r)
  have hiT : i ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpos, R.par_eq r i (Or.inl hi)⟩
  obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image R.lab ⟨i, hiT⟩
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjT
  obtain ⟨hju, hjpar⟩ := hjT
  have hjf := hclean j hju hjpar
  obtain ⟨h1, h2⟩ := R.hstep r j hjf
  have hset : (R.rc r j).set = false := by
    have := hnone j hju; unfold IsSet at this; simpa using this
  have hl : sLab (obs R.lab (R.pos r) (R.rc r) j) = none := by
    apply R.sLab_obs_none
    rintro ⟨a, -, hap, has⟩
    exact hnone a (hap.trans hju) has
  have hc : ∀ m ∈ obs R.lab (R.pos r) (R.rc r) j, m.2.par = (R.rc r j).par → R.lab j < m.1 := by
    intro m hm hpar
    obtain ⟨a, haj, hap, rfl⟩ := R.mem_obs.1 hm
    have haT : a ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hap.trans hju, hpar.trans hjpar⟩
    have := hjmin a haT
    have hne : R.lab j ≠ R.lab a := fun h => haj (R.hlab h).symm
    show R.lab j < R.lab a
    omega
  rw [out, rule_settle (me := (R.lab j, R.rc r j)) hset hl hc] at h1 h2
  exact ⟨j, by rw [h1]; exact hju, by unfold IsSet; rw [h2]⟩

/-- **Of two consecutive rounds, one is clean**: every agent of the node that shows the current
parity follows the rule. -/
theorem clean_round (s : ℕ) (u : Fin n) :
    ∃ r, s ≤ r ∧ r ≤ s + 1 ∧
      ∀ a, R.pos r a = u → (R.rc r a).par = Nat.bodd r → R.Fol r a := by
  by_cases hg : ∃ g ∈ R.crashed, R.tc g ≤ s
  · obtain ⟨g, hg, hgs⟩ := hg
    obtain ⟨r, hr1, hr2, hr⟩ : ∃ r, s ≤ r ∧ r ≤ s + 1 ∧ Nat.bodd r ≠ Nat.bodd (R.tc g) := by
      by_cases h : Nat.bodd s = Nat.bodd (R.tc g)
      · exact ⟨s + 1, by omega, le_rfl, by rw [Nat.bodd_succ, h]; cases Nat.bodd (R.tc g) <;> decide⟩
      · exact ⟨s, le_rfl, by omega, h⟩
    refine ⟨r, hr1, hr2, fun a _ hpar => ?_⟩
    rcases R.fol_or_frozen r a with hf | ⟨hc, ht⟩
    · exact hf
    · exfalso
      have hag : a = g := R.hsub hc hg
      subst hag
      rw [R.ghost_par hc ht] at hpar
      exact hr hpar.symm
  · push Not at hg
    refine ⟨s, le_rfl, by omega, fun a _ _ => ?_⟩
    by_cases hc : a ∈ R.crashed
    · exact Or.inr (hg a hc)
    · exact Or.inl hc

/-- **Probe resolution**: a walker on a node waits at most two rounds; then it has settled, or a
settled agent stands on the node; meanwhile it keeps its node and its record (up to parity). -/
theorem probe_res {i : Fin k} (hi : i ∉ R.crashed) {s : ℕ} (hns : ¬ R.IsSet s i) :
    ∃ r, s ≤ r ∧ r ≤ s + 2 ∧
      (∀ r', s ≤ r' → r' ≤ r → R.pos r' i = R.pos s i ∧ core (R.rc r' i) = core (R.rc s i)) ∧
      (R.IsSet (r + 1) i ∨ ∃ a, a ≠ i ∧ R.pos r a = R.pos s i ∧ R.IsSet r a) := by
  have here : ∀ r', s ≤ r' → r' ≤ s → R.pos r' i = R.pos s i ∧
      core (R.rc r' i) = core (R.rc s i) := fun r' h1 h2 => by
    rw [show r' = s by omega]; exact ⟨rfl, rfl⟩
  by_cases hA : ∃ a, a ≠ i ∧ R.pos s a = R.pos s i ∧ R.IsSet s a
  · exact ⟨s, le_rfl, by omega, here, Or.inr hA⟩
  rcases R.wait_step hi hns hA with h1 | ⟨hp1, hr1⟩
  · exact ⟨s, le_rfl, by omega, here, Or.inl h1⟩
  have hns1 : ¬ R.IsSet (s + 1) i := by
    unfold IsSet; rw [hr1]; simpa [flip, IsSet] using hns
  have here1 : ∀ r', s ≤ r' → r' ≤ s + 1 → R.pos r' i = R.pos s i ∧
      core (R.rc r' i) = core (R.rc s i) := fun r' h1 h2 => by
    rcases Nat.lt_or_ge r' (s + 1) with h | h
    · exact here r' h1 (by omega)
    · rw [show r' = s + 1 by omega, hp1, hr1, core_flip]; exact ⟨rfl, rfl⟩
  by_cases hA1 : ∃ a, a ≠ i ∧ R.pos (s + 1) a = R.pos (s + 1) i ∧ R.IsSet (s + 1) a
  · obtain ⟨a, h1, h2, h3⟩ := hA1
    exact ⟨s + 1, by omega, by omega, here1, Or.inr ⟨a, h1, h2.trans hp1, h3⟩⟩
  rcases R.wait_step hi hns1 hA1 with h2 | ⟨hp2, hr2⟩
  · exact ⟨s + 1, by omega, by omega, here1, Or.inl h2⟩
  have here2 : ∀ r', s ≤ r' → r' ≤ s + 2 → R.pos r' i = R.pos s i ∧
      core (R.rc r' i) = core (R.rc s i) := fun r' h1 h2 => by
    rcases Nat.lt_or_ge r' (s + 2) with h | h
    · exact here1 r' h1 (by omega)
    · rw [show r' = s + 2 by omega, hp2, hp1, hr2, core_flip, hr1, core_flip]; exact ⟨rfl, rfl⟩
  have hns2 : ¬ R.IsSet (s + 2) i := by
    unfold IsSet; rw [hr2]; simpa [flip, IsSet] using hns1
  refine ⟨s + 2, by omega, le_rfl, here2, Or.inr ?_⟩
  obtain ⟨r0, h0a, h0b, hcl⟩ := R.clean_round s (R.pos s i)
  have hpr0 : R.pos r0 i = R.pos s i := (here1 r0 h0a h0b).1
  have hnr0 : ¬ R.IsSet r0 i := R.nset_le hns1 h0b
  have hnone : ∀ a, R.pos r0 a = R.pos s i → ¬ R.IsSet r0 a := by
    intro a hap has
    by_cases hai : a = i
    · subst hai; exact hnr0 has
    rcases Nat.lt_or_ge r0 (s + 1) with h | h
    · rw [show r0 = s by omega] at hap has
      exact hA ⟨a, hai, hap, has⟩
    · rw [show r0 = s + 1 by omega] at hap has
      exact hA1 ⟨a, hai, hap.trans hp1.symm, has⟩
  obtain ⟨a, hap, has⟩ := R.fill hi hpr0 hnr0 hnone hcl
  obtain ⟨h1, h2⟩ := R.set_le has (s + 2) (by omega)
  refine ⟨a, fun h => ?_, h2.trans hap, h1⟩
  subst h; exact hns2 h1

end IRun

end MobilityMatters.Survey.Dispersion.IDDFS
