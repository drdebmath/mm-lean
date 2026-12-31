module

public import MobilityMatters.Techniques.GraphWalks.UniformRotorRun
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The tour walker: a uniform dispersion program for rings and trees (11 Nov 2026)

One index-free program (`walkProgram`), for every team, every start and every port-labelled
graph.  Every agent is a **walker** or **settled**:

* a **settled** agent never moves and never changes;
* a **walker** on a node with no settled agent, whose label is the smallest of the agents of
  the node, **settles** there;
* every other walker leaves through the port **after its entry port**, `(entry + 1) mod deg`
  (port `0` before its first move), and records as its entry port the port of arrival.

On a ring (`deg = 2`) a walker goes straight on; on a tree its walk is an Euler tour.  A walker
that has not settled after `t` rounds has left behind a settled agent on every node it passed
(`passed`), so the number of distinct nodes among its first `t` positions is at most `k - 1`
(`card_passed_le`).  On a ring the first `n` positions of a walk are distinct, so every agent
is settled after `k` rounds (`TourWalkRing.lean`); on a tree the walk crosses no arc twice in
`2 (n - 1)` steps, so every agent is settled after `2 k` rounds (`TourWalkTree.lean`).

The memory: two values of carried data (the role) and the port register (the entry port).
The program reads the co-located agents (admissible for every communication model but `none`).
-/

namespace MobilityMatters.Survey.Dispersion.TourWalk

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj)

/-! ## The roles and the memory -/

/-- The role of an agent. -/
inductive Role where
  | walker
  | settled
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 2`. -/
def Role.code : Role → Fin 2
  | .walker => 0
  | .settled => 1

/-- The role a code stands for. -/
def roleOf (x : Fin 2) : Role := if x.val = 0 then .walker else .settled

/-- Decoding the code of a role returns the role: `roleOf r.code = r`. -/
@[simp] theorem roleOf_code (r : Role) : roleOf r.code = r := by
  cases r <;> rfl

/-- The memory of an agent: the port register, the code of its role and its label. -/
abbrev Mem (D : ℕ) := GraphAgentMem 2 D

/-- The role of an agent. -/
def role {D : ℕ} (m : Mem D) : Role := roleOf m.mem.data

/-- The port register (the entry port). -/
def ent {D : ℕ} (m : Mem D) : Option (Fin D) := m.mem.entry

/-- The label read as a number. -/
def key {D : ℕ} (m : Mem D) : ℕ := m.label.getD 0

/-- The memory of role `r`, register `e` and label `l`. -/
def mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) : Mem D :=
  ⟨⟨e, r.code⟩, l, ()⟩

/-- The role of `mk D r e l` is `r`. -/
@[simp] theorem role_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    role (mk D r e l) = r := by
  simp [role, mk]

/-- The port register of `mk D r e l` is `e`. -/
@[simp] theorem ent_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    ent (mk D r e l) = e := rfl

/-- The label of `mk D r e l` is `l`. -/
@[simp] theorem label_mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    (mk D r e l).label = l := rfl

/-- An agent whose role is not `settled` is a walker, and conversely. -/
theorem role_ne_settled {D : ℕ} {m : Mem D} : role m ≠ .settled ↔ role m = .walker := by
  cases role m <;> simp

/-- The index of the port after the entry port `e`, at a node of degree `deg`. -/
def nextIdx (deg : ℕ) {D : ℕ} (e : Option (Fin D)) : ℕ :=
  match e with
  | none => 0
  | some x => (x.val + 1) % deg

/-- If the node has a port (`0 < deg`), the index of the port after the entry port is below `deg`. -/
theorem nextIdx_lt {deg : ℕ} {D : ℕ} (e : Option (Fin D)) (h : 0 < deg) : nextIdx deg e < deg := by
  cases e with
  | none => exact h
  | some x => exact Nat.mod_lt _ h

/-- The condition under which a walker settles: every co-located agent is a walker with a
larger label. -/
def SettleCond {D : ℕ} (me : Mem D) (O : Multiset (Mem D)) : Prop :=
  ∀ m ∈ O, role m = .walker ∧ key me < key m

/-! ## The rule -/

/-- **The rule** of the program. -/
noncomputable def rule (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    Mem D × AgentAct (Fin D) :=
  if role me = .settled then (me, .stay)
  else if SettleCond me O then (mk D .settled (ent me) me.label, .stay)
  else if h : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D then
    (mk D .walker (some (arr ⟨nextIdx deg (ent me), h.2⟩)) me.label,
      .leave ⟨nextIdx deg (ent me), h.2⟩)
  else (me, .stay)

section cases
variable {D deg : ℕ} {arr : Fin D → Fin D} {me : Mem D} {O : Multiset (Mem D)}

/-- A settled agent keeps its memory and stays, whatever the co-located agents are. -/
theorem rule_settled (h : role me = .settled) : rule D deg arr me O = (me, .stay) := by
  unfold rule; simp [h]

/-- A walker that meets the settle condition becomes settled with the same register and label, and stays. -/
theorem rule_settle (h : role me = .walker) (hc : SettleCond me O) :
    rule D deg arr me O = (mk D .settled (ent me) me.label, .stay) := by
  unfold rule; simp [h, hc]

/-- A walker that does not meet the settle condition, and whose next port index `p` is a port of the node, leaves through `p`. It stays a walker with the same label and records `arr p`, the port of arrival, as its register. -/
theorem rule_move {p : Fin D} (h : role me = .walker) (hc : ¬ SettleCond me O)
    (hp : p.val = nextIdx deg (ent me)) (hpd : p.val < deg) :
    rule D deg arr me O = (mk D .walker (some (arr p)) me.label, .leave p) := by
  have h1 : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D := ⟨hp ▸ hpd, hp ▸ p.isLt⟩
  have hpe : (⟨nextIdx deg (ent me), h1.2⟩ : Fin D) = p := Fin.ext hp.symm
  unfold rule
  simp only [h, hc, reduceCtorEq, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  simp only [hpe]

/-- A walker that does not meet the settle condition and has no port after its entry port (the next index is not below `deg`) keeps its memory and stays. -/
theorem rule_stuck (h : role me = .walker) (hc : ¬ SettleCond me O)
    (hp : ¬ nextIdx deg (ent me) < deg) : rule D deg arr me O = (me, .stay) := by
  unfold rule
  simp only [h, hc, reduceCtorEq, ↓reduceIte]
  rw [dite_eq_right_of_eq_false (eq_false (fun h' => hp h'.1))]

end cases

/-- The rule never changes the label of an agent. -/
theorem rule_label (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    (rule D deg arr me O).1.label = me.label := by
  unfold rule
  split_ifs <;> rfl

/-! ## The program -/

/-- The default output (dispersion reads no output). -/
def noOutput : AgentOutput := ⟨none, none, none, none⟩

/-- **The uniform program**: one internal state, two values of carried data (the role) and the
port register.  Every agent starts as a walker with an empty register. -/
noncomputable def walkProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 2
  hdata := by norm_num
  init := 0
  initLight := fun _ => ⟨⟨none, Role.code .walker⟩, none, ()⟩
  compute := fun D s v => (s, rule D v.degree v.arrival v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model
other than `none`. Stated unfolded: the legacy `GraphUniformProgram.Admissible axes` is by definition `axes.communication = .none → Silent` (task 89, off the legacy engine). -/
theorem walkProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    axes.communication = .none → walkProgram.Silent := fun hc => absurd hc h

/-! ## The abstract run -/

/-- **A synchronous run of the rule**, from any start. -/
structure Run (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → Mem D
  O : ℕ → Fin k → Multiset (Mem D)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ lt t a = m
  hstep : ∀ t i,
    pos (t + 1) i = moveTo G (pos t i)
      (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).1
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlab0 : ∀ i, (lt 0 i).label = some (lab i)
  hinit : ∀ i, role (lt 0 i) = .walker ∧ ent (lt 0 i) = none

namespace Run

variable {n D k : ℕ} (R : Run n D k)

/-- In every round, the label of agent `i` is `some (R.lab i)`. -/
theorem label_eq (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih => rw [(R.hstep t i).2, rule_label, ih]

/-- In every round, the label of agent `i` read as a number is `R.lab i`. -/
theorem key_eq (t : ℕ) (i : Fin k) : key (R.lt t i) = R.lab i := by
  simp [key, R.label_eq]

/-- The agent is settled. -/
def IsSet (t : ℕ) (a : Fin k) : Prop := role (R.lt t a) = .settled

/-- A settled agent keeps its position and its memory in the next round. -/
theorem settled_step {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.pos (t + 1) a = R.pos t a ∧ R.lt (t + 1) a = R.lt t a := by
  obtain ⟨hp, hl⟩ := R.hstep t a
  rw [rule_settled h] at hp hl
  exact ⟨hp, hl⟩

/-- A settled agent stays settled in every later round, at the same position and with the same memory. -/
theorem settled_le {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    ∀ s, t ≤ s → R.IsSet s a ∧ R.pos s a = R.pos t a ∧ R.lt s a = R.lt t a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := R.settled_step h1
    exact ⟨by unfold IsSet; rw [h5]; exact h1, h4.trans h2, h5.trans h3⟩

/-- An agent that is not settled in round `t` is not settled in any earlier round `s ≤ t`. -/
theorem walker_le {t : ℕ} {a : Fin k} (h : ¬ R.IsSet t a) {s : ℕ} (hs : s ≤ t) :
    ¬ R.IsSet s a := fun h' => h (R.settled_le h' t hs).1

/-- An agent is not settled in round `t` exactly when its role is `walker`. -/
theorem walker_iff {t : ℕ} {a : Fin k} : ¬ R.IsSet t a ↔ role (R.lt t a) = .walker :=
  role_ne_settled

/-- The settle condition, read on the run. -/
theorem settleCond_iff (t : ℕ) (i : Fin k) :
    SettleCond (R.lt t i) (R.O t i) ↔
      ∀ a, a ≠ i → R.pos t a = R.pos t i → ¬ R.IsSet t a ∧ R.lab i < R.lab a := by
  unfold SettleCond
  constructor
  · intro h a ha hp
    have := h _ ((R.hO t i _).2 ⟨a, ha, hp, rfl⟩)
    rw [R.key_eq, R.key_eq] at this
    exact ⟨R.walker_iff.2 this.1, this.2⟩
  · intro h m hm
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).1 hm
    rw [R.key_eq, R.key_eq]
    exact ⟨R.walker_iff.1 (h a ha hp).1, (h a ha hp).2⟩

/-- A walker that settles in round `t` met the settle condition and stayed. -/
theorem settles {t : ℕ} {i : Fin k} (hw : ¬ R.IsSet t i) (hs : R.IsSet (t + 1) i) :
    SettleCond (R.lt t i) (R.O t i) ∧ R.pos (t + 1) i = R.pos t i := by
  have hw' := R.walker_iff.1 hw
  obtain ⟨hp, hl⟩ := R.hstep t i
  by_cases hc : SettleCond (R.lt t i) (R.O t i)
  · rw [rule_settle hw' hc] at hp
    exact ⟨hc, hp⟩
  · exfalso
    unfold IsSet at hs
    rw [hl] at hs
    by_cases hd : nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) < R.G.degree (R.pos t i)
    · have hd' : nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) < D :=
        lt_of_lt_of_le hd (R.G.degree_le _)
      rw [rule_move (p := ⟨_, hd'⟩) hw' hc rfl hd] at hs
      simp at hs
    · rw [rule_stuck hw' hc hd] at hs
      rw [hw'] at hs
      exact absurd hs (by decide)

/-- A walker that does not settle in round `t` moves through the port after its entry port
(when the node has a port). -/
theorem moves {t : ℕ} {i : Fin k} (hw : ¬ R.IsSet (t + 1) i)
    (hdeg : 0 < R.G.degree (R.pos t i)) :
    ∃ p : Fin D, p.val = nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) ∧
      p.val < R.G.degree (R.pos t i) ∧
      R.pos (t + 1) i = R.G.nbr (R.pos t i) p ∧
      ent (R.lt (t + 1) i) = some (R.G.rev (R.pos t i) p) := by
  have hw0 : ¬ R.IsSet t i := R.walker_le hw (Nat.le_succ t)
  have hw' := R.walker_iff.1 hw0
  have hc : ¬ SettleCond (R.lt t i) (R.O t i) := by
    intro hc
    apply hw
    unfold IsSet
    rw [(R.hstep t i).2, rule_settle hw' hc]
    simp
  have hd := nextIdx_lt (ent (R.lt t i)) hdeg
  have hd' : nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) < D :=
    lt_of_lt_of_le hd (R.G.degree_le _)
  refine ⟨⟨_, hd'⟩, rfl, hd, ?_, ?_⟩
  · rw [(R.hstep t i).1, rule_move (p := ⟨_, hd'⟩) hw' hc rfl hd]; rfl
  · rw [(R.hstep t i).2, rule_move (p := ⟨_, hd'⟩) hw' hc rfl hd]; rfl

/-- **A walker that does not settle in round `t` leaves a settled agent behind**: after the
round, some other settled agent stands on the node it was on. -/
theorem passed {t : ℕ} {i : Fin k} (hw : ¬ R.IsSet (t + 1) i) :
    ∃ a, a ≠ i ∧ R.IsSet (t + 1) a ∧ R.pos (t + 1) a = R.pos t i := by
  have hw0 : ¬ R.IsSet t i := R.walker_le hw (Nat.le_succ t)
  have hc : ¬ SettleCond (R.lt t i) (R.O t i) := by
    intro hc
    apply hw
    unfold IsSet
    rw [(R.hstep t i).2, rule_settle (R.walker_iff.1 hw0) hc]
    simp
  rw [R.settleCond_iff] at hc
  by_cases hs : ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ R.IsSet t a
  · obtain ⟨a, ha, hp, hset⟩ := hs
    obtain ⟨h1, -⟩ := R.settled_step hset
    exact ⟨a, ha, (R.settled_le hset (t + 1) (Nat.le_succ t)).1, h1.trans hp⟩
  · push Not at hs
    -- all co-located agents are walkers; one of them has a smaller label
    push Not at hc
    obtain ⟨a, ha, hpa, hlab⟩ := hc
    have hla : R.lab a < R.lab i := by
      have := hlab (fun h => hs a ha hpa h)
      have hne : R.lab a ≠ R.lab i := fun h => ha (R.hlab h)
      omega
    let T := Finset.univ.filter (fun b => R.pos t b = R.pos t i)
    have haT : a ∈ T := by simp [T, hpa]
    obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image R.lab ⟨a, haT⟩
    have hjpos : R.pos t j = R.pos t i := by simpa [T] using hjT
    have hji : j ≠ i := by
      rintro rfl
      exact absurd (hjmin a haT) (by omega)
    have hjw : ¬ R.IsSet t j := fun h => hs j hji hjpos h
    have hjc : SettleCond (R.lt t j) (R.O t j) := by
      rw [R.settleCond_iff]
      intro b hb hbp
      have hbT : b ∈ T := by simp [T, hbp, hjpos]
      refine ⟨?_, ?_⟩
      · by_cases hbi : b = i
        · rw [hbi]; exact hw0
        · exact fun h => hs b hbi (hbp.trans hjpos) h
      · have h1 := hjmin b hbT
        have hne : R.lab j ≠ R.lab b := fun h => hb (R.hlab h).symm
        omega
    have hjw' := R.walker_iff.1 hjw
    refine ⟨j, hji, ?_, ?_⟩
    · unfold IsSet
      rw [(R.hstep t j).2, rule_settle hjw' hjc]
      simp
    · rw [(R.hstep t j).1, rule_settle hjw' hjc]
      exact hjpos

/-- **At most one settled agent per node.** -/
theorem uniq (t : ℕ) : ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b := by
  induction t with
  | zero =>
    intro a _ ha
    exfalso
    unfold IsSet at ha
    rw [(R.hinit a).1] at ha
    exact absurd ha (by decide)
  | succ t ih =>
    intro a b ha hb hab
    by_cases ha0 : R.IsSet t a <;> by_cases hb0 : R.IsSet t b
    · rw [(R.settled_step ha0).1, (R.settled_step hb0).1] at hab
      exact ih a b ha0 hb0 hab
    · obtain ⟨hc, hp⟩ := R.settles hb0 hb
      rw [(R.settled_step ha0).1, hp] at hab
      by_contra hne
      exact ((R.settleCond_iff t b).1 hc a hne hab).1 ha0
    · obtain ⟨hc, hp⟩ := R.settles ha0 ha
      rw [(R.settled_step hb0).1, hp] at hab
      by_contra hne
      exact ((R.settleCond_iff t a).1 hc b (Ne.symm hne) hab.symm).1 hb0
    · obtain ⟨hca, hpa⟩ := R.settles ha0 ha
      obtain ⟨hcb, hpb⟩ := R.settles hb0 hb
      rw [hpa, hpb] at hab
      by_contra hne
      have h1 := ((R.settleCond_iff t a).1 hca b (Ne.symm hne) hab.symm).2
      have h2 := ((R.settleCond_iff t b).1 hcb a hne hab).2
      omega

/-- **The nodes a walker passed are at most `k - 1`.**  If the agent `i` is not settled at
round `t`, the nodes it stood on in the rounds `0, …, t - 1` each hold another settled agent. -/
theorem card_passed_le {t : ℕ} {i : Fin k} (hw : ¬ R.IsSet t i) :
    ((Finset.range t).image (fun s => R.pos s i)).card ≤ k - 1 := by
  set S := (Finset.range t).image (fun s => R.pos s i)
  have hex : ∀ v ∈ S, ∃ a, a ≠ i ∧ R.IsSet t a ∧ R.pos t a = v := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_range] at hs
    obtain ⟨a, ha, hset, hp⟩ := R.passed (R.walker_le hw (show s + 1 ≤ t by omega))
    obtain ⟨h1, h2, -⟩ := R.settled_le hset t (by omega)
    exact ⟨a, ha, h1, h2.trans hp⟩
  haveI : Nonempty (Fin k) := ⟨i⟩
  choose! g hg using hex
  have hmaps : ∀ v ∈ S, g v ∈ (Finset.univ.erase i) := by
    intro v hv
    exact Finset.mem_erase.2 ⟨(hg v hv).1, Finset.mem_univ _⟩
  have hinj : Set.InjOn g S := by
    intro v hv v' hv' h
    have h1 := (hg v hv).2.2
    have h2 := (hg v' hv').2.2
    rw [← h1, ← h2, h]
  have := Finset.card_le_card_of_injOn g hmaps hinj
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this

/-- **The register is a port of the node**. -/
theorem ent_valid (t : ℕ) (i : Fin k) :
    ∀ q, ent (R.lt t i) = some q → q.val < R.G.degree (R.pos t i) := by
  induction t with
  | zero => intro q hq; rw [(R.hinit i).2] at hq; exact absurd hq (by simp)
  | succ t ih =>
    intro q hq
    by_cases hs : R.IsSet t i
    · obtain ⟨h1, h2⟩ := R.settled_step hs
      rw [h2] at hq; rw [h1]; exact ih q hq
    · have hw' := R.walker_iff.1 hs
      by_cases hc : SettleCond (R.lt t i) (R.O t i)
      · have h2 := (R.hstep t i).2
        have h1 := (R.hstep t i).1
        rw [rule_settle hw' hc] at h1 h2
        rw [h2] at hq; rw [h1]; exact ih q hq
      · by_cases hd : nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) <
            R.G.degree (R.pos t i)
        · have hd' : nextIdx (R.G.degree (R.pos t i)) (ent (R.lt t i)) < D :=
            lt_of_lt_of_le hd (R.G.degree_le _)
          have h2 := (R.hstep t i).2
          have h1 := (R.hstep t i).1
          rw [rule_move (p := ⟨_, hd'⟩) hw' hc rfl hd] at h1 h2
          rw [h2] at hq; rw [h1]
          simp only [ent_mk, Option.some.injEq] at hq
          rw [← hq]
          exact R.G.rev_valid _ _ hd
        · have h2 := (R.hstep t i).2
          have h1 := (R.hstep t i).1
          rw [rule_stuck hw' hc hd] at h1 h2
          rw [h2] at hq; rw [h1]; exact ih q hq

/-- **Once every agent is settled, the agents are on distinct nodes for ever.** -/
theorem final {T : ℕ} (h : ∀ i, R.IsSet T i) :
    (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧ ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a := by
  refine ⟨fun a b hab hp => hab (R.uniq T a b (h a) (h b) hp), fun t ht a => ?_⟩
  exact (R.settled_le (h a) t ht).2.1

end Run

end MobilityMatters.Survey.Dispersion.TourWalk
