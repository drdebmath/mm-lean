module

public import MobilityMatters.Techniques.GraphWalks.UniformRotor

@[expose] public section

/-!
# The handshake rotor-router disperses: the abstract run

`RotorRun` is a run of the rule `UniformRotor.rule` on a port-labelled graph: positions,
memories, a **fair** schedule (every agent is activated infinitely often), the memories of
the co-located agents, unique labels, `k ≤ n` and a connected graph.  The theorem
`RotorRun.disperses` says that the agents eventually occupy pairwise distinct nodes and stay
there.  The engine runs of the generated models are such runs (`UniformRotorSolver.lean`).
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotor

open Classical
open MobilityMatters.Graphs.AgentsRound

/-- The node an action leads to. -/
def moveTo {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave q => G.nbr v q
  | .terminate => v

/-- Two nodes joined by a port of the first. -/
def PAdj {n D : ℕ} (G : PortGraph (Fin n) D) (a b : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree a ∧ G.nbr a q = b

/-- **A run of the rule.** -/
structure RotorRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → Mem D
  act : ℕ → Set (Fin k)
  O : ℕ → Fin k → Multiset (Mem D)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ lt t a = m
  hact : ∀ t i, i ∈ act t →
    pos (t + 1) i = moveTo G (pos t i) (rule D (G.degree (pos t i)) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (rule D (G.degree (pos t i)) (lt t i) (O t i)).1
  hidle : ∀ t i, i ∉ act t → pos (t + 1) i = pos t i ∧ lt (t + 1) i = lt t i
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlab0 : ∀ i, (lt 0 i).label = some (lab i)
  hinit : ∀ i, role (lt 0 i) = .fresh
  hfair : ∀ i t, ∃ s, t ≤ s ∧ i ∈ act s
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace RotorRun

variable {n D k : ℕ} (R : RotorRun n D k)

/-! ## Labels and the co-located agents -/

/-- The label of an agent never changes: at every round `t` the memory of agent `i` carries the label `some (R.lab i)`.  Proved by induction on `t` (initial labels, `rule_label` for activated agents, idle agents keep their memory). -/
theorem label_eq (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih =>
    by_cases ha : i ∈ R.act t
    · rw [(R.hact t i ha).2, rule_label, ih]
    · rw [(R.hidle t i ha).2, ih]

/-- The comparison key of the memory of agent `i` at round `t` is its label `R.lab i`. -/
theorem key_eq (t : ℕ) (i : Fin k) : key (R.lt t i) = R.lab i := by
  simp [key, R.label_eq]

/-- A property `P` holds for every memory in the multiset `R.O t i` iff it holds for the memory of every other agent `a ≠ i` located at the node of `i` in round `t`. -/
theorem forall_O {t : ℕ} {i : Fin k} {P : Mem D → Prop} :
    (∀ m ∈ R.O t i, P m) ↔ ∀ a, a ≠ i → R.pos t a = R.pos t i → P (R.lt t a) := by
  constructor
  · intro h a ha hp
    exact h _ ((R.hO t i _).2 ⟨a, ha, hp, rfl⟩)
  · intro h m hm
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).1 hm
    exact h a ha hp

/-- Some memory in `R.O t i` satisfies `P` iff some other agent `a ≠ i` located at the node of `i` in round `t` has a memory satisfying `P`. -/
theorem exists_O {t : ℕ} {i : Fin k} {P : Mem D → Prop} :
    (∃ m ∈ R.O t i, P m) ↔ ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ P (R.lt t a) := by
  constructor
  · rintro ⟨m, hm, hp⟩
    obtain ⟨a, ha, hpa, rfl⟩ := (R.hO t i m).1 hm
    exact ⟨a, ha, hpa, hp⟩
  · rintro ⟨a, ha, hp, hP⟩
    exact ⟨_, (R.hO t i _).2 ⟨a, ha, hp, rfl⟩, hP⟩

/-! ## The step of one agent -/

/-- **The step of one agent**: it is idle (or keeps its memory and stays), or it
acknowledges, takes a ticket, settles, or leaves through the port of its ticket. -/
theorem step_cases (t : ℕ) (i : Fin k) :
    (R.pos (t + 1) i = R.pos t i ∧ R.lt (t + 1) i = R.lt t i) ∨
    (i ∈ R.act t ∧ R.pos (t + 1) i = R.pos t i ∧ ∃ b, role (R.lt t i) = .settled b ∧
      (∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ role (R.lt t a) = .assigned b ∧
        rot (R.lt t a) = rot (R.lt t i)) ∧
      R.lt (t + 1) i = mkMem D (.settled (!b)) ((rot (R.lt t i) + 1) % R.G.degree (R.pos t i))
        (R.lt t i).label) ∨
    (i ∈ R.act t ∧ R.pos (t + 1) i = R.pos t i ∧ role (R.lt t i) = .fresh ∧
      ∃ r b, settledInfo (R.O t i) = some (r, b) ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → (role (R.lt t a)).isAssigned = false) ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → role (R.lt t a) = .fresh → R.lab i < R.lab a) ∧
      R.lt (t + 1) i = mkMem D (.assigned b) r (R.lt t i).label) ∨
    (i ∈ R.act t ∧ R.pos (t + 1) i = R.pos t i ∧ role (R.lt t i) = .fresh ∧
      settledInfo (R.O t i) = none ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → R.lab i < R.lab a) ∧
      R.lt (t + 1) i = mkMem D (.settled false) 0 (R.lt t i).label) ∨
    (i ∈ R.act t ∧ ∃ b r b' q, role (R.lt t i) = .assigned b ∧
      settledInfo (R.O t i) = some (r, b') ∧ (r, b') ≠ (rot (R.lt t i), b) ∧
      toPort D (rot (R.lt t i)) = some q ∧ R.pos (t + 1) i = R.G.nbr (R.pos t i) q ∧
      R.lt (t + 1) i = mkMem D .fresh 0 (R.lt t i).label) := by
  by_cases ha : i ∈ R.act t
  · obtain ⟨hp, hl⟩ := R.hact t i ha
    rcases rule_cases D (R.G.degree (R.pos t i)) (R.lt t i) (R.O t i) with
      h | ⟨b, hb, hc, h⟩ | ⟨hf, r, b, hs, h1, h2, h⟩ | ⟨hf, hs, hc, h⟩ |
        ⟨b, r, b', q, hb, hs, hne, hq, h⟩
    · left; rw [hp, hl, h]; exact ⟨rfl, rfl⟩
    · right; left
      refine ⟨ha, by rw [hp, h]; rfl, b, hb, R.exists_O.1 hc, by rw [hl, h]⟩
    · right; right; left
      refine ⟨ha, by rw [hp, h]; rfl, hf, r, b, hs, R.forall_O.1 h1, ?_, by rw [hl, h]⟩
      have h2' := R.forall_O.1 h2
      intro a hai hpa hfa
      have := h2' a hai hpa hfa
      rwa [R.key_eq, R.key_eq] at this
    · right; right; right; left
      refine ⟨ha, by rw [hp, h]; rfl, hf, hs, ?_, by rw [hl, h]⟩
      have hc' := R.forall_O.1 hc
      intro a hai hpa
      have := hc' a hai hpa
      rwa [R.key_eq, R.key_eq] at this
    · right; right; right; right
      refine ⟨ha, b, r, b', q, hb, hs, hne, hq, by rw [hp, h]; rfl, by rw [hl, h]⟩
  · left; exact R.hidle t i ha

/-! ## The invariant -/

/-- **The invariant**: at most one settled agent per node; an assigned walker shares its
node with a settled agent and with no other assigned walker; a ticket with the bit of the
settled agent has its rotor (the ticket is pending); the rotor is a port of the node. -/
structure Inv (t : ℕ) : Prop where
  uniqS : ∀ a b ba bb, role (R.lt t a) = .settled ba → role (R.lt t b) = .settled bb →
    R.pos t a = R.pos t b → a = b
  asgS : ∀ a ba, role (R.lt t a) = .assigned ba →
    ∃ s bs, role (R.lt t s) = .settled bs ∧ R.pos t s = R.pos t a
  uniqA : ∀ a b ba bb, role (R.lt t a) = .assigned ba → role (R.lt t b) = .assigned bb →
    R.pos t a = R.pos t b → a = b
  pend : ∀ a s ba, role (R.lt t a) = .assigned ba → role (R.lt t s) = .settled ba →
    R.pos t s = R.pos t a → rot (R.lt t s) = rot (R.lt t a)
  rotS : ∀ s bs, role (R.lt t s) = .settled bs →
    R.G.degree (R.pos t s) = 0 ∨ rot (R.lt t s) < R.G.degree (R.pos t s)

/-- A role is settled (`Role.isSettled = true`) iff it equals `.settled b` for some bit `b`. -/
theorem isSettled_iff (r : Role) : r.isSettled = true ↔ ∃ b, r = .settled b := by
  cases r <;> simp [Role.isSettled]

/-- A role is assigned (`Role.isAssigned = true`) iff it equals `.assigned b` for some bit `b`. -/
theorem isAssigned_iff (r : Role) : r.isAssigned = true ↔ ∃ b, r = .assigned b := by
  cases r <;> simp [Role.isAssigned]

/-- The settled information of an agent with no settled agent at its node. -/
theorem sinfo_none_iff (t : ℕ) (i : Fin k) :
    settledInfo (R.O t i) = none ↔
      ∀ a, a ≠ i → R.pos t a = R.pos t i → ∀ b, role (R.lt t a) ≠ .settled b := by
  constructor
  · intro h a hai hpa b hb
    unfold settledInfo at h
    have hex : ∃ m ∈ R.O t i, (role m).isSettled = true :=
      R.exists_O.2 ⟨a, hai, hpa, by rw [hb]; rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at h
    simp at h
  · intro h
    apply settledInfo_none
    rintro ⟨m, hm, hs⟩
    obtain ⟨a, hai, hpa, rfl⟩ := (R.hO t i m).1 hm
    obtain ⟨b, hb⟩ := (isSettled_iff _).1 hs
    exact h a hai hpa b hb

/-- The settled information of an agent sharing its node with the settled agent `s`. -/
theorem sinfo_some {t : ℕ} (hI : R.Inv t) {i s : Fin k} {bs : Bool}
    (hs : role (R.lt t s) = .settled bs) (hsi : s ≠ i) (hp : R.pos t s = R.pos t i) :
    settledInfo (R.O t i) = some (rot (R.lt t s), bs) := by
  apply settledInfo_some
  · exact R.exists_O.2 ⟨s, hsi, hp, by rw [hs]; rfl⟩
  · intro m hm hms
    obtain ⟨a, hai, hpa, rfl⟩ := (R.hO t i m).1 hm
    obtain ⟨b, hb⟩ := (isSettled_iff _).1 hms
    have : a = s := hI.uniqS a s b bs hb hs (hpa.trans hp.symm)
    subst this
    rw [hb]
    exact ⟨rfl, by rw [hb] at hs; cases hs; rfl⟩

/-- The invariant `Inv` holds in round `0`: every agent starts fresh (`hinit`), so all five clauses are vacuous. -/
theorem inv_zero : R.Inv 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> simp [R.hinit a]

/-- If the settled information of agent `i` is `some (r, b)`, then some other agent `s ≠ i` at the node of `i` is settled in round `t`. -/
theorem sinfo_some_exists {t : ℕ} {i : Fin k} {r : ℕ} {b : Bool}
    (h : settledInfo (R.O t i) = some (r, b)) :
    ∃ s bs, s ≠ i ∧ R.pos t s = R.pos t i ∧ role (R.lt t s) = .settled bs := by
  by_contra hne
  push Not at hne
  have : settledInfo (R.O t i) = none :=
    (R.sinfo_none_iff t i).2 (fun a hai hpa b hb => hne a b hai hpa hb)
  rw [this] at h
  simp at h

/-- A settled agent stays settled and does not move. -/
theorem settled_step {t : ℕ} {i : Fin k} {b : Bool} (h : role (R.lt t i) = .settled b) :
    R.pos (t + 1) i = R.pos t i ∧ ∃ b', role (R.lt (t + 1) i) = .settled b' := by
  rcases R.step_cases t i with ⟨hp, hl⟩ | ⟨-, hp, b0, -, -, hl⟩ | ⟨-, -, hf, -⟩ | ⟨-, -, hf, -⟩ |
      ⟨-, b0, -, -, -, hb, -⟩
  · exact ⟨hp, b, by rw [hl, h]⟩
  · exact ⟨hp, !b0, by rw [hl]; simp⟩
  · rw [h] at hf; cases hf
  · rw [h] at hf; cases hf
  · rw [h] at hb; cases hb

/-- What a settled agent of the round `t + 1` was in the round `t`. -/
theorem settled_prev {t : ℕ} {i : Fin k} {b : Bool} (h : role (R.lt (t + 1) i) = .settled b) :
    R.pos (t + 1) i = R.pos t i ∧
    ((∃ b0, role (R.lt t i) = .settled b0 ∧
      (R.lt (t + 1) i = R.lt t i ∨
       (b = !b0 ∧ (∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ role (R.lt t a) = .assigned b0 ∧
          rot (R.lt t a) = rot (R.lt t i)) ∧
        R.lt (t + 1) i = mkMem D (.settled (!b0))
          ((rot (R.lt t i) + 1) % R.G.degree (R.pos t i)) (R.lt t i).label))) ∨
     (role (R.lt t i) = .fresh ∧ settledInfo (R.O t i) = none ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → R.lab i < R.lab a) ∧
      R.lt (t + 1) i = mkMem D (.settled false) 0 (R.lt t i).label)) := by
  rcases R.step_cases t i with ⟨hp, hl⟩ | ⟨-, hp, b0, hb0, hc, hl⟩ |
      ⟨-, hp, hf, r, b1, -, -, -, hl⟩ | ⟨-, hp, hf, hs, hc, hl⟩ |
      ⟨-, b0, r, b', q, hb, -, -, -, -, hl⟩
  · refine ⟨hp, Or.inl ⟨b, ?_, Or.inl hl⟩⟩
    rw [← hl]; exact h
  · refine ⟨hp, Or.inl ⟨b0, hb0, Or.inr ⟨?_, hc, hl⟩⟩⟩
    rw [hl] at h; simp at h; rw [h]; simp
  · rw [hl] at h; simp at h
  · exact ⟨hp, Or.inr ⟨hf, hs, hc, hl⟩⟩
  · rw [hl] at h; simp at h

/-- What an assigned walker of the round `t + 1` was in the round `t`. -/
theorem assigned_prev {t : ℕ} {i : Fin k} {b : Bool} (h : role (R.lt (t + 1) i) = .assigned b) :
    R.pos (t + 1) i = R.pos t i ∧
    (R.lt (t + 1) i = R.lt t i ∨
     (role (R.lt t i) = .fresh ∧ ∃ r, settledInfo (R.O t i) = some (r, b) ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → (role (R.lt t a)).isAssigned = false) ∧
      (∀ a, a ≠ i → R.pos t a = R.pos t i → role (R.lt t a) = .fresh → R.lab i < R.lab a) ∧
      R.lt (t + 1) i = mkMem D (.assigned b) r (R.lt t i).label)) := by
  rcases R.step_cases t i with ⟨hp, hl⟩ | ⟨-, hp, b0, hb0, hc, hl⟩ |
      ⟨-, hp, hf, r, b1, hs, h1, h2, hl⟩ | ⟨-, hp, hf, hs, hc, hl⟩ |
      ⟨-, b0, r, b', q, hb, -, -, -, -, hl⟩
  · exact ⟨hp, Or.inl hl⟩
  · rw [hl] at h; simp at h
  · have : b1 = b := by rw [hl] at h; simpa using h
    subst this
    exact ⟨hp, Or.inr ⟨hf, r, hs, h1, h2, hl⟩⟩
  · rw [hl] at h; simp at h
  · rw [hl] at h; simp at h

/-- A fresh agent is not settled: if `role (R.lt t i) = .fresh` then its role differs from `.settled b` for every bit `b`. -/
theorem not_settled_of_fresh {t : ℕ} {i : Fin k} (h : role (R.lt t i) = .fresh) (b : Bool) :
    role (R.lt t i) ≠ .settled b := by rw [h]; simp

/-- **The invariant holds in every round.** -/
theorem inv_succ {t : ℕ} (hI : R.Inv t) : R.Inv (t + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- one settled agent per node
    intro a b ba bb ha hb hab
    obtain ⟨hpa, ca⟩ := R.settled_prev ha
    obtain ⟨hpb, cb⟩ := R.settled_prev hb
    rw [hpa, hpb] at hab
    by_contra hne
    rcases ca with ⟨a0, ha0, -⟩ | ⟨haf, has, hamin, -⟩ <;>
      rcases cb with ⟨b0, hb0, -⟩ | ⟨hbf, hbs, hbmin, -⟩
    · exact hne (hI.uniqS a b a0 b0 ha0 hb0 hab)
    · exact (R.sinfo_none_iff t b).1 hbs a hne hab a0 ha0
    · exact (R.sinfo_none_iff t a).1 has b (Ne.symm hne) hab.symm b0 hb0
    · have h1 := hamin b (Ne.symm hne) hab.symm
      have h2 := hbmin a hne hab
      omega
  · -- an assigned walker shares its node with a settled agent
    intro a ba ha
    obtain ⟨hpa, ca⟩ := R.assigned_prev ha
    rcases ca with hl | ⟨-, r, hs, -, -, -⟩
    · rw [hl] at ha
      obtain ⟨s, bs, hs, hps⟩ := hI.asgS a ba ha
      obtain ⟨hps', b', hb'⟩ := R.settled_step hs
      exact ⟨s, b', hb', by rw [hps', hpa, hps]⟩
    · obtain ⟨s, bs, -, hps, hs⟩ := R.sinfo_some_exists hs
      obtain ⟨hps', b', hb'⟩ := R.settled_step hs
      exact ⟨s, b', hb', by rw [hps', hpa, hps]⟩
  · -- one assigned walker per node
    intro a b ba bb ha hb hab
    obtain ⟨hpa, ca⟩ := R.assigned_prev ha
    obtain ⟨hpb, cb⟩ := R.assigned_prev hb
    rw [hpa, hpb] at hab
    by_contra hne
    rcases ca with hla | ⟨haf, ra, -, ha1, ha2, -⟩ <;>
      rcases cb with hlb | ⟨hbf, rb, -, hb1, hb2, -⟩
    · rw [hla] at ha; rw [hlb] at hb
      exact hne (hI.uniqA a b ba bb ha hb hab)
    · rw [hla] at ha
      have := hb1 a hne hab
      rw [ha] at this; simp [Role.isAssigned] at this
    · rw [hlb] at hb
      have := ha1 b (Ne.symm hne) hab.symm
      rw [hb] at this; simp [Role.isAssigned] at this
    · have h1 := ha2 b (Ne.symm hne) hab.symm hbf
      have h2 := hb2 a hne hab haf
      omega
  · -- a pending ticket has the rotor of the node
    intro a s ba ha hs hps
    obtain ⟨hpa, ca⟩ := R.assigned_prev ha
    obtain ⟨hpss, cs⟩ := R.settled_prev hs
    rw [hpa, hpss] at hps
    rcases ca with hla | ⟨haf, r, har, ha1, -, hla⟩
    · have ha0 : role (R.lt t a) = .assigned ba := by rw [← hla]; exact ha
      rcases cs with ⟨b0, hb0, hls | ⟨hb, ⟨c, hcs, hpc, hc, -⟩, -⟩⟩ | ⟨hsf, hss, -, -⟩
      · rw [hls] at hs ⊢; rw [hla]
        exact hI.pend a s ba ha0 hs hps
      · have hca : c = a := hI.uniqA c a b0 ba hc ha0 (hpc.trans hps)
        subst hca
        rw [ha0] at hc; cases hc
        cases ba <;> simp at hb
      · obtain ⟨s', bs', hs', hps'⟩ := hI.asgS a ba ha0
        have hne : s' ≠ s := by intro h; subst h; rw [hsf] at hs'; cases hs'
        exact absurd hs' ((R.sinfo_none_iff t s).1 hss s' hne (hps'.trans hps.symm) bs')
    · rcases cs with ⟨b0, hb0, hls | ⟨-, ⟨c, hcs, hpc, hc, -⟩, -⟩⟩ | ⟨hsf, hss, -, -⟩
      · have hsa : s ≠ a := by intro h; subst h; rw [haf] at hb0; cases hb0
        have := R.sinfo_some hI hb0 hsa hps
        rw [this] at har
        simp only [Option.some.injEq, Prod.mk.injEq] at har
        rw [hls, hla, ← har.1, rot_mkMem_rot]
      · have hca : c ≠ a := by intro h; subst h; rw [haf] at hc; cases hc
        have := ha1 c hca (hpc.trans hps)
        rw [hc] at this; simp [Role.isAssigned] at this
      · obtain ⟨s', bs', hs'a, hps', hs'⟩ := R.sinfo_some_exists har
        have hne : s' ≠ s := by intro h; subst h; rw [hsf] at hs'; cases hs'
        exact absurd hs' ((R.sinfo_none_iff t s).1 hss s' hne (hps'.trans hps.symm) bs')
  · -- the rotor is a port of the node
    intro s bs hs
    obtain ⟨hps, cs⟩ := R.settled_prev hs
    rw [hps]
    rcases cs with ⟨b0, hb0, hls | ⟨-, -, hls⟩⟩ | ⟨-, -, -, hls⟩
    · rw [hls]; exact hI.rotS s b0 hb0
    · rw [hls]
      by_cases hd : R.G.degree (R.pos t s) = 0
      · exact Or.inl hd
      · right
        have hlt : (rot (R.lt t s) + 1) % R.G.degree (R.pos t s) < R.G.degree (R.pos t s) :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero hd)
        rw [rot_mkMem_of_lt _ _ (lt_of_lt_of_le hlt (R.G.degree_le _))]
        exact hlt
    · rw [hls]
      by_cases hd : R.G.degree (R.pos t s) = 0
      · exact Or.inl hd
      · right
        have hlt : 0 < R.G.degree (R.pos t s) := Nat.pos_of_ne_zero hd
        rw [rot_mkMem_of_lt _ _ (lt_of_lt_of_le hlt (R.G.degree_le _))]
        exact hlt

/-- The invariant `Inv t` holds in every round `t`, by induction using `inv_zero` and `inv_succ`. -/
theorem inv (t : ℕ) : R.Inv t := by
  induction t with
  | zero => exact R.inv_zero
  | succ t ih => exact R.inv_succ ih

/-! ## Generic facts: monotone finsets stabilise, pigeonhole, fairness -/

/-- If the finsets `W s` increase (`W s ⊆ W (s + 1)`) from round `t` on, then `W t ⊆ W (t + j)` for every `j`. -/
theorem finset_chain {α : Type*} (W : ℕ → Finset α) (t : ℕ)
    (h : ∀ s, t ≤ s → W s ⊆ W (s + 1)) : ∀ j, W t ⊆ W (t + j) := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (h (t + j) (by omega))

/-- A family of finsets of a finite type that increases from round `t` on is eventually constant: there is `s1 ≥ t` with `W s = W s1` for all `s ≥ s1`.  Strong induction on the number of missing elements. -/
theorem finset_stab {α : Type*} [Fintype α] (W : ℕ → Finset α) (t : ℕ)
    (h : ∀ s, t ≤ s → W s ⊆ W (s + 1)) : ∃ s1, t ≤ s1 ∧ ∀ s, s1 ≤ s → W s = W s1 := by
  induction hm : Fintype.card α - (W t).card using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    by_cases hall : ∀ s, t ≤ s → W s = W t
    · exact ⟨t, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨s, hts, hne⟩ := hall
      have hsub : W t ⊆ W s := by
        have := finset_chain W t h (s - t)
        rwa [Nat.add_sub_cancel' hts] at this
      have hss : W t ⊂ W s := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hne e.symm⟩
      have hc : (W t).card < (W s).card := Finset.card_lt_card hss
      have hcs : (W s).card ≤ Fintype.card α := Finset.card_le_univ _
      obtain ⟨s1, hs1, hst⟩ := ih (Fintype.card α - (W s).card) (by omega) s
        (fun s' hs' => h s' (by omega)) rfl
      exact ⟨s1, by omega, hst⟩

/-- Pigeonhole for sequences: any sequence `f : ℕ → Fin m` takes some value `v` infinitely often, i.e. for every `t` there is `s ≥ t` with `f s = v`. -/
theorem pigeon {m : ℕ} (f : ℕ → Fin m) : ∃ v, ∀ t, ∃ s, t ≤ s ∧ f s = v := by
  by_contra hno
  push Not at hno
  choose T hT using hno
  let M := Finset.univ.sup T
  exact hT (f M) M (Finset.le_sup (Finset.mem_univ (f M))) rfl

/-- **Fairness**: a property that persists while the agent `i` is idle holds at the next
activation of `i`. -/
theorem persist (P : ℕ → Prop) (i : Fin k) (t : ℕ) (hP : P t)
    (hstep : ∀ s, t ≤ s → P s → i ∉ R.act s → P (s + 1)) :
    ∃ s, t ≤ s ∧ i ∈ R.act s ∧ P s := by
  have hf : ∃ s, t ≤ s ∧ i ∈ R.act s := R.hfair i t
  obtain ⟨hts, hact⟩ := Nat.find_spec hf
  have hmin : ∀ s, s < Nat.find hf → ¬ (t ≤ s ∧ i ∈ R.act s) := fun s hs => Nat.find_min hf hs
  have key : ∀ j, t + j ≤ Nat.find hf → P (t + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hP
    | succ j ih =>
      intro hj
      have hPj := ih (by omega)
      have hna : i ∉ R.act (t + j) := fun ha => hmin (t + j) (by omega) ⟨by omega, ha⟩
      have := hstep (t + j) (by omega) hPj hna
      simpa [Nat.add_assoc] using this
  have := key (Nat.find hf - t) (by omega)
  rw [Nat.add_sub_cancel' hts] at this
  exact ⟨_, hts, hact, this⟩

/-! ## Moves -/

/-- An agent moves only when it is an acknowledged walker: it shares its node with a settled
agent whose bit differs from the bit of its ticket. -/
theorem move_cases (t : ℕ) (i : Fin k) :
    R.pos (t + 1) i = R.pos t i ∨
    (∃ b, role (R.lt t i) = .assigned b ∧
      ∃ s, s ≠ i ∧ R.pos t s = R.pos t i ∧ ∃ bs, role (R.lt t s) = .settled bs) := by
  rcases R.step_cases t i with ⟨hp, -⟩ | ⟨-, hp, -⟩ | ⟨-, hp, -⟩ | ⟨-, hp, -⟩ |
      ⟨-, b, r, b', q, hb, hs, -, -, -, -⟩
  · exact Or.inl hp
  · exact Or.inl hp
  · exact Or.inl hp
  · exact Or.inl hp
  · obtain ⟨s, bs, hsi, hps, hss⟩ := R.sinfo_some_exists hs
    exact Or.inr ⟨b, hb, s, hsi, hps, bs, hss⟩

/-- A pending ticket keeps its walker in place, unchanged. -/
theorem pending_stays {t : ℕ} {a S : Fin k} {b : Bool} (ha : role (R.lt t a) = .assigned b)
    (hS : role (R.lt t S) = .settled b) (hp : R.pos t S = R.pos t a) :
    R.pos (t + 1) a = R.pos t a ∧ R.lt (t + 1) a = R.lt t a := by
  by_cases hact : a ∈ R.act t
  · have hSa : S ≠ a := by intro h; subst h; rw [ha] at hS; cases hS
    have hinfo := R.sinfo_some (R.inv t) hS hSa hp
    have hrot := (R.inv t).pend a S b ha hS hp
    have hr := rule_asg_stay_eq (deg := R.G.degree (R.pos t a)) ha hinfo (by rw [hrot])
    obtain ⟨h1, h2⟩ := R.hact t a hact
    rw [h1, h2, hr]
    exact ⟨rfl, rfl⟩
  · exact R.hidle t a hact

/-- The **advance** of the settled agent `S` in the round `t`: it is activated and sees a
pending ticket. -/
def Adv (t : ℕ) (S : Fin k) : Prop :=
  S ∈ R.act t ∧ ∃ b, role (R.lt t S) = .settled b ∧
    ∃ c, c ≠ S ∧ R.pos t c = R.pos t S ∧ role (R.lt t c) = .assigned b ∧
      rot (R.lt t c) = rot (R.lt t S)

/-- A settled agent that does not advance keeps its memory. -/
theorem settled_const {t : ℕ} {S : Fin k} {b : Bool} (hS : role (R.lt t S) = .settled b)
    (hno : ¬ R.Adv t S) : R.pos (t + 1) S = R.pos t S ∧ R.lt (t + 1) S = R.lt t S := by
  rcases R.step_cases t S with h | ⟨ha, -, b0, hb0, hc, -⟩ | ⟨-, -, hf, -⟩ | ⟨-, -, hf, -⟩ |
      ⟨-, b0, -, -, -, hb, -⟩
  · exact h
  · exact absurd ⟨ha, b0, hb0, hc⟩ hno
  · rw [hS] at hf; cases hf
  · rw [hS] at hf; cases hf
  · rw [hS] at hb; cases hb

/-- An advance moves the rotor to the next port and flips the bit. -/
theorem adv_step {t : ℕ} {S : Fin k} (h : R.Adv t S) :
    ∃ b, role (R.lt t S) = .settled b ∧ R.pos (t + 1) S = R.pos t S ∧
      R.lt (t + 1) S = mkMem D (.settled (!b))
        ((rot (R.lt t S) + 1) % R.G.degree (R.pos t S)) (R.lt t S).label := by
  obtain ⟨hact, b, hb, hc⟩ := h
  have hr := rule_settled_adv (deg := R.G.degree (R.pos t S)) (O := R.O t S) hb
    (R.exists_O.2 hc)
  obtain ⟨h1, h2⟩ := R.hact t S hact
  refine ⟨b, hb, ?_, ?_⟩
  · rw [h1, hr]; rfl
  · rw [h2, hr]

/-! ## The three phases of the handshake -/

/-- **A pending ticket is acknowledged**: the settled agent advances at its next
activation. -/
theorem pend_adv {t : ℕ} {a S : Fin k} {b : Bool} (ha : role (R.lt t a) = .assigned b)
    (hS : role (R.lt t S) = .settled b) (hp : R.pos t S = R.pos t a) :
    ∃ s, t ≤ s ∧ R.Adv s S := by
  let P : ℕ → Prop := fun s => R.lt s a = R.lt t a ∧ R.pos s a = R.pos t a ∧
    R.lt s S = R.lt t S ∧ R.pos s S = R.pos t S
  obtain ⟨s, hts, hact, h1, h2, h3, h4⟩ := R.persist P S t ⟨rfl, rfl, rfl, rfl⟩ (by
    rintro s - ⟨h1, h2, h3, h4⟩ hna
    have ha' : role (R.lt s a) = .assigned b := by rw [h1]; exact ha
    have hS' : role (R.lt s S) = .settled b := by rw [h3]; exact hS
    have hp' : R.pos s S = R.pos s a := by rw [h2, h4]; exact hp
    obtain ⟨g1, g2⟩ := R.pending_stays ha' hS' hp'
    obtain ⟨g3, g4⟩ := R.hidle s S hna
    exact ⟨g2.trans h1, g1.trans h2, g4.trans h3, g3.trans h4⟩)
  have ha' : role (R.lt s a) = .assigned b := by rw [h1]; exact ha
  have hS' : role (R.lt s S) = .settled b := by rw [h3]; exact hS
  have hp' : R.pos s S = R.pos s a := by rw [h2, h4]; exact hp
  have hSa : a ≠ S := by intro h; subst h; rw [ha'] at hS'; cases hS'
  exact ⟨s, hts, hact, b, hS', a, hSa, hp'.symm, ha',
    ((R.inv s).pend a S b ha' hS' hp').symm⟩

/-- **An acknowledged walker leaves** through the port of its ticket, at its next
activation; then no walker of the node holds a ticket. -/
theorem ack_dep (hD : 0 < D) {t : ℕ} {a S : Fin k} {b bS : Bool}
    (ha : role (R.lt t a) = .assigned b) (hS : role (R.lt t S) = .settled bS)
    (hp : R.pos t S = R.pos t a) (hne : bS ≠ b) :
    ∃ s, t ≤ s ∧ R.pos s a = R.pos t a ∧
      (∃ q : Fin D, q.val = rot (R.lt t a) ∧ R.pos (s + 1) a = R.G.nbr (R.pos t a) q) ∧
      role (R.lt (s + 1) a) = .fresh ∧
      (∀ c bc, role (R.lt (s + 1) c) = .assigned bc → R.pos (s + 1) c ≠ R.pos t a) := by
  let P : ℕ → Prop := fun s => R.lt s a = R.lt t a ∧ R.pos s a = R.pos t a ∧
    R.lt s S = R.lt t S ∧ R.pos s S = R.pos t S
  obtain ⟨s, hts, hact, h1, h2, h3, h4⟩ := R.persist P a t ⟨rfl, rfl, rfl, rfl⟩ (by
    rintro s - ⟨h1, h2, h3, h4⟩ hna
    have ha' : role (R.lt s a) = .assigned b := by rw [h1]; exact ha
    have hS' : role (R.lt s S) = .settled bS := by rw [h3]; exact hS
    have hp' : R.pos s S = R.pos s a := by rw [h2, h4]; exact hp
    have hnoadv : ¬ R.Adv s S := by
      rintro ⟨-, b0, hb0, c, hcS, hpc, hc, -⟩
      rw [hS'] at hb0; cases hb0
      have := (R.inv s).uniqA c a bS b hc ha' (hpc.trans hp')
      subst this
      rw [ha'] at hc; cases hc; exact hne rfl
    obtain ⟨g3, g4⟩ := R.settled_const hS' hnoadv
    obtain ⟨g1, g2⟩ := R.hidle s a hna
    exact ⟨g2.trans h1, g1.trans h2, g4.trans h3, g3.trans h4⟩)
  have ha' : role (R.lt s a) = .assigned b := by rw [h1]; exact ha
  have hS' : role (R.lt s S) = .settled bS := by rw [h3]; exact hS
  have hp' : R.pos s S = R.pos s a := by rw [h2, h4]; exact hp
  have hSa : S ≠ a := by intro h; subst h; rw [ha'] at hS'; cases hS'
  have hinfo := R.sinfo_some (R.inv s) hS' hSa hp'
  obtain ⟨q, hq, hqv⟩ := toPort_rot hD (R.lt s a)
  have hr := rule_asg_leave (deg := R.G.degree (R.pos s a)) ha' hinfo
    (by intro e; simp only [Prod.mk.injEq] at e; exact hne e.2) hq
  obtain ⟨g1, g2⟩ := R.hact s a hact
  refine ⟨s, hts, h2, ⟨q, by rw [hqv, h1], by rw [g1, hr, h2]; rfl⟩, by rw [g2, hr]; simp, ?_⟩
  intro c bc hc hpc
  have hpa1 : R.pos (s + 1) a = R.G.nbr (R.pos s a) q := by rw [g1, hr]; rfl
  obtain ⟨hpc', cc⟩ := R.assigned_prev hc
  rw [hpc', ← h2] at hpc
  rcases cc with hl | ⟨hcf, -, -, hc1, -, -⟩
  · rw [hl] at hc
    have := (R.inv s).uniqA c a bc b hc ha' hpc
    subst this
    rw [g2, hr] at hl
    have := congrArg role hl
    rw [role_mkMem, hc] at this
    cases this
  · have hca : a ≠ c := by intro h; subst h; rw [ha'] at hcf; cases hcf
    have := hc1 a hca hpc.symm
    rw [ha'] at this; simp [Role.isAssigned] at this

/-! ## After the last settlement -/

/-- The agent is settled. -/
def IsS (t : ℕ) (i : Fin k) : Prop := ∃ b, role (R.lt t i) = .settled b

/-- A settled agent in round `t` is still settled in round `t + 1` and has not moved. -/
theorem isS_succ {t : ℕ} {i : Fin k} (h : R.IsS t i) :
    R.IsS (t + 1) i ∧ R.pos (t + 1) i = R.pos t i := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨hp, b', hb'⟩ := R.settled_step hb
  exact ⟨⟨b', hb'⟩, hp⟩

/-- A settled agent stays settled and in place for all later rounds: if `i` is settled in round `t` and `t ≤ s`, then it is settled in round `s` at the same node. -/
theorem isS_le {t s : ℕ} (hts : t ≤ s) {i : Fin k} (h : R.IsS t i) :
    R.IsS s i ∧ R.pos s i = R.pos t i := by
  induction s, hts using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2⟩ := R.isS_succ ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- No agent settles after the round `T0`. -/
def Stable (T0 : ℕ) : Prop := ∀ s, T0 ≤ s → ∀ i, R.IsS (s + 1) i → R.IsS s i

/-- If no agent settles after `T0` (`Stable T0`), then an agent settled in a round `s` is already settled in every earlier round `t` with `T0 ≤ t ≤ s`. -/
theorem stable_back {T0 : ℕ} (hT : R.Stable T0) {t s : ℕ} (h0 : T0 ≤ t) (hts : t ≤ s)
    {i : Fin k} (h : R.IsS s i) : R.IsS t i := by
  induction s, hts using Nat.le_induction with
  | base => exact h
  | succ s hs ih => exact ih (hT s (by omega) i h)

/-- **A walker is never alone with walkers only, after the last settlement**: a node that
holds a walker holds a settled agent. -/
theorem empty_no_walker {T0 : ℕ} (hT : R.Stable T0) {t : ℕ} (ht : T0 ≤ t) {x : Fin k}
    (hx : ¬ R.IsS t x) : ∃ S, R.IsS t S ∧ R.pos t S = R.pos t x := by
  by_contra hno
  push Not at hno
  set v := R.pos t x with hv
  have noS : ∀ s, t ≤ s → ∀ a, R.IsS s a → R.pos s a ≠ v := by
    intro s hs a ha hpa
    have ha0 := R.stable_back hT ht hs ha
    have := (R.isS_le hs ha0).2
    exact hno a ha0 (this ▸ hpa)
  let W : ℕ → Finset (Fin k) := fun s => Finset.univ.filter fun a => ¬ R.IsS s a ∧ R.pos s a = v
  have hmono : ∀ s, t ≤ s → W s ⊆ W (s + 1) := by
    intro s hs a ha
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨fun h => ha.1 (hT s (by omega) a h), ?_⟩
    rcases R.move_cases s a with hp | ⟨b, -, S, -, hpS, bs, hS⟩
    · rw [hp]; exact ha.2
    · exact absurd (hpS.trans ha.2) (noS s hs S ⟨bs, hS⟩)
  obtain ⟨s1, hs1, hst⟩ := finset_stab W t hmono
  have hxW : x ∈ W s1 := by
    have := finset_chain W t hmono (s1 - t)
    rw [Nat.add_sub_cancel' hs1] at this
    exact this (by simp [W, hx, hv])
  obtain ⟨m, hmW, hmin⟩ := Finset.exists_min_image (W s1) R.lab ⟨x, hxW⟩
  obtain ⟨s2, hs2, hact⟩ := R.hfair m s1
  have hW2 : W s2 = W s1 := hst s2 hs2
  have hm2 : m ∈ W s2 := hW2 ▸ hmW
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
  obtain ⟨hmS, hmv⟩ := hm2
  have hfresh : role (R.lt s2 m) = .fresh := by
    rcases hr : role (R.lt s2 m) with _ | b | b
    · rfl
    · obtain ⟨S, bs, hS, hpS⟩ := (R.inv s2).asgS m b hr
      exact absurd (hpS.trans hmv) (noS s2 (by omega) S ⟨bs, hS⟩)
    · exact absurd ⟨b, hr⟩ hmS
  have hnone : settledInfo (R.O s2 m) = none := by
    refine (R.sinfo_none_iff s2 m).2 ?_
    intro a _ hpa b hb
    exact noS s2 (by omega) a ⟨b, hb⟩ (hpa.trans hmv)
  have hlt : ∀ c ∈ R.O s2 m, key (R.lt s2 m) < key c := by
    refine R.forall_O.2 ?_
    intro a ham hpa
    rw [R.key_eq, R.key_eq]
    have haW : a ∈ W s1 := by
      rw [← hW2]
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => noS s2 (by omega) a h (hpa.trans hmv), hpa.trans hmv⟩
    exact lt_of_le_of_ne (hmin a haW) (fun e => ham (R.hlab e).symm)
  have hr := rule_fresh_settle (deg := R.G.degree (R.pos s2 m)) hfresh hnone hlt
  have hset : R.IsS (s2 + 1) m := ⟨false, by rw [(R.hact s2 m hact).2, hr, role_mkMem]⟩
  exact hmS (hT s2 (by omega) m hset)

/-- **A walker at a node with a settled agent eventually sees a ticket at that node.** -/
theorem idle_assign {T0 : ℕ} (hT : R.Stable T0) {t : ℕ} (ht : T0 ≤ t) {S x : Fin k}
    (hS : R.IsS t S) (hx : ¬ R.IsS t x) (hp : R.pos t x = R.pos t S) :
    ∃ s, t ≤ s ∧ ∃ a b, role (R.lt s a) = .assigned b ∧ R.pos s a = R.pos t S := by
  by_contra hno
  push Not at hno
  set v := R.pos t S with hv
  let W : ℕ → Finset (Fin k) := fun s => Finset.univ.filter fun a => ¬ R.IsS s a ∧ R.pos s a = v
  have hmono : ∀ s, t ≤ s → W s ⊆ W (s + 1) := by
    intro s hs a ha
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨fun h => ha.1 (hT s (by omega) a h), ?_⟩
    rcases R.move_cases s a with hpm | ⟨b, hb, -⟩
    · rw [hpm]; exact ha.2
    · exact absurd ha.2 (hno s hs a b hb)
  obtain ⟨s1, hs1, hst⟩ := finset_stab W t hmono
  have hxW : x ∈ W s1 := by
    have := finset_chain W t hmono (s1 - t)
    rw [Nat.add_sub_cancel' hs1] at this
    exact this (by simp [W, hx, hp])
  obtain ⟨m, hmW, hmin⟩ := Finset.exists_min_image (W s1) R.lab ⟨x, hxW⟩
  obtain ⟨s2, hs2, hact⟩ := R.hfair m s1
  have hW2 : W s2 = W s1 := hst s2 hs2
  have hm2 : m ∈ W s2 := hW2 ▸ hmW
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
  obtain ⟨hmS, hmv⟩ := hm2
  obtain ⟨⟨bS, hbS⟩, hpS⟩ := R.isS_le (show t ≤ s2 by omega) hS
  have hfresh : role (R.lt s2 m) = .fresh := by
    rcases hr : role (R.lt s2 m) with _ | b | b
    · rfl
    · exact absurd hmv (hno s2 (by omega) m b hr)
    · exact absurd ⟨b, hr⟩ hmS
  have hSm : S ≠ m := by intro h; subst h; exact hmS ⟨bS, hbS⟩
  have hinfo := R.sinfo_some (R.inv s2) hbS hSm (hpS.trans hmv.symm)
  have h1 : ∀ c ∈ R.O s2 m, (role c).isAssigned = false := by
    refine R.forall_O.2 ?_
    intro a _ hpa
    rcases hr : role (R.lt s2 a) with _ | b | b
    · rfl
    · exact absurd (hpa.trans hmv) (hno s2 (by omega) a b hr)
    · rfl
  have h2 : ∀ c ∈ R.O s2 m, role c = .fresh → key (R.lt s2 m) < key c := by
    refine R.forall_O.2 ?_
    intro a ham hpa haf
    rw [R.key_eq, R.key_eq]
    have haW : a ∈ W s1 := by
      rw [← hW2]
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hpa.trans hmv⟩
      rintro ⟨b, hb⟩; rw [haf] at hb; cases hb
    exact lt_of_le_of_ne (hmin a haW) (fun e => ham (R.hlab e).symm)
  have hr := rule_fresh_ticket (deg := R.G.degree (R.pos s2 m)) hfresh hinfo h1 h2
  obtain ⟨g1, g2⟩ := R.hact s2 m hact
  apply hno (s2 + 1) (by omega) m bS
  · rw [g2, hr, role_mkMem]
  · rw [g1, hr]; exact hmv

/-- Without advances, every ticket that appears at the node is pending. -/
theorem pending_persist {S : Fin k} {bS : Bool} {t1 s0 : ℕ} (hs0 : t1 ≤ s0)
    (hS : ∀ s, t1 ≤ s → role (R.lt s S) = .settled bS)
    (hpS : ∀ s, t1 ≤ s → R.pos s S = R.pos t1 S)
    (hQ0 : ∀ c b, role (R.lt s0 c) = .assigned b → R.pos s0 c = R.pos t1 S → b = bS) :
    ∀ s, s0 ≤ s → ∀ c b, role (R.lt s c) = .assigned b → R.pos s c = R.pos t1 S → b = bS := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hQ0
  | succ s hs ih =>
    intro c b hc hpc
    obtain ⟨hpc', cc⟩ := R.assigned_prev hc
    rcases cc with hl | ⟨hcf, r, hinfo, -, -, -⟩
    · rw [hl] at hc
      exact ih c b hc (hpc'.symm.trans hpc)
    · have hSc : S ≠ c := by
        intro h; subst h; rw [hS s (by omega)] at hcf; cases hcf
      have := R.sinfo_some (R.inv s) (hS s (by omega)) hSc
        ((hpS s (by omega)).trans (hpc.symm.trans hpc'))
      rw [this] at hinfo
      simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
      exact hinfo.2.symm

/-- The node is visited infinitely often by walkers. -/
def VisIO (v : Fin n) : Prop := ∀ t, ∃ s, t ≤ s ∧ ∃ x, ¬ R.IsS s x ∧ R.pos s x = v

/-- **A settled agent whose node is visited infinitely often advances infinitely often.** -/
theorem adv_io (hD : 0 < D) {T0 : ℕ} (hT : R.Stable T0) {S : Fin k} (hS0 : R.IsS T0 S)
    (hvis : R.VisIO (R.pos T0 S)) : ∀ t, ∃ s, t ≤ s ∧ R.Adv s S := by
  intro t
  by_contra hno
  push Not at hno
  set t1 := max t T0 with ht1
  have hS1 : R.IsS t1 S := (R.isS_le (le_max_right t T0) hS0).1
  obtain ⟨bS, hbS⟩ := hS1
  -- without advances, the settled agent keeps its memory
  have hconst : ∀ s, t1 ≤ s → R.lt s S = R.lt t1 S ∧ R.pos s S = R.pos t1 S := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ s hs ih =>
      have hr : role (R.lt s S) = .settled bS := by rw [ih.1]; exact hbS
      obtain ⟨g1, g2⟩ := R.settled_const hr (hno s (by omega))
      exact ⟨g2.trans ih.1, g1.trans ih.2⟩
  have hroleS : ∀ s, t1 ≤ s → role (R.lt s S) = .settled bS := fun s hs => by
    rw [(hconst s hs).1]; exact hbS
  have hpT : R.pos t1 S = R.pos T0 S := (R.isS_le (le_max_right t T0) hS0).2
  -- a ticket at the node, at a round `s ≥ t1`, ends the argument when it is pending
  have pend_contra : ∀ s, t1 ≤ s → ∀ a b, role (R.lt s a) = .assigned b →
      R.pos s a = R.pos t1 S → b ≠ bS := by
    intro s hs a b ha hpa hb
    subst hb
    obtain ⟨s', hs', hadv⟩ := R.pend_adv ha (hroleS s hs) ((hconst s hs).2.trans hpa.symm)
    exact hno s' (by omega) hadv
  -- a walker at the node at a round `≥ t1` sees a ticket
  have see : ∀ s, t1 ≤ s → (∃ x, ¬ R.IsS s x ∧ R.pos s x = R.pos t1 S) →
      ∃ s', s ≤ s' ∧ ∃ a b, role (R.lt s' a) = .assigned b ∧ R.pos s' a = R.pos t1 S := by
    rintro s hs ⟨x, hx, hpx⟩
    have hSs : R.IsS s S := ⟨bS, hroleS s hs⟩
    obtain ⟨s', hs', a, b, ha, hpa⟩ :=
      R.idle_assign hT (by omega) hSs hx (hpx.trans (hconst s hs).2.symm)
    exact ⟨s', hs', a, b, ha, hpa.trans (hconst s hs).2⟩
  obtain ⟨s, hs, x, hx, hpx⟩ := hvis t1
  obtain ⟨s1, hs1, a, b, ha, hpa⟩ := see s (by omega) ⟨x, hx, hpx.trans hpT.symm⟩
  have hb : bS ≠ b := fun e => pend_contra s1 (by omega) a b ha hpa e.symm
  obtain ⟨s2, hs2, -, -, -, hnoA⟩ := R.ack_dep hD ha (hroleS s1 (by omega))
    ((hconst s1 (by omega)).2.trans hpa.symm) hb
  have hQ := R.pending_persist (show t1 ≤ s2 + 1 by omega) hroleS (fun s hs => (hconst s hs).2)
    (fun c bc hc hpc => absurd (hpc.trans hpa.symm) (hnoA c bc hc))
  obtain ⟨s3, hs3, y, hy, hpy⟩ := hvis (s2 + 1)
  obtain ⟨s4, hs4, a', b', ha', hpa'⟩ := see s3 (by omega) ⟨y, hy, hpy.trans hpT.symm⟩
  exact pend_contra s4 (by omega) a' b' ha' hpa' (hQ s4 (by omega) a' b' ha' hpa')

/-- **Rotor cycling**: a settled agent that advances infinitely often advances infinitely
often from every port of its node. -/
theorem rotor_cycle {T0 : ℕ} {S : Fin k} (hS0 : R.IsS T0 S)
    (hdeg : 0 < R.G.degree (R.pos T0 S)) (hio : ∀ t, ∃ s, t ≤ s ∧ R.Adv s S) :
    ∀ p, p < R.G.degree (R.pos T0 S) → ∀ t, ∃ s, t ≤ s ∧ R.Adv s S ∧ rot (R.lt s S) = p := by
  set d := R.G.degree (R.pos T0 S) with hd
  have hpos : ∀ s, T0 ≤ s → R.pos s S = R.pos T0 S := fun s hs => (R.isS_le hs hS0).2
  have hrlt : ∀ s, T0 ≤ s → rot (R.lt s S) < d := by
    intro s hs
    obtain ⟨b, hb⟩ := (R.isS_le hs hS0).1
    rcases (R.inv s).rotS S b hb with h | h
    · rw [hpos s hs] at h; omega
    · rwa [hpos s hs] at h
  -- the first advance after `s`
  have first : ∀ s, T0 ≤ s → ∃ a, s ≤ a ∧ R.Adv a S ∧ rot (R.lt a S) = rot (R.lt s S) := by
    intro s hs
    have hex : ∃ a, s ≤ a ∧ R.Adv a S := hio s
    obtain ⟨hsa, hadv⟩ := Nat.find_spec hex
    refine ⟨_, hsa, hadv, ?_⟩
    have : ∀ j, s + j ≤ Nat.find hex → rot (R.lt (s + j) S) = rot (R.lt s S) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hna : ¬ R.Adv (s + j) S := fun h => Nat.find_min hex (show s + j < Nat.find hex by
          omega) ⟨by omega, h⟩
        obtain ⟨b, hb⟩ := (R.isS_le (show T0 ≤ s + j by omega) hS0).1
        have := (R.settled_const hb hna).2
        rw [← Nat.add_assoc, this]
        exact ih (by omega)
    have h := this (Nat.find hex - s) (by omega)
    rwa [Nat.add_sub_cancel' hsa] at h
  have adv_rot : ∀ a, T0 ≤ a → R.Adv a S → rot (R.lt (a + 1) S) = (rot (R.lt a S) + 1) % d := by
    intro a ha hadv
    obtain ⟨b, -, -, hl⟩ := R.adv_step hadv
    rw [hl, hpos a ha]
    exact rot_mkMem_of_lt _ _ (lt_of_lt_of_le (Nat.mod_lt _ hdeg) (R.G.degree_le _))
  have reach : ∀ j t, T0 ≤ t → ∃ s, t ≤ s ∧ rot (R.lt s S) = (rot (R.lt t S) + j) % d := by
    intro j
    induction j with
    | zero => intro t ht; exact ⟨t, le_rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt (hrlt t ht)]⟩
    | succ j ih =>
      intro t ht
      obtain ⟨s, hts, hs⟩ := ih t ht
      obtain ⟨a, hsa, hadv, ha⟩ := first s (by omega)
      refine ⟨a + 1, by omega, ?_⟩
      rw [adv_rot a (by omega) hadv, ha, hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc]
  intro p hp t
  set t' := max t T0
  have ht'r := hrlt t' (le_max_right _ _)
  obtain ⟨s, hs, hsr⟩ := reach (p + d - rot (R.lt t' S)) t' (le_max_right _ _)
  have : (rot (R.lt t' S) + (p + d - rot (R.lt t' S))) % d = p := by
    rw [show rot (R.lt t' S) + (p + d - rot (R.lt t' S)) = p + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hp]
  rw [this] at hsr
  obtain ⟨a, hsa, hadv, ha⟩ := first s (by omega)
  exact ⟨a, by omega, hadv, ha.trans hsr⟩

/-- **An advance from the port `p` sends a walker through `p`.** -/
theorem dep_port (hD : 0 < D) {T0 : ℕ} {S : Fin k} (hS0 : R.IsS T0 S) {s : ℕ} (hs : T0 ≤ s)
    (hadv : R.Adv s S) : ∃ s', s < s' ∧ ∃ x, ¬ R.IsS s' x ∧
      ∃ q : Fin D, q.val = rot (R.lt s S) ∧ R.pos s' x = R.G.nbr (R.pos T0 S) q := by
  have hadv' := hadv
  obtain ⟨-, b, hb, c, hcS, hpc, hc, hrot⟩ := hadv
  obtain ⟨b', hb', hpS1, hlS1⟩ := R.adv_step hadv'
  rw [hb] at hb'; cases hb'
  obtain ⟨hpc1, hlc1⟩ := R.pending_stays hc hb hpc.symm
  have hc1 : role (R.lt (s + 1) c) = .assigned b := by rw [hlc1]; exact hc
  have hS1 : role (R.lt (s + 1) S) = .settled (!b) := by rw [hlS1, role_mkMem]
  have hp1 : R.pos (s + 1) S = R.pos (s + 1) c := by rw [hpS1, hpc1, hpc]
  obtain ⟨s2, hs2, -, ⟨q, hq, hnbr⟩, hfresh, -⟩ :=
    R.ack_dep hD hc1 hS1 hp1 (by cases b <;> decide)
  have hvS : R.pos s S = R.pos T0 S := (R.isS_le hs hS0).2
  refine ⟨s2 + 1, by omega, c, ?_, q, ?_, ?_⟩
  · rintro ⟨b0, hb0⟩; rw [hfresh] at hb0; cases hb0
  · rw [hq, hlc1, hrot]
  · rw [hnbr, hpc1, hpc, hvS]

/-- **A node visited infinitely often makes its neighbours visited infinitely often.** -/
theorem propagate {T0 : ℕ} (hT : R.Stable T0) {v u : Fin n} (hv : R.VisIO v)
    (hadj : PAdj R.G v u) : R.VisIO u := by
  obtain ⟨q, hq, hnbr⟩ := hadj
  have hD : 0 < D := Fin.pos q
  obtain ⟨s, hs, x, hx, hpx⟩ := hv T0
  obtain ⟨S, hSs, hpS⟩ := R.empty_no_walker hT hs hx
  have hS0 : R.IsS T0 S := R.stable_back hT le_rfl hs hSs
  have hvT : R.pos T0 S = v := ((R.isS_le hs hS0).2.symm.trans hpS).trans hpx
  have hdeg : 0 < R.G.degree (R.pos T0 S) := by rw [hvT]; omega
  have hio := R.adv_io hD hT hS0 (hvT ▸ hv)
  have hcyc := R.rotor_cycle hS0 hdeg hio q.val (by rw [hvT]; exact hq)
  intro t
  obtain ⟨s1, hs1, hadv, hrot⟩ := hcyc (max t T0)
  obtain ⟨s', hs', y, hy, q', hq', hpy⟩ := R.dep_port hD hS0 (by omega) hadv
  have : q' = q := Fin.ext (hq'.trans hrot)
  subst this
  exact ⟨s', by omega, y, hy, by rw [hpy, hvT, hnbr]⟩

/-! ## Dispersion -/

/-- **The handshake rotor-router disperses**: from some round on, the agents occupy pairwise
distinct nodes and never move again. -/
theorem disperses : ∃ T, (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧
    ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a := by
  let SS : ℕ → Finset (Fin k) := fun t => Finset.univ.filter fun i => R.IsS t i
  have hmono : ∀ s, 0 ≤ s → SS s ⊆ SS (s + 1) := by
    intro s _ i hi
    simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (R.isS_succ hi).1
  obtain ⟨T0, -, hst⟩ := finset_stab SS 0 hmono
  have hT : R.Stable T0 := by
    intro s hs i hi
    have h1 : i ∈ SS (s + 1) := by simp [SS, hi]
    rw [hst (s + 1) (by omega), ← hst s hs] at h1
    simpa [SS] using h1
  by_cases hall : ∀ i, R.IsS T0 i
  · refine ⟨T0, ?_, fun t ht a => (R.isS_le ht (hall a)).2⟩
    intro a b hab hp
    obtain ⟨ba, ha⟩ := hall a
    obtain ⟨bb, hb⟩ := hall b
    exact hab ((R.inv T0).uniqS a b ba bb ha hb hp)
  · exfalso
    push Not at hall
    obtain ⟨x, hx⟩ := hall
    have hxs : ∀ s, T0 ≤ s → ¬ R.IsS s x := fun s hs h => hx (R.stable_back hT le_rfl hs h)
    -- a node visited infinitely often
    obtain ⟨v0, hv0⟩ := pigeon (fun s => R.pos (s + T0) x)
    have hvis0 : R.VisIO v0 := by
      intro t
      obtain ⟨s, hs, hps⟩ := hv0 t
      exact ⟨s + T0, by omega, x, hxs (s + T0) (by omega), hps⟩
    -- every node is visited infinitely often
    have hall : ∀ u, R.VisIO u := by
      intro u
      induction R.hconn v0 u with
      | refl => exact hvis0
      | tail _ hab ih => exact R.propagate hT ih hab
    -- a node without a settled agent
    let img := (SS T0).image (R.pos T0)
    have hcard : img.card < n := by
      have h1 : img.card = (SS T0).card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        simp only [SS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        obtain ⟨ba, ha⟩ := ha
        obtain ⟨bb, hb⟩ := hb
        exact (R.inv T0).uniqS a b ba bb ha hb hab
      have h2 : (SS T0).card < k := by
        have : SS T0 ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, ?_⟩
          intro e
          have : x ∈ SS T0 := e ▸ Finset.mem_univ x
          simp [SS] at this
          exact hx this
        simpa using Finset.card_lt_card this
      have := R.hkn
      omega
    obtain ⟨u, hu⟩ : ∃ u, u ∉ img := by
      by_contra h
      push Not at h
      have : img = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨s, hs, y, hy, hpy⟩ := hall u T0
    obtain ⟨S, hSs, hpS⟩ := R.empty_no_walker hT hs hy
    have hS0 : R.IsS T0 S := R.stable_back hT le_rfl hs hSs
    apply hu
    refine Finset.mem_image.2 ⟨S, by simp [SS, hS0], ?_⟩
    rw [← (R.isS_le hs hS0).2, hpS, hpy]

end RotorRun

end MobilityMatters.Survey.Dispersion.UniformRotor
#print axioms MobilityMatters.Survey.Dispersion.UniformRotor.RotorRun.disperses
