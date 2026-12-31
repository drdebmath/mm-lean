module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Techniques.GraphWalks.UniformRotorRun
public import MobilityMatters.Techniques.GraphDFS.GroupDFS
public import MobilityMatters.Techniques.GraphDFS.GroupDFSRun

@[expose] public section

/-!
# A rooted MDS program: the group DFS with a neighbourhood check (subtask of hub task 638)

Moved verbatim (same namespace and names) on 18 Dec 2026 (hub task 4676) from
`Survey/MdsAgents/RootedProgram.lean` to the technique layer: the families `mds-agents` and
`mis-agents` both run this program (the black nodes are a greedy maximal independent set).

`mdsProgram` is the group DFS of `Survey/Dispersion/GroupDFS.lean` ([Augustine2018Tradeoffs] §4)
with one addition, in the spirit of [Chand2023Cover] Sec. 3 (the source's own algorithm is not
followed): when the group reaches a new node `v` and its agent of smallest label settles there,
the settler first **checks** every port of `v` (it crosses the port, looks for a **black** agent on
the neighbour, and comes back: two rounds per port) while the rest of the group **waits** on `v`.
After the last port the settler turns **black** iff it saw no black agent, takes the parent port
from the waiting group (its register held the port being checked), and never changes again; the
group then goes on exactly as the group DFS (`explore`/`probe`).

So the black nodes are the greedy maximal independent set in the settling order: of two adjacent
black nodes the later one would have seen the earlier one; a white node saw a black neighbour.
With `k = n` every node is eventually settled and decided, the agents stop moving, and the black
nodes form a maximal independent, hence minimal dominating, set.

Roles (the carried data `Fin 9`) and the port register (`entry`):

* `probe`: a group agent just arrived through a probed port; register: the port back;
* `explore`: a group agent on the DFS head; register: the last port the scan of the head probed
  (the parent port right after the head was settled);
* `wait`: a group agent on a new node whose settler is checking; register: the parent port;
* `check b`: an undecided settler at home; register: the last port it checked (`none`: none yet);
  `b`: it saw a black agent;
* `away b`: an undecided settler on a neighbour; register: the port back;
* `black`, `white`: a decided settler; register: its parent port (`none` at the root and on a
  node settled when no group agent was left).

The register is always a port of the agent's node (`< degree`), so the memory does not depend on
the degree bound `D`.

| item | Lean name | status |
|---|---|---|
| the program | `mdsProgram`, `rule` | DEFINED |
| an abstract synchronous run of the rule from a rooted start | `MRun` | DEFINED |
| the rooted run stabilises within `8 ∑ deg + 4 n + 8` rounds with a maximal independent set and one agent per node when `k = n` (the result of [Chand2023Cover] Theorem 1, p. 11, by an own program: the group DFS of [Augustine2018Tradeoffs] §4 with a neighbourhood check, not the paper's algorithm of Sec. 3) | `MRun.final` | PROVED for the program above |
| the register is a port of the agent's node | `MRun.ent_valid` | PROVED |

The run proof projects the group rounds to the group DFS, which settles all agents within
`2 ∑ deg + 3` projected rounds. Each neighbourhood check adds `2 deg + 1` rounds at a
distinct node. The proof establishes the configuration and its stabilisation in `MRun`.
-/

namespace MobilityMatters.Survey.MdsAgents.RootedProgram

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj)
open MobilityMatters.Survey.Dispersion.GroupDFS (nextIdx noOutput)

/-! ## Roles and memory -/

/-- The role of an agent. -/
inductive Role where
  | probe
  | explore
  | wait
  | check (b : Bool)
  | away (b : Bool)
  | black
  | white
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 9`. -/
def Role.code : Role → Fin 9
  | .probe => 0
  | .explore => 1
  | .wait => 2
  | .check false => 3
  | .check true => 4
  | .away false => 5
  | .away true => 6
  | .black => 7
  | .white => 8

/-- The role a code stands for. -/
def roleOf (x : Fin 9) : Role :=
  match x.val with
  | 0 => .probe
  | 1 => .explore
  | 2 => .wait
  | 3 => .check false
  | 4 => .check true
  | 5 => .away false
  | 6 => .away true
  | 7 => .black
  | _ => .white

/-- The memory of an agent (its light): the port register, the code of its role, its label. -/
abbrev Mem (D : ℕ) := GraphAgentMem 9 D

/-- The role of an agent. -/
def role {D : ℕ} (m : Mem D) : Role := roleOf m.mem.data

/-- The port register of an agent. -/
def ent {D : ℕ} (m : Mem D) : Option (Fin D) := m.mem.entry

/-- The label read as a number. -/
def key {D : ℕ} (m : Mem D) : ℕ := m.label.getD 0

/-- The memory of role `r`, register `e` and label `l`. -/
def mk (D : ℕ) (r : Role) (e : Option (Fin D)) (l : Option ℕ) : Mem D :=
  ⟨⟨e, r.code⟩, l, ()⟩

/-- A role of a settled agent (undecided or decided). -/
def Role.IsSet : Role → Prop
  | .check _ => True
  | .away _ => True
  | .black => True
  | .white => True
  | _ => False

instance : DecidablePred Role.IsSet := fun r => by cases r <;> unfold Role.IsSet <;> infer_instance

/-- A decided role. -/
def Role.IsDec (r : Role) : Prop := r = .black ∨ r = .white

/-- The parent port of a **decided** settled agent among `O`, when there is one. -/
noncomputable def decPar {D : ℕ} (O : Multiset (Mem D)) : Option (Option (Fin D)) :=
  if h : ∃ m ∈ O, (role m).IsDec then some (ent (Classical.choose h)) else none

/-- The parent port the waiting group of `O` holds (`none` when no agent of `O` waits). -/
noncomputable def waitPar {D : ℕ} (O : Multiset (Mem D)) : Option (Fin D) :=
  if h : ∃ m ∈ O, role m = .wait then ent (Classical.choose h) else none

/-- The next port a checking settler crosses after the register `e` (no wrap-around). -/
def chkNext {D : ℕ} (e : Option (Fin D)) : ℕ :=
  match e with
  | none => 0
  | some x => x.val + 1

/-! ## The rule -/

/-- The step of a group agent on a node with a decided settler of parent port `par` (the explore
step of the group DFS): the next port `p` of the scan; backtrack when it is the parent port,
probe otherwise. -/
noncomputable def exploreStep (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D)
    (par : Option (Fin D)) : Mem D × AgentAct (Fin D) :=
  if h : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D then
    if par = some ⟨nextIdx deg (ent me), h.2⟩ then
      (mk D .explore (some (arr ⟨nextIdx deg (ent me), h.2⟩)) me.label,
        .leave ⟨nextIdx deg (ent me), h.2⟩)
    else
      (mk D .probe (some (arr ⟨nextIdx deg (ent me), h.2⟩)) me.label,
        .leave ⟨nextIdx deg (ent me), h.2⟩)
  else (me, .stay)

/-- **The rule**: the new memory and the action, from the degree of the node, its arrival ports,
the agent's own memory and the memories of the co-located agents.

* `black`, `white`: stay for ever;
* `check b`: cross the next port `p` (as `away b`, register the port back), or, after the last
  port, decide (`black` iff `b = false`) and take the parent port of the waiting group;
* `away b`: note a black agent here, and go back (as `check`, register the port just checked);
* `probe`: on a node without a settled agent, the smallest label settles (`check false`, empty
  register) and the others wait (register: the parent port); on a settled node, go back;
* `wait`, `explore`: on a node with a decided settler, the explore step; otherwise stay. -/
noncomputable def rule (D deg : ℕ) (arr : Fin D → Fin D) (me : Mem D) (O : Multiset (Mem D)) :
    Mem D × AgentAct (Fin D) :=
  match role me with
  | .black => (me, .stay)
  | .white => (me, .stay)
  | .check b =>
    if h : chkNext (ent me) < deg ∧ chkNext (ent me) < D then
      (mk D (.away b) (some (arr ⟨chkNext (ent me), h.2⟩)) me.label,
        .leave ⟨chkNext (ent me), h.2⟩)
    else (mk D (if b then .white else .black) (waitPar O) me.label, .stay)
  | .away b =>
    match ent me with
    | some q =>
      (mk D (.check (b || decide (∃ m ∈ O, role m = .black))) (some (arr q)) me.label, .leave q)
    | none => (me, .stay)
  | .probe =>
    if ∃ m ∈ O, (role m).IsSet then
      match ent me with
      | some q => (mk D .explore (some (arr q)) me.label, .leave q)
      | none => (me, .stay)
    else if ∀ m ∈ O, key me < key m then (mk D (.check false) none me.label, .stay)
    else (mk D .wait (ent me) me.label, .stay)
  | .wait =>
    match decPar O with
    | some par => exploreStep D deg arr me par
    | none => (me, .stay)
  | .explore =>
    match decPar O with
    | some par => exploreStep D deg arr me par
    | none => (me, .stay)

/-! ## The program -/

/-- The output of an agent: its flag says whether it is black. -/
def outOf {D : ℕ} (m : Mem D) : AgentOutput :=
  { noOutput with flag := some (decide (role m = .black)) }

/-- **The uniform program**: one internal state, nine values of carried data (the role) and the
port register.  Every agent starts as a probe with an empty register. -/
noncomputable def mdsProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 9
  hdata := by norm_num
  init := 0
  initLight := fun D => mk D .probe none none
  compute := fun D s v => (s, rule D v.degree v.arrival v.own v.others)
  output := fun _ => ⟨fun _ v => outOf v.own⟩

/-! ## The abstract run -/

/-- **A synchronous run of the rule** from a rooted start (as `GroupDFS.Run`). -/
structure MRun (n D k : ℕ) where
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
  hinit : ∀ i, role (lt 0 i) = .probe ∧ ent (lt 0 i) = none
  root : Fin n
  hroot : ∀ i, pos 0 i = root
  hk : 0 < k
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace MRun

variable {n D k : ℕ}

/-- The role of a memory built by `mk` is the role it was built with. -/
private theorem role_made (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    role (RootedProgram.mk D r e l) = r := by
  cases r <;> first | rfl | (rename_i b; cases b <;> rfl)

/-- The port register of a memory built by `mk` is the register it was built with. -/
private theorem ent_made (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    ent (RootedProgram.mk D r e l) = e := rfl

/-- The label of a memory built by `mk` is the label it was built with. -/
private theorem label_made (r : Role) (e : Option (Fin D)) (l : Option ℕ) :
    (RootedProgram.mk D r e l).label = l := rfl

def Valid (G : PortGraph (Fin n) D) (v : Fin n)
    (out : Mem D × AgentAct (Fin D)) : Prop :=
  ∀ q, ent out.1 = some q → q.val < G.degree (moveTo G v out.2)

/-- If the agent and every co-located agent hold registers that are ports of node `v`, then the register that `rule` writes is a port of the node the agent moves to (`Valid`). Case analysis on the role: a crossing stores the port back, a stay keeps the register, and a deciding settler takes the parent port of a waiting agent. -/
private theorem rule_valid (G : PortGraph (Fin n) D) (v : Fin n)
    (me : Mem D) (O : Multiset (Mem D))
    (hm : ∀ q, ent me = some q → q.val < G.degree v)
    (ho : ∀ m ∈ O, ∀ q, ent m = some q → q.val < G.degree v) :
    Valid G v (rule D (G.degree v) (G.rev v) me O) := by
  have stay : Valid G v (me, .stay) := hm
  have cross (r : Role) (p : Fin D) (hp : p.val < G.degree v) :
      Valid G v (RootedProgram.mk D r (some (G.rev v p)) me.label, .leave p) := by
    intro q hq
    change some (G.rev v p) = some q at hq
    have h := Option.some.inj hq
    subst q
    exact G.rev_valid v p hp
  have waitValid (q : Fin D) (hq : waitPar O = some q) : q.val < G.degree v := by
    unfold waitPar at hq
    split at hq
    next h => exact ho _ (Classical.choose_spec h).1 q hq
    next => cases hq
  have explore (par : Option (Fin D)) :
      Valid G v (exploreStep D (G.degree v) (G.rev v) me par) := by
    unfold exploreStep
    split
    next h => split <;> exact cross _ _ h.1
    next => exact stay
  have group : Valid G v (match decPar O with
      | some par => exploreStep D (G.degree v) (G.rev v) me par
      | none => (me, .stay)) := by
    cases decPar O with
    | none => exact stay
    | some par => exact explore par
  cases hr : role me with
  | probe =>
    simp only [rule, hr]
    split
    · cases he : ent me with
      | none => simpa only [he] using stay
      | some p => simpa only [he] using cross .explore p (hm p he)
    · split
      · intro q hq
        change (none : Option (Fin D)) = some q at hq
        cases hq
      · exact hm
  | explore => simpa only [rule, hr] using group
  | wait => simpa only [rule, hr] using group
  | check b =>
    simp only [rule, hr]
    split
    next h => exact cross _ _ h.1
    next => exact waitValid
  | away b =>
    simp only [rule, hr]
    cases he : ent me with
    | none => simpa only [he] using stay
    | some p =>
      simpa only [he] using
        cross (.check (b || decide (∃ m ∈ O, role m = .black))) p (hm p he)
  | black => simpa only [rule, hr] using stay
  | white => simpa only [rule, hr] using stay

/-- **The register is always a port of the agent's node.** -/
theorem ent_valid (R : MRun n D k) :
    ∀ t i q, ent (R.lt t i) = some q → q.val < R.G.degree (R.pos t i) := by
  intro t
  induction t with
  | zero =>
    intro i q h
    rw [(R.hinit i).2] at h
    cases h
  | succ t ih =>
    intro i q h
    obtain ⟨hp, hl⟩ := R.hstep t i
    rw [hp]
    rw [hl] at h
    refine rule_valid R.G (R.pos t i) (R.lt t i) (R.O t i) (ih i) ?_ q h
    intro m hm p he
    obtain ⟨a, _, ha, rfl⟩ := (R.hO t i m).mp hm
    rw [← ha]
    exact ih a p he

def Decided (R : MRun n D k) (t : ℕ) (i : Fin k) : Prop :=
  (role (R.lt t i)).IsDec

def GroupRole (r : Role) : Prop :=
  r = .probe ∨ r = .explore ∨ r = .wait

/-- A group role (`probe`, `explore`, `wait`) is not a decided role. -/
private theorem group_not_decided {r : Role} (h : GroupRole r) : ¬ r.IsDec := by
  rcases h with rfl | rfl | rfl <;> simp [Role.IsDec]

/-- A group role (`probe`, `explore`, `wait`) is not the role of a settled agent. -/
private theorem group_not_set {r : Role} (h : GroupRole r) : ¬ r.IsSet := by
  rcases h with rfl | rfl | rfl <;> simp [Role.IsSet]

/-- A decided role (`black` or `white`) is the role of a settled agent. -/
private theorem decided_set {r : Role} (h : r.IsDec) : r.IsSet := by
  rcases h with rfl | rfl <;> trivial

noncomputable def result (R : MRun n D k) (t : ℕ) (i : Fin k) :=
  rule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i) (R.O t i)

/-- If the rule gives the result `(m, a)` for agent `i` at round `t`, then at round `t + 1` the agent has moved by `a` and holds the memory `m` (a restatement of `hstep`). -/
private theorem step_result {R : MRun n D k} {t : ℕ} {i : Fin k}
    {m : Mem D} {a : AgentAct (Fin D)} (h : R.result t i = (m, a)) :
    R.pos (t + 1) i = moveTo R.G (R.pos t i) a ∧ R.lt (t + 1) i = m := by
  have hs := R.hstep t i
  change R.pos (t + 1) i = moveTo R.G (R.pos t i) (R.result t i).2 ∧
    R.lt (t + 1) i = (R.result t i).1 at hs
  rw [h] at hs
  exact hs

/-- The rule never changes the label of the agent. -/
private theorem result_label (R : MRun n D k) (t : ℕ) (i : Fin k) :
    (R.result t i).1.label = (R.lt t i).label := by
  cases h : role (R.lt t i) <;> simp only [result, rule, h, exploreStep] <;>
    repeat' (first | rfl | split)

/-- At every round the label of agent `i` is `some (R.lab i)`: labels are fixed at the start and kept by every step (`result_label`). -/
private theorem label_at (R : MRun n D k) (t : ℕ) (i : Fin k) :
    (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih =>
    exact (congrArg (fun m : Mem D => m.label) (R.hstep t i).2).trans
      ((R.result_label t i).trans ih)

/-- Restates the view `R.O t i` in terms of agents: some memory in the view of `i` satisfies `P` iff some other agent on the same node at round `t` has a memory satisfying `P`. -/
private theorem sees (R : MRun n D k) {t : ℕ} {i : Fin k} {P : Mem D → Prop} :
    (∃ m ∈ R.O t i, P m) ↔ ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧ P (R.lt t a) := by
  constructor
  · rintro ⟨m, hm, hP⟩
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).mp hm
    exact ⟨a, ha, hp, hP⟩
  · rintro ⟨a, ha, hp, hP⟩
    exact ⟨R.lt t a, (R.hO t i _).mpr ⟨a, ha, hp, rfl⟩, hP⟩

/-- The agent `i` has a smaller key than every memory in its view iff its label `R.lab i` is smaller than the label of every other agent on its node. -/
private theorem key_cmp (R : MRun n D k) (t : ℕ) (i : Fin k) :
    (∀ l ∈ R.O t i, key (R.lt t i) < key l) ↔
      ∀ a, a ≠ i → R.pos t a = R.pos t i → R.lab i < R.lab a := by
  constructor
  · intro h a ha hp
    simpa only [key, R.label_at, Option.getD] using
      h (R.lt t a) ((R.hO t i _).mpr ⟨a, ha, hp, rfl⟩)
  · intro h l hl
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i l).mp hl
    simpa only [key, R.label_at, Option.getD] using h a ha hp

def Keeps (R : MRun n D k) (t u : ℕ) (i : Fin k) : Prop :=
  R.pos u i = R.pos t i ∧ R.lt u i = R.lt t i

/-- If agent `i` keeps its position and memory from `t` to `u`, it is decided at `u` iff it is decided at `t`. -/
private theorem Keeps.decided_iff {R : MRun n D k} {t u : ℕ} {i : Fin k}
    (h : R.Keeps t u i) : Decided R u i ↔ Decided R t i := by
  unfold Decided
  rw [h.2]

/-- A decided agent never moves and never changes its memory afterwards: from `t ≤ u` and `Decided R t i` follows `R.Keeps t u i`. Induction on `u - t`, since `black` and `white` stay with unchanged memory under `rule`. -/
private theorem decided_keeps {R : MRun n D k} {t u : ℕ} {i : Fin k}
    (htu : t ≤ u) (h : Decided R t i) : R.Keeps t u i := by
  obtain ⟨d, hu⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  subst u
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have hd := ih.decided_iff.mpr h
    have hs : R.result (t + d) i = (R.lt (t + d) i, .stay) := by
      rcases hd with hb | hw
      · simp only [result, rule, hb]
      · simp only [result, rule, hw]
    obtain ⟨hp, hl⟩ := step_result hs
    exact ⟨hp.trans ih.1, hl.trans ih.2⟩

/-- Adjacency of nodes along a port is symmetric: the reverse port of an edge leads back. -/
private theorem adj_reverse (R : MRun n D k) {v w : Fin n}
    (h : PAdj R.G v w) : PAdj R.G w v := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨R.G.rev v p, R.G.rev_valid v p hp, R.G.rev_spec v p hp⟩

def Colours (R : MRun n D k) (t : ℕ) : Prop :=
  (∀ a b, a ≠ b → PAdj R.G (R.pos t a) (R.pos t b) →
    role (R.lt t a) = .black → role (R.lt t b) ≠ .black) ∧
  (∀ a, role (R.lt t a) = .white →
    ∃ b, PAdj R.G (R.pos t a) (R.pos t b) ∧ role (R.lt t b) = .black)

structure Frame (R : MRun n D k) (t : ℕ) (S : Finset (Fin n)) (v : Fin n)
    (e : Option (Fin D)) (r : Role) : Prop where
  group : GroupRole r
  movers : ∀ i, ¬ Decided R t i → R.pos t i = v ∧ ent (R.lt t i) = e ∧ role (R.lt t i) = r
  nodes : ∀ w, w ∈ S ↔ ∃ i, Decided R t i ∧ R.pos t i = w
  unique : ∀ a b, Decided R t a → Decided R t b → R.pos t a = R.pos t b → a = b
  parent : ∀ i q, Decided R t i → ent (R.lt t i) = some q → R.G.nbr (R.pos t i) q ∈ S
  arrival : (∃ i, ¬ Decided R t i) →
    (r = .probe → ∀ q, e = some q → R.G.nbr v q ∈ S) ∧ (r ≠ .probe → v ∈ S)
  colours : R.Colours t

/-- In a frame an agent is a settled agent (`Role.IsSet`) iff it is decided: undecided agents are all group agents, and group roles are not settled. -/
private theorem Frame.set_iff {R : MRun n D k} {t S v e r}
    (F : R.Frame t S v e r) (i : Fin k) :
    (role (R.lt t i)).IsSet ↔ Decided R t i := by
  constructor
  · intro h
    by_contra hd
    rw [(F.movers i hd).2.2] at h
    exact group_not_set F.group h
  · exact decided_set

/-- If the group node `v` is not yet occupied by a decided settler, an undecided agent there sees no settled agent. -/
private theorem Frame.empty_view {R : MRun n D k} {t S v e r} (F : R.Frame t S v e r)
    {i : Fin k} (hi : ¬ Decided R t i) (hv : v ∉ S) :
    ¬ ∃ m ∈ R.O t i, (role m).IsSet := by
  intro h
  obtain ⟨a, _, ha, hs⟩ := R.sees.mp h
  exact hv ((F.nodes v).mpr ⟨a, (F.set_iff a).mp hs, ha.trans (F.movers i hi).1⟩)

/-- Moves a frame from round `t` to a later round `u`: if the undecided agents all reach the new node `v'` with register `e'` and group role `r'` (`hm`), and the arrival condition `ha` holds, then the decided agents, the set `S` of settled nodes, parents and the colour conditions carry over to a frame at `u` with the new head data. Decided agents are kept fixed by `decided_keeps`, and no agent becomes decided. -/
private theorem Frame.transport {R : MRun n D k} {t u S v e r v' e' r'}
    (F : R.Frame t S v e r) (htu : t ≤ u) (hr : GroupRole r')
    (hm : ∀ i, ¬ Decided R t i → R.pos u i = v' ∧ ent (R.lt u i) = e' ∧ role (R.lt u i) = r')
    (ha : (∃ i, ¬ Decided R t i) →
      (r' = .probe → ∀ q, e' = some q → R.G.nbr v' q ∈ S) ∧ (r' ≠ .probe → v' ∈ S)) :
    R.Frame u S v' e' r' := by
  have hd (i : Fin k) : Decided R u i ↔ Decided R t i := by
    by_cases h : Decided R t i
    · exact (decided_keeps htu h).decided_iff
    · have hn : ¬ Decided R u i := by
        unfold Decided
        rw [(hm i h).2.2]
        exact group_not_decided hr
      simp [h, hn]
  have keep {i : Fin k} (h : Decided R u i) := decided_keeps htu ((hd i).mp h)
  refine ⟨hr, fun i hi => hm i (fun h => hi ((hd i).mpr h)), ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨i, hi, hp⟩ := (F.nodes w).mp hw
      exact ⟨i, (hd i).mpr hi, (decided_keeps htu hi).1.trans hp⟩
    · rintro ⟨i, hi, hp⟩
      exact (F.nodes w).mpr ⟨i, (hd i).mp hi, (keep hi).1.symm.trans hp⟩
  · intro a b ha hb hp
    exact F.unique a b ((hd a).mp ha) ((hd b).mp hb)
      ((keep ha).1.symm.trans (hp.trans (keep hb).1))
  · intro i q hi he
    obtain ⟨hp, hl⟩ := keep hi
    rw [hp]
    rw [hl] at he
    exact F.parent i q ((hd i).mp hi) he
  · rintro ⟨i, hi⟩
    exact ha ⟨i, fun h => hi ((hd i).mpr h)⟩
  · constructor
    · intro a b hab had hb₁ hb₂
      obtain ⟨pa, la⟩ := keep (i := a) (Or.inl hb₁)
      obtain ⟨pb, lb⟩ := keep (i := b) (Or.inl hb₂)
      rw [pa, pb] at had
      rw [la] at hb₁
      rw [lb] at hb₂
      exact F.colours.1 a b hab had hb₁ hb₂
    · intro a hw
      obtain ⟨pa, la⟩ := keep (i := a) (Or.inr hw)
      rw [la] at hw
      obtain ⟨b, had, hb⟩ := F.colours.2 a hw
      obtain ⟨pb, lb⟩ := decided_keeps htu (R := R) (i := b) (Or.inl hb)
      exact ⟨b, by simpa only [pa, pb] using had, (congrArg role lb).trans hb⟩

def Waiting (R : MRun n D k) (t u : ℕ) (m : Fin k) (v : Fin n)
    (e : Option (Fin D)) : Prop :=
  ∀ i, ¬ Decided R t i → i ≠ m →
    R.pos u i = v ∧ ent (R.lt u i) = e ∧ role (R.lt u i) = .wait

/-- One round keeps the waiting group waiting: while the checking settler `m` is undecided and the node `v` is not yet occupied by a decided settler, every other undecided agent sees no decided agent and so stays with its register and role `wait`. -/
private theorem waiting_step {R : MRun n D k} {t u S v e r m} (F : R.Frame t S v e r)
    (hv : v ∉ S) (htu : t ≤ u) (W : R.Waiting t u m v e) (hm : ¬ Decided R u m) :
    R.Waiting t (u + 1) m v e := by
  intro i hi him
  obtain ⟨hp, he, hr⟩ := W i hi him
  have no : ¬ ∃ l ∈ R.O u i, (role l).IsDec := by
    intro h
    obtain ⟨a, _, ha, hd⟩ := R.sees.mp h
    by_cases ham : a = m
    · subst a
      exact hm hd
    · by_cases hda : Decided R t a
      · have hpos := (decided_keeps htu hda).1
        exact hv ((F.nodes v).mpr ⟨a, hda, hpos.symm.trans (ha.trans hp)⟩)
      · simp [Role.IsDec, (W a hda ham).2.2] at hd
  have hs : R.result u i = (R.lt u i, .stay) := by
    simp [result, rule, hr, decPar, no]
  obtain ⟨hp', hl'⟩ := step_result hs
  exact ⟨hp'.trans hp, by rw [hl', he], (congrArg role hl').trans hr⟩

/-- The parent port a deciding settler reads from the waiting group: `waitPar` of its view is the register `e` of the group when some other agent was undecided at `t`, and `none` otherwise. -/
private theorem waiting_parent {R : MRun n D k} {t u m v e}
    (htu : t ≤ u) (hp : R.pos u m = v) (W : R.Waiting t u m v e) :
    waitPar (R.O u m) = if ∃ i, ¬ Decided R t i ∧ i ≠ m then e else none := by
  have source (i : Fin k) (h : role (R.lt u i) = .wait) : ¬ Decided R t i := by
    intro hd
    have hu := (decided_keeps htu hd).decided_iff.mpr hd
    simp [Decided, Role.IsDec, h] at hu
  have obs : (∃ l ∈ R.O u m, role l = .wait) ↔ ∃ i, ¬ Decided R t i ∧ i ≠ m := by
    constructor
    · intro h
      obtain ⟨i, him, _, hr⟩ := R.sees.mp h
      exact ⟨i, source i hr, him⟩
    · rintro ⟨i, hi, him⟩
      exact R.sees.mpr ⟨i, him, (W i hi him).1.trans hp.symm, (W i hi him).2.2⟩
  by_cases hex : ∃ l ∈ R.O u m, role l = .wait
  · rw [waitPar, dite_eq_left hex, ite_eq_left (obs.mp hex)]
    obtain ⟨i, him, _, he⟩ := (R.hO u m _).mp (Classical.choose_spec hex).1
    have hr := (congrArg role he).trans (Classical.choose_spec hex).2
    rw [← he, (W i (source i hr) him).2.1]
  · rw [waitPar, dite_eq_right hex, ite_eq_right (fun h => hex (obs.mpr h))]

def Seen (R : MRun n D k) (t : ℕ) (v : Fin n) (j : ℕ) : Prop :=
  ∃ p : Fin D, p.val < j ∧ ∃ i, role (R.lt t i) = .black ∧ R.pos t i = R.G.nbr v p

/-- After checking the first `j` ports the settler is home and its flag records exactly
the black agents found at those ports. The rest of the group is still waiting. -/
private theorem scan {R : MRun n D k} {t S v e r m} (F : R.Frame t S v e r)
    (hv : v ∉ S) (hm : ¬ Decided R t m)
    (hp : R.pos (t + 1) m = v) (hr : role (R.lt (t + 1) m) = .check false)
    (he : ent (R.lt (t + 1) m) = none) (W : R.Waiting t (t + 1) m v e) :
    ∀ j, j ≤ R.G.degree v →
      ∃ b : Bool, R.pos (t + 1 + 2 * j) m = v ∧
        role (R.lt (t + 1 + 2 * j) m) = .check b ∧
        chkNext (ent (R.lt (t + 1 + 2 * j) m)) = j ∧
        R.Waiting t (t + 1 + 2 * j) m v e ∧ (b = true ↔ R.Seen t v j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨false, hp, hr, by simp only [he, chkNext], W, by simp [Seen]⟩
  | succ j ih =>
    intro hj
    let u := t + 1 + 2 * j
    obtain ⟨b, hpos, hrole, hnext, hW, hseen⟩ := ih (by omega)
    change R.pos u m = v at hpos
    change role (R.lt u m) = .check b at hrole
    change chkNext (ent (R.lt u m)) = j at hnext
    change R.Waiting t u m v e at hW
    have hjv : j < R.G.degree v := by omega
    have hjD := lt_of_lt_of_le hjv (R.G.degree_le v)
    let p : Fin D := ⟨j, hjD⟩
    let q := R.G.rev v p
    have go : R.result u m = (RootedProgram.mk D (.away b) (some q) (R.lt u m).label, .leave p) := by
      simp [result, rule, hpos, hrole, hnext, hjv, hjD, p, q]
    obtain ⟨ha, hl⟩ := step_result go
    have hapos : R.pos (u + 1) m = R.G.nbr v p := by
      simpa only [moveTo, hpos] using ha
    have harole : role (R.lt (u + 1) m) = .away b := by rw [hl, role_made]
    have haent : ent (R.lt (u + 1) m) = some q := by rw [hl, ent_made]
    have htu : t ≤ u := by dsimp [u]; omega
    have ht₁ : t ≤ u + 1 := by omega
    have hW₁ := waiting_step F hv htu hW (by simp [Decided, hrole, Role.IsDec])
    have hW₂ := waiting_step F hv ht₁ hW₁ (by simp [Decided, harole, Role.IsDec])
    let B : Prop := ∃ l ∈ R.O (u + 1) m, role l = .black
    have hlocal : B ↔ ∃ i, role (R.lt t i) = .black ∧ R.pos t i = R.G.nbr v p := by
      constructor
      · intro h
        obtain ⟨i, him, hi, hb⟩ :=
          (R.sees (t := u + 1) (i := m) (P := fun l => role l = .black)).mp h
        have hdi : Decided R t i := by
          by_contra hd
          rw [(hW₁ i hd him).2.2] at hb
          cases hb
        obtain ⟨hi₀, hl₀⟩ := decided_keeps ht₁ hdi
        exact ⟨i, (congrArg role hl₀).symm.trans hb, hi₀.symm.trans (hi.trans hapos)⟩
      · rintro ⟨i, hb, hi⟩
        have hdi : Decided R t i := Or.inl hb
        have him : i ≠ m := fun h => hm (h ▸ hdi)
        obtain ⟨hi₁, hl₁⟩ := decided_keeps ht₁ hdi
        exact (R.sees (t := u + 1) (i := m) (P := fun l => role l = .black)).mpr
          ⟨i, him, hi₁.trans (hi.trans hapos.symm), (congrArg role hl₁).trans hb⟩
    let b' : Bool := b || decide B
    have back : R.result (u + 1) m =
        (RootedProgram.mk D (.check b') (some p) (R.lt (u + 1) m).label, .leave q) := by
      have hre : R.G.rev (R.G.nbr v p) q = p :=
        MobilityMatters.Survey.Dispersion.GroupDFS.rev_rev R.G v p hjv
      simp [result, rule, harole, haent, hapos, hre, b', B]
    obtain ⟨hp₂, hl₂⟩ := step_result back
    have hp' : R.pos (u + 1 + 1) m = v := by
      simpa only [moveTo, hapos, q, R.G.rev_spec v p hjv] using hp₂
    rw [show t + 1 + 2 * (j + 1) = u + 1 + 1 by dsimp [u]; omega]
    refine ⟨b', hp', by rw [hl₂, role_made], ?_, hW₂, ?_⟩
    · simp only [hl₂, ent_made, chkNext, p]
    · have hb' : b' = true ↔ b = true ∨ B := by
        cases b <;> by_cases hb : B <;> simp [b', hb]
      rw [hb', hseen, hlocal]
      constructor
      · rintro (⟨s, hs, i, hb, hi⟩ | ⟨i, hb, hi⟩)
        · exact ⟨s, by omega, i, hb, hi⟩
        · exact ⟨p, by change j < j + 1; omega, i, hb, hi⟩
      · rintro ⟨s, hs, i, hb, hi⟩
        by_cases hsj : s.val < j
        · exact Or.inl ⟨s, hsj, i, hb, hi⟩
        · have hsp : s = p := Fin.ext (by change s.val = j; omega)
          exact Or.inr ⟨i, hb, hsp ▸ hi⟩

/-- Adding a settler: when the checking settler `m` has become decided at `v` (black iff it saw no black neighbour), the frame at `t` with role `probe` gives a frame at `u` with `v` added to the settled nodes and role `wait`, and the decided agents at `u` are those at `t` together with `m`. The colour conditions are kept: a new black node has no black neighbour (`Seen`), and a new white node has one. -/
private theorem Frame.add {R : MRun n D k} {t u S v e m} (F : R.Frame t S v e .probe)
    (htu : t ≤ u) (hv : v ∉ S)
    (hp : R.pos u m = v) (hd : Decided R u m)
    (hpar : ∀ q, ent (R.lt u m) = some q → R.G.nbr v q ∈ S)
    (W : R.Waiting t u m v e)
    (hblack : role (R.lt u m) = .black ↔ ¬ R.Seen t v (R.G.degree v)) :
    R.Frame u (insert v S) v e .wait ∧
      ∀ i, Decided R u i ↔ Decided R t i ∨ i = m := by
  have old {i : Fin k} (hi : Decided R t i) := decided_keeps htu hi
  have hd' (i : Fin k) : Decided R u i ↔ Decided R t i ∨ i = m := by
    by_cases him : i = m
    · subst i
      simp [hd]
    · by_cases hi : Decided R t i
      · simp [hi, (old hi).decided_iff.mpr hi]
      · have hu : ¬ Decided R u i := by simp [Decided, (W i hi him).2.2, Role.IsDec]
        simp [hi, him, hu]
  refine ⟨⟨Or.inr (Or.inr rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩, hd'⟩
  · intro i hi
    exact W i (fun h => hi ((hd' i).mpr (Or.inl h)))
      (fun h => hi ((hd' i).mpr (Or.inr h)))
  · intro w
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hw)
      · exact ⟨m, hd, hp⟩
      · obtain ⟨i, hi, hpos⟩ := (F.nodes w).mp hw
        exact ⟨i, (hd' i).mpr (Or.inl hi), (old hi).1.trans hpos⟩
    · rintro ⟨i, hi, hpos⟩
      rcases (hd' i).mp hi with hi | rfl
      · exact Or.inr ((F.nodes w).mpr ⟨i, hi, (old hi).1.symm.trans hpos⟩)
      · exact Or.inl (hpos.symm.trans hp)
  · intro a b ha hb hab
    rcases (hd' a).mp ha with ha | rfl <;> rcases (hd' b).mp hb with hb | rfl
    · exact F.unique a b ha hb ((old ha).1.symm.trans (hab.trans (old hb).1))
    · exact (hv ((F.nodes v).mpr ⟨a, ha, (old ha).1.symm.trans (hab.trans hp)⟩)).elim
    · exact (hv ((F.nodes v).mpr ⟨b, hb, (old hb).1.symm.trans (hab.symm.trans hp)⟩)).elim
    · rfl
  · intro i q hi he
    apply Finset.mem_insert_of_mem
    rcases (hd' i).mp hi with hi | rfl
    · rw [(old hi).1]
      rw [(old hi).2] at he
      exact F.parent i q hi he
    · rw [hp]
      exact hpar q he
  · intro _
    constructor
    · intro h
      cases h
    · exact fun _ => Finset.mem_insert_self v S
  · have newIndependent {i : Fin k} (hi : Decided R t i)
        (ha : PAdj R.G v (R.pos u i)) (hb : role (R.lt u i) = .black) :
        role (R.lt u m) ≠ .black := by
      intro hc
      obtain ⟨p, hpd, hpn⟩ := ha
      exact (hblack.mp hc) ⟨p, hpd, i, (congrArg role (old hi).2).symm.trans hb,
        (old hi).1.symm.trans hpn.symm⟩
    constructor
    · intro a b hab had hba hbb
      rcases (hd' a).mp (Or.inl hba) with ha | rfl <;>
        rcases (hd' b).mp (Or.inl hbb) with hb | rfl
      · rw [(old ha).1, (old hb).1] at had
        exact F.colours.1 a b hab had
          ((congrArg role (old ha).2).symm.trans hba)
          ((congrArg role (old hb).2).symm.trans hbb)
      · rw [hp] at had
        exact newIndependent ha (R.adj_reverse had) hba hbb
      · rw [hp] at had
        exact newIndependent hb had hbb hba
      · exact hab rfl
    · intro a hw
      rcases (hd' a).mp (Or.inr hw) with ha | rfl
      · obtain ⟨i, had, hb⟩ := F.colours.2 a ((congrArg role (old ha).2).symm.trans hw)
        have hi := old (i := i) (Or.inl hb)
        exact ⟨i, by simpa only [(old ha).1, hi.1] using had, (congrArg role hi.2).trans hb⟩
      · have hs : R.Seen t v (R.G.degree v) := by
          by_contra hn
          have hh := hblack.mpr hn
          rw [hw] at hh
          cases hh
        obtain ⟨p, hpd, i, hb, hi⟩ := hs
        have keep := old (i := i) (Or.inl hb)
        refine ⟨i, ?_, (congrArg role keep.2).trans hb⟩
        rw [hp, keep.1]
        exact ⟨p, hpd, hi.symm⟩

/-- A round observed by the projected DFS. Its last settler retains the arrival port in the
projection even if there are no waiting agents from whom to read it in the actual run. -/
structure Point (R : MRun n D k) where
  t : ℕ
  S : Finset (Fin n)
  v : Fin n
  e : Option (Fin D)
  r : Role
  frame : R.Frame t S v e r
  port : Fin k → Option (Fin D)
  agrees : (∃ i, ¬ Decided R t i) → ∀ i, port i = ent (R.lt t i)

open MobilityMatters.Survey.Dispersion in
def dfsRole : Role → GroupDFS.Role
  | .probe => .probe
  | .wait => .explore
  | .explore => .explore
  | _ => .settled

open MobilityMatters.Survey.Dispersion in
def Point.light {R : MRun n D k} (P : R.Point) (i : Fin k) : GroupDFS.Mem D :=
  GroupDFS.mk D (dfsRole (role (R.lt P.t i))) (P.port i) (R.lt P.t i).label

open MobilityMatters.Survey.Dispersion in
/-- The projected role of an agent is the image of its role under `dfsRole`. -/
private theorem Point.light_role {R : MRun n D k} (P : R.Point) (i : Fin k) :
    GroupDFS.role (P.light i) = dfsRole (role (R.lt P.t i)) :=
  GroupDFS.role_mk _ _ _ _

open MobilityMatters.Survey.Dispersion in
/-- The register of the projected memory is the stored port of the point. -/
private theorem Point.light_ent {R : MRun n D k} (P : R.Point) (i : Fin k) :
    GroupDFS.ent (P.light i) = P.port i := rfl

/-- The projected memory keeps the label of the agent. -/
private theorem Point.light_label {R : MRun n D k} (P : R.Point) (i : Fin k) :
    (P.light i).label = (R.lt P.t i).label := rfl

open MobilityMatters.Survey.Dispersion in
/-- An agent is settled in the projection iff it is decided in the run. -/
private theorem Point.light_settled {R : MRun n D k} (P : R.Point) (i : Fin k) :
    GroupDFS.role (P.light i) = .settled ↔ Decided R P.t i := by
  rw [P.light_role]
  by_cases hi : Decided R P.t i
  · have h : dfsRole (role (R.lt P.t i)) = .settled := by
      rcases hi with h | h <;> simp [h, dfsRole]
    simp [h, hi]
  · rw [(P.frame.movers i hi).2.2]
    rcases P.frame.group with h | h | h <;> simp [h, dfsRole, hi]

open MobilityMatters.Survey.Dispersion in
def Point.view {R : MRun n D k} (P : R.Point) (i : Fin k) :
    Multiset (GroupDFS.Mem D) :=
  (((Finset.univ : Finset (Fin k)).val).filter
    (fun a => a ≠ i ∧ R.pos P.t a = R.pos P.t i)).map P.light

open MobilityMatters.Survey.Dispersion in
/-- Membership in the projected view: a projected memory is in the view of `i` iff it is the projection of another agent on the same node. -/
theorem Point.view_mem {R : MRun n D k} (P : R.Point) (i : Fin k)
    (m : GroupDFS.Mem D) :
    m ∈ P.view i ↔ ∃ a, a ≠ i ∧ R.pos P.t a = R.pos P.t i ∧ P.light a = m := by
  have hall (a : Fin k) : a ∈ (Finset.univ : Finset (Fin k)).val :=
    show a ∈ (Finset.univ : Finset (Fin k)) from Finset.mem_univ a
  simp only [Point.view, Multiset.mem_map, Multiset.mem_filter, hall, true_and, and_assoc]

open MobilityMatters.Survey.Dispersion in
/-- The agent has the smallest key in the projected view iff it has the smallest key in its actual view `R.O`. -/
private theorem Point.key_cmp {R : MRun n D k} (P : R.Point) (i : Fin k) :
    (∀ l ∈ P.view i, GroupDFS.key (P.light i) < GroupDFS.key l) ↔
      ∀ l ∈ R.O P.t i, key (R.lt P.t i) < key l := by
  constructor
  · intro h l hl
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO P.t i l).mp hl
    exact h _ ((P.view_mem i _).mpr ⟨a, ha, hp, rfl⟩)
  · intro h l hl
    obtain ⟨a, ha, hp, rfl⟩ := (P.view_mem i l).mp hl
    exact h _ ((R.hO P.t i _).mpr ⟨a, ha, hp, rfl⟩)

open MobilityMatters.Survey.Dispersion in
/-- If the head node is not occupied by a decided settler, the projected view of an undecided agent has no settled parent (`settledPar = none`). -/
private theorem Point.empty_view {R : MRun n D k} (P : R.Point)
    {i : Fin k} (hi : ¬ Decided R P.t i) (hv : P.v ∉ P.S) :
    GroupDFS.settledPar (P.view i) = none := by
  apply GroupDFS.settledPar_none
  rintro ⟨l, hl, hs⟩
  obtain ⟨a, _, hp, rfl⟩ := (P.view_mem i l).mp hl
  exact hv ((P.frame.nodes P.v).mpr
    ⟨a, (P.light_settled a).mp hs, hp.trans (P.frame.movers i hi).1⟩)

open MobilityMatters.Survey.Dispersion in
/-- If the head node holds a decided settler `j`, an undecided agent `i` sees a settled agent, and both its actual view and its projected view yield the register of `j` as the settler parent port (`decPar` and `settledPar`). -/
private theorem Point.filled_view {R : MRun n D k} (P : R.Point)
    {i j : Fin k} (hi : ¬ Decided R P.t i) (hj : Decided R P.t j) (hp : R.pos P.t j = P.v) :
    (∃ m ∈ R.O P.t i, (role m).IsSet) ∧
      decPar (R.O P.t i) = some (ent (R.lt P.t j)) ∧
      GroupDFS.settledPar (P.view i) = some (ent (R.lt P.t j)) := by
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  have hpos := hp.trans (P.frame.movers i hi).1.symm
  have hd : ∃ m ∈ R.O P.t i, (role m).IsDec := R.sees.mpr ⟨j, hji, hpos, hj⟩
  refine ⟨R.sees.mpr ⟨j, hji, hpos, decided_set hj⟩, ?_, ?_⟩
  · rw [decPar, dite_eq_left hd]
    obtain ⟨a, _, ha, he⟩ := (R.hO P.t i _).mp (Classical.choose_spec hd).1
    have hda : Decided R P.t a := by
      unfold Decided
      rw [he]
      exact (Classical.choose_spec hd).2
    have haj := P.frame.unique a j hda hj (ha.trans hpos.symm)
    rw [← he, haj]
  · apply GroupDFS.settledPar_some
    · exact ⟨P.light j, (P.view_mem i _).mpr ⟨j, hji, hpos, rfl⟩,
        (P.light_settled j).mpr hj⟩
    · intro l hl hs
      obtain ⟨a, _, ha, rfl⟩ := (P.view_mem i l).mp hl
      have haj := P.frame.unique a j ((P.light_settled a).mp hs) hj (ha.trans hpos.symm)
      rw [P.light_ent, P.agrees ⟨i, hi⟩ a, haj]

open MobilityMatters.Survey.Dispersion in
noncomputable def Point.dfsResult {R : MRun n D k} (P : R.Point) (i : Fin k) :=
  GroupDFS.rule D (R.G.degree (R.pos P.t i)) (R.G.rev (R.pos P.t i)) (P.light i) (P.view i)

open MobilityMatters.Survey.Dispersion in
/-- A decided agent stays with unchanged projected memory under the group DFS rule. -/
private theorem Point.dfs_decided {R : MRun n D k} (P : R.Point) {i : Fin k}
    (h : Decided R P.t i) : P.dfsResult i = (P.light i, .stay) :=
  GroupDFS.rule_settled ((P.light_settled i).mpr h)

open scoped BigOperators in
def charge (R : MRun n D k) (S : Finset (Fin n)) : ℕ :=
  ∑ v ∈ S, (2 * R.G.degree v + 1)

def Simulates {R : MRun n D k} (P Q : R.Point) (i : Fin k) : Prop :=
  R.pos Q.t i = moveTo R.G (R.pos P.t i) (P.dfsResult i).2 ∧
    Q.light i = (P.dfsResult i).1

open MobilityMatters.Survey.Dispersion in
/-- Constructor for `Simulates`: if the group DFS rule gives `(m, a)` for `i` at `P`, and `Q` has the matching position and projected memory, then `Q` simulates `P` for `i`. -/
private theorem Point.simulates {R : MRun n D k} (P Q : R.Point) {i : Fin k}
    {m : GroupDFS.Mem D} {a : AgentAct (Fin D)}
    (h : P.dfsResult i = (m, a))
    (hp : R.pos Q.t i = moveTo R.G (R.pos P.t i) a) (hl : Q.light i = m) :
    Simulates P Q i := by
  unfold Simulates
  rw [h]
  exact ⟨hp, hl⟩

/-- One projected DFS step. Only a newly settled node increases the time charge. -/
def Tick {R : MRun n D k} (P Q : R.Point) : Prop :=
  Q.t + R.charge P.S = P.t + 1 + R.charge Q.S ∧ ∀ i, Simulates P Q i

/-- A step in which every undecided agent stays with unchanged memory, in both the actual rule and the projected group DFS, gives a next point `Q` with `Tick P Q` (the head data are carried over by `Frame.transport`). -/
private theorem Point.tick_stay {R : MRun n D k} (P : R.Point)
    (h : ∀ i, ¬ Decided R P.t i →
      R.result P.t i = (R.lt P.t i, .stay) ∧ P.dfsResult i = (P.light i, .stay)) :
    ∃ Q, Tick P Q := by
  have keep (i : Fin k) : R.Keeps P.t (P.t + 1) i := by
    by_cases hi : Decided R P.t i
    · exact decided_keeps (Nat.le_succ _) hi
    · exact step_result (h i hi).1
  let Q : R.Point :=
    { t := P.t + 1, S := P.S, v := P.v, e := P.e, r := P.r
      frame := P.frame.transport (Nat.le_succ _) P.frame.group (by
        intro i hi
        obtain ⟨hp, he, hr⟩ := P.frame.movers i hi
        exact ⟨(keep i).1.trans hp, by rw [(keep i).2, he], (congrArg role (keep i).2).trans hr⟩)
        P.frame.arrival
      port := P.port
      agrees := by
        rintro ⟨i, hi⟩ a
        rw [(keep a).2]
        exact P.agrees ⟨i, fun hd => hi ((keep i).decided_iff.mpr hd)⟩ a }
  refine ⟨Q, rfl, fun i => ?_⟩
  have hs : P.dfsResult i = (P.light i, .stay) := by
    by_cases hi : Decided R P.t i
    · exact P.dfs_decided hi
    · exact (h i hi).2
  exact P.simulates Q hs (keep i).1 (by simp only [Point.light, Q, (keep i).2])

open MobilityMatters.Survey.Dispersion in
/-- A step in which every undecided agent crosses port `p` of the head node with register `rev p` and group role `r`, in both the actual rule and the projected group DFS, gives a next point `Q` with `Tick P Q`; the hypothesis `ha` is the arrival condition at the new head. -/
private theorem Point.tick_move {R : MRun n D k} (P : R.Point)
    (hex : ∃ i, ¬ Decided R P.t i) (p : Fin D) (r : Role) (hr : GroupRole r)
    (ha : (∃ i, ¬ Decided R P.t i) →
      (r = .probe → ∀ q, some (R.G.rev P.v p) = some q → R.G.nbr (R.G.nbr P.v p) q ∈ P.S) ∧
      (r ≠ .probe → R.G.nbr P.v p ∈ P.S))
    (h : ∀ i, ¬ Decided R P.t i →
      R.result P.t i =
        (RootedProgram.mk D r (some (R.G.rev P.v p)) (R.lt P.t i).label, .leave p) ∧
      P.dfsResult i =
        (GroupDFS.mk D (dfsRole r) (some (R.G.rev P.v p)) (R.lt P.t i).label, .leave p)) :
    ∃ Q, Tick P Q := by
  have step (i : Fin k) (hi : ¬ Decided R P.t i) := step_result (h i hi).1
  let Q : R.Point :=
    { t := P.t + 1, S := P.S, v := R.G.nbr P.v p, e := some (R.G.rev P.v p), r := r
      frame := P.frame.transport (Nat.le_succ _) hr (by
        intro i hi
        obtain ⟨hp, hl⟩ := step i hi
        exact ⟨by simpa only [moveTo, (P.frame.movers i hi).1] using hp,
          by rw [hl, ent_made], by rw [hl, role_made]⟩) ha
      port := fun i => ent (R.lt (P.t + 1) i)
      agrees := fun _ _ => rfl }
  refine ⟨Q, rfl, fun i => ?_⟩
  by_cases hi : Decided R P.t i
  · have keep := decided_keeps (Nat.le_succ P.t) hi
    apply P.simulates Q (P.dfs_decided hi) keep.1
    change GroupDFS.mk D (dfsRole (role (R.lt (P.t + 1) i)))
      (ent (R.lt (P.t + 1) i)) (R.lt (P.t + 1) i).label = P.light i
    rw [keep.2, Point.light, P.agrees hex i]
  · obtain ⟨hp, hl⟩ := step i hi
    apply P.simulates Q (h i hi).2 hp
    change GroupDFS.mk D (dfsRole (role (R.lt (P.t + 1) i)))
      (ent (R.lt (P.t + 1) i)) (R.lt (P.t + 1) i).label =
      GroupDFS.mk D (dfsRole r) (some (R.G.rev P.v p)) (R.lt P.t i).label
    simp only [hl, role_made, ent_made, label_made]

open MobilityMatters.Survey.Dispersion in
/-- The settling step: at a probe head `v` that holds no settler, the group agent of smallest label becomes the checking settler, the others wait, and after the `2 deg + 1` rounds of the neighbourhood check the settler is decided. This gives a point `Q` with `Tick P Q`, where `v` is added to the settled nodes and the time charge grows by `2 deg v + 1`. -/
private theorem Point.tick_settle {R : MRun n D k} (P : R.Point)
    (hr : P.r = .probe) (hv : P.v ∉ P.S) (hex : ∃ i, ¬ Decided R P.t i) :
    ∃ Q, Tick P Q := by
  classical
  let t := P.t
  let v := P.v
  let e := P.e
  have F : R.Frame t P.S v e .probe := hr ▸ P.frame
  have hlabels : ∃ l, ∃ i, ¬ Decided R t i ∧ R.lab i = l := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨R.lab i, i, hi, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Nat.find_spec hlabels
  have small {i : Fin k} (hi : ¬ Decided R t i) (him : i ≠ m) : R.lab m < R.lab i := by
    apply lt_of_le_of_ne
    · rw [hmin]
      exact Nat.find_min' hlabels ⟨i, hi, rfl⟩
    · exact fun h => him (R.hlab h).symm
  have least : ∀ l ∈ R.O t m, key (R.lt t m) < key l := by
    apply (R.key_cmp t m).mpr
    intro i him hp
    exact small (fun hi => hv ((F.nodes v).mpr ⟨i, hi, hp.trans (F.movers m hm).1⟩)) him
  have notLeast (i : Fin k) (hi : ¬ Decided R t i) (him : i ≠ m) :
      ¬ ∀ l ∈ R.O t i, key (R.lt t i) < key l := by
    intro h
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (small hi him)))
      ((R.key_cmp t i).mp h m him.symm ((F.movers m hm).1.trans (F.movers i hi).1.symm))
  have firstResult : R.result t m = (RootedProgram.mk D (.check false) none (R.lt t m).label, .stay) := by
    simp only [result, rule, (F.movers m hm).2.2,
      ite_eq_right (F.empty_view hm hv), ite_eq_left least]
  obtain ⟨hp, hl⟩ := step_result firstResult
  have W : R.Waiting t (t + 1) m v e := by
    intro i hi him
    have hs : R.result t i = (RootedProgram.mk D .wait e (R.lt t i).label, .stay) := by
      simp [result, rule, (F.movers i hi).2.2, (F.movers i hi).2.1,
        F.empty_view hi hv, notLeast i hi him]
    obtain ⟨hp', hl'⟩ := step_result hs
    exact ⟨hp'.trans (F.movers i hi).1, by rw [hl', ent_made], by rw [hl', role_made]⟩
  let u := t + 1 + 2 * R.G.degree v
  obtain ⟨b, hpos, hrole, hnext, hW, hseen⟩ := scan F hv hm (hp.trans (F.movers m hm).1)
    (by rw [hl, role_made]) (by rw [hl, ent_made]) W (R.G.degree v) (Nat.le_refl _)
  change R.pos u m = v at hpos
  change role (R.lt u m) = .check b at hrole
  change chkNext (ent (R.lt u m)) = R.G.degree v at hnext
  change R.Waiting t u m v e at hW
  have htu : t ≤ u := by dsimp [u]; omega
  have ht₁ : t ≤ u + 1 := by omega
  have endResult : R.result u m =
      (RootedProgram.mk D (if b then .white else .black) (waitPar (R.O u m)) (R.lt u m).label, .stay) := by
    simp [result, rule, hrole, hpos, hnext]
  obtain ⟨hp', hl'⟩ := step_result endResult
  have hnewpos : R.pos (u + 1) m = v := hp'.trans hpos
  have hcolour : role (R.lt (u + 1) m) = (if b then .white else .black) := by rw [hl', role_made]
  have hdec : Decided R (u + 1) m := by cases b <;> simp [Decided, hcolour, Role.IsDec]
  have hblack : role (R.lt (u + 1) m) = .black ↔ ¬ R.Seen t v (R.G.degree v) := by
    rw [hcolour, ← hseen]
    cases b <;> simp
  have hW' := waiting_step F hv htu hW (by simp [Decided, hrole, Role.IsDec])
  have hpar := waiting_parent htu hpos hW
  have hbck : ∀ q, ent (R.lt (u + 1) m) = some q → R.G.nbr v q ∈ P.S := by
    intro q hq
    rw [hl', ent_made, hpar] at hq
    split at hq
    · exact (F.arrival hex).1 rfl q hq
    · cases hq
  obtain ⟨F', hd'⟩ := F.add ht₁ hv hnewpos hdec hbck hW' hblack
  let Q : R.Point :=
    { t := u + 1, S := insert v P.S, v := v, e := e, r := .wait, frame := F'
      port := fun i => if i = m then e else ent (R.lt (u + 1) i)
      agrees := by
        rintro ⟨i, hi⟩ a
        have hit : ¬ Decided R t i := fun h => hi ((hd' i).mpr (Or.inl h))
        have him : i ≠ m := fun h => hi ((hd' i).mpr (Or.inr h))
        by_cases ha : a = m
        · subst a
          rw [ite_eq_left rfl, hl', ent_made, hpar, ite_eq_left ⟨i, hit, him⟩]
        · rw [ite_eq_right ha] }
  refine ⟨Q, ?_, ?_⟩
  · change u + 1 + R.charge P.S = t + 1 + R.charge (insert v P.S)
    unfold charge
    rw [Finset.sum_insert (show v ∉ P.S from hv)]
    dsimp [u]
    omega
  · intro i
    by_cases hi : Decided R t i
    · have him : i ≠ m := fun h => hm (h ▸ hi)
      have keep := decided_keeps ht₁ hi
      apply P.simulates Q (P.dfs_decided hi) keep.1
      change GroupDFS.mk D (dfsRole (role (R.lt (u + 1) i)))
        (if i = m then e else ent (R.lt (u + 1) i)) (R.lt (u + 1) i).label = P.light i
      rw [ite_eq_right him, keep.2, Point.light, P.agrees hex i]
    · have hri : GroupDFS.role (P.light i) = .probe := by
        rw [P.light_role]
        change dfsRole (role (R.lt t i)) = .probe
        rw [(F.movers i hi).2.2]
        rfl
      have hei : GroupDFS.ent (P.light i) = e := by
        rw [P.light_ent, P.agrees hex i, (F.movers i hi).2.1]
      by_cases him : i = m
      · subst i
        have hg : P.dfsResult m =
            (GroupDFS.mk D .settled e (R.lt t m).label, .stay) := by
          unfold Point.dfsResult
          simpa only [hei, P.light_label] using
            (GroupDFS.rule_probe_settle (deg := R.G.degree (R.pos P.t m))
              (arr := R.G.rev (R.pos P.t m)) hri (P.empty_view hm hv)
              ((P.key_cmp m).mpr least))
        have hc : dfsRole (role (R.lt (u + 1) m)) = .settled := by
          rw [hcolour]
          cases b <;> rfl
        apply P.simulates Q hg (hnewpos.trans (F.movers m hm).1.symm)
        change GroupDFS.mk D (dfsRole (role (R.lt (u + 1) m)))
          (if m = m then e else ent (R.lt (u + 1) m)) (R.lt (u + 1) m).label =
          GroupDFS.mk D .settled e (R.lt t m).label
        rw [hc, ite_eq_left (show m = m from rfl)]
        simp only [R.label_at]
      · have hg : P.dfsResult i =
            (GroupDFS.mk D .explore e (R.lt t i).label, .stay) := by
          unfold Point.dfsResult
          simpa only [hei, P.light_label] using
            (GroupDFS.rule_probe_wait (deg := R.G.degree (R.pos P.t i))
              (arr := R.G.rev (R.pos P.t i)) hri (P.empty_view hi hv)
              (fun h => notLeast i hi him ((P.key_cmp i).mp h)))
        obtain ⟨hpi, hei', hri'⟩ := hW' i hi him
        apply P.simulates Q hg (hpi.trans (F.movers i hi).1.symm)
        change GroupDFS.mk D (dfsRole (role (R.lt (u + 1) i)))
          (if i = m then e else ent (R.lt (u + 1) i)) (R.lt (u + 1) i).label =
          GroupDFS.mk D .explore e (R.lt t i).label
        simp only [ite_eq_right him, hri', hei', dfsRole, R.label_at]

/-- The result of `exploreStep` when the next port of the scan is `p`: it crosses `p`, with role `explore` if `p` is the parent port and `probe` otherwise, and register the port back. -/
private theorem explore_port {deg : ℕ} {arr : Fin D → Fin D} {me : Mem D}
    {par : Option (Fin D)} {p : Fin D} (hi : p.val = nextIdx deg (ent me)) (hp : p.val < deg) :
    exploreStep D deg arr me par =
      (RootedProgram.mk D (if par = some p then .explore else .probe) (some (arr p)) me.label, .leave p) := by
  have hc : nextIdx deg (ent me) < deg ∧ nextIdx deg (ent me) < D :=
    ⟨hi ▸ hp, hi ▸ p.isLt⟩
  have he : (⟨nextIdx deg (ent me), hc.2⟩ : Fin D) = p := Fin.ext hi.symm
  unfold exploreStep
  rw [dite_eq_left hc, he]
  split_ifs <;> rfl

open MobilityMatters.Survey.Dispersion in
/-- Every point has a successor `Q` with `Tick P Q`. Case analysis: no undecided agent (stay), probe head on a settled node (back or stay), probe head on a new node (`tick_settle`), explore head (`tick_move` or `tick_stay`). -/
theorem Point.next {R : MRun n D k} (P : R.Point) : ∃ Q, Tick P Q := by
  classical
  by_cases hex : ∃ i, ¬ Decided R P.t i
  · by_cases hr : P.r = .probe
    · by_cases hv : P.v ∈ P.S
      · obtain ⟨s, hs, hsp⟩ := (P.frame.nodes _).mp hv
        cases he : P.e with
        | none =>
          apply P.tick_stay
          intro i hi
          obtain ⟨_, hie, hir⟩ := P.frame.movers i hi
          obtain ⟨hset, _, hpar⟩ := P.filled_view hi hs hsp
          refine ⟨by simp [result, rule, hir, hr, hie, he, hset], ?_⟩
          exact GroupDFS.rule_probe_none (by simp only [P.light_role, hir, hr, dfsRole]) hpar
            (by rw [P.light_ent, P.agrees hex i, hie, he])
        | some p =>
          have hparent := (P.frame.arrival hex).1 hr p he
          refine P.tick_move hex p .explore (Or.inr (Or.inl rfl)) ?_ ?_
          · intro _
            constructor
            · intro h
              cases h
            · exact fun _ => hparent
          · intro i hi
            obtain ⟨hip, hie, hir⟩ := P.frame.movers i hi
            obtain ⟨hset, _, hpar⟩ := P.filled_view hi hs hsp
            refine ⟨by simp [result, rule, hip, hir, hr, hie, he, hset], ?_⟩
            unfold Point.dfsResult
            rw [hip]
            exact GroupDFS.rule_probe_back (by simp only [P.light_role, hir, hr, dfsRole]) hpar
              (by rw [P.light_ent, P.agrees hex i, hie, he])
      · exact P.tick_settle hr hv hex
    · have hv := (P.frame.arrival hex).2 hr
      obtain ⟨s, hs, hsp⟩ := (P.frame.nodes _).mp hv
      let par := ent (R.lt P.t s)
      let idx := nextIdx (R.G.degree P.v) P.e
      have hgroup : dfsRole P.r = .explore := by
        rcases P.frame.group with h | h | h
        · exact (hr h).elim
        · simp only [h, dfsRole]
        · simp only [h, dfsRole]
      have explore (i : Fin k) (hi : ¬ Decided R P.t i) :
          R.result P.t i = exploreStep D (R.G.degree P.v) (R.G.rev P.v) (R.lt P.t i) par := by
        obtain ⟨hip, _, hir⟩ := P.frame.movers i hi
        have hd := (P.filled_view hi hs hsp).2.1
        rcases P.frame.group with h | h | h
        · exact (hr h).elim
        · simp [result, rule, hip, hir, h, hd, par]
        · simp [result, rule, hip, hir, h, hd, par]
      by_cases hin : idx < R.G.degree P.v
      · let p : Fin D := ⟨idx, lt_of_lt_of_le hin (R.G.degree_le P.v)⟩
        let r : Role := if par = some p then .explore else .probe
        have hrd : GroupRole r := by
          by_cases h : par = some p
          · exact Or.inr (Or.inl (ite_eq_left h))
          · exact Or.inl (ite_eq_right h)
        have hmap : dfsRole r = (if par = some p then .explore else .probe) := by
          dsimp only [r]
          split_ifs <;> rfl
        refine P.tick_move hex p r hrd ?_ ?_
        · intro _
          constructor
          · intro _ q hq
            have he := Option.some.inj hq
            subst q
            rw [R.G.rev_spec P.v p hin]
            exact hv
          · intro h
            have he : par = some p := by
              by_contra hn
              exact h (ite_eq_right hn)
            have hb := P.frame.parent s p hs he
            rwa [hsp] at hb
        · intro i hi
          obtain ⟨hip, hie, hir⟩ := P.frame.movers i hi
          have hidx : p.val = nextIdx (R.G.degree P.v) (ent (R.lt P.t i)) :=
            (congrArg (nextIdx (R.G.degree P.v)) hie).symm
          constructor
          · rw [explore i hi]
            exact explore_port hidx hin
          · unfold Point.dfsResult
            rw [hip, hmap]
            exact GroupDFS.rule_explore (p := p)
              (by simp only [P.light_role, hir, hgroup])
              (P.filled_view hi hs hsp).2.2
              (by simpa only [P.light_ent, P.agrees hex i] using hidx) hin
      · apply P.tick_stay
        intro i hi
        obtain ⟨hip, hie, hir⟩ := P.frame.movers i hi
        have hidx : ¬ nextIdx (R.G.degree P.v) (ent (R.lt P.t i)) < R.G.degree P.v := by
          rw [hie]
          exact hin
        refine ⟨by rw [explore i hi]; simp [exploreStep, hidx], ?_⟩
        unfold Point.dfsResult
        rw [hip]
        exact GroupDFS.rule_explore_stay (by simp only [P.light_role, hir, hgroup])
          (P.filled_view hi hs hsp).2.2 (by simpa only [P.light_ent, P.agrees hex i] using hidx)
  · exact P.tick_stay (fun i hi => (hex ⟨i, hi⟩).elim)

def start (R : MRun n D k) : R.Point where
  t := 0
  S := ∅
  v := R.root
  e := none
  r := .probe
  frame := by
    have hd (i : Fin k) : ¬ Decided R 0 i := by simp [Decided, (R.hinit i).1, Role.IsDec]
    refine ⟨Or.inl rfl, fun i _ => ⟨R.hroot i, (R.hinit i).2, (R.hinit i).1⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      simp [hd]
    · intro a _ ha
      exact (hd a ha).elim
    · intro i _ hi
      exact (hd i hi).elim
    · intro _
      constructor
      · intro _ q h
        cases h
      · intro h
        exact (h rfl).elim
    · constructor
      · intro a _ _ _ h
        exact (hd a (Or.inl h)).elim
      · intro a h
        exact (hd a (Or.inr h)).elim
  port := fun i => ent (R.lt 0 i)
  agrees := fun _ _ => rfl

noncomputable def points (R : MRun n D k) : ℕ → R.Point
  | 0 => R.start
  | s + 1 => Classical.choose ((points R s).next)

/-- Consecutive points of the chosen sequence are related by `Tick`. -/
theorem points_tick (R : MRun n D k) (s : ℕ) :
    Tick (R.points s) (R.points (s + 1)) :=
  Classical.choose_spec ((R.points s).next)

/-- The actual round of the `s`-th point is `s` plus the charge of its settled nodes: only newly settled nodes cost extra rounds. -/
private theorem points_time (R : MRun n D k) (s : ℕ) :
    (R.points s).t = s + R.charge (R.points s).S := by
  induction s with
  | zero => simp [points, start, charge]
  | succ s ih =>
    have h := (R.points_tick s).1
    omega

open MobilityMatters.Survey.Dispersion in
noncomputable def dfsRun (R : MRun n D k) : GroupDFS.Run n D k where
  G := R.G
  pos := fun s => R.pos (R.points s).t
  lt := fun s => (R.points s).light
  O := fun s => (R.points s).view
  hO := fun s => (R.points s).view_mem
  hstep := fun s i => (R.points_tick s).2 i
  lab := R.lab
  hlab := R.hlab
  hlab0 := R.hlab0
  hinit := by
    intro i
    rw [Point.light_role, Point.light_ent]
    change dfsRole (role (R.lt 0 i)) = .probe ∧ ent (R.lt 0 i) = none
    exact ⟨by simp only [(R.hinit i).1, dfsRole], (R.hinit i).2⟩
  root := R.root
  hroot := R.hroot
  hk := R.hk
  hconn := R.hconn

open scoped BigOperators in
/-- The charge of any set of nodes is at most `2 ∑ deg + n`. -/
private theorem charge_le (R : MRun n D k) (S : Finset (Fin n)) :
    R.charge S ≤ 2 * (∑ v, R.G.degree v) + n := by
  unfold charge
  calc
    (∑ v ∈ S, (2 * R.G.degree v + 1)) ≤ ∑ v : Fin n, (2 * R.G.degree v + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]

open MobilityMatters.Survey.Dispersion in
open scoped BigOperators in
/-- When `k ≤ n`, some point has every agent decided, at an actual round `≤ 4 ∑ deg + n + 3`. The projected group DFS disperses within `2 ∑ deg + 3` steps (`GroupDFS.Run.disperses_deg`), and `points_time` and `charge_le` convert projected steps to rounds. -/
private theorem reaches_decided (R : MRun n D k) (hkn : k ≤ n) :
    ∃ Q : R.Point, Q.t ≤ 4 * (∑ v, R.G.degree v) + n + 3 ∧ ∀ i, Decided R Q.t i := by
  obtain ⟨s, hs, hf⟩ := GroupDFS.Run.disperses_deg R.dfsRun hkn
  refine ⟨R.points s, ?_, fun i => ((R.points s).light_settled i).mp (hf.1 i)⟩
  have hcharge := R.charge_le (R.points s).S
  rw [R.points_time]
  change s ≤ 2 * (∑ v, R.G.degree v) + 3 at hs
  omega

/-- **The run stabilises on an independent and dominating set** (hence minimal dominating; the
step is `independent_dominating_isMinimalDominating`, used in `RootedBridge`) (with `k = n`):
from a round
`T ≤ 8 ∑ deg + 4 n + 8` on, no agent moves or changes its memory, every agent is a decided
settler (black or white), the agents are on pairwise distinct nodes, no two distinct black agents
are adjacent, and every white agent is adjacent to a black one. -/
theorem final (R : MRun n D k) (hkn : k = n) :
    ∃ T, T ≤ 8 * (∑ v, R.G.degree v) + 4 * n + 8 ∧
      (∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a ∧ R.lt t a = R.lt T a) ∧
      (∀ a, (role (R.lt T a)).IsDec) ∧
      (∀ a b, R.pos T a = R.pos T b → a = b) ∧
      (∀ a b, a ≠ b → PAdj R.G (R.pos T a) (R.pos T b) → role (R.lt T a) = .black →
        role (R.lt T b) ≠ .black) ∧
      (∀ a, role (R.lt T a) = .white →
        ∃ b, PAdj R.G (R.pos T a) (R.pos T b) ∧ role (R.lt T b) = .black) := by
  obtain ⟨Q, hQ, hd⟩ := R.reaches_decided (Nat.le_of_eq hkn)
  exact ⟨Q.t, by omega, fun _ ht a => decided_keeps ht (hd a), hd,
    fun a b h => Q.frame.unique a b (hd a) (hd b) h, Q.frame.colours.1, Q.frame.colours.2⟩

end MRun

end MobilityMatters.Survey.MdsAgents.RootedProgram
