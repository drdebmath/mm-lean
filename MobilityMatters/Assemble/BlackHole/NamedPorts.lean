module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleSodTwoAgents

@[expose] public section

/-!
# Named ports in asynchronous black-hole search

Dobrev2006Searching, §2.1 pp. 4–5 and §4 pp. 17–21. Graph slots are internal.
Agents know the number of nodes and the public coding and decoding functions.
The scheduler separates departures from arrivals. A visit to the black hole
destroys the visiting agent before it can observe or write the whiteboard.

| Source | Lean name | Status |
|---|---|---|
| §4 p. 17, coding and decoding of nonempty routes | `neighbouring_valid` | PROVED |
| §4 p. 17, neighbouring labels on a six-node ring | `cycle_separating_execution` | PROVED |
| Extension of neighbouring coding to all walks, including the empty walk | `cycle_no_all_walk_coding` | REFUTED |
| Theorem 4.1 p. 18, two agents and O(n²) | `legacy_sod_two_agents_moves` | PROVED at the legacy binding only |
| Theorem 4.1 p. 18, two agents and O(n²) on the full source interface | | WITHHELD |
| Theorem 4.2 pp. 20–21, the two-agent Ω(n²) lower half of Θ(n²) | | NOT STATED |

The legacy two-agent and O(n²) survey rows retain their original binding.
The named binding and the Θ lower half are withheld. Theorem 4.2 uses a
family with unseen names selected along a prefix. Its transfer would require
fixed completions and a fair execution with the same public functions, on
their whole domain, across indistinguishable completions.
-/

namespace MobilityMatters.Assemble.BlackHole.NamedPorts

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers
open MobilityMatters.Papers.BlackHoleModel (NoLoops TwoConnected Fair roundRobin
  roundRobin_fair ring ring_noLoops ring_twoConnected)


variable {V S W : Type*} {D k : ℕ}

/-- The port names of a graph. Only values at valid incidences are observable. -/
structure Labelling (G : PortGraph V D) where
  label : V → Fin D → ℕ
  injective : ∀ x p q, p.val < G.degree x → q.val < G.degree x →
    label x p = label x q → p = q

variable {G : PortGraph V D}

/-- The local port names, with each name occurring once. -/
def ports (L : Labelling G) (x : V) : Finset ℕ :=
  Finset.univ.map
    ⟨fun p : Fin (G.degree x) => L.label x ⟨p.val, p.isLt.trans_le (G.degree_le x)⟩,
      fun p q he => Fin.ext (congrArg (fun r : Fin D => r.val) (L.injective x _ _ p.isLt q.isLt he))⟩

@[simp] theorem ports_card (L : Labelling G) (x : V) : (ports L x).card = G.degree x := by
  simp [ports]

/-- Resolve a public name at the current node. -/
noncomputable def resolve (L : Labelling G) (x : V) (a : ℕ) : Option (Fin D) := by
  classical
  exact if h : ∃ p : Fin D, p.val < G.degree x ∧ L.label x p = a then
    some (Classical.choose h) else none

@[simp] theorem resolve_eq_some (L : Labelling G) (x : V) (a : ℕ) (p : Fin D) :
    resolve L x a = some p ↔ p.val < G.degree x ∧ L.label x p = a := by
  classical
  unfold resolve
  split
  next h =>
    have hw := Classical.choose_spec h
    constructor
    · intro he
      rwa [Option.some.inj he] at hw
    · intro hp
      exact congrArg some (L.injective x _ _ hw.1 hp.1 (hw.2.trans hp.2.symm))
  next h =>
    exact ⟨by simp, fun hp => (h ⟨p, hp⟩).elim⟩

/-- Interpret a reported path by resolving each name at the node where it is used. -/
noncomputable def follow (L : Labelling G) : V → List ℕ → Option V
  | x, [] => some x
  | x, a :: as => (resolve L x a).bind fun p => follow L (G.nbr x p) as

/-- Public coding and decoding, with no access to a node or to its incidence table. -/
structure PublicSoD where
  code : List ℕ → ℕ
  decode : ℕ → ℕ → ℕ

/-- Handle an empty suffix internally. A singleton is coded directly. -/
def PublicSoD.prepend (c : PublicSoD) (a : ℕ) : Option ℕ → ℕ
  | none => c.code [a]
  | some s => c.decode a s

/-- Dobrev2006Searching §4, on valid nonempty routes from the same node. -/
def ValidSoD (L : Labelling G) (c : PublicSoD) : Prop :=
  (∀ x p q y z, p ≠ [] → q ≠ [] → follow L x p = some y → follow L x q = some z →
    (c.code p = c.code q ↔ y = z)) ∧
  ∀ x a p y, follow L x (a :: p) = some y →
    c.prepend a (if p = [] then none else some (c.code p)) = c.code (a :: p)

/-- A robot can classify an incident edge by comparing its singleton code to
the code of any valid nonempty route to the node it seeks. -/
theorem edge_classification (L : Labelling G) (c : PublicSoD) (hc : ValidSoD L c)
    {x y : V} {a : ℕ} {p : Fin D} {out : List ℕ} (ha : resolve L x a = some p)
    (hne : out ≠ []) (hy : follow L x out = some y) :
    c.code [a] = c.code out ↔ G.nbr x p = y :=
  hc.1 x [a] out _ y (by simp) hne (by simp [follow, ha]) hy

/-- The local name of a port is the public name of its destination. -/
def neighbouring (G : PortGraph V D) (nodeName : V ↪ ℕ) : Labelling G where
  label x p := nodeName (G.nbr x p)
  injective x p q hp hq he := by
    by_contra hn
    exact G.nbr_inj x p q hp hq hn (nodeName.injective he)

/-- These public functions are independent of the graph and the node names. -/
def neighbouringCode : PublicSoD where
  code p := p.getLast?.getD 0
  decode _ suffix := suffix

@[simp] theorem neighbouring_singleton (a : ℕ) :
    neighbouringCode.prepend a none = a := rfl

private theorem last_eq_nodeName (f : V ↪ ℕ) (x y : V) (p : List ℕ)
    (hne : p ≠ []) (h : follow (neighbouring G f) x p = some y) :
    neighbouringCode.code p = f y := by
  induction p generalizing x with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    rw [follow] at h
    cases hr : resolve (neighbouring G f) x a with
    | none => simp [hr] at h
    | some q =>
      simp only [hr, Option.bind_some] at h
      cases as with
      | nil =>
        have he : G.nbr x q = y := Option.some.inj h
        exact ((resolve_eq_some _ _ _ _).1 hr).2.symm.trans (congrArg f he)
      | cons b bs => simpa [neighbouringCode] using ih _ (by simp) h

theorem neighbouring_valid (G : PortGraph V D) (f : V ↪ ℕ) :
    ValidSoD (neighbouring G f) neighbouringCode := by
  constructor
  · intro x p q y z hp hq hy hz
    rw [last_eq_nodeName f x y p hp hy, last_eq_nodeName f x z q hq hz]
    exact f.injective.eq_iff
  · intro x a p y _
    cases p <;> simp [PublicSoD.prepend, neighbouringCode]

/-- A view gives the set of incident names, the whiteboard, and both labels
of the link used on the last arrival (local end first). -/
structure View (W : Type*) where
  ports : Finset ℕ
  board : W
  entry : Option ℕ
  departure : Option ℕ

inductive Action where
  | wait
  | go (name : ℕ)
  | stop (out : List ℕ)

structure Protocol (S W : Type*) where
  init : ℕ → S
  board0 : W
  act : S → View W → S × W × Action

/-- Transit records an internal slot; a terminated agent retains its exact report. -/
inductive Status (D : ℕ) where
  | here
  | transit (p : Fin D)
  | dead
  | done (out : List ℕ)
  deriving DecidableEq

structure Config (V S W : Type*) (D k : ℕ) where
  pos : Fin k → V
  status : Fin k → Status D
  entry : Fin k → Option (Fin D)
  state : Fin k → S
  board : V → W

def init (P : Protocol S W) (h : V) : Config V S W D k :=
  ⟨fun _ => h, fun _ => .here, fun _ => none, fun i => P.init i.val, fun _ => P.board0⟩

def viewOf (L : Labelling G) (c : Config V S W D k) (i : Fin k) : View W :=
  let x := c.pos i
  ⟨ports L x, c.board x, (c.entry i).map (L.label x),
    (c.entry i).map fun q => L.label (G.nbr x q) (G.rev x q)⟩

/-- Following the reverse slot twice recovers the original departure slot. -/
private theorem rev_rev (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    G.rev (G.nbr x p) (G.rev x p) = p := by
  have hq := G.rev_valid x p hp
  have hv := G.rev_valid (G.nbr x p) (G.rev x p) hq
  have he := G.rev_spec (G.nbr x p) (G.rev x p) hq
  rw [G.rev_spec x p hp] at hv he
  by_contra hn
  exact G.nbr_inj x _ p hv hp hn he

noncomputable def afterAct (L : Labelling G) (x : V) : Action → Status D
  | .wait => .here
  | .go a => ((resolve L x a).map Status.transit).getD .here
  | .stop out => .done out

variable [DecidableEq V] in
def arriveStep (G : PortGraph V D) (b : V) (c : Config V S W D k) (i : Fin k)
    (p : Fin D) : Config V S W D k :=
  if G.nbr (c.pos i) p = b then { c with status := Function.update c.status i .dead }
  else
    { c with
      pos := Function.update c.pos i (G.nbr (c.pos i) p)
      entry := Function.update c.entry i (some (G.rev (c.pos i) p))
      status := Function.update c.status i .here }

variable [DecidableEq V] in
/-- An arrival at a safe node reveals both labels of the traversed link. -/
theorem arrival_names (L : Labelling G) (b : V) (c : Config V S W D k) (i : Fin k)
    (p : Fin D) (hp : p.val < G.degree (c.pos i)) (hb : G.nbr (c.pos i) p ≠ b) :
    let view := viewOf L (arriveStep G b c i p) i
    view.entry = some (L.label (G.nbr (c.pos i) p) (G.rev (c.pos i) p)) ∧
      view.departure = some (L.label (c.pos i) p) := by
  simp [arriveStep, hb, viewOf, G.rev_spec _ _ hp, rev_rev _ _ hp]

noncomputable def actStep (L : Labelling G) (P : Protocol S W) (c : Config V S W D k)
    (i : Fin k) : Config V S W D k := by
  classical
  let r := P.act (c.state i) (viewOf L c i)
  exact { c with
    state := Function.update c.state i r.1
    board := Function.update c.board (c.pos i) r.2.1
    status := Function.update c.status i (afterAct L (c.pos i) r.2.2) }

variable [DecidableEq V] in
noncomputable def step (L : Labelling G) (b : V) (P : Protocol S W)
    (c : Config V S W D k) (e : Fin k × Bool) : Config V S W D k :=
  if e.2 = true then
    match c.status e.1 with
    | .here => actStep L P c e.1
    | .transit p => arriveStep G b c e.1 p
    | .dead | .done _ => c
  else c

variable [DecidableEq V] in
noncomputable def run (L : Labelling G) (b h : V) (P : Protocol S W)
    (σ : ℕ → Fin k × Bool) : ℕ → Config V S W D k
  | 0 => init P h
  | t + 1 => step L b P (run L b h P σ t) (σ t)

def Alive (c : Config V S W D k) (i : Fin k) : Prop := c.status i ≠ .dead

def Solved (L : Labelling G) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧
  ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ follow L (c.pos i) out = some b

def IsMove (c c' : Config V S W D k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

variable [DecidableEq V] in
noncomputable def movesBefore (L : Labelling G) (b h : V) (P : Protocol S W)
    (σ : ℕ → Fin k × Bool) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter fun t =>
    IsMove (run L b h P σ t) (run L b h P σ (t + 1)) (σ t).1).card

/-! ## Legacy names -/

def legacy (G : PortGraph V D) : Labelling G :=
  ⟨fun _ => Fin.val, fun _ _ _ _ _ => Fin.ext⟩

@[simp] theorem legacy_label (x : V) (p : Fin D) : (legacy G).label x p = p.val := rfl

theorem legacy_ports (G : PortGraph V D) (x : V) :
    ports (legacy G) x = Finset.range (G.degree x) := by
  ext a
  simp [ports, legacy]
  exact ⟨fun ⟨p, hp⟩ => hp ▸ p.isLt, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

private theorem resolve_legacy (x : V) (p : Fin D) :
    resolve (legacy G) x p.val = if p.val < G.degree x then some p else none := by
  split
  next hp => exact (resolve_eq_some _ _ _ _).2 ⟨hp, rfl⟩
  next hp =>
    cases hr : resolve (legacy G) x p.val with
    | none => rfl
    | some q =>
      obtain ⟨hq, he⟩ := (resolve_eq_some _ _ _ _).1 hr
      change q.val = p.val at he
      exact (hp (he ▸ hq)).elim

theorem follow_legacy (G : PortGraph V D) (x : V) (p : List (Fin D)) :
    follow (legacy G) x (p.map Fin.val) = BlackHoleModel.follow (BlackHoleModel.net G) x p := by
  induction p generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, follow, resolve_legacy, BlackHoleModel.follow]
    change (if a.val < G.degree x then some a else none).bind
      (fun p => follow (legacy G) (G.nbr x p) (as.map Fin.val)) =
      (if a.val < G.degree x then BlackHoleModel.follow (BlackHoleModel.net G) (G.nbr x a) as
        else none)
    by_cases ha : a.val < G.degree x
    · simpa [ha] using ih (G.nbr x a)
    · simp [ha]

/-- The existing all-walk predicate, in named-route syntax on the legacy image. -/
theorem weakSoD_legacy (G : PortGraph V D) (c : List (Fin D) → ℕ) :
    MobilityMatters.Assemble.BlackHole.WeakSoD G c ↔
      ∀ x (p q : List (Fin D)) y z,
        follow (legacy G) x (p.map Fin.val) = some y →
        follow (legacy G) x (q.map Fin.val) = some z → (c p = c q ↔ y = z) := by
  simp only [follow_legacy, MobilityMatters.Assemble.BlackHole.WeakSoD]

def toSlot (D a : ℕ) : Option (Fin D) :=
  if h : a < D then some ⟨a, h⟩ else none

def liftAction : BlackHoleModel.Action D → Action
  | .wait => .wait
  | .go p => .go p.val
  | .stop out => .stop (out.map Fin.val)

def liftStatus : BlackHoleModel.Status D → Status D
  | .here => .here
  | .transit p => .transit p
  | .dead => .dead
  | .done out => .done (out.map Fin.val)

/-- The compatibility adapter retains the legacy bound and ignores the
departure-end label. The generic source algorithm interface has no bound. -/
def adapt (P : BlackHoleModel.Protocol S W D) : Protocol S W where
  init := P.init
  board0 := P.board0
  act s v :=
    let r := P.act s ⟨v.ports.card, v.board, v.entry.bind (toSlot D)⟩
    (r.1, r.2.1, liftAction r.2.2)

/-- Preserve all of the engine state, mapping only the reported path. -/
def liftConfig (c : BlackHoleModel.Config V S W D k) : Config V S W D k :=
  ⟨c.pos, liftStatus ∘ c.status, c.entry, c.state, c.board⟩

private theorem bind_toSlot (p : Option (Fin D)) :
    (p.map Fin.val).bind (toSlot D) = p := by
  cases p with
  | none => rfl
  | some q => simp [toSlot, q.isLt]

private theorem afterAct_legacy (x : V) (a : BlackHoleModel.Action D) :
    afterAct (legacy G) x (liftAction a) = liftStatus (BlackHoleModel.afterAct (BlackHoleModel.net G) x a) := by
  cases a with
  | wait | stop => rfl
  | go p =>
    simp only [afterAct, liftAction, resolve_legacy, BlackHoleModel.afterAct, BlackHoleModel.net]
    by_cases hp : p.val < G.degree x <;> simp [hp, liftStatus]

private theorem actStep_legacy (G : PortGraph V D) (P : BlackHoleModel.Protocol S W D)
    (c : BlackHoleModel.Config V S W D k) (i : Fin k) :
    actStep (legacy G) (adapt P) (liftConfig c) i = liftConfig (BlackHoleModel.actStep (BlackHoleModel.net G) P c i) := by
  simp [actStep, adapt, viewOf, liftConfig, show (legacy G).label (c.pos i) = Fin.val from rfl, BlackHoleModel.actStep, BlackHoleModel.viewOf, BlackHoleModel.net,
    bind_toSlot, Function.comp_update, afterAct_legacy]

variable [DecidableEq V] in
private theorem arriveStep_legacy (G : PortGraph V D) (b : V)
    (c : BlackHoleModel.Config V S W D k) (i : Fin k) (p : Fin D) :
    arriveStep G b (liftConfig c) i p = liftConfig (BlackHoleModel.arriveStep (BlackHoleModel.net G) b c i p) := by
  by_cases hb : G.nbr (c.pos i) p = b <;>
    simp [arriveStep, BlackHoleModel.arriveStep, BlackHoleModel.net, liftConfig, hb, Function.comp_update, liftStatus]

variable [DecidableEq V] in
private theorem step_legacy (G : PortGraph V D) (b : V) (P : BlackHoleModel.Protocol S W D)
    (c : BlackHoleModel.Config V S W D k) (e : Fin k × Bool) :
    step (legacy G) b (adapt P) (liftConfig c) e =
      liftConfig (BlackHoleModel.step (BlackHoleModel.net G) b P c e) := by
  by_cases he : e.2 = true
  · cases hs : c.status e.1 <;>
      simp [step, BlackHoleModel.step, he, show (liftConfig c).status e.1 = liftStatus (c.status e.1) from rfl,
        hs, liftStatus, actStep_legacy, arriveStep_legacy]
  · simp [step, BlackHoleModel.step, he]

variable [DecidableEq V] in
/-- Schedule induction gives agreement of position, status, state, arrivals,
and whiteboards for all times. -/
theorem run_legacy (G : PortGraph V D) (b h : V) (P : BlackHoleModel.Protocol S W D)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    run (legacy G) b h (adapt P) σ t = liftConfig (BlackHoleModel.run (BlackHoleModel.net G) b h P σ t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, BlackHoleModel.run, ih, step_legacy]

@[simp] theorem alive_legacy (c : BlackHoleModel.Config V S W D k) (i : Fin k) :
    Alive (liftConfig c) i ↔ BlackHoleModel.Alive c i := by
  cases hs : c.status i <;> simp [Alive, BlackHoleModel.Alive, liftConfig, liftStatus, hs]

theorem solved_legacy (G : PortGraph V D) (b : V) (c : BlackHoleModel.Config V S W D k) :
    Solved (legacy G) b (liftConfig c) ↔ BlackHoleModel.Solved (BlackHoleModel.net G) b c := by
  simp only [Solved, BlackHoleModel.Solved, alive_legacy]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
  cases hs : c.status i <;> simp [liftConfig, liftStatus, hs, follow_legacy]

private theorem isMove_legacy (c c' : BlackHoleModel.Config V S W D k) (i : Fin k) :
    IsMove (liftConfig c) (liftConfig c') i ↔ MobilityMatters.Assemble.BlackHole.IsMove c c' i := by
  cases hs : c.status i <;> cases ht : c'.status i <;>
    simp [IsMove, MobilityMatters.Assemble.BlackHole.IsMove, liftConfig, liftStatus, hs, ht]

variable [DecidableEq V] in
theorem movesBefore_legacy (G : PortGraph V D) (b h : V) (P : BlackHoleModel.Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T : ℕ) :
    movesBefore (legacy G) b h (adapt P) σ T =
      MobilityMatters.Assemble.BlackHole.movesBefore (BlackHoleModel.net G) b h P σ T := by
  classical
  unfold movesBefore MobilityMatters.Assemble.BlackHole.movesBefore
  congr 1
  apply Finset.filter_congr
  intro t _
  simp only [run_legacy, isMove_legacy]

/-- `sodProtocolCoded`, which is the protocol of `GeneratedSod.sodAlgo`
(`sodAlgo.P n D c := sodProtocolCoded n D c`), on the legacy subcase
`name(x, p) = p.val`. Its solution and move bound transfer through the
execution bridge. The affected builder is `Models.AsyncSod.model_async_sod`,
which is not rebound here.

The hypothesis is `WeakSoD`, a coding of all walks including the empty one.
`cycle_no_all_walk_coding` shows that the neighbouring labelling cannot
satisfy it, so this theorem does not cover the source's neighbouring sense of
direction. -/
theorem legacy_sod_two_agents_moves [Fintype V] [DecidableEq V] (G : PortGraph V D) (h2 : TwoConnected G)
    (c : List (Fin D) → ℕ) (hc : MobilityMatters.Assemble.BlackHole.WeakSoD G c)
    (h b : V) (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    let P := MobilityMatters.Papers.BlackHoleSodTwoAgents.sodProtocolCoded (Fintype.card V) D c
    ∃ T, Solved (legacy G) b (run (legacy G) b h (adapt P) σ T) ∧
      movesBefore (legacy G) b h (adapt P) σ T ≤ 16 * (Fintype.card V) ^ 2 + 6 := by
  dsimp only
  simp only [run_legacy, solved_legacy, movesBefore_legacy]
  exact MobilityMatters.Papers.BlackHoleSodTwoAgents.two_agents_solve_sod_moves G h2 c hc h b hb σ hσ

/-! ## The neighbouring six-node ring -/

def cycle : PortGraph (ZMod 6) 2 := ring 6 (by decide) 2 le_rfl

def cycleNames : Labelling cycle :=
  neighbouring cycle ⟨fun x => 10 + x.val, fun _ _ h => ZMod.val_injective 6 (Nat.add_left_cancel h)⟩

theorem cycle_admitted :
    NoLoops cycle ∧ TwoConnected cycle ∧ ValidSoD cycleNames neighbouringCode :=
  ⟨ring_noLoops _ _, ring_twoConnected _ _, neighbouring_valid _ _⟩

private theorem cycle_go01 : resolve cycleNames 0 11 = some 0 :=
  (resolve_eq_some _ _ _ _).2 ⟨by decide, by decide⟩

private theorem cycle_go10 : resolve cycleNames 1 10 = some 1 :=
  (resolve_eq_some _ _ _ _).2 ⟨by decide, by decide⟩

private theorem cycle_nbr01 : cycle.nbr 0 0 = 1 := by decide
private theorem cycle_nbr10 : cycle.nbr 1 1 = 0 := by decide
private theorem cycle_rev01 : cycle.rev 0 0 = 1 := by decide
private theorem cycle_rev10 : cycle.rev 1 1 = 0 := by decide

private theorem cycle_ports_zero : ports cycleNames 0 = {11, 15} := by decide
private theorem cycle_ports_one : ports cycleNames 1 = {10, 12} := by decide

/-- The first two actions of each robot attempt to cross the test edge and return. -/
def cycleProtocol : Protocol ℕ Unit where
  init := fun _ => 0
  board0 := ()
  act s v :=
    if s = 0 then (1, v.board, .go 11)
    else if s = 1 then (2, v.board, .go 10)
    else (s, v.board, .wait)

/-- Four events for robot 0, followed by the fair round-robin schedule. -/
def cycleSchedule (t : ℕ) : Fin 2 × Bool :=
  if t < 4 then (0, true) else roundRobin 2 (by decide) (t - 4)

private theorem cycleSchedule_fair : Fair cycleSchedule := by
  intro i t
  obtain ⟨s, hs, hi⟩ := roundRobin_fair 2 (by decide) i t
  refine ⟨s + 4, by omega, ?_⟩
  simpa [cycleSchedule, show ¬ s + 4 < 4 by omega] using hi

/-- The test execution starts at node 0, with the black hole at node 3. -/
noncomputable def cycleRun (t : ℕ) :=
  run cycleNames 3 0 cycleProtocol cycleSchedule t

theorem cycle_separating_execution :
    Fair cycleSchedule ∧
    (viewOf cycleNames (cycleRun 0) 0).ports = {11, 15} ∧
    (cycleRun 1).status 0 = .transit 0 ∧
    (cycleRun 2).pos 0 = 1 ∧
    (viewOf cycleNames (cycleRun 2) 0).ports = {10, 12} ∧
    (viewOf cycleNames (cycleRun 2) 0).entry = some 10 ∧
    (viewOf cycleNames (cycleRun 2) 0).departure = some 11 ∧
    (cycleRun 3).status 0 = .transit 1 ∧
    (cycleRun 4).pos 0 = 0 ∧
    (viewOf cycleNames (cycleRun 4) 0).entry = some 11 ∧
    (viewOf cycleNames (cycleRun 4) 0).departure = some 10 := by
  have h03 : (0 : ZMod 6) ≠ 3 := by decide
  have h13 : (1 : ZMod 6) ≠ 3 := by decide
  have h10 : cycleNames.label 1 1 = 10 := by decide
  have h01 : cycleNames.label 0 0 = 11 := by decide
  refine ⟨cycleSchedule_fair, ?_⟩
  simp [cycleRun, run, init, step, actStep, arriveStep, afterAct, cycleSchedule, viewOf,
    cycleProtocol, cycle_go01, cycle_go10, cycle_nbr01, cycle_nbr10, cycle_rev01,
    cycle_rev10, cycle_ports_zero, cycle_ports_one, h03, h13, h10, h01]

/-- No instance-independent renaming of legacy slots yields both views. -/
theorem cycle_no_global_renaming (f : ℕ → ℕ) :
    (ports (legacy cycle) 0).image f ≠ ports cycleNames 0 ∨
      (ports (legacy cycle) 1).image f ≠ ports cycleNames 1 := by
  by_contra! h
  rw [legacy_ports, cycle_ports_zero] at h
  rw [legacy_ports, cycle_ports_one] at h
  have he : ({11, 15} : Finset ℕ) ≠ {10, 12} := by decide
  exact he (h.1.symm.trans h.2)

/-- An empty-walk code would have to be 10 at node 0 and 11 at node 1.
This refutes only extensions of `neighbouringCode` (fixed on nonempty routes by
`hn`) to all walks; it is not an impossibility result for all-walk codings. -/
theorem cycle_no_all_walk_coding (c : List ℕ → ℕ)
    (hn : ∀ a p, c (a :: p) = neighbouringCode.code (a :: p)) :
    ¬ ∀ x p q y z, follow cycleNames x p = some y → follow cycleNames x q = some z →
      (c p = c q ↔ y = z) := by
  intro hs
  have h0 := (hs 0 [] [11, 10] 0 0 rfl (by simp [follow, cycle_go01, cycle_go10,
    cycle_nbr01, cycle_nbr10])).2 rfl
  have h1 := (hs 1 [] [10, 11] 1 1 rfl (by simp [follow, cycle_go01, cycle_go10,
    cycle_nbr01, cycle_nbr10])).2 rfl
  rw [hn 11 [10]] at h0
  rw [hn 10 [11]] at h1
  exact (by decide : (10 : ℕ) ≠ 11) (h0.symm.trans h1)

end MobilityMatters.Assemble.BlackHole.NamedPorts
