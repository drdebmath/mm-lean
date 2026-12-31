module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Papers.BlackHoleTokensMapDiscipline

@[expose] public section

/-!
# An inductive invariant for the safety of the constant-token protocol: design (hub task 6922)

[Flocchini2012PingPong] §4 (PDF pp. 19-23; Theorems 3 and 4, p. 22), on [Dobrev2006Searching] §5
(PDF pp. 21-25; Lemma 5.2, p. 22; Algorithm 3, p. 23; Algorithm 4, p. 24).
The waiting statement is `BlackHoleTokensMapSafetyInv.safety_inv` (hub task 2837): along every
execution of `BlackHoleTokensMapProto.proto` some agent is alive and every history satisfies
`PhInvT`.  This file defines one invariant `InvD`, proves it at the start, proves that it gives that
statement, and reduces its preservation to one named proposition for each action of the protocol.
**The invariant and the repair below are our own, not the papers'.**  No survey row is booked.

**Finding and repair.**  The first version of `NextOKT` kept the node `y'` the walker is going to in
the walker's part, but did not make it the *first new node* of the walker's next route.  After a
chain event the walker keeps only the first new node of that route, which could be another node;
then the black hole could be `y'`, with the walker in transit to it, and lie in the other agent's
part: both agents die (run with 6 nodes in the note of hub task 6922).  Since hub task 6933
`NextOKT.big` has one more conjunct: the first new step of the walker's route enters `y'`.
`BlackHoleTokensMapPhases.exists_nextOKT_first` proves that such a phase exists, and `walkerFirst`
proves the property `WalkerFirst` of the chosen phases.

**The invariant** (`InvH`, global history `HG`, `K = |HG|`).  Each history is a prefix of `HG`, one
is `HG`.  `mk` is the position of the marker node on the agent's own route.  For an agent that has
not terminated, `LiveOK` gives the clauses of its mode.  For the owner `i` of a batch and the reader
`w`, `Sync` says that `w` is current, or **lagging** (`Lag`: the batch is unread and lies at the
marker node of `w`; the first missing event is the next new step of `w` from there, in the phase of
`w`), or **last** (the owner has terminated with a third event of its own, which `w` never reads).
So the bound "at most two missing events" of the notes of hub task 2837 is false: three occur.

| source | Lean | status |
|---|---|---|
| marker position, signals, mode clauses (our design) | `mk`, `sig`, `StartOK`, `WalkOK`, `DetOK`, `LiveOK` | definitions |
| reader and owner (our design) | `Lag`, `Sync`, `AgOK`, `InvH`, `InvD` | definitions |
| the repair, as a property of the chosen phases (ours) | `FirstNew`, `WalkerFirst` | definitions |
| the repair holds | `walkerFirst` (`nextNew_first`) | PROVED (hypotheses: `NoLoops G`, `TwoConnected G`) |
| invariant at the start | `invD_init` | PROVED |
| invariant gives the two conclusions | `invD_goal` (`phInvT_prefix`, `not_both_dead`) | PROVED |
| arrival, dead, terminated, delayed agents | `invD_arrive`, `invD_idle` | PROVED |
| one action in each mode | `StepStart`, `StepWalk0` ... `StepWalk3`, `StepFetch`, `StepTail`, `StepRecyc`, `StepChase` | STATED ONLY |
| the inductive step | `invD_step` | PROVED (CONDITIONAL: `Obligations`, that is the nine `Step` propositions, open, and `WalkerFirst`, proved) |
| the statement of `safety_inv` | `safety_inv_of` | PROVED (CONDITIONAL: the same) |

Other hypotheses: `invD_init` and `safety_inv_of` assume `NoLoops G`, `TwoConnected G`, `b ≠ h`;
`invD_goal`, `invD_arrive`, `invD_idle`, `invD_step` assume `InvD` of the configuration.

**Proof tasks** (flat; each needs only this file): (0) the repair and `WalkerFirst`: done;
(1) `StepStart`; (2) `StepWalk0`; (3) `StepWalk1`; (4) `StepWalk2`; (5) `StepWalk3`;
(6) `StepFetch`; (7) `StepTail` (chain event, pick-up, start of the detour; the only one that uses
`WalkerFirst`); (8) `StepRecyc`; (9) `StepChase`.  Tasks 1, 2 and 4 share the adoption by a reader,
tasks 7 and 9 the posting of an event (`phInvT_snoc`).

Tests (not proofs): an executable copy of the protocol and of `InvD`, with sampled partitions and
routes; the numbers are in the note of hub task 6922.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapInvDesign

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves MobilityMatters.Papers.BlackHoleTokensMapPhases
open MobilityMatters.Papers.BlackHoleTokensMapProto
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-! ## The invariant -/

section Defs

variable (G : PortGraph V D) (h b : V)

/-- The route of the agent `i` in the phase of its history. -/
noncomputable def rt (i : Fin 2) (s : St V) : List V := (phs G h s.hist).route i

/-- The part of the agent `i` in the phase of its history. -/
noncomputable def pt (i : Fin 2) (s : St V) : Finset V := (phs G h s.hist).part i

/-- The next new step of the agent `i` on its own route, from its position `a`. -/
noncomputable def nxt (i : Fin 2) (s : St V) : Option ℕ := nextNew h (rt G h i s) (pt G h i s) s.a

/-- **The position of the marker node** of the agent `i` on its own route: `a`, or the node just
entered when marker `#2` has become marker `#1` (stage 3); the start before the walk begins. -/
noncomputable def mk (i : Fin 2) (s : St V) : ℕ :=
  if s.mode = .walk then (if s.stg = 3 then (nxt G h i s).getD 0 + 1 else s.a) else 0

/-- The number of signals of a batch of value `g`. -/
def sig (g : ℕ) : ℕ := (g - 1) % 2 + 1

/-- The last event of the agent's history is its own. -/
def OwnLast (i : Fin 2) (s : St V) : Prop := s.hist.getLast?.map Prod.fst = some i

/-- An agent before its first action. -/
structure StartOK (s : St V) (st : Status D) : Prop where
  hist : s.hist = []
  here : st = .here
  cur : s.cur = h
  a : s.a = 0
  m1 : s.m1 = none
  m2 : s.m2 = none
  sput : s.sput = false
  bat : s.bat = none
  bcnt : s.bcnt = 0
  rpar : s.rpar = 1

/-- **An agent on its cautious walk.** -/
structure WalkOK (i : Fin 2) (s : St V) : Prop where
  stg : s.stg ≤ 3
  alen : s.a < (rt G h i s).length
  ck : isCk h (rt G h i s) (pt G h i s) s.a
  m1 : s.m1 = some ((rt G h i s).getD (mk G h i s) h, code s.hist.length)
  ex : s.stg ≠ 0 → ∃ j, nxt G h i s = some j
  safe : ∀ t ≤ mk G h i s, (rt G h i s).getD t h ≠ b
  s0 : s.stg = 0 → s.m2 = none ∧ s.cur = (rt G h i s).getD (s.a + s.off) h ∧
    (nxt G h i s = none → s.off = 0) ∧ ∀ j, nxt G h i s = some j → s.a + s.off ≤ j
  s1 : s.stg = 1 → ∀ j, nxt G h i s = some j →
    s.m2 = none ∧ s.cur = (rt G h i s).getD (j + 1) h
  s2 : s.stg = 2 → ∀ j, nxt G h i s = some j →
    s.m2 = some ((rt G h i s).getD (j + 1) h, code s.hist.length) ∧
    (rt G h i s).getD (j + 1) h ≠ b ∧ s.a + s.off ≤ j ∧
    s.cur = (rt G h i s).getD (s.a + s.off) h
  s3 : s.stg = 3 → ∀ j, nxt G h i s = some j →
    s.m2 = none ∧ 1 ≤ s.off ∧ s.a + s.off ≤ j ∧ s.cur = (rt G h i s).getD (s.a + s.off) h

/-- An agent on a detour from the start of its phase, along nodes that are not the black hole. -/
structure DetOK (s : St V) : Prop where
  len : 2 ≤ s.dpath.length
  first : s.dpath.getD 0 h = (phs G h s.hist).s
  stg : s.stg ≤ 1
  off : s.off + 1 + s.stg ≤ s.dpath.length
  cur : s.cur = s.dpath.getD s.off h
  adj : ∀ t, t + 1 < s.dpath.length → Adj G (s.dpath.getD t h) (s.dpath.getD (t + 1) h)
  safe : ∀ x ∈ s.dpath, x ≠ b

/-- **An agent that has not terminated**: the clauses of its mode. -/
structure LiveOK (i : Fin 2) (s : St V) (st : Status D) : Prop where
  big : 2 ≤ (phs G h s.hist).U.card
  dead : st = .dead → s.mode = .walk ∧ s.stg = 1 ∧ s.cur = b
  atb : s.cur = b → s.mode = .walk ∧ s.stg = 1 ∧ st ≠ .here
  start : s.mode = .start → StartOK h s st
  sput : s.mode ≠ .start → s.sput = true
  own : OwnLast i s → (s.mode = .walk ∨ s.mode = .fetch ∨ s.mode = .tail) →
    ∃ g, s.bat = some ((phs G h s.hist).s, g) ∧ sig g ≤ s.hist.length ∧
      s.bcode = code (s.hist.length - sig g)
  batE : ∀ x g, s.bat = some (x, g) → x ∈ (phs G h s.hist).E
  walk : s.mode = .walk → WalkOK G h b i s
  det : s.mode = .fetch ∨ s.mode = .recyc → DetOK G h b s
  fetch : s.mode = .fetch → s.m1 = some ((phs G h s.hist).s, code s.hist.length) ∧
    (s.stg = 0 → s.m2.map Prod.fst = some (s.dpath.getD (s.dpath.length - 1) h) ∧
      s.dpath.getD (s.dpath.length - 1) h ≠ (phs G h s.hist).s) ∧ (s.stg = 1 → s.m2 = none)
  far : s.mode = .tail ∨ s.mode = .recyc ∨ s.mode = .chase →
    b ∉ pt G h i s ∧ s.m1 = none ∧ s.m2 = none
  tail : s.mode = .tail → s.a < (rt G h i s).length ∧ s.cur = (rt G h i s).getD s.a h
  recyc : s.mode = .recyc → ¬ OwnLast i s ∧
    (s.stg = 0 → s.bat.map Prod.fst = some (s.dpath.getD (s.dpath.length - 1) h)) ∧
    (s.stg = 1 → s.bat = none)
  chase : s.mode = .chase → s.bat = none ∧ s.a < (rt G h (oth i) s).length ∧
    s.cur = (rt G h (oth i) s).getD s.a h

/-- The agent has terminated. -/
def IsDone (st : Status D) : Prop := ∃ o, st = .done o

/-- **The reader `w` lags behind the owner `i`**, whose batch it has not read. -/
structure Lag (HG : List (Fin 2 × ℕ)) (i : Fin 2) (s w : St V) (st stw : Status D) : Prop where
  full : s.hist = HG
  lt : w.hist.length < HG.length
  le : HG.length ≤ w.hist.length + 2 ∨ (HG.length = w.hist.length + 3 ∧ IsDone st)
  par : w.rpar = s.bcnt % 2
  mode : w.mode = .start ∨ w.mode = .walk ∨ w.mode = .fetch
  ndone : ¬ IsDone stw
  ev : ∃ j g, nextNew h (rt G h (oth i) w) (pt G h (oth i) w) (mk G h (oth i) w) = some j ∧
    evAt HG w.hist.length = (i, j) ∧
    s.bat = some ((rt G h (oth i) w).getD (mk G h (oth i) w) h, g) ∧
    sig g = min 2 (HG.length - w.hist.length) ∧
    ∀ k, w.hist.length < k → k ≤ HG.length →
      (PkT G h HG k).ph.y = (rt G h (oth i) w).getD (j + 1) h ∧
      (k < HG.length → evAt HG k = (i, (nextNew h ((PkT G h HG k).ph.route (oth i))
        ((PkT G h HG k).ph.part (oth i)) 0).getD 0))

/-- **The reader `w` and the owner `i`**: current, lagging, or last. -/
def Sync (HG : List (Fin 2 × ℕ)) (i : Fin 2) (s w : St V) (st stw : Status D) : Prop :=
  (w.hist = HG ∧ w.rpar = (s.bcnt + 1) % 2) ∨ Lag G h HG i s w st stw ∨
  (w.hist.length + 1 = HG.length ∧ IsDone st ∧ ¬ IsDone stw ∧ w.rpar = (s.bcnt + 1) % 2 ∧
    (evAt HG w.hist.length).1 = i)

/-- **The clauses of the agent `i`** (state `s`) and of the other agent (state `w`). -/
structure AgOK (HG : List (Fin 2 × ℕ)) (i : Fin 2) (s w : St V) (st stw : Status D) : Prop where
  id : s.id = i
  pre : s.hist <+: HG
  rpar : s.rpar ≤ 1
  mm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y
  bat : ∀ x g, s.bat = some (x, g) → 1 ≤ s.bcnt ∧ 1 ≤ g ∧ g ≤ 4 ∧ (g - 1) / 2 = (s.bcnt + 1) % 2
  done : IsDone st → s.hist = HG ∧ (phs G h HG).U.card ≤ 1
  live : ¬ IsDone st → LiveOK G h b i s st
  full : ¬ IsDone st → (s.mode = .tail ∨ s.mode = .recyc ∨ s.mode = .chase) → s.hist = HG
  both : ¬ IsDone st → (s.mode = .recyc ∨ s.mode = .chase) → w.hist = HG
  behind : ¬ IsDone st → s.mode = .chase → s.a ≤ mk G h (oth i) w
  sync : Sync G h HG i s w st stw

/-- **The invariant for the global history `HG`.** -/
structure InvH (HG : List (Fin 2 × ℕ)) (c : Config V (St V) ℕ D 2) : Prop where
  ph : PhInvT G h b HG
  one : ∃ i, (c.state i).hist = HG
  lay : BlackHoleTokensMapDiscipline.Inv G h c
  ag : ∀ i, AgOK G h b HG i (c.state i) (c.state (oth i)) (c.status i) (c.status (oth i))

/-- **The invariant.** -/
def InvD (c : Config V (St V) ℕ D 2) : Prop := ∃ HG, InvH G h b HG c

/-! ## The repair of the phases -/

/-- The first new step of a route enters `y`. -/
def FirstNew (r : List V) (Pt : Finset V) (y : V) : Prop :=
  ∀ j, nextNew h r Pt 0 = some j → r.getD (j + 1) h = y

/-- **The repair, for the chosen phases**: after an event of the agent `e.1`, the first new node of
the other agent's route is the node `y'` it was going to. -/
def WalkerFirst : Prop :=
  ∀ (HG : List (Fin 2 × ℕ)) (e : Fin 2 × ℕ), PhInvT G h b (HG ++ [e]) →
    2 ≤ (phs G h (HG ++ [e])).U.card →
    FirstNew h ((phs G h (HG ++ [e])).route (oth e.1)) ((phs G h (HG ++ [e])).part (oth e.1))
      (phs G h (HG ++ [e])).y

/-! ## The obligations: one for each action -/

/-- An action of an agent at a node whose state satisfies `A` preserves the invariant. -/
def StepIf (A : Fin 2 → St V → Prop) : Prop :=
  ∀ (c : Config V (St V) ℕ D 2) (i : Fin 2), InvD G h b c → c.status i = .here →
    A i (c.state i) → InvD G h b (step (net G) b (proto G h) c (i, true))

/-- The first action: start token, marker, and the reading of a batch at `h`. -/
def StepStart : Prop := StepIf G h b fun _ s => s.mode = .start
/-- Walk, stage 0: read, go towards the next new node, or take up the tail. -/
def StepWalk0 : Prop := StepIf G h b fun _ s => s.mode = .walk ∧ s.stg = 0
/-- Walk, stage 1: put marker `#2` on the new node and go back. -/
def StepWalk1 : Prop := StepIf G h b fun _ s => s.mode = .walk ∧ s.stg = 1
/-- Walk, stage 2: back to marker `#1`; read, or move on with `#2` as `#1`. -/
def StepWalk2 : Prop := StepIf G h b fun _ s => s.mode = .walk ∧ s.stg = 2
/-- Walk, stage 3: to the new marker node. -/
def StepWalk3 : Prop := StepIf G h b fun _ s => s.mode = .walk ∧ s.stg = 3
/-- The detour that fetches marker `#2`. -/
def StepFetch : Prop := StepIf G h b fun _ s => s.mode = .fetch
/-- The tail and the decision before the chase; the chain event uses the repair. -/
def StepTail : Prop := WalkerFirst G h b → StepIf G h b fun _ s => s.mode = .tail
/-- The detour that fetches the read batch. -/
def StepRecyc : Prop := StepIf G h b fun _ s => s.mode = .recyc
/-- The chase: go on, or stop at the other's marker and post an event. -/
def StepChase : Prop := StepIf G h b fun _ s => s.mode = .chase

/-- **All obligations.** -/
structure Obligations : Prop where
  first : WalkerFirst G h b
  start : StepStart G h b
  walk0 : StepWalk0 G h b
  walk1 : StepWalk1 G h b
  walk2 : StepWalk2 G h b
  walk3 : StepWalk3 G h b
  fetch : StepFetch G h b
  tail : StepTail G h b
  recyc : StepRecyc G h b
  chase : StepChase G h b

end Defs

section Proofs

variable {G : PortGraph V D} {h b : V}

/-! ## The start -/

/-- **The invariant holds at the start.** -/
theorem invD_init (hG : NoLoops G) (h2 : TwoConnected G) (hb : b ≠ h) :
    InvD G h b (init (proto G h) h) := by
  have hP := phInvT_nil hG h2 hb
  have hU : 2 ≤ (phs G h []).U.card := by
    have hI := pd0_spec hG h2 (h := h)
    have hU : (phs G h []).U = {h}ᶜ := by
      change (pd0 G h).U = {h}ᶜ
      rw [U_eq_compl hI.ok, hI.hE]
    have hcard := h2.1
    rw [hU, Finset.card_compl, Finset.card_singleton]
    omega
  refine ⟨[], hP, ⟨0, rfl⟩, BlackHoleTokensMapDiscipline.inv_run G h b (fun _ => (0, false)) 0, ?_⟩
  intro i
  have hid : ∀ i : Fin 2, (init (proto G h) h : Config V (St V) ℕ D 2).state i = initSt h i := by
    intro i
    fin_cases i <;> rfl
  have hst : ∀ i : Fin 2, (init (proto G h) h : Config V (St V) ℕ D 2).status i = .here :=
    fun _ => rfl
  rw [hid, hid, hst, hst]
  have hnd : ¬ IsDone (Status.here : Status D) := by rintro ⟨o, ho⟩; cases ho
  refine ⟨rfl, List.prefix_rfl, le_rfl, ?_, ?_, fun hd => absurd hd hnd, fun _ => ?_, ?_, ?_, ?_,
    Or.inl ⟨rfl, rfl⟩⟩
  · intro x c y d hx; cases hx
  · intro x g hx; cases hx
  · refine ⟨hU, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hd; cases hd
    · intro hd; exact absurd hd.symm hb
    · intro hm; exact absurd rfl hm
    · intro ho; simp [OwnLast, initSt] at ho
    · intro x g hx; cases hx
    all_goals (intro hm; simp [initSt] at hm)
  all_goals (intro _ hm; simp [initSt] at hm)

/-! ## The goal -/

/-- The invariant of the phases passes to prefixes. -/
theorem phInvT_prefix {H HG : List (Fin 2 × ℕ)} (hI : PhInvT G h b HG) (hp : H <+: HG) :
    PhInvT G h b H := by
  obtain ⟨t, rfl⟩ := hp
  intro k hk
  have hP : PkT G h (H ++ t) k = PkT G h H k := by
    unfold PkT; rw [tokenTakeAppend H t hk]
  have h0 := hI k (by simp; omega)
  rw [hP] at h0
  refine ⟨h0.1, fun hlt => ?_⟩
  have h1 := h0.2 (by simp; omega)
  rwa [evAt_append t hlt] at h1

lemma pkT_length (HG : List (Fin 2 × ℕ)) : PkT G h HG HG.length = pdT G h HG := by
  simp [PkT]

/-- The agent of the last event. -/
lemma pdT_last {HG : List (Fin 2 × ℕ)} (hne : HG ≠ []) :
    (pdT G h HG).last = some (evAt HG (HG.length - 1)).1 := by
  obtain ⟨l, e, rfl⟩ : ∃ l e, HG = l ++ [e] :=
    ⟨HG.dropLast, HG.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  rw [pdT_snoc]
  have : (l ++ [e]).length - 1 = l.length := by simp
  rw [this, evAt_snoc]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma nextNew_isNew {r : List V} {Pt : Finset V} {a j : ℕ} (hj : nextNew h r Pt a = some j) :
    a ≤ j ∧ IsNew h r Pt j := by
  classical
  have := List.mem_of_mem_head? hj
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2

lemma not_done_dead : ¬ IsDone (Status.dead : Status D) := by rintro ⟨o, ho⟩; cases ho

/-- **A dead agent has the black hole in its part**, also in the phase of the global history. -/
lemma dead_part {HG : List (Fin 2 × ℕ)} {c : Config V (St V) ℕ D 2} (hI : InvH G h b HG c)
    (hnd : ∀ i, ¬ IsDone (c.status i)) (hU : 2 ≤ (phs G h HG).U.card) (i : Fin 2)
    (hd : c.status i = .dead) : b ∈ (phs G h HG).part i := by
  have hA := hI.ag i
  have hL := hA.live (hnd i)
  obtain ⟨hm, hs, hcb⟩ := hL.dead hd
  have hW := hL.walk hm
  obtain ⟨j, hj⟩ := hW.ex (by omega)
  have hcur := (hW.s1 hs j hj).2
  have hB := hI.ag (oth i)
  rw [oth_oth] at hB
  have hmk : mk G h i (c.state i) = (c.state i).a := by simp [mk, hm, hs]
  rcases hB.sync with ⟨hc, -⟩ | hl | ⟨-, hdn, -⟩
  · have hn := (nextNew_isNew hj).2.2.1
    rw [← hcur, hcb] at hn
    simpa [pt, hc] using hn
  · obtain ⟨j', g, hj', hev, -, -, hy⟩ := hl.ev
    rw [oth_oth, hmk] at hj'
    rw [oth_oth] at hy
    have hjj : j' = j := Option.some.inj (hj'.symm.trans hj)
    subst hjj
    have hlt := hl.lt
    have hyK := (hy HG.length hlt le_rfl).1
    rw [pkT_length, ← hcur, hcb] at hyK
    have hne : HG ≠ [] := by rintro rfl; simp at hlt
    have hlast : (evAt HG (HG.length - 1)).1 = oth i := by
      rcases Nat.lt_or_ge (c.state i).hist.length (HG.length - 1) with hk | hk
      · rw [(hy (HG.length - 1) hk (by omega)).2 (by omega)]
      · have : HG.length - 1 = (c.state i).hist.length := by omega
        rw [this, hev]
    have hOK := (hI.ph HG.length le_rfl).1
    rw [pkT_length] at hOK
    obtain ⟨-, i', hi', hp⟩ := hOK.sy (by omega)
    rw [pdT_last hne, hlast] at hi'
    have := hp hU
    rw [← Option.some.inj hi', oth_oth, hyK] at this
    exact this
  · exact absurd hdn (hnd _)

/-- **Not both agents are dead.** -/
theorem not_both_dead {c : Config V (St V) ℕ D 2} (hI : InvD G h b c) : ∃ i, Alive c i := by
  obtain ⟨HG, hI⟩ := hI
  by_contra hcon
  have hd : ∀ i, c.status i = .dead := by
    intro i
    by_contra hi
    exact hcon ⟨i, hi⟩
  have hnd : ∀ i, ¬ IsDone (c.status i) := fun i => by rw [hd i]; exact not_done_dead
  have hU : 2 ≤ (phs G h HG).U.card := by
    obtain ⟨i, hi⟩ := hI.one
    have := ((hI.ag i).live (hnd i)).big
    rwa [hi] at this
  have hOK := (hI.ph HG.length le_rfl).1
  rw [pkT_length] at hOK
  exact Finset.disjoint_left.mp (hOK.ok hU).d01 (dead_part hI hnd hU 0 (hd 0))
    (dead_part hI hnd hU 1 (hd 1))

/-- **The invariant gives the two conclusions of `safety_inv`.** -/
theorem invD_goal {c : Config V (St V) ℕ D 2} (hI : InvD G h b c) :
    (∃ i, Alive c i) ∧ ∀ i, PhInvT G h b (c.state i).hist := by
  refine ⟨not_both_dead hI, fun i => ?_⟩
  obtain ⟨HG, hI⟩ := hI
  exact phInvT_prefix hI.ph (hI.ag i).pre

/-! ## Arrivals, and agents that do not act -/

/-- A live agent in transit that arrives: only the status changes. -/
lemma LiveOK.arrive {i : Fin 2} {s : St V} {st st' : Status D} (hL : LiveOK G h b i s st)
    (hst : st ≠ .here) (h' : (st' = .dead ∧ s.cur = b) ∨ (st' = .here ∧ s.cur ≠ b)) :
    LiveOK G h b i s st' := by
  refine ⟨hL.big, ?_, ?_, fun hm => absurd (hL.start hm).here hst, hL.sput, hL.own, hL.batE,
    hL.walk, hL.det, hL.fetch, hL.far, hL.tail, hL.recyc, hL.chase⟩
  · intro hd
    rcases h' with ⟨-, hc⟩ | ⟨rfl, -⟩
    · have := hL.atb hc
      exact ⟨this.1, this.2.1, hc⟩
    · cases hd
  · intro hc
    rcases h' with ⟨rfl, -⟩ | ⟨-, hn⟩
    · have := hL.atb hc
      exact ⟨this.1, this.2.1, by simp⟩
    · exact absurd hc hn

/-- The clauses of an agent when only the statuses change, and nobody starts or ceases to have
terminated. -/
lemma AgOK.congr_status {HG : List (Fin 2 × ℕ)} {i : Fin 2} {s w : St V}
    {st st' stw stw' : Status D} (hA : AgOK G h b HG i s w st stw)
    (h1 : IsDone st' ↔ IsDone st) (h2 : IsDone stw' ↔ IsDone stw)
    (hL : ¬ IsDone st' → LiveOK G h b i s st') : AgOK G h b HG i s w st' stw' := by
  refine ⟨hA.id, hA.pre, hA.rpar, hA.mm, hA.bat, fun hd => hA.done (h1.1 hd), hL,
    fun hd => hA.full (fun hh => hd (h1.2 hh)), fun hd => hA.both (fun hh => hd (h1.2 hh)),
    fun hd => hA.behind (fun hh => hd (h1.2 hh)), ?_⟩
  rcases hA.sync with hc | hl | ⟨a1, a2, a3, a4, a5⟩
  · exact Or.inl hc
  · refine Or.inr (Or.inl ⟨hl.full, hl.lt, ?_, hl.par, hl.mode, fun hd => hl.ndone (h2.1 hd),
      hl.ev⟩)
    rcases hl.le with hh | ⟨hh, hd⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hh, h1.2 hd⟩
  · exact Or.inr (Or.inr ⟨a1, h1.2 a2, fun hd => a3 (h2.1 hd), a4, a5⟩)

/-- **An arrival preserves the invariant**: the agent dies exactly at the black hole. -/
theorem invD_arrive {c : Config V (St V) ℕ D 2} (hI : InvD G h b c) (i : Fin 2) {p : Fin D}
    (hs : c.status i = .transit p) :
    InvD G h b (step (net G) b (proto G h) c (i, true)) := by
  obtain ⟨HG, hI⟩ := hI
  have hlay := BlackHoleTokensMapDiscipline.inv_step G h b c hI.lay (i, true)
  have hn : (net G).nbr (c.pos i) p = (c.state i).cur := (hI.lay.2.2 i p hs).2
  have key : ∃ st', (step (net G) b (proto G h) c (i, true)).state = c.state ∧
      (step (net G) b (proto G h) c (i, true)).status = Function.update c.status i st' ∧
      ((st' = .dead ∧ (c.state i).cur = b) ∨ (st' = .here ∧ (c.state i).cur ≠ b)) := by
    simp only [step, hs, ↓reduceIte, arriveStep, hn]
    split_ifs with hcb
    · exact ⟨.dead, rfl, rfl, Or.inl ⟨rfl, hcb⟩⟩
    · exact ⟨.here, rfl, rfl, Or.inr ⟨rfl, hcb⟩⟩
  obtain ⟨st', hstate, hstat, hst'⟩ := key
  have hnt : ¬ IsDone (c.status i) := by rw [hs]; rintro ⟨o, ho⟩; cases ho
  have hnt' : ¬ IsDone st' := by
    rcases hst' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> (rintro ⟨o, ho⟩; cases ho)
  have hdone : ∀ k, IsDone (Function.update c.status i st' k) ↔ IsDone (c.status k) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [hnt, hnt']
    · rw [Function.update_of_ne hk]
  refine ⟨HG, hI.ph, by rw [hstate]; exact hI.one, hlay, fun k => ?_⟩
  rw [hstate, hstat]
  refine (hI.ag k).congr_status (hdone k) (hdone (oth k)) (fun hd => ?_)
  have hL := (hI.ag k).live (fun hh => hd ((hdone k).2 hh))
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    exact hL.arrive (by rw [hs]; simp) hst'
  · rw [Function.update_of_ne hk]
    exact hL

/-- **A delay, and an instant of a dead or terminated agent, change nothing.** -/
theorem invD_idle {c : Config V (St V) ℕ D 2} (hI : InvD G h b c) (e : Fin 2 × Bool)
    (he : e.2 = false ∨ c.status e.1 = .dead ∨ IsDone (c.status e.1)) :
    InvD G h b (step (net G) b (proto G h) c e) := by
  have : step (net G) b (proto G h) c e = c := by
    obtain ⟨i, t⟩ := e
    cases t
    · simp [step]
    · rcases he with he | he | ⟨o, he⟩
      · cases he
      · simp only [step, ↓reduceIte]; simp only at he; rw [he]
      · simp only [step, ↓reduceIte]; simp only at he; rw [he]
  rwa [this]

/-! ## The assembly -/

/-- **The inductive step**, from the obligations. -/
theorem invD_step (hO : Obligations G h b) {c : Config V (St V) ℕ D 2} (hI : InvD G h b c)
    (e : Fin 2 × Bool) : InvD G h b (step (net G) b (proto G h) c e) := by
  obtain ⟨i, t⟩ := e
  cases t
  · exact invD_idle hI _ (Or.inl rfl)
  rcases hs : c.status i with _ | p | _ | o
  · have hnd : ¬ IsDone (c.status i) := by rw [hs]; rintro ⟨o, ho⟩; cases ho
    have hw : (c.state i).mode = .walk → (c.state i).stg ≤ 3 := by
      intro hm
      obtain ⟨HG, hI'⟩ := hI
      exact (((hI'.ag i).live hnd).walk hm).stg
    rcases hm : (c.state i).mode with _ | _ | _ | _ | _ | _
    · exact hO.start c i hI hs hm
    · have h3 := hw hm
      obtain h0 | h0 | h0 | h0 : (c.state i).stg = 0 ∨ (c.state i).stg = 1 ∨
        (c.state i).stg = 2 ∨ (c.state i).stg = 3 := by omega
      · exact hO.walk0 c i hI hs ⟨hm, h0⟩
      · exact hO.walk1 c i hI hs ⟨hm, h0⟩
      · exact hO.walk2 c i hI hs ⟨hm, h0⟩
      · exact hO.walk3 c i hI hs ⟨hm, h0⟩
    · exact hO.fetch c i hI hs hm
    · exact hO.tail hO.first c i hI hs hm
    · exact hO.recyc c i hI hs hm
    · exact hO.chase c i hI hs hm
  · exact invD_arrive hI i hs
  · exact invD_idle hI _ (Or.inr (Or.inl hs))
  · exact invD_idle hI _ (Or.inr (Or.inr ⟨o, hs⟩))

/-- The invariant along every execution, from the obligations. -/
theorem invD_run (hG : NoLoops G) (h2 : TwoConnected G) (hb : b ≠ h) (hO : Obligations G h b)
    (σ : ℕ → Fin 2 × Bool) : ∀ t, InvD G h b (run (net G) b h (proto G h) σ t)
  | 0 => invD_init hG h2 hb
  | t + 1 => invD_step hO (invD_run hG h2 hb hO σ t) (σ t)

end Proofs

/-- **The statement of `safety_inv`** (hub task 2837), from the obligations. -/
theorem safety_inv_of (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (hO : Obligations G h b) (σ : ℕ → Fin 2 × Bool) (t : ℕ) :
    (∃ i, Alive (run (net G) b h (proto G h) σ t) i) ∧
    ∀ i, MobilityMatters.Papers.BlackHoleTokensMapPhases.PhInvT G h b
      ((run (net G) b h (proto G h) σ t).state i).hist :=
  invD_goal (invD_run hG h2 hb hO σ t)

/-! ## The repair holds for the chosen phases -/

section Repair

variable {G : PortGraph V D} {h b : V}

omit [Fintype V] [DecidableEq V] in
/-- No step from `a` on and before the next new step is new. -/
lemma nextNew_first {r : List V} {Pt : Finset V} {a j : ℕ} (hj : nextNew h r Pt a = some j)
    {t : ℕ} (hat : a ≤ t) (htj : t < j) : ¬ IsNew h r Pt t := by
  classical
  intro hnew
  unfold nextNew at hj
  rw [List.head?_eq_some_iff] at hj
  obtain ⟨tl, htl⟩ := hj
  have hmem : t ∈ j :: tl := by
    rw [← htl]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by have := hnew.1; omega, hat, hnew⟩
  have hsorted : (j :: tl).Pairwise (· < ·) := by
    rw [← htl]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  rcases List.mem_cons.mp hmem with he | he
  · omega
  · have := (List.pairwise_cons.mp hsorted).1 _ he
    omega

/-- **`WalkerFirst` holds**: after every event the first new step of the walker's route enters the
node `y` of the phase. -/
theorem walkerFirst (hG : NoLoops G) (h2 : TwoConnected G) : WalkerFirst G h b := by
  intro HG e hI hU j hj
  have hlen : HG.length < (HG ++ [e]).length := by simp
  have hPk : PkT G h (HG ++ [e]) HG.length = pdT G h HG := by simp [PkT]
  obtain ⟨hP, hEv⟩ := hI HG.length hlen.le
  obtain ⟨hbig, he⟩ := hEv hlen
  rw [hPk] at hP hbig he
  rw [evAt_snoc] at he
  have hQ := nextT_spec hG h2 (hP.ok hbig) he.new
  rw [← pdT_snoc] at hQ
  change 2 ≤ (pdT G h (HG ++ [e])).ph.U.card at hU
  have hf := (hQ.big (by rw [← hQ.hU]; exact hU)).2.2.2.2
  change _ = (pdT G h (HG ++ [e])).ph.y
  rw [hQ.hy]
  exact hf j (nextNew_isNew hj).2 (fun t ht => nextNew_first hj (Nat.zero_le _) ht)

end Repair

end MobilityMatters.Papers.BlackHoleTokensMapInvDesign
