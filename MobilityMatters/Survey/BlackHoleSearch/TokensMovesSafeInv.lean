module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArriveEqArrivee
public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.TwoLeDegreeHome

@[expose] public section

/-!
# Dobrev token protocol: the location-typed memory invariant behind Lemma 9 (hub #3216 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: R1 cautious step (p. 32), Alg. 1–7 (pp. 32–37), Lemma 9's proof (p. 40:
"whenever A does not use cautious step, it is crossing an edge not going to Bh").
Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired by #3112).

The invariant `AgOK w b z e m` speaks about one live agent at its *next computation point*:
node `z`, entry port `e`, post-arrival memory `m` (`arriveE`). It is **conditional on survival**
and token-independent: it types every frame of the control stack by the location (node, entry,
trace) at which that frame will start (`FPre`) and the locations at which it may finish (`FExit`),
plus soundness of the safe spanning tree of the local map (`TreeSound`), of the Explore registers
(`ExReg`, `BetaOK`, `VisitedOK`, `RevOK`, `RetOK`) and storeroom knowledge (`KnowsSr`).
Safety of storeroom moves (flags `sr1`, `sr2`) and of Grab-Token line 4 (the move to the other
storeroom) is global and stated separately (hub #3216 split siblings).

| source | Lean name | status |
|---|---|---|
| port graph facts: H has at least two ports (2-connected, ≥ 3 nodes) | `two_le_degree_home` | PROVED (from `TwoConnected` and `NoLoops`) |
| arrival bookkeeping reads only the entry port | `arrive_eq_arriveE`, `arriveE_of_pending_none` | PROVED |
| initial configuration satisfies the invariant | `movesInv_initial` | PROVED (memory invariant only; its preservation is in the sibling tasks) |
| the seven frame groups (one split sibling each) cover every frame | `grp_cover` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensMovesSafeInv
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolTraceSound

/-! ## Ports as natural numbers -/

/-- The node reached from `z` through the port number `p` (`z` itself if `p ≥ D`). -/
def nb (w : GraphInst) (z : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.D then w.G.nbr z ⟨p, h⟩ else z

/-- The entry port at the far end of port number `p` of `z` (`0` if `p ≥ D`). -/
def rv (w : GraphInst) (z : Fin w.n) (p : ℕ) : ℕ :=
  if h : p < w.D then (w.G.rev z ⟨p, h⟩).val else 0

/-- The trace update of `arrive` after leaving by port `p` and entering by `e`. -/
def arriveTr (t : List (ℕ × ℕ)) (p e : ℕ) : List (ℕ × ℕ) :=
  match t with
  | s :: t' => if p = s.2 then t' else (p, e) :: s :: t'
  | [] => [(p, e)]

/-- `arrive` on a view with entry `e` (it reads nothing else of the view). -/
def arriveE (e : Option ℕ) (m : Mem) : Mem := arrive ⟨0, e, fun _ => 0, 0⟩ m

/-- A location of an agent: node, entry port, trace. -/
structure Loc (w : GraphInst) where
  z : Fin w.n
  e : Option ℕ
  tr : List (ℕ × ℕ)

/-- One move through port number `p`. -/
def stepL (w : GraphInst) (l : Loc w) (p : ℕ) : Loc w :=
  ⟨nb w l.z p, some (rv w l.z p), arriveTr l.tr p (rv w l.z p)⟩

/-- A walk through a list of port numbers. -/
def walkL (w : GraphInst) (l : Loc w) (ps : List ℕ) : Loc w := ps.foldl (stepL w) l

/-- The node reached by a walk. -/
def walkN (w : GraphInst) (z : Fin w.n) (ps : List ℕ) : Fin w.n := ps.foldl (nb w) z

/-- A move from `z` through port `p` is valid and leads to a node other than the black hole,
or it is a move from H to a storeroom the memory knows to be safe (`sr1`, `sr2`). -/
def SafeStep (w : GraphInst) (b : Fin w.n) (m : Mem) (z : Fin w.n) (p : ℕ) : Prop :=
  p < w.G.degree z ∧
    (nb w z p ≠ b ∨ (z = w.h ∧ ((p = 0 ∧ m.sr1 = true) ∨ (p = 1 ∧ m.sr2 = true))))

/-- Every move of a walk is a `SafeStep`. -/
def SWalk (w : GraphInst) (b : Fin w.n) (m : Mem) : Fin w.n → List ℕ → Prop
  | _, [] => True
  | z, p :: ps => SafeStep w b m z p ∧ SWalk w b m (nb w z p) ps

/-! ## The safe spanning tree of the local map -/

/-- `φ` places the map nodes on real nodes other than Bh, with the right degrees, and every
non-root node's `par = (parent, port at parent, port here)` is a real link from an earlier node. -/
def TreeSound (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  φ 0 = w.h ∧
  (∀ x, x < mp.length → φ x ≠ b ∧ (nodeAt mp x).deg = w.G.degree (φ x)) ∧
  (∀ x, 0 < x → x < mp.length →
    (nodeAt mp x).par.1 < x ∧
    (nodeAt mp x).par.2.1 < w.G.degree (φ (nodeAt mp x).par.1) ∧
    nb w (φ (nodeAt mp x).par.1) (nodeAt mp x).par.2.1 = φ x ∧
    (nodeAt mp x).par.2.2 = rv w (φ (nodeAt mp x).par.1) (nodeAt mp x).par.2.1)

/-! ## Explore registers and the walk β -/

/-- The primary storeroom node. -/
def srL (w : GraphInst) (m : Mem) : Fin w.n := nb w w.h (primP m)

/-- Step `j` of β as recorded. -/
def βport (m : Mem) (j : ℕ) : ℕ × ℕ := m.ex.beta.getD j (0, 0)

/-- The node at position `j` of β walked from the primary storeroom. -/
def βnode (w : GraphInst) (m : Mem) (j : ℕ) : Fin w.n :=
  walkN w (srL w m) ((m.ex.beta.take j).map Prod.fst)

/-- The actual entry port after step `j` of β. -/
def βent (w : GraphInst) (m : Mem) (j : ℕ) : ℕ := rv w (βnode w m j) (βport m j).1

/-- Registers of Explore (Alg. 3 l. 1–2): `l1` leads from the map node `u` to the node `v ≠ Bh`
being explored, entered by `l2`, of degree `dv`; candidates are map nodes. -/
def ExReg (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Prop :=
  m.ex.u < m.map.length ∧ m.ex.l1 < w.G.degree (φ m.ex.u) ∧
  nb w (φ m.ex.u) m.ex.l1 ≠ b ∧ m.ex.l2 = rv w (φ m.ex.u) m.ex.l1 ∧
  m.ex.dv = w.G.degree (nb w (φ m.ex.u) m.ex.l1) ∧
  ∀ x ∈ m.ex.cands, x < m.map.length

/-- β is the sequence of Alg. 3 l. 3 for the current candidate (`mkBeta`, `exBeta`). -/
def BetaOK (w : GraphInst) (m : Mem) : Prop :=
  m.ex.w < m.map.length ∧
  m.ex.beta = mkBeta m.map (primP m) (rv w w.h (primP m)) m.ex.u m.ex.l1 m.ex.l2 m.ex.w ∧
  m.ex.k = 2 + (pathSteps m.map m.map.length m.ex.u).length

/-- The first `j` steps of β were walked: valid ports, nodes other than Bh. -/
def VisitedOK (w : GraphInst) (b : Fin w.n) (m : Mem) (j : ℕ) : Prop :=
  ∀ i, i ≤ j → βnode w m i ≠ b ∧ (i < j → (βport m i).1 < w.G.degree (βnode w m i))

/-- The checked steps `k ≤ i < j` entered by the expected reverse port (Alg. 3 l. 14). -/
def RevOK (w : GraphInst) (m : Mem) (j : ℕ) : Prop :=
  ∀ i, m.ex.k ≤ i → i < j → (βport m i).2 = βent w m i

/-- `ret` holds the actual entry ports of the checked steps `k ≤ i < j`, last first. -/
def RetOK (w : GraphInst) (m : Mem) (j : ℕ) : Prop :=
  m.ex.ret = ((List.range (j - m.ex.k)).map (fun t => βent w m (m.ex.k + t))).reverse

/-- Registers during Verify (Alg. 4): the whole β was walked and checked. -/
def VerOK (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Prop :=
  ExReg w b m φ ∧ BetaOK w m ∧ VisitedOK w b m m.ex.beta.length ∧ RevOK w m m.ex.beta.length

/-- The ports of the `cyc` traversal of β (Alg. 3 l. 6–8), as in `step1`. -/
def cycPorts (β : List (ℕ × ℕ)) : Bool → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | true, j, l + 1 =>
    if β.length = 0 then [] else (β.getD j (0, 0)).1 :: cycPorts β true ((j + 1) % β.length) l
  | false, j, l + 1 =>
    if β.length = 0 then [] else
      (β.getD ((j + β.length - 1) % β.length) (0, 0)).2 ::
        cycPorts β false ((j + β.length - 1) % β.length) l

/-! ## Stack typing -/

/-- At the homebase H with an empty trace (`l.z = w.h`, `l.tr = []`): the location of the frames
that run at H (`vH`, `vH13`, `grab0`, `grab2`, `sus0`, `sus2`–`sus4`, `wk0`, `r4grab`, `scan _ false _`)
and where a finished `home` frame (and a progress `scan`) leaves the agent (`FExit`). -/
def HomeAt {w : GraphInst} (l : Loc w) : Prop := l.z = w.h ∧ l.tr = []

/-- At the primary storeroom, one step from H. -/
def SrAt (w : GraphInst) (m : Mem) (l : Loc w) : Prop :=
  l.z = nb w w.h (primP m) ∧ l.tr = [(primP m, rv w w.h (primP m))]

/-- At the other storeroom, one step from H. -/
def OtherAt (w : GraphInst) (m : Mem) (l : Loc w) : Prop :=
  l.z = nb w w.h (1 - primP m) ∧ l.tr = [(1 - primP m, rv w w.h (1 - primP m))]

/-- Where a frame may start (`l`), read with the current memory `m` and tree placement `φ`. -/
def FPre (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) (l : Loc w) : Fr → Prop
  | .mainLoop => True
  | .home => True
  | .route ps => SWalk w b m l.z ps
  | .scan x true _ => x < m.map.length ∧ l.z = φ x
  | .scan _ false _ => HomeAt l
  | .ini0 => l.z = w.h
  | .ini1 x => x ≤ 1 ∧ (m.abort = true → l.z = w.h) ∧
      (m.abort = false → l.z = nb w w.h x ∧ l.e = some (rv w w.h x))
  | .cs0 _ _ => True
  | .cs1 c _ => ∃ y : Fin w.n, c < w.G.degree y ∧ y ≠ b ∧ l.z = nb w y c ∧ l.e = some (rv w y c)
  | .cs2 c _ => c < w.G.degree l.z ∧ nb w l.z c ≠ b
  | .cs3 c => c < w.G.degree l.z ∧ nb w l.z c ≠ b
  | .exStart u l1 => u < m.map.length ∧ l1 < w.G.degree (φ u) ∧
      (m.abort = true → l.z = φ u) ∧
      (m.abort = false → l.z = nb w (φ u) l1 ∧ l.e = some (rv w (φ u) l1))
  | .exCand => ExReg w b m φ
  | .exBeta => ExReg w b m φ ∧ m.ex.w < m.map.length ∧ l.z = srL w m ∧
      l.e = some (rv w w.h (primP m))
  | .bGo j _ => ExReg w b m φ ∧ BetaOK w m ∧ j ≤ m.ex.beta.length ∧ l.z = βnode w m j ∧
      VisitedOK w b m j ∧ RevOK w m j ∧ RetOK w m j
  | .bChk j => ExReg w b m φ ∧ BetaOK w m ∧ m.ex.k ≤ j ∧ j < m.ex.beta.length ∧
      VisitedOK w b m j ∧ RevOK w m j ∧ RetOK w m j ∧
      (βport m j).1 < w.G.degree (βnode w m j) ∧
      (m.abort = true → l.z = βnode w m j) ∧
      (m.abort = false → l.z = βnode w m (j + 1) ∧ l.e = some (βent w m j))
  | .cyc fwd j left => SWalk w b m l.z (cycPorts m.ex.beta fwd j left)
  | .bWait _ => True
  | .bBack => SWalk w b m l.z m.ex.ret
  | .exAfter => ExReg w b m φ ∧ m.ex.w < m.map.length
  | .vStart => VerOK w b m φ
  | .vH => VerOK w b m φ ∧ HomeAt l
  | .vSr => VerOK w b m φ ∧ SrAt w m l
  | .vSrWait => VerOK w b m φ ∧ SrAt w m l
  | .vLoop => VerOK w b m φ
  | .vOther => True
  | .vH13 => VerOK w b m φ ∧ HomeAt l
  | .vFwd j => VerOK w b m φ ∧ j ≤ m.ex.beta.length ∧ l.z = βnode w m j
  | .vBack j => VerOK w b m φ ∧ j ≤ m.ex.beta.length ∧ l.z = βnode w m j
  | .grab0 => HomeAt l
  | .grab1 => SrAt w m l
  | .grab2 => HomeAt l
  | .grab3 => OtherAt w m l
  | .sus0 => HomeAt l
  | .sus1 => SrAt w m l
  | .sus2 => HomeAt l
  | .sus3 => HomeAt l
  | .sus4 => HomeAt l
  | .sus5 => True
  | .wk0 => HomeAt l
  | .wk1 => SrAt w m l
  | .r4go _ => True
  | .r4take => True
  | .r4grab _ => HomeAt l
  | .r4wake _ => True
  | .r4fin => True

/-- Where a frame started at `l` may finish (`l'`), i.e. where the frame below it starts.
`False`: the frame never finishes; `True`: no constraint. -/
def FExit (w : GraphInst) (m : Mem) (l l' : Loc w) : Fr → Prop
  | .mainLoop => False
  | .home => HomeAt l'
  | .route ps => l' = walkL w l ps
  | .scan _ _ prog => prog = true → HomeAt l'
  | .ini0 => False
  | .ini1 _ => False
  | .cs0 c _ => l'.z = nb w l.z c ∧ l'.e = some (rv w l.z c)
  | .cs1 _ _ => l'.z = l.z ∧ l'.e = l.e
  | .cs2 c _ => l'.z = nb w l.z c ∧ l'.e = some (rv w l.z c)
  | .cs3 c => l'.z = nb w l.z c ∧ l'.e = some (rv w l.z c)
  | .cyc fwd j left => l'.z = walkN w l.z (cycPorts m.ex.beta fwd j left)
  | .bWait _ => l'.z = l.z
  | _ => True

/-- The control stack is typed from the location `l` of its top frame. -/
def StkOK (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Loc w → List Fr → Prop
  | _, [] => True
  | l, f :: rest => FPre w b m φ l f ∧ ∀ l', FExit w m l l' f → StkOK w b m φ l' rest

/-- The cautious step `cs0` on top: who pushed it and from where (needed when it aborts). -/
def TopCtx (w : GraphInst) (m : Mem) (φ : ℕ → Fin w.n) (l : Loc w) : List Fr → Prop
  | .cs0 c ini :: g :: _ => c < w.G.degree l.z ∧
      ((ini = true ∧ g = .ini1 c ∧ l.z = w.h ∧ c ≤ 1) ∨
       (ini = false ∧ ∃ u, g = .exStart u c ∧ u < m.map.length ∧ l.z = φ u) ∨
       (ini = false ∧ ∃ j, g = .bChk j ∧ l.z = βnode w m j ∧ (βport m j).1 = c))
  | [.cs0 _ _] => False
  | _ => True

/-- Frames that consume the `abort` flag. -/
def abortFr : Fr → Bool
  | .ini1 _ | .exStart _ _ | .bChk _ => true
  | _ => false

/-- Frames of Initialize (Alg. 2) before a storeroom is known. -/
def iniFr : Fr → Bool
  | .ini0 | .ini1 _ => true
  | .cs0 _ ini | .cs1 _ ini | .cs2 _ ini => ini
  | _ => false

/-- `abort` is set only between `cs0` and the frame that consumes it. -/
def AbortCtx (m : Mem) : Prop :=
  m.abort = true → ∃ f rest, m.stk = f :: rest ∧ abortFr f = true

/-- Without a known storeroom the agent is still in Initialize. -/
def KnowsSr (m : Mem) : Prop :=
  m.sr1 = false → m.sr2 = false →
    (∀ f ∈ m.stk, iniFr f = true) ∧ (∀ x rest, m.stk = .ini1 x :: rest → m.abort = true)

/-- The entry port leads back to a node other than Bh. -/
def EntryOK (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) : Prop :=
  ∀ e', e = some e' → e' < w.G.degree z ∧ nb w z e' ≠ b

/-- **The memory invariant** of a live agent at node `z`, entry `e`, (post-arrival) memory `m`. -/
def AgOK (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (m : Mem) : Prop :=
  z ≠ b ∧ EntryOK w b z e ∧ m.stk ≠ [] ∧ KnowsSr m ∧ AbortCtx m ∧
  ∃ φ, TreeSound w b m.map φ ∧ StkOK w b m φ ⟨z, e, m.trace⟩ m.stk ∧
    TopCtx w m φ ⟨z, e, m.trace⟩ m.stk

/-- The next computation point of agent `i`: at its node (status `here`), or at the head of
the link it is crossing when that head is not Bh; `m1` is its memory after `arrive`. -/
def NextPt (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) (i : Fin k)
    (z : Fin w.n) (e : Option ℕ) (m1 : Mem) : Prop :=
  ∃ m0, Encodable.decode (α := Mem) (c.agents.state i) = some m0 ∧
    ((c.agents.status i = .here ∧ z = c.agents.pos i ∧ e = (c.agents.entry i).map Fin.val ∧
        m1 = arriveE e m0) ∨
     (∃ q : Fin w.D, c.agents.status i = .transit q ∧ q.val < w.G.degree (c.agents.pos i) ∧
        z = w.G.nbr (c.agents.pos i) q ∧ z ≠ b ∧ e = some (w.G.rev (c.agents.pos i) q).val ∧
        m1 = arriveE e m0))

/-- The invariant of a configuration. -/
def MovesInv (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ i z e m1, NextPt w b c i z e m1 → AgOK w b z e m1

/-- The result of one frame keeps the invariant; a move is valid and is the cautious step,
a `SafeStep`, or Grab-Token line 4 (from H to the other storeroom, `grab3` pushed). -/
def ResOK (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) : Res → Prop
  | .ctl m' => AgOK w b z e m'
  | .act o a _ m' =>
      (a = .wait → AgOK w b z e m') ∧
      ∀ p, a = .go p → p < w.G.degree z ∧
        (o = some (true, some p) ∨ SafeStep w b m' z p ∨
          (z = w.h ∧ p = 1 - primP m' ∧ m'.stk.head? = some .grab3)) ∧
        (nb w z p ≠ b → AgOK w b (nb w z p) (some (rv w z p))
          (arriveE (some (rv w z p)) { m' with pending := some p }))
  | .fin _ _ => True

/-- One frame `f` on top of an invariant memory gives an invariant result, for every view
consistent with the location (any tokens, any carried count). -/
def StepPres (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) : Prop :=
  ∀ (z : Fin w.n) (e : Option ℕ) (m : Mem) (rest : List Fr) (v : NView),
    AgOK w b z e m → TraceBack w b z m.trace → m.stk = f :: rest →
    v.degree = w.G.degree z → v.entry = e →
    ResOK w b z e (step1 N Δ v { m with stk := rest } f)

/-! ## Frame groups (one split sibling each) -/

/-- Main-loop frames (Alg. 1, p. 32): `mainLoop`, `home`, `route`, `scan`. -/
def grpMain : Fr → Bool
  | .mainLoop | .home | .route _ | .scan _ _ _ => true
  | _ => false

/-- Initialize (Alg. 2, p. 33) and the cautious step R1 (p. 32): `ini0`, `ini1`, `cs0`–`cs3`. -/
def grpIni : Fr → Bool
  | .ini0 | .ini1 _ | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .cs3 _ => true
  | _ => false

/-- Explore set-up and return frames (Alg. 3, p. 34): `exStart`, `exCand`, `exBeta`, `exAfter`,
`bWait`, `bBack`. -/
def grpExplore : Fr → Bool
  | .exStart _ _ | .exCand | .exBeta | .exAfter | .bWait _ | .bBack => true
  | _ => false

/-- The walk of β and its checks (Alg. 3 l. 3–15, p. 34): `bGo`, `bChk`, `cyc`. -/
def grpBeta : Fr → Bool
  | .bGo _ _ | .bChk _ | .cyc _ _ _ => true
  | _ => false

/-- Verify frames (Alg. 4, p. 36): `vStart` … `vBack`. -/
def grpVerify : Fr → Bool
  | .vStart | .vH | .vSr | .vSrWait | .vLoop | .vOther | .vH13 | .vFwd _ | .vBack _ => true
  | _ => false

/-- Grab-Token, Suspend and Wake-Up frames (Alg. 5–7, pp. 36–37): `grab0`–`grab3`, `sus0`–`sus5`,
`wk0`, `wk1`. -/
def grpGrab : Fr → Bool
  | .grab0 | .grab1 | .grab2 | .grab3 | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5
  | .wk0 | .wk1 => true
  | _ => false

/-- Frames of rule R4 (p. 35): `r4go`, `r4take`, `r4grab`, `r4wake`, `r4fin`. -/
def grpR4 : Fr → Bool
  | .r4go _ | .r4take | .r4grab _ | .r4wake _ | .r4fin => true
  | _ => false

/-- The seven frame groups cover every frame, so `StepPres` for each group gives it for all frames
(the groups are disjoint, but only the cover is stated). -/
theorem grp_cover (f : Fr) :
    grpMain f = true ∨ grpIni f = true ∨ grpExplore f = true ∨ grpBeta f = true ∨
      grpVerify f = true ∨ grpGrab f = true ∨ grpR4 f = true := by
  cases f <;> simp [grpMain, grpIni, grpExplore, grpBeta, grpVerify, grpGrab, grpR4]

/-! ## Statements of this file -/


/-- Avoiding `z`, H reaches `x`, so H has a port leading to a node other than `z`. -/
theorem exists_port_home_ne (w : GraphInst) (z x : Fin w.n) (hz : w.h ≠ z) (hx : x ≠ z)
    (hxh : x ≠ w.h) : ∃ p : Fin w.D, p.val < w.G.degree w.h ∧ w.G.nbr w.h p ≠ z := by
  have hr := w.twoConnected.2 z w.h x hz hx
  rcases hr.cases_head with h | ⟨c, ⟨_, hcz, p, hp, hpc⟩, _⟩
  · exact absurd h.symm hxh
  · exact ⟨p, hp, hpc ▸ hcz⟩

/-- H has at least two ports (`TwoConnected`: at least three nodes, no cut vertex). -/
theorem two_le_degree_home (w : GraphInst) : 2 ≤ w.G.degree w.h :=
  TokensProtocolImplementation.two_le_degree_home_shared w

/-- `arrive` reads only the entry port of the view. -/
theorem arrive_eq_arriveE (v : NView) (m : Mem) : arrive v m = arriveE v.entry m :=
  arrive_entry_only v m

/-- Without a pending move, `arrive` changes nothing. -/
theorem arriveE_of_pending_none (e : Option ℕ) (m : Mem) (h : m.pending = none) :
    arriveE e m = m := by
  simp [arriveE, arrive, h]

/-- The initial configuration satisfies the invariant (any team size). -/
theorem movesInv_initial (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (k : ℕ) :
    MovesInv w b (initial w k (dobrevProtocol w)) := by
  intro i z e m1 hpt
  obtain ⟨m0, hdec, hcase⟩ := hpt
  have hs : (initial w k (dobrevProtocol w)).agents.state i = Encodable.encode mem0 := rfl
  rw [hs, Encodable.encodek] at hdec
  obtain rfl := Option.some.inj hdec
  rcases hcase with ⟨_, hz, he, hm⟩ | ⟨q, hq, _⟩
  · have hz' : z = w.h := hz
    have he' : e = none := he
    subst hz' he'
    have hm' : m1 = mem0 := by rw [hm]; exact arriveE_of_pending_none none mem0 rfl
    subst hm'
    refine ⟨fun h => hb h.symm, ?_, by simp [mem0], ?_, ?_, ?_⟩
    · intro e' h
      cases h
    · intro _ _
      refine ⟨by simp [mem0, iniFr], ?_⟩
      intro x rest h
      simp [mem0] at h
    · intro h
      simp [mem0] at h
    · refine ⟨fun _ => w.h, ⟨rfl, by simp [mem0], by simp [mem0]⟩, ?_, ?_⟩
      · simp [mem0, StkOK, FPre, FExit]
      · simp [mem0, TopCtx]
  · simp [initial] at hq

end MobilityMatters.Survey.BlackHoleSearch.TokensMovesSafeInv
