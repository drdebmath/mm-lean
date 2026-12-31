module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.DegreeTwoLe

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: definitions and basic facts (hub #3182 split)

Used by `TokensInterpreterPorts.dobrev_go_below_degree` (every `.go q` requested by the frames
has `q` below the degree). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3,
pp. 32–37: an agent moves only along ports of its local map (Alg. 1 l. 3, Alg. 3 β_w pp. 33–34,
Alg. 6 l. 6), back along its trace, along the ports actually used in the candidate test
(Alg. 3 l. 14–15, `ExCtx.ret`) and through ports `#1`, `#2` of H.

The invariant `AgentInv w b x ent m` of an agent at node `x` with entry `ent` and memory `m`
(after its arrival has been recorded):
* the trace is a real walk back to H avoiding `Bh` (`TokensProtocolTraceSound.TraceBack`), `x ≠ Bh`;
* the local map is realised by a map `f` from map numbers to nodes along the safe-tree
  pointers `par` (`MapF`: degrees and tree ports are those of real nodes);
* the control stack satisfies `OK`, read top-down with a *context* `PCtx` (what is known of the
  position, entry and trace when a frame starts): `home` starts its tail at H with an empty
  trace, `route ps` moves the context along `ps`, frames that need a position (`scan`, the
  cautious step `cs0`–`cs3`, `exStart`, `exBeta`, `bGo`, `bChk`, `cyc`, `bWait`, `bBack`,
  `vH13`, `vFwd`, `vBack`, `sus0`–`sus2`, `ini0`) state it, all other frames leave an unknown
  context (`anyC`) to their tail. The β walk of a candidate test is described by the real walk
  from the storeroom (`rwPos`, `PrefixOK`) and the backward walk of the expected tree part
  (`swPos`, `SuffixOK`); a cycle (`cyc`) runs over real prefix positions and expected suffix
  positions (`backPos`, `fwdPos`).

`FrameOK w F`: one control frame `F` keeps `AgentInv` and requests moves only through ports
below the degree, for every view with the right degree and entry and every token situation.

| source | Lean name | status |
|---|---|---|
| p. 30 model: degrees ≥ 2 in a 2-connected graph (needed for ports `#1`, `#2`) | `degree_two_le` | PROVED (application of `Shared.DegreeTwoLe.degree_two_le`) |
| port involution | `nbrN_revN`, `revN_lt`, `revN_revN` | PROVED (from `rev_valid`, `rev_spec`, `nbr_inj`) |
| contexts are monotone in knowledge | `ok_mono` | PROVED |
| safe-tree paths of an accurate map are real walks (Alg. 1 l. 3) | `walk_pathSteps` | PROVED |
| trace replay from H reaches the agent (Alg. 3 cautious step return) | `walk_trace` | PROVED |
| numeric ports agree with `Fin` ports below `D` | `nbrN_val`, `revN_val` | PROVED |
| model, n ≥ 3 in a 2-connected graph: a third node and a link avoiding a given node | `exists_ne_ne` (Shared/Helpers15), `exists_adj_ne` | PROVED (helpers of `degree_two_le`) |
| port walks compose; walks over ports `#1`, `#2` (numbers `0`, `1`) always succeed | `walkTo_append`, `walkTo_small` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open TokensProtocolTraceSound (TraceBack)

/-- The neighbour through a port given as a number (the node itself for a number `≥ D`). -/
def nbrN (w : GraphInst) (x : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.D then w.G.nbr x ⟨p, h⟩ else x

/-- The port by which the neighbour through port number `p` of `x` is entered (`rev`), as a
number (`0` for a number `≥ D`). -/
def revN (w : GraphInst) (x : Fin w.n) (p : ℕ) : ℕ :=
  if h : p < w.D then (w.G.rev x ⟨p, h⟩).val else 0

/-- Follow a list of ports from `x`; the result is the last node and the last entry port
(`e` if the list is empty), or `none` if some port is not below the degree. -/
def walkTo (w : GraphInst) : Fin w.n → Option ℕ → List ℕ → Option (Fin w.n × Option ℕ)
  | x, e, [] => some (x, e)
  | x, _, q :: qs =>
    if q < w.G.degree x then walkTo w (nbrN w x q) (some (revN w x q)) qs else none

/-- The node reached by a list of ports. -/
def walkPos (w : GraphInst) (x : Fin w.n) (ps : List ℕ) : Option (Fin w.n) :=
  (walkTo w x none ps).map Prod.fst

/-- What is known when a frame starts: the node, the entry port, the trace (`none` = unknown). -/
structure PCtx (w : GraphInst) where
  /-- The node of the agent, if known. -/
  pos : Option (Fin w.n)
  /-- The entry port of the agent (`some none`: known to have no entry), if known. -/
  ent : Option (Option ℕ)
  /-- The trace of the agent, if known. -/
  tr : Option (List (ℕ × ℕ))

/-- Nothing known. -/
def anyC (w : GraphInst) : PCtx w := ⟨none, none, none⟩

/-- After `home`: at H with an empty trace. -/
def homeC (w : GraphInst) : PCtx w := ⟨some w.h, none, some []⟩

/-- The local map is realised by `f`: map number `0` is H, every other map node's tree pointer
`par = (parent, port at parent, port at node)` is a real link from an earlier node, and degrees
are real. -/
def MapF (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) : Prop :=
  f 0 = w.h ∧ (mp ≠ [] → (nodeAt mp 0).deg = w.G.degree w.h) ∧
  ∀ y, 0 < y → y < mp.length →
    (nodeAt mp y).par.1 < y ∧
    (nodeAt mp y).par.2.1 < w.G.degree (f (nodeAt mp y).par.1) ∧
    nbrN w (f (nodeAt mp y).par.1) (nodeAt mp y).par.2.1 = f y ∧
    revN w (f (nodeAt mp y).par.1) (nodeAt mp y).par.2.1 = (nodeAt mp y).par.2.2 ∧
    (nodeAt mp y).deg = w.G.degree (f y)

/-- The registers of Explore describe a real new link `(u, l1)` of a map node, entered at the
new node by `l2`, whose degree is `dv`. -/
def ExOK (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) : Prop :=
  m.ex.u < m.map.length ∧ m.ex.l1 < w.G.degree (f m.ex.u) ∧
  revN w (f m.ex.u) m.ex.l1 = m.ex.l2 ∧
  w.G.degree (nbrN w (f m.ex.u) m.ex.l1) = m.ex.dv

/-- A candidate is a map node of degree `dv`. -/
def CandOK (m : Mem) (c : ℕ) : Prop := c < m.map.length ∧ (nodeAt m.map c).deg = m.ex.dv

/-- Explore registers and remaining candidates. -/
def ExMem (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) : Prop :=
  ExOK w f m ∧ ∀ c ∈ m.ex.cands, CandOK m c

/-- Length of β. -/
def bn (m : Mem) : ℕ := m.ex.beta.length

/-- Step `j` of β (as read by the frames). -/
def bAt (m : Mem) (j : ℕ) : ℕ × ℕ := m.ex.beta.getD j (0, 0)

/-- The primary storeroom. -/
def srN (w : GraphInst) (m : Mem) : Fin w.n := nbrN w w.h (primP m)

/-- Real position after the first `j` steps of β from the storeroom. -/
def rwPos (w : GraphInst) (m : Mem) (j : ℕ) : Option (Fin w.n) :=
  walkPos w (srN w m) ((m.ex.beta.take j).map Prod.fst)

/-- Position `j` of β reached backwards from the storeroom (position `bn m`) through the
expected reverse ports of steps `bn m - 1, …, j`. -/
def swPos (w : GraphInst) (m : Mem) (j : ℕ) : Option (Fin w.n) :=
  walkPos w (srN w m) (((m.ex.beta.drop j).reverse).map Prod.snd)

/-- The first `j` steps of β are real links from the storeroom whose entry ports are the
expected ones. -/
def PrefixOK (w : GraphInst) (m : Mem) (j : ℕ) : Prop :=
  j ≤ bn m ∧ ∀ i < j, ∃ y, rwPos w m i = some y ∧ (bAt m i).1 < w.G.degree y ∧
    revN w y (bAt m i).1 = (bAt m i).2

/-- From position `k` on, the expected part of β (the reversed tree path of `w` to H and the
step to the storeroom) is real when walked backwards from the storeroom. -/
def SuffixOK (w : GraphInst) (m : Mem) : Prop :=
  ∀ i, m.ex.k ≤ i → i < bn m → ∃ y, swPos w m (i + 1) = some y ∧
    (bAt m i).2 < w.G.degree y ∧ swPos w m i = some (nbrN w y (bAt m i).2) ∧
    revN w y (bAt m i).2 = (bAt m i).1

/-- The fixed data of a candidate test (set by `exBeta`, Alg. 3 l. 3, p. 34): β, the expected
nodes and `k` as computed, the known prefix and the expected suffix real, the first checked
step and every later expected step leave by a port of the expected map node. -/
def BetaStatic (w : GraphInst) (m : Mem) : Prop :=
  m.ex.beta = mkBeta m.map (primP m) (revN w w.h (primP m)) m.ex.u m.ex.l1 m.ex.l2 m.ex.w ∧
  m.ex.nodes = mkNodes m.map m.ex.u m.ex.w ∧
  m.ex.k = 2 + (pathSteps m.map m.map.length m.ex.u).length ∧
  m.ex.k < bn m ∧ PrefixOK w m m.ex.k ∧ SuffixOK w m ∧
  (∃ y, rwPos w m m.ex.k = some y ∧ (bAt m m.ex.k).1 < w.G.degree y) ∧
  ∀ i, m.ex.k < i → i < bn m → m.ex.nodes.getD i 0 ≠ 0 ∧
    (bAt m i).1 < (nodeAt m.map (m.ex.nodes.getD i 0 - 1)).deg

/-- Memory of a candidate test. -/
def TestMem (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) : Prop :=
  ExMem w f m ∧ CandOK m m.ex.w ∧ BetaStatic w m

/-- Memory during Verify: the whole β is a real walk. -/
def VerMem (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) : Prop :=
  TestMem w f m ∧ PrefixOK w m (bn m)

/-- The state of a candidate test before step `j`, the agent at `x`: the walked prefix is real
(and the known one up to `k`), `x` is its end, the next checked step leaves by a port of `x`,
and the recorded entry ports `ret` are a real walk from `x` (empty before checking). -/
def BetaState (w : GraphInst) (m : Mem) (j : ℕ) (x : Fin w.n) : Prop :=
  j ≤ bn m ∧ PrefixOK w m (max j m.ex.k) ∧ rwPos w m j = some x ∧
  (m.ex.k ≤ j → j < bn m → (bAt m j).1 < w.G.degree x) ∧
  (j ≤ m.ex.k → m.ex.ret = []) ∧ (walkTo w x none m.ex.ret).isSome

/-- Position after `t` backward steps of a cycle started at position `j`. -/
def backPos (w : GraphInst) (m : Mem) (j t : ℕ) : Option (Fin w.n) :=
  if t ≤ j then rwPos w m (j - t) else swPos w m (j + bn m - t)

/-- Position after `t` forward steps of a cycle started at the expected position `j`. -/
def fwdPos (w : GraphInst) (m : Mem) (j t : ℕ) : Option (Fin w.n) :=
  if j + t < bn m then swPos w m (j + t) else rwPos w m (j + t - bn m)

/-- What a cautious step on port `l` of node `z` must leave to the frames below it. -/
def CsCont (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (z : Fin w.n) (l : ℕ) :
    List Fr → Prop
  | [.ini1 _] => m.map ≠ []
  | [.exStart y p, .mainLoop] => z = f y ∧ l = p ∧ y < m.map.length
  | [.bChk j, .mainLoop] => TestMem w f m ∧ m.ex.k ≤ j ∧ j < bn m ∧ l = (bAt m j).1 ∧
      BetaState w m j z
  | _ => False

/-- **The stack condition**, read from the top in the context `c`. -/
def OK (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) : PCtx w → List Fr → Prop
  | _, [] => True
  | c, F :: T =>
    match F with
    | .mainLoop => T = []
    | .home => OK w f m (homeC w) T
    | .route ps =>
      match ps, c.pos with
      | [], _ => OK w f m c T
      | _ :: _, some x => ∃ y e, walkTo w x none ps = some (y, e) ∧
          OK w f m ⟨some y, some e, none⟩ T
      | _ :: _, none => (∀ q ∈ ps, q < 2) ∧ OK w f m (anyC w) T
    | .scan y here prog =>
      (prog = false → T = [.mainLoop]) ∧ OK w f m (anyC w) T ∧
      (if here then y < m.map.length ∧ c.pos = some (f y) else c.pos = some w.h)
    | .ini0 => T = [] ∧ (m.map ≠ [] ∨ c.pos = some w.h)
    | .ini1 _ => T = [] ∧ m.map ≠ []
    | .cs0 l _ => ∃ z, c.pos = some z ∧ l < w.G.degree z ∧ CsCont w f m z l T
    | .cs1 l _ => ∃ z, l < w.G.degree z ∧ c.pos = some (nbrN w z l) ∧
        c.ent = some (some (revN w z l)) ∧ CsCont w f m z l T
    | .cs2 l _ => ∃ z, c.pos = some z ∧ l < w.G.degree z ∧ CsCont w f m z l T
    | .cs3 l => ∃ z, c.pos = some z ∧ l < w.G.degree z ∧ CsCont w f m z l T
    | .exStart y p => T = [.mainLoop] ∧ (m.abort = false → y < m.map.length ∧
        p < w.G.degree (f y) ∧ c.pos = some (nbrN w (f y) p) ∧
        c.ent = some (some (revN w (f y) p)))
    | .exCand => T = [.mainLoop] ∧ ExMem w f m
    | .exBeta => T = [.mainLoop] ∧ ExMem w f m ∧ CandOK m m.ex.w ∧
        c.pos = some (srN w m) ∧ c.ent = some (some (revN w w.h (primP m)))
    | .bGo j _ => T = [.mainLoop] ∧ TestMem w f m ∧ ∃ x, c.pos = some x ∧ BetaState w m j x
    | .bChk j => T = [.mainLoop] ∧ TestMem w f m ∧ m.ex.k ≤ j ∧ j < bn m ∧
        ∃ z, BetaState w m j z ∧ (m.abort = true → c.pos = some z) ∧
          (m.abort = false → c.pos = some (nbrN w z (bAt m j).1) ∧
            c.ent = some (some (revN w z (bAt m j).1)))
    | .cyc fwd i left =>
      ∃ j lp, TestMem w f m ∧ m.ex.k ≤ j ∧ j < bn m ∧ left ≤ bn m ∧
        (∃ x, BetaState w m j x) ∧
        (if fwd then T = [.bGo j lp, .mainLoop] ∧ i = (j + (bn m - left)) % bn m ∧
            ∃ y, c.pos = some y ∧ fwdPos w m j (bn m - left) = some y
          else T = [.bWait (bAt m j).1, .cyc true j (bn m), .bGo j lp, .mainLoop] ∧
            i = (j + bn m - (bn m - left)) % bn m ∧
            ∃ y, c.pos = some y ∧ backPos w m j (bn m - left) = some y)
    | .bWait o => ∃ j lp, o = (bAt m j).1 ∧ T = [.cyc true j (bn m), .bGo j lp, .mainLoop] ∧
        TestMem w f m ∧ m.ex.k ≤ j ∧ j < bn m ∧ (∃ x, BetaState w m j x) ∧
        ∃ y, c.pos = some y ∧ swPos w m j = some y
    | .bBack => T = [.exCand, .mainLoop] ∧ ExMem w f m ∧
        ∃ x, c.pos = some x ∧ (walkTo w x none m.ex.ret).isSome
    | .exAfter => T = [.mainLoop] ∧ ExMem w f m
    | .vStart => T = [.exAfter, .mainLoop] ∧ VerMem w f m
    | .vH13 => T = [.exAfter, .mainLoop] ∧ VerMem w f m ∧ c.pos = some w.h
    | .vFwd j => T = [.exAfter, .mainLoop] ∧ VerMem w f m ∧ j ≤ bn m ∧
        ∃ y, c.pos = some y ∧ rwPos w m j = some y
    | .vBack j => T = [.exAfter, .mainLoop] ∧ VerMem w f m ∧ j ≤ bn m ∧
        ∃ y, c.pos = some y ∧ rwPos w m j = some y
    | .vH | .vSr | .vSrWait | .vLoop | .vOther => VerMem w f m ∧ OK w f m (anyC w) T
    | .sus0 | .sus2 => c.pos = some w.h ∧ c.tr = some [] ∧ OK w f m (anyC w) T
    | .sus1 => (∃ e, c.tr = some [(primP m, e)]) ∧ OK w f m (anyC w) T
    | .r4fin => T = []
    | _ => OK w f m (anyC w) T

/-- Frames that can be on the stack while a stale abort flag is set (after an R4 reset): no
frame of Initialize, of a candidate test or of Verify. -/
def StaleFr : Fr → Prop
  | .mainLoop | .home | .route _ | .scan _ _ _ | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .cs3 _
  | .exStart _ _ | .wk0 | .wk1 | .grab0 | .grab1 | .grab2 | .grab3
  | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5
  | .r4go _ | .r4take | .r4grab _ | .r4wake _ | .r4fin => True
  | _ => False

/-- A cautious-step abort flag is consumed by the frame right below `cs0` (`exStart`, `bChk`,
`ini1`); a stale flag (fuel exhausted right after the abort, then an R4 reset) lives only on
stacks of `StaleFr` frames, where the next `exStart` consumes it. -/
def AbortOK (m : Mem) : Prop :=
  m.abort = true →
    (∃ j T, m.stk = .bChk j :: T) ∨ (∃ l T, m.stk = .ini1 l :: T) ∨ ∀ F ∈ m.stk, StaleFr F

/-- **The invariant of an agent** at `x`, entered by `ent`, with memory `m` (its arrival
recorded). -/
def AgentInv (w : GraphInst) (b x : Fin w.n) (ent : Option ℕ) (m : Mem) : Prop :=
  x ≠ b ∧ m.pending = none ∧ TraceBack w b x m.trace ∧
  (∀ e, ent = some e → e < w.G.degree x) ∧ AbortOK m ∧
  ∃ f, MapF w f m.map ∧ OK w f m ⟨some x, some ent, some m.trace⟩ m.stk

/-- Recording an arrival with entry `e` (`arrive` reads only the entry of the view). -/
def arriveE (e : Option ℕ) (m : Mem) : Mem := arrive ⟨0, e, fun _ => 0, 0⟩ m

/-- What one frame must establish: a control step or a wait keeps the invariant; a move goes
through a port below the degree, to a node other than `Bh`, and the invariant holds there once
the arrival is recorded. -/
def StepPost (w : GraphInst) (b x : Fin w.n) (ent : Option ℕ) : Res → Prop
  | .ctl m' => AgentInv w b x ent m'
  | .act _ .wait _ m' => AgentInv w b x ent m'
  | .act _ (.go q) _ m' => q < w.G.degree x ∧
      (nbrN w x q ≠ b → AgentInv w b (nbrN w x q) (some (revN w x q))
        (arriveE (some (revN w x q)) { m' with pending := some q }))
  | .fin _ _ => True

/-- **One frame keeps the invariant** (any `N`, `Δ`, tokens and carried token). -/
def FrameOK (w : GraphInst) (F : Fr) : Prop :=
  ∀ (b : Fin w.n) (N Δ : ℕ) (x : Fin w.n) (ent : Option ℕ) (m : Mem) (T : List Fr) (v : NView),
    b ≠ w.h → v.degree = w.G.degree x → v.entry = ent →
    AgentInv w b x ent { m with stk := F :: T } →
    StepPost w b x ent (step1 N Δ v { m with stk := T } F)

/-! ## Basic facts -/

/-- Below the port bound `D`, `nbrN` is the neighbour function `nbr` of the port graph. -/
theorem nbrN_val (w : GraphInst) (x : Fin w.n) (q : Fin w.D) : nbrN w x q.val = w.G.nbr x q := by
  simp [nbrN]

/-- Below the port bound `D`, `revN` is the value of the reverse-port function `rev`. -/
theorem revN_val (w : GraphInst) (x : Fin w.n) (q : Fin w.D) :
    revN w x q.val = (w.G.rev x q).val := by
  simp [revN]

/-- For distinct nodes `x ≠ z`, `x` has a valid port leading to a node other than `z`: a path
from `x` to a third node avoiding `z` (connectivity of `twoConnected` after removing `z`) starts
with such a link (`Shared.DegreeTwoLe.exists_adj_ne`). -/
theorem exists_adj_ne (w : GraphInst) (x z : Fin w.n) (hxz : x ≠ z) :
    ∃ p : Fin w.D, p.val < w.G.degree x ∧ w.G.nbr x p ≠ z :=
  Shared.DegreeTwoLe.exists_adj_ne w x z hxz

/-- In a 2-connected graph every node has at least two ports (`Shared.DegreeTwoLe.degree_two_le`). -/
theorem degree_two_le (w : GraphInst) (x : Fin w.n) : 2 ≤ w.G.degree x :=
  Shared.DegreeTwoLe.degree_two_le w x

/-- The entry port of a valid port is a valid port of the neighbour (`rev_valid`). -/
theorem revN_lt (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    revN w x p < w.G.degree (nbrN w x p) := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  rw [nbrN_val, revN_val]
  exact w.G.rev_valid x q hp

/-- Going back through the entry port of a valid port returns to `x` (`rev_spec`). -/
theorem nbrN_revN (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    nbrN w (nbrN w x p) (revN w x p) = x := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  rw [revN_val, nbrN_val, nbrN_val]
  exact w.G.rev_spec x q hp

/-- The entry port of the entry port is the port left by: `revN` is an involution on valid
ports (from `rev_valid`, `rev_spec` and `nbr_inj`, the graph having no parallel links). -/
theorem revN_revN (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    revN w (nbrN w x p) (revN w x p) = p := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  have hr : (w.G.rev x q).val < w.G.degree (w.G.nbr x q) := w.G.rev_valid x q hp
  have hb : w.G.nbr (w.G.nbr x q) (w.G.rev x q) = x := w.G.rev_spec x q hp
  have h1 := w.G.rev_spec (w.G.nbr x q) (w.G.rev x q) hr
  have h2 := w.G.rev_valid (w.G.nbr x q) (w.G.rev x q) hr
  rw [hb] at h1 h2
  have h3 : w.G.rev (w.G.nbr x q) (w.G.rev x q) = q := by
    by_contra hne
    exact w.G.nbr_inj x _ _ h2 hp hne h1
  rw [revN_val, nbrN_val, revN_val, h3]

/-- Walking `l1 ++ l2` is walking `l1` and then `l2` from where `l1` ends (and with its last
entry); `none` if either part uses a port not below the degree. -/
theorem walkTo_append (w : GraphInst) : ∀ (x : Fin w.n) (e : Option ℕ) (l1 l2 : List ℕ),
    walkTo w x e (l1 ++ l2) = (walkTo w x e l1).bind (fun r => walkTo w r.1 r.2 l2)
  | x, e, [], l2 => by simp [walkTo]
  | x, e, q :: qs, l2 => by
      simp only [List.cons_append, walkTo]
      split_ifs
      · exact walkTo_append w _ _ qs l2
      · rfl

/-- A list of ports all below `2` (ports `#1`, `#2` in the paper's numbering) can be walked from
any node, since every node has degree at least `2` (`degree_two_le`). -/
theorem walkTo_small (w : GraphInst) : ∀ (ps : List ℕ), (∀ q ∈ ps, q < 2) →
    ∀ (x : Fin w.n) (e : Option ℕ), ∃ y e', walkTo w x e ps = some (y, e')
  | [], _, x, e => ⟨x, e, rfl⟩
  | q :: qs, h, x, _ => by
    have hq : q < w.G.degree x := lt_of_lt_of_le (h q List.mem_cons_self) (degree_two_le w x)
    simp only [walkTo, hq, ↓reduceIte]
    exact walkTo_small w qs (fun r hr => h r (List.mem_cons_of_mem _ hr)) _ _

/-- More knowledge in the context never breaks the stack condition. -/
theorem ok_mono (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (c c' : PCtx w)
    (hp : c.pos = none ∨ c'.pos = c.pos) (he : c.ent = none ∨ c'.ent = c.ent)
    (ht : c.tr = none ∨ c'.tr = c.tr) (T : List Fr) (h : OK w f m c T) : OK w f m c' T := by
  induction T generalizing c c' with
  | nil => trivial
  | cons F T ih =>
    obtain ⟨pos, ent, tr⟩ := c
    obtain ⟨pos', ent', tr'⟩ := c'
    simp only at hp he ht
    have hP : ∀ v, pos = some v → pos' = some v := fun v hv => by
      rcases hp with h0 | h0
      · rw [hv] at h0; cases h0
      · rw [h0, hv]
    have hE : ∀ v, ent = some v → ent' = some v := fun v hv => by
      rcases he with h0 | h0
      · rw [hv] at h0; cases h0
      · rw [h0, hv]
    have hT : ∀ v, tr = some v → tr' = some v := fun v hv => by
      rcases ht with h0 | h0
      · rw [hv] at h0; cases h0
      · rw [h0, hv]
    cases F with
    | route ps =>
      cases ps with
      | nil => exact ih _ _ hp he ht h
      | cons q qs =>
        rcases hp with rfl | rfl
        · cases pos' with
          | none => exact h
          | some x =>
            obtain ⟨hs, hT⟩ := h
            obtain ⟨y, e, hw⟩ := walkTo_small w (q :: qs) hs x none
            exact ⟨y, e, hw, ih _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hT⟩
        · cases pos' with
          | none => exact h
          | some x => exact h
    | scan y here prog =>
      simp only [OK] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, h2, ?_⟩
      split_ifs at h3 ⊢
      · exact ⟨h3.1, hP _ h3.2⟩
      · exact hP _ h3
    | ini0 =>
      simp only [OK] at h ⊢
      exact ⟨h.1, h.2.imp_right (hP _)⟩
    | cs0 l _ =>
      simp only [OK] at h ⊢
      obtain ⟨z, hz, hl, hc⟩ := h
      exact ⟨z, hP _ hz, hl, hc⟩
    | cs1 l _ =>
      simp only [OK] at h ⊢
      obtain ⟨z, hl, hz, he', hc⟩ := h
      exact ⟨z, hl, hP _ hz, hE _ he', hc⟩
    | cs2 l _ =>
      simp only [OK] at h ⊢
      obtain ⟨z, hz, hl, hc⟩ := h
      exact ⟨z, hP _ hz, hl, hc⟩
    | cs3 l =>
      simp only [OK] at h ⊢
      obtain ⟨z, hz, hl, hc⟩ := h
      exact ⟨z, hP _ hz, hl, hc⟩
    | exStart y p =>
      simp only [OK] at h ⊢
      refine ⟨h.1, fun ha => ?_⟩
      obtain ⟨a, b, c, d⟩ := h.2 ha
      exact ⟨a, b, hP _ c, hE _ d⟩
    | exBeta =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, c, d, e⟩ := h
      exact ⟨a, b, c, hP _ d, hE _ e⟩
    | bGo j lp =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, x, hx, hb⟩ := h
      exact ⟨a, b, x, hP _ hx, hb⟩
    | bChk j =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, c, d, z, hz, h1, h2⟩ := h
      exact ⟨a, b, c, d, z, hz, fun ha => hP _ (h1 ha),
        fun ha => ⟨hP _ (h2 ha).1, hE _ (h2 ha).2⟩⟩
    | cyc fwd i left =>
      simp only [OK] at h ⊢
      obtain ⟨j, lp, a, b, c, d, hx, hif⟩ := h
      refine ⟨j, lp, a, b, c, d, hx, ?_⟩
      split_ifs at hif ⊢
      · obtain ⟨t1, t2, y, hy, hy2⟩ := hif
        exact ⟨t1, t2, y, hP _ hy, hy2⟩
      · obtain ⟨t1, t2, y, hy, hy2⟩ := hif
        exact ⟨t1, t2, y, hP _ hy, hy2⟩
    | bWait o =>
      simp only [OK] at h ⊢
      obtain ⟨j, lp, a, b, c, d, e, hx, y, hy, hy2⟩ := h
      exact ⟨j, lp, a, b, c, d, e, hx, y, hP _ hy, hy2⟩
    | bBack =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, x, hx, hw⟩ := h
      exact ⟨a, b, x, hP _ hx, hw⟩
    | vH13 =>
      simp only [OK] at h ⊢
      exact ⟨h.1, h.2.1, hP _ h.2.2⟩
    | vFwd j =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, c, y, hy, hr⟩ := h
      exact ⟨a, b, c, y, hP _ hy, hr⟩
    | vBack j =>
      simp only [OK] at h ⊢
      obtain ⟨a, b, c, y, hy, hr⟩ := h
      exact ⟨a, b, c, y, hP _ hy, hr⟩
    | sus0 =>
      simp only [OK] at h ⊢
      exact ⟨hP _ h.1, hT _ h.2.1, h.2.2⟩
    | sus2 =>
      simp only [OK] at h ⊢
      exact ⟨hP _ h.1, hT _ h.2.1, h.2.2⟩
    | sus1 =>
      simp only [OK] at h ⊢
      obtain ⟨⟨e, he'⟩, h2⟩ := h
      exact ⟨⟨e, hT _ he'⟩, h2⟩
    | _ => exact h

/-- Helper for `walk_pathSteps`: with any fuel above the map number, the path is a real walk. -/
theorem walk_pathSteps_aux (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec)
    (hf : MapF w f mp) : ∀ (fuel y : ℕ), y < fuel → y < mp.length →
      ∃ e, walkTo w w.h none ((pathSteps mp fuel y).map Prod.fst) = some (f y, e)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, y, hfy, hy => by
    by_cases h0 : y = 0
    · subst h0
      exact ⟨none, by simp [pathSteps, walkTo, hf.1]⟩
    · obtain ⟨hlt, hport, hnbr, -, -⟩ := hf.2.2 y (Nat.pos_of_ne_zero h0) hy
      obtain ⟨e, he⟩ := walk_pathSteps_aux w f mp hf fuel (nodeAt mp y).par.1 (by omega) (by omega)
      refine ⟨some (revN w (f (nodeAt mp y).par.1) (nodeAt mp y).par.2.1), ?_⟩
      simp only [pathSteps, h0, ↓reduceIte, List.map_append, walkTo_append, he]
      simp [walkTo, hport, hnbr]

/-- The safe-tree path of a map node is a real walk from H to its node. -/
theorem walk_pathSteps (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp)
    (y : ℕ) (hy : y < mp.length) :
    walkPos w w.h ((pathSteps mp mp.length y).map Prod.fst) = some (f y) := by
  obtain ⟨e, he⟩ := walk_pathSteps_aux w f mp hf mp.length y hy hy
  simp [walkPos, he]

/-- Helper for `walk_trace`: the replay ends at the agent, with some entry port. -/
theorem walk_trace_aux (w : GraphInst) (b : Fin w.n) : ∀ (x : Fin w.n) (t : List (ℕ × ℕ)),
    TraceBack w b x t → ∃ e, walkTo w w.h none (t.reverse.map Prod.fst) = some (x, e)
  | x, [], h => by
    simp only [TraceBack] at h
    subst h
    exact ⟨none, by simp [walkTo]⟩
  | x, (s1, s2) :: t, h => by
    simp only [TraceBack] at h
    obtain ⟨y, o, hos, hoy, hnb, -, -, ht⟩ := h
    obtain ⟨e, he⟩ := walk_trace_aux w b y t ht
    subst hos
    refine ⟨some (revN w y o.val), ?_⟩
    rw [List.reverse_cons, List.map_append, walkTo_append, he]
    simp [walkTo, hoy, nbrN_val, hnb]

/-- Replaying the trace from H reaches the agent. -/
theorem walk_trace (w : GraphInst) (b x : Fin w.n) (t : List (ℕ × ℕ)) (h : TraceBack w b x t) :
    walkPos w w.h (t.reverse.map Prod.fst) = some x := by
  obtain ⟨e, he⟩ := walk_trace_aux w b x t h
  rw [walkPos, he]
  rfl

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
