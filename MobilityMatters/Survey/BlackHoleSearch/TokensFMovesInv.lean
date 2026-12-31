module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArriveEqArrivee
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterGoodIni
public import MobilityMatters.Survey.BlackHoleSearch.Shared.TwoLeDegreeHome
public import MobilityMatters.Survey.BlackHoleSearch.TokensMovesSafeInv

@[expose] public section

/-!
# `dobrevProtocolF`: the location-typed memory invariant behind Lemma 9 (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: R1 cautious step (p. 32), Alg. 1–7 (pp. 32–37), R4 (p. 35), Lemma 9's proof
(p. 40: "whenever A does not use cautious step, it is crossing an edge not going to Bh").
Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354).

Repaired version of the invariant of the cancelled #3216 file `TokensMovesSafeInv`. The declarations
that did not need a repair are imported from that file and re-exported here (list at the `export`
below); `VerOK` has the same text in both files but reads the local `ExReg` and `BetaOK`. Repairs:
* frames are interpreted by `step1F` (`StepPresF`);
* the invariant at a step boundary is `AgOKB = AgOK ∧ abort = false` (`MovesInv`, and the memories
  of `.act` results in `ResOK`); inside one run of `execF` (`.ctl` results) `AgOK` alone, whose
  `AbortCtx` allows `abort` only with its consumer (`ini1`, `exStart`, `bChk`) on top. This removes
  the failure `TokensMovesSafeExec.r4auto_agOK_false` (R4 replacing the stack while `abort = true`).

The invariant `AgOK w b z e m` speaks about one live agent at its next computation point (node `z`,
entry `e`, post-arrival memory `m`): it types every frame by where it starts (`FPre`) and may finish
(`FExit`), plus soundness of the safe spanning tree of the local map (`TreeSound`: parent links
only, so the wrong quasi-safe edges of the engine finding of #3229 are not claimed correct), of the
Explore registers (`ExReg`, `BetaOK`, `VisitedOK`, `RevOK`, `RetOK`) and storeroom knowledge
(`KnowsSr`). Safety of flagged storeroom moves is the sibling `TokensProtocolFHomeFlags`.

| source | Lean name | status |
|---|---|---|
| definitions | `DegOK`, `AgOK`, `AgOKB`, `MovesInv`, `ResOK`, `StepPresF`; groups `grp*` (in `TokensMovesSafeInv`) | DEFINED |
| the seven frame groups (one split sibling each) cover every frame | `grp_cover` (in `TokensMovesSafeInv`) | PROVED |
| a 2-connected instance has a third node; H has a port avoiding a given node | `exists_ne_ne` (Shared/Helpers15), `exists_port_home_ne` (in `TokensMovesSafeInv`) | PROVED |
| H has at least two ports | `two_le_degree_home` (in `TokensMovesSafeInv`) | PROVED |
| arrival bookkeeping reads only the entry port | `arrive_eq_arriveE`, `arriveE_of_pending_none` (in `TokensMovesSafeInv`) | PROVED |
| initial configuration | `movesInvF_initial` | PROVED |
| `AgOK` carries the R-G grammar; nonempty stack | `good_of_agOK`, `stk_ne_nil_of_agOK` | PROVED |
| the stacks of the counterexamples of #3369–#3375 are excluded | `refuted_stacks_not_good` | PROVED |

**Correction of 11 Dec 2026 (coordinator ruling on the blocked siblings #3369–#3375).** The first
version let `AgOK` hold of stacks that no run reaches: a self-popping frame with nothing below
(`[home]`, `[cs3 0]`, `[bWait 0]`, `[bBack]`, `[cyc true 0 0]`, `[vOther]`, `[grab0]`,
`[r4wake false]`, `[r4take]`: the result has an empty stack), the same frames above
`cs0 0 false :: mainLoop` (the result has `cs0` on top without its consumer), and
`cs0 0 false :: exStart 0 0 :: home :: route [0] :: ini1 0` (frames below the consumer re-typed by
`abort = true`). Repairs: (1) `StkOK _ [] := False` and `FExit .r4fin := False` (`r4fin` replaces
the stack, `step1` l. 529, it never pops into a frame below); (2) the clause `m.stk ≠ []` of
`AgOK` is replaced by the accepted R-G grammar `TokensInterpreterGoodIni.Good m.stk` (#3352; kept
by every frame of `step1F`, `TokensFGood.good_stepF`, by R4, `goodF_r4auto`, and on every
reachable state, `dobrevF_states_good`). Under `Good` a consumer (`ini1`, `exStart`, `bChk`) has
only `[]` or `[mainLoop]` below it, whose typing does not read `abort`, which settles (3).

**Second correction (coordinator ruling 11 Dec 04:5x on the blocked #3372).** The first corrected
version let `bGo 3 0` run at H (degree 2) with β port 2 (`ownscratch/lane2/StepBetaDegCex.lean`):
nothing tied the degree of a candidate to `dv` or recorded the degree checks of Alg. 3 l. 14. Now
`ExReg` keeps the `exStart` filter (every candidate has degree `dv`), `BetaOK` keeps
`deg w = dv` and `nodes = mkNodes map u w`, `FPre exBeta` keeps `deg w = dv` (set by `exCand`), and
`FPre bGo j`/`bChk j` carry `DegOK w m j` (the checks of positions `k < i ≤ j`). The check of
position `j + 1` is made by `bChk j` itself and is recorded in the `bGo (j + 1)` it pushes; it
cannot be a precondition of `bChk j`, which is typed as the exit of the `cs0` below which it
waits, before the check.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolTraceSound TokensProtocolFaithful

/-! The declarations that this file shares word for word with `TokensMovesSafeInv` (ports as
natural numbers, locations, walks, `SafeStep`, `TreeSound`, the β accessors, `VisitedOK`, `RevOK`,
`RetOK`, `cycPorts`, `HomeAt`/`SrAt`/`OtherAt`, `TopCtx`, `AbortCtx`, `KnowsSr`, `EntryOK`, `NextPt`,
the frame groups and their basic lemmas) live there; they are re-exported under this namespace. -/
export TokensMovesSafeInv (nb rv arriveTr arriveE Loc stepL walkL walkN SafeStep SWalk TreeSound srL βport βnode βent VisitedOK RevOK RetOK cycPorts HomeAt SrAt OtherAt TopCtx abortFr iniFr AbortCtx KnowsSr EntryOK NextPt grpMain grpIni grpExplore grpBeta grpVerify grpGrab grpR4 grp_cover exists_port_home_ne two_le_degree_home arrive_eq_arriveE arriveE_of_pending_none)

/-! ## Explore registers and the walk β -/

/-- Registers of Explore (Alg. 3 l. 1–2): `l1` leads from the map node `u` to the node `v ≠ Bh`
being explored, entered by `l2`, of degree `dv`; candidates are map nodes of degree `dv` (the
`exStart` filter, coordinator ruling 11 Dec 04:5x on #3372). -/
def ExReg (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Prop :=
  m.ex.u < m.map.length ∧ m.ex.l1 < w.G.degree (φ m.ex.u) ∧
  nb w (φ m.ex.u) m.ex.l1 ≠ b ∧ m.ex.l2 = rv w (φ m.ex.u) m.ex.l1 ∧
  m.ex.dv = w.G.degree (nb w (φ m.ex.u) m.ex.l1) ∧
  ∀ x ∈ m.ex.cands, x < m.map.length ∧ (nodeAt m.map x).deg = m.ex.dv

/-- β is the sequence of Alg. 3 l. 3 for the current candidate (`mkBeta`, `exBeta`). -/
def BetaOK (w : GraphInst) (m : Mem) : Prop :=
  m.ex.w < m.map.length ∧
  m.ex.beta = mkBeta m.map (primP m) (rv w w.h (primP m)) m.ex.u m.ex.l1 m.ex.l2 m.ex.w ∧
  m.ex.k = 2 + (pathSteps m.map m.map.length m.ex.u).length ∧
  (nodeAt m.map m.ex.w).deg = m.ex.dv ∧
  m.ex.nodes = mkNodes m.map m.ex.u m.ex.w

/-- The degree checks of Alg. 3 l. 14 passed so far: every position `k < i ≤ j` of β that
`mkNodes` maps to a map node (`nodes[i] ≠ 0`) has that map node's degree (coordinator ruling
11 Dec 04:5x on #3372). -/
def DegOK (w : GraphInst) (m : Mem) (j : ℕ) : Prop :=
  ∀ i, m.ex.k < i → i ≤ j → m.ex.nodes.getD i 0 ≠ 0 →
    w.G.degree (βnode w m i) = (nodeAt m.map (m.ex.nodes.getD i 0 - 1)).deg

/-- Registers during Verify (Alg. 4): the whole β was walked and checked. -/
def VerOK (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Prop :=
  ExReg w b m φ ∧ BetaOK w m ∧ VisitedOK w b m m.ex.beta.length ∧ RevOK w m m.ex.beta.length

/-! ## Stack typing -/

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
      l.e = some (rv w w.h (primP m)) ∧ (nodeAt m.map m.ex.w).deg = m.ex.dv
  | .bGo j _ => ExReg w b m φ ∧ BetaOK w m ∧ j ≤ m.ex.beta.length ∧ l.z = βnode w m j ∧
      VisitedOK w b m j ∧ RevOK w m j ∧ RetOK w m j ∧ DegOK w m j
  | .bChk j => ExReg w b m φ ∧ BetaOK w m ∧ m.ex.k ≤ j ∧ j < m.ex.beta.length ∧
      VisitedOK w b m j ∧ RevOK w m j ∧ RetOK w m j ∧ DegOK w m j ∧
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
  | .r4fin => False
  | _ => True

/-- The control stack is typed from the location `l` of its top frame. -/
def StkOK (w : GraphInst) (b : Fin w.n) (m : Mem) (φ : ℕ → Fin w.n) : Loc w → List Fr → Prop
  | _, [] => False
  | l, f :: rest => FPre w b m φ l f ∧ ∀ l', FExit w m l l' f → StkOK w b m φ l' rest

/-- **The memory invariant** of a live agent at node `z`, entry `e`, (post-arrival) memory `m`. -/
def AgOK (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (m : Mem) : Prop :=
  z ≠ b ∧ EntryOK w b z e ∧ TokensInterpreterGoodIni.Good m.stk ∧ KnowsSr m ∧ AbortCtx m ∧
  ∃ φ, TreeSound w b m.map φ ∧ StkOK w b m φ ⟨z, e, m.trace⟩ m.stk ∧
    TopCtx w m φ ⟨z, e, m.trace⟩ m.stk

/-- **The invariant at a step boundary** (repair of the cancelled #3216 design): `AgOK` and
`abort = false`. `abort` is set by `cs0` and consumed by the frame below it inside one run of
`execF`, so it is never set between steps; without this clause R4 (`r4autoF`) would keep a stale
`abort = true` (`TokensMovesSafeExec.r4auto_agOK_false`). -/
def AgOKB (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (m : Mem) : Prop :=
  AgOK w b z e m ∧ m.abort = false

/-- The invariant of a configuration. -/
def MovesInv (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ i z e m1, NextPt w b c i z e m1 → AgOKB w b z e m1

/-- The result of one frame keeps the invariant; a move is valid and is the cautious step,
a `SafeStep`, or Grab-Token line 4 (from H to the other storeroom, `grab3` pushed). -/
def ResOK (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) : Res → Prop
  | .ctl m' => AgOK w b z e m'
  | .act o a _ m' =>
      (a = .wait → AgOKB w b z e m') ∧
      ∀ p, a = .go p → p < w.G.degree z ∧
        (o = some (true, some p) ∨ SafeStep w b m' z p ∨
          (z = w.h ∧ p = 1 - primP m' ∧ m'.stk.head? = some .grab3)) ∧
        (nb w z p ≠ b → AgOKB w b (nb w z p) (some (rv w z p))
          (arriveE (some (rv w z p)) { m' with pending := some p }))
  | .fin _ _ => True

/-- One frame `f` on top of an invariant memory gives an invariant result, for every view
consistent with the location (any tokens, any carried count). -/
def StepPresF (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) : Prop :=
  ∀ (z : Fin w.n) (e : Option ℕ) (m : Mem) (rest : List Fr) (v : NView),
    AgOK w b z e m → TraceBack w b z m.trace → m.stk = f :: rest →
    v.degree = w.G.degree z → v.entry = e →
    ResOK w b z e (step1F N Δ v { m with stk := rest } f)

/-! ## Frame groups (one split sibling each) -/

/-! ## Statements of this file -/


/-- The initial configuration satisfies the invariant (any team size). -/
theorem movesInvF_initial (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (k : ℕ) :
    MovesInv w b (initial w k (dobrevProtocolF w)) := by
  intro i z e m1 hpt
  obtain ⟨m0, hdec, hcase⟩ := hpt
  have hs : (initial w k (dobrevProtocolF w)).agents.state i = Encodable.encode mem0 := rfl
  rw [hs, Encodable.encodek] at hdec
  obtain rfl := Option.some.inj hdec
  rcases hcase with ⟨_, hz, he, hm⟩ | ⟨q, hq, _⟩
  · have hz' : z = w.h := hz
    have he' : e = none := he
    subst hz' he'
    have hm' : m1 = mem0 := by rw [hm]; exact arriveE_of_pending_none none mem0 rfl
    subst hm'
    refine ⟨⟨fun h => hb h.symm, ?_, by simp [mem0, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx], ?_, ?_, ?_⟩, rfl⟩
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

/-- `AgOK` carries the R-G stack grammar of #3352 (`TokensInterpreterGoodIni.Good`). -/
theorem good_of_agOK {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {m : Mem}
    (h : AgOK w b z e m) : TokensInterpreterGoodIni.Good m.stk := h.2.2.1

/-- An invariant memory has a nonempty stack. -/
theorem stk_ne_nil_of_agOK {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {m : Mem}
    (h : AgOK w b z e m) : m.stk ≠ [] := by
  intro hs
  have hg := good_of_agOK h
  rw [hs] at hg
  exact hg

/-- The stacks of the compiled counterexamples of #3369–#3375 (`StepMainCex`, `StepIniCex`,
`StepExploreCex`, `StepBetaCex`, `StepVerifyCex`, `StepGrabCex`, `StepR4Cex`) are not `Good`,
so their memories are not `AgOK` (`good_of_agOK`): each counterexample fails its hypothesis. -/
theorem refuted_stacks_not_good :
    ¬ TokensInterpreterGoodIni.Good [.home] ∧
    ¬ TokensInterpreterGoodIni.Good [.cs3 0] ∧
    ¬ TokensInterpreterGoodIni.Good [.cs0 0 false, .exStart 0 0, .home, .route [0], .ini1 0] ∧
    ¬ TokensInterpreterGoodIni.Good [.bWait 0] ∧
    ¬ TokensInterpreterGoodIni.Good [.bBack] ∧
    ¬ TokensInterpreterGoodIni.Good [.cyc true 0 0] ∧
    ¬ TokensInterpreterGoodIni.Good [.cyc true 0 0, .cs0 0 false, .mainLoop] ∧
    ¬ TokensInterpreterGoodIni.Good [.vOther] ∧
    ¬ TokensInterpreterGoodIni.Good [.vOther, .cs0 0 false, .mainLoop] ∧
    ¬ TokensInterpreterGoodIni.Good [.grab0] ∧
    ¬ TokensInterpreterGoodIni.Good [.grab0, .cs0 0 false, .mainLoop] ∧
    ¬ TokensInterpreterGoodIni.Good [.r4wake false] ∧
    ¬ TokensInterpreterGoodIni.Good [.r4take] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
      TokensInterpreterGoodIni.HomeCtx,
      TokensInterpreterGoodIni.IsC, TokensInterpreterGoodIni.IsCi, TokensInterpreterGoodIni.IsT,
      TokensInterpreterGoodIni.IsW, TokensInterpreterGoodIni.IsX]

end MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
