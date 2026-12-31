module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Degree-blind programs for the black hole search assembler (hub task #802, finding E4 of #169)

**The finding.**  In `Assemble/BlackHole.lean` the algorithms of knowledge `none` and `sod`
(`KnownAlgo.P : ℕ → (D : ℕ) → ProtoT tm D`, l. 292–294; `SodAlgo.P`, l. 313–315, at HEAD;
the contract's l. 288/309 predate later commits to that file, which this task does not edit)
receive the port bound `D` of the instance (`protoOf`, l. 328–331, passes `Ports t w = GraphInst.D`), so "topologically
ignorant" agents know an upper bound on the degree.

**The source** ([Dobrev2006Searching]).  §3.1.1 p. 6: the lower bounds are "for algorithms that
know `n` and an upper bound `Δ` on the maximum degree of `G`, and work on all 2-connected graphs
of maximal degree at most `Δ`"; Thm 3.4 p. 9 (≥ `Δ+1` agents), Thm 3.6 p. 13 (`Ω(n²)` moves),
Thm 3.7 p. 15 (Algorithm Ignorance, `Δ` known); §6 p. 25: the cost lower bound "depends on the
smallest upper bound known to the agents on the maximal degree".  Thm 4.1 (§4): with a sense of
direction, 2 agents and `O(n²)` moves "regardless of the topology" (no `Δ` used).

**This file** gives the degree-blind reading: a `BlindProto` acts on views whose ports are
natural numbers (it is never told `D`); `BlindProto.toProto D` runs it with ports `Fin D` (a
port `≥ D` is read as "wait", and is dropped from an output; a blind program never needs such a
port on an instance with bound `D`, so this only fixes the run of an ill-formed choice).
`DegreeBlind` / `DegreeBlindSod` say an algorithm is such a program for every `D`.

| Source / contract item | Lean name | Status |
|---|---|---|
| blind protocols (async / sync) | `BlindProto`, `BlindSProto`, `BlindT`, `toProtoT` | DEFINED |
| degree-blind algorithms | `DegreeBlind`, `DegreeBlindSod` | DEFINED |
| a blind program does not see `D` | `toProto_act_val`, `blind_same_first_action` | PROVED |
| separating execution (triangle, `D = 3` vs `D = 4`) | `sepAlgo`, `triInst`, `triInst_run`, `sep_runs_differ`, `not_degreeBlind_sepAlgo` | PROVED |
| a `D`-reading sod algorithm is not degree-blind | `sepSodAlgo`, `not_degreeBlindSod_sepSodAlgo` | PROVED |
| older reading recovered on the blind subcase | `degreeBlind_isKnown`, `upper_of_blind`, `lower_restrict_blind` (and `…Sod`) | PROVED |

**Rows (tracker qualifiers, no row restated here).**
* async-whiteboards upper (Thm 3.7): PROVED, faithful — the program of class `d` knows `d` = the
  source's `Δ` by quantifier order; `D` is a second valid bound.
* async-whiteboards lower: the hard instances are built with `D := d`, the `Δ` of the row:
  `faithful_lb_time` (`Survey/BlackHoleSearch/GeneratedWhiteboardsTime.lean` l. 234, Thm 3.6)
  and the agent lower bounds in `GeneratedShape.lean` l. 102, 115 (Thm 3.4).  So the source's
  knowledge of `Δ` is exactly the Lean `D` there; with `lower_restrict_blind` they also hold for
  blind programs.
* async-sod upper (Thm 4.1): PROVED for `D`-aware programs; degree-blind version CONDITIONAL
  (unless its program is shown `DegreeBlindSod`, via `upper_of_blind_sod`).
* async-sod lower (Thm 4.2): transfers (`lower_restrict_blind_sod`).
* tokens: WITHHELD (source outside #169's source set; cited only).  async-map, async-ring:
  unaffected (the map gives the instance; on a ring `D = 2`).
* Generator wiring (`AlgoOf .none/.sod` to the blind variant): NOT DONE here, patch text for the
  coordinator only.

The coding with a sense of direction is given on `List (Fin D)`, but a blind program reads port
sequences in `ℕ`.  `DegreeBlindSod` therefore requires the same blind protocol for *every*
extension `c' : List ℕ → ℕ` of the coding (`c' (l.map Fin.val) = c l`).  A single fixed
extension (for example one that is `0` on sequences with a label `≥ D`) would not do: its values
off the image of `Fin D` would reveal `D` to the program, and a `D`-aware algorithm would satisfy
the predicate.  Quantifying over all extensions removes that channel
(`not_degreeBlindSod_sepSodAlgo`).
-/

namespace MobilityMatters.Assemble.BlackHole.DegreeBlindProgram

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole

/-! ## Blind views, actions and protocols -/

/-- A port number as a port of `Fin D`, if it is one. -/
def toFin (D p : ℕ) : Option (Fin D) := if h : p < D then some ⟨p, h⟩ else none

/-- The view of a degree-blind agent: the degree, the whiteboard, the entry port as a number. -/
structure BView (W : Type*) where
  deg : ℕ
  board : W
  entry : Option ℕ

/-- The view of a degree-blind synchronous agent (with the states of its mates). -/
structure BSView (W S : Type*) where
  deg : ℕ
  board : W
  entry : Option ℕ
  mates : List S

/-- The action of a degree-blind agent: ports are numbers. -/
inductive BAction where
  | wait
  | go (p : ℕ)
  | stop (out : List ℕ)

/-- The blind view of a view. -/
def blindView {W : Type*} {D : ℕ} (v : View W D) : BView W :=
  ⟨v.deg, v.board, v.entry.map Fin.val⟩

/-- The blind view of a synchronous view. -/
def blindSView {W S : Type*} {D : ℕ} (v : Papers.BlackHoleSyncModel.SView W S D) : BSView W S :=
  ⟨v.deg, v.board, v.entry.map Fin.val, v.mates⟩

/-- A blind action run with ports `Fin D`: a port `≥ D` is "wait"; an output drops such ports. -/
def BAction.toAction (D : ℕ) : BAction → Action D
  | .wait => .wait
  | .go p => if h : p < D then .go ⟨p, h⟩ else .wait
  | .stop out => .stop (out.filterMap (toFin D))

/-- The blind image of an action. -/
def actVal {D : ℕ} : Action D → BAction
  | .wait => .wait
  | .go p => .go p.val
  | .stop out => .stop (out.map Fin.val)

/-- All the ports of a blind action are `< D`. -/
def BAction.Fits (D : ℕ) : BAction → Prop
  | .wait => True
  | .go p => p < D
  | .stop out => ∀ p ∈ out, p < D

/-- A degree-blind asynchronous protocol. -/
structure BlindProto (S W : Type*) where
  init : ℕ → S
  board0 : W
  act : S → BView W → S × W × BAction

/-- A degree-blind synchronous protocol. -/
structure BlindSProto (S W : Type*) where
  init : ℕ → S
  board0 : W
  act : S → BSView W S → S × W × BAction

/-- The protocol with ports `Fin D` that runs a blind protocol. -/
def BlindProto.toProto {S W : Type*} (B : BlindProto S W) (D : ℕ) : Protocol S W D where
  init := B.init
  board0 := B.board0
  act s v := let r := B.act s (blindView v); (r.1, r.2.1, r.2.2.toAction D)

/-- The synchronous protocol with ports `Fin D` that runs a blind protocol. -/
def BlindSProto.toSProto {S W : Type*} (B : BlindSProto S W) (D : ℕ) :
    Papers.BlackHoleSyncModel.SProtocol S W D where
  init := B.init
  board0 := B.board0
  act s v := let r := B.act s (blindSView v); (r.1, r.2.1, r.2.2.toAction D)

/-- The blind protocols of a timing (states and whiteboards coded by `ℕ`). -/
def BlindT : Timing → Type
  | .async => BlindProto ℕ ℕ
  | .sync => BlindSProto ℕ ℕ

/-- A blind protocol of a timing, run with ports `Fin D`. -/
def toProtoT : (tm : Timing) → (D : ℕ) → BlindT tm → ProtoT tm D
  | .async, D, B => (B : BlindProto ℕ ℕ).toProto D
  | .sync, D, B => (B : BlindSProto ℕ ℕ).toSProto D

/-- **Degree-blind algorithm** (knowledge `none`): one blind protocol for each size `n`, run
with every port bound `D`. -/
def DegreeBlind {tm : Timing} (alg : KnownAlgo tm) : Prop :=
  ∃ B : ℕ → BlindT tm, ∀ n D, alg.P n D = toProtoT tm D (B n)

/-- **Degree-blind algorithm** with a sense of direction: a blind protocol for each size and each
coding read on port numbers, run with every port bound `D`.  The blind protocol must be the same
for *every* extension `c'` of the coding `c` to `List ℕ`, so that its values off the ports of
`Fin D` carry no information about `D`. -/
def DegreeBlindSod {tm : Timing} (alg : SodAlgo tm) : Prop :=
  ∃ B : ℕ → (List ℕ → ℕ) → BlindT tm, ∀ n D (c : List (Fin D) → ℕ) (c' : List ℕ → ℕ),
    (∀ l, c' (l.map Fin.val) = c l) → alg.P n D c = toProtoT tm D (B n c')

/-! ## A blind program does not see `D` -/

/-- If every port in `out` is `< D`, then converting each port with `toFin D`, dropping failures, and mapping back by `Fin.val` returns `out` unchanged. -/
theorem filterMap_toFin_map_val (D : ℕ) (out : List ℕ) (h : ∀ p ∈ out, p < D) :
    (out.filterMap (toFin D)).map Fin.val = out := by
  induction out with
  | nil => rfl
  | cons a l ih =>
    have ha : a < D := h a (by simp)
    have hl : ∀ p ∈ l, p < D := fun p hp => h p (by simp [hp])
    simp [toFin, ha, ih hl]

/-- If all ports of the blind action `a` are `< D` (`a.Fits D`), then running it with ports `Fin D` and taking its blind image gives back `a`: `actVal (a.toAction D) = a`. -/
theorem toAction_val (D : ℕ) (a : BAction) (h : a.Fits D) : actVal (a.toAction D) = a := by
  cases a with
  | wait => rfl
  | go p =>
    have hp : p < D := h
    simp [BAction.toAction, hp, actVal]
  | stop out =>
    simp only [BAction.toAction, actVal]
    rw [filterMap_toFin_map_val D out h]

/-- The run protocol keeps the blind state and whiteboard, and its action is the blind one
whenever the blind action's ports exist. -/
theorem toProto_act_val {S W : Type*} (B : BlindProto S W) {D : ℕ} (s : S) (v : View W D)
    (h : (B.act s (blindView v)).2.2.Fits D) :
    ((B.toProto D).act s v).1 = (B.act s (blindView v)).1 ∧
    ((B.toProto D).act s v).2.1 = (B.act s (blindView v)).2.1 ∧
    actVal ((B.toProto D).act s v).2.2 = (B.act s (blindView v)).2.2 :=
  ⟨rfl, rfl, toAction_val D _ h⟩

/-- **A blind program acts identically under two port bounds** on views that differ only in the
bound. -/
theorem blind_same_first_action {S W : Type*} (B : BlindProto S W) {D D' : ℕ} (s : S)
    (v : View W D) (v' : View W D') (hv : (blindView v) = (blindView v'))
    (h : (B.act s (blindView v)).2.2.Fits D) (h' : (B.act s (blindView v)).2.2.Fits D') :
    ((B.toProto D).act s v).1 = ((B.toProto D').act s v').1 ∧
    ((B.toProto D).act s v).2.1 = ((B.toProto D').act s v').2.1 ∧
    actVal ((B.toProto D).act s v).2.2 = actVal ((B.toProto D').act s v').2.2 := by
  obtain ⟨a1, a2, a3⟩ := toProto_act_val B s v h
  obtain ⟨b1, b2, b3⟩ := toProto_act_val B s v' (hv ▸ h')
  rw [hv] at a1 a2 a3
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-! ## The separating execution -/

/-- A `D`-aware algorithm: one agent, which leaves through port `0` if `D ≥ 4` and otherwise
terminates. -/
def sepAlgo : KnownAlgo .async where
  P _ D := (⟨fun _ => 0, 0, fun s v =>
    (s, v.board, if h : 4 ≤ D then .go ⟨0, by omega⟩ else .stop [])⟩ : Protocol ℕ ℕ D)
  k := 1

/-- The triangle (the ring of `3` nodes) with ports `Fin D`, home base `0`. -/
def triInst (D : ℕ) (hD : 2 ≤ D) : GraphInst where
  n := 3
  D := D
  G := Papers.BlackHoleModel.ring 3 le_rfl D hD
  h := 0
  noLoops := ring_noLoops le_rfl hD
  twoConnected := ring_twoConnected le_rfl hD

/-- The schedule that always lets agent `0` act. -/
def sched : ℕ → Fin 1 × Bool := fun _ => (0, true)

/-- On the triangle instance with bound `D`, the assembler runs `sepAlgo.P 3 D` on the ring of
`3` nodes. -/
theorem triInst_run (D : ℕ) (hD : 2 ≤ D) :
    protoOf .none .arbitrary .async sepAlgo (triInst D hD) = sepAlgo.P 3 D ∧
    (triInst D hD).G = Papers.BlackHoleModel.ring 3 le_rfl D hD :=
  ⟨rfl, rfl⟩

/-- **The separating execution**: the same triangle, the same home base `0`, the black hole at
node `1`, the same schedule; with the port bound `3` the agent terminates at its first action,
with the bound `4` it leaves through port `0`. -/
theorem sep_runs_differ :
    (run (net (Papers.BlackHoleModel.ring 3 le_rfl 3 (by norm_num))) (1 : ZMod 3) 0
        (sepAlgo.P 3 3 : Protocol ℕ ℕ 3) sched 1).status 0 = .done [] ∧
    (run (net (Papers.BlackHoleModel.ring 3 le_rfl 4 (by norm_num))) (1 : ZMod 3) 0
        (sepAlgo.P 3 4 : Protocol ℕ ℕ 4) sched 1).status 0 = .transit ⟨0, by norm_num⟩ := by
  constructor
  · simp [run, step, sched, actStep, afterAct, init, sepAlgo]
  · simp [run, step, sched, actStep, afterAct, init, sepAlgo, net, Papers.BlackHoleModel.ring]

/-- **`sepAlgo` is not degree-blind**: no blind protocol runs it under both bounds `3` and `4`. -/
theorem not_degreeBlind_sepAlgo : ¬ DegreeBlind sepAlgo := by
  rintro ⟨B, hB⟩
  have h3 := congrArg (fun P : Protocol ℕ ℕ 3 => (P.act 0 ⟨2, 0, none⟩).2.2) (hB 3 3)
  have h4 := congrArg (fun P : Protocol ℕ ℕ 4 => (P.act 0 ⟨2, 0, none⟩).2.2) (hB 3 4)
  simp only [sepAlgo, toProtoT, BlindProto.toProto, blindView, Option.map_none] at h3 h4
  generalize ((B 3 : BlindProto ℕ ℕ).act 0 ⟨2, 0, none⟩).2.2 = a at h3 h4
  cases a with
  | wait => simp [BAction.toAction] at h4
  | go p =>
    by_cases hp : p < 4
    · have hp0 : p = 0 := by
        simp only [BAction.toAction, hp, dite_true] at h4
        simp at h4; omega
      subst hp0
      simp [BAction.toAction] at h3
    · simp [BAction.toAction, hp] at h4
  | stop out => simp [BAction.toAction] at h4

/-- The same `D`-aware program with a sense of direction (it ignores the coding). -/
def sepSodAlgo : SodAlgo .async where
  P n D _ := sepAlgo.P n D
  k := 1

/-- **`sepSodAlgo` is not degree-blind**: the zero coding at bounds `3` and `4` has the common
extension `fun _ => 0`, so one blind protocol would have to run both. -/
theorem not_degreeBlindSod_sepSodAlgo : ¬ DegreeBlindSod sepSodAlgo := by
  rintro ⟨B, hB⟩
  exact not_degreeBlind_sepAlgo ⟨fun n => B n (fun _ => 0), fun n D =>
    hB n D (fun _ => 0) (fun _ => 0) (fun _ => rfl)⟩

/-! ## The older reading recovered on the blind subcase -/

/-- A family of blind protocols as an algorithm of the assembler. -/
def ofBlind {tm : Timing} (B : ℕ → BlindT tm) (k : ℕ) (tokens : ℕ := 0) : KnownAlgo tm where
  P n D := toProtoT tm D (B n)
  k := k
  tokens := tokens

/-- **Inclusion**: every blind family is a (degree-blind) algorithm of the assembler. -/
theorem degreeBlind_isKnown {tm : Timing} (B : ℕ → BlindT tm) (k tokens : ℕ) :
    DegreeBlind (ofBlind B k tokens) :=
  ⟨B, fun _ _ => rfl⟩

/-- **Upper rows**: a property (a row's body, verbatim) proved by a degree-blind algorithm gives
the current `D`-aware row. -/
theorem upper_of_blind {tm : Timing} (Q : KnownAlgo tm → Prop)
    (h : ∃ alg, DegreeBlind alg ∧ Q alg) : ∃ alg, Q alg :=
  let ⟨alg, _, hq⟩ := h; ⟨alg, hq⟩

/-- **Lower rows**: a property of every `D`-aware algorithm holds for every degree-blind one. -/
theorem lower_restrict_blind {tm : Timing} (Q : KnownAlgo tm → Prop) (h : ∀ alg, Q alg) :
    ∀ alg, DegreeBlind alg → Q alg :=
  fun alg _ => h alg

/-- Upper rows with a sense of direction. -/
theorem upper_of_blind_sod {tm : Timing} (Q : SodAlgo tm → Prop)
    (h : ∃ alg, DegreeBlindSod alg ∧ Q alg) : ∃ alg, Q alg :=
  let ⟨alg, _, hq⟩ := h; ⟨alg, hq⟩

/-- Lower rows with a sense of direction. -/
theorem lower_restrict_blind_sod {tm : Timing} (Q : SodAlgo tm → Prop) (h : ∀ alg, Q alg) :
    ∀ alg, DegreeBlindSod alg → Q alg :=
  fun alg _ => h alg

end MobilityMatters.Assemble.BlackHole.DegreeBlindProgram
