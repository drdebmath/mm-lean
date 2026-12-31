module

public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
public import MobilityMatters.Formalization.Claims.ConsensusAmoebots.Binary
public import MobilityMatters.Formalization.Claims.ConsensusAmoebots.Majority

@[expose] public section

/-!
# Consensus by silent particles with visible colours: the shared model

Hub task 6798 (Step-1 contract and ruling of 23 Dec 2026).  Source: [DiLuna2026Consensus]
(`DiLuna2026Consensus.pdf`).  This file is the base of the family `consensus-amoebots`: one engine,
with the leaf models `model_binary` and `model_majority`.

## Source clauses and their Lean reading

| Source clause | Lean | Status |
|---|---|---|
| Triangular grid, contracted and expanded particles, the expansion occupies an edge (pp. 4-5) | `Amp`, `Silbot.Valid`, `Silbot.edgeOccupied` (reused) | DEFINED |
| 2-hop view: colour, contracted or expanded, expansion target if visible (pp. 4-5) | `ColView`, `Seen`, `cview` | DEFINED |
| FCOM: own colour not seen; LUMI: own colour seen | `ColView.own`, `Kind.lumi` | DEFINED |
| Recolouring and moving are one action; a prevented expansion voids both (p. 5) | `nextShape`, `CState.step` | DEFINED |
| Back-contraction (p. 10) | `Mv.back` | DEFINED |
| Weak scheduler: Look and Move are separate, decisions may be stale, fairness (pp. 5-6) | `Silbot.Event`, `Silbot.Fair`, `Adm` | DEFINED |
| Epoch (p. 6) | `Silbot.Epoch`, `Silbot.Epochs` (greedy) | DEFINED |
| Simply connected contracted start, `k >= 2` (Def. 1, p. 5; p. 12) | `CAdmits` | DEFINED |
| Quiescent termination (Defs. 3 and 4, p. 6) | `QuietAfter` | DEFINED |
| Consensus; binary and majority goal (Defs. 5 to 7, p. 7) | `DecidedAt`, `binaryOk`, `majorityOk` | DEFINED |

## Rows of the family

| Row | Status |
|---|---|
| `obligation_lb_DiLuna2026Consensus_binary_1` (time `Omega(n)`) | PROVED in `BinaryLower.lean`, on a repaired instance |
| `obligation_DiLuna2026Consensus_binary_0`, `obligation_optimal_time_binary` (Theorem 10, QTBC) | PROVED in `BinaryQtbc.lean` |
| `obligation_lb_DiLuna2026Consensus_binary_0` (Claim 8, Corollary 9: four colours) | STATED ONLY; `BinaryColours.lean` proves it for algorithms that end in an initial configuration |
| `obligation_DiLuna2026Consensus_majority_0` (Theorem 16, QTMC) | STATED ONLY |

## Readings

* **Termination is required, not enforced** (reading of Def. 3, ruling R1).  "Can no longer change"
  is a condition on the algorithm (`QuietAfter`).  Freezing a particle that has declared would give
  an oblivious particle one bit of memory.  The declaration `CState.done` is a history variable and
  is in no view.
* **The decision colours are free** (ruling R2).  `Algo.dec` maps every colour to a verdict, so a
  decision may be shown by `c0` or `c1` themselves, as Def. 6 reads.  The proof of Claim 8 (p. 10)
  assumes two further colours for the decisions; the bound of four colours is therefore not claimed
  at this model by this file, and hub task 6800 decides it.
* **An epoch contains the Look and the Move** of an activation of every particle; the paper says that
  every particle "completed an activation".
* **The frames are fixed in a run.**

## Measures

`time` is the least number of greedy epochs within which every admitted run is decided; without such
a number `timeBounded` is false.  `colours` is the whole palette, `c0` and `c1` included.  `size`,
`team` and `teamAt` are the number of particles (the paper's `k`).  `bits` is 0 because the rule
reads only the view: what a particle keeps between activations is its colour, counted in `colours`,
and its shape.  `agents` is 0, as in `Silbot.model`: the algorithm is not written for a team size.

## Difference to `Assemble/Matter/Silbot.lean`

Reused: shapes, validity, occupied nodes and edges, events, runs, fairness, epochs, neighbours.
`Silbot.State.step` is not reused: its particles have no colour, an expanded particle must contract
forwards whatever its program answers, the own expansion is not in the view, and nothing is declared.

## Sanity facts

`lineWorld_admits` (an admitted instance), `constAlgo_solves` (an algorithm that solves the all-`c0`
line) and `constAlgo_fails` (the same algorithm fails on the all-`c1` line).  An algorithm that solves
every admitted instance is not yet known in Lean (hub task 6799).
-/

namespace MobilityMatters.Survey.ConsensusAmoebots

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots
open scoped Classical
noncomputable section

/-- What a colour can announce: the value `c0`, the value `c1`, or a tie (majority only). -/
inductive Verdict where
  | zero | one | tie
  deriving DecidableEq

/-- What is seen of a particle on a visible node. -/
structure Seen (q : ℕ) where
  /-- its colour -/
  colour : Fin q
  /-- whether it is expanded -/
  expanded : Bool
  /-- local direction of its expansion, when the target node is visible -/
  toward : ZMod 6 → Bool

/-- The view of a particle, in its own frame: its shape and the nodes at distance at most two. -/
structure ColView (q : ℕ) where
  /-- own colour: `none` in FCOM -/
  own : Option (Fin q)
  /-- whether the particle itself is expanded -/
  expanded : Bool
  /-- the local direction of its own expansion -/
  toward : ZMod 6 → Bool
  /-- the six neighbouring nodes -/
  near : ZMod 6 → Option (Seen q)
  /-- the nodes reached by two steps -/
  far : ZMod 6 → ZMod 6 → Option (Seen q)

/-- The movement part of an action.  A contracted particle may expand; an expanded one contracts to
its target unless it answers `back`. -/
inductive Mv (α : Type) where
  | stay | expand (d : α) | back

/-- `recolour = none` keeps the colour (an FCOM particle does not know it). -/
structure Act (q : ℕ) (α : Type) where
  /-- the new colour, if any -/
  recolour : Option (Fin q)
  /-- the movement -/
  mv : Mv α
  /-- whether the particle declares its termination -/
  halt : Bool

/-- A deterministic algorithm, the same for all particles; it is not told their number. -/
structure Algo where
  /-- the number of colours, the two initial ones included -/
  q : ℕ
  /-- the colour of the initial value 0 -/
  c0 : Fin q
  /-- the colour of the initial value 1 -/
  c1 : Fin q
  ne : c0 ≠ c1
  /-- the verdict a colour stands for -/
  dec : Fin q → Verdict
  /-- the rule: from the view to the action -/
  rule : ColView q → Act q (ZMod 6)

variable {ι : Type} [DecidableEq ι] {q : ℕ}

/-- A configuration: shapes, colours, the decisions taken but not yet carried out, declarations. -/
structure CState (ι : Type) (q : ℕ) where
  /-- the shapes -/
  shape : ι → Amp
  /-- the colours -/
  colour : ι → Fin q
  /-- the action decided at the last Look and not yet carried out -/
  pending : ι → Option (Act q Node)
  /-- history variable, in no view: a termination was declared -/
  done : ι → Bool

/-- `y` is within two hops of `h`. -/
def visible (h y : Node) : Prop := ∃ d e, y = h + dirVec d + dirVec e

/-- The expansion target of the shape `s`, as a direction in the frame `o` of an observer at `h`;
nothing is shown if the target is not visible. -/
def towardOf (h : Node) (o : LocalOrientation) (s : Amp) (e : ZMod 6) : Bool :=
  decide (∃ w, s.tail = some w ∧ w = s.head + dirVec (o.toGlobal e) ∧ visible h w)

/-- The other particle on `x`, as seen by `i`; the own node shows nothing. -/
def seenAt (s : CState ι q) (i : ι) (o : LocalOrientation) (x : Node) : Option (Seen q) :=
  if h : ∃ j, j ≠ i ∧ (s.shape j).head = x then
    some ⟨s.colour h.choose, decide (s.shape h.choose).expanded,
      towardOf (s.shape i).head o (s.shape h.choose)⟩
  else none

/-- The Look phase. -/
def cview (lumi : Bool) (s : CState ι q) (i : ι) (o : LocalOrientation) : ColView q where
  own := if lumi then some (s.colour i) else none
  expanded := decide (s.shape i).expanded
  toward := towardOf (s.shape i).head o (s.shape i)
  near d := seenAt s i o ((s.shape i).neighbour o d)
  far d e := seenAt s i o ((s.shape i).neighbour o d + dirVec (o.toGlobal e))

/-- The global meaning of a movement chosen in the local frame. -/
def resolveMv (s : Amp) (o : LocalOrientation) : Mv (ZMod 6) → Mv Node
  | .stay => .stay | .back => .back | .expand d => .expand (s.neighbour o d)

/-- `none`: the expansion is prevented, and the whole action (recolouring too) is void. -/
def nextShape (c : ι → Amp) (i : ι) (m : Mv Node) : Option Amp :=
  match (c i).tail, m with
  | none, .expand w =>
    if lattice.Adj (c i).head w ∧ ¬ edgeOccupied c (c i).head w then some ⟨(c i).head, some w⟩
    else none
  | none, _ => some (c i)
  | some _, .back => some ⟨(c i).head, none⟩
  | some w, _ => some (if occupiedAt c w then c i else ⟨w, none⟩)

/-- The action that particle `i` decides when it looks at the configuration `s`. -/
def chosen (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) (s : CState ι a.q) (i : ι) :
    Act a.q Node :=
  ⟨(a.rule (cview lumi s i (o i))).recolour,
    resolveMv (s.shape i) (o i) (a.rule (cview lumi s i (o i))).mv,
    (a.rule (cview lumi s i (o i))).halt⟩

/-- One event of the weak scheduler. -/
def CState.step (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) (s : CState ι a.q) :
    Event ι → CState ι a.q
  | .idle => s
  | .look i => if s.pending i = none then
      ⟨s.shape, s.colour, Function.update s.pending i (some (chosen a lumi o s i)), s.done⟩ else s
  | .move i => match s.pending i with
    | none => s
    | some r => match nextShape s.shape i r.mv with
      | none => ⟨s.shape, s.colour, Function.update s.pending i none, s.done⟩
      | some x => ⟨Function.update s.shape i x,
          Function.update s.colour i (r.recolour.getD (s.colour i)),
          Function.update s.pending i none, Function.update s.done i (s.done i || r.halt)⟩

/-- The start: the instance's shapes, and the initial values as colours. -/
def cinit (a : Algo) (w : MatterInstance) : CState (Fin w.n) a.q :=
  ⟨w.init, fun i => if w.colour i then a.c1 else a.c0, fun _ => none, fun _ => false⟩

/-- `Silbot.Run` is reused: its events and its frames. -/
def crun (a : Algo) (lumi : Bool) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) :
    ℕ → CState (Fin w.n) a.q
  | 0 => cinit a w
  | t + 1 => (crun a lumi w r t).step a lumi r.orient (r.ev t)

/-- What distinguishes the variants: own colour visible or not, the frames, the goal. -/
structure Kind where
  /-- LUMI (own colour seen) or FCOM -/
  lumi : Bool
  /-- the admitted frames -/
  orient : {n : ℕ} → (Fin n → LocalOrientation) → Prop
  /-- the verdicts that are correct on an instance -/
  ok : MatterInstance → Verdict → Prop

/-- The admitted runs: allowed frames, fair, a Look only without and a Move only with a pending
decision. -/
def Adm (K : Kind) (a : Algo) (w : MatterInstance) (r : Silbot.Run (Fin w.n)) : Prop :=
  K.orient r.orient ∧ Fair r ∧ ∀ t i,
    (r.ev t = .look i → (crun a K.lumi w r t).pending i = none) ∧
    (r.ev t = .move i → (crun a K.lumi w r t).pending i ≠ none)

/-- Definitions 3 and 4 (p. 6): from a declaration on, the particle and its neighbours are fixed. -/
def QuietAfter {n q : ℕ} (c : ℕ → CState (Fin n) q) : Prop :=
  ∀ t i, (c t).done i = true → ∀ j, (j = i ∨ Nbr (c t).shape i j) → ∀ u ≥ t,
    (c u).shape j = (c t).shape j ∧ (c u).colour j = (c t).colour j

/-- Definitions 5-7: all declared, all contracted, one colour, a correct verdict. -/
def DecidedAt (K : Kind) (a : Algo) (w : MatterInstance) (s : CState (Fin w.n) a.q) : Prop :=
  (∀ i, s.done i = true ∧ (s.shape i).contracted) ∧
    ∃ col, (∀ i, s.colour i = col) ∧ K.ok w (a.dec col)

/-- The algorithm solves the instance: every admitted run terminates quiescently and decides
correctly.  The first clause excludes a vacuous instance without admitted runs. -/
def CSolves (K : Kind) (a : Algo) (w : MatterInstance) : Prop :=
  (∃ r, Adm K a w r) ∧ ∀ r, Adm K a w r →
    QuietAfter (crun a K.lumi w r) ∧ ∃ t, DecidedAt K a w (crun a K.lumi w r t)

/-- Every admitted run is decided within `b` epochs. -/
def CBound (K : Kind) (a : Algo) (w : MatterInstance) (b : ℕ) : Prop :=
  (∃ r, Adm K a w r) ∧ ∀ r, Adm K a w r →
    ∃ t, DecidedAt K a w (crun a K.lumi w r t) ∧ (t = 0 ∨ ∃ k ≤ b, ∃ u ≥ t, Epochs r k u)

/-- The admitted instances (Def. 1, p. 5; at least two particles, p. 12). -/
def CAdmits (w : MatterInstance) : Prop :=
  2 ≤ w.n ∧ Valid w.init ∧ InitiallyContracted w.init ∧ SimplyConnectedShape w.occupied

/-- The model of the family, for the assumptions `asm` and the variant `K`. -/
def consensusModel (asm : Assumptions) (K : Kind) : Model where
  assumptions := asm
  World := MatterInstance
  Algo := Algo
  goal a w := CSolves K a w
  Solves a w := CSolves K a w
  admits _ w := CAdmits w
  team w := w.n
  teamAt _ w := w.n
  size w := w.n
  edges w := (Finset.univ.filter fun p : Fin w.n × Fin w.n =>
    p.1 < p.2 ∧ lattice.Adj (w.init p.1).head (w.init p.2).head).card
  degree _ := 6
  agents _ := 0
  colours a := a.q
  bits _ _ := 0
  time a w := if h : ∃ b, CBound K a w b then Nat.find h else 0
  timeBounded a w := ∃ b, CBound K a w b

/-- Def. 6 (p. 7): a unanimous start decides its value; a mixed start decides either value. -/
def binaryOk (w : MatterInstance) (v : Verdict) : Prop :=
  v ≠ .tie ∧ ((∀ i, w.colour i = false) → v = .zero) ∧ ((∀ i, w.colour i = true) → v = .one)

/-- The number of particles that start with `c1`. -/
def ones (w : MatterInstance) : ℕ := (Finset.univ.filter fun i => w.colour i = true).card
/-- The number of particles that start with `c0`. -/
def zeros (w : MatterInstance) : ℕ := (Finset.univ.filter fun i => w.colour i = false).card

/-- Def. 7 (p. 7): the value of the majority, and the third verdict on a tie. -/
def majorityOk (w : MatterInstance) (v : Verdict) : Prop :=
  (v = .zero ↔ ones w < zeros w) ∧ (v = .one ↔ zeros w < ones w) ∧ (v = .tie ↔ zeros w = ones w)

/-- Binary consensus: FCOM, arbitrary frames. -/
def binaryKind : Kind := ⟨false, NoOrientation, binaryOk⟩

/-- Majority consensus: LUMI, common chirality. -/
def majorityKind : Kind := ⟨true, CommonChirality, majorityOk⟩

/-- The model of the variant `binary`. -/
def model_binary : Model :=
  consensusModel [("goal", "binary"), ("lights", "external"), ("memory", "oblivious"),
    ("scheduler", "weak"), ("shape", "simply-connected")] binaryKind

theorem model_binary_assumptions : model_binary.assumptions = Claims.consensus_amoebots.assumptions_binary := rfl

/-- The model of the variant `majority`. -/
def model_majority : Model :=
  consensusModel [("goal", "majority"), ("lights", "internal"), ("memory", "oblivious"),
    ("orientation", "chirality"), ("scheduler", "weak"), ("shape", "simply-connected")] majorityKind

theorem model_majority_assumptions : model_majority.assumptions = Claims.consensus_amoebots.assumptions_majority := rfl

/-- The particles of the start, joined when they are adjacent. -/
def startGraph (w : MatterInstance) : SimpleGraph (Fin w.n) := lattice.comap fun i => (w.init i).head

/-- The lengths of the simple paths of the start. -/
def pathLengths (w : MatterInstance) : Set ℕ :=
  {k | ∃ u v, ∃ p : (startGraph w).Walk u v, p.IsPath ∧ p.length = k}

/-- `d`: the number of edges of a longest simple path of the start (p. 17). -/
noncomputable def longest (w : MatterInstance) : ℕ := sSup (pathLengths w)

/-! ## Atomic runs -/

/-- An atomic activation: Look and Move of particle `i` with nothing in between. -/
def act (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) (s : CState ι a.q) (i : ι) :
    CState ι a.q :=
  (s.step a lumi o (.look i)).step a lumi o (.move i)

theorem act_eq (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) (s : CState ι a.q) (i : ι)
    (h : ∀ k, s.pending k = none) :
    act a lumi o s i = match nextShape s.shape i (chosen a lumi o s i).mv with
      | none => s
      | some x => ⟨Function.update s.shape i x,
          Function.update s.colour i ((chosen a lumi o s i).recolour.getD (s.colour i)),
          s.pending, Function.update s.done i (s.done i || (chosen a lumi o s i).halt)⟩ := by
  have hp : ∀ r, Function.update (Function.update s.pending i (some r)) i none = s.pending := by
    intro r
    funext k
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [Function.update_of_ne hk]
  simp only [act, CState.step, h i, ite_true, Function.update_self]
  cases nextShape s.shape i (chosen a lumi o s i).mv <;> simp only [hp]

theorem act_pending (a : Algo) (lumi : Bool) (o : ι → LocalOrientation) (s : CState ι a.q) (i : ι)
    (h : ∀ k, s.pending k = none) : ∀ k, (act a lumi o s i).pending k = none := by
  rw [act_eq a lumi o s i h]
  split <;> exact h

/-- The run that performs the activations of `actor` one after another; all frames are equal. -/
def atomicRun (actor : ℕ → ι) : Silbot.Run ι :=
  ⟨fun t => if t % 2 = 0 then .look (actor (t / 2)) else .move (actor (t / 2)), fun _ => ⟨0, false⟩⟩

omit [DecidableEq ι] in
theorem atomicRun_even (actor : ℕ → ι) (j : ℕ) :
    (atomicRun actor).ev (2 * j) = .look (actor j) := by
  simp [atomicRun]

omit [DecidableEq ι] in
theorem atomicRun_odd (actor : ℕ → ι) (j : ℕ) :
    (atomicRun actor).ev (2 * j + 1) = .move (actor j) := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [atomicRun, h1, h2]

theorem crun_atomic_succ (a : Algo) (lumi : Bool) (w : MatterInstance) (actor : ℕ → Fin w.n)
    (j : ℕ) : crun a lumi w (atomicRun actor) (2 * (j + 1)) =
      act a lumi (atomicRun actor).orient (crun a lumi w (atomicRun actor) (2 * j)) (actor j) := by
  change ((crun a lumi w (atomicRun actor) (2 * j)).step a lumi _ ((atomicRun actor).ev (2 * j))).step a lumi _
    ((atomicRun actor).ev (2 * j + 1)) = _
  rw [atomicRun_even, atomicRun_odd]
  rfl

theorem crun_atomic_pending (a : Algo) (lumi : Bool) (w : MatterInstance) (actor : ℕ → Fin w.n)
    (j : ℕ) : ∀ k, (crun a lumi w (atomicRun actor) (2 * j)).pending k = none := by
  induction j with
  | zero => intro k; rfl
  | succ j ih => rw [crun_atomic_succ]; exact act_pending _ _ _ _ _ ih

/-- An atomic run that activates every particle again and again is admitted on every instance. -/
theorem atomicRun_adm (K : Kind) (a : Algo) (w : MatterInstance) (actor : ℕ → Fin w.n)
    (hK : K.orient (atomicRun actor).orient) (hf : ∀ i t, ∃ u ≥ t, actor u = i) :
    Adm K a w (atomicRun actor) := by
  refine ⟨hK, ?_, ?_⟩
  · intro i t
    obtain ⟨u, hu, hi⟩ := hf i t
    exact ⟨⟨2 * u, by omega, by rw [atomicRun_even, hi]⟩,
      ⟨2 * u + 1, by omega, by rw [atomicRun_odd, hi]⟩⟩
  · intro t i
    obtain ⟨j, hj | hj⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    · subst hj
      rw [atomicRun_even]
      exact ⟨fun _ => crun_atomic_pending _ _ _ _ _ _, fun h => by cases h⟩
    · subst hj
      rw [atomicRun_odd]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      have hi : actor j = i := by injection h
      subst hi
      have hp := crun_atomic_pending a K.lumi w actor j (actor j)
      change ((crun a K.lumi w (atomicRun actor) (2 * j)).step a K.lumi _
        ((atomicRun actor).ev (2 * j))).pending _ ≠ none
      rw [atomicRun_even]
      simp [CState.step, hp]

/-- If every block of `n` activations contains every particle, then `k` epochs end by `2 k n`. -/
theorem atomicRun_epochs {n : ℕ} (hn : 0 < n) (actor : ℕ → Fin n)
    (hb : ∀ e i, ∃ j, e * n ≤ j ∧ j < (e + 1) * n ∧ actor j = i) {k u : ℕ}
    (h : Epochs (atomicRun actor) k u) : u ≤ 2 * (k * n) := by
  induction h with
  | zero => simp
  | @next k a b _ _ hmin ih =>
    by_contra hlt
    push Not at hlt
    refine hmin (2 * ((k + 1) * n)) hlt ⟨?_, ?_⟩
    · have : (k + 1) * n = k * n + n := by ring
      omega
    · intro i
      obtain ⟨j, h1, h2, h3⟩ := hb k i
      exact ⟨2 * j, by omega, 2 * j + 1, by omega, by omega, by rw [atomicRun_even, h3],
        by rw [atomicRun_odd, h3]⟩

/-- A declaration is never withdrawn. -/
theorem done_mono (a : Algo) (lumi : Bool) (w : MatterInstance) (r : Silbot.Run (Fin w.n))
    (i : Fin w.n) {t u : ℕ} (htu : t ≤ u) (h : (crun a lumi w r t).done i = true) :
    (crun a lumi w r u).done i = true := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    simp only [crun]
    cases r.ev u with
    | idle => exact ih
    | look j => simp only [CState.step]; split <;> exact ih
    | move j =>
      simp only [CState.step]
      split
      · exact ih
      · split
        · exact ih
        · by_cases hj : i = j
          · subst hj; simp [ih]
          · simpa [Function.update_of_ne hj] using ih

/-! ## Lines -/

/-- `n` contracted particles on a line; the particles from index `m` on start with `c1`, the others
with `c0`.  So `m = n` is the all-`c0` line and `m = 0` the all-`c1` line. -/
abbrev lineWorld (n m : ℕ) : MatterInstance :=
  { (lineInstance 1) with
    n := n
    init := fun i => ⟨((i.val : ℤ), 0), none⟩
    sources := ∅
    colour := fun i => decide (m ≤ i.val) }

/-- Every line of at least two particles is admitted. -/
theorem lineWorld_admits (n m : ℕ) (hn : 2 ≤ n) : CAdmits (lineWorld n m) := by
  refine ⟨hn, ⟨fun _ => trivial, ?_⟩, fun _ => rfl, ?_⟩
  · intro i j hij
    refine ⟨fun h => hij (Fin.ext ?_), ?_⟩
    · have := congrArg Prod.fst h
      simpa using this
    · rintro x y (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  · have he : (lineWorld n m).occupied = lineNodes n := by
      ext x
      change (∃ i : Fin n, x ∈ (⟨((i.val : ℤ), 0), none⟩ : Amp).occupied) ↔
        ∃ j : ℕ, j < n ∧ x = ((j : ℤ), 0)
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i.val, i.isLt, by simpa [Amp.occupied] using hi⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, by simp [Amp.occupied]⟩
    rw [he]
    exact Assumptions.Goal.ShapeFormationAmoebots.Deterministic.lineNodes_simplyConnected n (by omega)

/-! ## An algorithm that solves one admitted instance and fails on another -/

/-- Keep the colour, stay, declare; every colour announces 0. -/
def constAlgo : Algo where
  q := 2
  c0 := 0
  c1 := 1
  ne := by decide
  dec := fun _ => .zero
  rule := fun _ => ⟨none, .stay, true⟩

theorem constAlgo_run (lumi : Bool) (n m : ℕ) (r : Silbot.Run (Fin n)) (t : ℕ) :
    (crun constAlgo lumi (lineWorld n m) r t).shape = (lineWorld n m).init ∧
    (crun constAlgo lumi (lineWorld n m) r t).colour = (cinit constAlgo (lineWorld n m)).colour ∧
    ∀ i p, (crun constAlgo lumi (lineWorld n m) r t).pending i = some p → p = ⟨none, .stay, true⟩ := by
  induction t with
  | zero => exact ⟨rfl, rfl, fun i p h => by cases h⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [crun]
    cases r.ev t with
    | idle => exact ⟨h1, h2, h3⟩
    | look j =>
      simp only [CState.step]
      split
      · refine ⟨h1, h2, fun i p hp => ?_⟩
        by_cases hj : i = j
        · subst hj
          simp only [Function.update_self, Option.some.injEq] at hp
          rw [← hp]; rfl
        · exact h3 i p (by simpa [Function.update_of_ne hj] using hp)
      · exact ⟨h1, h2, h3⟩
    | move j =>
      simp only [CState.step]
      split
      · exact ⟨h1, h2, h3⟩
      · next p hp =>
        have hp' := h3 j p hp
        subst hp'
        have hs : nextShape (crun constAlgo lumi (lineWorld n m) r t).shape j (.stay : Mv Node) =
            some ((crun constAlgo lumi (lineWorld n m) r t).shape j) := by
          have : ((crun constAlgo lumi (lineWorld n m) r t).shape j).tail = none := by rw [h1]
          simp [nextShape, this]
        rw [hs]
        refine ⟨by simpa using h1, by simpa using h2, fun i p hp => ?_⟩
        by_cases hj : i = j
        · subst hj; simp at hp
        · exact h3 i p (by simpa [Function.update_of_ne hj] using hp)

/-- `constAlgo` solves binary consensus on the all-`c0` line. -/
theorem constAlgo_solves (n : ℕ) (hn : 0 < n) : CSolves binaryKind constAlgo (lineWorld n n) := by
  refine ⟨⟨atomicRun (fun j => ⟨j % n, Nat.mod_lt _ hn⟩), ?_⟩, ?_⟩
  · refine atomicRun_adm _ _ (lineWorld n n) _ trivial ?_
    intro i t
    refine ⟨n * t + i.val, ?_, Fin.ext ?_⟩
    · have := Nat.le_mul_of_pos_left t hn
      omega
    · change (n * t + i.val) % n = i.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  · intro r hr
    have hc := constAlgo_run false n n r
    refine ⟨fun t i _ j _ u _ => ?_, ?_⟩
    · constructor
      · exact (congrFun (hc u).1 j).trans (congrFun (hc t).1 j).symm
      · exact (congrFun (hc u).2.1 j).trans (congrFun (hc t).2.1 j).symm
    · have hd : ∀ i : Fin n, ∃ t, (crun constAlgo false (lineWorld n n) r t).done i = true := by
        intro i
        obtain ⟨u, _, hu⟩ := (hr.2.1 i 0).2
        have hp := (hr.2.2 u i).2 hu
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
        have hp' := (hc u).2.2 i p hp
        subst hp'
        refine ⟨u + 1, ?_⟩
        have hs : nextShape (crun constAlgo false (lineWorld n n) r u).shape i (.stay : Mv Node) =
            some ((crun constAlgo false (lineWorld n n) r u).shape i) := by
          have : ((crun constAlgo false (lineWorld n n) r u).shape i).tail = none := by
            rw [(hc u).1]
          simp [nextShape, this]
        change ((crun constAlgo false (lineWorld n n) r u).step constAlgo false _ (r.ev u)).done i = _
        rw [hu]
        have hp2 : (crun constAlgo false (lineWorld n n) r u).pending i =
          some ⟨none, .stay, true⟩ := hp
        simp only [CState.step, hp2]
        rw [hs]
        simp
      choose f hf using hd
      refine ⟨Finset.univ.sup f, fun i => ⟨?_, ?_⟩, constAlgo.c0, fun i => ?_, ?_, fun _ => rfl, ?_⟩
      · exact done_mono constAlgo false (lineWorld n n) r i
          (Finset.le_sup (f := f) (Finset.mem_univ i)) (hf i)
      · exact congrArg Amp.tail (congrFun (hc _).1 i)
      · refine (congrFun (hc _).2.1 i).trans ?_
        have : ¬ n ≤ i.val := Nat.not_le.mpr i.isLt
        simp [cinit, this]
      · intro h; cases h
      · intro h
        have := h ⟨0, hn⟩
        simp at this
        omega

/-- `constAlgo` fails on the all-`c1` line. -/
theorem constAlgo_fails (n : ℕ) : ¬ CSolves binaryKind constAlgo (lineWorld n 0) := by
  rintro ⟨⟨r, hr⟩, h⟩
  obtain ⟨_, t, _, col, _, hok⟩ := h r hr
  have := hok.2.2 (fun i => by simp)
  cases this

/-- The sanity facts at `model_binary`, on two particles: both instances are admitted, `constAlgo`
solves the first and fails on the second. -/
theorem model_binary_sanity :
    (model_binary.admits constAlgo (lineWorld 2 2) ∧ model_binary.Solves constAlgo (lineWorld 2 2)) ∧
    (model_binary.admits constAlgo (lineWorld 2 0) ∧ ¬ model_binary.Solves constAlgo (lineWorld 2 0)) :=
  ⟨⟨lineWorld_admits 2 2 le_rfl, constAlgo_solves 2 (by decide)⟩,
    lineWorld_admits 2 0 le_rfl, constAlgo_fails 2⟩

end

end MobilityMatters.Survey.ConsensusAmoebots
