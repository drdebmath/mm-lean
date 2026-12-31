module

public import MobilityMatters.Survey.MapConstruction.Goal
public import MobilityMatters.Formalization.Claims.MapConstruction.Marker

@[expose] public section

/-!
# Map construction with one marker: the model of [Dudek1991Robotic]

Variant `marker` of the family `map-construction`: direction undirected, dynamics static, markers
pebbles.  One robot with one movable marker explores an unknown graph whose nodes look alike, and
outputs a map.  G. Dudek, M. Jenkin, E. Milios, D. Wilkes, *Robotic exploration as graph
construction*, 1991.  The algorithm and the proofs of the row are in `MarkerProof.lean`.

| Source | Lean | Status |
|---|---|---|
| p. 860, II.A: finite undirected graph, no cycle of length ≤ 2, ordered exits; connected (implicit) | `MarkInst`, with `MapGraph` of `Goal.lean` | DEFINED |
| p. 860, II.B: a marker operation (pick up, put down, none) accompanied by a move `r` edges after the entry edge, eq. (3) | `MarkerOp`, `MarkAct`, `markStep` | DEFINED |
| p. 860, II.C: the robot senses whether the marker is at the node, and the exits in order from the entry edge | `MarkView` (the degree and the marker) | DEFINED |
| p. 860: the output is a graph embedding isomorphic to the world | `RotatedBy`, `MarkMapOK`, `MarkSolves` | DEFINED |
| pp. 863-864: the marker is with the robot at the start, the exits are ordered from an arbitrary edge | `markRun` | DEFINED |
| p. 861: mechanical steps are edge traversals or marker operations | `markOps_le` (at most twice the time) | PROVED |
| the robot cannot sense the numbering of the ports | `markRun_rotated` | PROVED |
| one admitted world, a robot that solves it, a robot that fails | `instK2`, `K2_solved`, `K2_failed` | PROVED |

**What the robot senses.**  At a node: the number of exits and whether the marker lies there.  Not
the name of the node, and not the port number of the entry edge.  An exit is announced by its place
after the entry edge in the cyclic order.

**The measures.**  `size` is the number of nodes `n`, `edges` half the sum of the degrees `m`,
`time` the number of edge traversals until the stop, `bits` the size of the recorded history of
views at the stop (an algorithm is a deterministic function of all its views, so its memory is
unbounded and is measured, not hidden), `agents` and `team` one, `colours` none.

**Readings, approved by the coordinator (hub task 6804, 23 Dec 2026).**
* D1: the map is right up to a rotation of the port numbers at each node.  More is not attainable:
  by `markRun_rotated` two worlds that differ by such a rotation, fixing the reference edge of the
  start, give the same history and the same output.
* D2: the local order of the exits is read as cyclic, from eq. (3) ("`r` edges after") and its
  inverse, p. 860, although the page also calls the local orders permutations in general.
* D3: `time` counts edge traversals only, as the survey's row does.
-/

namespace MobilityMatters.Survey.MapConstruction

open MobilityMatters.Formalization

/-- What the robot senses: the number of exits and whether the marker lies here. -/
structure MarkView where
  /-- the number of exits of the node -/
  deg : ℕ
  /-- the marker lies at the node -/
  marker : Bool

/-- The marker operation that accompanies a move (p. 860, II.B): none, put down, pick up. -/
inductive MarkerOp where
  | null | drop | pick
  deriving DecidableEq

/-- `move op r`: marker operation, then leave by the exit `r` places after the entry edge. -/
inductive MarkAct where
  | move (op : MarkerOp) (r : ℕ)
  | stop (m : LabelledMap)

/-- Deterministic, unbounded memory: a function of all the views so far (latest first). -/
abbrev MarkAlgo : Type := List MarkView → MarkAct

/-- A world: a finite connected simple graph and the start node. -/
structure MarkInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the graph -/
  G : MapGraph n
  /-- the start node -/
  start : Fin n

/-- A configuration of the run. -/
structure MarkConf (n : ℕ) where
  /-- the robot's node -/
  node : Fin n
  /-- the port of the entry edge, hidden from the robot -/
  ref : ℕ
  /-- the node of the marker, `none` when carried -/
  marker : Option (Fin n)
  /-- all the views so far, latest first: the robot's memory -/
  hist : List MarkView
  /-- edge traversals so far -/
  moves : ℕ
  /-- marker operations so far -/
  ops : ℕ
  /-- the output, once the robot has stopped -/
  out : Option LabelledMap

/-- The effect of a marker operation at the node `v`: a marker is put down only when carried and
picked up only where it lies; otherwise the operation has no effect (and is still counted). -/
def markOp {n : ℕ} (v : Fin n) (mk : Option (Fin n)) : MarkerOp → Option (Fin n)
  | .null => mk
  | .drop => if mk = none then some v else mk
  | .pick => if mk = some v then none else mk

/-- One step: look, then stop, or make a marker operation and a move. -/
def markStep {n : ℕ} (G : MapGraph n) (a : MarkAlgo) (c : MarkConf n) : MarkConf n :=
  if c.out.isSome then c else
  let h := (⟨G.deg c.node, decide (c.marker = some c.node)⟩ : MarkView) :: c.hist
  match a h with
  | .stop m => { c with hist := h, out := some m }
  | .move op r =>
    let e := (G.port c.node ((c.ref + r) % G.deg c.node)).getD (c.node, c.ref)
    { node := e.1, ref := e.2, marker := markOp c.node c.marker op, hist := h,
      moves := c.moves + 1, ops := c.ops + (if op = .null then 0 else 1), out := none }

/-- The run from the start, with the marker carried and the port `0` as the reference edge (an
arbitrary one: `markRun_rotated`). -/
def markRun (a : MarkAlgo) (w : MarkInst) : ℕ → MarkConf w.n
  | 0 => ⟨w.start, 0, none, [], 0, 0, none⟩
  | t + 1 => markStep w.G a (markRun a w t)

/-- `G'` is `G` with the ports of each node `v` renumbered by the rotation `ρ v`. -/
def RotatedBy {n : ℕ} (G G' : MapGraph n) (ρ : Fin n → ℕ) : Prop :=
  G'.deg = G.deg ∧ ∀ v p u q, G'.port v p = some (u, q) →
    G.port v ((p + ρ v) % G.deg v) = some (u, (q + ρ u) % G.deg u)

/-- The map is right: it represents `G`, the start marked, up to a rotation of the ports at each
node (ruling D1). -/
def MarkMapOK (w : MarkInst) (m : LabelledMap) : Prop :=
  ∃ G' ρ f, RotatedBy w.G G' ρ ∧ Function.Injective f ∧ Represents G' f w.start m

/-- The robot stops with a right map. -/
def MarkSolves (a : MarkAlgo) (w : MarkInst) : Prop :=
  ∃ T m, (markRun a w T).out = some m ∧ MarkMapOK w m

/-- The first step after which the robot has stopped (`0` if it never stops). -/
noncomputable def markHalt (a : MarkAlgo) (w : MarkInst) : ℕ := by
  classical exact if h : ∃ T, (markRun a w T).out.isSome then Nat.find h else 0

/-- edge traversals until the stop -/
noncomputable def markTime (a : MarkAlgo) (w : MarkInst) : ℕ := (markRun a w (markHalt a w)).moves

/-- the size of the recorded history at the stop, in bits -/
noncomputable def markBits (a : MarkAlgo) (w : MarkInst) : ℕ :=
  ((markRun a w (markHalt a w)).hist.map fun x => Nat.size x.deg + 1).sum

/-- **The model of the variant `map-construction/marker`.** -/
noncomputable def model_marker : Model where
  assumptions := [("direction", "undirected"), ("dynamics", "static"), ("markers", "pebbles")]
  World := MarkInst
  Algo := MarkAlgo
  goal a w := MarkSolves a w
  Solves a w := MarkSolves a w
  team _ := 1
  size w := MarkInst.n w
  edges w := (∑ v, w.G.deg v) / 2
  degree w := Finset.univ.sup w.G.deg
  agents _ := 1
  colours _ := 0
  bits a w := markBits a w
  time a w := markTime a w
  timeBounded a w := ∃ T, (markRun a w T).out.isSome

/-- The model is for the variant's assumptions. -/
theorem model_marker_assumptions : model_marker.assumptions = Claims.map_construction.assumptions_marker := rfl

/-- There are at most as many marker operations as moves, so the source's mechanical steps
(p. 861: edge traversals or marker operations) are at most twice the time. -/
theorem markOps_le (a : MarkAlgo) (w : MarkInst) (t : ℕ) :
    (markRun a w t).ops ≤ (markRun a w t).moves := by
  induction t with
  | zero => simp [markRun]
  | succ t ih =>
    simp only [markRun, markStep]
    split
    · exact ih
    · split
      · exact ih
      · simp only; split <;> omega

/-- The robot cannot see the numbering: a renumbering that fixes the start's reference edge
gives the same history and the same output. -/
theorem markRun_rotated {n : ℕ} {G G' : MapGraph n} {ρ : Fin n → ℕ} (h : RotatedBy G G' ρ)
    (s : Fin n) (hs : ρ s = 0) (a : MarkAlgo) (t : ℕ) :
    let c := markRun a ⟨n, G, s⟩ t
    let c' := markRun a ⟨n, G', s⟩ t
    c.node = c'.node ∧ c.ref % G.deg c.node = (c'.ref + ρ c'.node) % G.deg c'.node ∧
      c.marker = c'.marker ∧ c.hist = c'.hist ∧ c.out = c'.out := by
  obtain ⟨hd, hp⟩ := h
  induction t with
  | zero => simp [markRun, hs]
  | succ t ih =>
    simp only [markRun] at ih ⊢
    generalize markRun a ⟨n, G, s⟩ t = c at ih ⊢
    generalize markRun a ⟨n, G', s⟩ t = c' at ih ⊢
    obtain ⟨v, r, mk, hi, mo, op, o⟩ := c
    obtain ⟨v', r', mk', hi', mo', op', o'⟩ := c'
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only at h1 h2 h3 h4 h5
    subst h1 h3 h4 h5
    simp only [markStep, hd]
    split
    · exact ⟨rfl, h2, rfl, rfl, rfl⟩
    · generalize a _ = act
      cases act with
      | stop m => exact ⟨rfl, h2, rfl, rfl, rfl⟩
      | move o x =>
        by_cases h0 : G.deg v = 0
        · have e1 : G.port v ((r + x) % G.deg v) = none := by
            rw [← Option.not_isSome_iff_eq_none, G.exists_port]; omega
          have e2 : G'.port v ((r' + x) % G.deg v) = none := by
            rw [← Option.not_isSome_iff_eq_none, G'.exists_port, hd]; omega
          simp only [e1, e2, Option.getD_none]
          simpa using h2
        · have hs' : (G'.port v ((r' + x) % G.deg v)).isSome := by
            rw [G'.exists_port, hd]; exact Nat.mod_lt _ (by omega)
          obtain ⟨⟨u, q⟩, e2⟩ := Option.isSome_iff_exists.1 hs'
          have e1 := hp _ _ _ _ e2
          have : ((r' + x) % G.deg v + ρ v) % G.deg v = (r + x) % G.deg v := by
            rw [Nat.mod_add_mod, show r' + x + ρ v = (r' + ρ v) + x by omega, ← Nat.mod_add_mod,
              ← h2, Nat.mod_add_mod]
          rw [this] at e1
          simp only [e1, e2, Option.getD_some]
          simp

/-- A stopped run no longer changes. -/
theorem markRun_halted {a : MarkAlgo} {w : MarkInst} {T : ℕ} (h : (markRun a w T).out.isSome)
    (k : ℕ) : markRun a w (T + k) = markRun a w T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show markStep w.G a (markRun a w (T + k)) = _
    rw [ih, markStep, ite_eq_left h]

/-- The time is the number of moves of any stopped prefix of the run. -/
theorem markTime_eq {a : MarkAlgo} {w : MarkInst} {T : ℕ} (h : (markRun a w T).out.isSome) :
    markTime a w = (markRun a w T).moves := by
  classical
  have hex : ∃ T, (markRun a w T).out.isSome := ⟨T, h⟩
  have e : markHalt a w = Nat.find hex := by simp only [markHalt, dite_eq_left hex]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex h)
  rw [markTime, e, hk, markRun_halted (Nat.find_spec hex)]

/-! ## Witnesses: an admitted world, a robot that solves it and a robot that fails -/

/-- The map of a single edge. -/
def mapK2 : LabelledMap where
  nodes := {0, 1}
  deg _ := 1
  port x p := if p = 0 then some (1 - x, 0) else none
  home := 0

/-- The map of a single node. -/
def mapK1 : LabelledMap := ⟨{0}, fun _ => 0, fun _ _ => none, 0⟩

/-- The world of a single edge. -/
def instK2 : MarkInst := ⟨2, star 2, 0⟩

/-- The robot that stops at once with the map of an edge solves the single edge. -/
theorem K2_solved : MarkSolves (fun _ => .stop mapK2) instK2 := by
  refine ⟨1, mapK2, rfl, star 2, fun _ => 0, Fin.val, ⟨rfl, ?_⟩, Fin.val_injective, ?_, ?_, ?_, rfl⟩
  · intro v p u q h
    have hp : p < (star 2).deg v := ((star 2).exists_port v p).1 (by rw [h]; rfl)
    have hq : q < (star 2).deg u :=
      ((star 2).exists_port u q).1 (by rw [(star 2).inv _ _ _ _ h]; rfl)
    simpa [instK2, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using h
  · decide
  · intro v; fin_cases v <;> rfl
  · intro v p
    fin_cases v <;> rcases p with _ | p <;> simp [mapK2, star, starPort] <;> rfl

/-- The robot that stops at once with the map of one node fails on the single edge. -/
theorem K2_failed : ¬ MarkSolves (fun _ => .stop mapK1) instK2 := by
  rintro ⟨T, m, hm, G', ρ, f, ⟨hd, -⟩, -, -, h2, -⟩
  have key : ∀ t, (markRun (fun _ => .stop mapK1) instK2 t).out = none ∨
      (markRun (fun _ => .stop mapK1) instK2 t).out = some mapK1 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      simp only [markRun, markStep]
      split
      · exact ih
      · exact Or.inr rfl
  rcases key T with h | h
  · rw [h] at hm; cases hm
  · rw [h] at hm; cases hm
    have := h2 (0 : Fin 2)
    rw [hd] at this
    have h1 : instK2.G.deg (0 : Fin 2) = 1 := rfl
    rw [h1] at this
    exact absurd this (by simp [mapK1])

end MobilityMatters.Survey.MapConstruction
