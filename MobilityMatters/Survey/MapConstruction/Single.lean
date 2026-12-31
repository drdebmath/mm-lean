module

public import MobilityMatters.Survey.MapConstruction.Goal
public import MobilityMatters.Formalization.Claims.MapConstruction.Single
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Map construction by one agent from a marked start: the model of [Chalopin2010Map], Section 4

Variant `single` of the family `map-construction`.  J. Chalopin, S. Das, A. Kosowski,
*Constructing a Map of an Anonymous Graph: Applications of Universal Sequences*, 2010.  One agent
walks on an unknown anonymous graph with port numbers, recognises its start node, and must output an
exact copy of the graph.  The algorithm and the proof of row `_2` are in `SingleProof.lean`.

| Source | Lean | Status |
|---|---|---|
| pp. 122-123: simple undirected connected graph, ports `0, …, d(v)-1`; on arrival the agent knows the entry port; nodes of equal degree look alike | `Inst` (with `MapGraph` of `Goal.lean`), `SView`, `apply` | DEFINED |
| Section 4, p. 128: the start is "specially marked, so that it can be distinguished from the other nodes" | the field `SView.home`, `exactModel true` | DEFINED |
| p. 123: memory is "the amount of information it needs to remember while moving along the graph" | `Agent`, `Conf.peak` | DEFINED |
| Prop. 9, proof, p. 130: the map "is an exact copy of G" | `Exact` | DEFINED |
| row `obligation_Chalopin2010Map_single_2` (Prop. 9, p. 130) | `Chalopin2010Map_single_2_at_model` in `SingleProof.lean`, at `model_single_marked` | PROVED there |
| rows `obligation_Chalopin2010Map_single_0`, `_1` (Props. 6 and 7) | none at this model | STATED ONLY |
| the same row `_2` when the start is not marked | `row2_false_unmarked` | its negation is PROVED |
| one admitted world, an algorithm that solves it, an algorithm that fails | `k2`, `k2_solved`, `k2_failed` | PROVED |

**This model is for row `_2` only.**  Props. 6 and 7 have no marked start, know a bound on `n`, and
ask for the quotient graph (Def. 3, p. 124).  At the present model rows `_0` and `_1` would follow
from the algorithm of Prop. 9, which is not their source.  Conversely row `_2` needs the mark: with
the exact-copy goal and no mark it is false (`row2_false_unmarked`), because the oriented rings of
3 and 4 nodes, both with the known bound 4, give the same run.

**The measures.**  `size` is the number of nodes, `edges` half the sum of the degrees, `degree` the
maximum degree, `team` and `agents` one, `colours` zero.  `time` counts the edge traversals until the
stop.  `bits` is the largest length of the bit string the agent carries during the run, the initial
string included; the stored map counts.  `timeBounded` says that the agent stops; for an agent that
never stops `time` and `bits` have no meaning.

**Readings, approved by the coordinator (hub task 6805, 23 Dec 2026).**
* D1: the survey's `assumptions_single` records no marking.  `model_single_marked_assumptions` is
  true, but the list is silent about the mark, which this model has.
* D2: an algorithm receives the known bound `N ≥ n` of the variant, although Prop. 9 has no
  knowledge.  The algorithm of `SingleProof.lean` ignores it, and this is proved there.
* D3: `Agent.act` is any function, since local computation is free (p. 123).
* D4: an attempt to leave by a port that does not exist is a stay, with no edge traversal.
-/

namespace MobilityMatters.Survey.MapConstruction.Single

open MobilityMatters.Formalization

/-- What the agent sees at a node. -/
structure SView where
  /-- the degree of the node -/
  deg : ℕ
  /-- the port by which the agent entered the node; none before the first move -/
  entry : Option ℕ
  /-- the node is the marked start -/
  home : Bool

/-- What the agent does: leave by a port, or stop with a map. -/
inductive SAct where
  | move (p : ℕ)
  | stop (m : LabelledMap)

/-- A deterministic agent; its private memory is a bit string. -/
structure Agent where
  /-- the memory at the start -/
  init : List Bool
  /-- from the memory and the view: the new memory and the action -/
  act : List Bool → SView → List Bool × SAct

/-- A world: a graph, a start node, and a known bound on the number of nodes. -/
structure Inst where
  /-- the number of nodes -/
  n : ℕ
  /-- the graph -/
  G : MapGraph n
  /-- the start node -/
  start : Fin n
  /-- the bound the agent may use -/
  N : ℕ
  hN : n ≤ N

/-- A configuration of the run. -/
structure Conf (n : ℕ) where
  /-- the node of the agent -/
  pos : Fin n
  /-- the port of entry -/
  entry : Option ℕ
  /-- the memory -/
  mem : List Bool
  /-- the edge traversals so far -/
  moves : ℕ
  /-- the largest length of the memory so far -/
  peak : ℕ
  /-- the map, once the agent has stopped -/
  out : Option LabelledMap

/-- The view at the start `s` or elsewhere; `mk`: the start is marked. -/
def viewAt (mk : Bool) {n : ℕ} (G : MapGraph n) (s : Fin n) (c : Conf n) : SView :=
  ⟨G.deg c.pos, c.entry, mk && decide (c.pos = s)⟩

/-- The effect of an action; a missing port is a stay. -/
def apply {n : ℕ} (G : MapGraph n) (c : Conf n) (r : List Bool × SAct) : Conf n :=
  match r.2 with
  | .stop m => { c with out := some m }
  | .move p =>
    match G.port c.pos p with
    | some e => ⟨e.1, some e.2, r.1, c.moves + 1, max c.peak r.1.length, none⟩
    | none => { c with mem := r.1, peak := max c.peak r.1.length }

/-- One step; after the stop nothing changes. -/
def step (mk : Bool) {n : ℕ} (G : MapGraph n) (s : Fin n) (A : Agent) (c : Conf n) : Conf n :=
  match c.out with
  | some _ => c
  | none => apply G c (A.act c.mem (viewAt mk G s c))

/-- The run of an agent. -/
def run (mk : Bool) {n : ℕ} (G : MapGraph n) (s : Fin n) (A : Agent) : ℕ → Conf n
  | 0 => ⟨s, none, A.init, 0, A.init.length, none⟩
  | t + 1 => step mk G s A (run mk G s A t)

/-- An algorithm: an agent for each known bound `N`. -/
abbrev Algo : Type := ℕ → Agent

/-- The run of an algorithm on a world. -/
def runOn (mk : Bool) (alg : Algo) (w : Inst) (t : ℕ) : Conf w.n :=
  run mk w.G w.start (alg w.N) t

/-- The agent stops. -/
def Stops (mk : Bool) (alg : Algo) (w : Inst) : Prop :=
  ∃ t, (runOn mk alg w t).out.isSome = true

/-- The agent stops with an exact copy of the graph. -/
def Exact (mk : Bool) (alg : Algo) (w : Inst) : Prop :=
  ∃ t m, (runOn mk alg w t).out = some m ∧
    ∃ f : Fin w.n → ℕ, Function.Injective f ∧ Represents w.G f w.start m

/-- The configuration at the stop. -/
noncomputable def lastConf (mk : Bool) (alg : Algo) (w : Inst) : Conf w.n :=
  open Classical in
  runOn mk alg w (if h : Stops mk alg w then Nat.find h else 0)

/-- The engine with the exact-copy goal; `mk`: the start node is marked. -/
noncomputable def exactModel (mk : Bool) : Model where
  assumptions := Claims.map_construction.assumptions_single
  World := Inst
  Algo := Algo
  goal alg w := Exact mk alg w
  Solves alg w := Exact mk alg w
  timeBounded alg w := Stops mk alg w
  team _ := 1
  size w := w.n
  edges w := (∑ v, w.G.deg v) / 2
  degree w := Finset.univ.sup w.G.deg
  agents _ := 1
  colours _ := 0
  bits alg w := (lastConf mk alg w).peak
  time alg w := (lastConf mk alg w).moves
  knownBound w := w.N

/-- **The model of row `_2`**: the start is marked. -/
noncomputable def model_single_marked : Model := exactModel true

theorem model_single_marked_assumptions : model_single_marked.assumptions = Claims.map_construction.assumptions_single := rfl

/-! ## One world, a solver and a failing algorithm -/

/-- After the stop the configuration is constant. -/
theorem step_out {mk : Bool} {n : ℕ} {G : MapGraph n} {s : Fin n} {A : Agent} {t : ℕ}
    {m : LabelledMap} (h : (run mk G s A t).out = some m) (d : ℕ) :
    run mk G s A (t + d) = run mk G s A t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show step mk G s A (run mk G s A (t + d)) = _
    rw [ih]; unfold step; rw [h]

/-- The output of a run is unique. -/
theorem out_unique {mk : Bool} {n : ℕ} {G : MapGraph n} {s : Fin n} {A : Agent} {t t' : ℕ}
    {m m' : LabelledMap} (h : (run mk G s A t).out = some m)
    (h' : (run mk G s A t').out = some m') : m = m' := by
  have e1 := step_out h t'
  have e2 := step_out h' t
  rw [Nat.add_comm t' t, e1] at e2
  rw [e2, h'] at h
  exact (Option.some.inj h).symm

/-- One edge. -/
def k2 : Inst := ⟨2, star 2, 0, 2, le_rfl⟩

/-- The map of one edge. -/
def k2Map : LabelledMap where
  nodes := {0, 1}
  deg _ := 1
  port v p := if p = 0 then some (1 - v, 0) else none
  home := 0

/-- Stop at once with the map `m`. -/
def stopWith (m : LabelledMap) : Algo := fun _ => ⟨[], fun s _ => (s, .stop m)⟩

/-- A solver of `k2`. -/
theorem k2_solved (mk : Bool) : (exactModel mk).Solves (stopWith k2Map) k2 := by
  refine ⟨1, k2Map, rfl, fun v => v.val, Fin.val_injective, ?_, ?_, ?_, rfl⟩
  · show ({0, 1} : Finset ℕ) = Finset.univ.image (fun v : Fin 2 => v.val)
    decide
  · intro v
    change Fin 2 at v
    fin_cases v <;> rfl
  · intro v p
    change Fin 2 at v
    fin_cases v <;> rcases p with _ | p <;> simp [k2Map, k2, star, starPort]

/-- The one-node map fails on `k2`. -/
theorem k2_failed (mk : Bool) :
    ¬ (exactModel mk).Solves (stopWith ⟨{0}, fun _ => 0, fun _ _ => none, 0⟩) k2 := by
  rintro ⟨t, m, h, f, hf, hn, -⟩
  have h1 : (run mk k2.G k2.start (stopWith ⟨{0}, fun _ => 0, fun _ _ => none, 0⟩ k2.N) 1).out
      = some ⟨{0}, fun _ => 0, fun _ _ => none, 0⟩ := rfl
  have := out_unique h h1
  subst this
  have hc := congrArg Finset.card hn
  rw [Finset.card_image_of_injective _ hf] at hc
  exact absurd (hc.trans (Finset.card_fin 2)) (by decide)

/-! ## Without the mark no algorithm outputs an exact copy, even with a known bound -/

/-- The oriented ring: port 0 leads forward, port 1 back. -/
def ringPort (n : ℕ) [NeZero n] (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if p = 0 then some (v + 1, 1) else if p = 1 then some (v - 1, 0) else none

/-- The oriented ring as a graph. -/
def ringG (n : ℕ) [NeZero n] (a : ∀ v : Fin n, v + 1 - 1 = v) (b : ∀ v : Fin n, v - 1 + 1 = v)
    (c : ∀ v : Fin n, v + 1 ≠ v) (d : ∀ v : Fin n, v - 1 ≠ v) (e : ∀ v : Fin n, v + 1 ≠ v - 1)
    (r : ∀ u v : Fin n, ∃ k : Fin n, (fun x : Fin n => x + 1)^[k.val] u = v) : MapGraph n where
  deg _ := 2
  port := ringPort n
  exists_port v p := by
    unfold ringPort
    split_ifs with h h'
    · simp [h]
    · simp [h']
    · simp; omega
  inv v p u q h := by
    unfold ringPort at h ⊢
    split_ifs at h with h1 h2
    · cases h; simp [a, h1]
    · cases h; simp [b, h2]
  noLoop v p u q h := by
    unfold ringPort at h
    split_ifs at h with h1 h2
    · cases h; exact c v
    · cases h; exact d v
  simple v p p' u q q' h h' := by
    unfold ringPort at h h'
    split_ifs at h h' <;> simp only [Option.some.injEq, Prod.mk.injEq] at h h'
    · omega
    · exact absurd (h.1.trans h'.1.symm) (e v)
    · exact absurd (h'.1.trans h.1.symm) (e v)
    · omega
  connected u v := by
    obtain ⟨k, hk⟩ := r u v
    rw [← hk]
    generalize k.val = j
    induction j with
    | zero => exact .refl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail ⟨0, 1, rfl⟩

/-- The ring of 3 nodes, known bound 4. -/
def ring3 : Inst := ⟨3, ringG 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide), 0, 4, by decide⟩
/-- The ring of 4 nodes, known bound 4. -/
def ring4 : Inst := ⟨4, ringG 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide), 0, 4, by decide⟩

/-- Two configurations the agent cannot tell apart. -/
def SameC {n n' : ℕ} (c : Conf n) (c' : Conf n') : Prop :=
  c.entry = c'.entry ∧ c.mem = c'.mem ∧ c.out = c'.out

/-- From an unmarked start the two rings give the same run. -/
theorem rings_same (A : Agent) (t : ℕ) :
    SameC (run false ring3.G ring3.start A t) (run false ring4.G ring4.start A t) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    show SameC (step _ _ _ _ _) (step _ _ _ _ _)
    generalize run false ring3.G ring3.start A t = c at ih ⊢
    generalize run false ring4.G ring4.start A t = c' at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    have hv : viewAt false ring3.G ring3.start c = viewAt false ring4.G ring4.start c' := by
      simp only [viewAt, h1, Bool.false_and]; rfl
    unfold step
    rw [← h3]
    cases ho : c.out with
    | some m => exact ⟨h1, h2, h3⟩
    | none =>
      show SameC (apply _ _ _) (apply _ _ _)
      rw [hv, h2]
      generalize A.act c'.mem _ = r
      obtain ⟨s, a⟩ := r
      cases a with
      | stop m => exact ⟨h1, h2, rfl⟩
      | move p =>
        rcases p with _ | _ | p
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨h1, rfl, h3⟩

/-- No algorithm, told `N = 4`, outputs an exact copy of both rings from an unmarked start. -/
theorem unmarked_no_exact (alg : Algo) :
    ¬ ((exactModel false).Solves alg ring3 ∧ (exactModel false).Solves alg ring4) := by
  rintro ⟨⟨t, m, h, f, hf, hn, -⟩, ⟨t', m', h', f', hf', hn', -⟩⟩
  have hs : (run false ring4.G ring4.start (alg 4) t).out = some m :=
    ((rings_same (alg 4) t).2.2).symm.trans h
  have := out_unique hs h'
  subst this
  have hc := congrArg Finset.card (hn.symm.trans hn')
  rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf'] at hc
  exact absurd ((Finset.card_fin 3).symm.trans (hc.trans (Finset.card_fin 4))) (by decide)

/-- So row `_2` is false at the unmarked model with the exact-copy goal. -/
theorem row2_false_unmarked :
    ¬ Claims.map_construction.obligation_Chalopin2010Map_single_2 (exactModel false) rfl := by
  rintro ⟨alg, C, -, -, -, -, hs⟩
  exact unmarked_no_exact alg ⟨hs ring3 ⟨trivial, trivial⟩, hs ring4 ⟨trivial, trivial⟩⟩

end MobilityMatters.Survey.MapConstruction.Single
