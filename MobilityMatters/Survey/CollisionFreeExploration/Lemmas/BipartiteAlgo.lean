module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.DartUXS
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebblesBipartite

@[expose] public section

/-!
# Collision-free exploration of bipartite graphs: the algorithm of the two-colour protocol

Hub task 493 (split), lemma file of the family `collision-free-exploration`, for the result row
`obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` ([Das2025Collisionfree]
§2.3, Theorem 2.3, pp. 29-31). This file holds the **algorithm** (`bipAlgo`: the oracle
`bipOracle` and the rule `bipAct`, a Mealy machine `tr` folded over the history) and the
**placement contract** `PlaceOk` the run needs of the pebbles; the run is analysed in
`Lemmas/BipartiteSync.lean` (until the two agents are synchronised on adjacent nodes) and
`Lemmas/BipartiteDart.lean` (both follow the universal dart word `word n` in the same rounds).

## The protocol (pebble values `0`, `1`, `2`: two colours)

With `x` the mover's start node, `y` the waiter's, and `d` the distance to `y`:
* `d x = 1`: pebble `2` on `x` if port `0` of `x` leads to `y`, else `1`; `u := x`, and
  `m` is the neighbour behind port `1` (resp. `0`), at distance `2` from `y`.
* `d x ≥ 2`: pebble `1` on a shortest path `x = v₀, …, v_{D-1} = u` towards `y`; `m := v_{D-2}`.
  The mover walks the path by probing the ports of each path node in order (skipping the port it
  entered by), going back when the probed node has no pebble; `u` is the pebbled node where it
  senses presence.
* Handshake: the mover cycles "two rounds on `u`, then `4n` rounds on `m`" until it senses
  presence on `m`. The waiter stays on `y` until it has sensed presence in two consecutive
  rounds followed by absence (the mover just moved from `u` to `m`); then it visits the
  neighbours of `y` in port order (out and back) until it senses presence. Presence is
  symmetric, so both sense it in the same round, on adjacent nodes.
* From that round both follow the dart word `word n` from the dart `(node, 0)`, one letter per
  round (`dartAct`), and stop together at its end.

The oracle (`bipOracle`) places any pebbling satisfying the contract `PlaceOk` (for the start
nodes in one of the two orders); `placement_exists` (the shortest-path placement above) shows
there is one on every admitted instance.

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] §2.3 p. 30, the algorithm of Theorem 2.3 (made precise as above) | `bipAlgo`, `bipOracle`, `bipAct`, `tr`, `machine` | DEFINED |
| the placement contract the run needs | `PlaceOk`, `Good` | DEFINED |
| [Das2025Collisionfree] §2.3 p. 30, the shortest-path placement of Theorem 2.3 exists | `placement_exists` | PROVED (hub task 503) |
| the pebbles of the run meet the contract | `pebbles_good` | PROVED |

`placement_exists` (hub task 503): `d` is the distance to the waiter's node in the graph under
the ports; it changes by exactly one along every port because colour parity is distance parity
(`bip_colour_walk`, `bip_dist_step`). Near case `d x = 1`: `nearPeb`; far case: the descending
path `bipPath` with `farPeb`. If the mover's start has degree `1` with port `0` to the waiter,
the other order is taken; both such ends would make the graph one edge, against `n ≥ 3`
(`bip_not_edge`). The two connectivity lemmas of `Assemble/CollisionFreeSpanningTree.lean` are
repeated (`bip_reachable_of_walkEnd`, `bip_connected`) to keep the import closure small.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- The universal dart word for `n` nodes (`DartUXS.exists_dart_uxs`). -/
noncomputable def word : ℕ → List (Option ℕ) := Classical.choose DartUXS.exists_dart_uxs

/-- The universal property of `word`, repackaged from `DartUXS.exists_dart_uxs`: its length is at most `c * (n + 1) ^ q` for constants `c q`, and on every connected graph with ok ports and `g.n` nodes, from any dart `(v, 0)`, some prefix of `word g.n` walks to any node `u`. Used by `BipartiteProtocol` (`BipartiteAlgo.word_spec` for the length bound) and in `BipartiteDart` (the reaching property). -/
theorem word_spec : ∃ c q : ℕ, (∀ n, (word n).length ≤ c * (n + 1) ^ q) ∧
    ∀ g : CFGraph, g.PortsOk → g.Connected → ∀ v u : Fin g.n,
      ∃ k ≤ (word g.n).length, (DartUXS.dartWalk g ((word g.n).take k) (v, 0)).1 = u := by
  obtain ⟨c, q, h1, h2⟩ := Classical.choose_spec DartUXS.exists_dart_uxs
  exact ⟨c, q, h1, h2⟩

/-- The **memory** of an agent. -/
inductive Mem where
  /-- before the first view -/
  | init
  /-- waiter on its start node, with the presence bits of its last two rounds -/
  | wait (p2 p1 : Bool)
  /-- waiter on the neighbour behind port `j` of its start node -/
  | out (j : ℕ)
  /-- waiter back on its start node after probing port `j` -/
  | back (j : ℕ)
  /-- mover on a path node entered by the port `pred`, next probe from port `p` on -/
  | node (pred : Option ℕ) (p : ℕ)
  /-- mover on the neighbour behind port `p` of a path node entered by `pred` -/
  | probe (pred : Option ℕ) (p : ℕ)
  /-- mover on `u`, leaving for `m` by port `q` in this round -/
  | uStay (q : ℕ)
  /-- mover on `m`, after `c` rounds of waiting there -/
  | mWait (c : ℕ)
  /-- mover back on `u` from `m` -/
  | uBack
  /-- following the dart word: next letter `k`, current port `e` (`none`: the entry port) -/
  | dart (k : ℕ) (e : Option ℕ)
  /-- the word is over -/
  | done
  deriving DecidableEq, Repr

/-- One letter of the dart word `wd`: letter `k` from the current port `e` (`none`: the port of
entry). `none` crosses, `some a` turns the port as `DartUXS.dartStep`; after the word, stop. -/
def dartAct (wd : List (Option ℕ)) (k : ℕ) (e : Option ℕ) (v : View) : Mem × CFAction :=
  match wd[k]? with
  | none => (.done, .stop)
  | some none => (.dart (k + 1) none, .move (e.getD (v.entry.getD 0)))
  | some (some a) =>
    (.dart (k + 1) (some ((a + v.deg - e.getD (v.entry.getD 0)) % v.deg)), .stay)

/-- The waiter on its start node: leave by port `0` after presence, presence, absence. -/
def waitStep (p2 p1 : Bool) (v : View) : Mem × CFAction :=
  if p2 = true ∧ p1 = true ∧ v.presence = false then (.out 0, .move 0)
  else (.wait p1 v.presence, .stay)

/-- The next probe port from `p` on, skipping the port of entry. -/
def nextPort (pred : Option ℕ) (p : ℕ) : ℕ := if pred = some p then p + 1 else p

/-- The mover on a path node: probe the next port. -/
def nodeStep (pred : Option ℕ) (p : ℕ) : Mem × CFAction :=
  (.probe pred (nextPort pred p), .move (nextPort pred p))

/-- The **transition** of the machine, for the word `wd` and `n` nodes: the new memory and the
action of the round, from the memory and the view of the round. -/
def tr (wd : List (Option ℕ)) (n : ℕ) : Mem → View → Mem × CFAction
  | .init, v =>
    if v.pebble = 0 then waitStep false false v
    else if v.presence then (.uStay (if v.pebble = 2 then 1 else 0), .stay)
    else nodeStep none 0
  | .wait p2 p1, v => waitStep p2 p1 v
  | .out j, v => if v.presence then dartAct wd 0 (some 0) v else (.back j, .move (v.entry.getD 0))
  | .back j, _ => (.out (j + 1), .move (j + 1))
  | .node pred p, _ => nodeStep pred p
  | .probe pred p, v =>
    if v.pebble ≠ 0 then
      (if v.presence then (.uStay (v.entry.getD 0), .stay) else nodeStep v.entry 0)
    else (.node pred (p + 1), .move (v.entry.getD 0))
  | .uStay q, _ => (.mWait 0, .move q)
  | .mWait c, v =>
    if v.presence then dartAct wd 0 (some 0) v
    else if c + 1 < 4 * n then (.mWait (c + 1), .stay) else (.uBack, .move (v.entry.getD 0))
  | .uBack, v => (.uStay (v.entry.getD 0), .stay)
  | .dart k e, v => dartAct wd k e v
  | .done, _ => (.done, .stop)

/-- The machine folded over a history: the memory after it and the action of its last round. -/
def machine (wd : List (Option ℕ)) (n : ℕ) (h : List View) : Mem × CFAction :=
  h.foldl (fun s v => tr wd n s.1 v) (.init, .stay)

/-- Appending one view to the history applies one transition: `machine wd n (h ++ [v])` is `tr wd n` applied to the memory of `machine wd n h` and `v`. Proved by unfolding the left fold. -/
theorem machine_snoc (wd : List (Option ℕ)) (n : ℕ) (h : List View) (v : View) :
    machine wd n (h ++ [v]) = tr wd n (machine wd n h).1 v := by
  simp [machine, List.foldl_append]

/-- The **rule** of the agents: run the machine on the history, for the `n` the agent is told. -/
noncomputable def bipAct (K : Know) (h : List View) : CFAction :=
  (machine (word (K.bound.getD 0)) (K.bound.getD 0) h).2

/-- **The placement contract**: what the run needs of the pebbles `peb`, with the mover on `x`,
the waiter on `y`, a distance-like function `d` to `y` (zero exactly on `y`, changing by one
along every edge, one exactly next to `y`), and the pebbled path `path` when `d x ≥ 2`. -/
structure PlaceOk (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) (d : Fin g.n → ℕ)
    (path : ℕ → Fin g.n) : Prop where
  le_two : ∀ v, peb v ≤ 2
  peb_y : peb y = 0
  d_zero : ∀ v, d v = 0 ↔ v = y
  d_step : ∀ v p, p < g.deg v → d (g.nbr v p) + 1 = d v ∨ d v + 1 = d (g.nbr v p)
  d_one : ∀ v, d v = 1 → ∃ p, p < g.deg v ∧ g.nbr v p = y
  near : d x = 1 → (peb x = 1 ∨ peb x = 2) ∧ (if peb x = 2 then 1 else 0) < g.deg x ∧
    d (g.nbr x (if peb x = 2 then 1 else 0)) = 2
  far : 2 ≤ d x → path 0 = x ∧ (∀ i, i < d x → d (path i) + i = d x) ∧
    (∀ i, i + 1 < d x → ∃ p, p < g.deg (path i) ∧ g.nbr (path i) p = path (i + 1)) ∧
    (∀ v, peb v ≠ 0 ↔ ∃ i, i < d x ∧ path i = v)

/-- A pebbling meets the contract for the mover on `x` and the waiter on `y`. -/
def Good (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) : Prop :=
  ∃ d path, PlaceOk g peb x y d path

open Classical in
/-- The **oracle**: a pebbling meeting the contract with the first start node as the mover, or
else with the second; no pebble when there is none (it reads the graph, the team and the start
nodes only). -/
noncomputable def bipOracle (w : CFInstance) : Fin w.g.n → ℕ :=
  if hk : 2 ≤ w.k then
    if h : ∃ peb, Good w.g peb (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩) then
      Classical.choose h
    else if h' : ∃ peb, Good w.g peb (w.start ⟨1, by omega⟩) (w.start ⟨0, by omega⟩) then
      Classical.choose h'
    else fun _ => 0
  else fun _ => 0

/-- The **algorithm**: two colours, the oracle `bipOracle`, the rule `bipAct`. -/
noncomputable def bipAlgo : CFAlgo where
  colours := 2
  oracle := bipOracle
  act := bipAct

/-- The axes of the variant (abbreviation). -/
abbrev ax : CFAxes := axes_two_presence_pebbles_bipartite

/-- Every pebble value placed by `bipOracle` is at most `2`: both chosen pebblings satisfy `PlaceOk.le_two`, and the fallback places `0`. This gives the colour bound of `bipAlgo_admissible`. -/
theorem bipOracle_le (w : CFInstance) (v : Fin w.g.n) : bipOracle w v ≤ 2 := by
  classical
  unfold bipOracle
  split_ifs with hk h h'
  · obtain ⟨d, path, hp⟩ := Classical.choose_spec h
    exact hp.le_two v
  · obtain ⟨d, path, hp⟩ := Classical.choose_spec h'
    exact hp.le_two v
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- `bipAlgo` is admissible for the axes `ax`: the oracle uses at most two colours (`bipOracle_le`), and the second admissibility component is vacuous (its hypothesis is a case split that is eliminated by `cases`). Used in `BipartiteProtocol`. -/
theorem bipAlgo_admissible : Admissible ax bipAlgo :=
  ⟨fun w v => bipOracle_le w v, fun h => by cases h⟩

/-! ## Helpers for `placement_exists` (hub task 503) -/

/-- A port walk is a walk of the graph under the ports (as `CFGraph.reachable_of_walkEnd` of
`Assemble/CollisionFreeSpanningTree.lean`, repeated here to keep the import closure small). -/
theorem bip_reachable_of_walkEnd (g : CFGraph) :
    ∀ (ps : List ℕ) (v : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      g.walkEnd v i ps = some (u, j) → g.toSimpleGraph.Reachable v u
  | [], v, i, u, j, h => by
      simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]
  | p :: ps, v, i, u, j, h => by
      simp only [CFGraph.walkEnd] at h
      split_ifs at h with hp
      refine SimpleGraph.Reachable.trans ?_ (bip_reachable_of_walkEnd g ps _ _ u j h)
      by_cases hv : g.nbr v p = v
      · rw [hv]
      · exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm hv, Or.inl ⟨p, hp, rfl⟩⟩)

/-- A connected port graph with a node is connected under the ports (as
`CFGraph.toSimpleGraph_connected`, repeated for the closure). -/
theorem bip_connected (g : CFGraph) (hc : g.Connected) (hn : 0 < g.n) :
    g.toSimpleGraph.Connected := by
  have : Nonempty (Fin g.n) := ⟨⟨0, hn⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
  obtain ⟨ps, h⟩ := hc u v
  unfold CFGraph.endNode at h
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact bip_reachable_of_walkEnd g ps u 0 x j hx

/-- Two adjacent nodes under the ports are joined by a port of the first. -/
theorem bip_port_of_adj (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n}
    (h : g.toSimpleGraph.Adj u v) : ∃ p, p < g.deg u ∧ g.nbr u p = v := by
  rw [CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | ⟨q, hq, hqu⟩
  · exact h'
  · obtain ⟨h1, h2, -⟩ := hp.1 v q hq
    subst hqu
    exact ⟨g.back v q, h1, h2⟩

/-- A port leads to an adjacent node. -/
theorem bip_adj_of_port (g : CFGraph) (hp : g.PortsOk) {v : Fin g.n} {p : ℕ}
    (h : p < g.deg v) : g.toSimpleGraph.Adj v (g.nbr v p) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm (hp.2.1 v p h), Or.inl ⟨p, h, rfl⟩⟩

/-- Adjacent nodes have different colours under a proper 2-colouring. -/
theorem bip_colour_ne (g : CFGraph) (c : Fin g.n → Bool)
    (hc : ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v) {u v : Fin g.n}
    (h : g.toSimpleGraph.Adj u v) : c u ≠ c v := by
  rw [CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (hc u p hp).symm
  · exact hc v p hp

/-- The colours of the ends of a walk agree exactly when the walk has even length. -/
theorem bip_colour_walk (g : CFGraph) (c : Fin g.n → Bool)
    (hc : ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v) {u v : Fin g.n}
    (q : g.toSimpleGraph.Walk u v) : (c u = c v ↔ q.length % 2 = 0) := by
  induction q with
  | nil => simp
  | @cons a b e h q ih =>
    have key : ∀ s t r : Bool, s ≠ t → ((t = r) ↔ ¬ (s = r)) := by decide
    have k := key (c a) (c b) (c e) (bip_colour_ne g c hc h)
    rw [SimpleGraph.Walk.length_cons]
    constructor
    · intro hu
      have : ¬ (q.length % 2 = 0) := fun h0 => (k.1 (ih.2 h0)) hu
      omega
    · intro h1
      by_contra hu
      have := ih.1 (k.2 hu)
      omega

/-- The distance drops by at most one along an edge. -/
theorem bip_dist_adj (g : CFGraph) (hG : g.toSimpleGraph.Connected) {u v : Fin g.n}
    (h : g.toSimpleGraph.Adj u v) (y : Fin g.n) :
    g.toSimpleGraph.dist u y ≤ g.toSimpleGraph.dist v y + 1 := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v y
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h q)
  rw [SimpleGraph.Walk.length_cons] at this
  omega

/-- On a bipartite graph, the distance to `y` changes by exactly one along every port. -/
theorem bip_dist_step (g : CFGraph) (hp : g.PortsOk) (c : Fin g.n → Bool)
    (hc : ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v) (hG : g.toSimpleGraph.Connected)
    (y v : Fin g.n) (p : ℕ) (hpd : p < g.deg v) :
    g.toSimpleGraph.dist (g.nbr v p) y + 1 = g.toSimpleGraph.dist v y ∨
      g.toSimpleGraph.dist v y + 1 = g.toSimpleGraph.dist (g.nbr v p) y := by
  have hadj := bip_adj_of_port g hp hpd
  have h1 := bip_dist_adj g hG hadj y
  have h2 := bip_dist_adj g hG hadj.symm y
  obtain ⟨q1, hq1⟩ := hG.exists_walk_length_eq_dist v y
  obtain ⟨q2, hq2⟩ := hG.exists_walk_length_eq_dist (g.nbr v p) y
  have e1 := bip_colour_walk g c hc q1
  have e2 := bip_colour_walk g c hc q2
  have hne := bip_colour_ne g c hc hadj
  rw [hq1] at e1
  rw [hq2] at e2
  have hne' : g.toSimpleGraph.dist v y ≠ g.toSimpleGraph.dist (g.nbr v p) y := by
    intro heq
    rw [heq] at e1
    have key : ∀ s t r : Bool, ((s = r) ↔ (t = r)) → s = t := by decide
    exact hne (key _ _ _ (e1.trans e2.symm))
  omega

/-- A node at positive distance from `y` has a port to a node one step closer. -/
theorem bip_exists_down (g : CFGraph) (hp : g.PortsOk) (c : Fin g.n → Bool)
    (hc : ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v) (hG : g.toSimpleGraph.Connected)
    (y v : Fin g.n) (hv : 1 ≤ g.toSimpleGraph.dist v y) :
    ∃ p, p < g.deg v ∧ g.toSimpleGraph.dist (g.nbr v p) y + 1 = g.toSimpleGraph.dist v y := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v y
  cases q with
  | nil => simp at hv
  | cons h q' =>
    obtain ⟨p, hpd, rfl⟩ := bip_port_of_adj g hp h
    refine ⟨p, hpd, ?_⟩
    have h1 := SimpleGraph.dist_le q'
    rw [SimpleGraph.Walk.length_cons] at hq
    rcases bip_dist_step g hp c hc hG y v p hpd with h2 | h2 <;> omega

/-- A neighbour behind a port of a degree-`1` node is the one behind port `0`. -/
theorem bip_nbr_of_deg_one (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n}
    (h : g.toSimpleGraph.Adj u v) (hd : g.deg u = 1) : v = g.nbr u 0 := by
  obtain ⟨p, hpd, rfl⟩ := bip_port_of_adj g hp h
  have : p = 0 := by omega
  rw [this]

/-- Two nodes of degree `1` joined by their ports `0` make up the whole connected graph, which
is impossible with at least three nodes. -/
theorem bip_not_edge (g : CFGraph) (hp : g.PortsOk) (hG : g.toSimpleGraph.Connected)
    (hn : 3 ≤ g.n) (a b : Fin g.n) (ha : g.deg a = 1 ∧ g.nbr a 0 = b)
    (hb : g.deg b = 1 ∧ g.nbr b 0 = a) : False := by
  have closed : ∀ {u v : Fin g.n} (q : g.toSimpleGraph.Walk u v),
      (u = a ∨ u = b) → (v = a ∨ v = b) := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h q ih =>
      intro hu
      apply ih
      rcases hu with rfl | rfl
      · right
        rw [bip_nbr_of_deg_one g hp h ha.1, ha.2]
      · left
        rw [bip_nbr_of_deg_one g hp h hb.1, hb.2]
  have hall : ∀ z, z = a ∨ z = b := fun z => by
    obtain ⟨q⟩ := hG.preconnected a z
    exact closed q (Or.inl rfl)
  have hsub : (Finset.univ : Finset (Fin g.n)) ⊆ {a, b} := by
    intro z _
    rcases hall z with rfl | rfl <;> simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le a ({b} : Finset (Fin g.n))
  rw [Finset.card_singleton] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The pebbling of the near case: `b` on `x`, nothing elsewhere. -/
def nearPeb (g : CFGraph) (x : Fin g.n) (b : ℕ) (v : Fin g.n) : ℕ := if v = x then b else 0

/-- The near-case pebbling puts `b` on `x`. -/
theorem nearPeb_x (g : CFGraph) (x : Fin g.n) (b : ℕ) : nearPeb g x b x = b := ite_eq_left rfl

/-- The near-case pebbling puts no pebble on any node other than `x`. -/
theorem nearPeb_ne (g : CFGraph) (x : Fin g.n) (b : ℕ) {v : Fin g.n} (h : v ≠ x) :
    nearPeb g x b v = 0 := ite_eq_right h

open Classical in
/-- One step towards `y`: the neighbour behind a port that decreases `d`, if any. -/
noncomputable def bipNext (g : CFGraph) (d : Fin g.n → ℕ) (v : Fin g.n) : Fin g.n :=
  if h : ∃ p, p < g.deg v ∧ d (g.nbr v p) + 1 = d v then g.nbr v (Classical.choose h) else v

/-- The descending path from `x`. -/
noncomputable def bipPath (g : CFGraph) (d : Fin g.n → ℕ) (x : Fin g.n) : ℕ → Fin g.n
  | 0 => x
  | i + 1 => bipNext g d (bipPath g d x i)

open Classical in
/-- The pebbling of the far case: `1` on the first `d x` nodes of the descending path. -/
noncomputable def farPeb (g : CFGraph) (d : Fin g.n → ℕ) (x : Fin g.n) (v : Fin g.n) : ℕ :=
  if ∃ i, i < d x ∧ bipPath g d x i = v then 1 else 0

/-- If some port of `v` leads to a node with smaller `d` (by one), then `bipNext g d v` is the node behind such a port, and its `d` is one smaller than `d v`. -/
theorem bipNext_spec (g : CFGraph) (d : Fin g.n → ℕ) (v : Fin g.n)
    (h : ∃ p, p < g.deg v ∧ d (g.nbr v p) + 1 = d v) :
    ∃ p, p < g.deg v ∧ g.nbr v p = bipNext g d v ∧ d (bipNext g d v) + 1 = d v := by
  unfold bipNext
  rw [dite_eq_left h]
  exact ⟨_, (Classical.choose_spec h).1, rfl, (Classical.choose_spec h).2⟩

/-- If every node with `d ≥ 1` has a port to a node with `d` one smaller (`hdown`), then along the descending path `bipPath g d x`, `d` of the `i`-th node plus `i` equals `d x`, for all `i ≤ d x`. Proved by induction using `bipNext_spec`. -/
theorem bipPath_dist (g : CFGraph) (d : Fin g.n → ℕ) (x : Fin g.n)
    (hdown : ∀ v, 1 ≤ d v → ∃ p, p < g.deg v ∧ d (g.nbr v p) + 1 = d v) :
    ∀ i, i ≤ d x → d (bipPath g d x i) + i = d x
  | 0, _ => by simp [bipPath]
  | i + 1, hi => by
    have ih := bipPath_dist g d x hdown i (by omega)
    obtain ⟨p, -, -, h⟩ := bipNext_spec g d (bipPath g d x i) (hdown _ (by omega))
    show d (bipNext g d (bipPath g d x i)) + (i + 1) = d x
    omega

/-- The placement for a mover on `x` and a waiter on `y`, from any distance-like `d`. -/
theorem bip_good_of (g : CFGraph) (hp : g.PortsOk) (x y : Fin g.n) (hxy : x ≠ y)
    (hnot : ¬ (g.deg x = 1 ∧ g.nbr x 0 = y)) (d : Fin g.n → ℕ)
    (d_zero : ∀ v, d v = 0 ↔ v = y)
    (d_step : ∀ v p, p < g.deg v → d (g.nbr v p) + 1 = d v ∨ d v + 1 = d (g.nbr v p))
    (d_one : ∀ v, d v = 1 → ∃ p, p < g.deg v ∧ g.nbr v p = y)
    (hdown : ∀ v, 1 ≤ d v → ∃ p, p < g.deg v ∧ d (g.nbr v p) + 1 = d v) :
    ∃ peb, Good g peb x y := by
  unfold Good
  have hx1 : d x ≠ 0 := fun h => hxy ((d_zero x).1 h)
  have hm : d x = 1 → ∀ q, q < g.deg x → g.nbr x q ≠ y → d (g.nbr x q) = 2 := by
    intro h1 q hq hne
    rcases d_step x q hq with h | h
    · exact absurd ((d_zero _).1 (by omega)) hne
    · omega
  by_cases hnear : d x = 1
  · obtain ⟨p0, hp0, -⟩ := d_one x hnear
    by_cases h0 : g.nbr x 0 = y
    · have hdeg : 1 < g.deg x := by
        have : g.deg x ≠ 1 := fun h => hnot ⟨h, h0⟩
        omega
      have hne1 : g.nbr x 1 ≠ y := by
        intro h1
        have := hp.2.2 x 0 1 (by omega) hdeg (h0.trans h1.symm)
        omega
      refine ⟨nearPeb g x 2, d, fun _ => x, ?_, ?_, d_zero, d_step, d_one, ?_, ?_⟩
      · intro v
        unfold nearPeb
        split_ifs <;> omega
      · exact nearPeb_ne g x 2 (Ne.symm hxy)
      · intro _
        rw [nearPeb_x, ite_eq_left rfl]
        exact ⟨Or.inr rfl, hdeg, hm hnear 1 hdeg hne1⟩
      · intro h
        exact absurd hnear (by omega)
    · refine ⟨nearPeb g x 1, d, fun _ => x, ?_, ?_, d_zero, d_step, d_one, ?_, ?_⟩
      · intro v
        unfold nearPeb
        split_ifs <;> omega
      · exact nearPeb_ne g x 1 (Ne.symm hxy)
      · intro _
        rw [nearPeb_x, ite_eq_right (show (1 : ℕ) ≠ 2 by decide)]
        exact ⟨Or.inl rfl, by omega, hm hnear 0 (by omega) h0⟩
      · intro h
        exact absurd hnear (by omega)
  · have hdist := bipPath_dist g d x hdown
    refine ⟨farPeb g d x, d, bipPath g d x, ?_, ?_, d_zero, d_step, d_one, ?_, ?_⟩
    · intro v
      unfold farPeb
      split_ifs <;> omega
    · unfold farPeb
      apply ite_eq_right
      rintro ⟨i, hi, hpi⟩
      have h1 := hdist i hi.le
      rw [hpi, (d_zero y).2 rfl] at h1
      omega
    · intro h
      exact absurd h hnear
    · intro _
      refine ⟨rfl, fun i hi => hdist i hi.le, fun i hi => ?_, fun v => ?_⟩
      · have h1 := hdist i (by omega)
        obtain ⟨p, hpd, heq, -⟩ :=
          bipNext_spec g d (bipPath g d x i) (hdown _ (by omega))
        exact ⟨p, hpd, heq⟩
      · unfold farPeb
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
        · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- The placement with `d` the distance to `y` in the graph under the ports. -/
theorem bip_good (g : CFGraph) (hp : g.PortsOk) (c : Fin g.n → Bool)
    (hc : ∀ v p, p < g.deg v → c (g.nbr v p) ≠ c v) (hG : g.toSimpleGraph.Connected)
    (x y : Fin g.n) (hxy : x ≠ y) (hnot : ¬ (g.deg x = 1 ∧ g.nbr x 0 = y)) :
    ∃ peb, Good g peb x y :=
  bip_good_of g hp x y hxy hnot (fun v => g.toSimpleGraph.dist v y)
    (fun _ => hG.dist_eq_zero_iff)
    (fun v p hpd => bip_dist_step g hp c hc hG y v p hpd)
    (fun _ hv => bip_port_of_adj g hp (SimpleGraph.dist_eq_one_iff_adj.1 hv))
    (fun v hv => bip_exists_down g hp c hc hG y v hv)

/-- **The shortest-path placement exists** on every admitted instance, with one of the two
start nodes as the mover (the first unless the two are adjacent and the first has degree `1`). -/
theorem placement_exists (w : CFInstance) (hw : WellFormed ax w) (hk : 2 ≤ w.k) :
    (∃ peb, Good w.g peb (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)) ∨
      (∃ peb, Good w.g peb (w.start ⟨1, by omega⟩) (w.start ⟨0, by omega⟩)) := by
  classical
  have hp : w.g.PortsOk := hw.1
  have hteam : w.k = 2 ∧ 3 ≤ w.g.n := hw.2.2.2.1
  obtain ⟨c, hc⟩ : ∃ c : Fin w.g.n → Bool, ∀ v p, p < w.g.deg v → c (w.g.nbr v p) ≠ c v :=
    hw.2.2.2.2.2.2
  have hG : w.g.toSimpleGraph.Connected := bip_connected w.g hw.2.1 (by omega)
  have hab : w.start ⟨0, by omega⟩ ≠ w.start ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val (hw.2.2.1 h)
    simp at this
  by_cases h1 : w.g.deg (w.start ⟨0, by omega⟩) = 1 ∧
      w.g.nbr (w.start ⟨0, by omega⟩) 0 = w.start ⟨1, by omega⟩
  · by_cases h2 : w.g.deg (w.start ⟨1, by omega⟩) = 1 ∧
        w.g.nbr (w.start ⟨1, by omega⟩) 0 = w.start ⟨0, by omega⟩
    · exact (bip_not_edge w.g hp hG hteam.2 _ _ h1 h2).elim
    · exact Or.inr (bip_good w.g hp c hc hG _ _ hab.symm h2)
  · exact Or.inl (bip_good w.g hp c hc hG _ _ hab h1)

/-- The pebbles of the run meet the contract, for some mover `a` and waiter `b`. -/
theorem pebbles_good (w : CFInstance) (hw : WellFormed ax w) :
    ∃ a b : Fin w.k, a ≠ b ∧ Good w.g (pebbles bipAlgo w) (w.start a) (w.start b) := by
  classical
  have hk : 2 ≤ w.k := by
    have := hw.2.2.2.1
    simp only [ax, axes_two_presence_pebbles_bipartite, TeamOk] at this
    omega
  have hpeb : pebbles bipAlgo w = bipOracle w := rfl
  rw [hpeb]
  have hne : (⟨0, by omega⟩ : Fin w.k) ≠ ⟨1, by omega⟩ := by simp
  rcases placement_exists w hw hk with h | h
  · refine ⟨_, _, hne, ?_⟩
    have e : bipOracle w = Classical.choose h := by
      unfold bipOracle; simp only [hk, h, ↓reduceDIte]
    rw [e]; exact Classical.choose_spec h
  · by_cases h0 : ∃ peb, Good w.g peb (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)
    · refine ⟨_, _, hne, ?_⟩
      have e : bipOracle w = Classical.choose h0 := by
        unfold bipOracle; simp only [hk, h0, ↓reduceDIte]
      rw [e]; exact Classical.choose_spec h0
    · refine ⟨_, _, hne.symm, ?_⟩
      have e : bipOracle w = Classical.choose h := by
        unfold bipOracle; simp only [hk, h0, h, ↓reduceDIte]
      rw [e]; exact Classical.choose_spec h

/-- Agent `i` is **synchronised** in round `t`: awake, not stopped, and its machine, after the
view of round `t`, plays the first letter of the dart word from the port `0`. -/
def Synced (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  w.wake i ≤ t ∧ (run ax bipAlgo w t i).stopped = false ∧
    machine (word w.g.n) w.g.n ((run ax bipAlgo w t i).hist ++
      [viewAt ax bipAlgo w (pos ax bipAlgo w t) i (run ax bipAlgo w t i).entry]) =
    dartAct (word w.g.n) 0 (some 0)
      (viewAt ax bipAlgo w (pos ax bipAlgo w t) i (run ax bipAlgo w t i).entry)

end MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo
