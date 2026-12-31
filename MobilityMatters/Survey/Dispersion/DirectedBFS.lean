module

public import MobilityMatters.Common.ClogBounds
public import MobilityMatters.Assemble.DirectedAgents
public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop
public import MobilityMatters.Formalization.Claims.Dispersion.DirectedHop
public import MobilityMatters.Assemble.GraphAgents.DirectedInView
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop

@[expose] public section

/-!
# Dispersion on directed graphs with 1-hop views: a BFS by reading, `O(kD)` rounds

Source: [Italiano2022Directed], Section 6 (Algorithm 3, Lemma 17, Theorem 8) and Theorem 1(c),
over the directed engine `Assemble/DirectedAgents.lean` with the 1-hop view
(`model_directed_hop`).

## The view of the engine and the source's algorithm

In the engine an agent reads the agents on the heads of its out-ports (`DView.hop`): their labels
and registers.  It reads nothing of its in-neighbours, and a node has no in-ports.  The source's
1-hop model is wider: robots on neighbouring nodes observe each other's memory, in both
directions of an arc (§2: "a robot can communicate to another robot, if they are located in
neighboring nodes"; "robots positioned at `v_i`'s neighbor nodes can observe the memory of
`r_i`"), and Algorithm 3 uses both directions (line 6: `Broadcast` to the out-going neighbours;
lines 15, 18: `Request` back).  The source's Stage 1 (a source node pushes a `Broadcast` to its
out-neighbours, and every node remembers "the neighbour the `Broadcast` came from") is therefore
**not expressible in the engine**: the missing capability is that an agent reads the agents on
its **in-neighbours** (equivalently, the delivery of a message from an agent to the agents on
its out-neighbours).  This is proved, not only observed: `round_blind` (for every program, the
round of an agent depends only on the agents on its node and on the heads of its out-ports) and
`broadcast_not_delivered` (the directed cycle on four nodes, three agents: a configuration with a
source node and one without give the agent on the request node the same register and node after
the round, whatever the program).  **Items 1 to 3 of the task (the source's program) are thus
not delivered; what follows is a different program for the same row.**  (This concerns the
out-view engine `composeDirected` that `model_directed_hop` uses today.  The in-view engine of
hub task 1176, `composeDirectedInView`, adds the agents on occupied in-neighbours to the view;
there Stage 1 is expressible (`InView.broadcast_delivered`), and the row is proved there too, by
the same program lifted: `bfs_claim_inView`.)

The matching between source nodes (two agents or more) and request nodes (an empty out-neighbour)
that the three stages build is obtained here from the request side, by reading alone, which is
the direction the engine offers:

* the agent that **holds** a node (its settled agent; on a node without one, the agent of largest
  label, which settles) never moves, and keeps an **estimate** of the distance from its node to
  the nearest empty node: one more than the least estimate it reads on its out-ports, an empty
  out-neighbour counting `0` (this is the source's `Request`, travelling against the arcs);
* every other agent leaves by the first out-port of least estimate (the source's Stage 3: the
  agents of a source node follow the path to the request node);
* a settled agent also keeps the largest label it heard of, `M`, and drops an estimate larger than
  `M + 1`: an estimate that is right is at most the number of settled agents on a shortest path,
  so this loses nothing, and it keeps the register bounded for ever (without it the estimates
  would grow without bound once every node is occupied).

The register is `O(log k)` bits, less than the source's `O(k log (k + Δ_out))` (the source keeps a
parent per BFS tree); the row asks for the source's bound, which is what is stated.

## Correspondence

| Source ([Italiano2022Directed]) | Lean | Status |
|---|---|---|
| Alg. 3 l. 1-2, 4-5, 8-9: an agent alone settles; on a node without a settled agent the agent of largest label settles | `bfsStep`, `st_round_iff`, `inv_round` | PROVED |
| Alg. 3 l. 7-10, Case 1: a request node sends its unsettled agents to its empty out-neighbours | `bfsStep`, `walk_step` | PROVED, with all of them sent to the first empty out-neighbour (the source divides them almost equally) |
| Stage 1, Alg. 3 l. 3-6, 11-13: `Broadcast` from a source node along the out-arcs | `round_blind`, `broadcast_not_delivered` | NOT FORMALISED, and PROVED not expressible in the engine's view (see above); replaced by the estimates |
| Stage 2, Alg. 3 l. 14-18: `Request` back to the source node | `newE`, `truth_run`, `upper_run` | PROVED for the estimates: after `j` rounds without a new occupied node, every estimate `≤ j` is the length of a walk to an empty node, and every node at distance `≤ j` has an estimate at most its distance |
| Stage 3, Alg. 3 l. 19-20: the agents follow the path to the request node | `walk_step`, `walk` | PROVED |
| Lemma 17: a request node is matched with a source node in `3D + 1` rounds | `progress` | PROVED for this program, with `2D + 1`: while two agents share a node, a new node is occupied within `2D + 1` rounds |
| Theorem 8: dispersion in `O(kD)` rounds | `bfs_dispersed`, `bfs_time` | PROVED: dispersed from round `(k − 1)(2D + 1) ≤ 4kD + 4` |
| Theorem 1(c), memory `O(k log (k + Δ_out))` | `bfs_bits_le`, `bfs_bits_row` | PROVED: `≤ 6 log₂ k + 8` bits, the identifier included |
| Row `Italiano2022Directed_directed_hop_0` | `obligation_Italiano2022Directed_directed_hop_0_bfs` | PROVED, exactly as generated, over the current model (out-view `composeDirected`) and, by its first branch, over the in-view model of the #1176 2b (pattern of #3099: `first \| in-view \| out-view`) |
| (in-view engine, `Assemble/GraphAgents/DirectedInView.lean`) the same program, lifted (`InView.lift`: it ignores its in-neighbours); the row's claim over `composeDirectedInView` | `bfs_inView_dispersed`, `bfs_inView_time`, `bfs_inView_bits`, `bfs_inView_solves`, `bfs_claim_inView` | PROVED (checked now against `composeDirectedInView`, not only after the 2b) |
| Alg. 3 itself in the in-view engine (Stage 1 becomes expressible there: `InView.broadcast_delivered`) | none | NOT FORMALISED: the row is closed by the estimate program in both engines |
| Theorem 9 and the crash part of Theorem 1(c) | none | NOT STATED: the variant is fault-free (`f = 0`) |

No error of the source is claimed.  What is proved is the row; the program is a variant of the
source's algorithm, not the algorithm itself, for the reason above.  The register being `O(log k)`
bits is a fact about this engine's view (an agent reads the whole register of the agents on its
out-neighbours in every round); it is not claimed to answer the survey's open question on the
memory of a BFS-based algorithm.

`clog_add_sq_le` is the shared lemma of `Common/ClogBounds.lean` (hub task 684); `DirectedRows.lean`,
another row's proof file, uses the same lemma and is not imported here.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedBFS

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents

/-! ## The program -/

/-- The register of a settled agent: the largest label it heard of, `M`, and its estimate `e` of
the distance from its node to the nearest empty node (`0`: no estimate). -/
def enc (M e : ℕ) : ℕ := Nat.pair M e + 1

/-- The largest label an agent heard of (`0` for an unsettled agent). -/
def gM (x : ℕ × ℕ) : ℕ := (Nat.unpair (x.2 - 1)).1

/-- The estimate of an agent (`0`: none). -/
def gE (x : ℕ × ℕ) : ℕ := (Nat.unpair (x.2 - 1)).2

theorem gM_enc (l M e : ℕ) : gM (l, enc M e) = M := by simp [gM, enc]

theorem gE_enc (l M e : ℕ) : gE (l, enc M e) = e := by simp [gE, enc]

theorem enc_pos (M e : ℕ) : 1 ≤ enc M e := Nat.le_add_left 1 _

/-- **What a node advertises** to the agents that read it: `0` when it is empty, the estimate of
its settled agent when that agent has one. -/
def Est (s : Multiset (ℕ × ℕ)) (d : ℕ) : Prop :=
  (s = 0 ∧ d = 0) ∨ ∃ x ∈ s, 1 ≤ x.2 ∧ 1 ≤ d ∧ gE x = d

open Classical in
/-- The least distance advertised on the out-ports. -/
noncomputable def minEst (hop : List (Multiset (ℕ × ℕ))) : Option ℕ :=
  if h : ∃ d, ∃ s ∈ hop, Est s d then some (Nat.find h) else none

open Classical in
/-- The first out-port that advertises the least distance. -/
noncomputable def bestPort (hop : List (Multiset (ℕ × ℕ))) : Option ℕ :=
  match minEst hop with
  | none => none
  | some m => if h : ∃ p, ∃ s, hop[p]? = some s ∧ Est s m then some (Nat.find h) else none

theorem minEst_spec {hop : List (Multiset (ℕ × ℕ))} {m : ℕ} (h : minEst hop = some m) :
    (∃ s ∈ hop, Est s m) ∧ ∀ s ∈ hop, ∀ d, Est s d → m ≤ d := by
  classical
  unfold minEst at h
  split_ifs at h with hex
  cases h
  exact ⟨Nat.find_spec hex, fun s hs d hd => Nat.find_min' hex ⟨s, hs, hd⟩⟩

theorem minEst_le {hop : List (Multiset (ℕ × ℕ))} {s : Multiset (ℕ × ℕ)} {d : ℕ}
    (hs : s ∈ hop) (hd : Est s d) : ∃ m, minEst hop = some m ∧ m ≤ d := by
  classical
  have hex : ∃ d, ∃ s ∈ hop, Est s d := ⟨d, s, hs, hd⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex ⟨s, hs, hd⟩⟩
  unfold minEst
  split_ifs
  rfl

theorem bestPort_spec {hop : List (Multiset (ℕ × ℕ))} {p : ℕ} (h : bestPort hop = some p) :
    ∃ m s, minEst hop = some m ∧ hop[p]? = some s ∧ Est s m := by
  classical
  unfold bestPort at h
  split at h
  · cases h
  · rename_i m hm
    split_ifs at h with hex
    cases h
    obtain ⟨s, h1, h2⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex
    exact ⟨m, s, hm, h1, h2⟩

theorem bestPort_isSome {hop : List (Multiset (ℕ × ℕ))} {m : ℕ} (h : minEst hop = some m) :
    ∃ p, bestPort hop = some p := by
  classical
  obtain ⟨⟨s, hs, hd⟩, -⟩ := minEst_spec h
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hs
  have hex : ∃ p, ∃ s, hop[p]? = some s ∧ Est s m := ⟨p, s, hp, hd⟩
  refine ⟨@Nat.find _ (fun _ => Classical.propDecidable _) hex, ?_⟩
  unfold bestPort
  split
  · rename_i hn
    rw [h] at hn
    cases hn
  · rename_i m' hm'
    obtain rfl : m = m' := Option.some.inj (h.symm.trans hm')
    split_ifs
    rfl

/-- The largest entry of a list. -/
def lsup (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lsup {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lsup l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lsup_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : lsup l ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    exact max_le (h b (List.mem_cons.2 (Or.inl rfl)))
      (ih fun a ha => h a (List.mem_cons.2 (Or.inr ha)))

/-- The largest label heard of by the agents on the out-neighbours. -/
def hopM (hop : List (Multiset (ℕ × ℕ))) : ℕ := lsup (hop.map fun s => (s.map gM).sup)

theorem gM_le_hopM {hop : List (Multiset (ℕ × ℕ))} {s : Multiset (ℕ × ℕ)} {x : ℕ × ℕ}
    (hs : s ∈ hop) (hx : x ∈ s) : gM x ≤ hopM hop :=
  le_trans (Multiset.le_sup (Multiset.mem_map.2 ⟨x, hx, rfl⟩))
    (le_lsup (List.mem_map.2 ⟨s, hs, rfl⟩))

theorem hopM_le {hop : List (Multiset (ℕ × ℕ))} {B : ℕ}
    (h : ∀ s ∈ hop, ∀ x ∈ s, gM x ≤ B) : hopM hop ≤ B := by
  refine lsup_le fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  refine Multiset.sup_le.2 fun b hb => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
  exact h s hs x hx

/-- The new largest label of a settled agent. -/
def newM (v : DView) : ℕ := max v.label (hopM v.hop)

/-- The new estimate of a settled agent: one more than the least distance advertised on its
out-ports, when that is at most `newM v + 1`. -/
noncomputable def newE (v : DView) : ℕ :=
  match minEst v.hop with
  | some m => if m ≤ newM v then m + 1 else 0
  | none => 0

theorem newE_le (v : DView) : newE v ≤ newM v + 1 := by
  unfold newE
  split
  · split_ifs
    all_goals omega
  · exact Nat.zero_le _

theorem newE_eq {v : DView} {m : ℕ} (h1 : minEst v.hop = some m) (h2 : m ≤ newM v) :
    newE v = m + 1 := by
  unfold newE
  rw [h1]
  exact ite_eq_left h2

theorem est_of_newE {v : DView} {e : ℕ} (h : newE v = e + 1) : ∃ s ∈ v.hop, Est s e := by
  unfold newE at h
  split at h
  all_goals first
    | omega
    | (rename_i m hm
       split_ifs at h with hle
       all_goals first
         | omega
         | (obtain rfl : m = e := by omega
            exact (minEst_spec hm).1))

/-- The register of the agent that holds its node. -/
noncomputable def anchorMem (v : DView) : ℕ := enc (newM v) (newE v)

open Classical in
/-- **The step.**  The agent that holds its node (the settled agent; on a node without one, the
agent of largest label) stays, settled, and refreshes its register.  Every other agent leaves by
the first out-port of least advertised distance, and stays when no out-port advertises one. -/
noncomputable def bfsStep (v : DView) : ℕ × Option ℕ :=
  if 1 ≤ v.own ∨ ∀ x ∈ v.others, x.2 = 0 ∧ x.1 < v.label then (anchorMem v, none)
  else (0, bestPort v.hop)

/-- **The program.** -/
noncomputable def bfsProg : DProgram := ⟨0, bfsStep⟩

/-! ## Distances to the nearest empty node -/

section near

variable {n : ℕ} (G : DiGraph n) (O : Fin n → Prop)

/-- A walk of `d` arcs from `v` ends outside `O`. -/
def Near : ℕ → Fin n → Prop
  | 0, v => ¬ O v
  | d + 1, v => ∃ p : Fin (G.deg v), Near d (G.head v p)

theorem near_zero {v : Fin n} : Near G O 0 v ↔ ¬ O v := Iff.rfl

theorem near_succ {d : ℕ} {v : Fin n} :
    Near G O (d + 1) v ↔ ∃ p : Fin (G.deg v), Near G O d (G.head v p) := Iff.rfl

/-- `e` is the distance from `v` to the nearest node outside `O`. -/
def IsDist (v : Fin n) (e : ℕ) : Prop := Near G O e v ∧ ∀ d, Near G O d v → e ≤ d

theorem exists_isDist {v : Fin n} {d : ℕ} (h : Near G O d v) : ∃ e, e ≤ d ∧ IsDist G O v e := by
  classical
  have hex : ∃ d, Near G O d v := ⟨d, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex,
    fun d' hd' => Nat.find_min' hex hd'⟩

theorem isDist_unique {v : Fin n} {e e' : ℕ} (h : IsDist G O v e) (h' : IsDist G O v e') :
    e = e' :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

theorem isDist_pos {v : Fin n} {e : ℕ} (h : IsDist G O v e) (hv : O v) : 1 ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | h0
  · exact absurd hv ((near_zero G O).1 h.1)
  · exact h0

theorem isDist_succ {v : Fin n} {e : ℕ} (h : IsDist G O v (e + 1)) :
    ∃ p : Fin (G.deg v), IsDist G O (G.head v p) e := by
  obtain ⟨p, hp⟩ := (near_succ G O).1 h.1
  refine ⟨p, hp, fun d hd => ?_⟩
  have := h.2 (d + 1) ((near_succ G O).2 ⟨p, hd⟩)
  omega

theorem near_of_reachIn {d : ℕ} {v u : Fin n} (h : G.ReachIn d v u) (hu : ¬ O u) :
    Near G O d v := by
  induction h with
  | refl v => exact (near_zero G O).2 hu
  | step d v p u _ ih => exact (near_succ G O).2 ⟨p, ih hu⟩

theorem exists_reachIn {v u : Fin n} (h : G.Reach v u) : ∃ d, G.ReachIn d v u := by
  induction h with
  | refl v => exact ⟨0, .refl v⟩
  | step v p u _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, .step d v p u hd⟩

theorem reachIn_dist {v u : Fin n} (h : G.Reach v u) : G.ReachIn (G.dist v u) v u := by
  classical
  have hex := exists_reachIn G h
  unfold DiGraph.dist
  split_ifs
  exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex

theorem dist_le_diameter (v u : Fin n) : G.dist v u ≤ G.diameter := by
  unfold DiGraph.diameter
  exact le_trans (Finset.le_sup (f := fun u => G.dist v u) (Finset.mem_univ u))
    (Finset.le_sup (f := fun v => Finset.univ.sup fun u => G.dist v u) (Finset.mem_univ v))

theorem reachIn_zero {v u : Fin n} (h : G.ReachIn 0 v u) : v = u := by
  cases h
  rfl

/-- With two nodes the diameter is at least `1`. -/
theorem diameter_pos (hsc : G.StronglyConnected) (hn : 2 ≤ n) : 1 ≤ G.diameter := by
  obtain ⟨v, u, hvu⟩ : ∃ v u : Fin n, v ≠ u :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩
  by_contra hD
  have h := reachIn_dist G (hsc v u)
  have h0 : G.dist v u = 0 := by
    have := dist_le_diameter G v u
    omega
  rw [h0] at h
  exact hvu (reachIn_zero G h)

theorem moveBy_some (v : Fin n) (p : ℕ) (hp : p < G.deg v) :
    moveBy G v (some p) = G.head v ⟨p, hp⟩ := by
  simp [moveBy, hp]

end near

/-! ## One round -/

section round

variable {w : DInstance}

/-- Agent `i` is settled in `c`. -/
def St (c : DConf w) (i : Fin w.team) : Prop := 1 ≤ (c i).2

/-- Agent `i` holds its node in `c`: it is settled, or no agent of its node is settled and its
label is the largest there. -/
def Anc (c : DConf w) (i : Fin w.team) : Prop :=
  St c i ∨ ∀ j, j ≠ i → (c j).1 = (c i).1 → (c j).2 = 0 ∧ w.labels j < w.labels i

/-- At most one settled agent on a node. -/
def Inv (c : DConf w) : Prop := ∀ i j, St c i → St c j → (c i).1 = (c j).1 → i = j

/-- A node is occupied in `c`. -/
def Occ (c : DConf w) (v : Fin w.n) : Prop := ∃ i, (c i).1 = v

/-- The settled agent of `x` has the estimate `e`. -/
def SE (c : DConf w) (x : Fin w.n) (e : ℕ) : Prop :=
  ∃ i, (c i).1 = x ∧ St c i ∧ gE (w.labels i, (c i).2) = e

/-- The settled agent of `x` heard of the label of the settled agent of `y`. -/
def Kn (c : DConf w) (x y : Fin w.n) : Prop :=
  ∃ iy ix, (c iy).1 = y ∧ St c iy ∧ (c ix).1 = x ∧ St c ix ∧
    w.labels iy ≤ gM (w.labels ix, (c ix).2)

/-- The registers: unsettled, or `enc M e` with `M ≤ L` and `e ≤ M + 1`. -/
def Reg (L : ℕ) (c : DConf w) : Prop :=
  ∀ i, (c i).2 = 0 ∨ ∃ M e, (c i).2 = enc M e ∧ M ≤ L ∧ e ≤ M + 1

theorem mem_others (c : DConf w) (i : Fin w.team) (x : ℕ × ℕ) :
    x ∈ (view true w c i).others ↔
      ∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ (w.labels j, (c j).2) = x := by
  classical
  simp only [view, agentsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, fun h => h2 (by rw [h]), h1, h3⟩
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, ⟨h2, fun h => h1 (Option.some_inj.1 h)⟩, h3⟩

theorem mem_agentsAt (c : DConf w) (v : Fin w.n) (x : ℕ × ℕ) :
    x ∈ agentsAt w c v none ↔ ∃ j, (c j).1 = v ∧ (w.labels j, (c j).2) = x := by
  classical
  simp only [agentsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨h1, -⟩, h3⟩; exact ⟨j, h1, h3⟩
  · rintro ⟨j, h1, h3⟩; exact ⟨j, ⟨h1, Option.some_ne_none j⟩, h3⟩

theorem agentsAt_eq_zero (c : DConf w) (v : Fin w.n) :
    agentsAt w c v none = 0 ↔ ∀ j, (c j).1 ≠ v := by
  constructor
  · intro h j hj
    have : (w.labels j, (c j).2) ∈ agentsAt w c v none := (mem_agentsAt c v _).2 ⟨j, hj, rfl⟩
    rw [h] at this
    exact absurd this (Multiset.notMem_zero _)
  · intro h
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj, -⟩ := (mem_agentsAt c v x).1 hx
    exact h j hj

theorem mem_hop (c : DConf w) (i : Fin w.team) (s : Multiset (ℕ × ℕ)) :
    s ∈ (view true w c i).hop ↔
      ∃ p : Fin (w.G.deg (c i).1), agentsAt w c (w.G.head (c i).1 p) none = s := by
  simp [view]

theorem hop_get (c : DConf w) (i : Fin w.team) (p : ℕ) (s : Multiset (ℕ × ℕ)) :
    (view true w c i).hop[p]? = some s ↔
      ∃ hp : p < w.G.deg (c i).1, agentsAt w c (w.G.head (c i).1 ⟨p, hp⟩) none = s := by
  simp [view, List.getElem?_eq_some_iff]

/-- What a node advertises, in terms of the configuration. -/
theorem est_iff (c : DConf w) (h : Fin w.n) (d : ℕ) :
    Est (agentsAt w c h none) d ↔ (¬ Occ c h ∧ d = 0) ∨ (1 ≤ d ∧ SE c h d) := by
  unfold Est
  constructor
  · rintro (⟨h0, hd⟩ | ⟨x, hx, h1, h2, h3⟩)
    · exact Or.inl ⟨fun ⟨j, hj⟩ => (agentsAt_eq_zero c h).1 h0 j hj, hd⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_agentsAt c h x).1 hx
      exact Or.inr ⟨h2, j, hj, h1, h3⟩
  · rintro (⟨h0, hd⟩ | ⟨h2, j, hj, h1, h3⟩)
    · exact Or.inl ⟨(agentsAt_eq_zero c h).2 fun j hj => h0 ⟨j, hj⟩, hd⟩
    · exact Or.inr ⟨_, (mem_agentsAt c h _).2 ⟨j, hj, rfl⟩, h1, h2, h3⟩

theorem cond_iff (c : DConf w) (i : Fin w.team) :
    (1 ≤ (view true w c i).own ∨
        ∀ x ∈ (view true w c i).others, x.2 = 0 ∧ x.1 < (view true w c i).label) ↔
      Anc c i := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr fun j hj hji => h _ ((mem_others c i _).2 ⟨j, hj, hji, rfl⟩)
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr fun x hx => ?_
      obtain ⟨j, h1, h2, rfl⟩ := (mem_others c i x).1 hx
      exact h j h1 h2

/-- The agent that holds its node stays and refreshes its register. -/
theorem round_anchor (c : DConf w) (i : Fin w.team) (h : Anc c i) :
    round true bfsProg w c i = ((c i).1, anchorMem (view true w c i)) := by
  have hc := (cond_iff c i).2 h
  show (moveBy w.G (c i).1 (bfsStep (view true w c i)).2, (bfsStep (view true w c i)).1) = _
  unfold bfsStep
  rw [ite_eq_left hc]
  rfl

/-- Every other agent leaves by the best out-port, unsettled. -/
theorem round_other (c : DConf w) (i : Fin w.team) (h : ¬ Anc c i) :
    round true bfsProg w c i =
      (moveBy w.G (c i).1 (bestPort (view true w c i).hop), 0) := by
  have hc := fun h' => h ((cond_iff c i).1 h')
  show (moveBy w.G (c i).1 (bfsStep (view true w c i)).2, (bfsStep (view true w c i)).1) = _
  unfold bfsStep
  rw [ite_eq_right hc]

/-- The settled agents of the next round are the agents that hold their node. -/
theorem st_round_iff (c : DConf w) (i : Fin w.team) :
    St (round true bfsProg w c) i ↔ Anc c i := by
  constructor
  · intro h
    by_contra hn
    unfold St at h
    rw [round_other c i hn] at h
    exact absurd h (by simp)
  · intro h
    unfold St
    rw [round_anchor c i h]
    exact enc_pos _ _

theorem pos_round_anchor (c : DConf w) (i : Fin w.team) (h : Anc c i) :
    (round true bfsProg w c i).1 = (c i).1 := by
  rw [round_anchor c i h]

theorem reg_round_anchor (c : DConf w) (i : Fin w.team) (h : Anc c i) :
    (round true bfsProg w c i).2 = enc (newM (view true w c i)) (newE (view true w c i)) :=
  congrArg Prod.snd (round_anchor c i h)

/-- A settled agent stays settled, on its node. -/
theorem st_persist (c : DConf w) (i : Fin w.team) (h : St c i) :
    St (round true bfsProg w c) i ∧ (round true bfsProg w c i).1 = (c i).1 :=
  ⟨(st_round_iff c i).2 (Or.inl h), pos_round_anchor c i (Or.inl h)⟩

theorem inv_round (c : DConf w) (hinv : Inv c) : Inv (round true bfsProg w c) := by
  intro i j hi hj hij
  have ai := (st_round_iff c i).1 hi
  have aj := (st_round_iff c j).1 hj
  have ei := pos_round_anchor c i ai
  have ej := pos_round_anchor c j aj
  have hpos : (c i).1 = (c j).1 := by rw [← ei, ← ej, hij]
  by_contra hne
  rcases ai with si | mi <;> rcases aj with sj | mj
  · exact hne (hinv i j si sj hpos)
  · have := (mj i hne hpos).1
    unfold St at si; omega
  · have := (mi j (Ne.symm hne) hpos.symm).1
    unfold St at sj; omega
  · have h1 := (mj i hne hpos).2
    have h2 := (mi j (Ne.symm hne) hpos.symm).2
    omega

/-- Every occupied node has an agent that holds it. -/
theorem exists_anchor (hlab : Function.Injective w.labels) (c : DConf w) (i : Fin w.team) :
    ∃ a, Anc c a ∧ (c a).1 = (c i).1 := by
  classical
  by_cases hs : ∃ j, St c j ∧ (c j).1 = (c i).1
  · obtain ⟨j, hj, hji⟩ := hs
    exact ⟨j, Or.inl hj, hji⟩
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun j : Fin w.team => (c j).1 = (c i).1) w.labels
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have ha' : (c a).1 = (c i).1 := (Finset.mem_filter.1 ha).2
    refine ⟨a, Or.inr fun j hja hj => ⟨?_, ?_⟩, ha'⟩
    · by_contra h0
      exact hs ⟨j, by unfold St; omega, hj.trans ha'⟩
    · have hle := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans ha'⟩)
      have hne' : w.labels j ≠ w.labels a := fun h => hja (hlab h)
      omega

/-- **An occupied node stays occupied.** -/
theorem occ_round (hlab : Function.Injective w.labels) (c : DConf w) (v : Fin w.n)
    (h : Occ c v) : Occ (round true bfsProg w c) v := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨a, ha, hai⟩ := exists_anchor hlab c i
  exact ⟨a, (pos_round_anchor c a ha).trans hai⟩

theorem anc_of_inj (c : DConf w) (hinj : Function.Injective fun i => (c i).1)
    (i : Fin w.team) : Anc c i :=
  Or.inr fun _ hj hji => absurd (hinj hji) hj

/-! ### The registers stay small -/

theorem gM_le_of_reg {L : ℕ} {c : DConf w} (h : Reg L c) (j : Fin w.team) :
    gM (w.labels j, (c j).2) ≤ L := by
  rcases h j with h0 | ⟨M, e, hm, hM, -⟩
  · rw [h0]; simp [gM]
  · rw [hm, gM_enc]; exact hM

theorem reg_round {L : ℕ} (hL : ∀ i, w.labels i ≤ L) (c : DConf w) (h : Reg L c) :
    Reg L (round true bfsProg w c) := by
  intro i
  by_cases ha : Anc c i
  · right
    refine ⟨newM (view true w c i), newE (view true w c i), reg_round_anchor c i ha, ?_,
      newE_le _⟩
    unfold newM
    refine max_le (hL i) (hopM_le fun s hs x hx => ?_)
    obtain ⟨p, rfl⟩ := (mem_hop c i s).1 hs
    obtain ⟨j, -, rfl⟩ := (mem_agentsAt c _ x).1 hx
    exact gM_le_of_reg h j
  · left
    rw [round_other c i ha]

theorem reg_le {L : ℕ} {c : DConf w} (h : Reg L c) (i : Fin w.team) :
    (c i).2 ≤ (L + 2) ^ 2 := by
  rcases h i with h0 | ⟨M, e, hm, hM, he⟩
  · rw [h0]; exact Nat.zero_le _
  · rw [hm]
    have h1 := Nat.pair_lt_max_add_one_sq M e
    have h2 : max M e + 1 ≤ L + 2 := by
      have : max M e ≤ L + 1 := max_le (by omega) (by omega)
      omega
    have h3 : (max M e + 1) ^ 2 ≤ (L + 2) ^ 2 := Nat.pow_le_pow_left h2 2
    unfold enc
    omega

/-! ### What the agent that holds a node computes -/

theorem newM_ge_label (c : DConf w) (i : Fin w.team) :
    w.labels i ≤ newM (view true w c i) := by
  unfold newM
  exact le_max_left _ _

theorem newM_ge_hop (c : DConf w) (i : Fin w.team) (p : Fin (w.G.deg (c i).1))
    (j : Fin w.team) (hj : (c j).1 = w.G.head (c i).1 p) :
    gM (w.labels j, (c j).2) ≤ newM (view true w c i) := by
  unfold newM
  exact le_trans
    (gM_le_hopM ((mem_hop c i _).2 ⟨p, rfl⟩) ((mem_agentsAt c _ _).2 ⟨j, hj, rfl⟩))
    (le_max_right _ _)

/-- **The estimates say the truth.**  If the estimates `≤ j` are lengths of walks to a node
outside `O`, the estimates `≤ j + 1` of the next round are too. -/
theorem truth_step (c : DConf w) (O : Fin w.n → Prop) (hO : ∀ v, O v → Occ c v) (j : ℕ)
    (hP : ∀ x e, SE c x e → 1 ≤ e → e ≤ j → ∃ d, d ≤ e ∧ Near w.G O d x) :
    ∀ x e, SE (round true bfsProg w c) x e → 1 ≤ e → e ≤ j + 1 →
      ∃ d, d ≤ e ∧ Near w.G O d x := by
  rintro x e ⟨i, hix, hsi, hei⟩ h1 hej
  have hanc := (st_round_iff c i).1 hsi
  have hpos := pos_round_anchor c i hanc
  rw [reg_round_anchor c i hanc, gE_enc] at hei
  obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 1 := ⟨e - 1, by omega⟩
  obtain ⟨s, hs, hest⟩ := est_of_newE hei
  obtain ⟨p, rfl⟩ := (mem_hop c i s).1 hs
  have hx : (c i).1 = x := hpos.symm.trans hix
  subst hx
  rcases (est_iff c _ e0).1 hest with ⟨hocc, he0⟩ | ⟨h1', hse⟩
  · exact ⟨1, by omega,
      (near_succ w.G O).2 ⟨p, (near_zero w.G O).2 fun ho => hocc (hO _ ho)⟩⟩
  · obtain ⟨d, hd, hnear⟩ := hP _ e0 hse h1' (by omega)
    exact ⟨d + 1, by omega, (near_succ w.G O).2 ⟨p, hnear⟩⟩

/-- **The labels travel against the arcs.**  If the settled agent of a node at distance `e ≤ j`
heard of a settled agent at each distance `1, …, e`, the same holds with `j + 1` in the next
round. -/
theorem know_step (hlab : Function.Injective w.labels) (c : DConf w) (O : Fin w.n → Prop)
    (hO : ∀ v, O v → Occ c v) (j : ℕ)
    (hU : ∀ x e, IsDist w.G O x e → e ≤ j → ∀ r, 1 ≤ r → r ≤ e →
      ∃ y, IsDist w.G O y r ∧ Kn c x y) :
    ∀ x e, IsDist w.G O x e → e ≤ j + 1 → ∀ r, 1 ≤ r → r ≤ e →
      ∃ y, IsDist w.G O y r ∧ Kn (round true bfsProg w c) x y := by
  intro x e hxe hej r hr1 hre
  have hox : O x := by
    by_contra hn
    have := hxe.2 0 ((near_zero w.G O).2 hn)
    omega
  obtain ⟨i0, hi0⟩ := hO x hox
  obtain ⟨a, ha, hax⟩ := exists_anchor hlab c i0
  have hax' : (c a).1 = x := hax.trans hi0
  have hsa := (st_round_iff c a).2 ha
  have hpa : (round true bfsProg w c a).1 = x := (pos_round_anchor c a ha).trans hax'
  have hMa : gM (w.labels a, (round true bfsProg w c a).2) = newM (view true w c a) := by
    rw [reg_round_anchor c a ha, gM_enc]
  rcases Nat.lt_or_ge r e with hlt | hge
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 1 := ⟨e - 1, by omega⟩
    subst hax'
    obtain ⟨p, hp⟩ := isDist_succ w.G O hxe
    obtain ⟨y, hy, iy, ih, hiy, hsy, hih, -, hle⟩ := hU _ e0 hp (by omega) r hr1 (by omega)
    refine ⟨y, hy, iy, a, ?_, (st_round_iff c iy).2 (Or.inl hsy), hpa, hsa, ?_⟩
    · exact (pos_round_anchor c iy (Or.inl hsy)).trans hiy
    · rw [hMa]
      exact hle.trans (newM_ge_hop c a p ih hih)
  · have hre' : r = e := by omega
    subst hre'
    refine ⟨x, hxe, a, a, hpa, hsa, hpa, hsa, ?_⟩
    rw [hMa]
    exact newM_ge_label c a

/-- **A distance is at most the largest label heard of, plus one**: the settled agents at the
distances `1, …, e` are distinct, so their labels are `e` distinct numbers. -/
theorem dist_le_know (hlab : Function.Injective w.labels) (c : DConf w) (hinv : Inv c)
    (O : Fin w.n → Prop) (x : Fin w.n) (ix : Fin w.team) (hix : (c ix).1 = x) (hsx : St c ix)
    (e : ℕ) (h : ∀ r, 1 ≤ r → r ≤ e → ∃ y, IsDist w.G O y r ∧ Kn c x y) :
    e ≤ gM (w.labels ix, (c ix).2) + 1 := by
  classical
  have h' : ∀ r, ∃ iy : Fin w.team, 1 ≤ r → r ≤ e →
      IsDist w.G O (c iy).1 r ∧ w.labels iy ≤ gM (w.labels ix, (c ix).2) := by
    intro r
    by_cases hr : 1 ≤ r ∧ r ≤ e
    · obtain ⟨y, hy, iy, ix', hiy, -, hix', hsx', hle⟩ := h r hr.1 hr.2
      have hxx : ix' = ix := hinv ix' ix hsx' hsx (hix'.trans hix.symm)
      rw [hxx] at hle
      exact ⟨iy, fun _ _ => ⟨by rw [hiy]; exact hy, hle⟩⟩
    · exact ⟨ix, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  choose f hf using h'
  have hcard : (Finset.Icc 1 e).card ≤
      (Finset.range (gM (w.labels ix, (c ix).2) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun r => w.labels (f r)) ?_ ?_
    · intro r hr
      have hr' : r ∈ Finset.Icc 1 e := hr
      have hr'' := Finset.mem_Icc.1 hr'
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (hf r hr''.1 hr''.2).2)
    · intro r hr r' hr' heq
      have hr1 : r ∈ Finset.Icc 1 e := hr
      have hr2 : r' ∈ Finset.Icc 1 e := hr'
      have hr1' := Finset.mem_Icc.1 hr1
      have hr2' := Finset.mem_Icc.1 hr2
      have hff : f r = f r' := hlab heq
      have h1 := (hf r hr1'.1 hr1'.2).1
      have h2 := (hf r' hr2'.1 hr2'.2).1
      rw [hff] at h1
      exact isDist_unique w.G O h1 h2
  simpa using hcard

/-- **The estimates come down to the distances.**  If every node of `O` at distance `≤ j` has an
estimate at most its distance, the same holds with `j + 1` in the next round. -/
theorem upper_step (hlab : Function.Injective w.labels) (c : DConf w)
    (hinv' : Inv (round true bfsProg w c)) (O : Fin w.n → Prop) (hO : ∀ v, O v ↔ Occ c v)
    (j : ℕ)
    (hU : ∀ x e, IsDist w.G O x e → e ≤ j + 1 → ∀ r, 1 ≤ r → r ≤ e →
      ∃ y, IsDist w.G O y r ∧ Kn (round true bfsProg w c) x y)
    (hQ : ∀ x d, O x → d ≤ j → Near w.G O d x → ∃ e, SE c x e ∧ 1 ≤ e ∧ e ≤ d) :
    ∀ x d, O x → d ≤ j + 1 → Near w.G O d x →
      ∃ e, SE (round true bfsProg w c) x e ∧ 1 ≤ e ∧ e ≤ d := by
  intro x d hox hdj hnear
  obtain ⟨e, hed, hdist⟩ := exists_isDist w.G O hnear
  have he1 := isDist_pos w.G O hdist hox
  obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 1 := ⟨e - 1, by omega⟩
  obtain ⟨i0, hi0⟩ := (hO x).1 hox
  obtain ⟨a, ha, hax⟩ := exists_anchor hlab c i0
  have hax' : (c a).1 = x := hax.trans hi0
  have hsa := (st_round_iff c a).2 ha
  have hpa : (round true bfsProg w c a).1 = x := (pos_round_anchor c a ha).trans hax'
  have hreg := reg_round_anchor c a ha
  have hcap : e0 + 1 ≤ newM (view true w c a) + 1 := by
    have hk := dist_le_know hlab _ hinv' O x a hpa hsa (e0 + 1)
      (hU x (e0 + 1) hdist (by omega))
    rwa [hreg, gM_enc] at hk
  subst hax'
  obtain ⟨p, hp⟩ := isDist_succ w.G O hdist
  have hadv : ∃ d0, d0 ≤ e0 ∧ Est (agentsAt w c (w.G.head (c a).1 p) none) d0 := by
    by_cases hoh : O (w.G.head (c a).1 p)
    · obtain ⟨eh, hse, h1e, hle⟩ := hQ _ e0 hoh (by omega) hp.1
      exact ⟨eh, hle, (est_iff c _ eh).2 (Or.inr ⟨h1e, hse⟩)⟩
    · exact ⟨0, Nat.zero_le _,
        (est_iff c _ 0).2 (Or.inl ⟨fun ho => hoh ((hO _).2 ho), rfl⟩)⟩
  obtain ⟨d0, hd0, hest⟩ := hadv
  obtain ⟨m, hm, hmd⟩ := minEst_le ((mem_hop c a _).2 ⟨p, rfl⟩) hest
  have hE : newE (view true w c a) = m + 1 := newE_eq hm (by omega)
  refine ⟨m + 1, ⟨a, hpa, hsa, ?_⟩, by omega, by omega⟩
  rw [hreg, gE_enc]
  exact hE

end round

/-! ## The run -/

section run

variable {w : DInstance}

/-- The run of the program with the 1-hop view. -/
noncomputable abbrev rn (w : DInstance) (t : ℕ) : DConf w := run true bfsProg w t

theorem rn_succ (t : ℕ) : rn w (t + 1) = round true bfsProg w (rn w t) := rfl

theorem inv_rn : ∀ t, Inv (rn w t)
  | 0 => by
    intro i _ hi
    simp [St, rn, run, bfsProg] at hi
  | t + 1 => inv_round _ (inv_rn t)

theorem reg_rn {L : ℕ} (hL : ∀ i, w.labels i ≤ L) : ∀ t, Reg L (rn w t)
  | 0 => fun _ => Or.inl rfl
  | t + 1 => reg_round hL _ (reg_rn hL t)

/-- Agents on distinct nodes all hold their node, and stay for ever. -/
theorem pos_const_of_inj {t : ℕ} (hinj : Function.Injective fun i => (rn w t i).1) :
    ∀ e i, (rn w (t + e) i).1 = (rn w t i).1 := by
  intro e
  induction e with
  | zero => intro i; rfl
  | succ e ih =>
    intro i
    have hinj' : Function.Injective fun i => (rn w (t + e) i).1 := by
      intro a b hab
      have hab' : (rn w (t + e) a).1 = (rn w (t + e) b).1 := hab
      apply hinj
      show (rn w t a).1 = (rn w t b).1
      rw [← ih a, ← ih b]; exact hab'
    have h := pos_round_anchor (rn w (t + e)) i (anc_of_inj _ hinj' i)
    show (round true bfsProg w (rn w (t + e)) i).1 = _
    rw [h]; exact ih i

theorem inj_persist {t : ℕ} (hinj : Function.Injective fun i => (rn w t i).1) (e : ℕ) :
    Function.Injective fun i => (rn w (t + e) i).1 := by
  intro a b hab
  have hab' : (rn w (t + e) a).1 = (rn w (t + e) b).1 := hab
  rw [pos_const_of_inj hinj e a, pos_const_of_inj hinj e b] at hab'
  exact hinj hab'

/-- **Dispersed** as soon as the agents are on distinct nodes. -/
theorem dispersedAt_of_inj {t : ℕ} (hinj : Function.Injective fun i => (rn w t i).1) :
    DispersedAt true bfsProg w t := by
  refine ⟨hinj, fun t' ht' i => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht'
  exact pos_const_of_inj hinj e i

theorem occ_mono (hlab : Function.Injective w.labels) {t : ℕ} (e : ℕ) {v : Fin w.n}
    (h : Occ (rn w t) v) : Occ (rn w (t + e)) v := by
  induction e with
  | zero => exact h
  | succ e ih => exact occ_round hlab _ v ih

theorem st_run {t : ℕ} {i : Fin w.team} (h : St (rn w t) i) :
    ∀ e, St (rn w (t + e)) i ∧ (rn w (t + e) i).1 = (rn w t i).1
  | 0 => ⟨h, rfl⟩
  | e + 1 => by
    obtain ⟨h1, h2⟩ := st_run h e
    obtain ⟨h3, h4⟩ := st_persist (rn w (t + e)) i h1
    exact ⟨h3, h4.trans h2⟩

/-- On a stretch of rounds without a new occupied node, the occupied nodes are the same. -/
theorem win_iff (hlab : Function.Injective w.labels) {a b : ℕ}
    (hwin : ∀ v, Occ (rn w b) v → Occ (rn w a) v) {t : ℕ} (h1 : a ≤ t) (h2 : t ≤ b)
    (v : Fin w.n) : Occ (rn w a) v ↔ Occ (rn w t) v := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le h2
  exact ⟨fun h => occ_mono hlab e h, fun h => hwin v (occ_mono hlab e' h)⟩

/-- On such a stretch every occupied node has a settled agent from the second round on. -/
theorem has_settled (hlab : Function.Injective w.labels) {a b : ℕ}
    (hwin : ∀ v, Occ (rn w b) v → Occ (rn w a) v) {t : ℕ} (hat : a ≤ t) (htb : t ≤ b)
    {x : Fin w.n} (hx : Occ (rn w a) x) :
    ∃ s, (rn w (t + 1) s).1 = x ∧ St (rn w (t + 1)) s := by
  obtain ⟨i0, hi0⟩ := (win_iff hlab hwin hat htb x).1 hx
  obtain ⟨s, hs, hsx⟩ := exists_anchor hlab (rn w t) i0
  exact ⟨s, (pos_round_anchor _ s hs).trans (hsx.trans hi0), (st_round_iff _ s).2 hs⟩

theorem truth_run (hlab : Function.Injective w.labels) (a : ℕ) :
    ∀ j x e, SE (rn w (a + j)) x e → 1 ≤ e → e ≤ j →
      ∃ d, d ≤ e ∧ Near w.G (Occ (rn w a)) d x
  | 0 => fun _ _ _ h1 h0 => absurd h1 (by omega)
  | j + 1 => truth_step (rn w (a + j)) (Occ (rn w a)) (fun _ hv => occ_mono hlab j hv) j
      (truth_run hlab a j)

theorem know_run (hlab : Function.Injective w.labels) (a : ℕ) :
    ∀ j x e, IsDist w.G (Occ (rn w a)) x e → e ≤ j → ∀ r, 1 ≤ r → r ≤ e →
      ∃ y, IsDist w.G (Occ (rn w a)) y r ∧ Kn (rn w (a + j)) x y
  | 0 => fun _ _ _ he _ hr1 hre => absurd hr1 (by omega)
  | j + 1 => know_step hlab (rn w (a + j)) (Occ (rn w a)) (fun _ hv => occ_mono hlab j hv) j
      (know_run hlab a j)

theorem upper_run (hlab : Function.Injective w.labels) {a b : ℕ}
    (hwin : ∀ v, Occ (rn w b) v → Occ (rn w a) v) :
    ∀ j, a + j ≤ b → ∀ x d, Occ (rn w a) x → d ≤ j → Near w.G (Occ (rn w a)) d x →
      ∃ e, SE (rn w (a + j)) x e ∧ 1 ≤ e ∧ e ≤ d
  | 0 => fun _ x d hx hd hn => by
    obtain rfl : d = 0 := by omega
    exact absurd hx ((near_zero w.G _).1 hn)
  | j + 1 => fun hj =>
    upper_step hlab (rn w (a + j)) (inv_rn (a + j + 1)) (Occ (rn w a))
      (fun v => win_iff hlab hwin (Nat.le_add_right a j) (by omega) v) j
      (know_run hlab a (j + 1)) (upper_run hlab hwin j (by omega))

/-- **One step of the walk.**  On a stretch without a new occupied node, an unsettled agent whose
node is at distance `≤ d` from an empty node, `d` rounds or more after the start of the stretch,
is one round later on a node at distance `≤ d − 1`. -/
theorem walk_step (hw : InstanceOk w) {a b : ℕ}
    (hwin : ∀ v, Occ (rn w b) v → Occ (rn w a) v) {t : ℕ} (hat : a < t) (htb : t + 1 ≤ b)
    (z : Fin w.team) (hz : ¬ St (rn w t) z) {d : ℕ}
    (hnear : Near w.G (Occ (rn w a)) d (rn w t z).1) (hdt : a + d ≤ t) :
    ∃ d', d' + 1 ≤ d ∧ Near w.G (Occ (rn w a)) d' (rn w (t + 1) z).1 := by
  have hlab := hw.2.2.1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hat
  have hOc : ∀ v, Occ (rn w a) v ↔ Occ (rn w (a + j + 1)) v :=
    fun v => win_iff hlab hwin (by omega) (by omega) v
  have hou : Occ (rn w a) (rn w (a + j + 1) z).1 := (hOc _).2 ⟨z, rfl⟩
  obtain ⟨s, hsx, hss⟩ := has_settled hlab hwin (t := a + j) (by omega) (by omega) hou
  have hsz : s ≠ z := fun h => hz (h ▸ hss)
  have hnanc : ¬ Anc (rn w (a + j + 1)) z := by
    rintro (h | h)
    · exact hz h
    · have := (h s hsz hsx).1
      unfold St at hss
      omega
  obtain ⟨e, hed, hdist⟩ := exists_isDist w.G _ hnear
  have he1 := isDist_pos w.G _ hdist hou
  obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 1 := ⟨e - 1, by omega⟩
  obtain ⟨p0, hp0⟩ := isDist_succ w.G _ hdist
  have hadv : ∃ d0, d0 ≤ e0 ∧
      Est (agentsAt w (rn w (a + j + 1)) (w.G.head (rn w (a + j + 1) z).1 p0) none) d0 := by
    by_cases hoh : Occ (rn w a) (w.G.head (rn w (a + j + 1) z).1 p0)
    · obtain ⟨eh, hse, h1e, hle⟩ :=
        upper_run hlab hwin (j + 1) (by omega) _ e0 hoh (by omega) hp0.1
      exact ⟨eh, hle, (est_iff _ _ eh).2 (Or.inr ⟨h1e, hse⟩)⟩
    · exact ⟨0, Nat.zero_le _,
        (est_iff _ _ 0).2 (Or.inl ⟨fun ho => hoh ((hOc _).2 ho), rfl⟩)⟩
  obtain ⟨d0, hd0, hest0⟩ := hadv
  obtain ⟨m, hm, hmd⟩ := minEst_le ((mem_hop (rn w (a + j + 1)) z _).2 ⟨p0, rfl⟩) hest0
  obtain ⟨p, hbp⟩ := bestPort_isSome hm
  obtain ⟨m', s', hm', hget, hest⟩ := bestPort_spec hbp
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  obtain ⟨hp, rfl⟩ := (hop_get (rn w (a + j + 1)) z p s').1 hget
  have hpos : (rn w (a + j + 1 + 1) z).1 = w.G.head (rn w (a + j + 1) z).1 ⟨p, hp⟩ := by
    show (round true bfsProg w (rn w (a + j + 1)) z).1 = _
    rw [round_other _ z hnanc, hbp]
    exact moveBy_some w.G _ p hp
  rw [hpos]
  rcases (est_iff _ _ m).1 hest with ⟨hocc, -⟩ | ⟨h1m, hse⟩
  · exact absurd ((hOc _).1 ((win_iff hlab hwin (by omega) htb _).2 ⟨z, hpos⟩)) hocc
  · obtain ⟨d', hd', hn'⟩ := truth_run hlab a (j + 1) _ m hse h1m (by omega)
    exact ⟨d', by omega, hn'⟩

/-- **The walk**: on a stretch of `2D + 1` rounds without a new occupied node, an agent that
stays unsettled is, `D + 1 + r` rounds after the start, at distance `≤ D − r` from an empty
node. -/
theorem walk (hw : InstanceOk w) (a : ℕ)
    (hwin : ∀ v, Occ (rn w (a + (2 * w.G.diameter + 1))) v → Occ (rn w a) v)
    (z : Fin w.team) (hz : ∀ t, t ≤ a + (2 * w.G.diameter + 1) → ¬ St (rn w t) z)
    (y : Fin w.n) (hy : ¬ Occ (rn w a) y) :
    ∀ r, r ≤ w.G.diameter →
      ∃ d, Near w.G (Occ (rn w a)) d (rn w (a + (w.G.diameter + 1) + r) z).1 ∧
        d + r ≤ w.G.diameter
  | 0 => fun _ => by
    refine ⟨w.G.dist (rn w (a + (w.G.diameter + 1) + 0) z).1 y,
      near_of_reachIn w.G _ (reachIn_dist w.G (hw.1 _ y)) hy, ?_⟩
    have := dist_le_diameter w.G (rn w (a + (w.G.diameter + 1) + 0) z).1 y
    omega
  | r + 1 => fun hr => by
    obtain ⟨d, hnear, hdr⟩ := walk hw a hwin z hz y hy r (by omega)
    obtain ⟨d', hd', hn'⟩ := walk_step hw hwin (t := a + (w.G.diameter + 1) + r) (by omega)
      (by omega) z (hz _ (by omega)) hnear (by omega)
    exact ⟨d', hn', by omega⟩

/-- **Progress** (the source's Lemma 17, for this program): while two agents share a node, a new
node is occupied within `2D + 1` rounds. -/
theorem progress (hw : InstanceOk w) (a : ℕ)
    (hnin : ¬ Function.Injective fun i => (rn w (a + (2 * w.G.diameter + 1)) i).1) :
    ∃ v, Occ (rn w (a + (2 * w.G.diameter + 1))) v ∧ ¬ Occ (rn w a) v := by
  classical
  by_contra hcon
  have hwin : ∀ v, Occ (rn w (a + (2 * w.G.diameter + 1))) v → Occ (rn w a) v := by
    intro v hv
    by_contra hn
    exact hcon ⟨v, hv, hn⟩
  have hlab := hw.2.2.1
  obtain ⟨z, hzN⟩ : ∃ z, ¬ St (rn w (a + (2 * w.G.diameter + 1))) z := by
    by_contra hall
    refine hnin fun i j hij => inv_rn _ i j ?_ ?_ hij
    · by_contra h
      exact hall ⟨i, h⟩
    · by_contra h
      exact hall ⟨j, h⟩
  have hz : ∀ t, t ≤ a + (2 * w.G.diameter + 1) → ¬ St (rn w t) z := by
    intro t ht hst
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le ht
    have hlate := (st_run hst e).1
    rw [← he] at hlate
    exact hzN hlate
  obtain ⟨y, hy⟩ : ∃ y, ¬ Occ (rn w a) y := by
    by_contra hall
    have hall' : ∀ y, Occ (rn w a) y := fun y => by
      by_contra h
      exact hall ⟨y, h⟩
    have hex : ∀ y, ∃ s, (rn w (a + 1) s).1 = y ∧ St (rn w (a + 1)) s :=
      fun y => has_settled hlab hwin (t := a) le_rfl (by omega) (hall' y)
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro y y' h
      calc y = (rn w (a + 1) (f y)).1 := (hf y).1.symm
        _ = (rn w (a + 1) (f y')).1 := by rw [h]
        _ = y' := (hf y').1
    have hzr : z ∉ Set.range f := by
      rintro ⟨y, rfl⟩
      exact hz (a + 1) (by omega) (hf y).2
    have hcard := Fintype.card_lt_of_injective_of_notMem f hinj hzr
    simp only [Fintype.card_fin] at hcard
    exact absurd hw.2.1 (by omega)
  obtain ⟨d, hnear, hd⟩ := walk hw a hwin z hz y hy w.G.diameter le_rfl
  have hd0 : d = 0 := by omega
  subst hd0
  apply (near_zero w.G _).1 hnear
  refine hwin _ ⟨z, ?_⟩
  have e : a + (w.G.diameter + 1) + w.G.diameter = a + (2 * w.G.diameter + 1) := by omega
  rw [e]

/-! ## Counting the occupied nodes -/

/-- The occupied nodes after `t` rounds. -/
noncomputable def occ (w : DInstance) (t : ℕ) : Finset (Fin w.n) :=
  Finset.univ.image fun i => (rn w t i).1

theorem mem_occ {t : ℕ} {v : Fin w.n} : v ∈ occ w t ↔ Occ (rn w t) v := by
  simp [occ, Occ]

theorem occ_card_le (t : ℕ) : (occ w t).card ≤ w.team := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin w.team)))
    (f := fun i => (rn w t i).1)
  simpa [occ] using h

theorem occ_card_pos (t : ℕ) : 1 ≤ (occ w t).card :=
  Finset.card_pos.2 ⟨(rn w t ⟨0, w.hteam⟩).1, mem_occ.2 ⟨⟨0, w.hteam⟩, rfl⟩⟩

theorem occ_card_of_not_inj {t : ℕ} (h : ¬ Function.Injective fun i => (rn w t i).1) :
    (occ w t).card + 1 ≤ w.team := by
  have hle := occ_card_le (w := w) t
  have hne : (occ w t).card ≠ w.team := by
    intro heq
    apply h
    have h2 : (Finset.univ.image fun i => (rn w t i).1).card =
        (Finset.univ : Finset (Fin w.team)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact heq
    have hinj := Finset.card_image_iff.1 h2
    intro a b hab
    exact hinj (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  omega

theorem occ_card_progress (hw : InstanceOk w) (a : ℕ)
    (hnin : ¬ Function.Injective fun i => (rn w (a + (2 * w.G.diameter + 1)) i).1) :
    (occ w a).card + 1 ≤ (occ w (a + (2 * w.G.diameter + 1))).card := by
  obtain ⟨v, hv, hnv⟩ := progress hw a hnin
  have hss : occ w a ⊂ occ w (a + (2 * w.G.diameter + 1)) :=
    Finset.ssubset_iff_subset_ne.2
      ⟨fun u hu => mem_occ.2 (occ_mono hw.2.2.1 _ (mem_occ.1 hu)),
        fun heq => hnv (mem_occ.1 (by rw [heq]; exact mem_occ.2 hv))⟩
  exact Finset.card_lt_card hss

theorem count (hw : InstanceOk w) : ∀ j,
    (¬ Function.Injective fun i => (rn w (j * (2 * w.G.diameter + 1)) i).1) →
      j + 1 ≤ (occ w (j * (2 * w.G.diameter + 1))).card
  | 0 => fun _ => by
    have := occ_card_pos (w := w) (0 * (2 * w.G.diameter + 1))
    omega
  | j + 1 => fun h => by
    have e : (j + 1) * (2 * w.G.diameter + 1) =
        j * (2 * w.G.diameter + 1) + (2 * w.G.diameter + 1) := by ring
    rw [e] at h ⊢
    have h0 : ¬ Function.Injective fun i => (rn w (j * (2 * w.G.diameter + 1)) i).1 :=
      fun hi => h (inj_persist hi _)
    have h1 := count hw j h0
    have h2 := occ_card_progress hw _ h
    omega

/-- **[Italiano2022Directed] Theorem 8, for this program**: dispersed from round
`(k − 1)(2D + 1)`. -/
theorem bfs_dispersed (hw : InstanceOk w) :
    DispersedAt true bfsProg w ((w.team - 1) * (2 * w.G.diameter + 1)) := by
  apply dispersedAt_of_inj
  by_contra h
  have h1 := count hw (w.team - 1) h
  have h2 := occ_card_of_not_inj h
  have h3 := w.hteam
  omega

/-- **The time is `O(kD)`**: at most `4kD + 4` rounds. -/
theorem bfs_time (hw : InstanceOk w) :
    dTime true bfsProg w ≤ 4 * (w.team * w.G.diameter) + 4 := by
  have hT : DTimeBound true bfsProg w ((w.team - 1) * (2 * w.G.diameter + 1)) :=
    ⟨_, le_rfl, bfs_dispersed hw⟩
  refine (dTime_le hT).trans ?_
  have hk := w.hteam
  by_cases hk1 : w.team = 1
  · have h0 : w.team - 1 = 0 := by omega
    rw [h0, Nat.zero_mul]
    exact Nat.zero_le _
  · have hD : 1 ≤ w.G.diameter := diameter_pos w.G hw.1 (by have := hw.2.1; omega)
    have h1 : (w.team - 1) * (2 * w.G.diameter + 1) ≤ w.team * (2 * w.G.diameter + 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : w.team * (2 * w.G.diameter + 1) = 2 * (w.team * w.G.diameter) + w.team := by
      ring
    have h3 : w.team ≤ w.team * w.G.diameter := Nat.le_mul_of_pos_right _ hD
    omega

/-! ## The memory -/

/-- **The memory is `O(log k)` bits**: at most `6 log₂ k + 8`, the identifier included. -/
theorem bfs_bits_le (hw : InstanceOk w) :
    dBits true bfsProg w ≤ 6 * Nat.log2 w.team + 8 := by
  classical
  set L := Nat.log2 w.team
  have hk := w.hteam
  have h1 : w.team < 2 ^ (L + 1) := Nat.lt_log2_self
  have hB : MemBound true bfsProg w (4 * L + 5) := by
    intro t i
    have h := reg_le (reg_rn (L := w.team + w.team ^ 2) (fun i => le_of_lt (hw.2.2.2 i)) t) i
    have h2 : w.team + w.team ^ 2 + 2 ≤ (2 ^ (L + 1)) ^ 2 := by
      have hP : w.team + 1 ≤ 2 ^ (L + 1) := h1
      have hsq : (w.team + 1) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hP 2
      have hlin : w.team + w.team ^ 2 + 2 ≤ (w.team + 1) ^ 2 := by nlinarith
      exact hlin.trans hsq
    have h3 : (w.team + w.team ^ 2 + 2) ^ 2 ≤ ((2 ^ (L + 1)) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left h2 2
    have h4 : ((2 ^ (L + 1)) ^ 2) ^ 2 < 2 ^ (4 * L + 5) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact Nat.size_le.2 (lt_of_le_of_lt (h.trans h3) h4)
  have hfind : (if h : ∃ B, MemBound true bfsProg w B then Nat.find h else 0) ≤ 4 * L + 5 := by
    split_ifs with h
    · exact Nat.find_min' h hB
    · exact Nat.zero_le _
  have hid := MobilityMatters.Common.clog_add_sq_le w.team
  unfold dBits
  omega

/-- The memory in the form of the row: `O(k log (k + Δ_out))`. -/
theorem bfs_bits_row (hw : InstanceOk w) :
    dBits true bfsProg w ≤ 8 * (w.team * Nat.log2 (w.team + w.G.maxOut)) + 8 := by
  have h := bfs_bits_le hw
  have hk := w.hteam
  have h2 : Nat.log2 w.team ≤ Nat.log2 (w.team + w.G.maxOut) := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have h3 : Nat.log2 (w.team + w.G.maxOut) ≤ w.team * Nat.log2 (w.team + w.G.maxOut) :=
    Nat.le_mul_of_pos_left _ hk
  omega

/-- The BFS program has a register bound (GA-dir-mem). -/
theorem bfs_memBound (hw : InstanceOk w) : ∃ B, MemBound true bfsProg w B :=
  ⟨_, memBound_of_le fun t i =>
    reg_le (reg_rn (L := w.team + w.team ^ 2) (fun i => le_of_lt (hw.2.2.2 i)) t) i⟩

/-! ### The same program in the in-view engine (`composeDirectedInView`, the model of the
#1176 2b): it ignores what it reads of its in-neighbours (`InView.lift`), so run, time and memory
are those above (`InView.run_lift`, `dTime_lift`, `dBits_lift`). -/

theorem bfs_inView_dispersed (hw : InstanceOk w) :
    InView.DispersedAt (InView.lift bfsProg) w ((w.team - 1) * (2 * w.G.diameter + 1)) :=
  (InView.dispersedAt_lift _ w _).2 (bfs_dispersed hw)

theorem bfs_inView_time (hw : InstanceOk w) :
    InView.dTime (InView.lift bfsProg) w ≤ 4 * (w.team * w.G.diameter) + 4 := by
  rw [InView.dTime_lift]
  exact bfs_time hw

theorem bfs_inView_bits (hw : InstanceOk w) :
    InView.dBits (InView.lift bfsProg) w ≤ 8 * (w.team * Nat.log2 (w.team + w.G.maxOut)) + 8 := by
  rw [InView.dBits_lift]
  exact bfs_bits_row hw

theorem bfs_inView_solves (hw : InstanceOk w) :
    (∃ t, InView.DispersedAt (InView.lift bfsProg) w t) ∧
      ∃ B, InView.MemBound (InView.lift bfsProg) w B := by
  obtain ⟨B, hB⟩ := bfs_memBound hw
  exact ⟨⟨_, bfs_inView_dispersed hw⟩, B, (InView.memBound_lift _ w B).2 hB⟩

end run

/-! ## The row -/

/-- An admitted instance: one agent on the graph of one node. -/
def oneInst : DInstance where
  n := 1
  G := ⟨fun _ => 0, fun _ p => p.elim0⟩
  team := 1
  hteam := le_rfl
  start _ := 0
  labels _ := 0

theorem oneInst_ok : InstanceOk oneInst := by
  refine ⟨?_, le_rfl, ?_, fun i => ?_⟩
  · show ∀ u v : Fin 1, oneInst.G.Reach u v
    intro u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    exact .refl u
  · show Function.Injective fun _ : Fin 1 => (0 : ℕ)
    exact fun a b _ => Subsingleton.elim a b
  · show (0 : ℕ) < 1 + 1 ^ 2
    norm_num

open MobilityMatters.Survey.Dispersion.Models in
/-- **The row's claim over the in-view model** `composeDirectedInView` (the model of
`model_directed_hop` after the #1176 2b), checked now: the lifted BFS program meets
`O(k log (k + Δ_out))` bits and `O(kD)` rounds.  This is the first branch of
`obligation_Italiano2022Directed_directed_hop_0_bfs` once the 2b is committed. -/
theorem bfs_claim_inView (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes) :
    ClaimT (composeDirectedInView axes familyGoal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      Bound.finite Bound.finite
      (Bound.bigO (fun w => (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w *
        Nat.log2 ((composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w +
        (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).degree w)))
      (Bound.bigO (fun w => (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w *
        (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).diameter w)) :=
  ⟨InView.lift bfsProg, 0, ⟨oneInst, oneInst_ok, trivial⟩, trivial,
    ⟨8, fun _ hw => bfs_inView_bits hw.1⟩,
    ⟨⟨4, fun _ hw => bfs_inView_time hw.1⟩, fun _ hw => ⟨_, _, le_rfl, bfs_inView_dispersed hw.1⟩⟩,
    fun _ hw => bfs_inView_solves hw.1⟩

open MobilityMatters.Survey.Dispersion.Models in
/-- **Row `Italiano2022Directed_directed_hop_0`** ([Italiano2022Directed] Theorem 1(c), 1-hop
model), exactly as generated: `O(k log (k + Δ_out))` bits and `O(kD)` rounds, on every strongly
connected directed graph with `k ≤ n` agents placed arbitrarily. -/
theorem obligation_Italiano2022Directed_directed_hop_0_bfs :
    Claims.dispersion.obligation_Italiano2022Directed_directed_hop_0 model_directed_hop
      model_directed_hop_assumptions := by
  first
  | exact bfs_claim_inView axes_directed_hop
  | refine ⟨bfsProg, 0, ⟨oneInst, oneInst_ok, trivial⟩, trivial, ⟨8, fun w hw => ?_⟩,
      ⟨⟨4, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
    · show dBits true bfsProg w ≤ 8 * (w.team * Nat.log2 (w.team + w.G.maxOut)) + 8
      exact bfs_bits_row hw.1
    · show dTime true bfsProg w ≤ 4 * (w.team * w.G.diameter) + 4
      exact bfs_time hw.1
    · exact ⟨_, _, le_rfl, bfs_dispersed hw.1⟩
    · exact ⟨⟨_, bfs_dispersed hw.1⟩, bfs_memBound hw.1⟩

/-! ## What the engine's view cannot deliver: the source's `Broadcast`

The source's 1-hop model lets robots on neighbouring nodes observe each other's memory, in both
directions of an arc ([Italiano2022Directed] §2, "Communicate"); Algorithm 3 uses both: line 6
sends a `Broadcast` to the out-going neighbours, lines 15 and 18 send a `Request` back.  In the
engine an agent reads its own node and the heads of its out-ports only.  `round_blind` states
this for every program; `broadcast_not_delivered` is the smallest instance on which Stage 1 of
the source fails for that reason. -/

section Blind

/-- The agents listed on a node are the same in two configurations that agree on every agent
that is on that node in one of them. -/
theorem agentsAt_congr {W : DInstance} {c c' : DConf W} {v : Fin W.n}
    {skip : Option (Fin W.team)} (h : ∀ j, (c j).1 = v ∨ (c' j).1 = v → c' j = c j) :
    agentsAt W c' v skip = agentsAt W c v skip := by
  classical
  have hp : ∀ j, ((c' j).1 = v ∧ some j ≠ skip) ↔ ((c j).1 = v ∧ some j ≠ skip) := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h j (Or.inr h1)]; exact h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h j (Or.inl h1)]; exact h1, h2⟩
  unfold agentsAt
  refine Multiset.map_congr (congrArg Finset.val (Finset.ext fun j => ?_)) fun j hj => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp j
  · have hj' := (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
    show (W.labels j, (c' j).2) = (W.labels j, (c j).2)
    rw [h j (Or.inl hj'.1)]

/-- **The view is blind to the in-neighbours.**  Two configurations that agree on agent `i` and
on every agent that is, in one of them, on the node of `i` or on the head of one of its out-ports
give `i` the same view. -/
theorem view_blind {W : DInstance} (hop : Bool) {c c' : DConf W} {i : Fin W.team}
    (hi : c' i = c i)
    (h : ∀ j, ((c j).1 = (c i).1 ∨ (c' j).1 = (c i).1) ∨
      (∃ p, (c j).1 = W.G.head (c i).1 p ∨ (c' j).1 = W.G.head (c i).1 p) → c' j = c j) :
    view hop W c' i = view hop W c i := by
  have ho : agentsAt W c' (c i).1 (some i) = agentsAt W c (c i).1 (some i) :=
    agentsAt_congr fun j hj => h j (Or.inl hj)
  have hh : (fun p : Fin (W.G.deg (c i).1) => agentsAt W c' (W.G.head (c i).1 p) none) =
      fun p => agentsAt W c (W.G.head (c i).1 p) none :=
    funext fun p => agentsAt_congr fun j hj => h j (Or.inr ⟨p, hj⟩)
  unfold view
  rw [hi, ho, hh]

/-- **One round of any program is blind to the in-neighbours**: the new register and the new
node of an agent depend only on the agents on its node and on the heads of its out-ports. -/
theorem round_blind {W : DInstance} (hop : Bool) (alg : DProgram) {c c' : DConf W}
    {i : Fin W.team} (hi : c' i = c i)
    (h : ∀ j, ((c j).1 = (c i).1 ∨ (c' j).1 = (c i).1) ∨
      (∃ p, (c j).1 = W.G.head (c i).1 p ∨ (c' j).1 = W.G.head (c i).1 p) → c' j = c j) :
    round hop alg W c' i = round hop alg W c i := by
  show (moveBy W.G (c' i).1 (alg.step (view hop W c' i)).2, (alg.step (view hop W c' i)).1) =
    (moveBy W.G (c i).1 (alg.step (view hop W c i)).2, (alg.step (view hop W c i)).1)
  rw [view_blind hop hi h, hi]

/-- The directed cycle on four nodes, `0 → 1 → 2 → 3 → 0`. -/
def cyc4 : DiGraph 4 := ⟨fun _ => 1, fun v _ => v + 1⟩

theorem cyc4_back :
    ∀ v : Fin 4, v + 3 + 1 = v ∧ v + 2 + 1 = v + 3 ∧ v + 1 + 1 = v + 2 := by decide

theorem cyc4_cases : ∀ u v : Fin 4, u = v ∨ u = v + 3 ∨ u = v + 2 ∨ u = v + 1 := by decide

theorem cyc4_sc : cyc4.StronglyConnected := by
  intro u v
  have s : ∀ x : Fin 4, cyc4.Reach (x + 1) v → cyc4.Reach x v :=
    fun x hx => DiGraph.Reach.step x ⟨0, Nat.one_pos⟩ v hx
  obtain ⟨e3, e2, e1⟩ := cyc4_back v
  have h0 : cyc4.Reach v v := .refl v
  have h3 : cyc4.Reach (v + 3) v := s _ (by rw [e3]; exact h0)
  have h2 : cyc4.Reach (v + 2) v := s _ (by rw [e2]; exact h3)
  have h1 : cyc4.Reach (v + 1) v := s _ (by rw [e1]; exact h2)
  rcases cyc4_cases u v with rfl | rfl | rfl | rfl
  exacts [h0, h3, h2, h1]

/-- Three agents, labels `0, 1, 2`, on the directed cycle on four nodes. -/
def cycInst : DInstance where
  n := 4
  G := cyc4
  team := 3
  hteam := by norm_num
  start _ := 0
  labels i := i.val

theorem cycInst_ok : InstanceOk cycInst := by
  refine ⟨cyc4_sc, ?_, ?_, fun i => ?_⟩
  · show (3 : ℕ) ≤ 4
    norm_num
  · exact fun a b hab => Fin.ext hab
  · have h : (i : ℕ) < 3 := i.isLt
    show (i : ℕ) < 3 + 3 ^ 2
    exact lt_of_lt_of_le h (by norm_num)

/-- Agents `0` and `1` on node `0`, agent `2` on node `1`. -/
def posA : Fin 3 → Fin 4 := fun j => if j = 2 then 1 else 0

/-- Agent `0` on node `0`, agent `1` on node `3`, agent `2` on node `1`. -/
def posB : Fin 3 → Fin 4 := fun j => if j = 2 then 1 else if j = 1 then 3 else 0

/-- Node `0` holds two agents and its only out-neighbour, node `1`, is occupied: a **source node
that is not a request node** (Case 2 of the source).  Node `1` holds agent `2` alone and its
out-neighbour, node `2`, is empty: a **request node**.  The registers `m` are arbitrary. -/
def confA (m : Fin 3 → ℕ) : DConf cycInst := fun j => (posA j, m j)

/-- The same registers, with agent `1` on node `3`: **no source node**.  Node `1` is as in
`confA`. -/
def confB (m : Fin 3 → ℕ) : DConf cycInst := fun j => (posB j, m j)

theorem cyc_unseen :
    ¬ ((posA 1 = posA 2 ∨ posB 1 = posA 2) ∨
      ∃ _p : Fin 1, posA 1 = posA 2 + 1 ∨ posB 1 = posA 2 + 1) := by decide

theorem conf_agree (m : Fin 3 → ℕ) (j : Fin 3)
    (hj : (posA j = posA 2 ∨ posB j = posA 2) ∨
      ∃ _p : Fin 1, posA j = posA 2 + 1 ∨ posB j = posA 2 + 1) :
    confB m j = confA m j := by
  have h1 : j ≠ 1 := by
    rintro rfl
    exact cyc_unseen hj
  have h2 : posB j = posA j := by
    unfold posA posB
    by_cases h : j = 2
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h1]
  show (posB j, m j) = (posA j, m j)
  rw [h2]

/-- **The source's `Broadcast` is not delivered in the engine.**  On the directed cycle on four
nodes, node `0` is a source node and not a request node in `confA`, and there is no source node
in `confB`.  Line 6 of Algorithm 3 sends a `Broadcast` from node `0` to node `1` in `confA` and
none in `confB`, and line 15 makes agent `2`, on the request node `1`, answer with a `Request`
in `confA` only.  In the engine, **whatever the program and the registers**, agent `2` ends the
round with the same register on the same node in both configurations. -/
theorem broadcast_not_delivered (alg : DProgram) (m : Fin 3 → ℕ) :
    round true alg cycInst (confB m) (2 : Fin 3) = round true alg cycInst (confA m) (2 : Fin 3) :=
  round_blind (W := cycInst) true alg (c := confA m) (c' := confB m) (i := (2 : Fin 3)) rfl
    fun j hj => conf_agree m j hj

end Blind

end MobilityMatters.Survey.Dispersion.DirectedBFS

#print axioms MobilityMatters.Survey.Dispersion.DirectedBFS.obligation_Italiano2022Directed_directed_hop_0_bfs
