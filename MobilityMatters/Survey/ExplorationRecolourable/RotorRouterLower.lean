module

public import MobilityMatters.Survey.ExplorationRecolourable.RotorRouter
public import Mathlib.Data.Nat.Count

@[expose] public section

/-!
# The rotor-router: `Ω(n³)` moves without the entry port (hub task #6792)

HAND-WRITTEN.  The lower bounds of [Menc2017Rotor] (arXiv version, pp. 2-4) for the variant
`rotor-router` of the family `exploration-recolourable`, in the model `model_rotor_router` of
`RotorRouter.lean` (hub task #6791; nothing is added to the model here).

An oblivious agent without the entry port, started on uniform node states, is described by one
function `port_d(i)`: the port that it takes at its `i`-th visit to a node of degree `d`
(Lemma 2.1).  The theorems hold for **every** such function (`PortFun`), so also for node memories
with infinitely many states; the agents of the model are a special case.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Menc2017Rotor] Lemma 2.1, p. 3 | `Menc2017Rotor_lemma_2_1` | PROVED |
| [Menc2017Rotor] Thm 2.2, p. 3: on a path from one end to the other, `(n-1)²` moves and `n-1` exits from the start | `Menc2017Rotor_theorem_2_2` | PROVED |
| [Menc2017Rotor] Thm 2.3, p. 3, with the constant of its proof (p. 4): `d²(d-1)` moves, `d = ⌊n/3⌋` | `Menc2017Rotor_theorem_2_3` | PROVED |
| Thm 2.3 for the agents of the model, from the uniform colouring, whether they solve the problem or not | `Menc2017Rotor_theorem_2_3_agent` | PROVED |
| generated row `obligation_lb_Menc2017Rotor_rotor_router_1` | `lb_Menc2017Rotor_rotor_router_1_at_model` | PROVED (constant `54`, from Thm 2.3) |
| generated row `obligation_optimal_time_rotor_router` | `optimal_time_rotor_router_at_model` | PROVED (upper half `rotorRouter_time_cube`, #6791) |
| the rotor-router attains `(n-1)²` on a path (pp. 2 and 3, stated without proof) | none | NOT FORMALISED; `rotorRouter_time` gives `2mD = 2(n-1)²` |
| Observation 1.1 (`deg v` node states are needed) | none | NOT STATED (no generated proposition) |

An admitted instance is `pathThree`, a solver is `rotorRouter` (`rotorRouter_solves`), and an
algorithm that fails is `firstPort` (`firstPort_fails`), all in `RotorRouter.lean`.

## The model

* The source starts all nodes in the same state; the model lets an adversary choose the colouring.
  The bound is proved from the uniform colouring, and `time` is the maximum over all colourings.
* The row uses the cover time itself: a solver covers the graph, so its cover time exists.  It does
  not use a failure of `timeBounded`.
* For `n < 6` the explicit bound of Theorem 2.3 is `0`.

## A gap in the printed proof of Theorem 2.3 (p. 4), and the repair

The graph has a clique with a node `v*` that is visited rarely, and a path `P` attached to it whose
first node is `v_f`.  The source says that after `d(d-1)` visits to `v*` the agent visited `v_f` at
most `d-1` times, while Theorem 2.2 needs `d` visits.
1. Only the **entries** into `v_f` from `v*` are at most `d-1`; the agent also visits `v_f` when it
   returns from inside the path.
2. Theorem 2.2 labels `P` as a path whose end `v_f` has degree `1`; in the graph it has degree `2`.

The repair is ours: the argument of Theorem 2.2 is applied to the path `v*, P`, which has at least
`d+2` nodes.  It needs the arc from `v*` to `v_f` at least `d+1` times, and in `d(d-1)` visits to
`v*` it was used at most `d-1` times.  The theorem stands as printed.  Both theorems use
the one counting lemma `path_core`.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

/-! ## Port functions and Lemma 2.1 -/

/-- **The functions `port_d(i)`** of [Menc2017Rotor] Lemma 2.1: the port taken at visit `i` (from
`0`) to a node of degree `d`. -/
abbrev PortFun := (d : ℕ) → 0 < d → ℕ → Fin d

/-- **The walk of a port function**: the node, and the exits made so far from each node. -/
def portWalk (w : PortWorld) (f : PortFun) : ℕ → Fin w.n × (Fin w.n → ℕ)
  | 0 => (w.start, fun _ => 0)
  | t + 1 =>
    let c := portWalk w f t
    (if h : 0 < w.deg c.1 then w.next c.1 (f _ h (c.2 c.1)) else c.1,
      Function.update c.2 c.1 (c.2 c.1 + 1))

/-- the colour of a node of degree `d` after `k` visits, from colour `0` -/
def visitColour (a : ObliviousPortAgent) (d : ℕ) : ℕ → Fin (a.1.states d)
  | 0 => ⟨0, a.1.states_pos d⟩
  | k + 1 => (a.1.step d a.1.init (visitColour a d k) ()).2.1

/-- the port function of an agent -/
def agentPort (a : ObliviousPortAgent) : PortFun := fun d hd k =>
  (a.1.step d a.1.init (visitColour a d k) ()).2.2.get (a.2.2 d hd _ _ _)

private theorem agentPort_step (a : ObliviousPortAgent) (w : PortWorld) (c : a.1.Conf w)
    (e : Fin w.n → ℕ) (h : ∀ v, c.col v = visitColour a (w.deg v) (e v)) :
    (a.1.next w c).pos = (if h : 0 < w.deg c.pos then
      w.next c.pos (agentPort a _ h (e c.pos)) else c.pos) ∧
    ∀ v, (a.1.next w c).col v =
      visitColour a (w.deg v) (Function.update e c.pos (e c.pos + 1) v) := by
  have hsub : Subsingleton (Fin a.1.mem) := by
    rw [show a.1.mem = 1 from a.2.1]; infer_instance
  have hact : a.1.act w c = a.1.step (w.deg c.pos) a.1.init
      (visitColour a (w.deg c.pos) (e c.pos)) () := by
    unfold PortAgent.act
    rw [h c.pos, Subsingleton.elim c.mem a.1.init]
    rfl
  have hcol : ∀ v, Function.update c.col c.pos (a.1.act w c).2.1 v =
      visitColour a (w.deg v) (Function.update e c.pos (e c.pos + 1) v) := by
    intro v
    by_cases hv : v = c.pos
    · subst hv
      rw [Function.update_self, Function.update_self, hact]
      rfl
    · rw [Function.update_of_ne hv, Function.update_of_ne hv, h v]
  by_cases hd : 0 < w.deg c.pos
  · have hp : (a.1.act w c).2.2 = some (agentPort a _ hd (e c.pos)) := by
      rw [hact]
      exact (Option.some_get _).symm
    rw [PortAgent.next_of_some _ _ _ hp, dite_eq_left hd]
    exact ⟨rfl, hcol⟩
  · have hp : (a.1.act w c).2.2 = none := by
      rcases hq : (a.1.act w c).2.2 with _ | q
      · rfl
      · exact absurd q.pos hd
    rw [PortAgent.next_of_none _ _ _ hp, dite_eq_right hd]
    exact ⟨rfl, hcol⟩

/-- **[Menc2017Rotor] Lemma 2.1, p. 3.**  From uniform node states, the walk of an oblivious agent
without the entry port is given, on all graphs, by one port function. -/
theorem Menc2017Rotor_lemma_2_1 (a : ObliviousPortAgent) : ∃ f : PortFun, ∀ w t,
    (a.1.run w (a.1.uniform w) t).pos = (portWalk w f t).1 := by
  refine ⟨agentPort a, fun w t => ?_⟩
  have key : (a.1.run w (a.1.uniform w) t).pos = (portWalk w (agentPort a) t).1 ∧
      ∀ v, (a.1.run w (a.1.uniform w) t).col v =
        visitColour a (w.deg v) ((portWalk w (agentPort a) t).2 v) := by
    induction t with
    | zero => exact ⟨rfl, fun v => rfl⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih
      have h := agentPort_step a w _ _ h2
      rw [PortAgent.run_succ]
      simp only [portWalk]
      rw [← h1]
      exact h
  exact key.1

/-! ## Counting the exits by a port -/

/-- how often the value `q` occurs among the first `m` terms of `h` -/
def cnt (h : ℕ → ℕ) (q m : ℕ) : ℕ := Nat.count (fun k => h k = q) m

private theorem cnt_succ (h : ℕ → ℕ) (q m : ℕ) :
    cnt h q (m + 1) = cnt h q m + if h m = q then 1 else 0 := Nat.count_succ _ _

private theorem cnt_mono (h : ℕ → ℕ) (q : ℕ) {a b : ℕ} (hab : a ≤ b) : cnt h q a ≤ cnt h q b :=
  Nat.count_monotone _ hab

private theorem cnt_le (h : ℕ → ℕ) (q m : ℕ) : cnt h q m ≤ m := Nat.count_le _

private theorem cnt_two {h : ℕ → ℕ} (hh : ∀ k, h k < 2) {a : ℕ} (ha : a < 2) (m : ℕ) :
    cnt h a m + cnt h (1 - a) m = m := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, cnt_succ]
    have := hh m
    split_ifs <;> omega

private theorem cnt_sum {h : ℕ → ℕ} {d : ℕ} (hh : ∀ k, h k < d) (m : ℕ) :
    ∑ q ∈ Finset.range d, cnt h q m = m := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_range, hh m,
      ite_true]

/-- a port of a node of degree two that is taken at least `i` times in the first `2i - 1` visits -/
def majorPort (h : ℕ → ℕ) (i : ℕ) : ℕ := if i ≤ cnt h 0 (2 * i - 1) then 0 else 1

private theorem majorPort_lt (h : ℕ → ℕ) (i : ℕ) : majorPort h i < 2 := by
  unfold majorPort; split_ifs <;> omega

/-- To take the other port `i` times, `2i` visits are needed, and the major port is taken `i`
times. -/
private theorem majorPort_spec {h : ℕ → ℕ} (hh : ∀ k, h k < 2) {i E : ℕ} (hi : 1 ≤ i)
    (hE : i ≤ cnt h (1 - majorPort h i) E) : 2 * i ≤ E ∧ i ≤ cnt h (majorPort h i) E := by
  have h1 : i ≤ cnt h (majorPort h i) (2 * i - 1) := by
    have := cnt_two hh (a := 0) (by omega) (2 * i - 1)
    unfold majorPort
    split_ifs with h0
    · exact h0
    · simp only [Nat.sub_zero] at this
      omega
  have h2 := cnt_two hh (majorPort_lt h i) (2 * i - 1)
  have h3 : 2 * i ≤ E := by
    by_contra hc
    have := cnt_mono h (1 - majorPort h i) (show E ≤ 2 * i - 1 by omega)
    omega
  exact ⟨h3, h1.trans (cnt_mono h _ (by omega))⟩

/-- **The counting of Theorem 2.2.**  On a path with nodes `0, …, L` (`0` on the side of the start,
`L` the goal), `E j` counts the exits from node `j`, `Dn j` those towards the goal and `Up j` those
towards the start.  If every edge was crossed once more towards the goal than back, and the
port of node `j` towards the start is the major port for `L - j`, then the first edge was crossed
`L` times and node `j` was left `2(L - j)` times. -/
private theorem path_core {h : ℕ → ℕ} (hh : ∀ k, h k < 2) {L : ℕ} (hL : 1 ≤ L) (E Dn Up : ℕ → ℕ)
    (edge : ∀ j < L, Dn j = Up (j + 1) + 1)
    (mid : ∀ j, 0 < j → j < L → Dn j = cnt h (1 - majorPort h (L - j)) (E j) ∧
      Up j = cnt h (majorPort h (L - j)) (E j)) :
    L ≤ Dn 0 ∧ ∀ j, 0 < j → j < L → 2 * (L - j) ≤ E j := by
  have key : ∀ i, 1 ≤ i → i ≤ L → i ≤ Dn (L - i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [edge _ (by omega)]; omega
    | succ i hi ih =>
      intro hiL
      have h1 := ih (by omega)
      obtain ⟨m1, m2⟩ := mid (L - i) (by omega) (by omega)
      rw [show L - (L - i) = i by omega] at m1 m2
      rw [m1] at h1
      have h2 := (majorPort_spec hh hi h1).2
      rw [edge _ (by omega), show L - (i + 1) + 1 = L - i by omega, m2]
      omega
  refine ⟨by simpa using key L hL le_rfl, fun j h0 hj => ?_⟩
  have h1 := key (L - j) (by omega) (by omega)
  rw [show L - (L - j) = j by omega, (mid j h0 hj).1] at h1
  exact (majorPort_spec hh (by omega) h1).1

/-! ## Graphs from tables -/

/-- **A table of a port-numbered graph** on the nodes `0, …, n - 1`: node `v` has the ports
`0, …, D v - 1`, and port `p` leads to `nb v p`.  Every node except `0` has a smaller neighbour, so
the graph is connected. -/
structure PortTable (n : ℕ) (D : ℕ → ℕ) (nb : ℕ → ℕ → ℕ) : Prop where
  /-- there is a node -/
  pos : 0 < n
  /-- a port leads to a node -/
  lt : ∀ v < n, ∀ p < D v, nb v p < n
  /-- no loops -/
  ne : ∀ v < n, ∀ p < D v, nb v p ≠ v
  /-- different ports lead to different nodes -/
  inj : ∀ v < n, ∀ p < D v, ∀ q < D v, nb v p = nb v q → p = q
  /-- every edge can be used in both directions -/
  symm : ∀ v < n, ∀ p < D v, ∃ q < D (nb v p), nb (nb v p) q = v
  /-- every node except `0` has a smaller neighbour -/
  down : ∀ v < n, 0 < v → ∃ p < D v, nb v p < v

namespace PortTable

variable {n : ℕ} {D : ℕ → ℕ} {nb : ℕ → ℕ → ℕ}

/-- the graph of a table -/
def graph (T : PortTable n D nb) : SimpleGraph (Fin n) :=
  SimpleGraph.mk (fun u v => ∃ p < D u.1, nb u.1 p = v.1)
    ⟨by
      rintro u v ⟨p, hp, h⟩
      have := T.symm u.1 u.2 p hp
      rwa [h] at this⟩
    ⟨by
      rintro u ⟨p, hp, h⟩
      exact T.ne u.1 u.2 p hp h⟩

theorem graph_adj (T : PortTable n D nb) (u v : Fin n) :
    T.graph.Adj u v ↔ ∃ p < D u.1, nb u.1 p = v.1 := Iff.rfl

/-- adjacency in the graph of a table is decidable (classically) -/
noncomputable instance decAdj (T : PortTable n D nb) : DecidableRel T.graph.Adj :=
  Classical.decRel _

theorem degree_eq (T : PortTable n D nb) (v : Fin n) [Fintype (T.graph.neighborSet v)] :
    T.graph.degree v = D v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := Finset.card_bij (s := Finset.range (D v.1)) (t := T.graph.neighborFinset v)
    (fun p hp => ⟨nb v.1 p, T.lt v.1 v.2 p (Finset.mem_range.1 hp)⟩)
    (fun p hp => (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨p, Finset.mem_range.1 hp, rfl⟩)
    (fun p hp q hq hpq => T.inj v.1 v.2 p (Finset.mem_range.1 hp) q (Finset.mem_range.1 hq)
      (congrArg Fin.val hpq))
    (fun u hu => by
      obtain ⟨p, hp, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
      exact ⟨p, Finset.mem_range.2 hp, Fin.ext h⟩)
  rw [← h, Finset.card_range]

theorem connected (T : PortTable n D nb) : T.graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, T.pos⟩, ?_⟩
  have key : ∀ m, ∀ hm : m < n, T.graph.Reachable ⟨0, T.pos⟩ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact SimpleGraph.Reachable.refl _
      · obtain ⟨p, hp, hlt⟩ := T.down m hm h0
        have ha : T.graph.Adj ⟨m, hm⟩ ⟨nb m p, hlt.trans hm⟩ := ⟨p, hp, rfl⟩
        exact (ih _ hlt _).trans ha.symm.reachable
  exact fun v => key v.1 v.2

/-- **The port-numbered graph of a table**, with start node `0`. -/
noncomputable def world (T : PortTable n D nb) : PortWorld where
  n := n
  G := T.graph
  dec := T.decAdj
  conn := T.connected
  start := ⟨0, T.pos⟩
  ports :=
    { neighbour := fun v p => ⟨nb v.1 p.1, T.lt v.1 v.2 _ (p.2.trans_eq (T.degree_eq v))⟩
      injective := fun v p q h => Fin.ext (T.inj v.1 v.2 _ (p.2.trans_eq (T.degree_eq v)) _
        (q.2.trans_eq (T.degree_eq v)) (congrArg Fin.val h))
      adj := fun v p => ⟨p.1, p.2.trans_eq (T.degree_eq v), rfl⟩
      surjective := fun v u h => by
        obtain ⟨p, hp, h⟩ := h
        exact ⟨⟨p, hp.trans_eq (T.degree_eq v).symm⟩, Fin.ext h⟩ }

theorem world_deg (T : PortTable n D nb) (v : Fin n) : T.world.deg v = D v.1 := by
  unfold GraphWorld.deg
  exact T.degree_eq v

end PortTable

/-! ## The walk on a table -/

/-- the port function as numbers -/
def portVal (f : PortFun) (d k : ℕ) : ℕ := if h : 0 < d then (f d h k).1 else 0

private theorem portVal_lt (f : PortFun) {d : ℕ} (h : 0 < d) (k : ℕ) : portVal f d k < d := by
  unfold portVal; rw [dite_eq_left h]; exact (f d h k).2

/-- the walk on a table: the node, and the exits made so far from each node -/
def tableWalk (D : ℕ → ℕ) (nb g : ℕ → ℕ → ℕ) (s : ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (s, fun _ => 0)
  | t + 1 =>
    let c := tableWalk D nb g s t
    (nb c.1 (g (D c.1) (c.2 c.1)), fun v => c.2 v + if c.1 = v then 1 else 0)

section Walk

variable {D : ℕ → ℕ} {nb g : ℕ → ℕ → ℕ} {s : ℕ}

private theorem walk_pos_succ (t : ℕ) : (tableWalk D nb g s (t + 1)).1 =
    nb (tableWalk D nb g s t).1
      (g (D (tableWalk D nb g s t).1) ((tableWalk D nb g s t).2 (tableWalk D nb g s t).1)) := rfl

private theorem walk_ex_succ (t v : ℕ) : (tableWalk D nb g s (t + 1)).2 v =
    (tableWalk D nb g s t).2 v + if (tableWalk D nb g s t).1 = v then 1 else 0 := rfl

private theorem walk_ex_mono (v : ℕ) {a b : ℕ} (h : a ≤ b) :
    (tableWalk D nb g s a).2 v ≤ (tableWalk D nb g s b).2 v :=
  monotone_nat_of_le_succ (f := fun t => (tableWalk D nb g s t).2 v)
    (fun t => by rw [walk_ex_succ]; omega) h

private theorem walk_lt {n : ℕ} (hs : s < n) (hD : ∀ x < n, 0 < D x)
    (hg : ∀ d k, 0 < d → g d k < d) (H : ∀ x < n, ∀ q < D x, nb x q < n) (t : ℕ) :
    (tableWalk D nb g s t).1 < n := by
  induction t with
  | zero => exact hs
  | succ t ih => exact H _ ih _ (hg _ _ (hD _ ih))

/-- The exits add up to the moves. -/
private theorem walk_sum {n : ℕ} (hn : ∀ t, (tableWalk D nb g s t).1 < n) (t : ℕ) :
    ∑ v ∈ Finset.range n, (tableWalk D nb g s t).2 v = t := by
  induction t with
  | zero => simp [tableWalk]
  | succ t ih =>
    simp only [walk_ex_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_range, hn t,
      ite_true]

/-- **The two directions of a bridge.**  If the walk can enter the part `Far` only from `a` by the
port `pa` and leave it only from `b` by the port `pb`, then the entries exceed the exits by one
exactly when the agent is in `Far`. -/
private theorem walk_edge {n : ℕ} (hn : ∀ t, (tableWalk D nb g s t).1 < n)
    (hD : ∀ x < n, 0 < D x) (hg : ∀ d k, 0 < d → g d k < d)
    {Far : ℕ → Prop} [DecidablePred Far] {a b : ℕ} {pa pb : ℕ → ℕ} (hs : ¬ Far s)
    (H : ∀ x < n, ∀ q < D x, (if Far (nb x q) then 1 else 0) + (if x = b ∧ q = pb x then 1 else 0) =
      (if Far x then 1 else 0) + (if x = a ∧ q = pa x then 1 else 0)) (t : ℕ) :
    cnt (g (D a)) (pa a) ((tableWalk D nb g s t).2 a) =
      cnt (g (D b)) (pb b) ((tableWalk D nb g s t).2 b) +
        if Far (tableWalk D nb g s t).1 then 1 else 0 := by
  induction t with
  | zero => simp [tableWalk, cnt, hs]
  | succ t ih =>
    have hc : ∀ (v : ℕ) (q : ℕ → ℕ), cnt (g (D v)) (q v) ((tableWalk D nb g s (t + 1)).2 v) =
        cnt (g (D v)) (q v) ((tableWalk D nb g s t).2 v) +
          if (tableWalk D nb g s t).1 = v ∧ g (D (tableWalk D nb g s t).1)
            ((tableWalk D nb g s t).2 (tableWalk D nb g s t).1) = q (tableWalk D nb g s t).1
          then 1 else 0 := by
      intro v q
      rw [walk_ex_succ]
      by_cases h : (tableWalk D nb g s t).1 = v
      · rw [ite_eq_left h, cnt_succ, h]
        simp
      · simp [h]
    have h1 := H _ (hn t) _ (hg _ ((tableWalk D nb g s t).2 (tableWalk D nb g s t).1) (hD _ (hn t)))
    rw [hc a pa, hc b pb, ih, walk_pos_succ]
    linarith

end Walk

/-- **The walk of a port function on the graph of a table** is the walk on the table. -/
private theorem PortTable.portWalk_eq {n : ℕ} {D : ℕ → ℕ} {nb : ℕ → ℕ → ℕ} (T : PortTable n D nb)
    (hD : ∀ x < n, 0 < D x) (f : PortFun) (t : ℕ) :
    (portWalk T.world f t).1.1 = (tableWalk D nb (portVal f) 0 t).1 ∧
    ∀ v : Fin T.world.n, (portWalk T.world f t).2 v = (tableWalk D nb (portVal f) 0 t).2 v.1 := by
  have hval : ∀ {d d' : ℕ} (h : 0 < d) (k : ℕ), d = d' → (f d h k).1 = portVal f d' k := by
    intro d d' h k hd
    subst hd
    unfold portVal
    rw [dite_eq_left h]
  induction t with
  | zero => exact ⟨rfl, fun v => rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [portWalk]
    generalize portWalk T.world f t = c at h1 h2
    obtain ⟨x, e⟩ := c
    simp only at h1 h2 ⊢
    have hd : T.world.deg x = D x.1 := T.world_deg x
    have hp : 0 < T.world.deg x := by rw [hd]; exact hD _ x.2
    refine ⟨?_, fun v => ?_⟩
    · rw [dite_eq_left hp, walk_pos_succ, ← h1, ← h2 x]
      change nb x.1 (f _ hp (e x)).1 = _
      rw [hval hp _ hd]
    · rw [walk_ex_succ, ← h1, ← h2 v]
      by_cases hv : v = x
      · subst hv
        rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne hv, ite_eq_right fun h => hv (Fin.ext h.symm)]
        rfl

/-! ## Theorem 2.2: the path -/

/-- `w` is the path `0 - 1 - … - (n-1)`, and the agent starts at the end `0`. -/
def IsPathFromEnd (w : PortWorld) : Prop :=
  (∀ u v, w.G.Adj u v ↔ v.1 = u.1 + 1 ∨ u.1 = v.1 + 1) ∧ w.start.1 = 0

/-- the degrees of the path -/
def pathDeg (n x : ℕ) : ℕ := (if 0 < x then 1 else 0) + if x + 1 < n then 1 else 0

/-- the ports of the path: at an inner node `x` port `A x` leads towards `0` -/
def pathNb (n : ℕ) (A : ℕ → ℕ) (x q : ℕ) : ℕ :=
  if 0 < x ∧ (x + 1 = n ∨ q = A x) then x - 1 else x + 1

private theorem pathTable {n : ℕ} (hn : 1 ≤ n) {A : ℕ → ℕ} (hA : ∀ x, A x < 2) :
    PortTable n (pathDeg n) (pathNb n A) where
  pos := hn
  lt v hv p hp := by
    unfold pathDeg at hp; unfold pathNb
    split_ifs at hp ⊢ <;> omega
  ne v hv p hp := by
    unfold pathNb
    split_ifs <;> omega
  inj v hv p hp q hq h := by
    have := hA v
    unfold pathDeg at hp hq; unfold pathNb at h
    split_ifs at hp hq h <;> omega
  symm v hv p hp := by
    have h1 := hA (v + 1)
    have h2 := hA (v - 1)
    by_cases h : 0 < v ∧ (v + 1 = n ∨ p = A v)
    · rw [show pathNb n A v p = v - 1 from ite_eq_left h]
      refine ⟨if v = 1 then 0 else 1 - A (v - 1), ?_, ?_⟩
      · unfold pathDeg; split_ifs <;> omega
      · unfold pathNb; split_ifs <;> omega
    · rw [show pathNb n A v p = v + 1 from ite_eq_right h]
      unfold pathDeg at hp
      refine ⟨if v + 2 = n then 0 else A (v + 1), ?_, ?_⟩
      · unfold pathDeg; split_ifs at hp ⊢ <;> omega
      · unfold pathNb; split_ifs at hp ⊢ <;> omega
  down v hv h0 := by
    have := hA v
    refine ⟨if v + 1 = n then 0 else A v, ?_, ?_⟩
    · unfold pathDeg; split_ifs <;> omega
    · unfold pathNb; split_ifs <;> omega

private theorem sum_two (m : ℕ) : ∑ i ∈ Finset.range m, 2 * (m - i) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

/-- **[Menc2017Rotor] Theorem 2.2, p. 3.**  For every oblivious agent without the entry port and
every `n` there is a port labelling of the path on `n` nodes such that, started at one end, the
agent has made at least `(n-1)²` moves whenever it is at the other end, and has left the start node
at least `n - 1` times. -/
theorem Menc2017Rotor_theorem_2_2 (f : PortFun) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : PortWorld, w.n = n ∧ IsPathFromEnd w ∧
      ∀ T, (portWalk w f T).1.1 = n - 1 →
        (n - 1) ^ 2 ≤ T ∧ n - 1 ≤ (portWalk w f T).2 w.start := by
  set A : ℕ → ℕ := fun x => majorPort (portVal f 2) (n - 1 - x) with hAdef
  have hA : ∀ x, A x < 2 := fun x => majorPort_lt _ _
  have Tb := pathTable hn hA
  refine ⟨Tb.world, rfl, ⟨fun u v => ?_, rfl⟩, fun T hT => ?_⟩
  · have hu : u.1 < n := u.2
    have hv : v.1 < n := v.2
    have := hA u.1
    refine (Tb.graph_adj u v).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hp, h⟩
      unfold pathNb at h
      split_ifs at h <;> omega
    · rcases h with h | h
      · refine ⟨if u.1 = 0 then 0 else 1 - A u.1, ?_, ?_⟩
        · unfold pathDeg; split_ifs <;> omega
        · unfold pathNb; split_ifs <;> omega
      · refine ⟨if u.1 + 1 = n then 0 else A u.1, ?_, ?_⟩
        · unfold pathDeg; split_ifs <;> omega
        · unfold pathNb; split_ifs <;> omega
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp
    have hD : ∀ x < n, 0 < pathDeg n x := fun x hx => by
      unfold pathDeg; split_ifs <;> omega
    have hg : ∀ d k, 0 < d → portVal f d k < d := fun d k h => portVal_lt f h k
    obtain ⟨e1, e2⟩ := Tb.portWalk_eq hD f T
    rw [e1] at hT
    rw [show (portWalk Tb.world f T).2 Tb.world.start =
      (tableWalk (pathDeg n) (pathNb n A) (portVal f) 0 T).2 0 from e2 ⟨0, hn⟩]
    have hlt := walk_lt (g := portVal f) (s := 0) (show 0 < n by omega) hD hg Tb.lt
    have hedge := fun j (hj : j < n - 1) =>
      walk_edge (Far := fun x => j < x) (a := j) (b := j + 1)
        (pa := fun x => if x = 0 then 0 else 1 - A x)
        (pb := fun x => if x + 1 = n then 0 else A x) hlt hD hg (by omega)
        (fun x hx q hq => by
          have := hA x
          unfold pathDeg at hq
          unfold pathNb
          split_ifs at hq ⊢ <;> omega) T
    have hsum := walk_sum hlt T
    generalize tableWalk (pathDeg n) (pathNb n A) (portVal f) 0 T = c at *
    obtain ⟨x, E⟩ := c
    simp only at hT hedge hsum ⊢
    obtain ⟨r1, r2⟩ := path_core (h := portVal f 2) (fun k => hg 2 k (by omega))
      (L := n - 1) (by omega) E
      (fun j => cnt (portVal f (pathDeg n j)) (if j = 0 then 0 else 1 - A j) (E j))
      (fun j => cnt (portVal f (pathDeg n j)) (if j + 1 = n then 0 else A j) (E j))
      (fun j hj => by
        have h := hedge j hj
        rw [ite_eq_left (show j < x by omega)] at h
        exact h)
      (fun j h0 hj => by
        have hd : pathDeg n j = 2 := by unfold pathDeg; split_ifs <;> omega
        simp only [hd, ite_eq_right (show ¬ j = 0 by omega), ite_eq_right (show ¬ j + 1 = n by omega)]
        exact ⟨rfl, rfl⟩)
    have r0 : n - 1 ≤ E 0 := r1.trans (cnt_le _ _ _)
    refine ⟨?_, r0⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega] at *
    calc (m + 1) ^ 2 = ∑ i ∈ Finset.range m, 2 * (m - i) + (m + 1) := by rw [sum_two]; ring
      _ ≤ ∑ i ∈ Finset.range m, E (i + 1) + E 0 := by
          refine Nat.add_le_add (Finset.sum_le_sum fun i hi => ?_) r0
          have := Finset.mem_range.1 hi
          have := r2 (i + 1) (by omega) (by omega)
          omega
      _ = ∑ i ∈ Finset.range (m + 1), E i := (Finset.sum_range_succ' _ _).symm
      _ ≤ ∑ i ∈ Finset.range (m + 2), E i := by rw [Finset.sum_range_succ _ (m + 1)]; omega
      _ = T := hsum

/-! ## Theorem 2.3: the clique with a pendant path -/

/-- **The degrees of the graph of Theorem 2.3**: the clique `0, …, d-1`; a node `d + v` attached to
each clique node `v`; the path `d + s, 2d, 2d + 1, …, n - 1`, which hangs at the clique node `s`. -/
def trapDeg (n d s x : ℕ) : ℕ :=
  if x < d then d else if x = d + s then 2 else if x < 2 * d then 1 else if x + 1 = n then 1 else 2

/-- **The ports of the graph of Theorem 2.3.**  Port `p` of a clique node leads out of the clique;
port `A x` of a node on the path leads towards the clique. -/
def trapNb (n d s p : ℕ) (A : ℕ → ℕ) (x q : ℕ) : ℕ :=
  if x < d then (if q = p then d + x else if q = x then p else q)
  else if x = d + s then (if q = A x then s else 2 * d)
  else if x < 2 * d then x - d
  else if x + 1 = n ∨ q = A x then (if x = 2 * d then d + s else x - 1)
  else x + 1

/-- the clique node to which `x` belongs -/
def trapOwner (d s x : ℕ) : ℕ := if x < d then x else if x < 2 * d then x - d else s

/-- the walk on the clique when the excursions by port `p` are skipped -/
def cliqueNb (p x q : ℕ) : ℕ := if q = p then x else if q = x then p else q

section Trap

variable {n d s p : ℕ} {A : ℕ → ℕ}

private theorem trap_inj (hs : s < d) (hp : p < d) (hA : ∀ x, A x < 2) {v q r : ℕ}
    (hq : q < trapDeg n d s v) (hr : r < trapDeg n d s v)
    (h : trapNb n d s p A v q = trapNb n d s p A v r) : q = r := by
  have := hA v
  unfold trapNb at h
  by_cases c1 : v < d
  · rw [show trapDeg n d s v = d from ite_eq_left c1] at hq hr
    simp only [c1, ite_true] at h
    split_ifs at h <;> omega
  by_cases c2 : v = d + s
  · rw [show trapDeg n d s v = 2 by unfold trapDeg; split_ifs; omega] at hq hr
    simp only [c1, ite_false, ite_eq_left c2] at h
    split_ifs at h <;> omega
  by_cases c3 : v < 2 * d
  · rw [show trapDeg n d s v = 1 by unfold trapDeg; split_ifs; omega] at hq hr
    omega
  by_cases c4 : v + 1 = n
  · rw [show trapDeg n d s v = 1 by unfold trapDeg; split_ifs; omega] at hq hr
    omega
  · rw [show trapDeg n d s v = 2 by unfold trapDeg; split_ifs; omega] at hq hr
    simp only [c1, c2, c3, c4, ite_false, false_or] at h
    split_ifs at h <;> omega

private theorem trap_symm_clique (hs : s < d) (hp : p < d)
    (hA : ∀ x, A x < 2) {v q : ℕ} (hv : v < d) (hq : q < d) :
    ∃ r < trapDeg n d s (trapNb n d s p A v q),
      trapNb n d s p A (trapNb n d s p A v q) r = v := by
  by_cases c1 : q = p
  · rw [show trapNb n d s p A v q = d + v by unfold trapNb; split_ifs; omega]
    have := hA (d + v)
    refine ⟨if v = s then A (d + v) else 0, ?_, ?_⟩
    · unfold trapDeg; split_ifs <;> omega
    · unfold trapNb; split_ifs <;> omega
  by_cases c2 : q = v
  · rw [show trapNb n d s p A v q = p by unfold trapNb; split_ifs; omega]
    refine ⟨v, ?_, ?_⟩
    · unfold trapDeg; split_ifs; omega
    · unfold trapNb; split_ifs <;> omega
  · rw [show trapNb n d s p A v q = q by unfold trapNb; split_ifs; omega]
    refine ⟨if v = p then q else v, ?_, ?_⟩
    · unfold trapDeg; split_ifs <;> omega
    · unfold trapNb; split_ifs <;> omega

private theorem trap_symm_out (hd : 2 ≤ d) (hn : 3 * d ≤ n) (hs : s < d) (hp : p < d)
    (hA : ∀ x, A x < 2) {v q : ℕ} (hv : v < n) (hv' : d ≤ v) (_hq : q < trapDeg n d s v) :
    ∃ r < trapDeg n d s (trapNb n d s p A v q),
      trapNb n d s p A (trapNb n d s p A v q) r = v := by
  by_cases c2 : v = d + s
  · by_cases c : q = A v
    · rw [show trapNb n d s p A v q = s by unfold trapNb; split_ifs <;> omega]
      refine ⟨p, ?_, ?_⟩
      · unfold trapDeg; split_ifs; omega
      · unfold trapNb; split_ifs <;> omega
    · rw [show trapNb n d s p A v q = 2 * d by unfold trapNb; split_ifs <;> omega]
      have := hA (2 * d)
      refine ⟨A (2 * d), ?_, ?_⟩
      · unfold trapDeg; split_ifs <;> omega
      · unfold trapNb; split_ifs <;> omega
  by_cases c3 : v < 2 * d
  · rw [show trapNb n d s p A v q = v - d by unfold trapNb; split_ifs <;> omega]
    refine ⟨p, ?_, ?_⟩
    · unfold trapDeg; split_ifs <;> omega
    · unfold trapNb; split_ifs <;> omega
  by_cases c4 : v + 1 = n ∨ q = A v
  · by_cases c5 : v = 2 * d
    · rw [show trapNb n d s p A v q = d + s by unfold trapNb; split_ifs <;> omega]
      have := hA (d + s)
      refine ⟨1 - A (d + s), ?_, ?_⟩
      · unfold trapDeg; split_ifs <;> omega
      · unfold trapNb; split_ifs <;> omega
    · rw [show trapNb n d s p A v q = v - 1 by unfold trapNb; split_ifs <;> omega]
      have := hA (v - 1)
      refine ⟨1 - A (v - 1), ?_, ?_⟩
      · unfold trapDeg; split_ifs <;> omega
      · unfold trapNb; split_ifs <;> omega
  · rw [show trapNb n d s p A v q = v + 1 by unfold trapNb; split_ifs <;> omega]
    have := hA (v + 1)
    refine ⟨if v + 2 = n then 0 else A (v + 1), ?_, ?_⟩
    · unfold trapDeg; split_ifs <;> omega
    · unfold trapNb; split_ifs <;> omega

private theorem trap_down (hs : s < d) (hp : p < d) (hA : ∀ x, A x < 2) {v : ℕ} (h0 : 0 < v) :
    ∃ q < trapDeg n d s v, trapNb n d s p A v q < v := by
  have := hA v
  refine ⟨if v < d then (if p = 0 then v else 0) else if v = d + s then A v
    else if v < 2 * d then 0 else if v + 1 = n then 0 else A v, ?_, ?_⟩
  · unfold trapDeg; split_ifs <;> omega
  · unfold trapNb; split_ifs <;> omega

private theorem trapTable (hd : 2 ≤ d) (hn : 3 * d ≤ n) (hs : s < d) (hp : p < d)
    (hA : ∀ x, A x < 2) : PortTable n (trapDeg n d s) (trapNb n d s p A) where
  pos := by omega
  lt v hv q hq := by
    by_cases c : v < d
    · rw [show trapDeg n d s v = d from ite_eq_left c] at hq
      unfold trapNb; split_ifs <;> omega
    · unfold trapNb; split_ifs <;> omega
  ne v hv q hq := by
    unfold trapNb
    split_ifs <;> omega
  inj v hv q hq r hr h := trap_inj hs hp hA hq hr h
  symm v hv q hq := by
    by_cases c : v < d
    · exact trap_symm_clique hs hp hA c (hq.trans_eq (ite_eq_left c))
    · exact trap_symm_out hd hn hs hp hA hv (by omega) hq
  down v hv h0 := trap_down hs hp hA h0

private theorem trapOwner_clique (hp : p < d) {x q : ℕ} (hx : x < d) (hq : q < d) :
    trapOwner d s (trapNb n d s p A x q) = cliqueNb p x q := by
  unfold trapOwner trapNb cliqueNb
  split_ifs <;> omega

private theorem trapOwner_out (hd : 2 ≤ d) (hs : s < d) {x q : ℕ} (hx : d ≤ x) :
    trapOwner d s (trapNb n d s p A x q) = trapOwner d s x := by
  unfold trapOwner trapNb
  split_ifs <;> omega

/-- **The walk on the graph follows the walk on the clique**, whatever the node `s` is. -/
private theorem trap_follow (hd : 2 ≤ d) (hs : s < d) (hp : p < d) {g : ℕ → ℕ → ℕ}
    (hg : ∀ d k, 0 < d → g d k < d) (t : ℕ) :
    ∃ J ≤ t, trapOwner d s (tableWalk (trapDeg n d s) (trapNb n d s p A) g 0 t).1 =
        (tableWalk (fun _ => d) (cliqueNb p) g 0 J).1 ∧
      ∀ v < d, (tableWalk (trapDeg n d s) (trapNb n d s p A) g 0 t).2 v =
        (tableWalk (fun _ => d) (cliqueNb p) g 0 J).2 v := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, ?_, fun v _ => rfl⟩
    exact ite_eq_left (show 0 < d by omega)
  | succ t ih =>
    obtain ⟨J, hJ, h1, h2⟩ := ih
    by_cases hx : (tableWalk (trapDeg n d s) (trapNb n d s p A) g 0 t).1 < d
    · refine ⟨J + 1, by omega, ?_, fun v hv => ?_⟩
      · rw [show trapOwner d s _ = _ from ite_eq_left hx] at h1
        rw [walk_pos_succ, walk_pos_succ, show trapDeg n d s _ = d from ite_eq_left hx,
          trapOwner_clique hp hx (hg _ _ (by omega)), h2 _ hx, h1]
      · rw [show trapOwner d s _ = _ from ite_eq_left hx] at h1
        rw [walk_ex_succ, walk_ex_succ, h2 v hv, h1]
    · refine ⟨J, by omega, ?_, fun v hv => ?_⟩
      · rw [walk_pos_succ, trapOwner_out hd hs (by omega), h1]
      · rw [walk_ex_succ, ite_eq_right (by omega), h2 v hv, Nat.add_zero]

/-- node `j` of the path that starts at the clique node `s` -/
def trapPath (d s j : ℕ) : ℕ := if j = 0 then s else if j = 1 then d + s else 2 * d + j - 2

/-- the nodes of that path after node `j` -/
def trapFar (d s j x : ℕ) : Prop := (j = 0 ∧ x = d + s) ∨ (2 * d ≤ x ∧ 2 * d + j ≤ x + 1)

instance (d s j : ℕ) : DecidablePred (trapFar d s j) := fun x => by
  unfold trapFar; infer_instance

private theorem trapFar_iff (d s j x : ℕ) :
    trapFar d s j x ↔ (j = 0 ∧ x = d + s) ∨ (2 * d ≤ x ∧ 2 * d + j ≤ x + 1) := Iff.rfl

private theorem ite_down {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (hQ : ¬ Q) (h : P ↔ R ∨ S) (h' : ¬ (R ∧ S)) :
    (if P then 1 else 0) + (if Q then 1 else 0) =
      (if R then 1 else 0) + (if S then 1 else 0) := by
  by_cases hR : R <;> by_cases hS : S <;> simp_all

private theorem ite_up {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (hS : ¬ S) (h : R ↔ P ∨ Q) (h' : ¬ (P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) =
      (if R then 1 else 0) + (if S then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

private theorem trap_bridge_clique (hd : 2 ≤ d) (hn : 3 * d ≤ n) (hs : s < d) (hp : p < d)
    {j a b x q : ℕ} (hx : x < d) (hq : q < d)
    (ha : (j = 0 → a = s) ∧ (j = 1 → a = d + s) ∧ (2 ≤ j → a = 2 * d + j - 2))
    (hb : (j = 0 → b = d + s) ∧ (1 ≤ j → b = 2 * d + j - 1)) :
    (if trapFar d s j (trapNb n d s p A x q) then 1 else 0) +
      (if x = b ∧ q = (if x + 1 = n then 0 else A x) then 1 else 0) =
    (if trapFar d s j x then 1 else 0) +
      (if x = a ∧ q = (if x < d then p else 1 - A x) then 1 else 0) := by
  simp only [hx, show ¬ x + 1 = n by omega, ite_true, ite_false]
  refine ite_down (by omega) ?_ (by rw [trapFar_iff]; omega)
  simp only [trapFar_iff]
  by_cases c : q = p
  · rw [show trapNb n d s p A x q = d + x by unfold trapNb; split_ifs; omega]
    rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
  · have hy : trapNb n d s p A x q < d := by
      unfold trapNb; split_ifs <;> omega
    generalize trapNb n d s p A x q = y at hy ⊢
    rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega

private theorem trap_bridge_out (hd : 2 ≤ d) (hn : 3 * d ≤ n) (hs : s < d)
    (hA : ∀ x, A x < 2) {j a b x q : ℕ} (hj : j < n - 2 * d + 1) (hx : x < n) (hx' : d ≤ x)
    (hq : q < trapDeg n d s x)
    (ha : (j = 0 → a = s) ∧ (j = 1 → a = d + s) ∧ (2 ≤ j → a = 2 * d + j - 2))
    (hb : (j = 0 → b = d + s) ∧ (1 ≤ j → b = 2 * d + j - 1)) :
    (if trapFar d s j (trapNb n d s p A x q) then 1 else 0) +
      (if x = b ∧ q = (if x + 1 = n then 0 else A x) then 1 else 0) =
    (if trapFar d s j x then 1 else 0) +
      (if x = a ∧ q = (if x < d then p else 1 - A x) then 1 else 0) := by
  have h1 := hA x
  simp only [show ¬ x < d by omega, ite_false, trapFar_iff]
  by_cases c2 : x = d + s
  · rw [show trapDeg n d s x = 2 by unfold trapDeg; split_ifs <;> omega] at hq
    simp only [show ¬ x + 1 = n by omega, ite_false]
    by_cases c : q = A x
    · rw [show trapNb n d s p A x q = s by unfold trapNb; split_ifs <;> omega]
      refine ite_up (by omega) ?_ (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
    · rw [show trapNb n d s p A x q = 2 * d by unfold trapNb; split_ifs <;> omega]
      refine ite_down (by omega) ?_ (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
  by_cases c3 : x < 2 * d
  · rw [show trapNb n d s p A x q = x - d by unfold trapNb; split_ifs <;> omega]
    refine ite_down (by omega) ?_ (by omega)
    rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
  by_cases c4 : x + 1 = n
  · rw [show trapDeg n d s x = 1 by unfold trapDeg; split_ifs <;> omega] at hq
    rw [show trapNb n d s p A x q = x - 1 by unfold trapNb; split_ifs <;> omega]
    simp only [c4, ite_true]
    refine ite_up (by omega) ?_ (by omega)
    rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
  rw [show trapDeg n d s x = 2 by unfold trapDeg; split_ifs <;> omega] at hq
  simp only [c4, ite_false]
  by_cases c : q = A x
  · by_cases c5 : x = 2 * d
    · rw [show trapNb n d s p A x q = d + s by unfold trapNb; split_ifs <;> omega]
      refine ite_up (by omega) ?_ (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
    · rw [show trapNb n d s p A x q = x - 1 by unfold trapNb; split_ifs <;> omega]
      refine ite_up (by omega) ?_ (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega
  · rw [show trapNb n d s p A x q = x + 1 by unfold trapNb; split_ifs <;> omega]
    refine ite_down (by omega) ?_ (by omega)
    rcases Nat.eq_zero_or_pos j with h0 | h0 <;> constructor <;> intro h <;> omega

private theorem trap_bridge (hd : 2 ≤ d) (hn : 3 * d ≤ n) (hs : s < d) (hp : p < d)
    (hA : ∀ x, A x < 2) {j : ℕ} (hj : j < n - 2 * d + 1) {x q : ℕ} (hx : x < n)
    (hq : q < trapDeg n d s x) :
    (if trapFar d s j (trapNb n d s p A x q) then 1 else 0) +
      (if x = trapPath d s (j + 1) ∧ q = (if x + 1 = n then 0 else A x) then 1 else 0) =
    (if trapFar d s j x then 1 else 0) +
      (if x = trapPath d s j ∧ q = (if x < d then p else 1 - A x) then 1 else 0) := by
  have ha : (j = 0 → trapPath d s j = s) ∧ (j = 1 → trapPath d s j = d + s) ∧
      (2 ≤ j → trapPath d s j = 2 * d + j - 2) :=
    ⟨fun h => by subst h; rfl, fun h => by subst h; rfl, fun _ =>
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega))⟩
  have hb : (j = 0 → trapPath d s (j + 1) = d + s) ∧
      (1 ≤ j → trapPath d s (j + 1) = 2 * d + j - 1) :=
    ⟨fun h => by subst h; rfl, fun _ =>
      ((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans (by omega)⟩
  by_cases c : x < d
  · exact trap_bridge_clique hd hn hs hp c (hq.trans_eq (ite_eq_left c)) ha hb
  · exact trap_bridge_out hd hn hs hA hj hx (by omega) hq ha hb

end Trap

/-- **[Menc2017Rotor] Theorem 2.3, p. 3**, with the constant of its proof (p. 4).  For every
oblivious agent without the entry port and every `n` there is a port-numbered graph on `n` nodes on
which the agent needs at least `d²(d-1)` moves to visit all nodes, where `d = ⌊n/3⌋`. -/
theorem Menc2017Rotor_theorem_2_3 (f : PortFun) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : PortWorld, w.n = n ∧
      ∀ T, (∀ v, ∃ t ≤ T, (portWalk w f t).1 = v) → (n / 3) ^ 2 * (n / 3 - 1) ≤ T := by
  rcases Nat.lt_or_ge (n / 3) 2 with h6 | hd
  · obtain ⟨w, hw, -⟩ := Menc2017Rotor_theorem_2_2 f n hn
    refine ⟨w, hw, fun T _ => ?_⟩
    rw [show n / 3 - 1 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  have h3 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  generalize n / 3 = d at hd h3
  have hg : ∀ d k, 0 < d → portVal f d k < d := fun d k h => portVal_lt f h k
  -- the port out of the clique
  obtain ⟨p, hp, hpc⟩ : ∃ p < d, cnt (portVal f d) p (d * (d - 1)) ≤ d - 1 := by
    by_contra hc
    push Not at hc
    have h1 := cnt_sum (fun k => hg d k (by omega)) (d * (d - 1))
    have h2 : ∑ _q ∈ Finset.range d, d ≤
        ∑ q ∈ Finset.range d, cnt (portVal f d) q (d * (d - 1)) :=
      Finset.sum_le_sum fun q hq => by have := hc q (Finset.mem_range.1 hq); omega
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    have := Nat.le_of_mul_le_mul_left h2 (by omega)
    omega
  -- the clique node with few visits
  have hX := walk_lt (D := fun _ => d) (nb := cliqueNb p) (g := portVal f) (s := 0) (n := d)
    (by omega) (fun _ _ => by omega) hg (fun x hx q hq => by
      unfold cliqueNb; split_ifs <;> omega)
  obtain ⟨s, hs, hsc⟩ : ∃ s < d, (tableWalk (fun _ => d) (cliqueNb p) (portVal f) 0
      (d ^ 2 * (d - 1))).2 s ≤ d * (d - 1) := by
    by_contra hc
    push Not at hc
    have h1 := walk_sum hX (d ^ 2 * (d - 1))
    have h2 : ∑ _v ∈ Finset.range d, (d * (d - 1) + 1) ≤ ∑ v ∈ Finset.range d,
        (tableWalk (fun _ => d) (cliqueNb p) (portVal f) 0 (d ^ 2 * (d - 1))).2 v :=
      Finset.sum_le_sum fun v hv => hc v (Finset.mem_range.1 hv)
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    have h4 : d * (d * (d - 1) + 1) = d ^ 2 * (d - 1) + d := by ring
    omega
  set A : ℕ → ℕ := fun x =>
    majorPort (portVal f 2) (if x = d + s then n - 2 * d else n - 1 - x) with hAdef
  have hA : ∀ x, A x < 2 := fun x => majorPort_lt _ _
  have Tb := trapTable hd h3 hs hp hA
  refine ⟨Tb.world, rfl, fun T hT => ?_⟩
  obtain ⟨t, htT, ht⟩ := hT (⟨n - 1, by omega⟩ : Fin n)
  refine le_trans ?_ htT
  have hD : ∀ x < n, 0 < trapDeg n d s x := fun x hx => by
    unfold trapDeg; split_ifs <;> omega
  have hpos : (tableWalk (trapDeg n d s) (trapNb n d s p A) (portVal f) 0 t).1 = n - 1 :=
    (Tb.portWalk_eq hD f t).1.symm.trans (congrArg Fin.val ht)
  have hlt := walk_lt (g := portVal f) (s := 0) (show 0 < n by omega) hD hg Tb.lt
  have hedge := fun j (hj : j < n - 2 * d + 1) =>
    walk_edge (Far := trapFar d s j) (a := trapPath d s j) (b := trapPath d s (j + 1))
      (pa := fun x => if x < d then p else 1 - A x)
      (pb := fun x => if x + 1 = n then 0 else A x) hlt hD hg
      (by unfold trapFar; omega)
      (fun x hx q hq => trap_bridge hd h3 hs hp hA hj hx hq) t
  obtain ⟨J, hJt, -, hJ⟩ := trap_follow (n := n) (A := A) hd hs hp hg t
  have hexit : d * (d - 1) < (tableWalk (trapDeg n d s) (trapNb n d s p A) (portVal f) 0 t).2 s := by
    clear hJ hsc hlt
    generalize tableWalk (trapDeg n d s) (trapNb n d s p A) (portVal f) 0 t = c at *
    obtain ⟨x, E⟩ := c
    simp only at hpos hedge ⊢
    obtain ⟨r1, -⟩ := path_core (h := portVal f 2) (fun k => hg 2 k (by omega))
      (L := n - 2 * d + 1) (by omega) (fun j => E (trapPath d s j))
      (fun j => cnt (portVal f (trapDeg n d s (trapPath d s j)))
        (if trapPath d s j < d then p else 1 - A (trapPath d s j)) (E (trapPath d s j)))
      (fun j => cnt (portVal f (trapDeg n d s (trapPath d s j)))
        (if trapPath d s j + 1 = n then 0 else A (trapPath d s j)) (E (trapPath d s j)))
      (fun j hj => by
        have h := hedge j hj
        rw [ite_eq_left (show trapFar d s j x by unfold trapFar; omega)] at h
        exact h)
      (fun j h0 hj => by
        have hP : trapPath d s j = if j = 1 then d + s else 2 * d + j - 2 := ite_eq_right (by omega)
        have q1 : trapDeg n d s (trapPath d s j) = 2 := by
          rw [hP]; unfold trapDeg; split_ifs <;> omega
        have q2 : A (trapPath d s j) = majorPort (portVal f 2) (n - 2 * d + 1 - j) := by
          simp only [hAdef]
          congr 1
          rw [hP]; split_ifs <;> omega
        have q3 : ¬ trapPath d s j < d := by rw [hP]; split_ifs <;> omega
        have q4 : ¬ trapPath d s j + 1 = n := by rw [hP]; split_ifs <;> omega
        constructor <;> simp only [q1, q2, ite_eq_right q3, ite_eq_right q4])
    have q0 : trapPath d s 0 = s := rfl
    simp only [q0, ite_eq_left hs, show trapDeg n d s s = d from ite_eq_left hs] at r1
    by_contra hc
    have := cnt_mono (portVal f d) p (show E s ≤ d * (d - 1) by omega)
    omega
  rw [hJ s hs] at hexit
  by_contra hc
  have := walk_ex_mono (D := fun _ => d) (nb := cliqueNb p) (g := portVal f) (s := 0) s
    (show J ≤ d ^ 2 * (d - 1) by omega)
  omega

/-- **[Menc2017Rotor] Theorem 2.3 for the agents of the model**, from the uniform colouring: every
oblivious agent without the entry port, whether it solves the problem or not. -/
theorem Menc2017Rotor_theorem_2_3_agent (a : ObliviousPortAgent) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : PortWorld, w.n = n ∧
      ∀ T, a.1.CoveredBy w (a.1.uniform w) T → (n / 3) ^ 2 * (n / 3 - 1) ≤ T := by
  obtain ⟨f, hf⟩ := Menc2017Rotor_lemma_2_1 a
  obtain ⟨w, hw, h⟩ := Menc2017Rotor_theorem_2_3 f n hn
  exact ⟨w, hw, fun T hT => h T fun v =>
    let ⟨t, ht, e⟩ := hT v; ⟨t, ht, (hf w t).symm.trans e⟩⟩

/-! ## The rows -/

/-- **The lower-bound row**: every solver needs `Ω(n³)` moves.  It rests on Theorem 2.3 and on the
cover time of the solver, which exists because the solver covers the graph. -/
theorem lb_Menc2017Rotor_rotor_router_1_at_model :
    Claims.exploration_recolourable.obligation_lb_Menc2017Rotor_rotor_router_1
      model_rotor_router model_rotor_router_assumptions := by
  intro a hs
  refine ⟨54, by norm_num, fun N => ?_⟩
  obtain ⟨w, hw, h⟩ := Menc2017Rotor_theorem_2_3_agent a (3 * (N + 1)) (by omega)
  refine ⟨w, trivial, by change w.n ≥ N; omega, Or.inr ?_⟩
  obtain ⟨T, hT⟩ := (hs w trivial (a.1.uniform w)).covered
  have h2 := h _ (PortAgent.coveredBy_coverTime hT)
  have h3 : a.1.coverTime w (a.1.uniform w) ≤ model_rotor_router.time a w :=
    Finset.le_sup (f := fun c₀ => a.1.coverTime w c₀) (Finset.mem_univ _)
  change w.n ^ 3 ≤ _
  rw [hw]
  rw [show 3 * (N + 1) / 3 = N + 1 by omega, Nat.add_sub_cancel] at h2
  have h4 := h2.trans h3
  rcases N with _ | N
  · norm_num
  · nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]

/-- **The optimality row**: the rotor-router needs at most `n³` moves, and no solver does better than
`Ω(n³)`. -/
theorem optimal_time_rotor_router_at_model :
    Claims.exploration_recolourable.obligation_optimal_time_rotor_router
      model_rotor_router model_rotor_router_assumptions := by
  refine ⟨⟨rotorRouter, 0, ⟨pathThree, trivial, trivial⟩, trivial,
    fun w _ => bits_eq_zero rotorRouter w, ?_, fun w _ => rotorRouter_solves w⟩,
    NeedsOmegaTimeT.of_size (fun N => ⟨N, fun w hw => hw.trans (Nat.le_self_pow (by norm_num) _)⟩)
      lb_Menc2017Rotor_rotor_router_1_at_model⟩
  exact ⟨⟨1, fun w _ => by
    have h := rotorRouter_time_cube w
    change model_rotor_router.time rotorRouter w ≤ 1 * w.n ^ 3 + 1
    omega⟩,
    fun w _ => rotorRouter_timeBounded w⟩

end MobilityMatters.Survey.ExplorationRecolourable
