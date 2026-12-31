module

public import MobilityMatters.Survey.TreasureHunt.Advice.Walk

@[expose] public section

/-!
# Treasure hunt with advice: the level DFS of FindTreasure (hub task #2977, R1)

The search of [Miller2015Tradeoffs] (procedure TakeStep, p.8; Lemmas 3.2-3.3 p.9), read with a
selector of ports: `Dfs L sel` is a walker (`Advice/Walk.lean`) that runs a depth-first search
from its start with **progress levels** `0, …, L`.  At level `i` a node `v` of degree `d` is
*expanded* only if `i < L` and `v` was never expanded at a level `≤ i` (a table of the
expansions, by node label, the labels being injective); expanding it tries, in order, the
ports `p ∈ sel i d` with `p < d`: it leaves by `p`, arrives at level `i + 1`, and comes back by the
arrival port.  After the root's expansion it stays forever (so the register is bounded).

Correctness (Lemmas 3.2-3.3): a node reached at level `j` is at distance `≤ j`, so on a shortest
path `v_0, …, v_L` with `port i ∈ sel i (deg v_i)` the node `v_i` is expanded at level `i`, and
`v_L` (the treasure) is reached.  Cost: let `A_i` be the arrivals at level `i` (`A_0 = 1`).  At a
level where every `sel i d` has at most one port, `A_{i+1} ≤ A_i` (one expansion per arrival at
most); at another level `A_{i+1} ≤ Σ_v |sel i (deg v)| ≤ M` (each node expanded once per level).
So the forward moves number at most `L max(1, M)`, and at the arrival at `v_L` (depth `L`, so `L`
forward moves not yet undone) the walk has made at most `2 L max(1, M) - L` traversals.

**Construction.**  The search is written as a finite *program* (`Prog`: return, or move by a port
and continue with the observation made at the node entered), defined by structural recursion on
the number of levels left (`visit`, `loop`); the walker `progWalker` replays a program from the
history of its observations, kept in the register (`Encodable`).  `progWalker_run`: the walk of the
walker is the run of the program (`exec`), and stays once the program returns.  The program's data
carry, besides the expansion table, the list of arrival levels (ghost data for the count).

| Source | Lean | Status |
|---|---|---|
| a program over observations as a register walker (the adapter) | `Prog`, `exec`, `progWalker`, `progWalker_run` | PROVED |
| TakeStep (p.8) as a program | `visit`, `loop`, `dfsWalker` | DEFINED |
| Lemmas 3.2-3.3 (p.9) and the per-level counts of the FINDING note of #2977 | `visit_spec`, `loop_spec` | PROVED |
| TakeStep (p.8), Lemmas 3.2-3.3 (p.9), the cost count of the FINDING note of #2977 | `dfs_core` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceDfs

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-! ## Programs over observations, and the walker that replays them -/

/-- What the walker observes at a node: label, degree, arrival ports (as numbers). -/
abbrev Obs : Type := ℕ × ℕ × List ℕ

/-- A program with degree bound `D` returning a value of type `α`: return, or leave by a port and
continue with the observation made at the node entered. -/
inductive Prog (D : ℕ) (α : Type) : Type where
  | ret : α → Prog D α
  | move : Fin D → (Obs → Prog D α) → Prog D α

/-- Sequencing. -/
def Prog.bind {D : ℕ} {α β : Type} : Prog D α → (α → Prog D β) → Prog D β
  | .ret a, g => g a
  | .move p k, g => .move p fun o => Prog.bind (k o) g

/-- Feeding observations to a program: each move consumes one. -/
def Prog.feed {D : ℕ} {α : Type} : Prog D α → List Obs → Prog D α
  | .move _ k, o :: H => Prog.feed (k o) H
  | P, _ => P

/-- Feeding the empty list of observations leaves a program `P` unchanged, whatever its shape: no move consumes an observation. -/
theorem Prog.feed_nil {D : ℕ} {α : Type} (P : Prog D α) : P.feed [] = P := by cases P <;> rfl

/-- The observation made from the decision arguments. -/
def obsOf {D : ℕ} (lab deg : ℕ) (rev : Fin D → Fin D) : Obs :=
  (lab, deg, List.ofFn fun p : Fin D => (rev p).val)

/-- The observation at the node `v` of the instance `w`. -/
def obsAt (w : GraphAgentInstance) (v : Fin w.n) : Obs :=
  obsOf (w.nodeLabel v) (w.G.degree v) (arrAt w v)

/-- The program after the history of observations (the first one is the start's). -/
def feedTop {D : ℕ} {α : Type} (top : Obs → Prog D α) : List Obs → Prog D α
  | [] => top (0, 0, [])
  | o :: H => (top o).feed H

/-- The decision from the history `H`, the observation `o` and the residual program. -/
def stepOut {D : ℕ} {α : Type} (H : List Obs) (o : Obs) : Prog D α → ℕ × Option (Fin D)
  | .move p _ => (Encodable.encode (H ++ [o]), some p)
  | .ret _ => (Encodable.encode H, none)

/-- **The walker replaying a program**: the register holds the observations made so far. -/
def progWalker {α : Type} (top : (D : ℕ) → Obs → Prog D α) : Walker where
  init := Encodable.encode ([] : List Obs)
  dec D lab deg rev r :=
    stepOut ((Encodable.decode (α := List Obs) r).getD []) (obsOf lab deg rev)
      (feedTop (top D) ((Encodable.decode (α := List Obs) r).getD [] ++ [obsOf lab deg rev]))

/-- The run of a program on an instance from a node (moves as in `Walker.step`): the result, the
final node, and the nodes after each move. -/
def exec {α : Type} (w : GraphAgentInstance) : Prog w.D α → Fin w.n → α × Fin w.n × List (Fin w.n)
  | .ret a, v => (a, v, [])
  | .move p k, v =>
      ((exec w (k (obsAt w (walkTo w v (some p)))) (walkTo w v (some p))).1,
        (exec w (k (obsAt w (walkTo w v (some p)))) (walkTo w v (some p))).2.1,
        walkTo w v (some p) :: (exec w (k (obsAt w (walkTo w v (some p)))) (walkTo w v (some p))).2.2)

/-- Unfolding `exec` on a move `.move q K` from `v`: the run first leaves `v` by port `q` to `walkTo w v (some q)`, feeds the observation `obsAt w (walkTo w v (some q))` to `K`, and runs the resulting program from the entered node. The returned value and final node are those of that continuation run, and its list of entered nodes is headed by `walkTo w v (some q)`. -/
theorem exec_move {α : Type} (w : GraphAgentInstance) (q : Fin w.D) (K : Obs → Prog w.D α)
    (v : Fin w.n) :
    exec w (.move q K) v =
      ((exec w (K (obsAt w (walkTo w v (some q)))) (walkTo w v (some q))).1,
        (exec w (K (obsAt w (walkTo w v (some q)))) (walkTo w v (some q))).2.1,
        walkTo w v (some q) :: (exec w (K (obsAt w (walkTo w v (some q)))) (walkTo w v (some q))).2.2) :=
  rfl

/-- Running a bound program `P.bind g` from `v`: if `exec w P v = (a, u, π1)` and the program `g a` then runs from `u` as `exec w (g a) u = (b, x, π2)`, the bound program runs from `v` as `(b, x, π1 ++ π2)`. The result and final node come from the second run, and the lists of entered nodes are concatenated in order. -/
theorem exec_bind {α β : Type} {w : GraphAgentInstance} {g : α → Prog w.D β} {b : β}
    {x : Fin w.n} {π2 : List (Fin w.n)} :
    ∀ {P : Prog w.D α} {v : Fin w.n} {a : α} {u : Fin w.n} {π1 : List (Fin w.n)},
    exec w P v = (a, u, π1) → exec w (g a) u = (b, x, π2) →
    exec w (P.bind g) v = (b, x, π1 ++ π2) := by
  intro P
  induction P with
  | ret a' =>
    intro v a u π1 h1 h2
    simp only [exec, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    simpa [Prog.bind] using h2
  | move p k ih =>
    intro v a u π1 h1 h2
    rw [exec_move, Prod.mk.injEq, Prod.mk.injEq] at h1
    obtain ⟨h1a, h1b, h1c⟩ := h1
    have hr : exec w (k (obsAt w (walkTo w v (some p)))) (walkTo w v (some p)) =
        (a, u, (exec w (k (obsAt w (walkTo w v (some p)))) (walkTo w v (some p))).2.2) := by
      rw [← h1a, ← h1b]
    have := ih _ hr h2
    rw [← h1c]
    show exec w (.move p fun o => (k o).bind g) v = _
    rw [exec_move, this]
    rfl

/-- The decision of `progWalker top` at degree bound `D`, label `lab`, degree `deg` and reverse-port function `rev`, with register `Encodable.encode H`, is `stepOut H (obsOf lab deg rev) (feedTop (top D) (H ++ [obsOf lab deg rev]))`: the residual program is the top program fed by the history `H` together with the current observation. -/
theorem dec_eq {α : Type} (top : (D : ℕ) → Obs → Prog D α) (D lab deg : ℕ)
    (rev : Fin D → Fin D) (H : List Obs) :
    (progWalker top).dec D lab deg rev (Encodable.encode H) =
      stepOut H (obsOf lab deg rev) (feedTop (top D) (H ++ [obsOf lab deg rev])) := by
  simp only [progWalker, Encodable.encodek, Option.getD_some]

/-- One more step of a walk: `S.run w (t + 1)` is `S.step w` applied to `S.run w t`, for any walker `S`, instance `w` and time `t`. -/
theorem run_succ (S : Walker) (w : GraphAgentInstance) (t : ℕ) :
    S.run w (t + 1) = S.step w (S.run w t) :=
  Function.iterate_succ_apply' _ _ _

/-- The walker follows the program from any point of its replay. -/
theorem progWalker_gen {α : Type} (top : (D : ℕ) → Obs → Prog D α) (w : GraphAgentInstance) :
    ∀ (P : Prog w.D α) (v : Fin w.n) (Hp : List Obs) (t0 : ℕ),
    (∀ M, feedTop (top w.D) (Hp ++ obsAt w v :: M) = P.feed M) →
    (progWalker top).run w t0 = (v, Encodable.encode Hp) →
    (∀ s x, (exec w P v).2.2[s]? = some x → ((progWalker top).run w (t0 + s + 1)).1 = x) ∧
    (∀ s, (progWalker top).run w (t0 + (exec w P v).2.2.length + s) =
      (progWalker top).run w (t0 + (exec w P v).2.2.length)) := by
  intro P
  induction P with
  | ret a =>
    intro v Hp t0 hfed hrun
    have hd : (progWalker top).dec w.D (w.nodeLabel v) (w.G.degree v) (arrAt w v)
        (Encodable.encode Hp) = (Encodable.encode Hp, none) := by
      rw [dec_eq]
      have h := hfed []
      rw [Prog.feed_nil] at h
      change stepOut Hp (obsAt w v) (feedTop (top w.D) (Hp ++ [obsAt w v])) = _
      rw [h]
      rfl
    have hst : (progWalker top).step w (v, Encodable.encode Hp) = (v, Encodable.encode Hp) :=
      step_eq _ w v _ _ none hd
    have hc : ∀ s, (progWalker top).run w (t0 + s) = (v, Encodable.encode Hp) := by
      intro s
      induction s with
      | zero => exact hrun
      | succ s ihs => rw [← Nat.add_assoc, run_succ, ihs, hst]
    refine ⟨fun s x hs => ?_, fun s => ?_⟩
    · simp [exec] at hs
    · show (progWalker top).run w (t0 + 0 + s) = (progWalker top).run w (t0 + 0)
      rw [Nat.add_zero, hc, hrun]
  | move p k ih =>
    intro v Hp t0 hfed hrun
    have hd : (progWalker top).dec w.D (w.nodeLabel v) (w.G.degree v) (arrAt w v)
        (Encodable.encode Hp) = (Encodable.encode (Hp ++ [obsAt w v]), some p) := by
      rw [dec_eq]
      have h := hfed []
      rw [Prog.feed_nil] at h
      change stepOut Hp (obsAt w v) (feedTop (top w.D) (Hp ++ [obsAt w v])) = _
      rw [h]
      rfl
    have hrun' : (progWalker top).run w (t0 + 1) =
        (walkTo w v (some p), Encodable.encode (Hp ++ [obsAt w v])) := by
      rw [run_succ, hrun, step_eq _ w v _ _ _ hd]
    have hfed' : ∀ M, feedTop (top w.D) ((Hp ++ [obsAt w v]) ++
        obsAt w (walkTo w v (some p)) :: M) = (k (obsAt w (walkTo w v (some p)))).feed M := by
      intro M
      rw [List.append_assoc, List.singleton_append]
      exact hfed _
    obtain ⟨ih1, ih2⟩ := ih _ _ _ _ hfed' hrun'
    rw [exec_move]
    refine ⟨fun s x hs => ?_, fun s => ?_⟩
    · cases s with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
        rw [Nat.add_zero, hrun', hs]
      | succ s =>
        simp only [List.getElem?_cons_succ] at hs
        have := ih1 s x hs
        rwa [show t0 + 1 + s + 1 = t0 + (s + 1) + 1 by omega] at this
    · simp only [List.length_cons]
      have := ih2 s
      rwa [show t0 + 1 + (exec w (k (obsAt w (walkTo w v (some p))))
        (walkTo w v (some p))).2.2.length = t0 + ((exec w (k (obsAt w (walkTo w v (some p))))
        (walkTo w v (some p))).2.2.length + 1) by omega] at this

/-- The source of the hunt. -/
abbrev src (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, w.hteam⟩

/-- **The adapter**: the walk of `progWalker top` is the run of the program from the start, and it
stays once the program has returned. -/
theorem progWalker_run {α : Type} (top : (D : ℕ) → Obs → Prog D α) (w : GraphAgentInstance) :
    (∀ s x, (exec w (top w.D (obsAt w (src w))) (src w)).2.2[s]? = some x →
      ((progWalker top).run w (s + 1)).1 = x) ∧
    (∀ s, (progWalker top).run w ((exec w (top w.D (obsAt w (src w))) (src w)).2.2.length + s) =
      (progWalker top).run w (exec w (top w.D (obsAt w (src w))) (src w)).2.2.length) := by
  obtain ⟨h1, h2⟩ := progWalker_gen top w (top w.D (obsAt w (src w))) (src w) [] 0
    (fun M => rfl) rfl
  refine ⟨fun s x hs => ?_, fun s => ?_⟩
  · have := h1 s x hs
    rwa [Nat.zero_add] at this
  · have := h2 s
    rwa [Nat.zero_add] at this

/-! ## The level DFS as a program -/

/-- The data of the search: the expansions `(label, level, degree)` and the arrival levels. -/
abbrev Dat : Type := List (ℕ × ℕ × ℕ) × List ℕ

/-- The node of label `lab` was expanded at a level `≤ ℓ`. -/
def expd (E : List (ℕ × ℕ × ℕ)) (lab ℓ : ℕ) : Bool :=
  E.any fun e => decide (e.1 = lab ∧ e.2.1 ≤ ℓ)

/-- Move back by the port `r` (if it is a port), then continue. -/
def back {D : ℕ} (r : ℕ) (P : Prog D Dat) : Prog D Dat :=
  if h : r < D then .move ⟨r, h⟩ fun _ => P else P

/-- The expansion loop at a node of observation `o` and level `ℓ`: for each listed port below
the degree, go there (logging an arrival at `ℓ + 1`), run `child` there, and come back. -/
def loop {D : ℕ} (child : Dat → Obs → Prog D Dat) (ℓ : ℕ) (o : Obs) : List ℕ → Dat → Prog D Dat
  | [], d => .ret d
  | p :: ps, d =>
    if h : p < o.2.1 ∧ p < D then
      .move ⟨p, h.2⟩ fun o' => (child (d.1, (ℓ + 1) :: d.2) o').bind fun d' =>
        back (o.2.2.getD p 0) (loop child ℓ o ps d')
    else loop child ℓ o ps d

/-- **TakeStep**: the arrival at a node of observation `o` at level `ℓ`, with `k` levels left:
expand it unless `k = 0` or it was expanded at a level `≤ ℓ`. -/
def visit (D : ℕ) (sel : ℕ → ℕ → List ℕ) : ℕ → ℕ → Dat → Obs → Prog D Dat
  | 0, _, d, _ => .ret d
  | k + 1, ℓ, d, o =>
    if expd d.1 o.1 ℓ then .ret d
    else loop (visit D sel k (ℓ + 1)) ℓ o (sel ℓ o.2.1) ((o.1, ℓ, o.2.1) :: d.1, d.2)

/-- **The level DFS walker.** -/
def dfsWalker (L : ℕ) (sel : ℕ → ℕ → List ℕ) : Walker :=
  progWalker fun D o => visit D sel L 0 ([], []) o

/-! ## Facts on the run -/

/-- Membership in the expansion table `E`: `expd E lab ℓ` is `true` exactly when some entry `e ∈ E` has label `e.1 = lab` and level `e.2.1 ≤ ℓ`. -/
theorem expd_iff (E : List (ℕ × ℕ × ℕ)) (lab ℓ : ℕ) :
    expd E lab ℓ = true ↔ ∃ e ∈ E, e.1 = lab ∧ e.2.1 ≤ ℓ := by
  simp [expd]

/-- The arrival-port list in `obsAt w v`, read at `p` with default `0`, is the reverse port `(w.G.rev v ⟨p, hp⟩).val`. The hypothesis `hp : p < w.D` puts `p` in range of the list of all `Fin w.D` ports, so the default is not used; `hpd : p < w.G.degree v` makes `p` a valid port, where the engine shows the reverse port. -/
theorem getD_rev (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree v) :
    (obsAt w v).2.2.getD p 0 = (w.G.rev v ⟨p, hp⟩).val := by
  simp [obsAt, obsOf, arrAt, hp, hpd]

/-- Moving back by the reverse port of `p` and then running `P`: under `hp : p.val < w.G.degree v`, the reverse port is a valid port at the neighbour `w.G.nbr v p` and leads back to `v`. Hence, if `exec w P v = (a, u, π)`, then `exec w (back (w.G.rev v p).val P) (w.G.nbr v p) = (a, u, v :: π)`: same result and final node as `P` from `v`, with `v` prepended to the list of entered nodes. -/
theorem exec_back (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) (P : Prog w.D Dat) {a : Dat} {u : Fin w.n}
    {π : List (Fin w.n)} (h : exec w P v = (a, u, π)) :
    exec w (back (w.G.rev v p).val P) (w.G.nbr v p) = (a, u, v :: π) := by
  have hw : walkTo w (w.G.nbr v p) (some ⟨(w.G.rev v p).val, (w.G.rev v p).isLt⟩) = v := by
    simp only [walkTo, Fin.eta]
    rw [ite_eq_left (w.G.rev_valid v p hp)]
    exact w.G.rev_spec v p hp
  unfold back
  rw [dite_eq_left (w.G.rev v p).isLt, exec_move, hw, h]

/-- `v` is reached from the source by a walk of length `≤ ℓ`. -/
def Reach (w : GraphAgentInstance) (v : Fin w.n) (ℓ : ℕ) : Prop :=
  ∃ q : w.H.Walk (src w) v, q.length ≤ ℓ

/-- A node reached within `ℓ` steps: if `h : Reach w v ℓ`, i.e. there is a walk `q` from `src w` to `v` with `q.length ≤ ℓ`, then the graph distance `w.H.dist (src w) v` is at most `ℓ`. -/
theorem reach_dist {w : GraphAgentInstance} {v : Fin w.n} {ℓ : ℕ} (h : Reach w v ℓ) : w.H.dist (src w) v ≤ ℓ := by
  obtain ⟨q, hq⟩ := h
  exact (SimpleGraph.dist_le q).trans hq

/-- Extending a bounded walk by one port: if `h : Reach w v ℓ` and `hp : p.val < w.G.degree v` makes `p` a port at `v`, then the neighbour `w.G.nbr v p` is reached within `ℓ + 1` steps, by appending the edge from `v` to that neighbour to the walk witnessing `h`. -/
theorem reach_succ {w : GraphAgentInstance} {v : Fin w.n} {ℓ : ℕ} {p : Fin w.D} (h : Reach w v ℓ)
    (hp : p.val < w.G.degree v) : Reach w (w.G.nbr v p) (ℓ + 1) := by
  obtain ⟨q, hq⟩ := h
  have hadj : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
  exact ⟨q.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- Every expansion is of a node at distance `≤` its level `< L`, with its degree. -/
def TabOk (w : GraphAgentInstance) (L : ℕ) (E : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∃ u, w.nodeLabel u = e.1 ∧ e.2.2 = w.G.degree u ∧ w.H.dist (src w) u ≤ e.2.1 ∧
    e.2.1 < L

/-- At each level, the expanded labels are distinct. -/
def TabNd (E : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ j, ((E.filter fun e => decide (e.2.1 = j)).map Prod.fst).Nodup

/-- The expansions at level `j`. -/
def cnt (X : List (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ := (X.filter fun x => decide (x.2.1 = j)).length

/-- The ports selected over the expansions at level `j`. -/
def S (sel : ℕ → ℕ → List ℕ) (X : List (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((X.filter fun x => decide (x.2.1 = j)).map fun x => (sel j x.2.2).length).sum

/-- Counting entries at level `j`: `cnt (X ++ Z) j`, the number of entries of `X ++ Z` whose level `x.2.1` equals `j`, is `cnt X j + cnt Z j`. -/
theorem cnt_append (X Z : List (ℕ × ℕ × ℕ)) (j : ℕ) : cnt (X ++ Z) j = cnt X j + cnt Z j := by
  simp [cnt, List.filter_append]

/-- Summing selected ports at level `j`: `S sel (X ++ Z) j`, the sum over entries of `X ++ Z` with level `x.2.1 = j` of `(sel j x.2.2).length`, is `S sel X j + S sel Z j`. -/
theorem S_append (sel : ℕ → ℕ → List ℕ) (X Z : List (ℕ × ℕ × ℕ)) (j : ℕ) :
    S sel (X ++ Z) j = S sel X j + S sel Z j := by
  simp [S, List.filter_append]

theorem cnt_single (a ℓ d j : ℕ) : cnt [(a, ℓ, d)] j = if ℓ = j then 1 else 0 := by
  by_cases h : ℓ = j <;> simp [cnt, h]

theorem S_single (sel : ℕ → ℕ → List ℕ) (a ℓ d j : ℕ) :
    S sel [(a, ℓ, d)] j = if ℓ = j then (sel ℓ d).length else 0 := by
  by_cases h : ℓ = j
  · subst h; simp [S]
  · simp [S, h]

theorem count_single (a j : ℕ) : [a].count j = if a = j then 1 else 0 := by
  by_cases h : a = j <;> simp [h]

/-- The node `x` was entered at an index `t` after which at least `L - ℓ` moves were made down to
the current level `ℓ`. -/
def Hit {α : Type} (x : α) (L : ℕ) (σ : List α) (ℓ : ℕ) : Prop :=
  ∃ t, σ[t]? = some x ∧ t + 1 + L ≤ σ.length + ℓ

theorem hit_mono {α : Type} {x : α} {L : ℕ} {σ τ : List α} {ℓ ℓ' : ℕ} (h : Hit x L σ ℓ)
    (hle : σ.length + ℓ ≤ σ.length + τ.length + ℓ') : Hit x L (σ ++ τ) ℓ' := by
  obtain ⟨t, ht, hl⟩ := h
  have htl : t < σ.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at ht
    exact absurd ht (by simp)
  refine ⟨t, by rw [List.getElem?_append_left htl]; exact ht, ?_⟩
  rw [List.length_append]
  omega

theorem hit_last {α : Type} (x : α) (L : ℕ) (σ : List α) : Hit x L (σ ++ [x]) L :=
  ⟨σ.length, by simp, by simp⟩

/-- The pending obligations: an expansion of `path i` (`lo ≤ i < L`) at a level `≤ i` means
that the treasure was hit. -/
def Pend (w : GraphAgentInstance) (path : ℕ → Fin w.n) (L lo : ℕ) (E : List (ℕ × ℕ × ℕ))
    (σ : List (Fin w.n)) (ℓ : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < L → ∀ e ∈ E, e.1 = w.nodeLabel (path i) → e.2.1 ≤ i →
    Hit (path L) L σ ℓ

theorem pend_mono {w : GraphAgentInstance} {path : ℕ → Fin w.n} {L lo : ℕ} {E : List (ℕ × ℕ × ℕ)}
    {σ τ : List (Fin w.n)} {ℓ ℓ' : ℕ} (h : Pend w path L lo E σ ℓ)
    (hle : σ.length + ℓ ≤ σ.length + τ.length + ℓ') : Pend w path L lo E (σ ++ τ) ℓ' :=
  fun i h1 h2 e he he1 he2 => hit_mono (h i h1 h2 e he he1 he2) hle

/-- The specification of `visit` with `k` levels left. -/
def VisitSpec (w : GraphAgentInstance) (L : ℕ) (sel : ℕ → ℕ → List ℕ) (path : ℕ → Fin w.n)
    (k : ℕ) : Prop :=
  ∀ ℓ (v : Fin w.n) (E : List (ℕ × ℕ × ℕ)) (A : List ℕ) (σ : List (Fin w.n)),
    ℓ + k = L → Reach w v ℓ → TabOk w L E → TabNd E → Pend w path L ℓ E σ ℓ →
    (ℓ = 0 ∨ ∃ σ0, σ = σ0 ++ [v]) →
    ∃ X Y π, exec w (visit w.D sel k ℓ (E, A) (obsAt w v)) v = ((X ++ E, Y ++ A), v, π) ∧
      π.length = 2 * Y.length ∧ (∀ y ∈ Y, ℓ < y ∧ y ≤ L) ∧ (∀ x ∈ X, ℓ ≤ x.2.1) ∧
      (∀ j, Y.count (j + 1) ≤ S sel X j) ∧
      (∀ j, cnt X j ≤ Y.count j + if j = ℓ then 1 else 0) ∧
      TabOk w L (X ++ E) ∧ TabNd (X ++ E) ∧ Pend w path L ℓ (X ++ E) (σ ++ π) ℓ ∧
      (v = path ℓ → 0 < L → Hit (path L) L (σ ++ π) ℓ)

theorem loop_spec {w : GraphAgentInstance} {L : ℕ} {sel : ℕ → ℕ → List ℕ} {path : ℕ → Fin w.n} {port : ℕ → Fin w.D}
    (hport : ∀ i < L, (port i).val < w.G.degree (path i) ∧
      (port i).val ∈ sel i (w.G.degree (path i)) ∧ w.G.nbr (path i) (port i) = path (i + 1))
    (k ℓ : ℕ) (hk : ℓ + 1 + k = L) (ih : VisitSpec w L sel path k) (v : Fin w.n)
    (hv : Reach w v ℓ) :
    ∀ (ps : List ℕ) (E : List (ℕ × ℕ × ℕ)) (A : List ℕ) (σ : List (Fin w.n)),
    TabOk w L E → TabNd E → Pend w path L (ℓ + 1) E σ ℓ →
    ∃ X Y π, exec w (loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) ps (E, A)) v =
        ((X ++ E, Y ++ A), v, π) ∧
      π.length = 2 * Y.length ∧ (∀ y ∈ Y, ℓ < y ∧ y ≤ L) ∧ (∀ x ∈ X, ℓ < x.2.1) ∧
      (∀ j, Y.count (j + 1) ≤ (if j = ℓ then ps.length else 0) + S sel X j) ∧
      (∀ j, cnt X j ≤ Y.count j) ∧
      TabOk w L (X ++ E) ∧ TabNd (X ++ E) ∧ Pend w path L (ℓ + 1) (X ++ E) (σ ++ π) ℓ ∧
      (v = path ℓ → (port ℓ).val ∈ ps → Hit (path L) L (σ ++ π) ℓ) := by
  intro ps
  induction ps with
  | nil =>
    intro E A σ hE hN hP
    refine ⟨[], [], [], rfl, rfl, by simp, by simp, by simp, by intro j; simp [cnt],
      by simpa using hE, by simpa using hN, by simpa using hP, by simp⟩
  | cons p ps ihps =>
    intro E A σ hE hN hP
    by_cases h : p < (obsAt w v).2.1 ∧ p < w.D
    · have hpd : p < w.G.degree v := h.1
      have hc : walkTo w v (some ⟨p, h.2⟩) = w.G.nbr v ⟨p, h.2⟩ := by
        simp only [walkTo]
        rw [ite_eq_left hpd]
      have hrc : Reach w (w.G.nbr v ⟨p, h.2⟩) (ℓ + 1) := reach_succ hv hpd
      obtain ⟨Xc, Yc, πc, hec, hlc, hYc, hXc, hcc, hnc, hEc, hNc, hPc, hHc⟩ :=
        ih (ℓ + 1) (w.G.nbr v ⟨p, h.2⟩) E ((ℓ + 1) :: A) (σ ++ [w.G.nbr v ⟨p, h.2⟩])
          (by omega) hrc hE hN (pend_mono hP (by simp; omega)) (Or.inr ⟨σ, rfl⟩)
      obtain ⟨Xr, Yr, πr, her, hlr, hYr, hXr, hcr, hnr, hEr, hNr, hPr, hHr⟩ :=
        ihps (Xc ++ E) (Yc ++ (ℓ + 1) :: A) (σ ++ [w.G.nbr v ⟨p, h.2⟩] ++ πc ++ [v]) hEc hNc
          (pend_mono hPc (by simp; omega))
      have hback : exec w (back ((obsAt w v).2.2.getD p 0)
          (loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) ps (Xc ++ E, Yc ++ (ℓ + 1) :: A)))
          (w.G.nbr v ⟨p, h.2⟩) =
          ((Xr ++ (Xc ++ E), Yr ++ (Yc ++ (ℓ + 1) :: A)), v, v :: πr) := by
        rw [getD_rev w v p h.2 hpd]
        exact exec_back w v ⟨p, h.2⟩ hpd _ her
      have hbind := exec_bind (g := fun d' => back ((obsAt w v).2.2.getD p 0)
          (loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) ps d')) hec hback
      have hloop : loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) (p :: ps) (E, A) =
          Prog.move ⟨p, h.2⟩ fun o' => (visit w.D sel k (ℓ + 1) (E, (ℓ + 1) :: A) o').bind
            fun d' => back ((obsAt w v).2.2.getD p 0)
              (loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) ps d') := by
        simp only [loop]
        rw [dite_eq_left h]
      have hex : exec w (loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) (p :: ps) (E, A)) v =
          ((Xr ++ (Xc ++ E), Yr ++ (Yc ++ (ℓ + 1) :: A)), v,
            w.G.nbr v ⟨p, h.2⟩ :: (πc ++ v :: πr)) := by
        rw [hloop, exec_move, hc]
        simp only [hbind]
      have e1 : σ ++ [w.G.nbr v ⟨p, h.2⟩] ++ πc ++ [v] ++ πr =
          σ ++ w.G.nbr v ⟨p, h.2⟩ :: (πc ++ v :: πr) := by simp
      refine ⟨Xr ++ Xc, Yr ++ Yc ++ [ℓ + 1], w.G.nbr v ⟨p, h.2⟩ :: (πc ++ v :: πr), ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hex]; simp
      · simp only [List.length_cons, List.length_append, List.length_nil, hlc, hlr]; omega
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with (hy | hy) | hy
        · exact hYr y hy
        · have := hYc y hy; omega
        · subst hy; omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hXr x hx
        · have := hXc x hx; omega
      · intro j
        have h1 := hcr j
        have h2 := hcc j
        rw [S_append, List.count_append, List.count_append, count_single, List.length_cons]
        split_ifs at h1 ⊢ <;> omega
      · intro j
        have h1 := hnr j
        have h2 := hnc j
        rw [cnt_append, List.count_append, List.count_append, count_single]
        split_ifs at h2 ⊢ <;> omega
      · rw [List.append_assoc]; exact hEr
      · rw [List.append_assoc]; exact hNr
      · rw [List.append_assoc, ← e1]; exact hPr
      · intro hvp hmem
        rcases List.mem_cons.1 hmem with h0 | h0
        · have hℓ : ℓ < L := by omega
          have hq : port ℓ = ⟨p, h.2⟩ := Fin.ext h0
          have hcp : w.G.nbr v ⟨p, h.2⟩ = path (ℓ + 1) := by
            rw [← hq, hvp]; exact (hport ℓ hℓ).2.2
          have := hit_mono (τ := v :: πr) (ℓ' := ℓ) (hHc hcp (by omega)) (by simp; omega)
          simpa using this
        · rw [← e1]; exact hHr hvp h0
    · have hloop : loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) (p :: ps) (E, A) =
          loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) ps (E, A) := by
        simp only [loop]
        rw [dite_eq_right h]
      obtain ⟨X, Y, π, he, hl, hY, hX, hc, hn, hE', hN', hP', hH⟩ := ihps E A σ hE hN hP
      refine ⟨X, Y, π, by rw [hloop]; exact he, hl, hY, hX, ?_, hn, hE', hN', hP', ?_⟩
      · intro j
        have := hc j
        rw [List.length_cons]
        split_ifs at this ⊢ <;> omega
      · intro hvp hmem
        rcases List.mem_cons.1 hmem with h0 | h0
        · exfalso
          apply h
          have hℓ : ℓ < L := by omega
          subst hvp
          refine ⟨?_, ?_⟩
          · rw [← h0]; exact (hport ℓ hℓ).1
          · rw [← h0]; exact (port ℓ).isLt
        · exact hH hvp h0

theorem visit_spec {w : GraphAgentInstance} {L : ℕ} {sel : ℕ → ℕ → List ℕ} {path : ℕ → Fin w.n} {port : ℕ → Fin w.D}
    (hd : ∀ i ≤ L, w.H.dist (src w) (path i) = i)
    (hport : ∀ i < L, (port i).val < w.G.degree (path i) ∧
      (port i).val ∈ sel i (w.G.degree (path i)) ∧ w.G.nbr (path i) (port i) = path (i + 1)) :
    ∀ k, VisitSpec w L sel path k := by
  intro k
  induction k with
  | zero =>
    intro ℓ v E A σ hk hv hE hN hP hσ
    have hℓ : ℓ = L := by omega
    refine ⟨[], [], [], rfl, rfl, by simp, by simp, by simp, by intro j; simp [cnt],
      by simpa using hE, by simpa using hN, ?_, ?_⟩
    · intro i hi1 hi2; omega
    · intro hvp hL
      rcases hσ with h0 | ⟨σ0, rfl⟩
      · omega
      · subst hℓ
        subst hvp
        simpa using hit_last (path ℓ) ℓ σ0
  | succ k ih =>
    intro ℓ v E A σ hk hv hE hN hP hσ
    have hvis : visit w.D sel (k + 1) ℓ (E, A) (obsAt w v) =
        if expd E (w.nodeLabel v) ℓ = true then .ret (E, A) else
          loop (visit w.D sel k (ℓ + 1)) ℓ (obsAt w v) (sel ℓ (w.G.degree v))
            ((w.nodeLabel v, ℓ, w.G.degree v) :: E, A) := rfl
    by_cases hx : expd E (w.nodeLabel v) ℓ = true
    · rw [hvis, ite_eq_left hx]
      refine ⟨[], [], [], rfl, rfl, by simp, by simp, by simp, by intro j; simp [cnt],
        by simpa using hE, by simpa using hN, by simpa using hP, ?_⟩
      intro hvp _
      obtain ⟨e, he, he1, he2⟩ := (expd_iff _ _ _).1 hx
      have := hP ℓ le_rfl (by omega) e he (by rw [he1, hvp]) he2
      simpa using this
    · rw [hvis, ite_eq_right hx]
      have hℓL : ℓ < L := by omega
      have hE1 : TabOk w L ((w.nodeLabel v, ℓ, w.G.degree v) :: E) := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨v, rfl, rfl, reach_dist hv, hℓL⟩
        · exact hE e he
      have hN1 : TabNd ((w.nodeLabel v, ℓ, w.G.degree v) :: E) := by
        intro j
        rw [List.filter_cons]
        split_ifs with hj
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hN j⟩
          intro hmem
          apply hx
          rw [expd_iff]
          obtain ⟨e, hef, he⟩ := List.mem_map.1 hmem
          obtain ⟨he', hej⟩ := List.mem_filter.1 hef
          simp only [decide_eq_true_eq] at hj hej
          exact ⟨e, he', he, by omega⟩
        · exact hN j
      have hP1 : Pend w path L (ℓ + 1) ((w.nodeLabel v, ℓ, w.G.degree v) :: E) σ ℓ := by
        intro i hi1 hi2 e he he1 he2
        rcases List.mem_cons.1 he with rfl | he
        · exfalso
          have hvi : v = path i := w.nodeLabel.injective he1
          have h1 := reach_dist hv
          rw [hvi, hd i (by omega)] at h1
          omega
        · exact hP i (by omega) hi2 e he he1 he2
      obtain ⟨X, Y, π, hex, hl, hY, hX, hc, hn, hE', hN', hP', hH⟩ :=
        loop_spec hport k ℓ (by omega) ih v hv (sel ℓ (w.G.degree v))
          ((w.nodeLabel v, ℓ, w.G.degree v) :: E) A σ hE1 hN1 hP1
      have eX : X ++ [(w.nodeLabel v, ℓ, w.G.degree v)] ++ E =
          X ++ (w.nodeLabel v, ℓ, w.G.degree v) :: E := by simp
      have hmem : v = path ℓ → (port ℓ).val ∈ sel ℓ (w.G.degree v) := by
        intro hvp; rw [hvp]; exact (hport ℓ hℓL).2.1
      refine ⟨X ++ [(w.nodeLabel v, ℓ, w.G.degree v)], Y, π, ?_, hl, hY, ?_, ?_, ?_,
        by rw [eX]; exact hE', by rw [eX]; exact hN', ?_, fun hvp _ => hH hvp (hmem hvp)⟩
      · rw [hex, eX]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := hX x hx; omega
        · rw [List.mem_singleton] at hx; subst hx; exact le_rfl
      · intro j
        have := hc j
        rw [S_append, S_single]
        split_ifs at this ⊢ <;> omega
      · intro j
        have := hn j
        rw [cnt_append, cnt_single]
        split_ifs with h1 h2 h2 <;> omega
      · intro i hi1 hi2 e he he1 he2
        rw [eX] at he
        by_cases hi : ℓ + 1 ≤ i
        · exact hP' i hi hi2 e he he1 he2
        · have hiℓ : i = ℓ := by omega
          subst hiℓ
          rcases List.mem_append.1 he with he | he
          · have := hX e he; omega
          · rcases List.mem_cons.1 he with rfl | he
            · have hvp : v = path i := w.nodeLabel.injective he1
              exact hH hvp (hmem hvp)
            · exact hit_mono (hP i le_rfl hi2 e he he1 he2) (by simp)

/-! ## The counts -/

theorem sum_le_filter {w : GraphAgentInstance} (g : ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ × ℕ), (l.map Prod.fst).Nodup →
    (∀ x ∈ l, ∃ u, w.nodeLabel u = x.1 ∧ x.2.2 = w.G.degree u) →
    (l.map fun x => g x.2.2).sum ≤
      ∑ u ∈ Finset.univ.filter (fun u => w.nodeLabel u ∈ l.map Prod.fst), g (w.G.degree u)
  | [], _, _ => by simp
  | x :: l, hnd, hx => by
    obtain ⟨u, hu1, hu2⟩ := hx x List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_le_filter g l hnd.2 (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hsub : insert u (Finset.univ.filter (fun u => w.nodeLabel u ∈ l.map Prod.fst)) ⊆
        Finset.univ.filter (fun u => w.nodeLabel u ∈ (x :: l).map Prod.fst) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons,
        List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · left; exact hu1
      · right; exact hy
    have hnot : u ∉ Finset.univ.filter (fun u => w.nodeLabel u ∈ l.map Prod.fst) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hu1]; exact hnd.1
    calc ((x :: l).map fun x => g x.2.2).sum = g x.2.2 + (l.map fun x => g x.2.2).sum := by simp
      _ ≤ g (w.G.degree u) + ∑ u ∈ Finset.univ.filter
            (fun u => w.nodeLabel u ∈ l.map Prod.fst), g (w.G.degree u) := by
          rw [hu2]; exact Nat.add_le_add_left ih _
      _ = ∑ u ∈ insert u (Finset.univ.filter (fun u => w.nodeLabel u ∈ l.map Prod.fst)),
            g (w.G.degree u) := (Finset.sum_insert (f := fun y => g (w.G.degree y)) hnot).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem S_le_univ {w : GraphAgentInstance} {L : ℕ} (sel : ℕ → ℕ → List ℕ) (X : List (ℕ × ℕ × ℕ)) (hE : TabOk w L X)
    (hN : TabNd X) (j : ℕ) : S sel X j ≤ ∑ v : Fin w.n, (sel j (w.G.degree v)).length := by
  refine (sum_le_filter (fun d => (sel j d).length) _ (hN j) ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro x hx
  obtain ⟨u, h1, h2, -⟩ := hE x (List.mem_filter.1 hx).1
  exact ⟨u, h1, h2⟩

theorem S_le_cnt (sel : ℕ → ℕ → List ℕ) (X : List (ℕ × ℕ × ℕ)) (j : ℕ)
    (h : ∀ d, (sel j d).length ≤ 1) : S sel X j ≤ cnt X j := by
  unfold S cnt
  generalize (X.filter fun x => decide (x.2.1 = j)) = l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x.2.2
    omega

theorem len_le_sum (L : ℕ) : ∀ Y : List ℕ, (∀ y ∈ Y, 0 < y ∧ y ≤ L) →
    Y.length ≤ ∑ j ∈ Finset.range L, Y.count (j + 1)
  | [], _ => by simp
  | y :: Y, hY => by
    have ih := len_le_sum L Y (fun z hz => hY z (List.mem_cons_of_mem _ hz))
    have hy := hY y List.mem_cons_self
    have h1 : (if y = (y - 1) + 1 then 1 else 0) ≤
        ∑ j ∈ Finset.range L, (if y = j + 1 then 1 else 0) :=
      Finset.single_le_sum (f := fun j => if y = j + 1 then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rw [ite_eq_left (by omega)] at h1
    have h2 : ∑ j ∈ Finset.range L, (y :: Y).count (j + 1) =
        ∑ j ∈ Finset.range L, Y.count (j + 1) +
          ∑ j ∈ Finset.range L, (if y = j + 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [List.count_cons]
    rw [h2, List.length_cons]
    omega

theorem moveCost_le {w : GraphAgentInstance} (f : ℕ → Fin w.n) (j : ℕ) : MoveCost f j ≤ j := by
  unfold MoveCost
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1) fun t _ => ?_) (by simp)
  split <;> omega

/-- **The level DFS**: a walker family, indexed by the number of levels `L` and the selector
`sel i d` (the ports to try at level `i` on a node of degree `d`), which on every shortest path to
the treasure along selected ports hits the treasure within `2 L max(1, M) - L` traversals, where
every level selects at most one port per node or at most `M` ports over all the nodes. -/
theorem dfs_core : ∃ Dfs : ℕ → (ℕ → ℕ → List ℕ) → Walker,
    ∀ (L M : ℕ) (sel : ℕ → ℕ → List ℕ) (w : GraphAgentInstance) (path : ℕ → Fin w.n)
      (port : ℕ → Fin w.D),
      path 0 = w.start ⟨0, w.hteam⟩ → path L = w.treasure →
      (∀ i ≤ L, w.H.dist (w.start ⟨0, w.hteam⟩) (path i) = i) →
      (∀ i < L, (port i).val < w.G.degree (path i) ∧ (port i).val ∈ sel i (w.G.degree (path i)) ∧
        w.G.nbr (path i) (port i) = path (i + 1)) →
      (∀ i < L, (∀ d, (sel i d).length ≤ 1) ∨ ∑ v : Fin w.n, (sel i (w.G.degree v)).length ≤ M) →
      (Dfs L sel).Hits w (2 * L * max 1 M - L) := by
  refine ⟨dfsWalker, ?_⟩
  intro L M sel w path port h0 hL hd hport hsel
  obtain ⟨hpos, hconst⟩ := progWalker_run (fun D o => visit D sel L 0 ([], []) o) w
  obtain ⟨X, Y, π, hex, hl, hY, -, hc, hn, hE, hN, -, hH⟩ :=
    visit_spec (port := port) hd hport L 0 (src w) [] [] [] (by omega)
      ⟨SimpleGraph.Walk.nil, by simp⟩ (by simp [TabOk]) (by simp [TabNd])
      (by intro i _ _ e he; simp at he) (Or.inl rfl)
  have hex' : (exec w ((fun D o => visit D sel L 0 ([], []) o) w.D (obsAt w (src w))) (src w)).2.2
      = π := by
    show (exec w (visit w.D sel L 0 ([], []) (obsAt w (src w))) (src w)).2.2 = π
    rw [hex]
  rw [hex'] at hpos hconst
  simp only [List.append_nil] at hE hN
  -- the per-level bound
  have hlev : ∀ j, j < L → Y.count (j + 1) ≤ max 1 M := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine (hc 0).trans ?_
      rcases hsel 0 hj with h1 | hM
      · have h2 := hn 0
        have h3 : Y.count 0 = 0 := List.count_eq_zero.2 fun hm => by
          have := hY 0 hm; omega
        have := S_le_cnt sel X 0 h1
        simp only [ite_true] at h2
        omega
      · exact (S_le_univ sel X hE hN 0).trans (hM.trans (le_max_right _ _))
    | succ j ihj =>
      intro hj
      refine (hc (j + 1)).trans ?_
      rcases hsel (j + 1) hj with h1 | hM
      · have h2 := hn (j + 1)
        have := S_le_cnt sel X (j + 1) h1
        have := ihj (by omega)
        simp only [Nat.add_one_ne_zero, ite_false] at h2
        omega
      · exact (S_le_univ sel X hE hN (j + 1)).trans (hM.trans (le_max_right _ _))
  have hYb : Y.length ≤ L * max 1 M := by
    refine (len_le_sum L Y fun y hy => ⟨by have := hY y hy; omega, (hY y hy).2⟩).trans ?_
    calc ∑ j ∈ Finset.range L, Y.count (j + 1) ≤ ∑ _j ∈ Finset.range L, max 1 M :=
          Finset.sum_le_sum fun j hj => hlev j (Finset.mem_range.1 hj)
      _ = L * max 1 M := by simp
  show (progWalker fun D o => visit D sel L 0 ([], []) o).Hits w (2 * L * max 1 M - L)
  refine ⟨⟨(Finset.range (π.length + 1)).sup fun s =>
      ((progWalker fun D o => visit D sel L 0 ([], []) o).run w s).2, fun j => ?_⟩, ?_⟩
  · by_cases hj : j ≤ π.length
    · exact Finset.le_sup (f := fun s =>
        ((progWalker fun D o => visit D sel L 0 ([], []) o).run w s).2)
        (Finset.mem_range.2 (by omega))
    · have := hconst (j - π.length)
      rw [show π.length + (j - π.length) = j by omega] at this
      rw [this]
      exact Finset.le_sup (f := fun s =>
        ((progWalker fun D o => visit D sel L 0 ([], []) o).run w s).2)
        (Finset.mem_range.2 (by omega))
  · by_cases hL0 : L = 0
    · subst hL0
      refine ⟨0, ?_, by simp [MoveCost]⟩
      show w.start ⟨0, w.hteam⟩ = w.treasure
      rw [← hL, h0]
    · obtain ⟨t, ht, hle⟩ := hH h0.symm (by omega)
      simp only [List.nil_append, Nat.add_zero] at ht hle
      refine ⟨t + 1, by rw [hpos t _ ht, hL], ?_⟩
      refine (moveCost_le _ _).trans ?_
      rw [Nat.mul_assoc]
      generalize L * max 1 M = q at hYb
      omega

end MobilityMatters.Survey.TreasureHunt.AdviceDfs
