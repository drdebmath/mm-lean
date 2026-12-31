module

public import MobilityMatters.Survey.Rendezvous.Rows.AsyncAnonymousRouteDefs

@[expose] public section

/-!
# Truncated view codes and palindromes

Piece of hub task #2390 ([Guilbault2011Asynchronous] Thm 1 sufficiency at
`model_async_anonymous`), hub task #3160. Auxiliary facts of the route; no survey row is
stated here.

| Source | Lean name | Status |
|---|---|---|
| §3 p.428: every port sequence is explored by the restricted DFS of large depth | `mem_seqsUpTo` | PROVED |
| §3 p.428: equal views give equal codes `C(u,n) = C(v,n)` | `viewCode_eq_of_sameView` | PROVED |
| §3 p.428: different views give different codes from some depth on | `viewCode_ne_of_not_sameView` | PROVED |
| §2 p.426: from nodes with equal views an anonymous agent sees the same history | `soloRun_snd_eq_of_sameView` | PROVED |
| §2 p.430: a palindrome read backwards leads back through the same nodes | `palindrome_reverse` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes

open MobilityMatters.Graphs.AgentsRound (PortGraph)

variable {V : Type*} {D : ℕ}

/-- The port sequences of the **restricted DFS of depth `n`** ([Guilbault2011Asynchronous] §3,
p.428): length at most `n`, the first port at most `n - 1`, the next at most `n - 2`, and so on. -/
def seqsUpTo (D : ℕ) : ℕ → List (List (Fin D))
  | 0 => [[]]
  | n + 1 => [] :: ((List.finRange D).filter (fun p => p.val ≤ n)).flatMap
      (fun p => (seqsUpTo D n).map (p :: ·))

/-- The **code of the truncated view** `C(x, n)`: the view traces from `x` along the port
sequences of the restricted DFS of depth `n`, in a fixed order. -/
def viewCode (G : PortGraph V D) (x : V) (n : ℕ) : List (List ℕ) :=
  (seqsUpTo D n).map (viewTrace G x)

/-- The nodes met along a port sequence, the start included. -/
def walkNodes (G : PortGraph V D) : V → List (Fin D) → List V
  | u, [] => [u]
  | u, p :: ps => u :: walkNodes G (G.nbr u p) ps

/-- Every port sequence is in the restricted DFS of every large depth. -/
theorem mem_seqsUpTo (ps : List (Fin D)) : ∃ N, ∀ n ≥ N, ps ∈ seqsUpTo D n := by
  induction ps with
  | nil =>
    refine ⟨0, fun n _ => ?_⟩
    cases n with
    | zero => exact List.mem_singleton.2 rfl
    | succ m => exact List.mem_cons_self
  | cons p qs ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N p.val + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, ?_, ?_⟩)
    · exact List.mem_filter.2 ⟨List.mem_finRange p, by simp only [decide_eq_true_eq]; omega⟩
    · exact List.mem_map.2 ⟨qs, hN m (by omega), rfl⟩

/-- Nodes with equal views have equal codes at every depth `n`: the code of a node lists its view
traces, and `SameView` says that all of these agree. `viewCode_ne_of_not_sameView` is the
converse direction, from some depth on. -/
theorem viewCode_eq_of_sameView {G : PortGraph V D} {u v : V} (h : SameView G u v) (n : ℕ) :
    viewCode G u n = viewCode G v n := by
  have e : viewTrace G u = viewTrace G v := funext h
  simp only [viewCode, e]

/-- Equal mapped lists agree at every member. -/
theorem map_eq_imp_eq {α β : Type*} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _, a, ha => by simp at ha
  | x :: l, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact map_eq_imp_eq h.2 a ha

/-- **Different views have different codes** from some depth on. -/
theorem viewCode_ne_of_not_sameView {G : PortGraph V D} {u v : V} (h : ¬ SameView G u v) :
    ∃ N, ∀ n ≥ N, viewCode G u n ≠ viewCode G v n := by
  obtain ⟨ps, hps⟩ : ∃ ps, viewTrace G u ps ≠ viewTrace G v ps := not_forall.1 h
  obtain ⟨N, hN⟩ := mem_seqsUpTo (D := D) ps
  exact ⟨N, fun n hn he => hps (map_eq_imp_eq he ps (hN n hn))⟩

/-- Nodes with the same view have the same degree. -/
theorem degree_eq_of_sameView {G : PortGraph V D} {x y : V} (h : SameView G x y) :
    G.degree x = G.degree y := by
  have := h []
  simpa [viewTrace] using this

/-- Following a valid port from two nodes with the same view: the same entry port, and again
two nodes with the same view. -/
theorem sameView_step {G : PortGraph V D} {x y : V} (h : SameView G x y) {q : Fin D}
    (hq : q.val < G.degree x) :
    (G.rev x q).val = (G.rev y q).val ∧ SameView G (G.nbr x q) (G.nbr y q) := by
  have hd := degree_eq_of_sameView h
  have hq' : q.val < G.degree y := by omega
  have key : ∀ ps, (G.rev x q).val = (G.rev y q).val ∧
      viewTrace G (G.nbr x q) ps = viewTrace G (G.nbr y q) ps := by
    intro ps
    have := h (q :: ps)
    simp only [viewTrace, hq, hq', ite_true, List.cons.injEq] at this
    exact this.2
  exact ⟨(key []).1, fun ps => (key ps).2⟩

/-- At a node without ports (`h`), a move by any port `p` stays at the node and reports the entry
port `0`. -/
theorem stepNode_of_degree_zero (G : PortGraph V D) {x : V} (p : ℕ) (h : G.degree x = 0) :
    stepNode G x p = (x, 0) := by
  have h' : ¬ 0 < G.degree x := by omega
  unfold stepNode portAt
  simp [h']

/-- At a node with at least one port (`h`), a move by `p` follows the valid port `q` with value
`p` modulo the degree. It reports the neighbour behind `q` and the port by which that neighbour
is entered. -/
theorem stepNode_of_degree_pos (G : PortGraph V D) {x : V} (p : ℕ) (h : 0 < G.degree x) :
    ∃ q : Fin D, q.val = p % G.degree x ∧ stepNode G x p = (G.nbr x q, (G.rev x q).val) := by
  refine ⟨⟨p % G.degree x, lt_of_lt_of_le (Nat.mod_lt p h) (G.degree_le x)⟩, rfl, ?_⟩
  unfold stepNode portAt
  simp [h]

/-- A move by the same number `p` from two nodes with the same view leads to two nodes with the
same view, entered by the same port. The two degrees agree, so there are two cases: without ports
both agents stay, otherwise both take the same port and `sameView_step` applies. It is the
induction step of `soloRun_snd_eq_of_sameView`. -/
theorem sameView_stepNode {G : PortGraph V D} {x y : V} (h : SameView G x y) (p : ℕ) :
    SameView G (stepNode G x p).1 (stepNode G y p).1 ∧
      (stepNode G x p).2 = (stepNode G y p).2 := by
  have hd := degree_eq_of_sameView h
  rcases Nat.eq_zero_or_pos (G.degree x) with h0 | h0
  · rw [stepNode_of_degree_zero G p h0, stepNode_of_degree_zero G p (by omega)]
    exact ⟨h, rfl⟩
  · obtain ⟨q, hq, e⟩ := stepNode_of_degree_pos G p h0
    obtain ⟨q', hq', e'⟩ := stepNode_of_degree_pos G (x := y) p (by omega)
    have hqq : q = q' := Fin.ext (by rw [hq, hq', hd])
    subst hqq
    rw [e, e']
    have hv : q.val < G.degree x := by rw [hq]; exact Nat.mod_lt _ h0
    obtain ⟨h1, h2⟩ := sameView_step h hv
    exact ⟨h2, h1⟩

/-- **Anonymity**: from two nodes with the same view a strategy sees the same history. -/
theorem soloRun_snd_eq_of_sameView (σ : Strategy) {G : PortGraph V D} {u v : V}
    (h : SameView G u v) (k : ℕ) : (soloRun G σ u k).2 = (soloRun G σ v k).2 := by
  have key : ∀ k, SameView G (soloRun G σ u k).1 (soloRun G σ v k).1 ∧
      (soloRun G σ u k).2 = (soloRun G σ v k).2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨h, ?_⟩
      show [(G.degree u, 0)] = [(G.degree v, 0)]
      rw [degree_eq_of_sameView h]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hs := sameView_stepNode h1 (σ (soloRun G σ u k).2)
      simp only [soloRun]
      rw [← h2]
      refine ⟨hs.1, ?_⟩
      rw [hs.2, degree_eq_of_sameView hs.1]
  exact (key k).2

/-- Splitting a port path at its first edge. If the port sequence `p :: ps` is a path from `u` to
`v` with trace `tr`, then `p` is a port of `u`, the rest `ps` is a path from the neighbour behind
`p` to `v` with some trace `r`, and `tr` is `p`, the entry port of the first edge, then `r`. The
proofs by induction on a port path below use it. -/
theorem portPath_cons_eq_some {G : PortGraph V D} {u v : V} {p : Fin D} {ps : List (Fin D)}
    {tr : List ℕ} (h : portPath G u (p :: ps) = some (v, tr)) :
    p.val < G.degree u ∧ ∃ r, portPath G (G.nbr u p) ps = some (v, r) ∧
      tr = p.val :: (G.rev u p).val :: r := by
  by_cases hp : p.val < G.degree u
  · simp only [portPath, hp, ite_true, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, hab, rfl, rfl⟩ := h
    exact ⟨hp, b, hab, rfl⟩
  · simp [portPath, hp] at h

/-- The port sequence is read off the trace of a port path. -/
theorem ports_eq_of_trace {G : PortGraph V D} :
    ∀ {ps ps' : List (Fin D)} {x x' y y' : V} {tr : List ℕ},
      portPath G x ps = some (y, tr) → portPath G x' ps' = some (y', tr) → ps = ps'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], q :: qs, x, x', y, y', tr, h, h' => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, r, _, hr⟩ := portPath_cons_eq_some h'
    rw [← h.2] at hr
    exact absurd hr (List.cons_ne_nil _ _).symm
  | p :: ps, [], x, x', y, y', tr, h, h' => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨_, r, _, hr⟩ := portPath_cons_eq_some h
    rw [← h'.2] at hr
    exact absurd hr (List.cons_ne_nil _ _).symm
  | p :: ps, q :: qs, x, x', y, y', tr, h, h' => by
    obtain ⟨_, r, hr, rfl⟩ := portPath_cons_eq_some h
    obtain ⟨_, r', hr', he⟩ := portPath_cons_eq_some h'
    simp only [List.cons.injEq] at he
    obtain ⟨hpq, _, hrr⟩ := he
    subst hrr
    rw [Fin.ext hpq, ports_eq_of_trace hr hr']

/-- The end of the walk along a port sequence. -/
theorem portPath_foldl {G : PortGraph V D} :
    ∀ {a : List (Fin D)} {v w : V} {t : List ℕ}, portPath G v a = some (w, t) →
      a.foldl (fun x p => G.nbr x p) v = w
  | [], v, w, t, h => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1
  | p :: a, v, w, t, h => by
    obtain ⟨_, r, hr, _⟩ := portPath_cons_eq_some h
    simpa using portPath_foldl hr

/-- Extending a port path by one edge at its end. If `a` is a path from `v` to `w` with trace `t`
and `p` is a port of `w`, then `a ++ [p]` is a path from `v` to the neighbour of `w` behind `p`,
and its trace is `t` followed by `p` and the entry port of the new edge. Used in
`portPath_reverse`, which adds the first edge of a path at the end of the backward walk. -/
theorem portPath_append_single {G : PortGraph V D} :
    ∀ {a : List (Fin D)} {v w : V} {t : List ℕ} {p : Fin D}, portPath G v a = some (w, t) →
      p.val < G.degree w →
      portPath G v (a ++ [p]) = some (G.nbr w p, t ++ [p.val, (G.rev w p).val])
  | [], v, w, t, p, h, hp => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [portPath, hp]
  | x :: a, v, w, t, p, h, hp => by
    obtain ⟨hx, r, hr, rfl⟩ := portPath_cons_eq_some h
    have ih := portPath_append_single hr hp
    simp [portPath, hx, ih]

/-- The nodes met along `a ++ [e]` are those met along `a`, then the neighbour behind `e` of the
last node of `a`, written as a left fold over `a`. `walkNodes` does not check that ports are
valid, so no hypothesis is needed. In `portPath_reverse`, `portPath_foldl` identifies the fold
with the end of the path. -/
theorem walkNodes_append_single (G : PortGraph V D) (e : Fin D) :
    ∀ (a : List (Fin D)) (v : V),
      walkNodes G v (a ++ [e]) = walkNodes G v a ++ [G.nbr (a.foldl (fun x p => G.nbr x p) v) e]
  | [], v => rfl
  | x :: a, v => by
    simp only [List.cons_append, walkNodes, List.foldl_cons, walkNodes_append_single G e a]

/-- Coming back through the entry port leaves by the port one came in by. -/
theorem rev_rev (G : PortGraph V D) {x : V} {p : Fin D} (hp : p.val < G.degree x) :
    G.rev (G.nbr x p) (G.rev x p) = p := by
  have hv := G.rev_valid x p hp
  have h1 := G.rev_valid _ _ hv
  have h2 := G.rev_spec _ _ hv
  rw [G.rev_spec x p hp] at h1 h2
  by_contra hne
  exact G.nbr_inj x _ p h1 hp hne h2

/-- Every port path can be walked backwards, with the reversed trace. -/
theorem portPath_reverse {G : PortGraph V D} :
    ∀ {ps : List (Fin D)} {u v : V} {tr : List ℕ}, portPath G u ps = some (v, tr) →
      ∃ rs, portPath G v rs = some (u, tr.reverse) ∧
        walkNodes G v rs = (walkNodes G u ps).reverse
  | [], u, v, tr, h => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl⟩
  | p :: qs, u, v, tr, h => by
    obtain ⟨hp, r, hr, rfl⟩ := portPath_cons_eq_some h
    obtain ⟨rs, h1, h2⟩ := portPath_reverse hr
    have hv := G.rev_valid u p hp
    refine ⟨rs ++ [G.rev u p], ?_, ?_⟩
    · rw [portPath_append_single h1 hv, G.rev_spec u p hp, rev_rev G hp]
      simp
    · rw [walkNodes_append_single, portPath_foldl h1, h2, G.rev_spec u p hp]
      simp [walkNodes]

/-- **A palindrome read backwards**: the same port sequence leads from `v` back to `u`, through
the same nodes in reverse order. -/
theorem palindrome_reverse {G : PortGraph V D} {u v : V} {ps : List (Fin D)} {tr : List ℕ}
    (hp : portPath G u ps = some (v, tr)) (htr : tr.reverse = tr) :
    portPath G v ps = some (u, tr) ∧ walkNodes G v ps = (walkNodes G u ps).reverse := by
  obtain ⟨rs, h1, h2⟩ := portPath_reverse hp
  rw [htr] at h1
  have e := ports_eq_of_trace hp h1
  subst e
  exact ⟨h1, h2⟩

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousRoutes
