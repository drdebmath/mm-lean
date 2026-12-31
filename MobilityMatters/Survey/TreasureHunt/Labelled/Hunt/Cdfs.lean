module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Trim

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `CDFS(l, b)` (Algorithm 5, Lemmas 5.1 and 5.2)

Piece of hub task 1876 ([Bouchard2023Almost], Algorithm 5 PDF p.14, Lemmas 5.1/5.2 PDF p.17).
`cdfs l marked o M b` is `CDFS(l, b)` from the node observed as `o` with the marked labels `marked`
(`[]` at the top call); the inner while loop runs on fuel `deg` (each iteration fills a free port).
It returns `(bound, M, T)`. The tree `T` is returned but its properties (spanning tree of the
explored part, eccentricity `≤ l`, completeness of the nodes at tree depth `< l`) are NOT stated
here; `cdfs_spec` states the map, cost, bound and distance parts and the completeness of the start node.

| source | Lean | status |
|---|---|---|
| Lemma 5.1; Lemma 5.2 (explored edges new and in `B_l(G, u)`, `M2 = M1 ⊔ G'`, cost `2|G'|`, `i = b - |G'| ≥ -1`, start node complete when `i ≥ 0`) | `cdfs_spec` (helpers `RunSpec`, `EGood`, `cdfs_loop_spec`, `cdfs_gen`) | PROVED |
| Lemma 5.2, tree part | — | NOT STATED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The port `p` of the node labelled `x` is a recorded dart of `M`. -/
def Map.hasDart (M : Map) (x p : ℕ) : Bool := M.edges.any fun e => e.1 == x && e.2.1 == p

/-- The smallest free port (no recorded dart) of the node labelled `x` of degree `d`. -/
def Map.freePort (M : Map) (x d : ℕ) : Option ℕ := (List.range d).find? fun p => !M.hasDart x p

/-- Record the edge taken from the node observed as `o` by the port `p` to the node observed as
`o'`: both darts, and the node entry of `o'` if its label is new. -/
def Map.addEdge (M : Map) (o : Obs) (p : ℕ) (o' : Obs) : Map :=
  { root := M.root
    nodes := if M.nodes.any (fun x => x.1 == o'.1) then M.nodes else M.nodes ++ [(o'.1, o'.2.1)]
    edges := M.edges ++ [(o.1, p, o'.1, o.2.2.getD p 0), (o'.1, o.2.2.getD p 0, o.1, p)] }

/-- A tree as node labels and darts. -/
abbrev Tr : Type := List ℕ × List (ℕ × ℕ × ℕ × ℕ)

/-- The while loop of `CDFS` (Algorithm 5, lines 4-17) at the node observed as `o`, with the marked
labels `marked` and `child` for the recursive call `CDFS(l - 1, bound)`; `fuel` iterations. -/
def cdfsLoop {D : ℕ} (child : Obs → List ℕ → Map → ℤ → Prog D (ℤ × Map × Tr))
    (marked : List ℕ) (o : Obs) : ℕ → Map → ℤ → Tr → Prog D (ℤ × Map × Tr)
  | 0, M, b, T => .ret (b, M, T)
  | k + 1, M, b, T =>
      if b < 0 then .ret (b, M, T) else
      match M.freePort o.1 o.2.1 with
      | none => .ret (b, M, T)
      | some p =>
        if hp : p < D then
          .move ⟨p, hp⟩ fun o' =>
            let q := o.2.2.getD p 0
            let M' := M.addEdge o p o'
            let K : Tr := ([o.1, o'.1], [(o.1, p, o'.1, q)])
            if hq : q < D then
              if o'.1 ∈ marked then
                .move ⟨q, hq⟩ fun _ => cdfsLoop child marked o k M' (b - 1) T
              else
                Prog.bind (child o' marked M' (b - 1)) fun r =>
                  .move ⟨q, hq⟩ fun _ =>
                    cdfsLoop child marked o k r.2.1 r.1 (T.1 ++ r.2.2.1 ++ K.1, T.2 ++ r.2.2.2 ++ K.2)
            else .ret (b - 1, M', T)
        else .ret (b, M, T)

/-- **`CDFS(l, b)`** (Algorithm 5) from the node observed as `o`, with the marked labels `marked`
(`[]` at the top call): returns `(bound, M, T)`. -/
def cdfs {D : ℕ} : ℕ → List ℕ → Obs → Map → ℤ → Prog D (ℤ × Map × Tr)
  | 0, _, o, M, b => .ret (b, M, ([o.1], []))
  | l + 1, marked, o, M, b =>
      cdfsLoop (fun o' mk M' b' => cdfs l mk o' M' b') (o.1 :: marked) o o.2.1 M b ([o.1], [])


/-! ## Helper facts for `cdfs_spec` -/

/-- The port recorded at `u` for port `p`, namely `(obsAt w u).2.2.getD p 0`, is the return port
`(w.G.rev u ⟨p, hp⟩).val` at the neighbour reached by `p`; the hypothesis `hp : p < w.D` makes `⟨p,
hp⟩` a valid port index. -/
theorem cdfs_obs_getD (w : GraphAgentInstance) (u : Fin w.n) (p : ℕ) (hp : p < w.D) :
    (obsAt w u).2.2.getD p 0 = (w.G.rev u ⟨p, hp⟩).val := by
  simp [obsAt, hp]

/-- The reverse port of `w.G.rev v p`, taken at the neighbour `w.G.nbr v p`, is `p`: going from `v`
by port `p` and then back by port `w.G.rev v p` uses port `p` at `v` as the return port, provided
`hp : p.val < w.G.degree v`. -/
theorem cdfs_rev_rev (w : GraphAgentInstance) {v : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree v) : w.G.rev (w.G.nbr v p) (w.G.rev v p) = p := by
  by_contra h
  have h1 := w.G.rev_spec v p hp
  have hr := w.G.rev_valid v p hp
  have h2 := w.G.rev_spec (w.G.nbr v p) (w.G.rev v p) hr
  have h3 := w.G.rev_valid (w.G.nbr v p) (w.G.rev v p) hr
  rw [h1] at h2 h3
  exact w.G.nbr_inj v _ _ h3 hp h h2

/-- Reversing a dart twice returns the original dart: the reverse of the reverse dart `(w.G.nbr v p,
w.G.rev v p)`, i.e. the dart from `w.G.nbr (w.G.nbr v p) (w.G.rev v p)` along `w.G.rev (w.G.nbr v p)
(w.G.rev v p)`, has the same `dartCode` as the dart from `v` along `p`, provided `hp : p.val <
w.G.degree v`. -/
theorem cdfs_revdart (w : GraphAgentInstance) {v : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree v) :
    dartCode w (w.G.nbr (w.G.nbr v p) (w.G.rev v p)) (w.G.rev (w.G.nbr v p) (w.G.rev v p)) =
      dartCode w v p := by
  rw [cdfs_rev_rev w hp, w.G.rev_spec v p hp]

/-- `dartCode w` is injective: equality of `dartCode w v p` and `dartCode w v' p'` implies `v = v'`
and `p = p'`. -/
theorem cdfs_dartCode_inj (w : GraphAgentInstance) {v v' : Fin w.n} {p p' : Fin w.D}
    (h : dartCode w v p = dartCode w v' p') : v = v' ∧ p = p' := by
  simp only [dartCode, Prod.mk.injEq] at h
  exact ⟨w.nodeLabel.injective h.1, Fin.ext h.2.1⟩

/-- If `hp : p.val < w.G.degree v`, then the neighbour `w.G.nbr v p` is adjacent to `v` in `w.H`. -/
theorem cdfs_adj (w : GraphAgentInstance) {v : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree v) : w.H.Adj v (w.G.nbr v p) :=
  (w.compat _ _).2 ⟨p, hp, rfl⟩

/-- Adjacent nodes `a` and `b` in `w.H` have distance at most `1`. -/
theorem cdfs_dist_adj (w : GraphAgentInstance) {a b : Fin w.n} (h : w.H.Adj a b) :
    w.H.dist a b ≤ 1 := by
  have := w.H.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

/-- Distance in `w.H` is subadditive along reachability: if `a` reaches `b` and `b` reaches `c`,
then `w.H.dist a c ≤ w.H.dist a b + w.H.dist b c`. -/
theorem cdfs_dist_trans (w : GraphAgentInstance) {a b c : Fin w.n} (h1 : w.H.Reachable a b)
    (h2 : w.H.Reachable b c) : w.H.dist a c ≤ w.H.dist a b + w.H.dist b c := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  have := w.H.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at this
  exact this

/-- If `N` is a submap of `w` (`MapSub w N`), `hp : p.val < w.G.degree v` holds, and the dart
`dartCode w v p` is not in `N.edges`, then the reverse dart `dartCode w (w.G.nbr v p) (w.G.rev v p)`
is also not in `N.edges`. -/
theorem cdfs_revdart_not_mem (w : GraphAgentInstance) {N : Map} (hN : MapSub w N) {v : Fin w.n}
    {p : Fin w.D} (hp : p.val < w.G.degree v) (hd : dartCode w v p ∉ N.edges) :
    dartCode w (w.G.nbr v p) (w.G.rev v p) ∉ N.edges := by
  intro h
  have := hN.symm _ _ h
  rw [cdfs_revdart w hp] at this
  exact hd this

/-- The free ports (no recorded dart) of the node labelled `x` of degree `d`. -/
def freeS (M : Map) (x d : ℕ) : Finset ℕ := (Finset.range d).filter fun p => M.hasDart x p = false

/-- Recording more edges only adds darts: if every edge of `M` is in `M'` and `M.hasDart x p =
true`, then `M'.hasDart x p = true`. -/
theorem cdfs_hasDart_mono {M M' : Map} (h : ∀ e ∈ M.edges, e ∈ M'.edges) {x p : ℕ}
    (hd : M.hasDart x p = true) : M'.hasDart x p = true := by
  simp only [Map.hasDart, List.any_eq_true] at hd ⊢
  obtain ⟨e, he, h2⟩ := hd
  exact ⟨e, h e he, h2⟩

/-- Recording more edges only removes free ports: if every edge of `M` is in `M'`, then `freeS M' x
d ⊆ freeS M x d` for the node labelled `x` of degree `d`. -/
theorem cdfs_freeS_mono {M M' : Map} (h : ∀ e ∈ M.edges, e ∈ M'.edges) (x d : ℕ) :
    freeS M' x d ⊆ freeS M x d := by
  intro p hp
  simp only [freeS, Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  cases h' : M.hasDart x p
  · rfl
  · rw [cdfs_hasDart_mono h h'] at hp; exact absurd hp.2 (by simp)

/-- A recorded edge `e ∈ M.edges` is a dart of its first endpoint: `M.hasDart e.1 e.2.1 = true`,
where `e.1` is the node label and `e.2.1` is the port. -/
theorem cdfs_hasDart_of_mem {M : Map} {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ M.edges) :
    M.hasDart e.1 e.2.1 = true := by
  simp only [Map.hasDart, List.any_eq_true]
  exact ⟨e, he, by simp⟩

/-- If `M.freePort x d = some p`, then `p` is a free port of the node labelled `x` of degree `d`: `p
< d` and `M.hasDart x p = false`. -/
theorem cdfs_freePort_some {M : Map} {x d p : ℕ} (h : M.freePort x d = some p) :
    p < d ∧ M.hasDart x p = false := by
  unfold Map.freePort at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [List.mem_range] at h2
  simp only [Bool.not_eq_true'] at h1
  exact ⟨h2, h1⟩

theorem cdfs_freePort_none {M : Map} {x d : ℕ} (h : (freeS M x d).card ≤ 0) :
    M.freePort x d = none := by
  have he : freeS M x d = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
  unfold Map.freePort
  rw [List.find?_eq_none]
  intro p hp
  have : p ∉ freeS M x d := by rw [he]; simp
  simp only [freeS, Finset.mem_filter, Finset.mem_range, not_and] at this
  have := this (List.mem_range.mp hp)
  simpa using this

theorem cdfs_freeS_card (M : Map) (x d : ℕ) : (freeS M x d).card ≤ d :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem cdfs_addEdge_edges (w : GraphAgentInstance) (M : Map) (u : Fin w.n) (p : ℕ)
    (hp : p < w.D) (hpd : p < w.G.degree u) :
    (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))).edges =
      M.edges ++ [dartCode w u ⟨p, hp⟩,
        dartCode w (w.G.nbr u ⟨p, hp⟩) (w.G.rev u ⟨p, hp⟩)] := by
  have h := cdfs_rev_rev w (v := u) (p := ⟨p, hp⟩) hpd
  have h2 := w.G.rev_spec u ⟨p, hp⟩ hpd
  simp only [Map.addEdge, cdfs_obs_getD w u p hp, dartCode, h, h2]
  rfl

theorem cdfs_addEdge_nodes (w : GraphAgentInstance) (M : Map) (hM : MapSub w M) (u : Fin w.n)
    (p : ℕ) (hp : p < w.D) (x : ℕ × ℕ) :
    x ∈ (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))).nodes ↔
      x ∈ M.nodes ∨ x = (w.nodeLabel (w.G.nbr u ⟨p, hp⟩), w.G.degree (w.G.nbr u ⟨p, hp⟩)) := by
  simp only [Map.addEdge]
  split_ifs with h
  · refine ⟨Or.inl, fun h' => h'.elim id ?_⟩
    rintro rfl
    obtain ⟨y, hy, hy1⟩ := List.any_eq_true.mp h
    obtain ⟨v, rfl⟩ := hM.node y hy
    have hv : w.nodeLabel v = w.nodeLabel (w.G.nbr u ⟨p, hp⟩) := by simpa [obsAt] using hy1
    rw [← w.nodeLabel.injective hv]
    exact hy
  · simp only [List.mem_append, List.mem_singleton]
    rfl

theorem cdfs_addEdge_sub (w : GraphAgentInstance) (M : Map) (hM : MapSub w M) (u : Fin w.n)
    (p : ℕ) (hp : p < w.D) (hpd : p < w.G.degree u) :
    MapSub w (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) := by
  have he := cdfs_addEdge_edges w M u p hp hpd
  refine ⟨hM.root, ?_, ?_, ?_⟩
  · intro x hx
    rcases (cdfs_addEdge_nodes w M hM u p hp x).1 hx with hx | rfl
    · exact hM.node x hx
    · exact ⟨_, rfl⟩
  · intro e hx
    rw [he] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hM.dart e hx
    · exact ⟨u, ⟨p, hp⟩, hpd, rfl⟩
    · exact ⟨_, _, w.G.rev_valid u ⟨p, hp⟩ hpd, rfl⟩
  · intro v q hx
    rw [he] at hx ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl (hM.symm v q hx)
    · obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w hx
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w hx
      rw [cdfs_revdart w (v := u) (p := ⟨p, hp⟩) hpd]
      exact Or.inr (Or.inl rfl)

/-- The explored darts `E` lead from the map `M` to the map `M'`: valid, new, pairwise distinct as
undirected edges, and exactly the new darts in both directions. -/
def EGood (w : GraphAgentInstance) (E : List (Fin w.n × Fin w.D)) (M M' : Map) : Prop :=
  (∀ e ∈ E, e.2.val < w.G.degree e.1 ∧ dartCode w e.1 e.2 ∉ M.edges) ∧
  (E.map fun e => dartCode w e.1 e.2).Nodup ∧
  (∀ e ∈ E, ∀ e' ∈ E, dartCode w e'.1 e'.2 ≠ dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2)) ∧
  (∀ d, d ∈ M'.edges ↔ d ∈ M.edges ∨ ∃ e ∈ E, d = dartCode w e.1 e.2 ∨
    d = dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2))

theorem EGood.nil (w : GraphAgentInstance) (M : Map) : EGood w [] M M :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem EGood.sub {w : GraphAgentInstance} {E : List (Fin w.n × Fin w.D)} {M M' : Map}
    (h : EGood w E M M') : ∀ d ∈ M.edges, d ∈ M'.edges := fun d hd => (h.2.2.2 d).2 (Or.inl hd)

theorem EGood.append {w : GraphAgentInstance} {E1 E2 : List (Fin w.n × Fin w.D)} {M0 M1 M2 : Map}
    (hM1 : MapSub w M1) (h1 : EGood w E1 M0 M1) (h2 : EGood w E2 M1 M2) :
    EGood w (E1 ++ E2) M0 M2 := by
  have hin : ∀ e ∈ E1, dartCode w e.1 e.2 ∈ M1.edges ∧
      dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2) ∈ M1.edges := fun e he =>
    ⟨(h1.2.2.2 _).2 (Or.inr ⟨e, he, Or.inl rfl⟩), (h1.2.2.2 _).2 (Or.inr ⟨e, he, Or.inr rfl⟩)⟩
  have hout : ∀ e ∈ E2, dartCode w e.1 e.2 ∉ M1.edges ∧
      dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2) ∉ M1.edges := fun e he =>
    ⟨(h2.1 e he).2, cdfs_revdart_not_mem w hM1 (h2.1 e he).1 (h2.1 e he).2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h1.1 e he
    · exact ⟨(h2.1 e he).1, fun h => (h2.1 e he).2 (h1.sub _ h)⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h1.2.1, h2.2.1, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', he'e⟩ := List.mem_map.mp hb
    exact (hout e' he').1 (he'e ▸ (hin e he).1)
  · intro e he e' he'
    rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp he' with he' | he'
    · exact h1.2.2.1 e he e' he'
    · intro h; exact (hout e' he').1 (h ▸ (hin e he).2)
    · intro h; exact (hout e he).2 (h ▸ (hin e' he').1)
    · exact h2.2.2.1 e he e' he'
  · intro d
    rw [h2.2.2.2 d, h1.2.2.2 d]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨e, he, h⟩) | ⟨e, he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl he, h⟩
      · exact Or.inr ⟨e, Or.inr he, h⟩
    · rintro (h | ⟨e, he | he, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨e, he, h⟩)
      · exact Or.inr ⟨e, he, h⟩

theorem EGood.single (w : GraphAgentInstance) (M : Map) (u : Fin w.n) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree u) (hfree : M.hasDart (w.nodeLabel u) p = false) :
    EGood w [(u, ⟨p, hp⟩)] M (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) := by
  have he := cdfs_addEdge_edges w M u p hp hpd
  refine ⟨?_, by simp, ?_, ?_⟩
  · intro e he'
    rw [List.mem_singleton] at he'
    subst he'
    refine ⟨hpd, fun h => ?_⟩
    have := cdfs_hasDart_of_mem h
    simp only [dartCode] at this
    rw [hfree] at this
    exact absurd this (by simp)
  · intro e he' e' he''
    rw [List.mem_singleton] at he' he''
    subst he' he''
    intro h
    exact (cdfs_adj w (p := ⟨p, hp⟩) hpd).ne (cdfs_dartCode_inj w h).1
  · intro d
    rw [he]
    simp

/-- What a run of `CDFS` from `u` (with the radius `L`, the map `M`, the bound `b`) satisfies. -/
structure RunSpec (w : GraphAgentInstance) (u : Fin w.n) (L : ℕ) (M : Map) (b : ℤ)
    (R : (ℤ × Map × Tr) × List (Fin w.n)) : Prop where
  ends : (R.2.getLast?).getD u = u
  near : ∀ x ∈ R.2, w.H.Reachable u x ∧ w.H.dist u x ≤ L
  sub : MapSub w R.1.2.1
  nodes : ∀ x, x ∈ R.1.2.1.nodes ↔ x ∈ M.nodes ∨ ∃ v ∈ R.2, x = (w.nodeLabel v, w.G.degree v)
  expl : ∃ E : List (Fin w.n × Fin w.D), EGood w E M R.1.2.1 ∧
    (∀ e ∈ E, w.H.Reachable u e.1 ∧ w.H.dist u e.1 < L) ∧
    R.2.length = 2 * E.length ∧ R.1.1 = b - E.length
  low : -1 ≤ R.1.1

theorem RunSpec.of_ret (w : GraphAgentInstance) (u : Fin w.n) (L : ℕ) (M : Map) (b : ℤ) (T : Tr)
    (hb : -1 ≤ b) (hM : MapSub w M) : RunSpec w u L M b ((b, M, T), []) :=
  ⟨rfl, by simp, hM, by simp, ⟨[], EGood.nil w M, by simp, by simp, by simp⟩, hb⟩

theorem cdfs_free_lt (w : GraphAgentInstance) (M M'' : Map) (u : Fin w.n) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree u) (hpfree : M.hasDart (w.nodeLabel u) p = false)
    (hsub : ∀ d ∈ (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))).edges, d ∈ M''.edges) :
    (freeS M'' (w.nodeLabel u) (w.G.degree u)).card < (freeS M (w.nodeLabel u) (w.G.degree u)).card := by
  have he := cdfs_addEdge_edges w M u p hp hpd
  have h1 : ∀ d ∈ M.edges, d ∈ M''.edges := fun d hd => hsub d (by rw [he]; simp [hd])
  have hd : dartCode w u ⟨p, hp⟩ ∈ M''.edges := hsub _ (by rw [he]; simp)
  have h2 := cdfs_hasDart_of_mem hd
  simp only [dartCode] at h2
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (cdfs_freeS_mono h1 _ _)).2 ⟨p, ?_, ?_⟩
  · simp [freeS, hpd, hpfree]
  · simp [freeS, h2]

theorem cdfs_step_marked (w : GraphAgentInstance) {l k : ℕ} (M : Map) (b : ℤ) (u : Fin w.n)
    (hM : MapSub w M) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree u) (hpfree : M.hasDart (w.nodeLabel u) p = false)
    (R : (ℤ × Map × Tr) × List (Fin w.n))
    (hR : RunSpec w u (l + 1) (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (b - 1) R)
    (hC : (freeS (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (w.nodeLabel u)
        (w.G.degree u)).card ≤ k → 0 ≤ R.1.1 → R.1.2.1.freePort (w.nodeLabel u) (w.G.degree u) = none) :
    RunSpec w u (l + 1) M b (R.1, w.G.nbr u ⟨p, hp⟩ :: u :: R.2) ∧
    ((freeS M (w.nodeLabel u) (w.G.degree u)).card ≤ k + 1 → 0 ≤ R.1.1 →
      R.1.2.1.freePort (w.nodeLabel u) (w.G.degree u) = none) := by
  have hadj := cdfs_adj w (p := ⟨p, hp⟩) hpd
  have hM' := cdfs_addEdge_sub w M hM u p hp hpd
  have hE1 := EGood.single w M u p hp hpd hpfree
  have hnodes' := cdfs_addEdge_nodes w M hM u p hp
  refine ⟨⟨?_, ?_, hR.sub, ?_, ?_, hR.low⟩, ?_⟩
  · simp only [getLast?_cons_getD]; exact hR.ends
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hadj.reachable, (cdfs_dist_adj w hadj).trans (by omega)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · exact hR.near x hx
  · intro x
    rw [hR.nodes, hnodes']
    constructor
    · rintro ((h | rfl) | ⟨v, hv, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), rfl⟩
    · rintro (h | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl h)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (Or.inr rfl)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨v, hv, rfl⟩
  · obtain ⟨E, hE, hEd, hlen, hbd⟩ := hR.expl
    refine ⟨(u, ⟨p, hp⟩) :: E, EGood.append hM' hE1 hE, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
      · exact hEd e he
    · simp only [List.length_cons, hlen]; ring
    · rw [hbd]; simp only [List.length_cons]; push_cast; ring
  · intro hc h0
    have := cdfs_free_lt w M _ u p hp hpd hpfree (fun d hd => hd)
    exact hC (by omega) h0

theorem cdfs_step_child (w : GraphAgentInstance) {l k : ℕ} (M : Map) (b : ℤ) (u : Fin w.n)
    (hM : MapSub w M) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree u) (hpfree : M.hasDart (w.nodeLabel u) p = false)
    (Rc R : (ℤ × Map × Tr) × List (Fin w.n))
    (hc : RunSpec w (w.G.nbr u ⟨p, hp⟩) l
      (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (b - 1) Rc)
    (hR : RunSpec w u (l + 1) Rc.1.2.1 Rc.1.1 R)
    (hC : (freeS Rc.1.2.1 (w.nodeLabel u) (w.G.degree u)).card ≤ k → 0 ≤ R.1.1 →
      R.1.2.1.freePort (w.nodeLabel u) (w.G.degree u) = none) :
    RunSpec w u (l + 1) M b (R.1, w.G.nbr u ⟨p, hp⟩ :: (Rc.2 ++ u :: R.2)) ∧
    ((freeS M (w.nodeLabel u) (w.G.degree u)).card ≤ k + 1 → 0 ≤ R.1.1 →
      R.1.2.1.freePort (w.nodeLabel u) (w.G.degree u) = none) := by
  have hadj := cdfs_adj w (p := ⟨p, hp⟩) hpd
  have hM' := cdfs_addEdge_sub w M hM u p hp hpd
  have hE1 := EGood.single w M u p hp hpd hpfree
  have hnodes' := cdfs_addEdge_nodes w M hM u p hp
  have hd1 := cdfs_dist_adj w hadj
  have hfar : ∀ x, w.H.Reachable (w.G.nbr u ⟨p, hp⟩) x →
      w.H.Reachable u x ∧ w.H.dist u x ≤ 1 + w.H.dist (w.G.nbr u ⟨p, hp⟩) x := fun x hx =>
    ⟨hadj.reachable.trans hx, (cdfs_dist_trans w hadj.reachable hx).trans (by omega)⟩
  obtain ⟨Ec, hEc, hEcd, hlenc, hbdc⟩ := hc.expl
  refine ⟨⟨?_, ?_, hR.sub, ?_, ?_, hR.low⟩, ?_⟩
  · simp only [getLast?_cons_getD, getLast?_append_getD]; exact hR.ends
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hadj.reachable, hd1.trans (by omega)⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := hc.near x hx
      obtain ⟨h3, h4⟩ := hfar x h1
      exact ⟨h3, by omega⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · exact hR.near x hx
  · intro x
    rw [hR.nodes, hc.nodes, hnodes']
    constructor
    · rintro (((h | rfl) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ (List.mem_append_left _ hv), rfl⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ hv)), rfl⟩
    · rintro (h | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (Or.inl (Or.inr rfl))
      rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (Or.inl (Or.inl hu))
      · exact Or.inr ⟨v, hv, rfl⟩
  · obtain ⟨E, hE, hEd, hlen, hbd⟩ := hR.expl
    refine ⟨(u, ⟨p, hp⟩) :: (Ec ++ E), EGood.append hM' hE1 (EGood.append hc.sub hEc hE), ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h1, h2⟩ := hEcd e he
        obtain ⟨h3, h4⟩ := hfar _ h1
        exact ⟨h3, by omega⟩
      · exact hEd e he
    · simp only [List.length_cons, List.length_append, hlen, hlenc]; ring
    · rw [hbd, hbdc]; simp only [List.length_cons, List.length_append]; push_cast; ring
  · intro hc' h0
    have := cdfs_free_lt w M _ u p hp hpd hpfree hEc.sub
    exact hC (by omega) h0

theorem cdfs_loop_spec (w : GraphAgentInstance) {l : ℕ}
    (child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr))
    (hchild : ∀ (v : Fin w.n) (mk : List ℕ) (M' : Map) (b' : ℤ), -1 ≤ b' → MapSub w M' →
      (w.nodeLabel v, w.G.degree v) ∈ M'.nodes →
      RunSpec w v l M' b' ((child (obsAt w v) mk M' b').run w v))
    (marked : List ℕ) (u : Fin w.n) :
    ∀ (k : ℕ) (M : Map) (b : ℤ) (T : Tr), -1 ≤ b → MapSub w M →
      (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      RunSpec w u (l + 1) M b ((cdfsLoop child marked (obsAt w u) k M b T).run w u) ∧
      ((freeS M (w.nodeLabel u) (w.G.degree u)).card ≤ k →
        0 ≤ ((cdfsLoop child marked (obsAt w u) k M b T).run w u).1.1 →
        ((cdfsLoop child marked (obsAt w u) k M b T).run w u).1.2.1.freePort
          (w.nodeLabel u) (w.G.degree u) = none) := by
  intro k
  induction k with
  | zero =>
    intro M b T hb hM _
    exact ⟨RunSpec.of_ret w u _ M b T hb hM, fun hc _ => cdfs_freePort_none hc⟩
  | succ k ih =>
    intro M b T hb hM hu
    by_cases hneg : b < 0
    · simp only [cdfsLoop, hneg, ite_true, Prog.run]
      exact ⟨RunSpec.of_ret w u _ M b T hb hM, fun _ h => absurd h (not_le.2 hneg)⟩
    have hfpdef : M.freePort (obsAt w u).1 (obsAt w u).2.1 =
        M.freePort (w.nodeLabel u) (w.G.degree u) := rfl
    rcases hfp : M.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
    · simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run]
      exact ⟨RunSpec.of_ret w u _ M b T hb hM, fun _ _ => by simp⟩
    obtain ⟨hpd, hpfree⟩ := cdfs_freePort_some hfp
    have hp : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le u)
    have hq : (obsAt w u).2.2.getD p 0 < w.D := by
      rw [cdfs_obs_getD w u p hp]; exact (w.G.rev u ⟨p, hp⟩).isLt
    have hqf : (⟨(obsAt w u).2.2.getD p 0, hq⟩ : Fin w.D) = w.G.rev u ⟨p, hp⟩ :=
      Fin.ext (cdfs_obs_getD w u p hp)
    simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, hp, dite_true, Prog.run, hq, hqf]
    have hM' := cdfs_addEdge_sub w M hM u p hp hpd
    have hnodes' := cdfs_addEdge_nodes w M hM u p hp
    have hu' := (hnodes' _).2 (Or.inl hu)
    have hv' := (hnodes' (w.nodeLabel (w.G.nbr u ⟨p, hp⟩), w.G.degree (w.G.nbr u ⟨p, hp⟩))).2
      (Or.inr rfl)
    have hback := w.G.rev_spec u ⟨p, hp⟩ hpd
    by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marked
    · simp only [hm, ite_true, Prog.run, hback]
      have hih := ih _ (b - 1) T (by omega) hM' hu'
      exact cdfs_step_marked w M b u hM hu p hp hpd hpfree _ hih.1 hih.2
    · simp only [hm, ite_false]
      have hc := hchild (w.G.nbr u ⟨p, hp⟩) marked _ (b - 1) (by omega) hM' hv'
      have hend : Prog.endAt w (child (obsAt w (w.G.nbr u ⟨p, hp⟩)) marked
          (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (b - 1))
          (w.G.nbr u ⟨p, hp⟩) = w.G.nbr u ⟨p, hp⟩ := hc.ends
      rw [Prog.run_bind, hend]
      simp only [Prog.run, hback]
      have hu2 := (hc.nodes _).2 (Or.inl hu')
      exact cdfs_step_child w M b u hM hu p hp hpd hpfree _ _ hc
        (ih _ _ _ hc.low hc.sub hu2).1 (ih _ _ _ hc.low hc.sub hu2).2

theorem cdfs_gen (w : GraphAgentInstance) :
    ∀ (l : ℕ) (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ), -1 ≤ b → MapSub w M →
      (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      RunSpec w u l M b ((cdfs (D := w.D) l marked (obsAt w u) M b).run w u) ∧
      (1 ≤ l → 0 ≤ ((cdfs (D := w.D) l marked (obsAt w u) M b).run w u).1.1 →
        ((cdfs (D := w.D) l marked (obsAt w u) M b).run w u).1.2.1.freePort
          (w.nodeLabel u) (w.G.degree u) = none) := by
  intro l
  induction l with
  | zero =>
    intro marked u M b hb hM _
    exact ⟨RunSpec.of_ret w u 0 M b _ hb hM, fun h => absurd h (by omega)⟩
  | succ l ih =>
    intro marked u M b hb hM hu
    have h := cdfs_loop_spec w (l := l) (fun o' mk M' b' => cdfs l mk o' M' b')
      (fun v mk M' b' hb' hM' hv => (ih mk v M' b' hb' hM' hv).1) ((obsAt w u).1 :: marked) u
      (w.G.degree u) M b ([(obsAt w u).1], []) hb hM hu
    exact ⟨h.1, fun _ => h.2 (cdfs_freeS_card _ _ _)⟩

/-- **[Bouchard2023Almost], Lemmas 5.1 and 5.2** (the map, cost and bound parts, and the
completeness of the start node): `CDFS(l, b)` from `u` with `M ⊆ G`. -/
theorem cdfs_spec (w : GraphAgentInstance) (l : ℕ) (b : ℤ) (hb : 0 ≤ b) (u : Fin w.n) (M : Map)
    (hM : MapSub w M) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    (cdfs (D := w.D) l [] (obsAt w u) M b).endAt w u = u ∧
    (∀ x ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2,
      w.H.Reachable u x ∧ w.H.dist u x ≤ l) ∧
    MapSub w ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.2.1 ∧
    (∀ x, x ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.2.1.nodes ↔
      x ∈ M.nodes ∨ ∃ v ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2,
        x = (w.nodeLabel v, w.G.degree v)) ∧
    ∃ E : List (Fin w.n × Fin w.D),
      (∀ e ∈ E, e.2.val < w.G.degree e.1 ∧ dartCode w e.1 e.2 ∉ M.edges ∧
        w.H.Reachable u e.1 ∧ w.H.dist u e.1 < l) ∧
      (E.map fun e => dartCode w e.1 e.2).Nodup ∧
      (∀ e ∈ E, ∀ e' ∈ E, dartCode w e'.1 e'.2 ≠ dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2)) ∧
      (∀ d, d ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.2.1.edges ↔
        d ∈ M.edges ∨ ∃ e ∈ E, d = dartCode w e.1 e.2 ∨
          d = dartCode w (w.G.nbr e.1 e.2) (w.G.rev e.1 e.2)) ∧
      ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2.length = 2 * E.length ∧
      ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.1 = b - E.length ∧
      -1 ≤ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.1 ∧
      (1 ≤ l → 0 ≤ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.1 →
        ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).1.2.1.freePort
          (w.nodeLabel u) (w.G.degree u) = none) := by
  obtain ⟨hR, hC⟩ := cdfs_gen w l [] u M b (by omega) hM hu
  obtain ⟨E, hE, hEd, hlen, hbd⟩ := hR.expl
  exact ⟨hR.ends, hR.near, hR.sub, hR.nodes, E, fun e he => ⟨(hE.1 e he).1, (hE.1 e he).2,
    (hEd e he).1, (hEd e he).2⟩, hE.2.1, hE.2.2.1, hE.2.2.2, hlen, hbd, hR.low, hC⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
