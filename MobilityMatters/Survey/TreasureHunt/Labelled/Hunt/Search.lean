module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GlobalExpansion

@[expose] public section

/-!
# Treasure hunt with labelled nodes: one phase `Search(x)` ([Bouchard2023Almost], Lemma 5.4)

Piece of hub task 1872. Lemma 5.4 (PDF p.24) for `x = 1` (so `ceil = 2 floor`), for a program
implementing `Search(1)` (Algorithm 3, PDF p.12) on top of `GlobalExpansion` (Lemma 5.3,
`exists_globalExpansion`, which this piece uses), run from the source with the map
`M = B_f(G, s)` and `M` not complete. It ends at the source, moves at least once, returns
`B_{f'}(G, s)` for some `f' > f`, the new nodes were visited during the run, and one of the four
cases holds (costs as moves, explicit constant, plus one): `xf < 3` and `O(e(f+1))`;
`f' > (1 + x/3) f` and `O(e(f))`; `e(f'+1) ≥ 2e(f)` and `O(e(f) log(f+2))`; `e(f+1) ≥ 2e(f)` and
`O(e(f+1))`. Not used: the first bullet's distance bound (only needed in §6).

## The program `searchProg` (Algorithm 3 with `x = 1`)

`floor := ε_M(s)` is `Map.radius M`, which is `f` for an incomplete `M = B_f(G, s)`
(`search_radius_eq`, from `represents_shift`); `ceil := 2 floor`; `GlobalExpansion(1, ⊥)`; stop
if the map has grown enough or `l := ⌊(ceil - floor)/2⌋ = 0` (`floor := f + 1`); first iteration
`GlobalExpansion(l, m)`, stop on success; on failure `ceil := floor + 2l - 1` and the binary
search `searchLoop` between `floor` and `ceil` (fuel `f`, never exhausted) until
`ceil ≤ floor + 1` or the map has grown enough. The maps are trimmed by `exists_globalExpansion`
itself (line 11 of Algorithm 3). Implementation choices, all within the paper's scheme:

* `|M|` is measured as `mapSize M`, the number of distinct darts of the map, which lies between
  `e(r)` and `2e(r)` for `M = B_r(G, s)` (`search_mapSize_bounds`); the budget is
  `m := mapSize M + 1 ≥ e(f) + 1` (so `m ≥ 1`), and the growth test is `4m ≤ mapSize` (the paper's
  `|M| ≥ 2m` with edges counted twice and the `+1`).
* after the first iteration the step is `l := ⌊(ceil - floor + 1)/3⌋` instead of
  `⌊(ceil - floor)/2⌋`: a failure of `GlobalExpansion(l, m)` only certifies the radius
  `floor + 2l - 1`, and with this step both outcomes shrink `ceil - floor - 1` by a factor `2/3`
  (`search_loop_spec`, count `3^(k-1) ≤ 2^(k-1) f`, so `k ≤ 2 log₂ (f + 2) + 2` iterations).

| source | Lean | status |
|---|---|---|
| `|M|` vs `e(r)`: `e(r) ≤ mapSize ≤ 2e(r)` | `search_mapSize_bounds` | PROVED |
| an incomplete `B_f(G, s)` has `ε_M(s) = f` | `search_radius_eq` | PROVED (from `represents_shift`, sibling Trim) |
| the binary search of Algorithm 3 (invariant, iteration count) | `search_loop_spec`, `search_count` | PROVED |
| Lemma 5.4 (PDF p.24), `x = 1`, for an implementation of Algorithm 3 | `exists_search` | PROVED (from the sorry-free `exists_globalExpansion` (#1876) and `represents_shift`) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The specification of `GlobalExpansion` (the conclusion of `exists_globalExpansion`). -/
def GESpec (ge : (D : ℕ) → Obs → ℕ → Option ℕ → Map → Prog D (Bool × Map)) (c : ℕ) : Prop :=
  ∀ (w : GraphAgentInstance) (f l : ℕ) (m : Option ℕ) (M : Map),
    Represents w M f → 1 ≤ l → (m = none → l = 1) → (∀ m0, m = some m0 → 1 ≤ m0) →
    (ge w.D (obsAt w (src w)) l m M).endAt w (src w) = src w ∧
    (m = none →
      ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true ∧
      Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 (f + 1) ∧
      (M.complete = false → ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2 ≠ []) ∧
      ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)) ∧
    (∀ m0, m = some m0 →
      ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2.length ≤ c * (ballEdges w f + m0 + 1) ∧
      (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true →
        Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 (f + l)) ∧
      (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = false →
        Represents w ((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.2 f ∧
        ballEdges w f + m0 < ballEdges w (f + 2 * l - 1))) ∧
    (((ge w.D (obsAt w (src w)) l m M).run w (src w)).1.1 = true → ∀ v, BallNode w (f + l) v →
      BallNode w f v ∨ v ∈ ((ge w.D (obsAt w (src w)) l m M).run w (src w)).2)

/-- `|M|`: the number of distinct darts recorded in the map. -/
def mapSize (M : Map) : ℕ := M.edges.toFinset.card

/-- The darts `(v, p)` of `B_r(G, s)`. -/
def searchDarts (w : GraphAgentInstance) (r : ℕ) : Set (Fin w.n × Fin w.D) :=
  {x | InBall w r x.1 x.2}

/-- The edge of a dart. -/
def dartEdge (w : GraphAgentInstance) (x : Fin w.n × Fin w.D) : Sym2 (Fin w.n) :=
  s(x.1, w.G.nbr x.1 x.2)

/-- Monotonicity of `InBall` in the radius: if `a ≤ b` and the dart `(v, p)` lies in the ball of radius `a` around the source, then it also lies in the ball of radius `b`. -/
theorem search_inBall_mono (w : GraphAgentInstance) {a b : ℕ} (hab : a ≤ b) {v : Fin w.n}
    {p : Fin w.D} (h : InBall w a v p) : InBall w b v p := by
  obtain ⟨hp, hr, hd⟩ := h
  exact ⟨hp, hr, by omega⟩

/-- If `B_{f+1}(G, s)` has no dart outside `B_f(G, s)`, the map `M = B_f(G, s)` is complete. -/
theorem search_complete_of_stable (w : GraphAgentInstance) {M : Map} {f : ℕ}
    (hM : Represents w M f) (hst : ∀ v p, InBall w (f + 1) v p → InBall w f v p) :
    M.complete = true := by
  unfold Map.complete
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨v, hv, rfl⟩ := hM.mem_node x hx
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < w.G.degree v := List.mem_range.mp hp
  have hpD : p < w.D := lt_of_lt_of_le hp' (w.G.degree_le v)
  have hrd : w.H.Reachable (src w) v ∧ w.H.dist (src w) v < f + 1 := by
    rcases hv with rfl | ⟨p0, hp0v, hr0, hd0⟩
    · exact ⟨SimpleGraph.Reachable.refl _, by rw [SimpleGraph.dist_self]; omega⟩
    · refine ⟨hr0, ?_⟩
      rcases hd0 with hd0 | hd0
      · omega
      · have ha : w.H.Adj v (w.G.nbr v p0) := (w.compat _ _).2 ⟨p0, hp0v, rfl⟩
        have hrn : w.H.Reachable (src w) (w.G.nbr v p0) := hr0.trans ha.reachable
        have h1 := hrn.dist_triangle_left v
        have h2 : w.H.dist (w.G.nbr v p0) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm
        omega
  have hin : InBall w f v ⟨p, hpD⟩ := hst v ⟨p, hpD⟩ ⟨hp', hrd.1, Or.inl hrd.2⟩
  rw [List.any_eq_true]
  exact ⟨dartCode w v ⟨p, hpD⟩, hM.dart_mem v ⟨p, hpD⟩ hin, by simp [dartCode]⟩

/-- Contrapositive form of `search_complete_of_stable`: if `M` represents `B_f(G, s)` (`Represents w M f`) and `M.complete = false`, then some dart `(v, p)` lies in `B_{f+1}(G, s)` but not in `B_f(G, s)`, i.e. the ball has grown. -/
theorem search_not_stable (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    (hc : M.complete = false) : ∃ v p, InBall w (f + 1) v p ∧ ¬ InBall w f v p := by
  by_contra h
  push Not at h
  have := search_complete_of_stable w hM h
  rw [hc] at this
  exact Bool.false_ne_true this

/-- For an incomplete `M = B_f(G, s)`, the radius read off the map is `f`. -/
theorem search_radius_eq (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    (hc : M.complete = false) : M.radius = f := by
  by_contra hne
  obtain ⟨v, p, hin, hout⟩ := search_not_stable w hM hc
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := (represents_shift w M f hM (f - M.radius)).1 v p
    rw [show M.radius + (f - M.radius) = f by omega] at this
    exact hout (this.2 (search_inBall_mono w (by omega) hin))
  · have := (represents_shift w M f hM 0).1 v p
    simp only [Nat.add_zero] at this
    exact hout (this.1 (search_inBall_mono w (by omega) hin))

/-- For a map `M` representing `B_r(G, s)` (`Represents w M r`), the number of distinct darts recorded in `M`, `mapSize M`, equals the cardinality of `searchDarts w r`, the set of darts `(v, p)` with `InBall w r v p`. -/
theorem search_mapSize_eq (w : GraphAgentInstance) {M : Map} {r : ℕ} (hM : Represents w M r) :
    mapSize M = (searchDarts w r).ncard := by
  unfold mapSize
  rw [← Set.ncard_coe_finset]
  have hset : (↑M.edges.toFinset : Set (ℕ × ℕ × ℕ × ℕ)) =
      (fun x : Fin w.n × Fin w.D => dartCode w x.1 x.2) '' searchDarts w r := by
    ext e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro he
      obtain ⟨v, p, hp, rfl⟩ := hM.mem_dart e he
      exact ⟨(v, p), hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hM.dart_mem x.1 x.2 hx
  rw [hset, Set.ncard_image_of_injective]
  intro x y hxy
  simp only [dartCode, Prod.mk.injEq] at hxy
  exact Prod.ext (w.nodeLabel.injective hxy.1) (Fin.ext hxy.2.1)

/-- The number of edges of the ball of radius `r`, `ballEdges w r`, is at most the number of darts of `B_r(G, s)`: each such edge is witnessed by a dart `(v, p)` in `searchDarts w r`. -/
theorem search_ballEdges_le (w : GraphAgentInstance) (r : ℕ) :
    ballEdges w r ≤ (searchDarts w r).ncard := by
  have hsub : huntMap_edgeBall w r ⊆ dartEdge w '' searchDarts w r := by
    intro e he
    obtain ⟨he, v, hv, hr, hd⟩ := he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨p, hp, hpu⟩ := (w.compat v u).1 (w.H.mem_edgeSet.mp he)
    exact ⟨(v, p), ⟨hp, hr, Or.inl hd⟩, by simp [dartEdge, hpu]⟩
  calc ballEdges w r = (huntMap_edgeBall w r).ncard := rfl
    _ ≤ (dartEdge w '' searchDarts w r).ncard := Set.ncard_le_ncard hsub
    _ ≤ _ := Set.ncard_image_le

/-- The number of darts of `B_r(G, s)` is at most twice the number of edges of the ball of radius `r`: each edge of the ball is the edge of at most two darts, distinguished by whether the dart's tail is smaller than its head. -/
theorem search_darts_le (w : GraphAgentInstance) (r : ℕ) :
    (searchDarts w r).ncard ≤ 2 * ballEdges w r := by
  have hmaps : ∀ x ∈ searchDarts w r, dartEdge w x ∈ huntMap_edgeBall w r := by
    rintro ⟨v, p⟩ ⟨hp, hr, hd⟩
    have ha : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
    refine ⟨w.H.mem_edgeSet.mpr ha, ?_⟩
    rcases hd with hd | hd
    · exact ⟨v, Sym2.mem_mk_left _ _, hr, hd⟩
    · exact ⟨w.G.nbr v p, Sym2.mem_mk_right _ _, hr.trans ha.reachable, hd⟩
  have hinj : ∀ x ∈ searchDarts w r, ∀ y ∈ searchDarts w r, dartEdge w x = dartEdge w y →
      (x.1 < w.G.nbr x.1 x.2 ↔ y.1 < w.G.nbr y.1 y.2) → x = y := by
    rintro ⟨v, p⟩ ⟨hp, -, -⟩ ⟨u, q⟩ ⟨hq, -, -⟩ hg hlt
    simp only [dartEdge, Sym2.eq_iff] at hg hlt
    rcases hg with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · by_contra hne
      have hpq : p ≠ q := fun h => hne (by rw [h])
      exact w.G.nbr_inj v p q hp hq hpq h2
    · exfalso
      have hav : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
      subst h2
      rw [← h1] at hlt
      rcases lt_or_gt_of_ne hav.ne with h | h
      · exact lt_asymm h (hlt.1 h)
      · exact lt_asymm h (hlt.2 h)
  let A := {x ∈ searchDarts w r | x.1 < w.G.nbr x.1 x.2}
  let B := {x ∈ searchDarts w r | ¬ x.1 < w.G.nbr x.1 x.2}
  have hAB : searchDarts w r ⊆ A ∪ B := by
    intro x hx
    by_cases h : x.1 < w.G.nbr x.1 x.2
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hA : A.ncard ≤ (huntMap_edgeBall w r).ncard := by
    refine Set.ncard_le_ncard_of_injOn (dartEdge w) (fun x hx => hmaps x hx.1) ?_
    intro x hx y hy hxy
    exact hinj x hx.1 y hy.1 hxy (iff_of_true hx.2 hy.2)
  have hB : B.ncard ≤ (huntMap_edgeBall w r).ncard := by
    refine Set.ncard_le_ncard_of_injOn (dartEdge w) (fun x hx => hmaps x hx.1) ?_
    intro x hx y hy hxy
    exact hinj x hx.1 y hy.1 hxy (iff_of_false hx.2 hy.2)
  have h1 : (searchDarts w r).ncard ≤ (A ∪ B).ncard := Set.ncard_le_ncard hAB
  have h2 : (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
  change (searchDarts w r).ncard ≤ 2 * (huntMap_edgeBall w r).ncard
  omega

/-- **`|M|` against `e(r)`**: for `M = B_r(G, s)`, `e(r) ≤ mapSize M ≤ 2 e(r)`. -/
theorem search_mapSize_bounds (w : GraphAgentInstance) {M : Map} {r : ℕ}
    (hM : Represents w M r) : ballEdges w r ≤ mapSize M ∧ mapSize M ≤ 2 * ballEdges w r := by
  rw [search_mapSize_eq w hM]
  exact ⟨search_ballEdges_le w r, search_darts_le w r⟩

/-- An incomplete `B_f(G, s)` with `f ≥ 1` has an edge. -/
theorem search_ballEdges_pos (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    (hc : M.complete = false) (hf : 1 ≤ f) : 1 ≤ ballEdges w f := by
  obtain ⟨v, p, hin, hout⟩ := search_not_stable w hM hc
  have hr := hin.2.1
  have hv : v ≠ src w := by
    rintro rfl
    exact hout ⟨hin.1, hin.2.1, Or.inl (by rw [SimpleGraph.dist_self]; omega)⟩
  have hd0 : w.H.dist (src w) v ≠ 0 := fun h0 => hv ((hr.dist_eq_zero_iff).1 h0).symm
  obtain ⟨c, hrc, hdc⟩ :=
    huntMap_vertexAtDistance w (src w) 1 (w.H.dist (src w) v) v hr rfl (by omega)
  have hadj : w.H.Adj (src w) c := SimpleGraph.dist_eq_one_iff_adj.mp hdc
  have hmem : s(src w, c) ∈ huntMap_edgeBall w f :=
    ⟨w.H.mem_edgeSet.mpr hadj, src w, Sym2.mem_mk_left _ _,
      SimpleGraph.Reachable.refl _, by rw [SimpleGraph.dist_self]; omega⟩
  change 1 ≤ (huntMap_edgeBall w f).ncard
  exact (Set.ncard_pos).2 ⟨_, hmem⟩

/-- Unfolding `Prog.bind` on the run from the source when `x` ends at the source (`hx`): the result is `g` applied to `x`'s output, run from the source, and the move list is `x`'s moves followed by `g`'s moves. -/
theorem search_run_bind {α β : Type} (w : GraphAgentInstance) (x : Prog w.D α)
    (g : α → Prog w.D β) (hx : x.endAt w (src w) = src w) :
    (Prog.bind x g).run w (src w) =
      (((g (x.run w (src w)).1).run w (src w)).1,
        (x.run w (src w)).2 ++ ((g (x.run w (src w)).1).run w (src w)).2) := by
  rw [Prog.run_bind, hx]

/-- Unfolding `Prog.bind` for the end position when `x` ends at the source (`hx`): the bound program ends where `g` applied to `x`'s output ends when run from the source. -/
theorem search_endAt_bind {α β : Type} (w : GraphAgentInstance) (x : Prog w.D α)
    (g : α → Prog w.D β) (hx : x.endAt w (src w) = src w) :
    (Prog.bind x g).endAt w (src w) = (g (x.run w (src w)).1).endAt w (src w) := by
  have hx' : ((x.run w (src w)).2.getLast?).getD (src w) = src w := hx
  unfold Prog.endAt
  rw [Prog.run_bind, hx]
  dsimp only
  rw [getLast?_append_getD, hx']

/-- Running `Prog.ret a` from any vertex `v` returns the value `a` and makes no moves. -/
theorem search_ret_run {α : Type} (w : GraphAgentInstance) (a : α) (v : Fin w.n) :
    (Prog.ret a : Prog w.D α).run w v = (a, []) := rfl

/-- `Prog.ret a` run from any vertex `v` ends at that same vertex `v`. -/
theorem search_ret_endAt {α : Type} (w : GraphAgentInstance) (a : α) (v : Fin w.n) :
    (Prog.ret a : Prog w.D α).endAt w v = v := rfl

/-- The binary search of `Search(1)` between `floor = fl` and `ceil = cl` (fuel `N`). -/
def searchLoop (ge : (D : ℕ) → Obs → ℕ → Option ℕ → Map → Prog D (Bool × Map)) (D : ℕ) (o : Obs) (m : ℕ) :
    ℕ → ℕ → ℕ → Map → Prog D Map
  | 0, _, _, M => .ret M
  | N + 1, fl, cl, M =>
      if cl ≤ fl + 1 ∨ 4 * m ≤ mapSize M then .ret M else
      Prog.bind (ge D o ((cl - fl + 1) / 3) (some m) M) fun y =>
        if y.1 then searchLoop ge D o m N (fl + (cl - fl + 1) / 3) cl y.2
        else searchLoop ge D o m N fl (fl + 2 * ((cl - fl + 1) / 3) - 1) y.2

/-- **`Search(1)`** (Algorithm 3 with `x = 1`) on top of `ge`, from the map `M`. -/
def searchProg (ge : (D : ℕ) → Obs → ℕ → Option ℕ → Map → Prog D (Bool × Map)) (D : ℕ) (o : Obs) (M : Map) :
    Prog D Map :=
  Prog.bind (ge D o 1 none M) fun y =>
    if 4 * (mapSize M + 1) ≤ mapSize y.2 ∨ (M.radius - 1) / 2 = 0 then .ret y.2 else
    Prog.bind (ge D o ((M.radius - 1) / 2) (some (mapSize M + 1)) y.2) fun z =>
      if z.1 then .ret z.2 else
      searchLoop ge D o (mapSize M + 1) M.radius (M.radius + 1)
        (M.radius + 2 * ((M.radius - 1) / 2)) z.2

/-- One induction step for the iteration-count bound: if `3 * h' ≤ 2 * h`, `1 ≤ h`, and `k = 0` or `3 ^ (k - 1) ≤ 2 ^ (k - 1) * h'`, then `3 ^ k ≤ 2 ^ k * h`. -/
theorem search_pow_step {k h h' : ℕ} (hh : 3 * h' ≤ 2 * h) (h1 : 1 ≤ h)
    (hk : k = 0 ∨ 3 ^ (k - 1) ≤ 2 ^ (k - 1) * h') : 3 ^ k ≤ 2 ^ k * h := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using h1
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases hk with hk | hk
    · omega
    · rw [Nat.add_sub_cancel] at hk
      calc 3 ^ (j + 1) = 3 * 3 ^ j := by ring
        _ ≤ 3 * (2 ^ j * h') := Nat.mul_le_mul_left _ hk
        _ = 2 ^ j * (3 * h') := by ring
        _ ≤ 2 ^ j * (2 * h) := Nat.mul_le_mul_left _ hh
        _ = 2 ^ (j + 1) * h := by ring

/-- Auxiliary exponential bound used by `search_count`: for every `j`, `2 ^ (j / 2) * 2 ^ j ≤ 3 ^ j`, proved by two-step induction. -/
theorem search_pow_aux : ∀ j : ℕ, 2 ^ (j / 2) * 2 ^ j ≤ 3 ^ j
  | 0 => by norm_num
  | 1 => by norm_num
  | j + 2 => by
    have ih := search_pow_aux j
    have e1 : (j + 2) / 2 = j / 2 + 1 := by omega
    calc 2 ^ ((j + 2) / 2) * 2 ^ (j + 2) = 8 * (2 ^ (j / 2) * 2 ^ j) := by rw [e1]; ring
      _ ≤ 8 * 3 ^ j := Nat.mul_le_mul_left 8 ih
      _ ≤ 9 * 3 ^ j := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ (j + 2) := by ring

/-- The iteration count: `3^(k-1) ≤ 2^(k-1) H` gives `k ≤ 2 log₂ H + 2`. -/
theorem search_count {k H : ℕ} (hk : k = 0 ∨ 3 ^ (k - 1) ≤ 2 ^ (k - 1) * H) :
    k ≤ 2 * Nat.log 2 H + 2 := by
  rcases hk with rfl | hk
  · omega
  · have h1 := search_pow_aux (k - 1)
    have h2 : 2 ^ ((k - 1) / 2) * 2 ^ (k - 1) ≤ H * 2 ^ (k - 1) := by
      rw [mul_comm H]; exact le_trans h1 hk
    have h3 : 2 ^ ((k - 1) / 2) ≤ H := Nat.le_of_mul_le_mul_right h2 (by positivity)
    have h4 : (k - 1) / 2 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by norm_num) h3
    omega

/-- **The binary search** (the loop of Algorithm 3 after a failed first iteration): with
`B_fl(G, s)` known, `2e(f) < e(cl)`, it ends at the source with some `B_{f'}(G, s)`, `f' ≥ fl`,
`e(f' + 1) ≥ 2e(f)`, the new nodes visited, after `k` calls with `3^(k-1) ≤ 2^(k-1)(cl - fl - 1)`
of cost `c(5m + 1)` each. -/
theorem search_loop_spec (ge : (D : ℕ) → Obs → ℕ → Option ℕ → Map → Prog D (Bool × Map)) (c : ℕ)
    (hge : GESpec ge c) (w : GraphAgentInstance) (f m : ℕ) (hm : ballEdges w f + 1 ≤ m) :
    ∀ (N fl cl : ℕ) (M : Map), Represents w M fl → f ≤ fl → fl < cl → cl ≤ fl + 1 + N →
      2 * ballEdges w f < ballEdges w cl →
      (searchLoop ge w.D (obsAt w (src w)) m N fl cl M).endAt w (src w) = src w ∧
      ∃ f', fl ≤ f' ∧ Represents w ((searchLoop ge w.D (obsAt w (src w)) m N fl cl M).run w (src w)).1 f' ∧
        (∀ v, BallNode w f' v →
          BallNode w fl v ∨ v ∈ ((searchLoop ge w.D (obsAt w (src w)) m N fl cl M).run w (src w)).2) ∧
        2 * ballEdges w f ≤ ballEdges w (f' + 1) ∧
        ∃ k, (k = 0 ∨ 3 ^ (k - 1) ≤ 2 ^ (k - 1) * (cl - fl - 1)) ∧
          ((searchLoop ge w.D (obsAt w (src w)) m N fl cl M).run w (src w)).2.length ≤ k * (c * (5 * m + 1)) := by
  intro N
  induction N with
  | zero =>
    intro fl cl M hM hf hlt hcl hce
    refine ⟨rfl, fl, le_rfl, hM, fun v hv => Or.inl hv, ?_, 0, Or.inl rfl, by simp [searchLoop,
      Prog.run]⟩
    exact le_of_lt (lt_of_lt_of_le hce (ballEdges_mono w (by omega)))
  | succ N ih =>
    intro fl cl M hM hf hlt hcl hce
    by_cases hstop : cl ≤ fl + 1 ∨ 4 * m ≤ mapSize M
    · have hrun : searchLoop ge w.D (obsAt w (src w)) m (N + 1) fl cl M = .ret M := by
        rw [searchLoop, ite_eq_left_of_eq_true _ _ (eq_true hstop)]
      rw [hrun]
      refine ⟨rfl, fl, le_rfl, hM, fun v hv => Or.inl hv, ?_, 0, Or.inl rfl, by simp [Prog.run]⟩
      rcases hstop with h | h
      · exact le_of_lt (lt_of_lt_of_le hce (ballEdges_mono w h))
      · have hb := (search_mapSize_bounds w hM).2
        have h2 : ballEdges w fl ≤ ballEdges w (fl + 1) := ballEdges_mono w (by omega)
        omega
    · obtain ⟨l, hl⟩ : ∃ l, (cl - fl + 1) / 3 = l := ⟨_, rfl⟩
      have hstop' : fl + 1 < cl ∧ mapSize M < 4 * m := by omega
      have hl1 : 1 ≤ l := by omega
      have hrun : searchLoop ge w.D (obsAt w (src w)) m (N + 1) fl cl M =
          Prog.bind (ge w.D (obsAt w (src w)) l (some m) M) (fun y =>
            if y.1 then searchLoop ge w.D (obsAt w (src w)) m N (fl + l) cl y.2
            else searchLoop ge w.D (obsAt w (src w)) m N fl (fl + 2 * l - 1) y.2) := by
        rw [searchLoop, ite_eq_right_of_eq_false _ _ (eq_false hstop), hl]
      obtain ⟨hend, -, hsome, htrue⟩ :=
        hge w fl l (some m) M hM hl1 (by intro h; cases h) (fun m0 h => by cases h; omega)
      obtain ⟨hcost, hT, hF⟩ := hsome m rfl
      have hsz := (search_mapSize_bounds w hM).1
      have hmono : ballEdges w f ≤ ballEdges w fl := ballEdges_mono w hf
      have hc1 : ((ge w.D (obsAt w (src w)) l (some m) M).run w (src w)).2.length ≤ c * (5 * m + 1) :=
        le_trans hcost (Nat.mul_le_mul_left _ (by omega))
      rw [hrun, search_endAt_bind w _ _ hend, search_run_bind w _ _ hend]
      dsimp only
      by_cases hb : ((ge w.D (obsAt w (src w)) l (some m) M).run w (src w)).1.1 = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        obtain ⟨hend', f', hf', hRep', hvis', hball', k, hk, hcost'⟩ :=
          ih (fl + l) cl _ (hT hb) (by omega) (by omega) (by omega) hce
        refine ⟨hend', f', by omega, hRep', ?_, hball', k + 1, ?_, ?_⟩
        · intro v hv
          rcases hvis' v hv with h | h
          · rcases htrue hb v h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (List.mem_append_left _ h')
          · exact Or.inr (List.mem_append_right _ h)
        · refine Or.inr ?_
          rw [Nat.add_sub_cancel]
          exact search_pow_step (by omega) (by omega) hk
        · rw [List.length_append]
          calc _ ≤ c * (5 * m + 1) + k * (c * (5 * m + 1)) := add_le_add hc1 hcost'
            _ = (k + 1) * (c * (5 * m + 1)) := by ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        have hb' : ((ge w.D (obsAt w (src w)) l (some m) M).run w (src w)).1.1 = false := by simpa using hb
        obtain ⟨hRepF, hgrow⟩ := hF hb'
        obtain ⟨hend', f', hf', hRep', hvis', hball', k, hk, hcost'⟩ :=
          ih fl (fl + 2 * l - 1) _ hRepF hf (by omega) (by omega) (by omega)
        refine ⟨hend', f', hf', hRep', ?_, hball', k + 1, ?_, ?_⟩
        · intro v hv
          rcases hvis' v hv with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_right _ h)
        · refine Or.inr ?_
          rw [Nat.add_sub_cancel]
          exact search_pow_step (by omega) (by omega) hk
        · rw [List.length_append]
          calc _ ≤ c * (5 * m + 1) + k * (c * (5 * m + 1)) := add_le_add hc1 hcost'
            _ = (k + 1) * (c * (5 * m + 1)) := by ring

/-- **[Bouchard2023Almost], Lemma 5.4** (`x = 1`): a program `search D M` with the properties of
one phase `Search(1)`, run from the source with an incomplete `M = B_f(G, s)`. -/
theorem exists_search :
    ∃ (search : (D : ℕ) → Obs → Map → Prog D Map) (c : ℕ),
      ∀ (w : GraphAgentInstance) (f : ℕ) (M : Map), Represents w M f → M.complete = false →
        ((search w.D (obsAt w (src w)) M).run w (src w)).2 ≠ [] ∧
        (search w.D (obsAt w (src w)) M).endAt w (src w) = src w ∧
        ∃ f', f < f' ∧ Represents w ((search w.D (obsAt w (src w)) M).run w (src w)).1 f' ∧
          (∀ v, BallNode w f' v → BallNode w f v ∨ v ∈ ((search w.D (obsAt w (src w)) M).run w (src w)).2) ∧
          ((f < 3 ∧
              ((search w.D (obsAt w (src w)) M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)) ∨
            (4 * f < 3 * f' ∧
              ((search w.D (obsAt w (src w)) M).run w (src w)).2.length ≤ c * (ballEdges w f + 1)) ∨
            (2 * ballEdges w f ≤ ballEdges w (f' + 1) ∧
              ((search w.D (obsAt w (src w)) M).run w (src w)).2.length ≤
                c * (ballEdges w f * Nat.log 2 (f + 2) + 1)) ∨
            (2 * ballEdges w f ≤ ballEdges w (f + 1) ∧
              ((search w.D (obsAt w (src w)) M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1))) := by
  obtain ⟨ge, c, hge⟩ := exists_globalExpansion
  have hspec : GESpec ge c := hge
  refine ⟨searchProg ge, 64 * c, ?_⟩
  intro w f M hM hinc
  have hR : M.radius = f := search_radius_eq w hM hinc
  have hsz0 := search_mapSize_bounds w hM
  obtain ⟨m, hm⟩ : ∃ m, mapSize M + 1 = m := ⟨_, rfl⟩
  obtain ⟨hend1, hnone1, -, htrue1⟩ :=
    hspec w f 1 none M hM le_rfl (fun _ => rfl) (by intro m0 h; cases h)
  obtain ⟨hb1, hRep1, hne1, hcost1⟩ := hnone1 rfl
  have hvis1 := htrue1 hb1
  have hne1' := hne1 hinc
  have hsz1 := search_mapSize_bounds w hRep1
  have hprog : searchProg ge w.D (obsAt w (src w)) M = Prog.bind (ge w.D (obsAt w (src w)) 1 none M) (fun y =>
      if 4 * m ≤ mapSize y.2 ∨ (f - 1) / 2 = 0 then .ret y.2 else
      Prog.bind (ge w.D (obsAt w (src w)) ((f - 1) / 2) (some m) y.2) fun z =>
        if z.1 then .ret z.2 else
        searchLoop ge w.D (obsAt w (src w)) m f (f + 1) (f + 2 * ((f - 1) / 2)) z.2) := by
    unfold searchProg
    rw [hR, hm]
  rw [hprog, search_endAt_bind w _ _ hend1, search_run_bind w _ _ hend1]
  dsimp only
  by_cases hA : 4 * m ≤ mapSize ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2 ∨ (f - 1) / 2 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hA), search_ret_run, search_ret_endAt]
    dsimp only
    rw [List.append_nil]
    refine ⟨hne1', rfl, f + 1, by omega, hRep1, hvis1, ?_⟩
    by_cases hf3 : f < 3
    · exact Or.inl ⟨hf3, le_trans hcost1 (Nat.mul_le_mul_right _ (by omega))⟩
    · have h4 : 4 * m ≤ mapSize ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
      exact le_trans hcost1 (Nat.mul_le_mul_right _ (by omega))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hA)]
    have hA' : mapSize ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2 < 4 * m ∧ 1 ≤ (f - 1) / 2 := by
      omega
    obtain ⟨l0, hl0⟩ : ∃ l0, (f - 1) / 2 = l0 := ⟨_, rfl⟩
    rw [hl0]
    have hl01 : 1 ≤ l0 := by omega
    have he1 : ballEdges w (f + 1) < 4 * m := by omega
    obtain ⟨hend2, -, hsome2, htrue2⟩ :=
      hspec w (f + 1) l0 (some m) _ hRep1 hl01 (by intro h; cases h)
        (fun m0 h => by cases h; omega)
    obtain ⟨hcost2, hT2, hF2⟩ := hsome2 m rfl
    rw [search_endAt_bind w _ _ hend2, search_run_bind w _ _ hend2]
    dsimp only
    by_cases hb2 : ((ge w.D (obsAt w (src w)) l0 (some m) ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2).run w
        (src w)).1.1 = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb2), search_ret_run, search_ret_endAt]
      dsimp only
      rw [List.append_nil]
      refine ⟨by simp [hne1'], rfl, f + 1 + l0, by omega, hT2 hb2, ?_, ?_⟩
      · intro v hv
        rcases htrue2 hb2 v hv with h | h
        · rcases hvis1 v h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_append_left _ h')
        · exact Or.inr (List.mem_append_right _ h)
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        rw [List.length_append]
        calc _ ≤ c * (ballEdges w (f + 1) + 1) + c * (ballEdges w (f + 1) + m + 1) :=
              add_le_add hcost1 hcost2
          _ = c * (2 * ballEdges w (f + 1) + m + 2) := by ring
          _ ≤ c * (64 * (ballEdges w f + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 64 * c * (ballEdges w f + 1) := by ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb2)]
      have hb2' : ((ge w.D (obsAt w (src w)) l0 (some m) ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2).run w
          (src w)).1.1 = false := by simpa using hb2
      obtain ⟨hRep2, hgrow2⟩ := hF2 hb2'
      rw [show f + 1 + 2 * l0 - 1 = f + 2 * l0 by omega] at hgrow2
      have hmono : ballEdges w f ≤ ballEdges w (f + 1) := ballEdges_mono w (by omega)
      obtain ⟨hend3, f', hf', hRep3, hvis3, hball3, k, hk, hcost3⟩ :=
        search_loop_spec ge c hspec w f m (by omega) f (f + 1) (f + 2 * l0) _ hRep2
          (by omega) (by omega) (by omega) (by omega)
      refine ⟨by simp [hne1'], hend3, f', by omega, hRep3, ?_, ?_⟩
      · intro v hv
        rcases hvis3 v hv with h | h
        · rcases hvis1 v h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_append_left _ h')
        · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ h))
      · refine Or.inr (Or.inr (Or.inl ⟨hball3, ?_⟩))
        have hepos : 1 ≤ ballEdges w f := search_ballEdges_pos w hM hinc (by omega)
        have hLg : 2 ≤ Nat.log 2 (f + 2) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
        have hkc := search_count hk
        have hlogm : Nat.log 2 (f + 2 * l0 - (f + 1) - 1) ≤ Nat.log 2 (f + 2) :=
          Nat.log_mono_right (by omega)
        have hX : k * (5 * m + 1) ≤ 48 * (ballEdges w f * Nat.log 2 (f + 2)) := by
          have h1 : k ≤ 3 * Nat.log 2 (f + 2) := by omega
          have h2 : 5 * m + 1 ≤ 16 * ballEdges w f := by omega
          calc k * (5 * m + 1) ≤ (3 * Nat.log 2 (f + 2)) * (16 * ballEdges w f) :=
                Nat.mul_le_mul h1 h2
            _ = 48 * (ballEdges w f * Nat.log 2 (f + 2)) := by ring
        have hY : 2 * ballEdges w f ≤ ballEdges w f * Nat.log 2 (f + 2) := by
          calc 2 * ballEdges w f = ballEdges w f * 2 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hLg
        have hcost3' : ((searchLoop ge w.D (obsAt w (src w)) m f (f + 1) (f + 2 * l0) ((ge w.D (obsAt w (src w)) l0 (some m)
            ((ge w.D (obsAt w (src w)) 1 none M).run w (src w)).1.2).run w (src w)).1.2).run w (src w)).2.length ≤
            c * (k * (5 * m + 1)) := by
          calc _ ≤ k * (c * (5 * m + 1)) := hcost3
            _ = c * (k * (5 * m + 1)) := by ring
        rw [List.length_append, List.length_append]
        have hin : 2 * ballEdges w (f + 1) + m + 2 + k * (5 * m + 1) ≤
            64 * (ballEdges w f * Nat.log 2 (f + 2) + 1) := by
          generalize ballEdges w f * Nat.log 2 (f + 2) = P at hX hY ⊢
          generalize k * (5 * m + 1) = X at hX ⊢
          omega
        calc _ ≤ c * (ballEdges w (f + 1) + 1) +
              (c * (ballEdges w (f + 1) + m + 1) + c * (k * (5 * m + 1))) :=
              add_le_add hcost1 (add_le_add hcost2 hcost3')
          _ = c * (2 * ballEdges w (f + 1) + m + 2 + k * (5 * m + 1)) := by ring
          _ ≤ c * (64 * (ballEdges w f * Nat.log 2 (f + 2) + 1)) := Nat.mul_le_mul_left _ hin
          _ = 64 * c * (ballEdges w f * Nat.log 2 (f + 2) + 1) := by ring

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
