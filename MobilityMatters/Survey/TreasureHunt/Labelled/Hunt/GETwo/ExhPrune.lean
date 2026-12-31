module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: Prune radius

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| Prune keeps the explored tree within height `< l/2` | `geTwo_pruneAt_near` | PROVED |

The proof reads a tree `T` as the simple graph `trGraph T` on labels (an edge for every dart of
`trDarts T` between distinct labels). `trBall` is the ball of that graph (`mem_trBall_iff`), and
`trDist` is its distance as long as the distance is at most `|T.1|` (`trDist_eq`), which holds for
every label reachable from a label of a label-closed tree (`trGraph_dist_lt_length`: a shortest
path has distinct labels, all in `T.1`). The Prune argument then follows the brief: a kept label
at distance `d ≥ pruneDepth l` lies behind the node `u` at depth `pruneDepth l` of a shortest
path, the rest of that path stays in the subtree hanging at `u`, and `u` was not cut.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The label graph of a tree: an edge between distinct labels joined by a dart of `trDarts T`. -/
def trGraph (T : Tr) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ ∃ e ∈ trDarts T, e.1 = a ∧ e.2.2.1 = b
  symm := ⟨by
    intro a b ⟨hne, e, he, h1, h2⟩
    refine ⟨hne.symm, (e.2.2.1, e.2.2.2, e.1, e.2.1), ?_, h2, h1⟩
    unfold trDarts at he ⊢
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact List.mem_append_left _ he'⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every dart of `trDarts T` has both of its labels in `T.1`, provided `hc` says this of
the darts of `T.2`: the darts of `trDarts T` are the darts of `T.2` together with their
reversals. -/
theorem trDarts_mem {T : Tr} (hc : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) {e : ℕ × ℕ × ℕ × ℕ}
    (he : e ∈ trDarts T) : e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1 := by
  unfold trDarts at he
  rcases List.mem_append.mp he with he | he
  · exact hc e he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨(hc e' he').2, (hc e' he').1⟩

/-- Adjacent labels of `trGraph T` both lie in `T.1`, since an edge comes from a dart of
`trDarts T` (see `trDarts_mem`). -/
theorem trGraph_adj_mem {T : Tr} (hc : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) {a b : ℕ}
    (h : (trGraph T).Adj a b) : a ∈ T.1 ∧ b ∈ T.1 := by
  obtain ⟨-, e, he, rfl, rfl⟩ := h
  exact trDarts_mem hc he

/-- If every dart of `T₁` is a dart of `T₂`, then `trGraph T₁` is a subgraph of `trGraph T₂`:
`trDarts` is monotone in the dart list, reversals included. -/
theorem trGraph_mono {T₁ T₂ : Tr} (h : ∀ e ∈ T₁.2, e ∈ T₂.2) : trGraph T₁ ≤ trGraph T₂ := by
  intro a b ⟨hne, e, he, h1, h2⟩
  refine ⟨hne, e, ?_, h1, h2⟩
  unfold trDarts at he ⊢
  rcases List.mem_append.mp he with he | he
  · exact List.mem_append_left _ (h e he)
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e', h e' he', rfl⟩)

/-- A walk `p` from `b` to `a` of length `n + 1` starts with an edge from `b` to some `z`
and leaves a walk `z → a` of length `n`; this splits the first step off `p`. -/
theorem walk_last {G : SimpleGraph ℕ} {a b n : ℕ} (p : G.Walk b a) (hp : p.length = n + 1) :
    ∃ z, G.Adj b z ∧ ∃ q : G.Walk z a, q.length = n := by
  cases p with
  | nil => simp at hp
  | cons h q => exact ⟨_, h, q, by simpa using hp⟩

/-- A label `b` lies in the ball `trBall T a n` exactly when `b` is reachable from `a` in the
label graph `trGraph T` and its graph distance is at most `n`. -/
theorem mem_trBall_iff (T : Tr) (a : ℕ) (n : ℕ) (b : ℕ) :
    b ∈ trBall T a n ↔ (trGraph T).Reachable a b ∧ (trGraph T).dist a b ≤ n := by
  induction n generalizing b with
  | zero =>
    simp only [trBall, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · rintro ⟨hr, h0⟩
      exact ((hr.dist_eq_zero_iff).mp h0).symm
  | succ n ih =>
    simp only [trBall, List.mem_append, List.mem_map, List.mem_filter, List.contains_iff_mem]
    constructor
    · rintro (hb | ⟨e, ⟨he, hc⟩, rfl⟩)
      · obtain ⟨hr, hd⟩ := (ih b).mp hb
        exact ⟨hr, by omega⟩
      · obtain ⟨hr, hd⟩ := (ih e.1).mp hc
        by_cases heq : e.1 = e.2.2.1
        · rw [← heq]
          exact ⟨hr, by omega⟩
        · have hadj : (trGraph T).Adj e.1 e.2.2.1 := ⟨heq, e, he, rfl, rfl⟩
          refine ⟨hr.trans hadj.reachable, ?_⟩
          obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
          have := SimpleGraph.dist_le (p.concat hadj)
          rw [SimpleGraph.Walk.length_concat] at this
          omega
    · rintro ⟨hr, hd⟩
      by_cases hdn : (trGraph T).dist a b ≤ n
      · exact Or.inl ((ih b).mpr ⟨hr, hdn⟩)
      · right
        obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
        obtain ⟨z, hadj, q, hq⟩ := walk_last p.reverse (n := n) (by
          rw [SimpleGraph.Walk.length_reverse]; omega)
        obtain ⟨-, e, he, h1, h2⟩ := hadj.symm
        refine ⟨e, ⟨he, ?_⟩, h2⟩
        rw [h1]
        refine (ih z).mpr ⟨⟨q.reverse⟩, ?_⟩
        have := SimpleGraph.dist_le q.reverse
        rw [SimpleGraph.Walk.length_reverse] at this
        omega

theorem trDist_eq (T : Tr) (a b : ℕ) (hr : (trGraph T).Reachable a b)
    (hd : (trGraph T).dist a b ≤ T.1.length) : trDist T a b = (trGraph T).dist a b := by
  unfold trDist
  have hfind : (List.range (T.1.length + 1)).find? (fun n => (trBall T a n).contains b) =
      some ((trGraph T).dist a b) := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr (by omega), ?_⟩
    · simpa using (mem_trBall_iff T a _ b).mpr ⟨hr, le_rfl⟩
    · intro j hj
      have : b ∉ trBall T a j := fun h => by
        have := ((mem_trBall_iff T a j b).mp h).2
        omega
      simpa using this
  rw [hfind]
  rfl

theorem trGraph_support_mem {T : Tr} (hc : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) :
    ∀ {a b : ℕ} (p : (trGraph T).Walk a b), a ∈ T.1 → ∀ y ∈ p.support, y ∈ T.1
  | _, _, .nil, ha, y, hy => by
      simp at hy
      subst hy
      exact ha
  | _, _, .cons h p, ha, y, hy => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ha
      · exact trGraph_support_mem hc p (trGraph_adj_mem hc h).2 y hy

theorem trGraph_dist_lt_length {T : Tr} (hc : ∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) {a b : ℕ}
    (ha : a ∈ T.1) (hr : (trGraph T).Reachable a b) : (trGraph T).dist a b < T.1.length := by
  obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist
  have hsub : p.support.Subperm T.1 :=
    hp.support_nodup.subperm (fun y hy => trGraph_support_mem hc p ha y hy)
  have := hsub.length_le
  rw [SimpleGraph.Walk.length_support] at this
  omega

theorem dist_mono_le {G G' : SimpleGraph ℕ} (h : G ≤ G') {a b : ℕ} (hr : G.Reachable a b) :
    G'.dist a b ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.mapLe h)
  rw [SimpleGraph.Walk.length_mapLe] at this
  omega

theorem dist_tri {G : SimpleGraph ℕ} {a b c : ℕ} (h1 : G.Reachable a b) (h2 : G.Reachable b c) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append] at this
  omega

theorem walk_split {G : SimpleGraph ℕ} : ∀ {a b : ℕ} (p : G.Walk a b) (k : ℕ), k ≤ p.length →
    ∃ y, ∃ q1 : G.Walk a y, ∃ q2 : G.Walk y b, q1.length = k ∧ q2.length = p.length - k
  | _, _, p, 0, _ => ⟨_, .nil, p, rfl, by simp⟩
  | _, _, .nil, k + 1, h => by simp at h
  | _, _, .cons hadj p, k + 1, h => by
      obtain ⟨y, q1, q2, h1, h2⟩ := walk_split p k (by simp at h; omega)
      exact ⟨y, .cons hadj q1, q2, by simp [h1], by simp [h2]⟩

theorem walk_split_mem_len {G : SimpleGraph ℕ} : ∀ {a b : ℕ} (p : G.Walk a b) (y : ℕ),
    y ∈ p.support → ∃ q1 : G.Walk a y, ∃ q2 : G.Walk y b, q1.length + q2.length = p.length
  | _, _, .nil, y, hy => by
      simp at hy
      subst hy
      exact ⟨.nil, .nil, rfl⟩
  | _, _, .cons hadj p, y, hy => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨.nil, .cons hadj p, by simp⟩
      · obtain ⟨q1, q2, h⟩ := walk_split_mem_len p y hy
        exact ⟨.cons hadj q1, q2, by simp; omega⟩

theorem trRestrict_adj {T : Tr} {S : List ℕ} {a b : ℕ} (h : (trGraph T).Adj a b) (ha : a ∈ S)
    (hb : b ∈ S) : (trGraph (trRestrict T S)).Adj a b := by
  obtain ⟨hne, e, he, rfl, rfl⟩ := h
  refine ⟨hne, ?_⟩
  unfold trDarts at he
  show ∃ e' ∈ trDarts (trRestrict T S), _
  unfold trDarts
  rcases List.mem_append.mp he with he | he
  · refine ⟨e, List.mem_append_left _ ?_, rfl, rfl⟩
    simp [trRestrict, he, ha, hb]
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨e', ?_, rfl⟩), rfl, rfl⟩
    simp_all [trRestrict]

theorem trRestrict_walk {T : Tr} {S : List ℕ} : ∀ {a b : ℕ} (q : (trGraph T).Walk a b),
    (∀ y ∈ q.support, y ∈ S) →
      ∃ q' : (trGraph (trRestrict T S)).Walk a b, q'.length = q.length
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons h q, hs => by
      obtain ⟨q', hq'⟩ := trRestrict_walk q (fun y hy => hs y (by simp [hy]))
      exact ⟨.cons (trRestrict_adj h (hs _ (by simp)) (hs _ (by simp))) q', by simp [hq']⟩

theorem le_foldr_max {L : List ℕ} {m : ℕ} (h : m ∈ L) : m ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem real_adj (w : GraphAgentInstance) {T : Tr}
    (hr : ∀ e ∈ T.2, ∃ y p, p.val < w.G.degree y ∧ e = dartCode w y p) {a b : ℕ}
    (h : (trGraph T).Adj a b) :
    ∃ y z, w.nodeLabel y = a ∧ w.nodeLabel z = b ∧ w.H.Adj y z := by
  obtain ⟨-, e, he, rfl, rfl⟩ := h
  unfold trDarts at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨y, p, hp, rfl⟩ := hr e he
    exact ⟨y, w.G.nbr y p, rfl, rfl, (w.compat y _).mpr ⟨p, hp, rfl⟩⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨y, p, hp, rfl⟩ := hr e' he'
    exact ⟨w.G.nbr y p, y, rfl, rfl, ((w.compat y _).mpr ⟨p, hp, rfl⟩).symm⟩

theorem real_walk (w : GraphAgentInstance) {T : Tr}
    (hr : ∀ e ∈ T.2, ∃ y p, p.val < w.G.degree y ∧ e = dartCode w y p) :
    ∀ {a b : ℕ} (q : (trGraph T).Walk a b) (v : Fin w.n), w.nodeLabel v = a →
      ∃ z, w.nodeLabel z = b ∧ ∃ r : w.H.Walk v z, r.length = q.length
  | _, _, .nil, v, hv => ⟨v, hv, .nil, rfl⟩
  | _, _, .cons h q, v, hv => by
      obtain ⟨y, z, hy, hz, hyz⟩ := real_adj w hr h
      have : y = v := w.nodeLabel.injective (hy.trans hv.symm)
      subst this
      obtain ⟨t, ht, r, hrl⟩ := real_walk w hr q z hz
      exact ⟨t, ht, .cons hyz r, by simp [hrl]⟩

theorem route_trGraph (w : GraphAgentInstance) {P : Tr} (hc : ∀ e ∈ P.2, e.1 ∈ P.1 ∧ e.2.2.1 ∈ P.1)
    (r : ℕ) {u x : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w (trMap P r) u x es) :
    (trGraph P).Reachable (w.nodeLabel u) (w.nodeLabel x) ∧ (x = u ∨ w.nodeLabel x ∈ P.1) := by
  induction h with
  | nil u => exact ⟨SimpleGraph.Reachable.refl _, Or.inl rfl⟩
  | @cons u y p es hp he ht ih =>
    have he' : dartCode w u p ∈ trDarts P := he
    have hmem := trDarts_mem hc he'
    refine ⟨?_, ?_⟩
    · by_cases heq : w.nodeLabel u = w.nodeLabel (w.G.nbr u p)
      · rw [heq]; exact ih.1
      · have hadj : (trGraph P).Adj (w.nodeLabel u) (w.nodeLabel (w.G.nbr u p)) :=
          ⟨heq, _, he', rfl, rfl⟩
        exact hadj.reachable.trans ih.1
    · rcases ih.2 with rfl | hx
      · exact Or.inr hmem.2
      · exact Or.inr hx

/-- A recorded route in the pruned tree at `v` ends within distance `< l/2` of `v`. -/
theorem geTwo_pruneAt_near (w : GraphAgentInstance) (l : ℕ) (hl : 2 ≤ l) (Ts : List Tr)
    (hTs : TreesClosed Ts)
    (hreal : ∀ T ∈ Ts, ∀ e ∈ T.2, ∃ y p, p.val < w.G.degree y ∧ e = dartCode w y p)
    (v x : Fin w.n) (es : List (ℕ × ℕ × ℕ × ℕ))
    (h : GeTwoRoute w (trMap (pruneAt l Ts (w.nodeLabel v)).2 (w.nodeLabel v)) v x es) :
    w.H.Reachable v x ∧ w.H.dist v x < l / 2 := by
  have hself : w.H.Reachable v v ∧ w.H.dist v v < l / 2 :=
    ⟨SimpleGraph.Reachable.refl _, by rw [SimpleGraph.dist_self]; omega⟩
  unfold pruneAt at h
  split at h
  · cases h with
    | nil => exact hself
    | cons hp he ht => simp [trMap, trDarts] at he
  · rename_i T hT
    have hTm : T ∈ Ts := List.mem_of_find?_eq_some hT
    have hcT := hTs T hTm
    set a := w.nodeLabel v with ha_def
    have ha : a ∈ T.1 := by
      have := List.find?_some hT
      simpa using this
    set P := pruneRest l T a with hP
    have hcP : ∀ e ∈ P.2, e.1 ∈ P.1 ∧ e.2.2.1 ∈ P.1 := trRestrict_closed T _ hcT
    obtain ⟨hrP, hx⟩ := route_trGraph w hcP a h
    rcases hx with rfl | hbP
    · exact hself
    set b := w.nodeLabel x with hb_def
    have hPT : ∀ e ∈ P.2, e ∈ T.2 := fun e he => (List.mem_filter.mp he).1
    let G := trGraph T
    have hrT : G.Reachable a b := hrP.mono (trGraph_mono hPT)
    -- the label distance is < l/2
    have hd : G.dist a b < l / 2 := by
      have hkeep : ∀ Q ∈ pruneCut l T a, b ∉ Q.1 := by
        intro Q hQ hbQ
        simp [hP, pruneRest, trRestrict] at hbP
        exact hbP.2 _ _ hQ hbQ
      have hpD1 : 1 ≤ pruneDepth l := le_max_left _ _
      have hpD2 : l / 4 ≤ pruneDepth l := le_max_right _ _
      have hpD3 : pruneDepth l = 1 ∨ pruneDepth l = l / 4 := max_choice _ _
      by_contra hdl
      set d := G.dist a b with hd_def
      set k := pruneDepth l with hk
      have hkd : k ≤ d := by omega
      obtain ⟨p, hp⟩ := hrT.exists_walk_length_eq_dist
      obtain ⟨u, q1, q2, hq1, hq2⟩ := walk_split p k (by omega)
      have hru : G.Reachable a u := ⟨q1⟩
      have hrub : G.Reachable u b := ⟨q2⟩
      have hdau : G.dist a u ≤ k := hq1 ▸ SimpleGraph.dist_le q1
      have hdub : G.dist u b ≤ d - k := by
        have := SimpleGraph.dist_le q2
        omega
      have htri := dist_tri hru hrub
      have hdau' : G.dist a u = k := by omega
      have hdub' : G.dist u b = d - k := by omega
      have huT : u ∈ T.1 := trGraph_support_mem hcT q1 ha u q1.end_mem_support
      have hlenT : ∀ y, G.Reachable a y → G.dist a y < T.1.length :=
        fun y hy => trGraph_dist_lt_length hcT ha hy
      have hlenU : ∀ y, G.Reachable u y → G.dist u y < T.1.length :=
        fun y hy => trGraph_dist_lt_length hcT huT hy
      have htdu : trDist T a u = k := by
        rw [trDist_eq T a u hru (hlenT u hru).le, hdau']
      -- every label of `q2` lies in the subtree hanging at `u`
      have hsub : ∀ y ∈ q2.support, y ∈ trSubtree T a u := by
        intro y hy
        obtain ⟨r1, r2, hr12⟩ := walk_split_mem_len q2 y hy
        have hruy : G.Reachable u y := ⟨r1⟩
        have hray : G.Reachable a y := hru.trans hruy
        have hryb : G.Reachable y b := ⟨r2⟩
        have h1 := SimpleGraph.dist_le r1
        have h2 := SimpleGraph.dist_le r2
        have t1 := dist_tri hru hruy
        have t2 := dist_tri hray hryb
        have heq : G.dist a y = k + G.dist u y := by omega
        have hyT : y ∈ T.1 := trGraph_support_mem hcT q2 huT y hy
        unfold trSubtree
        rw [List.mem_filter]
        refine ⟨hyT, ?_⟩
        rw [trDist_eq T a y hray (hlenT y hray).le, trDist_eq T u y hruy (hlenU y hruy).le,
          htdu, heq]
        simp
        rfl
      set S := trSubtree T a u with hS
      set R := trRestrict T S with hR
      have hcR : ∀ e ∈ R.2, e.1 ∈ R.1 ∧ e.2.2.1 ∈ R.1 := trRestrict_closed T S hcT
      obtain ⟨q2', hq2'⟩ := trRestrict_walk q2 hsub
      have huR : u ∈ R.1 := by
        simp only [hR, trRestrict, List.mem_filter, List.contains_iff_mem]
        exact ⟨huT, hsub u q2.start_mem_support⟩
      have hbR : b ∈ R.1 := by
        simp only [hR, trRestrict, List.mem_filter, List.contains_iff_mem]
        exact ⟨trGraph_support_mem hcT q2 huT b q2.end_mem_support, hsub b q2.end_mem_support⟩
      have hrR : (trGraph R).Reachable u b := ⟨q2'⟩
      have hRT : trGraph R ≤ G := trGraph_mono fun e he => (List.mem_filter.mp he).1
      have hlo := dist_mono_le hRT hrR
      have hRlen := trGraph_dist_lt_length hcR huR hrR
      have htR : trDist R u b = (trGraph R).dist u b := trDist_eq R u b hrR hRlen.le
      have hecc : trDist R u b ≤ trEcc R u :=
        le_foldr_max (List.mem_map.mpr ⟨b, hbR, rfl⟩)
      by_cases hcut : l / 4 - 1 ≤ trEcc R u
      · apply hkeep R _ hbR
        unfold pruneCut
        refine List.mem_map.mpr ⟨u, ?_, rfl⟩
        simp only [List.mem_filter, List.mem_dedup, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨huT, htdu⟩, hcut⟩
      · omega
    -- back to the real graph
    obtain ⟨p, hp⟩ := hrT.exists_walk_length_eq_dist
    obtain ⟨z, hz, r, hr⟩ := real_walk w (hreal T hTm) p v rfl
    have hzx : z = x := w.nodeLabel.injective hz
    subst hzx
    refine ⟨⟨r⟩, ?_⟩
    have := SimpleGraph.dist_le r
    omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
