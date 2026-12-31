module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Map

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `M ⊆ G`, `B_k(G, s) ⊆ M` and trimming a map to a ball

Piece of hub task 1876 ([Bouchard2023Almost], §4, Algorithm 3 line 11 `M := B_floor(M, v)`, used for
Lemma 5.3). `MapSub w M` is `M ⊆ G` (right root, real node entries, real darts of valid ports, closed
under reversal); `MapContains w M k` is `B_k(G, s) ⊆ M`. `trimMap M k` is `B_k(M, s)` computed in the
map (`Map.near`: labels at map distance `< k` from the root). `Map.radius` reads the radius of a map
that is a ball off the map (`ε_M(s)`, plus one when complete).

| source | Lean | status |
|---|---|---|
| `B_k(M, s) = B_k(G, s)` when `B_k(G, s) ⊆ M ⊆ G` | `represents_trim` | PROVED |
| `M = B_f(G, s)` gives `M ⊆ G`, `B_f ⊆ M` | `mapSub_of_represents` | PROVED |
| the radius read off `B_f(G, s)` gives the same balls `B_{f+k}` | `represents_shift` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- `M ⊆ G`: right root, real node entries, real darts of valid ports, closed under reversal. -/
structure MapSub (w : GraphAgentInstance) (M : Map) : Prop where
  root : M.root = w.nodeLabel (src w)
  node : ∀ x ∈ M.nodes, ∃ v, x = (w.nodeLabel v, w.G.degree v)
  dart : ∀ e ∈ M.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p
  symm : ∀ v p, dartCode w v p ∈ M.edges → dartCode w (w.G.nbr v p) (w.G.rev v p) ∈ M.edges

/-- `B_k(G, s) ⊆ M`. -/
structure MapContains (w : GraphAgentInstance) (M : Map) (k : ℕ) : Prop where
  node : ∀ v, BallNode w k v → (w.nodeLabel v, w.G.degree v) ∈ M.nodes
  dart : ∀ v p, InBall w k v p → dartCode w v p ∈ M.edges

/-- The labels at distance `< k` from the root in the map `M` (darts read in both directions). -/
def Map.near (M : Map) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
      M.root :: (Map.near M k ++ ((M.edges.filter fun e => decide (e.1 ∈ Map.near M k)).map
        fun e => e.2.2.1) ++ ((M.edges.filter fun e => decide (e.2.2.1 ∈ Map.near M k)).map
        fun e => e.1))

/-- `B_k(M, s)`: the darts of `M` with an extremity at distance `< k` from the root in `M`, and the
node entries of the root and of their extremities. -/
def trimMap (M : Map) (k : ℕ) : Map :=
  let E := M.edges.filter fun e => decide (e.1 ∈ M.near k ∨ e.2.2.1 ∈ M.near k)
  { root := M.root
    nodes := M.nodes.filter fun x => decide (x.1 = M.root ∨ ∃ e ∈ E, e.1 = x.1 ∨ e.2.2.1 = x.1)
    edges := E }

/-- `ε_M(s)`: the largest distance from the root in `M`. -/
def Map.ecc (M : Map) : ℕ :=
  ((List.range (M.edges.length + 1)).filter fun k =>
    (M.near (k + 1)).any fun x => !(M.near k).contains x).foldr max 0

/-- The radius of the ball a map is: `ε_M(s)`, plus one if the map is complete. -/
def Map.radius (M : Map) : ℕ := if M.complete then M.ecc + 1 else M.ecc

/-! ## Helper facts: distances, map distances, the eccentricity -/

/-- If `a` is reachable from the source and `b` is adjacent to `a`, then `b` is reachable and its distance from the source is at most that of `a` plus one. -/
theorem trim_adj (w : GraphAgentInstance) {a b : Fin w.n} (hr : w.H.Reachable (src w) a)
    (hab : w.H.Adj a b) :
    w.H.Reachable (src w) b ∧ w.H.dist (src w) b ≤ w.H.dist (src w) a + 1 := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  refine ⟨hr.trans hab.reachable, ?_⟩
  have h := w.H.dist_le (q.concat hab)
  rw [SimpleGraph.Walk.length_concat, hq] at h
  exact h

/-- A node of `B_f(G, s)` is reachable from the source at distance at most `f`. -/
theorem trim_ballNode_dist (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n} (h : BallNode w f v) :
    w.H.Reachable (src w) v ∧ w.H.dist (src w) v ≤ f := by
  rcases h with rfl | ⟨p, hp, hr, hd⟩
  · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  · refine ⟨hr, ?_⟩
    have hadj : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
    have h1 := trim_adj w hr hadj
    have h2 := (trim_adj w h1.1 hadj.symm).2
    omega

/-- Monotonicity in the radius: if `K ≤ K'` and the dart `(v, p)` is in `B_K(G, s)`
(`InBall w K v p`), then it is also in `B_{K'}(G, s)` (`InBall w K' v p`). -/
theorem trim_inBall_mono (w : GraphAgentInstance) {K K' : ℕ} {v : Fin w.n} {p : Fin w.D}
    (hK : K ≤ K') (h : InBall w K v p) : InBall w K' v p :=
  ⟨h.1, h.2.1, h.2.2.imp (fun h => lt_of_lt_of_le h hK) (fun h => lt_of_lt_of_le h hK)⟩

/-- A label at map distance `< j` is also at map distance `< j + 1`. -/
theorem trim_near_succ (M : Map) {j x : ℕ} (h : x ∈ M.near j) : x ∈ M.near (j + 1) := by
  simp [Map.near, h]

/-- A label at map distance `< j` is at map distance `< j + d` for every `d`. -/
theorem trim_near_mono (M : Map) {j x : ℕ} (h : x ∈ M.near j) : ∀ d, x ∈ M.near (j + d)
  | 0 => h
  | d + 1 => trim_near_succ M (trim_near_mono M h d)

/-- Every label at map distance `< j` is the root or an extremity of a recorded dart. -/
theorem trim_near_cases (M : Map) :
    ∀ j x, x ∈ M.near j → x = M.root ∨ ∃ e ∈ M.edges, e.1 = x ∨ e.2.2.1 = x := by
  intro j
  induction j with
  | zero => intro x hx; simp [Map.near] at hx
  | succ j ih =>
    intro x hx
    simp only [Map.near, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hx
    rcases hx with rfl | (hx | ⟨e, ⟨he, _⟩, rfl⟩) | ⟨e, ⟨he, _⟩, rfl⟩
    · exact Or.inl rfl
    · exact ih x hx
    · exact Or.inr ⟨e, he, Or.inr rfl⟩
    · exact Or.inr ⟨e, he, Or.inl rfl⟩

/-- In a map `M ⊆ G`, a label at map distance `< j` is a node at distance `< j` from `s`. -/
theorem trim_near_sound (w : GraphAgentInstance) (M : Map) (hroot : M.root = w.nodeLabel (src w))
    (hdart : ∀ e ∈ M.edges, ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p) :
    ∀ j x, x ∈ M.near j →
      ∃ v, x = w.nodeLabel v ∧ w.H.Reachable (src w) v ∧ w.H.dist (src w) v < j := by
  intro j
  induction j with
  | zero => intro x hx; simp [Map.near] at hx
  | succ j ih =>
    intro x hx
    simp only [Map.near, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hx
    rcases hx with rfl | (hx | ⟨e, ⟨he, hn⟩, rfl⟩) | ⟨e, ⟨he, hn⟩, rfl⟩
    · exact ⟨src w, hroot, SimpleGraph.Reachable.refl _, by simp⟩
    · obtain ⟨v, rfl, hr, hd⟩ := ih x hx
      exact ⟨v, rfl, hr, by omega⟩
    · obtain ⟨u, p, hp, rfl⟩ := hdart e he
      obtain ⟨v, hv, hr, hd⟩ := ih _ hn
      have huv : u = v := w.nodeLabel.injective hv
      subst huv
      obtain ⟨hr', hd'⟩ := trim_adj w hr ((w.compat _ _).2 ⟨p, hp, rfl⟩)
      exact ⟨w.G.nbr u p, rfl, hr', by omega⟩
    · obtain ⟨u, p, hp, rfl⟩ := hdart e he
      obtain ⟨v, hv, hr, hd⟩ := ih _ hn
      have huv : w.G.nbr u p = v := w.nodeLabel.injective hv
      subst huv
      obtain ⟨hr', hd'⟩ := trim_adj w hr ((w.compat _ _).2 ⟨p, hp, rfl⟩).symm
      exact ⟨u, rfl, hr', by omega⟩

/-- If `M` holds the darts of `B_K(G, s)`, every node at distance `< j ≤ K + 1` is at map
distance `< j`. -/
theorem trim_near_complete (w : GraphAgentInstance) (M : Map) {K : ℕ}
    (hroot : M.root = w.nodeLabel (src w))
    (hball : ∀ v p, InBall w K v p → dartCode w v p ∈ M.edges) :
    ∀ j, j ≤ K + 1 → ∀ v, w.H.Reachable (src w) v → w.H.dist (src w) v < j →
      w.nodeLabel v ∈ M.near j := by
  intro j
  induction j with
  | zero => intro _ v _ hd; omega
  | succ j ih =>
    intro hj v hr hd
    by_cases hv : v = src w
    · subst hv
      simp [Map.near, hroot]
    obtain ⟨c, hc, hvc, hcd⟩ := huntMap_predecessor w hr hv
    obtain ⟨p, hp, hpv⟩ := (w.compat c v).1 hvc.symm
    have hcn := ih (by omega) c hc (by omega)
    have hmem := hball c p ⟨hp, hc, Or.inl (by omega)⟩
    simp only [Map.near, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact Or.inr (Or.inl (Or.inr ⟨dartCode w c p, ⟨hmem, hcn⟩, by simp [dartCode, hpv]⟩))

/-- A node at distance `d ≤ f` gives `d` distinct darts of `B_f(G, s)` in `M`. -/
theorem trim_le_length (w : GraphAgentInstance) (M : Map) (f : ℕ)
    (hball : ∀ v p, InBall w f v p → dartCode w v p ∈ M.edges) {v : Fin w.n}
    (hr : w.H.Reachable (src w) v) (d : ℕ) (hd : w.H.dist (src w) v = d) (hk : d ≤ f) :
    d ≤ M.edges.length := by
  classical
  have hex : ∀ i : Fin d, ∃ e, e ∈ M.edges ∧
      ∃ a, w.H.dist (src w) a = i.val ∧ e.1 = w.nodeLabel a := by
    intro i
    have hi := i.isLt
    obtain ⟨b, hb, hbd⟩ := huntMap_vertexAtDistance w (src w) (i.val + 1) d v hr hd (by omega)
    have hbne : b ≠ src w := by
      intro he
      rw [he] at hbd
      simp at hbd
    obtain ⟨a, ha, hba, had⟩ := huntMap_predecessor w hb hbne
    obtain ⟨p, hp, _⟩ := (w.compat a b).1 hba.symm
    exact ⟨dartCode w a p, hball a p ⟨hp, ha, Or.inl (by omega)⟩, a, by omega, rfl⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j hij
    obtain ⟨a, ha, hea⟩ := (hg i).2
    obtain ⟨b, hb, heb⟩ := (hg j).2
    have hl : w.nodeLabel a = w.nodeLabel b := by rw [← hea, ← heb, hij]
    have hab : a = b := w.nodeLabel.injective hl
    apply Fin.ext
    rw [← ha, ← hb, hab]
  have hsub : Finset.univ.image g ⊆ M.edges.toFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr (hg i).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.trans (List.toFinset_card_le _)

/-- An element of a list of naturals is at most the maximum `l.foldr max 0` of that list. -/
theorem trim_le_foldr_max {l : List ℕ} {k : ℕ} (h : k ∈ l) : k ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem trim_foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ k ∈ l, k ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem trim_le_ecc (M : Map) {k : ℕ} (hk : k ≤ M.edges.length) {x : ℕ}
    (hx : x ∈ M.near (k + 1)) (hx' : x ∉ M.near k) : k ≤ M.ecc := by
  unfold Map.ecc
  apply trim_le_foldr_max
  rw [List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [List.any_eq_true]
  exact ⟨x, hx, by simpa using hx'⟩

theorem trim_ecc_le (M : Map) {b : ℕ}
    (h : ∀ k, (∃ x ∈ M.near (k + 1), x ∉ M.near k) → k ≤ b) : M.ecc ≤ b := by
  unfold Map.ecc
  apply trim_foldr_max_le
  intro k hk
  rw [List.mem_filter, List.any_eq_true] at hk
  obtain ⟨_, x, hx, hx'⟩ := hk
  exact h k ⟨x, hx, by simpa using hx'⟩

/-! ## The three statements -/

/-- `B_k(M, s) = B_k(G, s)` when `B_k(G, s) ⊆ M ⊆ G`. -/
theorem represents_trim (w : GraphAgentInstance) (M : Map) (k : ℕ) (hs : MapSub w M)
    (hc : MapContains w M k) : Represents w (trimMap M k) k := by
  have hsound := trim_near_sound w M hs.root hs.dart
  have hcomp := trim_near_complete w M hs.root hc.dart
  have hnear : ∀ v, w.nodeLabel v ∈ M.near k ↔
      w.H.Reachable (src w) v ∧ w.H.dist (src w) v < k := by
    intro v
    constructor
    · intro h
      obtain ⟨u, hu, hr, hd⟩ := hsound k _ h
      obtain rfl := w.nodeLabel.injective hu
      exact ⟨hr, hd⟩
    · rintro ⟨hr, hd⟩
      exact hcomp k (by omega) v hr hd
  have hE : ∀ e, e ∈ (trimMap M k).edges ↔
      e ∈ M.edges ∧ (e.1 ∈ M.near k ∨ e.2.2.1 ∈ M.near k) := by
    intro e
    simp only [trimMap, List.mem_filter, decide_eq_true_eq]
  have hN : ∀ x, x ∈ (trimMap M k).nodes ↔ x ∈ M.nodes ∧
      (x.1 = M.root ∨ ∃ e ∈ (trimMap M k).edges, e.1 = x.1 ∨ e.2.2.1 = x.1) := by
    intro x
    simp only [trimMap, List.mem_filter, decide_eq_true_eq]
  have hdart : ∀ e ∈ (trimMap M k).edges, ∃ v p, InBall w k v p ∧ e = dartCode w v p := by
    intro e he
    obtain ⟨he, hn⟩ := (hE e).1 he
    obtain ⟨v, p, hp, rfl⟩ := hs.dart e he
    refine ⟨v, p, ?_, rfl⟩
    have hadj : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
    rcases hn with h | h
    · obtain ⟨hr, hd⟩ := (hnear v).1 h
      exact ⟨hp, hr, Or.inl hd⟩
    · obtain ⟨hr, hd⟩ := (hnear _).1 h
      exact ⟨hp, (trim_adj w hr hadj.symm).1, Or.inr hd⟩
  have hdm : ∀ v p, InBall w k v p → dartCode w v p ∈ (trimMap M k).edges := by
    intro v p hp
    refine (hE _).2 ⟨hc.dart v p hp, ?_⟩
    have hadj : w.H.Adj v (w.G.nbr v p) := (w.compat _ _).2 ⟨p, hp.1, rfl⟩
    rcases hp.2.2 with hd | hd
    · exact Or.inl ((hnear v).2 ⟨hp.2.1, hd⟩)
    · exact Or.inr ((hnear _).2 ⟨(trim_adj w hp.2.1 hadj).1, hd⟩)
  refine ⟨hs.root, ?_, ?_, hdm, hdart⟩
  · intro v hv
    refine (hN _).2 ⟨hc.node v hv, ?_⟩
    rcases hv with rfl | ⟨p, hp⟩
    · exact Or.inl hs.root.symm
    · exact Or.inr ⟨dartCode w v p, hdm v p hp, Or.inl rfl⟩
  · intro x hx
    obtain ⟨hx, hx'⟩ := (hN x).1 hx
    obtain ⟨v, rfl⟩ := hs.node x hx
    refine ⟨v, ?_, rfl⟩
    rcases hx' with h | ⟨e, he, h⟩
    · exact Or.inl (w.nodeLabel.injective (h.trans hs.root))
    · obtain ⟨u, p, hup, rfl⟩ := hdart e he
      rcases h with h | h
      · obtain rfl := w.nodeLabel.injective h
        exact Or.inr ⟨p, hup⟩
      · obtain rfl := w.nodeLabel.injective h
        exact Or.inr ⟨_, huntMap_reverseInBall w hup⟩

/-- A map that is `B_f(G, s)` is `M ⊆ G` and contains `B_f(G, s)`. -/
theorem mapSub_of_represents (w : GraphAgentInstance) (M : Map) (f : ℕ) (h : Represents w M f) :
    MapSub w M ∧ MapContains w M f := by
  refine ⟨⟨h.root, ?_, ?_, ?_⟩, ⟨h.node_mem, h.dart_mem⟩⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := h.mem_node x hx
    exact ⟨v, rfl⟩
  · intro e he
    obtain ⟨v, p, hp, rfl⟩ := h.mem_dart e he
    exact ⟨v, p, hp.1, rfl⟩
  · intro v p hvp
    obtain ⟨u, q, hq, he⟩ := h.mem_dart _ hvp
    have h1 : w.nodeLabel v = w.nodeLabel u := congrArg Prod.fst he
    have h1' : v = u := w.nodeLabel.injective h1
    subst h1'
    have h2 : p.val = q.val := congrArg (fun e => e.2.1) he
    have h2' : p = q := Fin.ext h2
    subst h2'
    exact h.dart_mem _ _ (huntMap_reverseInBall w hq)

/-- The radius read off the map gives the same balls `B_{f+k}`. -/
theorem represents_shift (w : GraphAgentInstance) (M : Map) (f : ℕ) (h : Represents w M f)
    (k : ℕ) :
    (∀ v p, InBall w (M.radius + k) v p ↔ InBall w (f + k) v p) ∧
      (∀ v, BallNode w (M.radius + k) v ↔ BallNode w (f + k) v) := by
  obtain ⟨hs, hc⟩ := mapSub_of_represents w M f h
  have hsound := trim_near_sound w M hs.root hs.dart
  have hcomp := trim_near_complete w M hs.root hc.dart
  have hle_ecc : ∀ v, w.H.Reachable (src w) v → w.H.dist (src w) v ≤ f →
      w.H.dist (src w) v ≤ M.ecc := by
    intro v hr hd
    refine trim_le_ecc M (trim_le_length w M f hc.dart hr _ rfl hd)
      (hcomp (w.H.dist (src w) v + 1) (by omega) v hr (by omega)) ?_
    intro hx
    obtain ⟨u, hu, _, hud⟩ := hsound _ _ hx
    have huv : v = u := w.nodeLabel.injective hu
    subst huv
    omega
  suffices hI : ∀ v p, InBall w (M.radius + k) v p ↔ InBall w (f + k) v p by
    refine ⟨hI, fun v => ?_⟩
    unfold BallNode
    constructor
    · rintro (h | ⟨p, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, (hI v p).1 hp⟩
    · rintro (h | ⟨p, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, (hI v p).2 hp⟩
  unfold Map.radius
  split_ifs with hcm
  · have hall : ∀ K, (f ≤ K ∨ M.ecc + 1 ≤ K) → ∀ v p,
        (InBall w K v p ↔ p.val < w.G.degree v ∧ w.H.Reachable (src w) v) := by
      intro K hK v p
      constructor
      · intro hb
        exact ⟨hb.1, hb.2.1⟩
      · rintro ⟨hp, hr⟩
        have hbn := ballNode_of_complete w h hcm hr
        rcases hK with hK | hK
        · apply trim_inBall_mono w hK
          have hmem := hc.node v hbn
          have hcm' := hcm
          unfold Map.complete at hcm'
          have hall' := List.all_eq_true.mp hcm' _ hmem
          have hany := List.all_eq_true.mp hall' p.val (List.mem_range.mpr hp)
          obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hany
          have hcode : e.1 = w.nodeLabel v ∧ e.2.1 = p.val := by
            simpa only [Bool.and_eq_true, beq_iff_eq] using heq
          obtain ⟨u, q, hq, rfl⟩ := h.mem_dart e he
          have hu : u = v := w.nodeLabel.injective hcode.1
          subst hu
          have hqp : q = p := Fin.ext hcode.2
          subst hqp
          exact hq
        · have hd := hle_ecc v hr (trim_ballNode_dist w hbn).2
          exact ⟨hp, hr, Or.inl (by omega)⟩
    intro v p
    rw [hall (M.ecc + 1 + k) (Or.inr (by omega)), hall (f + k) (Or.inl (by omega))]
  · have hecc : M.ecc = f := by
      apply le_antisymm
      · apply trim_ecc_le
        rintro j ⟨x, hx, hx'⟩
        by_contra hj
        have key : ∀ y, BallNode w f y → w.nodeLabel y ∈ M.near j := by
          intro y hy
          obtain ⟨hr, hd⟩ := trim_ballNode_dist w hy
          obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le (show f + 1 ≤ j by omega)
          rw [hd']
          exact trim_near_mono M (hcomp (f + 1) le_rfl y hr (by omega)) d
        apply hx'
        rcases trim_near_cases M (j + 1) x hx with rfl | ⟨e, he, hxe⟩
        · rw [hs.root]
          exact key _ (Or.inl rfl)
        · obtain ⟨u, q, hq, rfl⟩ := h.mem_dart e he
          rcases hxe with rfl | rfl
          · exact key u (Or.inr ⟨q, hq⟩)
          · exact key _ (Or.inr ⟨_, huntMap_reverseInBall w hq⟩)
      · have hex : ∃ x ∈ M.nodes, ∃ p ∈ List.range x.2,
            ¬ (M.edges.any fun e => e.1 == x.1 && e.2.1 == p) = true := by
          by_contra hne
          apply hcm
          unfold Map.complete
          refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun p hp => ?_
          by_contra hn
          exact hne ⟨x, hx, p, hp, hn⟩
        obtain ⟨x, hx, p, hp, hpn⟩ := hex
        obtain ⟨v, hv, rfl⟩ := h.mem_node x hx
        have hp' : p < w.G.degree v := List.mem_range.mp hp
        let q : Fin w.D := ⟨p, lt_of_lt_of_le hp' (w.G.degree_le v)⟩
        obtain ⟨hr, hd⟩ := trim_ballNode_dist w hv
        have hnot : ¬ w.H.dist (src w) v < f := by
          intro hlt
          apply hpn
          exact List.any_eq_true.mpr
            ⟨dartCode w v q, h.dart_mem v q ⟨hp', hr, Or.inl hlt⟩, by simp [dartCode, q]⟩
        have := hle_ecc v hr hd
        omega
    intro v p
    rw [hecc]

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
