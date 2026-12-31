module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: Explore at one node: one CDFS insertion

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Explore at one node: one CDFS insertion | `geTwo_exploreAct_spec` (helpers `exploreNormalize_trGood`, `cdfs_insOK`, `cdfsLoop_insOK`) | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- For a finite type `V` and `a : V`, the elements other than `a` number one fewer than `V`: `Nat.card {v // v ≠ a} + 1 = Nat.card V`. Used to count the non-root nodes of a tree. -/
theorem geTwo_card_ne_add_one {V : Type} [Fintype V] [DecidableEq V] (a : V) :
    Nat.card {v : V // v ≠ a} + 1 = Nat.card V := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

/-- After any number `n` of rounds, `exploreParents` still gives the root as its own parent: `exploreParents vs adj root n root = some root`. -/
theorem exploreParents_root {V : Type*} [DecidableEq V] (vs : List V) (adj : V → V → Bool)
    (root : V) : ∀ n, exploreParents vs adj root n root = some root := by
  intro n
  induction n with
  | zero => simp [exploreParents]
  | succ n ih => simp [exploreParents, ih]

/-- The tree inserted by Explore is good when the raw dart graph is connected and every label is
within the normalisation depth of the root. -/
theorem exploreNormalize_trGood (L : List ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ)) (r depth : ℕ)
    (hr : r ∈ L.toFinset) (hg : (exploreDartGraph L.toFinset raw).Connected)
    (hd : ∀ v, (exploreDartGraph L.toFinset raw).dist ⟨r, hr⟩ v ≤ depth) :
    TrGood (L, exploreNormalize L raw r depth) := by
  classical
  set G := exploreDartGraph L.toFinset raw with hG
  set root : L.toFinset := ⟨r, hr⟩ with hroot
  set P := exploreObservedParent L raw root depth with hPdef
  have hP : ∀ v, v ≠ root → ∃ u, P v = some u ∧ G.Adj v u ∧ G.dist root u + 1 = G.dist root v :=
    fun v hv => exploreObservedParent_spec L raw root v depth hg (hd v) hv
  have hProot : P root = some root := exploreParents_root _ _ _ _
  have hnorm : exploreNormalize L raw r depth = raw.filter fun e =>
      if hx : e.1 ∈ L.toFinset then
        if hy : e.2.2.1 ∈ L.toFinset then
          ((⟨e.1, hx⟩ : L.toFinset) != ⟨e.2.2.1, hy⟩ &&
            (P ⟨e.1, hx⟩ == some ⟨e.2.2.1, hy⟩ || P ⟨e.2.2.1, hy⟩ == some ⟨e.1, hx⟩))
        else false
      else false := by
    unfold exploreNormalize
    simp only [hr, ↓reduceDIte]; rfl
  have hmem : ∀ e, e ∈ exploreNormalize L raw r depth ↔ e ∈ raw ∧ ∃ hx : e.1 ∈ L.toFinset,
      ∃ hy : e.2.2.1 ∈ L.toFinset, (⟨e.1, hx⟩ : L.toFinset) ≠ ⟨e.2.2.1, hy⟩ ∧
        (P ⟨e.1, hx⟩ = some ⟨e.2.2.1, hy⟩ ∨ P ⟨e.2.2.1, hy⟩ = some ⟨e.1, hx⟩) := by
    intro e
    rw [hnorm, List.mem_filter]
    by_cases hx : e.1 ∈ L.toFinset
    · by_cases hy : e.2.2.1 ∈ L.toFinset
      · simp [hx, hy]
      · simp [hx, hy]
    · simp [hx]
  set T' := exploreDartGraph L.toFinset (exploreNormalize L raw r depth) with hT'
  have hfwd : ∀ a c : L.toFinset, T'.Adj a c → a ≠ c ∧ (P a = some c ∨ P c = some a) := by
    rintro a c ⟨hne, e, he, h⟩
    obtain ⟨-, hx, hy, -, hpar⟩ := (hmem e).1 he
    refine ⟨hne, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : (⟨e.1, hx⟩ : L.toFinset) = a := Subtype.ext h1
      have hc : (⟨e.2.2.1, hy⟩ : L.toFinset) = c := Subtype.ext h2
      rw [ha, hc] at hpar
      exact hpar
    · have ha : (⟨e.1, hx⟩ : L.toFinset) = c := Subtype.ext h1
      have hc : (⟨e.2.2.1, hy⟩ : L.toFinset) = a := Subtype.ext h2
      rw [ha, hc] at hpar
      exact hpar.symm
  have hback : ∀ a c : L.toFinset, a ≠ c → P a = some c → T'.Adj a c := by
    intro a c hne hac
    have hanr : a ≠ root := by
      rintro rfl
      rw [hProot] at hac
      exact hne (Option.some.inj hac)
    obtain ⟨u, hu, hadj, -⟩ := hP a hanr
    rw [hac] at hu
    cases Option.some.inj hu
    obtain ⟨-, e, he, h⟩ := hadj
    refine ⟨hne, e, (hmem e).2 ⟨he, ?_⟩, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1 ▸ a.2, h2 ▸ c.2, ?_, Or.inl ?_⟩
      · intro hh; exact hne (Subtype.ext (by have := congrArg Subtype.val hh; simp at this; omega))
      · have ha : (⟨e.1, h1 ▸ a.2⟩ : L.toFinset) = a := Subtype.ext h1
        have hc : (⟨e.2.2.1, h2 ▸ c.2⟩ : L.toFinset) = c := Subtype.ext h2
        rw [ha, hc]; exact hac
    · refine ⟨h1 ▸ c.2, h2 ▸ a.2, ?_, Or.inr ?_⟩
      · intro hh; exact hne (Subtype.ext (by have := congrArg Subtype.val hh; simp at this; omega))
      · have ha : (⟨e.2.2.1, h2 ▸ a.2⟩ : L.toFinset) = a := Subtype.ext h2
        have hc : (⟨e.1, h1 ▸ c.2⟩ : L.toFinset) = c := Subtype.ext h1
        rw [ha, hc]; exact hac
  have hreach : ∀ n, ∀ v, G.dist root v = n → T'.Reachable root v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hvr : v = root
      · subst hvr; exact SimpleGraph.Reachable.refl _
      · obtain ⟨u, hu, hadj, hdist⟩ := hP v hvr
        have hru := ih (G.dist root u) (by omega) u rfl
        exact hru.trans (hback v u hadj.ne hu).symm.reachable
  have hconn : T'.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable T').mpr
      ⟨root, fun v => hreach _ v rfl⟩
  have hf : ∀ v : {v : L.toFinset // v ≠ root}, s(v.1, (P v.1).getD root) ∈ T'.edgeSet := by
    rintro ⟨v, hv⟩
    obtain ⟨u, hu, hadj, -⟩ := hP v hv
    rw [hu, Option.getD_some, SimpleGraph.mem_edgeSet]
    exact hback v u hadj.ne hu
  let f : {v : L.toFinset // v ≠ root} → T'.edgeSet := fun v => ⟨_, hf v⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a c =>
      obtain ⟨hne, hpar⟩ := hfwd a c he
      rcases hpar with hac | hca
      · have hanr : a ≠ root := by
          rintro rfl; rw [hProot] at hac; exact hne (Option.some.inj hac)
        refine ⟨⟨a, hanr⟩, ?_⟩
        apply Subtype.ext
        simp [f, hac]
      · have hcnr : c ≠ root := by
          rintro rfl; rw [hProot] at hca; exact hne (Option.some.inj hca).symm
        refine ⟨⟨c, hcnr⟩, ?_⟩
        apply Subtype.ext
        simp [f, hca, Sym2.eq_swap]
  have hle := Nat.card_le_card_of_surjective f hsurj
  have hcard := geTwo_card_ne_add_one root
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  have htree : T'.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by omega⟩
  refine ⟨?_, htree⟩
  intro e he
  obtain ⟨-, hx, hy, -⟩ := (hmem e).1 he
  exact ⟨List.mem_toFinset.mp hx, List.mem_toFinset.mp hy⟩

/-- What a CDFS-shaped run from the map `M` and the bound `b` (tree with `n0` darts) keeps: the old
node entries, every output label is a label of the final map, and the darts grow by at most the
bound spent. -/
def CdfsInsOK (w : GraphAgentInstance) (P : Prog w.D (ℤ × Map × Tr)) (M : Map) (b : ℤ) (n0 : ℕ)
    (z : Fin w.n) : Prop :=
  (∀ y ∈ M.nodes, y ∈ (P.run w z).1.2.1.nodes) ∧
    (∀ x ∈ (P.run w z).1.2.2.1, ∃ y ∈ (P.run w z).1.2.1.nodes, y.1 = x) ∧
    (((P.run w z).1.2.2.2.length : ℤ) + (P.run w z).1.1 ≤ n0 + b)

/-- Adding an edge to the map `M` keeps every old node entry, and the label `o'.1` of the new endpoint is the label of some node entry of the resulting map. -/
theorem geTwo_addEdge_nodes (M : Map) (o : Obs) (p : ℕ) (o' : Obs) :
    (∀ y ∈ M.nodes, y ∈ (M.addEdge o p o').nodes) ∧ ∃ y ∈ (M.addEdge o p o').nodes, y.1 = o'.1 := by
  unfold Map.addEdge
  by_cases h : M.nodes.any (fun x => x.1 == o'.1) = true
  · simp only [h, ↓reduceIte]
    refine ⟨fun y hy => hy, ?_⟩
    obtain ⟨y, hy, hy'⟩ := List.any_eq_true.mp h
    exact ⟨y, hy, by simpa using hy'⟩
  · simp only [h]
    refine ⟨fun y hy => List.mem_append_left _ hy, ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩⟩

/-- Loop step of `cdfs_insOK`. If every call of `child` satisfies `CdfsInsOK` with an empty tree, then `cdfsLoop child marked o k M b T` satisfies `CdfsInsOK` (with `n0 = T.2.length`) for every `k`. It assumes the label `o.1` is in `M` and every label of `T` is a label of `M`. -/
theorem cdfsLoop_insOK (w : GraphAgentInstance)
    (child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr))
    (hchild : ∀ o mk M b u, (∃ y ∈ M.nodes, y.1 = o.1) → CdfsInsOK w (child o mk M b) M b 0 u)
    (marked : List ℕ) (o : Obs) :
    ∀ (k : ℕ) (M : Map) (b : ℤ) (T : Tr) (u : Fin w.n), (∃ y ∈ M.nodes, y.1 = o.1) →
      (∀ x ∈ T.1, ∃ y ∈ M.nodes, y.1 = x) →
      CdfsInsOK w (cdfsLoop child marked o k M b T) M b T.2.length u := by
  intro k
  induction k with
  | zero =>
      intro M b T u _ hT
      simp only [CdfsInsOK, cdfsLoop, Prog.run]
      exact ⟨fun y hy => hy, hT, le_refl _⟩
  | succ k ih =>
      intro M b T u ho hT
      by_cases hneg : b < 0
      · simp only [CdfsInsOK, cdfsLoop, hneg, ↓reduceIte, Prog.run]
        exact ⟨fun y hy => hy, hT, le_refl _⟩
      · simp only [cdfsLoop, hneg, ↓reduceIte]
        cases hfp : M.freePort o.1 o.2.1 with
        | none =>
            simp only [CdfsInsOK, Prog.run]
            exact ⟨fun y hy => hy, hT, le_refl _⟩
        | some p =>
            simp only []
            by_cases hp : p < w.D
            · simp only [hp, ↓reduceDIte]
              simp only [CdfsInsOK, Prog.run]
              generalize w.G.nbr u ⟨p, hp⟩ = v
              obtain ⟨hmono, hnew⟩ := geTwo_addEdge_nodes M o p (obsAt w v)
              have hoM' : ∃ y ∈ (M.addEdge o p (obsAt w v)).nodes, y.1 = o.1 := by
                obtain ⟨y, hy, h⟩ := ho; exact ⟨y, hmono y hy, h⟩
              have hTM' : ∀ x ∈ T.1, ∃ y ∈ (M.addEdge o p (obsAt w v)).nodes, y.1 = x := by
                intro x hx; obtain ⟨y, hy, h⟩ := hT x hx; exact ⟨y, hmono y hy, h⟩
              by_cases hq : o.2.2.getD p 0 < w.D
              · simp only [hq, ↓reduceDIte]
                split
                · simp only [Prog.run]
                  obtain ⟨h1, h2, h3⟩ := ih _ (b - 1) T (w.G.nbr v ⟨_, hq⟩) hoM' hTM'
                  exact ⟨fun y hy => h1 y (hmono y hy), h2, by omega⟩
                · rw [Prog.run_bind]
                  simp only [Prog.run]
                  obtain ⟨c1, c2, c3⟩ := hchild (obsAt w v) marked (M.addEdge o p (obsAt w v))
                    (b - 1) v hnew
                  generalize hR : (child (obsAt w v) marked (M.addEdge o p (obsAt w v)) (b - 1)).run
                    w v = R at c1 c2 c3
                  have hoR : ∃ y ∈ R.1.2.1.nodes, y.1 = o.1 := by
                    obtain ⟨y, hy, h⟩ := hoM'; exact ⟨y, c1 y hy, h⟩
                  have hT' : ∀ x ∈ (T.1 ++ R.1.2.2.1 ++ [o.1, (obsAt w v).1]),
                      ∃ y ∈ R.1.2.1.nodes, y.1 = x := by
                    intro x hx
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with (hx | hx) | hx | hx
                    · obtain ⟨y, hy, h⟩ := hTM' x hx; exact ⟨y, c1 y hy, h⟩
                    · exact c2 x hx
                    · subst hx; exact hoR
                    · subst hx; obtain ⟨y, hy, h⟩ := hnew; exact ⟨y, c1 y hy, h⟩
                  obtain ⟨h1, h2, h3⟩ := ih R.1.2.1 R.1.1 (T.1 ++ R.1.2.2.1 ++ _, T.2 ++ R.1.2.2.2 ++ _)
                    (w.G.nbr ((child (obsAt w v) marked (M.addEdge o p (obsAt w v)) (b - 1)).endAt w v) ⟨_, hq⟩) hoR hT'
                  dsimp only at h3
                  have hl1 : ((T.2 ++ R.1.2.2.2 ++ [(o.1, p, (obsAt w v).1, o.2.2.getD p 0)]).length : ℤ)
                      = T.2.length + R.1.2.2.2.length + 1 := by
                    simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
                  exact ⟨fun y hy => h1 y (c1 y (hmono y hy)), h2, by omega⟩
              · simp only [hq, ↓reduceDIte]
                simp only [Prog.run]
                exact ⟨hmono, hTM', by omega⟩
            · simp only [hp, ↓reduceDIte]
              simp only [CdfsInsOK, Prog.run]
              exact ⟨fun y hy => hy, hT, le_refl _⟩

/-- For every depth, `cdfs depth marked o M b` satisfies `CdfsInsOK` with `n0 = 0` from any node `u`, provided the label `o.1` is in the map `M`. Proved by induction on `depth` from `cdfsLoop_insOK`. -/
theorem cdfs_insOK (w : GraphAgentInstance) :
    ∀ (depth : ℕ) (marked : List ℕ) (o : Obs) (M : Map) (b : ℤ) (u : Fin w.n),
      (∃ y ∈ M.nodes, y.1 = o.1) → CdfsInsOK w (cdfs (D := w.D) depth marked o M b) M b 0 u := by
  intro depth
  induction depth with
  | zero =>
      intro marked o M b u ho
      simp only [CdfsInsOK, cdfs, Prog.run, List.mem_singleton, forall_eq, List.length_nil]
      exact ⟨fun y hy => hy, ho, by simp⟩
  | succ l ih =>
      intro marked o M b u ho
      have := cdfsLoop_insOK w _ (fun o' mk M' b' u' h => ih mk o' M' b' u' h) (o.1 :: marked) o o.2.1 M b
        ([o.1], []) u ho (by simpa using ho)
      simpa [cdfs] using this

/-- **Explore at one node** (lines 6-8 of Algorithm 8): at a known node `u`, with bound `≥ 0` and
`M ⊆ G`, `exploreAct` returns to `u`, keeps `M ⊆ G` and the old map, spends at least one unit when
`u` is incomplete and completes `u` unless the bound ends negative, and appends trees: good, through
`u`, darts in the new map, labels of known nodes, at most one dart per unit spent, and with at least
`⌊l/2⌋ + 1` labels when one of them is still incomplete at a nonnegative bound
(`geTwo_explore_insertion`). -/
theorem geTwo_exploreAct_spec (w : GraphAgentInstance) (l : ℕ) (hl : 2 ≤ l) (u : Fin w.n)
    (s : LEState) (hb : 0 ≤ s.1) (hM : MapSub w s.2.1)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes) :
    (exploreAct (D := w.D) l s (obsAt w u)).endAt w u = u ∧
    MapSub w ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1 ∧
    (∀ e ∈ s.2.1.edges, e ∈ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.edges) ∧
    (∀ x ∈ s.2.1.nodes, x ∈ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.nodes) ∧
    -1 ≤ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 ∧
    ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 ≤ s.1 ∧
    (s.2.1.freePort (w.nodeLabel u) (w.G.degree u) ≠ none →
      ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 < s.1) ∧
    (0 ≤ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 →
      ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.freePort
        (w.nodeLabel u) (w.G.degree u) = none) ∧
    ∃ new : List Tr, ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.2 = s.2.2 ++ new ∧
      (tsSize new : ℤ) ≤ s.1 - ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 ∧
      ∀ T ∈ new, TrGood T ∧ w.nodeLabel u ∈ T.1 ∧
        (∀ e ∈ T.2, e ∈ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.edges) ∧
        (∀ x ∈ T.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈
          ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.nodes ∧ x = w.nodeLabel v) ∧
        (0 ≤ ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 →
          (∃ x : Fin w.n, w.nodeLabel x ∈ T.1 ∧
            ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1.freePort
              (w.nodeLabel x) (w.G.degree x) ≠ none) →
          l / 2 + 1 ≤ T.1.toFinset.card) := by
  have hl2 : 1 ≤ l / 2 := by omega
  by_cases hf : s.2.1.freePort (obsAt w u).1 (obsAt w u).2.1 = none
  · have hE : exploreAct (D := w.D) l s (obsAt w u) = .ret s := by simp [exploreAct, hf]
    have hf' : s.2.1.freePort (w.nodeLabel u) (w.G.degree u) = none := hf
    rw [hE]
    simp only [Prog.endAt, Prog.run, List.getLast?_nil, Option.getD_none]
    refine ⟨trivial, hM, fun e he => he, fun x hx => hx, by omega, le_refl _,
      fun h => absurd hf' h, fun _ => hf', [], by simp, by simp [tsSize], by simp⟩
  · have hE : exploreAct (D := w.D) l s (obsAt w u) =
        Prog.bind (cdfs (D := w.D) (l / 2) [] (obsAt w u) s.2.1 s.1) (fun r =>
          .ret (r.1, r.2.1, s.2.2 ++
            [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 (obsAt w u).1 (l / 2))])) := by
      simp only [exploreAct, hf, ite_false]
    have hf' : s.2.1.freePort (w.nodeLabel u) (w.G.degree u) ≠ none := hf
    obtain ⟨hend, -, hsub', hnodes, E, -, -, -, hedges, -, hbE, hlow, hcomp⟩ :=
      cdfs_spec w (l / 2) s.1 hb u s.2.1 hM hu
    have hdec := geTwo_explore_decrease w u s.2.1 (l / 2) s.1 hl2 hb hM hu hf'
    have hraw := cdfs_raw_dart_new w (l / 2) u s.2.1 s.1 (by omega) hM hu
    have hgeo := cdfs_raw_geometry w (l / 2) u s.2.1 s.1 (by omega) hM hu
    have hroot := (cdfs_incomplete_branch w (l / 2) [] u s.2.1 s.1 (by omega) hM hu (by simp)).1
    have hins := cdfs_insOK w (l / 2) [] (obsAt w u) s.2.1 s.1 u
      ⟨_, hu, rfl⟩
    dsimp only at hraw hgeo hroot
    simp only [CdfsInsOK] at hins
    obtain ⟨-, hknown, hlen⟩ := hins
    rw [hE]
    simp only [Prog.endAt, Prog.run_bind, Prog.run, List.append_nil]
    generalize hR : (cdfs (D := w.D) (l / 2) [] (obsAt w u) s.2.1 s.1).run w u = R at *
    have hrootF : w.nodeLabel u ∈ R.1.2.2.1.toFinset := List.mem_toFinset.mpr hroot
    have hgood : TrGood (R.1.2.2.1, exploreNormalize R.1.2.2.1 R.1.2.2.2 (obsAt w u).1 (l / 2)) :=
      exploreNormalize_trGood _ _ _ _ hrootF hgeo.1 (hgeo.2 ⟨_, hrootF⟩ rfl)
    have hnlen := (exploreNormalize_sublist R.1.2.2.1 R.1.2.2.2 (obsAt w u).1 (l / 2)).length_le
    refine ⟨?_, hsub', fun e he => (hedges e).2 (Or.inl he), fun x hx => (hnodes x).2 (Or.inl hx),
      hlow, by omega, fun _ => hdec, hcomp hl2, [_], rfl, ?_, ?_⟩
    · simpa [Prog.endAt, hR] using hend
    · simp only [tsSize, trSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      omega
    · intro T hT
      rw [List.mem_singleton] at hT
      subst hT
      refine ⟨hgood, hroot, ?_, ?_, ?_⟩
      · intro e he
        exact (hraw e ((exploreNormalize_sublist _ _ _ _).subset he)).2.1
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := hknown x hx
        obtain ⟨v, rfl⟩ := hsub'.node y hy
        exact ⟨v, hy, hyx.symm⟩
      · rintro hbudget ⟨x, hx, hfree⟩
        have hmin := cdfs_normalized_min_edges w (l / 2) u s.2.1 s.1 (by omega) hM hu x R.1
          (by rw [hR]) hbudget hx hfree _ hgood.2
        have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hgood.2).2
        rw [Nat.card_eq_finsetCard] at hcard
        dsimp only at hcard hmin ⊢
        omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
