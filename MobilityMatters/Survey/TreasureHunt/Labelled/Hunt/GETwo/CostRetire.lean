module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostInsert

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: Explore over a pruned tree retires it (Claims 5.5-5.6)

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Explore over a pruned tree retires it (Claims 5.5-5.6) | `geTwo_exploreProg_spec` | PROVED |
| helpers: the DFS over a map of returnable darts, coverage of a good tree, the run invariant | `RetDart`, `RetSpec`, `retire_children`, `retire_dfsTour`, `retire_cover`, `RetRel`, `retire_step`, `retire_run` | DEFINED, PROVED |

Proof: the darts of `trMap T u` are real darts of `G` (the reversed ones too, by `rev_spec`), so
the DFS walk returns to `u`, its visited labels are the labels of its visits, and that set is closed
under the darts; the fuel `2 |T.2| + 1` is never exhausted, since the labels on the DFS stack are
distinct labels of `T` (`trGood_card_le`). A good tree is connected, so every label of `T` is
visited. Along the run, each visit is one `exploreAct` (`geTwo_exploreAct_spec`); the relation
`RetRel` (bound, map growth, new good trees paid by the bound) is transitive, and completion is
monotone in the darts.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A dart that the walk can follow from its source and walk back along. -/
def RetDart (w : GraphAgentInstance) (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ (v : Fin w.n) (p : Fin w.D) (hq : e.2.2.2 < w.D), e.1 = w.nodeLabel v ∧ e.2.1 = p.val ∧
    e.2.2.1 = w.nodeLabel (w.G.nbr v p) ∧ w.G.nbr (w.G.nbr v p) ⟨e.2.2.2, hq⟩ = v

/-- What a piece of the DFS from `x` with the visited labels `vis` delivers. -/
def RetSpec (w : GraphAgentInstance) (N : Map) (A : Finset ℕ) (r : List TourItem × List ℕ)
    (x : Fin w.n) (vis : List ℕ) : Prop :=
  (tourWalk w r.1 x).2.2 = x ∧
  r.2 = ((tourWalk w r.1 x).1.map w.nodeLabel).reverse ++ vis ∧
  r.2.Nodup ∧
  (∀ z ∈ (tourWalk w r.1 x).1, w.nodeLabel z ∈ A) ∧
  (∀ z ∈ (tourWalk w r.1 x).1, ∀ e ∈ N.edges, e.1 = w.nodeLabel z → e.2.2.1 ∈ r.2)

/-- The DFS over a list `ds` of darts of `N` leaving `x` (`dfsChildren`), given a recursive call `rec` that satisfies `RetSpec` from any unvisited label of `A` once at least `m` labels are visited, yields `RetSpec` from `x`, and the head label of every dart of `ds` is in the visited labels afterwards. -/
theorem retire_children (w : GraphAgentInstance) (N : Map) (A : Finset ℕ)
    (hN : ∀ e ∈ N.edges, RetDart w e ∧ e.2.2.1 ∈ A) (m : ℕ)
    (rec : List ℕ → ℕ → List TourItem × List ℕ)
    (hrec : ∀ vis (y : Fin w.n), vis.Nodup → (∀ a ∈ vis, a ∈ A) → w.nodeLabel y ∈ A →
      w.nodeLabel y ∉ vis → m ≤ vis.length →
      RetSpec w N A (rec vis (w.nodeLabel y)) y vis ∧ w.nodeLabel y ∈ (rec vis (w.nodeLabel y)).2)
    (x : Fin w.n) :
    ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (vis : List ℕ), (∀ e ∈ ds, e ∈ N.edges ∧ e.1 = w.nodeLabel x) →
      vis.Nodup → (∀ a ∈ vis, a ∈ A) → m ≤ vis.length →
      RetSpec w N A (dfsChildren rec ds vis) x vis ∧
        ∀ e ∈ ds, e.2.2.1 ∈ (dfsChildren rec ds vis).2 := by
  intro ds
  induction ds with
  | nil =>
    intro vis _ hvis _ _
    refine ⟨⟨by simp [dfsChildren, tourWalk], by simp [dfsChildren, tourWalk], hvis,
      by simp [dfsChildren, tourWalk], by simp [dfsChildren, tourWalk]⟩, by simp⟩
  | cons e ds ih =>
    intro vis hds hvis hA hm
    obtain ⟨he, hex⟩ := hds e List.mem_cons_self
    have hds' : ∀ e ∈ ds, e ∈ N.edges ∧ e.1 = w.nodeLabel x :=
      fun e he => hds e (List.mem_cons_of_mem _ he)
    obtain ⟨⟨v, p, hq, h1, h2, h3, h4⟩, hhead⟩ := hN e he
    have hvx : v = x := w.nodeLabel.injective (h1.symm.trans hex)
    subst hvx
    obtain ⟨a, b, c, d⟩ := e
    simp only at h1 h2 h3 h4 hq hhead
    subst h1 h2 h3
    by_cases hc : w.nodeLabel (w.G.nbr v p) ∈ vis
    · have hdef : dfsChildren rec ((w.nodeLabel v, p.val, w.nodeLabel (w.G.nbr v p), d) :: ds) vis =
          dfsChildren rec ds vis := by simp [dfsChildren, hc]
      rw [hdef]
      obtain ⟨hs, hcl⟩ := ih vis hds' hvis hA hm
      refine ⟨hs, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · rw [hs.2.1]; exact List.mem_append_right _ hc
      · exact hcl e' he'
    · obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := hrec vis (w.G.nbr v p) hvis hA hhead hc hm
      have hA1 : ∀ a ∈ (rec vis (w.nodeLabel (w.G.nbr v p))).2, a ∈ A := by
        intro a ha
        rw [g2] at ha
        rcases List.mem_append.mp ha with ha | ha
        · rw [List.mem_reverse, List.mem_map] at ha
          obtain ⟨z, hz, rfl⟩ := ha
          exact g4 z hz
        · exact hA a ha
      have hm1 : m ≤ (rec vis (w.nodeLabel (w.G.nbr v p))).2.length := by
        rw [g2, List.length_append]; omega
      obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩ := ih _ hds' g3 hA1 hm1
      have hdef : dfsChildren rec ((w.nodeLabel v, p.val, w.nodeLabel (w.G.nbr v p), d) :: ds) vis =
          (TourItem.go p.val :: ((rec vis (w.nodeLabel (w.G.nbr v p))).1 ++ TourItem.go d ::
            (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).1),
           (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).2) := by
        simp [dfsChildren, hc]
      rw [hdef]
      simp only [RetSpec]
      have hW : tourWalk w (TourItem.go p.val :: ((rec vis (w.nodeLabel (w.G.nbr v p))).1 ++
            TourItem.go d :: (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).1)) v =
          ((tourWalk w (rec vis (w.nodeLabel (w.G.nbr v p))).1 (w.G.nbr v p)).1 ++
              (tourWalk w (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).1 v).1,
            w.G.nbr v p :: ((tourWalk w (rec vis (w.nodeLabel (w.G.nbr v p))).1 (w.G.nbr v p)).2.1
              ++ v :: (tourWalk w (dfsChildren rec ds
                (rec vis (w.nodeLabel (w.G.nbr v p))).2).1 v).2.1),
            (tourWalk w (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr v p))).2).1 v).2.2) := by
        simp [tourWalk, tourWalk_append, g1, hq, h4]
      rw [hW]
      refine ⟨⟨k1, ?_, k3, ?_, ?_⟩, ?_⟩
      · rw [k2, List.map_append, List.reverse_append, List.append_assoc, ← g2]
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact g4 z hz
        · exact k4 z hz
      · intro z hz e' he' hez
        rcases List.mem_append.mp hz with hz | hz
        · rw [k2]; exact List.mem_append_right _ (g5 z hz e' he' hez)
        · exact k5 z hz e' he' hez
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · rw [k2]; exact List.mem_append_right _ g6
        · exact k6 e' he'

/-- With the fuel `k` large enough (`A.card ≤ k + vis.length`), the DFS `dfsTour N k vis` from an unvisited label `w.nodeLabel y` of `A`, over a map `N` of returnable darts with heads in `A`, satisfies `RetSpec` and visits its start label. -/
theorem retire_dfsTour (w : GraphAgentInstance) (N : Map) (A : Finset ℕ)
    (hN : ∀ e ∈ N.edges, RetDart w e ∧ e.2.2.1 ∈ A) :
    ∀ (k : ℕ) (vis : List ℕ) (y : Fin w.n), vis.Nodup → (∀ a ∈ vis, a ∈ A) →
      w.nodeLabel y ∈ A → w.nodeLabel y ∉ vis → A.card ≤ k + vis.length →
      RetSpec w N A (dfsTour N k vis (w.nodeLabel y)) y vis ∧
        w.nodeLabel y ∈ (dfsTour N k vis (w.nodeLabel y)).2 := by
  intro k
  induction k with
  | zero =>
    intro vis y hvis hA hy hyv hcard
    exfalso
    have hnd : (w.nodeLabel y :: vis).Nodup := List.nodup_cons.mpr ⟨hyv, hvis⟩
    have hsub : (w.nodeLabel y :: vis).toFinset ⊆ A := by
      intro a ha
      rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
      · exact hy
      · exact hA a ha
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at h1
    omega
  | succ k ih =>
    intro vis y hvis hA hy hyv hcard
    have hds : ∀ e ∈ N.edges.filter (fun e => e.1 == w.nodeLabel y),
        e ∈ N.edges ∧ e.1 = w.nodeLabel y := by
      intro e he
      obtain ⟨he, hey⟩ := List.mem_filter.mp he
      exact ⟨he, by simpa using hey⟩
    have hnd : (w.nodeLabel y :: vis).Nodup := List.nodup_cons.mpr ⟨hyv, hvis⟩
    have hA' : ∀ a ∈ w.nodeLabel y :: vis, a ∈ A := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hy
      · exact hA a ha
    obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6⟩ := retire_children w N A hN (A.card - k) (dfsTour N k)
      (fun vis' y' h1 h2 h3 h4 h5 => ih vis' y' h1 h2 h3 h4 (by omega)) y
      (N.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis) hds hnd hA'
      (by simp only [List.length_cons]; omega)
    have hdef : dfsTour N (k + 1) vis (w.nodeLabel y) =
        (TourItem.visit :: (dfsChildren (dfsTour N k) (N.edges.filter fun e => e.1 == w.nodeLabel y)
          (w.nodeLabel y :: vis)).1,
         (dfsChildren (dfsTour N k) (N.edges.filter fun e => e.1 == w.nodeLabel y)
          (w.nodeLabel y :: vis)).2) := rfl
    rw [hdef]
    simp only [RetSpec, tourWalk]
    refine ⟨⟨c1, ?_, c3, ?_, ?_⟩, ?_⟩
    · rw [c2]; simp
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact c4 z hz
    · intro z hz e he hez
      rcases List.mem_cons.mp hz with rfl | hz
      · exact c6 e (List.mem_filter.mpr ⟨he, by simp [hez]⟩)
      · exact c5 z hz e he hez
    · rw [c2]; simp

/-- Every label of a good tree lies in a set that holds one of its labels and is closed under its
darts in both orientations. -/
theorem retire_cover (T : Tr) (hT : TrGood T) (S : List ℕ) (r : ℕ) (hr : r ∈ T.1) (hrS : r ∈ S)
    (hcl : ∀ a ∈ S, ∀ e ∈ trDarts T, e.1 = a → e.2.2.1 ∈ S) : ∀ x ∈ T.1, x ∈ S := by
  have key : ∀ (a b : T.1.toFinset) (q : (exploreDartGraph T.1.toFinset T.2).Walk a b),
      a.val ∈ S → b.val ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj q ih =>
      intro ha
      apply ih
      obtain ⟨-, e, he, h⟩ := hadj
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]
        exact hcl _ ha e (List.mem_append_left _ he) h1
      · rw [← h1]
        exact hcl _ ha (e.2.2.1, e.2.2.2, e.1, e.2.1)
          (List.mem_append_right _ (List.mem_map_of_mem he)) h2
  intro x hx
  obtain ⟨q⟩ := hT.2.connected.preconnected ⟨r, List.mem_toFinset.mpr hr⟩
    ⟨x, List.mem_toFinset.mpr hx⟩
  exact key _ _ q hrS

/-- If every edge of `M` is an edge of `M'` and the node labelled `x` of degree `d` has no free port
in `M` (`M.freePort x d = none`), then it has no free port in `M'` either. -/
theorem retire_freePort_mono {M M' : Map} (h : ∀ e ∈ M.edges, e ∈ M'.edges) (x d : ℕ)
    (hf : M.freePort x d = none) : M'.freePort x d = none := by
  unfold Map.freePort at *
  rw [List.find?_eq_none] at *
  intro p hp
  have h1 := hf p hp
  have h2 : M.hasDart x p = true := by
    cases hh : M.hasDart x p
    · rw [hh] at h1; exact absurd rfl h1
    · rfl
  simp [cdfs_hasDart_mono h h2]

/-- `tsSize` is additive over list append. -/
theorem retire_tsSize_append (a b : List Tr) : tsSize (a ++ b) = tsSize a + tsSize b := by
  simp [tsSize, List.map_append, List.sum_append]

/-- What a run of Explore from the state `s` to the state `s'` keeps and adds. -/
def RetRel (w : GraphAgentInstance) (l : ℕ) (s s' : LEState) : Prop :=
  -1 ≤ s'.1 ∧ s'.1 ≤ s.1 ∧ MapSub w s'.2.1 ∧
  (∀ e ∈ s.2.1.edges, e ∈ s'.2.1.edges) ∧ (∀ x ∈ s.2.1.nodes, x ∈ s'.2.1.nodes) ∧
  ∃ new : List Tr, s'.2.2 = s.2.2 ++ new ∧ (tsSize new : ℤ) ≤ s.1 - s'.1 ∧
    ∀ T' ∈ new, TrGood T' ∧ (∀ e ∈ T'.2, e ∈ s'.2.1.edges) ∧
      (∀ x ∈ T'.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈ s'.2.1.nodes ∧
        x = w.nodeLabel v) ∧
      (0 ≤ s'.1 → (∃ x : Fin w.n, w.nodeLabel x ∈ T'.1 ∧
        s'.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none) → TrBig l T')

/-- `RetRel` is reflexive on a state with bound at least `-1` and a map contained in `G`. -/
theorem retRel_refl (w : GraphAgentInstance) (l : ℕ) (s : LEState) (hb : -1 ≤ s.1)
    (hM : MapSub w s.2.1) : RetRel w l s s :=
  ⟨hb, le_refl _, hM, fun _ h => h, fun _ h => h, [], by simp, by simp [tsSize], by simp⟩

/-- `RetRel` is transitive: bounds, maps and node sets compose, and the new good trees are concatenated, with total size at most the total bound drop. -/
theorem retRel_trans {w : GraphAgentInstance} {l : ℕ} {s1 s2 s3 : LEState}
    (h12 : RetRel w l s1 s2) (h23 : RetRel w l s2 s3) : RetRel w l s1 s3 := by
  obtain ⟨a1, a2, a3, a4, a5, n1, a6, a7, a8⟩ := h12
  obtain ⟨b1, b2, b3, b4, b5, n2, b6, b7, b8⟩ := h23
  refine ⟨b1, by omega, b3, fun e he => b4 e (a4 e he), fun x hx => b5 x (a5 x hx), n1 ++ n2,
    by rw [b6, a6, List.append_assoc], ?_, ?_⟩
  · rw [retire_tsSize_append]; push_cast; omega
  · intro T' hT'
    rcases List.mem_append.mp hT' with h | h
    · obtain ⟨c1, c2, c3, c4⟩ := a8 T' h
      refine ⟨c1, fun e he => b4 e (c2 e he), ?_, ?_⟩
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := c3 x hx
        exact ⟨v, b5 _ hv, rfl⟩
      · rintro h0 ⟨x, hx, hf⟩
        exact c4 (by omega) ⟨x, hx, fun hn => hf (retire_freePort_mono b4 _ _ hn)⟩
    · exact b8 T' h

/-- One visit of the tour: the action unless the bound is negative. -/
def retStep (w : GraphAgentInstance) (l : ℕ) (s : LEState) (z : Fin w.n) : Prog w.D LEState :=
  if exploreStop s then Prog.ret s else exploreAct (D := w.D) l s (obsAt w z)

theorem retire_step (w : GraphAgentInstance) (l : ℕ) (hl : 2 ≤ l) (T : Tr) (z : Fin w.n)
    (hz : w.nodeLabel z ∈ T.1) (s : LEState) (hb : -1 ≤ s.1) (hM : MapSub w s.2.1)
    (hlab : ∀ x ∈ T.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes ∧
      x = w.nodeLabel v) :
    (retStep w l s z).endAt w z = z ∧ RetRel w l s ((retStep w l s z).run w z).1 ∧
    (0 ≤ ((retStep w l s z).run w z).1.1 →
      ((retStep w l s z).run w z).1.2.1.freePort (w.nodeLabel z) (w.G.degree z) = none) ∧
    (0 ≤ s.1 → s.2.1.freePort (w.nodeLabel z) (w.G.degree z) ≠ none →
      ((retStep w l s z).run w z).1.1 < s.1) ∧
    (s.2.1.freePort (w.nodeLabel z) (w.G.degree z) = none → ((retStep w l s z).run w z).1 = s) := by
  by_cases hs : s.1 < 0
  · have hst : exploreStop s = true := by simp [exploreStop, hs]
    have hP : retStep w l s z = Prog.ret s := by simp [retStep, hst]
    rw [hP]
    simp only [Prog.endAt, Prog.run, List.getLast?_nil, Option.getD_none]
    exact ⟨trivial, retRel_refl w l s hb hM, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun _ => by trivial⟩
  · have hst : exploreStop s = false := by simp [exploreStop, hs]
    have hP : retStep w l s z = exploreAct (D := w.D) l s (obsAt w z) := by simp [retStep, hst]
    rw [hP]
    obtain ⟨v, hv, hx⟩ := hlab _ hz
    have hzv : z = v := w.nodeLabel.injective hx
    subst hzv
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, new, n1, n2, n3⟩ :=
      geTwo_exploreAct_spec w l hl z s (by omega) hM hv
    refine ⟨e1, ⟨e5, e6, e2, e3, e4, new, n1, n2, ?_⟩, e8, fun _ h => e7 h, ?_⟩
    · intro T' hT'
      obtain ⟨g1, -, g3, g4, g5⟩ := n3 T' hT'
      refine ⟨g1, g3, g4, fun h0 hx => ?_⟩
      have := g5 h0 hx
      unfold TrBig
      omega
    · intro hf
      have hf' : s.2.1.freePort (obsAt w z).1 (obsAt w z).2.1 = none := hf
      simp [exploreAct, hf', Prog.run]

theorem retire_run (w : GraphAgentInstance) (l : ℕ) (hl : 2 ≤ l) (T : Tr) :
    ∀ (is : List TourItem) (v : Fin w.n) (s : LEState), -1 ≤ s.1 → MapSub w s.2.1 →
      (∀ x ∈ T.1, ∃ y : Fin w.n, (w.nodeLabel y, w.G.degree y) ∈ s.2.1.nodes ∧
        x = w.nodeLabel y) →
      (∀ z ∈ (tourWalk w is v).1, w.nodeLabel z ∈ T.1) →
      (runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s).endAt w v =
          (tourWalk w is v).2.2 ∧
        RetRel w l s ((runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s).run w v).1 ∧
        (0 ≤ ((runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s).run w v).1.1 →
          ∀ z ∈ (tourWalk w is v).1,
            ((runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s).run w v).1.2.1.freePort
              (w.nodeLabel z) (w.G.degree z) = none) ∧
        (0 ≤ s.1 → (∃ z ∈ (tourWalk w is v).1,
            s.2.1.freePort (w.nodeLabel z) (w.G.degree z) ≠ none) →
          ((runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s).run w v).1.1 < s.1) := by
  intro is
  induction is with
  | nil =>
    intro v s hb hM _ _
    simp only [runTour, Prog.endAt, Prog.run, tourWalk, List.getLast?_nil, Option.getD_none]
    exact ⟨trivial, retRel_refl w l s hb hM, fun _ z hz => absurd hz (by simp),
      fun _ ⟨z, hz, _⟩ => absurd hz (by simp)⟩
  | cons it is ih =>
    cases it with
    | visit =>
      intro v s hb hM hlab hQ
      have hQ' : ∀ z ∈ (tourWalk w is v).1, w.nodeLabel z ∈ T.1 :=
        fun z hz => hQ z (by simp [tourWalk, hz])
      have hv : w.nodeLabel v ∈ T.1 := hQ v (by simp [tourWalk])
      obtain ⟨s1, s2, s3, s4, s5⟩ := retire_step w l hl T v hv s hb hM hlab
      have hR : runTour (exploreAct (D := w.D) l) exploreStop (.visit :: is) (obsAt w v) s =
          Prog.bind (retStep w l s v)
            (fun s' => runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s') := rfl
      have hW : tourWalk w (.visit :: is) v =
          (v :: (tourWalk w is v).1, (tourWalk w is v).2.1, (tourWalk w is v).2.2) := rfl
      have s2' := s2
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := s2'
      have hlab1 : ∀ x ∈ T.1, ∃ y : Fin w.n, (w.nodeLabel y, w.G.degree y) ∈
          ((retStep w l s v).run w v).1.2.1.nodes ∧ x = w.nodeLabel y := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := hlab x hx
        exact ⟨y, q5 _ hy, rfl⟩
      obtain ⟨i1, i2, i3, i4⟩ := ih v ((retStep w l s v).run w v).1 q1 q3 hlab1 hQ'
      have hend : (Prog.bind (retStep w l s v)
          (fun s' => runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s')).endAt w v =
          (runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v)
            ((retStep w l s v).run w v).1).endAt w v := by
        have h0 : (Prog.bind (retStep w l s v)
            (fun s' => runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s')).endAt w v =
            (runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v)
              ((retStep w l s v).run w v).1).endAt w ((retStep w l s v).endAt w v) := by
          simp only [Prog.endAt, Prog.run_bind, getLast?_append_getD]
        rw [h0, s1]
      have hrun1 : ((Prog.bind (retStep w l s v)
          (fun s' => runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s')).run w v).1 =
          ((runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v)
            ((retStep w l s v).run w v).1).run w v).1 := by
        rw [Prog.run_bind, s1]
      rw [hR, hW, hend, hrun1]
      have i2' := i2
      obtain ⟨-, j2, -, j4, -, -⟩ := i2'
      refine ⟨i1, retRel_trans s2 i2, ?_, ?_⟩
      · intro h0 z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact retire_freePort_mono j4 _ _ (s3 (by omega))
        · exact i3 h0 z hz
      · rintro h0 ⟨z, hz, hf⟩
        by_cases hfv : s.2.1.freePort (w.nodeLabel v) (w.G.degree v) = none
        · have hS := s5 hfv
          rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd hfv hf
          · rw [hS] at i4 ⊢
            exact i4 h0 ⟨z, hz, hf⟩
        · have := s4 h0 hfv
          omega
    | go p =>
      intro v s hb hM hlab hQ
      by_cases hp : p < w.D
      · have hR : runTour (exploreAct (D := w.D) l) exploreStop (.go p :: is) (obsAt w v) s =
            Prog.move ⟨p, hp⟩ (fun o' => runTour (exploreAct (D := w.D) l) exploreStop is o' s) := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = ((tourWalk w is (w.G.nbr v ⟨p, hp⟩)).1,
            w.G.nbr v ⟨p, hp⟩ :: (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.1,
            (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.2) := by
          simp [tourWalk, hp]
        rw [hW] at hQ
        rw [hR, hW]
        obtain ⟨i1, i2, i3, i4⟩ := ih (w.G.nbr v ⟨p, hp⟩) s hb hM hlab hQ
        simp only [Prog.endAt, Prog.run, getLast?_cons_getD] at i1 ⊢
        exact ⟨i1, i2, i3, i4⟩
      · have hR : runTour (exploreAct (D := w.D) l) exploreStop (.go p :: is) (obsAt w v) s =
            runTour (exploreAct (D := w.D) l) exploreStop is (obsAt w v) s := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = tourWalk w is v := by
          simp [tourWalk, hp]
        rw [hW] at hQ
        rw [hR, hW]
        exact ih v s hb hM hlab hQ

/-- **Explore over a pruned tree** (Algorithm 8, Claims 5.5-5.6): over a good tree `T` whose darts
are in the map `M ⊆ G` and whose labels are known nodes, from its label `u`, `exploreProg` returns to
`u`, keeps `M ⊆ G` and the old map, spends at least one unit when `u` is incomplete, leaves every
label of `T` complete unless the bound ends negative (the tree is retired), and appends good trees
with darts in the new map, labels of known nodes, at most one dart per unit spent, which are big when
one of their labels is still incomplete at a nonnegative bound. -/
theorem geTwo_exploreProg_spec (w : GraphAgentInstance) (l : ℕ) (hl : 2 ≤ l) (T : Tr)
    (hT : TrGood T) (u : Fin w.n) (hu : w.nodeLabel u ∈ T.1) (s : LEState) (hb : -1 ≤ s.1)
    (hM : MapSub w s.2.1) (hTM : ∀ e ∈ T.2, e ∈ s.2.1.edges)
    (hlab : ∀ x ∈ T.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes ∧
      x = w.nodeLabel v) :
    (exploreProg (D := w.D) l T (obsAt w u) s).endAt w u = u ∧
    MapSub w ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1 ∧
    (∀ e ∈ s.2.1.edges, e ∈ ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.edges) ∧
    (∀ x ∈ s.2.1.nodes, x ∈ ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.nodes) ∧
    (0 ≤ s.1 → s.2.1.freePort (w.nodeLabel u) (w.G.degree u) ≠ none →
      ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.1 < s.1) ∧
    (0 ≤ ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.1 → ∀ v : Fin w.n,
      w.nodeLabel v ∈ T.1 →
      ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.freePort
        (w.nodeLabel v) (w.G.degree v) = none) ∧
    ∃ new : List Tr, ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.2 = s.2.2 ++ new ∧
      (tsSize new : ℤ) ≤ s.1 - ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.1 ∧
      ∀ T' ∈ new, TrGood T' ∧
        (∀ e ∈ T'.2, e ∈ ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.edges) ∧
        (∀ x ∈ T'.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈
          ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.nodes ∧ x = w.nodeLabel v) ∧
        (0 ≤ ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.1 →
          (∃ x : Fin w.n, w.nodeLabel x ∈ T'.1 ∧
            ((exploreProg (D := w.D) l T (obsAt w u) s).run w u).1.2.1.freePort
              (w.nodeLabel x) (w.G.degree x) ≠ none) →
          TrBig l T') := by
  classical
  set N := trMap T (w.nodeLabel u) with hNdef
  have hdart : ∀ e ∈ T.2, ∃ (v : Fin w.n) (p : Fin w.D), p.val < w.G.degree v ∧
      e = dartCode w v p := fun e he => hM.dart e (hTM e he)
  have hN : ∀ e ∈ N.edges, RetDart w e ∧ e.2.2.1 ∈ T.1.toFinset := by
    intro e he
    simp only [N, trMap, trDarts, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨e0, he0, rfl⟩
    · have hmem := (hT.1 _ he).2
      obtain ⟨v, p, hp, rfl⟩ := hdart e he
      refine ⟨⟨v, p, (w.G.rev v p).isLt, rfl, rfl, rfl, ?_⟩, List.mem_toFinset.mpr hmem⟩
      simp [dartCode, w.G.rev_spec v p hp]
    · have hmem := (hT.1 _ he0).1
      obtain ⟨v, p, hp, rfl⟩ := hdart e0 he0
      have hrs := w.G.rev_spec v p hp
      refine ⟨⟨w.G.nbr v p, w.G.rev v p, p.isLt, rfl, rfl, ?_, ?_⟩, List.mem_toFinset.mpr hmem⟩
      · simp [dartCode, hrs]
      · simp [dartCode, hrs]
  have hcard : T.1.toFinset.card ≤ (N.edges.length + 1) + ([] : List ℕ).length := by
    have := trGood_card_le T hT
    simp only [N, trMap, trDarts, trSize, List.length_append, List.length_map,
      List.length_nil] at this ⊢
    omega
  have hu' : w.nodeLabel u ∈ T.1.toFinset := List.mem_toFinset.mpr hu
  obtain ⟨⟨d1, d2, -, d4, d5⟩, d6⟩ := retire_dfsTour w N T.1.toFinset hN (N.edges.length + 1) []
    u List.nodup_nil (by simp) hu' (by simp) hcard
  have hE : exploreProg (D := w.D) l T (obsAt w u) s = runTour (exploreAct (D := w.D) l)
      exploreStop (dfsTour N (N.edges.length + 1) [] (w.nodeLabel u)).1 (obsAt w u) s := rfl
  rw [hE]
  have hQ : ∀ z ∈ (tourWalk w (dfsTour N (N.edges.length + 1) [] (w.nodeLabel u)).1 u).1,
      w.nodeLabel z ∈ T.1 := fun z hz => List.mem_toFinset.mp (d4 z hz)
  obtain ⟨r1, r2, r3, r4⟩ := retire_run w l hl T _ u s hb hM hlab hQ
  have hvis : ∀ x ∈ T.1, ∃ z ∈ (tourWalk w (dfsTour N (N.edges.length + 1) []
      (w.nodeLabel u)).1 u).1, w.nodeLabel z = x := by
    have hcov := retire_cover T hT (dfsTour N (N.edges.length + 1) [] (w.nodeLabel u)).2
      (w.nodeLabel u) hu d6 (by
        intro a ha e he hea
        rw [d2] at ha
        simp only [List.append_nil, List.mem_reverse, List.mem_map] at ha
        obtain ⟨z, hz, rfl⟩ := ha
        exact d5 z hz e he hea)
    intro x hx
    have := hcov x hx
    rw [d2] at this
    simpa using this
  obtain ⟨-, -, a3, a4, a5, new, n1, n2, n3⟩ := r2
  refine ⟨r1.trans d1, a3, a4, a5, ?_, ?_, new, n1, n2, n3⟩
  · intro h0 hf
    obtain ⟨z, hz, hzu⟩ := hvis _ hu
    have hzu' : z = u := w.nodeLabel.injective hzu
    rw [hzu'] at hz
    exact r4 h0 ⟨u, hz, hf⟩
  · intro h0 v hv
    obtain ⟨z, hz, hzv⟩ := hvis _ hv
    have hzv' : z = v := w.nodeLabel.injective hzv
    rw [hzv'] at hz
    exact r3 h0 v hz

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
