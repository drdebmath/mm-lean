module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Map

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the DFS traversal of the map (Claim 5.1)

Piece of hub task 1876 ([Bouchard2023Almost], Algorithm 4 lines 2-3, 6, 15 and Claim 5.1, PDF
p.13 and p.18). The agent walks the DFS traversal of `M = B_f(G, s)` from `s` (an Euler tour of the
DFS tree; this costs no more than the paper's tree moves between consecutive nodes of `L`) and runs
an action at the first visit of every node; the action returns to its node. `actFold` is the
sequence of actions on the nodes in visit order.

| source | Lean | status |
|---|---|---|
| Claim 5.1: positioning moves cost `O(e(f))`, end at `s` | `tour_spec` | PROVED |
| the run of a tour is its walk with the actions at the visits | `tourWalk`, `tour_run` | DEFINED, PROVED |
| the DFS visits every node of `B_f` once, two moves per tree edge | `tour_dfs`, `tour_children`, `tour_complete` | PROVED |
| `|B_f(G, s)| ≤ e(f) + 1` (each node `≠ s` to the edge towards a BFS predecessor) | `tour_length_le` | PROVED |

The bound `2 e(f)` counts two moves per DFS-tree edge (`|L| - 1` tree edges) and uses
`|L| ≤ e(f) + 1`; the fuel `M.edges.length + 1` is never exhausted before all of `B_f` is visited
(`tour_pigeon`).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A step of the tour: run the action at the current node, or take a port. -/
inductive TourItem where
  | visit : TourItem
  | go : ℕ → TourItem

/-- The DFS through the darts `ds` out of the current node, with `rec` for the subtrees. -/
def dfsChildren (rec : List ℕ → ℕ → List TourItem × List ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → List ℕ → List TourItem × List ℕ
  | [], vis => ([], vis)
  | e :: ds, vis =>
      if e.2.2.1 ∈ vis then dfsChildren rec ds vis else
        let r := rec vis e.2.2.1
        let r2 := dfsChildren rec ds r.2
        (TourItem.go e.2.1 :: r.1 ++ TourItem.go e.2.2.2 :: r2.1, r2.2)

/-- The DFS traversal of the map `M` from the node labelled `u` (depth at most `fuel`): the tour
with a `visit` at the first visit of each node, and the labels visited. -/
def dfsTour (M : Map) : ℕ → List ℕ → ℕ → List TourItem × List ℕ
  | 0, vis, u => ([TourItem.visit], u :: vis)
  | k + 1, vis, u =>
      let r := dfsChildren (dfsTour M k) (M.edges.filter fun e => e.1 == u) (u :: vis)
      (TourItem.visit :: r.1, r.2)

/-- Run a tour: at each `visit` run `act` (unless `stop`), which returns to the node. -/
def runTour {D : ℕ} {σ : Type} (act : σ → Obs → Prog D σ) (stop : σ → Bool) :
    List TourItem → Obs → σ → Prog D σ
  | [], _, s => .ret s
  | .visit :: is, o, s =>
      Prog.bind (if stop s then .ret s else act s o) fun s' => runTour act stop is o s'
  | .go p :: is, o, s =>
      if hp : p < D then .move ⟨p, hp⟩ fun o' => runTour act stop is o' s
      else runTour act stop is o s

/-- The DFS traversal of the map `M` from its root, running `act` at every node of `M`. -/
def tour {D : ℕ} {σ : Type} (act : σ → Obs → Prog D σ) (stop : σ → Bool) (M : Map) (o : Obs)
    (s : σ) : Prog D σ :=
  runTour act stop (dfsTour M (M.edges.length + 1) [] M.root).1 o s

/-- The actions run in turn at the nodes `L` (skipped once `stop`): final state, number of moves,
nodes entered. -/
def actFold {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ) (stop : σ → Bool) :
    List (Fin w.n) → σ → σ × ℕ × List (Fin w.n)
  | [], s => (s, 0, [])
  | v :: L, s =>
      if stop s then actFold w act stop L s else
        let r := (act s (obsAt w v)).run w v
        let t := actFold w act stop L r.1
        (t.1, r.2.length + t.2.1, r.2 ++ t.2.2)

/-- The walk of a list of tour items from `v` (ports as real moves): the nodes where the action
runs, the nodes entered by the tour moves, and the end node. -/
def tourWalk (w : GraphAgentInstance) :
    List TourItem → Fin w.n → List (Fin w.n) × List (Fin w.n) × Fin w.n
  | [], v => ([], [], v)
  | .visit :: is, v => ((v :: (tourWalk w is v).1), (tourWalk w is v).2.1, (tourWalk w is v).2.2)
  | .go p :: is, v =>
      if hp : p < w.D then
        ((tourWalk w is (w.G.nbr v ⟨p, hp⟩)).1,
          w.G.nbr v ⟨p, hp⟩ :: (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.1,
          (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.2)
      else tourWalk w is v

/-- `tourWalk` of a concatenation of tour items: the visited-node lists and entered-node lists append, and the second walk starts at the end node of the first. -/
theorem tourWalk_append (w : GraphAgentInstance) (a b : List TourItem) (v : Fin w.n) :
    tourWalk w (a ++ b) v = ((tourWalk w a v).1 ++ (tourWalk w b (tourWalk w a v).2.2).1,
      (tourWalk w a v).2.1 ++ (tourWalk w b (tourWalk w a v).2.2).2.1,
      (tourWalk w b (tourWalk w a v).2.2).2.2) := by
  induction a generalizing v with
  | nil => simp [tourWalk]
  | cons it a ih =>
    cases it with
    | visit => simp [tourWalk, ih]
    | go p =>
      by_cases hp : p < w.D
      · simp [tourWalk, hp, ih]
      · simp [tourWalk, hp, ih]

/-- Unfolding `actFold` on `v :: L`: run the action at `v` (or `ret s` if `stop s`), then fold over `L` from the resulting state; the move counts add and the entered nodes concatenate. -/
theorem tour_actFold_cons {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (v : Fin w.n) (L : List (Fin w.n)) (s : σ) :
    actFold w act stop (v :: L) s =
      ((actFold w act stop L ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1).1,
       ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).2.length +
         (actFold w act stop L ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1).2.1,
       ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).2 ++
         (actFold w act stop L ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1).2.2) := by
  cases h : stop s <;> simp [actFold, h, Prog.run]

/-- The run of a tour is the walk of its items with the actions run at the visits. -/
theorem tour_run {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (is : List TourItem) :
    ∀ (v : Fin w.n) (s : σ), (∀ u ∈ (tourWalk w is v).1, ∀ s, (act s (obsAt w u)).endAt w u = u) →
    ((runTour act stop is (obsAt w v) s).run w v).1 = (actFold w act stop (tourWalk w is v).1 s).1 ∧
    ((runTour act stop is (obsAt w v) s).run w v).2.length =
      (tourWalk w is v).2.1.length + (actFold w act stop (tourWalk w is v).1 s).2.1 ∧
    (∀ u ∈ ((runTour act stop is (obsAt w v) s).run w v).2,
      u ∈ (tourWalk w is v).2.1 ∨ u ∈ (actFold w act stop (tourWalk w is v).1 s).2.2) ∧
    (∀ u ∈ (actFold w act stop (tourWalk w is v).1 s).2.2,
      u ∈ ((runTour act stop is (obsAt w v) s).run w v).2) ∧
    (((runTour act stop is (obsAt w v) s).run w v).2.getLast?).getD v = (tourWalk w is v).2.2 := by
  induction is with
  | nil =>
    intro v s _
    simp [runTour, Prog.run, tourWalk, actFold]
  | cons it is ih =>
    cases it with
    | visit =>
      intro v s hact
      have hact' : ∀ u ∈ (tourWalk w is v).1, ∀ s, (act s (obsAt w u)).endAt w u = u :=
        fun u hu => hact u (by simp [tourWalk, hu])
      have hend : (if stop s then Prog.ret s else act s (obsAt w v)).endAt w v = v := by
        cases h : stop s
        · simpa using hact v (by simp [tourWalk]) s
        · simp [Prog.endAt, Prog.run]
      have hR : runTour act stop (.visit :: is) (obsAt w v) s =
          Prog.bind (if stop s then Prog.ret s else act s (obsAt w v))
            (fun s' => runTour act stop is (obsAt w v) s') := rfl
      have hW : tourWalk w (.visit :: is) v =
          (v :: (tourWalk w is v).1, (tourWalk w is v).2.1, (tourWalk w is v).2.2) := rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        ih v ((if stop s then Prog.ret s else act s (obsAt w v)).run w v).1 hact'
      rw [hR, Prog.run_bind, hend, hW, tour_actFold_cons]
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, h2]
        omega
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact Or.inr (List.mem_append_left _ hu)
        · rcases h3 u hu with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_right _ h)
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append_left _ hu
        · exact List.mem_append_right _ (h4 u hu)
      · rw [getLast?_append_getD]
        have : (((if stop s then Prog.ret s else act s (obsAt w v)).run w v).2.getLast?).getD v
            = v := hend
        rw [this]
        exact h5
    | go p =>
      intro v s hact
      by_cases hp : p < w.D
      · have hR : runTour act stop (.go p :: is) (obsAt w v) s =
            Prog.move ⟨p, hp⟩ (fun o' => runTour act stop is o' s) := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v =
            ((tourWalk w is (w.G.nbr v ⟨p, hp⟩)).1,
              w.G.nbr v ⟨p, hp⟩ :: (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.1,
              (tourWalk w is (w.G.nbr v ⟨p, hp⟩)).2.2) := by
          simp [tourWalk, hp]
        rw [hW] at hact
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (w.G.nbr v ⟨p, hp⟩) s hact
        rw [hR, hW]
        simp only [Prog.run]
        refine ⟨h1, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons, h2]
          omega
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inl List.mem_cons_self
          · rcases h3 u hu with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
        · intro u hu
          exact List.mem_cons_of_mem _ (h4 u hu)
        · rw [getLast?_cons_getD]
          exact h5
      · have hR : runTour act stop (.go p :: is) (obsAt w v) s =
            runTour act stop is (obsAt w v) s := by
          simp [runTour, hp]
        have hW : tourWalk w (.go p :: is) v = tourWalk w is v := by
          simp [tourWalk, hp]
        rw [hW] at hact
        rw [hR, hW]
        exact ih v s hact

/-- The label of a node of `B_f(G, s)`. -/
def tourBallLabel (w : GraphAgentInstance) (f : ℕ) (a : ℕ) : Prop :=
  ∃ v, BallNode w f v ∧ w.nodeLabel v = a

/-- If the port `p` at `v` leads into the ball (`InBall w f v p`), the neighbour `w.G.nbr v p` is a node of `B_f(G, s)`. -/
theorem tour_ballNode_nbr (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n} {p : Fin w.D}
    (h : InBall w f v p) : BallNode w f (w.G.nbr v p) :=
  Or.inr ⟨w.G.rev v p, huntMap_reverseInBall w h⟩

/-- If the port `p` at `v` is in the ball (`InBall w f v p`), then `v` is a node of `B_f(G, s)`. -/
theorem tour_ballNode_of_inBall (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n} {p : Fin w.D}
    (h : InBall w f v p) : BallNode w f v := Or.inr ⟨p, h⟩

/-- The target label (third component) of every dart of a map `M` representing `B_f(G, s)` is the label of a node of `B_f(G, s)`. -/
theorem tour_target_label (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ M.edges) : tourBallLabel w f e.2.2.1 := by
  obtain ⟨v, p, hp, rfl⟩ := hM.mem_dart e he
  exact ⟨_, tour_ballNode_nbr w hp, rfl⟩

/-- What the DFS from `y` with visited labels `vis` delivers. -/
def TourSpecT (w : GraphAgentInstance) (M : Map) (f : ℕ) (r : List TourItem × List ℕ)
    (y : Fin w.n) (vis : List ℕ) : Prop :=
  (tourWalk w r.1 y).2.2 = y ∧
  r.2 = ((tourWalk w r.1 y).1.map w.nodeLabel).reverse ++ vis ∧
  (tourWalk w r.1 y).2.1.length + 2 = 2 * (tourWalk w r.1 y).1.length ∧
  (∀ z ∈ (tourWalk w r.1 y).1, BallNode w f z) ∧
  (∀ z ∈ (tourWalk w r.1 y).2.1, BallNode w f z) ∧
  r.2.Nodup ∧ w.nodeLabel y ∈ r.2 ∧
  (∀ z ∈ (tourWalk w r.1 y).1, ∀ e ∈ M.edges, e.1 = w.nodeLabel z → e.2.2.1 ∈ r.2)

/-- What the DFS through the darts `ds` out of `x` delivers. -/
def TourSpecC (w : GraphAgentInstance) (M : Map) (f : ℕ) (r : List TourItem × List ℕ)
    (x : Fin w.n) (vis : List ℕ) (ds : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (tourWalk w r.1 x).2.2 = x ∧
  r.2 = ((tourWalk w r.1 x).1.map w.nodeLabel).reverse ++ vis ∧
  (tourWalk w r.1 x).2.1.length = 2 * (tourWalk w r.1 x).1.length ∧
  (∀ z ∈ (tourWalk w r.1 x).1, BallNode w f z) ∧
  (∀ z ∈ (tourWalk w r.1 x).2.1, BallNode w f z) ∧
  r.2.Nodup ∧
  (∀ z ∈ (tourWalk w r.1 x).1, ∀ e ∈ M.edges, e.1 = w.nodeLabel z → e.2.2.1 ∈ r.2) ∧
  (∀ e ∈ ds, e.2.2.1 ∈ r.2)

/-- Invariant of the DFS through darts `ds` out of `x`: if the recursive call `rec` meets `TourSpecT` on unvisited ball nodes (with at least `m` labels visited), and `ds` are the in-ball darts of `x` with a duplicate-free visited list `vis` of ball labels containing `x`'s label, then `dfsChildren rec ds vis` satisfies `TourSpecC`. -/
theorem tour_children (w : GraphAgentInstance) (M : Map) (f : ℕ) (m : ℕ)
    (rec : List ℕ → ℕ → List TourItem × List ℕ)
    (hrec : ∀ vis y, vis.Nodup → (∀ a ∈ vis, tourBallLabel w f a) → BallNode w f y →
      w.nodeLabel y ∉ vis → m ≤ vis.length → TourSpecT w M f (rec vis (w.nodeLabel y)) y vis)
    (x : Fin w.n) (hx : BallNode w f x) :
    ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (vis : List ℕ),
      (∀ e ∈ ds, ∃ p, InBall w f x p ∧ e = dartCode w x p) →
      vis.Nodup → (∀ a ∈ vis, tourBallLabel w f a) → w.nodeLabel x ∈ vis → m ≤ vis.length →
      TourSpecC w M f (dfsChildren rec ds vis) x vis ds := by
  intro ds
  induction ds with
  | nil =>
    intro vis _ hvis _ _ _
    simp [TourSpecC, dfsChildren, tourWalk, hvis]
  | cons e ds ih =>
    intro vis hds hvis hlab hxv hm
    obtain ⟨p, hp, rfl⟩ := hds e List.mem_cons_self
    have hds' : ∀ e ∈ ds, ∃ p, InBall w f x p ∧ e = dartCode w x p :=
      fun e he => hds e (List.mem_cons_of_mem _ he)
    by_cases hc : w.nodeLabel (w.G.nbr x p) ∈ vis
    · have hdef : dfsChildren rec (dartCode w x p :: ds) vis = dfsChildren rec ds vis := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih vis hds' hvis hlab hxv hm
      refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [h2]
        exact List.mem_append_right _ (by simpa [dartCode] using hc)
      · exact h8 e he
    · have hdef : dfsChildren rec (dartCode w x p :: ds) vis =
          (TourItem.go p.val :: ((rec vis (w.nodeLabel (w.G.nbr x p))).1 ++
            TourItem.go (w.G.rev x p).val ::
              (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr x p))).2).1),
           (dfsChildren rec ds (rec vis (w.nodeLabel (w.G.nbr x p))).2).2) := by
        simp [dfsChildren, dartCode, hc]
      rw [hdef]
      have hcb : BallNode w f (w.G.nbr x p) := tour_ballNode_nbr w hp
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hrec vis (w.G.nbr x p) hvis hlab hcb hc hm
      set r1 := rec vis (w.nodeLabel (w.G.nbr x p)) with hr1
      have hlab1 : ∀ a ∈ r1.2, tourBallLabel w f a := by
        intro a ha
        rw [g2] at ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
          exact ⟨z, g4 z hz, rfl⟩
        · exact hlab a ha
      have hxv1 : w.nodeLabel x ∈ r1.2 := by
        rw [g2]; exact List.mem_append_right _ hxv
      have hm1 : m ≤ r1.2.length := by
        rw [g2]; simp only [List.length_append]; omega
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := ih r1.2 hds' g6 hlab1 hxv1 hm1
      set r2 := dfsChildren rec ds r1.2 with hr2
      have hrev : w.G.nbr (w.G.nbr x p) (w.G.rev x p) = x := w.G.rev_spec x p hp.1
      have hW : tourWalk w (TourItem.go p.val :: (r1.1 ++ TourItem.go (w.G.rev x p).val :: r2.1)) x
          = ((tourWalk w r1.1 (w.G.nbr x p)).1 ++ (tourWalk w r2.1 x).1,
             w.G.nbr x p :: ((tourWalk w r1.1 (w.G.nbr x p)).2.1 ++ x :: (tourWalk w r2.1 x).2.1),
             (tourWalk w r2.1 x).2.2) := by
        simp [tourWalk, tourWalk_append, g1, hrev]
      simp only [TourSpecC]
      rw [hW]
      refine ⟨k1, ?_, ?_, ?_, ?_, k6, ?_, ?_⟩
      · rw [k2, g2]; simp
      · simp only [List.length_cons, List.length_append]; omega
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact g4 z hz
        · exact k4 z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hcb
        rcases List.mem_append.mp hz with hz | hz
        · exact g5 z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact k5 z hz
      · intro z hz e he hez
        rcases List.mem_append.mp hz with hz | hz
        · rw [k2]; exact List.mem_append_right _ (g8 z hz e he hez)
        · exact k7 z hz e he hez
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rw [k2]; exact List.mem_append_right _ (by simpa [dartCode] using g7)
        · exact k8 e he

theorem tour_dfs (w : GraphAgentInstance) (M : Map) (f : ℕ) (hM : Represents w M f) (N : ℕ)
    (hN : ∀ l : List ℕ, l.Nodup → (∀ a ∈ l, tourBallLabel w f a) → N ≤ l.length →
      ∀ a, tourBallLabel w f a → a ∈ l) :
    ∀ k vis y, vis.Nodup → (∀ a ∈ vis, tourBallLabel w f a) → BallNode w f y →
      w.nodeLabel y ∉ vis → N ≤ k + vis.length + 1 →
      TourSpecT w M f (dfsTour M k vis (w.nodeLabel y)) y vis := by
  intro k
  induction k with
  | zero =>
    intro vis y hvis hlab hy hyv hN0
    have hall : ∀ a, tourBallLabel w f a → a ∈ w.nodeLabel y :: vis := by
      apply hN
      · exact List.nodup_cons.mpr ⟨hyv, hvis⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨y, hy, rfl⟩
        · exact hlab a ha
      · simp only [List.length_cons]; omega
    simp only [TourSpecT, dfsTour, tourWalk]
    refine ⟨by simp, by simp, by simp, by simpa using hy, by simp,
      List.nodup_cons.mpr ⟨hyv, hvis⟩, List.mem_cons_self, ?_⟩
    intro z _ e he _
    exact hall _ (tour_target_label w hM he)
  | succ k ih =>
    intro vis y hvis hlab hy hyv hNk
    have hds : ∀ e ∈ M.edges.filter (fun e => e.1 == w.nodeLabel y),
        ∃ p, InBall w f y p ∧ e = dartCode w y p := by
      intro e he
      obtain ⟨he, hey⟩ := List.mem_filter.mp he
      obtain ⟨v, p, hp, rfl⟩ := hM.mem_dart e he
      have hvy : v = y := w.nodeLabel.injective (by simpa [dartCode] using hey)
      subst hvy
      exact ⟨p, hp, rfl⟩
    have hrec : ∀ vis' y', vis'.Nodup → (∀ a ∈ vis', tourBallLabel w f a) → BallNode w f y' →
        w.nodeLabel y' ∉ vis' → N - (k + 1) ≤ vis'.length →
        TourSpecT w M f (dfsTour M k vis' (w.nodeLabel y')) y' vis' :=
      fun vis' y' h1 h2 h3 h4 h5 => ih vis' y' h1 h2 h3 h4 (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      tour_children w M f (N - (k + 1)) (dfsTour M k) hrec y hy
        (M.edges.filter fun e => e.1 == w.nodeLabel y) (w.nodeLabel y :: vis) hds
        (List.nodup_cons.mpr ⟨hyv, hvis⟩)
        (by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨y, hy, rfl⟩
          · exact hlab a ha)
        List.mem_cons_self (by simp only [List.length_cons]; omega)
    set r := dfsChildren (dfsTour M k) (M.edges.filter fun e => e.1 == w.nodeLabel y)
      (w.nodeLabel y :: vis) with hr
    have hdef : dfsTour M (k + 1) vis (w.nodeLabel y) = (TourItem.visit :: r.1, r.2) := rfl
    rw [hdef]
    simp only [TourSpecT, tourWalk]
    refine ⟨h1, ?_, ?_, ?_, h5, h6, ?_, ?_⟩
    · rw [h2]; simp
    · simp only [List.length_cons]; omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact h4 z hz
    · rw [h2]; exact List.mem_append_right _ List.mem_cons_self
    · intro z hz e he hez
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h8 e (List.mem_filter.mpr ⟨he, by simpa using hez⟩)
      · exact h7 z hz e he hez

theorem tour_pigeon (w : GraphAgentInstance) (M : Map) (f : ℕ) (hM : Represents w M f) :
    ∃ N, N ≤ M.edges.length + 1 ∧ ∀ l : List ℕ, l.Nodup → (∀ a ∈ l, tourBallLabel w f a) →
      N ≤ l.length → ∀ a, tourBallLabel w f a → a ∈ l := by
  classical
  let B : Finset ℕ := (Finset.univ.filter fun v => BallNode w f v).image w.nodeLabel
  have hB : ∀ a, a ∈ B ↔ tourBallLabel w f a := by
    intro a
    simp [B, tourBallLabel]
  refine ⟨B.card, ?_, ?_⟩
  · have hsub : B ⊆ insert (w.nodeLabel (src w)) (M.edges.map Prod.fst).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := (hB a).1 ha
      rcases hv with rfl | ⟨p, hp⟩
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨dartCode w v p, hM.dart_mem v p hp, rfl⟩
    calc B.card ≤ (insert (w.nodeLabel (src w)) (M.edges.map Prod.fst).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (M.edges.map Prod.fst).toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ (M.edges.map Prod.fst).length + 1 := by
          have := List.toFinset_card_le (M.edges.map Prod.fst); omega
      _ = M.edges.length + 1 := by rw [List.length_map]
  · intro l hl hlab hlen a ha
    have hsub : l.toFinset ⊆ B := by
      intro b hb
      exact (hB b).2 (hlab b (List.mem_toFinset.mp hb))
    have hcard : B.card ≤ l.toFinset.card := by
      rw [List.toFinset_card_of_nodup hl]; exact hlen
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← List.mem_toFinset, heq]
    exact (hB a).2 ha

theorem tour_dist_le (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n} (hv : BallNode w f v) :
    w.H.Reachable (src w) v ∧ w.H.dist (src w) v ≤ f := by
  rcases hv with rfl | ⟨p, hp, hr, hd⟩
  · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  refine ⟨hr, ?_⟩
  rcases hd with hd | hd
  · omega
  · have hadj : w.H.Adj (w.G.nbr v p) v := ((w.compat v _).2 ⟨p, hp, rfl⟩).symm
    have hrn : w.H.Reachable (src w) (w.G.nbr v p) := hr.trans hadj.symm.reachable
    obtain ⟨q, hq⟩ := hrn.exists_walk_length_eq_dist
    have := w.H.dist_le (q.concat hadj)
    rw [SimpleGraph.Walk.length_concat, hq] at this
    omega

theorem tour_length_le (w : GraphAgentInstance) (f : ℕ) (L : List (Fin w.n)) (hL : L.Nodup)
    (hb : ∀ v ∈ L, BallNode w f v) : L.length ≤ ballEdges w f + 1 := by
  classical
  have hpred : ∀ v : Fin w.n, ∃ c : Fin w.n, BallNode w f v → v ≠ src w →
      w.H.Reachable (src w) c ∧ w.H.Adj v c ∧
        w.H.dist (src w) c + 1 = w.H.dist (src w) v := by
    intro v
    by_cases h : BallNode w f v ∧ v ≠ src w
    · obtain ⟨c, h1, h2, h3⟩ := huntMap_predecessor w (tour_dist_le w h.1).1 h.2
      exact ⟨c, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨v, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose g hg using hpred
  have hfin := huntMap_edgeBallFinite w f
  let S := L.toFinset.erase (src w)
  have hS : ∀ v ∈ S, BallNode w f v ∧ v ≠ src w := by
    intro v hv
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    exact ⟨hb v (List.mem_toFinset.mp hv), hne⟩
  have hcard : S.card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun v => s(v, g v))
    · intro v hv
      obtain ⟨hvb, hne⟩ := hS v hv
      obtain ⟨h1, h2, h3⟩ := hg v hvb hne
      have hd := (tour_dist_le w hvb).2
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨h2, g v, Sym2.mem_mk_right _ _, h1, by omega⟩
    · intro v1 hv1 v2 hv2 heq
      obtain ⟨hb1, hne1⟩ := hS v1 hv1
      obtain ⟨hb2, hne2⟩ := hS v2 hv2
      have hg1 := (hg v1 hb1 hne1).2.2
      have hg2 := (hg v2 hb2 hne2).2.2
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1] at hg2
        rw [h2] at hg1
        omega
  have hE : ballEdges w f = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have hS1 : L.toFinset.card - 1 ≤ S.card := Finset.pred_card_le_card_erase
  rw [List.toFinset_card_of_nodup hL] at hS1
  omega

theorem tour_complete (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    (S : List ℕ) (hroot : w.nodeLabel (src w) ∈ S)
    (hcl : ∀ z : Fin w.n, w.nodeLabel z ∈ S → ∀ e ∈ M.edges, e.1 = w.nodeLabel z → e.2.2.1 ∈ S) :
    ∀ v, BallNode w f v → w.nodeLabel v ∈ S := by
  suffices h : ∀ d v, w.H.Reachable (src w) v → w.H.dist (src w) v = d → d ≤ f →
      w.nodeLabel v ∈ S by
    intro v hv
    obtain ⟨hr, hd⟩ := tour_dist_le w hv
    exact h _ v hr rfl hd
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hr hd hdf
    by_cases hv : v = src w
    · subst hv; exact hroot
    obtain ⟨c, hrc, hadj, hdc⟩ := huntMap_predecessor w hr hv
    obtain ⟨q, hq, hqv⟩ := (w.compat c v).1 hadj.symm
    have hin : InBall w f c q := ⟨hq, hrc, Or.inl (by omega)⟩
    have hc := ih _ (by omega) c hrc rfl (by omega)
    have := hcl c hc _ (hM.dart_mem c q hin) rfl
    simpa [dartCode, hqv] using this

/-- **Claim 5.1**: the DFS traversal of `M = B_f(G, s)` from `s` runs the action once at every
node of `B_f(G, s)`, ends at `s`, and costs at most `2 e(f)` moves besides the actions. -/
theorem tour_spec {σ : Type} (w : GraphAgentInstance) (act : σ → Obs → Prog w.D σ)
    (stop : σ → Bool) (M : Map) (f : ℕ) (hM : Represents w M f)
    (hact : ∀ s v, BallNode w f v → (act s (obsAt w v)).endAt w v = v) (s0 : σ) :
    ∃ L : List (Fin w.n), L.Nodup ∧ (∀ v, v ∈ L ↔ BallNode w f v) ∧
      (tour act stop M (obsAt w (src w)) s0).endAt w (src w) = src w ∧
      ((tour act stop M (obsAt w (src w)) s0).run w (src w)).1 = (actFold w act stop L s0).1 ∧
      ((tour act stop M (obsAt w (src w)) s0).run w (src w)).2.length ≤
        2 * ballEdges w f + (actFold w act stop L s0).2.1 ∧
      (actFold w act stop L s0).2.1 ≤
        ((tour act stop M (obsAt w (src w)) s0).run w (src w)).2.length ∧
      (∀ u ∈ ((tour act stop M (obsAt w (src w)) s0).run w (src w)).2,
        BallNode w f u ∨ u ∈ (actFold w act stop L s0).2.2) ∧
      (∀ u ∈ (actFold w act stop L s0).2.2,
        u ∈ ((tour act stop M (obsAt w (src w)) s0).run w (src w)).2) := by
  classical
  obtain ⟨N, hNle, hN⟩ := tour_pigeon w M f hM
  have htour : ∀ s0 : σ, tour act stop M (obsAt w (src w)) s0 =
      runTour act stop (dfsTour M (M.edges.length + 1) [] (w.nodeLabel (src w))).1
        (obsAt w (src w)) s0 := by
    intro s0; simp only [tour, hM.root]
  simp only [htour]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    tour_dfs w M f hM N hN (M.edges.length + 1) [] (src w) List.nodup_nil (by simp)
      (Or.inl rfl) (by simp) (by simp only [List.length_nil]; omega)
  set r := dfsTour M (M.edges.length + 1) [] (w.nodeLabel (src w)) with hr
  rw [List.append_nil] at h2
  have hmemL : ∀ z : Fin w.n, w.nodeLabel z ∈ r.2 → z ∈ (tourWalk w r.1 (src w)).1 := by
    intro z hz
    rw [h2] at hz
    obtain ⟨z', hz', hzz⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    rw [← w.nodeLabel.injective hzz]; exact hz'
  have hcomp := tour_complete w hM r.2 h7 (fun z hz e he hez => h8 z (hmemL z hz) e he hez)
  have hnd : (tourWalk w r.1 (src w)).1.Nodup := by
    rw [h2] at h6
    exact (List.nodup_reverse.mp h6).of_map _
  obtain ⟨s1, s2, s3, s4, s5⟩ := tour_run w act stop r.1 (src w) s0
    (fun u hu s => hact s u (h4 u hu))
  have hlen := tour_length_le w f _ hnd h4
  refine ⟨(tourWalk w r.1 (src w)).1, hnd, fun v => ⟨h4 v, fun hv => hmemL v (hcomp v hv)⟩,
    ?_, s1, ?_, ?_, ?_, s4⟩
  · unfold Prog.endAt; rw [s5, h1]
  · rw [s2]; omega
  · rw [s2]; omega
  · intro u hu
    rcases s3 u hu with h | h
    · exact Or.inl (h5 u h)
    · exact Or.inr h

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
