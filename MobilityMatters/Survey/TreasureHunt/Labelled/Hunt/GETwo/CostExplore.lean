module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostDefs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: model-free cost of Explore over a tree

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| model-free cost of Explore over a tree | `geTwo_exploreProg_cost` | PROVED |
| helpers: `go` items of the DFS traversal, cost of one action and of a tour run | `tourGoCount`, `geTwo_dfsTour_ok`, `geTwo_exploreStep_cost`, `geTwo_runTour_cost` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The number of `go` items of a tour. -/
def tourGoCount : List TourItem → ℕ
  | [] => 0
  | .visit :: is => tourGoCount is
  | .go _ :: is => tourGoCount is + 1

/-- `tourGoCount` is additive over list concatenation: the number of `go` items in `a ++ b`
is the sum of those in `a` and in `b`. -/
theorem tourGoCount_append (a b : List TourItem) :
    tourGoCount (a ++ b) = tourGoCount a + tourGoCount b := by
  induction a with
  | nil => simp [tourGoCount]
  | cons it a ih => cases it <;> simp [tourGoCount, ih]; omega

/-- The DFS invariant: the visited list stays duplicate-free and grows by labels of `Tg` only,
with at most two `go` items per new label. -/
def DfsOK (Tg vis : List ℕ) (r : List TourItem × List ℕ) : Prop :=
  r.2.Nodup ∧ ∃ A : List ℕ, r.2 = A ++ vis ∧ (∀ a ∈ A, a ∈ Tg) ∧ tourGoCount r.1 ≤ 2 * A.length

/-- `dfsChildren` preserves the DFS invariant `DfsOK`: if the recursive traversal `rec` keeps
`DfsOK Tg` when extending a duplicate-free `vis` by a fresh label, then traversing darts `ds` whose
target labels `e.2.2.1` lie in `Tg` from a duplicate-free `vis` keeps `DfsOK Tg vis`, adding at most
two `go` items per newly visited label. -/
theorem geTwo_dfsChildren_ok (Tg : List ℕ) (rec : List ℕ → ℕ → List TourItem × List ℕ)
    (hrec : ∀ vis y, (y :: vis).Nodup → DfsOK Tg (y :: vis) (rec vis y)) :
    ∀ (ds : List (ℕ × ℕ × ℕ × ℕ)) (vis : List ℕ), (∀ e ∈ ds, e.2.2.1 ∈ Tg) → vis.Nodup →
      DfsOK Tg vis (dfsChildren rec ds vis) := by
  intro ds
  induction ds with
  | nil =>
    intro vis _ hvis
    exact ⟨hvis, [], by simp [dfsChildren], by simp, by simp [dfsChildren, tourGoCount]⟩
  | cons e ds ih =>
    intro vis hds hvis
    have hds' : ∀ e ∈ ds, e.2.2.1 ∈ Tg := fun e he => hds e (List.mem_cons_of_mem _ he)
    by_cases hc : e.2.2.1 ∈ vis
    · have hdef : dfsChildren rec (e :: ds) vis = dfsChildren rec ds vis := by
        simp [dfsChildren, hc]
      rw [hdef]
      exact ih vis hds' hvis
    · have hdef : dfsChildren rec (e :: ds) vis =
          (TourItem.go e.2.1 :: ((rec vis e.2.2.1).1 ++
            TourItem.go e.2.2.2 :: (dfsChildren rec ds (rec vis e.2.2.1).2).1),
           (dfsChildren rec ds (rec vis e.2.2.1).2).2) := by
        simp [dfsChildren, hc]
      rw [hdef]
      have hy : e.2.2.1 ∈ Tg := hds e List.mem_cons_self
      obtain ⟨g1, A1, g2, g3, g4⟩ := hrec vis e.2.2.1 (List.nodup_cons.mpr ⟨hc, hvis⟩)
      obtain ⟨k1, A2, k2, k3, k4⟩ := ih (rec vis e.2.2.1).2 hds' g1
      refine ⟨k1, A2 ++ A1 ++ [e.2.2.1], ?_, ?_, ?_⟩
      · rw [k2, g2]; simp
      · intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | ha) | rfl
        · exact k3 a ha
        · exact g3 a ha
        · exact hy
      · simp only [tourGoCount, tourGoCount_append, List.length_append, List.length_singleton]
        omega

/-- The depth-`k` DFS tour `dfsTour M k vis u` of `M`, for a duplicate-free `u :: vis`, keeps the
invariant `DfsOK` with respect to the target labels of the darts of `M`: its visited list is
duplicate-free, contains `u :: vis`, adds only labels `e.2.2.1` of edges of `M`, and has at most
two `go` items per new label. -/
theorem geTwo_dfsTour_ok (M : Map) :
    ∀ (k : ℕ) (vis : List ℕ) (u : ℕ), (u :: vis).Nodup →
      DfsOK (M.edges.map fun e => e.2.2.1) (u :: vis) (dfsTour M k vis u) := by
  intro k
  induction k with
  | zero =>
    intro vis u h
    exact ⟨h, [], by simp [dfsTour], by simp, by simp [dfsTour, tourGoCount]⟩
  | succ k ih =>
    intro vis u h
    obtain ⟨g1, A, g2, g3, g4⟩ := geTwo_dfsChildren_ok (M.edges.map fun e => e.2.2.1)
      (dfsTour M k) (fun vis y hy => ih vis y hy) (M.edges.filter fun e => e.1 == u) (u :: vis)
      (fun e he => List.mem_map_of_mem (List.mem_of_mem_filter he)) h
    exact ⟨g1, A, g2, g3, by simpa [dfsTour, tourGoCount] using g4⟩

/-- The DFS traversal of the tree `T` has at most `4 |T.2|` `go` items. -/
theorem geTwo_exploreTour_go (T : Tr) (r : ℕ) :
    tourGoCount (dfsTour (trMap T r) ((trMap T r).edges.length + 1) [] (trMap T r).root).1 ≤
      4 * trSize T := by
  obtain ⟨g1, A, g2, g3, g4⟩ := geTwo_dfsTour_ok (trMap T r) ((trMap T r).edges.length + 1) []
    (trMap T r).root (by simp)
  rw [g2] at g1
  have hA : A.Nodup := (List.nodup_append.mp g1).1
  have hlen := (hA.subperm g3).length_le
  simp only [List.length_map, trMap, trDarts, List.length_append] at hlen
  simp only [trSize]
  omega

/-- One action of Explore (skipped once the bound is negative) costs at most two moves per unit of
bound spent; the bound stays `≥ -1` and never rises. -/
theorem geTwo_exploreStep_cost (w : GraphAgentInstance) (l : ℕ) (s : LEState) (o : Obs)
    (u : Fin w.n) (hb : -1 ≤ s.1) :
    -1 ≤ ((if exploreStop s = true then Prog.ret s else exploreAct (D := w.D) l s o).run w u).1.1 ∧
    ((if exploreStop s = true then Prog.ret s else exploreAct (D := w.D) l s o).run w u).1.1 ≤ s.1 ∧
    (((if exploreStop s = true then Prog.ret s else exploreAct (D := w.D) l s o).run w u).2.length
        : ℤ) ≤
      2 * (s.1 - ((if exploreStop s = true then Prog.ret s else
        exploreAct (D := w.D) l s o).run w u).1.1) := by
  by_cases hs : s.1 < 0
  · have h : exploreStop s = true := by simp [exploreStop, hs]
    simp only [h, ↓reduceIte, Prog.run, List.length_nil]
    omega
  · have h : exploreStop s = false := by simp [exploreStop, hs]
    simp only [h, Bool.false_eq_true, ↓reduceIte, exploreAct]
    by_cases hf : s.2.1.freePort o.1 o.2.1 = none
    · simp only [hf, ↓reduceIte, Prog.run, List.length_nil]
      omega
    · simp only [hf, ↓reduceIte]
      rw [Prog.run_bind]
      simp only [Prog.run, List.append_nil]
      exact geTwo_cdfs_cost w (l / 2) [] o s.2.1 s.1 u (by omega)

/-- A tour run of Explore's actions: one move per `go` item, two per unit of bound spent. -/
theorem geTwo_runTour_cost (w : GraphAgentInstance) (l : ℕ) :
    ∀ (is : List TourItem) (o : Obs) (s : LEState) (u : Fin w.n), -1 ≤ s.1 →
      -1 ≤ ((runTour (exploreAct (D := w.D) l) exploreStop is o s).run w u).1.1 ∧
      ((runTour (exploreAct (D := w.D) l) exploreStop is o s).run w u).1.1 ≤ s.1 ∧
      (((runTour (exploreAct (D := w.D) l) exploreStop is o s).run w u).2.length : ℤ) ≤
        (tourGoCount is : ℤ) +
          2 * (s.1 - ((runTour (exploreAct (D := w.D) l) exploreStop is o s).run w u).1.1) := by
  intro is
  induction is with
  | nil =>
    intro o s u hb
    simp only [runTour, Prog.run, List.length_nil, tourGoCount]
    omega
  | cons it is ih =>
    intro o s u hb
    cases it with
    | visit =>
      simp only [runTour, tourGoCount]
      rw [Prog.run_bind]
      obtain ⟨a1, a2, a3⟩ := geTwo_exploreStep_cost w l s o u hb
      simp only [Prog.endAt]
      generalize ((if exploreStop s = true then Prog.ret s else
        exploreAct (D := w.D) l s o).run w u) = R at a1 a2 a3 ⊢
      obtain ⟨h1, h2, h3⟩ := ih o R.1 ((R.2.getLast?).getD u) a1
      simp only [List.length_append]
      push_cast
      refine ⟨h1, by omega, by omega⟩
    | go p =>
      by_cases hp : p < w.D
      · simp only [runTour, hp, ↓reduceDIte, Prog.run, List.length_cons, tourGoCount]
        obtain ⟨h1, h2, h3⟩ := ih (obsAt w (w.G.nbr u ⟨p, hp⟩)) s (w.G.nbr u ⟨p, hp⟩) hb
        push_cast
        refine ⟨h1, h2, by omega⟩
      · simp only [runTour, hp, ↓reduceDIte, tourGoCount]
        obtain ⟨h1, h2, h3⟩ := ih o s u hb
        push_cast
        refine ⟨h1, h2, by omega⟩

/-- **Explore cost** (model-free): the DFS traversal of the tree `T` makes at most `4 |T.2|` moves
(two per new label, at most one new label per dart of `trDarts T`), and its CDFS calls at most two
moves per unit of bound spent; the bound stays `≥ -1` and never rises. -/
theorem geTwo_exploreProg_cost (w : GraphAgentInstance) (l : ℕ) (T : Tr) (o : Obs) (s : LEState)
    (u : Fin w.n) (hb : -1 ≤ s.1) :
    -1 ≤ ((exploreProg (D := w.D) l T o s).run w u).1.1 ∧
    ((exploreProg (D := w.D) l T o s).run w u).1.1 ≤ s.1 ∧
    (((exploreProg (D := w.D) l T o s).run w u).2.length : ℤ) ≤
      4 * (trSize T : ℤ) + 2 * (s.1 - ((exploreProg (D := w.D) l T o s).run w u).1.1) := by
  have hgo := geTwo_exploreTour_go T o.1
  obtain ⟨h1, h2, h3⟩ := geTwo_runTour_cost w l
    (dfsTour (trMap T o.1) ((trMap T o.1).edges.length + 1) [] (trMap T o.1).root).1 o s u hb
  unfold exploreProg tour
  refine ⟨h1, h2, ?_⟩
  have : (tourGoCount (dfsTour (trMap T o.1) ((trMap T o.1).edges.length + 1) []
      (trMap T o.1).root).1 : ℤ) ≤ 4 * (trSize T : ℤ) := by exact_mod_cast hgo
  omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
