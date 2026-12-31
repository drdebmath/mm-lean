module

public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-!
# Every initially empty node costs a move

Lamani et al. 2010's linear move lower bound: each of the `n-k` initially
empty nodes must be entered. The proof counts the actual `totalMoves` of the
family's run, including simultaneous arrivals and towers, rather than the
assembler's currently constant time field. No adjacency restriction is needed
for the counting argument, so it applies to every execution in particular.

The result is a run-relative move bound, not a discharge of the generated
cost obligation until that obligation's operational cost interface is repaired.
-/

namespace MobilityMatters.Survey.ObliviousExploration.MoveLowerBound

open Classical MobilityMatters.Common

variable {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}

/-- The occupied support at a round, with coincident robots counted once. -/
noncomputable def occupiedAt (c : Run sys S) (t : ℕ) : Finset sys.Pos :=
  Finset.univ.image (nodeOf (c t))

/-- The set of nodes visited up to and including round `T`. -/
noncomputable def visitedUntil (c : Run sys S) : ℕ → Finset sys.Pos
  | 0 => occupiedAt c 0
  | T + 1 => visitedUntil c T ∪ occupiedAt c (T + 1)

/-- Robots whose positions actually change in the indicated round. -/
noncomputable def movingRobots (c : Run sys S) (t : ℕ) : Finset ι :=
  Finset.univ.filter fun i => nodeOf (c (t + 1)) i ≠ nodeOf (c t) i

theorem mem_occupiedAt (c : Run sys S) (t : ℕ) (v : sys.Pos) :
    v ∈ occupiedAt c t ↔ visitedIn (c t) v := by
  simp [occupiedAt, visitedIn]

theorem mem_visitedUntil (c : Run sys S) (T : ℕ) (v : sys.Pos) :
    v ∈ visitedUntil c T ↔ ∃ t ≤ T, visitedIn (c t) v := by
  induction T with
  | zero => simp [visitedUntil, mem_occupiedAt]
  | succ T ih =>
    simp only [visitedUntil, Finset.mem_union, ih, mem_occupiedAt]
    constructor
    · rintro (⟨t, ht, hv⟩ | hv)
      · exact ⟨t, by omega, hv⟩
      · exact ⟨T + 1, le_rfl, hv⟩
    · rintro ⟨t, ht, hv⟩
      by_cases h : t ≤ T
      · exact Or.inl ⟨t, h, hv⟩
      · have he : t = T + 1 := by omega
        exact Or.inr (he ▸ hv)

theorem movingRobots_card (c : Run sys S) (t : ℕ) :
    (movingRobots c t).card = movesIn c t := by
  simp only [movingRobots, Finset.card_eq_sum_ones, Finset.sum_filter, movesIn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : nodeOf (c (t + 1)) i = nodeOf (c t) i <;> simp [h]

/-- A newly occupied node either was occupied before, or is the destination
of a robot that actually moved. Simultaneous arrivals do not add extra credit. -/
theorem next_occupied_subset (c : Run sys S) (t : ℕ) :
    occupiedAt c (t + 1) ⊆ occupiedAt c t ∪
      (movingRobots c t).image (nodeOf (c (t + 1))) := by
  intro v hv
  obtain ⟨i, hi⟩ := (mem_occupiedAt c (t + 1) v).mp hv
  by_cases hs : nodeOf (c (t + 1)) i = nodeOf (c t) i
  · apply Finset.mem_union_left
    apply (mem_occupiedAt c t v).mpr
    exact ⟨i, hs.symm.trans hi⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i, by simp [movingRobots, hs], hi⟩

/-- The exact accounting invariant for every prefix of the actual run. -/
theorem visited_card_le_initial_add_moves (c : Run sys S) (T : ℕ) :
    (visitedUntil c T).card ≤ (occupiedAt c 0).card + totalMoves c T := by
  induction T with
  | zero => simp [visitedUntil, totalMoves]
  | succ T ih =>
    have hsub : visitedUntil c (T + 1) ⊆ visitedUntil c T ∪
        (movingRobots c T).image (nodeOf (c (T + 1))) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ hv
      · rcases Finset.mem_union.mp (next_occupied_subset c T hv) with hv | hv
        · apply Finset.mem_union_left
          exact (mem_visitedUntil c T v).mpr ⟨T, le_rfl,
            (mem_occupiedAt c T v).mp hv⟩
        · exact Finset.mem_union_right _ hv
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (visitedUntil c T)
      ((movingRobots c T).image (nodeOf (c (T + 1))))
    have himage := Finset.card_image_le (s := movingRobots c T)
      (f := nodeOf (c (T + 1)))
    rw [movingRobots_card] at himage
    have hsum : totalMoves c (T + 1) = totalMoves c T + movesIn c T := by
      exact Finset.sum_range_succ _ T
    omega

/-- At a covering prefix, every initially empty node has cost a move. This
counts initially occupied nodes exactly, so towers can only strengthen it. -/
theorem initially_empty_le_moves [Fintype sys.Pos] (c : Run sys S) (T : ℕ)
    (hcover : ∀ v : sys.Pos, ∃ t ≤ T, visitedIn (c t) v) :
    Fintype.card sys.Pos - (occupiedAt c 0).card ≤ totalMoves c T := by
  have hall : visitedUntil c T = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact (mem_visitedUntil c T v).mpr (hcover v)
  have h := visited_card_le_initial_add_moves c T
  rw [hall, Finset.card_univ] at h
  omega

/-- The source's `n-k` lower bound with the family's actual move measure. -/
theorem nodes_sub_robots_le_moves [Fintype sys.Pos] (c : Run sys S) (T : ℕ)
    (hcover : ∀ v : sys.Pos, ∃ t ≤ T, visitedIn (c t) v) :
    Fintype.card sys.Pos - Fintype.card ι ≤ totalMoves c T := by
  have h := initially_empty_le_moves c T hcover
  have hi : (occupiedAt c 0).card ≤ Fintype.card ι := by
    exact (Finset.card_image_le).trans_eq (Finset.card_univ)
  omega

omit [Fintype ι] in
/-- On a finite graph, collective exploration has a finite covering prefix.
This is derived from the actual goal and finiteness, not supplied by an algorithm. -/
theorem covering_prefix_of_exploration [Fintype sys.Pos] {c : Run sys S}
    (h : TeamExplores c) : ∃ T, ∀ v : sys.Pos, ∃ t ≤ T, visitedIn (c t) v := by
  choose time htime using h
  refine ⟨Finset.univ.sup time, ?_⟩
  intro v
  exact ⟨time v, Finset.le_sup (Finset.mem_univ v), htime v⟩

/-- Lamani et al.'s complete counting lower bound for every successful run,
with the team's actual number of moves rather than a declared cost field. -/
theorem exploration_requires_nodes_sub_robots_moves [Fintype sys.Pos]
    {c : Run sys S} (h : TeamExplores c) :
    ∃ T, Fintype.card sys.Pos - Fintype.card ι ≤ totalMoves c T := by
  obtain ⟨T, hT⟩ := covering_prefix_of_exploration h
  exact ⟨T, nodes_sub_robots_le_moves c T hT⟩

/-- In particular a team of at most half the nodes needs a linear number of
moves. For the five-robot source upper bound this applies to every `n ≥ 10`. -/
theorem exploration_requires_linear_moves [Fintype sys.Pos] {c : Run sys S}
    (h : TeamExplores c) (hsmall : 2 * Fintype.card ι ≤ Fintype.card sys.Pos) :
    ∃ T, Fintype.card sys.Pos ≤ 2 * totalMoves c T := by
  obtain ⟨T, hT⟩ := exploration_requires_nodes_sub_robots_moves h
  exact ⟨T, by omega⟩

end MobilityMatters.Survey.ObliviousExploration.MoveLowerBound
