module

public import MobilityMatters.Common.FiniteTrace
public import MobilityMatters.Common.Goals

@[expose] public section

/-!
# Counting facts for multi-robot position traces

These lemmas concern arbitrary sequences of robot positions. They do not assume an algorithm,
scheduler, graph structure, or exploration guarantee. In particular, the coverage inequalities
below are support facts and are not by themselves lower bounds for any survey model.
-/

namespace MobilityMatters.Common.ExplorationBounds

open Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq V]

/-- Nodes occupied by robots in one configuration. -/
def occupied (c : ι → V) : Finset V := Finset.univ.image c

/-- Nodes visited through round `t`, including the initial configuration. -/
def visited (pos : ℕ → ι → V) : ℕ → Finset V
  | 0 => occupied (pos 0)
  | t + 1 => visited pos t ∪ occupied (pos (t + 1))

/-- Robots whose positions differ between rounds `t` and `t+1`. -/
def movers (pos : ℕ → ι → V) (t : ℕ) : Finset ι :=
  Finset.univ.filter (fun i => pos (t + 1) i ≠ pos t i)

/-- The total number of robot moves in the first `T` rounds. -/
def movesBefore (pos : ℕ → ι → V) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, (movers pos t).card

/-- Membership in the visited set means that some robot occupied the node by that round. -/
theorem mem_visited_iff (pos : ℕ → ι → V) (T : ℕ) (v : V) :
    v ∈ visited pos T ↔ ∃ t ≤ T, ∃ i, pos t i = v := by
  induction T with
  | zero => simp [visited, occupied]
  | succ T ih =>
      rw [visited]
      simp only [Finset.mem_union, ih, occupied, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨t, ht, i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨t, by omega, i, hi⟩
        · exact ⟨T + 1, le_rfl, i, hi⟩
      · rintro ⟨t, ht, i, hi⟩
        by_cases h : t ≤ T
        · exact Or.inl ⟨t, h, i, hi⟩
        · right
          have : t = T + 1 := by omega
          subst t
          exact ⟨i, hi⟩

/-- The visited set can only grow as rounds pass. -/
theorem visited_mono (pos : ℕ → ι → V) {s t : ℕ} (hst : s ≤ t) :
    visited pos s ⊆ visited pos t := by
  induction hst with
  | refl => exact Finset.Subset.rfl
  | @step t h ih =>
      exact Finset.Subset.trans ih (by simp [visited])

/-- Equal position traces through a prefix have equal visited sets at its endpoint. -/
theorem visited_prefix_congr {pos₁ pos₂ : ℕ → ι → V} (T : ℕ)
    (h : ∀ t ≤ T, ∀ i, pos₁ t i = pos₂ t i) :
    visited pos₁ T = visited pos₂ T := by
  apply Finset.ext
  intro v
  rw [mem_visited_iff, mem_visited_iff]
  constructor <;> rintro ⟨t, ht, i, hv⟩
  · exact ⟨t, ht, i, (h t ht i).symm.trans hv⟩
  · exact ⟨t, ht, i, (h t ht i).trans hv⟩

/-- A sequence of `T+1` configurations visits at most `(T+1)` times the team size. -/
theorem visited_card_le_snapshots (pos : ℕ → ι → V) (T : ℕ) :
    (visited pos T).card ≤ (T + 1) * Fintype.card ι := by
  let snapshots : Finset (Fin (T + 1) × ι) := Finset.univ
  let loc : Fin (T + 1) × ι → V := fun p => pos p.1.val p.2
  have hsub : visited pos T ⊆ snapshots.image loc := by
    intro v hv
    obtain ⟨t, ht, i, hi⟩ := (mem_visited_iff pos T v).mp hv
    exact Finset.mem_image.mpr ⟨(⟨t, by omega⟩, i), Finset.mem_univ _, hi⟩
  calc
    _ ≤ (snapshots.image loc).card := Finset.card_le_card hsub
    _ ≤ snapshots.card := Finset.card_image_le
    _ = (T + 1) * Fintype.card ι := by simp [snapshots, Fintype.card_fin, Nat.mul_comm]

/-- A newly visited node at the next round must be occupied by a robot that moved. -/
theorem new_nodes_from_movers (pos : ℕ → ι → V) (T : ℕ) :
    visited pos (T + 1) \ visited pos T ⊆
      (movers pos T).image (pos (T + 1)) := by
  intro v hv
  have hvnew : v ∈ visited pos (T + 1) := (Finset.mem_sdiff.mp hv).1
  have hvold : v ∉ visited pos T := (Finset.mem_sdiff.mp hv).2
  rw [mem_visited_iff] at hvnew
  obtain ⟨t, ht, i, hi⟩ := hvnew
  have htime : t = T + 1 := by
    by_contra hne
    have : t ≤ T := by omega
    exact hvold ((mem_visited_iff pos T v).2 ⟨t, this, i, hi⟩)
  subst t
  have himove : i ∈ movers pos T := by
    simp only [movers, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    apply hvold
    apply (mem_visited_iff pos T v).2
    exact ⟨T, le_rfl, i, heq.symm.trans hi⟩
  exact Finset.mem_image.mpr ⟨i, himove, hi⟩

/-- The number of newly visited nodes is bounded by the number of moving robots. -/
theorem new_nodes_card_le_moves (pos : ℕ → ι → V) (T : ℕ) :
    (visited pos (T + 1) \ visited pos T).card ≤ (movers pos T).card := by
  calc
    _ ≤ ((movers pos T).image (pos (T + 1))).card :=
      Finset.card_le_card (new_nodes_from_movers pos T)
    _ ≤ (movers pos T).card := Finset.card_image_le

/-- Each round can add no more new nodes than robots that move that round. -/
theorem visited_card_increment_le_moves (pos : ℕ → ι → V) (T : ℕ) :
    (visited pos (T + 1)).card - (visited pos T).card ≤ (movers pos T).card := by
  have h := new_nodes_card_le_moves pos T
  have hs := Finset.card_sdiff_of_subset (visited_mono pos (Nat.le_succ T))
  rw [hs] at h
  omega

/-- The visited set is bounded by its initial size plus all moves so far. -/
theorem visited_card_le_initial_add_moves (pos : ℕ → ι → V) (T : ℕ) :
    (visited pos T).card ≤ (occupied (pos 0)).card + movesBefore pos T := by
  induction T with
  | zero => simp [movesBefore, visited]
  | succ T ih =>
      have hstep : (visited pos (T + 1)).card ≤
          (visited pos T).card + (movers pos T).card := by
        have h := visited_card_increment_le_moves pos T
        have hmono := Finset.card_le_card (visited_mono pos (Nat.le_succ T))
        omega
      calc
        _ ≤ (visited pos T).card + (movers pos T).card := hstep
        _ ≤ ((occupied (pos 0)).card + movesBefore pos T) + (movers pos T).card :=
          Nat.add_le_add_right ih _
        _ = (occupied (pos 0)).card + movesBefore pos (T + 1) := by
          simp only [movesBefore, Finset.sum_range_succ, Nat.add_assoc]

/-- At most one move per robot per round. -/
theorem moves_le_rounds_agents (pos : ℕ → ι → V) (T : ℕ) :
    movesBefore pos T ≤ T * Fintype.card ι := by
  unfold movesBefore
  calc
    _ ≤ ∑ t ∈ Finset.range T, Fintype.card ι := Finset.sum_le_sum fun t _ => by
      simpa only [movers, Finset.card_univ] using
        Finset.card_le_card (Finset.filter_subset (fun i => pos (t + 1) i ≠ pos t i) Finset.univ)
    _ = T * Fintype.card ι := by simp [Finset.sum_const]

/-- Covering all nodes requires at least the initially unoccupied nodes' number of moves. -/
theorem cover_requires_moves [Fintype V] (pos : ℕ → ι → V) (T : ℕ)
    (hcover : ∀ v, v ∈ visited pos T) :
    Fintype.card V - (occupied (pos 0)).card ≤ movesBefore pos T := by
  have hall : visited pos T = Finset.univ := by
    ext v
    simp [hcover v]
  have h := visited_card_le_initial_add_moves pos T
  rw [hall] at h
  simp only [Finset.card_univ] at h
  omega

/-- When all robots start at the designated root, at most one node is initially visited. -/
theorem rooted_visited_card_bound (pos : ℕ → ι → V) (T : ℕ) (root : V)
    (hroot : ∀ i, pos 0 i = root) :
    (visited pos T).card ≤ 1 + T * Fintype.card ι := by
  have hsubset : occupied (pos 0) ⊆ {root} := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    exact Finset.mem_singleton.mpr (hi.symm.trans (hroot i))
  have hinit : (occupied (pos 0)).card ≤ 1 := by
    calc
      _ ≤ ({root} : Finset V).card := Finset.card_le_card hsubset
      _ = 1 := Finset.card_singleton root
  calc
    _ ≤ (occupied (pos 0)).card + movesBefore pos T := visited_card_le_initial_add_moves pos T
    _ ≤ 1 + T * Fintype.card ι := by
      have hm := moves_le_rounds_agents pos T
      omega

/-- Covering a finite node set from a common root takes at least this many rounds. -/
theorem rooted_cover_round_bound [Fintype V] (pos : ℕ → ι → V) (T : ℕ)
    (root : V) (hroot : ∀ i, pos 0 i = root) (hcover : ∀ v, v ∈ visited pos T) :
    Fintype.card V ≤ 1 + T * Fintype.card ι := by
  have hall : visited pos T = Finset.univ := by ext v; simp [hcover v]
  have h := rooted_visited_card_bound pos T root hroot
  rw [hall] at h
  simpa using h

/-- If at most one robot moves in each round, every new node uses a distinct round. -/
theorem sequential_cover_round_bound [Fintype V] (pos : ℕ → ι → V) (T : ℕ)
    (hmoves : ∀ t < T, (movers pos t).card ≤ 1)
    (hcover : ∀ v, v ∈ visited pos T) :
    Fintype.card V - (occupied (pos 0)).card ≤ T := by
  have h := cover_requires_moves pos T hcover
  have hm : movesBefore pos T ≤ T := by
    unfold movesBefore
    calc
      _ ≤ ∑ t ∈ Finset.range T, 1 := Finset.sum_le_sum fun t ht => hmoves t (Finset.mem_range.mp ht)
      _ = T := by simp
  omega

/-- A stationary step introduces no new node. -/
theorem stationary_step_no_new_nodes (pos : ℕ → ι → V) (T : ℕ)
    (h : pos (T + 1) = pos T) : visited pos (T + 1) = visited pos T := by
  rw [visited, h]
  apply Finset.union_eq_left.mpr
  intro v hv
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
  exact (mem_visited_iff pos T v).2 ⟨T, le_rfl, i, hi⟩

/-- If positions remain fixed from `T` on, the visited set remains fixed as well. -/
theorem stationary_tail_visited_eq (pos : ℕ → ι → V) (T u : ℕ)
    (hstable : ∀ t ≥ T, pos (t + 1) = pos t) :
    visited pos (T + u) = visited pos T := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.add_succ]
    calc
      visited pos (T + u + 1) = visited pos (T + u) :=
        stationary_step_no_new_nodes pos (T + u) (hstable (T + u) (by omega))
      _ = visited pos T := ih

/-- If a trace is stationary after `T`, every node ever occupied was already visited by `T`. -/
theorem cover_by_stop_of_eventual_cover (pos : ℕ → ι → V) (T : ℕ)
    (hstable : ∀ t ≥ T, pos (t + 1) = pos t)
    (hever : ∀ v, ∃ t, ∃ i, pos t i = v) :
    ∀ v, v ∈ visited pos T := by
  intro v
  obtain ⟨t, i, hi⟩ := hever v
  by_cases ht : t ≤ T
  · exact (mem_visited_iff pos T v).2 ⟨t, ht, i, hi⟩
  · have hs : pos t = pos T := by
      have htail : ∀ u, pos (T + u) = pos T := by
        intro u
        induction u with
        | zero => rfl
        | succ u ih =>
          rw [Nat.add_succ]
          calc pos (T + u + 1) = pos (T + u) := hstable (T + u) (by omega)
            _ = pos T := ih
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
      exact htail u
    exact (mem_visited_iff pos T v).2 ⟨T, le_rfl, i, (congrFun hs i).symm.trans hi⟩

/-- A stopped run that eventually covers every node has a finite prefix-size bound. -/
theorem stopped_cover_card_bound [Fintype V] (pos : ℕ → ι → V) (T : ℕ)
    (hstable : ∀ t ≥ T, pos (t + 1) = pos t)
    (hever : ∀ v, ∃ t, ∃ i, pos t i = v) :
    Fintype.card V ≤ (T + 1) * Fintype.card ι := by
  have h := visited_card_le_snapshots pos T
  have hall : visited pos T = Finset.univ := by
    ext v
    simp [cover_by_stop_of_eventual_cover pos T hstable hever v]
  rw [hall] at h
  simpa using h

/-- Reindexing robots by an equivalence preserves which nodes have been visited. -/
theorem visited_relabel_agents (pos : ℕ → ι → V) (T : ℕ) (e : ι ≃ ι)
    (pos' : ℕ → ι → V) (h : ∀ t i, pos' t i = pos t (e i)) :
    visited pos' T = visited pos T := by
  apply Finset.ext
  intro v
  rw [mem_visited_iff, mem_visited_iff]
  constructor <;> rintro ⟨t, ht, i, hv⟩
  · exact ⟨t, ht, e i, (h t i).symm.trans hv⟩
  · exact ⟨t, ht, e.symm i, (h t (e.symm i)).trans (by simpa using hv)⟩

/-- Relabelling nodes by an equivalence transports the visited set exactly. -/
theorem visited_relabel_nodes (pos : ℕ → ι → V) (T : ℕ) (e : V ≃ V)
    (pos' : ℕ → ι → V) (h : ∀ t i, pos' t i = e (pos t i)) :
    visited pos' T = Finset.image e (visited pos T) := by
  ext v
  constructor
  · intro hv
    obtain ⟨t, ht, i, hi⟩ := (mem_visited_iff pos' T v).mp hv
    apply Finset.mem_image.mpr
    refine ⟨pos t i, (mem_visited_iff pos T (pos t i)).2 ⟨t, ht, i, rfl⟩, ?_⟩
    exact (h t i).symm.trans hi
  · intro hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
    obtain ⟨t, ht, i, hi⟩ := (mem_visited_iff pos T w).mp hw
    exact (mem_visited_iff pos' T v).2 ⟨t, ht, i, (h t i).trans (hi ▸ hwv)⟩

/-- Reindexing robots preserves the total number of moves. -/
theorem movesBefore_relabel_agents (pos : ℕ → ι → V) (T : ℕ) (e : ι ≃ ι)
    (pos' : ℕ → ι → V) (h : ∀ t i, pos' t i = pos t (e i)) :
    movesBefore pos' T = movesBefore pos T := by
  unfold movesBefore
  apply Finset.sum_congr rfl
  intro t _
  unfold movers
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro heq
    apply hi
    simpa only [h] using heq
  · intro a ha b hb hab
    exact e.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨e.symm b, ?_, Equiv.apply_symm_apply e b⟩
    simpa [h] using hb

/-- Relabelling nodes by an equivalence preserves the total number of moves. -/
theorem movesBefore_relabel_nodes (pos : ℕ → ι → V) (T : ℕ) (e : V ≃ V)
    (pos' : ℕ → ι → V) (h : ∀ t i, pos' t i = e (pos t i)) :
    movesBefore pos' T = movesBefore pos T := by
  unfold movesBefore movers
  congr 1
  funext t
  congr 1
  ext i
  simp [h]

omit [Fintype ι] [DecidableEq V] in
/-- A per-round potential bound gives a bound at every time along the trace. -/
theorem potential_bound_on_run (q : V → ℕ) (pos : ℕ → ι → V) (h₀ : ℕ)
    (hq₀ : ∀ i, q (pos 0 i) ≤ h₀)
    (hqstep : ∀ t i, q (pos (t + 1) i) ≤ q (pos t i) + 1) :
    ∀ t i, q (pos t i) ≤ h₀ + t := by
  intro t
  induction t with
  | zero => intro i; simpa using hq₀ i
  | succ t ih =>
    intro i
    have hs := hqstep t i
    have hi := ih i
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using le_trans hs (Nat.add_le_add_right hi 1)

/-- Full coverage by time `T` forces every node to have potential at most `h₀+T`. -/
theorem cover_requires_potential_time (q : V → ℕ) (pos : ℕ → ι → V) (T h₀ : ℕ)
    (hq₀ : ∀ i, q (pos 0 i) ≤ h₀)
    (hqstep : ∀ t i, q (pos (t + 1) i) ≤ q (pos t i) + 1)
    (hcover : ∀ v, v ∈ visited pos T) :
    ∀ v, q v ≤ h₀ + T := by
  intro v
  obtain ⟨t, ht, i, hv⟩ := (mem_visited_iff pos T v).mp (hcover v)
  rw [← hv]
  exact (potential_bound_on_run q pos h₀ hq₀ hqstep t i).trans (by omega)

/-- A newly visited node forces at least one robot to move in that round. -/
theorem strict_growth_requires_move (pos : ℕ → ι → V) (T : ℕ)
    (hnew : ∃ v, v ∈ visited pos (T + 1) \ visited pos T) :
    (movers pos T).Nonempty := by
  obtain ⟨v, hv⟩ := hnew
  have h := new_nodes_from_movers pos T hv
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

/-- Zero moves in a prefix is equivalent to every robot staying at every step of it. -/
theorem moves_zero_iff_stationary_prefix (pos : ℕ → ι → V) (T : ℕ) :
    movesBefore pos T = 0 ↔ ∀ t < T, ∀ i, pos (t + 1) i = pos t i := by
  unfold movesBefore
  constructor
  · intro hz t ht i
    have hzero : (movers pos t).card = 0 := by
      have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hz
      exact hsum t (Finset.mem_range.mpr ht)
    have hnot : i ∉ movers pos t := by
      intro hi
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    exact of_not_not fun hne => hnot (by simpa [movers] using hne)
  · intro hs
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.card_eq_zero.mpr
    ext i
    simp [movers, hs t (Finset.mem_range.mp ht) i]


end MobilityMatters.Common.ExplorationBounds
