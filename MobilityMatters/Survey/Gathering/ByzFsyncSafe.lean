module

public import MobilityMatters.Survey.Gathering.ByzFsyncNonempty

@[expose] public section

/-!
# Byzantine FSYNC gathering: the target is safe for the correct robots

Subtask of hub task #444 (`gathering/byzantine_fsync`).  The definitions are in
`ByzFsyncTarget.lean`, the nonemptiness of the safe set in `ByzFsyncNonempty.lean`.

`byzTarget_safe` is the input of `Plane.stopPoint_common_target_contraction`: for any set of at
most one faulty robot, every two correct robots and the target lie in a convex set whose diameter
is at most any bound `D` on the distances between correct robots.  With `n ≥ 4` robots the set is
the convex hull of the correct robots (the target is in the hull with the faulty robot removed);
with `n = 3` it is the triangle of two correct robots `a`, `b` and the target `g`, whose longest
side is `[a, b]` because `⟪a - g, b - g⟫ ≤ 0`.

Agmon and Peleg (2006), §5, Theorems 5.3 and 5.10, give the gathering context. The
nearest-point target and the three-robot Thales argument are for the construction in task #444.

| statement | Lean name | status |
|---|---|---|
| the target lies in the safe set (three robots or more) | `byzTarget_mem_safeSet` | PROVED |
| two correct robots and the target lie in a convex set of diameter `≤ D` | `byzTarget_safe` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.ByzFsyncTarget

open MobilityMatters.Plane

noncomputable section

private lemma safeSet_nonempty_closed (m : Multiset P) (hm : 3 ≤ m.card) :
    (safeSet m).Nonempty ∧ IsClosed (safeSet m) := by
  classical
  by_cases h : m.card = 3
  · rw [safeSet, ite_eq_left h]
    refine ⟨thalesSet_nonempty m h, ?_⟩
    have hset : thalesSet m = ⋂ (a : P) (_ : a ∈ m) (b : P) (_ : b ∈ m.erase a),
        {g : P | inner ℝ (a - g) (b - g) ≤ 0} := by
      ext g
      simp [thalesSet]
    rw [hset]
    refine isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_const.sub continuous_id).inner
      (continuous_const.sub continuous_id)) continuous_const
  · rw [safeSet, ite_eq_right h]
    refine ⟨robustHull_nonempty m (by omega),
      isClosed_iInter fun a => isClosed_iInter fun _ => ?_⟩
    have hset : {y : P | y ∈ m.erase a} = ↑(m.erase a).toFinset := by
      ext y
      simp
    rw [hset]
    exact ((m.erase a).toFinset.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- The target lies in the safe set: the safe set is nonempty (`ByzFsyncNonempty.lean`) and
closed, so it has a point nearest to the centroid. -/
theorem byzTarget_mem_safeSet (m : Multiset P) (hm : 3 ≤ m.card) : byzTarget m ∈ safeSet m := by
  classical
  obtain ⟨hne, hclosed⟩ := safeSet_nonempty_closed m hm
  obtain ⟨g, hg, hdist⟩ := hclosed.exists_infDist_eq_dist hne (centroidM m)
  have h : ∃ g ∈ safeSet m, ∀ y ∈ safeSet m, dist (centroidM m) g ≤ dist (centroidM m) y :=
    ⟨g, hg, fun y hy => hdist ▸ Metric.infDist_le_dist_of_mem hy⟩
  rw [byzTarget, nearestIn, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Erasing an occurrence by position is equivalent to erasing its robot before mapping.
This also accounts for robots at coincident positions. -/
private lemma mem_erase_config {n : ℕ} (x : Fin n → P) (a : Fin n) (y : P) :
    y ∈ (Finset.univ.val.map x).erase (x a) ↔ ∃ b : Fin n, b ≠ a ∧ x b = y := by
  classical
  have hmap : (Finset.univ.val.erase a).map x = (Finset.univ.val.map x).erase (x a) := by
    apply Multiset.map_erase_of_mem
    simp
  rw [← hmap, ← Finset.erase_val]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_erase, Finset.mem_univ, and_true]

private lemma convexHull_dist_le {S : Set P} {D : ℝ}
    (hD : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ D) :
    ∀ y ∈ convexHull ℝ S, ∀ z ∈ convexHull ℝ S, dist y z ≤ D := by
  intro y hy z hz
  obtain ⟨y', hy', z', hz', h⟩ := convexHull_exists_dist_ge2 hy hz
  exact h.trans (hD y' hy' z' hz')

private lemma dist_le_of_nonpos_inner (a b g : P) (h : inner ℝ (a - g) (b - g) ≤ 0) :
    dist a g ≤ dist a b ∧ dist b g ≤ dist a b := by
  have hsq := norm_sub_sq_real (a - g) (b - g)
  rw [sub_sub_sub_cancel_right] at hsq
  simp only [dist_eq_norm]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖b - g‖]),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖a - g‖])⟩

/-- **The target is safe**: for a configuration `x` of `n ≥ 3` robots and a set `Fs` of at most
one (faulty) robot, two robots `i`, `i'` outside `Fs` and the target lie in a convex set whose
diameter is at most any bound `D` on the distances between the robots outside `Fs`. -/
theorem byzTarget_safe {n : ℕ} (hn : 3 ≤ n) (x : Fin n → P) (Fs : Set (Fin n))
    (hF : Fs.ncard ≤ 1) {D : ℝ} (hD : ∀ a b, a ∉ Fs → b ∉ Fs → dist (x a) (x b) ≤ D)
    (i i' : Fin n) (hi : i ∉ Fs) (hi' : i' ∉ Fs) :
    ∃ K : Set P, Convex ℝ K ∧ x i ∈ K ∧ x i' ∈ K ∧
      byzTarget (Finset.univ.val.map x) ∈ K ∧ ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ D := by
  classical
  let m : Multiset P := Finset.univ.val.map x
  let g := byzTarget m
  have hcard : m.card = n := by simp [m]
  have hg : g ∈ safeSet m := byzTarget_mem_safeSet m (hcard.symm ▸ hn)
  have hx (a : Fin n) : x a ∈ m := Multiset.mem_map.2 ⟨a, by simp, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n, ∀ j, j ≠ f → j ∉ Fs := by
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite Fs)).1 hF with h | ⟨f, h⟩
    · exact ⟨i, by simp [h]⟩
    · exact ⟨f, by simp [h]⟩
  by_cases hthree : n = 3
  · rw [safeSet, ite_eq_left (hcard.trans hthree)] at hg
    obtain ⟨j, hj, hji, hij'⟩ : ∃ j : Fin n, j ∉ Fs ∧ j ≠ i ∧ (i' = i ∨ i' = j) := by
      by_cases hii' : i' = i
      · have hlt : ({i, f} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          have hpair := Finset.card_insert_le i ({f} : Finset (Fin n))
          simp only [Finset.card_singleton] at hpair
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hj' : j ≠ i ∧ j ≠ f := by simpa using hj
        exact ⟨j, hf j hj'.2, hj'.1, Or.inl hii'⟩
      · exact ⟨i', hi', hii', Or.inr rfl⟩
    have hjm : x j ∈ m.erase (x i) := (mem_erase_config x i (x j)).2 ⟨j, hji, rfl⟩
    have hangle : inner ℝ (x i - g) (x j - g) ≤ 0 := hg (x i) (hx i) (x j) hjm
    have hab := hD i j hi hj
    obtain ⟨hag, hbg⟩ := dist_le_of_nonpos_inner (x i) (x j) g hangle
    have hD0 : 0 ≤ D := by simpa only [dist_self] using hD i i hi hi
    have htri : ∀ y ∈ ({x i, x j, g} : Set P), ∀ z ∈ ({x i, x j, g} : Set P),
        dist y z ≤ D := by
      intro y hy z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals first
        | simpa only [dist_self] using hD0
        | exact hab
        | exact hag.trans hab
        | exact hbg.trans hab
        | rw [dist_comm]
          first | exact hab | exact hag.trans hab | exact hbg.trans hab
    let S : Set P := {x i, x j, g}
    refine ⟨convexHull ℝ S, convex_convexHull ℝ S,
      subset_convexHull ℝ S (by simp [S]), subset_convexHull ℝ S ?_,
      subset_convexHull ℝ S (by
        change g ∈ S
        simp [S]), convexHull_dist_le htri⟩
    rcases hij' with rfl | rfl <;> simp [S]
  · rw [safeSet, ite_eq_right (by simpa only [hcard] using hthree)] at hg
    let S : Set P := {y | ∃ a : Fin n, a ∉ Fs ∧ x a = y}
    have hsub : {y : P | y ∈ m.erase (x f)} ⊆ S := by
      intro y hy
      obtain ⟨b, hbf, rfl⟩ := (mem_erase_config x f y).1 hy
      exact ⟨b, hf b hbf, rfl⟩
    have hgs : g ∈ convexHull ℝ S :=
      convexHull_mono hsub (Set.mem_iInter₂.1 hg (x f) (hx f))
    have hbound : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ D := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hD a b ha hb
    exact ⟨convexHull ℝ S, convex_convexHull ℝ S, subset_convexHull ℝ S ⟨i, hi, rfl⟩,
      subset_convexHull ℝ S ⟨i', hi', rfl⟩, hgs, convexHull_dist_le hbound⟩

end

end MobilityMatters.Survey.Gathering.ByzFsyncTarget
