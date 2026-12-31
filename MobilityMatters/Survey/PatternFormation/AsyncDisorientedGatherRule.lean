module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedBatch
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Pattern formation without agreement: gathering (point patterns) as a rule with a batch certificate (split of hub task 1732)

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2019Asynchronous] §6 p.11 (point formation delegated to [Cieliebak2012Gathering] = ref. [9]) | `gather_batch` | PROVED (own rule `gatherRule`, not the algorithm of ref. [9]; start class: injective leader configurations of `k ≥ 3` robots) |
| the rule commutes with every similarity, reflections included | `gatherRule_equivariant` | PROVED |
| moving straight to the unique Weber point keeps it the unique Weber point | `weber_keep` | PROVED (helper) |
| a non-collinear configuration has a unique Weber point | `weber_exists`, `weber_unique_of_not_collinear` | PROVED (helpers; strict convexity of the Euclidean norm) |
| a collinear robot with as many robots on each side is the unique Weber point | `unique_of_balanced` (via `center_bound`) | PROVED (helper) |
| the fallback phase (collinear, even `k`): only the two middle robots are Weber points; the preferred one moves | `g2_weber`, `g2_targets`, `g2_step`, `g2_next` | PROVED (helpers) |
| an injective leader configuration is a start of one of the two phases | `start_good` | PROVED (helper; the leader excludes the point-symmetric collinear even case) |
| the certificate | `gatherCert` | PROVED |

**The rule** (`gatherRule`, the pattern is ignored): if the configuration has a unique Weber point
(minimiser of the sum of the distances to the robots, counted with multiplicity), every robot
moves straight to it.  Otherwise (only collinear configurations with an even number of robots
whose two middle robots are Weber points occur from the start class) the two robot positions that
are Weber points are compared: each side's set of distances from its middle robot to the robots
beyond it, read from the largest difference (`Prefer`); the preferred middle robot moves onto the
other one, every other robot stays.  Then the two middle robots share a point, which is the unique
Weber point, and everybody gathers there.

**Why the batches are stable** (`keep`): a robot on the segment towards a Weber point `g` cannot
make another point better than `g` (triangle inequality, `weber_keep`); in the fallback phase only
the preferred robot moves, away from its own side, so its side's distances all grow and it stays
preferred (`preferP_shift`).  The measure is the number of robots away from the unique Weber point
(`k` in the fallback phase).  The final configurations are the gathered ones, similar to
`replicate k p` by a translation.

This is a sufficiency proof with a rule of our own, not a formalisation of the algorithm of
[Cieliebak2012Gathering]; the start class of the parent task (injective leader configurations)
is what makes the collinear even case asymmetric.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Plane

/-- The **Weber cost** of the point `y` for the multiset `S`: the sum of the distances. -/
noncomputable def wcost (S : Multiset P) (y : P) : ℝ := (S.map fun x => dist x y).sum

/-- `y` is a **Weber point** of `S`: it minimises the sum of the distances. -/
def IsWeber (S : Multiset P) (y : P) : Prop := ∀ z, wcost S y ≤ wcost S z

/-- `v` is the distance from `x` to a point of `S` (other than `x`) closer to `x` than to `y`. -/
def InSide (S : Multiset P) (x y : P) (v : ℝ) : Prop :=
  ∃ z ∈ S, z ≠ x ∧ dist z x < dist z y ∧ dist x z = v

/-- The largest value on which the predicates `A` and `B` disagree satisfies `A`. -/
def PreferP (A B : ℝ → Prop) : Prop :=
  ∃ v, A v ∧ ¬ B v ∧ ∀ w, B w → ¬ A w → w < v

/-- `x` is preferred to `y` (the side of `x` reaches farther, read lexicographically from the
farthest distance on). -/
def Prefer (S : Multiset P) (x y : P) : Prop := PreferP (InSide S x y) (InSide S y x)

/-- `x` and `y` are the only robot positions that are Weber points, and `x` is preferred. -/
def PairPt (S : Multiset P) (x y : P) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ IsWeber S x ∧ IsWeber S y ∧
    (∀ z ∈ S, IsWeber S z → z = x ∨ z = y) ∧ Prefer S x y

open Classical in
/-- **The gathering rule**: go to the Weber point when it is unique; otherwise (collinear
configurations whose two middle robots are Weber points) the preferred middle robot moves onto
the other one, and every other robot stays. -/
noncomputable def gatherRule : GlobalRule := fun _ S x =>
  if h : ∃ g, ∀ y, IsWeber S y ↔ y = g then Classical.choose h
  else if h2 : ∃ y, PairPt S x y then Classical.choose h2 else x

/-- If `h` says that `g` is the unique Weber point of `S` (every `y` is a Weber point of `S` exactly when `y = g`), then `gatherRule` sends every robot position `x` to `g`, whatever the pattern `F` is. -/
theorem gatherRule_of_unique {F S : Multiset P} {g : P} (h : ∀ y, IsWeber S y ↔ y = g) (x : P) :
    gatherRule F S x = g := by
  have hex : ∃ g, ∀ y, IsWeber S y ↔ y = g := ⟨g, h⟩
  simp only [gatherRule]
  rw [dite_eq_left hex]
  exact ((Classical.choose_spec hex g).1 ((h g).2 rfl)).symm

/-- If `hu` says that `S` has no unique Weber point and `hp` says `x` and `y` form a preferred pair (`PairPt S x y`), then `gatherRule` sends the robot at `x` to `y`, whatever the pattern `F` is. -/
theorem gatherRule_of_pair {F S : Multiset P} {x y : P}
    (hu : ¬ ∃ g, ∀ y, IsWeber S y ↔ y = g) (hp : PairPt S x y) : gatherRule F S x = y := by
  have hex : ∃ y, PairPt S x y := ⟨y, hp⟩
  simp only [gatherRule]
  rw [dite_eq_right hu, dite_eq_left hex]
  have h2 := Classical.choose_spec hex
  rcases hp.2.2.2.2.2.1 _ h2.2.1 h2.2.2.2.2.1 with h | h
  · exact absurd h.symm h2.2.2.1
  · exact h

/-- If `hu` says that `S` has no unique Weber point and `hp` says that `x` has no partner `y` with `PairPt S x y`, then `gatherRule` leaves the robot at `x` in place, whatever the pattern `F` is. -/
theorem gatherRule_self {F S : Multiset P} {x : P}
    (hu : ¬ ∃ g, ∀ y, IsWeber S y ↔ y = g) (hp : ¬ ∃ y, PairPt S x y) : gatherRule F S x = x := by
  simp only [gatherRule]
  rw [dite_eq_right hu, dite_eq_right hp]

/-! ## Equivariance -/

/-- A similarity `σ` (given by `hσ : Specs.IsSimilarity σ`) is surjective: every point of `P` is the image of some point under `σ`. -/
theorem sim_surjective {σ : P → P} (hσ : Specs.IsSimilarity σ) : Function.Surjective σ := by
  obtain ⟨r, hr, hd⟩ := hσ
  have hiso : Isometry (fun x => r⁻¹ • σ x) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  let E := (hiso.affineIsometryOfStrictConvexSpace).toAffineIsometryEquiv rfl
  intro y
  obtain ⟨x, hx⟩ := E.surjective (r⁻¹ • y)
  refine ⟨x, ?_⟩
  have h : r⁻¹ • σ x = r⁻¹ • y := hx
  exact smul_right_injective P (inv_ne_zero hr.ne') h

/-- A similarity `σ` (given by `hσ : Specs.IsSimilarity σ`) is injective: if `σ x = σ y`, then `x = y`. -/
theorem sim_injective {σ : P → P} (hσ : Specs.IsSimilarity σ) : Function.Injective σ := by
  obtain ⟨r, hr, hd⟩ := hσ
  intro x y h
  have h1 := hd x y
  rw [h, dist_self] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact absurd h2 hr.ne'
  · exact dist_eq_zero.1 h2

/-- Under the distance-scaling hypothesis `hd`, which says `dist (σ x) (σ y) = r * dist x y` for all `x` and `y`, the Weber cost of `σ y` for the image multiset `S.map σ` is `r` times the Weber cost of `y` for `S`. -/
theorem wcost_map {σ : P → P} {r : ℝ} (hd : ∀ x y, dist (σ x) (σ y) = r * dist x y)
    (S : Multiset P) (y : P) : wcost (S.map σ) (σ y) = r * wcost S y := by
  simp only [wcost, Multiset.map_map, Function.comp_def, hd, Multiset.sum_map_mul_left]

/-- For a similarity `σ` (given by `hσ`), `σ y` is a Weber point of the image multiset `S.map σ` exactly when `y` is a Weber point of `S`. -/
theorem isWeber_map {σ : P → P} (hσ : Specs.IsSimilarity σ) (S : Multiset P) (y : P) :
    IsWeber (S.map σ) (σ y) ↔ IsWeber S y := by
  obtain ⟨r, hr, hd⟩ := id hσ
  constructor
  · intro h z
    have h1 := h (σ z)
    rw [wcost_map hd, wcost_map hd] at h1
    exact le_of_mul_le_mul_left h1 hr
  · intro h z
    obtain ⟨z, rfl⟩ := sim_surjective hσ z
    rw [wcost_map hd, wcost_map hd]
    exact mul_le_mul_of_nonneg_left (h z) hr.le

/-- For a similarity `σ` (given by `hσ`), with positive scale `r` (`hr`) and distance-scaling hypothesis `hd`, the scaled value `r * v` is an `InSide` distance from `σ x` to `σ y` in `S.map σ` exactly when `v` is an `InSide` distance from `x` to `y` in `S`. -/
theorem inSide_map {σ : P → P} (hσ : Specs.IsSimilarity σ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y, dist (σ x) (σ y) = r * dist x y) (S : Multiset P) (x y : P) (v : ℝ) :
    InSide (S.map σ) (σ x) (σ y) (r * v) ↔ InSide S x y v := by
  have hinj := sim_injective hσ
  constructor
  · rintro ⟨z', hz', hne, hlt, heq⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hz'
    refine ⟨z, hz, fun h => hne (h ▸ rfl), ?_, ?_⟩
    · rw [hd, hd] at hlt; exact lt_of_mul_lt_mul_left hlt hr.le
    · rw [hd] at heq; exact mul_left_cancel₀ hr.ne' heq
  · rintro ⟨z, hz, hne, hlt, heq⟩
    refine ⟨σ z, Multiset.mem_map_of_mem σ hz, fun h => hne (hinj h), ?_, ?_⟩
    · rw [hd, hd]; exact mul_lt_mul_of_pos_left hlt hr
    · rw [hd, heq]

/-- For positive `r` (`hr`), if `A'` and `B'` are the predicates `A` and `B` rescaled by `r` in the sense of `hA` and `hB` (`A' (r * v) ↔ A v` and `B' (r * v) ↔ B v` for all `v`), then `PreferP A' B'` holds exactly when `PreferP A B` holds. -/
theorem preferP_scale {A B A' B' : ℝ → Prop} {r : ℝ} (hr : 0 < r)
    (hA : ∀ v, A' (r * v) ↔ A v) (hB : ∀ v, B' (r * v) ↔ B v) :
    PreferP A' B' ↔ PreferP A B := by
  have key : ∀ (C C' : ℝ → Prop), (∀ v, C' (r * v) ↔ C v) → ∀ w, C' w ↔ C (w / r) := by
    intro C C' h w
    have hw : r * (w / r) = w := by field_simp
    rw [← h, hw]
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨v / r, (key A A' hA v).1 h1, fun h => h2 ((key B B' hB v).2 h), fun w hw1 hw2 => ?_⟩
    have h4 := h3 (r * w) ((hB w).2 hw1) (fun h => hw2 ((hA w).1 h))
    rw [lt_div_iff₀ hr]; linarith [mul_comm r w]
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨r * v, (hA v).2 h1, fun h => h2 ((hB v).1 h), fun w hw1 hw2 => ?_⟩
    have h4 := h3 (w / r) ((key B B' hB w).1 hw1) (fun h => hw2 ((key A A' hA w).2 h))
    rw [div_lt_iff₀ hr] at h4; linarith [mul_comm r v]

/-- For a similarity `σ` (given by `hσ`), `σ x` and `σ y` form a preferred pair (`PairPt`) in `S.map σ` exactly when `x` and `y` form a preferred pair in `S`. -/
theorem pairPt_map {σ : P → P} (hσ : Specs.IsSimilarity σ) (S : Multiset P) (x y : P) :
    PairPt (S.map σ) (σ x) (σ y) ↔ PairPt S x y := by
  obtain ⟨r, hr, hd⟩ := id hσ
  have hinj := sim_injective hσ
  have hpref : Prefer (S.map σ) (σ x) (σ y) ↔ Prefer S x y :=
    preferP_scale hr (inSide_map hσ hr hd S x y) (inSide_map hσ hr hd S y x)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨(Multiset.mem_map_of_injective hinj).1 h1, (Multiset.mem_map_of_injective hinj).1 h2,
      fun h => h3 (h ▸ rfl), (isWeber_map hσ S x).1 h4, (isWeber_map hσ S y).1 h5,
      fun z hz hw => ?_, hpref.1 h7⟩
    rcases h6 (σ z) (Multiset.mem_map_of_mem σ hz) ((isWeber_map hσ S z).2 hw) with h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj h)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨Multiset.mem_map_of_mem σ h1, Multiset.mem_map_of_mem σ h2,
      fun h => h3 (hinj h), (isWeber_map hσ S x).2 h4, (isWeber_map hσ S y).2 h5,
      fun z' hz' hw => ?_, hpref.2 h7⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hz'
    rcases h6 z hz ((isWeber_map hσ S z).1 hw) with h | h
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (h ▸ rfl)

/-- **The gathering rule commutes with every similarity**, reflections included. -/
theorem gatherRule_equivariant : IsSimEquivariant gatherRule := by
  intro σ hσ F S x
  have hsurj := sim_surjective hσ
  have hinj := sim_injective hσ
  by_cases hu : ∃ g, ∀ y, IsWeber S y ↔ y = g
  · obtain ⟨g, hg⟩ := hu
    rw [gatherRule_of_unique (F := F) hg x]
    apply gatherRule_of_unique
    intro y'
    obtain ⟨y, rfl⟩ := hsurj y'
    rw [isWeber_map hσ, hg, hinj.eq_iff]
  · have hu' : ¬ ∃ g, ∀ y, IsWeber (S.map σ) y ↔ y = g := by
      rintro ⟨g', hg'⟩
      obtain ⟨g, rfl⟩ := hsurj g'
      exact hu ⟨g, fun y => by rw [← isWeber_map hσ, hg', hinj.eq_iff]⟩
    by_cases hp : ∃ y, PairPt S x y
    · obtain ⟨y, hy⟩ := hp
      rw [gatherRule_of_pair hu hy, gatherRule_of_pair hu' ((pairPt_map hσ S x y).2 hy)]
    · rw [gatherRule_self hu hp, gatherRule_self hu']
      rintro ⟨y', hy'⟩
      obtain ⟨y, rfl⟩ := hsurj y'
      exact hp ⟨y, (pairPt_map hσ S x y).1 hy'⟩

/-! ## Weber points of configurations -/

/-- The Weber cost of `z` for the snapshot `strongSnapshot c` of the configuration `c` is the sum over all robots `i` of the distances `dist (c i) z`. -/
theorem wcost_snap {k : ℕ} (c : Config k) (z : P) :
    wcost (strongSnapshot c) z = ∑ i, dist (c i) z := by
  simp only [wcost, strongSnapshot, Multiset.map_map, Function.comp_def]
  rfl

/-- Moving robots straight towards the unique Weber point keeps it the unique Weber point. -/
theorem weber_keep {k : ℕ} {c c' : Config k} {g : P}
    (hg : ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) (hseg : ∀ i, c' i ∈ segment ℝ (c i) g) :
    ∀ y, IsWeber (strongSnapshot c') y ↔ y = g := by
  have hd : ∀ i, dist (c i) (c' i) + dist (c' i) g = dist (c i) g := fun i =>
    (mem_segment_iff_wbtw.1 (hseg i)).dist_add_dist
  have hgW : IsWeber (strongSnapshot c) g := (hg g).2 rfl
  simp only [IsWeber, wcost_snap] at hg hgW ⊢
  have htri : ∀ z, ∑ i, dist (c i) z ≤ ∑ i, dist (c' i) z + ∑ i, dist (c i) (c' i) := by
    intro z
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [dist_triangle (c i) (c' i) z, dist_comm (c i) (c' i)]
  have hgeq : ∑ i, dist (c' i) g + ∑ i, dist (c i) (c' i) = ∑ i, dist (c i) g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by linarith [hd i]
  intro y
  constructor
  · intro hy
    apply (hg y).1
    intro z
    linarith [htri y, hy g, hgW z]
  · rintro rfl z
    linarith [htri z, hgW z]

/-- In a constant configuration with all `k > 0` robots at `g` (`hk`), `g` is the unique Weber point: every `y` is a Weber point of its snapshot exactly when `y = g`. -/
theorem weber_const {k : ℕ} (hk : 0 < k) (g : P) :
    ∀ y, IsWeber (strongSnapshot (fun _ : Fin k => g)) y ↔ y = g := by
  intro y
  simp only [IsWeber, wcost_snap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  constructor
  · intro h
    have h1 := h g
    rw [dist_self, mul_zero] at h1
    have h2 : dist g y ≤ 0 := by nlinarith [dist_nonneg (x := g) (y := y)]
    exact (dist_le_zero.1 h2).symm
  · rintro rfl z
    rw [dist_self, mul_zero]
    exact mul_nonneg hk'.le dist_nonneg

theorem similar_const {k : ℕ} (g p : P) :
    Specs.SimilarTo (fun _ : Fin k => g) (Multiset.replicate k p) := by
  refine ⟨fun x => x - p + g, ⟨1, one_pos, fun x y => ?_⟩, ?_⟩
  · rw [one_mul, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  · simp [strongSnapshot, Multiset.map_replicate]

theorem weber_exists {k : ℕ} (hk : 0 < k) (c : Config k) : ∃ y, IsWeber (strongSnapshot c) y := by
  simp only [IsWeber, wcost_snap]
  set x0 := c ⟨0, hk⟩
  set f : P → ℝ := fun z => ∑ i, dist (c i) z with hfdef
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.dist continuous_id
  have hmem : x0 ∈ Metric.closedBall x0 (f x0) :=
    Metric.mem_closedBall_self (Finset.sum_nonneg fun i _ => dist_nonneg)
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall x0 (f x0)).exists_isMinOn (Set.nonempty_of_mem hmem) hf.continuousOn
  rw [isMinOn_iff] at hy
  refine ⟨y, fun z => ?_⟩
  show f y ≤ f z
  by_cases hz : z ∈ Metric.closedBall x0 (f x0)
  · exact hy z hz
  · have h1 : f x0 < dist z x0 := by
      rw [Metric.mem_closedBall, not_le] at hz; exact hz
    have h2 : dist x0 z ≤ f z :=
      Finset.single_le_sum (f := fun i => dist (c i) z) (fun i _ => dist_nonneg)
        (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have h3 := hy x0 hmem
    rw [dist_comm] at h1
    linarith

theorem weber_unique_of_not_collinear {k : ℕ} (c : Config k)
    (hnc : ¬ Collinear ℝ (Set.range c)) {y1 y2 : P}
    (h1 : IsWeber (strongSnapshot c) y1) (h2 : IsWeber (strongSnapshot c) y2) : y1 = y2 := by
  by_contra hne
  apply hnc
  simp only [IsWeber, wcost_snap] at h1 h2
  set m : P := (2:ℝ)⁻¹ • (y1 + y2) with hm
  have hrel : ∀ i, c i - m = (2:ℝ)⁻¹ • ((c i - y1) + (c i - y2)) := by
    intro i; rw [hm]; module
  have hle : ∀ i, dist (c i) m ≤ (2:ℝ)⁻¹ * (dist (c i) y1 + dist (c i) y2) := by
    intro i
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hrel, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have hsr : ∀ i, SameRay ℝ (c i - y1) (c i - y2) := by
    intro i
    by_contra hns
    have hlt : dist (c i) m < (2:ℝ)⁻¹ * (dist (c i) y1 + dist (c i) y2) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hrel, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      exact mul_lt_mul_of_pos_left (norm_add_lt_of_not_sameRay hns) (by norm_num)
    have hsum : ∑ j, dist (c j) m < ∑ j, (2:ℝ)⁻¹ * (dist (c j) y1 + dist (c j) y2) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have := h1 m
    have := h1 y2
    have := h2 y1
    linarith
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨y1, y2 - y1, ?_⟩
  rintro _ ⟨i, rfl⟩
  rcases hsr i with h | h | ⟨r1, r2, hr1, hr2, h⟩
  · exact ⟨0, by rw [zero_smul, vadd_eq_add, zero_add]; exact sub_eq_zero.1 h⟩
  · exact ⟨1, by rw [one_smul, vadd_eq_add, sub_add_cancel]; exact sub_eq_zero.1 h⟩
  · have hr : r1 - r2 ≠ 0 := by
      intro h0
      have h12 : r1 = r2 := by linarith
      subst h12
      apply hne
      have h3 := smul_right_injective P hr1.ne' h
      exact (sub_right_inj.1 h3)
    refine ⟨-r2 / (r1 - r2), ?_⟩
    rw [vadd_eq_add]
    have e1 : (r1 - r2) • c i = r1 • y1 - r2 • y2 := by
      rw [smul_sub, smul_sub] at h
      rw [sub_smul]
      exact sub_eq_sub_iff_sub_eq_sub.1 h
    have hmul : (r1 - r2) * (-r2 / (r1 - r2)) = -r2 := by field_simp
    have e2 : (r1 - r2) • ((-r2 / (r1 - r2)) • (y2 - y1) + y1) = r1 • y1 - r2 • y2 := by
      rw [smul_add, smul_smul, hmul]
      module
    exact smul_right_injective P hr (e1.trans e2.symm)

/-! ## Collinear configurations -/

theorem term_bound {e x y z : P} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) (hxy : y - x = t • e) :
    inner ℝ e (z - y) ≤ dist x z - dist x y := by
  have h1 : inner ℝ e (z - x) ≤ dist x z := by
    rw [dist_comm, dist_eq_norm]
    have h0 := real_inner_le_norm e (z - x)
    rw [he, one_mul] at h0
    exact h0
  have h2 : dist x y = t := by
    rw [dist_comm, dist_eq_norm, hxy, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  have h3 : z - x = (z - y) + t • e := by rw [← hxy]; abel
  rw [h3, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he] at h1
  rw [h2]
  simp only [one_pow, mul_one] at h1
  linarith

theorem dist_param {e p₀ : P} (he : ‖e‖ = 1) (a b : ℝ) :
    dist (a • e + p₀) (b • e + p₀) = |a - b| := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

theorem inner_param {e p₀ : P} (he : ‖e‖ = 1) (a b : ℝ) :
    inner ℝ e ((a • e + p₀) - (b • e + p₀)) = a - b := by
  rw [add_sub_add_right_eq_sub, ← sub_smul, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem abs_inner_le_dist {e y z : P} (he : ‖e‖ = 1) : |inner ℝ e (z - y)| ≤ dist y z := by
  have h := abs_real_inner_le_norm e (z - y)
  rwa [he, one_mul, ← dist_eq_norm, dist_comm] at h

/-- **The Weber cost about a robot of a collinear configuration**: robots on each side
contribute the projection of the displacement, robots at the centre its length. -/
theorem center_bound {k : ℕ} {e p₀ : P} (he : ‖e‖ = 1) (s : Fin k → ℝ) (v : ℝ) (z : P) :
    ((Finset.univ.filter fun j => s j < v).card : ℝ) * inner ℝ e (z - (v • e + p₀))
      - ((Finset.univ.filter fun j => v < s j).card : ℝ) * inner ℝ e (z - (v • e + p₀))
      + ((Finset.univ.filter fun j => s j = v).card : ℝ) * dist (v • e + p₀) z
      ≤ ∑ j, dist (s j • e + p₀) z - ∑ j, dist (s j • e + p₀) (v • e + p₀) := by
  set w := inner ℝ e (z - (v • e + p₀)) with hw
  set y := v • e + p₀ with hy
  have hterm : ∀ j, (if s j < v then w else 0) + (if v < s j then -w else 0) +
      (if s j = v then dist y z else 0) ≤ dist (s j • e + p₀) z - dist (s j • e + p₀) y := by
    intro j
    rcases lt_trichotomy (s j) v with h | h | h
    · have hne : ¬ v < s j := not_lt.2 h.le
      simp only [h, hne, h.ne, ite_true, ite_false, add_zero]
      exact term_bound he (sub_nonneg.2 h.le) (by rw [add_sub_add_right_eq_sub, sub_smul])
    · simp only [h, lt_irrefl, ite_true, ite_false, zero_add]
      rw [← hy, dist_self, sub_zero]
    · have hne : ¬ s j < v := not_lt.2 h.le
      simp only [h, hne, h.ne', ite_true, ite_false, zero_add, add_zero]
      have hb := term_bound (e := -e) (x := s j • e + p₀) (y := y) (z := z) (by rw [norm_neg, he])
        (sub_nonneg.2 h.le) (by rw [add_sub_add_right_eq_sub, smul_neg, ← neg_smul, ← sub_smul]; congr 1; ring)
      rw [inner_neg_left] at hb
      exact hb
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_ite, Finset.sum_ite] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- A robot of a collinear configuration with as many robots on each side is the **unique Weber
point**. -/
theorem unique_of_balanced {k : ℕ} {e p₀ : P} (he : ‖e‖ = 1) (s : Fin k → ℝ) (i0 : Fin k)
    (hbal : (Finset.univ.filter fun j => s j < s i0).card =
      (Finset.univ.filter fun j => s i0 < s j).card) :
    ∀ y, IsWeber (strongSnapshot fun j => s j • e + p₀) y ↔ y = s i0 • e + p₀ := by
  have hb : ∀ z, dist (s i0 • e + p₀) z ≤
      ∑ j, dist (s j • e + p₀) z - ∑ j, dist (s j • e + p₀) (s i0 • e + p₀) := by
    intro z
    have h := center_bound (p₀ := p₀) he s (s i0) z
    rw [hbal] at h
    have hN : (1:ℝ) ≤ ((Finset.univ.filter fun j => s j = s i0).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨i0, by simp⟩
    nlinarith [dist_nonneg (x := s i0 • e + p₀) (y := z)]
  intro y
  simp only [IsWeber, wcost_snap]
  constructor
  · intro h
    have h1 := h (s i0 • e + p₀)
    have h2 := hb y
    exact (dist_le_zero.1 (by linarith)).symm
  · rintro rfl z
    linarith [hb z, dist_nonneg (x := s i0 • e + p₀) (y := z)]

/-- The distances from the left middle robot to the robots on its side. -/
def LeftD {k : ℕ} (s : Fin k → ℝ) (ia : Fin k) (v : ℝ) : Prop := ∃ j, s j < s ia ∧ s ia - s j = v

/-- The distances from the right middle robot to the robots on its side. -/
def RightD {k : ℕ} (s : Fin k → ℝ) (ib : Fin k) (v : ℝ) : Prop := ∃ j, s ib < s j ∧ s j - s ib = v

/-- **The fallback phase**: a collinear configuration (unit direction `e`, abscissae `s`) whose two
middle robots `ia`, `ib` are adjacent with as many robots outside each, `ia` preferred. -/
def IsG2 {k : ℕ} (c : Config k) (e p₀ : P) (s : Fin k → ℝ) (ia ib : Fin k) : Prop :=
  ‖e‖ = 1 ∧ (∀ j, c j = s j • e + p₀) ∧ Function.Injective s ∧ s ia < s ib ∧
    (∀ j, ¬ (s ia < s j ∧ s j < s ib)) ∧
    (Finset.univ.filter fun j => s j < s ia).card = (Finset.univ.filter fun j => s ib < s j).card ∧
    PreferP (LeftD s ia) (RightD s ib)

theorem preferP_antisymm {A B : ℝ → Prop} (h1 : PreferP A B) (h2 : PreferP B A) : False := by
  obtain ⟨v1, a1, nb1, l1⟩ := h1
  obtain ⟨v2, b2, na2, l2⟩ := h2
  exact lt_asymm (l1 v2 b2 na2) (l2 v1 a1 nb1)

theorem inSide_char {k : ℕ} {c : Config k} {e p₀ : P} {s : Fin k → ℝ} {ia ib : Fin k}
    (he : ‖e‖ = 1) (hc : ∀ j, c j = s j • e + p₀) (hab : s ia < s ib)
    (hbtw : ∀ j, ¬ (s ia < s j ∧ s j < s ib)) (v : ℝ) :
    (InSide (strongSnapshot c) (c ia) (c ib) v ↔ LeftD s ia v) ∧
      (InSide (strongSnapshot c) (c ib) (c ia) v ↔ RightD s ib v) := by
  have hd : ∀ i j, dist (c i) (c j) = |s i - s j| := fun i j => by rw [hc, hc, dist_param he]
  have hmem : ∀ z, z ∈ strongSnapshot c ↔ ∃ j, c j = z := fun z => by simp [strongSnapshot]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hne, hlt, heq⟩
    obtain ⟨j, rfl⟩ := (hmem z).1 hz
    rw [hd, hd] at hlt
    rw [hd] at heq
    have hj : s j ≠ s ia := fun h => hne (by rw [hc, hc, h])
    have hlt' : s j < s ia := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact h
      · have h2 : s ib ≤ s j := not_lt.1 fun h' => hbtw j ⟨h, h'⟩
        rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hlt
        linarith
    refine ⟨j, hlt', ?_⟩
    rw [← heq, abs_of_pos (by linarith)]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨c j, (hmem _).2 ⟨j, rfl⟩, fun h => ?_, ?_, ?_⟩
    · have h2 := hd j ia
      rw [h, dist_self] at h2
      have : |s j - s ia| ≠ 0 := abs_ne_zero.2 (by linarith)
      exact this h2.symm
    · rw [hd, hd, abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [hd, abs_of_pos (by linarith)]
  · rintro ⟨z, hz, hne, hlt, heq⟩
    obtain ⟨j, rfl⟩ := (hmem z).1 hz
    rw [hd, hd] at hlt
    rw [hd] at heq
    have hj : s j ≠ s ib := fun h => hne (by rw [hc, hc, h])
    have hlt' : s ib < s j := by
      rcases lt_or_gt_of_ne hj with h | h
      · have h2 : s j ≤ s ia := not_lt.1 fun h' => hbtw j ⟨h', h⟩
        rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hlt
        linarith
      · exact h
    refine ⟨j, hlt', ?_⟩
    rw [← heq, abs_of_neg (by linarith)]
    ring
  · rintro ⟨j, hj, rfl⟩
    refine ⟨c j, (hmem _).2 ⟨j, rfl⟩, fun h => ?_, ?_, ?_⟩
    · have h2 := hd j ib
      rw [h, dist_self] at h2
      have : |s j - s ib| ≠ 0 := abs_ne_zero.2 (by linarith)
      exact this h2.symm
    · rw [hd, hd, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [hd, abs_of_neg (by linarith)]
      ring

/-- In the fallback phase exactly the two middle robots are Weber points. -/
theorem g2_weber {k : ℕ} {c : Config k} {e p₀ : P} {s : Fin k → ℝ} {ia ib : Fin k}
    (he : ‖e‖ = 1) (hc : ∀ j, c j = s j • e + p₀) (hs : Function.Injective s) (hab : s ia < s ib)
    (hbtw : ∀ j, ¬ (s ia < s j ∧ s j < s ib))
    (hcnt : (Finset.univ.filter fun j => s j < s ia).card =
      (Finset.univ.filter fun j => s ib < s j).card) :
    IsWeber (strongSnapshot c) (c ia) ∧ IsWeber (strongSnapshot c) (c ib) ∧
      ∀ j, j ≠ ia → j ≠ ib → ¬ IsWeber (strongSnapshot c) (c j) := by
  obtain rfl : c = fun j => s j • e + p₀ := funext hc
  have hL : (Finset.univ.filter fun j => s j < s ib) =
      insert ia (Finset.univ.filter fun j => s j < s ia) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases h1 : s j < s ia
      · exact Or.inr h1
      · rcases (not_lt.1 h1).lt_or_eq with h2 | h2
        · exact absurd ⟨h2, h⟩ (hbtw j)
        · exact Or.inl (hs h2.symm)
    · rintro (rfl | h)
      · exact hab
      · exact h.trans hab
  have hR : (Finset.univ.filter fun j => s ia < s j) =
      insert ib (Finset.univ.filter fun j => s ib < s j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases h1 : s ib < s j
      · exact Or.inr h1
      · rcases (not_lt.1 h1).lt_or_eq with h2 | h2
        · exact absurd ⟨h, h2⟩ (hbtw j)
        · exact Or.inl (hs h2)
    · rintro (rfl | h)
      · exact hab
      · exact hab.trans h
  have hcL : ((Finset.univ.filter fun j => s j < s ib).card : ℝ) =
      ((Finset.univ.filter fun j => s ib < s j).card : ℝ) + 1 := by
    rw [hL, Finset.card_insert_of_notMem (by simp), hcnt]; push_cast; ring
  have hcR : ((Finset.univ.filter fun j => s ia < s j).card : ℝ) =
      ((Finset.univ.filter fun j => s j < s ia).card : ℝ) + 1 := by
    rw [hR, Finset.card_insert_of_notMem (by simp), hcnt]; push_cast; ring
  have hN : ∀ i0 : Fin k, (1:ℝ) ≤ ((Finset.univ.filter fun j => s j = s i0).card : ℝ) := fun i0 => by
    exact_mod_cast Finset.card_pos.2 ⟨i0, by simp⟩
  -- the bound about `ib`
  have hbB : ∀ z, inner ℝ e (z - (s ib • e + p₀)) + dist (s ib • e + p₀) z ≤
      ∑ j, dist (s j • e + p₀) z - ∑ j, dist (s j • e + p₀) (s ib • e + p₀) := by
    intro z
    have h := center_bound (p₀ := p₀) he s (s ib) z
    rw [hcL] at h
    nlinarith [hN ib, dist_nonneg (x := s ib • e + p₀) (y := z)]
  have hbA : ∀ z, - inner ℝ e (z - (s ia • e + p₀)) + dist (s ia • e + p₀) z ≤
      ∑ j, dist (s j • e + p₀) z - ∑ j, dist (s j • e + p₀) (s ia • e + p₀) := by
    intro z
    have h := center_bound (p₀ := p₀) he s (s ia) z
    rw [hcR] at h
    nlinarith [hN ia, dist_nonneg (x := s ia • e + p₀) (y := z)]
  simp only [IsWeber, wcost_snap]
  refine ⟨fun z => ?_, fun z => ?_, fun j hja hjb hW => ?_⟩
  · have h1 := hbA z
    have h2 := abs_inner_le_dist (y := s ia • e + p₀) (z := z) he
    rw [abs_le] at h2
    linarith
  · have h1 := hbB z
    have h2 := abs_inner_le_dist (y := s ib • e + p₀) (z := z) he
    rw [abs_le] at h2
    linarith
  · have hj : s j < s ia ∨ s ib < s j := by
      rcases lt_trichotomy (s j) (s ia) with h | h | h
      · exact Or.inl h
      · exact absurd (hs h) hja
      · rcases lt_trichotomy (s j) (s ib) with h' | h' | h'
        · exact absurd ⟨h, h'⟩ (hbtw j)
        · exact absurd (hs h') hjb
        · exact Or.inr h'
    rcases hj with h | h
    · have h1 := hbA (s j • e + p₀)
      rw [inner_param he, dist_param he, abs_of_pos (by linarith)] at h1
      have h2 := hW (s ia • e + p₀)
      linarith
    · have h1 := hbB (s j • e + p₀)
      rw [inner_param he, dist_param he, abs_of_neg (by linarith)] at h1
      have h2 := hW (s ib • e + p₀)
      linarith

/-- **The targets in the fallback phase**: the preferred middle robot moves onto the other one,
every other robot stays. -/
theorem g2_targets {k : ℕ} {c : Config k} {e p₀ : P} {s : Fin k → ℝ} {ia ib : Fin k}
    (h : IsG2 c e p₀ s ia ib) (F : Multiset P) :
    (¬ ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) ∧
    gatherRule F (strongSnapshot c) (c ia) = c ib ∧
      ∀ j, j ≠ ia → gatherRule F (strongSnapshot c) (c j) = c j := by
  obtain ⟨he, hc, hs, hab, hbtw, hcnt, hpref⟩ := h
  obtain ⟨hWa, hWb, hnW⟩ := g2_weber he hc hs hab hbtw hcnt
  have hne : c ia ≠ c ib := by
    intro h
    rw [hc, hc] at h
    have h2 := congrArg (fun x => dist x (s ib • e + p₀)) h
    simp only [dist_param he, sub_self, abs_zero] at h2
    have : |s ia - s ib| ≠ 0 := abs_ne_zero.2 (by linarith)
    exact this h2
  have hmem : ∀ j, c j ∈ strongSnapshot c := fun j => by simp [strongSnapshot]
  have hu : ¬ ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g := by
    rintro ⟨g, hg⟩
    exact hne (((hg _).1 hWa).trans ((hg _).1 hWb).symm)
  have hchar := inSide_char he hc hab hbtw
  have hP : Prefer (strongSnapshot c) (c ia) (c ib) := by
    have e1 : InSide (strongSnapshot c) (c ia) (c ib) = LeftD s ia :=
      funext fun v => propext (hchar v).1
    have e2 : InSide (strongSnapshot c) (c ib) (c ia) = RightD s ib :=
      funext fun v => propext (hchar v).2
    unfold Prefer
    rw [e1, e2]
    exact hpref
  have hpair : PairPt (strongSnapshot c) (c ia) (c ib) := by
    refine ⟨hmem ia, hmem ib, hne, hWa, hWb, fun z hz hW => ?_, hP⟩
    obtain ⟨j, rfl⟩ : ∃ j, c j = z := by simpa [strongSnapshot] using hz
    by_cases hja : j = ia
    · exact Or.inl (by rw [hja])
    · by_cases hjb : j = ib
      · exact Or.inr (by rw [hjb])
      · exact absurd hW (hnW j hja hjb)
  refine ⟨hu, gatherRule_of_pair hu hpair, fun j hj => gatherRule_self hu ?_⟩
  rintro ⟨y, hy⟩
  have hjb : j = ib := by
    by_contra hjb
    exact hnW j hj hjb hy.2.2.2.1
  subst hjb
  have hya : y = c ia := by
    rcases hpair.2.2.2.2.2.1 y hy.2.1 hy.2.2.2.2.1 with h | h
    · exact h
    · exact absurd h.symm hy.2.2.1
  subst hya
  exact preferP_antisymm hP hy.2.2.2.2.2.2

theorem preferP_shift {A A' B : ℝ → Prop} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ v, A' v ↔ A (v - δ))
    (hmax : ∀ v, A v → ∃ M, A M ∧ ∀ u, A u → u ≤ M) (h : PreferP A B) : PreferP A' B := by
  obtain ⟨v, hav, hbv, hlt⟩ := h
  rcases hδ.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨v, (hA v).2 (by simpa using hav), hbv, fun w hw hnw =>
      hlt w hw (fun h => hnw ((hA w).2 (by simpa using h)))⟩
  · obtain ⟨M, hM, hMmax⟩ := hmax v hav
    have hB : ∀ w, B w → w ≤ M := fun w hw => by
      by_cases haw : A w
      · exact hMmax w haw
      · exact (hlt w hw haw).le.trans (hMmax v hav)
    refine ⟨M + δ, (hA _).2 (by simpa using hM), fun hb => by linarith [hB _ hb],
      fun w hw _ => by linarith [hB w hw]⟩

theorem leftD_max {k : ℕ} (s : Fin k → ℝ) (ia : Fin k) :
    ∀ v, LeftD s ia v → ∃ M, LeftD s ia M ∧ ∀ u, LeftD s ia u → u ≤ M := by
  intro v ⟨j, hj, _⟩
  set T := (Finset.univ.filter fun j => s j < s ia).image (fun j => s ia - s j)
  have hT : T.Nonempty := ⟨s ia - s j, Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩⟩
  refine ⟨T.max' hT, ?_, fun u ⟨l, hl, hlu⟩ => ?_⟩
  · obtain ⟨l, hl, hlM⟩ := Finset.mem_image.1 (T.max'_mem hT)
    exact ⟨l, by simpa using hl, hlM⟩
  · exact T.le_max' u (Finset.mem_image.2 ⟨l, by simp [hl], hlu⟩)

/-- **An intermediate configuration of the fallback batch is again in the fallback phase.** -/
theorem g2_step {k : ℕ} {c c' : Config k} {e p₀ : P} {s : Fin k → ℝ} {ia ib : Fin k}
    (h : IsG2 c e p₀ s ia ib) (F : Multiset P) (hI : BatchIntermediate gatherRule F c c') :
    (∀ j, j ≠ ia → c' j = c j) ∧ ∃ t, IsG2 c' e p₀ (Function.update s ia t) ia ib := by
  obtain ⟨-, hta, htj⟩ := g2_targets h F
  obtain ⟨he, hc, hs, hab, hbtw, hcnt, hpref⟩ := h
  have hia_ne : ib ≠ ia := fun h' => by rw [h'] at hab; exact lt_irrefl _ hab
  have hsame : ∀ j, j ≠ ia → c' j = c j := by
    intro j hj
    have h1 := hI.1 j
    rw [show batchTarget gatherRule F c j = c j from htj j hj, segment_same] at h1
    exact h1
  refine ⟨hsame, ?_⟩
  have hseg := hI.1 ia
  rw [show batchTarget gatherRule F c ia = c ib from hta, segment_eq_image] at hseg
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := hseg
  set t := (1 - θ) * s ia + θ * s ib with ht
  have hct : c' ia = t • e + p₀ := by
    rw [← hθ, hc, hc, ht]
    module
  have htne : t ≠ s ib := by
    intro h'
    obtain ⟨i, hi⟩ := hI.2
    by_cases hii : i = ia
    · subst hii
      apply hi
      rw [show batchTarget gatherRule F c i = c ib from hta, hct, h', hc]
    · apply hi
      rw [show batchTarget gatherRule F c i = c i from htj i hii, hsame i hii]
  have hta' : s ia ≤ t := by rw [ht]; nlinarith
  have htb : t < s ib := by
    have : t ≤ s ib := by rw [ht]; nlinarith
    exact lt_of_le_of_ne this htne
  set s' := Function.update s ia t with hs'
  have hs'a : s' ia = t := by simp [hs']
  have hs'j : ∀ j, j ≠ ia → s' j = s j := fun j hj => by simp [hs', hj]
  -- robots other than `ia` are outside `[s ia, s ib)`
  have hout : ∀ j, j ≠ ia → j ≠ ib → s j < s ia ∨ s ib < s j := by
    intro j hja hjb
    rcases lt_trichotomy (s j) (s ia) with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (hs h') hja
    · rcases lt_trichotomy (s j) (s ib) with h'' | h'' | h''
      · exact absurd ⟨h', h''⟩ (hbtw j)
      · exact absurd (hs h'') hjb
      · exact Or.inr h''
  have hlt_iff : ∀ j, s' j < t ↔ s j < s ia := by
    intro j
    by_cases hja : j = ia
    · rw [hja, hs'a]; simp
    · rw [hs'j j hja]
      by_cases hjb : j = ib
      · rw [hjb]; constructor <;> intro h' <;> linarith
      · rcases hout j hja hjb with h' | h'
        · exact ⟨fun _ => h', fun _ => by linarith⟩
        · constructor <;> intro h'' <;> linarith
  have hgt_iff : ∀ j, s ib < s' j ↔ s ib < s j := by
    intro j
    by_cases hja : j = ia
    · rw [hja, hs'a]; constructor <;> intro h' <;> linarith
    · rw [hs'j j hja]
  refine ⟨t, ?_⟩
  rw [← hs']
  refine ⟨he, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hja : j = ia
    · rw [hja, hs'a, hct]
    · rw [hs'j j hja, hsame j hja, hc]
  · intro i j hij
    by_cases hi : i = ia
    · by_cases hj : j = ia
      · rw [hi, hj]
      · rw [hi, hs'a, hs'j j hj] at hij
        exfalso
        by_cases hjb : j = ib
        · rw [hjb] at hij; exact htne hij
        · rcases hout j hj hjb with h' | h' <;> linarith
    · by_cases hj : j = ia
      · rw [hj, hs'a, hs'j i hi] at hij
        exfalso
        by_cases hib : i = ib
        · rw [hib] at hij; exact htne hij.symm
        · rcases hout i hi hib with h' | h' <;> linarith
      · rw [hs'j i hi, hs'j j hj] at hij
        exact hs hij
  · rw [hs'a, hs'j ib hia_ne]; exact htb
  · intro j ⟨h1, h2⟩
    rw [hs'a] at h1
    rw [hs'j ib hia_ne] at h2
    by_cases hja : j = ia
    · rw [hja, hs'a] at h1; exact lt_irrefl _ h1
    · rw [hs'j j hja] at h1 h2
      exact hbtw j ⟨by linarith, h2⟩
  · rw [hs'a, hs'j ib hia_ne]
    rw [Finset.filter_congr (fun j _ => hlt_iff j), Finset.filter_congr (fun j _ => hgt_iff j)]
    exact hcnt
  · have hL : ∀ v, LeftD s' ia v ↔ LeftD s ia (v - (t - s ia)) := by
      intro v
      unfold LeftD
      rw [hs'a]
      constructor
      · rintro ⟨j, hj, hjv⟩
        have hja : j ≠ ia := fun h' => by rw [h', hs'a] at hj; exact lt_irrefl _ hj
        rw [hs'j j hja] at hj hjv
        exact ⟨j, (hlt_iff j).1 (by rw [hs'j j hja]; exact hj), by linarith⟩
      · rintro ⟨j, hj, hjv⟩
        have hja : j ≠ ia := fun h' => by rw [h'] at hj; exact lt_irrefl _ hj
        exact ⟨j, by rw [hs'j j hja]; linarith, by rw [hs'j j hja]; linarith⟩
    have hR : RightD s' ib = RightD s ib := by
      funext v
      unfold RightD
      rw [hs'j ib hia_ne]
      apply propext
      constructor
      · rintro ⟨j, hj, hjv⟩
        have hja : j ≠ ia := fun h' => by rw [h', hs'a] at hj; linarith
        rw [hs'j j hja] at hj hjv
        exact ⟨j, hj, hjv⟩
      · rintro ⟨j, hj, hjv⟩
        have hja : j ≠ ia := fun h' => by rw [h'] at hj; linarith
        exact ⟨j, by rw [hs'j j hja]; exact hj, by rw [hs'j j hja]; exact hjv⟩
    rw [hR]
    exact preferP_shift (by linarith) hL (leftD_max s ia) hpref

/-- **The configuration after the fallback batch**: the two middle robots share a point, which is
the unique Weber point. -/
theorem g2_next {k : ℕ} {c : Config k} {e p₀ : P} {s : Fin k → ℝ} {ia ib : Fin k}
    (h : IsG2 c e p₀ s ia ib) (F : Multiset P) :
    ∀ y, IsWeber (strongSnapshot (batchTarget gatherRule F c)) y ↔ y = c ib := by
  obtain ⟨-, hta, htj⟩ := g2_targets h F
  obtain ⟨he, hc, hs, hab, hbtw, hcnt, -⟩ := h
  have hia_ne : ib ≠ ia := fun h' => by rw [h'] at hab; exact lt_irrefl _ hab
  set s' := Function.update s ia (s ib) with hs'
  have hs'a : s' ia = s ib := by simp [hs']
  have hs'j : ∀ j, j ≠ ia → s' j = s j := fun j hj => by simp [hs', hj]
  have hbt : batchTarget gatherRule F c = fun j => s' j • e + p₀ := by
    funext j
    show gatherRule F (strongSnapshot c) (c j) = _
    by_cases hja : j = ia
    · rw [hja, hta, hs'a, hc]
    · rw [htj j hja, hs'j j hja, hc]
  have hout : ∀ j, j ≠ ia → j ≠ ib → s j < s ia ∨ s ib < s j := by
    intro j hja hjb
    rcases lt_trichotomy (s j) (s ia) with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (hs h') hja
    · rcases lt_trichotomy (s j) (s ib) with h'' | h'' | h''
      · exact absurd ⟨h', h''⟩ (hbtw j)
      · exact absurd (hs h'') hjb
      · exact Or.inr h''
  have hbal : (Finset.univ.filter fun j => s' j < s' ib).card =
      (Finset.univ.filter fun j => s' ib < s' j).card := by
    rw [hs'j ib hia_ne]
    have h1 : (Finset.univ.filter fun j => s' j < s ib) =
        (Finset.univ.filter fun j => s j < s ia) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hja : j = ia
      · rw [hja, hs'a]; simp
      · rw [hs'j j hja]
        by_cases hjb : j = ib
        · rw [hjb]; constructor <;> intro h' <;> linarith
        · rcases hout j hja hjb with h' | h'
          · exact ⟨fun _ => h', fun _ => by linarith⟩
          · constructor <;> intro h'' <;> linarith
    have h2 : (Finset.univ.filter fun j => s ib < s' j) =
        (Finset.univ.filter fun j => s ib < s j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hja : j = ia
      · rw [hja, hs'a]; constructor <;> intro h' <;> linarith
      · rw [hs'j j hja]
    rw [h1, h2, hcnt]
  rw [hbt]
  have := unique_of_balanced (p₀ := p₀) he s' ib hbal
  rw [hs'j ib hia_ne, ← hc] at this
  exact this

/-! ## The certificate -/

/-- The **good configurations**: a unique Weber point, or the fallback phase. -/
def GGood {k : ℕ} (c : Config k) : Prop :=
  (∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) ∨ ∃ e p₀ s ia ib, IsG2 c e p₀ s ia ib

open Classical in
/-- The **measure**: the number of robots away from the unique Weber point, `k` otherwise. -/
noncomputable def gMeasure {k : ℕ} (c : Config k) : ℕ :=
  if h : ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g then
    (Finset.univ.filter fun i => c i ≠ Classical.choose h).card
  else k

theorem gMeasure_pos {k : ℕ} {c : Config k} {g : P}
    (hg : ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) (i : Fin k) (hi : c i ≠ g) :
    0 < gMeasure c := by
  have hex : ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g := ⟨g, hg⟩
  have hch : g = Classical.choose hex := (Classical.choose_spec hex g).1 ((hg g).2 rfl)
  unfold gMeasure
  rw [dite_eq_left hex]
  apply Finset.card_pos.2
  refine ⟨i, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hch]
  exact hi

theorem gMeasure_lt {k : ℕ} {c : Config k} {g : P}
    (hg : ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) (i : Fin k) (hi : c i = g) :
    gMeasure c < k := by
  have hex : ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g := ⟨g, hg⟩
  have hch : g = Classical.choose hex := (Classical.choose_spec hex g).1 ((hg g).2 rfl)
  unfold gMeasure
  rw [dite_eq_left hex]
  calc _ < (Finset.univ : Finset (Fin k)).card := by
        apply Finset.card_lt_card
        apply Finset.filter_ssubset.2
        refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [← hch]
        exact fun h => h hi
    _ = k := by simp

theorem gMeasure_const {k : ℕ} (hk : 0 < k) (g : P) : gMeasure (fun _ : Fin k => g) = 0 := by
  have hex : ∃ g', ∀ y, IsWeber (strongSnapshot (fun _ : Fin k => g)) y ↔ y = g' :=
    ⟨g, weber_const hk g⟩
  have hch : g = Classical.choose hex :=
    (Classical.choose_spec hex g).1 ((weber_const hk g g).2 rfl)
  unfold gMeasure
  rw [dite_eq_left hex]
  apply Finset.card_eq_zero.2
  apply Finset.filter_eq_empty_iff.2
  intro i _
  rw [← hch]
  exact fun h => h rfl

theorem gMeasure_of_not {k : ℕ} {c : Config k}
    (hu : ¬ ∃ g, ∀ y, IsWeber (strongSnapshot c) y ↔ y = g) : gMeasure c = k := by
  unfold gMeasure
  rw [dite_eq_right hu]

theorem preferP_total {A B : ℝ → Prop} (T : Finset ℝ) (hA : ∀ v, A v → v ∈ T)
    (hB : ∀ v, B v → v ∈ T) (hne : ¬ ∀ v, A v ↔ B v) : PreferP A B ∨ PreferP B A := by
  classical
  set D := T.filter fun v => (A v ∧ ¬ B v) ∨ (B v ∧ ¬ A v)
  have hD : D.Nonempty := by
    by_contra hD
    apply hne
    intro v
    rw [Finset.not_nonempty_iff_eq_empty] at hD
    constructor
    · intro ha
      by_contra hb
      have : v ∈ D := Finset.mem_filter.2 ⟨hA v ha, Or.inl ⟨ha, hb⟩⟩
      rw [hD] at this; simp at this
    · intro hb
      by_contra ha
      have : v ∈ D := Finset.mem_filter.2 ⟨hB v hb, Or.inr ⟨hb, ha⟩⟩
      rw [hD] at this; simp at this
  set M := D.max' hD
  have hMD := D.max'_mem hD
  have hle : ∀ w, ((A w ∧ ¬ B w) ∨ (B w ∧ ¬ A w)) → w ≤ M := by
    intro w hw
    rcases hw with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact D.le_max' w (Finset.mem_filter.2 ⟨hA w ha, by tauto⟩)
    · exact D.le_max' w (Finset.mem_filter.2 ⟨hB w hb, by tauto⟩)
  rcases (Finset.mem_filter.1 hMD).2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · refine Or.inl ⟨M, ha, hb, fun w hw hnw => lt_of_le_of_ne (hle w (Or.inr ⟨hw, hnw⟩)) ?_⟩
    rintro rfl; exact hb hw
  · refine Or.inr ⟨M, hb, ha, fun w hw hnw => lt_of_le_of_ne (hle w (Or.inl ⟨hw, hnw⟩)) ?_⟩
    rintro rfl; exact ha hw

/-- **The start configurations are good**: an injective leader configuration of `k ≥ 3` robots
has a unique Weber point, or is collinear with an even number of robots and starts the fallback
phase. -/
theorem start_good {k : ℕ} (hk : 3 ≤ k) (c : Config k) (hinj : Function.Injective c)
    (hlead : IsLeaderConfig c) : GGood c := by
  by_cases hcol : Collinear ℝ (Set.range c)
  swap
  · obtain ⟨g, hg⟩ := weber_exists (by omega) c
    exact Or.inl ⟨g, fun y => ⟨fun hy => weber_unique_of_not_collinear c hcol hy hg,
      fun h => h ▸ hg⟩⟩
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
  choose r hr using fun i => hv (c i) (Set.mem_range_self i)
  have hv0 : v ≠ 0 := by
    intro h0
    have h01 := @hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (by rw [hr, hr, h0]; simp)
    simp at h01
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  set e := ‖v‖⁻¹ • v with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
  set s : Fin k → ℝ := fun i => r i * ‖v‖ with hs_def
  have hc : ∀ i, c i = s i • e + p₀ := by
    intro i
    rw [hr i, vadd_eq_add, hs_def, he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hnv, mul_one]
  have hs : Function.Injective s := fun i j h => hinj (by rw [hc, hc, h])
  have hd : ∀ i j, dist (c i) (c j) = |s i - s j| := fun i j => by rw [hc, hc, dist_param he]
  -- ranks
  have hLlt : ∀ i j, s i < s j → (Finset.univ.filter fun l => s l < s i).card <
      (Finset.univ.filter fun l => s l < s j).card := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hij], by simp⟩
    · intro l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      exact h.trans hij
  have hLinj : Function.Injective (fun i => (Finset.univ.filter fun l => s l < s i).card) := by
    intro i j h
    rcases lt_trichotomy (s i) (s j) with h' | h' | h'
    · exact absurd h (hLlt i j h').ne
    · exact hs h'
    · exact absurd h (hLlt j i h').ne'
  have hLle : ∀ i, (Finset.univ.filter fun l => s l < s i).card < k := by
    intro i
    have h1 := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, lt_irrefl (s i)⟩ :
      (Finset.univ.filter fun l => s l < s i) ⊂ Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let Lf : Fin k → Fin k := fun i => ⟨_, hLle i⟩
  have hLf : Function.Surjective Lf :=
    Finite.surjective_of_injective (fun i j h => hLinj (congrArg Fin.val h))
  have hRL : ∀ i, (Finset.univ.filter fun l => s i < s l).card +
      (Finset.univ.filter fun l => s l < s i).card + 1 = k := by
    intro i
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun l => s l < s i)
    have h2 : (Finset.univ.filter fun l => ¬ s l < s i) =
        insert i (Finset.univ.filter fun l => s i < s l) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      constructor
      · intro h
        rcases h.lt_or_eq with h' | h'
        · exact Or.inr h'
        · exact Or.inl (hs h'.symm)
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.le
    rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  swap
  · -- odd: the median robot
    obtain ⟨i, hi⟩ := hLf ⟨m, by omega⟩
    have hi' : (Finset.univ.filter fun l => s l < s i).card = m := congrArg Fin.val hi
    have hbal : (Finset.univ.filter fun l => s l < s i).card =
        (Finset.univ.filter fun l => s i < s l).card := by
      have := hRL i; omega
    refine Or.inl ⟨c i, ?_⟩
    have h := unique_of_balanced (p₀ := p₀) he s i hbal
    have hcf : c = fun j => s j • e + p₀ := funext hc
    rw [hcf]
    exact h
  -- even: `k = 2 m`, the two middle robots
  obtain ⟨ia, hia⟩ := hLf ⟨m - 1, by omega⟩
  obtain ⟨ib, hib⟩ := hLf ⟨m, by omega⟩
  have hia' : (Finset.univ.filter fun l => s l < s ia).card = m - 1 := congrArg Fin.val hia
  have hib' : (Finset.univ.filter fun l => s l < s ib).card = m := congrArg Fin.val hib
  have hab : s ia < s ib := by
    rcases lt_trichotomy (s ia) (s ib) with h | h | h
    · exact h
    · have := hs h; subst this; omega
    · have := hLlt ib ia h; omega
  have hbtw : ∀ j, ¬ (s ia < s j ∧ s j < s ib) := by
    rintro j ⟨h1, h2⟩
    have := hLlt ia j h1
    have := hLlt j ib h2
    omega
  have hcnt : (Finset.univ.filter fun j => s j < s ia).card =
      (Finset.univ.filter fun j => s ib < s j).card := by
    have := hRL ib; omega
  -- the two sides differ, otherwise the point reflection about the middle is a symmetry
  have hdiff : ¬ ∀ v, LeftD s ia v ↔ RightD s ib v := by
    intro hLR
    have hout : ∀ j, j ≠ ia → j ≠ ib → s j < s ia ∨ s ib < s j := by
      intro j hja hjb
      rcases lt_trichotomy (s j) (s ia) with h' | h' | h'
      · exact Or.inl h'
      · exact absurd (hs h') hja
      · rcases lt_trichotomy (s j) (s ib) with h'' | h'' | h''
        · exact absurd ⟨h', h''⟩ (hbtw j)
        · exact absurd (hs h'') hjb
        · exact Or.inr h''
    have hrefl : ∀ j, ∃ j', s j' = s ia + s ib - s j := by
      intro j
      by_cases hja : j = ia
      · subst hja; exact ⟨ib, by ring⟩
      by_cases hjb : j = ib
      · subst hjb; exact ⟨ia, by ring⟩
      rcases hout j hja hjb with h | h
      · obtain ⟨j', hj', hjv⟩ := (hLR _).1 ⟨j, h, rfl⟩
        exact ⟨j', by linarith⟩
      · obtain ⟨j', hj', hjv⟩ := (hLR _).2 ⟨j, h, rfl⟩
        exact ⟨j', by linarith⟩
    choose φ hφ using hrefl
    obtain ⟨i0, hi0⟩ := hlead
    have hfix := hi0 φ (fun j l => by
      rw [hd, hd, hφ, hφ, abs_sub_comm]; congr 1; ring)
    have h1 : φ i0 = i0 := hinj hfix
    have h2 := hφ i0
    rw [h1] at h2
    exact hbtw i0 ⟨by linarith, by linarith⟩
  have hT : ∀ v, LeftD s ia v ∨ RightD s ib v → v ∈ (Finset.univ.image fun j => |s j - s ia|) ∪
      (Finset.univ.image fun j => |s j - s ib|) := by
    rintro v (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by
        rw [abs_of_neg (by linarith)]; ring⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by
        rw [abs_of_pos (by linarith)]⟩)
  rcases preferP_total _ (fun v h => hT v (Or.inl h)) (fun v h => hT v (Or.inr h)) hdiff with
    hp | hp
  · exact Or.inr ⟨e, p₀, s, ia, ib, he, hc, hs, hab, hbtw, hcnt, hp⟩
  · -- reverse the orientation
    refine Or.inr ⟨-e, p₀, fun j => - s j, ib, ia, by rw [norm_neg, he],
      fun j => by rw [neg_smul_neg]; exact hc j, fun i j h => hs (neg_inj.1 h), neg_lt_neg hab,
      fun j ⟨h1, h2⟩ => hbtw j ⟨neg_lt_neg_iff.1 h2, neg_lt_neg_iff.1 h1⟩, ?_, ?_⟩
    · simp only [neg_lt_neg_iff]
      exact hcnt.symm
    · have e1 : LeftD (fun j => - s j) ib = RightD s ib := by
        funext v; unfold LeftD RightD
        apply propext
        constructor
        · rintro ⟨j, hj, hjv⟩; exact ⟨j, neg_lt_neg_iff.1 hj, by linarith⟩
        · rintro ⟨j, hj, hjv⟩; exact ⟨j, neg_lt_neg_iff.2 hj, by linarith⟩
      have e2 : RightD (fun j => - s j) ia = LeftD s ia := by
        funext v; unfold LeftD RightD
        apply propext
        constructor
        · rintro ⟨j, hj, hjv⟩; exact ⟨j, neg_lt_neg_iff.1 hj, by linarith⟩
        · rintro ⟨j, hj, hjv⟩; exact ⟨j, neg_lt_neg_iff.2 hj, by linarith⟩
      rw [e1, e2]
      exact hp

/-- **The batch certificate of the gathering rule.** -/
noncomputable def gatherCert (k : ℕ) (hk : 3 ≤ k) (p : P) :
    BatchCert gatherRule (Multiset.replicate k p) k where
  Good := GGood
  measure := gMeasure
  start := fun c hinj hlead => start_good hk c hinj hlead
  final := by
    intro c hG hfix
    rcases hG with ⟨g, hg⟩ | ⟨e, p₀, s, ia, ib, h⟩
    · have hcg : c = fun _ => g := by
        funext i
        have := hfix i
        rw [← this]
        exact gatherRule_of_unique hg (c i)
      rw [hcg]
      exact similar_const g p
    · exfalso
      obtain ⟨-, hta, -⟩ := g2_targets h (Multiset.replicate k p)
      have h1 := hfix ia
      have h2 : batchTarget gatherRule (Multiset.replicate k p) c ia = c ib := hta
      obtain ⟨he, hc, -, hab, -⟩ := h
      rw [h2, hc, hc] at h1
      have h3 := congrArg (fun x => dist x (s ia • e + p₀)) h1
      simp only [dist_param he, sub_self, abs_zero] at h3
      exact (abs_ne_zero.2 (by linarith : s ib - s ia ≠ 0)) h3
  keep := by
    intro c hG c' hI i
    rcases hG with ⟨g, hg⟩ | ⟨e, p₀, s, ia, ib, h⟩
    · have hT : ∀ j, batchTarget gatherRule (Multiset.replicate k p) c j = g := fun j =>
        gatherRule_of_unique hg (c j)
      have hseg : ∀ j, c' j ∈ segment ℝ (c j) g := fun j => by
        have := hI.1 j; rwa [hT j] at this
      have hg' := weber_keep hg hseg
      rw [hT i]
      exact gatherRule_of_unique hg' (c' i)
    · obtain ⟨hsame, t, h'⟩ := g2_step h (Multiset.replicate k p) hI
      obtain ⟨-, hta, htj⟩ := g2_targets h (Multiset.replicate k p)
      obtain ⟨-, hta', htj'⟩ := g2_targets h' (Multiset.replicate k p)
      have hia_ne : ib ≠ ia := fun h'' => by
        obtain ⟨-, -, -, hab, -⟩ := h; rw [h''] at hab; exact lt_irrefl _ hab
      show gatherRule _ (strongSnapshot c') (c' i) = gatherRule _ (strongSnapshot c) (c i)
      by_cases hi : i = ia
      · subst hi
        rw [hta, hta', hsame ib hia_ne]
      · rw [htj i hi, htj' i hi, hsame i hi]
  next := by
    intro c hG hmov
    rcases hG with ⟨g, hg⟩ | ⟨e, p₀, s, ia, ib, h⟩
    · have hT : batchTarget gatherRule (Multiset.replicate k p) c = fun _ => g := by
        funext j; exact gatherRule_of_unique hg (c j)
      rw [hT]
      refine ⟨Or.inl ⟨g, weber_const (by omega) g⟩, ?_⟩
      rw [gMeasure_const (by omega)]
      obtain ⟨i, hi⟩ := hmov
      rw [hT] at hi
      exact gMeasure_pos hg i (fun h => hi h.symm)
    · obtain ⟨hu, -, -⟩ := g2_targets h (Multiset.replicate k p)
      have hn := g2_next h (Multiset.replicate k p)
      refine ⟨Or.inl ⟨c ib, hn⟩, ?_⟩
      rw [gMeasure_of_not hu]
      obtain ⟨-, htb⟩ := (g2_targets h (Multiset.replicate k p)).2
      have hia_ne : ib ≠ ia := fun h'' => by
        obtain ⟨-, -, -, hab, -⟩ := h; rw [h''] at hab; exact lt_irrefl _ hab
      exact gMeasure_lt hn ib (htb ib hia_ne)

/-- **Gathering of `k ≥ 3` robots as a similarity-equivariant rule with a batch certificate**
(the point pattern of [Cicerone2019Asynchronous] §6, delegated there to ref. [9]). -/
theorem gather_batch : ∃ D : GlobalRule, IsSimEquivariant D ∧ ∀ k, 3 ≤ k →
    ∀ p : P, Nonempty (BatchCert D (Multiset.replicate k p) k) := by
  exact ⟨gatherRule, gatherRule_equivariant, fun k hk p => ⟨gatherCert k hk p⟩⟩

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
