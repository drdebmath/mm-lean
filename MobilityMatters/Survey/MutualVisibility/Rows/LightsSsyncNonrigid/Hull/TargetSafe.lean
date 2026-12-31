module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1923): an interior move collides with nothing

Status: PROVED (`target_safe : TargetSafeStmt`; hub task #1927; new program, no paper
attribution). (1) A robot on the move segment would make the first robot seen in its direction an
`Off` robot in front of the mover (excluded by the candidate edge's last clause) or an `Ext` robot
in the hull of the mover and the two `Ext` ends of the edge (not extreme). (2) Two interior movers
each have only `Off` robots first in the direction of the other, so neither moves towards the
other, and they would meet only at one point (`no_meet`).

| source | Lean name | status |
|---|---|---|
| an interior (R3) move collides with nothing (new program, #1844) | `target_safe` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.TargetSafe

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- A seen robot is in the view with its colour. -/
theorem mem_gview {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i j : Fin k}
    (h : SeesOpaque c i j) : (c j, l j) ∈ gview c l i := by
  classical
  unfold gview
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h⟩, rfl⟩

/-- A member of the view is a robot's point and colour. -/
theorem of_mem_gview {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i : Fin k} {x : P × Fin 2}
    (h : x ∈ gview c l i) : ∃ a, c a = x.1 ∧ l a = x.2 := by
  classical
  unfold gview at h
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨a, rfl, rfl⟩

/-- If a (point, colour) pair `x` is in the finset `O`, then its point `x.1` is in `pts O`, the finset of points of `O`. -/
theorem mem_pts {O : Finset (P × Fin 2)} {x : P × Fin 2} (h : x ∈ O) : x.1 ∈ pts O := by
  classical
  unfold pts
  exact Finset.mem_image.2 ⟨x, h, rfl⟩

/-- Every colour `x : Fin 2` is one of the two colours of the model: `cOff` or `cExt`. -/
theorem fin2_cases (x : Fin 2) : x = cOff ∨ x = cExt := by
  unfold cOff cExt
  omega

/-- A robot whose point is in the hull of other robots' points is not extreme. -/
theorem not_extIn {k : ℕ} {c : Config k} {m : Fin k} {S : Set P}
    (hS : S ⊆ c '' {j | j ≠ m}) (h : c m ∈ convexHull ℝ S) : ¬ ExtIn c m :=
  fun hE => hE (convexHull_mono hS h)

/-- The two ends of a candidate edge are perpendicular to the move from the foot. -/
theorem cand_perp {p : P} {O : Finset (P × Fin 2)} {c₀ d₀ : P} (h : Cand p O c₀ d₀) :
    inner ℝ (c₀ - foot p c₀ d₀) (foot p c₀ d₀ - p) = 0 ∧
      inner ℝ (d₀ - foot p c₀ d₀) (foot p c₀ d₀ - p) = 0 := by
  obtain ⟨hc, hd, -, hf, -, hside, -⟩ := h
  have h1 := hside c₀ (mem_pts hc)
  have h2 := hside d₀ (mem_pts hd)
  generalize foot p c₀ d₀ = f at hf h1 h2 ⊢
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hf
  have e : a • (c₀ - f) + b • (d₀ - f) = 0 := by
    rw [← hx]
    obtain rfl : b = 1 - a := by linarith
    module
  have e2 : a * inner ℝ (c₀ - f) (f - p) + b * inner ℝ (d₀ - f) (f - p) = 0 := by
    have := congrArg (fun z => inner ℝ z (f - p)) e
    simpa [inner_add_left, inner_smul_left] using this
  constructor
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨ha.le, h1⟩), mul_nonpos_iff.2 (Or.inl ⟨hb.le, h2⟩)]
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨ha.le, h1⟩), mul_nonpos_iff.2 (Or.inl ⟨hb.le, h2⟩)]

/-- A point perpendicular to the move at its end, other than the end, is not on the move. -/
theorem move_ne {p f x : P} (hfp : f ≠ p) (e : inner ℝ (x - f) (f - p) = 0) (hne : x ≠ f)
    (s : ℝ) : p + s • (f - p) ≠ x := by
  intro hx
  have hpos : 0 < inner ℝ (f - p) (f - p) := real_inner_self_pos.2 (sub_ne_zero.2 hfp)
  rw [← hx] at e hne
  have e3 : p + s • (f - p) - f = (s - 1) • (f - p) := by module
  rw [e3, inner_smul_left] at e
  simp only [conj_trivial] at e
  have hs : s = 1 := by
    rcases mul_eq_zero.1 e with h0 | h0
    · linarith
    · linarith
  apply hne
  rw [hs, one_smul]
  abel

/-- **Part (1)**: no robot is on the move of an interior robot to its target. -/
theorem part1 {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) {i : Fin k} {f : P}
    {θ : ℝ} (hT : Target (c i) (gview c l i) f) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (j : Fin k)
    (hji : j ≠ i) : c i + θ • (f - c i) ≠ c j := by
  intro hx
  obtain ⟨c₀, d₀, hC, hf, -⟩ := hT
  obtain ⟨e1, e2⟩ := cand_perp hC
  obtain ⟨hc, hd, hcd, hfo, hfp, -, hoff⟩ := hC
  rw [← hf] at e1 e2 hfo hfp hoff
  obtain ⟨j', hj'i, hs, μ, hμ0, hμ1, hμ⟩ := SeenFirst.seen_first k c hI.1 i j hji
  have hj' : c j' = c i + (μ * θ) • (f - c i) := by
    rw [← sub_eq_iff_eq_add', hμ, ← hx, add_sub_cancel_left, smul_smul]
  have hpos : 0 < inner ℝ (f - c i) (f - c i) := real_inner_self_pos.2 (sub_ne_zero.2 hfp)
  rcases fin2_cases (l j') with hl | hl
  · have h := hoff (c j', l j') (mem_gview hs) hl
    simp only at h
    rw [hj', add_sub_cancel_left, inner_smul_left] at h
    simp only [conj_trivial] at h
    nlinarith [mul_pos hμ0 hθ0]
  · have hne1 : c₀ ≠ f := fun h0 => by
      rw [← h0] at hfo
      exact hcd (left_mem_openSegment_iff.1 hfo)
    have hne2 : d₀ ≠ f := fun h0 => by
      rw [← h0] at hfo
      exact hcd (right_mem_openSegment_iff.1 hfo)
    have hj1 : c j' ≠ c₀ := hj' ▸ move_ne hfp e1 hne1 _
    have hj2 : c j' ≠ d₀ := hj' ▸ move_ne hfp e2 hne2 _
    apply not_extIn (S := {c i, c₀, d₀}) ?_ ?_ (hI.2 j' hl)
    · obtain ⟨a, ha, -⟩ := of_mem_gview hc
      obtain ⟨b, hb, -⟩ := of_mem_gview hd
      simp only at ha hb
      refine Set.insert_subset_iff.2 ⟨⟨i, hj'i.symm, rfl⟩,
        Set.insert_subset_iff.2 ⟨⟨a, ?_, ha⟩, Set.singleton_subset_iff.2 ⟨b, ?_, hb⟩⟩⟩
      · rintro rfl
        exact hj1 ha
      · rintro rfl
        exact hj2 hb
    · rw [hj']
      have hfh : f ∈ convexHull ℝ ({c i, c₀, d₀} : Set P) :=
        segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ _ _ hfo)
      exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp)) hfh
        ⟨(mul_pos hμ0 hθ0).le, by nlinarith⟩

/-- An interior robot does not move towards another robot that is not extreme in its view. -/
theorem toward_nonpos {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) {i j : Fin k}
    (hji : j ≠ i) (hj : ¬ IsExt (c j) (pts (gview c l j))) {f : P}
    (hT : Target (c i) (gview c l i) f) : inner ℝ (c j - c i) (f - c i) ≤ 0 := by
  obtain ⟨c₀, d₀, hC, hf, -⟩ := hT
  have hoff := hC.2.2.2.2.2.2
  rw [← hf] at hoff
  obtain ⟨j', hj'i, hs, μ, hμ0, hμ1, hμ⟩ := SeenFirst.seen_first k c hI.1 i j hji
  rcases fin2_cases (l j') with hl | hl
  · have h := hoff (c j', l j') (mem_gview hs) hl
    simp only at h
    rw [hμ, inner_smul_left] at h
    simp only [conj_trivial] at h
    by_contra hneg
    nlinarith
  · have hE := hI.2 j' hl
    by_cases hjj : j' = j
    · subst hjj
      exact absurd ((ViewExt.view_ext k c hI.1 l j').2 hE) hj
    · exfalso
      apply not_extIn (S := {c i, c j}) ?_ ?_ hE
      · exact Set.insert_subset_iff.2 ⟨⟨i, hj'i.symm, rfl⟩,
          Set.singleton_subset_iff.2 ⟨j, Ne.symm hjj, rfl⟩⟩
      · rw [show c j' = c i + μ • (c j - c i) by rw [← hμ]; abel]
        exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) ⟨hμ0.le, hμ1⟩

/-- **An interior (R3) move lands on no robot and on no other interior move**: from a
configuration with the invariant, a point `c i + θ (f - c i)`, `0 < θ ≤ 1`, of a move towards a
target `f` is no other robot's point, and (both robots not extreme in their views) no point of
another robot's move towards its target. -/
def TargetSafeStmt : Prop :=
  ∀ (k : ℕ) (c : Config k) (l : Fin k → Fin 2), Inv c l → ∀ (i : Fin k) (f : P) (θ : ℝ),
    Target (c i) (gview c l i) f → 0 < θ → θ ≤ 1 →
    (∀ j, j ≠ i → c i + θ • (f - c i) ≠ c j) ∧
    (¬ IsExt (c i) (pts (gview c l i)) → ∀ (j : Fin k) (f' : P) (θ' : ℝ), j ≠ i →
      ¬ IsExt (c j) (pts (gview c l j)) → Target (c j) (gview c l j) f' → 0 < θ' → θ' ≤ 1 →
      c i + θ • (f - c i) ≠ c j + θ' • (f' - c j))

/-- **An interior (R3) move collides with nothing**: proves `TargetSafeStmt`. For a configuration `c` with colours `l` satisfying `Inv c l`, a robot `i` with `Target (c i) (gview c l i) f`, and `0 < θ ≤ 1`: (1) the point `c i + θ • (f - c i)` is no other robot's point (`part1`); (2) if neither `i` nor another robot `j` with target `f'` and `0 < θ' ≤ 1` is extreme in its view, their moves end at different points (via `toward_nonpos` and `no_meet`). -/
theorem target_safe : TargetSafeStmt := by
  intro k c l hI i f θ hT hθ0 hθ1
  refine ⟨fun j hji => part1 hI hT hθ0 hθ1 j hji, ?_⟩
  intro hi j f' θ' hji hj hT' hθ0' _ hx
  have h1 := toward_nonpos hI hji hj hT
  have h2 := toward_nonpos hI (Ne.symm hji) hi hT'
  apply hji
  refine (hI.1 (no_meet (p := c i + θ • (f - c i)) ?_ ?_)).symm
  · rw [add_sub_cancel_left, inner_smul_left, real_inner_comm]
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hθ0.le h1
  · rw [hx, add_sub_cancel_left, inner_smul_left, real_inner_comm]
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hθ0'.le h2

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.TargetSafe
