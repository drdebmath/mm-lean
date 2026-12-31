module

public import MobilityMatters.Survey.Gathering.LimitedCompassProgram

@[expose] public section

/-!
# Shared horizontal-coordinate helpers for the limited-compass gathering program

The single proof of three helpers formerly proved identically (up to name) in
`LimitedCompassHorizontal.lean` and `LimitedCompassNonRigid.lean`:
`hz_cases`, `hz_dest_le` and `hz_seg_x`.  Neither file imports the other, so
the proofs live here and each file keeps its private names as thin
applications of these.
-/

namespace MobilityMatters.Survey.Gathering.Shared.DupHzCases

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

private theorem hz_right_mem {p y : P} {S : Finset P} (hy : y ∈ rightPts p S) : y ∈ S :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1

/-- The horizontal coordinate of the destination: stay, copy a seen coordinate, or the fixed
diagonal step strictly below a seen coordinate. -/
theorem hz_cases (p : P) (S : Finset P) :
    flDest p S 0 = p 0 ∨ (∃ y ∈ S, flDest p S 0 = y 0) ∨
      (flDest p S 0 = p 0 + Real.sqrt 3 / 2 ∧ ∃ y ∈ S, flDest p S 0 < y 0) := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · left; simp [flDest, he]
  by_cases hr : (rightPts p S).Nonempty
  · obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_inf' hr (fun x : P => x 0)
    have hyeq' : (rightPts p S).inf' hr (fun x : P => x 0) = y 0 := hyeq
    have hyS := hz_right_mem hy
    by_cases hb : (belowPts p S).Nonempty
    · have hval : flDest p S 0 =
          p 0 + min ((rightPts p S).inf' hr (fun x : P => x 0) - p 0) (Real.sqrt 3 / 2) := by
        rw [flDest, ite_eq_right he, dite_eq_left hr, ite_eq_left hb]; rfl
      rw [hyeq'] at hval
      rcases le_or_gt (y 0 - p 0) (Real.sqrt 3 / 2) with h | h
      · right; left
        exact ⟨y, hyS, by rw [hval, min_eq_left h]; ring⟩
      · right; right
        rw [min_eq_right h.le] at hval
        exact ⟨hval, y, hyS, by rw [hval]; linarith⟩
    · right; left
      refine ⟨y, hyS, ?_⟩
      rw [← hyeq', flDest, ite_eq_right he, dite_eq_left hr, ite_eq_right hb]; rfl
  · left
    by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, ite_eq_right he, dite_eq_right hr, dite_eq_left hb]; rfl
    · simp [flDest, he, hr, hb]

theorem hz_dest_le (p : P) (S : Finset P) {X : ℝ} (hp : p 0 ≤ X)
    (hS : ∀ y ∈ S, y 0 ≤ X) : flDest p S 0 ≤ X := by
  rcases hz_cases p S with h | ⟨y, hy, h⟩ | ⟨_, y, hy, h⟩
  · rw [h]; exact hp
  · rw [h]; exact hS y hy
  · exact (h.trans_le (hS y hy)).le

theorem hz_seg_x {a b z : P} (h : z ∈ segment ℝ a b) (hab : a 0 ≤ b 0) :
    a 0 ≤ z 0 ∧ z 0 ≤ b 0 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  have h0 : (u • a + v • b) 0 = u * a 0 + v * b 0 := by simp
  rw [h0]
  have hu' : u = 1 - v := by linarith
  subst hu'
  constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr hab), mul_nonneg hu (sub_nonneg.mpr hab)]

end MobilityMatters.Survey.Gathering.Shared.DupHzCases
