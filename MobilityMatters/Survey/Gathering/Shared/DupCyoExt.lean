module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore

@[expose] public section

/-!
# Shared segment-end lemma for the Nakai line files

| Source | Lean name | Status |
| --- | --- | --- |
| helper of `EventLineCycleOut` and `EventLineInner` | `dup_cyo_ext` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open MobilityMatters.Plane

/-- An end `A` of a segment lies between two of its points only if it is one of them. -/
theorem dup_cyo_ext {A B p q : P} (hAB : A ≠ B) (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (h : A ∈ segment ℝ p q) : p = A ∨ q = A := by
  obtain ⟨a1, b1, ha1, hb1, hab1, rfl⟩ := hp
  obtain ⟨a2, b2, ha2, hb2, hab2, rfl⟩ := hq
  obtain ⟨c, d, hc, hd, hcd, h⟩ := h
  obtain rfl : a1 = 1 - b1 := by linarith
  obtain rfl : a2 = 1 - b2 := by linarith
  obtain rfl : c = 1 - d := by linarith
  have hk : ((1 - d) * b1 + d * b2) • (B - A) =
      (1 - d) • ((1 - b1) • A + b1 • B) + d • ((1 - b2) • A + b2 • B) - A := by module
  rw [h, sub_self] at hk
  rcases smul_eq_zero.1 hk with hk | hk
  · have h1 : 0 ≤ (1 - d) * b1 := mul_nonneg hc hb1
    have h2 : 0 ≤ d * b2 := mul_nonneg hd hb2
    have e1 : (1 - d) * b1 = 0 := by linarith
    have e2 : d * b2 = 0 := by linarith
    rcases mul_eq_zero.1 e1 with e | e
    · right
      have hd1 : d = 1 := by linarith
      rw [hd1, one_mul] at e2
      rw [e2]; simp
    · left
      rw [e]; simp
  · exact absurd (sub_eq_zero.1 hk).symm hAB

end MobilityMatters.Survey.Gathering.NakaiN
