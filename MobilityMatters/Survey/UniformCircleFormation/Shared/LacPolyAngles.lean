module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Shared helper: clockwise angles of a regular polygon, re-indexed from a vertex

Source: cleanup task #5254. The private lemma `lac_poly_angles` was proved identically in
eight files of `Survey/UniformCircleFormation` (against each file's private `lacPoly` and
`lacStep`); its proof is stated here once, abstracted over the vertex function `V` and the
step function `step`, with the three polygon facts it needs (`acc_poly_w`, `acc_poly_img`,
`acc_cw_cases`) taken as hypotheses. Each file keeps `lac_poly_angles` as a one-line
specialization supplying those facts.

For a base vertex `V j` of an `n`-gon, the clockwise angles from `b` of the vertices,
in the order `V ((j + n - k) % n)`, are `cw c b (V j) + step n k` (`k < n`), provided either
the base vertex is a clockwise minimum of the polygon or every such angle stays below `2π`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_poly_angles` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open MobilityMatters.Plane

/-- The clockwise angles from `b` of the vertices of an `n`-gon, re-indexed from the base
vertex `V j`, are the base angle plus the step `step n k`. -/
theorem ucf_lac_poly_angles {c b : P} {n : ℕ} (hn : 0 < n) (V : ℕ → P)
    (step : ℕ → ℕ → ℝ) (j : ℕ)
    (hstep : ∀ k < n, cw c (V j) (V ((j + n - k) % n)) = step n k)
    (himg : (Finset.range n).image V =
      (Finset.range n).image (fun k => V ((j + n - k) % n)))
    (hcases : ∀ x w : P, (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
      (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi))
    (h : (∀ z ∈ (Finset.range n).image V, cw c b (V j) ≤ cw c b z) ∨
      ∀ k < n, cw c b (V j) + step n k < 2 * Real.pi) :
    ∀ u : ℝ, (∃ z ∈ (Finset.range n).image V, cw c b z = u) ↔
      ∃ k < n, u = cw c b (V j) + step n k := by
  let p := V j
  let w := fun k : ℕ => V ((j + n - k) % n)
  have hw (k : ℕ) : w k ∈ (Finset.range n).image V :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
  have hkq (k : ℕ) (hk : k < n) : cw c b (w k) = cw c b p + step n k := by
    have hs : cw c p (w k) = step n k := hstep k hk
    rcases hcases p (w k) with ⟨-, he⟩ | ⟨hlt, he⟩
    · linarith
    · rcases h with h | h
      · exact (not_lt_of_ge (h _ (hw k)) hlt).elim
      · have h0 := (fc_cw_mem c b (w k)).1
        have h2 := h k hk
        change cw c b p + step n k < 2 * Real.pi at h2
        linarith
  intro u
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ (Finset.range n).image w := by
      rw [← himg]
      exact hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz'
    exact ⟨k, Finset.mem_range.1 hk, hkq k (Finset.mem_range.1 hk)⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨w k, hw k, hkq k hk⟩
