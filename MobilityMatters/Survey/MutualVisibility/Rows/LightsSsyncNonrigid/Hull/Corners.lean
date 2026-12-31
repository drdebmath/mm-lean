module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewSide
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Eligible

@[expose] public section

/-!
# hullProg (hub task #1844, stage 2): an outward move adds an extreme point

Status: PROVED (`ext_count : Program.ExtCountStmt`; hub task #1930), from
`Invariant.round_inv`, `ViewSide.view_side` and the lexicographic-hull lemmas of
`Hull/Eligible.lean`. New program (#1844), no paper attribution and no row credit (coordinator
ruling 28 Nov 2026).

**Proof.** The robot `i` has a boundary witness, so its move is an R2 move (R1 and the stays
contradict `c' i ≠ c i`; R3 and the idle case exclude a boundary witness): `c' i = c i + s • n`
with `s > 0`, `‖n‖ = 1` and every old robot in the closed half-plane `⟪x - c i, n⟫ ≤ 0`
(`view_side`). Take the robot `j` whose new point is lexicographically largest for
(`⟪·, n⟫`, `-⟪·, t⟫`), `t ⊥ n`; the new points are distinct (`round_inv`), so `j` is extreme
in `c'` (`Eligible.not_mem_hull_of_lex`). It was not extreme in `c`: an extreme robot stays put
(`round_inv`), and `⟪c j, n⟫ ≤ ⟪c i, n⟫ < ⟪c' i, n⟫ ≤ ⟪c' j, n⟫`. Every robot extreme in `c` is
extreme in `c'` (`round_inv`), so `extSet c ⊂ extSet c'`. (The mover `i` itself need not become
extreme: a neighbour on its edge may move further out.)

| source | Lean name | status |
|---|---|---|
| an outward move adds an extreme point (new program, #1844, CONTRACT 3/3) | `ext_count` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Corners

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **The move of a robot with a boundary witness is outward**: `c' i = c i + s • n` with
`s > 0`, `n` a unit vector and every old robot in the closed half-plane `⟪x - c i, n⟫ ≤ 0`. -/
theorem outward_move {k : ℕ} {c c' : MobilityMatters.Plane.Config k} {l l' : Fin k → Fin 2}
    (hR : RoundRel c l c' l') (hinj : Function.Injective c) {i : Fin k}
    (hB : ∃ a b n, Bdry (c i) (pts (gview c l i)) a b n) (hmove : c' i ≠ c i) :
    ∃ (n : MobilityMatters.Plane.P) (s : ℝ), ‖n‖ = 1 ∧ 0 < s ∧ (∀ j, inner ℝ (c j - c i) n ≤ 0) ∧
      c' i = c i + s • n := by
  rcases hR i with h | ⟨D, θ, hA, hθ0, -, hc, -⟩
  · exact absurd h.1 hmove
  · rcases hA with ⟨-, hout⟩ | ⟨-, a, b, n, hb, hout⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
    · exfalso
      apply hmove
      have hD : D = c i := (Prod.ext_iff.1 hout).2
      rw [hc, hD, sub_self, smul_zero, add_zero]
    · have hD : D = outDest (c i) a b n (pts (gview c l i)) := (Prod.ext_iff.1 hout).2
      refine ⟨n, θ * stepLen (c i) a b n (pts (gview c l i)), hb.2.2.2.2.1,
        mul_pos hθ0 (stepLen_pos hb), ?_, ?_⟩
      · exact (ViewSide.view_side k c hinj l i n).1 (fun x hx => hb.2.2.2.2.2.2 x hx)
      · rw [hc, hD]
        unfold outDest
        module
    · exact absurd hB hn
    · exact absurd hB hn

theorem ext_count : ExtCountStmt := by
  intro k c c' l l' hR hI i hB hmove
  have hinj := hI.1
  have hRI := Invariant.round_inv k c c' l l' hR hI
  have hinj' : Function.Injective c' := hRI.1.1
  obtain ⟨n, s, hn, hs, hall, hci⟩ := outward_move hR hinj hB hmove
  have hn0 : n ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨t, ht0, hnt⟩ := Eligible.exists_perp hn0
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => inner ℝ (c' j) n)
    ⟨i, Finset.mem_univ _⟩
  classical
  let F : Finset (Fin k) := Finset.univ.filter (fun j => inner ℝ (c' j) n = inner ℝ (c' j0) n)
  obtain ⟨j, hjF, hjmin⟩ := Finset.exists_min_image F (fun j => inner ℝ (c' j) t)
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hjeq : inner ℝ (c' j) n = inner ℝ (c' j0) n := (Finset.mem_filter.1 hjF).2
  have hmax : ∀ m, inner ℝ (c' m) n ≤ inner ℝ (c' j) n := fun m => by
    rw [hjeq]
    exact hj0 m (Finset.mem_univ _)
  -- `j` is extreme after the round
  have hext : ExtIn c' j := by
    unfold ExtIn
    apply Eligible.not_mem_hull_of_lex (n := n) (t := t)
    rintro _ ⟨m, hm, rfl⟩
    have hm' : m ≠ j := hm
    show inner ℝ (c' m - c' j) n < 0 ∨
      (inner ℝ (c' m - c' j) n = 0 ∧ 0 < inner ℝ (c' m - c' j) t)
    have hle : inner ℝ (c' m - c' j) n ≤ 0 := by
      rw [inner_sub_left]
      linarith [hmax m]
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hmF : m ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [inner_sub_left] at heq
        linarith⟩
      have hge : inner ℝ (c' j) t ≤ inner ℝ (c' m) t := hjmin m hmF
      have h0 : 0 ≤ inner ℝ (c' m - c' j) t := by
        rw [inner_sub_left]
        linarith
      rcases h0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hv := Eligible.par2 hn0 heq (by rw [real_inner_comm]; exact hnt) ht0
        rw [← h, zero_div, zero_smul, sub_eq_zero] at hv
        exact hm' (hinj' hv)
  -- `j` was not extreme before the round
  have hjN : ¬ ExtIn c j := by
    intro hE
    have hfix := (hRI.2 j hE).1
    have h1 := hmax i
    have h2 := hall j
    rw [hfix, hci, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h1
    rw [inner_sub_left] at h2
    norm_num at h1
    linarith
  have hsub : extSet c ⊆ extSet c' := by
    intro m hm
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact (hRI.2 m hm).2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨j, ?_, ?_⟩
  · simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hext
  · simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hjN

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Corners
