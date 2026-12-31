module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules

@[expose] public section

/-!
# Five robots: angle types of five-point configurations

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Helper: a list fixed by the rotation by `k` is fixed by every multiple of `k`.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, asymmetric case (pp. 73-75): angle types of five points on `SEC` | `five_asym_axis_type` | PROVED |
| helper: a nontrivial rotation of a length-5 list is coprime to 5 | `fac_rot_mul`, `fac_rot_one` | PROVED |
| helper: period of five points is 1 or 5 | `fac_period` | PROVED |
| helper: equiangular gives an axis | `fac_axis_of_eq` | PROVED |
| helper: an axis gives `alphaMin = betaMin` | `fac_axis_min` | PROVED |
-/
theorem fac_rot_mul {l : List ℝ} {k : ℕ} (h : l.rotate k = l) (m : ℕ) :
    l.rotate (k * m) = l := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

/-- Helper: every nonzero shift is coprime to five. -/
theorem fac_rot_one {l : List ℝ} (hl : l.length = 5) {k : ℕ} (hk0 : 0 < k) (hk5 : k < 5)
    (h : l.rotate k = l) : l.rotate 1 = l := by
  have key : ∃ m, (k * m) % 5 = 1 := by
    interval_cases k
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  obtain ⟨m, hm⟩ := key
  have h1 := fac_rot_mul h m
  have h2 : l.rotate (k * m % l.length) = l := by rw [List.rotate_mod]; exact h1
  rwa [hl, hm] at h2

/-- Helper: a list fixed by the rotation by one equals its reverse. -/
theorem fac_rev_of_rot_one {l : List ℝ} (h : l.rotate 1 = l) : l.reverse = l := by
  obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.1 h
  rw [ha, List.reverse_replicate]

/-- Helper: the period of a Valid set of five points is `1` or `5`. -/
theorem fac_period {A : Finset P} (hcard : A.card = 5) (hA : IsValid A) :
    period A = 1 ∨ period A = 5 := by
  have hC := hA.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hinj : Set.InjOn (alphaSeq A) A
  · right
    show (A.image (alphaSeq A)).card = 5
    rw [Finset.card_image_of_injOn hinj, hcard]
  · left
    have hex : ∃ y ∈ A, ∃ z ∈ A, alphaSeq A y = alphaSeq A z ∧ y ≠ z := by
      by_contra hno
      push Not at hno
      exact hinj (fun a ha b hb h => hno a ha b hb h)
    obtain ⟨y, hy, z, hz, hyz, hne'⟩ := hex
    obtain ⟨k, hk, hkz⟩ := mlg_seq_surj hC hy hz
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne' hkz
    have hrot : (alphaSeq A y).rotate k = alphaSeq A y := by
      rw [← lcl_alpha_rot hC hy k, hkz, hyz]
    have hlen : (alphaSeq A y).length = 5 := by simp [alphaSeq, hcard]
    have h1 := fac_rot_one hlen (Nat.pos_of_ne_zero hk0) (by omega) hrot
    have hall : ∀ j : ℕ, (alphaSeq A y).rotate j = alphaSeq A y := by
      intro j
      have := fac_rot_mul h1 j
      rwa [one_mul] at this
    show (A.image (alphaSeq A)).card = 1
    apply le_antisymm
    · apply Finset.card_le_one.2
      intro a ha b hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨i, -, rfl⟩ := mlg_seq_surj hC hy hw
      obtain ⟨i', -, rfl⟩ := mlg_seq_surj hC hy hw'
      rw [lcl_alpha_rot hC hy, lcl_alpha_rot hC hy, hall, hall]
    · exact Finset.card_pos.2 (hne.image _)

/-- Helper: an equiangular set of five points on `SEC` has an axis (the reflection through any
of its points, since its angle list equals its reverse). -/
theorem fac_axis_of_eq {A : Finset P} (hcard : A.card = 5) (hA : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hp : period A = 1) : HasAxis A := by
  have hC := hA.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hr := ft_radius_pos hA
  obtain ⟨x0, hx0⟩ := hne
  have hdd : dot (x0 - center A) (x0 - center A) = radius A ^ 2 := by
    rw [← mlg_norm_sq, ← dist_eq_norm]
    exact congrArg (· ^ 2) (hsec x0 hx0)
  have hs : dot (x0 - center A) (x0 - center A) ≠ 0 := by rw [hdd]; positivity
  have hp' : (A.image (alphaSeq A)).card = 1 := hp
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hp'
  have hmem : ∀ w ∈ A, alphaSeq A w = t := by
    intro w hw
    have : alphaSeq A w ∈ A.image (alphaSeq A) := Finset.mem_image_of_mem _ hw
    rw [ht] at this
    exact Finset.mem_singleton.1 this
  have hrot : (alphaSeq A x0).rotate 1 = alphaSeq A x0 := by
    rw [← lcl_alpha_rot hC hx0 1, hmem _ (fc_seq_mem hx0 1), hmem _ hx0]
  have he : betaSeq A x0 = alphaSeq A x0 := fac_rev_of_rot_one hrot
  have hFS := lcl_ref_img hA hsec hx0 hx0 hs rfl he
  refine ⟨x0 - center A, ?_, ?_⟩
  · intro h
    apply hs
    rw [h]
    simp [dot]
  · conv_rhs => rw [← hFS]
    exact Finset.image_congr (fun z _ => (mlgRef_reflect hs z).symm)

/-- Helper: an axis reverses the angle sequences, so `alphaMin = betaMin`. -/
theorem fac_axis_min {A : Finset P} (hA : IsValid A) (hne : A.Nonempty) (hax : HasAxis A) :
    alphaMin A = betaMin A := by
  have hC := hA.2.1
  obtain ⟨v, hv, hvS⟩ := hax
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center A) (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect (center A) v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hvS]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  obtain ⟨x0, hx0⟩ := hne
  have hRx : reflect (center A) v x0 ∈ A := by
    rw [← hFv, ← hFS]
    exact Finset.mem_image_of_mem _ hx0
  have hal : alphaSeq A (reflect (center A) v x0) = betaSeq A x0 := by
    have := alphaSeq_frame F ⟨x0, hx0⟩ hC hx0
    rwa [ite_eq_right hdet, hFS, hFv] at this
  exact lcl_min_eq ⟨x0, hx0⟩ (lcl_img_eq hC hx0 hRx hal)

/-- The symmetric and asymmetric angle types on a five-point SEC. -/
theorem five_asym_axis_type {A : Finset P} (hcard : A.card = 5) (hA : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) :
    (HasAxis A → IsEquiangular A ∨ IsBiAperiodic A) ∧
    (¬ HasAxis A → IsUniAperiodic A) := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  rcases fac_period hcard hA with hp | hp
  · exact ⟨fun _ => Or.inl hp, fun hn => absurd (fac_axis_of_eq hcard hA hsec hp) hn⟩
  · have hap : IsAperiodic A := by
      unfold IsAperiodic
      rw [hp, hcard]
    refine ⟨fun hax => Or.inr ⟨hap, fac_axis_min hA hne hax⟩, fun hn => ⟨hap, fun heq => hn ?_⟩⟩
    obtain ⟨v, hv, -⟩ := lcl_bi_axis hA hsec ⟨hap, heq⟩
    exact ⟨v, hv⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
