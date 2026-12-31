module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupPcritJobFrame

@[expose] public section

/-!
# Shared proofs of radial completions under frames and relabelling

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 pp. 33-34, §5.1-5.2. Shared by
`AsyncPreRegularCoverPeriodicCrit` and `AsyncPreRegularCoverRadial` (task #6768).

| Source | Lean name | Status |
| --- | --- | --- |
| relabelling of positions | `pcritRe`, `pcritRe_apply` | DEFINITION / PROVED |
| relabelling along rays gives no new radial completions | `pcrit_rc_sub` | PROVED |
| same centre, radius, rays: equal radial completions | `pcrit_rc_eq` | PROVED |
| radial completions are frame-equivariant | `pcrit_rc_frame` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Radial completions are equivariant under a frame: for nonempty `S` (`hS`), the radial completions of `S.image F.toLocal` for `M.image F.toLocal` are exactly the images under `F.toLocal` of the radial completions of `S` for `M`. -/
theorem pcrit_rc_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    radialCompletions (S.image F.toLocal) (M.image F.toLocal) =
      (fun T => T.image F.toLocal) '' radialCompletions S M := by
  ext T'
  constructor
  · intro h
    have h2 := pcrit_rc_frame_mp (invFrame F) (hS.image F.toLocal) h
    rw [image_invFrame, image_invFrame] at h2
    refine ⟨_, h2, ?_⟩
    show (T'.image (invFrame F).toLocal).image F.toLocal = T'
    rw [Finset.image_image, show F.toLocal ∘ (invFrame F).toLocal = id from
      funext (toLocal_invFrame F), Finset.image_id]
  · rintro ⟨T, hT, rfl⟩
    exact pcrit_rc_frame_mp F hS hT

/-- Relabelling of positions: `a i ↦ b i` (other points are fixed). -/
def pcritRe {n : ℕ} (a b : Fin n → P) (x : P) : P :=
  if h : ∃ i, a i = x then b h.choose else x

/-- If `a` is injective (`ha`), the relabelling `pcritRe a b` sends the position `a i` of robot `i` to its new position `b i`. -/
theorem pcritRe_apply {n : ℕ} {a : Fin n → P} (ha : Function.Injective a) (b : Fin n → P)
    (i : Fin n) : pcritRe a b (a i) = b i := by
  unfold pcritRe
  split_ifs with h
  · rw [ha h.choose_spec]
  · exact absurd ⟨i, rfl⟩ h

/-- Relabelling the robots along their rays does not create new radial completions. -/
theorem pcrit_rc_sub {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    radialCompletions (Finset.univ.image b) (movers.image b) ⊆
      radialCompletions (Finset.univ.image a) (movers.image a) := by
  intro T hT
  simp only [radialCompletions, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, rfl, hoff, hon⟩ := hT
  have hφ : ∀ i, pcritRe a b (a i) = b i := pcritRe_apply ha b
  refine ⟨hpre, fun x => g (pcritRe a b x), ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [hφ] at hxy
    have := hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ i)))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ j))) hxy
    rw [hb this]
  · rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, hφ]
  · intro x hx hxM
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ∉ movers := fun h => hxM (Finset.mem_image_of_mem a h)
    have hbi : b i ∉ movers.image b := by
      intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
      exact hi (hb hji ▸ hj)
    simp only [hφ]
    rw [hoff (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)) hbi, hst i hi]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, hk, hgk, hlo, hhi⟩ := hon (b i) (Finset.mem_image_of_mem b hi)
    obtain ⟨κ, hκ, hbκ⟩ := hray i hi
    rw [hc] at hgk
    rw [hc, hR] at hlo hhi
    simp only [hφ]
    refine ⟨k * κ, mul_pos hk hκ, ?_, hlo, hhi⟩
    rw [hgk, hbκ, smul_smul]

/-- Relabelling along rays does not change radial completions. If `b` and `a` are injective (`hb`, `ha`), the two configurations `Finset.univ.image b` and `Finset.univ.image a` have the same centre (`hc`) and radius (`hR`), non-movers stay put (`hst`), and each mover `i ∈ movers` lies on its ray from the centre of the `a`-configuration at a positive scalar multiple (`hray`), then the radial completions for `movers.image b` in the `b`-configuration equal those for `movers.image a` in the `a`-configuration. -/
theorem pcrit_rc_eq {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    radialCompletions (Finset.univ.image b) (movers.image b) =
      radialCompletions (Finset.univ.image a) (movers.image a) := by
  refine Set.Subset.antisymm (pcrit_rc_sub hb ha movers hc hR hst hray)
    (pcrit_rc_sub ha hb movers hc.symm hR.symm (fun i hi => (hst i hi).symm) ?_)
  intro i hi
  obtain ⟨κ, hκ, hbκ⟩ := hray i hi
  refine ⟨κ⁻¹, inv_pos.2 hκ, ?_⟩
  rw [hc, hbκ, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
