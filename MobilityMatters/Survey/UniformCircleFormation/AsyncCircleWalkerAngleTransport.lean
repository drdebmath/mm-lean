module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcThetaInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcSeqMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextMem

@[expose] public section

/-!
# UCF ASYNC: angle sequences under a positive radial set bijection

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemmas 5.3.7–5.3.8 | `walkers_radial_mu` | PROVED |

Proof notes. A positive scalar keeps `Complex.arg` around the common centre, hence the clockwise
angles `cw`; on a non-co-radial set `cw` from a point has no ties, so the image map conjugates the
clockwise successor `cwNext` and its iterates `cwSeq`; positive scalars keep the unoriented angles
`theta` (`InnerProductGeometry.angle_smul_left_of_pos`). So `alphaSeq`, `betaSeq` and `mu` agree.
The `wat_` helpers restate the `fc_` successor facts of `AsyncCircleFrameClasses` (outside the
import closure of `AsyncCirclePhases`); the argument follows `radial_alphaSeq`
(`AsyncCircleCautiousEntry`). The hypothesis `hS` is not needed by the proof.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle `cw c a a` from a point `a` to itself around `c` is `0`: `argAt c a - argAt c a` is zero, and `toIcoMod` sends `0` to `0` (`ucf_tm_zero`). -/
theorem wat_cw_self (c a : P) : cw c a a = 0 := by
  unfold cw; rw [sub_self]; exact ucf_tm_zero

/-- Thin application of `ucf_eq_of_cw_eq_zero` (`Shared/FcInj`). -/
theorem wat_inj {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) a b = 0) : a = b :=
  ucf_eq_of_cw_eq_zero hC ha hb h

/-- Under `hC : ¬ IsCoRadial S`, a point `a ∈ S` that differs from another point `b ∈ S` is not the centre `center S`: if `a = center S` then `a - center S = 0`, so `a` and `b` satisfy `CoRadialWith S a b`, contradicting `¬ IsCoRadial S`. -/
theorem wat_ne_center {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : a ≠ center S := by
  intro h
  exact hC ⟨a, ha, b, hb, hab, by rw [h, sub_self]; exact SameRay.zero_left _⟩

/-- Clockwise angles from a fixed point separate the points of a non-co-radial set. -/
theorem wat_theta_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) x a = cw (center S) x b) : a = b := by
  exact ucf_theta_inj hC ha hb h

/-- If `S.erase y` is nonempty (`h`), then `cwNext S y` is a point of `S.erase y` and minimises the clockwise angle `cw (center S) y` among the points of `S.erase y`; thin application of `ucf_next_spec`. -/
theorem wat_next_spec {S : Finset P} {y : P} (h : (S.erase y).Nonempty) :
    cwNext S y ∈ S.erase y ∧ ∀ z ∈ S.erase y, cw (center S) y (cwNext S y) ≤ cw (center S) y z :=
  ucf_next_spec h

/-- If `S.erase y` is empty (`h : ¬ (S.erase y).Nonempty`), the fallback branch of `cwNext` returns `y`, so `cwNext S y = y`. -/
theorem wat_next_self {S : Finset P} {y : P} (h : ¬ (S.erase y).Nonempty) : cwNext S y = y := by
  unfold cwNext; rw [dite_eq_right h]

/-- Thin application of `ucf_next_mem` (`Shared/FcNextMem`). -/
theorem wat_next_mem {S : Finset P} {y : P} (hy : y ∈ S) : cwNext S y ∈ S :=
  ucf_next_mem hy

/-- One step of the iterate `cwSeq S x i = (cwNext S)^[i] x` applies `cwNext S` to its current point: `cwSeq S x (i + 1) = cwNext S (cwSeq S x i)`, by `Function.iterate_succ_apply'`. -/
theorem wat_seq_succ (S : Finset P) (x : P) (i : ℕ) :
    cwSeq S x (i + 1) = cwNext S (cwSeq S x i) :=
  Function.iterate_succ_apply' _ _ _

/-- Every point of the clockwise sequence stays in `S`: if `x ∈ S` (`hx`), then `cwSeq S x i ∈ S` for every `i : ℕ`, because `cwNext S` maps `S` into `S` (`ucf_next_mem`). -/
theorem wat_seq_mem {S : Finset P} {x : P} (hx : x ∈ S) (i : ℕ) : cwSeq S x i ∈ S :=
  ucf_seq_mem hx i

/-- In a non-co-radial set `S` (`hC : ¬ IsCoRadial S`), the clockwise angle from `y` separates the points of `S` (`wat_theta_inj`), so if `m ∈ S.erase y` (`hm`) attains the minimum of `cw (center S) y` over `S.erase y` (`hmin`), then the minimiser `cwNext S y` equals `m`. -/
theorem wat_next_eq {S : Finset P} (hC : ¬ IsCoRadial S) {y m : P} (hm : m ∈ S.erase y)
    (hmin : ∀ z ∈ S.erase y, cw (center S) y m ≤ cw (center S) y z) : cwNext S y = m := by
  obtain ⟨h1, h2⟩ := wat_next_spec ⟨m, hm⟩
  have e : cw (center S) y (cwNext S y) = cw (center S) y m := le_antisymm (h2 m hm) (hmin _ h1)
  exact wat_theta_inj hC (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase hm) e

/-- Let `g` map `S` bijectively onto `T` (`himg : S.image g = T` and `hinj : Set.InjOn g (S : Set P)`), with a common centre `hc : center T = center S`, and let `g` send each `x ∈ S` to a positive scalar multiple of `x - center S` from that centre (`hray`). If `S` and `T` are non-co-radial (`hS`, `hT`) and `2 ≤ S.card` (`h2`), then `g` preserves the clockwise angles `cw`, the clockwise successor `cwNext`, its iterates `cwSeq` and the angles `theta`, hence `alphaSeq` and `betaSeq`; therefore `mu T (g x) = mu S x` for every `x ∈ S`. The proof clears `hS`, which it does not need. -/
theorem walkers_radial_mu {S T : Finset P} {g : P → P}
    (hc : center T = center S) (hS : ¬ IsCoRadial S) (hT : ¬ IsCoRadial T)
    (h2 : 2 ≤ S.card) (himg : S.image g = T) (hinj : Set.InjOn g (S : Set P))
    (hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ g x - center S = t • (x - center S)) :
    ∀ x ∈ S, mu T (g x) = mu S x := by
  clear hS
  have hcard : T.card = S.card := by
    rw [← himg]; exact Finset.card_image_of_injOn hinj
  have hgS : ∀ x ∈ S, g x ∈ T := fun x hx => by
    rw [← himg]; exact Finset.mem_image_of_mem _ hx
  have harg : ∀ x ∈ S, argAt (center S) (g x) = argAt (center S) x := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hray x hx
    have hz : (⟨(g x - center S).ofLp 0, (g x - center S).ofLp 1⟩ : ℂ) =
        (t : ℂ) * ⟨(x - center S).ofLp 0, (x - center S).ofLp 1⟩ := by
      rw [hxt]; apply Complex.ext <;> simp
    unfold argAt
    rw [hz, Complex.arg_real_mul _ ht]
  have hcwg : ∀ a ∈ S, ∀ b ∈ S, cw (center S) (g a) (g b) = cw (center S) a b := by
    intro a ha b hb
    unfold cw
    rw [harg a ha, harg b hb]
  have hnext : ∀ y ∈ S, cwNext T (g y) = g (cwNext S y) := by
    intro y hy
    have he : (S.erase y).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy]; omega)
    obtain ⟨hm, hmin⟩ := wat_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply wat_next_eq hT
    · exact Finset.mem_erase.2 ⟨fun h => hmy (hinj hmS hy h), hgS _ hmS⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      rw [← himg] at hz'T
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzy : z ≠ y := fun h => hz'ne (by rw [h])
      rw [hc, hcwg y hy _ hmS, hcwg y hy z hz]
      exact hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  have htheta : ∀ a ∈ S, ∀ b ∈ S, theta T (g a) (g b) = theta S a b := by
    intro a ha b hb
    obtain ⟨s, hs, has⟩ := hray a ha
    obtain ⟨t, ht, hbt⟩ := hray b hb
    unfold theta EuclideanGeometry.angle
    rw [hc]
    simp only [vsub_eq_sub]
    rw [has, hbt, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  intro x hx
  have hseq : ∀ k, cwSeq T (g x) k = g (cwSeq S x k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [wat_seq_succ, wat_seq_succ, ih, hnext _ (wat_seq_mem hx k)]
  have halpha : alphaSeq T (g x) = alphaSeq S x := by
    apply List.ext_getElem
    · simp [alphaSeq, hcard]
    · intro i h1 h2
      simp only [alphaSeq, List.getElem_ofFn]
      rw [hseq, hseq, htheta _ (wat_seq_mem hx _) _ (wat_seq_mem hx _)]
  unfold mu betaSeq
  rw [halpha]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
