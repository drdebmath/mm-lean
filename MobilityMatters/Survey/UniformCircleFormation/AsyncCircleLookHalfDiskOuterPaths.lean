module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfCrossZero
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfChord
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfParallel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfAnglePos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CbrfEqOfAngle

@[expose] public section

/-!
# UCF ASYNC (#1272): Half-disk transfer geometry and safe Looks

| Source | Lean name | Status |
| --- | --- | --- |
| Procedure Half-disk and Lemma 5.3.6 | `HalfDiskTransferState` | DEFINITION |
| Lemma 5.3.6, outer transfer safety | `halfDisk_transfer_look_safe` | PROVED |
| Lemma 5.3.6, first SED/3 entry | `halfDisk_transfer_to_inner_inv` | PROVED |

Proof (helpers `hdo_*`, static data `HDCtx`). Every principal line passes through the antipodal
anchors (`hdo_principal`), so off-line robots lie strictly on one side (`hdo_side`) and an anchor of
case B is `±(x a - o)` (`hdo_line`, `hdo_anchor`: its `antiFoot` is at a third of it). Along an off-line
chord to `antiFoot e` the angle from `e` strictly decreases (`hdo_chord_angle`, `hdo_chord`); equal
angles on one side give one ray (`hdo_eq_of_angle`). Hence two off-line transfers cannot target one
anchor (`hdo_two_closest`), and the chord interior meets no ray of another path (`hdo_core`); a radial
transfer by the closest robot of its ray meets no other path (`hdo_radial_free`); the endpoint is free
(`hdo_endpoint`, using that no robot is in `SED/3`). The fresh Look runs case A, case B or stays
(`hdo_fresh`: Regular stays, Pre-regular excluded by hypothesis, the turn case is impossible with no
robot in `SED/3`). Nothing is claimed about the first `SED/3` entry being frozen.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A Half-disk state before any turn off the principal line has been chosen.
A case-B chord can cross into `SED/3` before reaching its target ray. -/
def HalfDiskTransferState {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (s : ℕ) : Prop :=
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  IsHalfDisk S ∧ ¬ IsCentral S ∧ 0 < radius S ∧
    ∃ a b, Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
      ∀ i, path s i = {x i} ∨
        (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
          path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
          ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
        ∃ e, CentralHalfCaseB S x (path s) (x a - o) i e


/-! ## Helpers: plane vectors, angles from a principal ray, chords -/

/-- The angular distance `theta S a b` is the inner-product angle between the displacement vectors `a - center S` and `b - center S` from the centre of `SED(S)`. No hypothesis on `S`, `a` or `b` is needed: the equality is definitional. -/
theorem hdo_theta (S : Finset P) (a b : P) :
    theta S a b = InnerProductGeometry.angle (a - center S) (b - center S) := rfl

/-- Scaling the second argument of `cross` by the real scalar `c` scales the cross product by `c`. No hypothesis on `w`, `v` or `c` is needed. -/
theorem hdo_cross_smul (w v : P) (c : ℝ) : cross w (c • v) = c * cross w v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scaling the second argument of `dot` by the real scalar `c` scales the dot product by `c`. No hypothesis on `w`, `v` or `c` is needed. -/
theorem hdo_dot_smul (w v : P) (c : ℝ) : dot w (c • v) = c * dot w v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

/-- The cross product of a vector `w` with itself is zero. No hypothesis on `w` is needed. -/
theorem hdo_cross_self (w : P) : cross w w = 0 := by
  simp only [cross]; ring

/-- Negating the first argument of `cross` negates the cross product. No hypothesis on `w` or `v` is needed. -/
theorem hdo_cross_neg_left (w v : P) : cross (-w) v = -cross w v := by
  simp only [cross, PiLp.neg_apply]; ring

/-- Negating the second argument of `cross` negates the cross product. No hypothesis on `w` or `v` is needed. -/
theorem hdo_cross_neg_right (w v : P) : cross w (-v) = -cross w v := by
  simp only [cross, PiLp.neg_apply]; ring

/-- The cross product is antisymmetric: swapping the arguments negates it. No hypothesis on `w` or `v` is needed. -/
theorem hdo_cross_comm (w v : P) : cross w v = -cross v w := by
  simp only [cross]; ring

/-- The cross product is additive in its second argument: `cross` of `w` with the difference `a - b` is the difference of the two cross products. No hypothesis on `w`, `a` or `b` is needed. -/
theorem hdo_cross_sub (w a b : P) : cross w (a - b) = cross w a - cross w b := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The dot product is additive in its second argument: `dot` of `w` with the difference `a - b` is the difference of the two dot products. No hypothesis on `w`, `a` or `b` is needed. -/
theorem hdo_dot_sub (w a b : P) : dot w (a - b) = dot w a - dot w b := by
  simp only [dot, PiLp.sub_apply]; ring

/-- Thin application of the shared `ucf_cross_zero` (Shared/CbrfCrossZero.lean). -/
theorem hdo_cross_zero (w : P) : cross w 0 = 0 := ucf_cross_zero w

/-- Alias of `ucf_norm_sq`, kept for the files that still use this name. -/
alias hdo_norm_sq := ucf_norm_sq

/-- The cosine of the inner-product angle between `w` and `v` is their dot product divided by the product of their norms. No hypothesis on `w` or `v` is needed. -/
theorem hdo_cos (w v : P) :
    Real.cos (InnerProductGeometry.angle w v) = dot w v / (‖w‖ * ‖v‖) := by
  rw [InnerProductGeometry.cos_angle, inner_eq_dot]

/-- The Lagrange identity for `cross` and `dot`: the sum of the squared cross product and the squared dot product equals the product of the squared norms `dot w w` and `dot v v`. No hypothesis on `w` or `v` is needed. -/
theorem hdo_id (w v : P) : cross w v ^ 2 + dot w v ^ 2 = dot w w * dot v v := by
  simp only [cross, dot]; ring

/-- The dot product of a nonzero vector `w` with itself is strictly positive, under the sole hypothesis `hw : w ≠ 0`. -/
theorem hdo_dot_pos {w : P} (hw : w ≠ 0) : 0 < dot w w := by
  rw [← ucf_norm_sq]; exact pow_pos (norm_pos_iff.2 hw) 2

/-- Thin application of the shared `ucf_parallel` (Shared/CbrfParallel.lean). -/
theorem hdo_parallel {u X : P} (hu : u ≠ 0) (h : cross u X = 0) :
    X = (dot u X / dot u u) • u := ucf_parallel hu h

/-- Thin application of the shared `ucf_angle_pos` (Shared/CbrfAnglePos.lean). -/
theorem hdo_angle_pos {w v : P} (hc : cross w v ≠ 0) :
    0 < InnerProductGeometry.angle w v := ucf_angle_pos hc

theorem hdo_angle_zero {w v : P} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (h : v = r • w) :
    InnerProductGeometry.angle w v = 0 := by
  rw [h, InnerProductGeometry.angle_smul_right_of_pos _ _ hr, InnerProductGeometry.angle_self hw]

theorem hdo_angle_sameRay {w v v' : P} (h : SameRay ℝ v v') (hv : v ≠ 0) (hv' : v' ≠ 0) :
    InnerProductGeometry.angle w v = InnerProductGeometry.angle w v' := by
  obtain ⟨k, hk, he⟩ := h.exists_pos_left hv hv'
  rw [← he, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]

/-- Thin application of the shared `ucf_eq_of_angle` (Shared/CbrfEqOfAngle.lean). -/
theorem hdo_eq_of_angle {w p q : P} (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : 0 < cross w p * cross w q)
    (h : InnerProductGeometry.angle w p = InnerProductGeometry.angle w q) :
    ‖q‖ • p = ‖p‖ • q := ucf_eq_of_angle hw hp hq hs h

/-- Thin application of the shared `ucf_chord_angle` (Shared/CbrfChord.lean). -/
theorem hdo_chord_angle {w v : P} {α β : ℝ} (hw : w ≠ 0) (hc : cross w v ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) :
    InnerProductGeometry.angle w (α • v + β • w) < InnerProductGeometry.angle w v :=
  ucf_chord_angle hw hc hα hβ

/-- Thin application of the shared `ucf_chord` (Shared/CbrfChord.lean). -/
theorem hdo_chord {o p A q w : P} {k : ℝ} (hw : w ≠ 0) (hk : 0 < k) (hA : A - o = k • w)
    (hp : cross w (p - o) ≠ 0) (hq : q ∈ segment ℝ p A) :
    q = p ∨ q = A ∨ (0 < cross w (q - o) * cross w (p - o) ∧
      InnerProductGeometry.angle w (q - o) < InnerProductGeometry.angle w (p - o)) :=
  ucf_chord hw hk hA hp hq

/-- A point of a radial transfer path from outside `SED/3` is a positive multiple, at most one,
of the start. -/
theorem hdo_radial {S : Finset P} {p q : P} (hp : p ≠ center S) (hout : ¬ InSED3 S p)
    (hR : 0 < radius S) (hq : q ∈ segment ℝ p (antiFoot S p)) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ q - center S = l • (p - center S) := by
  unfold InSED3 at hout; push Not at hout
  have hd : 0 < dist p (center S) := dist_pos.2 hp
  have hc1 : radius S / 3 / dist p (center S) < 1 := by rw [div_lt_one hd]; exact hout
  have hc0 : 0 < radius S / 3 / dist p (center S) := div_pos (div_pos hR (by norm_num)) hd
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  refine ⟨1 - t + t * (radius S / 3 / dist p (center S)), by nlinarith, by nlinarith, ?_⟩
  simp only [antiFoot]
  module

theorem hdo_principal {S : Finset P} {ea eb v : P} (hea : ea ∈ S) (heb : eb ∈ S)
    (hab : ea - center S = -(eb - center S)) (hu : ea - center S ≠ 0) (hv : IsPrincipalDir S v) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • (ea - center S) := by
  obtain ⟨hv0, hvS⟩ := hv
  have h1 := hvS ea hea
  have h2 := hvS eb heb
  have hb : eb - center S = -(ea - center S) := by rw [hab, neg_neg]
  rw [hb, hdo_cross_neg_right] at h2
  have h0 : cross (ea - center S) v = 0 := by rw [hdo_cross_comm]; linarith
  have hpar := hdo_parallel hu h0
  refine ⟨_, ?_, hpar⟩
  intro hc0; rw [hc0, zero_smul] at hpar; exact hv0 hpar

theorem hdo_pm_iff {u w z : P} (hw : w = u ∨ w = -u) : cross w z = 0 ↔ cross u z = 0 := by
  rcases hw with rfl | rfl
  · rfl
  · rw [hdo_cross_neg_left, neg_eq_zero]

theorem hdo_pm_mul {u w z z' : P} (hw : w = u ∨ w = -u) :
    cross w z * cross w z' = cross u z * cross u z' := by
  rcases hw with rfl | rfl
  · rfl
  · rw [hdo_cross_neg_left, hdo_cross_neg_left]; ring

theorem hdo_ww {u w w2 : P} (hw : w = u ∨ w = -u) (hw2 : w2 = u ∨ w2 = -u) :
    w2 = w ∨ w2 = -w := by
  rcases hw with rfl | rfl <;> rcases hw2 with rfl | rfl
  · left; rfl
  · right; rfl
  · right; rw [neg_neg]
  · left; rfl

theorem hdo_cross_ww {u w w2 : P} (hw : w = u ∨ w = -u) (hw2 : w2 = u ∨ w2 = -u) :
    cross w w2 = 0 := by
  rcases hw with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
    simp only [hdo_cross_neg_left, hdo_cross_neg_right, hdo_cross_self, neg_zero]

/-- The static Half-disk transfer data at one time. -/
structure HDCtx {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) (a b : Fin n) :
    Prop where
  memS : ∀ k, x k ∈ S
  surj : ∀ z ∈ S, ∃ k, x k = z
  memP : ∀ k, x k ∈ p k
  disj : ∀ i j, i ≠ j → Disjoint (p i) (p j)
  ne_o : ∀ k, x k ≠ center S
  hR : 0 < radius S
  anti : Antipodal S (x a) (x b)
  pa : p a = {x a}
  pb : p b = {x b}
  side : ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ S, c * cross (x a - center S) (z - center S) ≤ 0
  disk : ∀ z ∈ S, dist z (center S) ≤ radius S
  cls : ∀ i, p i = {x i} ∨
    (cross (x a - center S) (x i - center S) = 0 ∧ ¬ InSED3 S (x i) ∧
      p i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
      ∀ k, k ≠ i → SameRay ℝ (x k - center S) (x i - center S) →
        dist (x i) (center S) < dist (x k) (center S)) ∨
    ∃ e, CentralHalfCaseB S x p (x a - center S) i e

theorem hdo_inj {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {i j : Fin n} (hij : i ≠ j) : x i ≠ x j := by
  intro he
  have hj := h.memP j
  rw [← he] at hj
  exact Set.disjoint_left.1 (h.disj i j hij) (h.memP i) hj

theorem hdo_u {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) : ‖x a - center S‖ = radius S := by
  rw [← dist_eq_norm]; exact h.anti.1

theorem hdo_u0 {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) : x a - center S ≠ 0 := by
  intro h0; have h1 := hdo_u h; rw [h0, norm_zero] at h1; linarith [h.hR]

/-- A point of `SEC` on the principal line is one of the two anchors. -/
theorem hdo_line {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {e : P} (he : OnSEC S e)
    (hce : cross (x a - center S) (e - center S) = 0) :
    e - center S = x a - center S ∨ e - center S = -(x a - center S) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, e - center S = t • (x a - center S) :=
    ⟨_, hdo_parallel (hdo_u0 h) hce⟩
  have hn : ‖e - center S‖ = radius S := by rw [← dist_eq_norm]; exact he
  rw [ht, norm_smul, hdo_u h, Real.norm_eq_abs] at hn
  have h1 : |t| = 1 := by
    have h2 : (|t| - 1) * radius S = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h0 | h0
    · linarith
    · linarith [h.hR]
  rcases (abs_eq zero_le_one).1 h1 with h2 | h2
  · left; rw [ht, h2, one_smul]
  · right; rw [ht, h2, neg_one_smul]

theorem hdo_anchor {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {e : P} (he : OnSEC S e)
    (hce : cross (x a - center S) (e - center S) = 0) :
    e - center S ≠ 0 ∧ antiFoot S e - center S = (1 / 3 : ℝ) • (e - center S) := by
  refine ⟨?_, ?_⟩
  · rcases hdo_line h he hce with h1 | h1 <;> rw [h1]
    · exact hdo_u0 h
    · exact neg_ne_zero.2 (hdo_u0 h)
  · have hR := h.hR.ne'
    have h3 : radius S / 3 / radius S = 1 / 3 := by field_simp
    unfold antiFoot
    rw [show dist e (center S) = radius S from he, h3, add_sub_cancel_left]

theorem hdo_side {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {i j : Fin n} (hi : cross (x a - center S) (x i - center S) ≠ 0)
    (hj : cross (x a - center S) (x j - center S) ≠ 0) :
    0 < cross (x a - center S) (x i - center S) * cross (x a - center S) (x j - center S) := by
  obtain ⟨c, hc, hS⟩ := h.side
  have a1 := hS _ (h.memS i)
  have a2 := hS _ (h.memS j)
  have b1 := lt_of_le_of_ne a1 (mul_ne_zero hc hi)
  have b2 := lt_of_le_of_ne a2 (mul_ne_zero hc hj)
  have hp := mul_pos_of_neg_of_neg b1 b2
  by_contra hn; push Not at hn
  have h3 := mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg c, hn⟩)
  nlinarith

theorem hdo_pt_ne {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) (i : Fin n) {q : P} (hq : q ∈ p i) : q ≠ center S := by
  rcases h.cls i with hs | ⟨-, hout, hsub, -⟩ | ⟨e, -, he, hce, hci, hsub, -⟩
  · rw [hs, Set.mem_singleton_iff] at hq; rw [hq]; exact h.ne_o i
  · obtain ⟨l, hl, -, hql⟩ := hdo_radial (h.ne_o i) hout h.hR (hsub hq)
    intro hqo; rw [hqo, sub_self] at hql
    exact h.ne_o i (sub_eq_zero.1 ((smul_eq_zero.1 hql.symm).resolve_left hl.ne'))
  · obtain ⟨hw, hA⟩ := hdo_anchor h he hce
    have hcw : cross (e - center S) (x i - center S) ≠ 0 := by
      rwa [Ne, hdo_pm_iff (hdo_line h he hce)]
    rcases hdo_chord hw (by norm_num) hA hcw (hsub hq) with h1 | h1 | ⟨h1, -⟩
    · rw [h1]; exact h.ne_o i
    · intro hqo; rw [h1] at hqo; rw [hqo, sub_self] at hA
      exact hw ((smul_eq_zero.1 hA.symm).resolve_left (by norm_num))
    · intro hqo; rw [hqo, sub_self, hdo_cross_zero, zero_mul] at h1; exact lt_irrefl _ h1

/-- Two off-line robots cannot both be the angularly closest to one anchor (ties broken by
distance): they are on one side of the principal line, so they would coincide. -/
theorem hdo_two_closest {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    {a b : Fin n} (h : HDCtx S x p a b) {i j : Fin n} (hij : i ≠ j) {e : P} (he : OnSEC S e)
    (hce : cross (x a - center S) (e - center S) = 0)
    (hi : cross (x a - center S) (x i - center S) ≠ 0)
    (hj : cross (x a - center S) (x j - center S) ≠ 0)
    (hcli : ∀ k, k ≠ i → x k ≠ e → theta S e (x i) ≤ theta S e (x k) ∧
      (theta S e (x k) = theta S e (x i) → dist (x i) (center S) ≤ dist (x k) (center S)))
    (hclj : ∀ k, k ≠ j → x k ≠ e → theta S e (x j) ≤ theta S e (x k) ∧
      (theta S e (x k) = theta S e (x j) → dist (x j) (center S) ≤ dist (x k) (center S))) :
    False := by
  have hxi : x i ≠ e := fun h' => hi (by rw [h']; exact hce)
  have hxj : x j ≠ e := fun h' => hj (by rw [h']; exact hce)
  obtain ⟨a1, a2⟩ := hcli j hij.symm hxj
  obtain ⟨b1, b2⟩ := hclj i hij hxi
  have heq : theta S e (x j) = theta S e (x i) := le_antisymm b1 a1
  have hd1 := a2 heq
  have hd2 := b2 heq.symm
  have hw := hdo_line h he hce
  have hs := hdo_side h hi hj
  rw [← hdo_pm_mul hw] at hs
  rw [hdo_theta, hdo_theta] at heq
  have h1 := hdo_eq_of_angle (hdo_anchor h he hce).1 (sub_ne_zero.2 (h.ne_o i))
    (sub_ne_zero.2 (h.ne_o j)) hs heq.symm
  have hn : ‖x j - center S‖ = ‖x i - center S‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; linarith
  rw [hn] at h1
  have hpos : ‖x i - center S‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h.ne_o i))
  have h2 := smul_right_injective P hpos h1
  exact hdo_inj h hij (sub_left_injective h2)

/-- The interior of an off-line transfer chord meets no ray of another path. -/
theorem hdo_core {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {i j : Fin n} (hij : i ≠ j) {e q q' : P} (he : OnSEC S e)
    (hce : cross (x a - center S) (e - center S) = 0)
    (hci : cross (x a - center S) (x i - center S) ≠ 0)
    (hcl : ∀ k, k ≠ i → x k ≠ e → theta S e (x i) ≤ theta S e (x k) ∧
      (theta S e (x k) = theta S e (x i) → dist (x i) (center S) ≤ dist (x k) (center S)))
    (hq : q ∈ segment ℝ (x i) (antiFoot S e)) (hqi : q ≠ x i) (hqA : q ≠ antiFoot S e)
    (hq' : q' ∈ p j) (hsr : SameRay ℝ (q - center S) (q' - center S)) : False := by
  have hwu := hdo_line h he hce
  obtain ⟨hw, hA⟩ := hdo_anchor h he hce
  have hcw : cross (e - center S) (x i - center S) ≠ 0 := by rwa [Ne, hdo_pm_iff hwu]
  rcases hdo_chord hw (by norm_num) hA hcw hq with h1 | h1 | ⟨hside, hang⟩
  · exact hqi h1
  · exact hqA h1
  have hcq : cross (e - center S) (q - center S) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hside; exact lt_irrefl _ hside
  have hq0 : q - center S ≠ 0 := by intro h0; rw [h0, hdo_cross_zero] at hcq; exact hcq rfl
  have hq'0 : q' - center S ≠ 0 := sub_ne_zero.2 (hdo_pt_ne h j hq')
  obtain ⟨m, hm, hmq⟩ := hsr.exists_pos_left hq0 hq'0
  have hang' : InnerProductGeometry.angle (e - center S) (q' - center S) =
      InnerProductGeometry.angle (e - center S) (q - center S) := by
    rw [← hmq, InnerProductGeometry.angle_smul_right_of_pos _ _ hm]
  have hcq' : cross (e - center S) (q' - center S) ≠ 0 := by
    rw [← hmq, hdo_cross_smul]; exact mul_ne_zero hm.ne' hcq
  have hfin : ∀ k, k ≠ i → cross (x a - center S) (x k - center S) ≠ 0 →
      InnerProductGeometry.angle (e - center S) (x k - center S) ≤
        InnerProductGeometry.angle (e - center S) (q - center S) → False := by
    intro k hk hck hle
    have hxk : x k ≠ e := fun h' => hck (by rw [h']; exact hce)
    have h2 := (hcl k hk hxk).1
    rw [hdo_theta, hdo_theta] at h2
    linarith
  rcases h.cls j with hs | ⟨hl, hout, hsub, -⟩ | ⟨e2, -, he2, hce2, hcj, hsub2, hcl2⟩
  · rw [hs, Set.mem_singleton_iff] at hq'
    subst hq'
    apply hfin j hij.symm _ hang'.le
    rwa [Ne, ← hdo_pm_iff hwu]
  · obtain ⟨l, hl0, -, hql⟩ := hdo_radial (h.ne_o j) hout h.hR (hsub hq')
    apply hcq'; rw [hql, hdo_cross_smul, (hdo_pm_iff hwu).2 hl, mul_zero]
  · have hwu2 := hdo_line h he2 hce2
    obtain ⟨hw2, hA2⟩ := hdo_anchor h he2 hce2
    have hcw2 : cross (e2 - center S) (x j - center S) ≠ 0 := by rwa [Ne, hdo_pm_iff hwu2]
    rcases hdo_chord hw2 (by norm_num) hA2 hcw2 (hsub2 hq') with h2 | h2 | ⟨-, hang2⟩
    · subst h2
      exact hfin j hij.symm hcj hang'.le
    · apply hcq'; rw [h2, hA2, hdo_cross_smul, hdo_cross_ww hwu hwu2, mul_zero]
    · rcases hdo_ww hwu hwu2 with h3 | h3
      · have he' : e2 = e := sub_left_injective h3
        subst he'
        exact hdo_two_closest h hij he hce hci hcj hcl hcl2
      · rw [h3, InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_left] at hang2
        exact hfin j hij.symm hcj (by linarith)

/-- Ray clause of `CentralHalfInv` for one path. -/
theorem hdo_ray_one {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (h : HDCtx S x p a b) {i j : Fin n} (hij : i ≠ j) {q q' : P} (hq : q ∈ p i)
    (hq' : q' ∈ p j) (hsr : SameRay ℝ (q - center S) (q' - center S)) :
    SameRay ℝ (x i - center S) (q - center S) ∨
      ∃ e, CentralHalfCaseB S x p (x a - center S) i e ∧ q = antiFoot S e := by
  rcases h.cls i with hs | ⟨-, hout, hsub, -⟩ | ⟨e, hB⟩
  · left; rw [hs, Set.mem_singleton_iff] at hq; subst hq; exact SameRay.refl _
  · left
    obtain ⟨l, hl, -, hql⟩ := hdo_radial (h.ne_o i) hout h.hR (hsub hq)
    rw [hql]; exact SameRay.sameRay_pos_smul_right _ hl
  · by_cases hqi : q = x i
    · left; subst hqi; exact SameRay.refl _
    by_cases hqA : q = antiFoot S e
    · right; exact ⟨e, hB, hqA⟩
    exfalso
    obtain ⟨-, he, hce, hci, hsub, hcl⟩ := hB
    exact hdo_core h hij he hce hci hcl (hsub hq) hqi hqA hq' hsr

/-- A radial transfer of the closest robot of its ray meets no other path. -/
theorem hdo_radial_free {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    {a b : Fin n} (h : HDCtx S x p a b) {i j : Fin n} (hij : i ≠ j)
    (hci : cross (x a - center S) (x i - center S) = 0) (hout : ¬ InSED3 S (x i))
    (hcl : ∀ k, k ≠ i → SameRay ℝ (x k - center S) (x i - center S) →
      dist (x i) (center S) ≤ dist (x k) (center S))
    (hnB : ∀ e2, CentralHalfCaseB S x p (x a - center S) j e2 → x i ≠ e2)
    {q : P} (hq : q ∈ segment ℝ (x i) (antiFoot S (x i))) (hqj : q ∈ p j) : False := by
  obtain ⟨l, hl, hl1, hql⟩ := hdo_radial (h.ne_o i) hout h.hR hq
  have hi0 : x i - center S ≠ 0 := sub_ne_zero.2 (h.ne_o i)
  rcases h.cls j with hs | ⟨-, hout2, hsub, hlt⟩ | ⟨e2, hB⟩
  · rw [hs, Set.mem_singleton_iff] at hqj
    subst hqj
    have hsr : SameRay ℝ (x j - center S) (x i - center S) := by
      rw [hql]; exact (SameRay.sameRay_pos_smul_right _ hl).symm
    have h1 := hcl j hij.symm hsr
    rw [dist_eq_norm, dist_eq_norm, hql, norm_smul, Real.norm_of_nonneg hl.le] at h1
    have hn : 0 < ‖x i - center S‖ := norm_pos_iff.2 hi0
    have hl' : l = 1 := by nlinarith
    rw [hl', one_smul] at hql
    exact hdo_inj h hij (sub_left_injective hql).symm
  · obtain ⟨l2, hl2, -, hql2⟩ := hdo_radial (h.ne_o j) hout2 h.hR (hsub hqj)
    have hsr : SameRay ℝ (x i - center S) (x j - center S) :=
      Or.inr (Or.inr ⟨l, l2, hl, hl2, by rw [← hql, ← hql2]⟩)
    have h1 := hlt i hij hsr
    have h2 := hcl j hij.symm hsr.symm
    linarith
  · have hxe := hnB e2 hB
    obtain ⟨-, he2, hce2, hcj, hsub2, hcl2⟩ := hB
    have hwu2 := hdo_line h he2 hce2
    obtain ⟨hw2, hA2⟩ := hdo_anchor h he2 hce2
    have hcw2 : cross (e2 - center S) (x j - center S) ≠ 0 := by rwa [Ne, hdo_pm_iff hwu2]
    have hqline : cross (e2 - center S) (q - center S) = 0 := by
      rw [hql, hdo_cross_smul, (hdo_pm_iff hwu2).2 hci, mul_zero]
    rcases hdo_chord hw2 (by norm_num) hA2 hcw2 (hsub2 hqj) with h2 | h2 | ⟨h2, -⟩
    · rw [h2] at hqline; exact hcw2 hqline
    · have e1 : l • (x i - center S) = (1 / 3 : ℝ) • (e2 - center S) := by
        rw [← hql, h2, hA2]
      have hxi : x i - center S = (l⁻¹ * (1 / 3)) • (e2 - center S) := by
        rw [← smul_smul, ← e1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
      have hang0 : theta S e2 (x i) = 0 := by
        rw [hdo_theta]; exact hdo_angle_zero hw2 (by positivity) hxi
      have h3 := (hcl2 i hij hxe).1
      rw [hang0, hdo_theta] at h3
      have hpos := hdo_angle_pos hcw2
      linarith
    · rw [hqline, zero_mul] at h2; exact lt_irrefl _ h2

/-- A robot on `SEC` and on the principal line holds a singleton path (it is an anchor). -/
theorem hdo_anchor_path {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    {a b : Fin n} (h : HDCtx S x p a b) {j : Fin n} (hj : OnSEC S (x j))
    (hcj : cross (x a - center S) (x j - center S) = 0) : p j = {x j} := by
  rcases hdo_line h hj hcj with h1 | h1
  · have h2 : x j = x a := sub_left_injective h1
    by_cases hja : j = a
    · subst hja; exact h.pa
    · exact absurd h2 (hdo_inj h hja)
  · have h3 : x b - center S = -(x a - center S) := by rw [h.anti.2.2, neg_neg]
    have h2 : x j = x b := sub_left_injective (h1.trans h3.symm)
    by_cases hjb : j = b
    · subst hjb; exact h.pb
    · exact absurd h2 (hdo_inj h hjb)

/-- The endpoint of a fresh off-line transfer lies on no other path. -/
theorem hdo_endpoint {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    {a b : Fin n} (h : HDCtx S x p a b) (hout : ∀ k, ¬ InSED3 S (x k)) {i j : Fin n}
    (hij : i ≠ j) {e : P} (he : OnSEC S e) (hce : cross (x a - center S) (e - center S) = 0)
    (hci : cross (x a - center S) (x i - center S) ≠ 0)
    (hcl : ∀ k, k ≠ i → x k ≠ e → theta S e (x i) ≤ theta S e (x k) ∧
      (theta S e (x k) = theta S e (x i) → dist (x i) (center S) ≤ dist (x k) (center S)))
    (hAj : antiFoot S e ∈ p j) : False := by
  have hwu := hdo_line h he hce
  obtain ⟨hw, hA⟩ := hdo_anchor h he hce
  have hcw : cross (e - center S) (x i - center S) ≠ 0 := by rwa [Ne, hdo_pm_iff hwu]
  have hcA : cross (x a - center S) (antiFoot S e - center S) = 0 := by
    rw [hA, hdo_cross_smul, hce, mul_zero]
  rcases h.cls j with hs | ⟨hl, hout2, hsub, -⟩ | ⟨e2, -, he2, hce2, hcj, hsub2, hcl2⟩
  · rw [hs, Set.mem_singleton_iff] at hAj
    apply hout j; rw [← hAj]; unfold InSED3
    rw [dist_eq_norm, hA, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, he]
    linarith
  · obtain ⟨l, hl0, -, hql⟩ := hdo_radial (h.ne_o j) hout2 h.hR (hsub hAj)
    have e1 : l • (x j - center S) = (1 / 3 : ℝ) • (e - center S) := by rw [← hql, hA]
    have hxj : x j - center S = (l⁻¹ * (1 / 3)) • (e - center S) := by
      rw [← smul_smul, ← e1, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
    by_cases hje : x j = e
    · have hpj := hdo_anchor_path h (by rw [hje]; exact he) hl
      rw [hpj, Set.mem_singleton_iff, hje] at hAj
      have h2 : (1 - 1 / 3 : ℝ) • (e - center S) = 0 := by
        rw [sub_smul, one_smul, ← hA, hAj, sub_self]
      exact hw ((smul_eq_zero.1 h2).resolve_left (by norm_num))
    · have hang0 : theta S e (x j) = 0 := by
        rw [hdo_theta]; exact hdo_angle_zero hw (by positivity) hxj
      have h3 := (hcl j hij.symm hje).1
      rw [hang0, hdo_theta] at h3
      have hpos := hdo_angle_pos hcw
      linarith
  · have hwu2 := hdo_line h he2 hce2
    obtain ⟨hw2, hA2⟩ := hdo_anchor h he2 hce2
    have hcw2 : cross (e2 - center S) (x j - center S) ≠ 0 := by rwa [Ne, hdo_pm_iff hwu2]
    rcases hdo_chord hw2 (by norm_num) hA2 hcw2 (hsub2 hAj) with h2 | h2 | ⟨h2, -⟩
    · exact hcj (by rw [← h2]; exact hcA)
    · rcases hdo_ww hwu hwu2 with h3 | h3
      · have he' : e2 = e := sub_left_injective h3
        subst he'
        exact hdo_two_closest h hij he hce hci hcj hcl hcl2
      · have e1 : (1 / 3 : ℝ) • (e - center S) = (1 / 3 : ℝ) • (-(e - center S)) := by
          rw [← hA, h2, hA2, h3]
        have e2' : (1 / 3 : ℝ) • (e - center S) + (1 / 3 : ℝ) • (e - center S) = 0 := by
          nth_rw 2 [e1]; rw [smul_neg, add_neg_cancel]
        rw [← add_smul] at e2'
        exact hw ((smul_eq_zero.1 e2').resolve_left (by norm_num))
    · rw [hA, hdo_cross_smul, hdo_cross_ww hwu2 hwu, mul_zero, zero_mul] at h2
      exact lt_irrefl _ h2

/-- A fresh Half-disk move (all robots outside `SED/3`) meets no pending path. -/
theorem hdo_fresh {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    {a b : Fin n} (h : HDCtx S x p a b) (hout : ∀ k, ¬ InSED3 S (x k)) {i j : Fin n}
    (hij : i ≠ j) {d q : P} (hd : d ∈ halfDiskDest S (x i)) (hq : q ∈ segment ℝ (x i) d)
    (hqj : q ∈ p j) : False := by
  obtain ⟨v, hv, hdv⟩ := hd
  obtain ⟨c, hc, rfl⟩ := hdo_principal (h.memS a) (h.memS b) h.anti.2.2 (hdo_u0 h) hv
  have hcv : ∀ z, cross (c • (x a - center S)) z = c * cross (x a - center S) z :=
    fun z => cross_smul_left c _ z
  unfold halfDiskMoves at hdv
  by_cases hA : HalfCaseA S (c • (x a - center S))
  · -- case A: all collinear, radial move of the closest robot of a ray
    rw [ite_eq_left hA] at hdv
    obtain ⟨σ, -, -, ⟨hxi, hmin⟩, hif⟩ := hdv
    rw [ite_eq_right (hout i)] at hif
    subst hif
    simp only [rayPts, Finset.mem_filter] at hxi
    obtain ⟨-, hxv, hxσ⟩ := hxi
    have hci : cross (x a - center S) (x i - center S) = 0 := by
      rw [hcv] at hxv; exact (mul_eq_zero.1 hxv).resolve_left hc
    refine hdo_radial_free h hij hci (hout i) ?_ ?_ hq hqj
    · intro k hk hsr
      apply hmin (x k)
      simp only [rayPts, Finset.mem_filter]
      obtain ⟨m, hm, hmk⟩ :=
        hsr.exists_pos_left (sub_ne_zero.2 (h.ne_o k)) (sub_ne_zero.2 (h.ne_o i))
      refine ⟨h.memS k, ?_, ?_⟩
      · have h1 := hxv; rw [← hmk, hdo_cross_smul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hm.ne'
      · have h1 := hxσ; rw [← hmk, hdo_dot_smul] at h1
        by_contra hneg; push Not at hneg
        nlinarith [mul_nonneg hm.le (neg_nonneg.2 hneg)]
    · intro e2 hB
      exfalso
      obtain ⟨-, -, -, hcj, -⟩ := hB
      apply hcj
      have h1 := hA.1 (x j) (h.memS j)
      rw [hcv] at h1; exact (mul_eq_zero.1 h1).resolve_left hc
  rw [ite_eq_right hA] at hdv
  by_cases hB : HalfCaseB S (c • (x a - center S))
  · -- case B: the angularly closest robot moves to the anchor's `SEC/3` point
    rw [ite_eq_left hB] at hdv
    obtain ⟨σ, hσ, -, e, he, heS, hxe, hclo, htie, rfl⟩ := hdv
    simp only [rayPts, Finset.mem_filter] at he
    obtain ⟨heS', hev, heσ⟩ := he
    have hce : cross (x a - center S) (e - center S) = 0 := by
      rw [hcv] at hev; exact (mul_eq_zero.1 hev).resolve_left hc
    have hwu := hdo_line h heS hce
    obtain ⟨hw, hA'⟩ := hdo_anchor h heS hce
    have hcl : ∀ k, k ≠ i → x k ≠ e → theta S e (x i) ≤ theta S e (x k) ∧
        (theta S e (x k) = theta S e (x i) → dist (x i) (center S) ≤ dist (x k) (center S)) :=
      fun k _ hk => ⟨hclo (x k) (h.memS k) hk, htie (x k) (h.memS k) hk⟩
    by_cases hci : cross (x a - center S) (x i - center S) = 0
    · obtain ⟨t, ht⟩ : ∃ t : ℝ, x i - center S = t • (e - center S) :=
        ⟨_, hdo_parallel hw ((hdo_pm_iff hwu).2 hci)⟩
      rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
      · exfalso
        apply hA
        have hpi : theta S e (x i) = Real.pi := by
          rw [hdo_theta, ht, InnerProductGeometry.angle_smul_right_of_neg _ _ ht0,
            InnerProductGeometry.angle_self_neg_of_nonzero hw]
        have hall : ∀ z ∈ S, z ≠ e → ∃ r : ℝ, r < 0 ∧ z - center S = r • (e - center S) := by
          intro z hz hze
          have h1 := hclo z hz hze
          rw [hpi] at h1
          have h2 : theta S e z = Real.pi := le_antisymm (InnerProductGeometry.angle_le_pi _ _) h1
          rw [hdo_theta] at h2
          exact (InnerProductGeometry.angle_eq_pi_iff.1 h2).2
        refine ⟨fun z hz => ?_, σ, hσ, ?_⟩
        · by_cases hze : z = e
          · rw [hze]; exact hev
          · obtain ⟨r, -, hr⟩ := hall z hz hze
            rw [hr, hdo_cross_smul, hev, mul_zero]
        · have hsub : rayPts S (c • (x a - center S)) σ ⊆ {e} := by
            intro z hz
            simp only [rayPts, Finset.mem_filter] at hz
            rw [Finset.mem_singleton]
            by_contra hze
            obtain ⟨r, hr, hzr⟩ := hall z hz.1 hze
            have h1 := hz.2.2
            rw [hzr, hdo_dot_smul] at h1
            nlinarith [mul_pos_of_neg_of_neg hr hr]
          calc (rayPts S (c • (x a - center S)) σ).card ≤ ({e} : Finset P).card :=
                Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton e
            _ < 3 := by norm_num
      · exact h.ne_o i (sub_eq_zero.1 (by rw [ht, ht0, zero_smul]))
      · have hd : dist (x i) (center S) = t * radius S := by
          rw [dist_eq_norm, ht, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm, heS]
        have hAi : antiFoot S (x i) - center S = (1 / 3 : ℝ) • (e - center S) := by
          have hR := h.hR.ne'
          have ht' := ht0.ne'
          unfold antiFoot
          rw [hd, ht, smul_smul, add_sub_cancel_left]
          congr 1
          field_simp
        have hAe : antiFoot S e = antiFoot S (x i) := sub_left_injective (hA'.trans hAi.symm)
        rw [hAe] at hq
        refine hdo_radial_free h hij hci (hout i) ?_ ?_ hq hqj
        · intro k hk hsr
          by_cases hke : x k = e
          · rw [hke, show dist e (center S) = radius S from heS]
            exact h.disk _ (h.memS i)
          · have hθ : theta S e (x k) = theta S e (x i) := by
              rw [hdo_theta, hdo_theta]
              exact hdo_angle_sameRay hsr (sub_ne_zero.2 (h.ne_o k)) (sub_ne_zero.2 (h.ne_o i))
            exact htie (x k) (h.memS k) hke hθ
        · intro e2 hB hie2
          obtain ⟨-, he2, hce2, -⟩ := hB
          rcases hdo_ww hwu (hdo_line h he2 hce2) with h3 | h3
          · exact hxe (hie2.trans (sub_left_injective h3))
          · have h4 : (t + 1) • (e - center S) = 0 := by
              rw [add_smul, one_smul, ← ht, hie2, h3, neg_add_cancel]
            rcases smul_eq_zero.1 h4 with h5 | h5
            · linarith
            · exact hw h5
    · by_cases hqi : q = x i
      · rw [hqi] at hqj
        exact Set.disjoint_left.1 (h.disj i j hij) (h.memP i) hqj
      by_cases hqA : q = antiFoot S e
      · rw [hqA] at hqj
        exact hdo_endpoint h hout hij heS hce hci hcl hqj
      · exact hdo_core h hij heS hce hci hcl hq hqi hqA hqj (SameRay.refl _)
  · -- the turn case needs a principal ray meeting `SED/3`
    exfalso
    apply hB
    refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
    simp only [rayPts, Finset.mem_filter] at hz
    obtain ⟨k, rfl⟩ := h.surj z hz.1
    exact hout k

/-- The transfer state gives the static data. -/
theorem hdo_mk {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (s : ℕ)
    (hmem : ∀ i, r.posAt s i ∈ path s i)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstate : HalfDiskTransferState r path s) :
    ∃ a b, HDCtx (cfgAt r s) (r.posAt s) (path s) a b ∧ IsHalfDisk (cfgAt r s) ∧
      ¬ IsCentral (cfgAt r s) ∧ 0 < radius (cfgAt r s) := by
  obtain ⟨hHD, hCen, hR, a, b, hab, hpa, hpb, hcls⟩ := hstate
  have hmemS : ∀ k, r.posAt s k ∈ cfgAt r s :=
    fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hu : ‖r.posAt s a - center (cfgAt r s)‖ = radius (cfgAt r s) := by
    rw [← dist_eq_norm]; exact hab.1
  have hu0 : r.posAt s a - center (cfgAt r s) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu; linarith
  refine ⟨a, b, ⟨hmemS, ?_, hmem, hD, ?_, hR, hab, hpa, hpb, ?_, ?_, hcls⟩, hHD, hCen, hR⟩
  · intro z hz
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hz
    exact ⟨k, hk⟩
  · intro k hk; apply hCen; unfold IsCentral; rw [← hk]; exact hmemS k
  · obtain ⟨v, hv⟩ := hHD
    obtain ⟨c, hc, rfl⟩ := hdo_principal (hmemS a) (hmemS b) hab.2.2 hu0 hv
    exact ⟨c, hc, fun z hz => by rw [← cross_smul_left]; exact hv.2 z hz⟩
  · exact fun z hz => (isSED_center ⟨_, hmemS a⟩).1 z hz

theorem halfDisk_transfer_look_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (laws : CentralHalfPathLaws r W Fs Cr path) (s : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstate : HalfDiskTransferState r path s)
    (hout : ∀ k, ¬ InSED3 (cfgAt r s) (r.posAt s k))
    (hpre : ¬ IsPreRegular (cfgAt r s)) :
    centralHalfSafe r path s := by
  clear hn
  intro i hidle hlook j hji
  obtain ⟨-, d, hd, hsub⟩ := laws.fresh s i hidle hlook
  obtain ⟨a, b, h, hHD, hCen, -⟩ := hdo_mk r path s (fun k => laws.pos_mem s k) hD hstate
  rw [Set.disjoint_left]
  intro q hq hqj
  have hq' := hsub hq
  have hstay : d = r.posAt s i → False := by
    intro hdx
    rw [hdx, segment_same, Set.mem_singleton_iff] at hq'
    rw [hq'] at hqj
    exact Set.disjoint_left.1 (h.disj i j hji.symm) (h.memP i) hqj
  unfold genDest orStay at hd
  split_ifs at hd with hne
  · unfold genStep at hd
    by_cases hReg : IsRegular (cfgAt r s)
    · rw [ite_eq_left hReg, Set.mem_singleton_iff] at hd; exact hstay hd
    rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hCen, ite_eq_left hHD] at hd
    exact hdo_fresh h hout hji.symm hd hq' hqj
  · rw [Set.mem_singleton_iff] at hd; exact hstay hd

theorem halfDisk_transfer_to_inner_inv {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (s : ℕ)
    (hmem : ∀ i, r.posAt s i ∈ path s i)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstate : HalfDiskTransferState r path s)
    (hin : ∃ k, InSED3 (cfgAt r s) (r.posAt s k)) :
    CentralHalfInv r path s s := by
  obtain ⟨a, b, h, hHD, hCen, hR⟩ := hdo_mk r path s hmem hD hstate
  dsimp only [CentralHalfInv]
  refine ⟨le_rfl, hHD, hCen, hR, rfl, rfl, hin, fun i q hq => hdo_pt_ne h i hq, a, b, h.anti,
    h.pa, h.pb, fun i j hij q hq q' hq' hsr =>
      ⟨hdo_ray_one h hij hq hq' hsr, hdo_ray_one h hij.symm hq' hq hsr.symm⟩, fun i => ?_⟩
  rcases h.cls i with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
