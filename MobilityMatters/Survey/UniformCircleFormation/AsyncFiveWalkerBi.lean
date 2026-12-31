module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteReflectInvol

@[expose] public section

/-!
# Five robots: the Bi-aperiodic walkers

Source: [Flocchini2017Uniform] (arXiv version), proof of Theorem 5.4.3 (pp. 73-75). Subtask of
#1257 (`fiveWalker_movable`, #731 part 5).

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, Bi-aperiodic walkers for `n = 5` (p. 73) | `fwm_bi_walkers` | PROVED |

Proof. `lcl_bi_axis` gives an axis `v` whose reflection `r` sends each point to the other member
of its analogy class. The two analogous antipodal points are `x` and `y = r x`. Two fixed points
of `r` on `SEC` are antipodal, so the three other points are not all fixed: one of them, `u`, is
swapped with `w = r u ∉ {x, y}`, and the fifth point is fixed. `u` and `w` are antipodal to no
point: not to `x`, `y` (they would equal `y`, `x`), not to themselves (radius `> 0`), not to the
fixed point (then `u` would be fixed), and not to each other (then `u - c` and `x - c` are both
orthogonal to `v`, so `u ∈ {x, y}`). Hence the walkers are `{u, w} = analogyClass u`, and the
antipodal pair `x, y` lies outside it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Two plane vectors with zero cross product and equal squared norm are equal or opposite. -/
private theorem fbw_pm {a b : P} (hc : cross a b = 0) (hn : dot a a = dot b b) :
    a = b ∨ a = -b := by
  simp only [cross, dot] at hc hn
  have key : ((a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2) *
      ((a.ofLp 0 + b.ofLp 0) ^ 2 + (a.ofLp 1 + b.ofLp 1) ^ 2) = 0 := by
    linear_combination (a.ofLp 0 * a.ofLp 0 + a.ofLp 1 * a.ofLp 1 -
      (b.ofLp 0 * b.ofLp 0 + b.ofLp 1 * b.ofLp 1)) * hn +
      4 * (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) * hc
  rcases mul_eq_zero.1 key with h | h
  · left
    have h0 : (a.ofLp 0 - b.ofLp 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
    have h1 : (a.ofLp 1 - b.ofLp 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a.ofLp 0 - b.ofLp 0), sq_nonneg (a.ofLp 1 - b.ofLp 1)]
    have e0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    exact mlg_pt_ext (by linarith) (by linarith)
  · right
    have h0 : (a.ofLp 0 + b.ofLp 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a.ofLp 0 + b.ofLp 0), sq_nonneg (a.ofLp 1 + b.ofLp 1)]
    have h1 : (a.ofLp 1 + b.ofLp 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a.ofLp 0 + b.ofLp 0), sq_nonneg (a.ofLp 1 + b.ofLp 1)]
    have e0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    exact mlg_pt_ext (by simp only [PiLp.neg_apply]; linarith)
      (by simp only [PiLp.neg_apply]; linarith)

/-- A point fixed by the reflection `reflect c v` lies on the axis: `p - c` is parallel to `v` (zero cross product). -/
private theorem fbw_fix_line {c v p : P} (h : reflect c v p = p) : cross v (p - c) = 0 := by
  have h0 := congrArg (fun x : P => x.ofLp 0) h
  have h1 := congrArg (fun x : P => x.ofLp 1) h
  simp only [reflect, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [cross, PiLp.sub_apply]
  linear_combination (v.ofLp 1 * h0 - v.ofLp 0 * h1) / 2

/-- For a nonzero axis direction `v`, a point `x` with `x - c` parallel to `v` is fixed by `reflect c v`. -/
private theorem fbw_line_fix {c v x : P} (hs : dot v v ≠ 0) (h : cross v (x - c) = 0) :
    reflect c v x = x := by
  have hK : 2 * dot (x - c) v / dot v v * dot v v = 2 * dot (x - c) v := div_mul_cancel₀ _ hs
  apply mlg_pt_ext
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    generalize 2 * dot (x - c) v / dot v v = K at hK ⊢
    apply mul_left_cancel₀ hs
    simp only [dot, cross, PiLp.sub_apply] at hK h ⊢
    linear_combination v.ofLp 0 * hK + 2 * v.ofLp 1 * h
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    generalize 2 * dot (x - c) v / dot v v = K at hK ⊢
    apply mul_left_cancel₀ hs
    simp only [dot, cross, PiLp.sub_apply] at hK h ⊢
    linear_combination v.ofLp 1 * hK - 2 * v.ofLp 0 * h

/-- For a nonzero axis direction `v`, the reflection `reflect c v` is an involution. -/
private theorem fbw_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y :=
  ucf_reflect_invol hs y

/-- If the reflection sends `z - c` to `-(z - c)`, then `z - c` is orthogonal to the axis direction `v` (nonzero). -/
private theorem fbw_anti_perp {c v z : P} (hs : dot v v ≠ 0)
    (h : reflect c v z - c = -(z - c)) : dot (z - c) v = 0 := by
  have h0 := congrArg (fun x : P => x.ofLp 0) h
  have h1 := congrArg (fun x : P => x.ofLp 1) h
  simp only [reflect, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul] at h0 h1
  have hK : 2 * dot (z - c) v / dot v v * dot v v = 2 * dot (z - c) v := div_mul_cancel₀ _ hs
  generalize 2 * dot (z - c) v / dot v v = K at hK h0 h1
  have hz : K * dot v v = 0 := by
    simp only [dot]
    linear_combination v.ofLp 0 * h0 + v.ofLp 1 * h1
  linarith

/-- Two vectors orthogonal to a nonzero `v` in the plane are parallel (zero cross product). -/
private theorem fbw_perp_cross {a b v : P} (hs : dot v v ≠ 0) (ha : dot a v = 0)
    (hb : dot b v = 0) : cross a b = 0 := by
  apply mul_left_cancel₀ hs
  simp only [dot, cross] at ha hb ⊢
  linear_combination v.ofLp 0 * (-a.ofLp 1 * hb + b.ofLp 1 * ha) +
    v.ofLp 1 * (a.ofLp 0 * hb - b.ofLp 0 * ha)

/-- Two vectors parallel to a nonzero `v` (zero cross product with it) are parallel to each other. -/
private theorem fbw_par_cross {a b v : P} (hs : dot v v ≠ 0) (ha : cross v a = 0)
    (hb : cross v b = 0) : cross a b = 0 := by
  apply mul_left_cancel₀ hs
  simp only [dot, cross] at ha hb ⊢
  linear_combination v.ofLp 0 * (a.ofLp 0 * hb - b.ofLp 0 * ha) +
    v.ofLp 1 * (a.ofLp 1 * hb - b.ofLp 1 * ha)

/-- A point on `SEC S` has squared distance `radius S ^ 2` from `center S`, written with `dot`. -/
private theorem fbw_dot_sec {S : Finset P} {a : P} (ha : OnSEC S a) :
    dot (a - center S) (a - center S) = radius S ^ 2 := by
  rw [← mlg_norm_sq, ← dist_eq_norm, ha]

/-- Bi-aperiodic walker case (p. 73): the walkers are an analogy class that misses an antipodal
pair of `S`. -/
theorem fwm_bi_walkers {S : Finset P} (hcard : S.card = 5) (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hB : FiveBiWalkerCase S) :
    ∃ x ∈ S, (S.filter fun x => x ∉ antipodalPts S ∧ ∃ y ∈ S, y ≠ x ∧ mu S y = mu S x) =
        analogyClass S x ∧
      ∃ a ∈ S, ∃ b ∈ S, Antipodal S a b ∧ a ∉ analogyClass S x ∧ b ∉ analogyClass S x := by
  obtain ⟨hBi, -, x0, hx0, y0, hy0, hxy, hmuxy, hanti⟩ := hB
  obtain ⟨v, hax, hcl⟩ := lcl_bi_axis hS hsec hBi
  have hr := ft_radius_pos hS
  have hs : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hax.1)
  have hcl2 : ∀ z ∈ S, ∀ p, p ∈ S → mu S p = mu S z → p = z ∨ p = reflect (center S) v z := by
    intro z hz p hp hmu
    have hpz : p ∈ analogyClass S z := Finset.mem_filter.2 ⟨hp, hmu⟩
    rw [hcl z hz] at hpz
    simpa using hpz
  have hrS : ∀ z ∈ S, reflect (center S) v z ∈ S := by
    intro z hz
    have h : reflect (center S) v z ∈ analogyClass S z := by rw [hcl z hz]; simp
    exact (Finset.mem_filter.1 h).1
  have hrmu : ∀ z ∈ S, mu S (reflect (center S) v z) = mu S z := by
    intro z hz
    have h : reflect (center S) v z ∈ analogyClass S z := by rw [hcl z hz]; simp
    exact (Finset.mem_filter.1 h).2
  have hinv : ∀ z, reflect (center S) v (reflect (center S) v z) = z := fbw_invol hs
  have hyx : y0 = reflect (center S) v x0 :=
    (hcl2 x0 hx0 y0 hy0 hmuxy.symm).resolve_left (Ne.symm hxy)
  have hxr : reflect (center S) v y0 = x0 := by rw [hyx, hinv]
  have hanti' : Antipodal S y0 x0 := ⟨hanti.2.1, hanti.1, by rw [hanti.2.2, neg_neg]⟩
  have hrad : ∀ a ∈ S, dot (a - center S) (a - center S) = radius S ^ 2 :=
    fun a ha => fbw_dot_sec (hsec a ha)
  have hx0p : dot (x0 - center S) v = 0 := fbw_anti_perp hs (by rw [← hyx]; exact hanti'.2.2)
  -- Two fixed points of the reflection on `SEC` are antipodal; three cannot exist.
  have hpm : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → reflect (center S) v p = p →
      reflect (center S) v q = q → p - center S = -(q - center S) := by
    intro p hp q hq hpq hfp hfq
    rcases fbw_pm (fbw_par_cross hs (fbw_fix_line hfp) (fbw_fix_line hfq))
        ((hrad p hp).trans (hrad q hq).symm) with h | h
    · exact absurd (sub_left_inj.1 h) hpq
    · exact h
  have hthree : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d →
      reflect (center S) v a = a → reflect (center S) v b = b →
      reflect (center S) v d = d → False := by
    intro a ha b hb d hd hab had hbd hfa hfb hfd
    have h1 := hpm a ha b hb hab hfa hfb
    have h2 := hpm a ha d hd had hfa hfd
    apply hbd
    have h3 : b - center S = d - center S := by
      rw [← neg_neg (b - center S), ← h1, h2, neg_neg]
    exact sub_left_inj.1 h3
  have hT : ((S.erase x0).erase y0).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy0⟩),
      Finset.card_erase_of_mem hx0, hcard]
  obtain ⟨u, hu, hux, huy, hru⟩ :
      ∃ u ∈ S, u ≠ x0 ∧ u ≠ y0 ∧ reflect (center S) v u ≠ u := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, d, hab, had, hbd, hT3⟩ := Finset.card_eq_three.1 hT
    have hmT : ∀ z ∈ ((S.erase x0).erase y0), z ∈ S ∧ z ≠ x0 ∧ z ≠ y0 := by
      intro z hz
      obtain ⟨hzy, hz'⟩ := Finset.mem_erase.1 hz
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.1 hz'
      exact ⟨hzS, hzx, hzy⟩
    have ha := hmT a (by rw [hT3]; simp)
    have hb := hmT b (by rw [hT3]; simp)
    have hd := hmT d (by rw [hT3]; simp)
    exact hthree a ha.1 b hb.1 d hd.1 hab had hbd (hcon a ha.1 ha.2.1 ha.2.2)
      (hcon b hb.1 hb.2.1 hb.2.2) (hcon d hd.1 hd.2.1 hd.2.2)
  obtain ⟨w, hwdef⟩ : ∃ w, w = reflect (center S) v u := ⟨_, rfl⟩
  have hwS : w ∈ S := by rw [hwdef]; exact hrS u hu
  have hwu : w ≠ u := by rw [hwdef]; exact hru
  have hrw : reflect (center S) v w = u := by rw [hwdef, hinv]
  have hwx : w ≠ x0 := fun h => huy (by rw [← hrw, h, ← hyx])
  have hwy : w ≠ y0 := fun h => hux (by rw [← hrw, h, hxr])
  have hmuw : mu S w = mu S u := by rw [hwdef]; exact hrmu u hu
  have hclu : analogyClass S u = {u, w} := by rw [hcl u hu, ← hwdef]
  -- The fifth point is fixed by the reflection.
  have hm4 : ∀ z, z ∈ (((S.erase x0).erase y0).erase u).erase w ↔
      z ∈ S ∧ z ≠ x0 ∧ z ≠ y0 ∧ z ≠ u ∧ z ≠ w := by
    intro z
    simp only [Finset.mem_erase]
    tauto
  have hT4 : ((((S.erase x0).erase y0).erase u).erase w).card = 1 := by
    have m1 : y0 ∈ S.erase x0 := Finset.mem_erase.2 ⟨Ne.symm hxy, hy0⟩
    have m2 : u ∈ (S.erase x0).erase y0 := Finset.mem_erase.2 ⟨huy, Finset.mem_erase.2 ⟨hux, hu⟩⟩
    have m3 : w ∈ ((S.erase x0).erase y0).erase u :=
      Finset.mem_erase.2 ⟨hwu, Finset.mem_erase.2 ⟨hwy, Finset.mem_erase.2 ⟨hwx, hwS⟩⟩⟩
    have c1 := Finset.card_erase_of_mem m3
    have c2 := Finset.card_erase_of_mem m2
    have c3 := Finset.card_erase_of_mem m1
    have c4 := Finset.card_erase_of_mem hx0
    omega
  have hfix : ∀ z ∈ S, z ≠ x0 → z ≠ y0 → z ≠ u → z ≠ w → reflect (center S) v z = z := by
    intro z hz h1 h2 h3 h4
    have hrzT : reflect (center S) v z ∈ (((S.erase x0).erase y0).erase u).erase w :=
      (hm4 _).2 ⟨hrS z hz, fun h => h2 (by rw [← hinv z, h, ← hyx]),
        fun h => h1 (by rw [← hinv z, h, hxr]), fun h => h4 (by rw [← hinv z, h, hwdef]),
        fun h => h3 (by rw [← hinv z, h, hrw])⟩
    exact Finset.card_le_one.1 hT4.le _ hrzT z ((hm4 z).2 ⟨hz, h1, h2, h3, h4⟩)
  -- The swapped pair is antipodal to no point.
  have hnot : ∀ a ∈ S, ∀ b ∈ S, reflect (center S) v a = b → a ≠ b → a ≠ x0 → a ≠ y0 →
      (∀ p ∈ S, p ≠ x0 → p ≠ y0 → p ≠ a → p ≠ b → reflect (center S) v p = p) →
      ∀ p ∈ S, ¬ Antipodal S a p := by
    intro a ha b hb hab hne hax0 hay0 hpf p hp hap
    obtain ⟨-, -, hac⟩ := hap
    by_cases hpx : p = x0
    · apply hay0
      rw [hpx, hanti.2.2] at hac
      exact sub_left_inj.1 (by rw [hac, neg_neg])
    by_cases hpy : p = y0
    · apply hax0
      rw [hpy, hanti'.2.2] at hac
      exact sub_left_inj.1 (by rw [hac, neg_neg])
    by_cases hpa : p = a
    · rw [hpa] at hac
      have h0 := congrArg (fun q : P => q.ofLp 0) hac
      have h1 := congrArg (fun q : P => q.ofLp 1) hac
      have hd := hrad a ha
      simp only [PiLp.sub_apply, PiLp.neg_apply] at h0 h1
      simp only [dot, PiLp.sub_apply] at hd
      have e0 : a.ofLp 0 - (center S).ofLp 0 = 0 := by linarith
      have e1 : a.ofLp 1 - (center S).ofLp 1 = 0 := by linarith
      rw [e0, e1] at hd
      nlinarith
    by_cases hpb : p = b
    · rw [hpb] at hac
      have hb' : reflect (center S) v a - center S = -(a - center S) := by
        rw [hab, hac, neg_neg]
      have hap' := fbw_anti_perp hs hb'
      rcases fbw_pm (fbw_perp_cross hs hap' hx0p) ((hrad a ha).trans (hrad x0 hx0).symm)
        with h | h
      · exact hax0 (sub_left_inj.1 h)
      · apply hay0
        apply sub_left_inj.1
        rw [h, hanti.2.2, neg_neg]
    · have hlp := fbw_fix_line (hpf p hp hpx hpy hpa hpb)
      have hla : cross v (a - center S) = 0 := by
        rw [hac]
        simp only [cross, PiLp.neg_apply] at hlp ⊢
        linear_combination -hlp
      exact hne (by rw [← hab]; exact (fbw_line_fix hs hla).symm)
  have hnu := hnot u hu w hwS hwdef.symm hwu.symm hux huy
    (fun p hp h1 h2 h3 h4 => hfix p hp h1 h2 h3 h4)
  have hnw := hnot w hwS u hu hrw hwu hwx hwy
    (fun p hp h1 h2 h3 h4 => hfix p hp h1 h2 h4 h3)
  refine ⟨u, hu, ?_, x0, hx0, y0, hy0, hanti, ?_, ?_⟩
  · rw [hclu]
    ext z
    constructor
    · intro hz
      obtain ⟨hzS, hzA, y', hy'S, hy'z, hmy⟩ := Finset.mem_filter.1 hz
      have hrz : reflect (center S) v z ≠ z := by
        rcases hcl2 z hzS y' hy'S hmy with h | h
        · exact absurd h hy'z
        · rw [← h]; exact hy'z
      have hzx : z ≠ x0 := fun h =>
        hzA (Finset.mem_filter.2 ⟨hzS, y0, hy0, by rw [h]; exact hanti⟩)
      have hzy : z ≠ y0 := fun h =>
        hzA (Finset.mem_filter.2 ⟨hzS, x0, hx0, by rw [h]; exact hanti'⟩)
      by_contra hzuw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzuw
      exact hrz (hfix z hzS hzx hzy hzuw.1 hzuw.2)
    · intro hz
      have hz' : z = u ∨ z = w := by simpa using hz
      rcases hz' with h | h <;> rw [h]
      · refine Finset.mem_filter.2 ⟨hu, fun hA => ?_, w, hwS, hwu, hmuw⟩
        obtain ⟨-, p, hp, hap⟩ := Finset.mem_filter.1 hA
        exact hnu p hp hap
      · refine Finset.mem_filter.2 ⟨hwS, fun hA => ?_, u, hu, hwu.symm, hmuw.symm⟩
        obtain ⟨-, p, hp, hap⟩ := Finset.mem_filter.1 hA
        exact hnw p hp hap
  · rw [hclu]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hux h.symm, fun h => hwx h.symm⟩
  · rw [hclu]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => huy h.symm, fun h => hwy h.symm⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
