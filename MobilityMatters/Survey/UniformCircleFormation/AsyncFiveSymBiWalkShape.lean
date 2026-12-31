module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: shape of A and its far targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_bi_walk_shape` | PROVED |
| helper: the reflection in a line is an involution | `ucf_reflect_reflect` | PROVED |
| helper: antipodal points are `π` apart clockwise from any reference | `fbws_anti` | PROVED |

Proof. `lcl_bi_axis` gives an axis `v₀` whose reflection `R` maps each point to the other member of
its analogy class. `fsl_axis_shape` (for `v₀`) labels `A = {a, b, c, R c, R b}` with clockwise
angles `0, β, θ, 2π - θ, 2π - β` from `a` (`0 < β < θ`, `π/2 < θ < π`), and `fsl_axis_targets`
puts the targets at `0, 2π/5, 4π/5, 6π/5, 8π/5`. The analogous antipodal pair `x₀ ≠ y₀` has
`y₀ = R x₀`; the pair `c, R c` is not antipodal (`θ ≠ π/2`), so it is `b, R b` and `β = π/2`.
Antipodal points differ by `π` in clockwise angle, so the angles leave `b, R b` as the only
antipodal points, the walkers are `c, R c` (`a` is alone in its class), `a` is the satisfied point
(`target a = a`) and `b, R b` are not (only one point is satisfied). The walker targets at `4π/5`,
`6π/5` are `π` away from none of the angles `0, π/2, θ, 2π - θ, 3π/2, 4π/5, 6π/5`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Antipodal points are `π` apart in clockwise angle from any reference point. -/
theorem fbws_anti {o e p q : P} (hp : p ≠ o) (h : q - o = -(p - o)) :
    cw o e q = cw o e p + Real.pi ∨ cw o e q = cw o e p - Real.pi := by
  have hq : q = o - (p - o) := by rw [sub_eq_iff_eq_add.1 h]; abel
  have h1 := mht_cw_pi hp
  rw [← hq, fc_cw_trans o e p q] at h1
  have m1 := fc_cw_mem o e p
  have m2 := fc_cw_mem o e q
  have hpi := Real.pi_pos
  rcases lt_or_ge (cw o e q - cw o e p) 0 with hlt | hge
  · rw [fc_tm_neg (by linarith) hlt] at h1
    right; linarith
  · rw [fc_tm_nonneg hge (by linarith)] at h1
    left; linarith

theorem five_bi_walk_shape {A : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) {v : P} (hvA : IsAxis A v) (hcase : FiveBiWalkerCase A) :
    (antipodalPts A).card = 2 ∧ Disjoint (antipodalPts A) (fiveWalker A) ∧
      (∀ x ∈ A \ fiveWalker A, Satisfied A x ↔ x ∉ antipodalPts A) ∧
      ∀ w ∈ fiveWalker A, OnSEC A (target A w) ∧
        (∀ p ∈ A \ fiveWalker A, target A w - center A ≠ -(p - center A)) ∧
        ∀ w' ∈ fiveWalker A, target A w - center A ≠ -(target A w' - center A) := by
  -- the axis `v` of the statement is not needed: the Bi axis of `lcl_bi_axis` is used
  clear hvA
  have hr := ft_radius_pos hval
  have hpi := Real.pi_pos
  have hcase0 := hcase
  obtain ⟨hBi, hsat1, x0, hx0, y0, hy0, hxy, hmuxy, hanti⟩ := hcase
  obtain ⟨v0, hax, hcl⟩ := lcl_bi_axis hval hon hBi
  have hs : dot v0 v0 ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hax.1)
  obtain ⟨a, b, c, β, θ, hA, ha, hb, hc, hc', hb', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hn hval hon hax
  obtain ⟨hta, htsec, -, htc, htc', -⟩ :=
    fsl_axis_targets hn hval hon hax hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
  obtain ⟨c', hc'def⟩ : ∃ c', c' = reflect (center A) v0 c := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', b' = reflect (center A) v0 b := ⟨_, rfl⟩
  rw [← hc'def, ← hb'def] at hA
  rw [← hc'def] at hc' htc'
  rw [← hb'def] at hb'
  have hmem : ∀ z ∈ A, z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b' := by
    intro z hz
    rw [hA] at hz
    simpa using hz
  have hin : ∀ z, (z = a ∨ z = b ∨ z = c ∨ z = c' ∨ z = b') → z ∈ A := by
    intro z hz
    have h : z ∈ ({a, b, c, c', b'} : Finset P) := by simpa using hz
    rwa [← hA] at h
  have haA := hin a (by simp)
  have hbA := hin b (by simp)
  have hcA := hin c (by simp)
  have hc'A := hin c' (by simp)
  have hb'A := hin b' (by simp)
  have haa : cw (center A) a a = 0 := fc_cw_self _ _
  have hne : ∀ p q : P, cw (center A) a p ≠ cw (center A) a q → p ≠ q :=
    fun p q h e => h (by rw [e])
  have hang : ∀ p ∈ A, ∀ q : P, q - center A = -(p - center A) →
      cw (center A) a q = cw (center A) a p + Real.pi ∨
        cw (center A) a q = cw (center A) a p - Real.pi :=
    fun p hp q h => fbws_anti (fc_sec_ne hr (hon p hp)) h
  have hfoot : ∀ x, OnSEC A x → foot A x = x := by
    intro x hx
    have h' : dist x (center A) = radius A := hx
    unfold foot
    rw [h', div_self hr.ne', one_smul, add_sub_cancel]
  -- the analogous antipodal pair is `b, R b`, and `β = π/2`
  have hy0R : y0 = reflect (center A) v0 x0 := by
    have h : y0 ∈ analogyClass A x0 := Finset.mem_filter.2 ⟨hy0, hmuxy.symm⟩
    rw [hcl x0 hx0] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left (Ne.symm hxy)
  have hpair : β = Real.pi / 2 ∧ Antipodal A b b' := by
    rcases hmem x0 hx0 with h | h | h | h | h
    · rw [h, ha] at hy0R
      exact absurd (h.trans hy0R.symm) hxy
    · rw [h, ← hb'def] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang b' hb'A b hanti.2.2
      rw [hb, hb'] at hh
      refine ⟨?_, hanti⟩
      rcases hh with hh | hh <;> linarith
    · rw [h, ← hc'def] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang c' hc'A c hanti.2.2
      rw [hc, hc'] at hh
      exfalso
      rcases hh with hh | hh <;> linarith
    · rw [h, hc'def, ucf_reflect_reflect _ _ _ hs] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang c hcA c' hanti.2.2
      rw [hc, hc'] at hh
      exfalso
      rcases hh with hh | hh <;> linarith
    · rw [h, hb'def, ucf_reflect_reflect _ _ _ hs] at hy0R
      rw [h, hy0R] at hanti
      have hh := hang b hbA b' hanti.2.2
      rw [hb, hb'] at hh
      refine ⟨?_, ⟨hanti.2.1, hanti.1, by rw [hanti.2.2, neg_neg]⟩⟩
      rcases hh with hh | hh <;> linarith
  obtain ⟨hβ2, hbb⟩ := hpair
  rw [hβ2] at hb hb'
  -- the antipodal points are `b` and `b'`
  have hAP : ∀ z, z ∈ antipodalPts A ↔ z = b ∨ z = b' := by
    intro z
    constructor
    · intro hz
      obtain ⟨hzA, y, hyA, hzy⟩ := Finset.mem_filter.1 hz
      have hh := hang y hyA z hzy.2.2
      rcases hmem z hzA with h1 | h1 | h1 | h1 | h1 <;>
        rcases hmem y hyA with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hh <;>
        simp only [haa, hb, hc, hc', hb'] at hh <;>
        first
          | exact Or.inl h1
          | exact Or.inr h1
          | (exfalso; rcases hh with hh | hh <;> linarith)
    · rintro (h | h) <;> rw [h]
      · exact Finset.mem_filter.2 ⟨hbA, b', hb'A, hbb⟩
      · exact Finset.mem_filter.2 ⟨hb'A, b, hbA, ⟨hbb.2.1, hbb.1, by rw [hbb.2.2, neg_neg]⟩⟩
  have hbb' : b ≠ b' := hne b b' (by rw [hb, hb']; intro h; linarith)
  have hAPeq : antipodalPts A = {b, b'} := by
    ext z
    rw [hAP, Finset.mem_insert, Finset.mem_singleton]
  -- the walkers
  have hff : footSet A = A := by
    show A.image (foot A) = A
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun t ht => hfoot t (hon t ht))
  have hW5 : walkersOnSEC5 A =
      A.filter fun x => x ∉ antipodalPts A ∧ ∃ y ∈ A, y ≠ x ∧ mu A y = mu A x := by
    unfold walkersOnSEC5
    rw [ite_eq_right (show ¬ (A.card = 5 ∧ IsUniAperiodic A) from fun h => h.2.2 hBi.2),
      ite_eq_left (show A.card = 5 ∧ FiveBiWalkerCase A from ⟨hn, hcase0⟩)]
  have hW : ∀ w, w ∈ fiveWalker A ↔
      w ∈ A ∧ w ∉ antipodalPts A ∧ ∃ y ∈ A, y ≠ w ∧ mu A y = mu A w := by
    intro w
    show w ∈ A.filter (fun x => foot A x ∈ walkersOnSEC5 (footSet A)) ↔ _
    simp only [Finset.mem_filter]
    rw [hff, hW5]
    constructor
    · rintro ⟨hwA, h⟩
      rw [hfoot w (hon w hwA), Finset.mem_filter] at h
      exact ⟨hwA, h.2⟩
    · rintro ⟨hwA, h⟩
      rw [hfoot w (hon w hwA), Finset.mem_filter]
      exact ⟨hwA, hwA, h⟩
  have hcc' : c' ≠ c := hne c' c (by rw [hc, hc']; intro h; linarith)
  have hcW : c ∈ fiveWalker A := by
    refine (hW c).2 ⟨hcA, ?_, c', hc'A, hcc', ?_⟩
    · rw [hAP]
      rintro (h | h)
      · exact hne c b (by rw [hc, hb]; intro h; linarith) h
      · exact hne c b' (by rw [hc, hb']; intro h; linarith) h
    · have h : c' ∈ analogyClass A c := by
        rw [hcl c hcA, ← hc'def]
        simp
      exact (Finset.mem_filter.1 h).2
  have hc'W : c' ∈ fiveWalker A := by
    refine (hW c').2 ⟨hc'A, ?_, c, hcA, hcc'.symm, ?_⟩
    · rw [hAP]
      rintro (h | h)
      · exact hne c' b (by rw [hc', hb]; intro h; linarith) h
      · exact hne c' b' (by rw [hc', hb']; intro h; linarith) h
    · have h : c ∈ analogyClass A c' := by
        rw [hcl c' hc'A, hc'def, ucf_reflect_reflect _ _ _ hs]
        simp
      exact (Finset.mem_filter.1 h).2
  have hWcc : ∀ w ∈ fiveWalker A, w = c ∨ w = c' := by
    intro w hw
    obtain ⟨hwA, hwP, y, hyA, hyw, hmu⟩ := (hW w).1 hw
    rcases hmem w hwA with h | h | h | h | h
    · exfalso
      have hy : y ∈ analogyClass A w := Finset.mem_filter.2 ⟨hyA, hmu⟩
      rw [hcl w hwA, h, ha] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hy
      exact hyw (hy.trans h.symm)
    · exact absurd ((hAP w).2 (Or.inl h)) hwP
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ((hAP w).2 (Or.inr h)) hwP
  -- the satisfied point
  have hunsat : ∀ z ∈ A, z ≠ a → ¬ Satisfied A z := by
    intro z hz hza hsz
    have hsa : Satisfied A a := by
      unfold Satisfied
      rw [hfoot a (hon a haA), hta]
    have hsub : ({a, z} : Finset P) ⊆ A.filter (Satisfied A) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.2 ⟨haA, hsa⟩
      · exact Finset.mem_filter.2 ⟨hz, hsz⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hza), hsat1] at h2
    omega
  refine ⟨by rw [hAPeq]; exact Finset.card_pair hbb', ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz hzW
    exact ((hW z).1 hzW).2.1 hz
  · intro x hx
    obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.1 hx
    rcases hmem x hxA with h | h | h | h | h
    · rw [h, hAP]
      refine iff_of_true ?_ ?_
      · unfold Satisfied
        rw [hfoot a (hon a haA), hta]
      · rintro (h' | h')
        · exact hne a b (by rw [haa, hb]; intro h; linarith) h'
        · exact hne a b' (by rw [haa, hb']; intro h; linarith) h'
    · rw [h] at hxA ⊢
      exact iff_of_false (hunsat b hxA (hne b a (by rw [haa, hb]; intro h; linarith)))
        (fun h' => h' ((hAP b).2 (Or.inl rfl)))
    · exact absurd (h ▸ hcW) hxW
    · exact absurd (h ▸ hc'W) hxW
    · rw [h] at hxA ⊢
      exact iff_of_false (hunsat b' hxA (hne b' a (by rw [haa, hb']; intro h; linarith)))
        (fun h' => h' ((hAP b').2 (Or.inr rfl)))
  · intro w hw
    have hwA := ((hW w).1 hw).1
    refine ⟨htsec w hwA, ?_, ?_⟩
    · intro p hp hpw
      have hh := hang p (Finset.mem_sdiff.1 hp).1 _ hpw
      rcases hWcc w hw with h1 | h1 <;>
        rcases hmem p (Finset.mem_sdiff.1 hp).1 with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hh <;>
        simp only [haa, hb, hc, hc', hb', htc, htc'] at hh <;>
        rcases hh with hh | hh <;> linarith
    · intro w' hw' hww
      have hw'A := ((hW w').1 hw').1
      have hh := fbws_anti (e := a) (fc_sec_ne hr (htsec w' hw'A)) hww
      rcases hWcc w hw with h1 | h1 <;>
        rcases hWcc w' hw' with h2 | h2 <;>
        rw [h1, h2] at hh <;>
        simp only [htc, htc'] at hh <;>
        rcases hh with hh | hh <;> linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
