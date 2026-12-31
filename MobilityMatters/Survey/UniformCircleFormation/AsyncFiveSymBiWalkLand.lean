module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: Bi walker exception: the landed walkers are satisfied in B

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_bi_walk_land_target` | PROVED |
| helper: the reflection in a line is an involution | `ucf_reflect_reflect` | PROVED |
| helper: the clockwise successor read off clockwise angles from a reference point | `fbwl_next` | PROVED |

Proof. As in `five_bi_walk_shape`, `lcl_bi_axis`, `fsl_axis_shape` and `fsl_axis_targets` label
`A = {a, b, c, R c, R b}` with clockwise angles `0, π/2, θ, 2π - θ, 3π/2` from `a` and targets at
`0, 2π/5, 4π/5, 6π/5, 8π/5`; the walkers are `c, R c`. So `B = {a, b, t c, t (R c), R b}` has the
angles `0, π/2, 4π/5, 6π/5, 3π/2`, and the target pentagon `T = A.image (target A)` (by `ht`, the
image of `target B`, centred at `center A` by `acc_poly_center`) has `0, 2π/5, 4π/5, 6π/5, 8π/5`.
If `B` has no target map, `target B` is the identity. Otherwise `target B` is an order isomorphism of
`B` onto `T` (composition of the two order isomorphisms of the target map). Since `b ∉ W`,
`target B b = target A b` (`hfix`); the clockwise successor of `b` in `B` is `t c`, and that of
`target A b` in `T` is `t c`, so `target B (t c) = t c`; likewise the successor of `t c` is
`t (R c)` in both `B` and `T`, so `target B (t (R c)) = t (R c)`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise successor of `y` in a set on a circle about its centre, read off the clockwise
angles from a reference point `a`: `m` comes after `y` and no point lies strictly between. -/
theorem fbwl_next {S : Finset P} {o a y m : P} {r : ℝ} (ho : center S = o)
    (hn : ∀ x ∈ S, ‖x - o‖ = r) (_hy : y ∈ S) (hm : m ∈ S) (hmy : m ≠ y)
    (hlt : cw o a y < cw o a m)
    (hout : ∀ z ∈ S, z ≠ y → z ≠ m → cw o a z < cw o a y ∨ cw o a m < cw o a z) :
    cwNext S y = m := by
  have hpi := Real.pi_pos
  have hme : m ∈ S.erase y := Finset.mem_erase.2 ⟨hmy, hm⟩
  obtain ⟨h1, h2⟩ := fc_next_spec ⟨m, hme⟩
  rw [ho] at h2
  have hcm : cw o y m = cw o a m - cw o a y := by
    rw [fc_cw_trans o a y m]
    exact fc_tm_nonneg (by linarith) (by linarith [(fc_cw_mem o a m).2, (fc_cw_mem o a y).1])
  have hmin : ∀ z ∈ S.erase y, cw o y m ≤ cw o y z := by
    intro z hz
    have hzS := Finset.mem_of_mem_erase hz
    have hzy := Finset.ne_of_mem_erase hz
    by_cases hzm : z = m
    · rw [hzm]
    have hz0 := fc_cw_mem o a z
    have hy0 := fc_cw_mem o a y
    have hm0 := fc_cw_mem o a m
    rw [hcm, fc_cw_trans o a y z]
    rcases hout z hzS hzy hzm with h | h
    · rw [fc_tm_neg (by linarith) (by linarith)]
      linarith
    · rw [fc_tm_nonneg (by linarith) (by linarith)]
      linarith
  have e : cw o y (cwNext S y) = cw o y m := le_antisymm (h2 m hme) (hmin _ h1)
  exact mlg_eq_of_cw (by rw [hn _ (Finset.mem_of_mem_erase h1), hn m hm]) e

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (five robots, ASYNC, Bi walker exception): the landed
walkers are satisfied in `B`.

Hypotheses: `h` is a valid chain link `A → B` for `fiveWalker`/`fiveFinish` on five robots; `A` and
`B` both have the axis `v`; `ht` says the target pentagons agree (`A.image (target A) =
B.image (target B)`); `hfix` says the non-walkers of `A` keep their target in `B`; `hcase` puts `A`
in the Bi walker case; `B` has the same centre and radius as `A`; and `B` is `A` with each walker
moved to its target (`hB`).

Conclusion: every walker `w` of `A` sits, after landing at `target A w`, on a point that is fixed by
`target B`, i.e. `target B (target A w) = target A w`. The proof labels `A = {a, b, c, R c, R b}`
with the walkers `c, R c`, shows that `target B` is an order isomorphism of `B` onto the target
pentagon, and propagates the fixed target of `b` to the clockwise successors `t c` and `t (R c)`
(via `fbwl_next`). If `B` has no target map, `target B` is the identity and the claim is trivial. -/
theorem five_bi_walk_land_target {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hcase : FiveBiWalkerCase A)
    (hcB : center B = center A) (hrB : radius B = radius A)
    (hB : B = (A \ fiveWalker A) ∪ (fiveWalker A).image (target A)) :
    ∀ w ∈ fiveWalker A, target B (target A w) = target A w := by
  obtain ⟨hn, hval, hon, -, -⟩ := h
  have _u1 := hvA
  have _u2 := hvB
  have hr := ft_radius_pos hval
  have hpi := Real.pi_pos
  have hcase0 := hcase
  obtain ⟨hBi, -, x0, hx0, y0, hy0, hxy, hmuxy, hanti⟩ := hcase
  obtain ⟨v0, hax, hcl⟩ := lcl_bi_axis hval hon hBi
  have hs : dot v0 v0 ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hax.1)
  obtain ⟨a, b, c, β, θ, hA, ha, hb, hc, hc', hb', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hn hval hon hax
  obtain ⟨hta, htsec, htb, htc, htc', htb'⟩ :=
    fsl_axis_targets hn hval hon hax hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
  obtain ⟨c', hc'def⟩ : ∃ c', c' = reflect (center A) v0 c := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', b' = reflect (center A) v0 b := ⟨_, rfl⟩
  rw [← hc'def, ← hb'def] at hA
  rw [← hc'def] at hc' htc'
  rw [← hb'def] at hb' htb'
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
  -- the points of `B` and of the target pentagon `T`
  have hbW : b ∉ fiveWalker A := by
    intro hbW
    rcases hWcc b hbW with h | h
    · exact hne b c (by rw [hb, hc]; intro h; linarith) h
    · exact hne b c' (by rw [hb, hc']; intro h; linarith) h
  have hbAW : b ∈ A \ fiveWalker A := Finset.mem_sdiff.2 ⟨hbA, hbW⟩
  have hmemB : ∀ z ∈ B, z = a ∨ z = b ∨ z = target A c ∨ z = target A c' ∨ z = b' := by
    intro z hz
    rw [hB, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · obtain ⟨hzA, hzW⟩ := Finset.mem_sdiff.1 hz
      rcases hmem z hzA with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd (h ▸ hcW) hzW
      · exact absurd (h ▸ hc'W) hzW
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases hWcc w hw with h | h <;> rw [h] <;> simp
  have hbB : b ∈ B := by rw [hB]; exact Finset.mem_union_left _ hbAW
  have htcB : target A c ∈ B := by
    rw [hB]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcW)
  have htc'B : target A c' ∈ B := by
    rw [hB]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc'W)
  have hnA : ∀ x, OnSEC A x → ‖x - center A‖ = radius A := by
    intro x hx
    rw [← dist_eq_norm]
    exact hx
  have hnB : ∀ x ∈ B, ‖x - center A‖ = radius A := by
    intro x hx
    rw [hB, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ⟨w, hw, rfl⟩
    · exact hnA x (hon x (Finset.mem_sdiff.1 hx).1)
    · exact hnA _ (htsec w ((hW w).1 hw).1)
  have hnT : ∀ x ∈ A.image (target A), ‖x - center A‖ = radius A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hnA _ (htsec y hy)
  have hmemT : ∀ z ∈ A.image (target A), z = a ∨ z = target A b ∨ z = target A c ∨
      z = target A c' ∨ z = target A b' := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rcases hmem y hy with h | h | h | h | h <;> rw [h]
    · exact Or.inl hta
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have htbT : target A b ∈ A.image (target A) := Finset.mem_image_of_mem _ hbA
  have htcT : target A c ∈ A.image (target A) := Finset.mem_image_of_mem _ hcA
  have htc'T : target A c' ∈ A.image (target A) := Finset.mem_image_of_mem _ hc'A
  -- the four successors
  have hnB1 : cwNext B b = target A c := by
    refine fbwl_next (a := a) hcB hnB hbB htcB
      (hne _ _ (by rw [htc, hb]; intro h; linarith)) (by rw [htc, hb]; linarith) ?_
    intro z hz hzy hzm
    rcases hmemB z hz with rfl | rfl | rfl | rfl | rfl
    · left; rw [haa, hb]; linarith
    · exact absurd rfl hzy
    · exact absurd rfl hzm
    · right; rw [htc, htc']; linarith
    · right; rw [htc, hb']; linarith
  have hnB2 : cwNext B (target A c) = target A c' := by
    refine fbwl_next (a := a) hcB hnB htcB htc'B
      (hne _ _ (by rw [htc, htc']; intro h; linarith)) (by rw [htc, htc']; linarith) ?_
    intro z hz hzy hzm
    rcases hmemB z hz with rfl | rfl | rfl | rfl | rfl
    · left; rw [haa, htc]; linarith
    · left; rw [hb, htc]; linarith
    · exact absurd rfl hzy
    · exact absurd rfl hzm
    · right; rw [htc', hb']; linarith
  have hBcard : 2 ≤ B.card := by
    have hsub : ({b, target A c} : Finset P) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hbB
      · exact htcB
    have h2 := Finset.card_le_card hsub
    rwa [Finset.card_pair (hne _ _ (by rw [htc, hb]; intro h; linarith))] at h2
  -- the target map of `B`
  intro w hw
  by_cases hTB : ∃ τ, IsTargetMap B τ
  swap
  · unfold target
    rw [dite_eq_right_iff.2 fun h => absurd h hTB]
  have hτ := Classical.choose_spec hTB
  obtain ⟨σ, φ, τ', hrest⟩ := hτ
  dsimp only at hrest
  obtain ⟨hσ, -, hτ', hcomp, -⟩ := hrest
  have hg : ∀ x ∈ B, target B x = τ' (σ x) := by
    intro x hx
    rw [← hcomp x hx]
    unfold target
    simp only [hTB, dite_true]
  have hTg : (Finset.range B.card).image (polyVertex (center B) (radius B) φ B.card) =
      A.image (target A) := by
    rw [ht]
    symm
    apply Finset.coe_injective
    rw [Finset.coe_image, Set.image_congr hg, ← Set.image_image τ' σ, hσ.1.image_eq,
      hτ'.1.image_eq]
  have hcT : center (A.image (target A)) = center A := by
    rw [← hTg, (acc_poly_center (center B) (by rw [hrB]; exact hr) φ hBcard).1, hcB]
  rw [hTg] at hτ'
  have hord : ∀ x ∈ B, target B (cwNext B x) = cwNext (A.image (target A)) (target B x) := by
    intro x hx
    rw [hg _ (fc_next_mem hx), hg x hx, hσ.2 x hx, hτ'.2 _ (hσ.1.mapsTo hx)]
  have hnT1 : cwNext (A.image (target A)) (target A b) = target A c := by
    refine fbwl_next (a := a) hcT hnT htbT htcT
      (hne _ _ (by rw [htc, htb]; intro h; linarith)) (by rw [htc, htb]; linarith) ?_
    intro z hz hzy hzm
    rcases hmemT z hz with rfl | rfl | rfl | rfl | rfl
    · left; rw [haa, htb]; linarith
    · exact absurd rfl hzy
    · exact absurd rfl hzm
    · right; rw [htc, htc']; linarith
    · right; rw [htc, htb']; linarith
  have hnT2 : cwNext (A.image (target A)) (target A c) = target A c' := by
    refine fbwl_next (a := a) hcT hnT htcT htc'T
      (hne _ _ (by rw [htc, htc']; intro h; linarith)) (by rw [htc, htc']; linarith) ?_
    intro z hz hzy hzm
    rcases hmemT z hz with rfl | rfl | rfl | rfl | rfl
    · left; rw [haa, htc]; linarith
    · left; rw [htb, htc]; linarith
    · exact absurd rfl hzy
    · exact absurd rfl hzm
    · right; rw [htc', htb']; linarith
  have hfc : target B (target A c) = target A c := by
    conv_lhs => rw [← hnB1]
    rw [hord b hbB, ← hfix b hbAW, hnT1]
  have hfc' : target B (target A c') = target A c' := by
    conv_lhs => rw [← hnB2]
    rw [hord _ htcB, hfc, hnT2]
  rcases hWcc w hw with rfl | rfl
  · exact hfc
  · exact hfc'

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
