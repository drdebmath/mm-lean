module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LctReflectFixedOnLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTargetAlignment
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFslaNext

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: targets of a symmetric five-point set on SEC with a point on the axis

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_axis_targets` | PROVED |
| helper: clockwise successor from angles measured at a fixed point | `fslt_next` | PROVED |
| helper: an order isomorphism commutes with the clockwise successors | `fslt_iso_seq` | PROVED |
| helper: clockwise successors on a regular polygon | `fslt_poly_seq` | PROVED |
| helper: a point fixed by a reflection lies on its line | `fslt_on_line` | PROVED |

Proof. `A` lies on `SEC(A)`, so `primeSet A = A` (`acc_primeSet`) and `A` is not Ready; it has
the axis `v`, so a target map exists (`lct_axis_exists_target`, §4.1 pp. 25-26). In a target map
`σ` fixes the external points, i.e. all of `A`; as `A` has an axis and the point `a` lies on it,
only the third case of the definition applies, so `τ'` fixes `a`. The clockwise order of `A` from
`a` is `a, b, c, c', b'` (angles `0 < β < θ < 2π - θ < 2π - β`), and `τ'` is an order isomorphism
onto the regular pentagon on `SEC(A)`, so the `k`-th successor of `a` goes to the vertex at
clockwise angle `2kπ/5` from `a`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise successor of `y` in `S`, read from the clockwise angles at a fixed point `e`:
the point `m` with the next larger angle. -/
theorem fslt_next {S : Finset P} (hC : ¬ IsCoRadial S) {e y m : P} (hy : y ∈ S) (hm : m ∈ S)
    (hlt : cw (center S) e y < cw (center S) e m)
    (hmin : ∀ z ∈ S, cw (center S) e y < cw (center S) e z →
      cw (center S) e m ≤ cw (center S) e z) :
    cwNext S y = m := by
  exact fsla_next hC hy hm hlt hmin

/-- An order isomorphism carries the clockwise successors of `x` to those of its image. -/
theorem fslt_iso_seq {A B : Finset P} {g : P → P} (h : IsOrderIso A B g) {x : P} (hx : x ∈ A) :
    ∀ k, g (cwSeq A x k) = cwSeq B (g x) k
  | 0 => rfl
  | k + 1 => by
    rw [fc_seq_succ, fc_seq_succ, h.2 _ (fc_seq_mem hx k), fslt_iso_seq h hx k]

/-- The `k`-th clockwise successor of a vertex of a regular polygon. -/
theorem fslt_poly_seq (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {a k : ℕ} (ha : a < n) (hk : k < n) :
    cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) k =
      polyVertex o ρ φ n ((a + n - k) % n) := by
  exact lte_poly_seq o hρ φ hn ha hk

/-- A point fixed by the reflection in the line `(c, v)` lies on that line. -/
theorem fslt_on_line {c v p : P} (h : reflect c v p = p) : OnLine c v p := by
  exact ucf_reflect_fixed_on_line h

theorem fsl_axis_targets {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {v : P} (hv : IsAxis A v) {a b c : P} {β θ : ℝ}
    (hA : A = {a, b, c, reflect (center A) v c, reflect (center A) v b})
    (ha : reflect (center A) v a = a)
    (hb : cw (center A) a b = β) (hc : cw (center A) a c = θ)
    (hc' : cw (center A) a (reflect (center A) v c) = 2 * Real.pi - θ)
    (hb' : cw (center A) a (reflect (center A) v b) = 2 * Real.pi - β)
    (hβ : 0 < β) (hβθ : β < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) :
    target A a = a ∧ (∀ x ∈ A, OnSEC A (target A x)) ∧
      cw (center A) a (target A b) = 2 * Real.pi / 5 ∧
      cw (center A) a (target A c) = 4 * Real.pi / 5 ∧
      cw (center A) a (target A (reflect (center A) v c)) = 6 * Real.pi / 5 ∧
      cw (center A) a (target A (reflect (center A) v b)) = 8 * Real.pi / 5 := by
  have hr := ft_radius_pos hS
  have hC : ¬ IsCoRadial A := hS.2.1
  have hpi := Real.pi_pos
  have haA : a ∈ A := by rw [hA]; simp
  have hbA : b ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  have hc'A : reflect (center A) v c ∈ A := by
    have h : reflect (center A) v c ∈
        ({a, b, c, reflect (center A) v c, reflect (center A) v b} : Finset P) := by simp
    rwa [← hA] at h
  have hb'A : reflect (center A) v b ∈ A := by
    have h : reflect (center A) v b ∈
        ({a, b, c, reflect (center A) v c, reflect (center A) v b} : Finset P) := by simp
    rwa [← hA] at h
  have hmem : ∀ z ∈ A, z = a ∨ z = b ∨ z = c ∨ z = reflect (center A) v c ∨
      z = reflect (center A) v b := by
    intro z hz
    rw [hA] at hz
    simpa using hz
  have ha0 : cw (center A) a a = 0 := fc_cw_self _ _
  -- the clockwise order of `A` from `a`: `a, b, c, c', b'`
  have n1 : cwNext A a = b := by
    refine fslt_next hC (e := a) haA hbA (by rw [ha0, hb]; exact hβ) (fun z hz hlt => ?_)
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hc', hb'] at hlt ⊢ <;> linarith
  have n2 : cwNext A b = c := by
    refine fslt_next hC (e := a) hbA hcA (by rw [hb, hc]; exact hβθ) (fun z hz hlt => ?_)
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hc', hb'] at hlt ⊢ <;> linarith
  have n3 : cwNext A c = reflect (center A) v c := by
    refine fslt_next hC (e := a) hcA hc'A (by rw [hc, hc']; linarith) (fun z hz hlt => ?_)
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hc', hb'] at hlt ⊢ <;> linarith
  have n4 : cwNext A (reflect (center A) v c) = reflect (center A) v b := by
    refine fslt_next hC (e := a) hc'A hb'A (by rw [hc', hb']; linarith) (fun z hz hlt => ?_)
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hc', hb'] at hlt ⊢ <;> linarith
  have s1 : cwSeq A a 1 = b := by
    show cwSeq A a (0 + 1) = b
    rw [fc_seq_succ]
    exact n1
  have s2 : cwSeq A a 2 = c := by
    show cwSeq A a (1 + 1) = c
    rw [fc_seq_succ, s1]
    exact n2
  have s3 : cwSeq A a 3 = reflect (center A) v c := by
    show cwSeq A a (2 + 1) = _
    rw [fc_seq_succ, s2]
    exact n3
  have s4 : cwSeq A a 4 = reflect (center A) v b := by
    show cwSeq A a (3 + 1) = _
    rw [fc_seq_succ, s3]
    exact n4
  -- the target map
  have hax : HasAxis A := ⟨v, hv⟩
  have hex := lct_axis_exists_target hS hsec hax
  have htdef : ∀ x, target A x = Classical.choose hex x := by
    intro x
    unfold target
    simp only [hex, ↓reduceDIte]
  have hP : primeSet A = A := acc_primeSet hr hsec
  have hext : extPts A = A := Finset.filter_true_of_mem hsec
  obtain ⟨σ, φ, τ', -, hσe, hτ', hcomp, hcase⟩ := Classical.choose_spec hex
  rw [hP] at hτ' hcase
  rw [hcard] at hτ'
  have hon : OnSomeAxis A a := ⟨v, hv, fslt_on_line ha⟩
  have hτa : τ' a = a := by
    rcases hcase with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, hfix⟩ | ⟨-, hn, -⟩
    · exact absurd hax hn
    · exact absurd hax hn
    · exact hfix a haA hon
    · exact absurd ⟨a, haA, hon⟩ hn
  have htx : ∀ x ∈ A, target A x = τ' x := by
    intro x hx
    rw [htdef, hcomp x hx, hσe x (by rw [hext]; exact hx)]
  obtain ⟨j, hj, hja⟩ := Finset.mem_image.1 (hτ'.1.mapsTo haA)
  rw [Finset.mem_range] at hj
  have hja' : polyVertex (center A) (radius A) φ 5 j = a := hja.trans hτa
  have key : ∀ k, k < 5 → ∀ x ∈ A, cwSeq A a k = x →
      cw (center A) a (target A x) = 2 * (k : ℕ) * Real.pi / ((5 : ℕ) : ℝ) := by
    intro k hk x hx hxk
    rw [htx x hx, ← hxk, fslt_iso_seq hτ' haA, hτa, ← hja',
      fslt_poly_seq (center A) hr φ (by norm_num) hj hk]
    exact acc_poly_w (center A) hr φ (by norm_num) j hk
  refine ⟨by rw [htx a haA, hτa], fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [htx x hx]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hτ'.1.mapsTo hx)
    rw [← hi]
    show dist _ _ = _
    rw [dist_eq_norm]
    exact acc_poly_norm _ hr.le _ _ _
  · rw [key 1 (by norm_num) b hbA s1]
    push_cast
    ring
  · rw [key 2 (by norm_num) c hcA s2]
    push_cast
    ring
  · rw [key 3 (by norm_num) _ hc'A s3]
    push_cast
    ring
  · rw [key 4 (by norm_num) _ hb'A s4]
    push_cast
    ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
