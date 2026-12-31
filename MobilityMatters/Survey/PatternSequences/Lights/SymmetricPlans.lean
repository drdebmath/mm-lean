module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
public import MobilityMatters.Survey.PatternSequences.Shared.DirectsimTrans

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4, pieces P5 to P7: plans, counts, and the formed state

Hub task #6885, geometry and counting for design B (`SymmetricDesign.lean`, hub task #6867), which is
used for [Das2020Luminous] Theorem 17 (p. 90595) with `q(start) > 1` and no central pattern.  No runs
are used here.

**The common lemma** (`Fan.exists_fan`).  Let `V` have a free centre and let `q ≥ 2` divide `q(V)`.
Then the offsets of `V` from its centroid are `s ζ^a z` with `a < q`, `z ∈ M`, where `ζ = exp(2πi/q)`,
`M` is a finite set in the sector `Cone q` with `1 ∈ M`, and `|M| q = |V|`.  Two sets with the same
`M` are directly similar (`Fan.directSim_of_fan`).

* *P5.*  In `Formed i` the offsets of the robots from the centre are `base ζ^a z` with `z ∈ marks i`.
* *P6.*  The places of pattern `i` are the points of its `M`: the first one that is not 1 is the
  place of the leaders, the others those of the groups, and unused groups stand on the frame point.
  Finitely many directions give two leader places one lane, so some direction in the open sector
  separates all lanes.  The levels are above all places.  `occ i` counts the earlier patterns similar
  to pattern `i`; patterns with the same places are similar, so `occ` separates them.
* *P7.*  All classes of the start have `q` points.  With one class only, every pattern would have
  exactly `q` points, so all patterns would be regular `q`-gons, against `S_i ≢ S_{i+1}` (p. 90581).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| classes are regular `q`-gons, p. 90580 | `Fan.exists_fan` | PROVED |
| P5 of #6867: the state at the end of P3 shows the pattern | `shows_formed : Shows p q S` | PROVED |
| P6 of #6867: good plans exist (design B, not in the paper) | `plansExist : PlansExist` | PROVED |
| P7 of #6867: `α ≥ 2`, `n = α q`, `q` divides `q(S_i)` and `size(S_i)` (Theorem 2, p. 90581, and `S_i ≢ S_{i+1}`) | `counts : Counts` | PROVED |
| Theorem 17, p. 90595 | `Target` in `SymmetricDesign.lean` | NOT PROVED here: P0 to P4 are other tasks |

`Plan.Good` does not ask that similar patterns get equal places, and `plansExist` does not claim it:
`occ` differs on all similar patterns, whatever their places are.

Import closure: 59 of 60.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

open Classical

variable {g μ m : ℕ}

namespace Fan

/-! ### Direct similarities as affine maps of `ℂ` -/

theorem directSim_iff {V W : Finset P} : DirectSim V W ↔
    ∃ k : ℂ, k ≠ 0 ∧ ∃ t : ℂ, W.image pgC = V.image fun x => t + k * pgC x := by
  constructor
  · rintro ⟨r, hr, θ, b, rfl⟩
    refine ⟨r * Complex.exp (θ * Complex.I),
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _), pgC b, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => pgC_dirSim r θ b x
  · rintro ⟨k, hk, t, h⟩
    refine ⟨‖k‖, norm_pos_iff.2 hk, k.arg, !₂[t.re, t.im], ?_⟩
    apply Finset.image_injective pgC_injective
    rw [h, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    have ht : pgC (!₂[t.re, t.im] : P) = t := by apply Complex.ext <;> simp [pgC]
    simp only [Function.comp_apply]
    rw [pgC_dirSim, ht, Complex.norm_mul_exp_arg_mul_I]

/-- `DirectSim` is transitive (shared lemma `Shared.directSim_trans`, hub task #7049). -/
theorem directSim_trans {U V W : Finset P} (h : DirectSim U V) (h' : DirectSim V W) :
    DirectSim U W :=
  MobilityMatters.Survey.PatternSequences.Shared.directSim_trans h h'

/-- The rotation by `a` sectors. -/
def turnBy (q a : ℕ) : ℂ := Complex.exp (2 * Real.pi * a / q * Complex.I)

theorem rel_injective (c : P) : Function.Injective (rel c) :=
  fun _ _ h => pgC_injective (sub_left_injective h)

/-- Two sets with the same places in the sectors are directly similar. -/
theorem directSim_of_fan {V W : Finset P} {c c' : P} {q : ℕ} {M : Finset ℂ} {s s' : ℂ}
    (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : V.image (rel c) = (Finset.range q ×ˢ M).image fun a => s * turnBy q a.1 * a.2)
    (h' : W.image (rel c') = (Finset.range q ×ˢ M).image fun a => s' * turnBy q a.1 * a.2) :
    DirectSim V W := by
  refine directSim_iff.2 ⟨s' / s, div_ne_zero hs' hs, pgC c' - s' / s * pgC c, ?_⟩
  have e1 : W.image pgC = (W.image (rel c')).image fun z => pgC c' + z := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => by simp [rel]
  have e2 : (V.image fun x => pgC c' - s' / s * pgC c + s' / s * pgC x) =
      (V.image (rel c)).image fun z => pgC c' + s' / s * z := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp only [Function.comp_apply, rel]; ring
  rw [e1, e2, h, h', Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  simp only [Function.comp_apply]
  field_simp

/-! ### Sectors -/

theorem turnBy_add (q a b : ℕ) : turnBy q (a + b) = turnBy q a * turnBy q b := by
  unfold turnBy
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem turnBy_self {q : ℕ} (hq : 2 ≤ q) : turnBy q q = 1 := by
  unfold turnBy
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [mul_div_assoc, div_self this, mul_one, Complex.exp_two_pi_mul_I]

theorem one_mem_cone {q : ℕ} (hq : 2 ≤ q) : (1 : ℂ) ∈ Cone q := by
  have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨one_ne_zero, by simp, by rw [Complex.arg_one]; positivity⟩

theorem polar (z : ℂ) : z = ‖z‖ * Complex.exp (z.arg * Complex.I) :=
  (Complex.norm_mul_exp_arg_mul_I z).symm

theorem arg_polar {r θ : ℝ} (hr : 0 < r) (h : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (r * Complex.exp (θ * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hr h

theorem sector_le {q : ℕ} (hq : 2 ≤ q) : 2 * Real.pi / q ≤ Real.pi := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

/-- Every point other than the centre is in one of the `q` sectors. -/
theorem exists_sector {q : ℕ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    ∃ a < q, ∃ w ∈ Cone q, z = turnBy q a * w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpi := Real.pi_pos
  obtain ⟨T, h0, h1, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ T < 2 * Real.pi ∧
      z = ‖z‖ * Complex.exp (T * Complex.I) := by
    rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, h, by linarith [Complex.arg_le_pi z], polar z⟩
    · refine ⟨z.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_⟩
      have : ((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          z.arg * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact polar z
  set w : ℝ := 2 * Real.pi / q with hw
  have hw0 : 0 < w := by positivity
  have hqw : q * w = 2 * Real.pi := by rw [hw]; field_simp
  have ha := Nat.floor_le (div_nonneg h0 hw0.le)
  have hb := Nat.lt_floor_add_one (T / w)
  rw [le_div_iff₀ hw0] at ha
  rw [div_lt_iff₀ hw0] at hb
  set a := ⌊T / w⌋₊
  have haq : a < q := by
    by_contra h
    have : (q : ℝ) ≤ a := by exact_mod_cast not_lt.1 h
    nlinarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have harg : (‖z‖ * Complex.exp ((T - a * w : ℝ) * Complex.I)).arg = T - a * w :=
    arg_polar hn ⟨by linarith, by linarith [sector_le hq]⟩
  refine ⟨a, haq, ‖z‖ * Complex.exp ((T - a * w : ℝ) * Complex.I), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hn.ne') (Complex.exp_ne_zero _)
  · rw [harg]; linarith
  · rw [harg]; linarith
  · rw [turnBy, mul_left_comm, ← Complex.exp_add]
    conv_lhs => rw [hT]
    congr 2
    rw [hw]; push_cast; ring

/-- The sectors are disjoint. -/
theorem sector_inj {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : a < q) (hb : b < q) {z w : ℂ}
    (hz : z ∈ Cone q) (hw : w ∈ Cone q) (h : turnBy q a * z = turnBy q b * w) :
    a = b ∧ z = w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpi := Real.pi_pos
  have hab : a = b := by
    obtain ⟨hz0, hz1, hz2⟩ := hz
    obtain ⟨hw0, hw1, hw2⟩ := hw
    have nt : ∀ c, ‖turnBy q c‖ = 1 := fun c => by
      rw [turnBy, show (2 * Real.pi * c / q * Complex.I : ℂ) =
        ((2 * Real.pi * c / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hn : ‖z‖ = ‖w‖ := by
      have := congrArg norm h
      rwa [norm_mul, norm_mul, nt, nt, one_mul, one_mul] at this
    rw [polar z, polar w, hn, mul_left_comm, mul_left_comm (turnBy q b)] at h
    have h' := mul_left_cancel₀ (by exact_mod_cast (norm_pos_iff.2 hw0).ne') h
    rw [turnBy, turnBy, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int] at h'
    obtain ⟨n, hn'⟩ := h'
    set d : ℝ := 2 * Real.pi / q with hd
    have hd0 : 0 < d := by positivity
    have hqd : q * d = 2 * Real.pi := by rw [hd]; field_simp
    have key : a * d + z.arg = b * d + w.arg + n * (2 * Real.pi) := by
      have : ((a * d + z.arg : ℝ) : ℂ) * Complex.I =
          ((b * d + w.arg + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [hd]; push_cast; linear_combination hn'
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
    rw [← hqd] at key
    have k1 : (((a : ℤ) - b - n * q : ℤ) : ℝ) * d < 1 * d := by push_cast; nlinarith
    have k2 : (-1) * d < (((a : ℤ) - b - n * q : ℤ) : ℝ) * d := by push_cast; nlinarith
    have k1' := lt_of_mul_lt_mul_right k1 hd0.le
    have k2' := lt_of_mul_lt_mul_right k2 hd0.le
    have k3 : (a : ℤ) - b - n * q < 1 := by exact_mod_cast k1'
    have k4 : -1 < (a : ℤ) - b - n * q := by exact_mod_cast k2'
    have k5 : (a : ℤ) - b = n * q := by omega
    have : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    rw [this] at k5; omega
  subst hab
  exact ⟨rfl, mul_left_cancel₀ (Complex.exp_ne_zero _) h⟩

/-- **The places of a pattern in the sectors.** -/
theorem exists_fan {V : Finset P} {q : ℕ} (hV : V.Nonempty) (hc : centroid V ∉ V) (hq : 2 ≤ q)
    (hd : q ∣ symQ V) : ∃ s : ℂ, s ≠ 0 ∧ ∃ M : Finset ℂ, 1 ∈ M ∧ (∀ z ∈ M, z ∈ Cone q) ∧
      M.card * q = V.card ∧ V.image (rel (centroid V)) =
        (Finset.range q ×ˢ M).image fun a => s * turnBy q a.1 * a.2 := by
  set c := centroid V
  obtain ⟨k, hk⟩ := hV
  have hne : ∀ x ∈ V, rel c x ≠ 0 := fun x hx h =>
    hc (pgC_injective (sub_eq_zero.1 h) ▸ hx)
  have hs := hne k hk
  set s := rel c k
  have hrot : ∀ (a : ℕ), ∀ z ∈ V.image (rel c), turnBy q a * z ∈ V.image (rel c) := by
    intro a z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨d, hd⟩ := hd
    refine Finset.mem_image.2 ⟨_, rot_mem ⟨k, hk⟩ (a * d) hx, ?_⟩
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hd0 : (d : ℂ) ≠ 0 := by
      have := one_le_symQ ⟨k, hk⟩
      rw [hd] at this
      exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
    rw [rel, pgC_rotAbout, add_sub_cancel_left, turnBy, hd]
    congr 2
    push_cast
    field_simp
  let M : Finset ℂ := ((V.image (rel c)).image (· / s)).filter (· ∈ Cone q)
  have hM : ∀ {z}, z ∈ M ↔ s * z ∈ V.image (rel c) ∧ z ∈ Cone q := by
    intro z
    simp only [M, Finset.mem_filter]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      rwa [mul_div_cancel₀ _ hs]
    · exact Finset.mem_image.2 ⟨_, h, mul_div_cancel_left₀ _ hs⟩
  have himg : V.image (rel c) =
      (Finset.range q ×ˢ M).image fun a => s * turnBy q a.1 * a.2 := by
    ext y
    constructor
    · intro hy
      have hy0 : y ≠ 0 := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hne x hx
      obtain ⟨a, ha, w, hw, e⟩ := exists_sector hq (div_ne_zero hy0 hs)
      have e' : y = s * turnBy q a * w := by rw [mul_assoc, ← e, mul_div_cancel₀ _ hs]
      refine Finset.mem_image.2 ⟨(a, w), Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
        hM.2 ⟨?_, hw⟩⟩, e'.symm⟩
      have h1 : turnBy q (q - a) * turnBy q a = 1 := by
        rw [← turnBy_add, Nat.sub_add_cancel ha.le, turnBy_self hq]
      have : s * w = turnBy q (q - a) * y := by
        rw [e']; linear_combination (-(s * w)) * h1
      rw [this]; exact hrot _ _ hy
    · intro hy
      obtain ⟨⟨a, w⟩, h, rfl⟩ := Finset.mem_image.1 hy
      have := hrot a _ (hM.1 (Finset.mem_product.1 h).2).1
      convert this using 1
      ring
  refine ⟨s, hs, M, hM.2 ⟨?_, one_mem_cone hq⟩, fun z hz => (hM.1 hz).2, ?_, himg⟩
  · rw [mul_one]; exact Finset.mem_image_of_mem _ hk
  · have h1 := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ (rel_injective c), Finset.card_image_of_injOn,
      Finset.card_product, Finset.card_range] at h1
    · rw [h1, mul_comm]
    · rintro ⟨a, z⟩ h ⟨b, w⟩ h' e
      have h := Finset.mem_product.1 (Finset.mem_coe.1 h)
      have h' := Finset.mem_product.1 (Finset.mem_coe.1 h')
      simp only [mul_assoc] at e
      obtain ⟨rfl, rfl⟩ := sector_inj hq (Finset.mem_range.1 h.1) (Finset.mem_range.1 h'.1)
        (hM.1 h.2).2 (hM.1 h'.2).2 (mul_left_cancel₀ hs e)
      rfl

/-! ### Choices for the plan -/

/-- A set with the point 1 and at most `u + 2` points is numbered by 1 and `u + 1` places. -/
theorem exists_places {M : Finset ℂ} {u : ℕ} (h1 : 1 ∈ M) (hc : M.card ≤ u + 2) :
    ∃ e : ℕ → ℂ, (∀ j, e j ∈ M) ∧ ∀ z ∈ M, z = 1 ∨ ∃ j < u + 1, e j = z := by
  have hcard : Fintype.card {z // z ∈ M.erase 1} ≤ Fintype.card (Fin (u + 1)) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem h1, Fintype.card_fin]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun j => if h : ∃ x, (f x).1 = j then (h.choose : ℂ) else 1, fun j => ?_, fun z hz => ?_⟩
  · dsimp only
    split_ifs with h
    · exact Finset.mem_of_mem_erase h.choose.2
    · exact h1
  · by_cases hz1 : z = 1
    · exact .inl hz1
    · have hx : ∃ x, (f x).1 = (f ⟨z, Finset.mem_erase.2 ⟨hz1, hz⟩⟩).1 := ⟨_, rfl⟩
      refine .inr ⟨_, (f ⟨z, Finset.mem_erase.2 ⟨hz1, hz⟩⟩).2, ?_⟩
      dsimp only
      rw [dite_eq_left hx, f.injective (Fin.ext hx.choose_spec)]

/-- A direction in the open sector that separates the lanes of finitely many points. -/
theorem exists_dir {q : ℕ} (hq : 2 ≤ q) (L : Finset ℂ) :
    ∃ d : ℂ, d ∈ Cone q ∧ 0 < d.arg ∧ ‖d‖ = 1 ∧ ∀ z ∈ L, ∀ w ∈ L,
      (z * (starRingEnd ℂ) d).im = (w * (starRingEnd ℂ) d).im → z = w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpi := Real.pi_pos
  have hle := sector_le hq
  have hinf : (Set.Ioo 0 (2 * Real.pi / q)).Infinite := Set.Ioo_infinite (by positivity)
  have him : ∀ (z : ℂ) (φ : ℝ), (z * (starRingEnd ℂ) (Complex.exp (φ * Complex.I))).im =
      z.im * Real.cos φ - z.re * Real.sin φ := by
    intro z φ
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  by_contra hno
  have hbad : ∀ φ ∈ Set.Ioo 0 (2 * Real.pi / q), ∃ v ∈ (L ×ˢ L).image (fun a => a.1 - a.2),
      v ≠ 0 ∧ v.im * Real.cos φ - v.re * Real.sin φ = 0 := by
    intro φ hφ
    by_contra hv
    have harg : (Complex.exp (φ * Complex.I)).arg = φ := by
      have := arg_polar one_pos (θ := φ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      rwa [Complex.ofReal_one, one_mul] at this
    refine hno ⟨Complex.exp (φ * Complex.I), ⟨Complex.exp_ne_zero _, by rw [harg]; exact hφ.1.le,
      by rw [harg]; exact hφ.2⟩, by rw [harg]; exact hφ.1, Complex.norm_exp_ofReal_mul_I φ, ?_⟩
    intro z hz w hw h
    by_contra hzw
    rw [him, him] at h
    refine hv ⟨z - w, Finset.mem_image.2 ⟨(z, w), Finset.mem_product.2 ⟨hz, hw⟩, rfl⟩,
      sub_ne_zero.2 hzw, ?_⟩
    rw [Complex.sub_im, Complex.sub_re]; linarith
  choose! v hv hv0 hv1 using hbad
  obtain ⟨φ, hφ, ψ, hψ, hne, he⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (fun φ hφ => Finset.mem_coe.2 (hv φ hφ)) (Finset.finite_toSet _)
  have a1 := hv1 φ hφ
  have a2 := hv1 ψ hψ
  rw [← he] at a2
  have hs : Real.sin (φ - ψ) ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hφ.1, hψ.2])
      (by linarith [hφ.2, hψ.1])).1 h))
  rw [Real.sin_sub] at hs
  apply hv0 φ hφ
  apply Complex.ext
  · exact (mul_eq_zero.1 (show (v φ).re * (Real.sin φ * Real.cos ψ - Real.cos φ * Real.sin ψ) = 0 by
      linear_combination Real.cos φ * a2 - Real.cos ψ * a1)).resolve_right hs
  · exact (mul_eq_zero.1 (show (v φ).im * (Real.sin φ * Real.cos ψ - Real.cos φ * Real.sin ψ) = 0 by
      linear_combination Real.sin φ * a2 - Real.sin ψ * a1)).resolve_right hs

/-- The number of the earlier patterns similar to pattern `i`. -/
def occN (S : Fin m → Finset P) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => j < i ∧ DirectSim (S j) (S i)).card

theorem occN_lt (S : Fin m → Finset P) (i : Fin m) : occN S i < muS S := by
  have h1 : occN S i < (Finset.univ.filter fun j => DirectSim (S j) (S i)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.2⟩
    · simp [directSim_refl]
    · simp
  refine h1.trans_le ?_
  unfold muS
  convert Finset.le_sup (f := fun i => (Finset.univ.filter fun j => DirectSim (S j) (S i)).card)
    (Finset.mem_univ i)

theorem occN_strict (S : Fin m → Finset P) {i j : Fin m} (hij : i < j)
    (h : DirectSim (S i) (S j)) : occN S i < occN S j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.1.trans hij, directSim_trans hk.2.2 h⟩
  · simp [hij, h]
  · simp

end Fan

open Fan

/-! ### P6 -/

/-- **P6: good plans exist** for every sequence without central patterns whose symmetricities are
multiples of `q`. -/
theorem plansExist : PlansExist := by
  intro m g μ q u S hm hq hu hS hμ
  choose s hs M h1 hcone hcard himg using fun i =>
    exists_fan (hS i).1 (hS i).2.1 hq (hS i).2.2.1
  have hMc : ∀ i, (M i).card ≤ u + 2 := fun i =>
    Nat.le_of_mul_le_mul_right ((hcard i).le.trans (hS i).2.2.2) (by omega : 0 < q)
  choose e he hcov using fun i => exists_places (h1 i) (hMc i)
  obtain ⟨d, hd, hd0, hd1, hlane⟩ := exists_dir hq (Finset.univ.image fun i => e i 0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, (e i 0 * (starRingEnd ℂ) d).re < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => (e i 0 * (starRingEnd ℂ) d).re).bddAbove
    exact ⟨B + 1, fun i => lt_of_le_of_lt (hB ⟨i, rfl⟩) (lt_add_one B)⟩
  let p : Plan m g μ :=
    { pos := hm
      tar := fun i j => if j.1 < u then e i (j.1 + 1) else 1
      lead := fun i => e i 0
      occ := fun i => ⟨occN S i, (occN_lt S i).trans_le hμ⟩
      dir := d
      lvl := fun i => B + i.1
      used := u }
  have hmarks : ∀ i, p.marks i = M i := by
    intro i
    ext z
    simp only [Plan.marks, p, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact h1 i
      · exact he i 0
      · rw [ite_eq_left hj]; exact he i _
    · intro hz
      rcases hcov i z hz with h | ⟨j, hj, h⟩
      · exact .inl h
      · rcases j with _ | j
        · exact .inr (.inl h.symm)
        · exact .inr (.inr ⟨⟨j, by omega⟩, by simp only; omega, by
            simp only; rw [ite_eq_left (by omega)]; exact h⟩)
  have htar : ∀ i j, p.tar i j ∈ M i := by
    intro i j
    simp only [p]
    split_ifs
    · exact he i _
    · exact h1 i
  refine ⟨p, rfl, ?_⟩
  exact
    { tar_mem := fun i j => hcone i _ (htar i j)
      lead_mem := fun i => hcone i _ (he i 0)
      dir_mem := ⟨hd, hd0, hd1⟩
      lane_inj := fun i i' h => hlane _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i')) h
      lvl_inj := fun i i' h => Fin.ext (by
        have h' : (B + i.1 : ℝ) = B + i'.1 := h
        exact_mod_cast add_left_cancel h')
      below := fun i j => lt_of_lt_of_le (hB i) (le_add_of_nonneg_right (Nat.cast_nonneg _))
      tar_marks := fun i j => by rw [hmarks]; exact htar i j
      occ_inj := by
        intro i i' ht hl ho
        have hm' : p.marks i = p.marks i' := by
          unfold Plan.marks
          rw [hl]
          congr 2
          exact Finset.image_congr fun j hj => ht j (by simpa using hj)
        rw [hmarks, hmarks] at hm'
        have ho' : occN S i = occN S i' := congrArg Fin.val ho
        have hi' := himg i'
        rw [← hm'] at hi'
        rcases lt_trichotomy i i' with h | h | h
        · exact absurd ho' (occN_strict S h (directSim_of_fan (hs i) (hs i') (himg i) hi')).ne
        · exact h
        · exact absurd ho' (occN_strict S h (directSim_of_fan (hs i') (hs i) hi' (himg i))).ne'
      forms := fun i => ⟨s i, hs i, by rw [hmarks]; exact himg i⟩ }

/-! ### P5 -/

/-- **P5: the state at the end of P3 shows the pattern.** -/
theorem shows_formed (p : ℕ → Plan m g μ) (q : ℕ) (S : Fin m → Finset P) : Shows p q S := by
  intro _ hp n T i s hF
  obtain ⟨k, hk, hS⟩ := hp.forms i
  refine directSim_of_fan (c' := T.c) hk T.base_ne hS ?_
  have hsec : ∀ l : Col g μ, (l = .init ∨ l = .up ∨ ∃ j : Fin g, j.1 < (p q).used ∧ l = .grp j) →
      ∀ a < q, ∃ r, T.job r = l ∧ T.sec r = T.base * turnBy q a := by
    intro l hl a ha
    have : T.base * turnBy q a ∈ (Finset.univ.filter fun i => T.job i = l).image T.sec := by
      rw [T.cover l hl]
      exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, rfl⟩
    obtain ⟨r, hr, e⟩ := Finset.mem_image.1 this
    exact ⟨r, (Finset.mem_filter.1 hr).2, e⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, points, Finset.mem_univ,
    true_and, exists_exists_eq_and, Prod.exists]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨-, h0, h1, h2⟩ := hF r
    obtain ⟨a, ha, hsa⟩ := T.sec_mem r
    have fin : ∀ z ∈ (p q).marks i, rel T.c (s.pos r) = z * T.sec r →
        ∃ a b, (a < q ∧ b ∈ (p q).marks i) ∧ T.base * turnBy q a * b = rel T.c (s.pos r) := by
      intro z hz e
      refine ⟨a, z, ⟨ha, hz⟩, ?_⟩
      rw [e, hsa, turnBy]; ring
    rcases T.job_ok r with h | h | ⟨j, h⟩
    · exact fin 1 (Finset.mem_insert_self _ _) (by rw [(h0 h).2, one_mul])
    · obtain ⟨-, z, hz, e⟩ := h1 h
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fin _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) e
    · obtain ⟨-, z, hz, e⟩ := h2 j h
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fin _ (hp.tar_marks i j) e
  · rintro ⟨a, z, ⟨ha, hz⟩, rfl⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · obtain ⟨r, hj, e⟩ := hsec .init (.inl rfl) a ha
      exact ⟨r, by rw [((hF r).2.1 hj).2, e, mul_one]⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · obtain ⟨r, hj, e⟩ := hsec .up (.inr (.inl rfl)) a ha
      obtain ⟨-, z, hz, e'⟩ := (hF r).2.2.1 hj
      rw [Set.mem_singleton_iff] at hz
      exact ⟨r, by rw [e', e, hz]; ring⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨r, hr, e⟩ := hsec (.grp j) (.inr (.inr ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩)) a ha
      obtain ⟨-, z, hz, e'⟩ := (hF r).2.2.2 j hr
      rw [Set.mem_singleton_iff] at hz
      exact ⟨r, by rw [e', e, hz]; ring⟩

/-! ### P7 -/

/-- **P7: the counts** of a feasible instance with `q(Γ) > 1` and no central pattern. -/
theorem counts : Counts := by
  intro w hw hq hc
  have hΓ : (startSet w).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := symQ_le_card (startSet w)
    rw [h, Finset.card_empty] at this
    rw [h] at hq
    omega
  have hfree : centroid (startSet w) ∉ startSet w := fun h => by
    rw [symQ_of_centroid_mem h] at hq; omega
  have hcard : (startSet w).card = w.1 := by
    rw [startSet, Finset.card_image_of_injective _ w.2.2.startDistinct, Finset.card_univ,
      Fintype.card_fin]
  have hdvd : ∀ {V : Finset P} {q : ℕ}, V.Nonempty → centroid V ∉ V → 2 ≤ q → q ∣ symQ V →
      q ∣ V.card := fun hV hf hq hd => by
    obtain ⟨-, -, M, -, -, h, -⟩ := exists_fan hV hf hq hd
    exact ⟨M.card, by rw [← h, mul_comm]⟩
  have hn : w.1 = alpha (startSet w) * symQ (startSet w) := by
    rw [alpha_formula hΓ, ite_eq_right hfree, Nat.sub_zero, Nat.add_zero,
      Nat.div_mul_cancel (hdvd hΓ hfree hq dvd_rfl), hcard]
  have hd : ∀ i, symQ (startSet w) ∣ symQ (w.2.2.seq i) := fun i => by
    have := hw.sym i
    rwa [core, Finset.erase_eq_of_notMem (hc i)] at this
  have hd' : ∀ i, symQ (startSet w) ∣ (w.2.2.seq i).card := fun i =>
    hdvd (w.2.2.nonempty i) (hc i) hq (hd i)
  refine ⟨?_, hn, fun i => ⟨hd i, hd' i⟩⟩
  by_contra h2
  have ha : alpha (startSet w) = 1 := by have := alpha_pos hΓ; omega
  rw [ha, one_mul] at hn
  have one : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ (w.2.2.seq i).image (rel (centroid (w.2.2.seq i))) =
      (Finset.range (symQ (startSet w)) ×ˢ {1}).image
        fun a => s * turnBy (symQ (startSet w)) a.1 * a.2 := by
    intro i
    obtain ⟨s, hs, M, h1, -, h, himg⟩ := exists_fan (w.2.2.nonempty i) (hc i) hq (hd i)
    have hM : M.card ≤ 1 := by
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < symQ (startSet w))
      rw [h, one_mul, ← hn]; exact hw.size i
    have : M = {1} := Finset.eq_singleton_iff_unique_mem.2
      ⟨h1, fun z hz => Finset.card_le_one.1 hM z hz 1 h1⟩
    exact ⟨s, hs, this ▸ himg⟩
  obtain ⟨s, hs, e⟩ := one ⟨0, w.2.2.length⟩
  obtain ⟨s', hs', e'⟩ := one ⟨(0 + 1) % w.2.1, Nat.mod_lt _ w.2.2.length⟩
  exact w.2.2.consecutive ⟨0, w.2.2.length⟩ (directSim_of_fan hs hs' e e')

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
