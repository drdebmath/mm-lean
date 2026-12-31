module

public import MobilityMatters.Survey.PatternSequences.Das2015.ThreeRobots
public import MobilityMatters.Survey.PatternSequences.Das2015.SymmetricCircles
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# `pattern-sequences/ssync-chirality`, step S6: Theorem 1 of [Das2015Sequences], the "if" half

Hub task #6851 (plan G of #6841).  This file joins S1 (`EngineStep`), S2 (`ThreeRobots`) and S5
(`SymmetricCircles`) to one program for all teams, starts and series of the class of Theorem 1.

**Source.**  [Das2015Sequences] Theorem 1, p. 138 (statement and proof); Definitions 3 and 4 and
Lemma 4, pp. 136-137; Lemma 5, p. 137; Lemma 6, pp. 137-138.  Theorem 1 gives every pattern `P_i`
its own stretch, so that oblivious robots read from the configuration which pattern comes next.

**The rule for `n ≥ 4`** (`Rel`).  With `q = ρ(P_i)`, pattern `i` has the stretch
`k_i ∈ [16 q, 32 q]`.  All `k_i` are different, and no pattern is itself stretched with one of them
(`exists_stretch`).  A stretched configuration tells its stretch, so its pattern (`Str.unique`, S5).
In any other configuration the next pattern is the one after the pattern formed now, or the first
one (`Next`).  On the way to pattern `i`, in the order of a decreasing measure (`Dat.St`):
1. *not stretched*: a class of robots moves out (Lemma 4), or one robot if there is no symmetry;
2. *a robot at the centre, no symmetry*: it moves to a free radius (`centre_step`, S5);
3. *two or more robots outside, not a polygon of an order that divides `q`*: some return (Lemma 4);
4. *one robot outside*: `one_step` (Lemma 6);
5. *a polygon outside, or only the outer robots are missing*: Lemma 5.

If a robot is on the centroid and the configuration has a symmetry, only that robot moves, to any
point that gives one of these states (G4).  For `n = 3` the rule is `rule3` of S2.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Theorem 1, "if", p. 138 | `theorem1If` | PROVED for series of `m ≥ 2` patterns (see Limits) |
| row `obligation_Das2015Sequences_ssync_chirality_0` at `model_ssync_chirality` | `result_row_at_model` | PROVED through `row_iff_theorem1If`; not booked by this task |
| row `obligation_optimal_colours_ssync_chirality` at `model_ssync_chirality` | `colours_row_at_model` | PROVED through `colours_iff_theorem1If`; not booked by this task |
| p. 138: a separate stretch for each pattern | `exists_stretch`, `Fam.aim_unique` | PROVED |
| p. 138: the case `n = 3` | `three_solvesAbs_of_agree` (S2) | used in `theorem1If` |
| the case `n ≥ 4`, every fair abstract run | `exists_works`, `four_solvesAbs` | PROVED |
| the cases `n ≤ 2` are outside the class | `three_le_of_class` | PROVED |
| p. 138: for `q = n` there is a single possible pattern | `directSim_of_full` | PROVED (`n ≥ 2`) |
| Lemma 6 (ii), pp. 137-138, from any configuration with one robot outside | `one_step`, `Dat.Ok.good`, `reach` | PROVED for the rule of this file |
| Lemma 4, the case `q = 1`, p. 136 | `Dat.Ok.good`, `Dat.Ok.cover` | PROVED with one robot outside in the place of `BCC` (G5) |
| Theorem 1, "only if", p. 138 | `Theorem1OnlyIf` | not in this file (step S7, #6849) |

## Gaps in the written proof of the source, and how they are closed here

They are gaps in the proof, not errors in Theorem 1.
* **G1**, p. 138: the point left for the pivot robot must keep the smallest enclosing circle of the
  others: `exists_spare`, for `n ≥ 4`.
* **G2**, **G3**, p. 137: larger stretches and an order of the moves, from S5.
* **G4**: a robot on the centre of a symmetric configuration chooses its direction in its own frame.
  Here it may take any point that gives a state (`Rel`, `Dat.Ok.cover`).
* **G5**, p. 137: with one robot outside, the point opposite to it on the inner circle can be empty,
  and then the configuration is not `BCC`.  Repair (`one_step`): the outer robot first moves on its
  circle to the point opposite to a robot that is on the inner circle.

## Lemma 6 here and in `BiCircular.lean` (S4)

`BiCircular.lean` proves Lemma 6 from a `BCC`.  It is **not imported**; `one_step` proves the moves
again for stretched configurations.  Two reasons: with S2, S5 and `BiCircular` the import closure
is 61 files, above the budget of 60; and the states here must share one measure and one relation
with Lemmas 4 and 5.  The idea of the moves is that of S4: base point, opposite point, the others
one at a time.  `exists_spare` restates `BiCircular.exists_spare` for `Bal` and without a given base point.

## Limits

* A series of one pattern (`m = 1`) is not an instance of the model (`SeqInstance.consecutive`), so
  this case of Theorem 1 is NOT FORMALISED, as in `SsyncChiralityModel.lean`.
* The rows give no bound on the time, and none is proved here.
* The rule uses choice (`exists_rule`, `Exists.choose`): it is a function of the series and of the
  configuration, not an explicit formula.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.Assembly

open Classical ComplexConjugate

noncomputable section

section Moves

open SymmetricCircles

/-! ## 1. Smallest enclosing circles, and a point that can be left out -/

/-- Every set of at least two points has a disk that it balances: its smallest enclosing disk. -/
theorem exists_bal {A : Finset ℂ} (h2 : 2 ≤ A.card) :
    ∃ (c : ℂ) (ρ : ℝ), 0 < ρ ∧ Bal A c ρ ∧ ∀ x ∈ A, ‖x - c‖ ≤ ρ := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c', ρ, hs⟩ := UniformCircleFormation.AsyncCircle.exists_isSED (hne.image toC.symm)
  have hin : ∀ x ∈ A, ‖x - toC c'‖ ≤ ρ := fun x hx => by
    have := hs.1 _ (Finset.mem_image_of_mem toC.symm hx)
    rwa [← toC_dist, toC.apply_symm_apply] at this
  have hmin : ∀ (d : ℂ) (r : ℝ), (∀ x ∈ A, ‖x - d‖ ≤ r) → ρ ≤ r := fun d r h => by
    refine hs.2 (toC.symm d) r fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← toC_dist, toC.apply_symm_apply, toC.apply_symm_apply]
    exact h y hy
  generalize toC c' = c at hin
  have hρ : 0 < ρ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    by_contra h
    have e : ∀ x ∈ A, x = c := fun x hx => by
      have := hin x hx
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    exact hab ((e a ha).trans (e b hb).symm)
  refine ⟨c, ρ, hρ, fun v => ?_, hin⟩
  by_contra hcon
  push Not at hcon
  have key : ∀ b ∈ A, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖b - (c - t * v)‖ < ρ := by
    intro b hb
    rcases (hin b hb).lt_or_eq with h | h
    · have hc : Continuous fun t : ℝ => ‖b - (c - t * v)‖ := by fun_prop
      have := hc.tendsto' 0 ‖b - c‖ (by simp)
      exact (this.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    · have h3 := hcon b hb h
      have hc : Continuous fun t : ℝ => t * ‖v‖ ^ 2 := by fun_prop
      have h4 := (hc.tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (show 0 < -2 * ((b - c) * conj v).re by linarith))
      filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have ht0 : 0 < t := ht0
      have e := sq_norm_add (b - c) (t * v)
      have e1 : ((b - c) * conj ((t : ℂ) * v)).re = t * ((b - c) * conj v).re := by
        rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
      rw [e1, h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at e
      have e2 : b - (c - t * v) = b - c + t * v := by ring
      rw [e2]
      refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
      rw [e]
      nlinarith
  obtain ⟨t, ht⟩ := ((Finset.eventually_all A).2 key).exists
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image A (fun x => ‖x - (c - t * v)‖) hne
  exact absurd (hmin _ _ hmax) (not_le.2 (ht x hx))

/-- **The repair of G1 in this form**: from at least four points one can be left out so that the
others still balance the same disk. -/
theorem exists_spare {A : Finset ℂ} {c : ℂ} {ρ : ℝ} (h4 : 4 ≤ A.card) (hb : Bal A c ρ) :
    ∃ x ∈ A, Bal (A.erase x) c ρ := by
  set K : Finset ℂ := A.filter fun b => ‖b - c‖ = ρ with hK
  have hull : c ∈ convexHull ℝ (K : Set ℂ) := by
    by_contra hn
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (K : Set ℂ))
      (K.finite_toSet.isClosed_convexHull ℝ) hn
    have hf : ∀ z : ℂ, f z = (z * conj ((f 1 : ℂ) + f Complex.I * Complex.I)).re := by
      intro z
      have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [e, map_add, map_smul, map_smul]
      simp
    obtain ⟨b, hbA, hbn, hb0⟩ := hb (-((f 1 : ℂ) + f Complex.I * Complex.I))
    have h3 := h2 b (subset_convexHull ℝ _ (by simp [hK, hbA, hbn]))
    rw [map_neg, mul_neg, Complex.neg_re, ← hf, map_sub] at hb0
    linarith
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hull
  have hc3 : Fintype.card ι ≤ 3 := by
    have := AffineIndependent.card_le_finrank_succ hi
    have h5 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Complex.finrank_real_complex] at h5
    omega
  set T : Finset ℂ := Finset.univ.image z with hT
  obtain ⟨x, hxA, hxT⟩ : ∃ x ∈ A, x ∉ T := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Finset.card_univ] at this
    omega
  refine ⟨x, hxA, fun v => ?_⟩
  by_contra hcon
  push Not at hcon
  have hneg : ∀ i, ((z i - c) * conj v).re < 0 := by
    intro i
    have hzi : z i ∈ (K : Set ℂ) := hz ⟨i, rfl⟩
    rw [hK, Finset.mem_coe, Finset.mem_filter] at hzi
    exact hcon _ (Finset.mem_erase.2 ⟨fun e => hxT (e ▸ Finset.mem_image_of_mem z
      (Finset.mem_univ i)), hzi.1⟩) hzi.2
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hw1; simp at hw1
  have hs : ∑ i, w i * ((z i - c) * conj v).re = 0 := by
    have e1 : ∑ i, (w i : ℂ) * (z i - c) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have : ∑ i, (w i : ℂ) * z i = c := by simpa [Complex.real_smul] using hwz
      rw [this, ← Complex.ofReal_sum, hw1]; simp
    have e2 := congrArg (fun y : ℂ => (y * conj v).re) e1
    simp only [Finset.sum_mul, Complex.re_sum, zero_mul, Complex.zero_re] at e2
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  have := Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (hneg i)) hne
  linarith

/-- Both ends of a diameter balance the disk. -/
theorem bal_two {I : Finset ℂ} {c d : ℂ} {ρ : ℝ} (hd : ‖d‖ = ρ) (h1 : c - d ∈ I)
    (h2 : c + d ∈ I) : Bal I c ρ := by
  intro v
  rcases le_total 0 (d * conj v).re with h | h
  · exact ⟨_, h2, by simpa using hd, by simpa using h⟩
  · refine ⟨_, h1, by simpa using hd, ?_⟩
    rw [show c - d - c = -d by ring, neg_mul, Complex.neg_re]; linarith

/-! ## 2. The centroid, and configurations without symmetry -/

/-- The centroid of the occupied points. -/
def cen (V : Finset ℂ) : ℂ := (V.card : ℂ)⁻¹ * ∑ x ∈ V, x

/-- The centroid commutes with the direct similarities. -/
theorem cen_sim {V : Finset ℂ} (hV : V.Nonempty) {z b : ℂ} (hz : z ≠ 0) :
    cen (V.image (sim z b)) = sim z b (cen V) := by
  have h0 : (V.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hV).ne'
  unfold cen
  rw [card_image_sim hz, Finset.sum_image fun _ _ _ _ h => sim_inj hz h]
  simp only [sim, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

/-- The centre of a rotational symmetry is the centroid. -/
theorem eq_cen_of_inv {V : Finset ℂ} (hV : V.Nonempty) {c : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (h : Inv m V c) : c = cen V := by
  have h0 : (V.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hV).ne'
  have h1 := sum_inv hm h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  unfold cen
  rw [eq_inv_mul_iff_mul_eq₀ h0]
  linear_combination -h1

/-- Only the identity keeps the configuration. -/
def Rigid (V : Finset ℂ) : Prop := ∀ z b : ℂ, z ≠ 0 → V.image (sim z b) = V → z = 1 ∧ b = 0

/-- A configuration that is not rigid has a symmetry that turns it about its centroid. -/
theorem exists_turn {V : Finset ℂ} (hV : V.Nonempty) (h : ¬ Rigid V) :
    ∃ z b : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ V.image (sim z b) = V ∧ sim z b (cen V) = cen V ∧
      ∀ c, sim z b c = c → c = cen V := by
  unfold Rigid at h
  push Not at h
  obtain ⟨z, b, hz, hi, hn⟩ := h
  have hc : sim z b (cen V) = cen V := by rw [← cen_sim hV hz, hi]
  have hz1 : z ≠ 1 := fun e => hn e (by
    subst e; simpa [sim] using hc)
  refine ⟨z, b, hz, hz1, hi, hc, fun c hc' => ?_⟩
  have h1 : (z - 1) * (c - cen V) = 0 := by
    simp only [sim] at hc hc'
    linear_combination hc' - hc
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hz1))

/-- Direct similarities keep rigidity. -/
theorem rigid_simInv : SimInv Rigid := by
  intro z b hz V h z' b' hz' hi
  have e : V.image (sim (z⁻¹ * (z' * z)) (-(z⁻¹ * b) + z⁻¹ * (b' + z' * b))) = V := by
    rw [← image_sim_sim, ← image_sim_sim, hi, image_sim_inv hz]
  obtain ⟨h1, h2⟩ := h _ _ (mul_ne_zero (inv_ne_zero hz) (mul_ne_zero hz' hz)) e
  have h3 : z' = 1 := by field_simp at h1; exact h1
  subst h3
  field_simp at h2
  exact ⟨rfl, by linear_combination h2⟩

/-- **One robot moves** in a configuration without symmetry. -/
theorem good_single {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop} {V : Finset ℂ} {r w : ℂ}
    (hR : Rigid V) (hr : r ∈ V) (hw : w ∉ V)
    (hstep : ∀ m, St m V → Ex (insert w (V.erase r)) ∨ ∃ m' < m, St m' (insert w (V.erase r))) :
    ∃ φ, Commutes V φ ∧ Good St Ex V φ := by
  have hrw : w ≠ r := fun e => hw (e ▸ hr)
  refine ⟨fun y => if y = r then w else y, ?_, ⟨r, hr, by simpa using hrw⟩, fun A => ?_⟩
  · intro z b hz hi y _
    obtain ⟨rfl, rfl⟩ := hR z b hz hi
    simp [sim]
  by_cases hA : r ∈ A
  · have e : act V (fun y => if y = r then w else y) A = insert w (V.erase r) := by
      ext y
      simp only [act, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases h : x = r
        · subst h; simp [hA]
        · right; simp [h, hx]
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨r, hr, by simp [hA]⟩
        · exact ⟨y, h2, by simp [h1]⟩
    rw [e]
    refine ⟨?_, fun _ => hstep⟩
    rw [Finset.card_insert_of_notMem fun h => hw (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hr]
    have := Finset.card_pos.2 ⟨r, hr⟩
    omega
  · have e : act V (fun y => if y = r then w else y) A = V := by
      refine act_eq_self ?_
      rintro ⟨y, _, hy, hne⟩
      by_cases h : y = r
      · exact hA (h ▸ hy)
      · simp [h] at hne
    rw [e]
    refine ⟨rfl, ?_⟩
    rintro ⟨y, _, hy, hne⟩
    by_cases h : y = r
    · exact absurd (h ▸ hy) hA
    · simp [h] at hne

/-- The class steps of S5 keep the number of robots. -/
theorem ClassStep.card {V : Finset ℂ} {c : ℂ} {Q : Finset ℂ → Prop} (h : ClassStep V c Q) :
    ClassStep V c fun V' => Q V' ∧ V'.card = V.card := by
  obtain ⟨g, x, w, hg, hG, hx, hxc, hwc, hw, hQ⟩ := h
  exact ⟨g, x, w, hg, hG, hx, hxc, hwc, hw, fun B hB hu => ⟨hQ B hB hu,
    card_swap hxc hwc (fun u h => (hG u (root_ne_zero hg (hu u h))).2 (hu u h) x hx)
      fun u h => hw u (hu u h)⟩⟩

/-! ## 3. One robot outside -/

/-- One robot far outside a balanced disk is a stretched configuration. -/
theorem str_one {q : ℕ} {k : ℝ} {V I : Finset ℂ} {f c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h2 : 2 ≤ I.card) (hin : ∀ x ∈ I, ‖x - c‖ ≤ ρ) (hb : Bal I c ρ) (hf : ‖f - c‖ = k * ρ)
    (hV : V = insert f I) : Str q k V I {f} c ρ := by
  obtain ⟨x, hx, hxn, -⟩ := hb 0
  refine ⟨by rw [hV, Finset.insert_eq, Finset.union_comm], hρ, h2, Finset.singleton_nonempty f, hin,
    ⟨x, hx, hxn⟩, fun y hy => by rw [Finset.mem_singleton.1 hy, hf], ?_, Or.inl hb⟩
  intro y hy y' hy' hne
  exact absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hy').symm) hne

/-- With one robot outside there is no symmetry. -/
theorem Str.rigid {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {V I : Finset ℂ} {f c : ℂ} {ρ : ℝ}
    (h : Str q k V I {f} c ρ) : Rigid V := by
  intro z b hz hV
  have h' := h.map hz b
  rw [hV] at h'
  obtain ⟨-, h2, h3, -, -⟩ := h.unique h' hk le_rfl (by linarith) le_rfl (by linarith)
  have hf : sim z b f = f := by
    have : sim z b f ∈ ({f} : Finset ℂ) := by
      rw [h2]; exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self f)
    exact Finset.mem_singleton.1 this
  have hfc := h.ne_c hk (Finset.mem_singleton_self f)
  have h1 : (z - 1) * (f - c) = 0 := by
    simp only [sim] at hf h3
    linear_combination hf + h3
  have hz1 : z = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hfc))
  subst hz1
  exact ⟨rfl, by simpa [sim] using hf⟩

/-- **The data of one pattern** `S` (`n ≥ 4` points): the order `q` and the stretch `k`; the data
`e, p0, p1` of Lemma 5; and for Lemma 6 the centre `o` and the radius `r` of its smallest enclosing
circle, the point `x` that the outer robot takes at the end, the base point `b`, and the point `y`
of the robot that waits opposite the base point. -/
structure Dat where
  q : ℕ
  k : ℝ
  S : Finset ℂ
  e : ℂ
  p0 : ℂ
  p1 : ℕ → ℂ
  o : ℂ
  x : ℂ
  b : ℂ
  y : ℂ
  r : ℝ

/-- What Lemma 6 uses of the pattern. -/
structure Tgt (S : Finset ℂ) (o x b y : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  inn : ∀ p ∈ S, ‖p - o‖ ≤ r
  mx : x ∈ S
  bal : Bal (S.erase x) o r
  mb : b ∈ S.erase x
  bn : ‖b - o‖ = r
  my : y ∈ S.erase x
  yb : y ≠ b
  front : 2 * o - b ∈ S.erase x → y = 2 * o - b

/-- Every pattern of at least four points has such data. -/
theorem exists_tgt {S : Finset ℂ} (h4 : 4 ≤ S.card) : ∃ o x b y r, Tgt S o x b y r := by
  obtain ⟨o, r, hr, hb, hin⟩ := exists_bal (A := S) (by omega)
  obtain ⟨x, hx, hbx⟩ := exists_spare h4 hb
  obtain ⟨b, hbS, hbn, -⟩ := hbx 0
  by_cases h : 2 * o - b ∈ S.erase x
  · refine ⟨o, x, b, 2 * o - b, r, hr, hin, hx, hbx, hbS, hbn, h, fun e => ?_, fun _ => rfl⟩
    have : b - o = 0 := by linear_combination (-1 / 2 : ℂ) * e
    rw [this, norm_zero] at hbn; linarith
  · obtain ⟨y, hy⟩ : ((S.erase x).erase b).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hbS, Finset.card_erase_of_mem hx]; omega
    exact ⟨o, x, b, y, r, hr, hin, hx, hbx, hbS, hbn, Finset.mem_of_mem_erase hy,
      Finset.ne_of_mem_erase hy, fun h' => absurd h' h⟩

/-- The data belong together. -/
structure Dat.Ok (D : Dat) : Prop where
  q1 : 1 ≤ D.q
  hk : 16 * D.q ≤ D.k
  n4 : 4 ≤ D.S.card
  pat : 2 ≤ D.q → Pat D.q D.S D.e D.p0 D.p1
  tgt : Tgt D.S D.o D.x D.b D.y D.r

variable {D : Dat}

/-- The stretch is at least 16. -/
theorem Dat.Ok.k16 (h : D.Ok) : 16 ≤ D.k := sixteen_le h.q1 h.hk

/-- The place of the pattern point `p`, when the outer robot is at `f` and the disk has the centre
`c`: the centre of the pattern goes to `c` and its base point opposite to `f`. -/
def Dat.pm (D : Dat) (c f p : ℂ) : ℂ := c - (f - c) / (D.k * (D.b - D.o)) * (p - D.o)

/-- The places inside the disk. -/
def Dat.T (D : Dat) (c f : ℂ) : Finset ℂ := (D.S.erase D.x).image (D.pm c f)

/-- The number of moves that are still needed before only the outer robot is missing, for the inner
robots `I`: the base point is vacant, or the point opposite to it is vacant, or count the inner
robots that are not on a place. -/
def Dat.mu (D : Dat) (I : Finset ℂ) (c f : ℂ) : ℕ :=
  if I = D.T c f then 0
  else if c - (f - c) / D.k ∉ I then D.S.card + 2
  else if c + (f - c) / D.k ∉ I then D.S.card + 1
  else (((I.erase (c - (f - c) / D.k)).erase (c + (f - c) / D.k)) \
    (((D.T c f).erase (c - (f - c) / D.k)).erase (D.pm c f D.y))).card + 1

/-- A part of `I` has at most as many points as `I`. -/
theorem card_mid_le (I M : Finset ℂ) (u v : ℂ) : (((I.erase u).erase v) \ M).card ≤ I.card :=
  Finset.card_le_card (Finset.sdiff_subset.trans ((Finset.erase_subset _ _).trans
    (Finset.erase_subset _ _)))

/-- The measure when both ends of the diameter are occupied. -/
theorem Dat.mu_front {I : Finset ℂ} {c f : ℂ} (h1 : c - (f - c) / D.k ∈ I)
    (h2 : c + (f - c) / D.k ∈ I) : D.mu I c f ≤ I.card + 1 := by
  unfold Dat.mu
  have := card_mid_le I (((D.T c f).erase (c - (f - c) / D.k)).erase (D.pm c f D.y))
    (c - (f - c) / D.k) (c + (f - c) / D.k)
  by_cases h : I = D.T c f
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h2)]; omega

/-- The measure when the base point is occupied. -/
theorem Dat.mu_base {I : Finset ℂ} (hI : I.card ≤ D.S.card) {c f : ℂ}
    (h1 : c - (f - c) / D.k ∈ I) : D.mu I c f ≤ D.S.card + 1 := by
  by_cases h2 : c + (f - c) / D.k ∈ I
  · exact (Dat.mu_front h1 h2).trans (by omega)
  · unfold Dat.mu
    by_cases h : I = D.T c f
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h, ite_eq_right (not_not.2 h1), ite_eq_left h2]

/-- The measure is at most `n + 2`. -/
theorem Dat.mu_le {I : Finset ℂ} (hI : I.card ≤ D.S.card) (c f : ℂ) :
    D.mu I c f ≤ D.S.card + 2 := by
  by_cases h1 : c - (f - c) / D.k ∈ I
  · exact (Dat.mu_base hI h1).trans (by omega)
  · unfold Dat.mu
    by_cases h : I = D.T c f
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h, ite_eq_left h1]

/-- The places commute with the direct similarities. -/
theorem Dat.pm_sim (D : Dat) {z : ℂ} (b c f p : ℂ) :
    D.pm (sim z b c) (sim z b f) p = sim z b (D.pm c f p) := by
  simp only [Dat.pm, sim]; ring

/-- The set of the inner places commutes with the direct similarities. -/
theorem Dat.T_sim (D : Dat) {z : ℂ} (b c f : ℂ) :
    D.T (sim z b c) (sim z b f) = (D.T c f).image (sim z b) := by
  unfold Dat.T
  rw [Finset.image_image]
  exact Finset.image_congr fun p _ => D.pm_sim b c f p

/-- Direct similarities keep the measure. -/
theorem Dat.mu_sim (D : Dat) {z : ℂ} (hz : z ≠ 0) (b : ℂ) (I : Finset ℂ) (c f : ℂ) :
    D.mu (I.image (sim z b)) (sim z b c) (sim z b f) = D.mu I c f := by
  have e1 : sim z b c - (sim z b f - sim z b c) / D.k = sim z b (c - (f - c) / D.k) := by
    simp only [sim]; ring
  have e2 : sim z b c + (sim z b f - sim z b c) / D.k = sim z b (c + (f - c) / D.k) := by
    simp only [sim]; ring
  have hi := sim_inj (b := b) hz
  unfold Dat.mu
  rw [e1, e2, D.T_sim, D.pm_sim, ← Finset.image_erase hi, ← Finset.image_erase hi,
    ← Finset.image_erase hi, ← Finset.image_erase hi, ← Finset.image_sdiff _ _ hi,
    card_image_sim hz]
  simp only [mem_image_sim hz, (Finset.image_injective hi).eq_iff]

/-- **One round with one robot outside** (Lemma 6 with the repairs of G1 and G5).  In this order:
the outer robot goes opposite to a robot on the circle of the disk; an inner robot goes to the other end
of that diameter; the other inner robots go to free places, one at a time; the robot at that end
goes to its place; the outer robot completes the pattern. -/
theorem one_step (hD : D.Ok) {V I : Finset ℂ} {f c : ℂ} {ρ : ℝ} (h : Str D.q D.k V I {f} c ρ)
    (hV : V.card = D.S.card) : ∃ r ∈ V, ∃ w, w ∉ V ∧ (Formed D.S (insert w (V.erase r)) ∨
      ∃ I' f', Str D.q D.k (insert w (V.erase r)) I' {f'} c ρ ∧ D.mu I' c f' < D.mu I c f) := by
  have hk := hD.k16
  have hk0 : (D.k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D.k ≠ 0)
  have hT := hD.tgt
  have hρ := h.rho
  have hn4 := hD.n4
  have hfn : ‖f - c‖ = D.k * ρ := h.out f (Finset.mem_singleton_self f)
  have hfc : f - c ≠ 0 := sub_ne_zero.2 (h.ne_c hk (Finset.mem_singleton_self f))
  have hfI : f ∉ I := fun hf => h.not_both hk hf (Finset.mem_singleton_self f)
  have hVI : V = insert f I := by rw [h.part, Finset.insert_eq, Finset.union_comm]
  have hIc : I.card + 1 = D.S.card := by
    rw [← hV, hVI, Finset.card_insert_of_notMem hfI]
  have hb : Bal I c ρ := h.kind.resolve_right fun hg => by
    have := hg.1; simp at this
  have hbo : D.b - D.o ≠ 0 := fun e => by
    have := hT.bn; rw [e, norm_zero] at this; linarith [hT.pos]
  set d := (f - c) / D.k with hd
  have hdn : ‖d‖ = ρ := by
    rw [hd, norm_div, hfn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    field_simp
  have hd0 : d ≠ 0 := div_ne_zero hfc hk0
  -- the map of the pattern
  set z1 := -((f - c) / (D.k * (D.b - D.o))) with hz1
  have hz0 : z1 ≠ 0 := neg_ne_zero.2 (div_ne_zero hfc (mul_ne_zero hk0 hbo))
  have hpm : ∀ p, D.pm c f p = sim z1 (c - z1 * D.o) p := fun p => by
    simp only [Dat.pm, sim, hz1]; ring
  have hpmf : D.pm c f = sim z1 (c - z1 * D.o) := funext hpm
  have hinj : Function.Injective (D.pm c f) := by rw [hpmf]; exact sim_inj hz0
  have hzb : z1 * (D.b - D.o) = -d := by rw [hz1, hd]; field_simp
  have hzn : ‖z1‖ * D.r = ρ := by rw [← hT.bn, ← norm_mul, hzb, norm_neg, hdn]
  have hpn : ∀ p ∈ D.S, ‖D.pm c f p - c‖ ≤ ρ := fun p hp => by
    rw [show D.pm c f p - c = z1 * (p - D.o) by rw [hpm]; simp only [sim]; ring, norm_mul, ← hzn]
    exact mul_le_mul_of_nonneg_left (hT.inn p hp) (norm_nonneg _)
  have hB : D.pm c f D.b = c - d := by
    rw [hpm]; simp only [sim]; linear_combination hzb
  have hG : D.pm c f (2 * D.o - D.b) = c + d := by
    rw [hpm]; simp only [sim]; linear_combination -hzb
  set T := D.T c f with hTdef
  have hTb : Bal T c ρ := by
    have := hT.bal.sim z1 (c - z1 * D.o)
    rw [hzn, show sim z1 (c - z1 * D.o) D.o = c by simp only [sim]; ring] at this
    rw [hTdef, Dat.T, hpmf]; exact this
  have hTc : T.card + 1 = D.S.card := by
    rw [hTdef, Dat.T, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hT.mx]
    omega
  have hTn : ∀ w ∈ T, ‖w - c‖ ≤ ρ := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
    exact hpn p (Finset.mem_of_mem_erase hp)
  have hBT : c - d ∈ T := hB ▸ Finset.mem_image_of_mem _ hT.mb
  set Y := D.pm c f D.y with hY
  have hYT : Y ∈ T := Finset.mem_image_of_mem _ hT.my
  have hYB : Y ≠ c - d := fun e => hT.yb (hinj (by rw [hB]; exact e))
  have hGY : c + d ∈ T → Y = c + d := fun hg => by
    rw [← hG] at hg
    rw [hY, hT.front (hinj.mem_finset_image.1 hg), hG]
  have hBG : c - d ≠ c + d := fun e => hd0 (by linear_combination (-1 / 2 : ℂ) * e)
  have hfar : ∀ w, ‖w - c‖ ≤ ρ → w ≠ f := fun w hw e => by
    rw [e, hfn] at hw; nlinarith
  -- an inner robot moves
  have rep : ∀ s ∈ I, ∀ w, w ∉ I → ‖w - c‖ ≤ ρ → Bal (insert w (I.erase s)) c ρ →
      D.mu (insert w (I.erase s)) c f < D.mu I c f →
      ∃ r ∈ V, ∃ w, w ∉ V ∧ (Formed D.S (insert w (V.erase r)) ∨
      ∃ I' f', Str D.q D.k (insert w (V.erase r)) I' {f'} c ρ ∧ D.mu I' c f' < D.mu I c f) := by
    intro s hs w hw hwn hbal hmu
    have hsf : f ≠ s := fun e => hfI (e ▸ hs)
    refine ⟨s, by rw [hVI]; exact Finset.mem_insert_of_mem hs, w, ?_, Or.inr ⟨_, f, ?_, hmu⟩⟩
    · rw [hVI, Finset.mem_insert, not_or]; exact ⟨hfar w hwn, hw⟩
    · refine str_one hρ ?_ ?_ hbal hfn ?_
      · rw [Finset.card_insert_of_notMem fun h => hw (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hs]
        omega
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hwn
        · exact h.inn y (Finset.mem_of_mem_erase hy)
      · rw [hVI, Finset.erase_insert_of_ne hsf, Finset.insert_comm]
  by_cases hIT : I = T
  · -- the outer robot completes the pattern
    refine ⟨f, by rw [hVI]; exact Finset.mem_insert_self _ _, D.pm c f D.x, ?_, Or.inl ?_⟩
    · rw [hVI, Finset.mem_insert, not_or]
      refine ⟨hfar _ (hpn _ hT.mx), fun hx => ?_⟩
      rw [hIT] at hx
      exact Finset.notMem_erase _ _ (hinj.mem_finset_image.1 hx)
    · refine ⟨z1, c - z1 * D.o, hz0, ?_⟩
      rw [hVI, Finset.erase_insert hfI, hIT, hTdef, Dat.T, ← Finset.image_insert,
        Finset.insert_erase hT.mx, hpmf]
  by_cases hBI : c - d ∈ I
  swap
  · -- the outer robot moves
    obtain ⟨b, hbI, hbn, -⟩ := hb 0
    have hf' : ‖c + D.k * (c - b) - c‖ = D.k * ρ := by
      rw [add_sub_cancel_left, norm_mul, norm_sub_rev, hbn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hnI : c + D.k * (c - b) ∉ I := fun hi => by
      have := h.inn _ hi
      rw [hf'] at this; nlinarith
    refine ⟨f, by rw [hVI]; exact Finset.mem_insert_self _ _, c + D.k * (c - b), ?_,
      Or.inr ⟨I, _, str_one hρ h.two h.inn hb hf' ?_, ?_⟩⟩
    · rw [hVI, Finset.mem_insert, not_or]
      refine ⟨fun e => hBI ?_, hnI⟩
      rw [hd, ← e, add_sub_cancel_left, mul_div_cancel_left₀ _ hk0]
      simpa using hbI
    · rw [hVI, Finset.erase_insert hfI]
    · have h1 : D.mu I c f = D.S.card + 2 := by
        unfold Dat.mu; rw [ite_eq_right hIT, ite_eq_left hBI]
      have hb' : c - (c + D.k * (c - b) - c) / D.k = b := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hk0]; ring
      rw [h1]
      exact (Dat.mu_base (by omega) (by rw [hb']; exact hbI)).trans_lt (by omega)
  have hGn : ‖c + d - c‖ ≤ ρ := by rw [add_sub_cancel_left, hdn]
  by_cases hGI : c + d ∈ I
  swap
  · -- the opposite point is taken
    obtain ⟨s, hs⟩ : (I.erase (c - d)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hBI]; omega
    have hsI := Finset.mem_of_mem_erase hs
    have hB' : c - d ∈ insert (c + d) (I.erase s) := Finset.mem_insert_of_mem
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hs).symm, hBI⟩)
    refine rep s hsI _ hGI hGn (bal_two hdn hB' (Finset.mem_insert_self _ _)) ?_
    have h1 : D.mu I c f = D.S.card + 1 := by
      unfold Dat.mu; rw [ite_eq_right hIT, ite_eq_right (not_not.2 hBI), ite_eq_left hGI]
    have hc' : (insert (c + d) (I.erase s)).card = I.card := by
      rw [Finset.card_insert_of_notMem fun h => hGI (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hsI]
      omega
    rw [h1]
    exact (Dat.mu_front hB' (Finset.mem_insert_self _ _)).trans_lt (by omega)
  have h1 : D.mu I c f =
      (((I.erase (c - d)).erase (c + d)) \ ((T.erase (c - d)).erase Y)).card + 1 := by
    unfold Dat.mu; rw [ite_eq_right hIT, ite_eq_right (not_not.2 hBI), ite_eq_right (not_not.2 hGI)]
  set O := (I.erase (c - d)).erase (c + d) with hO
  set M := (T.erase (c - d)).erase Y with hM
  have hOM : O.card = M.card := by
    rw [hO, hM, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hBG.symm, hGI⟩),
      Finset.card_erase_of_mem hBI, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hYB, hYT⟩),
      Finset.card_erase_of_mem hBT]
    omega
  by_cases hne : (O \ M).Nonempty
  · -- a middle robot goes to a free place
    obtain ⟨s, hs⟩ := hne
    obtain ⟨w, hw⟩ : (M \ O).Nonempty := by
      rw [← Finset.card_pos, ← Finset.card_sdiff_comm hOM]; exact Finset.card_pos.2 ⟨s, hs⟩
    obtain ⟨hsO, hsM⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨hwM, hwO⟩ := Finset.mem_sdiff.1 hw
    simp only [hO, Finset.mem_erase] at hsO
    have hwM' := hwM
    simp only [hM, Finset.mem_erase] at hwM'
    have hwG : w ≠ c + d := fun e => hwM'.1 (by rw [hGY (e ▸ hwM'.2.2), e])
    have hwI : w ∉ I := fun hi => hwO (by
      simp only [hO, Finset.mem_erase]; exact ⟨hwG, hwM'.2.1, hi⟩)
    have hB' : c - d ∈ insert w (I.erase s) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hsO.2.1.symm, hBI⟩)
    have hG' : c + d ∈ insert w (I.erase s) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hsO.1.symm, hGI⟩)
    refine rep s hsO.2.2 w hwI (hTn w hwM'.2.2) (bal_two hdn hB' hG') ?_
    rw [h1]
    unfold Dat.mu
    rw [← hd, ← hTdef, ← hY, ← hM]
    split_ifs
    · omega
    · refine Nat.add_lt_add_right ((Finset.card_le_card (t := (O \ M).erase s) ?_).trans_lt
        (Finset.card_erase_lt_of_mem hs)) 1
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
      simp only [Finset.mem_erase, Finset.mem_insert] at ha1
      obtain ⟨h3, h4, h5 | ⟨h5, h6⟩⟩ := ha1
      · exact absurd (h5 ▸ hwM) ha2
      · refine Finset.mem_erase.2 ⟨h5, Finset.mem_sdiff.2 ⟨?_, ha2⟩⟩
        simp only [hO, Finset.mem_erase]; exact ⟨h3, h4, h6⟩
  · -- the robot opposite to the base point goes to its place
    have hsub : O ⊆ M := Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 hne)
    have hEq : O = M := Finset.eq_of_subset_of_card_le hsub hOM.ge
    have hIe : ∀ a, a ∈ I ↔ a = c - d ∨ a = c + d ∨ a ∈ M := fun a => by
      rw [← hEq]
      simp only [hO, Finset.mem_erase]
      constructor
      · intro ha; by_cases h1 : a = c - d <;> by_cases h2 : a = c + d <;> simp [h1, h2, ha]
      · rintro (rfl | rfl | h)
        exacts [hBI, hGI, h.2.2]
    have hTe : ∀ a, a ∈ T ↔ a = c - d ∨ a = Y ∨ a ∈ M := fun a => by
      simp only [hM, Finset.mem_erase]
      constructor
      · intro ha; by_cases h1 : a = c - d <;> by_cases h2 : a = Y <;> simp [h1, h2, ha]
      · rintro (rfl | rfl | h)
        exacts [hBT, hYT, h.2.2]
    have hYG : Y ≠ c + d := fun e => hIT (by ext a; rw [hIe, hTe, e])
    have hYM : Y ∉ M := Finset.notMem_erase _ _
    have hGM : c + d ∉ M := fun hg =>
      hYG (hGY (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)))
    have hYI : Y ∉ I := fun hi => by
      rcases (hIe Y).1 hi with e | e | e
      exacts [hYB e, hYG e, hYM e]
    have hnew : insert Y (I.erase (c + d)) = T := by
      ext a
      rw [Finset.mem_insert, Finset.mem_erase, hIe, hTe]
      constructor
      · rintro (e | ⟨e, e1 | e1 | e1⟩)
        exacts [Or.inr (Or.inl e), Or.inl e1, absurd e1 e, Or.inr (Or.inr e1)]
      · rintro (e | e | e)
        · exact Or.inr ⟨e ▸ hBG, Or.inl e⟩
        · exact Or.inl e
        · exact Or.inr ⟨fun e' => hGM (e' ▸ e), Or.inr (Or.inr e)⟩
    refine rep _ hGI Y hYI (hTn Y hYT) (by rw [hnew]; exact hTb) ?_
    rw [hnew, h1]
    unfold Dat.mu
    rw [ite_eq_left hTdef]
    omega

/-! ## 4. The states on the way to one pattern -/

/-- `V` is a stretched configuration with stretch `k`. -/
def IsStr (q : ℕ) (k : ℝ) (V : Finset ℂ) : Prop := ∃ I F c ρ, Str q k V I F c ρ

/-- Direct similarities keep stretched configurations. -/
theorem isStr_simInv (q : ℕ) (k : ℝ) : SimInv (IsStr q k) := by
  rintro z b hz V ⟨I, F, c, ρ, h⟩
  exact ⟨_, _, _, _, h.map hz b⟩

/-- The states of Lemma 5 for the pattern of `D`. -/
def Dat.C (D : Dat) (m : ℕ) (V : Finset ℂ) : Prop := Con D.q D.k D.S D.e D.p0 D.p1 m V

/-- A bound above all measures of Lemma 5. -/
def Dat.M (D : Dat) : ℕ := (D.S.card + 1) * (D.S.card + 1)

/-- **The states on the way to the pattern of `D`**, with their measure `m`.  In the order of
decreasing measure: a configuration that is not stretched (`R` says that this pattern is the next
one); a robot is at the centre; the outer robots are not yet a polygon or one robot (Lemma 4); one
robot is outside (Lemma 6); the states of Lemma 5. -/
def Dat.St (D : Dat) (R : Finset ℂ → Prop) (m : ℕ) (V : Finset ℂ) : Prop :=
  D.C m V ∨ (V.card = D.S.card ∧ (¬ ∃ m', D.C m' V) ∧
    ((∃ I F c ρ, Str D.q D.k V I F c ρ ∧
      ((∃ f, F = {f} ∧ m = D.M + D.mu I c f) ∨
       (2 ≤ F.card ∧ c ∉ V ∧ SymD D.q c V ∧ m = D.M + D.S.card + 3 + F.card) ∨
       (2 ≤ F.card ∧ c ∈ V ∧ Rigid V ∧ m = D.M + 2 * D.S.card + 4))) ∨
     (¬ IsStr D.q D.k V ∧ R V ∧ (Start D.q V ∨ Rigid V) ∧ m = D.M + 2 * D.S.card + 5)))

/-- The states of Lemma 5 are stretched. -/
theorem Dat.C.isStr {m : ℕ} {V : Finset ℂ} (h : D.C m V) : IsStr D.q D.k V := by
  obtain ⟨I, F, c, ρ, h, -⟩ := h
  exact ⟨I, F, c, ρ, h⟩

/-- The inner and the outer robots are at most all robots. -/
theorem Str.card_le {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ) :
    I.card ≤ V.card ∧ F.card ≤ V.card := by
  rw [h.part]
  exact ⟨Finset.card_le_card Finset.subset_union_left,
    Finset.card_le_card Finset.subset_union_right⟩

/-- The measures of Lemma 5 are below `D.M`. -/
theorem Dat.C.lt {m : ℕ} {V : Finset ℂ} (h : D.C m V) : m < D.M := by
  obtain ⟨I, F, c, ρ, h, hV, rfl, -⟩ := h
  obtain ⟨h1, h2⟩ := Str.card_le h
  have h3 := Finset.card_le_card (Finset.sdiff_subset (s := I) (t := T0 D.S D.k D.e D.p0 D.p1 F c))
  unfold Dat.M
  rw [hV] at h1 h2
  nlinarith

/-- A state has as many robots as the pattern has points. -/
theorem Dat.St.card {R : Finset ℂ → Prop} {m : ℕ} {V : Finset ℂ} (h : D.St R m V) :
    V.card = D.S.card := by
  rcases h with ⟨I, F, c, ρ, -, h, -⟩ | h
  · exact h
  · exact h.1

/-- A state is stretched or `R` holds. -/
theorem Dat.St.str_or {R : Finset ℂ → Prop} {m : ℕ} {V : Finset ℂ} (h : D.St R m V) :
    IsStr D.q D.k V ∨ R V := by
  rcases h with h | ⟨-, -, ⟨I, F, c, ρ, h, -⟩ | h⟩
  · exact Or.inl h.isStr
  · exact Or.inl ⟨I, F, c, ρ, h⟩
  · exact Or.inr h.2.1

/-- Direct similarities keep the states and their measure. -/
theorem Dat.St_simInv (D : Dat) {R : Finset ℂ → Prop} (hR : SimInv R) (m : ℕ) :
    SimInv (D.St R m) := by
  intro z b hz V h
  have hC : ∀ m, SimInv (D.C m) := fun m => con_simInv _ _ _ _ _ _ m
  rcases h with h | ⟨h1, h2, h⟩
  · exact Or.inl (hC m z b hz V h)
  refine Or.inr ⟨by rw [card_image_sim hz, h1],
    fun ⟨m', h'⟩ => h2 ⟨m', simInv_of_inv (hC m') hz h'⟩, ?_⟩
  rcases h with ⟨I, F, c, ρ, h, h'⟩ | ⟨h3, h4, h5, h6⟩
  · refine Or.inl ⟨_, _, _, _, h.map hz b, ?_⟩
    rcases h' with ⟨f, rfl, h'⟩ | ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩
    · exact Or.inl ⟨sim z b f, Finset.image_singleton _ _, by rw [D.mu_sim hz, h']⟩
    · exact Or.inr (Or.inl ⟨by rwa [card_image_sim hz], fun h => h4 ((mem_image_sim hz).1 h),
        fun m hm hi => h5 m hm (hi.of_sim hz), by rwa [card_image_sim hz]⟩)
    · exact Or.inr (Or.inr ⟨by rwa [card_image_sim hz], (mem_image_sim hz).2 h4,
        rigid_simInv z b hz V h5, h6⟩)
  · exact Or.inr ⟨fun h => h3 (simInv_of_inv (isStr_simInv _ _) hz h), hR z b hz V h4,
      h5.imp (start_simInv _ z b hz V) (rigid_simInv z b hz V), h6⟩

/-- The measure is determined by the configuration. -/
theorem Dat.St.unique (hk : 16 ≤ D.k) {R : Finset ℂ → Prop} {m m' : ℕ} {V : Finset ℂ}
    (h : D.St R m V) (h' : D.St R m' V) : m' = m := by
  rcases h with h | ⟨-, hn, h⟩
  · rcases h' with h' | ⟨-, hn', -⟩
    · obtain ⟨I, F, c, ρ, h, -, hm, -⟩ := h
      obtain ⟨I', F', c', ρ', h', -, hm', -⟩ := h'
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h.unique h' hk le_rfl (by linarith) le_rfl (by linarith)
      rw [hm, hm']
    · exact absurd ⟨m, h⟩ hn'
  rcases h' with h' | ⟨-, -, h'⟩
  · exact absurd ⟨m', h'⟩ hn
  rcases h with ⟨I, F, c, ρ, h, hc⟩ | ⟨h, -, -, hm⟩
  · rcases h' with ⟨I', F', c', ρ', h', hc'⟩ | ⟨h', -⟩
    · obtain ⟨rfl, rfl, rfl, -, -⟩ := h.unique h' hk le_rfl (by linarith) le_rfl (by linarith)
      rcases hc with ⟨f, rfl, hm⟩ | ⟨h1, h2, -, hm⟩ | ⟨h1, h2, -, hm⟩ <;>
      rcases hc' with ⟨f', hf, hm'⟩ | ⟨h1', h2', -, hm'⟩ | ⟨h1', h2', -, hm'⟩
      · rw [Finset.singleton_inj] at hf; subst hf; rw [hm, hm']
      · simp at h1'
      · simp at h1'
      · subst hf; simp at h1
      · rw [hm, hm']
      · exact absurd h2' h2
      · subst hf; simp at h1
      · exact absurd h2 h2'
      · rw [hm, hm']
    · exact absurd ⟨I, F, c, ρ, h⟩ h'
  · rcases h' with ⟨I', F', c', ρ', h', -⟩ | ⟨-, -, -, hm'⟩
    · exact absurd ⟨I', F', c', ρ', h'⟩ h
    · rw [hm, hm']

/-- With one robot outside the configuration is a state. -/
theorem Dat.st_one {R : Finset ℂ → Prop} {V I : Finset ℂ} {f c : ℂ} {ρ : ℝ}
    (h : Str D.q D.k V I {f} c ρ) (hV : V.card = D.S.card) :
    ∃ m ≤ D.M + D.mu I c f, D.St R m V := by
  by_cases hC : ∃ m, D.C m V
  · obtain ⟨m, hC⟩ := hC
    exact ⟨m, by have := hC.lt; omega, Or.inl hC⟩
  · exact ⟨_, le_rfl, Or.inr ⟨hV, hC, Or.inl ⟨I, _, c, ρ, h, Or.inl ⟨f, rfl, rfl⟩⟩⟩⟩

/-- The configurations in the course of Lemma 4 are states. -/
theorem Dat.st_red {R : Finset ℂ → Prop} {V : Finset ℂ} {a : ℕ} (h : Red D.q D.k a V)
    (hV : V.card = D.S.card) : ∃ m ≤ D.M + D.S.card + 3 + a, D.St R m V := by
  obtain ⟨I, F, c, ρ, h, rfl, hc, hs⟩ := h
  have h1 := Finset.card_pos.2 h.ne
  by_cases h2 : 2 ≤ F.card
  · by_cases hC : ∃ m, D.C m V
    · obtain ⟨m, hC⟩ := hC
      exact ⟨m, by have := hC.lt; omega, Or.inl hC⟩
    · exact ⟨_, le_rfl, Or.inr ⟨hV, hC, Or.inl ⟨I, F, c, ρ, h, Or.inr (Or.inl ⟨h2, hc, hs, rfl⟩)⟩⟩⟩
  · obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 (show F.card = 1 by omega)
    obtain ⟨m, hm, h3⟩ := Dat.st_one (R := R) h hV
    have := Dat.mu_le (D := D) (hV ▸ (Str.card_le h).1) c f
    exact ⟨m, by omega, h3⟩

/-- A point inside the disk at a distance from the centre that no robot of `I` has. -/
theorem exists_radius (I : Finset ℂ) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w, w ≠ c ∧ ‖w - c‖ < ρ ∧ ∀ x ∈ I, ‖x - c‖ ≠ ‖w - c‖ := by
  obtain ⟨s, hs, hsρ, hsI⟩ := exists_fresh I c hρ
  have e : ‖c + (s : ℂ) - c‖ = s := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine ⟨c + s, fun h => ?_, by rwa [e], fun x hx => by rw [e]; exact hsI x hx⟩
  rw [h, sub_self, norm_zero] at e; linarith

/-- The states of Lemma 5 have a good move, also for `q = 1` (then only the last step occurs). -/
theorem Dat.Ok.con_good (hD : D.Ok) {m : ℕ} {V : Finset ℂ} (h : D.C m V) :
    ∃ φ, Commutes V φ ∧ Good D.C (Formed D.S) V φ := by
  by_cases hq : 2 ≤ D.q
  · exact lemma5_good hD.k16 (hD.pat hq) h
  · obtain ⟨I, F, c, ρ, h1, hV, hm, hC⟩ := id h
    have hC' : Comp D.S D.k I F c ρ := hC.resolve_right fun hg => by
      have h2 := Nat.le_of_dvd hD.q1 hg.2.2.1
      have := hg.2.1; omega
    refine (complete_step (q := D.q) (e := D.e) (p0 := D.p0) (p1 := D.p1) hD.k16 h1 hV hC'
      (I \ T0 D.S D.k D.e D.p0 D.p1 F c).card).good (h1.fix hD.k16) ?_
    rintro V' (hf | ⟨m', hl, hr⟩) m'' hm''
    · exact Or.inl hf
    · have := Dat.St.unique (R := fun _ => True) hD.k16 (Or.inl h) (Or.inl hm'')
      exact Or.inr ⟨m', by rw [this, hm]; exact hl, hr⟩

/-- **One round on the way to the pattern**: in every state there is a good move that commutes with
the symmetries of the configuration. -/
theorem Dat.Ok.good (hD : D.Ok) {R : Finset ℂ → Prop} {m : ℕ} {V : Finset ℂ} (h : D.St R m V) :
    ∃ φ, Commutes V φ ∧ Good (D.St R) (Formed D.S) V φ := by
  have hk := hD.k16
  have hu : ∀ m', D.St R m' V → m' = m := fun m' h' => h.unique hk h'
  have hcV := h.card
  have hn4 := hD.n4
  rcases id h with hC | ⟨-, hnC, ⟨I, F, c, ρ, hs, hc⟩ | ⟨hns, hRV, hsr, hm⟩⟩
  · obtain ⟨φ, h1, h2, h3⟩ := hD.con_good hC
    refine ⟨φ, h1, h2, fun A => ⟨(h3 A).1, fun hA m' hm' => ?_⟩⟩
    obtain rfl := hu m' hm'
    exact ((h3 A).2 hA m' hC).imp id fun ⟨a, ha, hb⟩ => ⟨a, ha, Or.inl hb⟩
  · rcases hc with ⟨f, rfl, hm⟩ | ⟨h2, hcV', hsym, hm⟩ | ⟨h2, hcV', hrig, hm⟩
    · obtain ⟨r, hr, w, hw, hstep⟩ := one_step hD hs hcV
      refine good_single (Str.rigid hk hs) hr hw fun m' hm' => ?_
      rw [hu m' hm', hm]
      refine hstep.imp id ?_
      rintro ⟨I', f', h1, h2⟩
      obtain ⟨a, ha, hb⟩ := Dat.st_one (R := R) h1 (by
        rw [Finset.card_insert_of_notMem fun h => hw (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hr]
        omega)
      exact ⟨a, by omega, hb⟩
    · have hng : ¬ Gon D.q F c := fun hg =>
        hnC ⟨_, I, F, c, ρ, hs, hcV, rfl, Or.inr ⟨hcV', hg⟩⟩
      refine (ClassStep.card (reduce_step hk hs hcV' hsym h2 hng)).good (hs.fix hk) ?_
      rintro V' ⟨⟨a, ha, hr⟩, hV'⟩ m' hm'
      obtain ⟨b, hb, hb'⟩ := Dat.st_red (R := R) hr (hV'.trans hcV)
      exact Or.inr ⟨b, by rw [hu m' hm', hm]; omega, hb'⟩
    · obtain ⟨w, hw0, hwρ, hwI⟩ := exists_radius I c hs.rho
      have hwV : w ∉ V := by
        rw [hs.part, Finset.mem_union, not_or]
        refine ⟨fun h => hwI w h rfl, fun h => ?_⟩
        have := hs.out w h; have := hs.rho; nlinarith
      obtain ⟨h3, h4, -⟩ := centre_step hk hs hcV' hw0 hwρ hwI
      refine good_single hrig hcV' hwV fun m' hm' => Or.inr ?_
      obtain ⟨b, hb, hb'⟩ := Dat.st_red (R := R) h3 (h4.trans hcV)
      have := (Str.card_le hs).2
      exact ⟨b, by rw [hu m' hm', hm]; omega, hb'⟩
  · by_cases hrig : Rigid V
    · obtain ⟨l, hl⟩ : V.Nonempty := Finset.card_pos.1 (by omega)
      have hcW : (V.erase l).card + 1 = V.card := by
        rw [Finset.card_erase_of_mem hl]; omega
      obtain ⟨c, ρ, hρ, hb, hin⟩ := exists_bal (A := V.erase l) (by omega)
      obtain ⟨b, hbW, hbn, -⟩ := hb 0
      have hf : ‖c + D.k * (c - b) - c‖ = D.k * ρ := by
        rw [add_sub_cancel_left, norm_mul, norm_sub_rev, hbn, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hfW : c + D.k * (c - b) ∉ V.erase l := fun h => by
        have := hin _ h; rw [hf] at this; nlinarith
      have hs : ∀ V', V' = insert (c + D.k * (c - b)) (V.erase l) →
          Str D.q D.k V' (V.erase l) {c + D.k * (c - b)} c ρ := fun V' e =>
        str_one hρ (by omega) hin hb hf e
      have hfV : c + D.k * (c - b) ∉ V := fun h => by
        refine hns ⟨_, _, _, _, hs V ?_⟩
        have : c + D.k * (c - b) = l := by
          by_contra hne; exact hfW (Finset.mem_erase.2 ⟨hne, h⟩)
        rw [this, Finset.insert_erase hl]
      refine good_single hrig hl hfV fun m' hm' => Or.inr ?_
      obtain ⟨a, ha, hb⟩ := Dat.st_one (R := R) (hs _ rfl) (by
        rw [Finset.card_insert_of_notMem hfW]; omega)
      have := Dat.mu_le (D := D) (I := V.erase l) (by omega) c (c + D.k * (c - b))
      exact ⟨a, by rw [hu m' hm', hm]; omega, hb⟩
    · obtain ⟨c, g, hc, hg, hgq, hgV, hG⟩ := hsr.resolve_right hrig
      have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero (by omega) hu)).2 hu
      have hne : V.Nonempty := Finset.card_pos.1 (by omega)
      refine (ClassStep.card (start_step hD.q1 hD.hk hc hg hgq hgV hG)).good ?_ ?_
      · intro z b hz hV
        rw [eq_cen_of_inv hne hg hinv, ← cen_sim hne hz, hV]
      · rintro V' ⟨⟨a, ha, hr⟩, hV'⟩ m' hm'
        obtain ⟨b, hb, hb'⟩ := Dat.st_red (R := R) hr (hV'.trans hcV)
        exact Or.inr ⟨b, by rw [hu m' hm', hm]; omega, hb'⟩

/-- **One equivariant rule for one pattern.** -/
theorem Dat.Ok.rule (hD : D.Ok) {R : Finset ℂ → Prop} (hR : SimInv R) :
    ∃ rule : Finset ℂ → ℂ → ℂ, EquivariantC rule ∧
      ∀ m V, D.St R m V → ¬ Formed D.S V → Good (D.St R) (Formed D.S) V (rule V) :=
  exists_rule (D.St_simInv hR) (formed_simInv D.S) fun _ _ h _ => hD.good h

/-! ## 5. Every admitted configuration is a state, or its centroid robot makes it one -/

/-- The symmetricity condition on a configuration: every rotational symmetry about a free centre
has an order that divides `q` and is less than the number of robots. -/
def Adm (q : ℕ) (V : Finset ℂ) : Prop :=
  ∀ c, c ∉ V → ∀ m, 1 ≤ m → Inv m V c → m ∣ q ∧ m < V.card

/-- Direct similarities keep the symmetricity condition. -/
theorem adm_simInv (q : ℕ) : SimInv (Adm q) := by
  intro z b hz V h c hc m hm hi
  have e : sim z b (sim z⁻¹ (-(z⁻¹ * b)) c) = c := by
    simp only [sim]; field_simp; ring
  rw [← e] at hc hi
  rw [card_image_sim hz]
  exact h _ (fun h' => hc ((mem_image_sim hz).2 h')) m hm (hi.of_sim hz)

/-- **Remark G4.**  Every admitted configuration is a state, or it has a robot on its centroid that
makes it a state by one move; the set of such moves is what this robot is allowed to do. -/
theorem Dat.Ok.cover (hD : D.Ok) {R : Finset ℂ → Prop} {V : Finset ℂ} (hV : V.card = D.S.card)
    (hA : Adm D.q V) (hR : IsStr D.q D.k V ∨ R V) :
    (∃ m, D.St R m V) ∨
      (cen V ∈ V ∧ ∃ w, w ∉ V ∧ ∃ m, D.St R m (insert w (V.erase (cen V)))) := by
  have hk := hD.k16
  have hn4 := hD.n4
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hC : ∃ m, D.C m V
  · exact Or.inl (hC.imp fun m h => Or.inl h)
  by_cases hs : IsStr D.q D.k V
  · obtain ⟨I, F, c, ρ, hs⟩ := hs
    by_cases hc : c ∈ V
    · have h1 := Finset.card_pos.2 hs.ne
      by_cases h2 : 2 ≤ F.card
      · by_cases hrig : Rigid V
        · exact Or.inl ⟨_, Or.inr ⟨hV, hC, Or.inl ⟨I, F, c, ρ, hs,
            Or.inr (Or.inr ⟨h2, hc, hrig, rfl⟩)⟩⟩⟩
        · right
          obtain ⟨z, b, hz, -, hi, -, hcen⟩ := exists_turn hne hrig
          obtain rfl := hcen c (hs.fix hk z b hz hi)
          obtain ⟨w, hw0, hwρ, hwI⟩ := exists_radius I (cen V) hs.rho
          obtain ⟨h3, h4, -⟩ := centre_step hk hs hc hw0 hwρ hwI
          refine ⟨hc, w, ?_, (Dat.st_red (R := R) h3 (h4.trans hV)).imp fun m h => h.2⟩
          rw [hs.part, Finset.mem_union, not_or]
          refine ⟨fun h => hwI w h rfl, fun h => ?_⟩
          have := hs.out w h; have := hs.rho; nlinarith
      · obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 (show F.card = 1 by omega)
        exact Or.inl ((Dat.st_one (R := R) hs hV).imp fun m h => h.2)
    · exact Or.inl ((Dat.st_red (R := R) ⟨I, F, c, ρ, hs, rfl, hc,
        fun m hm hi => (hA c hc m hm hi).1⟩ hV).imp fun m h => h.2)
  have hR := hR.resolve_left hs
  by_cases hrig : Rigid V
  · exact Or.inl ⟨_, Or.inr ⟨hV, hC, Or.inr ⟨hs, hR, Or.inr hrig, rfl⟩⟩⟩
  obtain ⟨z, b, hz, hz1, hi, hcz, -⟩ := exists_turn hne hrig
  obtain ⟨x0, hx0, hxc⟩ : ∃ x ∈ V, x ≠ cen V :=
    Finset.exists_mem_ne (by omega) _
  obtain ⟨g, hg, hG⟩ := exists_order V (cen V) ⟨x0, hx0, hxc⟩
  have hzg : z ^ g = 1 := (hG z hz).1 fun y hy => by
    have e : spin (cen V) z y = sim z b y := by
      simp only [sim, spin] at hcz ⊢; linear_combination -hcz
    rw [e]
    have := Finset.mem_image_of_mem (sim z b) hy
    rwa [hi] at this
  have hg2 : 2 ≤ g := by
    by_contra h
    obtain rfl : g = 1 := by omega
    exact hz1 (by simpa using hzg)
  have hinv : Inv g V (cen V) := fun u hu => (hG u (root_ne_zero hg hu)).2 hu
  by_cases hc : cen V ∈ V
  swap
  · obtain ⟨h1, h2⟩ := hA _ hc g hg hinv
    exact Or.inl ⟨_, Or.inr ⟨hV, hC, Or.inr ⟨hs, hR, Or.inl ⟨_, g, hc, hg2, h1, h2, hG⟩, rfl⟩⟩⟩
  right
  have hcW : (V.erase (cen V)).card + 1 = V.card := by
    rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (V.erase (cen V)) (fun x => ‖x - cen V‖)
    ⟨x0, Finset.mem_erase.2 ⟨hxc, hx0⟩⟩
  have hxc := Finset.ne_of_mem_erase hx
  have hρ : 0 < ‖x - cen V‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  have hb : Bal (V.erase (cen V)) (cen V) ‖x - cen V‖ := bal_of_orbit hg2 (fun u hu =>
    Finset.mem_erase.2 ⟨spin_ne (root_ne_zero hg hu) hxc,
      hinv u hu x (Finset.mem_of_mem_erase hx)⟩) rfl
  have hf : ‖cen V + D.k * (x - cen V) - cen V‖ = D.k * ‖x - cen V‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hfW : cen V + D.k * (x - cen V) ∉ V.erase (cen V) := fun h => by
    have := hmax _ h; rw [hf] at this; nlinarith
  refine ⟨hc, cen V + D.k * (x - cen V), fun h => hfW (Finset.mem_erase.2 ⟨fun e => ?_, h⟩), ?_⟩
  · rw [e, sub_self, norm_zero] at hf; nlinarith
  · exact (Dat.st_one (R := R) (str_one hρ (by omega) hmax hb hf rfl) (by
      rw [Finset.card_insert_of_notMem hfW]; omega)).imp fun m h => h.2

end Moves
section Runs

open SymmetricCircles

/-! ## 6. Separate stretches, and one relation for the whole series -/

/-- **Separate stretches.**  For finitely many patterns there are different stretches in
`[16 q, 32 q]` such that no pattern is itself stretched with one of them. -/
theorem exists_stretch {m : ℕ} (P : Fin m → Finset ℂ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ k : Fin m → ℝ, Function.Injective k ∧
      (∀ i, (16 * q : ℝ) ≤ k i ∧ k i ≤ 2 * (16 * q)) ∧ ∀ i j, ¬ IsStr q (k i) (P j) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set K : ℝ := 16 * q with hK
  have hK16 : 16 ≤ K := by linarith
  let bad : Fin m → Set ℝ := fun j => {κ | κ ∈ Set.Icc K (2 * K) ∧ IsStr q κ (P j)}
  have hbad : (⋃ j, bad j).Finite := Set.finite_iUnion fun j => by
    refine Set.Subsingleton.finite ?_
    rintro a ⟨ha, I, F, c, ρ, h⟩ b ⟨hb, I', F', c', ρ', h'⟩
    exact (h.unique h' hK16 ha.1 ha.2 hb.1 hb.2).2.2.2.2
  have hinf : (Set.Icc K (2 * K) \ ⋃ j, bad j).Infinite :=
    (Set.Icc_infinite (by linarith)).sdiff hbad
  let g := hinf.natEmbedding
  refine ⟨fun i => (g i.1 : ℝ), fun i j h => Fin.ext (g.injective (Subtype.ext h)),
    fun i => (g i.1).2.1, fun i j h => (g i.1).2.2 (Set.mem_iUnion.2 ⟨j, (g i.1).2.1, h⟩)⟩

/-- Two patterns that one configuration forms are similar. -/
theorem formed_of_common {A B V : Finset ℂ} (hA : Formed A V) (hB : Formed B V) : Formed A B := by
  obtain ⟨z, b, hz, rfl⟩ := hB
  have := formed_simInv A z⁻¹ (-(z⁻¹ * b)) (inv_ne_zero hz) _ hA
  rwa [image_sim_inv hz] at this

/-- The data of a series of `m ≥ 2` patterns of `n` points with one symmetricity `q`. -/
structure Fam {m : ℕ} (D : Fin m → Dat) (q n : ℕ) : Prop where
  two : 2 ≤ m
  q1 : 1 ≤ q
  ok : ∀ i, (D i).Ok
  hq : ∀ i, (D i).q = q
  hn : ∀ i, (D i).S.card = n
  inj : Function.Injective fun i => (D i).k
  rng : ∀ i, (16 * q : ℝ) ≤ (D i).k ∧ (D i).k ≤ 2 * (16 * q)
  sep : ∀ i j, ¬ IsStr q (D i).k (D j).S
  dis : ∀ i j, i ≠ j → ¬ Formed (D i).S (D j).S
  adm : ∀ i, Adm q (D i).S

variable {m : ℕ} (D : Fin m → Dat) (q : ℕ)

/-- `V` is not stretched, and pattern `i` is the next one: the one after the pattern that `V` forms,
or the first one if `V` forms none. -/
def Next (i : Fin m) (V : Finset ℂ) : Prop :=
  (∀ j, ¬ IsStr q (D j).k V) ∧ ((∃ j, Formed (D j).S V ∧ i.1 = (j.1 + 1) % m) ∨
    ((∀ j, ¬ Formed (D j).S V) ∧ i.1 = 0))

/-- The robots at `V` are on the way to pattern `i`: the stretch says so, or it is the next one. -/
def Aim (i : Fin m) (V : Finset ℂ) : Prop := IsStr q (D i).k V ∨ Next D q i V

/-- `V` is a state on the way to pattern `i`. -/
def OnWay (i : Fin m) (V : Finset ℂ) : Prop := ∃ a, (D i).St (Next D q i) a V

/-- **The relation of the whole series.**  A robot at `x` of `V` may go to `y`: on the way to the
pattern `i` by the rule for `i`; if `V` is no state, only the robot at the centroid moves, to any
point that makes `V` a state. -/
def Rel (rule : Fin m → Finset ℂ → ℂ → ℂ) (V : Finset ℂ) (x y : ℂ) : Prop :=
  x ∈ V ∧ ∃ i, Aim D q i V ∧ ((OnWay D q i V ∧ y = rule i V x) ∨
    (¬ OnWay D q i V ∧ x = cen V ∧ y ∉ V ∧ OnWay D q i (insert y (V.erase x))))

variable {D q}

/-- The next pattern does not depend on the frame. -/
theorem next_simInv (i : Fin m) : SimInv (Next D q i) := by
  rintro z b hz V ⟨h1, h2⟩
  refine ⟨fun j h => h1 j (simInv_of_inv (isStr_simInv _ _) hz h), h2.imp ?_ ?_⟩
  · rintro ⟨j, h, e⟩
    exact ⟨j, formed_simInv _ z b hz V h, e⟩
  · rintro ⟨h, e⟩
    exact ⟨fun j h' => h j (simInv_of_inv (formed_simInv _) hz h'), e⟩

/-- The pattern to go to does not depend on the frame. -/
theorem aim_simInv (i : Fin m) : SimInv (Aim D q i) := fun z b hz V h =>
  h.imp (isStr_simInv _ _ z b hz V) (next_simInv i z b hz V)

/-- Being a state does not depend on the frame. -/
theorem onWay_simInv (i : Fin m) : SimInv (OnWay D q i) := fun z b hz V ⟨a, h⟩ =>
  ⟨a, (D i).St_simInv (next_simInv i) a z b hz V h⟩

/-- The relation commutes with the direct similarities. -/
theorem rel_sim {rule : Fin m → Finset ℂ → ℂ → ℂ} (hr : ∀ i, EquivariantC (rule i)) {z b : ℂ}
    (hz : z ≠ 0) {V : Finset ℂ} {x y : ℂ} (h : Rel D q rule V x y) :
    Rel D q rule (V.image (sim z b)) (sim z b x) (sim z b y) := by
  obtain ⟨hx, i, hi, h⟩ := h
  refine ⟨Finset.mem_image_of_mem _ hx, i, aim_simInv i z b hz V hi, ?_⟩
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl, h2, h3⟩
  · exact Or.inl ⟨onWay_simInv i z b hz V h1, (hr i z b hz V x hx).symm⟩
  · refine Or.inr ⟨fun h => h1 (simInv_of_inv (onWay_simInv i) hz h), (cen_sim ⟨_, hx⟩ hz).symm,
      fun h => h2 ((mem_image_sim hz).1 h), ?_⟩
    rw [← Finset.image_erase (sim_inj hz), ← Finset.image_insert]
    exact onWay_simInv i z b hz _ h3

/-- The series is not empty. -/
theorem Fam.pos {n : ℕ} (h : Fam D q n) : 0 < m := by have := h.two; omega

/-- There is at most one pattern to go to. -/
theorem Fam.aim_unique {n : ℕ} (h : Fam D q n) {i j : Fin m} {V : Finset ℂ} (hi : Aim D q i V)
    (hj : Aim D q j V) : i = j := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast h.q1
  rcases hi with ⟨I, F, c, ρ, hi⟩ | hi
  · rcases hj with ⟨I', F', c', ρ', hj⟩ | hj
    · exact h.inj (hi.unique hj (K := 16 * q) (by linarith) (h.rng i).1 (h.rng i).2 (h.rng j).1
        (h.rng j).2).2.2.2.2
    · exact absurd ⟨I, F, c, ρ, hi⟩ (hj.1 i)
  · rcases hj with hj | hj
    · exact absurd hj (hi.1 j)
    · apply Fin.ext
      rcases hi.2 with ⟨a, ha, ea⟩ | ⟨ha, ea⟩ <;> rcases hj.2 with ⟨b, hb, eb⟩ | ⟨hb, eb⟩
      · have : a = b := by
          by_contra hne
          exact h.dis a b hne (formed_of_common ha hb)
        rw [ea, eb, this]
      · exact absurd ha (hb a)
      · exact absurd hb (ha b)
      · rw [ea, eb]

/-- There is always a pattern to go to. -/
theorem Fam.exists_aim {n : ℕ} (h : Fam D q n) (V : Finset ℂ) : ∃ i, Aim D q i V := by
  by_cases h1 : ∃ j, IsStr q (D j).k V
  · exact h1.imp fun j h => Or.inl h
  have h1 := not_exists.1 h1
  by_cases h2 : ∃ j, Formed (D j).S V
  · obtain ⟨j, hj⟩ := h2
    exact ⟨⟨(j.1 + 1) % m, Nat.mod_lt _ h.pos⟩, Or.inr ⟨h1, Or.inl ⟨j, hj, rfl⟩⟩⟩
  · exact ⟨⟨0, h.pos⟩, Or.inr ⟨h1, Or.inr ⟨not_exists.1 h2, rfl⟩⟩⟩

/-- A state on the way to pattern `i` tells the pattern `i`. -/
theorem Fam.onWay_aim {n : ℕ} (h : Fam D q n) {i : Fin m} {V : Finset ℂ} (hi : OnWay D q i V) :
    Aim D q i V := by
  obtain ⟨a, ha⟩ := hi
  have := ha.str_or
  rwa [h.hq] at this

/-- After pattern `j` the robots go to the pattern after it. -/
theorem Fam.aim_formed {n : ℕ} (h : Fam D q n) {i j : Fin m} {V : Finset ℂ}
    (hj : Formed (D j).S V) (e : i.1 = (j.1 + 1) % m) : Aim D q i V := by
  refine Or.inr ⟨fun a ha => h.sep a j ?_, Or.inl ⟨j, hj, e⟩⟩
  obtain ⟨z, b, hz, rfl⟩ := hj
  exact simInv_of_inv (isStr_simInv _ _) hz ha

/-! ## 7. Fair runs -/

variable {n : ℕ}

/-- The occupied points. -/
def occ (p : Fin n → ℂ) : Finset ℂ := Finset.univ.image p

/-- A run of a relation: an active robot goes where the relation allows, or stays if it allows
nothing; the others stay. -/
def Run (R : Finset ℂ → ℂ → ℂ → Prop) (act : ℕ → Set (Fin n)) (p : ℕ → Fin n → ℂ) : Prop :=
  ∀ t i, (i ∈ act t → R (occ (p t)) (p t i) (p (t + 1) i) ∨
    ((¬ ∃ y, R (occ (p t)) (p t i) y) ∧ p (t + 1) i = p t i)) ∧ (i ∉ act t → p (t + 1) i = p t i)

/-- Every robot is at an occupied point. -/
theorem mem_occ (p : Fin n → ℂ) (i : Fin n) : p i ∈ occ p :=
  Finset.mem_image_of_mem p (Finset.mem_univ i)

/-- There are `n` occupied points exactly when the robots are at distinct points. -/
theorem card_occ {p : Fin n → ℂ} : (occ p).card = n ↔ Function.Injective p := by
  unfold occ
  constructor
  · intro h a b hab
    exact Finset.card_image_iff.1 (h.trans (Finset.card_fin n).symm)
      (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  · intro h
    rw [Finset.card_image_of_injective _ h, Finset.card_fin]

/-- While the robots of `J` are not active nothing changes; by fairness one of them is active at
some later round, and until then the configuration is the same. -/
theorem wait {act : ℕ → Set (Fin n)} (hf : ∀ i T, ∃ t, T ≤ t ∧ i ∈ act t) {p : ℕ → Fin n → ℂ}
    {J : Set (Fin n)} (hJ : J.Nonempty) (t : ℕ)
    (hs : ∀ s, p s = p t → (∀ j ∈ J, j ∉ act s) → p (s + 1) = p s) :
    ∃ s ≥ t, p s = p t ∧ ∃ j ∈ J, j ∈ act s := by
  have hex : ∃ d, ∃ j ∈ J, j ∈ act (t + d) := by
    obtain ⟨j, hj⟩ := hJ
    obtain ⟨t', ht', h⟩ := hf j t
    exact ⟨t' - t, j, hj, by rwa [Nat.add_sub_cancel' ht']⟩
  have key : ∀ e ≤ Nat.find hex, p (t + e) = p t := by
    intro e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro he
      have h1 := ih (by omega)
      rw [← Nat.add_assoc, hs _ h1 fun j hj ha => Nat.find_min hex (m := e) (by omega) ⟨j, hj, ha⟩,
        h1]
  exact ⟨_, Nat.le_add_right t _, key _ le_rfl, Nat.find_spec hex⟩

/-- **Good moves reach the exit**, from any round on, when the robots follow the rule in the
states. -/
theorem reach {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop} {rule : Finset ℂ → ℂ → ℂ}
    (hG : ∀ m V, St m V → ¬ Ex V → Good St Ex V (rule V)) {act : ℕ → Set (Fin n)}
    (hf : ∀ i T, ∃ t, T ≤ t ∧ i ∈ act t) {p : ℕ → Fin n → ℂ}
    (hstep : ∀ t, (∃ m, St m (occ (p t))) → ∀ i,
      p (t + 1) i = if i ∈ act t then rule (occ (p t)) (p t i) else p t i) :
    ∀ m t, Function.Injective (p t) → St m (occ (p t)) →
      ∃ t' ≥ t, Function.Injective (p t') ∧ Ex (occ (p t')) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ht hm
    by_cases hE : Ex (occ (p t))
    · exact ⟨t, le_rfl, ht, hE⟩
    obtain ⟨⟨y, hy, hne⟩, h2⟩ := hG m _ hm hE
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s, hs, hps, j, hj, hja⟩ := wait hf (p := p)
      (J := {j | rule (occ (p t)) (p t j) ≠ p t j}) ⟨i, hne⟩ t (fun s hs hJ => by
        funext j
        rw [hstep s ⟨m, by rwa [hs]⟩ j, hs]
        split_ifs with ha
        · by_contra hc; exact hJ j hc ha
        · rfl)
    set A := (Finset.univ.filter fun i => i ∈ act s).image (p t) with hA
    have hmem : ∀ i, p t i ∈ A ↔ i ∈ act s := fun i => by
      rw [hA, ht.mem_finset_image]; simp
    have hact : occ (p (s + 1)) = SymmetricCircles.act (occ (p t)) (rule (occ (p t))) A := by
      unfold SymmetricCircles.act
      conv_rhs => rw [occ, Finset.image_image]
      refine Finset.image_congr fun i _ => ?_
      rw [hstep s ⟨m, by rwa [hps]⟩ i, hps]
      simp only [Function.comp_apply, hmem]
      rfl
    obtain ⟨h3, h4⟩ := h2 A
    rw [← hact] at h3 h4
    have hinj : Function.Injective (p (s + 1)) := card_occ.1 (h3.trans (card_occ.2 ht))
    rcases h4 ⟨_, mem_occ _ j, (hmem j).2 hja, hj⟩ m hm with h | ⟨m', hl, h⟩
    · exact ⟨s + 1, by omega, hinj, h⟩
    · obtain ⟨t', h5, h6⟩ := ih m' hl (s + 1) hinj h
      exact ⟨t', by omega, h6⟩

/-- **From any admitted configuration the pattern to go to is formed.** -/
theorem Fam.reach_aim (h : Fam D q n) {rule : Fin m → Finset ℂ → ℂ → ℂ}
    (hr : ∀ i a V, (D i).St (Next D q i) a V → ¬ Formed (D i).S V →
      Good ((D i).St (Next D q i)) (Formed (D i).S) V (rule i V))
    {act : ℕ → Set (Fin n)} (hf : ∀ i T, ∃ t, T ≤ t ∧ i ∈ act t) {p : ℕ → Fin n → ℂ}
    (hp : Run (Rel D q rule) act p) {t : ℕ} (ht : Function.Injective (p t))
    (hA : Adm q (occ (p t))) {i : Fin m} (hi : Aim D q i (occ (p t))) :
    ∃ t' ≥ t, Function.Injective (p t') ∧ Formed (D i).S (occ (p t')) := by
  have hstep : ∀ t, OnWay D q i (occ (p t)) → ∀ j,
      p (t + 1) j = if j ∈ act t then rule i (occ (p t)) (p t j) else p t j := by
    intro t hw j
    have hai := h.onWay_aim hw
    split_ifs with ha
    · rcases (hp t j).1 ha with ⟨-, i', hi', h1⟩ | ⟨h1, -⟩
      · obtain rfl := h.aim_unique hai hi'
        exact (h1.resolve_right fun h2 => h2.1 hw).2
      · exact absurd ⟨_, mem_occ _ j, i, hai, Or.inl ⟨hw, rfl⟩⟩ h1
    · exact (hp t j).2 ha
  have main : ∀ t, Function.Injective (p t) → OnWay D q i (occ (p t)) →
      ∃ t' ≥ t, Function.Injective (p t') ∧ Formed (D i).S (occ (p t')) := fun t ht ⟨a, ha⟩ =>
    reach (hr i) hf hstep a t ht ha
  by_cases hw : OnWay D q i (occ (p t))
  · exact main t ht hw
  rcases (h.ok i).cover (R := Next D q i) (V := occ (p t))
    (by rw [card_occ.2 ht, h.hn]) (by rwa [h.hq]) (by rwa [h.hq]) with h1 | ⟨hc, w, hwV, hwS⟩
  · exact absurd h1 hw
  -- the robot at the centroid moves
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
  have hrel : ∀ l y, Rel D q rule (occ (p t)) (p t l) y →
      l = j ∧ y ∉ occ (p t) ∧ OnWay D q i (insert y ((occ (p t)).erase (p t j))) := by
    rintro l y ⟨-, i', hi', h1⟩
    obtain rfl := h.aim_unique hi hi'
    obtain ⟨-, h2, h3, h4⟩ := h1.resolve_left fun h2 => hw h2.1
    obtain rfl : l = j := ht (h2.trans hj.symm)
    exact ⟨rfl, h3, h4⟩
  have hothers : ∀ s, p s = p t → ∀ l, (l ≠ j ∨ l ∉ act s) → p (s + 1) l = p t l := by
    intro s hs l hl
    by_cases ha : l ∈ act s
    · rcases (hp s l).1 ha with h1 | ⟨-, h1⟩
      · rw [hs] at h1
        exact absurd (hrel l _ h1).1 (hl.resolve_right (not_not.2 ha))
      · rw [h1, hs]
    · rw [(hp s l).2 ha, hs]
  obtain ⟨s, hs, hps, j', rfl, hja⟩ := wait hf (p := p) (J := {j}) ⟨j, rfl⟩ t
    (fun s hs hJ => by
      funext l
      rw [hs]
      refine hothers s hs l ?_
      by_cases hl : l = j
      · exact Or.inr (hl ▸ hJ j rfl)
      · exact Or.inl hl)
  have h1 : Rel D q rule (occ (p t)) (p t j') (p (s + 1) j') := by
    rcases (hp s j').1 hja with h1 | ⟨h1, -⟩
    · rwa [hps] at h1
    · refine absurd ⟨w, ?_⟩ h1
      rw [hps]
      exact ⟨mem_occ _ _, i, hi, Or.inr ⟨hw, hj, hwV, by rw [hj]; exact hwS⟩⟩
  obtain ⟨-, h2, h3⟩ := hrel j' _ h1
  have hocc : occ (p (s + 1)) = insert (p (s + 1) j') ((occ (p t)).erase (p t j')) := by
    ext y
    simp only [occ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨l, rfl⟩
      by_cases hl : l = j'
      · exact Or.inl (by rw [hl])
      · rw [hothers s hps l (Or.inl hl)]
        exact Or.inr ⟨fun e => hl (ht e), l, rfl⟩
    · rintro (rfl | ⟨hy, l, rfl⟩)
      · exact ⟨j', rfl⟩
      · exact ⟨l, hothers s hps l (Or.inl fun e => hy (by rw [e]))⟩
  have hinj : Function.Injective (p (s + 1)) := by
    apply card_occ.1
    have := card_occ.2 ht
    have h5 := Finset.card_pos.2 ⟨_, mem_occ (p t) j'⟩
    rw [hocc, Finset.card_insert_of_notMem fun h => h2 (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem (mem_occ _ _)]
    omega
  obtain ⟨t', h5, h6⟩ := main (s + 1) hinj (by rw [hocc]; exact h3)
  exact ⟨t', by omega, h6⟩

/-- **Every fair run forms the series.** -/
theorem Fam.series (h : Fam D q n) {rule : Fin m → Finset ℂ → ℂ → ℂ}
    (hr : ∀ i a V, (D i).St (Next D q i) a V → ¬ Formed (D i).S V →
      Good ((D i).St (Next D q i)) (Formed (D i).S) V (rule i V))
    {act : ℕ → Set (Fin n)} (hf : ∀ i T, ∃ t, T ≤ t ∧ i ∈ act t) {p : ℕ → Fin n → ℂ}
    (hp : Run (Rel D q rule) act p) (h0 : Function.Injective (p 0)) (hA : Adm q (occ (p 0))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ k, Formed (D ⟨k % m, Nat.mod_lt k h.pos⟩).S (occ (p (τ k))) := by
  obtain ⟨i, hi⟩ := h.exists_aim (occ (p 0))
  obtain ⟨t₀, -, h1, h2⟩ := h.reach_aim hr hf hp h0 hA hi
  let F : ℕ → ℕ → Prop := fun k t => Function.Injective (p t) ∧
    Formed (D ⟨(i.1 + k) % m, Nat.mod_lt _ h.pos⟩).S (occ (p t))
  have hF0 : F 0 t₀ := by
    refine ⟨h1, ?_⟩
    have : (⟨(i.1 + 0) % m, Nat.mod_lt _ h.pos⟩ : Fin m) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    rwa [this]
  have hFs : ∀ k t, F k t → ∃ t' > t, F (k + 1) t' := by
    rintro k t ⟨h3, h4⟩
    set a : Fin m := ⟨(i.1 + k) % m, Nat.mod_lt _ h.pos⟩ with ha
    set b : Fin m := ⟨(i.1 + (k + 1)) % m, Nat.mod_lt _ h.pos⟩ with hb
    have e : b.1 = (a.1 + 1) % m := by
      show (i.1 + (k + 1)) % m = ((i.1 + k) % m + 1) % m
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hAt : Adm q (occ (p t)) := by
      obtain ⟨z, d, hz, e'⟩ := h4
      rw [e']; exact adm_simInv q z d hz _ (h.adm a)
    obtain ⟨t', h5, h6, h7⟩ := h.reach_aim hr hf hp h3 hAt (h.aim_formed h4 e)
    refine ⟨t', lt_of_le_of_ne h5 ?_, h6, h7⟩
    rintro rfl
    refine h.dis a b (fun e' => ?_) (formed_of_common h4 h7)
    rw [← e'] at e
    have h8 := a.2
    have h9 := h.two
    by_cases h10 : a.1 + 1 = m
    · rw [h10, Nat.mod_self] at e; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
  obtain ⟨s, hs, hsF⟩ := ThreeRobots.exists_times hF0 hFs
  refine ⟨fun k => s (k + (m - i.1)), fun a b hab => hs (by omega), fun k => ?_⟩
  have := (hsF (k + (m - i.1))).2
  have e : (⟨(i.1 + (k + (m - i.1))) % m, Nat.mod_lt _ h.pos⟩ : Fin m) =
      ⟨k % m, Nat.mod_lt k h.pos⟩ := Fin.ext (by
    show (i.1 + (k + (m - i.1))) % m = k % m
    rw [show i.1 + (k + (m - i.1)) = k + m by have := i.2; omega, Nat.add_mod_right])
  rwa [e] at this

end Runs

section Assembly

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
open MobilityMatters.Survey.PatternSequences.Das2015.EngineStep
open MobilityMatters.Survey.PatternSequences.Das2015.ThreeRobots
open SymmetricCircles (toC imC sim Inv Formed)

/-! ## 8. The symmetricity of the library -/

/-- The centroid of the library is `cen`. -/
theorem toC_centroid_eq (V : Finset P) : toC (centroid V) = cen (imC V) := by
  rw [SymmetricCircles.toC_centroid, cen, SymmetricCircles.card_imC, imC,
    Finset.sum_image fun _ _ _ _ h => toC.injective h, Complex.real_smul]
  push_cast; rfl

/-- A configuration with symmetricity `ρ(V) ∣ q`, `ρ(V) < |V|`, is admitted. -/
theorem adm_of_symQ {V : Finset P} {q : ℕ} (h2 : 2 ≤ V.card) (hq : symQ V ∣ q)
    (hlt : symQ V < V.card) : Adm q (imC V) := by
  intro c hc m hm hi
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have hneC : (imC V).Nonempty := hne.image _
  rcases Nat.lt_or_ge m 2 with h | hm2
  · obtain rfl : m = 1 := by omega
    exact ⟨one_dvd q, by rw [SymmetricCircles.card_imC]; omega⟩
  have hcc := SymmetricCircles.card_imC V
  have hcen : c = toC (centroid V) := by
    rw [toC_centroid_eq]; exact eq_cen_of_inv hneC hm2 hi
  subst hcen
  obtain ⟨x, hx⟩ := hneC
  have hxc : x ≠ toC (centroid V) := fun e => hc (e ▸ hx)
  have hmV : m ≤ V.card := by
    rw [← hcc, ← SymmetricCircles.card_roots hm, ← SymmetricCircles.card_orb hxc]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact hi u ((SymmetricCircles.mem_roots hm).1 hu) x hx
  have hle := le_symQ hm hmV (fun h => hc (SymmetricCircles.mem_imC.2 h))
    ((SymmetricCircles.isRotSym_iff hm).2 hi)
  obtain ⟨c', g, -, hg, hgq, hgV, hG⟩ := SymmetricCircles.start_of_symQ (by omega) hlt hq
  have hinv : Inv g (imC V) c' := fun u hu =>
    (hG u (SymmetricCircles.root_ne_zero (by omega) hu)).2 hu
  obtain rfl : c' = toC (centroid V) := by
    rw [toC_centroid_eq]; exact eq_cen_of_inv ⟨x, hx⟩ hg hinv
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  have hmg : m ∣ g := hz.dvd_of_pow_eq_one g
    ((hG _ (SymmetricCircles.root_ne_zero hm hz.pow_eq_one)).1 (hi _ hz.pow_eq_one))
  exact ⟨hmg.trans hgq, (Nat.le_of_dvd (by omega) hmg).trans_lt hgV⟩

/-- A set with `ρ(V) = |V| ≥ 2` is a regular polygon. -/
theorem polygon_of_full {V : Finset P} (h2 : 2 ≤ V.card) (h : symQ V = V.card) :
    ∃ c x : ℂ, x ≠ c ∧
      imC V = (SymmetricCircles.roots V.card).image fun u => SymmetricCircles.spin c u x := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have hc : centroid V ∉ V := fun hc => by rw [symQ_of_centroid_mem hc] at h; omega
  have hi := (SymmetricCircles.isRotSym_iff (by omega)).1 (isRotSym_symQ hne)
  rw [h] at hi
  obtain ⟨x, hx⟩ := hne
  have hxC := SymmetricCircles.mem_imC.2 hx
  have hxc : toC x ≠ toC (centroid V) := fun e => hc (toC.injective e ▸ hx)
  refine ⟨_, _, hxc, (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact hi u ((SymmetricCircles.mem_roots (by omega)).1 hu) _ hxC
  · rw [SymmetricCircles.card_orb hxc, SymmetricCircles.card_roots (by omega),
      SymmetricCircles.card_imC]

/-- p. 138: "for q = n ... there is a single possible pattern". -/
theorem directSim_of_full {V W : Finset P} (h2 : 2 ≤ V.card) (hVW : W.card = V.card)
    (hV : symQ V = V.card) (hW : symQ W = W.card) : DirectSim V W := by
  obtain ⟨c, x, hx, e⟩ := polygon_of_full h2 hV
  obtain ⟨d, y, hy, e'⟩ := polygon_of_full (hVW ▸ h2) hW
  have h0 : x - c ≠ 0 := sub_ne_zero.2 hx
  refine SymmetricCircles.directSim_of_formed
    ⟨(y - d) / (x - c), d - (y - d) / (x - c) * c, div_ne_zero (sub_ne_zero.2 hy) h0, ?_⟩
  rw [e, e', hVW, Finset.image_image]
  refine Finset.image_congr fun u _ => ?_
  simp only [Function.comp_apply, SymmetricCircles.spin, sim]
  field_simp
  ring

/-! ## 9. Four robots or more -/

/-- What the assembly needs of a relation for the series `S` and `n` robots. -/
def Works (S : SeqData) (n : ℕ) (R : Finset ℂ → ℂ → ℂ → Prop) : Prop :=
  (∀ z b : ℂ, z ≠ 0 → ∀ V x y, R V x y → R (V.image (sim z b)) (sim z b x) (sim z b y)) ∧
    ∀ (act : ℕ → Set (Fin n)) (c : ℕ → Config n), Fair act → Function.Injective (c 0) →
      (∀ i, symQ (points (c 0)) ∣ symQ (S.2 i)) → Run R act (fun t i => toC (c t i)) →
      ∀ hm : 0 < S.1, GoalSetDirect hm c S.2

/-- The occupied points, in the plane and as complex numbers. -/
theorem occ_toC {n : ℕ} (c : Config n) : occ (fun i => toC (c i)) = imC (points c) := by
  unfold occ imC points
  rw [Finset.image_image]; rfl

/-- **Theorem 1, "if", for `n ≥ 4`**, as a relation: for every series of at least two patterns of
`n ≥ 4` points with one symmetricity, no two of them similar, one relation forms the series from
every start whose symmetricity divides it. -/
theorem exists_works (S : SeqData) {n q : ℕ} (h4 : 4 ≤ n) (h2 : 2 ≤ S.1)
    (hc : ∀ i, (S.2 i).card = n) (hq : ∀ i, symQ (S.2 i) = q)
    (hd : ∀ i j, i ≠ j → ¬ DirectSim (S.2 i) (S.2 j)) : ∃ R, Works S n R := by
  have hne : ∀ i, (S.2 i).Nonempty := fun i => Finset.card_pos.1 (by rw [hc]; omega)
  have i0 : Fin S.1 := ⟨0, by omega⟩
  have hq1 : 1 ≤ q := hq i0 ▸ one_le_symQ (hne i0)
  have hqn : q < n := by
    refine lt_of_le_of_ne (by rw [← hq i0, ← hc i0]; exact symQ_le_card _) fun e => ?_
    refine hd ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by simpa using congrArg Fin.val h)
      (directSim_of_full (by rw [hc]; omega) (by rw [hc, hc]) ?_ ?_) <;> rw [hq, hc, e]
  obtain ⟨k, hki, hkr, hks⟩ := exists_stretch (fun i => imC (S.2 i)) hq1
  have hpat : ∀ i, ∃ e p0 p1, 2 ≤ q → SymmetricCircles.Pat q (imC (S.2 i)) e p0 p1 := by
    intro i
    by_cases h : 2 ≤ q
    · obtain ⟨e, p0, p1, hP⟩ := SymmetricCircles.exists_pat (S := S.2 i) (by rwa [hq])
      exact ⟨e, p0, p1, fun _ => by rwa [hq] at hP⟩
    · exact ⟨0, 0, fun _ => 0, fun h' => absurd h' h⟩
  have htgt : ∀ i, ∃ o x b y r, Tgt (imC (S.2 i)) o x b y r := fun i =>
    exists_tgt (by rw [SymmetricCircles.card_imC, hc]; exact h4)
  choose e p0 p1 hP using hpat
  choose o x b y r hT using htgt
  let D : Fin S.1 → Dat := fun i => ⟨q, k i, imC (S.2 i), e i, p0 i, p1 i, o i, x i, b i, y i, r i⟩
  have hD : Fam D q n := by
    refine ⟨h2, hq1, fun i => ⟨hq1, (hkr i).1, ?_, hP i, hT i⟩, fun _ => rfl, fun i => ?_, hki, hkr,
      hks, fun i j hij h => hd i j hij (SymmetricCircles.directSim_of_formed h), fun i => ?_⟩
    · show 4 ≤ (imC (S.2 i)).card
      rw [SymmetricCircles.card_imC, hc]; exact h4
    · show (imC (S.2 i)).card = n
      rw [SymmetricCircles.card_imC, hc]
    · exact adm_of_symQ (by rw [hc]; omega) (by rw [hq]) (by rw [hq, hc]; exact hqn)
  have hrule := fun i => (hD.ok i).rule (next_simInv (D := D) (q := q) i)
  choose rule hr1 hr2 using hrule
  refine ⟨Rel D q rule, fun z b hz V x y h => rel_sim hr1 hz h, ?_⟩
  intro act c hf h0 hs hrun hm
  have hcard : (points (c 0)).card = n := by
    unfold points; rw [Finset.card_image_of_injective _ h0, Finset.card_fin]
  have hs0 : symQ (points (c 0)) ∣ q := hq i0 ▸ hs i0
  have hA : Adm q (occ fun i => toC (c 0 i)) := by
    rw [occ_toC]
    exact adm_of_symQ (by omega) hs0 (by
      rw [hcard]; exact (Nat.le_of_dvd (by omega) hs0).trans_lt hqn)
  obtain ⟨τ, hτ, h⟩ := hD.series hr2 hf.2 hrun (toC.injective.comp h0) hA
  refine ⟨τ, hτ, fun i => SymmetricCircles.directSim_of_formed ?_⟩
  have := h i
  rwa [occ_toC] at this

/-! ## 10. One rule for all teams, and Theorem 1 -/

/-- The rule for `n ≠ 3` robots: a relation that works for the series and the number of robots, if
there is one. -/
def rule4 : Rule := fun S C x =>
  {y | ∃ h : ∃ R, Works S C.card R, h.choose (imC C.toFinset) (toC x) (toC y)}

/-- **The rule of Theorem 1**, one for all teams: `rule3` for three robots, `rule4` otherwise. -/
def ruleAll : Rule := fun S C x => if C.card = 3 then rule3 S C x else rule4 S C x

/-- The rule for `n ≠ 3` commutes with the direct similarities. -/
theorem rule4_equivariant : Equivariant rule4 := by
  rintro r hr θ b S C x y ⟨h, hy⟩
  have hz : (r * Complex.exp (θ * Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  have e : imC (C.map (dirSim r θ b)).toFinset =
      (imC C.toFinset).image (sim (r * Complex.exp (θ * Complex.I)) (toC b)) := by
    rw [← SymmetricCircles.imC_dirSim]
    congr 1
    ext p; simp
  have h1 := h.choose_spec.1 _ (toC b) hz _ _ _ hy
  rw [← e, ← SymmetricCircles.toC_dirSim, ← SymmetricCircles.toC_dirSim] at h1
  have key : ∀ N (hN : N = C.card) (h' : ∃ R, Works S N R),
      h'.choose = h.choose := by rintro _ rfl _; rfl
  have h' : ∃ R, Works S (C.map (dirSim r θ b)).card R := by rwa [Multiset.card_map]
  exact ⟨h', by rw [key _ (Multiset.card_map _ _) h']; exact h1⟩

/-- The rule of Theorem 1 is a rule of S1. -/
theorem ruleAll_isRule : IsRule (orStay ruleAll) := by
  refine orStay_isRule ?_
  intro r hr θ b S C x y h
  unfold ruleAll at h ⊢
  rw [Multiset.card_map]
  split_ifs at h ⊢
  · exact rule3_equivariant r hr θ b S C x y h
  · exact rule4_equivariant r hr θ b S C x y h

/-- A series of the model has at least two patterns (`SeqInstance.consecutive`). -/
theorem two_le_length (w : SeqWorld) : 2 ≤ w.2.1 := by
  obtain ⟨n, m, w⟩ := w
  have h := w.length
  by_contra h2
  have h2 : ¬ 2 ≤ m := h2
  obtain rfl : m = 1 := by omega
  have := w.consecutive 0
  exact this (by
    have e : (⟨((0 : Fin 1).1 + 1) % 1, Nat.mod_lt _ w.length⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [e]; exact directSim_refl _)

/-- **The cases `n ≤ 2` are outside the class**: one point is similar to one point and two points
are similar to two points, so there are no two distinct patterns of that size; `n = 0` has no
pattern at all. -/
theorem three_le_of_class {w : SeqWorld} (hw : Class1 w) : 3 ≤ w.1 := by
  have h2 := two_le_length w
  set i : Fin w.2.1 := ⟨0, by omega⟩ with hi
  set j : Fin w.2.1 := ⟨1, by omega⟩ with hj
  have hij : i ≠ j := fun h => by simpa [hi, hj] using congrArg Fin.val h
  have hn := hw.1.distinct i j hij
  have ci := hw.1.size i
  have cj := hw.1.size j
  have h0 := Finset.card_pos.2 (w.2.2.nonempty i)
  by_contra h
  apply hn
  rcases (show w.1 = 1 ∨ w.1 = 2 by omega) with e | e
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (ci.trans e)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (cj.trans e)
    rw [ha, hb]
    refine ⟨1, one_pos, 0, b - a, ?_⟩
    rw [Finset.image_singleton]
    congr 1
    ext l
    fin_cases l <;> simp [dirSim]
  · obtain ⟨a, b, hab, ha⟩ := Finset.card_eq_two.1 (ci.trans e)
    obtain ⟨u, v, huv, hu⟩ := Finset.card_eq_two.1 (cj.trans e)
    obtain ⟨σ, hσ, h1, h2⟩ := exists_sim hab huv
    rw [ha, hu]
    exact directSim_iff.2 ⟨σ, hσ, by rw [Finset.image_insert, Finset.image_singleton, h1, h2]⟩

/-- The rule solves every instance of the class with at least four robots. -/
theorem four_solvesAbs (w : SeqWorld) (hw : Class1 w) (h4 : 4 ≤ w.1) :
    SolvesAbs (orStay ruleAll w.2.2.data) w := by
  obtain ⟨a, -, ha⟩ := hw.2
  have hW : ∃ R, Works w.2.2.data w.1 R :=
    exists_works w.2.2.data (q := a * symQ (startSet w)) h4 (two_le_length w) hw.1.size ha
      hw.1.distinct
  intro act c hf h0 hr
  refine hW.choose_spec.2 act c hf (by rw [h0]; exact w.2.2.startDistinct) (fun i => ?_) ?_
    w.2.2.length
  · rw [h0]
    exact ⟨a, by rw [mul_comm]; exact ha i⟩
  · intro t i
    refine ⟨fun hi => ?_, fun hi => congrArg toC ((hr t i).2 hi)⟩
    have h1 := (hr t i).1 hi
    have hcard : (strongSnapshot (c t)).card = w.1 := by simp [strongSnapshot]
    have hset : imC (strongSnapshot (c t)).toFinset = occ fun i => toC (c t i) := by
      rw [occ_toC]
      congr 1
    have key : ∀ N (_ : N = w.1) (h' : ∃ R, Works w.2.2.data N R),
        h'.choose = hW.choose := by rintro _ rfl _; rfl
    have hmem : ∀ y, y ∈ ruleAll w.2.2.data (strongSnapshot (c t)) (c t i) ↔
        hW.choose (occ fun i => toC (c t i)) (toC (c t i)) (toC y) := by
      intro y
      unfold ruleAll
      rw [ite_eq_right (by omega), ← hset]
      constructor
      · rintro ⟨h', h2⟩
        rwa [key _ hcard h'] at h2
      · intro h2
        have h' : ∃ R, Works w.2.2.data (strongSnapshot (c t)).card R := by rwa [hcard]
        exact ⟨h', by rwa [key _ hcard h']⟩
    by_cases hne : (ruleAll w.2.2.data (strongSnapshot (c t)) (c t i)).Nonempty
    · rw [orStay_of_nonempty hne] at h1
      exact Or.inl ((hmem _).1 h1)
    · rw [orStay_of_empty hne] at h1
      refine Or.inr ⟨?_, congrArg toC h1⟩
      rintro ⟨y, hy⟩
      exact hne ⟨toC.symm y, (hmem _).2 (by rwa [toC.apply_symm_apply])⟩

/-- **[Das2015Sequences] Theorem 1 (p. 138), "if"**, for series of at least two patterns: one
program, the same for all teams, starts and series of the class, forms the series in every fair
SSYNC run, for all frames and units with a common chirality. -/
theorem theorem1If : Theorem1If := by
  refine theorem1If_of_rule (orStay ruleAll) ruleAll_isRule fun w hw => ?_
  rcases Nat.lt_or_ge w.1 4 with h | h
  · have h3 := three_le_of_class hw
    refine three_solvesAbs_of_agree _ w hw (by omega) fun C x hC => ?_
    have e : ruleAll w.2.2.data C x = rule3 w.2.2.data C x := ite_eq_left hC
    unfold orStay
    rw [e]
  · exact four_solvesAbs w hw h

/-- The generated result row of the variant holds at `model_ssync_chirality`. -/
theorem result_row_at_model :
    Claims.pattern_sequences.obligation_Das2015Sequences_ssync_chirality_0
      model_ssync_chirality model_ssync_chirality_assumptions :=
  row_iff_theorem1If.2 theorem1If

/-- The generated colours row of the variant holds at `model_ssync_chirality`. -/
theorem colours_row_at_model :
    Claims.pattern_sequences.obligation_optimal_colours_ssync_chirality
      model_ssync_chirality model_ssync_chirality_assumptions :=
  colours_iff_theorem1If.2 theorem1If

end Assembly

end
end MobilityMatters.Survey.PatternSequences.Das2015.Assembly
