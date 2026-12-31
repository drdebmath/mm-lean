module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 6 Cautious-Move-reachable companion completions are finite (Lemma 5.2.30)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1135 (sixRule_cover, #1123).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30 (companion continuum, one free mover) | `sixLaggard_companion_finite` | PROVED |
| SED optimality (no improving direction) | `lg_sed`, `lg_degen` | PROVED |
| marked edges of a hexagon turn by multiples of `2π/3` | `lg_normal`, `lg_W` | PROVED |

Proof of `sixLaggard_companion_finite`. The moving class has at most two points (`apf_job`,
`apf_select`, `apf_walker`). In a `sixLaggard` completion a mover `x` that moves is at the extreme
level of `M` and ends strictly beyond it but not past the level of another mover `y`; so `y ≠ x`,
`y` does not move (it is not extreme), `M = {x, y}` and the other five points are fixed; if no
mover moves the completion is `S` itself. In a companion completion `x'` (the new position of
`x`) and `y` lie on one marked edge `2j + p` of a supporting hexagon of `T`. A still point `q1`
lies on another marked edge `2a + p` (`supUnique_cover`; three points on one marked edge
contradict `EdgePair`, `lg_three`), with its companion `q2`, also a still point
(`supUnique_partner`, `supUnique_idx`). The edge normals differ by the turn `2π((j + 2a) mod 3)/3`
(`lg_normal`), so the normal of the movers' edge is a non-zero multiple of `lgW (q1 - q2) θ`
(`lg_W`), a vector fixed by `S` up to finitely many choices (intercept theorem: the direction of
the movers' edge is fixed). If the ray of `x` crosses that line, `x'` is the unique crossing
`lgCand`; otherwise the centre `c` of `SED(S)` lies on the line of edge `2j + p`, all of `S` is in
the closed inner half-plane, the boundary holding only `x` and `y`, one of which is strictly
inside `SEC` (it is below the other's level), and moving `c` slightly inwards and towards the
other one shrinks the enclosing disk (`lg_degen`, `lg_sed`), a contradiction. Hence the
completions lie in `{S}` and the image of the finite set `S⁴ × {0, 1, 2}`. The hypotheses
`hC`, `h4` and `hjob` are used only through `|M| ≤ 2`, `M ⊆ S` and `center S ∉ S`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section


/-- The inner product of `u` with the point `!₂[a, b]` in coordinates: `u₀ a + u₁ b`. -/
theorem lg_inner2 (u : P) (a b : ℝ) :
    inner ℝ u (!₂[a, b] : P) = u.ofLp 0 * a + u.ofLp 1 * b := by
  rw [ucf_inner_coords]
  simp

/-- The direction obtained from `q` by a quarter turn followed by a turn by `θ`. -/
def lgW (q : P) (θ : ℝ) : P :=
  !₂[q.ofLp 1 * Real.cos θ + q.ofLp 0 * Real.sin θ, q.ofLp 1 * Real.sin θ - q.ofLp 0 * Real.cos θ]

/-- If a non-zero `q` is orthogonal to the unit vector at angle `α`, then `lgW q θ` is a non-zero multiple of the unit vector at angle `α + θ`, in the sense that its inner product with every `v` is `μ` times that of `v` with that unit vector, for some `μ ≠ 0`. -/
theorem lg_W {q : P} {α : ℝ} (θ : ℝ) (h : inner ℝ q (!₂[Real.cos α, Real.sin α] : P) = 0)
    (hq : q ≠ 0) : ∃ μ : ℝ, μ ≠ 0 ∧ ∀ v : P,
      inner ℝ v (lgW q θ) = μ * inner ℝ v (!₂[Real.cos (α + θ), Real.sin (α + θ)] : P) := by
  rw [lg_inner2] at h
  have hp := Real.sin_sq_add_cos_sq α
  refine ⟨q.ofLp 1 * Real.cos α - q.ofLp 0 * Real.sin α, ?_, ?_⟩
  · intro hμ
    apply hq
    have h0 : q.ofLp 0 = 0 := by
      linear_combination Real.cos α * h - Real.sin α * hμ - q.ofLp 0 * hp
    have h1 : q.ofLp 1 = 0 := by
      linear_combination Real.sin α * h + Real.cos α * hμ - q.ofLp 1 * hp
    exact inner_self_eq_zero.1 (by rw [ucf_inner_coords, h0, h1]; ring)
  · intro v
    rw [lgW, lg_inner2, lg_inner2, Real.cos_add, Real.sin_add]
    linear_combination (v.ofLp 0 * (Real.sin α * Real.cos θ + Real.cos α * Real.sin θ) +
      v.ofLp 1 * (Real.sin α * Real.sin θ - Real.cos α * Real.cos θ)) * h -
      (v.ofLp 0 * (q.ofLp 1 * Real.cos θ + q.ofLp 0 * Real.sin θ) +
        v.ofLp 1 * (q.ofLp 1 * Real.sin θ - q.ofLp 0 * Real.cos θ)) * hp

/-- For a hexagon (`n = 6`), the outward normal of edge `k` of the polygon with phase `φ` is the unit vector at angle `φ + π (2k + 1) / 6`. -/
theorem lg_normal0 {n : ℕ} (hn : (n : ℝ) = 6) (φ : ℝ) (k : ℕ) :
    polyEdgesNormal φ n k = !₂[Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / 6),
      Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / 6)] := by
  unfold polyEdgesNormal
  rw [hn]

/-- For a hexagon (`n = 6`), the normal of marked edge `2 * j + p` is the normal of edge `2 * a + p` turned by `2π ((j + 2a) mod 3) / 3`, i.e. by a multiple of `2π/3`. -/
theorem lg_normal {n : ℕ} (hn : (n : ℝ) = 6) (φ : ℝ) (a j p : ℕ) :
    polyEdgesNormal φ n (2 * j + p) =
      !₂[Real.cos ((φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / 6) +
          2 * Real.pi * (((j + 2 * a) % 3 : ℕ) : ℝ) / 3),
        Real.sin ((φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / 6) +
          2 * Real.pi * (((j + 2 * a) % 3 : ℕ) : ℝ) / 3)] := by
  rw [lg_normal0 hn]
  have hd' := Nat.div_add_mod (j + 2 * a) 3
  generalize (j + 2 * a) / 3 = Q at hd' ⊢
  generalize (j + 2 * a) % 3 = r at hd' ⊢
  have hd : (j : ℝ) + 2 * a = 3 * (Q : ℝ) + r := by exact_mod_cast hd'.symm
  have harg : φ + Real.pi * (2 * ((2 * j + p : ℕ) : ℝ) + 1) / 6 =
      ((φ + Real.pi * (2 * ((2 * a + p : ℕ) : ℝ) + 1) / 6) +
          2 * Real.pi * (r : ℝ) / 3) + (((Q : ℤ) - a : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linear_combination (2 * Real.pi / 3) * hd
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The smallest enclosing disk cannot be improved: no direction moves the centre so that every
point that is on `SEC` gets strictly closer. -/
theorem lg_sed {S : Finset P} (hS : S.Nonempty) (d : P)
    (h : ∀ z ∈ S, dist z (center S) < radius S ∨ 0 < inner ℝ (z - center S) d) : False := by
  set c := center S
  set R := radius S
  have hSED := isSED_center hS
  obtain ⟨z1, hz1⟩ := hS
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hSED.1 z1 hz1)
  have hev : ∀ z ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist z (c + t • d) < R := by
    intro z hz
    rcases h z hz with h1 | h1
    · have hc : Continuous fun t : ℝ => dist z (c + t • d) := by fun_prop
      have h0 : dist z (c + (0 : ℝ) • d) < R := by simpa using h1
      exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (gt_mem_nhds h0))
    · set i := inner ℝ (z - c) d
      have hd : 0 < ‖d‖ ^ 2 + 1 := by positivity
      filter_upwards [Ioo_mem_nhdsGT (div_pos (by linarith : (0 : ℝ) < 2 * i) hd)] with t ht
      obtain ⟨ht0, ht1⟩ := ht
      have h2 : t * (‖d‖ ^ 2 + 1) < 2 * i := (lt_div_iff₀ hd).1 ht1
      have hz2 : ‖z - c‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact hSED.1 z hz) 2
      have e : ‖z - (c + t • d)‖ ^ 2 = ‖z - c‖ ^ 2 - 2 * t * i + t ^ 2 * ‖d‖ ^ 2 := by
        rw [show z - (c + t • d) = (z - c) - t • d by abel, norm_sub_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hlt : ‖z - (c + t • d)‖ ^ 2 < R ^ 2 := by
        rw [e]
        nlinarith [mul_lt_mul_of_pos_left h2 ht0, mul_pos ht0 ht0]
      rw [dist_eq_norm]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR0 (by norm_num)).1 hlt
  obtain ⟨t, ht, -⟩ :=
    (((Filter.eventually_all_finset S).2 hev).and self_mem_nhdsWithin).exists
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image S (fun z => dist z (c + t • d)) ⟨z1, hz1⟩
  have := hSED.2 (c + t • d) _ hmax
  linarith [ht z0 hz0]

/-- The degenerate case: all points in a closed half-plane through the centre, the boundary
holding only `n` (inside `SEC`) and `f`. -/
theorem lg_degen {S : Finset P} (hS : S.Nonempty) {N n f : P}
    (hn : dist n (center S) < radius S) (hf : f ≠ center S)
    (hfN : inner ℝ (f - center S) N = 0)
    (hall : ∀ z ∈ S, z = n ∨ z = f ∨ inner ℝ (z - center S) N < 0) : False := by
  set c := center S
  have e : ∀ (z : P) (κ : ℝ), inner ℝ (z - c) (-N + κ • (f - c)) =
      -inner ℝ (z - c) N + κ * inner ℝ (z - c) (f - c) := fun z κ => by
    rw [inner_add_right, inner_neg_right, real_inner_smul_right]
  have hev : ∀ z ∈ S, ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dist z c < radius S ∨ 0 < inner ℝ (z - c) (-N + κ • (f - c)) := by
    intro z hz
    rcases hall z hz with rfl | rfl | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl hn
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      right
      rw [e, hfN, real_inner_self_eq_norm_sq]
      have h1 : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hf)
      have h2 := mul_pos (Set.mem_Ioi.1 hκ) (pow_pos h1 2)
      linarith
    · have ht : Filter.Tendsto (fun κ : ℝ => -inner ℝ (z - c) N + κ * inner ℝ (z - c) (f - c))
          (nhds 0) (nhds (-inner ℝ (z - c) N + 0 * inner ℝ (z - c) (f - c))) :=
        tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds)
      have h0 : 0 < -inner ℝ (z - c) N + 0 * inner ℝ (z - c) (f - c) := by
        rw [zero_mul]; linarith
      filter_upwards [nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h0))] with κ hκ
      right
      rw [e]
      exact hκ
  obtain ⟨κ, hκ, -⟩ :=
    (((Filter.eventually_all_finset S).2 hev).and self_mem_nhdsWithin).exists
  exact lg_sed hS (-N + κ • (f - c)) hκ

/-- Three distinct points of a set with a marked supporting hexagon cannot share a marked edge. -/
theorem lg_three {T : Finset P} {o : P} {ρ φ : ℝ} {p j a : ℕ} (hT6 : T.card = 6)
    (hMk : IsMarkedSupporting T o ρ φ p) {x y z : P} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hex : x ∈ supEdge o ρ φ T.card (2 * j + p)) (hey : y ∈ supEdge o ρ φ T.card (2 * j + p))
    (hza : z ∈ supEdge o ρ φ T.card (2 * a + p)) :
    (2 * a + p) % T.card ≠ (2 * j + p) % T.card := by
  intro heq
  have hz' : z ∈ supEdge o ρ φ T.card (2 * j + p) := by
    rwa [supUnique_edge_mod o ρ φ (by omega) heq] at hza
  have hE := (hMk.2.2 j).1
  unfold EdgePair at hE
  have hsub : ({x, y, z} : Finset P) ⊆ T.filter fun w => w ∈ segment ℝ
      (polyVertex o ρ φ T.card (2 * j + p)) (polyVertex o ρ φ T.card (2 * j + p + 1)) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨hx, hex⟩
    · exact Finset.mem_filter.2 ⟨hy, hey⟩
    · exact Finset.mem_filter.2 ⟨hz, hz'⟩
  have h3 := Finset.card_le_card hsub
  rw [hE, Finset.card_eq_three.2 ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩] at h3
  omega

/-- The candidate position of the moving mover `x` (the other mover `y` fixed) on the line of
`y` whose direction is fixed by the still pair `q1, q2` and the index `k`. -/
def lgCand (c x y q1 q2 : P) (k : ℕ) : P :=
  c + (inner ℝ (y - c) (lgW (q1 - q2) (2 * Real.pi * (k : ℝ) / 3)) /
    inner ℝ (x - c) (lgW (q1 - q2) (2 * Real.pi * (k : ℝ) / 3))) • (x - c)

/-- Lemma 5.2.30: the companion completions reached by moving only the movers farthest from their
endpoints, forwards and not past a mover's level, are finitely many. -/
theorem sixLaggard_companion_finite {S M : Finset P} {dir : Bool} (h6 : S.card = 6)
    (hC : ¬ IsCoRadial S) (h4 : ucfClass S = 4)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (sixLaggard S M dir ∩ sixCompanion S M).Finite := by
  obtain ⟨-, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hMS2 : M ⊆ S ∧ M.card ≤ 2 := by
    rcases hMc with rfl | rfl
    · exact apf_select hinjα h4
    · exact apf_walker hSne hC hcen hinjα
  have hR : ∀ z ∈ S, dist z (center S) ≤ radius S := (isSED_center hSne).1
  set c := center S with hc
  set D : Finset (P × P × P × P × ℕ) := S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range 3
  refine Set.Finite.subset ((Set.finite_singleton S).union (D.finite_toSet.image (fun d =>
      S.image (fun z => if z = d.1 then lgCand c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
        else z)))) ?_
  rintro T ⟨hlag, hcomp⟩
  obtain ⟨hrc, g, rfl, hoff, hon⟩ := hlag
  by_cases hall : ∀ x ∈ M, g x = x
  · left
    have hfix : ∀ z ∈ S, g z = z := fun z hz =>
      if hzM : z ∈ M then hall z hzM else hoff z hz hzM
    show S.image g = S
    rw [Finset.image_congr (g := id) (fun z hz => hfix z hz), Finset.image_id]
  push Not at hall
  obtain ⟨x, hxM, hgx⟩ := hall
  right
  obtain ⟨hray, hmv⟩ := hon x hxM
  have hmv := hmv hgx
  have hxS := hMS2.1 hxM
  obtain ⟨y, hyM, hyx, hgy, hnear⟩ : ∃ y ∈ M, y ≠ x ∧ g y = y ∧
      (dist x c < radius S ∨ dist y c < radius S) := by
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmv
      obtain ⟨h1, h2, y, hyM, h3⟩ := hmv
      have hyx : y ≠ x := by rintro rfl; linarith
      refine ⟨y, hyM, hyx, ?_, Or.inr (by linarith [hR x hxS])⟩
      by_contra hgy
      have key := (hon y hyM).2 hgy
      simp only [Bool.false_eq_true, ↓reduceIte] at key
      linarith [key.1 x hxM]
    · simp only [↓reduceIte] at hmv
      obtain ⟨h1, h2, y, hyM, h3⟩ := hmv
      have hyx : y ≠ x := by rintro rfl; linarith
      refine ⟨y, hyM, hyx, ?_, Or.inl (by linarith [hR y (hMS2.1 hyM)])⟩
      by_contra hgy
      have key := (hon y hyM).2 hgy
      simp only [↓reduceIte] at key
      linarith [key.1 x hxM]
  have hyS := hMS2.1 hyM
  have hMxy : ∀ z ∈ M, z = x ∨ z = y := by
    intro z hz
    by_contra hne
    push Not at hne
    have hsub : ({x, y, z} : Finset P) ⊆ M := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨x, y, z, hyx.symm, Ne.symm hne.1, Ne.symm hne.2, rfl⟩] at h3
    omega
  have hfix : ∀ z ∈ S, z ≠ x → g z = z := by
    intro z hz hzx
    by_cases hzM : z ∈ M
    · rcases hMxy z hzM with h | h
      · exact absurd h hzx
      · rw [h]; exact hgy
    · exact hoff z hz hzM
  obtain ⟨hpre, g', hinj', hT', -, -⟩ := hrc
  have hcardT : (S.image g).card = 6 := by rw [hT', Finset.card_image_of_injOn hinj', h6]
  have hinj : Set.InjOn g S := Finset.card_image_iff.1 (by rw [hcardT, h6])
  set T := S.image g with hTdef
  set x' := g x with hx'def
  have hx'T : x' ∈ T := Finset.mem_image_of_mem g hxS
  have hyT : y ∈ T := by
    have := Finset.mem_image_of_mem g hyS
    rwa [hgy] at this
  have hzT : ∀ z ∈ S, z ≠ x → z ∈ T := fun z hz hzx => by
    have := Finset.mem_image_of_mem g hz
    rwa [hfix z hz hzx] at this
  have hzx' : ∀ z ∈ S, z ≠ x → z ≠ x' := fun z hz hzx h =>
    hzx (hinj hz hxS (by rw [hfix z hz hzx]; exact h))
  have hx'y : x' ≠ y := fun h => (hzx' y hyS hyx) h.symm
  obtain ⟨-, o, ρ, φ, p, j, hMk, hon2⟩ := hcomp
  have hx'm : x' ∈ T \ (S \ M) := by
    refine Finset.mem_sdiff.2 ⟨hx'T, fun h => ?_⟩
    obtain ⟨hs, hnm⟩ := Finset.mem_sdiff.1 h
    have hxx : x' = x := hinj hs hxS (hoff x' hs hnm)
    exact hnm (hxx ▸ hxM)
  have hym : y ∈ T \ (S \ M) := Finset.mem_sdiff.2 ⟨hyT, fun h => (Finset.mem_sdiff.1 h).2 hyM⟩
  have hex : x' ∈ supEdge o ρ φ T.card (2 * j + p) := hon2 x' hx'm
  have hey : y ∈ supEdge o ρ φ T.card (2 * j + p) := hon2 y hym
  have hn6 : (T.card : ℝ) = 6 := by rw [hcardT]; norm_num
  have hn3 : 3 ≤ T.card := by omega
  have he2 : 2 ∣ T.card := by rw [hcardT]; norm_num
  have hρ : 0 < ρ := hMk.1
  -- the other points lie strictly inside the line of the movers' edge
  have hother : ∀ z ∈ S, z ≠ x → z ≠ y → ∃ a : ℕ, z ∈ supEdge o ρ φ T.card (2 * a + p) ∧
      (2 * a + p) % T.card ≠ (2 * j + p) % T.card := by
    intro z hz hzx hzy
    obtain ⟨a, ha⟩ := supUnique_cover (by omega) hMk (hzT z hz hzx)
    exact ⟨a, ha, lg_three hcardT hMk hx'T hyT (hzT z hz hzx) hx'y (hzx' z hz hzx) hzy hex hey ha⟩
  set N := polyEdgesNormal φ T.card (2 * j + p) with hN
  set h := ρ * Real.cos (Real.pi / T.card)
  have hNx' : inner ℝ (x' - o) N = h := supUnique_sv_eq o ρ φ T.card _ hex
  have hNy : inner ℝ (y - o) N = h := supUnique_sv_eq o ρ φ T.card _ hey
  obtain ⟨t, ht0, hxt⟩ := hray
  have hx'c : x' - c = t • (x - c) := by rw [hxt]; abel
  by_cases hdeg : inner ℝ (x - c) N = 0
  · exfalso
    have hco : inner ℝ (c - o) N = h := by
      have e : c - o = (x' - o) - t • (x - c) := by rw [← hx'c]; abel
      rw [e, inner_sub_left, real_inner_smul_left, hdeg, hNx']
      ring
    have hyN : inner ℝ (y - c) N = 0 := by
      rw [show y - c = (y - o) - (c - o) by abel, inner_sub_left, hNy, hco, sub_self]
    have hall : ∀ z ∈ S, z = x ∨ z = y ∨ inner ℝ (z - c) N < 0 := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      by_cases hzy : z = y
      · exact Or.inr (Or.inl hzy)
      right; right
      obtain ⟨a, ha, hne⟩ := hother z hz hzx hzy
      have hlt := supUnique_sv_lt o φ hn3 he2 hρ hne (by omega) ha
      rw [show z - c = (z - o) - (c - o) by abel, inner_sub_left, hco]
      linarith
    have hxc : x ≠ c := fun h' => hcen (h' ▸ hxS)
    have hyc : y ≠ c := fun h' => hcen (h' ▸ hyS)
    rcases hnear with hn | hn
    · exact lg_degen hSne hn hyc hyN hall
    · refine lg_degen hSne hn hxc hdeg fun z hz => ?_
      rcases hall z hz with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  -- the non-degenerate case: `x'` is the candidate of a still pair
  obtain ⟨q1, hq1S, hq1x, hq1y⟩ : ∃ q ∈ S, q ≠ x ∧ q ≠ y := by
    by_contra hcon
    push Not at hcon
    have hsub : S ⊆ {x, y} := by
      intro q hq
      by_cases hqx : q = x
      · simp [hqx]
      · simp [hcon q hq hqx]
    have := Finset.card_le_card hsub
    have h2 : ({x, y} : Finset P).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨a, ha, hne⟩ := hother q1 hq1S hq1x hq1y
  have hEa := (hMk.2.2 a).1
  unfold EdgePair at hEa
  obtain ⟨q2, hq2f, hq21⟩ := supUnique_partner hEa (Finset.mem_filter.2 ⟨hzT q1 hq1S hq1x, ha⟩)
  obtain ⟨hq2T, hq2e⟩ := Finset.mem_filter.1 hq2f
  have hq2S : q2 ∈ S := by
    obtain ⟨w, hwS, hw⟩ := Finset.mem_image.1 hq2T
    by_cases hwx : w = x
    · exfalso
      have hq2x : q2 = x' := by rw [← hw, hwx]
      exact hne (supUnique_idx o φ hn3 he2 hρ (by omega) hex (hq2x ▸ hq2e))
    · rw [← hw, hfix w hwS hwx]; exact hwS
  have hNa : inner ℝ (q1 - q2) (polyEdgesNormal φ T.card (2 * a + p)) = 0 := by
    have h1 := supUnique_sv_eq o ρ φ T.card _ ha
    have h2 := supUnique_sv_eq o ρ φ T.card _ hq2e
    rw [show q1 - q2 = (q1 - o) - (q2 - o) by abel, inner_sub_left, h1, h2, sub_self]
  rw [lg_normal0 hn6] at hNa
  have hNj := lg_normal hn6 φ a j p
  rw [← hN] at hNj
  obtain ⟨μ, hμ, hW⟩ := lg_W (2 * Real.pi * (((j + 2 * a) % 3 : ℕ) : ℝ) / 3) hNa
    (sub_ne_zero.2 hq21.symm)
  set W := lgW (q1 - q2) (2 * Real.pi * (((j + 2 * a) % 3 : ℕ) : ℝ) / 3) with hWdef
  have hW' : ∀ v : P, inner ℝ v W = μ * inner ℝ v N := by
    intro v
    rw [hW v, hNj]
  have hxW : inner ℝ (x - c) W ≠ 0 := by rw [hW']; exact mul_ne_zero hμ hdeg
  have hx'yW : inner ℝ (x' - y) W = 0 := by
    rw [hW', show x' - y = (x' - o) - (y - o) by abel, inner_sub_left, hNx', hNy, sub_self,
      mul_zero]
  have htW : t = inner ℝ (y - c) W / inner ℝ (x - c) W := by
    rw [eq_div_iff hxW]
    have e : x' - y = t • (x - c) - (y - c) := by rw [← hx'c]; abel
    rw [e, inner_sub_left, real_inner_smul_left] at hx'yW
    linarith
  have hcand : x' = lgCand c x y q1 q2 ((j + 2 * a) % 3) := by
    rw [lgCand, ← hWdef, ← htW, hxt]
  refine ⟨(x, y, q1, q2, (j + 2 * a) % 3), ?_, ?_⟩
  · simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_range,
      Set.mem_Iio]
    exact ⟨hxS, hyS, hq1S, hq2S, Nat.mod_lt _ (by norm_num)⟩
  · apply Finset.image_congr
    intro z hz
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte]
      rw [← hcand]
    · simp only [hzx, ↓reduceIte]
      exact (hfix z hz hzx).symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
