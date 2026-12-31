module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssThetaEqCw
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSECOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillShift
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidStruct
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssGapLtPi

@[expose] public section

/-!
# Uniform circle formation in ASYNC: companions of a Biangular Pre-regular set (Lemmas 5.2.7, 5.2.15)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.1, Obs. 5.2.6, Lemmas 5.2.7, 5.2.8,
5.2.9 and 5.2.15, pp. 41-45. Subtask of #1353 (Lemma 5.2.17).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.2.7, 5.2.15 | `bas_pairs` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section


/-- The angular distance equals the clockwise angle when the latter is at most `π`. Thin application of `ucf_theta_eq_cw` (`Shared/TssThetaEqCw`). -/
private theorem bas_tss_theta_eq_cw (S : Finset P) {p q : P} (hp : p ≠ center S) (hq : q ≠ center S)
    (hle : cw (center S) p q ≤ Real.pi) : theta S p q = cw (center S) p q :=
  ucf_theta_eq_cw S hp hq hle

/-- If `S` is not co-radial (`hC`) and not contained in a half-disk (`hH`), then for `p ∈ S` whose erased set `S.erase p` is nonempty, the clockwise angle `cw (center S) p (cwNext S p)` to the next clockwise point `cwNext S p` is strictly less than `Real.pi`. -/
private theorem bas_tss_gap_lt_pi {S : Finset P} (hC : ¬ IsCoRadial S) (hH : ¬ IsHalfDisk S) {p : P}
    (hp : p ∈ S) (he : (S.erase p).Nonempty) :
    cw (center S) p (cwNext S p) < Real.pi := by
  exact ucf_gap_lt_pi hC hH hp he


/-- Every point of `T` is on the closed inner side of every edge line of a supporting polygon. -/
theorem bas_le {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (h6 : 6 ≤ T.card)
    (hsup : IsMarkedSupporting T o ρ φ p) {z : P} (hz : z ∈ T) (k : ℕ) :
    inner ℝ (z - o) (polyEdgesNormal φ T.card k) ≤ ρ * Real.cos (Real.pi / T.card) := by
  have hn : 0 < T.card := by omega
  obtain ⟨a, ha⟩ := supUnique_cover h6 hsup hz
  rw [supUnique_edge_mod o ρ φ hn (k := (2 * a + p) % T.card) (Nat.mod_mod _ _).symm] at ha
  have heL : (2 * a + p) % T.card < T.card := Nat.mod_lt _ hn
  rw [supUnique_normal_mod φ hn k]
  obtain ⟨s, t, hs, ht, hst, -, hv⟩ :=
    polyEdges_segment o (polyEdgesNormal φ T.card (k % T.card)) ha
  have h1 := (polyEdges_le o φ hn hsup.1 heL.le (Nat.mod_lt k hn)).1
  have h2 := (polyEdges_le o φ hn hsup.1 (j := (2 * a + p) % T.card + 1) heL
    (Nat.mod_lt k hn)).1
  have k1 := mul_le_mul_of_nonneg_left h1 hs
  have k2 := mul_le_mul_of_nonneg_left h2 ht
  have k3 : s * (ρ * Real.cos (Real.pi / T.card)) + t * (ρ * Real.cos (Real.pi / T.card)) =
      ρ * Real.cos (Real.pi / T.card) := by rw [← add_mul, hst, one_mul]
  rw [hv]
  linarith


/-- For a non-co-radial set `S` (`hC`) and `x ∈ S` (`hx`), the clockwise successor sequence `cwSeq S x` is periodic with period `S.card`: `cwSeq S x (j + S.card) = cwSeq S x j` for every `j`. -/
theorem bas_seq_per {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) (j : ℕ) :
    cwSeq S x (j + S.card) = cwSeq S x j := by
  rw [← ucf_seq_add, fc_seq_card hC hx]


/-- If `T` has at least six points, is not co-radial (`hC`), does not contain its centre (`hc`), and is not in a half-disk (`hH`), then for every marked supporting polygon `IsMarkedSupporting T o ρ φ p` (`hsup`) and every edge index `k`, the centre `center T` lies strictly inside the corresponding edge line: `inner ℝ (center T - o) (polyEdgesNormal φ T.card k) < ρ * Real.cos (Real.pi / T.card)`. -/
theorem bas_inside {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (k : ℕ) :
    inner ℝ (center T - o) (polyEdgesNormal φ T.card k) < ρ * Real.cos (Real.pi / T.card) := by
  by_contra hge
  push Not at hge
  apply hH
  set N := polyEdgesNormal φ T.card k with hN
  have hN1 : N.ofLp 0 ^ 2 + N.ofLp 1 ^ 2 = 1 := by
    simp only [hN, polyEdgesNormal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  refine ⟨!₂[N.ofLp 1, -N.ofLp 0], fun h0 => ?_, fun z hz => ?_⟩
  · have e0 := congrArg (fun v : P => v.ofLp 0) h0
    have e1 := congrArg (fun v : P => v.ofLp 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at e0 e1
    nlinarith
  · have hz' := bas_le h6 hsup hz k
    have e : cross !₂[N.ofLp 1, -N.ofLp 0] (z - center T) =
        inner ℝ (z - o) N - inner ℝ (center T - o) N := by
      rw [← inner_sub_left, show z - o - (center T - o) = z - center T by abel, ucf_inner_coords]
      simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e]; linarith

/-- For a set `T` with at least six points that is not co-radial (`hC`), does not contain its centre (`hc`), is not in a half-disk (`hH`), and is biangular (`hB`: `IsBiangular T`, its points have exactly two distinct angular sequences), starting from `x ∈ T` the consecutive clockwise gaps along `cwSeq T x` alternate between two distinct values `a` and `b`: even steps have gap `a` and odd steps have gap `b`. -/
theorem bas_alt {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) (hB : IsBiangular T) {x : P} (hx : x ∈ T) :
    ∃ a b : ℝ, a ≠ b ∧ ∀ l : ℕ,
      cw (center T) (cwSeq T x (2 * l)) (cwSeq T x (2 * l + 1)) = a ∧
        cw (center T) (cwSeq T x (2 * l + 1)) (cwSeq T x (2 * l + 2)) = b := by
  have hn : 6 ≤ T.card := h6
  have hne : ∀ y ∈ T, (T.erase y).Nonempty := fun y _ =>
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ‹_›]; omega)
  set g : ℕ → ℝ := fun j => cw (center T) (cwSeq T x j) (cwSeq T x (j + 1)) with hg
  have gper : ∀ j, g (j + T.card) = g j := by
    intro j
    simp only [hg]
    rw [bas_seq_per hC hx, show j + T.card + 1 = (j + 1) + T.card by ring, bas_seq_per hC hx]
  have gmul : ∀ k r, g (r + T.card * k) = g r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih => intro r; rw [show r + T.card * (k + 1) = (r + T.card * k) + T.card by ring,
        gper, ih]
  have gmod : ∀ m, g m = g (m % T.card) := by
    intro m; conv_lhs => rw [← Nat.mod_add_div m T.card]
    exact gmul _ _
  have hth : ∀ j, theta T (cwSeq T x j) (cwSeq T x (j + 1)) = g j := by
    intro j
    have hm := fc_seq_mem hx j
    have hm1 := fc_seq_mem hx (j + 1)
    have hlt := bas_tss_gap_lt_pi hC hH hm (hne _ hm)
    rw [← fc_seq_succ] at hlt
    exact bas_tss_theta_eq_cw T (fun h => hc (h ▸ hm)) (fun h => hc (h ▸ hm1)) hlt.le
  set L : ℕ → List ℝ := fun i => alphaSeq T (cwSeq T x i) with hL
  have hLe : ∀ i, L i = List.ofFn fun j : Fin T.card => g (j + i) := by
    intro i
    simp only [hL, alphaSeq]
    congr 1
    funext j
    rw [ucf_seq_add, ucf_seq_add, show (j : ℕ) + 1 + i = (j : ℕ) + i + 1 by ring, hth]
  have hLeq : ∀ a b, L a = L b → ∀ j, g (j + a) = g (j + b) := by
    intro a b hab j
    have key : ∀ j < T.card, g (j + a) = g (j + b) := by
      intro j hj
      have := congrArg (fun l : List ℝ => l[j]?) hab
      simp only [hLe, List.getElem?_ofFn] at this
      simpa [hj] using this
    have e : ∀ c, g (j + c) = g (j % T.card + c) := fun c => by
      conv_lhs => rw [← Nat.mod_add_div j T.card]
      rw [show j % T.card + T.card * (j / T.card) + c = (j % T.card + c) + T.card * (j / T.card) by
        ring]
      exact gmul _ _
    rw [e a, e b]
    exact key _ (Nat.mod_lt _ (by omega))
  have hconst : (∀ j, g j = g 0) → L 0 = L 1 := by
    intro h
    rw [hLe, hLe]
    congr 1
    funext j
    rw [h, h (j + 1)]
  have himg : ∀ i, L i ∈ T.image (alphaSeq T) := fun i =>
    Finset.mem_image_of_mem _ (fc_seq_mem hx i)
  have h01 : L 0 ≠ L 1 := by
    intro h01
    have hs := hLeq 0 1 h01
    have hc0 : ∀ j, g j = g 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [← ih]; simpa using (hs j).symm
    have hsub : T.image (alphaSeq T) ⊆ {L 0} := by
      intro l hl
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hx hy
      rw [Finset.mem_singleton]
      show L i = L 0
      rw [hLe, hLe]
      congr 1
      funext j
      rw [hc0, hc0 (j + 0)]
    have := Finset.card_le_card hsub
    unfold IsBiangular period at hB
    rw [hB, Finset.card_singleton] at this
    omega
  have hB' : (T.image (alphaSeq T)).card = 2 := hB
  have h2 : ∀ j, g (j + 2) = g j := by
    have h012 : L 2 = L 0 ∨ L 2 = L 1 := by
      obtain ⟨u, v, -, hUV⟩ := Finset.card_eq_two.1 hB'
      have m0 := himg 0
      have m1 := himg 1
      have m2 := himg 2
      rw [hUV, Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
      rcases m0 with h0 | h0 <;> rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;>
        first
        | exact absurd (h0.trans h1.symm) h01
        | exact Or.inl (h2.trans h0.symm)
        | exact Or.inr (h2.trans h1.symm)
    rcases h012 with h | h
    · intro j; exact (hLeq 2 0 h j).trans (by simp)
    · exfalso
      have hs := hLeq 2 1 h
      have hc1 : ∀ j, g (j + 1) = g 1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [← ih, show j + 1 + 1 = j + 2 by ring, hs j]
      apply h01
      apply hconst
      intro j
      have h0 : g 0 = g 1 := by
        rw [gmod 0, show 0 % T.card = (T.card - 1 + 1) % T.card by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_mod], ← gmod, hc1]
      rcases j with _ | j
      · rfl
      · rw [hc1, h0]
  refine ⟨g 0, g 1, fun h => h01 (hconst fun j => ?_), fun l => ?_⟩
  · have : ∀ j, g j = g 0 ∧ g (j + 1) = g 0 := by
      intro j
      induction j with
      | zero => exact ⟨rfl, h.symm⟩
      | succ j ih => exact ⟨ih.2, by rw [show j + 1 + 1 = j + 2 by ring, h2, ih.1]⟩
    exact (this j).1
  · have : g (2 * l) = g 0 ∧ g (2 * l + 1) = g 1 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * l + 2 + 1 = (2 * l + 1) + 2 by ring,
          h2, h2]
        exact ih
    exact ⟨this.1, by simpa [hg, show 2 * l + 1 + 1 = 2 * l + 2 by ring] using this.2⟩

/-- Every point `z` on the supporting edge `supEdge o ρ φ n e` (`hz`) has inner product `ρ * Real.cos (Real.pi / n)` with the edge normal `polyEdgesNormal φ n e`, relative to `o`: `inner ℝ (z - o) (polyEdgesNormal φ n e) = ρ * Real.cos (Real.pi / n)`. -/
theorem bas_val {o z : P} {ρ φ : ℝ} {n e : ℕ} (hz : z ∈ supEdge o ρ φ n e) :
    inner ℝ (z - o) (polyEdgesNormal φ n e) = ρ * Real.cos (Real.pi / n) := by
  obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n e) hz
  rw [he, polyEdges_left, polyEdges_right, ← add_mul, hst, one_mul]

/-- For an even number of edges `n = 2 * m` with `m > 0`, the unit normal `polyEdgesNormal φ n` at the stepped index `2 * (j₀ + (n / 2 - 1) * l) + p` is the unit vector at angle `φ + Real.pi * (2 * (2 * j₀ + p) + 1) / n - (l : ℝ) * (4 * Real.pi / (n : ℝ))`. -/
theorem bas_normal (φ : ℝ) {n m : ℕ} (hn : n = 2 * m) (hm : 0 < m) (j₀ p l : ℕ) :
    polyEdgesNormal φ n (2 * (j₀ + (n / 2 - 1) * l) + p) =
      !₂[Real.cos (φ + Real.pi * (2 * (2 * j₀ + p) + 1) / n - (l : ℝ) * (4 * Real.pi / (n : ℝ))),
        Real.sin (φ + Real.pi * (2 * (2 * j₀ + p) + 1) / n - (l : ℝ) * (4 * Real.pi / (n : ℝ)))] := by
  have hn2 : n / 2 = m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((2 * (j₀ + (m - 1) * l) + p : ℕ) : ℝ) = 2 * (j₀ + ((m : ℝ) - 1) * l) + p := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]; push_cast; ring
  have e : φ + Real.pi * (2 * ((2 * (j₀ + (m - 1) * l) + p : ℕ) : ℝ) + 1) / n =
      φ + Real.pi * (2 * (2 * j₀ + p) + 1) / n - (l : ℝ) * (4 * Real.pi / (n : ℝ)) +
        (l : ℝ) * (2 * Real.pi) := by
    rw [hcast, hn]; push_cast; field_simp; ring
  rw [hn2, polyEdgesNormal, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- If `x ≠ c` and the projection of `x - c` onto the direction at angle `β` is positive, then the lifted angle `dssLift c x β` differs from the principal angle `argAt c x` by an integer multiple of `2 * Real.pi`. -/
private theorem bas_lift_arg {c x : P} {β : ℝ} (hx : x ≠ c)
    (hp : 0 < (x.ofLp 0 - c.ofLp 0) * Real.cos β + (x.ofLp 1 - c.ofLp 1) * Real.sin β) :
    ∃ m : ℤ, dssLift c x β = argAt c x + m * (2 * Real.pi) := by
  obtain ⟨r, hr, h0, h1, -, -⟩ := dss_lift hp
  let z : ℂ := ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩
  have hz : z ≠ 0 := ft_cplx_ne hx
  have harg0 : x.ofLp 0 - c.ofLp 0 = ‖z‖ * Real.cos (argAt c x) := by
    change z.re = ‖z‖ * Real.cos (Complex.arg z)
    rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have harg1 : x.ofLp 1 - c.ofLp 1 = ‖z‖ * Real.sin (argAt c x) := by
    change z.im = ‖z‖ * Real.sin (Complex.arg z)
    rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  simpa using dss_rot (δ := 0) (norm_pos_iff.2 hz) hr harg0 harg1 h0 h1
    (by simp) (by simp)

/-- If `x` and `y` are distinct from `c` and their projections onto the directions at angles `β` and `γ` respectively are positive, then `cw c x y` is the reduction of `dssLift c x β - dssLift c y γ` into `[0, 2 * Real.pi)` by `toIcoMod Real.two_pi_pos 0`. -/
private theorem bas_cw_lifts {c x y : P} {β γ : ℝ} (hx : x ≠ c) (hy : y ≠ c)
    (hxp : 0 < (x.ofLp 0 - c.ofLp 0) * Real.cos β + (x.ofLp 1 - c.ofLp 1) * Real.sin β)
    (hyp : 0 < (y.ofLp 0 - c.ofLp 0) * Real.cos γ + (y.ofLp 1 - c.ofLp 1) * Real.sin γ) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (dssLift c x β - dssLift c y γ) := by
  obtain ⟨k, hk⟩ := bas_lift_arg hx hxp
  obtain ⟨l, hl⟩ := bas_lift_arg hy hyp
  rw [hk, hl, show argAt c x + (k : ℝ) * (2 * Real.pi) -
      (argAt c y + (l : ℝ) * (2 * Real.pi)) =
      (argAt c x - argAt c y) + (k - l : ℤ) • (2 * Real.pi) by
    simp only [zsmul_eq_mul, Int.cast_sub]; ring, toIcoMod_add_zsmul]
  rfl

/-- For a nonnegative half-width `w`, the width of the `arctan` graph over the symmetric interval `[r - w, r + w]` is at most the width `2 * Real.arctan w` over `[-w, w]`: `Real.arctan (r + w) - Real.arctan (r - w) ≤ 2 * Real.arctan w`. -/
private theorem bas_arctan_width (r : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Real.arctan (r + w) - Real.arctan (r - w) ≤ 2 * Real.arctan w := by
  let f : ℝ → ℝ := fun t => Real.arctan (t + w) - Real.arctan (t - w)
  have hd (t : ℝ) : HasDerivAt f (1 / (1 + (t + w)^2) - 1 / (1 + (t - w)^2)) t := by
    simpa [f, Pi.sub_def] using (((hasDerivAt_id t).add_const w).arctan.sub
      ((hasDerivAt_id t).sub_const w).arctan)
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hm : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv, sub_nonpos]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg ht' hw])
  have heven : f (-r) = f r := by
    dsimp [f]
    rw [show -r + w = -(r - w) by ring, show -r - w = -(r + w) by ring,
      Real.arctan_neg, Real.arctan_neg]
    ring
  have h0 : f 0 = 2 * Real.arctan w := by simp [f, Real.arctan_neg]; ring
  change f r ≤ 2 * Real.arctan w
  rw [← h0]
  rcases le_or_gt 0 r with h | h
  · exact hm (by simp) h h
  · rw [← heven]
    exact hm (by simp) (by simpa using h.le) (by linarith)

/-- For `n ≥ 6`, `ρ > 0`, and points `x` and `y` distinct from `c` lying on the same supporting edge `supEdge o ρ φ n K` (`hxe`, `hye`), if `c` is not strictly outside that edge (`hc`: its inner product with the edge normal is at most `0`) and `cw c x y < Real.pi` (`hsmall`), then the clockwise angle `cw c x y` seen from `c` is at most one edge sector `2 * Real.pi / n`. -/
private theorem bas_edge_width {c o x y : P} {ρ φ : ℝ} {n K : ℕ} (hn : 6 ≤ n)
    (hρ : 0 < ρ) (hx : x ≠ c) (hy : y ≠ c)
    (hxe : x ∈ supEdge o ρ φ n K) (hye : y ∈ supEdge o ρ φ n K)
    (hc : inner ℝ (c - o) (polyEdgesNormal φ n K) ≤ 0)
    (hsmall : cw c x y < Real.pi) :
    cw c x y ≤ 2 * Real.pi / n := by
  let β := φ + Real.pi * (2 * (K : ℝ) + 1) / n
  let θ := Real.pi / (n : ℝ)
  let X := fun p : P => (p.ofLp 0 - c.ofLp 0) * Real.cos β + (p.ofLp 1 - c.ofLp 1) * Real.sin β
  let Y := fun p : P => -(p.ofLp 0 - c.ofLp 0) * Real.sin β + (p.ofLp 1 - c.ofLp 1) * Real.cos β
  let D := ρ * Real.cos θ - inner ℝ (c - o) (polyEdgesNormal φ n K)
  let w := ρ * Real.sin θ
  let m := Y o
  have hθp : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθt : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < n) two_pos]
    nlinarith [Real.pi_pos, show (6 : ℝ) ≤ n by exact_mod_cast hn]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθt⟩
  have hw : 0 ≤ w := mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi hθp.le (by linarith [Real.pi_pos]))
  have hD : ρ * Real.cos θ ≤ D := by dsimp [D]; linarith
  have hDp : 0 < D := (mul_pos hρ hcos).trans_le hD
  have hnorm : ∀ z : P, X z =
      inner ℝ (z - o) (polyEdgesNormal φ n K) - inner ℝ (c - o) (polyEdgesNormal φ n K) := by
    intro z
    simp only [X, β, ucf_inner_coords, polyEdgesNormal, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hXx : X x = D := by rw [hnorm, supUnique_sv_eq o ρ φ n K hxe]
  have hXy : X y = D := by rw [hnorm, supUnique_sv_eq o ρ φ n K hye]
  have hYl : Y (polyVertex o ρ φ n K) = m - w := by
    have hfreq : φ + 2 * Real.pi * (K : ℝ) / n = β - θ := by dsimp [β, θ]; ring
    simp only [Y, m, w, dss_pv0, dss_pv1, hfreq, Real.cos_sub, Real.sin_sub]
    linear_combination (-ρ * Real.sin θ) * Real.sin_sq_add_cos_sq β
  have hYr : Y (polyVertex o ρ φ n (K + 1)) = m + w := by
    have hfreq : φ + 2 * Real.pi * ((K + 1 : ℕ) : ℝ) / n = β + θ := by
      dsimp [β, θ]
      push_cast
      ring
    simp only [Y, m, w, dss_pv0, dss_pv1, hfreq, Real.cos_add, Real.sin_add]
    linear_combination (ρ * Real.sin θ) * Real.sin_sq_add_cos_sq β
  have hY {z} (hz : z ∈ supEdge o ρ φ n K) : m - w ≤ Y z ∧ Y z ≤ m + w := by
    obtain ⟨t, ht0, ht1, htX, htY⟩ := dss_seg hz
    have he : Y z = (1-t) * Y (polyVertex o ρ φ n K) + t * Y (polyVertex o ρ φ n (K+1)) := by
      simp only [Y, htX, htY]
      ring
    rw [he, hYl, hYr]
    constructor <;> nlinarith [mul_nonneg ht0 hw, mul_nonneg (sub_nonneg.mpr ht1) hw]
  have hL : ∀ z, X z = D → dssLift c z β = β + Real.arctan (Y z / D) := by
    intro z hz
    unfold dssLift dssArg
    change β + Real.arctan (Y z / X z) = _
    rw [hz]
  have hxpos : 0 < X x := hXx ▸ hDp
  have hypos : 0 < X y := hXy ▸ hDp
  have hcw := bas_cw_lifts hx hy hxpos hypos
  rw [hL x hXx, hL y hXy] at hcw
  let A := Real.arctan (Y x / D)
  let B := Real.arctan (Y y / D)
  have hA := Real.arctan_mem_Ioo (Y x / D)
  have hB := Real.arctan_mem_Ioo (Y y / D)
  change cw c x y = toIcoMod Real.two_pi_pos 0 (β + A - (β + B)) at hcw
  rw [show β + A - (β + B) = A - B by ring] at hcw
  have hd : 0 ≤ A - B := by
    by_contra! hneg
    rw [fc_tm_neg (by linarith [hA.1, hB.2, Real.pi_pos]) hneg] at hcw
    linarith [hA.1, hB.2]
  rw [fc_tm_nonneg hd (by linarith [hA.2, hB.1, Real.pi_pos])] at hcw
  have hxu : A ≤ Real.arctan (m / D + w / D) := by
    apply Real.arctan_mono
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hY hxe).2 hDp.le
  have hyl : Real.arctan (m / D - w / D) ≤ B := by
    apply Real.arctan_mono
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hY hye).1 hDp.le
  have hθ : Real.arctan (w / D) ≤ θ := by
    rw [← Real.arctan_tan (by linarith [Real.pi_pos]) hθt]
    apply Real.arctan_mono
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos, div_mul_eq_mul_div, div_le_iff₀ hDp]
    dsimp [w]
    nlinarith [mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθp.le (by linarith [Real.pi_pos]))
      (sub_nonneg.mpr hD)]
  have hwidth := bas_arctan_width (m / D) (div_nonneg hw hDp.le)
  rw [hcw, show (2 * Real.pi / (n : ℝ)) = 2 * θ by dsimp [θ]; ring]
  linarith

theorem bas_nbr {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) (hB : IsBiangular T) {o : P} {ρ φ : ℝ} {p : ℕ}
    (hsup : IsMarkedSupporting T o ρ φ p)
    (hin : ∀ k : ℕ, inner ℝ (center T - o) (polyEdgesNormal φ T.card k) <
      ρ * Real.cos (Real.pi / T.card))
    {x : P} (hx : x ∈ T) {q j₀ : ℕ} (hq : q < 2)
    (hpair : ∀ l : ℕ, ∀ k < 2,
      cwSeq T x (2 * l + q + k) ∈ supEdge o ρ φ T.card (2 * (j₀ + (T.card / 2 - 1) * l) + p))
    {a b : ℝ} (hab : a ≠ b)
    (halt : ∀ l : ℕ, cw (center T) (cwSeq T x (2 * l + q)) (cwSeq T x (2 * l + q + 1)) = a ∧
      cw (center T) (cwSeq T x (2 * l + q + 1)) (cwSeq T x (2 * l + q + 2)) = b) :
    a < b := by
  obtain ⟨m, hm⟩ := hsup.2.1
  have hn : T.card = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnR : (T.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn
  let ψ := φ + Real.pi * (2 * (2 * j₀ + p) + 1) / T.card
  let E : ℕ → ℕ := fun l => 2 * (j₀ + (T.card / 2 - 1) * l) + p
  let f : ℕ → ℝ := fun l => inner ℝ (center T - o) (polyEdgesNormal φ T.card (E l))
  have hN (l : ℕ) : polyEdgesNormal φ T.card (E l) =
      !₂[Real.cos (ψ - 2 * Real.pi * (l : ℝ) / m), Real.sin (ψ - 2 * Real.pi * (l : ℝ) / m)] := by
    dsimp only [E]
    rw [bas_normal φ hn hm0 j₀ p l]
    have ha : ψ - (l : ℝ) * (4 * Real.pi / T.card) = ψ - 2 * Real.pi * (l : ℝ) / m := by
      rw [hnR]
      field_simp
      <;> ring
    rw [← ha]
  obtain ⟨hsC, hsS⟩ := acc_sum_cos_sin (-ψ) (by omega : 1 < m)
  have hf (l : ℕ) : f l =
      (center T - o).ofLp 0 * Real.cos (-ψ + 2 * Real.pi * l / m) -
      (center T - o).ofLp 1 * Real.sin (-ψ + 2 * Real.pi * l / m) := by
    dsimp only [f]
    rw [hN l, ucf_inner_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ψ - 2 * Real.pi * (l : ℝ) / m = -(-ψ + 2 * Real.pi * l / m) by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  have hsum : ∑ l ∈ Finset.range m, f l = 0 := by
    simp_rw [hf]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsC, hsS]
    ring
  obtain ⟨l, hl, hfl⟩ : ∃ l ∈ Finset.range m, f l ≤ 0 := by
    by_contra! hh
    have hp := Finset.sum_pos (fun l hl => hh l hl) (Finset.nonempty_range_iff.2 hm0.ne')
    linarith
  let z := cwSeq T x q
  have hz : z ∈ T := fc_seq_mem hx q
  let w : ℕ → ℝ := fun i => cw (center T) (cwSeq T z i) (cwSeq T z (i + 1))
  have heven (i : ℕ) : w (2 * i) = a := by
    simpa only [w, z, ucf_seq_add, show 2 * i + 1 + q = 2 * i + q + 1 by omega] using (halt i).1
  have hodd (i : ℕ) : w (2 * i + 1) = b := by
    simpa only [w, z, ucf_seq_add, show 2 * i + 1 + q = 2 * i + q + 1 by omega,
      show 2 * i + 1 + 1 + q = 2 * i + q + 2 by omega] using (halt i).2
  have hform (i : ℕ) (_hi : i < T.card) : w i = if i % 2 = 0 then a else b := by
    split
    · rename_i hi
      rw [show i = 2 * (i / 2) by omega, heven]
    · rename_i hi
      rw [show i = 2 * (i / 2) + 1 by omega, hodd]
  have htotal : (m : ℝ) * (a + b) = 2 * Real.pi := by
    have ha := bce_pair_sum hform m hn.ge
    have hb' : ∑ i ∈ Finset.range T.card, w i = 2 * Real.pi := eqc_sum hC hz (by omega)
    rwa [← hn, hb', eq_comm] at ha
  let u := cwSeq T x (2 * l + q)
  let v := cwSeq T x (2 * l + q + 1)
  have hu : u ∈ T := fc_seq_mem hx _
  have hv : v ∈ T := fc_seq_mem hx _
  have hne : (T.erase u).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hu]; omega)
  have hlt := bas_tss_gap_lt_pi hC hH hu hne
  change cw (center T) (cwSeq T x (2 * l + q)) (cwNext T (cwSeq T x (2 * l + q))) < Real.pi at hlt
  rw [← fc_seq_succ] at hlt
  have hu' : u ≠ center T := fun h => hc (h ▸ hu)
  have hv' : v ≠ center T := fun h => hc (h ▸ hv)
  have huE : u ∈ supEdge o ρ φ T.card (E l) := by simpa only [u, E, Nat.add_zero] using hpair l 0 (by omega)
  have hvE : v ∈ supEdge o ρ φ T.card (E l) := hpair l 1 (by omega)
  have hwid := bas_edge_width h6 hsup.1 hu' hv' huE hvE hfl hlt
  change cw (center T) (cwSeq T x (2 * l + q)) (cwSeq T x (2 * l + q + 1)) ≤
    2 * Real.pi / T.card at hwid
  rw [(halt l).1] at hwid
  have h2 : (m : ℝ) * (2 * Real.pi / (T.card : ℝ)) = Real.pi := by
    rw [hnR]
    field_simp
  have ha' := mul_le_mul_of_nonneg_left hwid hmR.le
  rw [h2] at ha'
  apply lt_of_le_of_ne _ hab
  apply le_of_mul_le_mul_left _ hmR
  nlinarith

/-- Lemmas 5.2.7 and 5.2.15: read clockwise from `x`, the companions of a Biangular Pre-regular set
are the consecutive pairs `z(2l+q), z(2l+q+1)`; pair `l` lies on the line of a marked edge with
outward unit normal at angle `ψ - l·4π/n` and distance `h` from the polygon centre `o`; the centre
of `SED` is strictly inside every such line; and the gap inside a pair (neighbours) is smaller
than the gap to the next pair (quasi-neighbours). -/
theorem bas_pairs {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) (hB : IsBiangular T) (hpre : IsPreRegular T) {x : P} (hx : x ∈ T) :
    ∃ (o : P) (h ψ : ℝ) (q : ℕ), q < 2 ∧
      (∀ l : ℕ, inner ℝ (!₂[Real.cos (ψ - (l : ℝ) * (4 * Real.pi / (T.card : ℝ))),
        Real.sin (ψ - (l : ℝ) * (4 * Real.pi / (T.card : ℝ)))]) (center T - o) < h) ∧
      (∀ l : ℕ, ∀ k < 2, inner ℝ (!₂[Real.cos (ψ - (l : ℝ) * (4 * Real.pi / (T.card : ℝ))),
        Real.sin (ψ - (l : ℝ) * (4 * Real.pi / (T.card : ℝ)))]) (cwSeq T x (2 * l + q + k) - o) = h) ∧
      (∀ l : ℕ, cw (center T) (cwSeq T x (2 * l + q)) (cwSeq T x (2 * l + q + 1)) <
        cw (center T) (cwSeq T x (2 * l + q + 1)) (cwSeq T x (2 * l + q + 2))) := by
  obtain ⟨-, o, ρ, φ, p, hsup⟩ := hpre
  obtain ⟨m, hm⟩ := hsup.2.1
  have hn : T.card = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hin := bas_inside h6 hC hc hH hsup
  obtain ⟨q, j₀, hq, hpair⟩ := bas_order h6 hC hc hH hsup hin hx
  obtain ⟨a, b, hab, halt⟩ := bas_alt h6 hC hc hH hB hx
  have hN := bas_normal φ hn hm0 j₀ p
  refine ⟨o, ρ * Real.cos (Real.pi / T.card),
    φ + Real.pi * (2 * (2 * j₀ + p) + 1) / T.card, q, hq, ?_, ?_, ?_⟩
  · intro l
    rw [← hN l, real_inner_comm]
    exact hin _
  · intro l k hk
    rw [← hN l, real_inner_comm]
    exact bas_val (hpair l k hk)
  · have key : ∀ a' b' : ℝ, a' ≠ b' →
        (∀ l : ℕ, cw (center T) (cwSeq T x (2 * l + q)) (cwSeq T x (2 * l + q + 1)) = a' ∧
          cw (center T) (cwSeq T x (2 * l + q + 1)) (cwSeq T x (2 * l + q + 2)) = b') →
        ∀ l : ℕ, cw (center T) (cwSeq T x (2 * l + q)) (cwSeq T x (2 * l + q + 1)) <
          cw (center T) (cwSeq T x (2 * l + q + 1)) (cwSeq T x (2 * l + q + 2)) := by
      intro a' b' hne h l
      rw [(h l).1, (h l).2]
      exact bas_nbr h6 hC hc hH hB hsup hin hx hq hpair hne h
    interval_cases q
    · exact key a b hab (fun l => by simpa using halt l)
    · refine key b a hab.symm fun l => ⟨by simpa using (halt l).2, ?_⟩
      have h1 := (halt (l + 1)).1
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, show 2 * l + 1 + 1 + 1 = 2 * l + 1 + 2 by ring]
        at h1
      exact h1

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
