module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoArgPolar
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsuoAccIso
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAccPolyCw

@[expose] public section

/-!
# Concordance classes and the satisfied points of a configuration on its SEC

Source: [Flocchini2017Uniform] (arXiv version), concordance p. 22, targets and pools pp. 25–26,
Obs. 4.1.15 p. 26, Lemma 5.3.11 pp. 66–68. Subtask #989 of #984.

Concordance is read through the clockwise rank residue `accRes S b z = n·cw(b, z) − 2π·L(z)`,
where `L(z)` counts the points of `S` whose clockwise angle from the base `b` is at most that of
`z`: two points of a set on its SEC are concordant (in either reading of `Concordant`) iff their
residues agree (`acc_concordant_iff`), so concordance is an equivalence. For a Valid set on its
SEC with no axis, `S` is not Ready (`acc_not_ready`), `primeSet S = S` and only the `pool1`
disjunct of `IsTargetMap` applies. A target map exists (`acc_exists_target`): the order
isomorphism sending the `i`-th point clockwise from a point `x₀` of the chosen class to the
`i`-th vertex clockwise from `x₀` of the regular `n`-gon through `x₀` fixes the chosen class.
The centre of the regular `n`-gon's SED is its centre (`acc_poly_center`, by the vanishing sum
of the `n`-th roots of unity), and any two of its vertices are concordant (`acc_poly_conc`); so
for every target map the fixed points of the order isomorphism are pairwise concordant
(`mlg_concordant`), contain the chosen heaviest class and hence have `maxConc S` elements.

| Source | Lean name | Status |
| --- | --- | --- |
| Def. of concordance p. 22, Obs. 4.1.15 p. 26 | `concordant_refl`, `concordant_trans` | PROVED |
| Target definition pp. 25–26, Lemma 5.3.11 pp. 67–68 | `satisfied_card_eq_maxConc` | PROVED |
| §4.1 target map existence (Valid, on SEC, no axis) | `acc_exists_target` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The largest size of a concordance class of `S` (`0` for the empty set). -/
noncomputable def maxConc (S : Finset P) : ℕ := S.sup fun x => (concordanceClass S x).card

/-! ## Clockwise rank residue -/

/-- Clockwise angles from `b` around `c` determine the clockwise angle from `x` to `w`.
Either `cw c b x ≤ cw c b w`, in which case `cw c x w` is the plain difference
`cw c b w - cw c b x`, or `cw c b w < cw c b x`, in which case the angle wraps
once around the circle and `cw c x w = cw c b w - cw c b x + 2 * Real.pi`.
No hypothesis on `b`, `x` or `w` is needed: `cw` always takes values in `[0, 2 * Real.pi)`. -/
theorem acc_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := ucf_cw_cases c b x w

/-- Counting the points of `S` in the clockwise sectors from `x` and from `b` around
`center S`. Under `hC : ¬ IsCoRadial S` (no two points of `S` are co-radial), with `x ∈ S`
and `y ∈ S` (`_hy` is recorded but not used in the statement's proof obligation beyond
membership), one of two cases holds, according as `cw (center S) b x ≤ cw (center S) b y`
or `cw (center S) b y < cw (center S) b x`: in the first, `cw (center S) x y` is the plain
difference `cw (center S) b y - cw (center S) b x` and the count from `x` plus the count
from `b` up to `x` equals the count from `b` up to `y` plus `1`; in the second,
`cw (center S) x y` gains a term `2 * Real.pi` and the same count identity gains `S.card`.
Each count is a filter cardinality, e.g. `(S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card`
counts the points of `S` whose clockwise angle from `b` is at most that of `x`. -/
theorem acc_count {S : Finset P} (hC : ¬ IsCoRadial S) (b : P) {x y : P} (hx : x ∈ S)
    (_hy : y ∈ S) :
    (cw (center S) x y = cw (center S) b y - cw (center S) b x ∧
      (S.filter fun w => cw (center S) x w ≤ cw (center S) x y).card +
        (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card =
        (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card + 1) ∨
    (cw (center S) x y = cw (center S) b y - cw (center S) b x + 2 * Real.pi ∧
      (S.filter fun w => cw (center S) x w ≤ cw (center S) x y).card +
        (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card =
        (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card + 1 + S.card) := by
  have hLx : (S.filter fun w => cw (center S) b w ≤ cw (center S) b x) =
      insert x (S.filter fun w => cw (center S) b w < cw (center S) b x) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, h⟩
      rcases h.lt_or_eq with h' | h'
      · exact Or.inr ⟨hw, h'⟩
      · exact Or.inl (fc_theta_inj hC hw hx h')
    · rintro (rfl | ⟨hw, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hw, h.le⟩
  have hxn : x ∉ S.filter fun w => cw (center S) b w < cw (center S) b x := by simp
  rw [hLx, Finset.card_insert_of_notMem hxn]
  obtain ⟨hby0, hby1⟩ := fc_cw_mem (center S) b y
  rcases acc_cw_cases (center S) b x y with ⟨hle, hxy⟩ | ⟨hlt, hxy⟩
  · left
    refine ⟨hxy, ?_⟩
    have hU : (S.filter fun w => cw (center S) b w ≤ cw (center S) b y) =
        (S.filter fun w => cw (center S) b w < cw (center S) b x) ∪
          (S.filter fun w => cw (center S) x w ≤ cw (center S) x y) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hw, h⟩
        rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hw, by rw [h2, hxy]; linarith⟩
        · exact Or.inl ⟨hw, h1⟩
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · exact ⟨hw, by linarith⟩
        · refine ⟨hw, ?_⟩
          rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2, hxy] at h; linarith
          · linarith
    have hD : Disjoint (S.filter fun w => cw (center S) b w < cw (center S) b x)
        (S.filter fun w => cw (center S) x w ≤ cw (center S) x y) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      obtain ⟨hbw0, hbw1⟩ := fc_cw_mem (center S) b w
      rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith [hw1.2]
      · have h3 := hw2.2
        rw [h2, hxy] at h3
        linarith
    rw [hU, Finset.card_union_of_disjoint hD]
    omega
  · right
    refine ⟨hxy, ?_⟩
    have hU : (S.filter fun w => cw (center S) x w ≤ cw (center S) x y) =
        (S.filter fun w => cw (center S) b x ≤ cw (center S) b w) ∪
          (S.filter fun w => cw (center S) b w ≤ cw (center S) b y) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      obtain ⟨hbw0, hbw1⟩ := fc_cw_mem (center S) b w
      constructor
      · rintro ⟨hw, h⟩
        rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hw, h1⟩
        · rw [h2, hxy] at h
          exact Or.inr ⟨hw, by linarith⟩
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · refine ⟨hw, ?_⟩
          rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, hxy] <;>
            linarith
        · refine ⟨hw, ?_⟩
          rcases acc_cw_cases (center S) b x w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, hxy] <;>
            linarith
    have hD : Disjoint (S.filter fun w => cw (center S) b x ≤ cw (center S) b w)
        (S.filter fun w => cw (center S) b w ≤ cw (center S) b y) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      linarith [hw1.2, hw2.2]
    have hP : (S.filter fun w => cw (center S) b w < cw (center S) b x) ∪
        (S.filter fun w => cw (center S) b x ≤ cw (center S) b w) = S := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
      · intro hw
        rcases lt_or_ge (cw (center S) b w) (cw (center S) b x) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    have hD' : Disjoint (S.filter fun w => cw (center S) b w < cw (center S) b x)
        (S.filter fun w => cw (center S) b x ≤ cw (center S) b w) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      linarith [hw1.2, hw2.2]
    have hn := Finset.card_union_of_disjoint hD'
    rw [hP] at hn
    rw [hU, Finset.card_union_of_disjoint hD]
    omega

/-- The clockwise rank residue (scaled by `2π`) of `z` in `S`, from the base point `b`. -/
noncomputable def accRes (S : Finset P) (b z : P) : ℝ :=
  S.card * cw (center S) b z -
    2 * Real.pi * (S.filter fun w => cw (center S) b w ≤ cw (center S) b z).card

/-- If `x` and `y` in `S` are concordant in the first reading, they have the same
clockwise rank residue from any base `b`. Under `hC : ¬ IsCoRadial S`, `hx : x ∈ S` and
`hy : y ∈ S`, the hypotheses `h1 : cw (center S) x y = 2 * k * Real.pi / S.card` and
`h2 : (S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card = k + 1` (the sector
from `x` to `y` holds `k + 1` points) give `accRes S b x = accRes S b y`, where
`accRes S b z = S.card * cw (center S) b z - 2 * Real.pi * (S.filter fun w => cw (center S) b w ≤ cw (center S) b z).card`. -/
theorem acc_res_of {S : Finset P} (hC : ¬ IsCoRadial S) (b : P) {x y : P} (hx : x ∈ S)
    (hy : y ∈ S) {k : ℕ} (h1 : cw (center S) x y = 2 * k * Real.pi / S.card)
    (h2 : (S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card = k + 1) :
    accRes S b x = accRes S b y := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  have hm : (S.card : ℝ) * cw (center S) x y = 2 * k * Real.pi := by
    rw [h1]; field_simp
  unfold accRes
  rcases acc_count hC b hx hy with ⟨he, hc⟩ | ⟨he, hc⟩
  · rw [h2] at hc
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card = Lx at hc ⊢
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card = Ly at hc ⊢
    have hcR : (k : ℝ) + Lx = Ly := by exact_mod_cast (show k + Lx = Ly by omega)
    linear_combination (-1 : ℝ) * hm + (S.card : ℝ) * he - 2 * Real.pi * hcR
  · rw [h2] at hc
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card = Lx at hc ⊢
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card = Ly at hc ⊢
    have hcR : (k : ℝ) + Lx = Ly + S.card := by
      exact_mod_cast (show k + Lx = Ly + S.card by omega)
    linear_combination (-1 : ℝ) * hm + (S.card : ℝ) * he - 2 * Real.pi * hcR

/-- The converse of `acc_res_of`: equal clockwise rank residues give a concordance witness.
Under `hC : ¬ IsCoRadial S`, `hx : x ∈ S`, `hy : y ∈ S` and `h : accRes S b x = accRes S b y`
for the base `b`, there exists `k : ℕ` with `cw (center S) x y = 2 * k * Real.pi / S.card`
and `(S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card = k + 1`, i.e. `x` and
`y` satisfy the first reading of `Concordant S x y`. -/
theorem acc_of_res {S : Finset P} (hC : ¬ IsCoRadial S) (b : P) {x y : P} (hx : x ∈ S)
    (hy : y ∈ S) (h : accRes S b x = accRes S b y) :
    ∃ k : ℕ, cw (center S) x y = 2 * k * Real.pi / S.card ∧
      (S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card = k + 1 := by
  have hpos : 0 < (S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card :=
    Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, le_rfl⟩⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨k, ?_, hk⟩
  have hn : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  rw [eq_div_iff hn.ne']
  unfold accRes at h
  rcases acc_count hC b hx hy with ⟨he, hc⟩ | ⟨he, hc⟩
  · rw [hk] at hc
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card = Lx at hc h
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card = Ly at hc h
    have hcR : (k : ℝ) + Lx = Ly := by exact_mod_cast (show k + Lx = Ly by omega)
    linear_combination (S.card : ℝ) * he - h - 2 * Real.pi * hcR
  · rw [hk] at hc
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b x).card = Lx at hc h
    generalize (S.filter fun w => cw (center S) b w ≤ cw (center S) b y).card = Ly at hc h
    have hcR : (k : ℝ) + Lx = Ly + S.card := by
      exact_mod_cast (show k + Lx = Ly + S.card by omega)
    linear_combination (S.card : ℝ) * he - h - 2 * Real.pi * hcR

/-- Concordance on a set without co-radial points is equality of the clockwise rank residue. -/
theorem acc_concordant_iff {S : Finset P} (hC : ¬ IsCoRadial S) (b : P) {x y : P} (hx : x ∈ S)
    (hy : y ∈ S) : Concordant S x y ↔ accRes S b x = accRes S b y := by
  constructor
  · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact acc_res_of hC b hx hy h1 h2
    · exact (acc_res_of hC b hy hx h1 h2).symm
  · intro h
    obtain ⟨k, h1, h2⟩ := acc_of_res hC b hx hy h
    exact ⟨k, Or.inl ⟨h1, h2⟩⟩

/-- Concordance is reflexive when every point of `S` lies on the smallest enclosing circle:
`hS : ∀ x ∈ S, OnSEC S x` (each `x ∈ S` has `dist x (center S) = radius S`) implies
`¬ IsCoRadial S`, so `x ∈ S` is concordant with itself via `acc_concordant_iff`. -/
theorem concordant_refl {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) {x : P} (hx : x ∈ S) :
    Concordant S x x := by
  exact (acc_concordant_iff (fc_noCoRad_onSEC hS) x hx hx).2 rfl

/-- Concordance is transitive when every point of `S` lies on the smallest enclosing circle:
`hS : ∀ x ∈ S, OnSEC S x` gives `¬ IsCoRadial S`, so for `x y z ∈ S`, `Concordant S x y`
and `Concordant S y z` (each read as equality of `accRes S x ·`) imply `Concordant S x z`. -/
theorem concordant_trans {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) {x y z : P}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : Concordant S x y) (hyz : Concordant S y z) :
    Concordant S x z := by
  have hC := fc_noCoRad_onSEC hS
  exact (acc_concordant_iff hC x hx hz).2
    (((acc_concordant_iff hC x hx hy).1 hxy).trans ((acc_concordant_iff hC x hy hz).1 hyz))

/-! ## Regular polygons -/

/-- The argument of a polar point around its centre. For `hr : 0 < r`, the point
`c + !₂[r * Real.cos s, r * Real.sin s]` at distance `r` from `c` and polar angle `s`
has `argAt c · = toIocMod Real.two_pi_pos (-Real.pi) s`: `s` reduced modulo `2 * Real.pi`
into the interval `(-Real.pi, Real.pi]`. -/
theorem acc_arg_polar (c : P) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    argAt c (c + !₂[r * Real.cos s, r * Real.sin s]) =
      toIocMod Real.two_pi_pos (-Real.pi) s := ucf_arg_polar c hr s

/-- The clockwise angle between two polar points around `c`. For `hr : 0 < r`, the point
of polar angle `s` and the point of polar angle `t`, both at distance `r` from `c`, satisfy
`cw c (c + !₂[r * Real.cos s, r * Real.sin s]) (c + !₂[r * Real.cos t, r * Real.sin t])
= toIcoMod Real.two_pi_pos 0 (s - t)`: the difference `s - t` reduced modulo `2 * Real.pi`
into `[0, 2 * Real.pi)`. -/
theorem acc_cw_polar (c : P) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    cw c (c + !₂[r * Real.cos s, r * Real.sin s]) (c + !₂[r * Real.cos t, r * Real.sin t]) =
      toIcoMod Real.two_pi_pos 0 (s - t) := ucf_cw_polar c hr s t

/-- The clockwise angle between two vertices of the regular `n`-gon. For `hr : 0 < r`,
`cw c (polyVertex c r φ n a) (polyVertex c r φ n j)
= toIcoMod Real.two_pi_pos 0 (2 * Real.pi * a / n - 2 * Real.pi * j / n)`: the vertex
`polyVertex c r φ n i` has polar angle `φ + 2 * Real.pi * i / n`, so the phase `φ`
cancels in the difference, which is reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. -/
theorem acc_poly_cw (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) (n a j : ℕ) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n j) =
      toIcoMod Real.two_pi_pos 0 (2 * Real.pi * a / n - 2 * Real.pi * j / n) := ucf_poly_cw c hr φ n a j

/-- Stepping `m` places backwards around the regular `n`-gon. For `hr : 0 < r`, `hn : 0 < n`
and `hm : m < n`, the clockwise angle from the vertex `polyVertex c r φ n a` to the vertex
with index `(a + n - m) % n` (the `m`-th predecessor of `a` modulo `n`) is exactly
`2 * m * Real.pi / n`, with no wrap-around term: this is `acc_poly_cw` reduced using `hm`. -/
theorem acc_poly_w (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ) {m : ℕ}
    (hm : m < n) :
    cw c (polyVertex c r φ n a) (polyVertex c r φ n ((a + n - m) % n)) =
      2 * m * Real.pi / n := ucf_poly_w c hr φ hn a hm

/-- The map `m ↦ polyVertex c r φ n ((a + n - m) % n)` is injective on `Finset.range n`:
for `hr : 0 < r` and `hn : 0 < n`, two indices `m m' < n` giving the same vertex have
`cw c (polyVertex c r φ n a) · = 2 * m * Real.pi / n = 2 * m' * Real.pi / n` by `acc_poly_w`,
hence `m = m'`. -/
theorem acc_poly_inj (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ) :
    Set.InjOn (fun m => polyVertex c r φ n ((a + n - m) % n)) (Finset.range n : Set ℕ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro m hm m' hm' h
  have h' : polyVertex c r φ n ((a + n - m) % n) = polyVertex c r φ n ((a + n - m') % n) := h
  have hm1 := acc_poly_w c hr φ hn a (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  have hm2 := acc_poly_w c hr φ hn a (Finset.mem_range.1 (Finset.mem_coe.1 hm'))
  rw [h', hm2, div_left_inj' hnR.ne'] at hm1
  have h3 := mul_right_cancel₀ Real.pi_pos.ne' hm1
  have h4 : (m' : ℝ) = m := by linarith
  exact_mod_cast h4.symm

/-- Reindexing by `m ↦ (a + n - m) % n` permutes the vertices of the regular `n`-gon:
for `hr : 0 < r` and `hn : 0 < n`, the image of `Finset.range n` under
`fun m => polyVertex c r φ n ((a + n - m) % n)` equals the image under `polyVertex c r φ n`
itself, since every `(a + n - m) % n` lies in `range n` and the map is injective there
(`acc_poly_inj`). -/
theorem acc_poly_img (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ) :
    (Finset.range n).image (fun m => polyVertex c r φ n ((a + n - m) % n)) =
      (Finset.range n).image (polyVertex c r φ n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
  · rw [Finset.card_image_of_injOn (acc_poly_inj c hr φ hn a), Finset.card_range]
    exact Finset.card_image_le.trans (Finset.card_range n).le

theorem acc_poly_card (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) :
    ((Finset.range n).image (polyVertex c r φ n)).card = n := by
  rw [← acc_poly_img c hr φ hn 0, Finset.card_image_of_injOn (acc_poly_inj c hr φ hn 0),
    Finset.card_range]

theorem acc_poly_noCoRad (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsCoRadial ((Finset.range n).image (polyVertex c r φ n)) := by
  apply fc_noCoRad_onSEC
  intro t ht
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
  unfold OnSEC
  rw [(acc_poly_center c hr φ hn).1, (acc_poly_center c hr φ hn).2, dist_eq_norm]
  exact acc_poly_norm c hr.le φ n j

theorem acc_poly_card_le (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ)
    {k : ℕ} (hk : k < n) :
    (((Finset.range n).image (polyVertex c r φ n)).filter fun z =>
      cw c (polyVertex c r φ n a) z ≤ 2 * k * Real.pi / n).card = k + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← acc_poly_img c hr φ hn a, Finset.filter_image,
    Finset.card_image_of_injOn ((acc_poly_inj c hr φ hn a).mono
      (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  refine (congrArg Finset.card ?_).trans (Finset.card_range (k + 1))
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hm, h⟩
    rw [acc_poly_w c hr φ hn a hm, div_le_div_iff_of_pos_right hnR] at h
    have h3 : (m : ℝ) ≤ k := by nlinarith [Real.pi_pos]
    have h4 : m ≤ k := by exact_mod_cast h3
    omega
  · intro hm
    refine ⟨by omega, ?_⟩
    rw [acc_poly_w c hr φ hn a (by omega)]
    have h3 : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    gcongr

theorem acc_poly_card_lt (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ)
    {k : ℕ} (hk : k ≤ n) :
    (((Finset.range n).image (polyVertex c r φ n)).filter fun z =>
      cw c (polyVertex c r φ n a) z < 2 * k * Real.pi / n).card = k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← acc_poly_img c hr φ hn a, Finset.filter_image,
    Finset.card_image_of_injOn ((acc_poly_inj c hr φ hn a).mono
      (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  refine (congrArg Finset.card ?_).trans (Finset.card_range k)
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hm, h⟩
    rw [acc_poly_w c hr φ hn a hm, div_lt_div_iff_of_pos_right hnR] at h
    have h3 : (m : ℝ) < k := by nlinarith [Real.pi_pos]
    exact_mod_cast h3
  · intro hm
    refine ⟨by omega, ?_⟩
    rw [acc_poly_w c hr φ hn a (by omega)]
    have h3 : (m : ℝ) < k := by exact_mod_cast hm
    gcongr

/-- Any two vertices of a regular polygon are concordant. -/
theorem acc_poly_conc (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) {x y : P}
    (hx : x ∈ (Finset.range n).image (polyVertex c r φ n))
    (hy : y ∈ (Finset.range n).image (polyVertex c r φ n)) :
    Concordant ((Finset.range n).image (polyVertex c r φ n)) x y := by
  have hn0 : 0 < n := by omega
  have hc := (acc_poly_center c hr φ hn).1
  have hcard := acc_poly_card c hr φ hn0
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  rw [← acc_poly_img c hr φ hn0 a] at hy
  obtain ⟨k, hk, hky⟩ := Finset.mem_image.1 hy
  have hk' := Finset.mem_range.1 hk
  have hw := acc_poly_w c hr φ hn0 a hk'
  have hy' : polyVertex c r φ n ((a + n - k) % n) = y := hky
  rw [hy'] at hw
  unfold Concordant
  refine ⟨k, Or.inl ⟨?_, ?_⟩⟩
  · rw [hc, hcard, hw]
  · rw [hc, hw]
    exact acc_poly_card_le c hr φ hn0 a hk'

/-! ## Order isomorphisms by clockwise rank -/

theorem acc_seq_rank_eq {X : Finset P} (hC : ¬ IsCoRadial X) {x z : P} (hx : x ∈ X)
    (hz : z ∈ X) {i : ℕ}
    (h : (X.filter fun w => cw (center X) x w < cw (center X) x z).card = i) :
    cwSeq X x i = z := by
  obtain ⟨j, hj, rfl⟩ := mlg_seq_surj hC hx hz
  rw [fc_seq_rank hC hx j hj] at h
  subst h
  rfl

theorem acc_iso {A B : Finset P} (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) {x y : P} (hx : x ∈ A) (hy : y ∈ B) :
    IsOrderIso A B (fun z =>
      cwSeq B y ((A.filter fun w => cw (center A) x w < cw (center A) x z).card)) :=
  ucf_acc_iso hCA hCB hcard hx hy

theorem acc_not_ready {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) : ¬ IsReady S := by
  rintro ⟨-, R, ⟨f, -, rfl⟩, x, hx, hR⟩
  have hI : intPts S = ∅ := by
    unfold intPts
    exact Finset.filter_false_of_mem fun y hy => not_not.2 (hS y hy)
  rw [hI, Finset.image_empty] at hR hx
  have hmem : x ∈ analogyClass (extPts S ∪ ∅) x := Finset.mem_filter.2 ⟨hx, rfl⟩
  rw [← hR] at hmem
  exact Finset.notMem_empty x hmem

theorem acc_primeSet {S : Finset P} (hr : 0 < radius S) (hS : ∀ x ∈ S, OnSEC S x) :
    primeSet S = S := by
  unfold primeSet
  rw [ite_eq_right_of_eq_false _ _ (eq_false (acc_not_ready hS))]
  unfold footSet
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mlg_foot_self hr (hS y hy)]
    exact hy
  · intro hx
    exact ⟨x, hx, mlg_foot_self hr (hS x hx)⟩

theorem acc_pool1_sub (T : Finset P) : pool1 T ⊆ heaviestClasses T Finset.card := by
  unfold pool1
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact subset_rfl

theorem acc_pool1_nonempty {T : Finset P} (hT : T.Nonempty) : (pool1 T).Nonempty := by
  have hH : (heaviestClasses T Finset.card).Nonempty := by
    obtain ⟨D, hD, hmax⟩ :=
      Finset.exists_max_image (T.image (concordanceClass T)) Finset.card (hT.image _)
    refine ⟨D, ?_⟩
    unfold heaviestClasses
    exact Finset.mem_filter.2 ⟨hD, hmax⟩
  unfold pool1
  dsimp only
  split_ifs with h
  · exact h
  · exact hH

theorem acc_class_of_heavy {T C : Finset P} (h : C ∈ heaviestClasses T Finset.card) :
    (∃ w ∈ T, C = concordanceClass T w) ∧
      ∀ D ∈ T.image (concordanceClass T), D.card ≤ C.card := by
  unfold heaviestClasses at h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
  exact ⟨⟨w, hw, rfl⟩, h2⟩

theorem acc_chosen {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) (hne : S.Nonempty) :
    ∃ C, ChosenClass S (pool1 S) C := by
  have hC := fc_noCoRad_onSEC hS
  obtain ⟨C0, hC0⟩ := acc_pool1_nonempty hne
  obtain ⟨⟨w, hw, hC0w⟩, -⟩ := acc_class_of_heavy (acc_pool1_sub S hC0)
  have hwU : w ∈ (pool1 S).biUnion id := by
    refine Finset.mem_biUnion.2 ⟨C0, hC0, ?_⟩
    show w ∈ C0
    rw [hC0w]
    exact Finset.mem_filter.2 ⟨hw, (acc_concordant_iff hC w hw hw).2 rfl⟩
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image _ (mu S) ⟨w, hwU⟩
  obtain ⟨C, hC, hx0C⟩ := Finset.mem_biUnion.1 hx0
  exact ⟨C, hC, x0, hx0C, fun D hD y hy => hmin y (Finset.mem_biUnion.2 ⟨D, hD, hy⟩)⟩

theorem acc_le_card {S : Finset P} (hC : ¬ IsCoRadial S) {x z : P} (hz : z ∈ S) :
    (S.filter fun w => cw (center S) x w ≤ cw (center S) x z).card =
      (S.filter fun w => cw (center S) x w < cw (center S) x z).card + 1 := by
  have heq : (S.filter fun w => cw (center S) x w ≤ cw (center S) x z) =
      insert z (S.filter fun w => cw (center S) x w < cw (center S) x z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, h⟩
      rcases h.lt_or_eq with h' | h'
      · exact Or.inr ⟨hw, h'⟩
      · exact Or.inl (fc_theta_inj hC hw hz h')
    · rintro (rfl | ⟨hw, h⟩)
      · exact ⟨hz, le_rfl⟩
      · exact ⟨hw, h.le⟩
  rw [heq, Finset.card_insert_of_notMem (by simp)]

/-- A Valid set on its SEC without axes has a point-target correspondence. -/
theorem acc_exists_target {S : Finset P} (hv : IsValid S) (hS : ∀ x ∈ S, OnSEC S x)
    (ha : ¬ HasAxis S) : ∃ τ, IsTargetMap S τ := by
  have hr := ft_radius_pos hv
  have hn5 : 5 ≤ S.card := hv.1
  have hn0 : 0 < S.card := by omega
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast hn0
  have hC : ¬ IsCoRadial S := fc_noCoRad_onSEC hS
  have hR := acc_not_ready hS
  have hP := acc_primeSet hr hS
  obtain ⟨C, hCh⟩ := acc_chosen hS (Finset.card_pos.1 hn0)
  obtain ⟨x0, hx0C, -⟩ := hCh.2
  obtain ⟨⟨w, hwS, hCw⟩, -⟩ := acc_class_of_heavy (acc_pool1_sub S hCh.1)
  have hx0S : x0 ∈ S := by
    have h := hx0C
    rw [hCw] at h
    exact (Finset.mem_filter.1 h).1
  have hcon : ∀ z ∈ C, z ∈ S ∧ ∃ k : ℕ, cw (center S) x0 z = 2 * k * Real.pi / S.card ∧
      (S.filter fun y => cw (center S) x0 y ≤ cw (center S) x0 z).card = k + 1 := by
    intro z hz
    have hz' := hz
    have hx0' := hx0C
    rw [hCw] at hz' hx0'
    obtain ⟨hzS, hwz⟩ := Finset.mem_filter.1 hz'
    obtain ⟨-, hwx⟩ := Finset.mem_filter.1 hx0'
    refine ⟨hzS, acc_of_res hC x0 hx0S hzS ?_⟩
    rw [← (acc_concordant_iff hC x0 hwS hx0S).1 hwx, (acc_concordant_iff hC x0 hwS hzS).1 hwz]
  have harg : argAt (center S)
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0) =
      argAt (center S) x0 := by
    unfold polyVertex
    rw [acc_arg_polar _ hr]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [toIocMod_eq_self]
    constructor
    · exact Complex.neg_pi_lt_arg _
    · have := Complex.arg_le_pi
        (⟨(x0 - center S).ofLp 0, (x0 - center S).ofLp 1⟩ : ℂ)
      unfold argAt
      linarith
  have hV0 : polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0 = x0 := by
    apply mlg_eq_of_cw (c := center S) (p := x0)
    · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
      exact (hS x0 hx0S).symm
    · unfold cw
      rw [harg]
  have hx0T : x0 ∈ (Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) := by
    have h := Finset.mem_image_of_mem
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) (Finset.mem_range.2 hn0)
    rw [hV0] at h
    exact h
  have hcT := (acc_poly_center (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)).1
  have hcardT := acc_poly_card (center S) hr (argAt (center S) x0) hn0
  have hCT := acc_poly_noCoRad (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)
  have hiso := acc_iso hC hCT hcardT hx0S hx0T
  have hfix : ∀ z ∈ C, cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card) = z := by
    intro z hz
    obtain ⟨hzS, k, hk1, hk2⟩ := hcon z hz
    have hk : k < S.card := by
      have h := (fc_cw_mem (center S) x0 z).2
      rw [hk1, div_lt_iff₀ hnR] at h
      have h3 : (k : ℝ) < S.card := by nlinarith [Real.pi_pos]
      exact_mod_cast h3
    have hrank : (S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card = k := by
      rw [acc_le_card hC hzS] at hk2
      omega
    rw [hrank]
    have hw := acc_poly_w (center S) hr (argAt (center S) x0) hn0 0 hk
    rw [hV0] at hw
    have hWz : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) = z := by
      apply mlg_eq_of_cw (c := center S) (p := x0)
      · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
        exact (hS z hzS).symm
      · rw [hw, hk1]
    have hWT : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) ∈ (Finset.range S.card).image
          (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
    have hlt := acc_poly_card_lt (center S) hr (argAt (center S) x0) hn0 0 hk.le
    rw [hV0] at hlt
    rw [← hWz]
    apply acc_seq_rank_eq hCT hx0T hWT
    rw [hcT, hw]
    exact hlt
  refine ⟨fun z => cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card), id,
    argAt (center S) x0, fun z => cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card), ?_⟩
  dsimp only
  rw [hP]
  exact ⟨⟨Set.bijOn_id _, fun x _ => rfl⟩, fun x _ => rfl, hiso, fun x _ => rfl,
    Or.inl ⟨ha, hR, C, hCh, hfix⟩⟩

theorem satisfied_card_eq_maxConc {S : Finset P} (hv : IsValid S) (hS : ∀ x ∈ S, OnSEC S x)
    (ha : ¬ HasAxis S) : (S.filter (Satisfied S)).card = maxConc S := by
  have hr := ft_radius_pos hv
  have hn0 : 0 < S.card := by have := hv.1; omega
  have hn2 : 2 ≤ S.card := by have := hv.1; omega
  have hC : ¬ IsCoRadial S := fc_noCoRad_onSEC hS
  have hR := acc_not_ready hS
  have hP := acc_primeSet hr hS
  have hE : extPts S = S := Finset.filter_true_of_mem hS
  have hex : ∃ τ, IsTargetMap S τ := acc_exists_target hv hS ha
  have htarget : ∀ x, target S x = Classical.choose hex x := fun x => by
    unfold target
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨σ, φ, τ', hbody⟩ := Classical.choose_spec hex
  dsimp only at hbody
  rw [hP] at hbody
  obtain ⟨-, h2, h3, h4, h5⟩ := hbody
  obtain ⟨C, hCh, hCfix⟩ : ∃ C, ChosenClass S (pool1 S) C ∧ ∀ x ∈ C, τ' x = x := by
    rcases h5 with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hR
    · exact absurd h ha
    · exact absurd h ha
  have hsat : S.filter (Satisfied S) = S.filter (fun x => τ' x = x) := by
    apply Finset.filter_congr
    intro x hx
    unfold Satisfied
    rw [mlg_foot_self hr (hS x hx), htarget, h4 x hx, h2 x (by rw [hE]; exact hx)]
    exact eq_comm
  rw [hsat]
  obtain ⟨⟨w, hwS, hCw⟩, hCmax⟩ := acc_class_of_heavy (acc_pool1_sub S hCh.1)
  obtain ⟨x0, hx0C, -⟩ := hCh.2
  have hCS : C ⊆ S := by
    rw [hCw]
    exact Finset.filter_subset _ _
  have hx0S := hCS hx0C
  have hcT := (acc_poly_center (center S) hr φ hn2).1
  have hcardT := acc_poly_card (center S) hr φ hn0
  have hCT := acc_poly_noCoRad (center S) hr φ hn2
  have hFix : S.filter (fun x => τ' x = x) ⊆ concordanceClass S x0 := by
    intro x hx
    obtain ⟨hxS, hfx⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxS, ?_⟩
    have hx0T : x0 ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) := by
      have h := h3.1.mapsTo hx0S
      rw [hCfix x0 hx0C] at h
      exact h
    have hxT : x ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) := by
      have h := h3.1.mapsTo hxS
      rw [hfx] at h
      exact h
    exact (mlg_concordant h3 hcT hC hCT hcardT hx0S hxS (hCfix x0 hx0C) hfx).1
      (acc_poly_conc (center S) hr φ hn2 hx0T hxT)
  have hle1 := Finset.card_le_card hFix
  have hle2 : (concordanceClass S x0).card ≤ maxConc S :=
    Finset.le_sup (f := fun x => (concordanceClass S x).card) hx0S
  have hle3 : maxConc S ≤ C.card :=
    Finset.sup_le fun x hx => hCmax _ (Finset.mem_image_of_mem _ hx)
  have hle4 : C.card ≤ (S.filter fun x => τ' x = x).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨hCS hx, hCfix x hx⟩
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
