module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial completions with fewer than n/2 movers

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.13 and Lemma 5.2.14 p. 44, Lemma 5.2.23 p. 50. Subtask of #1120 (#1110, Thm 5.2.29).

Class-neutral: if fewer than half of the points move (and, for `n = 6`, at most one point moves or every two movers have the centre between them), the Pre-regular radial completions are determined by fixed points on three marked edges, so there are finitely many. The set in the conclusion is, verbatim, the body of `radialCompletions S M` of AsyncPreRegularCoverPeriodicFinite.lean (#1120); it is spelled out because that file imports this one. 

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 5.2.13, Lemma 5.2.14 (three edge lines fix the polygon) | `radial_completions_finite_of_small` | PROVED |
| Obs. 5.2.13 p. 44 (three edge lines fix the regular polygon), Lemma 5.2.14 p. 44 (a completion is fixed by four non-moving points on three marked edges) | `pfs_unique` | PROVED |
| counting: fewer than `n/2` movers leave a marked edge with two fixed points and two more edges with a fixed point | `pfs_pick`, `pfs_exists` | PROVED |
| Lemma 5.2.1 (Pre-regular sets have even size; odd `n` gives no completion) | in `radial_completions_finite_of_small` | PROVED |

Proof. A completion `T` has `|T| = n` and `n` even. Its `n/2` marked edges hold two points each and
are disjoint. Let `c_a` count the movers' images on marked edge `a`; `Σ c_a ≤ |M| < n/2`, so some edge
has `c_a = 0` (two fixed points `p₁ ≠ p₂`), and at most `|M|/2` edges have `c_a = 2`, leaving at least
three edges with a fixed point when `n ≥ 8` (`pfs_pick`). For `n = 6`, `|M| ≤ 1` gives `c_a ≤ 1`;
if every two movers have the centre `c` of `SED(S)` on the segment between them, two movers' images
cannot share an edge: `c` lies strictly inside every edge line (`pfs_inside`, else `S` is Half-disk),
so both movers would lie strictly on the outer side of `c` along the edge normal, contradicting
`c ∈ [x, y]` (`pfs_exists`). The data `(p₁, p₂, p₃, p₅, j - i, k - i)` then determine `T`
(`pfs_unique`, copied from `apf_unique` of AsyncPreRegularCoverAperiodicFinite.lean, which cannot
be imported: it imports the parent file, which imports this one). They range over the finite set
`S⁴ × range n × range n`, so the completions are finite. `pfsComp S M` is, verbatim, the set of the
conclusion (and of `radialCompletions S M`). No bound "at most one" is stated, only finiteness.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Verbatim the set of Pre-regular radial completions (`radialCompletions S M` of #1120). -/
def pfsComp (S M : Finset P) : Set (Finset P) :=
  {T | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
    (∀ x ∈ S, x ∉ M → g x = x) ∧
    ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S}

/-- The real inner product of `v - w` with the unit vector at angle `a` is the coordinatewise dot product: the first coordinates of `v` and `w` against `Real.cos a`, plus the second coordinates against `Real.sin a`. No hypotheses on `v`, `w` or `a` are needed. -/
theorem pfs_inner (v w : P) (a : ℝ) :
    inner ℝ (v - w) (!₂[Real.cos a, Real.sin a] : P) =
      (v.ofLp 0 - w.ofLp 0) * Real.cos a + (v.ofLp 1 - w.ofLp 1) * Real.sin a := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Two points of `P` are equal once their first and second coordinates agree: `h0` is equality of the `0`-coordinates and `h1` of the `1`-coordinates. -/
theorem pfs_ext {v w : P} (h0 : v.ofLp 0 = w.ofLp 0) (h1 : v.ofLp 1 = w.ofLp 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two unit vectors orthogonal to the same nonzero vector are equal or opposite. -/
theorem pfs_perp {d0 d1 a b : ℝ} (hd : ¬ (d0 = 0 ∧ d1 = 0))
    (hA : d0 * Real.cos a + d1 * Real.sin a = 0) (hB : d0 * Real.cos b + d1 * Real.sin b = 0) :
    (Real.cos b = Real.cos a ∧ Real.sin b = Real.sin a) ∨
      (Real.cos b = -Real.cos a ∧ Real.sin b = -Real.sin a) := by
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  set X := Real.cos a * Real.sin b - Real.sin a * Real.cos b
  have h0 : d0 * X = 0 := by
    simp only [X]; linear_combination Real.sin b * hA - Real.sin a * hB
  have h1 : d1 * X = 0 := by
    simp only [X]; linear_combination Real.cos a * hB - Real.cos b * hA
  have hX : X = 0 := by
    by_contra hX
    exact hd ⟨(mul_eq_zero.1 h0).resolve_right hX, (mul_eq_zero.1 h1).resolve_right hX⟩
  set Y := Real.cos a * Real.cos b + Real.sin a * Real.sin b
  have hY : Y ^ 2 = 1 := by
    have : Y ^ 2 + X ^ 2 = (Real.sin a ^ 2 + Real.cos a ^ 2) * (Real.sin b ^ 2 + Real.cos b ^ 2) := by
      simp only [X, Y]; ring
    rw [ha, hb, hX] at this; linarith
  have hY' : (Y - 1) * (Y + 1) = 0 := by linear_combination hY
  rcases mul_eq_zero.1 hY' with h | h
  · left
    have e : (Real.cos b - Real.cos a) ^ 2 + (Real.sin b - Real.sin a) ^ 2 = 0 := by
      have : Y = 1 := by linarith
      simp only [Y] at this
      linear_combination ha + hb - 2 * this
    constructor <;> nlinarith [sq_nonneg (Real.cos b - Real.cos a), sq_nonneg (Real.sin b - Real.sin a)]
  · right
    have e : (Real.cos b + Real.cos a) ^ 2 + (Real.sin b + Real.sin a) ^ 2 = 0 := by
      have : Y = -1 := by linarith
      simp only [Y] at this
      linear_combination ha + hb + 2 * this
    constructor <;> nlinarith [sq_nonneg (Real.cos b + Real.cos a), sq_nonneg (Real.sin b + Real.sin a)]

/-- A line meets the unit circle in at most two points: three distinct unit vectors with the same
inner product against `w` force `w = 0`. -/
theorem pfs_three {w0 w1 c a1 a2 a3 : ℝ}
    (h1 : w0 * Real.cos a1 + w1 * Real.sin a1 = c) (h2 : w0 * Real.cos a2 + w1 * Real.sin a2 = c)
    (h3 : w0 * Real.cos a3 + w1 * Real.sin a3 = c)
    (d12 : ¬ (Real.cos a1 = Real.cos a2 ∧ Real.sin a1 = Real.sin a2))
    (d13 : ¬ (Real.cos a1 = Real.cos a3 ∧ Real.sin a1 = Real.sin a3))
    (d23 : ¬ (Real.cos a2 = Real.cos a3 ∧ Real.sin a2 = Real.sin a3)) :
    w0 = 0 ∧ w1 = 0 := by
  by_contra hw
  have hW : 0 < w0 ^ 2 + w1 ^ 2 := by
    rcases not_and_or.1 hw with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg w1]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg w0]
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → w0 * x + w1 * y = c →
      (w0 * y - w1 * x) ^ 2 = w0 ^ 2 + w1 ^ 2 - c ^ 2 := by
    intro x y hxy hc
    have : (w0 * x + w1 * y) ^ 2 + (w0 * y - w1 * x) ^ 2 = (w0 ^ 2 + w1 ^ 2) * (x ^ 2 + y ^ 2) := by
      ring
    rw [hxy, hc] at this; linarith
  have same : ∀ x y x' y' : ℝ, w0 * x + w1 * y = c → w0 * x' + w1 * y' = c →
      w0 * y - w1 * x = w0 * y' - w1 * x' → x = x' ∧ y = y' := by
    intro x y x' y' hc hc' ht
    have e0 : (w0 ^ 2 + w1 ^ 2) * (x - x') = 0 := by
      linear_combination w0 * hc - w0 * hc' - w1 * ht
    have e1 : (w0 ^ 2 + w1 ^ 2) * (y - y') = 0 := by
      linear_combination w1 * hc - w1 * hc' + w0 * ht
    exact ⟨by linarith [(mul_eq_zero.1 e0).resolve_left hW.ne'],
      by linarith [(mul_eq_zero.1 e1).resolve_left hW.ne']⟩
  have u1 := Real.cos_sq_add_sin_sq a1
  have u2 := Real.cos_sq_add_sin_sq a2
  have u3 := Real.cos_sq_add_sin_sq a3
  have k1 := key _ _ u1 h1
  have k2 := key _ _ u2 h2
  have k3 := key _ _ u3 h3
  set t1 := w0 * Real.sin a1 - w1 * Real.cos a1
  set t2 := w0 * Real.sin a2 - w1 * Real.cos a2
  set t3 := w0 * Real.sin a3 - w1 * Real.cos a3
  have e12 : (t1 - t2) * (t1 + t2) = 0 := by linear_combination k1 - k2
  have e13 : (t1 - t3) * (t1 + t3) = 0 := by linear_combination k1 - k3
  rcases mul_eq_zero.1 e12 with h | h
  · exact d12 (same _ _ _ _ h1 h2 (by linarith))
  · rcases mul_eq_zero.1 e13 with h' | h'
    · exact d13 (same _ _ _ _ h1 h3 (by linarith))
    · exact d23 (same _ _ _ _ h2 h3 (by linarith))

/-- If two normal angles agree, the second polygon is the first one with indices shifted by `s`. -/
theorem pfs_shift {φ φ' : ℝ} {n i i' s : ℕ} (hn : 0 < n) (hs : s + i' = n * i' + i)
    (hc : Real.cos (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
      Real.cos (φ + Real.pi * (2 * (i : ℝ) + 1) / n))
    (hsn : Real.sin (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
      Real.sin (φ + Real.pi * (2 * (i : ℝ) + 1) / n)) (e : ℕ) :
    polyEdgesNormal φ' n e = polyEdgesNormal φ n (e + s) ∧
      ∀ (o : P) (ρ : ℝ), polyVertex o ρ φ' n e = polyVertex o ρ φ n (e + s) := by
  set A := φ + Real.pi * (2 * (i : ℝ) + 1) / n
  set A' := φ' + Real.pi * (2 * (i' : ℝ) + 1) / n
  have hrot : ∀ t, Real.cos (A' + t) = Real.cos (A + t) ∧ Real.sin (A' + t) = Real.sin (A + t) := by
    intro t
    constructor <;> simp only [Real.cos_add, Real.sin_add, hc, hsn]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'
  have hsR : (s : ℝ) + i' = n * i' + i := by exact_mod_cast hs
  constructor
  · set t := 2 * Real.pi * ((e : ℝ) - i') / n
    have a1 : φ' + Real.pi * (2 * (e : ℝ) + 1) / n = A' + t := by
      simp only [A', t]; ring
    have a2 : φ + Real.pi * (2 * ((e + s : ℕ) : ℝ) + 1) / n = (A + t) + (i' : ℕ) * (2 * Real.pi) := by
      simp only [A, t]; push_cast
      linear_combination (2 * Real.pi / n) * hsR + (2 * Real.pi * (i' : ℝ)) * hnn
    unfold polyEdgesNormal
    rw [a1, a2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, (hrot t).1, (hrot t).2]
  · intro o ρ
    set t := (2 * Real.pi * (e : ℝ) - Real.pi * (2 * (i' : ℝ) + 1)) / n
    have a1 : φ' + 2 * Real.pi * (e : ℝ) / n = A' + t := by
      simp only [A', t]; ring
    have a2 : φ + 2 * Real.pi * ((e + s : ℕ) : ℝ) / n = (A + t) + (i' : ℕ) * (2 * Real.pi) := by
      simp only [A, t]; push_cast
      linear_combination (2 * Real.pi / n) * hsR + (2 * Real.pi * (i' : ℝ)) * hnn
    unfold polyVertex
    rw [a1, a2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, (hrot t).1, (hrot t).2]

/-- Marked edges `2a + p`, `2b + p` with `a, b < n/2` (`n` even) are distinct modulo `n`. -/
theorem pfs_idx_inj {n a b p : ℕ} (he : 2 ∣ n) (ha : a < n / 2) (hb : b < n / 2)
    (h : (2 * a + p) % n = (2 * b + p) % n) : a = b := by
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * a + p ≤ 2 * b + p)).1 h
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * b + p ≤ 2 * a + p)).1 h.symm
    have := Nat.le_of_dvd (by omega) hd
    omega

/-! ## Completions: rays, interior of the polygon -/

/-- A member `T` of `pfsComp S M` comes with the witness map `g` from its definition, together with the radial statement for *every* `x ∈ S`: points of `M` use their radial factor from `pfsComp`, while points outside `M` are fixed by `g`, so the factor is `1`. -/
theorem pfs_mem {S M T : Finset P} (hT : T ∈ pfsComp S M) :
    ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧ (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) := by
  obtain ⟨-, g, hinj, hTe, hfix, hray⟩ := hT
  refine ⟨g, hinj, hTe, hfix, fun x hx => ?_⟩
  by_cases hm : x ∈ M
  · obtain ⟨k, hk, he, -⟩ := hray x hm
    exact ⟨k, hk, he⟩
  · exact ⟨1, one_pos, by rw [hfix x hx hm, one_smul]⟩

/-- A completion `T ∈ pfsComp S M` has the same cardinality as `S`: `T` is the image of `S` under a map injective on `S` (from the definition of `pfsComp`). -/
theorem pfs_card {S M T : Finset P} (hT : T ∈ pfsComp S M) : T.card = S.card := by
  obtain ⟨-, g, hinj, hTe, -⟩ := hT
  rw [hTe, Finset.card_image_of_injOn hinj]

/-- The centre of `SED(S)` lies strictly inside every edge line of the supporting polygon of a
radial completion (else `S` would lie in a closed half-plane through it, i.e. be Half-disk). -/
theorem pfs_inside {S M T : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT : T ∈ pfsComp S M) {o : P} {ρ φ : ℝ} {pm : ℕ}
    (hms : IsMarkedSupporting T o ρ φ pm) (E : ℕ) :
    inner ℝ (center S - o) (polyEdgesNormal φ T.card E) < ρ * Real.cos (Real.pi / T.card) := by
  obtain ⟨g, -, hTe, -, hk⟩ := pfs_mem hT
  have hc := pfs_card hT
  set c := center S
  set θ := φ + Real.pi * (2 * (E : ℝ) + 1) / T.card
  by_contra hlt
  push Not at hlt
  have hall : ∀ y ∈ S, inner ℝ (y - c) (polyEdgesNormal φ T.card E) ≤ 0 := by
    intro y hy
    have hgy : g y ∈ T := hTe ▸ Finset.mem_image_of_mem g hy
    obtain ⟨a, ha⟩ := supUnique_cover (by omega) hms hgy
    have hle := supUnique_sv_le o φ (by omega) hms.1 E (2 * a + pm) ha
    obtain ⟨k, hk0, hke⟩ := hk y hy
    have e : g y - o = (c - o) + k • (y - c) := by rw [← hke]; abel
    rw [e, inner_add_left, real_inner_smul_left] at hle
    by_contra hpos
    push Not at hpos
    nlinarith [mul_pos hk0 hpos]
  apply hH
  refine ⟨!₂[Real.sin θ, -Real.cos θ], ?_, fun y hy => ?_⟩
  · intro hv
    have h0 := congrArg (fun v : P => v.ofLp 0) hv
    have h1 := congrArg (fun v : P => v.ofLp 1) hv
    simp at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · have := hall y hy
    unfold polyEdgesNormal at this
    rw [pfs_inner] at this
    simp only [cross]
    simp
    linarith

/-! ## Polygon data fixed by four non-moving points -/

/-- `p₁ ≠ p₂` lie on marked edge `i`, `p₃` on marked edge `j`, `p₅` on marked edge `k` of a marked
supporting polygon of `T` (three distinct marked edges); `dj`, `dk` record `j - i`, `k - i`. -/
def pfsGood (T : Finset P) (p1 p2 p3 p5 : P) (dj dk : ℕ) : Prop :=
  ∃ (o : P) (ρ φ : ℝ) (pm i j k : ℕ), IsMarkedSupporting T o ρ φ pm ∧
    j % 2 = i % 2 ∧ k % 2 = i % 2 ∧ j % T.card ≠ i % T.card ∧ k % T.card ≠ i % T.card ∧
    k % T.card ≠ j % T.card ∧ p1 ≠ p2 ∧
    p1 ∈ supEdge o ρ φ T.card i ∧ p2 ∈ supEdge o ρ φ T.card i ∧
    p3 ∈ supEdge o ρ φ T.card j ∧ p5 ∈ supEdge o ρ φ T.card k ∧
    dj = (j + T.card * i - i) % T.card ∧ dk = (k + T.card * i - i) % T.card

/-- The inner product of `v - w` with the normal `polyEdgesNormal φ n k` of edge `k` in the `n`-gon of rotation `φ`, unfolded by `pfs_inner` to the coordinatewise dot product against `Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / n)` and `Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / n)`. No hypotheses on `v`, `w`, `φ`, `n` or `k` are needed. -/
theorem pfs_nrm (v w : P) (φ : ℝ) (n k : ℕ) :
    inner ℝ (v - w) (polyEdgesNormal φ n k) =
      (v.ofLp 0 - w.ofLp 0) * Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / n) +
        (v.ofLp 1 - w.ofLp 1) * Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / n) :=
  pfs_inner v w _

/-- Lemma 5.2.14 / Obs. 5.2.13 in the form used here: two completions with the same polygon data
coincide (the full edge fixes the rotation, three edge lines fix centre and apothem, and each mover
is the unique point of its ray on the polygon). -/
theorem pfs_unique {S M T1 T2 : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT1 : T1 ∈ pfsComp S M) (hT2 : T2 ∈ pfsComp S M) {p1 p2 p3 p5 : P}
    {dj dk : ℕ} (g1 : pfsGood T1 p1 p2 p3 p5 dj dk) (g2 : pfsGood T2 p1 p2 p3 p5 dj dk) :
    T1 = T2 := by
  have hc1 := pfs_card hT1
  have hc2 := pfs_card hT2
  obtain ⟨o, ρ, φ, pm, i, j, k, hms, hji2, hki2, hji, hki, hkj, h12, hp1, hp2, hp3, hp5, hdj,
    hdk⟩ := g1
  obtain ⟨o', ρ', φ', pm', i', j', k', hms', hji2', hki2', hji', hki', hkj', -, hp1', hp2', hp3',
    hp5', hdj', hdk'⟩ := g2
  have hin : ∀ E, inner ℝ (center S - o) (polyEdgesNormal φ S.card E) <
      ρ * Real.cos (Real.pi / S.card) := fun E => by
    have := pfs_inside hn6 hH hT1 hms E; rwa [hc1] at this
  have hev := hms.2.1
  rw [hc1] at hji hki hkj hp1 hp2 hp3 hp5 hdj hdk hev
  rw [hc2] at hji' hki' hkj' hp1' hp2' hp3' hp5' hdj' hdk'
  set n := S.card with hn
  have hn0 : 0 < n := by omega
  have he2 : 2 ∣ n := even_iff_two_dvd.mp hev
  have hρ := hms.1
  have hρ' := hms'.1
  have hcos : 0 < Real.cos (Real.pi / n) := by
    apply Real.cos_pos_of_mem_Ioo
    have hp := Real.pi_pos
    have h1 : 0 < Real.pi / n := div_pos hp (by exact_mod_cast hn0)
    have h2 : Real.pi / n < Real.pi / 2 :=
      div_lt_div_of_pos_left hp two_pos (by exact_mod_cast (by omega : 2 < n))
    constructor <;> linarith
  have e1 := supUnique_sv_eq o ρ φ n i hp1
  have e2 := supUnique_sv_eq o ρ φ n i hp2
  have e3 := supUnique_sv_eq o ρ φ n j hp3
  have e5 := supUnique_sv_eq o ρ φ n k hp5
  have l3 := supUnique_sv_lt o φ (by omega) he2 hρ hji hji2 hp3
  have l5i := supUnique_sv_lt o φ (by omega) he2 hρ hki hki2 hp5
  have l5j := supUnique_sv_lt o φ (by omega) he2 hρ hkj (by omega) hp5
  have e1' := supUnique_sv_eq o' ρ' φ' n i' hp1'
  have e2' := supUnique_sv_eq o' ρ' φ' n i' hp2'
  have e3' := supUnique_sv_eq o' ρ' φ' n j' hp3'
  have e5' := supUnique_sv_eq o' ρ' φ' n k' hp5'
  have l3' := supUnique_sv_lt o' φ' (by omega) he2 hρ' hji' hji2' hp3'
  -- the rotation: the full edge `p₁p₂` and the side of `p₃`
  have hrot : Real.cos (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
        Real.cos (φ + Real.pi * (2 * (i : ℝ) + 1) / n) ∧
      Real.sin (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
        Real.sin (φ + Real.pi * (2 * (i : ℝ) + 1) / n) := by
    rw [pfs_nrm] at e1 e2 e1' e2' l3 l3'
    have hd : ¬ (p1.ofLp 0 - p2.ofLp 0 = 0 ∧ p1.ofLp 1 - p2.ofLp 1 = 0) := fun h =>
      h12 (pfs_ext (by linarith [h.1]) (by linarith [h.2]))
    rcases pfs_perp (a := φ + Real.pi * (2 * (i : ℝ) + 1) / n)
      (b := φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) hd (by linear_combination e1 - e2)
      (by linear_combination e1' - e2') with
      h | ⟨hcA, hsA⟩
    · exact h
    · exfalso
      rw [hcA, hsA] at l3' e1'
      nlinarith
  have hi1 : i ≤ n * i := Nat.le_mul_of_pos_left i hn0
  have hi1' : i' ≤ n * i' := Nat.le_mul_of_pos_left i' hn0
  set s := n * i' + i - i' with hsdef
  have hs : s + i' = n * i' + i := by omega
  have shift := pfs_shift hn0 hs hrot.1 hrot.2
  have hidx : ∀ a a' d, d = (a + n * i - i) % n → d = (a' + n * i' - i') % n →
      polyEdgesNormal φ' n a' = polyEdgesNormal φ n a := by
    intro a a' d hd hd'
    have h1 : a' + s = (a' + n * i' - i') + i := by omega
    have h2 : (a + n * i - i) + i = a + n * i := by omega
    have hm : (a' + s) % n = a % n := by
      rw [h1, Nat.add_mod, ← hd', hd, ← Nat.add_mod, h2, Nat.add_mul_mod_self_left]
    rw [(shift a').1, supUnique_normal_mod φ hn0 (a' + s), hm, ← supUnique_normal_mod φ hn0 a]
  rw [hidx j j' dj hdj hdj'] at e3'
  rw [hidx k k' dk hdk hdk'] at e5'
  rw [pfs_nrm] at e1 e3 e5 l3 l5i l5j e1' e3' e5'
  rw [hrot.1, hrot.2] at e1'
  -- three edge lines fix the centre and the apothem
  have hthree := pfs_three (w0 := o'.ofLp 0 - o.ofLp 0) (w1 := o'.ofLp 1 - o.ofLp 1)
    (c := ρ * Real.cos (Real.pi / n) - ρ' * Real.cos (Real.pi / n))
    (a1 := φ + Real.pi * (2 * (i : ℝ) + 1) / n) (a2 := φ + Real.pi * (2 * (j : ℝ) + 1) / n)
    (a3 := φ + Real.pi * (2 * (k : ℝ) + 1) / n)
    (by linear_combination e1 - e1') (by linear_combination e3 - e3')
    (by linear_combination e5 - e5')
    (fun ⟨h1, h2⟩ => by rw [h1, h2] at l3; linarith)
    (fun ⟨h1, h2⟩ => by rw [h1, h2] at l5i; linarith)
    (fun ⟨h1, h2⟩ => by rw [h1, h2] at l5j; linarith)
  have ho : o' = o := pfs_ext (by linarith [hthree.1]) (by linarith [hthree.2])
  rw [ho] at e1'
  have hρe : ρ' = ρ := mul_right_cancel₀ hcos.ne' (e1'.symm.trans e1)
  rw [ho, hρe] at hms'
  -- the movers: each is the unique point of its ray on the polygon
  obtain ⟨f1, -, hT1e, -, hk1⟩ := pfs_mem hT1
  obtain ⟨f2, -, hT2e, -, hk2⟩ := pfs_mem hT2
  have hedge : ∀ e, ∀ q ∈ supEdge o ρ φ' n e, q ∈ supEdge o ρ φ n (e + s) := by
    intro e q hq
    have hv1 := (shift e).2 o ρ
    have hv2 := (shift (e + 1)).2 o ρ
    rw [show e + 1 + s = e + s + 1 by omega] at hv2
    simp only [supEdge] at hq ⊢
    rwa [hv1, hv2] at hq
  have heq : ∀ x ∈ S, f1 x = f2 x := by
    intro x hx
    obtain ⟨k1, hk1p, hk1e⟩ := hk1 x hx
    obtain ⟨k2, hk2p, hk2e⟩ := hk2 x hx
    have hq1 : f1 x ∈ T1 := hT1e ▸ Finset.mem_image_of_mem f1 hx
    have hq2 : f2 x ∈ T2 := hT2e ▸ Finset.mem_image_of_mem f2 hx
    obtain ⟨a1, ha1⟩ := supUnique_cover (by omega) hms hq1
    obtain ⟨a2, ha2⟩ := supUnique_cover (by omega) hms' hq2
    rw [hc1] at ha1
    rw [hc2] at ha2
    have ha2' := hedge _ _ ha2
    have q11 := supUnique_sv_eq o ρ φ n _ ha1
    have q21 := supUnique_sv_le o φ hn0 hρ (2 * a1 + pm) _ ha2'
    have q22 := supUnique_sv_eq o ρ φ n _ ha2'
    have q12 := supUnique_sv_le o φ hn0 hρ (2 * a2 + pm' + s) _ ha1
    have i1 := hin (2 * a1 + pm)
    have i2 := hin (2 * a2 + pm' + s)
    have d1 : f1 x - o = (center S - o) + k1 • (x - center S) := by rw [← hk1e]; abel
    have d2 : f2 x - o = (center S - o) + k2 • (x - center S) := by rw [← hk2e]; abel
    rw [d1, inner_add_left, real_inner_smul_left] at q11 q12
    rw [d2, inner_add_left, real_inner_smul_left] at q21 q22
    set b1 := inner ℝ (x - center S) (polyEdgesNormal φ n (2 * a1 + pm))
    set b2 := inner ℝ (x - center S) (polyEdgesNormal φ n (2 * a2 + pm' + s))
    have hb1 : 0 < b1 := pos_of_mul_pos_right (by linarith : 0 < k1 * b1) hk1p.le
    have hb2 : 0 < b2 := pos_of_mul_pos_right (by linarith : 0 < k2 * b2) hk2p.le
    have hle1 : k2 ≤ k1 := le_of_mul_le_mul_right (by linarith : k2 * b1 ≤ k1 * b1) hb1
    have hle2 : k1 ≤ k2 := le_of_mul_le_mul_right (by linarith : k1 * b2 ≤ k2 * b2) hb2
    have hk : k1 = k2 := le_antisymm hle2 hle1
    rw [hk] at hk1e
    exact sub_left_inj.1 (hk1e.trans hk2e.symm)
  rw [hT1e, hT2e]
  exact Finset.image_congr fun x hx => heq x hx

/-- Counting: `h ≥ 3` marked edges, fewer than `h` movers in all; if `h = 3`, no edge holds two
movers. Then one edge holds no mover and two further edges hold at most one mover each. -/
theorem pfs_pick {h m : ℕ} (cnt : ℕ → ℕ) (hh : 3 ≤ h) (hm : m < h)
    (hsum : ∑ a ∈ Finset.range h, cnt a ≤ m) (hcase : 4 ≤ h ∨ ∀ a < h, cnt a ≤ 1) :
    ∃ a b e : ℕ, a < h ∧ b < h ∧ e < h ∧ a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ cnt a = 0 ∧ cnt b ≤ 1 ∧
      cnt e ≤ 1 := by
  set Z := (Finset.range h).filter (fun a => cnt a = 0)
  set O := (Finset.range h).filter (fun a => cnt a ≤ 1)
  have hZ : h ≤ Z.card + ∑ a ∈ Finset.range h, cnt a := by
    have h1 : Z.card + ((Finset.range h).filter (fun a => ¬ cnt a = 0)).card =
        (Finset.range h).card := (Finset.range h).card_filter_add_card_filter_not _
    have h2 : ((Finset.range h).filter (fun a => ¬ cnt a = 0)).card • 1 ≤
        ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a = 0), cnt a :=
      Finset.card_nsmul_le_sum _ _ _ (fun x hx => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hx).2)
    have h3 : ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a = 0), cnt a ≤
        ∑ a ∈ Finset.range h, cnt a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    simp only [smul_eq_mul, mul_one] at h2
    omega
  have hO : h ≤ O.card + m / 2 := by
    have h1 : O.card + ((Finset.range h).filter (fun a => ¬ cnt a ≤ 1)).card =
        (Finset.range h).card := (Finset.range h).card_filter_add_card_filter_not _
    have h2 : ((Finset.range h).filter (fun a => ¬ cnt a ≤ 1)).card • 2 ≤
        ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a ≤ 1), cnt a :=
      Finset.card_nsmul_le_sum _ _ _ (fun x hx => by
        have := (Finset.mem_filter.1 hx).2; omega)
    have h3 : ∑ a ∈ (Finset.range h).filter (fun a => ¬ cnt a ≤ 1), cnt a ≤
        ∑ a ∈ Finset.range h, cnt a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    simp only [smul_eq_mul] at h2
    omega
  have hO3 : 3 ≤ O.card := by
    rcases hcase with h4 | hall
    · omega
    · have : O = Finset.range h :=
        Finset.filter_true_of_mem (fun a ha => hall a (Finset.mem_range.1 ha))
      rw [this, Finset.card_range]; exact hh
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
  have haZ := Finset.mem_filter.1 ha
  have haO : a ∈ O := Finset.mem_filter.2 ⟨haZ.1, by omega⟩
  have hcard : 1 < (O.erase a).card := by rw [Finset.card_erase_of_mem haO]; omega
  obtain ⟨b, hb, e, he, hbe⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨hba, hbO⟩ := Finset.mem_erase.1 hb
  obtain ⟨hea, heO⟩ := Finset.mem_erase.1 he
  have hbO' := Finset.mem_filter.1 hbO
  have heO' := Finset.mem_filter.1 heO
  exact ⟨a, b, e, Finset.mem_range.1 haZ.1, Finset.mem_range.1 hbO'.1, Finset.mem_range.1 heO'.1,
    hba.symm, hea.symm, hbe, haZ.2, hbO'.2, heO'.2⟩

/-- Every completion `T ∈ pfsComp S M` with `6 ≤ S.card`, `S` not half-disk (`hH`), fewer than half the points moving (`2 * M.card < S.card`), and the `n = 6` extra condition in `h7` (at least seven points, at most one mover, or the centre of `S` on the segment between every two distinct movers), admits points `p1, p2, p3, p5 ∈ S` and offsets `dj, dk < S.card` with `pfsGood T p1 p2 p3 p5 dj dk`. This is existence only; that this data determines `T` is `pfs_unique`. -/
theorem pfs_exists {S M T : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (h2 : 2 * M.card < S.card)
    (h7 : 7 ≤ S.card ∨ M.card ≤ 1 ∨ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → center S ∈ segment ℝ x y)
    (hT : T ∈ pfsComp S M) :
    ∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S, ∃ dj < S.card, ∃ dk < S.card,
      pfsGood T p1 p2 p3 p5 dj dk := by
  have hc := pfs_card hT
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hT.1
  have hT' := hT
  obtain ⟨-, g, -, hTe, hfix, hrayM⟩ := hT'
  have hev := hms.2.1
  have he2 : 2 ∣ T.card := even_iff_two_dvd.mp hev
  set G := M.image g
  have hG : G.card ≤ M.card := Finset.card_image_le
  have hnotG : ∀ t ∈ T, t ∉ G → t ∈ S := by
    intro t ht htG
    rw [hTe] at ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    by_cases hm : y ∈ M
    · exact absurd (Finset.mem_image_of_mem g hm) htG
    · rw [hfix y hy hm]; exact hy
  set E : ℕ → Finset P := fun a => T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + pm)
  have hE2 : ∀ a, (E a).card = 2 := fun a => (hms.2.2 a).1
  have hdisj : ∀ a b, a < T.card / 2 → b < T.card / 2 → a ≠ b → Disjoint (E a) (E b) := by
    intro a b ha hb hab
    refine Finset.disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [E, Finset.mem_filter] at hxa hxb
    have e := supUnique_idx o φ (by omega) he2 hms.1 (k := 2 * a + pm) (l := 2 * b + pm)
      (by omega) hxa.2 hxb.2
    exact (pfs_idx_inj he2 hb ha e).symm
  set h := T.card / 2 with hhdef
  set cnt : ℕ → ℕ := fun a => (E a ∩ G).card
  have hsum : ∑ a ∈ Finset.range h, cnt a ≤ M.card := by
    have hb : ((Finset.range h).biUnion fun a => E a ∩ G).card = ∑ a ∈ Finset.range h, cnt a := by
      rw [Finset.card_biUnion]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj a b ha hb hab))
    have hsub : ((Finset.range h).biUnion fun a => E a ∩ G) ⊆ G := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
      obtain ⟨_, _, _, h⟩ := hx
      exact h
    have := Finset.card_le_card hsub
    rw [hb] at this
    omega
  have hm : M.card < h := by omega
  have hh : 3 ≤ h := by omega
  have hcase : 4 ≤ h ∨ ∀ a < h, cnt a ≤ 1 := by
    rcases h7 with h7 | h7 | h7
    · left
      obtain ⟨r, hr⟩ := hev
      omega
    · right
      intro a _
      exact (Finset.card_le_card Finset.inter_subset_right).trans (hG.trans h7)
    · right
      intro a _
      by_contra hlt
      push Not at hlt
      have hlt' : 1 < (E a ∩ G).card := hlt
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.1 hlt'
      obtain ⟨hq1E, hq1G⟩ := Finset.mem_inter.1 hq1
      obtain ⟨hq2E, hq2G⟩ := Finset.mem_inter.1 hq2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq1G
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq2G
      have hxy : x ≠ y := fun hxy => hq12 (by rw [hxy])
      obtain ⟨α, β, hα, hβ, hαβ, hseg⟩ := h7 x hx y hy hxy
      obtain ⟨k, hk, hke, -⟩ := hrayM x hx
      obtain ⟨l, hl, hle, -⟩ := hrayM y hy
      set N := polyEdgesNormal φ T.card (2 * a + pm)
      have e1 := supUnique_sv_eq o ρ φ T.card _ (Finset.mem_filter.1 hq1E).2
      have e2 := supUnique_sv_eq o ρ φ T.card _ (Finset.mem_filter.1 hq2E).2
      have hin := pfs_inside hn6 hH hT hms (2 * a + pm)
      have d1 : g x - o = (center S - o) + k • (x - center S) := by rw [← hke]; abel
      have d2 : g y - o = (center S - o) + l • (y - center S) := by rw [← hle]; abel
      rw [d1, inner_add_left, real_inner_smul_left] at e1
      rw [d2, inner_add_left, real_inner_smul_left] at e2
      have hu : 0 < inner ℝ (x - center S) N :=
        pos_of_mul_pos_right (by linarith : 0 < k * inner ℝ (x - center S) N) hk.le
      have hv : 0 < inner ℝ (y - center S) N :=
        pos_of_mul_pos_right (by linarith : 0 < l * inner ℝ (y - center S) N) hl.le
      have hz : α • (x - center S) + β • (y - center S) = 0 := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, hseg, ← add_smul, hαβ, one_smul, sub_self]
      have hz' := congrArg (fun v => inner ℝ v N) hz
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hz'
      have hα0 : α * inner ℝ (x - center S) N = 0 := by
        nlinarith [mul_nonneg hα hu.le, mul_nonneg hβ hv.le]
      have hβ0 : β * inner ℝ (y - center S) N = 0 := by
        nlinarith [mul_nonneg hα hu.le, mul_nonneg hβ hv.le]
      have := (mul_eq_zero.1 hα0).resolve_right hu.ne'
      have := (mul_eq_zero.1 hβ0).resolve_right hv.ne'
      linarith
  obtain ⟨a, b, e, ha, hb, he, hab, hae, hbe, hca, hcb, hce⟩ := pfs_pick cnt hh hm hsum hcase
  have hfree : ∀ x, cnt x ≤ 1 → ∃ p ∈ S, p ∈ supEdge o ρ φ T.card (2 * x + pm) := by
    intro x hx
    by_contra hno
    push Not at hno
    have hsub : E x ⊆ E x ∩ G := by
      intro p hp
      refine Finset.mem_inter.2 ⟨hp, ?_⟩
      by_contra hpG
      simp only [E, Finset.mem_filter] at hp
      exact hno p (hnotG p hp.1 hpG) hp.2
    have := Finset.card_le_card hsub
    simp only [cnt] at hx
    rw [hE2 x] at this
    omega
  obtain ⟨p1, p2, h12, hpair⟩ := Finset.card_eq_two.1 (hE2 a)
  have hp1 : p1 ∈ E a := by rw [hpair]; simp
  have hp2 : p2 ∈ E a := by rw [hpair]; simp
  have hempty : E a ∩ G = ∅ := Finset.card_eq_zero.1 hca
  have hnG : ∀ p ∈ E a, p ∉ G := fun p hp hpG => by
    have : p ∈ E a ∩ G := Finset.mem_inter.2 ⟨hp, hpG⟩
    rw [hempty] at this; simp at this
  have hp1S := hnotG p1 (Finset.mem_filter.1 hp1).1 (hnG p1 hp1)
  have hp2S := hnotG p2 (Finset.mem_filter.1 hp2).1 (hnG p2 hp2)
  obtain ⟨p3, hp3S, hp3⟩ := hfree b hcb
  obtain ⟨p5, hp5S, hp5⟩ := hfree e hce
  have hTpos : 0 < T.card := by omega
  refine ⟨p1, hp1S, p2, hp2S, p3, hp3S, p5, hp5S, _, hc ▸ Nat.mod_lt _ hTpos, _,
    hc ▸ Nat.mod_lt _ hTpos, o, ρ, φ, pm, 2 * a + pm, 2 * b + pm, 2 * e + pm, hms,
    by omega, by omega, ?_, ?_, ?_, h12, (Finset.mem_filter.1 hp1).2, (Finset.mem_filter.1 hp2).2,
    hp3, hp5, rfl, rfl⟩
  · intro h'; exact hab (pfs_idx_inj he2 hb ha h').symm
  · intro h'; exact hae (pfs_idx_inj he2 he ha h').symm
  · intro h'; exact hbe (pfs_idx_inj he2 he hb h').symm

/-- Under the same hypotheses as `pfs_exists` (`6 ≤ S.card`, `S` not half-disk, `2 * M.card < S.card`, and `h7`), the set of Pre-regular radial completions of `S` with mover set `M` — the set spelled out in the conclusion, verbatim the body of `pfsComp S M` — is finite. The conclusion states finiteness only; no bound on the number of completions is claimed. -/
theorem radial_completions_finite_of_small {S M : Finset P} (h6 : 6 ≤ S.card)
    (hH : ¬ IsHalfDisk S) (h2 : 2 * M.card < S.card)
    (h7 : 7 ≤ S.card ∨ M.card ≤ 1 ∨ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → center S ∈ segment ℝ x y) :
    {T : Finset P | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
      (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
        radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S}.Finite := by
  change (pfsComp S M).Finite
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range S.card ×ˢ Finset.range S.card
  refine Set.Finite.subset (D.finite_toSet.biUnion (t := fun d =>
      {T | T ∈ pfsComp S M ∧
        pfsGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_) ?_
  · apply Set.Subsingleton.finite
    intro T1 h1 T2 h2
    exact pfs_unique h6 hH h1.1 h2.1 h1.2 h2.2
  · intro T hT
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ :=
      pfs_exists h6 hH h2 h7 hT
    simp only [Set.mem_iUnion]
    refine ⟨(p1, p2, p3, p5, dj, dk), ?_, hT, hg⟩
    simp [D, hp1, hp2, hp3, hp5, hdj, hdk]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
