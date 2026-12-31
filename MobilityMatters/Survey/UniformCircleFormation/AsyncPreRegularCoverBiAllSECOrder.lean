module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillShift
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssPtExt

@[expose] public section

/-!
# Uniform circle formation in ASYNC: companions are consecutive clockwise and marked edges are visited clockwise (Lemma 5.2.7)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.1, 5.2.3, 5.2.7, pp. 41-43. Piece of #1672 (`bas_pairs`, Lemmas 5.2.7
and 5.2.15), for #1353 (Lemma 5.2.17).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.2.1, 5.2.3, 5.2.7, pp. 41-43 | `bas_order` | PROVED |

Proof. Let `c = center T`, `n = |T| = 2N`. By `hin`, `c` lies strictly inside every edge line
(`DssIn`). The two points of marked edge `2a + p` are ordered by the sign of their cross product
seen from `c` (`bao_cross_ne`: distinct points of one edge are not collinear with `c`). Index the
points `pt j` (`j = 2a, 2a + 1`: the two points of marked edge `2a + p`, `a` taken mod `N`) and give
them the polar lifts `Θ j` near the edge normal (`dss_lift`). `Θ` is strictly increasing
(cross product within an edge, `dss_chain` across edges) with `pt (j + 2N) = pt j` and
`Θ (j + 2N) = Θ j + 2π`; every point is some `pt j` (`supUnique_cover`); the argument of `pt j` is
`Θ j` mod `2π` (`dss_rot` at `δ = 0`, `Complex.norm_mul_cos_arg`). Hence the clockwise angle from
`pt j` to `pt i` (`i < j < i + 2N`) is `Θ j - Θ i`, so `cwNext T (pt (k + 1)) = pt k` and `cwSeq`
descends along `pt`; the pairs and the decreasing edge indices follow. Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Two points of the plane with equal coordinates `0` and `1` are equal (extensionality for `P`). -/
theorem bao_pt_ext {a b : P} (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b :=
  ucf_pt_ext h0 h1

/-- Two points of one edge, collinear with an interior point `c`, are equal. -/
theorem bao_cross_ne {c o u v : P} {ρ φ : ℝ} {n K : ℕ}
    (hin : DssIn c o ρ φ n) (hu : u ∈ supEdge o ρ φ n K) (hv : v ∈ supEdge o ρ φ n K)
    (h0 : (u.ofLp 0 - c.ofLp 0) * (v.ofLp 1 - c.ofLp 1) -
      (u.ofLp 1 - c.ofLp 1) * (v.ofLp 0 - c.ofLp 0) = 0) : u = v := by
  have hpos := dss_edge_pos (hin K) hu
  have eu := supUnique_sv_eq o ρ φ n K hu
  have ev := supUnique_sv_eq o ρ φ n K hv
  rw [pfs_nrm] at eu ev
  set cs := Real.cos (φ + Real.pi * (2 * (K : ℝ) + 1) / n)
  set sn := Real.sin (φ + Real.pi * (2 * (K : ℝ) + 1) / n)
  have hq : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set a0 := u.ofLp 0 - v.ofLp 0 with ha0
  set a1 := u.ofLp 1 - v.ofLp 1 with ha1
  have hE : a0 * cs + a1 * sn = 0 := by rw [ha0, ha1]; linarith
  set s := -a0 * sn + a1 * cs with hs
  have e0 : a0 = -s * sn := by rw [hs]; linear_combination cs * hE - a0 * hq
  have e1 : a1 = s * cs := by rw [hs]; linear_combination sn * hE - a1 * hq
  set h := (u.ofLp 0 - c.ofLp 0) * cs + (u.ofLp 1 - c.ofLp 1) * sn with hh
  have hsh : s * h = 0 := by
    have hv0 : v.ofLp 0 - c.ofLp 0 = (u.ofLp 0 - c.ofLp 0) - a0 := by rw [ha0]; ring
    have hv1 : v.ofLp 1 - c.ofLp 1 = (u.ofLp 1 - c.ofLp 1) - a1 := by rw [ha1]; ring
    rw [hv0, hv1, e0, e1] at h0
    rw [hh]; linear_combination (-1 : ℝ) * h0
  have hs0 : s = 0 := by
    rcases mul_eq_zero.1 hsh with h' | h'
    · exact h'
    · linarith
  rw [hs0] at e0 e1
  apply bao_pt_ext
  · linarith
  · linarith

/-- Lemma 5.2.7: for a marked supporting polygon `(o, ρ, φ, p)` of `T` (`|T| = 2N ≥ 6`) whose edge lines all strictly contain the centre of `T` (`hin`), the clockwise sequence `cwSeq T x` from any `x ∈ T` has pairs of consecutive points on marked edges: there are `q < 2` and `j₀` such that `cwSeq T x (2l + q + k)`, `k < 2`, lies on marked edge `2 (j₀ + (N - 1) l) + p`, so marked edge indices decrease by `N - 1` per pair. -/
theorem bas_order {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T) (hc : center T ∉ T)
    (hH : ¬ IsHalfDisk T) {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hin : ∀ k : ℕ, inner ℝ (center T - o) (polyEdgesNormal φ T.card k) <
      ρ * Real.cos (Real.pi / T.card))
    {x : P} (hx : x ∈ T) :
    ∃ q j₀ : ℕ, q < 2 ∧ ∀ l : ℕ, ∀ k < 2,
      cwSeq T x (2 * l + q + k) ∈ supEdge o ρ φ T.card (2 * (j₀ + (T.card / 2 - 1) * l) + p) := by
  -- `hc` and `hH` are not needed: `hin` already puts the centre inside the polygon.
  have _ := hc; have _ := hH
  set c := center T with hcdef
  have hρ : 0 < ρ := hsup.1
  obtain ⟨N, hN⟩ : ∃ N, T.card = 2 * N := by
    obtain ⟨r, hr⟩ := hsup.2.1; exact ⟨r, by omega⟩
  have hN3 : 3 ≤ N := by omega
  have hn3 : 3 ≤ T.card := by omega
  have hn0 : 0 < T.card := by omega
  have hdiv : T.card / 2 = N := by omega
  rw [hdiv]
  have hin' : DssIn c o ρ φ T.card := fun E => by
    have := hin E; rw [pfs_nrm] at this; exact this
  have hnR : (T.card : ℝ) = 2 * N := by exact_mod_cast hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- edges modulo `N`
  have hmodN : ∀ a : ℕ, (2 * a + p) % T.card = (2 * (a % N) + p) % T.card := by
    intro a
    have h1 := Nat.mod_add_div a N
    have h2 : 2 * a + p = (2 * (a % N) + p) + T.card * (a / N) := by
      rw [hN]; nlinarith [h1]
    rw [h2, Nat.add_mul_mod_self_left]
  have hedge : ∀ a : ℕ, supEdge o ρ φ T.card (2 * a + p) =
      supEdge o ρ φ T.card (2 * (a % N) + p) := fun a =>
    supUnique_edge_mod o ρ φ hn0 (hmodN a)
  -- the two points of each marked edge, ordered counterclockwise
  have hpair : ∀ a : ℕ, ∃ u v : P, u ∈ T ∧ v ∈ T ∧ u ∈ supEdge o ρ φ T.card (2 * a + p) ∧
      v ∈ supEdge o ρ φ T.card (2 * a + p) ∧
      0 < (u.ofLp 0 - c.ofLp 0) * (v.ofLp 1 - c.ofLp 1) -
        (u.ofLp 1 - c.ofLp 1) * (v.ofLp 0 - c.ofLp 0) ∧
      ∀ w ∈ T, w ∈ supEdge o ρ φ T.card (2 * a + p) → w = u ∨ w = v := by
    intro a
    have hcard := (hsup.2.2 a).1
    unfold EdgePair at hcard
    obtain ⟨y1, y2, hne, heq⟩ := Finset.card_eq_two.1 hcard
    have m1 : y1 ∈ T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + p) := by
      rw [heq]; simp
    have m2 : y2 ∈ T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + p) := by
      rw [heq]; simp
    rw [Finset.mem_filter] at m1 m2
    have hall : ∀ w ∈ T, w ∈ supEdge o ρ φ T.card (2 * a + p) → w = y1 ∨ w = y2 := by
      intro w hw hwe
      have : w ∈ T.filter fun x => x ∈ supEdge o ρ φ T.card (2 * a + p) :=
        Finset.mem_filter.2 ⟨hw, hwe⟩
      rw [heq] at this; simpa using this
    rcases lt_trichotomy ((y1.ofLp 0 - c.ofLp 0) * (y2.ofLp 1 - c.ofLp 1) -
        (y1.ofLp 1 - c.ofLp 1) * (y2.ofLp 0 - c.ofLp 0)) 0 with hlt | heq0 | hgt
    · refine ⟨y2, y1, m2.1, m1.1, m2.2, m1.2, by linarith, fun w hw hwe => ?_⟩
      rcases hall w hw hwe with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact absurd (bao_cross_ne hin' m1.2 m2.2 heq0) hne
    · exact ⟨y1, y2, m1.1, m2.1, m1.2, m2.2, hgt, hall⟩
  choose lo hi hloT hhiT hloE hhiE hcr huniq using hpair
  obtain ⟨pt, hpt⟩ : ∃ pt : ℕ → P, ∀ j, pt j =
      if j % 2 = 0 then lo ((j / 2) % N) else hi ((j / 2) % N) := ⟨_, fun _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℕ → ℝ, ∀ j, Θ j = dssLift c (pt j)
      (φ + Real.pi * (2 * ((2 * (j / 2) + p : ℕ) : ℝ) + 1) / T.card) := ⟨_, fun _ => rfl⟩
  have hE : ∀ j, pt j ∈ T ∧ pt j ∈ supEdge o ρ φ T.card (2 * (j / 2) + p) := by
    intro j
    rw [hpt, hedge]
    split_ifs
    · exact ⟨hloT _, hloE _⟩
    · exact ⟨hhiT _, hhiE _⟩
  have hPol : ∀ j, ∃ r, 0 < r ∧ (pt j).ofLp 0 - c.ofLp 0 = r * Real.cos (Θ j) ∧
      (pt j).ofLp 1 - c.ofLp 1 = r * Real.sin (Θ j) ∧
      φ + Real.pi * (2 * ((2 * (j / 2) + p : ℕ) : ℝ) + 1) / T.card - Real.pi / 2 < Θ j ∧
      Θ j < φ + Real.pi * (2 * ((2 * (j / 2) + p : ℕ) : ℝ) + 1) / T.card + Real.pi / 2 := by
    intro j
    rw [hΘ]
    exact dss_lift (dss_edge_pos (hin' _) (hE j).2)
  -- periodicity
  have hper1 : ∀ j, pt (j + 2 * N) = pt j ∧ Θ (j + 2 * N) = Θ j + 2 * Real.pi := by
    intro j
    have e1 : (j + 2 * N) % 2 = j % 2 := by omega
    have e2 : (j + 2 * N) / 2 = j / 2 + N := by omega
    have hp : pt (j + 2 * N) = pt j := by
      rw [hpt, hpt, e1, e2, Nat.add_mod_right]
    refine ⟨hp, ?_⟩
    rw [hΘ, hΘ, hp, e2]
    have hψ : φ + Real.pi * (2 * ((2 * (j / 2 + N) + p : ℕ) : ℝ) + 1) / T.card =
        φ + Real.pi * (2 * ((2 * (j / 2) + p : ℕ) : ℝ) + 1) / T.card + 2 * Real.pi := by
      rw [hnR]; push_cast; field_simp; ring
    rw [hψ, dss_lift_period]
  have hper : ∀ m j, pt (j + 2 * N * m) = pt j ∧
      Θ (j + 2 * N * m) = Θ j + m * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [show j + 2 * N * (m + 1) = j + 2 * N * m + 2 * N by ring, (hper1 _).1, (hper1 _).2,
        (ih j).1, (ih j).2]
      exact ⟨rfl, by push_cast; ring⟩
  -- monotonicity
  have hmono : StrictMono Θ := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
    · obtain ⟨r1, hr1, h1u, h1v, l1, u1⟩ := hPol (2 * a)
      obtain ⟨r2, hr2, h2u, h2v, l2, u2⟩ := hPol (2 * a + 1)
      have d1 : (2 * a) / 2 = a := by omega
      have d2 : (2 * a + 1) / 2 = a := by omega
      have p1 : pt (2 * a) = lo (a % N) := by rw [hpt, ite_eq_left (by omega), d1]
      have p2 : pt (2 * a + 1) = hi (a % N) := by rw [hpt, ite_eq_right (by omega), d2]
      rw [d1] at l1 u1
      rw [d2] at l2 u2
      rw [p1] at h1u h1v
      rw [p2] at h2u h2v
      exact dss_cross_lt hr1 hr2 h1u h1v h2u h2v (hcr _) (by linarith [Real.pi_pos])
    · have d1 : (2 * a + 1) / 2 = a := by omega
      have d2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
      have hx1 := (hE (2 * a + 1)).2
      have hx2 := (hE (2 * a + 1 + 1)).2
      rw [d1] at hx1
      rw [d2, show 2 * (a + 1) + p = 2 * a + p + 2 by ring] at hx2
      have := dss_chain hn3 hρ hin' hx1 hx2
      rw [hΘ, hΘ, d1, d2, show 2 * (a + 1) + p = 2 * a + p + 2 by ring]
      exact this
  -- the argument of `pt j` is `Θ j` modulo `2π`
  have hArg : ∀ j, ∃ t : ℤ, argAt c (pt j) = Θ j + t * (2 * Real.pi) := by
    intro j
    obtain ⟨r, hr, hu, hv, -, -⟩ := hPol j
    set z : ℂ := ⟨(pt j - c).ofLp 0, (pt j - c).ofLp 1⟩ with hz
    have hz0 : z.re = (pt j).ofLp 0 - c.ofLp 0 := by rw [hz]; simp
    have hz1 : z.im = (pt j).ofLp 1 - c.ofLp 1 := by rw [hz]; simp
    have hzne : z ≠ 0 := by
      intro h0
      have a0 : z.re = 0 := by rw [h0]; simp
      have a1 : z.im = 0 := by rw [h0]; simp
      rw [hz0, hu] at a0
      rw [hz1, hv] at a1
      have := Real.sin_sq_add_cos_sq (Θ j)
      have : r ^ 2 = 0 := by nlinarith
      exact hr.ne' (pow_eq_zero_iff (by norm_num) |>.1 this)
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hzne
    obtain ⟨t, ht⟩ := dss_rot (u' := z.re) (v' := z.im) (δ := 0) hr hzn hu hv
      (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm
      (by rw [hz0]; simp) (by rw [hz1]; simp)
    refine ⟨t, ?_⟩
    show Complex.arg z = _
    rw [ht]; ring
  -- clockwise angles
  have hCW : ∀ i j, i < j → j < i + 2 * N → cw c (pt j) (pt i) = Θ j - Θ i := by
    intro i j hij hji
    obtain ⟨ti, hti⟩ := hArg i
    obtain ⟨tj, htj⟩ := hArg j
    unfold cw
    have e : argAt c (pt j) - argAt c (pt i) = (Θ j - Θ i) + (tj - ti) • (2 * Real.pi) := by
      rw [hti, htj, zsmul_eq_mul]; push_cast; ring
    rw [e, toIcoMod_add_zsmul, toIcoMod_eq_self]
    have h1 := hmono hij
    have h2 : Θ j < Θ (i + 2 * N) := hmono hji
    rw [(hper1 i).2] at h2
    constructor <;> linarith
  -- every point is some `pt j`
  have hcov : ∀ z ∈ T, ∃ j < 2 * N, z = pt j := by
    intro z hz
    obtain ⟨a, ha⟩ := supUnique_cover h6 hsup hz
    rw [hedge] at ha
    have hlt : a % N < N := Nat.mod_lt _ (by omega)
    rcases huniq _ z hz ha with h | h
    · refine ⟨2 * (a % N), by omega, ?_⟩
      rw [hpt, ite_eq_left (by omega), show 2 * (a % N) / 2 = a % N by omega, Nat.mod_mod]; exact h
    · refine ⟨2 * (a % N) + 1, by omega, ?_⟩
      rw [hpt, ite_eq_right (by omega), show (2 * (a % N) + 1) / 2 = a % N by omega, Nat.mod_mod]
      exact h
  -- the clockwise successor
  have hNext : ∀ k, 2 * N ≤ k → cwNext T (pt (k + 1)) = pt k := by
    intro k hk
    have hk1 := hCW k (k + 1) (by omega) (by omega)
    have hpos := hmono (Nat.lt_succ_self k)
    apply fc_next_eq hC
    · refine Finset.mem_erase.2 ⟨fun h => ?_, (hE k).1⟩
      rw [h] at hk1
      unfold cw at hk1
      rw [sub_self, toIcoMod_apply_left] at hk1
      linarith
    · intro z hz
      obtain ⟨hzne, hzT⟩ := Finset.mem_erase.1 hz
      obtain ⟨j₀, hj₀, rfl⟩ := hcov z hzT
      have hd := Nat.div_add_mod (k + 1 - j₀) (2 * N)
      have hm := Nat.mod_lt (k + 1 - j₀) (by omega : 0 < 2 * N)
      obtain ⟨j, hj⟩ : ∃ j, j = j₀ + 2 * N * ((k + 1 - j₀) / (2 * N)) := ⟨_, rfl⟩
      have hj1 : j ≤ k + 1 := by omega
      have hj2 : k + 1 < j + 2 * N := by omega
      have hpj : pt j = pt j₀ := by rw [hj]; exact (hper _ _).1
      have hjk : j ≠ k + 1 := fun h => hzne (by rw [← hpj, h])
      rw [← hpj, hk1, hCW j (k + 1) (by omega) hj2]
      have := hmono.monotone (by omega : j ≤ k)
      linarith
  -- the clockwise sequence descends along `pt`
  have hSeq : ∀ i K, i + 2 * N ≤ K → cwSeq T (pt K) i = pt (K - i) := by
    intro i
    induction i with
    | zero => intro K _; simp [cwSeq]
    | succ i ih =>
      intro K hK
      rw [fc_seq_succ, ih K (by omega), show K - i = K - (i + 1) + 1 by omega,
        hNext _ (by omega)]
  -- assembly
  obtain ⟨j₀, hj₀, hx0⟩ := hcov x hx
  obtain ⟨q, hq⟩ : ∃ q, q = (j₀ + 1) % 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, 2 * h = j₀ + 2 * N - q - 1 := ⟨(j₀ + 2 * N - q - 1) / 2, by omega⟩
  refine ⟨q, h, by omega, ?_⟩
  intro l k hk
  obtain ⟨A, hA⟩ : ∃ A, A = N * l := ⟨_, rfl⟩
  have hAl : l ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_left l (by omega)
  have hm : 2 * N * (2 * l + 3) = 4 * A + 6 * N := by rw [hA]; ring
  have hm2 : 2 * N * (l + 2) = 2 * A + 4 * N := by rw [hA]; ring
  have hsub : (N - 1) * l = A - l := by rw [hA, Nat.sub_one_mul]
  have hPK : pt (j₀ + 2 * N * (2 * l + 3)) = x := by rw [(hper _ _).1, hx0]
  rw [← hPK, hSeq _ _ (by omega)]
  have hmem := (hE (j₀ + 2 * N * (2 * l + 3) - (2 * l + q + k))).2
  have hidx : 2 * ((j₀ + 2 * N * (2 * l + 3) - (2 * l + q + k)) / 2) + p =
      (2 * (h + (N - 1) * l) + p) + T.card * (l + 2) := by
    rw [hN, hm2, hm, hsub]; omega
  rw [hidx, supUnique_edge_mod o ρ φ hn0 (Nat.add_mul_mod_self_left _ _ _)] at hmem
  exact hmem

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
