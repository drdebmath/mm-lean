module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairHalfTurn
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiAdj
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob

@[expose] public section

/-! # The two supporting octagons for a sliding companion completion (#2147) -/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Data for interpolating between the given completion and its half-turn about the common
disk centre. The centres may differ but the octagons have the same radius and phase. -/
def D8QEndpoints (a b E : Fin 8 → P) (movers : Finset (Fin 8)) : Prop :=
  ∃ (side : Fin 8 → Bool) (b₁ : Fin 8 → P) (o₀ o₁ : P) (ρ φ : ℝ)
      (p : ℕ) (edge : Fin 8 → Fin 4),
    0 < ρ ∧
    (∀ j, (Finset.univ.filter fun i => edge i = j).card = 2) ∧
    (∀ i, b i ∈ supEdge o₀ ρ φ 8 (2 * (edge i).val + p) ∧
      b₁ i ∈ supEdge o₁ ρ φ 8 (2 * (edge i).val + p)) ∧
    (∀ i ∉ movers, b₁ i = a i) ∧
    (∀ i ∈ movers, ∃ k : ℝ, 0 ≤ k ∧ b₁ i - E i = k • (a i - E i)) ∧
    (∀ i ∈ movers, ∀ j ∈ movers, side i = side j →
      dist (b i) (E i) = dist (b j) (E j)) ∧
    (∀ i ∈ movers, ∀ j ∈ movers, side i ≠ side j →
      dist (b₁ i) (E i) = dist (b j) (E j)) ∧
    let c := center (Finset.univ.image a)
    (∀ i, ∃ s u : ℝ, 0 < s ∧ 0 < u ∧
      b i - c = s • (a i - c) ∧ b₁ i - c = u • (a i - c)) ∧
    ∀ (i j : Fin 8) (s u : ℝ), 0 < s → 0 < u →
      s • (a i - c) = u • (a j - c) → i = j

/-- The half-turn about `c` sends the vertex `polyVertex o ρ φ 8 (j + 4)` to the vertex `polyVertex (c - (o - c)) ρ φ 8 j` of the octagon with the reflected centre, the same `ρ` and `φ`, and index `j`. -/
private theorem d8q_vertex_half_turn (c o : P) (ρ φ : ℝ) (j : ℕ) :
    c - (polyVertex o ρ φ 8 (j + 4) - c) =
      polyVertex (c - (o - c)) ρ φ 8 j := by
  unfold polyVertex
  have harg : φ + 2 * Real.pi * ((j + 4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) =
      (φ + 2 * Real.pi * (j : ℝ) / ((8 : ℕ) : ℝ)) + Real.pi := by
    push_cast
    ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi]
  ext i
  fin_cases i <;> simp <;> ring

/-- If `x` lies on the edge `supEdge o ρ φ 8 (j + 4)`, then its half-turn `c - (x - c)` about `c` lies on the corresponding edge `supEdge (c - (o - c)) ρ φ 8 j` of the octagon with the reflected centre `c - (o - c)`. -/
private theorem d8q_edge_half_turn (c o : P) (ρ φ : ℝ) (j : ℕ) {x : P}
    (hx : x ∈ supEdge o ρ φ 8 (j + 4)) :
    c - (x - c) ∈ supEdge (c - (o - c)) ρ φ 8 j := by
  change x ∈ segment ℝ (polyVertex o ρ φ 8 (j + 4))
    (polyVertex o ρ φ 8 (j + 4 + 1)) at hx
  change c - (x - c) ∈ segment ℝ (polyVertex (c - (o - c)) ρ φ 8 j)
    (polyVertex (c - (o - c)) ρ φ 8 (j + 1))
  rw [segment_eq_image] at hx ⊢
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨s, hs, ?_⟩
  rw [← d8q_vertex_half_turn c o ρ φ j, ← d8q_vertex_half_turn c o ρ φ (j + 1)]
  rw [show j + 1 + 4 = j + 4 + 1 by omega]
  module

/-- For injective `a`, if the image of `a` is not co-radial and positive scalars `s` and `u` give the same point on the rays from `center (Finset.univ.image a)` through `a i` and `a j`, then `i = j`. -/
private theorem d8q_ray_separation {a : Fin 8 → P} (ha : Function.Injective a)
    (hC : ¬ IsCoRadial (Finset.univ.image a)) (i j : Fin 8) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u)
    (he : s • (a i - center (Finset.univ.image a)) =
      u • (a j - center (Finset.univ.image a))) : i = j := by
  by_contra hne
  apply hC
  unfold IsCoRadial
  refine ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ _), a j,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hne (ha h), ?_⟩
  exact Or.inr (Or.inr ⟨s, u, hs, hu, he⟩)

/-- The edge normals four steps apart are opposite: for every `x`, the inner product of `x - o` with `polyEdgesNormal φ 8 (k + 4)` is the negation of its inner product with `polyEdgesNormal φ 8 k`. -/
private theorem d8q_normal_opposite (o : P) (φ : ℝ) (k : ℕ) (x : P) :
    inner ℝ (x - o) (polyEdgesNormal φ 8 (k + 4)) =
      -inner ℝ (x - o) (polyEdgesNormal φ 8 k) := by
  rw [pfs_nrm, pfs_nrm]
  have he : φ + Real.pi * (2 * ((k + 4 : ℕ) : ℝ) + 1) / ((8 : ℕ) : ℝ) =
      (φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)) + Real.pi := by
    push_cast
    ring
  rw [he, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- For `0 < ρ` and `l = k + 2` or `l = k + 6`, every `x` on `supEdge o ρ φ 8 l` has its projection on `polyEdgesNormal φ 8 k` bounded in absolute value by `ρ * Real.cos (3 * Real.pi / 8)`. -/
private theorem d8q_side_band (o : P) {ρ φ : ℝ} (hρ : 0 < ρ) (k l : ℕ)
    (hl : l = k + 2 ∨ l = k + 6) {x : P} (hx : x ∈ supEdge o ρ φ 8 l) :
    |inner ℝ (x - o) (polyEdgesNormal φ 8 k)| ≤ ρ * Real.cos (3 * Real.pi / 8) := by
  have hval (m : ℕ) : inner ℝ (polyVertex o ρ φ 8 (k + m) - o) (polyEdgesNormal φ 8 k) =
      ρ * Real.cos (Real.pi * (2 * (m : ℝ) - 1) / 8) := by
    rw [polyEdges_value]
    congr 2
    push_cast
    ring
  let B := ρ * Real.cos (3 * Real.pi / 8)
  have hB : 0 ≤ B := by
    apply mul_nonneg hρ.le
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : inner ℝ (polyVertex o ρ φ 8 (k + 2) - o) (polyEdgesNormal φ 8 k) = B := by
    rw [hval]
    congr 2
    ring
  have h3 : inner ℝ (polyVertex o ρ φ 8 (k + 3) - o) (polyEdgesNormal φ 8 k) = -B := by
    rw [hval, show Real.pi * (2 * ((3 : ℕ) : ℝ) - 1) / 8 = Real.pi - 3 * Real.pi / 8 by norm_num; ring,
      Real.cos_pi_sub]
    dsimp [B]
    ring
  have h6 : inner ℝ (polyVertex o ρ φ 8 (k + 6) - o) (polyEdgesNormal φ 8 k) = -B := by
    rw [hval, show Real.pi * (2 * ((6 : ℕ) : ℝ) - 1) / 8 = 3 * Real.pi / 8 + Real.pi by norm_num; ring,
      Real.cos_add_pi]
    dsimp [B]
    ring
  have h7 : inner ℝ (polyVertex o ρ φ 8 (k + 7) - o) (polyEdgesNormal φ 8 k) = B := by
    rw [hval, show Real.pi * (2 * ((7 : ℕ) : ℝ) - 1) / 8 = 2 * Real.pi - 3 * Real.pi / 8 by norm_num; ring,
      Real.cos_two_pi_sub]
  obtain ⟨s,t,hs,ht,hst,-,hproj⟩ := polyEdges_segment o (polyEdgesNormal φ 8 k) hx
  apply abs_le.mpr
  have hsB := mul_nonneg hs hB
  have htB := mul_nonneg ht hB
  have hsum : s * B + t * B = B := by rw [← add_mul, hst, one_mul]
  rcases hl with rfl | rfl
  · rw [show k + 2 + 1 = k + 3 by omega, h2, h3] at hproj
    rw [hproj]
    constructor <;> linarith
  · rw [show k + 6 + 1 = k + 7 by omega, h6, h7] at hproj
    rw [hproj]
    constructor <;> linarith

/-- The half-turns of two distinct co-edge points occupy the opposite marked edge, provided
both half-turns are on marked edges and the centre lies strictly inside the original edge line. -/
private theorem d8q_still_opposite (c o : P) {ρ φ : ℝ} (hρ : 0 < ρ)
    (k l m : ℕ) (hl : l % 2 = k % 2) (hm : m % 2 = k % 2)
    {x y : P} (hne : x ≠ y)
    (hx : x ∈ supEdge o ρ φ 8 k) (hy : y ∈ supEdge o ρ φ 8 k)
    (hxl : c - (x - c) ∈ supEdge o ρ φ 8 l)
    (hym : c - (y - c) ∈ supEdge o ρ φ 8 m)
    (hc : inner ℝ (c - o) (polyEdgesNormal φ 8 k) < ρ * Real.cos (Real.pi / 8)) :
    c - (x - c) ∈ supEdge o ρ φ 8 (k + 4) ∧
      c - (y - c) ∈ supEdge o ρ φ 8 (k + 4) := by
  let H := ρ * Real.cos (Real.pi / 8)
  let B := ρ * Real.cos (3 * Real.pi / 8)
  let N := fun z : P => inner ℝ (z - o) (polyEdgesNormal φ 8 k)
  let Q := fun z : P => inner ℝ (z - o) (polyEdgesNormal φ 8 (k + 2))
  let opp := fun z : P => c - (z - c)
  have hB : B < H := mul_lt_mul_of_pos_left
    (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hρ
  have hxN : N x = H := supUnique_sv_eq o ρ φ 8 k hx
  have hyN : N y = H := supUnique_sv_eq o ρ φ 8 k hy
  have hcN : N c < H := hc
  have hopp (z : P) : N (opp z) = 2 * N c - N z ∧ Q (opp z) = 2 * Q c - Q z := by
    have he : opp z - o = (2 : ℝ) • (c - o) - (z - o) := by unfold opp; module
    dsimp only [N, Q]
    constructor <;> rw [he, inner_sub_left, real_inner_smul_left]
  have hin (z : P) (hz : z ∈ supEdge o ρ φ 8 k) : |Q z| ≤ B := by
    have hz' : z ∈ supEdge o ρ φ 8 (k + 2 + 6) := by
      rwa [supUnique_edge_mod o ρ φ (by decide : 0 < 8)
        (show (k + 2 + 6) % 8 = k % 8 by omega)]
    exact d8q_side_band o hρ (k + 2) (k + 2 + 6) (Or.inr rfl) hz'
  have hxB := abs_le.mp (hin x hx)
  have hyB := abs_le.mp (hin y hy)
  have hex : N (opp x) = N (opp y) := by
    rw [(hopp x).1, (hopp y).1, hxN, hyN]
  have hneq : Q (opp x) ≠ Q (opp y) := by
    rw [(hopp x).2, (hopp y).2]
    intro h
    apply hne
    have hN : N x - N y = 0 := by rw [hxN, hyN, sub_self]
    have hQ : Q x - Q y = 0 := by linarith
    dsimp only [N, Q] at hN hQ
    rw [pfs_nrm, pfs_nrm] at hN
    rw [d8f_n2, d8f_n2] at hQ
    have hh := d8f_pq (a := φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ))
      (d0 := x.ofLp 0 - y.ofLp 0) (d1 := x.ofLp 1 - y.ofLp 1)
      (by linear_combination hN) (by linear_combination -hQ)
    exact pfs_ext (by linarith [hh.1]) (by linarith [hh.2])
  have hclass (z : P) (j : ℕ) (hzN : N z < H) (hj : j % 2 = k % 2)
      (hz : z ∈ supEdge o ρ φ 8 j) :
      (z ∈ supEdge o ρ φ 8 (k + 4) ∧ N z = -H) ∨
      (|N z| ≤ B ∧ (Q z = H ∨ Q z = -H)) := by
    have hm : j % 8 = k % 8 ∨ j % 8 = (k + 2) % 8 ∨
        j % 8 = (k + 4) % 8 ∨ j % 8 = (k + 6) % 8 := by omega
    rcases hm with he | he | he | he
    · rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8) he] at hz
      exact False.elim (hzN.ne (supUnique_sv_eq o ρ φ 8 k hz))
    · rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8) he] at hz
      exact Or.inr ⟨d8q_side_band o hρ k _ (Or.inl rfl) hz,
        Or.inl (supUnique_sv_eq o ρ φ 8 (k + 2) hz)⟩
    · rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8) he] at hz
      have heq := supUnique_sv_eq o ρ φ 8 (k + 4) hz
      rw [d8q_normal_opposite] at heq
      exact Or.inl ⟨hz, show N z = -H by change -N z = H at heq; linarith⟩
    · rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8) he] at hz
      have heq := supUnique_sv_eq o ρ φ 8 (k + 6) hz
      rw [show k + 6 = (k + 2) + 4 by omega, d8q_normal_opposite] at heq
      exact Or.inr ⟨d8q_side_band o hρ k _ (Or.inr rfl) hz,
        Or.inr (show Q z = -H by change -Q z = H at heq; linarith)⟩
  have hxo : N (opp x) < H := by rw [(hopp x).1, hxN]; linarith
  have hyo : N (opp y) < H := by rwa [← hex]
  rcases hclass (opp x) l hxo hl hxl with ⟨hxl', hxlN⟩ | ⟨hxlB, hxlQ⟩
  · rcases hclass (opp y) m hyo hm hym with ⟨hym', -⟩ | ⟨hymB, -⟩
    · exact ⟨hxl', hym'⟩
    · have := (abs_le.mp hymB).1
      exfalso
      linarith
  · rcases hclass (opp y) m hyo hm hym with ⟨-, hymN⟩ | ⟨-, hymQ⟩
    · have := (abs_le.mp hxlB).1
      exfalso
      linarith
    · exfalso
      rcases hxlQ with hxQ | hxQ <;> rcases hymQ with hyQ | hyQ
      · exact hneq (hxQ.trans hyQ.symm)
      · rw [(hopp x).2] at hxQ
        rw [(hopp y).2] at hyQ
        linarith [hxB.1, hyB.2]
      · rw [(hopp x).2] at hxQ
        rw [(hopp y).2] at hyQ
        linarith [hxB.2, hyB.1]
      · exact hneq (hxQ.trans hyQ.symm)

/-- Given `T ∈ pfsComp S M`, `S.card = 8`, `¬ IsHalfDisk S`, `¬ d8_nc S M T`, `(S \ M).card = 4`, and half-turn symmetry of the non-movers about `center S`, there are `o`, `ρ`, `φ`, `p` and `i` with `IsMarkedSupporting T o ρ φ p`, with `center S - o` orthogonal to `polyEdgesNormal φ 8 (2 * i + p)`, with two distinct non-movers on that edge, and with every non-mover on that edge or on the edge four steps further. -/
private theorem d8q_marked_frame {S M T : Finset P} (hT : T ∈ pfsComp S M)
    (h8 : S.card = 8) (hH : ¬ IsHalfDisk S) (hnc : ¬ d8_nc S M T)
    (hK : (S \ M).card = 4)
    (hsym : ∀ x ∈ S, x ∉ M →
      center S - (x - center S) ∈ S ∧ center S - (x - center S) ∉ M) :
    ∃ (o : P) (ρ φ : ℝ) (p i : ℕ), IsMarkedSupporting T o ρ φ p ∧
      let k := 2 * i + p
      inner ℝ (center S - o) (polyEdgesNormal φ 8 k) = 0 ∧
      (∃ x ∈ S \ M, ∃ y ∈ S \ M, x ≠ y ∧
        x ∈ supEdge o ρ φ 8 k ∧ y ∈ supEdge o ρ φ 8 k) ∧
      ∀ x ∈ S \ M, x ∈ supEdge o ρ φ 8 k ∨ x ∈ supEdge o ρ φ 8 (k + 4) := by
  have hc8 : T.card = 8 := (pfs_card hT).trans h8
  obtain ⟨-, o, ρ, φ, p, hms⟩ := hT.1
  obtain ⟨i, x, y, hxS, hyS, hxM, hyM, hx, hy, hne⟩ :
      ∃ (i : ℕ) (x y : P), x ∈ S ∧ y ∈ S ∧ x ∉ M ∧ y ∉ M ∧
        x ∈ supEdge o ρ φ T.card (2 * i + p) ∧ y ∈ supEdge o ρ φ T.card (2 * i + p) ∧ x ≠ y := by
    by_contra! h
    exact hnc ⟨o, ρ, φ, p, hms, h⟩
  rw [hc8] at hx hy
  let k := 2 * i + p
  let opp := fun z : P => center S - (z - center S)
  obtain ⟨hx'S, hx'M⟩ := hsym x hxS hxM
  obtain ⟨hy'S, hy'M⟩ := hsym y hyS hyM
  have hkeep (z : P) (hzS : z ∈ S) (hzM : z ∉ M) : z ∈ T := by
    obtain ⟨-, g, -, hTe, hfix, -⟩ := hT
    rw [hTe]
    exact Finset.mem_image.mpr ⟨z, hzS, hfix z hzS hzM⟩
  obtain ⟨l, hl⟩ := supUnique_cover (by omega : 6 ≤ T.card) hms (hkeep _ hx'S hx'M)
  obtain ⟨m, hm⟩ := supUnique_cover (by omega : 6 ≤ T.card) hms (hkeep _ hy'S hy'M)
  rw [hc8] at hl hm
  have hc := pfs_inside (by omega : 6 ≤ S.card) hH hT hms k
  rw [hc8] at hc
  obtain ⟨hx', hy'⟩ := d8q_still_opposite (center S) o hms.1 k (2 * l + p) (2 * m + p)
    (by dsimp [k]; omega) (by dsimp [k]; omega) hne hx hy hl hm hc
  refine ⟨o, ρ, φ, p, i, hms, ?_, ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxM⟩, y, Finset.mem_sdiff.mpr ⟨hyS, hyM⟩, hne, hx, hy⟩, ?_⟩
  · have h₀ := supUnique_sv_eq o ρ φ 8 k hx
    have h₁ := supUnique_sv_eq o ρ φ 8 (k + 4) hx'
    rw [d8q_normal_opposite] at h₁
    have he : opp x - o = (2 : ℝ) • (center S - o) - (x - o) := by unfold opp; module
    change -inner ℝ (opp x - o) (polyEdgesNormal φ 8 k) = _ at h₁
    rw [he, inner_sub_left, real_inner_smul_left] at h₁
    linarith
  · intro z hz
    have hopp {u v : P} (hu : u ∈ supEdge o ρ φ 8 k)
        (hv : v ∈ supEdge o ρ φ 8 (k + 4)) : u ≠ v := by
      intro he
      rw [← he] at hv
      have hh := supUnique_idx o φ (by decide : 3 ≤ 8) (by decide : 2 ∣ 8) hms.1
        (by omega : (k + 4) % 2 = k % 2) hu hv
      omega
    by_contra! h
    have hz0 : z ≠ x := fun e => h.1 (e ▸ hx)
    have hz1 : z ≠ y := fun e => h.1 (e ▸ hy)
    have hz2 : z ≠ opp x := fun e => h.2 (e ▸ hx')
    have hz3 : z ≠ opp y := fun e => h.2 (e ▸ hy')
    have hxy' : opp x ≠ opp y := fun e => hne (sub_left_inj.mp (sub_right_inj.mp e))
    exact d8f_five hK hz (Finset.mem_sdiff.mpr ⟨hxS,hxM⟩)
      (Finset.mem_sdiff.mpr ⟨hyS,hyM⟩) (Finset.mem_sdiff.mpr ⟨hx'S,hx'M⟩)
      (Finset.mem_sdiff.mpr ⟨hy'S,hy'M⟩) hz0 hz1 hz2 hz3 hne
      (hopp hx hx') (hopp hx hy') (hopp hy hx') (hopp hy hy') hxy'

/-- From the injective enumerations `a` and `b`, the job `hjob`, class `2`, the prescribed ends `E` for movers, pre-regularity of `b`, fixed non-movers, and mover segments, the let-bound sets `S`, `M` and `T` satisfy `T ∈ pfsComp S M`, equal centres and radii, `OnSEC S` for non-movers, `M` is an `analogyClass` of some `z ∈ S`, and each `b i` lies on a positive scalar ray from `center S` through `a i`. -/
private theorem d8q_index_data {a b E : Fin 8 → P} {movers : Finset (Fin 8)} {dir : Bool}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hjob : cautiousJob stdWalker stdFinish (Finset.univ.image a) = some (dir, movers.image a))
    (h2 : ucfClass (Finset.univ.image a) = 2)
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    (hpre : IsPreRegular (Finset.univ.image b))
    (hfix : ∀ i ∉ movers, b i = a i)
    (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))
    (hoff : ∀ i ∈ movers, a i ≠ E i) :
    let S := Finset.univ.image a
    let M := movers.image a
    let T := Finset.univ.image b
    T ∈ pfsComp S M ∧ center T = center S ∧ radius T = radius S ∧
    (∀ x ∈ S, x ∉ M → OnSEC S x) ∧ (∃ z ∈ S, M = analogyClass S z) ∧
    ∀ i, ∃ s : ℝ, 0 < s ∧ b i - center S = s • (a i - center S) := by
  dsimp only
  let S := Finset.univ.image a
  let M := movers.image a
  let T := Finset.univ.image b
  have haS (i : Fin 8) : a i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have haM (i : Fin 8) : a i ∈ M ↔ i ∈ movers := by
    constructor
    · rintro h
      obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp h
      exact ha hj' ▸ hj
    · exact Finset.mem_image_of_mem _
  have h8 : S.card = 8 := by
    rw [Finset.card_image_of_injective _ ha]
    simp
  have h5 : 5 < S.card := by omega
  change cautiousJob stdWalker stdFinish S = some (dir, M) at hjob
  change ucfClass S = 2 at h2
  have hC := (pcd_job hjob).2
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hS : S.Nonempty := ⟨a 0, haS 0⟩
  have hR := pcd_radius_pos hS hcen
  have hMS : M ⊆ S := Finset.image_subset_image (Finset.subset_univ _)
  have hno : dir = true → ∀ x ∈ M, ¬ OnSEC S x := by
    intro hd x hx he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    apply hoff i hi
    rw [hE i hi, hd, d8_end, ite_eq_left rfl, mlg_foot_self hR he]
  have hst : ∀ x ∈ S, x ∉ M → OnSEC S x := by
    rcases (dbf_job h5 hC h2 hjob).2.2 with ⟨hd, x, hx, he⟩ | h
    · exact (hno hd x hx he).elim
    · exact h.1
  have hMc : ∃ z ∈ S, M = analogyClass S z := by
    rcases (dbf_job h5 hC h2 hjob).2.2 with ⟨hd, x, hx, he⟩ | ⟨-, h | h⟩
    · exact (hno hd x hx he).elim
    · have hz : ∀ i, i ∉ movers := fun i hi => by
        have hh := (haM i).2 hi
        rw [h] at hh
        exact Finset.notMem_empty _ hh
      have he : b = a := funext fun i => hfix i (hz i)
      have hp : IsPreRegular S := by simpa [T, S, he] using hpre
      exfalso
      unfold cautiousJob at hjob
      dsimp only at hjob
      split_ifs at hjob
    · exact h
  let g := fun x : P => if h : ∃ i, a i = x then b h.choose else b 0
  have hg (i : Fin 8) : g (a i) = b i := by
    have h : ∃ j, a j = a i := ⟨i,rfl⟩
    simp only [g, dite_eq_left h, ha h.choose_spec]
  have hginj : Set.InjOn g S := by
    intro x hx y hy hxy
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hg, hg] at hxy
    rw [hb hxy]
  have hT : T = S.image g := by
    dsimp only [T,S]
    rw [Finset.image_image]
    exact congrArg (fun f : Fin 8 → P => Finset.univ.image f) (funext fun i => (hg i).symm)
  have hgfix : ∀ x ∈ S, x ∉ M → g x = x := by
    rintro x hx hxm
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    rw [hg, hfix i (fun hi => hxm ((haM i).2 hi))]
  have hgseg : ∀ x ∈ M, g x ∈ segment ℝ x (if dir then foot S x else antiFoot S x) := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [hg]
    change b i ∈ segment ℝ (a i) (d8_end S dir (a i))
    rw [← hE i hi]
    exact hseg i hi
  obtain ⟨hTp, hc, hrad⟩ := dbf_sed h5 hC h2 hjob ⟨hpre, g, hginj, hT, hgfix, hgseg⟩
  have hmod : (if dir then M.filter (fun x => ¬ OnSEC S x) else M) = M := by
    by_cases hd : dir = true
    · simp only [hd, ↓reduceIte]
      exact Finset.filter_eq_self.mpr (hno hd)
    · simp only [hd, ↓reduceIte, Bool.false_eq_true]
  rw [hmod] at hTp
  refine ⟨hTp, hc, hrad, hst, hMc, fun i => ?_⟩
  by_cases hi : i ∈ movers
  · have hdi : 0 < dist (a i) (center S) := dist_pos.mpr fun h => hcen (h ▸ haS i)
    let l := (if dir then radius S else radius S / 3) / dist (a i) (center S)
    have hl : 0 < l := by by_cases hd : dir = true <;> simp [l, hd, hR, hdi]
    have ht : (if dir then foot S (a i) else antiFoot S (a i)) =
        center S + l • (a i - center S) := by
      by_cases hd : dir = true <;> simp [l, hd, foot, antiFoot]
    have hs : b i ∈ segment ℝ (a i) (center S + l • (a i - center S)) := by
      rw [← ht]
      simpa only [hg i] using hgseg _ ((haM i).2 hi)
    obtain ⟨t, ht0, ht1, he⟩ := dbs_seg hs
    refine ⟨(1 - t) + t * l, ?_, he⟩
    rcases ht0.eq_or_lt with ht | ht
    · simp [← ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1) (mul_pos ht hl)
  · rw [hfix i hi]
    exact ⟨1, one_pos, by rw [one_smul]⟩

/-- For injective `b` and `IsMarkedSupporting (Finset.univ.image b) o ρ φ p`, there is `edge : Fin 8 → Fin 4` taking each value exactly twice and putting `b i` on `supEdge o ρ φ 8 (2 * (edge i).val + p)` for every `i`. -/
private theorem d8q_edge_indices {b : Fin 8 → P} (hb : Function.Injective b)
    {o : P} {ρ φ : ℝ} {p : ℕ} (hms : IsMarkedSupporting (Finset.univ.image b) o ρ φ p) :
    ∃ edge : Fin 8 → Fin 4, (∀ j, (Finset.univ.filter fun i => edge i = j).card = 2) ∧
      ∀ i, b i ∈ supEdge o ρ φ 8 (2 * (edge i).val + p) := by
  have hc8 : (Finset.univ.image b).card = 8 := by
    rw [Finset.card_image_of_injective _ hb]
    simp
  have hmem (i : Fin 8) : b i ∈ Finset.univ.image b := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hh : ∀ i : Fin 8, ∃ j : Fin 4, b i ∈ supEdge o ρ φ 8 (2 * j.val + p) := by
    intro i
    obtain ⟨j, hj⟩ := supUnique_cover (by omega : 6 ≤ (Finset.univ.image b).card) hms (hmem i)
    rw [hc8] at hj
    refine ⟨⟨j % 4, Nat.mod_lt j (by decide)⟩, ?_⟩
    rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8)
      (show (2 * (j % 4) + p) % 8 = (2 * j + p) % 8 by omega)]
    exact hj
  choose edge hedge using hh
  refine ⟨edge, fun j => ?_, hedge⟩
  have hfilter : (Finset.univ.filter fun i => edge i = j).image b =
      (Finset.univ.image b).filter (fun x => x ∈ supEdge o ρ φ 8 (2 * j.val + p)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨⟨i,rfl⟩, hedge i⟩
    · rintro ⟨⟨i,rfl⟩, hi⟩
      refine ⟨i, Fin.ext ?_, rfl⟩
      have he := supUnique_idx o φ (by decide : 3 ≤ 8) (by decide : 2 ∣ 8) hms.1
        (by omega : (2 * j.val + p) % 2 = (2 * (edge i).val + p) % 2) (hedge i) hi
      have hlt := (edge i).isLt
      have hlt' := j.isLt
      omega
  have he := (hms.2.2 j.val).1
  unfold EdgePair at he
  rw [hc8] at he
  change _ = 2
  rw [← Finset.card_image_of_injective _ hb, hfilter]
  exact he


/-- For `S.card = 8`, `¬ IsCoRadial S`, `¬ IsHalfDisk S` and `center S ∉ S`, the let-bound `A := footSet S` has `A.card = 8`, is valid, has the centre and radius of `S`, every point of `A` is on the SEC of `A`, each `foot S x` lies on a positive ray from `center S` through `x`, and `alphaSeq` is preserved under `foot S`. -/
private theorem d8q_foot_data {S : Finset P} (h8 : S.card = 8)
    (hC : ¬ IsCoRadial S) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) :
    let A := footSet S
    A.card = 8 ∧ IsValid A ∧ center A = center S ∧ radius A = radius S ∧
      (∀ z ∈ A, OnSEC A z) ∧
      (∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ foot S x - center S = t • (x - center S)) ∧
      (∀ x ∈ S, alphaSeq A (foot S x) = alphaSeq S x) := by
  dsimp only
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hr := pcd_radius_pos hS hc
  have hcr := eqc_foot_sed hS hc
  have hon : ∀ z ∈ footSet S, OnSEC S z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ft_foot_onSEC hr.le (fun h => hc (h ▸ hx))
  have hCT : ¬ IsCoRadial (footSet S) := fc_noCoRad_onSEC hon
  have hpos (x : P) (hx : x ∈ S) : 0 < radius S / dist x (center S) :=
    div_pos hr (dist_pos.mpr (fun h => hc (h ▸ hx)))
  have hinj : Set.InjOn (foot S) S := by
    intro x hx y hy hxy
    by_contra hne
    apply hC
    refine ⟨x,hx,y,hy,hne,Or.inr (Or.inr ⟨_,_,hpos x hx,hpos y hy,?_⟩)⟩
    rw [← ft_foot_sub, ← ft_foot_sub, hxy]
  have h8A : (footSet S).card = 8 := by
    rw [footSet, Finset.card_image_of_injOn hinj, h8]
  have hHA : ¬ IsHalfDisk (footSet S) := by
    rintro ⟨v,hv0,hv⟩
    apply hH
    refine ⟨v,hv0,fun x hx => ?_⟩
    have h := hv (foot S x) (Finset.mem_image_of_mem _ hx)
    rw [hcr.1, ft_foot_sub, ft_cross_smul] at h
    by_contra! hh
    exact (not_lt_of_ge h) (mul_pos (hpos x hx) hh)
  have hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ foot S x - center S = t • (x - center S) :=
    fun x hx => ⟨_,hpos x hx,ft_foot_sub x⟩
  refine ⟨h8A, ⟨by omega,hCT,hHA,Or.inr (ft_waiting hr hon hcr)⟩, hcr.1,hcr.2,
    fun x hx => ?_,hray, fun x hx => pcd_alpha rfl hinj hcr.1 hCT hray hx⟩
  unfold OnSEC
  rw [hcr.1, hcr.2]
  exact hon x hx

/-- For a set `A` with `A.card = 8`, `¬ IsCoRadial A`, `period A = 4` and every point on the SEC, the let-bound half-turn `y := center A - (x - center A)` of `x ∈ A` is again in `A`, has the same `alphaSeq A` value as `x`, and equals `cwSeq A x 4`. -/
private theorem d8q_sec_half_turn {A : Finset P} (h8 : A.card = 8) (hC : ¬ IsCoRadial A)
    (hperiod : period A = 4) (hon : ∀ x ∈ A, OnSEC A x) {x : P} (hx : x ∈ A) :
    let y := center A - (x - center A)
    y ∈ A ∧ alphaSeq A y = alphaSeq A x ∧ cwSeq A x 4 = y := by
  dsimp only
  have hg : 0 < radius A := by
    obtain ⟨p,hp,q,hq,hn⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact radius_pos hp hq hn
  have hc : x ≠ center A := by
    intro he
    have hh := hon x hx
    change dist x (center A) = radius A at hh
    rw [he, dist_self] at hh
    exact hg.ne' hh.symm
  obtain ⟨h₄, -, -, -⟩ := p4e_rot hC hperiod hx
  let y := cwSeq A x 4
  have hy : y ∈ A := fc_seq_mem hx _
  have hθ := p4s_gap (by omega : 5 < A.card) hC (m := 2) (by omega)
    hx h₄ 1 (by omega)
  have hθ' : cw (center A) x y = Real.pi := by
    change cw (center A) x (cwSeq A x (4 * 1)) = _
    rw [hθ]
    norm_num
  have hn : ‖y - center A‖ = ‖(center A - (x - center A)) - center A‖ := by
    rw [show center A - (x - center A) - center A = -(x - center A) by abel,
      norm_neg, ← dist_eq_norm, ← dist_eq_norm]
    exact (hon y hy).trans (hon x hx).symm
  have he := mlg_eq_of_cw hn (hθ'.trans (mht_cw_pi hc).symm)
  rw [← he]
  exact ⟨hy, by dsimp [y]; rw [p4s_alpha_rot hC hx, h₄], rfl⟩

/-- For a set `A` with `A.card = 8`, `¬ IsCoRadial A`, `period A = 4` and every point on the SEC, if `x` and `y` are in `A` with equal `alphaSeq A` values, then `y = x` or `y` is the half-turn `center A - (x - center A)` of `x`. -/
private theorem d8q_equal_alpha {A : Finset P} (h8 : A.card = 8) (hC : ¬ IsCoRadial A)
    (hp : period A = 4) (hon : ∀ z ∈ A, OnSEC A z)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (he : alphaSeq A x = alphaSeq A y) :
    y = x ∨ y = center A - (x - center A) := by
  obtain ⟨i, hi, rfl⟩ := p4s_seq_surj hC hx hy
  obtain ⟨h4,h1,h2,h3⟩ := p4e_rot hC hp hx
  rw [p4s_alpha_rot hC hx] at he
  have hr := dba_rot_ne h4 h1 h2 h3 (a := i) (b := 0) (by simpa using he.symm)
  have hi' : i = 0 ∨ i = 4 := by omega
  rcases hi' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (d8q_sec_half_turn h8 hC hp hon hx).2.2

/-- The squared norm of `v` is the sum of the squared projections of `v` on the edge normals `polyEdgesNormal φ 8 k` and `polyEdgesNormal φ 8 (k + 2)`. -/
private theorem d8q_norm_proj (v : P) (φ : ℝ) (k : ℕ) :
    ‖v‖ ^ 2 = inner ℝ v (polyEdgesNormal φ 8 k) ^ 2 +
      inner ℝ v (polyEdgesNormal φ 8 (k + 2)) ^ 2 := by
  have hN := pfs_nrm v 0 φ 8 k
  have hQ := d8f_n2 v 0 φ k
  rw [sub_zero] at hN hQ
  simp only [PiLp.zero_apply, sub_zero] at hN hQ
  rw [hN, hQ, p4e_normsq]
  let α := φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)
  change _ = (v.ofLp 0 * Real.cos α + v.ofLp 1 * Real.sin α)^2 +
    (-v.ofLp 0 * Real.sin α + v.ofLp 1 * Real.cos α)^2
  linear_combination - (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq α

private theorem d8q_proj_inj {v w : P} {φ : ℝ} {k : ℕ}
    (hN : inner ℝ v (polyEdgesNormal φ 8 k) = inner ℝ w (polyEdgesNormal φ 8 k))
    (hQ : inner ℝ v (polyEdgesNormal φ 8 (k + 2)) = inner ℝ w (polyEdgesNormal φ 8 (k + 2))) :
    v = w := by
  have he := d8q_norm_proj (v - w) φ k
  rw [inner_sub_left, inner_sub_left, hN, hQ] at he
  have hzero : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem d8q_reflect_proj (c z : P) (φ : ℝ) (k : ℕ) :
    let n := polyEdgesNormal φ 8 k
    let u := polyEdgesNormal φ 8 (k + 2)
    dot n n = 1 ∧
    inner ℝ (reflect c n z - c) n = inner ℝ (z - c) n ∧
    inner ℝ (reflect c n z - c) u = -inner ℝ (z - c) u := by
  dsimp only
  let n := polyEdgesNormal φ 8 k
  let u := polyEdgesNormal φ 8 (k + 2)
  let α := φ + Real.pi * (2 * (k : ℝ) + 1) / ((8 : ℕ) : ℝ)
  have hn0 : n.ofLp 0 = Real.cos α := rfl
  have hn1 : n.ofLp 1 = Real.sin α := rfl
  have hn : dot n n = 1 := by
    unfold dot
    rw [hn0, hn1]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hnu : inner ℝ n u = 0 := by
    have h := d8f_n2 n 0 φ k
    rw [sub_zero] at h
    simp only [PiLp.zero_apply, sub_zero] at h
    change inner ℝ n u = -(n.ofLp 0) * Real.sin α + n.ofLp 1 * Real.cos α at h
    rw [h,hn0,hn1]
    ring
  change dot n n = 1 ∧
    inner ℝ (reflect c n z - c) n = inner ℝ (z - c) n ∧
    inner ℝ (reflect c n z - c) u = _
  have h : reflect c n z - c = (2 * inner ℝ (z - c) n) • n - (z-c) := by
    unfold reflect
    rw [hn,div_one,p4e_inner]
    unfold dot
    abel
  have hnn : inner ℝ n n = 1 := by rw [p4e_inner]; exact hn
  refine ⟨hn, ?_, ?_⟩
  · rw [h,inner_sub_left,real_inner_smul_left,hnn]
    ring
  · rw [h,inner_sub_left,real_inner_smul_left,hnu]
    ring

private theorem d8q_axis_frame {A : Finset P} (h8 : A.card = 8) (hA : IsValid A)
    (hperiod : period A = 4) (hon : ∀ x ∈ A, OnSEC A x)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hmu : mu A x = mu A y)
    (φ : ℝ) (k : ℕ) (hN : inner ℝ (x - center A) (polyEdgesNormal φ 8 k) =
      inner ℝ (y - center A) (polyEdgesNormal φ 8 k))
    (hxN : 0 < inner ℝ (x - center A) (polyEdgesNormal φ 8 k)) :
    ∃ F : Frame, A.image F.toLocal = A ∧
      ∀ z, F.toLocal z = reflect (center A) (polyEdgesNormal φ 8 k) z := by
  let c := center A
  let n := polyEdgesNormal φ 8 k
  let u := polyEdgesNormal φ 8 (k + 2)
  have hrev : betaSeq A x = alphaSeq A y := by
    rcases dba_mu hmu with he | he
    · rcases d8q_equal_alpha h8 hA.2.1 hperiod hon hx hy he with h | h
      · exact (hne h.symm).elim
      · rw [h,show c - (x - c) - c = -(x-c) by abel,inner_neg_left] at hN
        linarith
    · simpa only [betaSeq, List.reverse_reverse] using congrArg List.reverse he
  have hnorm : ‖x - c‖ = ‖y - c‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hon x hx).trans (hon y hy).symm
  have hQ : inner ℝ (y-c) u = -inner ℝ (x-c) u := by
    have hx' := d8q_norm_proj (x-c) φ k
    have hy' := d8q_norm_proj (y-c) φ k
    change ‖x-c‖ ^ 2 = inner ℝ (x-c) n ^ 2 + inner ℝ (x-c) u ^ 2 at hx'
    change ‖y-c‖ ^ 2 = inner ℝ (y-c) n ^ 2 + inner ℝ (y-c) u ^ 2 at hy'
    rw [hnorm,hN] at hx'
    have hs := hx'.symm.trans hy'
    have hd := sq_eq_sq_iff_eq_or_eq_neg.mp (show inner ℝ (y-c) u ^ 2 =
        inner ℝ (x-c) u ^ 2 by linarith)
    rcases hd with he | he
    · exact (hne (sub_left_inj.mp (d8q_proj_inj hN he.symm))).elim
    · exact he
  obtain ⟨hn,hnx,hqx⟩ := d8q_reflect_proj c x φ k
  let F := mlgFrame c (mlgRef n n) (mlgRef_orth (show dot n n ≠ 0 by rw [hn]; norm_num) rfl)
  have hF (z : P) : F.toLocal z = reflect c n z := mlgRef_reflect (by rw [hn]; norm_num) z
  have hFx : F.toLocal x = y := by
    rw [hF]
    exact sub_left_inj.mp (d8q_proj_inj (hnx.trans hN) (hqx.trans hQ.symm))
  have hμ := alphaSeq_frame F ⟨x,hx⟩ hA.2.1 hx
  rw [ite_eq_right (show ¬ 0 < F.R.det from mlgRef_det (by rw [hn]; norm_num) rfl),
    hFx,hrev] at hμ
  exact ⟨F,lcl_close hA hon hx hy _ _ hFx hμ,hF⟩


private theorem d8q_radial_dist {a x c : P} {D t : ℝ}
    (ha : a ≠ c) (ht : 0 < t) (hx : x - c = t • (a-c)) :
    dist x (c + (D / dist a c) • (a-c)) = |dist x c - D| := by
  have hd : 0 < dist a c := dist_pos.mpr ha
  have he : x - (c + (D / dist a c) • (a-c)) =
      (t - D / dist a c) • (a-c) := by
    calc
      _ = (x-c) - (D / dist a c) • (a-c) := by module
      _ = _ := by rw [hx,sub_smul]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,← dist_eq_norm,dbs_dist ht.le hx]
  calc
    |t - D / dist a c| * dist a c = |(t - D / dist a c) * dist a c| := by
      rw [abs_mul, abs_of_pos hd]
    _ = |t * dist a c - D| := by rw [sub_mul,div_mul_cancel₀ _ hd.ne']

private theorem d8q_radial_coefficient {a x c : P} {D t : ℝ}
    (ha : a ≠ c) (ht : 0 < t) (hx : x - c = t • (a-c))
    (hoff : a ≠ c + (D / dist a c) • (a-c))
    (hbound : (dist a c ≤ D ∧ dist x c ≤ D) ∨ (D ≤ dist a c ∧ D ≤ dist x c)) :
    ∃ k : ℝ, 0 ≤ k ∧ x - (c + (D / dist a c) • (a-c)) =
      k • (a - (c + (D / dist a c) • (a-c))) := by
  let d := dist a c
  let e := D / d
  have hd : 0 < d := dist_pos.mpr ha
  have he : e * d = D := div_mul_cancel₀ _ hd.ne'
  have hne : 1 - e ≠ 0 := by
    intro h
    have h' : e = 1 := by linarith
    apply hoff
    change a = c + e • (a-c)
    rw [h',one_smul]
    abel
  refine ⟨(t-e)/(1-e), ?_, ?_⟩
  · have hxD : dist x c = t * d := dbs_dist ht.le hx
    rcases hbound with ⟨ha',hx'⟩ | ⟨ha',hx'⟩
    · change d ≤ D at ha'
      have h₁ : t ≤ e := by
        exact le_of_mul_le_mul_right (by linarith : t * d ≤ e * d) hd
      have h₂ : 1 ≤ e := (le_div_iff₀ hd).2 (by simpa using ha')
      exact div_nonneg_of_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₂)
    · change D ≤ d at ha'
      have h₁ : e ≤ t := by
        exact le_of_mul_le_mul_right (by linarith : e * d ≤ t * d) hd
      have h₂ : e ≤ 1 := (div_le_iff₀ hd).2 (by simpa using ha')
      exact div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  · change x - (c + e • (a-c)) = _ • (a - (c + e • (a-c)))
    have hxe : x - (c + e • (a-c)) = (t-e) • (a-c) := by
      calc
        _ = (x-c) - e • (a-c) := by module
        _ = _ := by rw [hx,sub_smul]
    have hae : a - (c + e • (a-c)) = (1-e) • (a-c) := by module
    rw [hxe,hae,smul_smul,div_mul_cancel₀ _ hne]


set_option maxHeartbeats 4000000 in
theorem d8q_endpoints {a b : Fin 8 → P} (ha : Function.Injective a)
    {movers : Finset (Fin 8)} {dir : Bool} {E : Fin 8 → P}
    (hjob : cautiousJob stdWalker stdFinish (Finset.univ.image a) = some (dir, movers.image a))
    (h2 : ucfClass (Finset.univ.image a) = 2)
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    (hpre : IsPreRegular (Finset.univ.image b)) (hb : Function.Injective b)
    (hfix : ∀ i ∉ movers, b i = a i)
    (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))
    (hnc : ¬ d8_nc (Finset.univ.image a) (movers.image a) (Finset.univ.image b))
    (hoff : ∀ i ∈ movers, a i ≠ E i) :
    D8QEndpoints a b E movers := by
  classical
  let S := Finset.univ.image a
  let M := movers.image a
  let T := Finset.univ.image b
  let c := center S
  let A := footSet S
  let P0 := fun i => foot S (a i)
  let H := fun x : P => c - (x-c)
  have haS (i : Fin 8) : a i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have haM (i : Fin 8) : a i ∈ M ↔ i ∈ movers := by
    constructor
    · rintro h
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
      exact ha hji ▸ hj
    · exact Finset.mem_image_of_mem _
  have hbT (i : Fin 8) : b i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h8 : S.card = 8 := by
    change (Finset.univ.image a).card = 8
    rw [Finset.card_image_of_injective _ ha]
    simp
  have hT8 : T.card = 8 := by
    change (Finset.univ.image b).card = 8
    rw [Finset.card_image_of_injective _ hb]
    simp
  have h5 : 5 < S.card := by omega
  have hC : ¬ IsCoRadial S := (pcd_job hjob).2
  have hcen : c ∉ S := (pcd_job hjob).1
  have hH : ¬ IsHalfDisk S := by
    change cautiousJob stdWalker stdFinish S = some (dir, M) at hjob
    intro hh
    unfold cautiousJob at hjob
    dsimp only at hjob
    split_ifs at hjob
  have hR : 0 < radius S := pcd_radius_pos ⟨a 0,haS 0⟩ hcen
  have hac (i : Fin 8) : a i ≠ c := fun h => hcen (h ▸ haS i)
  obtain ⟨hTp,hc,hrad,hstill,hMc,hbr⟩ := d8q_index_data ha hb hjob h2 hE hpre hfix hseg hoff
  change center T = c at hc
  change radius T = radius S at hrad
  obtain ⟨hK,hsym⟩ := d8_still_symm h8 hC h2
    (Finset.image_subset_image (Finset.subset_univ _)) hMc hstill
  obtain ⟨o,ρ,φ,p,l,hms,hcenter,⟨x,hx,y,hy,hxy,hxe,hye⟩,hse⟩ :=
    d8q_marked_frame hTp h8 hH hnc hK hsym
  obtain ⟨edge,hcount,he⟩ := d8q_edge_indices hb hms
  let k := 2 * l + p
  let j0 : Fin 4 := ⟨l % 4, Nat.mod_lt _ (by decide)⟩
  let j2 : Fin 4 := ⟨(l + 1) % 4, Nat.mod_lt _ (by decide)⟩
  let j4 : Fin 4 := ⟨(l + 2) % 4, Nat.mod_lt _ (by decide)⟩
  let j6 : Fin 4 := ⟨(l + 3) % 4, Nat.mod_lt _ (by decide)⟩
  have hEq {i : Fin 8} {d : ℕ} (hd : d % 2 = 0)
      (hi : b i ∈ supEdge o ρ φ 8 (k+d)) :
      (edge i).val = (l + d/2) % 4 := by
    have h' := supUnique_idx o φ (by decide : 3 ≤ 8) (by decide : 2 ∣ 8) hms.1
      (show (k+d) % 2 = (2 * (edge i).val + p) % 2 by dsimp [k]; omega) (he i) hi
    have hlt := (edge i).isLt
    dsimp [k] at h'
    omega
  have hEdge {i : Fin 8} {d : ℕ} (hd : d % 2 = 0)
      (hi : (edge i).val = (l+d/2) % 4) : b i ∈ supEdge o ρ φ 8 (k+d) := by
    rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8)
      (show (k+d) % 8 = (2 * (edge i).val + p) % 8 by dsimp [k]; omega)]
    exact he i
  let I : Finset (Fin 8) := Finset.univ \ movers
  let J0 := Finset.univ.filter fun i => edge i = j0
  let J4 := Finset.univ.filter fun i => edge i = j4
  have hI : I.card = 4 := by
    have heq : I.image a = S \ M := by
      ext z
      simp only [I,Finset.mem_image,Finset.mem_sdiff,S,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,fun h => hi ((haM i).mp h)⟩
      · rintro ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,fun h => hi ((haM i).mpr h),rfl⟩
    rw [← Finset.card_image_of_injective _ ha,heq,hK]
  have hIeq : I = J0 ∪ J4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have hi' : i ∉ movers := (Finset.mem_sdiff.mp hi).2
      have hh := hse (a i) (Finset.mem_sdiff.mpr ⟨haS i, fun h => hi' ((haM i).mp h)⟩)
      rw [← hfix i hi'] at hh
      rcases hh with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext
          (hEq (d := 0) (by decide) (by simpa only [add_zero] using h))⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext
          (hEq (d := 4) (by decide) h)⟩)
    · have h0 : J0.card = 2 := hcount j0
      have h4 : J4.card = 2 := hcount j4
      exact (Finset.card_union_le _ _).trans (by omega)
  have hMove (i : Fin 8) (hi : i ∈ movers) : edge i = j2 ∨ edge i = j6 := by
    have hn0 : edge i ≠ j0 := fun hh => (Finset.mem_sdiff.mp
      (show i ∈ I by rw [hIeq]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))).2 hi
    have hn4 : edge i ≠ j4 := fun hh => (Finset.mem_sdiff.mp
      (show i ∈ I by rw [hIeq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))).2 hi
    have e0 : (edge i).val ≠ l % 4 := fun hh => hn0 (Fin.ext hh)
    have e4 : (edge i).val ≠ (l + 2) % 4 := fun hh => hn4 (Fin.ext hh)
    have hp : (edge i).val = (l + 1) % 4 ∨ (edge i).val = (l + 3) % 4 := by
      have := (edge i).isLt
      omega
    exact hp.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  obtain ⟨h8A,hA,hcA,hrA,hon,hfa,halpha⟩ := d8q_foot_data h8 hC hH hcen
  change A.card = 8 at h8A
  change IsValid A at hA
  change center A = c at hcA
  have hPA (i : Fin 8) : P0 i ∈ A := Finset.mem_image_of_mem _ (haS i)
  have hpA : period A = 4 := by
    have hp : period S = 4 := by
      change ucfClass S = 2 at h2
      unfold ucfClass at h2
      split_ifs at h2 <;> first | omega | exact ‹IsDoubleBiangular S›.2.1
    have hsame : A.image (alphaSeq A) = S.image (alphaSeq S) := by
      ext L
      simp only [A,footSet,Finset.image_image,Finset.mem_image,Function.comp_apply]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,(halpha z hz).symm⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,halpha z hz⟩
    unfold period at hp ⊢
    rwa [hsame]
  have hmuF (z : P) (hz : z ∈ S) : mu A (foot S z) = mu S z := by
    unfold mu betaSeq
    rw [halpha z hz]
  have hμ (z : P) (hz : z ∈ S) (z' : P) (hz' : z' ∈ S) (he : mu S z = mu S z') :
      z ∈ M ↔ z' ∈ M := by
    obtain ⟨w,hw,hwM⟩ := hMc
    have hwM' : M = analogyClass S w := hwM
    rw [hwM']
    simp only [analogyClass,Finset.mem_filter,hz,hz',true_and,he]
  let N := fun v : P => inner ℝ v (polyEdgesNormal φ 8 k)
  let Q := fun v : P => inner ℝ v (polyEdgesNormal φ 8 (k+2))
  let L := ρ * Real.cos (Real.pi / 8)
  have hL : 0 < L := mul_pos hms.1 (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
  have hncenter : N (c-o) = 0 := hcenter
  have hNX (z : P) (hz : z ∈ supEdge o ρ φ 8 k) : N (z-c) = L := by
    have h := supUnique_sv_eq o ρ φ 8 k hz
    change N (z-o) = L at h
    have hh : N (z-o) = N (z-c) + N (c-o) := by
      unfold N
      rw [← inner_add_left, show z-c+(c-o) = z-o by abel]
    linarith
  have hxS := (Finset.mem_sdiff.mp hx).1
  have hyS := (Finset.mem_sdiff.mp hy).1
  have hxf := mlg_foot_self hR (hstill x hxS (Finset.mem_sdiff.mp hx).2)
  have hyf := mlg_foot_self hR (hstill y hyS (Finset.mem_sdiff.mp hy).2)
  have hxA : x ∈ A := hxf ▸ Finset.mem_image_of_mem (foot S) hxS
  have hyA : y ∈ A := hyf ▸ Finset.mem_image_of_mem (foot S) hyS
  have hxyμ : mu A x = mu A y := by
    rw [← hxf, ← hyf, hmuF x hxS, hmuF y hyS]
    by_contra hne
    obtain ⟨z,hz,hzM⟩ := hMc
    have hxx : mu S x ≠ mu S z := fun h => (Finset.mem_sdiff.mp hx).2
      (by rw [hzM]; exact Finset.mem_filter.mpr ⟨hxS,h⟩)
    have hyy : mu S y ≠ mu S z := fun h => (Finset.mem_sdiff.mp hy).2
      (by rw [hzM]; exact Finset.mem_filter.mpr ⟨hyS,h⟩)
    have hD : IsDoubleBiangular S := by
      change ucfClass S = 2 at h2
      unfold ucfClass at h2
      split_ifs at h2 <;> omega
    have hsub : ({mu S x,mu S y,mu S z} : Finset (List ℝ)) ⊆ S.image (mu S) := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h]
      · exact Finset.mem_image_of_mem _ hxS
      · exact Finset.mem_image_of_mem _ hyS
      · exact Finset.mem_image_of_mem _ hz
    have hle := Finset.card_le_card hsub
    have hx3 : ({mu S x,mu S y,mu S z} : Finset (List ℝ)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,hne,hxx,hyy,rfl⟩
    have hN := hD.2.2
    unfold numClasses at hN
    omega
  obtain ⟨F,hFA,hF⟩ := d8q_axis_frame h8A hA hpA hon hxA hyA hxy hxyμ φ k
    (by rw [hcA]; exact (hNX x hxe).trans (hNX y hye).symm)
    (by rw [hcA]; change 0 < N (x-c); rw [hNX x hxe]; exact hL)
  have hRef (i : Fin 8) : ∃ j : Fin 8, P0 j = F.toLocal (P0 i) ∧
      (j ∈ movers ↔ i ∈ movers) := by
    have hf : F.toLocal (P0 i) ∈ A := hFA ▸ Finset.mem_image_of_mem _ (hPA i)
    obtain ⟨z,hz,hzf⟩ := Finset.mem_image.mp hf
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨j,hzf,?_⟩
    rw [← haM j,← haM i]
    apply hμ _ (haS j) _ (haS i)
    have hm := mu_frame F ⟨P0 i,hPA i⟩ hA.2.1 (hPA i)
    rw [hFA,← hzf,hmuF (a j) (haS j),hmuF (a i) (haS i)] at hm
    exact hm
  have hTurn (i : Fin 8) : ∃ j : Fin 8, P0 j = H (P0 i) ∧
      (j ∈ movers ↔ i ∈ movers) := by
    obtain ⟨hh,ha',-⟩ := d8q_sec_half_turn h8A hA.2.1 hpA hon (hPA i)
    rw [hcA] at hh ha'
    obtain ⟨z,hz,hzf⟩ := Finset.mem_image.mp hh
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨j,hzf,?_⟩
    rw [← haM j,← haM i]
    apply hμ _ (haS j) _ (haS i)
    unfold mu betaSeq
    rw [← halpha (a j) (haS j),← halpha (a i) (haS i),hzf,ha']
  choose σ hσ hσm using hTurn
  choose s hs hbs using hbr
  choose r hr hrs using fun i => hfa (a i) (haS i)
  have hray (i : Fin 8) : b i-c = (s i / r i) • (P0 i-c) := by
    change b i-c = _ • (foot S (a i)-c)
    rw [hrs i,hbs i,smul_smul,div_mul_cancel₀ _ (hr i).ne']
  have hQb (i : Fin 8) : Q (b i-c) = (s i / r i) * Q (P0 i-c) := by
    rw [hray i]
    exact real_inner_smul_left _ _ _
  have hQcenter₁ : Q (c-o) < L := by
    have hh := pfs_inside (by omega : 6 ≤ S.card) hH hTp hms (k+2)
    rw [hT8] at hh
    exact hh
  have hQcenter₂ : -L < Q (c-o) := by
    have hh := pfs_inside (by omega : 6 ≤ S.card) hH hTp hms (k+6)
    rw [hT8,show k+6=(k+2)+4 by omega,d8q_normal_opposite] at hh
    change -Q (c-o) < L at hh
    linarith
  have hQshift (z : P) : Q (z-c) = Q (z-o) - Q (c-o) := by
    unfold Q
    rw [← inner_sub_left,show z-o-(c-o)=z-c by abel]
  have hplus (i : Fin 8) (hi : edge i = j2) : Q (b i-c) = L - Q (c-o) := by
    rw [hQshift]
    have h := supUnique_sv_eq o ρ φ 8 (k+2) (hEdge (d := 2) (by decide) (congrArg Fin.val hi))
    change Q (b i-o) = L at h
    rw [h]
  have hminus (i : Fin 8) (hi : edge i = j6) : Q (b i-c) = -L - Q (c-o) := by
    rw [hQshift]
    have h := supUnique_sv_eq o ρ φ 8 (k+6) (hEdge (d := 6) (by decide) (congrArg Fin.val hi))
    rw [show k+6=(k+2)+4 by omega,d8q_normal_opposite] at h
    change -Q (b i-o) = L at h
    linarith
  have hsign (i : Fin 8) (hi : i ∈ movers) : (edge i = j2 → 0 < Q (P0 i-c)) ∧
      (edge i = j6 → Q (P0 i-c) < 0) := by
    have hp : 0 < s i / r i := div_pos (hs i) (hr i)
    constructor
    · intro he
      have hh := hplus i he
      rw [hQb] at hh
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos hp.le hn
      linarith
    · intro he
      have hh := hminus i he
      rw [hQb] at hh
      by_contra! hn
      have := mul_nonneg hp.le hn
      linarith
  have hside (i j : Fin 8) (hi : i ∈ movers) (hj : j ∈ movers)
      (h : Q (P0 i-c) = Q (P0 j-c)) : edge i = edge j := by
    rcases hMove i hi with ei | ei <;> rcases hMove j hj with ej | ej
    · exact ei.trans ej.symm
    · linarith [(hsign i hi).1 ei,(hsign j hj).2 ej]
    · linarith [(hsign i hi).2 ei,(hsign j hj).1 ej]
    · exact ei.trans ej.symm
  have hOppSide (i : Fin 8) (hi : i ∈ movers) :
      (edge i = j2 ∧ edge (σ i) = j6) ∨ (edge i = j6 ∧ edge (σ i) = j2) := by
    have hj := (hσm i).mpr hi
    have hneg : Q (P0 (σ i)-c) = -Q (P0 i-c) := by
      rw [hσ i,show H (P0 i)-c = -(P0 i-c) by unfold H; abel]
      exact inner_neg_left _ _
    rcases hMove i hi with ei | ei <;> rcases hMove (σ i) hj with ej | ej
    · linarith [(hsign i hi).1 ei,(hsign (σ i) hj).1 ej]
    · exact Or.inl ⟨ei,ej⟩
    · exact Or.inr ⟨ei,ej⟩
    · linarith [(hsign i hi).2 ei,(hsign (σ i) hj).2 ej]
  have ht (i : Fin 8) : 0 < s i / r i := div_pos (hs i) (hr i)
  have hrs' (i : Fin 8) : P0 i - c = r i • (a i - c) := hrs i
  have hrA' : radius A = radius S := hrA
  have hP0n (i : Fin 8) : ‖P0 i - c‖ = radius S := by
    have h : dist (P0 i) (center A) = radius A := hon (P0 i) (hPA i)
    rw [hcA, hrA'] at h
    rw [← dist_eq_norm]
    exact h
  have hbd (i : Fin 8) : dist (b i) c = s i / r i * radius S := by
    rw [dist_eq_norm, hray i, norm_smul, Real.norm_eq_abs, abs_of_pos (ht i), hP0n i]
  have hQbe (i j : Fin 8) (hi : i ∈ movers) (hj : j ∈ movers) (hij : edge i = edge j) :
      Q (b i - c) = Q (b j - c) := by
    rcases hMove i hi with ei | ei
    · rw [hplus i ei, hplus j (hij.symm.trans ei)]
    · rw [hminus i ei, hminus j (hij.symm.trans ei)]
  have hG (i : Fin 8) (hi : i ∈ movers) : ∃ j ∈ movers,
      N (P0 j - c) = -N (P0 i - c) ∧ Q (P0 j - c) = Q (P0 i - c) := by
    obtain ⟨j, hj, hjm⟩ := hRef i
    have hjm' : j ∈ movers := hjm.mpr hi
    refine ⟨σ j, (hσm j).mpr hjm', ?_⟩
    have hP : P0 (σ j) - c = -(reflect c (polyEdgesNormal φ 8 k) (P0 i) - c) := by
      rw [hσ j, hj, hF, hcA]
      show c - (reflect c (polyEdgesNormal φ 8 k) (P0 i) - c) - c = _
      abel
    have h1 : inner ℝ (reflect c (polyEdgesNormal φ 8 k) (P0 i) - c) (polyEdgesNormal φ 8 k) =
        inner ℝ (P0 i - c) (polyEdgesNormal φ 8 k) := (d8q_reflect_proj c (P0 i) φ k).2.1
    have h2 : inner ℝ (reflect c (polyEdgesNormal φ 8 k) (P0 i) - c) (polyEdgesNormal φ 8 (k+2)) =
        -inner ℝ (P0 i - c) (polyEdgesNormal φ 8 (k+2)) := (d8q_reflect_proj c (P0 i) φ k).2.2
    rw [hP]
    constructor
    · show inner ℝ (-(reflect c (polyEdgesNormal φ 8 k) (P0 i) - c)) (polyEdgesNormal φ 8 k) =
        -inner ℝ (P0 i - c) (polyEdgesNormal φ 8 k)
      rw [inner_neg_left, h1]
    · show inner ℝ (-(reflect c (polyEdgesNormal φ 8 k) (P0 i) - c)) (polyEdgesNormal φ 8 (k+2)) =
        inner ℝ (P0 i - c) (polyEdgesNormal φ 8 (k+2))
      rw [inner_neg_left, h2, neg_neg]
  have hsgn (i j : Fin 8) (hi : i ∈ movers) (hj : j ∈ movers) (hij : edge i = edge j) :
      0 < Q (P0 i - c) * Q (P0 j - c) := by
    rcases hMove i hi with ei | ei
    · exact mul_pos ((hsign i hi).1 ei) ((hsign j hj).1 (hij.symm.trans ei))
    · exact mul_pos_of_neg_of_neg ((hsign i hi).2 ei) ((hsign j hj).2 (hij.symm.trans ei))
  have hQsq (i : Fin 8) : Q (P0 i - c) ^ 2 = radius S ^ 2 - N (P0 i - c) ^ 2 := by
    have h := d8q_norm_proj (P0 i - c) φ k
    rw [hP0n i] at h
    change radius S ^ 2 = N (P0 i - c) ^ 2 + Q (P0 i - c) ^ 2 at h
    linarith only [h]
  have hthree (i j w : Fin 8) (hij : i ≠ j) (he : edge i = edge j) (hw : edge w = edge i) :
      w = i ∨ w = j := by
    by_contra! h
    have hsub : ({i, j, w} : Finset (Fin 8)) ⊆ Finset.univ.filter fun v => edge v = edge i := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv <;> rw [hv] <;> simp [he, hw]
    have hc3 := Finset.card_le_card hsub
    rw [hcount (edge i), Finset.card_eq_three.mpr ⟨i, j, w, hij, Ne.symm h.1, Ne.symm h.2, rfl⟩]
      at hc3
    omega
  have hQeq (i j : Fin 8) (hi : i ∈ movers) (hj : j ∈ movers) (hij : edge i = edge j) :
      Q (P0 i - c) = Q (P0 j - c) := by
    by_cases hne : i = j
    · rw [hne]
    obtain ⟨w, hw, hwN, hwQ⟩ := hG i hi
    rcases hthree i j w hne hij (hside w i hw hi hwQ) with h | h
    · rw [h] at hwN
      obtain ⟨w', hw', hw'N, hw'Q⟩ := hG j hj
      rcases hthree i j w' hne hij ((hside w' j hw' hj hw'Q).trans hij.symm) with h' | h'
      · rw [h'] at hw'Q
        exact hw'Q
      · rw [h'] at hw'N
        have hNi : N (P0 i - c) = 0 := by linarith only [hwN]
        have hNj : N (P0 j - c) = 0 := by linarith only [hw'N]
        have h2 : Q (P0 i - c) ^ 2 = Q (P0 j - c) ^ 2 := by
          rw [hQsq i, hQsq j, hNi, hNj]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
        · exact h3
        · have hp := hsgn i j hi hj hij
          rw [h3, neg_mul, ← sq] at hp
          exact absurd hp (not_lt.mpr (neg_nonpos.mpr (sq_nonneg _)))
    · rw [h] at hwQ
      exact hwQ.symm
  have hdeq (i j : Fin 8) (hi : i ∈ movers) (hj : j ∈ movers) (hij : edge i = edge j) :
      dist (b i) c = dist (b j) c := by
    have hq := hQeq i j hi hj hij
    have hb' := hQbe i j hi hj hij
    rw [hQb i, hQb j, hq] at hb'
    have hne : Q (P0 j - c) ≠ 0 := by
      have := hsgn i j hi hj hij
      intro h0
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have htt : s i / r i = s j / r j := mul_right_cancel₀ hne hb'
    rw [hbd i, hbd j, htt]
  have hNX4 (z : P) (hz : z ∈ supEdge o ρ φ 8 (k+4)) : N (z-c) = -L := by
    have h := supUnique_sv_eq o ρ φ 8 (k+4) hz
    rw [d8q_normal_opposite] at h
    change -N (z-o) = L at h
    have hh : N (z-o) = N (z-c) + N (c-o) := by
      unfold N
      rw [← inner_add_left, show z-c+(c-o) = z-o by abel]
    linarith only [h, hh, hncenter]
  have hstillP (i : Fin 8) (hi : i ∉ movers) : P0 i = a i :=
    mlg_foot_self hR (hstill (a i) (haS i) (fun h => hi ((haM i).mp h)))
  have hval (m : Fin 8) (hm : m ∈ J0 ∪ J4) :
      (edge m = j0 ∧ N (b m - c) = L) ∨ (edge m = j4 ∧ N (b m - c) = -L) := by
    rcases Finset.mem_union.mp hm with h | h
    · have e := (Finset.mem_filter.mp h).2
      refine Or.inl ⟨e, hNX _ ?_⟩
      have := hEdge (i := m) (d := 0) (by decide) (congrArg Fin.val e)
      simpa only [add_zero] using this
    · have e := (Finset.mem_filter.mp h).2
      exact Or.inr ⟨e, hNX4 _ (hEdge (i := m) (d := 4) (by decide) (congrArg Fin.val e))⟩
  have hσedge (i : Fin 8) : (edge (σ i)).val = ((edge i).val + 2) % 4 := by
    by_cases hi : i ∈ movers
    · rcases hOppSide i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> dsimp only [j2, j6] <;>
        omega
    · have hsi : σ i ∉ movers := fun h => hi ((hσm i).mp h)
      have hbσ : b (σ i) = H (b i) := by
        rw [hfix _ hsi, hfix _ hi, ← hstillP _ hsi, ← hstillP _ hi]
        exact hσ i
      have hNs : N (b (σ i) - c) = -N (b i - c) := by
        rw [hbσ, show H (b i) - c = -(b i - c) by show c - (b i - c) - c = _; abel]
        exact inner_neg_left _ _
      have hIi : i ∈ J0 ∪ J4 := by rw [← hIeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      have hIs : σ i ∈ J0 ∪ J4 := by
        rw [← hIeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsi⟩
      rcases hval i hIi with ⟨e, hn⟩ | ⟨e, hn⟩ <;>
        rcases hval (σ i) hIs with ⟨e', hn'⟩ | ⟨e', hn'⟩
      · linarith only [hn, hn', hNs, hL]
      · rw [e, e']; dsimp only [j0, j4]; omega
      · rw [e, e']; dsimp only [j0, j4]; omega
      · linarith only [hn, hn', hNs, hL]
  have hHsub (z : P) : H z - c = -(z - c) := by
    show c - (z - c) - c = _
    abel
  have hb₁edge (i : Fin 8) :
      H (b (σ i)) ∈ supEdge (c - (o - c)) ρ φ 8 (2 * (edge i).val + p) := by
    show c - (b (σ i) - c) ∈ _
    apply d8q_edge_half_turn
    rw [supUnique_edge_mod o ρ φ (by decide : 0 < 8)
      (show (2 * (edge i).val + p + 4) % 8 = (2 * (edge (σ i)).val + p) % 8 by
        have := hσedge i; have := (edge i).isLt; omega)]
    exact he (σ i)
  have hb₁still (i : Fin 8) (hi : i ∉ movers) : H (b (σ i)) = a i := by
    have hsi : σ i ∉ movers := fun h => hi ((hσm i).mp h)
    rw [hfix _ hsi, ← hstillP _ hsi, hσ i, hstillP _ hi]
    show c - (c - (a i - c) - c) = a i
    abel
  have hb₁ray (i : Fin 8) : H (b (σ i)) - c = (s (σ i) / r (σ i) * r i) • (a i - c) := by
    rw [hHsub, hray (σ i), hσ i, hHsub, hrs' i, smul_neg, neg_neg, smul_smul]
  have hb₁d (i : Fin 8) : dist (H (b (σ i))) c = dist (b (σ i)) c := by
    rw [dist_eq_norm, dist_eq_norm, hHsub, norm_neg]
  let D := if dir then radius S else radius S / 3
  have hDpos : 0 < D := by
    show 0 < (if dir then radius S else radius S / 3)
    split_ifs
    · exact hR
    · linarith only [hR]
  have hEf (i : Fin 8) (hi : i ∈ movers) : E i = c + (D / dist (a i) c) • (a i - c) := by
    rw [hE i hi]
    unfold d8_end
    by_cases hd : dir = true <;> simp [D, c, hd, foot, antiFoot] <;> rfl
  have hTn : T.Nonempty := ⟨b 0, hbT 0⟩
  have hSn : S.Nonempty := ⟨a 0, haS 0⟩
  have hTle (z : P) (hz : z ∈ T) : dist z c ≤ radius S := by
    have h := (isSED_center hTn).1 z hz
    rwa [hc, hrad] at h
  have hTs (z : P) (hz : z ∈ T) : radius S / 3 < dist z c := by
    have h := preRegular_not_inSED3 (S := T) (by omega) hpre z hz
    unfold InSED3 at h
    rw [hc, hrad] at h
    exact not_le.mp h
  have hbound (i : Fin 8) (hi : i ∈ movers) :
      (dist (a i) c ≤ D ∧ dist (H (b (σ i))) c ≤ D) ∨
        (D ≤ dist (a i) c ∧ D ≤ dist (H (b (σ i))) c) := by
    rw [hb₁d]
    by_cases hd : dir = true
    · left
      have hD : D = radius S := by simp [D, hd]
      rw [hD]
      exact ⟨(isSED_center hSn).1 _ (haS i), hTle _ (hbT (σ i))⟩
    · right
      have hD : D = radius S / 3 := by simp [D, hd]
      rw [hD]
      refine ⟨?_, (hTs _ (hbT (σ i))).le⟩
      by_contra! hlt
      have hdpos : 0 < dist (a i) c := dist_pos.mpr (hac i)
      have hEi : dist (E i) c = radius S / 3 := by
        rw [hEf i hi, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          ← dist_eq_norm, abs_of_pos (div_pos hDpos hdpos), div_mul_cancel₀ _ hdpos.ne', hD]
      have hbin : b i ∈ Metric.closedBall c (radius S / 3) :=
        (convex_closedBall c (radius S / 3)).segment_subset
          (Metric.mem_closedBall.mpr hlt.le) (Metric.mem_closedBall.mpr hEi.le) (hseg i hi)
      exact (not_le.mpr (hTs _ (hbT i))) (Metric.mem_closedBall.mp hbin)
  have hj62 : j6 ≠ j2 := by
    intro h
    have := congrArg Fin.val h
    dsimp only [j2, j6] at this
    omega
  refine ⟨fun i => decide (edge i = j2), fun i => H (b (σ i)), o, c - (o - c), ρ, φ, p, edge,
    hms.1, hcount, fun i => ⟨he i, hb₁edge i⟩, hb₁still, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show ∃ k : ℝ, 0 ≤ k ∧ H (b (σ i)) - E i = k • (a i - E i)
    rw [hEf i hi]
    exact d8q_radial_coefficient (hac i) (mul_pos (ht (σ i)) (hr i)) (hb₁ray i)
      (by rw [← hEf i hi]; exact hoff i hi) (hbound i hi)
  · intro i hi j hj hsd
    change decide (edge i = j2) = decide (edge j = j2) at hsd
    have hij : edge i = edge j := by
      rcases hMove i hi with ei | ei <;> rcases hMove j hj with ej | ej
      · rw [ei, ej]
      · simp [ei, ej, hj62] at hsd
      · simp [ei, ej, hj62] at hsd
      · rw [ei, ej]
    rw [hEf i hi, hEf j hj, d8q_radial_dist (hac i) (hs i) (hbs i),
      d8q_radial_dist (hac j) (hs j) (hbs j), hdeq i j hi hj hij]
  · intro i hi j hj hsd
    change decide (edge i = j2) ≠ decide (edge j = j2) at hsd
    show dist (H (b (σ i))) (E i) = dist (b j) (E j)
    have hsi := (hσm i).mpr hi
    have hij : edge (σ i) = edge j := by
      rcases hOppSide i hi with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hMove j hj with ej | ej
      · simp [e1, ej] at hsd
      · rw [e2, ej]
      · rw [e2, ej]
      · simp [e1, ej] at hsd
    rw [hEf i hi, hEf j hj, d8q_radial_dist (hac i) (mul_pos (ht (σ i)) (hr i)) (hb₁ray i),
      d8q_radial_dist (hac j) (hs j) (hbs j), hb₁d, hdeq (σ i) j hsi hj hij]
  · exact ⟨fun i => ⟨s i, s (σ i) / r (σ i) * r i, hs i, mul_pos (ht (σ i)) (hr i), hbs i,
      hb₁ray i⟩, fun i j s' u' hs' hu' he' => d8q_ray_separation ha hC i j hs' hu' he'⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
