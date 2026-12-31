module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP3eRot3
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniquePartner
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueNormalMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueTwo

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions centred at the SED centre are not Pre-regular

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 pp. 50-51 (Obs. 5.2.6, Lemma 5.2.7). Subtask of #1145 (`pt3_core`, Lemma 5.2.26).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 pp. 50-51 (Obs. 5.2.6, Lemma 5.2.7) | `pt3_end` | PROVED |

Proof notes. With period 3, the clockwise angle sequence `A` of any `q ∈ T` (`period T = period S
= 3` since `T` has the angle sequences of `S`) is fixed by the shift by 3 and not by the shift by 1
(`p3e_rot`), so `3 ∣ n` (`p3e_per`) and the clockwise gaps `t l` of `T` are its angles, have
period 3, and `t 0 + t 1 + t 2 = 3δ` with `δ = 2π/n` (`p3e_gapw`). They are not all equal, so one
of them, `t r`, exceeds `δ`. Cut the circle into blocks of three consecutive points, separated by
the gaps `t r > δ`: two points of different blocks make an angle `> δ` at the centre (both arcs
between them contain a gap `t r`, `p3e_term`). With `o = center T`, every point lies on a marked
edge (`p3e_cover`, counting), whose two points make an angle `≤ δ` at `o` (`p3e_cos_edge`), so
the two points of every marked edge meeting a block lie in that block, and distinct marked edges
share no point (`p3e_idx`). A block of three points would be a disjoint union of two-point sets:
contradiction (`p3e_block`). This argument needs neither the cyclic order of the polygon nor the
pattern `(a, a, b)` of Obs. 5.2.25: `h3`, `hMS`, `hF`, `hfix`, `hray`, `hrT`, `hC` are not needed
(`hM` only enters the size bound through `omega`).

Helpers `p3e_cw_add` … `p3e_cos_edge` are copies (renamed `p4e_*` → `p3e_*`) of the helpers of
AsyncPreRegularCoverPeriodicFourEnd.lean (themselves copies of `p4s_*` and `supUnique_*`), with
`p3e_gapw` adapted from period 4 to period 3, so that no other proof file is imported; the added
import AsyncCirclePolyEdges is the lemma file on regular-polygon edges; the shared facts on `cwSeq`, `alphaSeq`, norms and inner products (`ucf_*`) come from Shared/Helpers01.lean (cleanup #4621).
`p3e_partial` is not a copy: it is the thin application `ucf_cw_partial hC hy` of the proof in Shared/BasSum.lean (cleanup #4863).
`p3e_two` is not a copy: it is the thin application `ucf_two` of the proof in Shared/SupuniqueTwo.lean (cleanup #5142).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Copied helpers (origin: `p4e_*` of AsyncPreRegularCoverPeriodicFourEnd.lean) -/


/-- Reversing the arguments of `cw` about `c`: if the clockwise angle from `a` to `b` is nonzero, the clockwise angle from `b` to `a` is `2π` minus it. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem p3e_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

/-- For a set `S` that is not co-radial and `y ∈ S`, the clockwise angle from `y` to `cwSeq S y i` about `center S` is strictly increasing in `i` (for `i + 1 < S.card`). Proved by comparing the ranks of consecutive points of the clockwise sequence. -/
theorem p3e_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- The clockwise angle from `y` to the `i`-th point of `cwSeq S y` (`i < S.card`) is the sum of the `i` consecutive clockwise gaps `cw (center S) (cwSeq S y l) (cwSeq S y (l + 1))`, `l < i`. Hypotheses: `S` not co-radial, `y ∈ S`. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem p3e_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

/-- The `S.card` consecutive clockwise gaps of the sequence `cwSeq S y` sum to `2π`. Hypotheses: `S` not co-radial, `y ∈ S`, `2 ≤ S.card`. -/
theorem p3e_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2
/-- The squared norm of a plane vector is the sum of the squares of its two coordinates. -/
theorem p3e_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]


/-- For points `a`, `b` different from `c`, the cosine of the unoriented angle `∠ a c b` equals the cosine of the clockwise angle `cw c a b`. Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem p3e_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- If two points `z`, `y` of a nonempty `S` have the same angle sequence `alphaSeq`, then the angles `theta` between each of them and its clockwise successor `cwNext` are equal (first entry of the sequence). -/
theorem p3e_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) :=
  ucf_theta0 hpos hal

/-! ## Cyclic shifts of a list with three distinct shifts -/

theorem p3e_rot_cancel {A : List ℝ} {i j : ℕ} (hij : i ≤ j) (h : A.rotate i = A.rotate j) :
    A.rotate (j - i) = A :=
  ucf_rot_cancel hij h

/-- If rotating the list `A` by `d` gives `A`, then rotating by `i` equals rotating by `i % d`. -/
theorem p3e_rot_mod {A : List ℝ} {d : ℕ} (h : A.rotate d = A) (i : ℕ) :
    A.rotate i = A.rotate (i % d) :=
  ucf_rot_mod h i

/-- The closed edge `k` of the regular polygon `(o, ρ, φ)` (copy of `p3eEdge`). -/
abbrev p3eEdge (o : P) (ρ φ : ℝ) (n k : ℕ) : Set P :=
  segment ℝ (polyVertex o ρ φ n k) (polyVertex o ρ φ n (k + 1))

/-- Edges of the regular `n`-gon `(o, ρ, φ)` (with `0 < n`) whose indices agree modulo `n` are the same edge. -/
theorem p3e_edge_mod (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) {k l : ℕ}
    (h : l % n = k % n) : p3eEdge o ρ φ n l = p3eEdge o ρ φ n k := by
  have h1 : (l + 1) % n = (k + 1) % n := by rw [Nat.add_mod, h, ← Nat.add_mod]
  simp only [p3eEdge]
  rw [polyVertex_mod o ρ φ hn l, h, ← polyVertex_mod o ρ φ hn k,
    polyVertex_mod o ρ φ hn (l + 1), h1, ← polyVertex_mod o ρ φ hn (k + 1)]

/-- The outward normal `polyEdgesNormal φ n k` of edge `k` depends only on `k % n` (`0 < n`), by `2π`-periodicity of cosine and sine. -/
theorem p3e_normal_mod (φ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    polyEdgesNormal φ n k = polyEdgesNormal φ n (k % n) :=
  polyEdgesNormal_mod φ hn k

/-- Every point of edge `k` lies on the line of edge `k`. -/
theorem p3e_sv_eq (o : P) (ρ φ : ℝ) (n k : ℕ) {p : P} (hp : p ∈ p3eEdge o ρ φ n k) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) = ρ * Real.cos (Real.pi / n) := by
  obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n k) hp
  rw [he, polyEdges_left, polyEdges_right, ← add_mul, hst, one_mul]

/-- The polygon lies on the inner side of the line of each edge. -/
theorem p3e_sv_le (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ) (k l : ℕ)
    {p : P} (hp : p ∈ p3eEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) ≤ ρ * Real.cos (Real.pi / n) := by
  have hp' : p ∈ p3eEdge o ρ φ n (l % n) := by
    rwa [p3e_edge_mod o ρ φ hn (Nat.mod_mod l n)]
  rw [p3e_normal_mod φ hn k]
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n (k % n)) hp'
  have hA := (polyEdges_le o φ hn hρ (j := l % n) (Nat.mod_lt l hn).le (Nat.mod_lt k hn)).1
  have hB := (polyEdges_le o φ hn hρ (j := l % n + 1) (Nat.mod_lt l hn) (Nat.mod_lt k hn)).1
  rw [he]
  calc _ ≤ s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht)
    _ = ρ * Real.cos (Real.pi / n) := by rw [← add_mul, hst, one_mul]

/-- A point of an edge of the same parity, other than edge `k`, lies strictly inside the line
of edge `k` (`n` even). -/
theorem p3e_sv_lt (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hkl : l % n ≠ k % n) (hpar : l % 2 = k % 2) {p : P}
    (hp : p ∈ p3eEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) < ρ * Real.cos (Real.pi / n) := by
  have hn0 : 0 < n := by omega
  have hp' : p ∈ p3eEdge o ρ φ n (l % n) := by
    rwa [p3e_edge_mod o ρ φ hn0 (Nat.mod_mod l n)]
  rw [p3e_normal_mod φ hn0 k]
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n (k % n)) hp'
  have hl2 : l % n % 2 = l % 2 := Nat.mod_mod_of_dvd l he2
  have hk2 : k % n % 2 = k % 2 := Nat.mod_mod_of_dvd k he2
  have hkn := Nat.mod_lt k hn0
  have hln := Nat.mod_lt l hn0
  obtain ⟨hA, hAe⟩ := polyEdges_le o φ hn0 hρ (j := l % n) hln.le hkn
  obtain ⟨hB, hBe⟩ := polyEdges_le o φ hn0 hρ (j := l % n + 1) hln hkn
  have hA' := lt_of_le_of_ne hA (fun h => by
    rcases hAe h with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  have hB' := lt_of_le_of_ne hB (fun h => by
    rcases hBe h with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  have hh : ρ * Real.cos (Real.pi / n) =
      s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) := by
    rw [← add_mul, hst, one_mul]
  rw [he]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_pos hs' (sub_pos.2 hA'), mul_nonneg ht (sub_pos.2 hB').le]
  · have ht' : 0 < t := by linarith
    nlinarith [mul_pos ht' (sub_pos.2 hB'), mul_nonneg hs (sub_pos.2 hA').le]

/-- Two marked edges (same parity, `n` even) sharing a point are the same edge. -/
theorem p3e_idx (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hpar : l % 2 = k % 2) {p : P} (hk : p ∈ p3eEdge o ρ φ n k)
    (hl : p ∈ p3eEdge o ρ φ n l) : l % n = k % n := by
  by_contra hne
  have h1 := p3e_sv_eq o ρ φ n k hk
  have h2 := p3e_sv_lt o φ hn he2 hρ hne hpar hl
  linarith

/-- In a finset `s` with exactly two elements, if `u ≠ v` both lie in `s`, then every element `w` of `s` equals `u` or `v`. Thin application of `ucf_two` (Shared/SupuniqueTwo.lean, cleanup #5142). -/
theorem p3e_two {s : Finset P} (hs : s.card = 2) {u v w : P} (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hw : w ∈ s) : w = u ∨ w = v := by
  exact ucf_two hs hu hv huv hw

/-- In a finset `s` with exactly two elements, every element `x` has a partner: some `y ∈ s` with `y ≠ x`. -/
theorem p3e_partner {s : Finset P} (hs : s.card = 2) {x : P} (hx : x ∈ s) :
    ∃ y ∈ s, y ≠ x :=
  ucf_two_partner hs hx

/-- Counting: every point of `S` lies on a marked edge (`n/2` disjoint edges, two points each). -/
theorem p3e_cover {S : Finset P} {o : P} {ρ φ : ℝ} {m : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) {x : P} (hx : x ∈ S) :
    ∃ a, x ∈ p3eEdge o ρ φ S.card (2 * a + m) := by
  classical
  obtain ⟨hρ, hev, hE⟩ := h
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp hev
  have hsub : (Finset.range (S.card / 2)).biUnion
      (fun a => S.filter fun p => p ∈ p3eEdge o ρ φ S.card (2 * a + m)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      obtain ⟨_, _, hp, _⟩ := hp
      exact hp
    · rw [Finset.card_biUnion]
      · have h2 : ∀ a ∈ Finset.range (S.card / 2),
            (S.filter fun p => p ∈ p3eEdge o ρ φ S.card (2 * a + m)).card = 2 := by
          intro a _
          exact (hE a).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        refine Finset.disjoint_left.2 fun p hpa hpb => ?_
        simp only [Finset.mem_filter] at hpa hpb
        have e := p3e_idx o φ (by omega) he2 hρ (k := 2 * a + m) (l := 2 * b + m)
          (by omega) hpa.2 hpb.2
        rcases Nat.lt_or_gt_of_ne hab with h' | h'
        · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * a + m ≤ 2 * b + m)).1 e.symm
          have := Nat.le_of_dvd (by omega) hd
          omega
        · have hd := (Nat.modEq_iff_dvd' (by omega : 2 * b + m ≤ 2 * a + m)).1 e
          have := Nat.le_of_dvd (by omega) hd
          omega
  rw [← hsub] at hx
  simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
  obtain ⟨a, -, -, ha⟩ := hx
  exact ⟨a, ha⟩


/-- The clockwise gaps of a period-3 set are its angles, and three consecutive ones sum to
`2π/m` (`n = 3m`). Adapted from `p4e_gapw` (period 4) of AsyncPreRegularCoverPeriodicFourEnd.lean. -/
theorem p3e_gapw {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 3 * m) {y : P} (hy : y ∈ S) (hB4 : (alphaSeq S y).rotate 3 = alphaSeq S y) :
    (∀ l, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      theta S (cwSeq S y l) (cwSeq S y (l + 1))) ∧
    theta S (cwSeq S y 0) (cwSeq S y (0 + 1)) + theta S (cwSeq S y 1) (cwSeq S y (1 + 1)) +
      theta S (cwSeq S y 2) (cwSeq S y (2 + 1)) = 2 * Real.pi / m := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have hwlt : ∀ l, w l < 2 * Real.pi := fun l => by rw [hw]; exact (fc_cw_mem _ _ _).2
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (p3e_cos_cw (hzc l) (hzc (l + 1))).symm
  have hper : ∀ l, cwSeq S y (l + S.card) = cwSeq S y l := by
    intro l
    rw [← ucf_seq_mod hC hy (l + S.card), Nat.add_mod_right, ucf_seq_mod hC hy l]
  have hrot : ∀ l, (alphaSeq S y).rotate (l + 3) = (alphaSeq S y).rotate l := by
    intro l
    rw [show l + 3 = 3 + l by omega, ← List.rotate_rotate, hB4]
  have hpos : 0 < S.card := by omega
  have ht4 : ∀ l, t (l + 3) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 3), fc_seq_succ S y l]
    apply p3e_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot]
  have htN : ∀ l, t (l + S.card) = t l := by
    intro l
    rw [ht, ht, show l + S.card + 1 = l + 1 + S.card by omega, hper, hper]
  have hwt : ∀ l, w l ≤ Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  have hsumN : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
    rw [← p3e_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hle : ∀ l < S.card, w l ≤ Real.pi := by
    intro l hl
    by_contra hgt
    push Not at hgt
    have hc2 : t l = 2 * Real.pi - w l := by
      apply Real.injOn_cos ⟨ht0 l, htpi l⟩ ⟨by linarith [hwlt l], by linarith⟩
      rw [Real.cos_two_pi_sub, hcos]
    obtain ⟨l', hl'N, hl'ne, htl'⟩ : ∃ l', l' < S.card ∧ l' ≠ l ∧ t l' = t l := by
      by_cases h4 : l + 3 < S.card
      · exact ⟨l + 3, h4, by omega, ht4 l⟩
      · refine ⟨l + 3 - S.card, by omega, by omega, ?_⟩
        rw [← htN (l + 3 - S.card), show l + 3 - S.card + S.card = l + 3 by omega, ht4]
    have hpair : 2 * Real.pi ≤ w l + w l' := by
      by_cases hw' : w l' ≤ Real.pi
      · rw [hwt l' hw', htl', hc2]; linarith
      · push Not at hw'; linarith
    have hlm : l ∈ Finset.range S.card := Finset.mem_range.2 hl
    have hl'm : l' ∈ (Finset.range S.card).erase l :=
      Finset.mem_erase.2 ⟨hl'ne, Finset.mem_range.2 hl'N⟩
    have hne : (((Finset.range S.card).erase l).erase l').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hl'm, Finset.card_erase_of_mem hlm,
        Finset.card_range]; omega
    have hrest : 0 < ∑ i ∈ ((Finset.range S.card).erase l).erase l', w i :=
      Finset.sum_pos (fun i _ => hwpos i) hne
    rw [← Finset.add_sum_erase (Finset.range S.card) w hlm,
      ← Finset.add_sum_erase ((Finset.range S.card).erase l) w hl'm] at hsumN
    linarith
  have hwall : ∀ l, w l = t l := by
    intro l
    have hmod : w l = w (l % S.card) := by
      rw [hw, hw, fc_seq_succ S y l, fc_seq_succ S y (l % S.card), ucf_seq_mod hC hy l]
    apply hwt
    rw [hmod]
    exact hle _ (Nat.mod_lt _ hpos)
  have hw4 : ∀ l, w (l + 3) = w l := fun l => by rw [hwall, hwall, ht4]
  have hw4j : ∀ i r, w (3 * i + r) = w r := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [show 3 * (i + 1) + r = 3 * i + r + 3 by ring, hw4, ih]
  have hsum4 : ∀ i, ∑ l ∈ Finset.range (3 * i), w l = i * (w 0 + w 1 + w 2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 : w (3 * i) = w 0 := by simpa using hw4j i 0
      rw [show 3 * (i + 1) = 3 * i + 2 + 1 by ring, Finset.sum_range_succ,
        show 3 * i + 2 = 3 * i + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, h0, hw4j i 1,
        show 3 * i + 1 + 1 = 3 * i + 2 by ring, hw4j i 2]
      push_cast; ring
  have hs : (m : ℝ) * (w 0 + w 1 + w 2) = 2 * Real.pi := by
    rw [← hsum4 m, ← hm, hsumN]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  have hs' : w 0 + w 1 + w 2 = 2 * Real.pi / m := by
    rw [eq_div_iff hm0]; linear_combination hs
  refine ⟨fun l => by rw [← hw l, ← ht l]; exact hwall l, ?_⟩
  rw [← ht 0, ← ht 1, ← ht 2, ← hwall 0, ← hwall 1, ← hwall 2]
  exact hs'

/-- If `0 ≤ δ` and `δ < x < 2π - δ`, then `cos x < cos δ`: an angle at least `δ` away from `0` modulo `2π` has smaller cosine. -/
theorem p3e_cos_lt {δ x : ℝ} (hδ0 : 0 ≤ δ) (hlo : δ < x) (hhi : x < 2 * Real.pi - δ) :
    Real.cos x < Real.cos δ := by
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 hx hlo
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

/-- The inner product of the vectors from `o` to the points at polar coordinates `(ρ, θ)` and `(ρ, θ')` about `o` is `ρ² cos (θ - θ')`. -/
theorem p3e_vec (o : P) (ρ θ θ' : ℝ) :
    inner ℝ (o + !₂[ρ * Real.cos θ, ρ * Real.sin θ] - o)
      (o + !₂[ρ * Real.cos θ', ρ * Real.sin θ'] - o) = ρ ^ 2 * Real.cos (θ - θ') := by
  rw [Real.cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Two points of one edge of the regular `n`-gon centred at `o` are at angle at most `2π/n`
from `o`. -/
theorem p3e_cos_edge (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 4 ≤ n) (hρ : 0 < ρ) (k : ℕ)
    {x y : P} (hx : x ∈ p3eEdge o ρ φ n k) (hy : y ∈ p3eEdge o ρ φ n k) (hxo : x ≠ o)
    (hyo : y ≠ o) :
    Real.cos (2 * Real.pi / n) ≤ Real.cos (EuclideanGeometry.angle x o y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set κ := Real.cos (2 * Real.pi / n) with hκ
  have hκ0 : 0 ≤ κ := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 < 2 * Real.pi / n := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hn' (by norm_num)]
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  have hκ1 : κ ≤ 1 := Real.cos_le_one _
  set a := polyVertex o ρ φ n k - o with ha
  set b := polyVertex o ρ φ n (k + 1) - o with hb
  have haa : inner ℝ a a = ρ ^ 2 := by
    rw [ha]; unfold polyVertex; rw [p3e_vec, sub_self, Real.cos_zero, mul_one]
  have hbb : inner ℝ b b = ρ ^ 2 := by
    rw [hb]; unfold polyVertex; rw [p3e_vec, sub_self, Real.cos_zero, mul_one]
  have hab : inner ℝ a b = ρ ^ 2 * κ := by
    rw [ha, hb]; unfold polyVertex; rw [p3e_vec, hκ, ← Real.cos_neg]
    congr 2
    push_cast
    ring
  have hba : inner ℝ b a = ρ ^ 2 * κ := by rw [real_inner_comm]; exact hab
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  obtain ⟨s', t', hs', ht', hst', rfl⟩ := hy
  have hsplit : ∀ (s t : ℝ), s + t = 1 →
      s • polyVertex o ρ φ n k + t • polyVertex o ρ φ n (k + 1) - o = s • a + t • b := by
    intro s t hst
    have ho : o = s • o + t • o := by rw [← add_smul, hst, one_smul]
    calc s • polyVertex o ρ φ n k + t • polyVertex o ρ φ n (k + 1) - o
        = s • polyVertex o ρ φ n k + t • polyVertex o ρ φ n (k + 1) - (s • o + t • o) := by
          rw [← ho]
      _ = s • a + t • b := by rw [ha, hb, smul_sub, smul_sub]; abel
  set u := s • polyVertex o ρ φ n k + t • polyVertex o ρ φ n (k + 1) - o with hu
  set v := s' • polyVertex o ρ φ n k + t' • polyVertex o ρ φ n (k + 1) - o with hv
  have eu : u = s • a + t • b := hsplit s t hst
  have ev : v = s' • a + t' • b := hsplit s' t' hst'
  have expand : ∀ (s t s' t' : ℝ), inner ℝ (s • a + t • b) (s' • a + t' • b) =
      ρ ^ 2 * (s * s' + t * t' + κ * (s * t' + t * s')) := by
    intro s t s' t'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [haa, hbb, hab, hba]
    ring
  have hI : inner ℝ u v = ρ ^ 2 * (s * s' + t * t' + κ * (s * t' + t * s')) := by
    rw [eu, ev, expand]
  have hNu : ‖u‖ ^ 2 = ρ ^ 2 * (s * s + t * t + κ * (s * t + t * s)) := by
    rw [← real_inner_self_eq_norm_sq, eu, expand]
  have hNv : ‖v‖ ^ 2 = ρ ^ 2 * (s' * s' + t' * t' + κ * (s' * t' + t' * s')) := by
    rw [← real_inner_self_eq_norm_sq, ev, expand]
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hxo)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hyo)
  set I := s * s' + t * t' + κ * (s * t' + t * s') with hIdef
  have hI0 : 0 ≤ I := by
    rw [hIdef]
    exact add_nonneg (add_nonneg (mul_nonneg hs hs') (mul_nonneg ht ht'))
      (mul_nonneg hκ0 (add_nonneg (mul_nonneg hs ht') (mul_nonneg ht hs')))
  have hid : I ^ 2 - κ ^ 2 * ((s * s + t * t + κ * (s * t + t * s)) *
      (s' * s' + t' * t' + κ * (s' * t' + t' * s'))) =
      (1 - κ ^ 2) * ((s * s' + t * t' + 2 * κ * t * s') * (s * s' + t * t' + 2 * κ * s * t')) := by
    rw [hIdef]; ring
  have hkey : κ ^ 2 * ((s * s + t * t + κ * (s * t + t * s)) *
      (s' * s' + t' * t' + κ * (s' * t' + t' * s'))) ≤ I ^ 2 := by
    have h1 : 0 ≤ 1 - κ ^ 2 := by
      rw [show 1 - κ ^ 2 = (1 - κ) * (1 + κ) by ring]
      exact mul_nonneg (sub_nonneg.2 hκ1) (add_nonneg zero_le_one hκ0)
    have hp1 : 0 ≤ s * s' + t * t' + 2 * κ * t * s' :=
      add_nonneg (add_nonneg (mul_nonneg hs hs') (mul_nonneg ht ht'))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ0) ht) hs')
    have hp2 : 0 ≤ s * s' + t * t' + 2 * κ * s * t' :=
      add_nonneg (add_nonneg (mul_nonneg hs hs') (mul_nonneg ht ht'))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ0) hs) ht')
    have h3 := mul_nonneg h1 (mul_nonneg hp1 hp2)
    rw [← hid] at h3
    linarith
  have hsq : (κ * (‖u‖ * ‖v‖)) ^ 2 ≤ (inner ℝ u v) ^ 2 := by
    have e : (κ * (‖u‖ * ‖v‖)) ^ 2 = ρ ^ 4 * (κ ^ 2 * ((s * s + t * t + κ * (s * t + t * s)) *
        (s' * s' + t' * t' + κ * (s' * t' + t' * s')))) := by
      rw [show (κ * (‖u‖ * ‖v‖)) ^ 2 = κ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) by ring, hNu, hNv]; ring
    rw [e, hI, show (ρ ^ 2 * I) ^ 2 = ρ ^ 4 * I ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hkey (pow_nonneg hρ.le 4)
  have hIuv : 0 ≤ inner ℝ u v := by rw [hI]; exact mul_nonneg (sq_nonneg ρ) hI0
  have hX : 0 ≤ κ * (‖u‖ * ‖v‖) := mul_nonneg hκ0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hle : κ * (‖u‖ * ‖v‖) ≤ inner ℝ u v := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hX, Real.sqrt_sq hIuv] at h
  have hcos : Real.cos (EuclideanGeometry.angle (s • polyVertex o ρ φ n k +
      t • polyVertex o ρ φ n (k + 1)) o (s' • polyVertex o ρ φ n k +
        t' • polyVertex o ρ φ n (k + 1))) = inner ℝ u v / (‖u‖ * ‖v‖) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.cos_angle]
    rfl
  rw [hcos, le_div_iff₀ (mul_pos hupos hvpos)]
  exact hle

/-! ## New helpers for `pt3_end` -/

theorem p3e_rot3 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 3)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 3 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A :=
  ucf_rot3 hcard hmem hsub

/-- If `S` is not co-radial and has `period S = 3`, then for every `w ∈ S` the angle sequence `alphaSeq S w` is fixed by rotation by 3 but not by rotation by 1 or by 2. -/
theorem p3e_rot {S : Finset P} (hC : ¬ IsCoRadial S) (hp : period S = 3) {w : P} (hw : w ∈ S) :
    (alphaSeq S w).rotate 3 = alphaSeq S w ∧ (alphaSeq S w).rotate 1 ≠ alphaSeq S w ∧
      (alphaSeq S w).rotate 2 ≠ alphaSeq S w := by
  refine p3e_rot3 (I := S.image (alphaSeq S)) hp (fun i => ?_) (fun L hL => ?_)
  · rw [← ucf_alpha_rot hC hw i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hw i)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hw hz
    exact ⟨i, ucf_alpha_rot hC hw i⟩

/-- If `S` is not co-radial, `5 < S.card` and `period S = 3`, then `3` divides `S.card` (stated as `S.card % 3 = 0`): the angle sequence is fixed by rotation by 3 and by rotation by `S.card`, but not by 1 or 2. -/
theorem p3e_per {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 3) :
    S.card % 3 = 0 := by
  obtain ⟨x0, hx0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h3, h1, h2⟩ := p3e_rot hC hp hx0
  have e : (alphaSeq S x0).rotate S.card = alphaSeq S x0 := by
    have hl : (alphaSeq S x0).length = S.card := List.length_ofFn
    rw [← hl, List.rotate_length]
  rw [p3e_rot_mod h3 S.card] at e
  have : S.card % 3 = 0 ∨ S.card % 3 = 1 ∨ S.card % 3 = 2 := by omega
  rcases this with h | h | h
  · exact h
  · rw [h] at e; exact absurd e h1
  · rw [h] at e; exact absurd e h2

/-- For a non-co-radial `S` and `x ∈ S`, `cwSeq S x` is injective on indices below `S.card`. -/
theorem p3e_seq_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) {i j : ℕ}
    (hi : i < S.card) (hj : j < S.card) (hij : cwSeq S x i = cwSeq S x j) : i = j := by
  have hi' := fc_seq_rank hC hx i hi
  have hj' := fc_seq_rank hC hx j hj
  rw [hij] at hi'
  exact hi'.symm.trans hj'

/-- One clockwise gap inside an arc is at most the clockwise angle of the arc. -/
theorem p3e_term {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (s d l : ℕ)
    (hd : d < S.card) (hl : l < d) :
    cw (center S) (cwSeq S y (l + s)) (cwSeq S y (l + 1 + s)) ≤
      cw (center S) (cwSeq S y s) (cwSeq S y (d + s)) := by
  have hz : cwSeq S y s ∈ S := fc_seq_mem hy s
  have e := p3e_partial hC hz d hd
  simp only [ucf_seq_add] at e
  rw [e]
  exact Finset.single_le_sum
    (f := fun l => cw (center S) (cwSeq S y (l + s)) (cwSeq S y (l + 1 + s)))
    (fun i _ => (fc_cw_mem _ _ _).1) (Finset.mem_range.2 hl)

/-- The block argument: if the clockwise gaps from `y` have period 3 and the third exceeds
`2π/n`, the three points `y, y₁, y₂` form a block that the marked edges (two points each, at
angle `≤ 2π/n` from the centre) would have to split into pairs. -/
theorem p3e_block {T : Finset P} {ρ φ : ℝ} {p : ℕ}
    (hsup : IsMarkedSupporting T (center T) ρ φ p) (hCT : ¬ IsCoRadial T) (hn : 6 ≤ T.card)
    (h3 : T.card % 3 = 0) {y : P} (hy : y ∈ T) (W : ℕ → ℝ)
    (hW : ∀ l, cw (center T) (cwSeq T y l) (cwSeq T y (l + 1)) = W l)
    (hW3 : ∀ l, W (l + 3) = W l) (hbig : 2 * Real.pi / T.card < W 2) : False := by
  have hnc : ∀ x ∈ T, x ≠ center T := by
    intro x hx
    obtain ⟨w, hw⟩ : (T.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
    exact fc_ne_center hCT hx (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  have hseqN : ∀ l, cwSeq T y (l + T.card) = cwSeq T y l := by
    intro l
    rw [← ucf_seq_mod hCT hy (l + T.card), Nat.add_mod_right, ucf_seq_mod hCT hy l]
  have hWper : ∀ a r, W (3 * a + r) = W r := by
    intro a r
    induction a with
    | zero => simp
    | succ a ih => rw [show 3 * (a + 1) + r = 3 * a + r + 3 by ring, hW3, ih]
  have hWn1 : W (T.card - 1) = W 2 := by
    rw [show T.card - 1 = 3 * (T.card / 3 - 1) + 2 by omega, hWper]
  have hδ0 : 0 ≤ 2 * Real.pi / T.card := by positivity
  have hsep : ∀ j < 3, ∀ i, 3 ≤ i → i < T.card →
      Real.cos (EuclideanGeometry.angle (cwSeq T y j) (center T) (cwSeq T y i)) <
        Real.cos (2 * Real.pi / T.card) := by
    intro j hj i hi3 hin
    have hA : 2 * Real.pi / T.card < cw (center T) (cwSeq T y j) (cwSeq T y i) := by
      have := p3e_term hCT hy j (i - j) (2 - j) (by omega) (by omega)
      rw [show 2 - j + j = 2 by omega, show 2 - j + 1 + j = 2 + 1 by omega,
        show i - j + j = i by omega, hW 2] at this
      linarith
    have hB : 2 * Real.pi / T.card < cw (center T) (cwSeq T y i) (cwSeq T y j) := by
      have := p3e_term hCT hy i (T.card - i + j) (T.card - 1 - i) (by omega) (by omega)
      rw [show T.card - 1 - i + i = T.card - 1 by omega,
        show T.card - 1 - i + 1 + i = T.card - 1 + 1 by omega,
        show T.card - i + j + i = j + T.card by omega, hseqN, hW (T.card - 1), hWn1] at this
      linarith
    have hlast := p3e_cw_add (c := center T) (a := cwSeq T y j) (b := cwSeq T y i)
      (by linarith)
    rw [p3e_cos_cw (hnc _ (fc_seq_mem hy j)) (hnc _ (fc_seq_mem hy i))]
    exact p3e_cos_lt hδ0 hA (by linarith)
  have he2 : 2 ∣ T.card := even_iff_two_dvd.mp hsup.2.1
  obtain ⟨B, hBdef⟩ : ∃ B : Finset P, B = (Finset.range 3).image (cwSeq T y) := ⟨_, rfl⟩
  have hBcard : B.card = 3 := by
    rw [hBdef, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    exact p3e_seq_inj hCT hy (by omega) (by omega) hij
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Finset P,
      F = fun a => T.filter fun x => x ∈ p3eEdge (center T) ρ φ T.card (2 * a + p) :=
    ⟨_, rfl⟩
  have hmemF : ∀ a x, x ∈ F a ↔ x ∈ T ∧ x ∈ p3eEdge (center T) ρ φ T.card (2 * a + p) := by
    intro a x; rw [hFdef, Finset.mem_filter]
  have hF2 : ∀ a, (F a).card = 2 := by
    intro a; rw [hFdef]; exact (hsup.2.2 a).1
  have hFB : ∀ x ∈ B, ∃ a, x ∈ F a ∧ F a ⊆ B := by
    intro x hx
    rw [hBdef] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj3 := Finset.mem_range.1 hj
    have hxT := fc_seq_mem hy j
    obtain ⟨a, ha⟩ := p3e_cover hn hsup hxT
    refine ⟨a, (hmemF a _).2 ⟨hxT, ha⟩, fun z hz => ?_⟩
    obtain ⟨hzT, hzE⟩ := (hmemF a z).1 hz
    obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hCT hy hzT
    by_cases hi3 : i < 3
    · rw [hBdef]; exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi3, rfl⟩
    · have h1 := hsep j hj3 i (by omega) hi
      have h2 := p3e_cos_edge (center T) φ (by omega) hsup.1 _ ha hzE (hnc _ hxT) (hnc _ hzT)
      linarith
  have hy0 : y ∈ B := by
    rw [hBdef]; exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by norm_num), rfl⟩
  obtain ⟨a0, -, h0B⟩ := hFB y hy0
  obtain ⟨b, hbB, hbF⟩ : ∃ b ∈ B, b ∉ F a0 := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show B ⊆ F a0 from fun b hb => h b hb)
    rw [hBcard, hF2] at this
    omega
  obtain ⟨a1, h1, h1B⟩ := hFB b hbB
  have hdis : Disjoint (F a0) (F a1) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have e := p3e_idx (center T) φ (by omega) he2 hsup.1 (k := 2 * a0 + p) (l := 2 * a1 + p)
      (by omega) ((hmemF a0 x).1 hx0).2 ((hmemF a1 x).1 hx1).2
    have hE := p3e_edge_mod (center T) ρ φ (by omega : 0 < T.card) e
    obtain ⟨hbT, hbE⟩ := (hmemF a1 b).1 h1
    apply hbF
    refine (hmemF a0 b).2 ⟨hbT, ?_⟩
    rw [← hE]
    exact hbE
  have := Finset.card_le_card (Finset.union_subset h0B h1B)
  rw [Finset.card_union_of_disjoint hdis, hF2, hF2, hBcard] at this
  omega

/-- Lemma 5.2.26 of [Flocchini2017Uniform], pp. 50-51: no completion `T = g '' S` of `S` (period 3, `S.card > 5`, not co-radial, `T` keeping the SED centre and radius and the angle sequences of `S`) is supported by a marked regular polygon centred at `o = center S`, that is, `IsMarkedSupporting T o ρ φ p` is contradictory. Most hypotheses (`h3`, `hMS`, `hF`, `hfix`, `hray`, `hrT`, `hC` among them) are not used in the proof. -/
theorem pt3_end {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (ho : o = center S) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    False := by
  have hTc : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  have hn6 : 6 ≤ T.card := by omega
  have hA : T.image (alphaSeq T) = S.image (alphaSeq S) := by
    ext L
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hT] at hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨x, hx, (hα x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, by rw [hT]; exact Finset.mem_image_of_mem g hx, hα x hx⟩
  have hpT : period T = 3 := by unfold period; rw [hA]; exact hp
  have hoT : o = center T := ho.trans hcT.symm
  subst hoT
  obtain ⟨q, hqT⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h3r, h1, -⟩ := p3e_rot hCT hpT hqT
  have hn3 := p3e_per (by omega) hCT hpT
  obtain ⟨m, hm⟩ : ∃ m, T.card = 3 * m := ⟨T.card / 3, by omega⟩
  have gap := p3e_gapw (S := T) (by omega) hCT hm hqT h3r
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta T (cwSeq T q l) (cwSeq T q (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hlen : (alphaSeq T q).length = T.card := List.length_ofFn
  have hti : ∀ i < T.card, (alphaSeq T q)[i]? = some (t i) := by
    intro i hi
    rw [ht]
    simp [alphaSeq, hi]
  have hpos : 0 < T.card := by omega
  have hrot : ∀ l, (alphaSeq T q).rotate (l + 3) = (alphaSeq T q).rotate l := by
    intro l
    rw [show l + 3 = 3 + l by omega, ← List.rotate_rotate, h3r]
  have ht3 : ∀ l, t (l + 3) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ T q (l + 3), fc_seq_succ T q l]
    apply p3e_theta0 hpos
    rw [ucf_alpha_rot hCT hqT, ucf_alpha_rot hCT hqT, hrot]
  have hper : ∀ a r, t (3 * a + r) = t r := by
    intro a r
    induction a with
    | zero => simp
    | succ a ih => rw [show 3 * (a + 1) + r = 3 * a + r + 3 by ring, ht3, ih]
  have hsum : t 0 + t 1 + t 2 = 2 * Real.pi / m := by
    rw [ht, ht, ht]; exact gap.2
  have hw : ∀ l, cw (center T) (cwSeq T q l) (cwSeq T q (l + 1)) = t l := fun l => by
    rw [ht]; exact gap.1 l
  have hcard : (T.card : ℝ) = 3 * m := by exact_mod_cast hm
  have hδ' : 2 * Real.pi / m = 3 * (2 * Real.pi / T.card) := by
    rw [hcard]; field_simp; try ring
  obtain ⟨r, hr, hrbig⟩ : ∃ r < 3, 2 * Real.pi / T.card < t r := by
    by_contra hcon
    push Not at hcon
    have e0 := hcon 0 (by norm_num)
    have e1 := hcon 1 (by norm_num)
    have e2 := hcon 2 (by norm_num)
    have hall : ∀ l, t l = t 0 := by
      intro l
      rw [show l = 3 * (l / 3) + l % 3 by omega, hper]
      have : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> linarith
    apply h1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < T.card
    · rw [List.getElem?_rotate (by rw [hlen]; exact hi), hlen, hti _ (Nat.mod_lt _ hpos),
        hti i hi, hall ((i + 1) % T.card), hall i]
    · rw [List.getElem?_eq_none (by rw [List.length_rotate, hlen]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]
  apply p3e_block hsup hCT hn6 hn3 (fc_seq_mem hqT (r + 1)) (fun l => t (l + (r + 1)))
  · intro l
    rw [ucf_seq_add, ucf_seq_add, show l + 1 + (r + 1) = l + (r + 1) + 1 by omega]
    exact hw _
  · intro l
    show t (l + 3 + (r + 1)) = t (l + (r + 1))
    rw [show l + 3 + (r + 1) = l + (r + 1) + 3 by omega, ht3]
  · show _ < t (2 + (r + 1))
    rw [show 2 + (r + 1) = r + 3 by omega, ht3]
    exact hrbig

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
