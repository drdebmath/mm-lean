module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PeriodicFourGap
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4eRot4
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniquePartner
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueNormalMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniqueTwo

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 completions centred at the SED centre are not Pre-regular

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.28 pp. 51-52 (Obs. 5.2.6, Lemma 5.2.7). Subtask of #1148 (`pt4_core`, Lemma 5.2.28).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.28 pp. 51-52 (Obs. 5.2.6, Lemma 5.2.7) | `pt4_end` | PROVED (hypotheses: `o = center S`, `5 < S.card`, `¬ IsCoRadial S`, `ucfClass S = 3`, `period S = 4`, `2 * M.card = S.card`, `M ⊆ S`, `hF`, `IsBiPeriodic S`, `∃ z ∈ S, M = analogyClass S z`, `Set.InjOn g S`, `T = S.image g`, `g` fixes non-movers, ray condition on `M`, `center T = center S`, `radius T = radius S`, `¬ IsCoRadial T`, `g` preserves `alphaSeq`, `IsMarkedSupporting T o ρ φ p`; `h3`, `hMS`, `hMc`, `hfix`, `hray`, `hrT` unused) |

Proof notes. Take a non-mover `y` (`2|M| = n`). By `hF` its analogy class has `n/4` points. With
period 4 the angle sequence `A = α^(y)` is fixed by the shift by 4 and not by the shift by 1
(`p4e_rot`, `4 ∣ n` by `p4e_per`). Bi-periodicity makes `A.reverse` a rotation `A.rotate r` of
`A`; if `r ≢ 0 (mod 4)` the points `cwSeq y (4l)` and `cwSeq y (4l + r)` (two disjoint strong
classes of `n/4` points each) all have the analogy sequence of `y`, too many for its class, so
`A` is a palindrome (`p4e_pal`). Palindrome plus period 4 give the pattern `(a, b, b, a)` with
`a ≠ b`, so `T = g(S)` (same angle sequences, `hα`) has a point `q = g y` between two gaps `a` and
the point two steps further between two gaps `b`. All clockwise gaps of `T` are its angles and
four consecutive ones sum to `2π/m` (`p4e_gapw`, a thin application of `ucf_p4_gap`, like `p4s_gap`), so `a + b = 4π/n` and one
of `a, b` exceeds `2π/n`: some point `z` of `T` has both clockwise gaps `> 2π/n`, hence makes an
angle `> 2π/n` at the centre with every other point (`p4e_iso`). But with `o = center T`, `z`
lies on a marked edge of the supporting polygon (`p4e_cover`, counting) together with a companion,
and two points of one edge of the regular `n`-gon centred at `o` make an angle `≤ 2π/n` at `o`
(`p4e_cos_edge`, a Gram-determinant inequality). Contradiction (`p4e_final`).

The hypotheses `h3`, `hMS`, `hMc`, `hfix`, `hray`, `hrT` are not needed. The `p4e_*` helpers fall
into three groups, checked against each proof term. Thin applications (one line or an alias) of a
shared lemma: `p4e_alpha_rot` (alias of `ucf_alpha_rot`, Shared/Helpers01.lean), `p4e_seq_surj`
(alias of `ucf_seq_surj`, Shared/Helpers01.lean), `p4e_inner` (alias of `ucf_inner_coords`,
Shared/Helpers01.lean), `p4e_cw_add` via `ucf_cw_rev` and `p4e_mono` via `ucf_cw_mono` and
`p4e_sum` via `ucf_cw_sum` (Shared/BasSum.lean), `p4e_partial` via `ucf_cw_partial`
(Shared/BasSum.lean, cleanup #4863), `p4e_cos_cw` via `ucf_cos_cw` (Shared/BasCosCw.lean,
cleanup #4976), `p4e_theta0` via `ucf_theta0` (Shared/BasTheta0.lean), `p4e_normsq` via
`ucf_p4_normsq` (Shared/PeriodicFourGap.lean), `p4e_rot_cancel` via `ucf_rot_cancel`
(Shared/P4eRotCancel.lean), `p4e_rot_mod` via `ucf_rot_mod` (Shared/P4eRotMod.lean),
`p4e_rot4` via `ucf_rot4` (Shared/DupP4eRot4.lean, cleanup #6665), `p4e_normal_mod` via
`polyEdgesNormal_mod` (Shared/SupuniqueNormalMod.lean), `p4e_two` via `ucf_two`
(Shared/SupuniqueTwo.lean, cleanup #5142), `p4e_partner` via `ucf_two_partner`
(Shared/SupuniquePartner.lean), and `p4e_gapw` via `ucf_p4_gap` (Shared/PeriodicFourGap.lean,
cleanup #6736). Copies, restated so that no other proof file is imported: `p4eEdge`, `p4e_edge_mod`,
`p4e_sv_eq`, `p4e_sv_le`, `p4e_sv_lt`, `p4e_idx` and `p4e_cover`, modelled on `supEdge` and the
`supUnique_*` helpers of AsyncCircleSupportingUnique.lean (Obs. 5.2.6 counting), proved here from
the `polyEdges_*` lemmas of the imported AsyncCirclePolyEdges. New helpers for `pt4_end` (own
proofs, under the heading of that name below): `p4e_rot`, `p4e_per`, `p4e_seq_inj`, `p4e_pal`,
`p4e_cos_lt`, `p4e_iso`, `p4e_vec`, `p4e_cos_edge`, `p4e_comp` and `p4e_final`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Thin applications and copied helpers (shared `ucf_*` facts; copies modelled on `supUnique_*`) -/


/-- Alias of `ucf_alpha_rot`, kept for the files that still use this name. -/
alias p4e_alpha_rot := ucf_alpha_rot

/-- Alias of `ucf_seq_surj`, kept for the files that still use this name. -/
alias p4e_seq_surj := ucf_seq_surj

/-- If the clockwise angle `cw c a b` is nonzero, then the clockwise angles from `a` to `b` and from `b` to `a` around `c` add up to a full turn: `cw c b a = 2π - cw c a b`. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem p4e_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

/-- For a non-co-radial set `S` and `y ∈ S`, the clockwise angle from `y` to `cwSeq S y i` is strictly increasing in `i` (for `i + 1 < S.card`). Proved by ranks: `fc_seq_rank` would otherwise contradict a cardinality comparison of filters. -/
theorem p4e_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- For `i < S.card`, the clockwise angle from `y` to `cwSeq S y i` equals the sum of the consecutive clockwise gaps `cw (center S) (cwSeq S y l) (cwSeq S y (l+1))` over `l < i`. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem p4e_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

/-- For a non-co-radial `S` with at least two points, the `S.card` consecutive clockwise gaps around the centre, starting at any `y ∈ S`, sum to `2π`. -/
theorem p4e_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2
/-- The squared Euclidean norm of a plane vector is the sum of the squares of its two coordinates. -/
theorem p4e_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 :=
  ucf_p4_normsq v

/-- Alias of `ucf_inner_coords`, kept for the files that still use this name. -/
alias p4e_inner := ucf_inner_coords


/-- For points `a, b` different from `c`, the cosine of the unoriented angle `∠ a c b` equals the cosine of the clockwise angle `cw c a b`. Proved by passing through complex arguments (`argAt`) and `Complex.cos_arg`. Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem p4e_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- If `S` is nonempty and `z`, `y` have the same angle sequence, then the first angles `theta S z (cwNext S z)` and `theta S y (cwNext S y)` agree: read off index 0 of the two sequences. -/
theorem p4e_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) :=
  ucf_theta0 hpos hal

/-! ## Cyclic shifts of a list with three distinct shifts -/

theorem p4e_rot_cancel {A : List ℝ} {i j : ℕ} (hij : i ≤ j) (h : A.rotate i = A.rotate j) :
    A.rotate (j - i) = A :=
  ucf_rot_cancel hij h

/-- If rotating the list `A` by `d` gives `A` back, then rotating by `i` equals rotating by `i % d`. -/
theorem p4e_rot_mod {A : List ℝ} {d : ℕ} (h : A.rotate d = A) (i : ℕ) :
    A.rotate i = A.rotate (i % d) :=
  ucf_rot_mod h i

/-! ## Cyclic shifts of a list with four distinct shifts -/

/-- Thin application of `ucf_rot4` (Shared/DupP4eRot4.lean, cleanup #6665). -/
theorem p4e_rot4 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 4)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 4 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A ∧ A.rotate 3 ≠ A :=
  ucf_rot4 hcard hmem hsub


/-- The closed edge `k` of the regular polygon `(o, ρ, φ)`, modelled on `supEdge` of AsyncCircleSupportingUnique.lean. -/
abbrev p4eEdge (o : P) (ρ φ : ℝ) (n k : ℕ) : Set P :=
  segment ℝ (polyVertex o ρ φ n k) (polyVertex o ρ φ n (k + 1))

/-- The edge `k` of the regular polygon depends only on `k` modulo `n`: `l % n = k % n` gives equal closed edges (needs `0 < n`). -/
theorem p4e_edge_mod (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) {k l : ℕ}
    (h : l % n = k % n) : p4eEdge o ρ φ n l = p4eEdge o ρ φ n k := by
  have h1 : (l + 1) % n = (k + 1) % n := by rw [Nat.add_mod, h, ← Nat.add_mod]
  simp only [p4eEdge]
  rw [polyVertex_mod o ρ φ hn l, h, ← polyVertex_mod o ρ φ hn k,
    polyVertex_mod o ρ φ hn (l + 1), h1, ← polyVertex_mod o ρ φ hn (k + 1)]

/-- The outer normal `polyEdgesNormal φ n k` of edge `k` depends only on `k % n` (needs `0 < n`), by periodicity of cosine and sine. -/
theorem p4e_normal_mod (φ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    polyEdgesNormal φ n k = polyEdgesNormal φ n (k % n) :=
  polyEdgesNormal_mod φ hn k

/-- Every point of edge `k` lies on the line of edge `k`. -/
theorem p4e_sv_eq (o : P) (ρ φ : ℝ) (n k : ℕ) {p : P} (hp : p ∈ p4eEdge o ρ φ n k) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) = ρ * Real.cos (Real.pi / n) := by
  obtain ⟨s, t, -, -, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n k) hp
  rw [he, polyEdges_left, polyEdges_right, ← add_mul, hst, one_mul]

/-- The polygon lies on the inner side of the line of each edge. -/
theorem p4e_sv_le (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 0 < n) (hρ : 0 < ρ) (k l : ℕ)
    {p : P} (hp : p ∈ p4eEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) ≤ ρ * Real.cos (Real.pi / n) := by
  have hp' : p ∈ p4eEdge o ρ φ n (l % n) := by
    rwa [p4e_edge_mod o ρ φ hn (Nat.mod_mod l n)]
  rw [p4e_normal_mod φ hn k]
  obtain ⟨s, t, hs, ht, hst, -, he⟩ := polyEdges_segment o (polyEdgesNormal φ n (k % n)) hp'
  have hA := (polyEdges_le o φ hn hρ (j := l % n) (Nat.mod_lt l hn).le (Nat.mod_lt k hn)).1
  have hB := (polyEdges_le o φ hn hρ (j := l % n + 1) (Nat.mod_lt l hn) (Nat.mod_lt k hn)).1
  rw [he]
  calc _ ≤ s * (ρ * Real.cos (Real.pi / n)) + t * (ρ * Real.cos (Real.pi / n)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht)
    _ = ρ * Real.cos (Real.pi / n) := by rw [← add_mul, hst, one_mul]

/-- A point of an edge of the same parity, other than edge `k`, lies strictly inside the line
of edge `k` (`n` even). -/
theorem p4e_sv_lt (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hkl : l % n ≠ k % n) (hpar : l % 2 = k % 2) {p : P}
    (hp : p ∈ p4eEdge o ρ φ n l) :
    inner ℝ (p - o) (polyEdgesNormal φ n k) < ρ * Real.cos (Real.pi / n) := by
  have hn0 : 0 < n := by omega
  have hp' : p ∈ p4eEdge o ρ φ n (l % n) := by
    rwa [p4e_edge_mod o ρ φ hn0 (Nat.mod_mod l n)]
  rw [p4e_normal_mod φ hn0 k]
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
theorem p4e_idx (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 3 ≤ n) (he2 : 2 ∣ n) (hρ : 0 < ρ)
    {k l : ℕ} (hpar : l % 2 = k % 2) {p : P} (hk : p ∈ p4eEdge o ρ φ n k)
    (hl : p ∈ p4eEdge o ρ φ n l) : l % n = k % n := by
  by_contra hne
  have h1 := p4e_sv_eq o ρ φ n k hk
  have h2 := p4e_sv_lt o φ hn he2 hρ hne hpar hl
  linarith

/-- In a finset with exactly two elements, containing distinct `u` and `v`, every element `w` is `u` or `v`. Thin application of `ucf_two` (Shared/SupuniqueTwo.lean, cleanup #5142). -/
theorem p4e_two {s : Finset P} (hs : s.card = 2) {u v w : P} (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hw : w ∈ s) : w = u ∨ w = v := by
  exact ucf_two hs hu hv huv hw

/-- In a finset with exactly two elements, each element `x` has a partner: some `y` in the set with `y ≠ x`. -/
theorem p4e_partner {s : Finset P} (hs : s.card = 2) {x : P} (hx : x ∈ s) :
    ∃ y ∈ s, y ≠ x :=
  ucf_two_partner hs hx

/-- Counting: every point of `S` lies on a marked edge (`n/2` disjoint edges, two points each). -/
theorem p4e_cover {S : Finset P} {o : P} {ρ φ : ℝ} {m : ℕ} (hn : 6 ≤ S.card)
    (h : IsMarkedSupporting S o ρ φ m) {x : P} (hx : x ∈ S) :
    ∃ a, x ∈ p4eEdge o ρ φ S.card (2 * a + m) := by
  classical
  obtain ⟨hρ, hev, hE⟩ := h
  have he2 : 2 ∣ S.card := even_iff_two_dvd.mp hev
  have hsub : (Finset.range (S.card / 2)).biUnion
      (fun a => S.filter fun p => p ∈ p4eEdge o ρ φ S.card (2 * a + m)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      obtain ⟨_, _, hp, _⟩ := hp
      exact hp
    · rw [Finset.card_biUnion]
      · have h2 : ∀ a ∈ Finset.range (S.card / 2),
            (S.filter fun p => p ∈ p4eEdge o ρ φ S.card (2 * a + m)).card = 2 := by
          intro a _
          exact (hE a).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        refine Finset.disjoint_left.2 fun p hpa hpb => ?_
        simp only [Finset.mem_filter] at hpa hpb
        have e := p4e_idx o φ (by omega) he2 hρ (k := 2 * a + m) (l := 2 * b + m)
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


/-! ## New helpers for `pt4_end` -/

theorem p4e_rot {S : Finset P} (hC : ¬ IsCoRadial S) (hp : period S = 4) {w : P} (hw : w ∈ S) :
    (alphaSeq S w).rotate 4 = alphaSeq S w ∧ (alphaSeq S w).rotate 1 ≠ alphaSeq S w ∧
      (alphaSeq S w).rotate 2 ≠ alphaSeq S w ∧ (alphaSeq S w).rotate 3 ≠ alphaSeq S w := by
  refine p4e_rot4 (I := S.image (alphaSeq S)) hp (fun i => ?_) (fun L hL => ?_)
  · rw [← ucf_alpha_rot hC hw i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hw i)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hw hz
    exact ⟨i, ucf_alpha_rot hC hw i⟩

/-- If `S` has more than 5 points, is not co-radial and has period 4, then `S.card` is divisible by 4. Proved from the rotation facts of `p4e_rot`: the length-`n` rotation is trivial, so `n % 4` must be `0`. -/
theorem p4e_per {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 4) :
    S.card % 4 = 0 := by
  obtain ⟨x0, hx0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h4, h1, h2, h3⟩ := p4e_rot hC hp hx0
  have e : (alphaSeq S x0).rotate S.card = alphaSeq S x0 := by
    have hl : (alphaSeq S x0).length = S.card := List.length_ofFn
    rw [← hl, List.rotate_length]
  rw [p4e_rot_mod h4 S.card] at e
  have : S.card % 4 = 0 ∨ S.card % 4 = 1 ∨ S.card % 4 = 2 ∨ S.card % 4 = 3 := by omega
  rcases this with h | h | h | h
  · exact h
  · rw [h] at e; exact absurd e h1
  · rw [h] at e; exact absurd e h2
  · rw [h] at e; exact absurd e h3

/-- For a non-co-radial `S` and `x ∈ S`, `i ↦ cwSeq S x i` is injective on indices below `S.card`: equal points have equal rank. -/
theorem p4e_seq_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) {i j : ℕ}
    (hi : i < S.card) (hj : j < S.card) (hij : cwSeq S x i = cwSeq S x j) : i = j := by
  have hi' := fc_seq_rank hC hx i hi
  have hj' := fc_seq_rank hC hx j hj
  rw [hij] at hi'
  exact hi'.symm.trans hj'

/-- With period 4, a point whose analogy class has `n/4` points has a palindromic angle sequence
(Bi-periodicity makes the reversed sequence a rotation; a nontrivial rotation would put a second
strong class of `n/4` points into the class). -/
theorem p4e_pal {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 4)
    (hB : IsBiPeriodic S) {y : P} (hy : y ∈ S)
    (hcl : 4 * (S.filter fun z => mu S z = mu S y).card = S.card) :
    (alphaSeq S y).reverse = alphaSeq S y := by
  obtain ⟨A, hAdef⟩ : ∃ A, alphaSeq S y = A := ⟨_, rfl⟩
  rw [hAdef]
  have hlen : A.length = S.card := by rw [← hAdef]; exact List.length_ofFn
  obtain ⟨h4, h1, h2, h3⟩ := p4e_rot hC hp hy
  rw [hAdef] at h4 h1 h2 h3
  have hn4 := p4e_per h5 hC hp
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z1, hz1, e1⟩ : ∃ z1 ∈ S, alphaSeq S z1 = alphaMin S := by
    have hm := Finset.min'_mem (S.image (alphaSeq S)) (hne.image _)
    obtain ⟨z1, hz1, e⟩ := Finset.mem_image.1 hm
    refine ⟨z1, hz1, ?_⟩
    rw [e, alphaMin, dif_pos hne]
  obtain ⟨z2, hz2, e2⟩ : ∃ z2 ∈ S, betaSeq S z2 = betaMin S := by
    have hm := Finset.min'_mem (S.image (betaSeq S)) (hne.image _)
    obtain ⟨z2, hz2, e⟩ := Finset.mem_image.1 hm
    refine ⟨z2, hz2, ?_⟩
    rw [e, betaMin, dif_pos hne]
  have e12 : (alphaSeq S z2).reverse = alphaSeq S z1 := by
    have := hB.2
    rw [← e1, ← e2] at this
    exact this.symm
  obtain ⟨i1, -, rfl⟩ := ucf_seq_surj hC hy hz1
  obtain ⟨i2, hi2, rfl⟩ := ucf_seq_surj hC hy hz2
  rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hAdef, List.reverse_rotate, hlen] at e12
  have hk : S.card - i2 % S.card ≤ S.card := Nat.sub_le _ _
  have hrevj : A.reverse = A.rotate (i1 + (S.card - (S.card - i2 % S.card))) := by
    have e3 := congrArg (fun L : List ℝ => L.rotate (S.card - (S.card - i2 % S.card))) e12
    simp only [List.rotate_rotate] at e3
    rw [Nat.add_sub_cancel' hk] at e3
    rw [← e3]
    have hl' : A.reverse.length = S.card := by rw [List.length_reverse, hlen]
    conv_lhs => rw [← List.rotate_length A.reverse]
    rw [hl']
  obtain ⟨j, hj⟩ : ∃ j, i1 + (S.card - (S.card - i2 % S.card)) = j := ⟨_, rfl⟩
  rw [hj, p4e_rot_mod h4 j] at hrevj
  by_cases hr0 : j % 4 = 0
  · rw [hr0, List.rotate_zero] at hrevj
    exact hrevj
  exfalso
  obtain ⟨r, hr⟩ : ∃ r, j % 4 = r := ⟨_, rfl⟩
  rw [hr] at hrevj hr0
  have hr4 : r < 4 := by rw [← hr]; exact Nat.mod_lt _ (by norm_num)
  have hArev : A.reverse ≠ A := by
    rw [hrevj]
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with h | h | h <;> rw [h]
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨m, hm⟩ : ∃ m, S.card = 4 * m := ⟨S.card / 4, by omega⟩
  have hal0 : ∀ l, alphaSeq S (cwSeq S y (4 * l)) = A := by
    intro l
    rw [ucf_alpha_rot hC hy, hAdef, p4e_rot_mod h4, show 4 * l % 4 = 0 by omega,
      List.rotate_zero]
  have hal1 : ∀ l, alphaSeq S (cwSeq S y (4 * l + r)) = A.reverse := by
    intro l
    rw [ucf_alpha_rot hC hy, hAdef, p4e_rot_mod h4, hrevj, show (4 * l + r) % 4 = r by omega]
  have hmu : ∀ z, (alphaSeq S z = A ∨ alphaSeq S z = A.reverse) → mu S z = mu S y := by
    intro z hz
    unfold mu betaSeq
    rw [hAdef]
    rcases hz with h | h <;> rw [h]
    rw [List.reverse_reverse, min_comm]
  have hE0 : ((Finset.range m).image (fun l => cwSeq S y (4 * l))).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := p4e_seq_inj hC hy (by omega) (by omega) hab
    omega
  have hE1 : ((Finset.range m).image (fun l => cwSeq S y (4 * l + r))).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := p4e_seq_inj hC hy (by omega) (by omega) hab
    omega
  have hdis : Disjoint ((Finset.range m).image (fun l => cwSeq S y (4 * l)))
      ((Finset.range m).image (fun l => cwSeq S y (4 * l + r))) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx0
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx1
    have e := congrArg (alphaSeq S) hb
    rw [hal0, hal1] at e
    exact hArev e
  have hsub : (Finset.range m).image (fun l => cwSeq S y (4 * l)) ∪
      (Finset.range m).image (fun l => cwSeq S y (4 * l + r)) ⊆
        S.filter fun z => mu S z = mu S y := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨fc_seq_mem hy _, hmu _ (Or.inl (hal0 a))⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨fc_seq_mem hy _, hmu _ (Or.inr (hal1 a))⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hE0, hE1] at this
  omega

/-- The clockwise gaps of a period-4 set are its angles, and four consecutive ones sum to
`2π/m` (`n = 4m`). Thin application of `ucf_p4_gap` (Shared/PeriodicFourGap.lean, cleanup #6736). -/
theorem p4e_gapw {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 4 * m) {y : P} (hy : y ∈ S) (hB4 : (alphaSeq S y).rotate 4 = alphaSeq S y) :
    (∀ l, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      theta S (cwSeq S y l) (cwSeq S y (l + 1))) ∧
    theta S (cwSeq S y 0) (cwSeq S y (0 + 1)) + theta S (cwSeq S y 1) (cwSeq S y (1 + 1)) +
      theta S (cwSeq S y 2) (cwSeq S y (2 + 1)) + theta S (cwSeq S y 3) (cwSeq S y (3 + 1)) =
        2 * Real.pi / m :=
  (fun h => ⟨h.1, h.2.2⟩) (ucf_p4_gap h5 hC hm hy hB4)

/-- If `0 ≤ δ < x < 2π - δ`, then `cos x < cos δ`. Case split on `x ≤ π`, using strict antitonicity of cosine on `[0, π]` and `cos (2π - x) = cos x`. -/
theorem p4e_cos_lt {δ x : ℝ} (hδ0 : 0 ≤ δ) (hlo : δ < x) (hhi : x < 2 * Real.pi - δ) :
    Real.cos x < Real.cos δ := by
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 hx hlo
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

/-- A point whose two clockwise gaps exceed `δ` is at angle more than `δ` from every other point. -/
theorem p4e_iso {S : Finset P} (hC : ¬ IsCoRadial S) (h2 : 2 ≤ S.card) {z : P} (hz : z ∈ S)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (h1 : δ < cw (center S) z (cwSeq S z 1))
    (h2' : δ < cw (center S) (cwSeq S z (S.card - 1)) z) {u : P} (hu : u ∈ S) (huz : u ≠ z) :
    Real.cos (EuclideanGeometry.angle z (center S) u) < Real.cos δ := by
  obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hC hz hu
  have hi0 : i ≠ 0 := by rintro rfl; exact huz rfl
  have hmono : ∀ d j, j + d < S.card →
      cw (center S) z (cwSeq S z j) ≤ cw (center S) z (cwSeq S z (j + d)) := by
    intro d
    induction d with
    | zero => intro j _; exact le_rfl
    | succ d ih =>
      intro j hj
      have e1 := ih j (by omega)
      have e2 := p4e_mono hC hz (i := j + d) (by omega)
      rw [show j + (d + 1) = j + d + 1 by omega]
      linarith
  have hlo : δ < cw (center S) z (cwSeq S z i) := by
    have := hmono (i - 1) 1 (by omega)
    rw [show 1 + (i - 1) = i by omega] at this
    linarith
  have hup : cw (center S) z (cwSeq S z i) ≤ cw (center S) z (cwSeq S z (S.card - 1)) := by
    have := hmono (S.card - 1 - i) i (by omega)
    rw [show i + (S.card - 1 - i) = S.card - 1 by omega] at this
    exact this
  have hlast : cw (center S) z (cwSeq S z (S.card - 1)) =
      2 * Real.pi - cw (center S) (cwSeq S z (S.card - 1)) z :=
    p4e_cw_add (by linarith)
  have hne : ∀ v ∈ S, v ≠ center S := by
    intro v hv
    by_cases hvz : v = z
    · subst hvz
      exact fc_ne_center hC hv hu (Ne.symm huz)
    · exact fc_ne_center hC hv hz hvz
  rw [p4e_cos_cw (hne z hz) (hne _ hu)]
  exact p4e_cos_lt hδ0 hlo (by linarith)

/-- The inner product of the vectors `o + (ρ cos θ, ρ sin θ) - o` and `o + (ρ cos θ', ρ sin θ') - o` is `ρ² cos (θ - θ')`. -/
theorem p4e_vec (o : P) (ρ θ θ' : ℝ) :
    inner ℝ (o + !₂[ρ * Real.cos θ, ρ * Real.sin θ] - o)
      (o + !₂[ρ * Real.cos θ', ρ * Real.sin θ'] - o) = ρ ^ 2 * Real.cos (θ - θ') := by
  rw [Real.cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Two points of one edge of the regular `n`-gon centred at `o` are at angle at most `2π/n`
from `o`. -/
theorem p4e_cos_edge (o : P) {ρ : ℝ} (φ : ℝ) {n : ℕ} (hn : 4 ≤ n) (hρ : 0 < ρ) (k : ℕ)
    {x y : P} (hx : x ∈ p4eEdge o ρ φ n k) (hy : y ∈ p4eEdge o ρ φ n k) (hxo : x ≠ o)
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
    rw [ha]; unfold polyVertex; rw [p4e_vec, sub_self, Real.cos_zero, mul_one]
  have hbb : inner ℝ b b = ρ ^ 2 := by
    rw [hb]; unfold polyVertex; rw [p4e_vec, sub_self, Real.cos_zero, mul_one]
  have hab : inner ℝ a b = ρ ^ 2 * κ := by
    rw [ha, hb]; unfold polyVertex; rw [p4e_vec, hκ, ← Real.cos_neg]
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

/-- Every point of `T` has its companion on its marked edge, at angle at most `2π/n`. -/
theorem p4e_comp {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (hn : 6 ≤ T.card) (hne : ∀ x ∈ T, x ≠ o) {z : P} (hz : z ∈ T) :
    ∃ u ∈ T, u ≠ z ∧
      Real.cos (2 * Real.pi / T.card) ≤ Real.cos (EuclideanGeometry.angle z o u) := by
  obtain ⟨a, ha⟩ := p4e_cover hn hsup hz
  have h2 : (T.filter fun x => x ∈ p4eEdge o ρ φ T.card (2 * a + p)).card = 2 :=
    (hsup.2.2 a).1
  obtain ⟨u, hu, huz⟩ := p4e_partner h2 (Finset.mem_filter.2 ⟨hz, ha⟩)
  have hu' := Finset.mem_filter.1 hu
  exact ⟨u, hu'.1, huz, p4e_cos_edge o φ (by omega) hsup.1 _ ha hu'.2 (hne z hz) (hne u hu'.1)⟩

/-- Final contradiction. Let `T` be non-co-radial with at least 6 points, supported by a marked regular polygon centred at `o = center T`. If some `z ∈ T` has both clockwise gaps (to the next and from the previous point) larger than `2π/T.card`, we get `False`: `p4e_comp` gives a companion `u` at angle at most `2π/n`, while `p4e_iso` forces angle more than `2π/n` for every other point. -/
theorem p4e_final {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (hsup : IsMarkedSupporting T o ρ φ p)
    (ho : o = center T) (hCT : ¬ IsCoRadial T) (hn : 6 ≤ T.card) {z : P} (hz : z ∈ T)
    (h1 : 2 * Real.pi / T.card < cw (center T) z (cwSeq T z 1))
    (h2 : 2 * Real.pi / T.card < cw (center T) (cwSeq T z (T.card - 1)) z) : False := by
  have hne : ∀ x ∈ T, x ≠ o := by
    intro x hx
    obtain ⟨w, hw⟩ : (T.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
    rw [ho]
    exact fc_ne_center hCT hx (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  obtain ⟨u, hu, huz, hcos⟩ := p4e_comp hsup hn hne hz
  have hδ0 : 0 ≤ 2 * Real.pi / T.card := by positivity
  have := p4e_iso hCT (by omega) hz hδ0 h1 h2 hu huz
  rw [← ho] at this
  linarith

/-- Lemma 5.2.28 (Flocchini2017Uniform, pp. 51-52): there is no period-4 completion `T = g(S)` centred at the centre of `S` that is Pre-regular. Hypotheses: `S` has more than 5 points, is not co-radial and has period 4; the movers `M` (`2|M| = n`) leave the points outside `M` fixed, and `hF` holds (each point outside `M`, a non-mover, lies on the SEC with an analogy class of `n/4` points); `S` is bi-periodic; `g` is injective on `S`, `T = g(S)`, `center T = center S`, `T` is not co-radial and `g` preserves angle sequences (`hα`); and `T` is supported by a marked regular polygon centred at `o = center S` (`hsup`). Conclusion `False`. The hypotheses `h3`, `hMS`, `hMc`, `hfix`, `hray`, `hrT` are unused. Proof: `p4e_pal` gives a palindromic angle sequence of pattern `(a, b, b, a)` with `a ≠ b`, `p4e_gapw` gives `a + b = 4π/n`, so some point has both gaps above `2π/n`, and `p4e_final` contradicts the polygon edge bound. -/
theorem pt4_end {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (ho : o = center S) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 4)
    (hM : 2 * M.card = S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card)
    (hB : IsBiPeriodic S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    False := by
  have hTc : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  have hn6 : 6 ≤ T.card := by omega
  obtain ⟨y, hyS, hyM⟩ : ∃ y ∈ S, y ∉ M := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show S ⊆ M from fun x hx => h x hx)
    omega
  have hpal := p4e_pal h5 hC hp hB hyS (hF y hyS hyM).2
  obtain ⟨h4, h1, -, -⟩ := p4e_rot hC hp hyS
  have hn4 := p4e_per h5 hC hp
  obtain ⟨m, hmS⟩ : ∃ m, S.card = 4 * m := ⟨S.card / 4, by omega⟩
  have hm : T.card = 4 * m := by omega
  obtain ⟨q, hqdef⟩ : ∃ q, g y = q := ⟨_, rfl⟩
  have hqT : q ∈ T := by rw [hT, ← hqdef]; exact Finset.mem_image_of_mem g hyS
  have hAq : alphaSeq T q = alphaSeq S y := by rw [← hqdef]; exact hα y hyS
  rw [← hAq] at hpal h4 h1
  have gap := p4e_gapw (S := T) (by omega) hCT hm hqT h4
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta T (cwSeq T q l) (cwSeq T q (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hlen : (alphaSeq T q).length = T.card := List.length_ofFn
  have hti : ∀ i < T.card, (alphaSeq T q)[i]? = some (t i) := by
    intro i hi
    rw [ht]
    simp [alphaSeq, List.getElem?_ofFn, hi]
  have hpos : 0 < T.card := by omega
  have hseqN : ∀ l, cwSeq T q (l + T.card) = cwSeq T q l := by
    intro l
    rw [← ucf_seq_mod hCT hqT (l + T.card), Nat.add_mod_right, ucf_seq_mod hCT hqT l]
  have htN : ∀ l, t (l + T.card) = t l := by
    intro l
    rw [ht, ht, show l + T.card + 1 = l + 1 + T.card by omega, hseqN, hseqN]
  have hrot : ∀ l, (alphaSeq T q).rotate (l + 4) = (alphaSeq T q).rotate l := by
    intro l
    rw [show l + 4 = 4 + l by omega, ← List.rotate_rotate, h4]
  have ht4 : ∀ l, t (l + 4) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ T q (l + 4), fc_seq_succ T q l]
    apply p4e_theta0 hpos
    rw [ucf_alpha_rot hCT hqT, ucf_alpha_rot hCT hqT, hrot]
  have hper : ∀ a r, t (4 * a + r) = t r := by
    intro a r
    induction a with
    | zero => simp
    | succ a ih => rw [show 4 * (a + 1) + r = 4 * a + r + 4 by ring, ht4, ih]
  have hrev : ∀ i < T.card, t i = t (T.card - 1 - i) := by
    intro i hi
    have e : (alphaSeq T q)[i]? = (alphaSeq T q)[T.card - 1 - i]? := by
      calc (alphaSeq T q)[i]? = (alphaSeq T q).reverse[i]? := by rw [hpal]
        _ = _ := by rw [List.getElem?_reverse (by rw [hlen]; exact hi), hlen]
    rw [hti i hi, hti _ (by omega)] at e
    exact Option.some.inj e
  have hR1 : t (T.card - 1) = t 0 := by
    have := hrev 0 (by omega)
    rw [Nat.sub_zero] at this
    exact this.symm
  have hR2 : t 2 = t 1 := by
    have := hrev 1 (by omega)
    rw [show T.card - 1 - 1 = 4 * (m - 1) + 2 by omega, hper] at this
    exact this.symm
  have hR3 : t 3 = t 0 := by
    have := hrev 3 (by omega)
    rw [show T.card - 1 - 3 = 4 * (m - 1) + 0 by omega, hper] at this
    exact this
  have hsum : t 0 + t 1 + t 2 + t 3 = 2 * Real.pi / m := by
    rw [ht, ht, ht, ht]; exact gap.2
  have hne : t 0 ≠ t 1 := by
    intro e
    have hall : ∀ l, t l = t 0 := by
      intro l
      rw [show l = 4 * (l / 4) + l % 4 by omega, hper]
      have : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> linarith [hR2, hR3, e]
    apply h1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < T.card
    · rw [List.getElem?_rotate (by rw [hlen]; exact hi), hlen, hti _ (Nat.mod_lt _ hpos),
        hti i hi, hall ((i + 1) % T.card), hall i]
    · rw [List.getElem?_eq_none (by rw [List.length_rotate, hlen]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]
  have hw : ∀ l, cw (center T) (cwSeq T q l) (cwSeq T q (l + 1)) = t l := fun l => by
    rw [ht]; exact gap.1 l
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hcard : (T.card : ℝ) = 4 * m := by exact_mod_cast hm
  have hδ' : 2 * Real.pi / m = 4 * (2 * Real.pi / T.card) := by
    rw [hcard]; field_simp; try ring
  have hab : t 0 + t 1 = 2 * (2 * Real.pi / T.card) := by linarith
  have hoT : o = center T := ho.trans hcT.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : 2 * Real.pi / T.card < t 1 := by linarith
    have hz : cwSeq T q 2 ∈ T := fc_seq_mem hqT 2
    apply p4e_final hsup hoT hCT hn6 hz
    · rw [ucf_seq_add]
      have := hw 2
      rw [show 1 + 2 = 2 + 1 by rfl, this, hR2]
      exact hb
    · rw [ucf_seq_add, show T.card - 1 + 2 = T.card + 1 by omega]
      have := hw (T.card + 1)
      rw [show T.card + 1 + 1 = 2 + T.card by omega, hseqN] at this
      have e2 : t (T.card + 1) = t 1 := by rw [show T.card + 1 = 1 + T.card by omega, htN]
      rw [this, e2]
      exact hb
  · have ha : 2 * Real.pi / T.card < t 0 := by linarith
    apply p4e_final hsup hoT hCT hn6 hqT
    · have e : cw (center T) q (cwSeq T q 1) = t 0 := hw 0
      rw [e]
      exact ha
    · have e : cw (center T) (cwSeq T q (T.card - 1)) q = t (T.card - 1) := by
        have := hw (T.card - 1)
        rwa [show T.card - 1 + 1 = T.card by omega, fc_seq_card hCT hqT] at this
      rw [e, hR1]
      exact ha

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
