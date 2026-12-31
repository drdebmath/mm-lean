module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Aperiodic radial completions for n >= 7 (Thm 5.2.32)

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.32 p. 56 and Lemma 5.2.14 p. 44.
Subtask of #1111 (#1091).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.32 (n >= 8 via Lemma 5.2.14; n = 7 odd) | `aperiodic_completions_finite` | PROVED |
| Thm 5.2.32 p. 56 (analogy classes of an Aperiodic set have one or two points) | `apf_select`, `apf_walker` | PROVED |
| Obs. 5.2.13 p. 44 (three edge lines fix the regular polygon), Lemma 5.2.14 p. 44 (at most one completion, here: a completion is fixed by four non-moving points) | `apf_unique` | PROVED |
| Lemma 5.2.1 (Pre-regular sets have even size; odd `n` gives no completion) | in `aperiodic_completions_finite` | PROVED |

Proof. Class 4 means period `= n`, so `alphaSeq` is injective and an analogy class (of `S` for
Move All to SEC, of `F(S)` for the walkers, the footprints keeping the angle sequences) has at most
two points: `|M| ≤ 2`. A completion `T` has `|T| = n`, so `n` is even (else there is none) and
`n ≥ 8`. Among four marked edges of a supporting polygon of `T`, at most two points are movers, so
one edge holds two fixed points `p₁ ≠ p₂` and two further edges hold fixed points `p₃`, `p₅`
(`apf_exists`). These data (with the index offsets of the three edges) determine `T`
(`apf_unique`): `p₁p₂` fixes the edge normal up to sign and `p₃` fixes the sign, hence the
rotation; the three edge lines through `p₁`, `p₃`, `p₅` fix centre and apothem (a line meets the
unit circle in at most two points, `apf_three`); the centre of `SED(S)` lies strictly inside every
edge line (else `S` would be Half-disk, `apf_inside`), so each mover is the unique point of its
ray on the polygon. The data range over a finite set, so the completions are finite. This replaces
the paper's three-consecutive-points case analysis of Lemma 5.2.14 by this direct argument; no
bound "at most one" is stated, only the finiteness the stub asks for.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Coordinate form of the inner product against a unit vector at angle `a`: for `v w : P`, the inner product of `v - w` with `!₂[Real.cos a, Real.sin a]` is the difference of the `0`-coordinates times `Real.cos a` plus the difference of the `1`-coordinates times `Real.sin a`. -/
theorem apf_inner (v w : P) (a : ℝ) :
    inner ℝ (v - w) (!₂[Real.cos a, Real.sin a] : P) =
      (v.ofLp 0 - w.ofLp 0) * Real.cos a + (v.ofLp 1 - w.ofLp 1) * Real.sin a :=
  pfs_inner v w a

/-- Extensionality for points of `P` by coordinates: if `v` and `w` have the same `0`-coordinate (`h0`) and the same `1`-coordinate (`h1`), then `v = w`. -/
theorem apf_ext {v w : P} (h0 : v.ofLp 0 = w.ofLp 0) (h1 : v.ofLp 1 = w.ofLp 1) : v = w :=
  pfs_ext h0 h1

/-- Two unit vectors orthogonal to the same nonzero vector are equal or opposite. -/
theorem apf_perp {d0 d1 a b : ℝ} (hd : ¬ (d0 = 0 ∧ d1 = 0))
    (hA : d0 * Real.cos a + d1 * Real.sin a = 0) (hB : d0 * Real.cos b + d1 * Real.sin b = 0) :
    (Real.cos b = Real.cos a ∧ Real.sin b = Real.sin a) ∨
      (Real.cos b = -Real.cos a ∧ Real.sin b = -Real.sin a) :=
  pfs_perp hd hA hB

/-- A line meets the unit circle in at most two points: three distinct unit vectors with the same
inner product against `w` force `w = 0`. -/
theorem apf_three {w0 w1 c a1 a2 a3 : ℝ}
    (h1 : w0 * Real.cos a1 + w1 * Real.sin a1 = c) (h2 : w0 * Real.cos a2 + w1 * Real.sin a2 = c)
    (h3 : w0 * Real.cos a3 + w1 * Real.sin a3 = c)
    (d12 : ¬ (Real.cos a1 = Real.cos a2 ∧ Real.sin a1 = Real.sin a2))
    (d13 : ¬ (Real.cos a1 = Real.cos a3 ∧ Real.sin a1 = Real.sin a3))
    (d23 : ¬ (Real.cos a2 = Real.cos a3 ∧ Real.sin a2 = Real.sin a3)) :
    w0 = 0 ∧ w1 = 0 :=
  pfs_three h1 h2 h3 d12 d13 d23

/-- If two normal angles agree, the second polygon is the first one with indices shifted by `s`. -/
theorem apf_shift {φ φ' : ℝ} {n i i' s : ℕ} (hn : 0 < n) (hs : s + i' = n * i' + i)
    (hc : Real.cos (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
      Real.cos (φ + Real.pi * (2 * (i : ℝ) + 1) / n))
    (hsn : Real.sin (φ' + Real.pi * (2 * (i' : ℝ) + 1) / n) =
      Real.sin (φ + Real.pi * (2 * (i : ℝ) + 1) / n)) (e : ℕ) :
    polyEdgesNormal φ' n e = polyEdgesNormal φ n (e + s) ∧
      ∀ (o : P) (ρ : ℝ), polyVertex o ρ φ' n e = polyVertex o ρ φ n (e + s) :=
  pfs_shift hn hs hc hsn e

/-- Marked edges `2a + p`, `2b + p` with `a, b < n/2` (`n` even) are distinct modulo `n`. -/
theorem apf_idx_inj {n a b p : ℕ} (he : 2 ∣ n) (ha : a < n / 2) (hb : b < n / 2)
    (h : (2 * a + p) % n = (2 * b + p) % n) : a = b :=
  pfs_idx_inj he ha hb h

/-- Pigeonhole choice among four counts: if `c 0 + c 1 + c 2 + c 3 ≤ 2`, there are distinct `a b e < 4` with `c a = 0` and `c b ≤ 1` and `c e ≤ 1`. No hypothesis on `c` beyond the total bound is used. -/
theorem apf_pick (c : ℕ → ℕ) (h : c 0 + c 1 + c 2 + c 3 ≤ 2) :
    ∃ a b e : ℕ, a < 4 ∧ b < 4 ∧ e < 4 ∧ a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ c a = 0 ∧ c b ≤ 1 ∧ c e ≤ 1 := by
  by_cases h0 : c 0 = 0
  · by_cases h1 : c 1 ≤ 1
    · by_cases h2 : c 2 ≤ 1
      · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, h0, h1, h2⟩
      · exact ⟨0, 1, 3, by omega, by omega, by omega, by omega, by omega, by omega, h0, h1, by omega⟩
    · exact ⟨0, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega, h0, by omega,
        by omega⟩
  · by_cases h1 : c 1 = 0
    · exact ⟨1, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega, h1, by omega,
        by omega⟩
    · by_cases h2 : c 2 = 0
      · exact ⟨2, 1, 3, by omega, by omega, by omega, by omega, by omega, by omega, h2, by omega,
          by omega⟩
      · exact ⟨3, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega⟩

/-! ## The moving class has at most two points -/

/-- If the cautious job for `stdWalker` and `stdFinish` on `S` returns `some (dir, M)`, then `S` is not Half-disk and the moving class `M` is either `selectC S` or `stdWalker S`. The direction `dir` plays no role in the conclusion. -/
theorem apf_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    ¬ IsHalfDisk S ∧ (M = selectC S ∨ M = stdWalker S) := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> simp_all

/-- For a nonempty `S` of class `4` (`ucfClass S = 4`), the angle sequence `alphaSeq S` is injective on `S`: distinct points of `S` have distinct `alphaSeq` values. -/
theorem apf_alpha_inj {S : Finset P} (h4 : ucfClass S = 4) (hS : S.Nonempty) :
    Set.InjOn (alphaSeq S) S := by
  unfold ucfClass at h4
  split_ifs at h4 with h0 h1 h2 h3 <;> try omega
  have hle : period S ≤ S.card := Finset.card_image_le
  have hpos : 0 < period S := Finset.card_pos.2 (hS.image _)
  unfold IsEquiangular IsBiangular IsPeriodic at *
  have : period S = S.card := by omega
  exact Finset.card_image_iff.1 this

/-- If `alphaSeq A` is injective on `A`, then for every target list `m0`, the points `y ∈ A` with `mu A y = m0` number at most two: each such `y` has `alphaSeq A y ∈ {m0, m0.reverse}`, and `alphaSeq A` is injective on `A`. -/
theorem apf_filter_mu_card {A : Finset P} (hinj : Set.InjOn (alphaSeq A) A) (m0 : List ℝ) :
    (A.filter fun y => mu A y = m0).card ≤ 2 := by
  calc (A.filter fun y => mu A y = m0).card ≤ ({m0, m0.reverse} : Finset (List ℝ)).card := by
        apply Finset.card_le_card_of_injOn (alphaSeq A)
        · intro y hy
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
          obtain ⟨-, hy⟩ := hy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          unfold mu at hy
          rcases min_choice (alphaSeq A y) (betaSeq A y) with h | h
          · rw [h] at hy; exact Or.inl hy
          · rw [h] at hy; unfold betaSeq at hy; right; rw [← hy, List.reverse_reverse]
        · exact hinj.mono (by intro y hy; simp only [Finset.coe_filter] at hy; exact hy.1)
    _ ≤ 2 := Finset.card_le_two

/-- If `alphaSeq A` is injective on `A`, then for any predicate `Q`, the picked class `pickClass A Q` is a subset of `A` with at most two points. -/
theorem apf_pick_card {A : Finset P} (hinj : Set.InjOn (alphaSeq A) A) (Q : Finset P → Prop) :
    (pickClass A Q).card ≤ 2 ∧ pickClass A Q ⊆ A := by
  unfold pickClass
  split_ifs
  · exact ⟨apf_filter_mu_card hinj _, Finset.filter_subset _ _⟩
  · simp

/-- If `alphaSeq A` is injective on `A`, then the set `walkersOnSEC A` of walkers on the SEC has at most two points. -/
theorem apf_walkers_card {A : Finset P} (hinj : Set.InjOn (alphaSeq A) A) :
    (walkersOnSEC A).card ≤ 2 := by
  unfold walkersOnSEC
  split_ifs
  · simp
  all_goals exact (apf_pick_card hinj _).1

/-- If `alphaSeq S` is injective on `S` and `S` is of class `4`, then the selected class `selectC S` is a subset of `S` with at most two points. -/
theorem apf_select {S : Finset P} (hinj : Set.InjOn (alphaSeq S) S) (h4 : ucfClass S = 4) :
    selectC S ⊆ S ∧ (selectC S).card ≤ 2 := by
  have hB : ¬ IsBiangular S := by intro h; unfold ucfClass at h4; split_ifs at h4; simp_all
  have hD : ¬ IsDoubleBiangular S := by
    intro h; unfold ucfClass at h4; split_ifs at h4; simp_all
  unfold selectC
  simp only [ite_eq_right hB, ite_eq_right hD]
  exact ⟨(apf_pick_card hinj _).2, (apf_pick_card hinj _).1⟩

/-- If `S` is nonempty, not Co-radial, its centre lies outside `S` (`center S ∉ S`), and `alphaSeq S` is injective on `S`, then the standard walkers `stdWalker S` form a subset of `S` with at most two points. -/
theorem apf_walker {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) (hc : center S ∉ S)
    (hinjα : Set.InjOn (alphaSeq S) S) : stdWalker S ⊆ S ∧ (stdWalker S).card ≤ 2 := by
  set c := center S
  set R := radius S
  obtain ⟨hcT, hRT⟩ := eqc_foot_sed hS hc
  have hRpos : 0 < R := pcd_radius_pos hS hc
  have hne : ∀ x ∈ S, x ≠ c := fun x hx h => hc (h ▸ hx)
  have hray : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ foot S x - c = k • (x - c) := by
    intro x hx
    exact ⟨R / dist x c, div_pos hRpos (dist_pos.2 (hne x hx)), by unfold foot; rw [add_sub_cancel_left]⟩
  have hinj : Set.InjOn (foot S) S := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨k, hk, hkx⟩ := hray x hx
    obtain ⟨l, hl, hly⟩ := hray y hy
    have hkl : k • (x - c) = l • (y - c) := by rw [← hkx, ← hly, hxy]
    have e : x - c = (l / k) • (y - c) := by
      calc x - c = k⁻¹ • (k • (x - c)) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        _ = (l / k) • (y - c) := by rw [hkl, smul_smul, div_eq_inv_mul]
    exact hC ⟨x, hx, y, hy, hne', by rw [e]; exact SameRay.sameRay_pos_smul_left _ (div_pos hl hk)⟩
  have hCT : ¬ IsCoRadial (footSet S) := by
    rintro ⟨x', hx', y', hy', hne'', hsr⟩
    rw [hcT] at hsr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hn : ‖foot S x - c‖ = ‖foot S y - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, eqc_foot_dist (hne x hx) hRpos.le,
        eqc_foot_dist (hne y hy) hRpos.le]
    exact hne'' (sub_left_inj.1 (hsr.eq_of_norm_eq hn))
  have halpha : ∀ x ∈ S, alphaSeq (footSet S) (foot S x) = alphaSeq S x := fun x hx =>
    pcd_alpha rfl hinj hcT hCT hray hx
  have hinjF : Set.InjOn (alphaSeq (footSet S)) (footSet S) := by
    intro f1 hf1 f2 hf2 heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf1)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf2)
    rw [halpha x hx, halpha y hy] at heq
    rw [hinjα hx hy heq]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  calc (stdWalker S).card ≤ (walkersOnSEC (footSet S)).card := by
        apply Finset.card_le_card_of_injOn (foot S)
        · intro x hx
          simp only [stdWalker, Finset.coe_filter, Set.mem_ofPred_eq] at hx
          exact hx.2
        · exact hinj.mono (by intro y hy; simp only [stdWalker, Finset.coe_filter] at hy; exact hy.1)
    _ ≤ 2 := apf_walkers_card hinjF

/-! ## Completions: rays, interior of the polygon -/

/-- Unpacking a radial completion: if `T ∈ radialCompletions S M`, there is a map `g : P → P`, injective on `S`, with `T = S.image g`, fixing every `x ∈ S` outside the moving class `M`, and moving every `x ∈ S` along the ray from `center S` by a positive factor `k` (so `g x - center S = k • (x - center S)`). -/
theorem apf_mem {S M T : Finset P} (hT : T ∈ radialCompletions S M) :
    ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧ (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) :=
  pfs_mem hT

/-- A radial completion preserves cardinality: if `T ∈ radialCompletions S M`, then `T.card = S.card`, since `T` is the image of `S` under a map injective on `S`. -/
theorem apf_card {S M T : Finset P} (hT : T ∈ radialCompletions S M) : T.card = S.card :=
  pfs_card hT

/-- The centre of `SED(S)` lies strictly inside every edge line of the supporting polygon of a
radial completion (else `S` would lie in a closed half-plane through it, i.e. be Half-disk). -/
theorem apf_inside {S M T : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT : T ∈ radialCompletions S M) {o : P} {ρ φ : ℝ} {pm : ℕ}
    (hms : IsMarkedSupporting T o ρ φ pm) (E : ℕ) :
    inner ℝ (center S - o) (polyEdgesNormal φ T.card E) < ρ * Real.cos (Real.pi / T.card) :=
  pfs_inside hn6 hH hT hms E

/-! ## Polygon data fixed by four non-moving points -/

/-- `p₁ ≠ p₂` lie on marked edge `i`, `p₃` on marked edge `j`, `p₅` on marked edge `k` of a marked
supporting polygon of `T` (three distinct marked edges); `dj`, `dk` record `j - i`, `k - i`. -/
def apfGood (T : Finset P) (p1 p2 p3 p5 : P) (dj dk : ℕ) : Prop :=
  ∃ (o : P) (ρ φ : ℝ) (pm i j k : ℕ), IsMarkedSupporting T o ρ φ pm ∧
    j % 2 = i % 2 ∧ k % 2 = i % 2 ∧ j % T.card ≠ i % T.card ∧ k % T.card ≠ i % T.card ∧
    k % T.card ≠ j % T.card ∧ p1 ≠ p2 ∧
    p1 ∈ supEdge o ρ φ T.card i ∧ p2 ∈ supEdge o ρ φ T.card i ∧
    p3 ∈ supEdge o ρ φ T.card j ∧ p5 ∈ supEdge o ρ φ T.card k ∧
    dj = (j + T.card * i - i) % T.card ∧ dk = (k + T.card * i - i) % T.card

theorem apf_exists {S M T : Finset P} (hn8 : 8 ≤ S.card) (hM2 : M.card ≤ 2)
    (hT : T ∈ radialCompletions S M) :
    ∃ p1 ∈ S, ∃ p2 ∈ S, ∃ p3 ∈ S, ∃ p5 ∈ S, ∃ dj < S.card, ∃ dk < S.card,
      apfGood T p1 p2 p3 p5 dj dk := by
  have hc := apf_card hT
  obtain ⟨-, o, ρ, φ, pm, hms⟩ := hT.1
  obtain ⟨g, -, hTe, hfix, -⟩ := apf_mem hT
  have hev := hms.2.1
  have he2 : 2 ∣ T.card := even_iff_two_dvd.mp hev
  set G := M.image g
  have hG2 : G.card ≤ 2 := Finset.card_image_le.trans hM2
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
    exact (apf_idx_inj he2 hb ha e).symm
  set cnt : ℕ → ℕ := fun a => (E a ∩ G).card
  have hsum : cnt 0 + cnt 1 + cnt 2 + cnt 3 ≤ 2 := by
    have hb : ((Finset.range 4).biUnion fun a => E a ∩ G).card = ∑ a ∈ Finset.range 4, cnt a := by
      rw [Finset.card_biUnion]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left
          (hdisj a b (by omega) (by omega) hab))
    have hsub : ((Finset.range 4).biUnion fun a => E a ∩ G) ⊆ G := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
      obtain ⟨_, _, _, h⟩ := hx
      exact h
    have := Finset.card_le_card hsub
    rw [hb] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    omega
  obtain ⟨a, b, e, ha, hb, he, hab, hae, hbe, hca, hcb, hce⟩ := apf_pick cnt hsum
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
  have hn2 : 4 ≤ T.card / 2 := by omega
  have hTpos : 0 < T.card := by omega
  refine ⟨p1, hp1S, p2, hp2S, p3, hp3S, p5, hp5S, _, hc ▸ Nat.mod_lt _ hTpos, _,
    hc ▸ Nat.mod_lt _ hTpos, o, ρ, φ, pm, 2 * a + pm, 2 * b + pm, 2 * e + pm, hms,
    by omega, by omega, ?_, ?_, ?_, h12, (Finset.mem_filter.1 hp1).2, (Finset.mem_filter.1 hp2).2,
    hp3, hp5, rfl, rfl⟩
  · intro h; exact hab (apf_idx_inj he2 (by omega) (by omega) h).symm
  · intro h; exact hae (apf_idx_inj he2 (by omega) (by omega) h).symm
  · intro h; exact hbe (apf_idx_inj he2 (by omega) (by omega) h).symm

theorem apf_nrm (v w : P) (φ : ℝ) (n k : ℕ) :
    inner ℝ (v - w) (polyEdgesNormal φ n k) =
      (v.ofLp 0 - w.ofLp 0) * Real.cos (φ + Real.pi * (2 * (k : ℝ) + 1) / n) +
        (v.ofLp 1 - w.ofLp 1) * Real.sin (φ + Real.pi * (2 * (k : ℝ) + 1) / n) :=
  apf_inner v w _

/-- Lemma 5.2.14 / Obs. 5.2.13 in the form used here: two completions with the same polygon data
coincide (the full edge fixes the rotation, three edge lines fix centre and apothem, and each mover
is the unique point of its ray on the polygon). -/
theorem apf_unique {S M T1 T2 : Finset P} (hn6 : 6 ≤ S.card) (hH : ¬ IsHalfDisk S)
    (hT1 : T1 ∈ radialCompletions S M) (hT2 : T2 ∈ radialCompletions S M) {p1 p2 p3 p5 : P}
    {dj dk : ℕ} (g1 : apfGood T1 p1 p2 p3 p5 dj dk) (g2 : apfGood T2 p1 p2 p3 p5 dj dk) :
    T1 = T2 :=
  pfs_unique hn6 hH hT1 hT2 g1 g2

/-- Thm 5.2.32 (Lemma 5.2.14): for a class-4 set of more than six points that is not Co-radial,
the moving class of the selected cautious job has only finitely many Pre-regular radial
completions (at most one for even n; none for odd n). -/
theorem aperiodic_completions_finite {S M : Finset P} {dir : Bool} (h6 : 6 < S.card)
    (hC : ¬ IsCoRadial S) (h4 : ucfClass S = 4)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (radialCompletions S M).Finite := by
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hM2 : M.card ≤ 2 := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).2
    · exact (apf_walker hSne hC hcen hinjα).2
  rcases (radialCompletions S M).eq_empty_or_nonempty with he | ⟨T0, hT0⟩
  · rw [he]; exact Set.finite_empty
  have hev : Even S.card := by
    obtain ⟨-, o, ρ, φ, pm, hms⟩ := hT0.1
    rw [← apf_card hT0]; exact hms.2.1
  have hn8 : 8 ≤ S.card := by obtain ⟨m, hm⟩ := hev; omega
  set D : Finset (P × P × P × P × ℕ × ℕ) :=
    S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range S.card ×ˢ Finset.range S.card
  refine Set.Finite.subset (D.finite_toSet.biUnion (t := fun d =>
      {T | T ∈ radialCompletions S M ∧
        apfGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_) ?_
  · apply Set.Subsingleton.finite
    intro T1 h1 T2 h2
    exact apf_unique (by omega) hH h1.1 h2.1 h1.2 h2.2
  · intro T hT
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ := apf_exists hn8 hM2 hT
    simp only [Set.mem_iUnion]
    refine ⟨(p1, p2, p3, p5, dj, dk), ?_, hT, hg⟩
    simp [D, hp1, hp2, hp3, hp5, hdj, hdk]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
