module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique

@[expose] public section

/-!
# Persistence of pre-regular matching segments

Flocchini2017Uniform arXiv Lemma 5.3.2 p. 57, geometric part: from a Pre-regular set, each
robot gets the segment to its matching vertex of the supporting polygon (the endpoint of its
marked edge on its own side of its companion). These closed segments are pairwise disjoint, and
for any simultaneous positions on them the swarm still has the same supporting polygon with the
same marking, so a Look either sees a Regular set (destination: stay) or a Pre-regular set whose
matching vertex (for any supporting polygon, by Lemma 5.2.34) is the same endpoint; with `orStay`,
every destination allowed by `genDest` lies on the robot's segment.

The proof uses the polygon lemmas of `AsyncCirclePolyEdges` (subtask #1003) and the uniqueness
of the supporting polygon, Lemma 5.2.34 (`markedSupporting_edge_unique`, subtask #1004).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.2 p. 57 (with Lemma 5.2.34 pp. 56–57) | `preRegular_matching_segment_envelope` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Points of a segment, by the parameter of its line -/

/-- The affine parametrization of the line through `A` and `B`. -/
abbrev lm (A B : P) : ℝ →ᵃ[ℝ] P := AffineMap.lineMap A B

/-- The closed segment between the points `lm A B s` and `lm A B t` on the line through `A` and `B` is the image, under `lm A B`, of the unordered interval `Set.uIcc s t` between the parameters `s` and `t`. No hypothesis orders `s` and `t`. -/
theorem lm_seg (A B : P) (s t : ℝ) :
    segment ℝ (lm A B s) (lm A B t) = (lm A B) '' Set.uIcc s t := by
  rw [← segment_eq_uIcc, image_segment]

/-- If `a = lm A B s`, `b = lm A B t` and `z` lies in the closed segment `segment ℝ a b`, then `z = lm A B u` for some parameter `u` in the unordered interval `Set.uIcc s t`. This is the membership form of `lm_seg`. -/
theorem lm_seg_mem {A B a b z : P} {s t : ℝ} (ha : a = lm A B s) (hb : b = lm A B t)
    (hz : z ∈ segment ℝ a b) : ∃ u ∈ Set.uIcc s t, z = lm A B u := by
  rw [congrArg₂ (segment ℝ) ha hb, lm_seg] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨u, hu, rfl⟩

/-- If `a = lm A B s`, `b = lm A B t` and the parameter `u` lies in `Set.uIcc s t`, then the point `lm A B u` lies in the closed segment `segment ℝ a b`. This is the converse direction of `lm_seg_mem`. -/
theorem lm_seg_of {A B a b : P} {s t u : ℝ} (ha : a = lm A B s) (hb : b = lm A B t)
    (hu : u ∈ Set.uIcc s t) : lm A B u ∈ segment ℝ a b := by
  rw [congrArg₂ (segment ℝ) ha hb, lm_seg]
  exact ⟨u, hu, rfl⟩

/-- The parameter `0` of `lm A B` is the endpoint `A`: `A = lm A B 0`. -/
theorem lm_zero (A B : P) : A = lm A B 0 := (AffineMap.lineMap_apply_zero A B).symm

/-- The parameter `1` of `lm A B` is the endpoint `B`: `B = lm A B 1`. -/
theorem lm_one (A B : P) : B = lm A B 1 := (AffineMap.lineMap_apply_one A B).symm

/-- Two points of `[A, B]`, `y` beyond `x` towards `B`: their parameters are ordered. -/
theorem seg_order_param {A B x y : P} (hAB : A ≠ B) (hx : x ∈ segment ℝ A B)
    (hy : y ∈ segment ℝ A B) (hyx : y ∈ segment ℝ x B) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ x = lm A B s ∧ y = lm A B t := by
  obtain ⟨s, hs, hxs⟩ := lm_seg_mem (lm_zero A B) (lm_one A B) hx
  obtain ⟨t, ht, hyt⟩ := lm_seg_mem (lm_zero A B) (lm_one A B) hy
  obtain ⟨u, hu, hyu⟩ := lm_seg_mem hxs (lm_one A B) hyx
  have htu : t = u := AffineMap.lineMap_injective ℝ hAB (hyt.symm.trans hyu)
  subst htu
  rw [Set.mem_uIcc] at hs ht hu
  refine ⟨s, t, ?_, ?_, ?_, hxs, hyt⟩ <;>
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- For points `x` and `y` in the closed segment `segment ℝ A B`, one lies on the segment from the other to `B`: `y ∈ segment ℝ x B` or `x ∈ segment ℝ y B`. The order is towards `B`; no hypothesis `A ≠ B` is needed. -/
theorem seg_total {A B x y : P} (hx : x ∈ segment ℝ A B) (hy : y ∈ segment ℝ A B) :
    y ∈ segment ℝ x B ∨ x ∈ segment ℝ y B := by
  obtain ⟨s, hs, hxs⟩ := lm_seg_mem (lm_zero A B) (lm_one A B) hx
  obtain ⟨t, ht, hyt⟩ := lm_seg_mem (lm_zero A B) (lm_one A B) hy
  rw [Set.mem_uIcc] at hs ht
  rcases le_total s t with hst | hst
  · left
    rw [hyt]
    refine lm_seg_of hxs (lm_one A B) (Set.mem_uIcc.2 (Or.inl ⟨hst, ?_⟩))
    rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · right
    rw [hxs]
    refine lm_seg_of hyt (lm_one A B) (Set.mem_uIcc.2 (Or.inl ⟨hst, ?_⟩))
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- If `A ≠ B` and `x` and `y` lie in `segment ℝ A B`, and each lies on the segment from the other to `B` (`y ∈ segment ℝ x B` and `x ∈ segment ℝ y B`), then `x = y`. Thus the order towards `B` given by `seg_total` is antisymmetric. -/
theorem seg_antisymm {A B x y : P} (hAB : A ≠ B) (hx : x ∈ segment ℝ A B)
    (hy : y ∈ segment ℝ A B) (hyx : y ∈ segment ℝ x B) (hxy : x ∈ segment ℝ y B) : x = y := by
  obtain ⟨s, t, _, hst, _, hxs, hyt⟩ := seg_order_param hAB hx hy hyx
  obtain ⟨t', s', _, hts, _, hyt', hxs'⟩ := seg_order_param hAB hy hx hxy
  have h1 : s = s' := AffineMap.lineMap_injective ℝ hAB (hxs.symm.trans hxs')
  have h2 : t = t' := AffineMap.lineMap_injective ℝ hAB (hyt.symm.trans hyt')
  rw [hxs, hyt, show s = t by linarith]

/-- If `A ≠ B`, `x` and `y` lie in `segment ℝ A B`, `x ≠ y`, and `y ∈ segment ℝ x B` (so `y` is beyond `x` towards `B`), then the segment from `x` back to `A` and the segment from `y` on to `B` are disjoint: `Disjoint (segment ℝ x A) (segment ℝ y B)`. -/
theorem seg_disj {A B x y : P} (hAB : A ≠ B) (hx : x ∈ segment ℝ A B)
    (hy : y ∈ segment ℝ A B) (hxy : x ≠ y) (hyx : y ∈ segment ℝ x B) :
    Disjoint (segment ℝ x A) (segment ℝ y B) := by
  obtain ⟨s, t, hs0, hst, ht1, hxs, hyt⟩ := seg_order_param hAB hx hy hyx
  have hne : s ≠ t := fun h => hxy (by rw [hxs, hyt, h])
  have hlt : s < t := lt_of_le_of_ne hst hne
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a, ha, hza⟩ := lm_seg_mem hxs (lm_zero A B) hz1
  obtain ⟨b, hb, hzb⟩ := lm_seg_mem hyt (lm_one A B) hz2
  have hab : a = b := AffineMap.lineMap_injective ℝ hAB (hza.symm.trans hzb)
  subst hab
  rw [Set.mem_uIcc] at ha hb
  rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- On `[A, B]` with `x` before `y`: a point of `[x, A]` and a point of `[y, B]` keep that order. -/
theorem seg_keep_order {A B x y a b : P} (hAB : A ≠ B) (hx : x ∈ segment ℝ A B)
    (hy : y ∈ segment ℝ A B) (hyx : y ∈ segment ℝ x B) (ha : a ∈ segment ℝ x A)
    (hb : b ∈ segment ℝ y B) : b ∈ segment ℝ a B ∧ a ∈ segment ℝ A b := by
  obtain ⟨s, t, hs0, hst, ht1, hxs, hyt⟩ := seg_order_param hAB hx hy hyx
  obtain ⟨α, hα, haα⟩ := lm_seg_mem hxs (lm_zero A B) ha
  obtain ⟨β, hβ, hbβ⟩ := lm_seg_mem hyt (lm_one A B) hb
  rw [Set.mem_uIcc] at hα hβ
  constructor
  · rw [hbβ]
    refine lm_seg_of haα (lm_one A B) (Set.mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)) <;>
      rcases hα with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hβ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rw [haα]
    refine lm_seg_of (lm_zero A B) hbβ (Set.mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)) <;>
      rcases hα with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hβ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-! ## Indices of the polygon -/

/-- The closed edge `k` of the polygon `(o, ρ, φ)` with `n` vertices. -/
abbrev edgeSeg (o : P) (ρ φ : ℝ) (n k : ℕ) : Set P :=
  segment ℝ (polyVertex o ρ φ n k) (polyVertex o ρ φ n (k + 1))

/-- The vertex function is periodic in its index with period `n`, when `0 < n`: if `n ∣ N`, then shifting the index `k` by `N` gives the same vertex, `polyVertex o ρ φ n (k + N) = polyVertex o ρ φ n k`, for the polygon with centre `o`, radius `ρ` and phase `φ`. -/
theorem polyVertex_add_dvd (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) (k N : ℕ) (hN : n ∣ N) :
    polyVertex o ρ φ n (k + N) = polyVertex o ρ φ n k := by
  obtain ⟨c, rfl⟩ := hN
  rw [polyVertex_mod o ρ φ hn (k + n * c), polyVertex_mod o ρ φ hn k, Nat.add_mul_mod_self_left]

/-- The successor vertex can be indexed by the reduced index: when `0 < n`, `polyVertex o ρ φ n (K + 1) = polyVertex o ρ φ n (K % n + 1)`. The reduction `K % n` is taken before adding `1`. -/
theorem polyVertex_mod_succ (o : P) (ρ φ : ℝ) {n : ℕ} (hn : 0 < n) (K : ℕ) :
    polyVertex o ρ φ n (K + 1) = polyVertex o ρ φ n (K % n + 1) := by
  have h := Nat.mod_add_div K n
  have : K + 1 = (K % n + 1) + n * (K / n) := by
    generalize n * (K / n) = Z at h
    omega
  rw [this, polyVertex_add_dvd o ρ φ hn _ _ (Dvd.intro _ rfl)]

/-- Every edge of the marking's parity holds exactly two points. -/
theorem edgePair_of_parity {S : Finset P} {o : P} {ρ φ : ℝ} {m : ℕ}
    (h : IsMarkedSupporting S o ρ φ m) (hpos : 0 < S.card) (k : ℕ) (hk : k % 2 = m % 2) :
    EdgePair S o ρ φ k := by
  obtain ⟨-, hev, hall⟩ := h
  obtain ⟨r, hr⟩ := hev.mul_right m
  have hle : m ≤ S.card * m := Nat.le_mul_of_pos_left m hpos
  have hj : 2 * ((k + S.card * m - m) / 2) + m = k + S.card * m := by
    generalize S.card * m = X at hr hle
    omega
  have h1 := (hall ((k + S.card * m - m) / 2)).1
  unfold EdgePair at h1 ⊢
  rw [hj, Nat.add_right_comm, polyVertex_add_dvd o ρ φ hpos _ _ (Dvd.intro _ rfl),
    polyVertex_add_dvd o ρ φ hpos _ _ (Dvd.intro _ rfl)] at h1
  exact h1

/-! ## The theorem -/

/-- Let `n ≥ 5`, let `p : Fin n → P` be injective, and let the configuration `Finset.univ.image p` be pre-regular (`hpre`). Then there is a destination assignment `d : Fin n → P` such that the closed segments `segment ℝ (p i) (d i)` are pairwise disjoint for `i ≠ j`, and for every configuration `q` with `q i` on the segment of `i` for all `i`, every destination allowed by `genDest W Fs Cr` for robot `i` at `q i` stays on the segment `segment ℝ (p i) (d i)`. The rules `W`, `Fs` and `Cr` are the walker, finish and critical rules of `genDest`. -/
theorem preRegular_matching_segment_envelope {n : ℕ} (hn : 5 ≤ n)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (p : Fin n → P)
    (hp : Function.Injective p) (hpre : IsPreRegular (Finset.univ.image p)) :
    ∃ d : Fin n → P,
      (∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (d i)) (segment ℝ (p j) (d j))) ∧
      (∀ q : Fin n → P, (∀ i, q i ∈ segment ℝ (p i) (d i)) →
        ∀ i, genDest W Fs Cr (Finset.univ.image q) (q i) ⊆ segment ℝ (p i) (d i)) := by
  classical
  have hcard : (Finset.univ.image p).card = n := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, o, ρ, φ, m, hsup⟩ := hpre
  have hρ : 0 < ρ := hsup.1
  obtain ⟨h, hh⟩ : Even n := hcard ▸ hsup.2.1
  have hn0 : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  have h2n : 2 ∣ n := ⟨h, by omega⟩
  -- the edges of the marking's parity, indexed by `e < h`
  have hpair : ∀ k, k % 2 = m % 2 →
      ((Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n k).card = 2 := by
    intro k hk
    have := edgePair_of_parity hsup (by omega) k hk
    unfold EdgePair at this
    rw [hcard] at this
    convert this using 3
  have hF1 : ∀ k l (x : P), k < n → l < n → k % 2 = l % 2 → x ∈ edgeSeg o ρ φ n k →
      x ∈ edgeSeg o ρ φ n l → k = l := by
    intro k l x hk hl hkl hxk hxl
    rcases polyEdge_inter o φ hn3 hρ hk hl hxk hxl with
      h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
  have hEq : ∀ (x : P) e1 e2, e1 < h → e2 < h → x ∈ edgeSeg o ρ φ n (2 * e1 + m % 2) →
      x ∈ edgeSeg o ρ φ n (2 * e2 + m % 2) → e1 = e2 := by
    intro x e1 e2 he1 he2 h1 h2
    have := hF1 _ _ x (by omega) (by omega) (by omega) h1 h2
    omega
  have hmemS : ∀ i, p i ∈ Finset.univ.image p := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- every point lies on a marked edge
  have hcover : ∀ i, ∃ e < h, p i ∈ edgeSeg o ρ φ n (2 * e + m % 2) := by
    intro i
    by_contra hno
    push Not at hno
    let F : ℕ → Finset P := fun e =>
      (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e + m % 2)
    have hdisj : ((Finset.range h : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
      intro e1 he1 e2 he2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [F, Finset.mem_filter] at hx1 hx2
      simp only [Finset.coe_range, Set.mem_Iio] at he1 he2
      exact hne (hEq x e1 e2 he1 he2 hx1.2 hx2.2)
    have hcU : ((Finset.range h).biUnion F).card = n := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun e _ => hpair (2 * e + m % 2)
        (by omega))]
      simp
      omega
    have hsub : (Finset.range h).biUnion F ⊆ (Finset.univ.image p).erase (p i) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, he, hx⟩ := hx
      simp only [F, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨?_, hx.1⟩
      rintro rfl
      exact hno e (Finset.mem_range.1 he) hx.2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (hmemS i), hcard, hcU] at this
    omega
  choose e he hpe using hcover
  -- companions
  have hcomp_uniq : ∀ i c k, c ≠ i → p c ∈ edgeSeg o ρ φ n (2 * e i + m % 2) →
      p k ∈ edgeSeg o ρ φ n (2 * e i + m % 2) → k = i ∨ k = c := by
    intro i c k hci hc hk
    by_contra hne
    push Not at hne
    have hsub : ({p i, p c, p k} : Finset P) ⊆
        (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hmemS _, hpe i⟩
      · exact Finset.mem_filter.2 ⟨hmemS _, hc⟩
      · exact Finset.mem_filter.2 ⟨hmemS _, hk⟩
    have h3 : ({p i, p c, p k} : Finset P).card = 3 :=
      Finset.card_eq_three.2 ⟨p i, p c, p k, fun h' => hci (hp h').symm,
        fun h' => hne.1 (hp h').symm, fun h' => hne.2 (hp h').symm, rfl⟩
    have := Finset.card_le_card hsub
    rw [h3, hpair _ (by omega)] at this
    omega
  have hcomp : ∀ i, ∃ c, c ≠ i ∧ p c ∈ edgeSeg o ρ φ n (2 * e i + m % 2) := by
    intro i
    obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 (hpair (2 * e i + m % 2) (by omega))
    have ha : a ∈ (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) :=
      hE ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ (Finset.univ.image p).filter fun x => x ∈ edgeSeg o ρ φ n (2 * e i + m % 2) :=
      hE ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_filter] at ha hb
    obtain ⟨ka, -, rfl⟩ := Finset.mem_image.1 ha.1
    obtain ⟨kb, -, rfl⟩ := Finset.mem_image.1 hb.1
    by_cases hia : ka = i
    · subst hia
      exact ⟨kb, fun h' => hab (by rw [h']), hb.2⟩
    · exact ⟨ka, hia, ha.2⟩
  choose c hci hpc using hcomp
  have hce : ∀ i, e (c i) = e i := fun i =>
    hEq (p (c i)) _ _ (he (c i)) (he i) (hpe (c i)) (hpc i)
  have hcc : ∀ i, c (c i) = i := by
    intro i
    have h1 := hpc (c i)
    rw [hce i] at h1
    rcases hcomp_uniq i (c i) (c (c i)) (hci i) (hpc i) h1 with h2 | h2
    · exact h2
    · exact absurd h2 (hci (c i))
  -- the endpoints of each robot's edge
  obtain ⟨A, hA⟩ : ∃ A : Fin n → P, A = fun i => polyVertex o ρ φ n (2 * e i + m % 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin n → P, B = fun i => polyVertex o ρ φ n (2 * e i + m % 2 + 1) :=
    ⟨_, rfl⟩
  have hAB : ∀ i, A i ≠ B i := fun i => by
    rw [hA, hB]
    exact polyVertex_succ_ne o φ hn3 hρ _
  have hAc : ∀ i, A (c i) = A i := fun i => by rw [hA]; simp only [hce i]
  have hBc : ∀ i, B (c i) = B i := fun i => by rw [hB]; simp only [hce i]
  have hedge : ∀ i, edgeSeg o ρ φ n (2 * e i + m % 2) = segment ℝ (A i) (B i) := fun i => by
    rw [hA, hB]
  have hpAB : ∀ i, p i ∈ segment ℝ (A i) (B i) := fun i => hedge i ▸ hpe i
  have hcAB : ∀ i, p (c i) ∈ segment ℝ (A i) (B i) := fun i => hedge i ▸ hpc i
  have hpne : ∀ i, p i ≠ p (c i) := fun i h' => hci i (hp h').symm
  obtain ⟨d, hd⟩ : ∃ d : Fin n → P,
      d = fun i => if p (c i) ∈ segment ℝ (p i) (B i) then A i else B i := ⟨_, rfl⟩
  have hcase1 : ∀ i, p (c i) ∈ segment ℝ (p i) (B i) → d i = A i ∧ d (c i) = B i := by
    intro i hci'
    refine ⟨by rw [hd]; dsimp only; rw [ite_eq_left hci'], ?_⟩
    have hn' : p (c (c i)) ∉ segment ℝ (p (c i)) (B (c i)) := by
      rw [hcc i, hBc i]
      intro h'
      exact hpne i (seg_antisymm (hAB i) (hpAB i) (hcAB i) hci' h')
    rw [hd]
    dsimp only
    rw [ite_eq_right hn', hBc i]
  have hcase2 : ∀ i, p (c i) ∉ segment ℝ (p i) (B i) →
      d i = B i ∧ d (c i) = A i ∧ p i ∈ segment ℝ (p (c i)) (B i) := by
    intro i hci'
    have hord := (seg_total (hpAB i) (hcAB i)).resolve_left hci'
    refine ⟨by rw [hd]; dsimp only; rw [ite_eq_right hci'], ?_, hord⟩
    have hy : p (c (c i)) ∈ segment ℝ (p (c i)) (B (c i)) := by
      rw [hcc i, hBc i]
      exact hord
    rw [hd]
    dsimp only
    rw [ite_eq_left hy, hAc i]
  have hdedge : ∀ i, segment ℝ (p i) (d i) ⊆ segment ℝ (A i) (B i) := by
    intro i
    refine (convex_segment _ _).segment_subset (hpAB i) ?_
    rw [hd]
    simp only
    split_ifs
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hdisj : ∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (d i)) (segment ℝ (p j) (d j)) := by
    intro i j hij
    by_cases hej : e i = e j
    · have hj : j = c i := by
        have h1 := hpe j
        rw [← hej] at h1
        exact (hcomp_uniq i (c i) j (hci i) (hpc i) h1).resolve_left (Ne.symm hij)
      subst hj
      by_cases hcs : p (c i) ∈ segment ℝ (p i) (B i)
      · obtain ⟨h1, h2⟩ := hcase1 i hcs
        rw [h1, h2]
        exact seg_disj (hAB i) (hpAB i) (hcAB i) (hpne i) hcs
      · obtain ⟨h1, h2, h3⟩ := hcase2 i hcs
        rw [h1, h2]
        exact (seg_disj (hAB i) (hcAB i) (hpAB i) (hpne i).symm h3).symm
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 := hdedge i hz1
      have h2 := hdedge j hz2
      rw [← hedge] at h1 h2
      exact hej (hEq z _ _ (he i) (he j) h1 h2)
  refine ⟨d, hdisj, ?_⟩
  intro q hq i
  have hqAB : ∀ k, q k ∈ segment ℝ (A k) (B k) := fun k => hdedge k (hq k)
  have hqe : ∀ k, q k ∈ edgeSeg o ρ φ n (2 * e k + m % 2) := fun k => (hedge k).symm ▸ hqAB k
  have hqinj : Function.Injective q := by
    intro a b hab
    by_contra hne
    exact Set.disjoint_left.1 (hdisj a b hne) (hq a) (hab ▸ hq b)
  have hcard' : (Finset.univ.image q).card = n := by
    rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
  -- the polygon still supports the new positions, with the same marking
  have hsup' : IsMarkedSupporting (Finset.univ.image q) o ρ φ m := by
    refine ⟨hρ, by rw [hcard']; exact ⟨h, hh⟩, fun j => ⟨?_, ?_⟩⟩
    · unfold EdgePair
      rw [hcard', polyVertex_mod_succ o ρ φ hn0 (2 * j + m), polyVertex_mod o ρ φ hn0 (2 * j + m)]
      have hl : (2 * j + m) % n < n := Nat.mod_lt _ hn0
      have hlp : (2 * j + m) % n % 2 = m % 2 := by
        rw [Nat.mod_mod_of_dvd _ h2n]
        omega
      obtain ⟨e0, he0, hl0⟩ : ∃ e0 < h, (2 * j + m) % n = 2 * e0 + m % 2 :=
        ⟨((2 * j + m) % n - m % 2) / 2, by omega, by omega⟩
      rw [hl0]
      obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by rw [hpair (2 * e0 + m % 2) (by omega)]; omega)
      rw [Finset.mem_filter] at hx0
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx0.1
      have hea : e a = e0 := (hEq (p a) _ _ (he a) he0 (hpe a) hx0.2).symm ▸ rfl
      have hea' : e0 = e a := hEq (p a) _ _ he0 (he a) hx0.2 (hpe a)
      subst hea'
      refine Finset.card_eq_two.2 ⟨q a, q (c a), fun h' => hci a (hqinj h').symm, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxe⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        have hek : e k = e a := hEq (q k) _ _ (he k) (he a) (hqe k) hxe
        have h1 := hpe k
        rw [hek] at h1
        rcases hcomp_uniq a (c a) k (hci a) (hpc a) h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hqe a⟩
        · refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          have h1 := hqe (c a)
          rw [hce a] at h1
          exact h1
    · unfold EdgeEmpty
      rw [hcard', polyVertex_mod_succ o ρ φ hn0 (2 * j + m + 1),
        polyVertex_mod o ρ φ hn0 (2 * j + m + 1)]
      intro x hx hxo
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      have hl : (2 * j + m + 1) % n < n := Nat.mod_lt _ hn0
      have hlp : (2 * j + m + 1) % n % 2 = (m + 1) % 2 := by
        rw [Nat.mod_mod_of_dvd _ h2n]
        omega
      have hk : 2 * e k + m % 2 < n := by have := he k; omega
      have hsne := polyVertex_succ_ne o φ hn3 hρ ((2 * j + m + 1) % n)
      rcases polyEdge_inter o φ hn3 hρ hk hl (hqe k) (openSegment_subset_segment ℝ _ _ hxo)
        with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · rw [h2, left_mem_openSegment_iff] at hxo
        exact hsne hxo
      · rw [h2, h1, right_mem_openSegment_iff] at hxo
        exact hsne hxo
      · have hv : polyVertex o ρ φ n (2 * e k + m % 2) =
            polyVertex o ρ φ n ((2 * j + m + 1) % n + 1) := by
          rw [h1, h2, polyVertex_mod o ρ φ hn0 n, Nat.mod_self]
        rw [h3, hv, right_mem_openSegment_iff] at hxo
        exact hsne hxo
      · rw [h3, left_mem_openSegment_iff] at hxo
        exact hsne hxo
  -- the matching vertex of every robot is still the end of its segment
  have hmatch : ¬ IsRegular (Finset.univ.image q) →
      matchDest (Finset.univ.image q) (q i) ⊆ segment ℝ (p i) (d i) := by
    intro hR
    rintro v ⟨o', ρ', φ', m', j', hsup2, hxin, hv, hno⟩
    obtain ⟨j, hj⟩ := markedSupporting_edge_unique (by rw [hcard']; omega) hR hsup' hsup2 j'
    rw [hcard'] at hj hxin hv
    rw [polyVertex_mod_succ o ρ φ hn0 (2 * j + m), polyVertex_mod o ρ φ hn0 (2 * j + m)] at hj
    have hl : (2 * j + m) % n < n := Nat.mod_lt _ hn0
    have hlp : (2 * j + m) % n % 2 = m % 2 := by
      rw [Nat.mod_mod_of_dvd _ h2n]
      omega
    obtain ⟨e0, he0, hl0⟩ : ∃ e0 < h, (2 * j + m) % n = 2 * e0 + m % 2 :=
      ⟨((2 * j + m) % n - m % 2) / 2, by omega, by omega⟩
    rw [hl0] at hj
    have hqi0 : q i ∈ edgeSeg o ρ φ n (2 * e0 + m % 2) := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hxin
        exact hxin
      · rw [h1, h2, segment_symm] at hxin
        exact hxin
    have hei : e0 = e i := hEq (q i) _ _ he0 (he i) hqi0 (hqe i)
    subst hei
    have hvAB : v = A i ∨ v = B i := by
      rw [hA, hB]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inl h2
    have hmem : q (c i) ∈ Finset.univ.image q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hqne : q (c i) ≠ q i := fun h' => hci i (hqinj h')
    by_cases hvd : v = d i
    · rw [hvd]
      exact right_mem_segment ℝ _ _
    exfalso
    by_cases hcs : p (c i) ∈ segment ℝ (p i) (B i)
    · obtain ⟨h1, h2⟩ := hcase1 i hcs
      have hvB : v = B i := hvAB.resolve_left (fun h' => hvd (h'.trans h1.symm))
      have hqi := hq i
      have hqc := hq (c i)
      rw [h1] at hqi
      rw [h2] at hqc
      have := (seg_keep_order (hAB i) (hpAB i) (hcAB i) hcs hqi hqc).1
      rw [segment_symm, ← hvB] at this
      exact hqne (hno _ hmem this)
    · obtain ⟨h1, h2, h3⟩ := hcase2 i hcs
      have hvA : v = A i := hvAB.resolve_right (fun h' => hvd (h'.trans h1.symm))
      have hqi := hq i
      have hqc := hq (c i)
      rw [h1] at hqi
      rw [h2] at hqc
      have := (seg_keep_order (hAB i) (hcAB i) (hpAB i) h3 hqc hqi).2
      rw [← hvA] at this
      exact hqne (hno _ hmem this)
  have hP : IsPreRegular (Finset.univ.image q) :=
    ⟨by rw [hcard']; omega, o, ρ, φ, m, hsup'⟩
  intro z hz
  unfold genDest orStay at hz
  split_ifs at hz with hne
  · by_cases hR : IsRegular (Finset.univ.image q)
    · have hst : genStep W Fs Cr (Finset.univ.image q) (q i) = {q i} := by
        unfold genStep
        rw [ite_eq_left hR]
      rw [hst, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hq i
    · have hst : genStep W Fs Cr (Finset.univ.image q) (q i) =
          matchDest (Finset.univ.image q) (q i) := by
        unfold genStep
        rw [ite_eq_right hR, ite_eq_left hP]
      rw [hst] at hz
      exact hmatch hR hz
  · rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hq i

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
