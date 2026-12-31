module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a perpetual Co-radial phase comes to rest (Lemma 5.3.5, progress)

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61.
Subtask of hub #1290 (`co_radial_ends`).

If the run stayed Co-radial for ever (with the run invariant at every time), the robots would eventually stop: from some time `T` on, every position is constant and every pending *Move* ends where the robot stands.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 | `coRadial_eventually_still` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Two points `x`, `y` other than `c` on the same ray from `c`: `y - c` is a positive multiple of
`x - c`. Used in `crStill_turn_radial` to turn a `CoRadialRay` hypothesis into a scalar. -/
theorem crStill_ray_scale {c x y : P}
    (h : SameRay ℝ (x - c) (y - c)) (hx : x ≠ c) (hy : y ≠ c) :
    ∃ k : ℝ, 0 < k ∧ y - c = k • (x - c) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_pos (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  refine ⟨a / b, div_pos ha hb, smul_right_injective P hb.ne' ?_⟩
  change b • (y - c) = b • ((a / b) • (x - c))
  rw [smul_smul, show b * (a / b) = a by field_simp [hb.ne'] <;> ring]
  exact hab.symm

/-- If a point `q ≠ x` of the segment `[x, D]` satisfies `q - c = k • (x - c)`, then `D` lies on the
line through `c` and `x`: `D - c` is a multiple of `x - c`. Used in `crStill_turn_radial`. -/
theorem crStill_segment_line {c x D q : P} {k : ℝ}
    (hq : q ∈ segment ℝ x D) (hne : q ≠ x) (hk : q - c = k • (x - c)) :
    ∃ m : ℝ, D - c = m • (x - c) := by
  obtain ⟨a, b, -, -, hab, hqeq⟩ := hq
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 1 := by linarith
    exact hne (by simpa [ha, hb] using hqeq.symm)
  refine ⟨(k - a) / b, smul_right_injective P hb ?_⟩
  change b • (D - c) = b • (((k - a) / b) • (x - c))
  rw [smul_smul, show b * ((k - a) / b) = k - a by field_simp [hb] <;> ring]
  calc
    b • (D - c) = (a • x + b • D - c) - a • (x - c) := by
      rw [show b = 1 - a by linarith]
      module
    _ = (k - a) • (x - c) := by rw [hqeq, hk]; module

/-- The minimum positive angular gap of `S` is at most `π` (every angle `theta` is an `arccos`, and
the empty-family default is `0`). Used in `crStill_turn_radial` to rule out a turn of angle `π`. -/
theorem crStill_gap_le_pi (S : Finset P) : minGap S ≤ Real.pi := by
  unfold minGap
  dsimp only
  split
  · rename_i h
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    rw [← hp]
    change Real.arccos _ ≤ Real.pi
    exact Real.arccos_le_pi _
  · exact Real.pi_pos.le

/-- A turn point `D` of procedure Co-radial (on `SEC/3`, at angle `minGap S / 3` from `x`) such that
some point `q ≠ x` of the segment `[x, D]`, away from the centre, is still on the ray of `x` must be
the radial point `antiFoot S x`. In `coRadial_eventually_still` this shows that a turning Look of a
robot whose *Move* ends on its original ray is in fact a radial move to `SEC/3`. -/
theorem crStill_turn_radial {S : Finset P} {x D q : P}
    (hx : x ≠ center S) (hR : 0 < radius S)
    (hD : D ∈ turnPts S x (minGap S / 3))
    (hq : q ∈ segment ℝ x D) (hqx : q ≠ x) (hqc : q ≠ center S)
    (hray : CoRadialRay S x q) :
    D = antiFoot S x := by
  obtain ⟨k, -, hk⟩ := crStill_ray_scale hray hx hqc
  obtain ⟨m, hm⟩ := crStill_segment_line hq hqx hk
  have hDdist : dist D (center S) = radius S / 3 := hD.1
  have hDangle : theta S x D = minGap S / 3 := hD.2
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, zero_smul, sub_eq_zero] at hm
    rw [hm, dist_self] at hDdist
    linarith
  have hmpos : 0 < m := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · exfalso
      have hnorm : ‖x - center S‖ ≠ 0 :=
        (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne'
      have hangle : theta S x D = Real.pi := by
        change Real.arccos (inner ℝ (x - center S) (D - center S) /
          (‖x - center S‖ * ‖D - center S‖)) = Real.pi
        rw [hm, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_eq_abs, abs_of_neg hneg]
        have he : m * ‖x - center S‖ ^ 2 /
            (‖x - center S‖ * (-m * ‖x - center S‖)) = -1 := by
          field_simp [hnorm, hneg.ne]
        rw [he, Real.arccos_neg_one]
      linarith [crStill_gap_le_pi S, Real.pi_pos]
    · exact hpos
  have hdist : radius S / 3 = m * dist x (center S) := by
    rw [← hDdist]
    simp only [dist_eq_norm, hm, norm_smul, Real.norm_of_nonneg hmpos.le]
  have hscale : (radius S / 3) / dist x (center S) = m :=
    (div_eq_iff (dist_pos.mpr hx).ne').2 hdist
  change D = center S + ((radius S / 3) / dist x (center S)) • (x - center S)
  rw [hscale, ← hm]
  abel

/-- If `E - c` is a positive multiple of `x - c`, every point `y` of the segment `[x, E]` is on the
same open ray: `y - c` is a positive multiple of `x - c`. Used in `crStill_radial_tail` to keep the
robot on its ray while it moves towards `E`. -/
theorem crStill_segment_scale {c x E y : P} {k : ℝ}
    (hk : 0 < k) (hE : E - c = k • (x - c)) (hy : y ∈ segment ℝ x E) :
    ∃ a : ℝ, 0 < a ∧ y - c = a • (x - c) := by
  obtain ⟨s, t, hs, ht, hst, hyeq⟩ := hy
  have he : E = c + k • (x - c) := by rw [← hE]; abel
  refine ⟨s + t * k, ?_, ?_⟩
  · by_cases ht0 : t = 0
    · rw [ht0, zero_mul, add_zero]
      linarith
    · exact add_pos_of_nonneg_of_pos hs (mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hk)
  · rw [← hyeq, he, show t = 1 - s by linarith]
    module

/-- `antiFoot` depends only on the ray: for sets `U`, `S` with the same centre and radius, a point `y`
on the open ray of `x` (`y - c = k • (x - c)` with `k > 0`) has `antiFoot U y = antiFoot S x`.
Used in `crStill_radial_tail` to show the radial target of the robot does not change. -/
theorem crStill_antiFoot_scale {S U : Finset P} {x y : P} {k : ℝ}
    (hc : center U = center S) (hR : radius U = radius S) (hx : x ≠ center S)
    (hk : 0 < k) (hy : y - center S = k • (x - center S)) :
    antiFoot U y = antiFoot S x := by
  change center U + ((radius U / 3) / dist y (center U)) • (y - center U) =
    center S + ((radius S / 3) / dist x (center S)) • (x - center S)
  have hdy : dist y (center S) = k * dist x (center S) := by
    simp only [dist_eq_norm, hy, norm_smul, Real.norm_of_nonneg hk.le]
  rw [hc, hR, hdy, hy, smul_smul]
  rw [show ((radius S / 3) / (k * dist x (center S))) * k =
    (radius S / 3) / dist x (center S) by
      field_simp [hk.ne', (dist_pos.mpr hx).ne']]

/-- A *Move* from `x` to `x` stops at `x`, whatever the adversary's stopping parameter `τ`. Used in
`crStill_radial_tail` when a Look commands the robot to stay. -/
theorem crStill_stop_self (x : P) (τ : ℝ) : stopPoint x x τ 1 = x := by
  have h := stopPoint_mem_segment x x τ 1
  rwa [segment_same, Set.mem_singleton_iff] at h

open Classical in
/-- The destinations of Algorithm UCF in a Co-radial set that is not Regular, Pre-regular, Central or
Half-disk (procedure Co-radial, p. 36): the robot stays, moves radially to `antiFoot S x`, or, being
co-radial, turns to a point of `SEC/3` at angle `minGap S / 3`. Case split used by the Looks of
`coRadial_eventually_still`. -/
theorem crStill_dest_cases {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S)
    (hcentral : ¬ IsCentral S) (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ D = antiFoot S x ∨ IsCoRadialPt S x ∧ D ∈ turnPts S x (minGap S / 3) := by
  simp only [genDest, genStep, if_neg hreg, if_neg hpre, if_neg hcentral, if_neg hhalf,
    if_pos hco, orStay] at hD
  split_ifs at hD
  · unfold coRadialDest at hD
    split_ifs at hD <;>
      first
      | exact Or.inl (Set.mem_singleton_iff.mp hD)
      | exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hD))
      | exact Or.inr (Or.inr ⟨(show ClosestCoRadial S x from ‹ClosestCoRadial S x›).1, hD⟩)
  · exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- A waiting robot has no pending *Move*: the end of its pending *Move* is its position. -/
theorem crStill_idle_pend {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) : pcPend r t i = r.posAt t i := by
  simp only [pcPend, pcPendS, hi] <;> rfl

/-- One robot comes to rest. Suppose that from time `B` on robot `i` stays away from the centre, the
centre and radius are fixed, and each Look of `i` keeps its position and commands a *Move* to its
position or to its `antiFoot`. Then from some time `A ≥ B` on robot `i` stays at one point and its
pending *Move* ends there. The robot stays on the segment from its position to its radial target
`E`; the distance to `E` is nonincreasing, and a rank (`cautiousRank`) of that distance shows that
after its minimum no later Look commands a real move. -/
theorem crStill_radial_tail {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (hF : r.Fair) (i : Fin n) (B : ℕ)
    (haway : ∀ t, B ≤ t → r.posAt t i ≠ center (cfgAt r t))
    (hfixed : ∀ t, B ≤ t → center (cfgAt r t) = center (cfgAt r B) ∧
      radius (cfgAt r t) = radius (cfgAt r B))
    (hlook : ∀ t, B ≤ t → r.ev t = .look i → (r.state t).phase i = .idle →
      r.posAt (t + 1) i = r.posAt t i ∧ (r.state (t + 1)).phase i ≠ .idle ∧
      ∃ D : P, ∃ τ : ℝ, (D = r.posAt t i ∨ D = antiFoot (cfgAt r t) (r.posAt t i)) ∧
        pcPend r (t + 1) i = stopPoint (r.posAt t i) D τ 1) :
    ∃ A, B ≤ A ∧ ∀ t, A ≤ t → r.posAt t i = r.posAt A i ∧ pcPend r t i = r.posAt A i := by
  classical
  obtain ⟨L, hBL, -, hLi⟩ := pc_look_after r hF i B
  let S := cfgAt r L
  let x := r.posAt L i
  let E := antiFoot S x
  have hx : x ≠ center S := haway L hBL
  have hxmem : x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hR := (dist_pos.mpr hx).trans_le ((isSED_center ⟨x, hxmem⟩).1 x hxmem)
  have hE : E - center S = ((radius S / 3) / dist x (center S)) • (x - center S) := by
    change center S + ((radius S / 3) / dist x (center S)) • (x - center S) - center S = _
    abel
  have hEnd : ∀ t, L ≤ t → r.posAt t i ∈ segment ℝ x E →
      antiFoot (cfgAt r t) (r.posAt t i) = E := by
    intro t ht hp
    obtain ⟨k, hk, hey⟩ := crStill_segment_scale
      (div_pos (by linarith [hR]) (dist_pos.mpr hx)) hE hp
    obtain ⟨hcL, hRL⟩ := hfixed L hBL
    obtain ⟨hct, hRt⟩ := hfixed t (hBL.trans ht)
    exact crStill_antiFoot_scale (hct.trans hcL.symm) (hRt.trans hRL.symm) hx hk hey
  have hstep : ∀ t, L ≤ t → r.posAt t i ∈ segment ℝ x E →
      pcPend r t i ∈ segment ℝ (r.posAt t i) E →
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) E ∧
        pcPend r (t + 1) i ∈ segment ℝ (r.posAt (t + 1) i) E := by
    intro t ht hp hpend
    by_cases hl : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · obtain ⟨hpos, -, D, τ, hD, hnew⟩ := hlook t (hBL.trans ht) hl.1 hl.2
      have hDseg : D ∈ segment ℝ (r.posAt t i) E := by
        rcases hD with h | h
        · rw [h]; exact left_mem_segment ℝ _ _
        · rw [h, hEnd t ht hp]; exact right_mem_segment ℝ _ _
      rw [hpos, hnew]
      exact ⟨left_mem_segment ℝ _ _, (convex_segment _ _).segment_subset
        (left_mem_segment ℝ _ _) hDseg (stopPoint_mem_segment _ _ _ _)⟩
    · obtain ⟨hnew, hpos⟩ := pc_other r t i hl
      rw [hnew]
      exact ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpend hpos,
        mem_segment_iff_wbtw.mpr
          ((mem_segment_iff_wbtw.mp hpend).trans_left_right (mem_segment_iff_wbtw.mp hpos))⟩
  have htrack : ∀ k, r.posAt (L + k) i ∈ segment ℝ x E ∧
      pcPend r (L + k) i ∈ segment ℝ (r.posAt (L + k) i) E := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, crStill_idle_pend r L i hLi]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      obtain ⟨hp, hpend⟩ := hstep (L + k) (Nat.le_add_right _ _) ih.1 ih.2
      exact ⟨(convex_segment _ _).segment_subset ih.1 (right_mem_segment ℝ _ _) hp, hpend⟩
  have htrackAt : ∀ t, L ≤ t → r.posAt t i ∈ segment ℝ x E := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (htrack k).1
  have hmono : Antitone (fun k => dist (r.posAt (L + k) i) E) := by
    apply antitone_nat_of_succ_le
    intro k
    have hp := (hstep (L + k) (Nat.le_add_right _ _) (htrack k).1 (htrack k).2).1
    have hs := dist_add_dist_of_mem_segment hp
    show dist (r.posAt (L + k + 1) i) E ≤ dist (r.posAt (L + k) i) E
    linarith [dist_nonneg (x := r.posAt (L + k) i) (y := r.posAt (L + k + 1) i)]
  have hmonoAt : ∀ u v, L ≤ u → u ≤ v →
      dist (r.posAt v i) E ≤ dist (r.posAt u i) E := by
    intro u v hu huv
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le huv
    simpa only [Nat.add_assoc] using hmono (Nat.le_add_right a b)
  let rank (t : ℕ) := cautiousRank ({0} : Finset ℝ) (dist (r.posAt t i) E)
  have hex : ∃ k, ∃ t, L ≤ t ∧ rank t = k := ⟨rank L, L, le_rfl, rfl⟩
  obtain ⟨M, hLM, hM⟩ := Nat.find_spec hex
  have hstay : ∀ t, M ≤ t → r.ev t = .look i → (r.state t).phase i = .idle →
      pcPend r (t + 1) i = r.posAt t i := by
    intro t hMt hev hid
    have hLt := hLM.trans hMt
    obtain ⟨-, hbusy, D, τ, hD, hp⟩ := hlook t (hBL.trans hLt) hev hid
    by_contra hne
    have hDE : D = E := by
      rcases hD with h | h
      · exact (hne (by rw [hp, h, crStill_stop_self])).elim
      · exact h.trans (hEnd t hLt (htrackAt t hLt))
    rw [hDE] at hp
    obtain ⟨c, hct, harrival⟩ := pc_arrives r hF t i hbusy
    have hseg : pcPend r (t + 1) i ∈ segment ℝ (r.posAt t i) E := by
      rw [hp]
      exact stopPoint_mem_segment _ _ _ _
    have hs := dist_add_dist_of_mem_segment hseg
    have hpos := dist_pos.mpr (Ne.symm hne)
    have hle := hmonoAt M t hLM hMt
    have hstrict : dist (r.posAt (c + 1) i) E < dist (r.posAt M i) E := by
      rw [harrival]
      linarith
    have hdrop : rank (c + 1) < rank M := cautiousRank_lt _ dist_nonneg hstrict (by
      rw [harrival]
      rcases stopPoint_reaches_or_far (r.posAt t i) E τ 1 with h | h
      · right
        rw [hp, h, dist_self]
        exact Finset.mem_singleton_self 0
      · left
        rw [← hp] at h
        linarith)
    have hmin := Nat.find_min' hex ⟨c + 1, by omega, rfl⟩
    rw [← hM] at hmin
    exact (not_lt_of_ge hmin) hdrop
  obtain ⟨A, hMA, -, hAi⟩ := pc_look_after r hF i M
  have hconst : ∀ k, r.posAt (A + k) i = r.posAt A i ∧
      pcPend r (A + k) i = r.posAt A i := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero]
      exact ⟨rfl, crStill_idle_pend r A i hAi⟩
    | succ k ih =>
      by_cases hl : r.ev (A + k) = .look i ∧ (r.state (A + k)).phase i = .idle
      · have hMAk : M ≤ A + k := by omega
        exact ⟨(hlook (A + k) (by omega) hl.1 hl.2).1.trans ih.1,
          (hstay (A + k) hMAk hl.1 hl.2).trans ih.1⟩
      · obtain ⟨hp, hpos⟩ := pc_other r (A + k) i hl
        rw [ih.1, ih.2, segment_same, Set.mem_singleton_iff] at hpos
        exact ⟨hpos, hp.trans ih.2⟩
  refine ⟨A, by omega, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hconst k

/-- Lemma 5.3.5 (progress part, pp. 59-61): if the run stays Co-radial for ever from a frozen time
`t0`, with the Co-radial path invariant, fixed disk and excluded classes at every time, then from
some time `T` on every robot stays at one point and its pending *Move* ends there. Each robot is
eventually on or off its original ray for good; after that every Look stays or moves radially
(`crStill_dest_cases`, `crStill_turn_radial`), so `crStill_radial_tail` applies to every robot. -/
theorem coRadial_eventually_still {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : ∀ t, t0 ≤ t → IsCoRadial (cfgAt r t))
    (hinv : ∀ t, t0 ≤ t →
      CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt t)
          (fun i => segment ℝ (r.posAt t i) (pcPend r t i)) ∧
        center (cfgAt r t) = center (cfgAt r t0) ∧ radius (cfgAt r t) = radius (cfgAt r t0) ∧
        ¬ IsRegular (cfgAt r t) ∧ ¬ IsPreRegular (cfgAt r t) ∧ ¬ IsCentral (cfgAt r t) ∧
        ¬ IsHalfDisk (cfgAt r t)) :
    ∃ T, t0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, r.posAt t i = r.posAt T i ∧ pcPend r t i = r.posAt T i := by
  classical
  let S := cfgAt r t0
  let onRoot (t : ℕ) (i : Fin n) := CoRadialRay S (r.posAt t0 i) (r.posAt t i)
  have hmem : ∀ t i, r.posAt t i ∈ cfgAt r t := fun t i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have haway : ∀ t, t0 ≤ t → ∀ i, r.posAt t i ≠ center S := fun t ht i =>
    (hinv t ht).1.away i _ (left_mem_segment ℝ _ _)
  have hoffStep : ∀ t, t0 ≤ t → ∀ i, ¬ onRoot t i → ¬ onRoot (t + 1) i := by
    intro t ht i hoff hnext
    by_cases hl : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · have hp := (pc_look hT r t i hl.2 hl.1).1
      exact hoff (by simpa only [onRoot, hp] using hnext)
    · have hp := (pc_other r t i hl).2
      have he := (hinv t ht).1.root_endpoint i (r.posAt t i)
        (left_mem_segment ℝ _ _) hoff (r.posAt (t + 1) i) hp hnext
      exact hoff (by simpa only [onRoot, he] using hnext)
  have hoff : ∀ u v, t0 ≤ u → u ≤ v → ∀ i, ¬ onRoot u i → ¬ onRoot v i := by
    intro u v hu huv i hi
    have hoffAdd : ∀ k : ℕ, ¬ onRoot (u + k) i := by
      intro k
      induction k with
      | zero => simpa only [Nat.add_zero] using hi
      | succ k ih => exact hoffStep (u + k) (by omega) i ih
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huv
    rw [hk]
    exact hoffAdd k
  have hsettle : ∀ i, ∃ u, t0 ≤ u ∧ ∀ v, u ≤ v → (onRoot v i ↔ onRoot u i) := by
    intro i
    by_cases h : ∀ v, t0 ≤ v → onRoot v i
    · exact ⟨t0, le_rfl, fun v hv => ⟨fun _ => h t0 le_rfl, fun _ => h v hv⟩⟩
    · push Not at h
      obtain ⟨u, hu, hi⟩ := h
      exact ⟨u, hu, fun v hv =>
        ⟨fun h => (hoff u v hu hv i hi h).elim, fun h => (hi h).elim⟩⟩
  choose U hU using hsettle
  let B := max t0 (Finset.univ.sup U)
  have h0B : t0 ≤ B := le_max_left _ _
  have hUB : ∀ i, U i ≤ B := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hlook : ∀ t, B ≤ t → ∀ i, r.ev t = .look i → (r.state t).phase i = .idle →
      r.posAt (t + 1) i = r.posAt t i ∧ (r.state (t + 1)).phase i ≠ .idle ∧
      ∃ D : P, ∃ τ : ℝ, (D = r.posAt t i ∨ D = antiFoot (cfgAt r t) (r.posAt t i)) ∧
        pcPend r (t + 1) i = stopPoint (r.posAt t i) D τ 1 := by
    intro t ht i hev hid
    have h0t := h0B.trans ht
    obtain ⟨hpath, hct, -, hreg, hpre, hcentral, hhalf⟩ := hinv t h0t
    obtain ⟨hpos, hbusy, D, hD, τ, hpend⟩ := pc_look hT r t i hid hev
    refine ⟨hpos, hbusy, D, τ, ?_, hpend⟩
    rcases crStill_dest_cases hreg hpre hcentral hhalf (hco t h0t) hD with
      h | h | ⟨hpt, hturn⟩
    · exact Or.inl h
    · exact Or.inr h
    · have hw : ∃ y ∈ cfgAt r t, r.posAt t i ≠ y ∧ CoRadialRay (cfgAt r t) (r.posAt t i) y := by
        first
        | exact hpt
        | simpa only [IsCoRadialPt, CoRadialWith] using hpt
        | simp only [IsCoRadialPt, CoRadialWith] at hpt
          aesop
      obtain ⟨y, hy, hxy, hray⟩ := hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h => hxy (congrArg (r.posAt t) h)
      have hrayS : CoRadialRay S (r.posAt t i) (r.posAt t j) := by
        change SameRay ℝ (r.posAt t i - center S) (r.posAt t j - center S)
        simpa only [CoRadialRay, hct] using hray
      have hroot : onRoot t i := (hpath.overlap i j hij _ (left_mem_segment ℝ _ _) _
        (left_mem_segment ℝ _ _) hrayS).1
      obtain ⟨c, htc, harrival⟩ := pc_arrives r hF t i hbusy
      have hroot' : onRoot (c + 1) i :=
        ((hU i).2 _ (by have := (hUB i).trans ht; omega)).2
          (((hU i).2 t ((hUB i).trans ht)).1 hroot)
      let q := pcPend r (t + 1) i
      have hqroot : CoRadialRay S (r.posAt t0 i) q := by
        simpa only [onRoot, harrival, q] using hroot'
      have hqaway : q ≠ center S :=
        (hinv (t + 1) (by omega)).1.away i q (right_mem_segment ℝ _ _)
      have hxs : r.posAt t i ≠ center (cfgAt r t) := by
        rw [hct]
        exact haway t h0t i
      have hqs : q ≠ center (cfgAt r t) := by rw [hct]; exact hqaway
      have hqray : CoRadialRay (cfgAt r t) (r.posAt t i) q := by
        change SameRay ℝ (r.posAt t i - center (cfgAt r t)) (q - center (cfgAt r t))
        rw [hct]
        have hr : CoRadialRay S (r.posAt t0 i) (r.posAt t i) := hroot
        have hnonzero : r.posAt t0 i - center S ≠ 0 :=
          sub_ne_zero.mpr (haway t0 le_rfl i)
        exact hr.symm.trans hqroot (fun h => absurd h hnonzero)
      by_cases hqx : q = r.posAt t i
      · left
        rcases stopPoint_reaches_or_far (r.posAt t i) D τ 1 with h | h
        · exact h.symm.trans (hpend.symm.trans hqx)
        · rw [← hpend, show pcPend r (t + 1) i = r.posAt t i from hqx, dist_self] at h
          norm_num at h
      · right
        have hR := (dist_pos.mpr hxs).trans_le
          ((isSED_center ⟨_, hmem t i⟩).1 _ (hmem t i))
        have hqseg : q ∈ segment ℝ (r.posAt t i) D := by
          dsimp only [q]
          rw [hpend]
          exact stopPoint_mem_segment _ _ _ _
        exact crStill_turn_radial hxs hR hturn hqseg hqx hqs hqray
  have hstill : ∀ i, ∃ A, B ≤ A ∧ ∀ t, A ≤ t →
      r.posAt t i = r.posAt A i ∧ pcPend r t i = r.posAt A i := by
    intro i
    refine crStill_radial_tail r hF i B ?_ ?_ (fun t ht => hlook t ht i)
    · intro t ht
      rw [(hinv t (h0B.trans ht)).2.1]
      exact haway t (h0B.trans ht) i
    · intro t ht
      obtain ⟨-, hct, hRt, -⟩ := hinv t (h0B.trans ht)
      obtain ⟨-, hcB, hRB, -⟩ := hinv B h0B
      exact ⟨hct.trans hcB.symm, hRt.trans hRB.symm⟩
  choose A hA using hstill
  let T := max B (Finset.univ.sup A)
  refine ⟨T, h0B.trans (le_max_left _ _), fun t ht i => ?_⟩
  have hAi : A i ≤ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ i)
  have hAT : A i ≤ T := hAi.trans (le_max_right _ _)
  obtain ⟨hp, hpend⟩ := (hA i).2 t (hAT.trans ht)
  exact ⟨hp.trans ((hA i).2 T hAT).1.symm, hpend.trans ((hA i).2 T hAT).1.symm⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
