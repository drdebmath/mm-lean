module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CentralhalfEngineRobot
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk

@[expose] public section

/-!
# Uniform circle formation in ASYNC: outer robots are frozen at the first non-Co-radial time after the Half-disk exit

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61,
applied at the time `t4` of Lemma 5.3.6 p. 63 (hub #5149, piece B1 of #5144, the outer conjunct of
`rifInv`).

Let `c`, `R` be the centre and radius of `SED` at `t4`; the disk is fixed on `[t4, t1]`
(`half_exit_coRadial_disk_fixed`, #5170). The run invariant `HXOInv r t4 w`
(`half_exit_coRadial_inv`) says, for every robot at time `w`:
* a robot in the closed `SED/3` has its pending end in the closed `SED/3`;
* a robot strictly outside `SED/3` has its pending end on the radial segment towards its point
  `antiFoot` of `SEC/3` (a case-B refill leg or a Co-radial move of the closest robot of a ray);
* a robot at distance `≥ R/3` with a pending *Move* has another robot farther from the centre on
  its own ray (a refill leg has its robot of `SEC`, a Co-radial move or turn has the farther robots
  of its ray, which are not the closest and stay).
It holds at `t4` from the leg classes of `HalfExitAt` (`MoversClosest` for the lateral and inner
legs from `SEC/3`), and it is kept by every event of a Co-radial configuration: a fresh Look stays,
moves radially, or turns from inside `SED/3`; a moving partner is itself pending outside `SED/3`
and has a farther partner, which does not move in the same event. At `t1` a pending robot at
distance `≥ R/3` would then be co-radial with its partner, so the configuration would be Co-radial.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 at the Half-disk exit of Lemma 5.3.6 p. 63, outer conjunct of `rifInv` | `half_exit_coRadial_leave_outer` | PROVED |
| Lemma 5.3.5 pp. 59-61, run invariant on `[t4, t1]` | `half_exit_coRadial_inv` | PROVED |
| procedure Co-radial p. 36, the destinations in a Co-radial configuration | `hxo_dest` | PROVED (helper) |
| engine: one event moves at most one robot (thin application of the shared `centralHalf_engine_robot`) | `hxo_engine_robot`, `hxo_one_mover` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- One event of the engine, seen from one robot `i`: either `i` keeps its position, or the event
is a *progress* or *arrive* event of `i`, `i` was moving towards some `y`, and its new position
lies on the segment from its old position to `y` (thin application of the shared `centralHalf_engine_robot`). -/
theorem hxo_engine_robot {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨
      ∃ y : P, (r.state w).phase i = .moving y ∧
        r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y ∧
        ((∃ q, r.ev w = .progress i q) ∨ r.ev w = .arrive i) :=
  centralHalf_engine_robot r w i


/-- One event moves at most one robot. -/
theorem hxo_one_mover {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (i j : Fin n) (hij : i ≠ j)
    (hi : r.posAt (s + 1) i ≠ r.posAt s i) : r.posAt (s + 1) j = r.posAt s j := by
  rcases hxo_engine_robot r s j with hj | ⟨_, _, _, hej⟩
  · exact hj
  rcases hxo_engine_robot r s i with h | ⟨_, _, _, hei⟩
  · exact absurd h hi
  exfalso
  apply hij
  rcases hei with ⟨q, hq⟩ | hq <;> rcases hej with ⟨q', hq'⟩ | hq' <;> rw [hq] at hq' <;>
    cases hq' <;> rfl

/-- A *Look* moves no robot. -/
theorem hxo_look_pos {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (k i : Fin n)
    (hk : r.ev s = .look k) : r.posAt (s + 1) i = r.posAt s i := by
  rcases hxo_engine_robot r s i with h | ⟨_, _, _, he⟩
  · exact h
  rcases he with ⟨q, hq⟩ | hq <;> rw [hk] at hq <;> cases hq

/-- A robot that changes position had a pending *Move*. -/
theorem hxo_moved_pending {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (j : Fin n)
    (hm : r.posAt (s + 1) j ≠ r.posAt s j) : pcPend r s j ≠ r.posAt s j := by
  intro hpj
  by_cases hl : r.ev s = .look j ∧ (r.state s).phase j = .idle
  · exact hm (hxo_look_pos r s j j hl.1)
  · have h := (pc_other r s j hl).2
    rw [hpj] at h
    exact hm (rif_seg_self h)

/-- The point `antiFoot`, written out. -/
theorem hxo_af (S : Finset P) (x : P) :
    antiFoot S x = center S + (radius S / 3 / dist x (center S)) • (x - center S) := rfl

theorem hxo_af_dist (S : Finset P) {x : P} (hx : x ≠ center S) (hR : 0 ≤ radius S) :
    dist (antiFoot S x) (center S) = radius S / 3 := by
  rw [hxo_af]
  exact pc_radial_dist (dist_pos.mpr hx) (by linarith)

/-- Points on one ray from the centre have the same `antiFoot`. -/
theorem hxo_af_eq (S : Finset P) {p x : P} (hp : p ≠ center S) (hx : x ≠ center S)
    (h : SameRay ℝ (p - center S) (x - center S)) : antiFoot S p = antiFoot S x := by
  have hn := h.inv_norm_smul_eq (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hx)
  simp only [hxo_af, dist_eq_norm, div_eq_mul_inv, mul_smul, hn]

/-- Two points on one ray at the same distance from the centre are equal. -/
theorem hxo_ray_eq {c x y : P} (hx : x ≠ c) (h : SameRay ℝ (x - c) (y - c))
    (hd : dist x c = dist y c) : x = y := by
  have hy : y ≠ c := by
    intro hy
    rw [hy, dist_self] at hd
    exact hx (dist_eq_zero.mp hd)
  have hn := h.inv_norm_smul_eq (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  rw [dist_eq_norm, dist_eq_norm] at hd
  rw [hd] at hn
  have hne : ‖y - c‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  exact sub_left_inj.mp (smul_right_injective P hne hn)

/-- A point of the radial segment from `x` towards `antiFoot S x` lies on the ray of `x`, no
farther than `x`. -/
theorem hxo_ray (S : Finset P) {x p : P} (hR : 0 < radius S)
    (hx : radius S / 3 < dist x (center S)) (hp : p ∈ segment ℝ x (antiFoot S x)) :
    SameRay ℝ (p - center S) (x - center S) ∧ dist p (center S) ≤ dist x (center S) := by
  have hxc : x ≠ center S := by
    intro h
    rw [h, dist_self] at hx
    linarith
  refine ⟨?_, rif_seg_le (le_refl _) (by rw [hxo_af_dist S hxc hR.le]; exact hx.le) hp⟩
  rw [hxo_af] at hp
  obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray hp
  rw [he]
  exact SameRay.sameRay_nonneg_smul_left _
    (add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith) dist_nonneg)))

/-- On the radial segment from `x` (outside `SED/3`) towards `antiFoot S x`, the distance to the
centre is `R/3` plus the distance to `antiFoot S x`. -/
theorem hxo_ge (S : Finset P) {x p : P} (hR : 0 < radius S)
    (hx : radius S / 3 < dist x (center S)) (hp : p ∈ segment ℝ x (antiFoot S x)) :
    dist p (center S) = radius S / 3 + dist (antiFoot S x) p := by
  have hxc : x ≠ center S := by
    intro h
    rw [h, dist_self] at hx
    linarith
  have hdpos : 0 < dist x (center S) := dist_pos.mpr hxc
  have hR3 : 0 < radius S / 3 := by linarith
  have hA : antiFoot S x - center S = (radius S / 3 / dist x (center S)) • (x - center S) := by
    rw [hxo_af]; abel
  have hk1 : dist x (center S) / (radius S / 3) * (radius S / 3 / dist x (center S)) = 1 := by
    field_simp
  have hxk : center S + (dist x (center S) / (radius S / 3)) • (antiFoot S x - center S) = x := by
    rw [hA, smul_smul, hk1, one_smul]; abel
  have hp' : p ∈ segment ℝ (antiFoot S x)
      (center S + (dist x (center S) / (radius S / 3)) • (antiFoot S x - center S)) := by
    rw [hxk, segment_symm]; exact hp
  have h1 : 1 ≤ dist x (center S) / (radius S / 3) := (one_le_div hR3).mpr hx.le
  rw [rif_radial_dist h1 hp', hxo_af_dist S hxc hR.le]

/-- Strict convexity of the disk: an inner point of a chord of a closed disk is in the open disk. -/
theorem hxo_strict {c x d p : P} {ρ : ℝ} (hx : dist x c ≤ ρ) (hd : dist d c ≤ ρ)
    (hp : p ∈ segment ℝ x d) (hpx : p ≠ x) (hpd : p ≠ d) : dist p c < ρ := by
  have hxd : x ≠ d := by
    rintro rfl
    exact hpx (rif_seg_self hp)
  have h := openSegment_subset_ball_of_ne (Metric.mem_closedBall.mpr hx)
    (Metric.mem_closedBall.mpr hd) hxd (mem_openSegment_of_ne_left_right hpx.symm hpd.symm hp)
  exact Metric.mem_ball.mp h

/-- Procedure Co-radial (p. 36) in a Co-radial configuration that is not Regular, Pre-regular,
Central or Half-disk: a robot stays, moves to `antiFoot` from inside `SED/3`, moves to `antiFoot`
as the closest robot of its ray outside `SED/3`, or turns to a point of `SEC/3` as the closest
robot of its ray inside `SED/3`. -/
theorem hxo_dest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S) (hcentral : ¬ IsCentral S)
    (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S) (hxS : x ∈ S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ (D = antiFoot S x ∧ InInt3 S x) ∨
      (D = antiFoot S x ∧ ClosestCoRadial S x ∧ ¬ InSED3 S x) ∨
      (OnSEC3 S D ∧ ClosestCoRadial S x ∧ InSED3 S x) := by
  classical
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  split_ifs at hD
  · unfold coRadialDest at hD
    by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
    · simp only [h1, ↓reduceIte] at hD
      by_cases h2 : ¬ IsCoRadialPt S x ∧ InInt3 S x
      · simp only [h2] at hD
        exact Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, h2.2⟩)
      · simp only [h2] at hD
        exact Or.inl (Set.mem_singleton_iff.mp hD)
    · simp only [h1, ↓reduceIte] at hD
      by_cases h3 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
      · simp only [h3, ↓reduceIte] at hD
        by_cases h4 : ClosestCoRadial S x ∧ ¬ InSED3 S x
        · simp only [h4] at hD
          exact Or.inr (Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, h4.1, h4.2⟩))
        · simp only [h4] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
      · simp only [h3, ↓reduceIte] at hD
        by_cases h5 : ClosestCoRadial S x
        · simp only [h5, ↓reduceIte] at hD
          have hin : InSED3 S x := by
            by_contra hn
            exact h3 ⟨x, hxS, h5, hn⟩
          exact Or.inr (Or.inr (Or.inr ⟨hD.1, h5, hin⟩))
        · simp only [h5, ↓reduceIte] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
  · exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- The run invariant of the Co-radial phase after the Half-disk exit, measured against the disk
at `t4` (see the module docstring). -/
def HXOInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 w : ℕ) : Prop :=
  ∀ k : Fin n,
    (dist (r.posAt w k) (center (cfgAt r t4)) ≤ radius (cfgAt r t4) / 3 →
      dist (pcPend r w k) (center (cfgAt r t4)) ≤ radius (cfgAt r t4) / 3) ∧
    (radius (cfgAt r t4) / 3 < dist (r.posAt w k) (center (cfgAt r t4)) →
      pcPend r w k ∈ segment ℝ (r.posAt w k) (antiFoot (cfgAt r t4) (r.posAt w k))) ∧
    (radius (cfgAt r t4) / 3 ≤ dist (r.posAt w k) (center (cfgAt r t4)) →
      pcPend r w k ≠ r.posAt w k →
      ∃ k', k' ≠ k ∧
        SameRay ℝ (r.posAt w k' - center (cfgAt r t4)) (r.posAt w k - center (cfgAt r t4)) ∧
        dist (r.posAt w k) (center (cfgAt r t4)) < dist (r.posAt w k') (center (cfgAt r t4)))

/-- The closest robot of a ray has a farther robot on its ray. -/
theorem hxo_partner {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {w : ℕ} {c : P} (hc : center (cfgAt r w) = c) (k : Fin n)
    (hcl : ClosestCoRadial (cfgAt r w) (r.posAt w k)) :
    ∃ k', k' ≠ k ∧ SameRay ℝ (r.posAt w k' - c) (r.posAt w k - c) ∧
      dist (r.posAt w k) c < dist (r.posAt w k') c := by
  obtain ⟨⟨y, hy, hxy, hsr⟩, hlt⟩ := hcl
  have hd := hlt y hy ⟨hxy, hsr⟩
  obtain ⟨k', rfl⟩ := rif_cfg r w hy
  rw [hc] at hsr hd
  refine ⟨k', ?_, hsr.symm, hd⟩
  rintro rfl
  exact hxy rfl

/-- The invariant at the Half-disk exit `t4`, from the leg classes of `HalfExitAt`. -/
theorem hxo_base {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (hx : HalfExitAt r t4) : HXOInv r t4 t4 := by
  set S := cfgAt r t4 with hS
  set c := center S
  set R := radius S
  have hmem : ∀ i, r.posAt t4 i ∈ S := fun i => rif_mem r t4 i
  have hoff : ∀ i, r.posAt t4 i ≠ c := by
    intro i h
    apply hx.1
    have hm := hmem i
    rw [h] at hm
    exact hm
  have hSED := isSED_center (show S.Nonempty from ⟨_, hmem ⟨0, by omega⟩⟩)
  have hR : 0 < R :=
    (dist_pos.2 (hoff ⟨0, by omega⟩)).trans_le (hSED.1 _ (hmem ⟨0, by omega⟩))
  intro k
  rcases hx.2.2.1 k with hfr | her | ⟨hli, hcl⟩ | hrf
  · refine ⟨fun h => by rw [hfr]; exact h, fun _ => by rw [hfr]; exact left_mem_segment ℝ _ _,
      fun _ h => absurd hfr h⟩
  · obtain ⟨-, hint, q, hq, hdq, -⟩ := her
    have hint' : dist (r.posAt t4 k) c < R / 3 := hint
    refine ⟨fun _ => rif_seg_le hint'.le (le_of_eq hq) hdq, fun h => by linarith,
      fun h => by linarith⟩
  · have hin : dist (r.posAt t4 k) c ≤ R / 3 := by
      rcases hli with h | h
      · exact h.1
      · exact h.1
    have hd : dist (pcPend r t4 k) c ≤ R / 3 := by
      rcases hli with ⟨-, ⟨q, hq, hdq, -⟩, -⟩ | h
      · exact rif_seg_le hin (le_of_eq hq) hdq
      · exact h.2.1
    refine ⟨fun _ => hd, fun h => by linarith, fun hge hpend => ?_⟩
    have hnint : ¬ InInt3 S (r.posAt t4 k) := by
      intro h
      have h' : dist (r.posAt t4 k) c < R / 3 := h
      linarith
    exact hxo_partner r rfl k (hx.2.2.2.2.2.2.2 k hpend (hcl hnint))
  · obtain ⟨e, he, hex, hesec, hsr, hdseg⟩ := hrf
    have hesec' : dist e c = R := hesec
    have hec : e ≠ c := by
      intro h
      rw [h, dist_self] at hesec'
      linarith
    have hAeq : antiFoot S (r.posAt t4 k) = antiFoot S e := hxo_af_eq S (hoff k) hec hsr
    refine ⟨fun hle => rif_seg_le hle (le_of_eq (hxo_af_dist S hec hR.le)) hdseg,
      fun _ => by rw [hAeq]; exact hdseg, fun _ _ => ?_⟩
    obtain ⟨k', rfl⟩ := rif_cfg r t4 he
    refine ⟨k', ?_, hsr.symm, ?_⟩
    · rintro rfl
      exact hex rfl
    · rw [hesec']
      refine lt_of_le_of_ne (hSED.1 _ (hmem k)) ?_
      intro hd
      rw [← hesec'] at hd
      exact hex (hxo_ray_eq (hoff k) hsr hd).symm

/-- One event of a Co-radial configuration (not Regular, Pre-regular, Central or Half-disk, with
the disk of `t4`) keeps the invariant. -/
theorem hxo_step {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {t4 w : ℕ}
    (hR : 0 < radius (cfgAt r t4))
    (hcw : center (cfgAt r w) = center (cfgAt r t4)) (hrw : radius (cfgAt r w) = radius (cfgAt r t4))
    (hreg : ¬ IsRegular (cfgAt r w)) (hpre : ¬ IsPreRegular (cfgAt r w))
    (hcen : ¬ IsCentral (cfgAt r w)) (hhalf : ¬ IsHalfDisk (cfgAt r w))
    (hco : IsCoRadial (cfgAt r w)) (hinv : HXOInv r t4 w) : HXOInv r t4 (w + 1) := by
  set c := center (cfgAt r t4) with hcdef
  set R := radius (cfgAt r t4) with hRdef
  -- a pending robot at distance `≥ R/3` keeps a farther partner on its ray after the event
  have partner_step : ∀ k, R / 3 ≤ dist (r.posAt w k) c → pcPend r w k ≠ r.posAt w k →
      ∃ k'', k'' ≠ k ∧ SameRay ℝ (r.posAt (w + 1) k'' - c) (r.posAt w k - c) ∧
        dist (r.posAt w k) c < dist (r.posAt (w + 1) k'') c := by
    intro k hge hpend
    obtain ⟨k', hk'k, hray, hlt⟩ := (hinv k).2.2 hge hpend
    by_cases hm : r.posAt (w + 1) k' = r.posAt w k'
    · exact ⟨k', hk'k, by rw [hm]; exact hray, by rw [hm]; exact hlt⟩
    · have hp' := hxo_moved_pending r w k' hm
      obtain ⟨k'', hk''k', hray', hlt'⟩ := (hinv k').2.2 (by linarith) hp'
      have hstay := hxo_one_mover r w k' k'' (Ne.symm hk''k') hm
      have hk'0 : r.posAt w k' - c ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [h, dist_self] at hlt
        linarith [dist_nonneg (x := r.posAt w k) (y := c)]
      refine ⟨k'', ?_, ?_, ?_⟩
      · rintro rfl
        linarith
      · rw [hstay]
        exact hray'.trans hray (fun h => absurd h hk'0)
      · rw [hstay]
        linarith
  intro k
  by_cases hl : r.ev w = .look k ∧ (r.state w).phase k = .idle
  · obtain ⟨hpos, -, D, hD, τ, hpend⟩ := pc_look hT r w k hl.2 hl.1
    have hall : ∀ i, r.posAt (w + 1) i = r.posAt w i := fun i => hxo_look_pos r w k i hl.1
    have hdseg : pcPend r (w + 1) k ∈ segment ℝ (r.posAt w k) D := by
      rw [hpend]
      exact stopPoint_mem_segment _ _ _ _
    simp only [hall]
    set x := r.posAt w k with hxdef
    rcases hxo_dest hreg hpre hcen hhalf hco (rif_mem r w k) hD with
      hDx | ⟨hDa, hint⟩ | ⟨hDa, hcl, hnin⟩ | ⟨hon, hcl, hin⟩
    · rw [hDx] at hdseg
      have he := rif_seg_self hdseg
      rw [he]
      exact ⟨fun h => h, fun _ => left_mem_segment ℝ _ _, fun _ h => absurd rfl h⟩
    · have hint' : dist x c < R / 3 := by
        have h : dist x (center (cfgAt r w)) < radius (cfgAt r w) / 3 := hint
        rwa [hcw, hrw] at h
      have hA : dist D c ≤ R / 3 := by
        have hxc : x ≠ center (cfgAt r w) := by
          intro h
          apply hcen
          have hm := rif_mem r w k
          rw [← hxdef, h] at hm
          exact hm
        have h := hxo_af_dist (cfgAt r w) hxc (by rw [hrw]; exact hR.le)
        rw [hcw, hrw, ← hDa] at h
        exact le_of_eq h
      exact ⟨fun _ => rif_seg_le hint'.le hA hdseg, fun h => by linarith, fun h => by linarith⟩
    · have hout : R / 3 < dist x c := by
        have h : ¬ dist x (center (cfgAt r w)) ≤ radius (cfgAt r w) / 3 := hnin
        rw [hcw, hrw] at h
        exact lt_of_not_ge h
      have hAeq : antiFoot (cfgAt r w) x = antiFoot (cfgAt r t4) x := by
        rw [hxo_af, hxo_af, hcw, hrw]
      refine ⟨fun h => by linarith, fun _ => by rw [← hAeq, ← hDa]; exact hdseg,
        fun _ _ => ?_⟩
      exact hxo_partner r hcw k hcl
    · have hin' : dist x c ≤ R / 3 := by
        have h : dist x (center (cfgAt r w)) ≤ radius (cfgAt r w) / 3 := hin
        rwa [hcw, hrw] at h
      have hon' : dist D c = R / 3 := by
        have h : dist D (center (cfgAt r w)) = radius (cfgAt r w) / 3 := hon
        rwa [hcw, hrw] at h
      refine ⟨fun _ => rif_seg_le hin' (le_of_eq hon') hdseg, fun h => by linarith,
        fun _ _ => ?_⟩
      exact hxo_partner r hcw k hcl
  · obtain ⟨hpe, hp'⟩ := pc_other r w k hl
    obtain ⟨I1, I2, I3⟩ := hinv k
    rw [hpe]
    set p := r.posAt w k with hpdef
    set p' := r.posAt (w + 1) k with hp'def
    set d := pcPend r w k with hddef
    by_cases hin : dist p c ≤ R / 3
    · have hd := I1 hin
      have hp'le : dist p' c ≤ R / 3 := rif_seg_le hin hd hp'
      refine ⟨fun _ => hd, fun h => by linarith, fun hge hpend' => ?_⟩
      have hpp : p' = p := by
        by_contra hne
        have := hxo_strict hin hd hp' hne (Ne.symm hpend')
        linarith
      rw [hpp] at hge hpend' ⊢
      exact partner_step k hge hpend'
    · have hout : R / 3 < dist p c := lt_of_not_ge hin
      have hpc : p ≠ c := by
        intro h
        rw [h, dist_self] at hout
        linarith
      by_cases hpw : d = p
      · rw [hpw] at hp'
        have hpp : p' = p := rif_seg_self hp'
        rw [hpw, hpp]
        exact ⟨fun h => absurd h hin, fun _ => left_mem_segment ℝ _ _, fun _ h => absurd rfl h⟩
      · have hrad : d ∈ segment ℝ p (antiFoot (cfgAt r t4) p) := I2 hout
        have hp'A : p' ∈ segment ℝ p (antiFoot (cfgAt r t4) p) :=
          (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hrad hp'
        obtain ⟨hsr', hle'⟩ := hxo_ray (cfgAt r t4) hR hout hp'A
        have hge' := hxo_ge (cfgAt r t4) hR hout hp'A
        have hw1 : Wbtw ℝ p p' d := mem_segment_iff_wbtw.mp hp'
        have hw2 : Wbtw ℝ p d (antiFoot (cfgAt r t4) p) := mem_segment_iff_wbtw.mp hrad
        refine ⟨fun hle => ?_, fun hgt => ?_, fun _ _ => ?_⟩
        · have h0 : dist (antiFoot (cfgAt r t4) p) p' = 0 := by
            linarith [dist_nonneg (x := antiFoot (cfgAt r t4) p) (y := p')]
          have hpA : p' = antiFoot (cfgAt r t4) p := (dist_eq_zero.mp h0).symm
          rw [hpA] at hw1
          have hdA : antiFoot (cfgAt r t4) p = d := (wbtw_swap_right_iff ℝ p).mp ⟨hw1, hw2⟩
          rw [← hdA, hxo_af_dist (cfgAt r t4) hpc hR.le]
        · have hp'c : p' ≠ c := by
            intro h
            rw [h, dist_self] at hgt
            linarith
          rw [hxo_af_eq (cfgAt r t4) hp'c hpc hsr']
          exact (hw2.trans_left_right hw1).mem_segment
        · obtain ⟨k'', hne, hray, hlt⟩ := partner_step k hout.le hpw
          exact ⟨k'', hne, hray.trans hsr'.symm (fun h => absurd (sub_eq_zero.mp h) hpc),
            lt_of_le_of_lt hle' hlt⟩

/-- The run invariant on `[t4, t1]` (Lemma 5.3.5 at the Half-disk exit of Lemma 5.3.6). -/
theorem half_exit_coRadial_inv {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    ∀ w, t4 ≤ w → w ≤ t1 → HXOInv r t4 w := by
  have hdisk := half_exit_coRadial_disk_fixed hn hT r hI hx h41 hco hnco
  have hmem := rif_mem r t4 ⟨0, by omega⟩
  have hoff : r.posAt t4 ⟨0, by omega⟩ ≠ center (cfgAt r t4) := by
    intro h
    apply hx.1
    change center (cfgAt r t4) ∈ cfgAt r t4
    rw [← h]
    exact hmem
  have hR : 0 < radius (cfgAt r t4) :=
    (dist_pos.2 hoff).trans_le ((isSED_center ⟨_, hmem⟩).1 _ hmem)
  have key : ∀ m, t4 + m ≤ t1 → HXOInv r t4 (t4 + m) := by
    intro m
    induction m with
    | zero => intro _; exact hxo_base hn r hx
    | succ m ih =>
      intro hm
      have hlt : t4 + m < t1 := by omega
      obtain ⟨hcw, hrw, hcl⟩ := hdisk (t4 + m) (by omega) hlt.le
      obtain ⟨hcen, hhalf, hpre, hreg⟩ := hcl hlt
      exact hxo_step hT r hR hcw hrw hreg hpre hcen hhalf (hco (t4 + m) (Nat.le_add_right t4 m) hlt) (ih hlt.le)
  intro w hw hw1
  have := key (w - t4) (by omega)
  rwa [Nat.add_sub_cancel' hw] at this

/-- Outer conjunct of `rifInv` at the first non-Co-radial time after the Half-disk exit. -/
theorem half_exit_coRadial_leave_outer {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    ∀ i, radius (cfgAt r t1) / 3 ≤ dist (r.posAt t1 i) (center (cfgAt r t1)) → pcPend r t1 i = r.posAt t1 i := by
  intro i hi
  by_contra hpend
  obtain ⟨hc1, hr1, -⟩ := half_exit_coRadial_disk_fixed hn hT r hI hx h41 hco hnco t1 h41 le_rfl
  have hinv := half_exit_coRadial_inv hn hT r hI hx h41 hco hnco t1 h41 le_rfl
  rw [hc1, hr1] at hi
  obtain ⟨k', -, hray, hlt⟩ := (hinv i).2.2 hi hpend
  apply hnco
  refine ⟨r.posAt t1 i, rif_mem r t1 i, r.posAt t1 k', rif_mem r t1 k', ?_, ?_⟩
  · intro h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · rw [hc1]
    exact hray.symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
