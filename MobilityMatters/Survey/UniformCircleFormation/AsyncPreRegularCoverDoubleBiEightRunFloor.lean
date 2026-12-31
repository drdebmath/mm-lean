module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept

@[expose] public section

/-!
# Critical residual floor for a cautious prefix

Flocchini2017Uniform (arXiv), §4.2.1 pp. 33–34 and Lemma 5.2.21 pp. 48–49.

During one cautious move from a frozen start, suppose that at every instant of `[start, v)` some
mover is strictly more than `B` from the end of its track, and that whenever every mover is at
least `B` from its end, the current critical set has a point at the level of residual `B`. Then no
mover comes closer than `B` to the end of its track up to `v`.

Proof. Induction on event time, with each mover's position and pending end in level
coordinates on its ray (`icvRay`), both at residual at least `B`. An event other than a *Look* of
a waiting robot moves the robot along its pending segment (`icv_other`). A *Look* keeps the
position (`icv_look`); a nontrivial cautious command is issued only by a mover farthest from its
end (`icv_dest_segment_spec`, `icv_far`), whose residual then exceeds that of the anchor, so is
`> B`; the hypothesized critical point transposed to its ray (`pathCritical`) lies ahead of it,
and the command stops no farther (`icv_min`, `icv_num1`).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 and Lemma 5.2.21 | `d8_run_floor` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For a sign `s = ±1` with `s * L ≤ s * R`, the distance `|L - R|` equals `s * R - s * L`. -/
theorem d8f_abs {s L R : ℝ} (hs : s = 1 ∨ s = -1) (h : s * L ≤ s * R) :
    |L - R| = s * R - s * L := by
  rcases hs with rfl | rfl
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

/-- The transposed copy of a critical point on the robot's ray is a path candidate. -/
theorem d8f_pc_tr {S C : Finset P} {d x q : P} (hq : q ∈ C)
    (hr : OnRay (center S) x
      (center S + (dist q (center S) / dist x (center S)) • (x - center S))) :
    center S + (dist q (center S) / dist x (center S)) • (x - center S) ∈
      pathCritical S C d x := by
  unfold pathCritical
  dsimp only
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)), hr⟩)

/-- Residual floor for a cautious prefix of a frozen start. Assume the generic algorithm spec `hG`, a cautious prefix with movers `movers` from `start` to `t` in direction `dir`, injective positions up to `t`, the track ends `E` of the movers, and every mover at residual at least `B` at `start`. Suppose at each instant of `[start, v)` some mover is strictly farther than `B` from its end (`hanchor`), and whenever all movers are at least `B` from their ends, the current critical set has a point at the level of residual `B` (`hcrit`). Then for all `u` in `[start, v]`, every mover is at least `B` from its end `E i`. -/
theorem d8_run_floor
    {Cr : CritRule} {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin 8)} (hF : FrozenAt r start)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    {E : Fin 8 → P}
    (hE : ∀ i ∈ movers, E i = d8_end (cfgAt r start) dir (r.posAt start i))
    {v : ℕ} (hv : v ≤ t + 1) {B : ℝ}
    (hB : ∀ i ∈ movers, B ≤ dist (r.posAt start i) (E i))
    (hanchor : ∀ u, start ≤ u → u < v →
      ∃ j ∈ movers, B < dist (r.posAt u j) (E j))
    (hcrit : ∀ u, start ≤ u → u < v →
      (∀ i ∈ movers, B ≤ dist (r.posAt u i) (E i)) →
      ∃ q ∈ Cr (cfgAt r u), dist q (center (cfgAt r u)) =
        if dir then radius (cfgAt r u) - B else radius (cfgAt r u) / 3 + B) :
    ∀ u, start ≤ u → u ≤ v → ∀ i ∈ movers, B ≤ dist (r.posAt u i) (E i) := by
  classical
  by_cases hB0 : B < 0
  · intro u _ _ i _
    exact hB0.le.trans dist_nonneg
  have hB0' : 0 ≤ B := not_lt.mp hB0
  obtain ⟨hst, hpre⟩ := hP
  have hmemc : ∀ u i, r.posAt u i ∈ cfgAt r u := fun u i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpre start le_rfl hst
  have hjf := icv_job_facts hjob0
  obtain ⟨c, hc⟩ : ∃ c, c = center (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = if dir then R else R / 3 := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = if dir then 1 else -1 := ⟨_, rfl⟩
  have hsgpm : sg = 1 ∨ sg = -1 := by rw [hsg]; exact icv_sgpm dir
  obtain ⟨Lw, hLwd⟩ : ∃ Lw : ℝ, Lw = if dir then R - B else R / 3 + B := ⟨_, rfl⟩
  have hLw : sg * Lw = sg * R' - B := by
    rw [hLwd, hsg, hR']
    cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  have ha : ∀ i, r.posAt start i ≠ c := by
    intro i h
    apply hjf.1
    unfold IsCentral
    rw [← hc, ← h]
    exact hmemc start i
  have hSED : ∀ i, dist (r.posAt start i) c ≤ R := by
    intro i
    rw [hc, hR]
    exact (isSED_center ⟨_, hmemc start i⟩).1 _ (hmemc start i)
  have hint : ∀ i, R / 3 ≤ dist (r.posAt start i) c := by
    intro i
    rw [hc, hR]
    exact not_lt.mp (hjf.2 _ (hmemc start i))
  have hRpos : 0 < R := lt_of_lt_of_le (dist_pos.mpr (ha ⟨0, by omega⟩)) (hSED _)
  have hR'pos : 0 < R' := icv_R'pos hR' hRpos
  have hsgR : ∀ i, sg * dist (r.posAt start i) c ≤ sg * R' := fun i =>
    icv_sgR hsg hR' (hSED i) (hint i)
  have hEip : ∀ i ∈ movers, E i = icvRay c (r.posAt start i) R' := by
    intro i hi
    unfold icvRay
    rw [hE i hi, show d8_end (cfgAt r start) dir (r.posAt start i) =
      icvEndpoint (cfgAt r start) dir (r.posAt start i) from rfl, icv_endpoint_eq, ← hc, ← hR,
      ← hR']
  have hres : ∀ u, ∀ j ∈ movers, ∀ L : ℝ, r.posAt u j = icvRay c (r.posAt start j) L →
      sg * L ≤ sg * R' → dist (r.posAt u j) (E j) = sg * R' - sg * L := by
    intro u j hj L hL hLR
    rw [hL, hEip j hj, icv_ray_dist (ha j), d8f_abs hsgpm hLR]
  -- the invariant: position and pending end on the track, at residual at least `B`
  have hinvk : ∀ k, start + k ≤ v → ∀ j ∈ movers, ∃ L L' : ℝ,
      r.posAt (start + k) j = icvRay c (r.posAt start j) L ∧
      icvPend r (start + k) j = icvRay c (r.posAt start j) L' ∧ 0 ≤ L ∧ 0 ≤ L' ∧
      sg * dist (r.posAt start j) c ≤ sg * L ∧ sg * L ≤ sg * L' ∧
      sg * L' ≤ sg * R' - B := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have hb := hB j hj
      rw [hres start j hj _ (icv_ray_self (ha j)).symm (hsgR j)] at hb
      refine ⟨dist (r.posAt start j) c, dist (r.posAt start j) c, ?_, ?_, dist_nonneg,
        dist_nonneg, le_rfl, le_rfl, by linarith⟩
      · rw [Nat.add_zero, icv_ray_self (ha j)]
      · rw [Nat.add_zero, (icv_frozen_iff r start).1 hF j, icv_ray_self (ha j)]
    | succ k ih =>
      intro hk
      have h1 : start ≤ start + k := Nat.le_add_right _ _
      have h2 : start + k ≤ t := by omega
      have hlt : start + k < v := by omega
      have IH := ih (by omega)
      intro j hj
      rw [← Nat.add_assoc]
      obtain ⟨L, L', hL, hL', hL0, hL'0, hL1, hLL', hL'2⟩ := IH j hj
      by_cases hLk : r.ev (start + k) = .look j ∧ (r.state (start + k)).phase j = .idle
      · obtain ⟨hx, D, hD, hpend⟩ := icv_look hG r (start + k) j hLk.2 hLk.1
        obtain ⟨hjob, hcen, hrad, hfeet, -⟩ := hpre (start + k) h1 h2
        rw [genDest_eq_cautiousDest hjob] at hD
        obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
        have hEu : icvEndpoint (cfgAt r (start + k)) dir (r.posAt (start + k) j) = E j := by
          rw [hE j hj]
          obtain ⟨hf, hfa⟩ := hfeet j hj
          unfold icvEndpoint d8_end
          split_ifs
          · exact hf
          · exact hfa
        rw [hEu] at hseg
        by_cases hDx : D = r.posAt (start + k) j
        · rw [hDx, segment_same, Set.mem_singleton_iff] at hpend
          exact ⟨L, L, by rw [hx, hL], by rw [hpend, hL], hL0, hL0, hL1, le_rfl,
            hLL'.trans hL'2⟩
        obtain ⟨-, hfar⟩ := hsel hDx
        have hcu' : center (cfgAt r (start + k)) = c := hcen.trans hc.symm
        have hfar' := icv_far hsg hcu' hfar
        have hxc : dist (r.posAt (start + k) j) c = L := by
          rw [hL]; exact icv_ray_dist_c (ha j) hL0
        have hLR : sg * L ≤ sg * R' := by linarith
        -- the anchor: a mover strictly farther than `B` from its end
        obtain ⟨m, hm, hmB⟩ := hanchor (start + k) h1 hlt
        obtain ⟨Lm, Lm', hLm, -, hLm0, -, -, hLmm, hLm'2⟩ := IH m hm
        have hmc : dist (r.posAt (start + k) m) c = Lm := by
          rw [hLm]; exact icv_ray_dist_c (ha m) hLm0
        rw [hres _ m hm Lm hLm (by linarith)] at hmB
        have hjm := hfar' _ (Finset.mem_image_of_mem _ hm)
        rw [hxc, hmc] at hjm
        have hxw : sg * L < sg * Lw := by linarith
        have hwR : sg * Lw ≤ sg * R' := by linarith
        have hLpos : 0 < L := icv_pos hsgpm (dist_pos.mpr (ha j)) hR'pos hL1 hLR
        have hLw0 : 0 < Lw :=
          icv_pos hsgpm (dist_pos.mpr (ha j)) hR'pos (by linarith) hwR
        -- the critical point at residual `B`, transposed to the robot's ray
        obtain ⟨q, hq, hqd0⟩ := hcrit (start + k) h1 hlt (fun i hi => by
          obtain ⟨Li, Li', hLi, -, -, -, -, hLii, hLi'2⟩ := IH i hi
          rw [hres _ i hi Li hLi (by linarith)]
          linarith)
        have hqd : dist q c = Lw := by rw [← hcu', hqd0, hrad, ← hR, hLwd]
        have heq : center (cfgAt r (start + k)) + (dist q (center (cfgAt r (start + k))) /
            dist (r.posAt (start + k) j) (center (cfgAt r (start + k)))) •
            (r.posAt (start + k) j - center (cfgAt r (start + k))) =
            icvRay c (r.posAt start j) Lw := by
          rw [hcu', hqd, hL, icv_ray_tr (ha j) hLpos]
        have hw : icvRay c (r.posAt start j) Lw ∈ pathCritical (cfgAt r (start + k))
            (Cr (cfgAt r (start + k))) (icvEndpoint (cfgAt r (start + k)) dir
              (r.posAt (start + k) j)) (r.posAt (start + k) j) := by
          rw [← heq]
          refine d8f_pc_tr hq ?_
          rw [heq, hcu', hL]
          exact icv_ray_onRay hLpos hLw0.le
        have hmin := icv_min hD hDx hw (by
          rw [hEu, hEip j hj, hL, icv_ray_dist (ha j), icv_ray_dist (ha j)]
          exact icv_num2 hsgpm hxw hwR)
        obtain ⟨LD, hLD, hLD0, hLD1, hLD2⟩ :=
          icv_seg_H hsgpm hL (hEip j hj) hL0 hR'pos.le hLR hseg
        rw [hL, hLD, icv_ray_dist (ha j), icv_ray_dist (ha j)] at hmin
        have hLDw := icv_num1 hsgpm hxw hwR hLD1 hLD2 hmin
        obtain ⟨Lp, hLp, hLp0, hLp1, hLp2⟩ := icv_seg_H hsgpm hL hLD hL0 hLD0 hLD1 hpend
        exact ⟨L, Lp, by rw [hx, hL], hLp, hL0, hLp0, hL1, hLp1, by linarith⟩
      · obtain ⟨hpe, hpos⟩ := icv_other r (start + k) j hLk
        obtain ⟨Lq, hLq, hLq0, hLq1, hLq2⟩ := icv_seg_H hsgpm hL hL' hL0 hL'0 hLL' hpos
        exact ⟨Lq, L', hLq, by rw [hpe, hL'], hLq0, hL'0, hL1.trans hLq1, hLq2, hL'2⟩
  intro u h1 h2 i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨L, L', hL, -, -, -, -, hLL', hL'2⟩ := hinvk k h2 i hi
  rw [hres _ i hi L hL (by linarith)]
  linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
