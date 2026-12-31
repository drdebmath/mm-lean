module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3

@[expose] public section

/-!
# Looks during movement within SED/3

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform | `look_during_inner_disk` | PROVED (Lemma 5.3.4, p. 59) |

Restub (#976 retry, 23 Nov 2026): statement unchanged, but `LookPathLaws` (restubbed in #968)
now has the fields `moving` and `looked`, which pin every pending path to the concrete remaining
segment. They exclude the six-event obstruction of the earlier #977 attempt (hidden pending Look at
entry, retained completed chord). Source: Flocchini2017Uniform arXiv Lemma 5.3.4, p. 59.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

open Classical in
/-- At an inner-disk entry configuration (not regular, pre-regular, central, half-disk or co-radial, with some robot strictly inside SED/3), the generic destination of a robot at `x` is the single point `antiFoot S x` if `x` is in the interior of SED/3, and `x` itself otherwise. -/
theorem innerDisk_genDest_at_entry {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} (hr : ¬ IsRegular S) (hp : ¬ IsPreRegular S)
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) (hco : ¬ IsCoRadial S)
    (hi : ∃ x ∈ S, InInt3 S x) (x : P) :
    genDest W Fs Cr S x = {if InInt3 S x then antiFoot S x else x} := by
  classical
  have hw : ¬ IsWaiting S := fun h => by
    obtain ⟨y, hy, hi⟩ := hi
    exact h.1 y hy hi
  have hs : genStep W Fs Cr S x = {if InInt3 S x then antiFoot S x else x} := by
    by_cases hv : IsValid S ∧ IsReady S <;> by_cases hx : InInt3 S x <;>
      simp [genStep, readyDest, moveAllToSEC, hr, hp, hc, hh, hco, hi, hw, hv, hx]
  simp [genDest, hs, orStay]

/-- If `x` is not the centre and lies strictly inside SED/3, every point of the segment from `x` to `antiFoot S x` lies on the open ray from the centre through `x`: it equals the centre plus a positive multiple of `x - center S`. -/
theorem innerDisk_antiFoot_segment {S : Finset P} {x y : P} (hx : x ≠ center S)
    (hi : InInt3 S x) (hy : y ∈ segment ℝ x (antiFoot S x)) :
    ∃ a : ℝ, 0 < a ∧ y - center S = a • (x - center S) := by
  let c := center S
  let d := radius S / 3 / dist x c
  have hd : 0 < d := by
    have hdist : 0 < dist x c := dist_pos.2 hx
    exact div_pos (hdist.trans hi) hdist
  obtain ⟨a, b, ha, hb, hab, hy⟩ := hy
  have hy' : a • x + b • (c + d • (x - c)) = y := hy
  refine ⟨a + b * d, ?_, ?_⟩
  · rcases ha.eq_or_lt with he | hlt
    · rw [← he, zero_add]
      exact mul_pos (by linarith) hd
    · exact add_pos_of_pos_of_nonneg hlt (mul_nonneg hb hd.le)
  · change y - c = _
    have hc' : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc
      y - c = (a • x + b • (c + d • (x - c))) - c := by rw [hy']
      _ = (a + b * d) • (x - c) + (a • c + b • c - c) := by
        rw [smul_add, smul_smul, add_smul, smul_sub a]
        abel
      _ = _ := by rw [hc', sub_self, add_zero]

/-- At an inner-disk entry time `u` with some robot strictly inside SED/3, the pending look paths are safe: for every freshly looking idle robot `i`, its path is disjoint from the path of every other robot `j`. The path of `i` lies on the ray of its position, which the entry invariant keeps away from the rays of the other robots. -/
theorem innerDisk_oneLook {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (u : ℕ) (he : InnerDiskEntry r path u) (hi : ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x) :
    LookPathsSafe r path u := by
  classical
  rcases he with ⟨hr, hp, hc, hh, hco, _, hray⟩
  intro i hI hlook j hji
  have hpos : r.posAt u i ∈ cfgAt r u := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne : r.posAt u i ≠ center (cfgAt r u) := by
    intro h
    apply hc
    change center (cfgAt r u) ∈ cfgAt r u
    rwa [← h]
  obtain ⟨_, D, hD, hs⟩ := hpath.fresh u i hI hlook
  rw [innerDisk_genDest_at_entry hr hp hc hh hco hi] at hD
  have hDisjoint := hray i j hji.symm _ (hpath.pos_mem u i)
  rw [Set.mem_singleton_iff] at hD
  refine Set.disjoint_left.2 (fun y hy1 hy2 => ?_)
  have hy := hs hy1
  rw [hD] at hy
  by_cases hx : InInt3 (cfgAt r u) (r.posAt u i)
  · rw [ite_eq_left hx] at hy
    obtain ⟨a, ha, hya⟩ := innerDisk_antiFoot_segment hne hx hy
    apply hDisjoint y hy2
    rw [hya]
    exact SameRay.sameRay_nonneg_smul_right _ ha.le
  · rw [ite_eq_right hx, segment_same, Set.mem_singleton_iff] at hy
    subst y
    exact hDisjoint _ hy2 SameRay.rfl

open MobilityMatters.Assemble.PlaneEvents in
/-- Only progress or arrival changes a position. Progress keeps the target. -/
theorem innerDisk_motion {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) (i : Fin n)
    (hm : r.posAt (u + 1) i ≠ r.posAt u i) :
    ∃ d, (r.state u).phase i = .moving d ∧
      ((r.state (u + 1)).phase i = .idle ∨ (r.state (u + 1)).phase i = .moving d) := by
  classical
  simp only [PlaneEventRun.posAt, ERun.pos, ERun.state] at hm ⊢
  have self (v : _) : Function.update (r.state u).conf i v i = v :=
    Function.update_self _ _ _
  have other (j : Fin n) (h : i ≠ j) (v : _) :
      Function.update (r.state u).conf j v i = (r.state u).conf i :=
    Function.update_of_ne h _ _
  generalize r.ev u = ev at hm ⊢
  cases ev with
  | idle => exact (hm rfl).elim
  | look j =>
    simp only [EState.run] at hm
    split at hm <;> exact (hm rfl).elim
  | compute j =>
    simp only [EState.run] at hm
    split at hm
    · by_cases h : i = j
      · subst j
        exact (hm (congrArg (fun v => v.1.1) (self _))).elim
      · exact (hm (congrArg (fun v => v.1.1) (other j h _))).elim
    · exact (hm rfl).elim
  | progress j q =>
    simp only [EState.run] at hm ⊢
    split at hm
    · rename_i d hd
      split at hm
      · rename_i hq
        by_cases h : i = j
        · subst j
          refine ⟨d, hd, Or.inr ?_⟩
          simp [hd, hq]
        · exact (hm (congrArg (fun v => v.1.1) (other j h _))).elim
      · exact (hm rfl).elim
    · exact (hm rfl).elim
  | arrive j =>
    simp only [EState.run] at hm ⊢
    split at hm
    · rename_i d hd
      by_cases h : i = j
      · subst j
        exact ⟨d, hd, Or.inl (by simp)⟩
      · exact (hm (congrArg (fun v => v.1.1) (other j h _))).elim
    · exact (hm rfl).elim

/-- Affine combination identity: if `a + b = 1`, then `a • x + b • y - c = a • (x - c) + b • (y - c)`. -/
theorem innerDisk_combo_sub {a b : ℝ} (hab : a + b = 1) (x y c : P) :
    a • x + b • y - c = a • (x - c) + b • (y - c) := by
  have h : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
  calc
    _ = a • x + b • y - (a • c + b • c) := by rw [h]
    _ = _ := by rw [smul_sub, smul_sub]; abel

/-- A segment starting strictly inside the disk can reach its boundary only at its endpoint. -/
theorem innerDisk_boundary_endpoint {S : Finset P} {x d q : P}
    (hx : InInt3 S x) (hd : InSED3 S d) (hq : q ∈ segment ℝ x d)
    (hout : ¬ InInt3 S q) : q = d := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  rcases ha.eq_or_lt with he | hpos
  · have hb' : b = 1 := by linarith
    simp [← he, hb']
  · change dist x (center S) < radius S / 3 at hx
    change dist d (center S) ≤ radius S / 3 at hd
    apply (hout ?_).elim
    change dist (a • x + b • d) (center S) < radius S / 3
    rw [dist_eq_norm, innerDisk_combo_sub hab]
    calc
      ‖a • (x - center S) + b • (d - center S)‖ ≤
          ‖a • (x - center S)‖ + ‖b • (d - center S)‖ := norm_add_le _ _
      _ = a * dist x (center S) + b * dist d (center S) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb, ← dist_eq_norm, ← dist_eq_norm]
      _ < radius S / 3 := by
        calc
          _ < a * (radius S / 3) + b * (radius S / 3) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hpos) (mul_le_mul_of_nonneg_left hd hb)
          _ = _ := by rw [← add_mul, hab, one_mul]

/-- When a chord crosses a line through the centre, it meets one of the two boundary rays. -/
theorem innerDisk_crossing_diameter {w x y c : P}
    (hx : 0 < cross w (x - c)) (hy : cross w (y - c) ≤ 0) :
    ∃ q ∈ segment ℝ x y, cross w (q - c) = 0 := by
  let X := cross w (x - c)
  let Y := cross w (y - c)
  have hden : 0 < X - Y := sub_pos.2 (hy.trans_lt hx)
  let a := -Y / (X - Y)
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.2 hy) hden.le
  have hat : a ≤ 1 := (div_le_iff₀ hden).2 (by linarith [show 0 < X from hx])
  have hab : a + (1 - a) = 1 := by ring
  refine ⟨a • x + (1 - a) • y, ⟨a, 1-a, ha, sub_nonneg.2 hat, hab, rfl⟩, ?_⟩
  rw [innerDisk_combo_sub hab]
  have hadd (v z : P) : cross w (v + z) = cross w v + cross w z := by
    simp only [cross, PiLp.add_apply]
    ring
  rw [hadd, ft_cross_smul, ft_cross_smul]
  change a * X + (1 - a) * Y = 0
  have hmul : a * (X - Y) = -Y := div_mul_cancel₀ _ hden.ne'
  linarith only [hmul, show a * (X - Y) = a * X - a * Y by ring, show
    (1 - a) * Y = Y - a * Y by ring]

/-- For a nonempty configuration `S` of positive radius, a nonzero direction `w` with all extreme points `e` satisfying `cross w (e - center S) ≤ 0`, and a point `q ≠ center S` on the line through the centre with direction `w` (`cross w (q - center S) = 0`), some extreme point `e` of `S` lies on the same ray from the centre as `q`. -/
theorem innerDisk_sameRay_diameter {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {w q : P} (hw : w ≠ 0) (hE : ∀ e ∈ extPts S, cross w (e - center S) ≤ 0)
    (hq : q ≠ center S) (hline : cross w (q - center S) = 0) :
    ∃ e ∈ extPts S, SameRay ℝ (q - center S) (e - center S) := by
  let c := center S
  have hs : dot w (q - c) ≠ 0 := by
    intro h
    exact hq (sub_eq_zero.1 (ft_zero_of hw hline h))
  obtain ⟨e, he, hc, hd⟩ := ft_antipodal hS hr hw hE hs
  have hden : dot w (e - c) ≠ 0 := fun h => by rw [h, mul_zero] at hd; exact (lt_irrefl _ hd)
  let a := dot w (q - c) / dot w (e - c)
  have ha : 0 < a := div_pos_iff.2 (mul_pos_iff.1 hd)
  have hadd : cross w ((q - c) - a • (e - c)) =
      cross w (q - c) - a * cross w (e - c) := by
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdot : dot w ((q - c) - a • (e - c)) =
      dot w (q - c) - a * dot w (e - c) := by
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have heq : q - c = a • (e - c) := by
    apply sub_eq_zero.1
    apply ft_zero_of hw
    · rw [hadd, hline, hc, mul_zero, sub_zero]
    · rw [hdot, div_mul_cancel₀ _ hden, sub_self]
  refine ⟨e, he, ?_⟩
  change SameRay ℝ (q - c) (e - c)
  rw [heq]
  exact SameRay.sameRay_pos_smul_left _ ha

/-- Successor step of the inner-disk invariant: for `n ≥ 5`, if the inner-disk entry invariant holds at time `u` with some robot strictly inside SED/3, then at time `u + 1` either the inner-disk entry invariant holds again or the configuration is a matching entry (regular or pre-regular, with all paths frozen). -/
theorem innerDisk_successor {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (u : ℕ) (hentry : InnerDiskEntry r path u)
    (hi : ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x) :
    InnerDiskEntry r path (u + 1) ∨ MatchingEntry r (u + 1) := by
  classical
  let S := cfgAt r u
  let T := cfgAt r (u + 1)
  let x := r.posAt u
  let y := r.posAt (u + 1)
  obtain ⟨hreg, hpre, hcentral, hhalf, hco, hshape, hrays⟩ := hentry
  have hx (i : Fin n) : x i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hy (i : Fin n) : y i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hSn : S.Nonempty := by obtain ⟨q, hq, _⟩ := hi; exact ⟨q, hq⟩
  have hr : 0 < radius S := by
    obtain ⟨q, _, hq⟩ := hi
    change dist q (center S) < radius S / 3 at hq
    linarith [dist_nonneg (x := q) (y := center S)]
  have hsep (i : Fin n) : ∃ j : Fin n, j ≠ i := by
    by_cases hz : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h
      simp_all
    · refine ⟨⟨0, by omega⟩, fun h => hz ?_⟩
      exact (congrArg Fin.val h).symm
  have haway (i : Fin n) (q : P) (hq : q ∈ path u i) : q ≠ center S := by
    intro heq
    obtain ⟨j, hj⟩ := hsep i
    apply hrays i j hj.symm q hq (x j) (hpath.pos_mem u j)
    rw [heq, sub_self]
    exact SameRay.zero_left _
  let fresh (i : Fin n) := r.ev u = .look i ∧ (r.state u).phase i = .idle
  have hpos (i : Fin n) : y i ∈ path u i := by
    by_cases h : fresh i
    · change r.posAt (u + 1) i ∈ path u i
      rw [(hpath.fresh u i h.2 h.1).1]
      exact hpath.pos_mem u i
    · exact hpath.shrink u i h (hpath.pos_mem (u + 1) i)
  have hE : extPts S ⊆ T := by
    intro e he
    obtain ⟨hem, hec⟩ := fc_ext_mem he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hem
    rcases hshape i with hs | ⟨hI, _⟩
    · have hp := hpos i
      rw [hs, Set.mem_singleton_iff] at hp
      rw [← hp]
      exact hy i
    · change dist (x i) (center S) < radius S / 3 at hI
      change dist (x i) (center S) = radius S at hec
      linarith
  have hSsed := isSED_center hSn
  have hTsed : IsSED T (center S) (radius S) := ft_sed_super hSn hE (by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    rcases hshape i with hs | ⟨_, hsub⟩
    · have hp := hpos i
      rw [hs, Set.mem_singleton_iff] at hp
      change dist (y i) (center S) ≤ radius S
      rw [hp]
      exact hSsed.1 _ (hx i)
    · have hle : dist (y i) (center S) ≤ radius S / 3 := hsub (hpos i)
      linarith)
  obtain ⟨hc, hrad⟩ := isSED_unique (isSED_center (isSED_nonempty hTsed)) hTsed
  have htracking (i : Fin n) :
      (path (u + 1) i = {y i} ∨
        InInt3 S (y i) ∧ path (u + 1) i ⊆ {q | InSED3 S q}) ∧
      (∀ q ∈ path (u + 1) i, ∃ p ∈ path u i, ∃ a : ℝ, 0 < a ∧
        q - center S = a • (p - center S)) := by
    by_cases hf : fresh i
    · obtain ⟨hp, d, hd, hsub⟩ := hpath.fresh u i hf.2 hf.1
      change y i = x i at hp
      rw [innerDisk_genDest_at_entry hreg hpre hcentral hhalf hco hi, Set.mem_singleton_iff] at hd
      by_cases hI : InInt3 S (x i)
      · rw [ite_eq_left hI] at hd
        rw [hd] at hsub
        have hne := haway i (x i) (hpath.pos_mem u i)
        have ha : InSED3 S (antiFoot S (x i)) := by
          unfold InSED3 antiFoot
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (by positivity) dist_nonneg), ← dist_eq_norm,
            div_mul_cancel₀ _ (dist_ne_zero.2 hne)]
        refine ⟨Or.inr ⟨hp.symm ▸ hI, ?_⟩, ?_⟩
        · exact hsub.trans ((convex_closedBall (center S) (radius S / 3)).segment_subset hI.le ha)
        · intro q hq
          exact ⟨x i, hpath.pos_mem u i, innerDisk_antiFoot_segment hne hI (hsub hq)⟩
      · rw [ite_eq_right hI] at hd
        rw [hd, segment_same] at hsub
        change path (u + 1) i ⊆ {x i} at hsub
        rw [← hp] at hsub
        have hpoint := Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (hpath.pos_mem _ _))
        refine ⟨Or.inl hpoint, fun q hq => ⟨x i, hpath.pos_mem u i, 1, one_pos, ?_⟩⟩
        have hq' : q = y i := by simpa [hpoint] using hq
        rw [hq', hp, one_smul]
    · have hsub := hpath.shrink u i hf
      refine ⟨?_, fun q hq => ⟨q, hsub hq, 1, one_pos, by rw [one_smul]⟩⟩
      rcases hshape i with hs | ⟨hI, hbound⟩
      · have hp := hpos i
        rw [hs, Set.mem_singleton_iff] at hp
        refine Or.inl (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (hpath.pos_mem _ _)))
        simpa only [hs, hp] using hsub
      · by_cases hyI : InInt3 S (y i)
        · exact Or.inr ⟨hyI, hsub.trans hbound⟩
        · have hm : y i ≠ x i := fun h => hyI (h.symm ▸ hI)
          obtain ⟨d, hmov, hidle | hmov'⟩ := innerDisk_motion r u i hm
          · exact Or.inl (hpath.idle (u + 1) i hidle)
          · have he := hpath.moving u i d hmov
            have hseg : y i ∈ segment ℝ (x i) d := he ▸ hpos i
            have hd : InSED3 S d := hbound (he.symm ▸ right_mem_segment ℝ (x i) d)
            have htarget := innerDisk_boundary_endpoint hI hd hseg hyI
            exact Or.inl (by rw [hpath.moving (u + 1) i d hmov', ← htarget, segment_same])
  have hrays' (i j : Fin n) (hij : i ≠ j) (p : P) (hp : p ∈ path (u + 1) i)
      (q : P) (hq : q ∈ path (u + 1) j) :
      ¬ SameRay ℝ (p - center S) (q - center S) := by
    obtain ⟨p', hp', a, ha, hpa⟩ := (htracking i).2 p hp
    obtain ⟨q', hq', b, hb, hqb⟩ := (htracking j).2 q hq
    intro h
    rw [hpa, hqb] at h
    have h' := (h.pos_smul_left (inv_pos.2 ha)).pos_smul_right (inv_pos.2 hb)
    rw [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne'] at h'
    exact hrays i j hij p' hp' q' hq' h'
  have hcentral' : ¬ IsCentral T := by
    intro hh
    obtain ⟨i, _, hei⟩ := Finset.mem_image.1 hh
    obtain ⟨j, hj⟩ := hsep i
    apply hrays' i j hj.symm (y i) (hpath.pos_mem _ i) (y j) (hpath.pos_mem _ j)
    change y i = center T at hei
    rw [hei, hc, sub_self]
    exact SameRay.zero_left _
  have hco' : ¬ IsCoRadial T := by
    rintro ⟨p, hp, q, hq, hne, hRay⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
    exact hrays' i j (fun he => hne (congrArg y he)) (y i) (hpath.pos_mem _ i)
      (y j) (hpath.pos_mem _ j) (by simpa only [hc] using hRay)
  have hhalf' : ¬ IsHalfDisk T := by
    rintro ⟨w, hw, hle⟩
    have hEx (e : P) (he : e ∈ extPts S) : cross w (e - center S) ≤ 0 := by
      simpa only [hc] using hle e (hE he)
    have hsome : ∃ p ∈ S, 0 < cross w (p - center S) := by
      by_contra! hh
      exact hhalf ⟨w, hw, hh⟩
    obtain ⟨p, hp, hpositive⟩ := hsome
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have hyle : cross w (y i - center S) ≤ 0 := by simpa only [hc] using hle (y i) (hy i)
    obtain ⟨q, hq, hqline⟩ := innerDisk_crossing_diameter hpositive hyle
    have hqp : q ∈ path u i := by
      cases hh : (r.state u).phase i with
      | idle =>
        have he := hpath.idle u i hh
        rw [he]
        have hposi := hpos i
        rw [he, Set.mem_singleton_iff] at hposi
        simpa [hposi, segment_same] using hq
      | moving d =>
        have he := hpath.moving u i d hh
        rw [he]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (he ▸ hpos i) hq
      | looked a cf =>
        have he := hpath.looked u i a cf hh
        rw [he]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (he ▸ hpos i) hq
    obtain ⟨e, he, hRay⟩ := innerDisk_sameRay_diameter hSn hr hw hEx (haway i q hqp) hqline
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (fc_ext_mem he).1
    have hij : i ≠ j := by
      intro heq
      exact (not_lt_of_ge (hEx _ he)) (heq ▸ hpositive)
    exact hrays i j hij q hqp (x j) (hpath.pos_mem _ j) hRay
  have hinj : Function.Injective y := by
    intro i j he
    by_contra hij
    apply hrays' i j hij (y i) (hpath.pos_mem _ i) (y j) (hpath.pos_mem _ j)
    rw [he]
  have hcard : 5 ≤ T.card := by
    change 5 ≤ (Finset.univ.image y).card
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hshape' (i : Fin n) :
      path (u + 1) i = {y i} ∨ InInt3 T (y i) ∧ path (u + 1) i ⊆ {q | InSED3 T q} := by
    simpa only [InInt3, InSED3, hc, hrad] using (htracking i).1
  by_cases hmatch : IsRegular T ∨ IsPreRegular T
  · refine Or.inr ⟨(hpath.frozen _).2 ?_, hmatch⟩
    intro i
    rcases hshape' i with hs | ⟨hI, _⟩
    · exact hs
    · exfalso
      rcases hmatch with hR | hP
      · have hsec := coRadial_regular_onSEC hcard hR _ (hy i)
        change dist (y i) (center T) = radius T at hsec
        change dist (y i) (center T) < radius T / 3 at hI
        linarith [dist_nonneg (x := y i) (y := center T)]
      · exact preRegular_not_inSED3 hcard hP _ (hy i) hI.le
  · refine Or.inl ⟨fun h => hmatch (Or.inl h), fun h => hmatch (Or.inr h), hcentral',
      hhalf', hco', hshape', ?_⟩
    intro i j hij p hp q hq
    change ¬ SameRay ℝ (p - center T) (q - center T)
    rw [hc]
    exact hrays' i j hij p hp q hq

/-- Lemma 5.3.4 (Flocchini2017Uniform, p. 59): looks during movement within SED/3. From an inner-disk entry at time `u ≤ t` with a robot strictly inside SED/3, assuming that every later inner-disk entry before `t` resumes to the same conclusion (`hresume`), either all pending look paths are safe at `t`, or a matching entry occurs at some time `v` with `u ≤ v ≤ t`. -/
theorem look_during_inner_disk {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : InnerDiskEntry r path u)
    (hinside : ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x)
    (hresume : ∀ v, u < v → v ≤ t → InnerDiskEntry r path v →
      LookPathsSafe r path t ∨ ∃ w, v ≤ w ∧ w ≤ t ∧ MatchingEntry r w) :
    LookPathsSafe r path t ∨ ∃ v, u ≤ v ∧ v ≤ t ∧ MatchingEntry r v := by
  have _ := hR
  have _ := hC
  have _ := hT
  have _ := hD
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact Or.inl (innerDisk_oneLook r path hpath u hentry hinside)
  · rcases innerDisk_successor hn r path hpath u hentry hinside with hnext | hmatch
    · rcases hresume (u + 1) (by omega) (by omega) hnext with hs | ⟨w, hw, hwt, hm⟩
      · exact Or.inl hs
      · exact Or.inr ⟨w, by omega, hwt, hm⟩
    · exact Or.inr ⟨u + 1, by omega, by omega, hmatch⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
