module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveOuter
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitLegsSep

@[expose] public section

/-!
# Uniform circle formation in ASYNC: clean legs at the first non-Co-radial time after the Half-disk exit

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 at the time `t4` of
Lemma 5.3.6 p. 63 (hub #5151, piece B3 of #5144: the `LegsClean` conjunct of `rifInv`, the
hypothesis of Lemma 5.3.4 `radial_interior_freezes`).

Proof. Let `c` be the centre of `SED` at `t4` (fixed on `[t4, t1]`, `half_exit_coRadial_disk_fixed`).
The disk invariant `HXDInv` (`hxd_base`, `hxd_step`) holds at `t1`. Conjunct 1 (no leg point at
`c`) is `HXDInv.away`. Conjunct 2: two leg points of different robots on one ray are on the rays
of their robots (`LegsSep`, #5259), so the two robots would be co-radial at `t1`. Conjunct 3: if
a closed half-plane through `c` held a choice of leg points, it would hold the robots on `SEC`
(frozen, `HXDInv.sec`), so its boundary is a diameter with robots at both ends (`hxd_sed_ray`);
the set at `t4` is not Half-disk, so some robot is strictly on the other side, and its leg stays
there (`HXDInv.side`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 at the Half-disk exit of Lemma 5.3.6, `LegsClean` at `t1` | `half_exit_coRadial_leave_clean` | PROVED (uses `half_exit_legs_sep_inv`, #5259) |
| disk invariant `HXDInv` on `[t4, t1]` | `hxc_disk_inv` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The disk invariant `HXDInv` of the Co-radial phase holds on `[t4, t1]`. -/
theorem hxc_disk_inv {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (hR : 0 < radius (cfgAt r t4))
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) :
    ∀ m, t4 + m ≤ t1 → HXDInv r t4 (t4 + m) := by
  intro m
  induction m with
  | zero => intro _; exact hxd_base hn hI hx hR
  | succ m ih =>
    intro hm
    have hlt : t4 + m < t1 := by omega
    exact hxd_step hn hT r hI hx.2.1 hR (ih hlt.le) (hco (t4 + m) (Nat.le_add_right t4 m) hlt)

/-- `LegsClean` conjunct of `rifInv` at the first non-Co-radial time after the Half-disk exit. -/
theorem half_exit_coRadial_leave_clean {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    LegsClean (center (cfgAt r t1)) (r.posAt t1) (pcPend r t1) := by
  have hmem := rif_mem r t4 ⟨0, by omega⟩
  have hoff : r.posAt t4 ⟨0, by omega⟩ ≠ center (cfgAt r t4) := by
    intro h
    apply hx.1
    change center (cfgAt r t4) ∈ cfgAt r t4
    rw [← h]
    exact hmem
  have hsed := isSED_center (show (cfgAt r t4).Nonempty from ⟨_, hmem⟩)
  have hR : 0 < radius (cfgAt r t4) := (dist_pos.2 hoff).trans_le (hsed.1 _ hmem)
  have H : HXDInv r t4 t1 := by
    have := hxc_disk_inv hn hT r hI hx hR hco (t1 - t4) (by omega)
    rwa [Nat.add_sub_cancel' h41] at this
  have hsep := half_exit_legs_sep_inv hn hT r hI hx h41 hco hnco t1 h41 le_rfl
  obtain ⟨hc1, -, -⟩ := half_exit_coRadial_disk_fixed hn hT r hI hx h41 hco hnco t1 h41 le_rfl
  rw [hc1]
  intro y hy
  have haway : ∀ i, y i ≠ center (cfgAt r t4) := fun i => H.away i (y i) (hy i)
  refine ⟨haway, ?_, ?_⟩
  · intro i j hij hsr
    obtain ⟨h1, h2⟩ := hsep i j hij (y i) (hy i) (y j) (hy j) hsr
    have hxij : SameRay ℝ (r.posAt t1 i - center (cfgAt r t4))
        (r.posAt t1 j - center (cfgAt r t4)) :=
      h1.symm.trans (hsr.trans h2 (fun h => absurd (sub_eq_zero.mp h) (haway j)))
        (fun h => absurd (sub_eq_zero.mp h) (haway i))
    apply hnco
    refine ⟨r.posAt t1 i, rif_mem r t1 i, r.posAt t1 j, rif_mem r t1 j,
      fun h => hij (hI t1 h), ?_⟩
    rw [hc1]
    exact hxij
  · classical
    rintro ⟨v, hv, hall⟩
    set S := cfgAt r t4 with hS
    set c := center S with hc
    set E := S.filter (fun e => OnSEC S e) with hEdef
    have hE : IsSED E c (radius S) :=
      rif_sed_sub hsed (Finset.filter_subset _ _)
        (fun x hx' hd => Finset.mem_filter.mpr ⟨hx', hd⟩)
    have hEside : ∀ e ∈ E, cross v (e - c) ≤ 0 := by
      intro e he
      obtain ⟨heS, hon⟩ := Finset.mem_filter.mp he
      obtain ⟨k, rfl⟩ := rif_cfg r t4 heS
      obtain ⟨hp, hd⟩ := H.sec k hon
      have hyk := hy k
      rw [hp, hd] at hyk
      have := rif_seg_self hyk
      rw [← this]
      exact hall k
    have hne : ∀ e ∈ E, e ≠ c := by
      intro e he h
      have hon : dist e c = radius S := (Finset.mem_filter.mp he).2
      rw [h, dist_self] at hon
      linarith
    obtain ⟨a, ha, -, hac, hadot⟩ := hxd_sed_ray hE hv one_ne_zero
      (fun e he => by rw [one_mul]; exact hEside e he) hne
    obtain ⟨b, hb, -, hbc, hbdot⟩ := hxd_sed_ray hE (neg_ne_zero.mpr hv)
      (show (-1 : ℝ) ≠ 0 by norm_num)
      (fun e he => by rw [hxd_cross_neg]; linarith [hEside e he]) hne
    rw [hxd_cross_neg, neg_eq_zero] at hbc
    rw [hxd_dot_neg] at hbdot
    have hanti : HXDAnti S v :=
      ⟨hv, ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hac, hadot⟩,
        ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hbc, by linarith⟩⟩
    have hpos : ∃ x ∈ S, 0 < cross v (x - c) := by
      by_contra hno
      push Not at hno
      exact hx.2.1 ⟨v, hv, hno⟩
    obtain ⟨x, hxS, hxpos⟩ := hpos
    obtain ⟨j, rfl⟩ := rif_cfg r t4 hxS
    have := H.side v hanti j hxpos (y j) (hy j)
    linarith [hall j]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
