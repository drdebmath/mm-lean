module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoSpeedsHalfChord
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoSpeedsHalfChordCost
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSpeeds
public import MobilityMatters.Assemble.Search.DiskInstances

@[expose] public section

/-!
# Half-Chord of [Lamprou2020Fast] as an algorithm of the generated model `disk_two_speeds`

Hub task 435 (subtask), `evacuation` / `disk_two_speeds`.  Source: [Lamprou2020Fast]
(arXiv 1604.04217), §3.1 and Theorem 5 (printed pp. 3-4, PDF pp. 4-5); Remark 1 (p. 2): once
the exit is found, the other robot walks straight to it (wireless communication).

The row is read per slice (audit #224, ruling of 19 Nov 2026, item 1): for each `V ≥ 2`, one
algorithm for the instances whose fast robot (robot `1`, `M.realParam (.speedOf 1) w =
w.speeds 1`) has speed `V`.  Robot `0` is Slow (speed `w.speeds 0 = 1`,
`Family/Domain/Disk.lean` l. 26).

| statement | content | status |
|---|---|---|
| `halfChord_upper` | the generated row `obligation_Lamprou2020Fast_disk_two_speeds_0` | PROVED (hub task 593) |

The clamped chord travel uses the library lemmas `TwoWireless.Motion.travel_dist_le`,
`travel_zero`, `travel_eq_end` and `travel_mem_unitDisk` (`EvacuationDiskTwoWireless/Motion.lean`,
imported through `DiskTwoSpeedsHalfChord`); the former `hcA_*` copies were removed (hub task 598).
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoSpeeds

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.EvacuationDisk

/-! ## The Half-Chord strategy on the instances of the model -/

/-- The exit of an instance, read as a disk exit (`OneExit.ofSearch`). -/
noncomputable def hcExit (w : SearchInstance) : Exit := (OneExit.ofSearch w).exit

/-- The angle `θ ∈ [0, 2π]` of the exit, counterclockwise from `B = circlePoint 0`. -/
noncomputable def hcTheta (w : SearchInstance) : ℝ :=
  Classical.choose (exists_angle (hcExit w))

/-- For any instance `w`, the angle `hcTheta w` of its exit lies in `[0, 2 * Real.pi]`, and `circlePoint (hcTheta w)` is the exit position `(hcExit w).pos`. This is the choice made by `hcTheta` from `exists_angle (hcExit w)`. -/
theorem hcTheta_spec (w : SearchInstance) :
    0 ≤ hcTheta w ∧ hcTheta w ≤ 2 * Real.pi ∧ circlePoint (hcTheta w) = (hcExit w).pos :=
  Classical.choose_spec (exists_angle (hcExit w))

/-- The time `(1 + θ)/V` at which Fast reaches the exit. -/
noncomputable def hcTau (V : ℝ) (w : SearchInstance) : ℝ := (1 + hcTheta w) / V

/-- Slow: `slowPath` until the exit is found, then straight to the exit at speed `1`. -/
noncomputable def hcSlow (V : ℝ) (w : SearchInstance) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ hcTau V w then slowPath V t
  else TwoWireless.travel (slowPath V (hcTau V w)) (hcExit w).pos (t - hcTau V w)

/-- Fast: `fastPath` until it reaches the exit, then it stays there. -/
noncomputable def hcFast (V : ℝ) (w : SearchInstance) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ hcTau V w then fastPath V t else (hcExit w).pos

/-- The trajectories: robot `0` is Slow, robot `1` is Fast, on the slice `w.speeds 1 = V`;
off the slice both robots stay at the centre. -/
noncomputable def hcPath (V : ℝ) (w : SearchInstance) (i : Fin 2) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if w.speeds 1 = V then (if i = 0 then hcSlow V w t else hcFast V w t) else 0

/-- **Half-Chord as a strategy of the search model**, for the fast speed `V`. -/
noncomputable def hcStrategy (V : ℝ) : SearchStrategy where
  k := 2
  speed := fun i => if i = 0 then 1 else V
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => hcPath V w i t
  T := hcBound V
  reports := fun w i t => if hcPath V w i t = w.hidden then some w.hidden else none

/-- If `2 ≤ V`, then for any instance `w` the Fast arrival time `hcTau V w = (1 + hcTheta w) / V` is nonnegative: `hcTheta w ≥ 0` by `hcTheta_spec` and `V > 0`. -/
theorem hcTau_nonneg {V : ℝ} (hV : 2 ≤ V) (w : SearchInstance) : 0 ≤ hcTau V w :=
  div_nonneg (by linarith [(hcTheta_spec w).1]) (by linarith)

/-- If `2 ≤ V`, then at time `hcTau V w` the underlying fast trajectory `fastPath V` is at the exit position `(hcExit w).pos` of the instance `w`. -/
theorem hcFast_tau {V : ℝ} (hV : 2 ≤ V) (w : SearchInstance) :
    fastPath V (hcTau V w) = (hcExit w).pos := by
  rw [hcTau, fastPath_angle hV (hcTheta_spec w).1]
  exact (hcTheta_spec w).2.2

/-- For any instance `w`, the exit position `(hcExit w).pos` lies in `unitDisk`, since the exit lies on the boundary sphere and that sphere is contained in the closed unit ball. -/
theorem hcExit_mem (w : SearchInstance) : (hcExit w).pos ∈ unitDisk :=
  Metric.sphere_subset_closedBall (hcExit w).onBoundary

/-- If `2 ≤ V`, then the Fast trajectory `hcFast V w` of the instance `w` is speed-bounded by `V`: it follows `fastPath V` up to `hcTau V w` and then stays at the exit. -/
theorem hcFast_speed {V : ℝ} (hV : 2 ≤ V) (w : SearchInstance) :
    SpeedBounded V (hcFast V w) := by
  have hV' : 0 < V := by linarith
  intro s t hs hst
  unfold hcFast
  by_cases ht : t ≤ hcTau V w
  · rw [ite_eq_left (hst.trans ht), ite_eq_left ht]
    exact fastPath_speed hV s t hs hst
  · rw [ite_eq_right ht]
    by_cases hs' : s ≤ hcTau V w
    · rw [ite_eq_left hs', ← hcFast_tau hV w]
      exact (fastPath_speed hV s _ hs hs').trans
        (mul_le_mul_of_nonneg_left (by linarith) hV'.le)
    · rw [ite_eq_right hs', dist_self]
      exact mul_nonneg hV'.le (by linarith)

/-- If `2 ≤ V`, then the Slow trajectory `hcSlow V w` of the instance `w` is speed-bounded by `1`: it follows `slowPath V` up to `hcTau V w` and then travels straight to the exit. -/
theorem hcSlow_speed {V : ℝ} (hV : 2 ≤ V) (w : SearchInstance) :
    SpeedBounded 1 (hcSlow V w) := by
  intro s t hs hst
  unfold hcSlow
  set τ := hcTau V w
  by_cases ht : t ≤ τ
  · rw [ite_eq_left (hst.trans ht), ite_eq_left ht]
    exact slowPath_speed hV s t hs hst
  · rw [ite_eq_right ht]
    by_cases hs' : s ≤ τ
    · rw [ite_eq_left hs']
      have h1 := slowPath_speed hV s τ hs hs'
      have h2 := TwoWireless.Motion.travel_dist_le (slowPath V τ) (hcExit w).pos 0 (t - τ)
      rw [TwoWireless.Motion.travel_zero,
        abs_of_nonpos (show (0 : ℝ) - (t - τ) ≤ 0 by linarith)] at h2
      calc dist (slowPath V s) (TwoWireless.travel (slowPath V τ) (hcExit w).pos (t - τ))
          ≤ dist (slowPath V s) (slowPath V τ) +
            dist (slowPath V τ) (TwoWireless.travel (slowPath V τ) (hcExit w).pos (t - τ)) :=
            dist_triangle _ _ _
        _ ≤ 1 * (τ - s) + -(0 - (t - τ)) := add_le_add h1 h2
        _ = 1 * (t - s) := by ring
    · rw [ite_eq_right hs']
      have h := TwoWireless.Motion.travel_dist_le (slowPath V τ) (hcExit w).pos (s - τ) (t - τ)
      rw [abs_of_nonpos (show s - τ - (t - τ) ≤ 0 by linarith)] at h
      linarith

/-- If `2 ≤ V` and `0 ≤ t`, then `hcFast V w t` lies in `unitDisk`: before `hcTau V w` this is `fastPath_mem`, and afterwards it is the exit position, in `unitDisk` by `hcExit_mem`. -/
theorem hcFast_mem {V t : ℝ} (hV : 2 ≤ V) (w : SearchInstance) (ht : 0 ≤ t) :
    hcFast V w t ∈ unitDisk := by
  unfold hcFast
  split_ifs
  · exact fastPath_mem hV ht
  · exact hcExit_mem w

/-- If `2 ≤ V` and `0 ≤ t`, then `hcSlow V w t` lies in `unitDisk`: before `hcTau V w` this is `slowPath_mem`, and afterwards the straight travel from `slowPath V (hcTau V w)` to the exit stays in `unitDisk`. -/
theorem hcSlow_mem {V t : ℝ} (hV : 2 ≤ V) (w : SearchInstance) (ht : 0 ≤ t) :
    hcSlow V w t ∈ unitDisk := by
  unfold hcSlow
  split_ifs
  · exact slowPath_mem hV ht
  · exact TwoWireless.Motion.travel_mem_unitDisk (slowPath_mem hV (hcTau_nonneg hV w))
      (hcExit_mem w) _

/-- Slow is at the exit at the time `τ + |slow(τ) − exit|`. -/
theorem hcSlow_arrive {V : ℝ} (w : SearchInstance) :
    hcSlow V w (hcTau V w + dist (slowPath V (hcTau V w)) (hcExit w).pos) =
      (hcExit w).pos := by
  unfold hcSlow
  split_ifs with h
  · have hd : dist (slowPath V (hcTau V w)) (hcExit w).pos = 0 :=
      le_antisymm (by linarith) dist_nonneg
    rw [hd, add_zero]
    exact dist_eq_zero.mp hd
  · rw [add_sub_cancel_left]
    exact TwoWireless.Motion.travel_eq_end _ _ le_rfl

/-- On a well-formed instance the disk exit is the hidden point. -/
theorem hcExit_pos {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_two_speeds w) :
    (hcExit w).pos = w.hidden := by
  have h : w.hidden ∈ Metric.sphere 0 1 := hw.2.2.1.1
  unfold hcExit OneExit.ofSearch
  rw [dite_eq_left h]

/-- On the slice `w.speeds 1 = V`, robot `0` of `hcPath V w` is Slow: for every time `t`, `hcPath V w 0 t = hcSlow V w t`. -/
theorem hcPath_slow {V : ℝ} {w : SearchInstance} (hs : w.speeds 1 = V) (t : ℝ) :
    hcPath V w 0 t = hcSlow V w t := by
  simp [hcPath, hs]

/-- On the slice `w.speeds 1 = V`, robot `1` of `hcPath V w` is Fast: for every time `t`, `hcPath V w 1 t = hcFast V w t`. -/
theorem hcPath_fast {V : ℝ} {w : SearchInstance} (hs : w.speeds 1 = V) (t : ℝ) :
    hcPath V w 1 t = hcFast V w t := by
  simp [hcPath, hs]

/-- If `2 ≤ V` and `w` is well-formed for `Models.parts_disk_two_speeds`, then at time `hcTau V w` the Fast robot is at the hidden point `w.hidden`: it is at the exit position by `hcFast_tau`, and on a well-formed instance that position is `w.hidden` by `hcExit_pos`. -/
theorem hcFast_found {V : ℝ} (hV : 2 ≤ V) {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_two_speeds w) :
    hcFast V w (hcTau V w) = w.hidden := by
  unfold hcFast
  rw [ite_eq_left le_rfl, hcFast_tau hV w, hcExit_pos hw]

/-- If `2 ≤ V`, then `hcStrategy V` is admissible for `Models.parts_disk_two_speeds`: it starts at the instance start, respects the instance speeds, stays in the domain, is causally consistent across same-shape instances, reports reliably, and satisfies the nominal distinct-speeds condition. -/
theorem hcStrategy_admissible {V : ℝ} (hV : 2 ≤ V) :
    Compose.Admissible Models.parts_disk_two_speeds (hcStrategy V) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw r i
    change hcPath V w i 0 = w.start
    rw [hw.2.2.1.2.2.1]
    have hτ := hcTau_nonneg hV w
    unfold hcPath hcSlow hcFast
    split_ifs <;> simp_all [slowPath_zero hV, fastPath_zero hV]
  · intro w hw
    have hpos : ∀ i, 0 < w.speeds i := hw.2.2.2.2.2.2.1.1
    have h0 : w.speeds 0 = 1 := hw.2.2.2.2.2.2.1.2.1
    change DistinctSpeeds (fun i : Fin 2 => w.speeds i.val) (fun i t => hcPath V w i t)
    refine ⟨fun i => hpos i.val, fun i => ?_⟩
    by_cases hs : w.speeds 1 = V
    · fin_cases i
      · have he : (fun t => hcPath V w 0 t) = hcSlow V w :=
          funext fun t => by simp [hcPath, hs]
        show SpeedBounded (w.speeds 0) (fun t => hcPath V w 0 t)
        rw [he, h0]
        exact hcSlow_speed hV w
      · have he : (fun t => hcPath V w 1 t) = hcFast V w :=
          funext fun t => by simp [hcPath, hs]
        show SpeedBounded (w.speeds 1) (fun t => hcPath V w 1 t)
        rw [he, hs]
        exact hcFast_speed hV w
    · intro s t _ hst
      simp only [hcPath, ite_eq_right hs, dist_self]
      exact mul_nonneg (hpos _).le (by linarith)
  · intro w hw r i t ht
    change hcPath V w i t ∈ w.domain
    rw [hw.2.2.1.2.1]
    unfold hcPath
    split_ifs
    · exact hcSlow_mem hV w ht
    · exact hcFast_mem hV w ht
    · exact Metric.mem_closedBall_self zero_le_one
  · intro w w' hw hw' hshape r i s hne
    have hsp : w.speeds = w'.speeds := hshape.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    change hcPath V w i s ≠ hcPath V w' i s at hne
    by_cases hs : w.speeds 1 = V
    · have hs' : w'.speeds 1 = V := by rw [← hsp]; exact hs
      by_cases h1 : s ≤ hcTau V w
      · by_cases h2 : s ≤ hcTau V w'
        · exfalso
          apply hne
          simp [hcPath, hcSlow, hcFast, hs, hs', h1, h2]
        · have hτ := hcTau_nonneg hV w'
          have hlt : hcTau V w' < s := lt_of_not_ge h2
          refine ⟨(1 : Fin 2), hcTau V w', hτ, hlt.le,
            Or.inr ⟨hlt.le, hcTau V w', hτ, le_rfl, ?_⟩⟩
          change hcPath V w' 1 (hcTau V w') = w'.hidden
          rw [hcPath_fast hs', hcFast_found hV hw']
      · have hτ := hcTau_nonneg hV w
        have hlt : hcTau V w < s := lt_of_not_ge h1
        refine ⟨(1 : Fin 2), hcTau V w, hτ, hlt.le,
          Or.inl ⟨hlt.le, hcTau V w, hτ, le_rfl, ?_⟩⟩
        change hcPath V w 1 (hcTau V w) = w.hidden
        rw [hcPath_fast hs, hcFast_found hV hw]
    · have hs' : ¬ w'.speeds 1 = V := by rw [← hsp]; exact hs
      exfalso
      apply hne
      simp [hcPath, hs, hs']
  · intro w hw
    change NoFaults (fun i t => hcPath V w i t) w.hidden ((hcStrategy V).reports w)
    intro i
    exact reports_reliable (γ := fun i t => hcPath V w i t) (fun _ _ => rfl) i
  · intro _ w r r' i t
    rfl
  · exact (Assumptions.Model.Speeds.Distinct.nominal_iff _).2 trivial

/-- Half-Chord as an algorithm of the generated model. -/
noncomputable def hcAlgo {V : ℝ} (hV : 2 ≤ V) : Models.model_disk_two_speeds.Algo :=
  ⟨hcStrategy V, hcStrategy_admissible hV⟩

/-- On the slice `w.speeds 1 = V`, both robots reach the exit by `hcBound V`. -/
theorem hcAlgo_solves {V : ℝ} (hV : 2 ≤ V) (w : Models.model_disk_two_speeds.World)
    (hs : w.val.speeds 1 = V) : Models.model_disk_two_speeds.Solves (hcAlgo hV) w := by
  change ∀ i : Fin 2, i.val ∉ w.val.faulty → ∃ t, 0 ≤ t ∧ t ≤ hcBound V ∧
    ∃ e ∈ w.val.exits, hcPath V w.val i t = e
  have hw : Compose.WellFormed Models.parts_disk_two_speeds w.val := w.property
  have hmem : w.val.hidden ∈ w.val.exits := hw.2.2.1.2.2.2
  have hτ := hcTau_nonneg hV w.val
  obtain ⟨hθ0, hθ1, hθe⟩ := hcTheta_spec w.val
  have hcost := halfChord_cost hV hθ0 hθ1
  rw [hθe] at hcost
  change hcTau V w.val + dist (slowPath V (hcTau V w.val)) (hcExit w.val).pos ≤ hcBound V
    at hcost
  have hd := dist_nonneg (x := slowPath V (hcTau V w.val)) (y := (hcExit w.val).pos)
  intro i _
  fin_cases i
  · refine ⟨hcTau V w.val + dist (slowPath V (hcTau V w.val)) (hcExit w.val).pos,
      by linarith, hcost, w.val.hidden, hmem, ?_⟩
    show hcPath V w.val 0 _ = _
    rw [hcPath_slow hs, hcSlow_arrive, hcExit_pos hw]
  · refine ⟨hcTau V w.val, hτ, by linarith, w.val.hidden, hmem, ?_⟩
    show hcPath V w.val 1 _ = _
    rw [hcPath_fast hs, hcFast_found hV hw]

/-- An instance of the slice `v = V`: the exit at `B`, Slow of speed `1`, Fast of speed `V`. -/
noncomputable def hcWorld (V : ℝ) : SearchInstance :=
  { SearchInstance.ofDisk ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ with
    speeds := fun i => if i = 1 then V else 1 }

theorem hcWorld_wellFormed {V : ℝ} (hV : 2 ≤ V) :
    Compose.WellFormed Models.parts_disk_two_speeds (hcWorld V) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change MobilityMatters.Problems.OneExit
      ({circlePoint 0} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨circlePoint_mem_sphere 0, rfl, rfl, by simp [hcWorld, SearchInstance.ofDisk]⟩
  · change (0 : ℕ) < 2
    omega
  · change (0 : ℕ) < 2
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · refine ⟨fun i => ?_, ?_, ?_, fun i hi => ?_⟩
    · change 0 < (if i = 1 then V else 1)
      split_ifs
      · linarith
      · exact one_pos
    · change (if (0 : ℕ) = 1 then V else 1) = 1
      simp
    · change (1 : ℝ) ≤ (if (1 : ℕ) = 1 then V else 1)
      simp only [ite_true]
      linarith
    · change (if i = 1 then V else 1) = 1
      rw [ite_eq_right (by omega)]
  · intro h
    cases h

/-- **[Lamprou2020Fast] Theorem 5 in the generated model**: for every `V ≥ 2`, Half-Chord
evacuates every instance of the slice `v = V` by `(1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`. -/
theorem halfChord_upper :
    Claims.evacuation.obligation_Lamprou2020Fast_disk_two_speeds_0
      Models.model_disk_two_speeds Models.model_disk_two_speeds_assumptions := by
  intro V hV
  refine ⟨hcAlgo hV, trivial, trivial, trivial,
    ⟨⟨hcWorld V, hcWorld_wellFormed hV⟩, rfl, ?_⟩, ?_⟩
  · change (if (1 : ℕ) = 1 then V else 1) = V
    simp
  · intro w hadm hD
    have hs : w.val.speeds 1 = V := hD
    refine ⟨hcAlgo_solves hV w hs, ?_⟩
    beta_reduce
    rw [hD]
    change (hcStrategy V).dist.expect (fun _ => hcBound V) ≤ _
    rw [SearchDistribution.expect_const]
    exact le_rfl

end MobilityMatters.Survey.Evacuation.DiskTwoSpeeds
