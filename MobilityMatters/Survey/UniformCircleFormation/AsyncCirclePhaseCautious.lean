module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CevRadialDist
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import Mathlib.Analysis.Normed.Affine.Convex
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegDistLine
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegMemSegment
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegPathcriticalLine

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a cautious move completes over a fair event run

Source: [Flocchini2017Uniform] (arXiv version), §4.2 pp. 33-34 (Cautious Move with critical
points) and Lemma 5.1.1 p. 38 (a cautious move terminates). Subtask of #751 (part of #732, shared
with #731).

This is the critical-point progress contract used by the phase-start proof (#963): a fair,
collision-free run that stays in one cautious move (`CautiousPrefix`) from a frozen start brings
every mover to the endpoint of its radial path (its foot on `SEC` if the move goes outward, its
anti-foot otherwise). It follows from `CritOk.finite_stops` (one finite envelope of commanded stops
per path for the whole move) and the non-rigid `delta = 1` motion of `axes_async`, through
`cautious_reaches_endpoints`. It rules out the run of ownscratch/lane3/T963Start.lean (midpoint
critical points refreshed after every Look, movers approaching `SEC` for ever), whose rule satisfied
only the earlier, interception-only `CritOk`.

**Proof.** Over the prefix every robot stays on the segment from its start to its endpoint and the
end of its pending *Move* lies between its position and the endpoint (`pcPend`, as in
`AsyncCircleCautiousEvents`, copied here to keep the import closure small), so the remaining
distances never increase. The stops of `cautious_reaches_endpoints` are the distances of the
commanded stops of `CritOk.finite_stops` to the endpoints, and `0`. For its progress hypothesis,
suppose no robot ever makes progress after time `T`: then every *Look* after `T` commands staying
(a command `D` moves the robot, at its next arrival, to `D`, a stop, or by at least `delta = 1`).
After every robot has looked once after `T` the configuration is constant. Since no point of a
cautious configuration lies strictly inside `SEC/3`, the selected mover (minimal radius outward,
maximal radius inward) is short of its endpoint as soon as some mover is, so its next *Look*
(fairness) commands a move: a contradiction.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.1.1 p. 38 over event runs (critical-point progress contract) | `cautious_move_completes` | PROVED |
| model: one *Look*, other events, arrivals, phases | `pc_look`, `pc_other`, `pc_complete`, `pc_phase` | PROVED |
| model: fairness gives a later *Look* and the arrival of a pending *Move* | `pc_look_after`, `pc_arrives` | PROVED |
| §4.2.1 pp. 33-34: a cautious command lies on the segment to the endpoint | `pc_segment_spec` | PROVED |
| §4.2.1: the selected mover short of its endpoint is commanded to move | `pc_dest_ne` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Radial geometry of a cautious command (copied from `AsyncCircleCautiousSegments`) -/

/-- The endpoint of the radial path of the robot at `x`. -/
noncomputable def pcEnd (S : Finset P) (dir : Bool) (x : P) : P :=
  if dir then foot S x else antiFoot S x

/-- Unfolding `pcEnd`: for `dir = true` the endpoint of the radial path of the robot at `x` is its footprint `foot S x` on `SEC S`, and for `dir = false` it is its anti-footprint `antiFoot S x` on `SEC S / 3`. -/
theorem pcEnd_eq (S : Finset P) (dir : Bool) (x : P) :
    pcEnd S dir x = (if dir then foot else antiFoot) S x := by
  cases dir <;> rfl

/-- Distance along a line: the points `c + t • v` and `c + k • v` lie on the line through `c` in direction `v`, at parameters `t` and `k`, so their distance is `|t - k| * ‖v‖`. No hypotheses are needed. -/
theorem pcSeg_dist_line (c v : P) (t k : ℝ) :
    dist (c + t • v) (c + k • v) = |t - k| * ‖v‖ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.dist_line_smul_shared c v t k

/-- The endpoint `pcEnd S dir x` of the radial path of the robot at `x` lies on the radial line through `center S` and `x`: there is a scalar `k` with `pcEnd S dir x = center S + k • (x - center S)`. This holds for either value of `dir`, since both `foot S x` and `antiFoot S x` are co-radial with `x`. -/
theorem pcSeg_endpoint_line (S : Finset P) (dir : Bool) (x : P) :
    ∃ k : ℝ, pcEnd S dir x = center S + k • (x - center S) := by
  unfold pcEnd foot antiFoot
  cases dir
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

open Classical in
/-- Critical points stay on the radial line. If the endpoint `e` lies on the radial line through `center S` and `x` (`he`), then every `q` in `insert e (pathCritical S C e x)` — the endpoint itself or a critical point of the path from `x` to `e` — also lies on that line: there is a scalar `t` with `q = center S + t • (x - center S)`. -/
theorem pcSeg_pathCritical_line {S C : Finset P} {e x q : P}
    (he : ∃ k : ℝ, e = center S + k • (x - center S))
    (hq : q ∈ insert e (pathCritical S C e x)) :
    ∃ t : ℝ, q = center S + t • (x - center S) :=
  pathCritical_line_shared he hq

/-- A point between two points on a line. On the line through `c` in direction `v`, if `c + t • v` is strictly closer to `c + k • v` than `c + v` is (`h1`), and no farther from `c + v` than `c + k • v` is (`h2`), then `c + t • v` lies in the segment from `c + v` to `c + k • v`. -/
theorem pcSeg_mem_segment {c v : P} {t k : ℝ}
    (h1 : dist (c + t • v) (c + k • v) < dist (c + v) (c + k • v))
    (h2 : dist (c + v) (c + t • v) ≤ dist (c + v) (c + k • v)) :
    c + t • v ∈ segment ℝ (c + v) (c + k • v) :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.mem_segment_line_shared h1 h2

/-- A cautious command lies on the segment to the endpoint; a command other than staying is given
to a selected mover. -/
theorem pc_segment_spec {S M C : Finset P} {dir : Bool} {x d : P}
    (hd : d ∈ cautiousDest S M C dir x) :
    d ∈ segment ℝ x (pcEnd S dir x) ∧
      (d ≠ x → x ∈ M ∧ (if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
        else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))) := by
  unfold cautiousDest at hd
  by_cases hxM : x ∈ M
  swap
  · rw [ite_eq_right hxM, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨left_mem_segment _ _ _, fun h => (h rfl).elim⟩
  rw [ite_eq_left hxM] at hd
  dsimp only at hd
  rw [show (if dir then foot S x else antiFoot S x) = pcEnd S dir x from rfl] at hd
  have hline := pcSeg_endpoint_line S dir x
  generalize pcEnd S dir x = e at hd hline ⊢
  by_cases hfar : (if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))
  swap
  · rw [ite_eq_right hfar, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨left_mem_segment _ _ _, fun h => (h rfl).elim⟩
  rw [ite_eq_left hfar] at hd
  refine ⟨?_, fun _ => ⟨hxM, hfar⟩⟩
  split_ifs at hd with hne
  · obtain ⟨hdc, hmin⟩ := hd
    obtain ⟨hdmem, hdlt⟩ := Finset.mem_filter.mp hdc
    have hxe : dist x e ≠ 0 := by
      intro h0; rw [h0] at hdlt; exact absurd hdlt (not_lt.mpr dist_nonneg)
    have hecand : e ∈ (insert e (pathCritical S C e x)).filter fun q => dist q e < dist x e :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by
        rw [dist_self]; exact lt_of_le_of_ne dist_nonneg (Ne.symm hxe)⟩
    have hle := hmin e hecand
    obtain ⟨t, rfl⟩ := pcSeg_pathCritical_line hline hdmem
    obtain ⟨k, rfl⟩ := hline
    have ex : x = center S + (x - center S) := by abel
    rw [ex] at hdlt hle ⊢
    simp only [add_sub_cancel_left] at hdlt hle ⊢
    exact pcSeg_mem_segment hdlt hle
  · rw [Set.mem_singleton_iff] at hd
    subst hd
    exact right_mem_segment _ _ _

/-- The selected mover, short of its endpoint, is never told to stay. -/
theorem pc_dest_ne {S M C : Finset P} {dir : Bool} {x : P} (hx : x ∈ M)
    (hfar : if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))
    (hne : pcEnd S dir x ≠ x) : ∀ y ∈ cautiousDest S M C dir x, y ≠ x := by
  intro y hy
  unfold cautiousDest at hy
  rw [ite_eq_left hx] at hy
  dsimp only at hy
  rw [ite_eq_left hfar] at hy
  rw [show (if dir then foot S x else antiFoot S x) = pcEnd S dir x from rfl] at hy
  generalize pcEnd S dir x = e at hy hne
  by_cases hc : ((insert e (pathCritical S C e x)).filter fun q => dist q e < dist x e).Nonempty
  · rw [ite_eq_left hc] at hy
    obtain ⟨hyc, -⟩ := hy
    have hlt := (Finset.mem_filter.mp hyc).2
    intro hyx
    rw [hyx] at hlt
    exact lt_irrefl _ hlt
  · rw [ite_eq_right hc, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hne

/-- No point of a configuration on a cautious branch lies strictly inside `SEC/3`. -/
theorem pc_noInt3 {W : WalkerRule} {Fs : FinishRule} {S : Finset P} {p : Bool × Finset P}
    (h : cautiousJob W Fs S = some p) : ∀ x ∈ S, ¬ InInt3 S x := by
  intro x hx hin
  have hex : ∃ z ∈ S, InInt3 S z := ⟨x, hx, hin⟩
  unfold cautiousJob at h
  simp only at h
  split_ifs at h
  first
  | exact absurd hex ‹_›
  | exact (‹IsValid S ∧ IsWaiting S›.2.1 x hx hin)

/-- The point at distance `ρ` along the ray from `c` through `x`. Given `hd : 0 < dist x c` (so the fraction `ρ / dist x c` is defined) and `hρ : 0 ≤ ρ` (so the point lies on the ray from `c` through `x`, not on its extension backwards), the point `c + (ρ / dist x c) • (x - c)` is at distance `ρ` from `c`. -/
theorem pc_radial_dist {c x : P} {ρ : ℝ} (hd : 0 < dist x c) (hρ : 0 ≤ ρ) :
    dist (c + (ρ / dist x c) • (x - c)) c = ρ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.radial_dist_shared hd hρ

/-- The endpoint of the radial path, written out radially. `pcEnd S dir x` is `center S + ((if dir then radius S else radius S / 3) / dist x (center S)) • (x - center S)`: it is co-radial with `x`, at distance `radius S` from `center S` when `dir = true` (on `SEC S`) and at distance `radius S / 3` when `dir = false` (on `SEC S / 3`). This is the defining formula of `foot S x` resp. `antiFoot S x`. -/
theorem pcEnd_formula (S : Finset P) (dir : Bool) (x : P) :
    pcEnd S dir x = center S +
      ((if dir then radius S else radius S / 3) / dist x (center S)) • (x - center S) := by
  cases dir <;> rfl

/-- A robot at the radius of its endpoint is at its endpoint. -/
theorem pc_end_self {S : Finset P} {dir : Bool} {y : P}
    (h : dist y (center S) = if dir then radius S else radius S / 3) : pcEnd S dir y = y := by
  rw [pcEnd_formula]
  by_cases hy : y = center S
  · rw [hy, sub_self, smul_zero, add_zero]
  · have hd : 0 < dist y (center S) := dist_pos.mpr hy
    rw [← h, div_self hd.ne', one_smul, add_sub_cancel]

/-- A robot at its endpoint, in the closed annulus, is at the radius of its endpoint. -/
theorem pc_end_fixed {S : Finset P} {dir : Bool} {y : P} (h : pcEnd S dir y = y)
    (h3 : radius S / 3 ≤ dist y (center S)) (hR : dist y (center S) ≤ radius S) :
    dist y (center S) = if dir then radius S else radius S / 3 := by
  by_cases hy : y = center S
  · have h0 : dist y (center S) = 0 := by rw [hy, dist_self]
    rw [h0] at h3 hR ⊢
    have h00 : radius S = 0 := by linarith
    cases dir <;> simp [h00]
  · have hd : 0 < dist y (center S) := dist_pos.mpr hy
    have hρ : 0 ≤ (if dir then radius S else radius S / 3) := by
      have : 0 ≤ radius S := by linarith [dist_nonneg (x := y) (y := center S)]
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simpa using this
    have := pc_radial_dist hd hρ
    rw [← pcEnd_formula, h] at this
    exact this

/-! ## The events of a run (copied from `AsyncCircleCautiousEvents`) -/

/-- The states of the event runs of `localAlgo n tg`. -/
abbrev PcState (n : ℕ) (tg : View .none → P) :=
  MobilityMatters.Assemble.PlaneEvents.EState (PlaneAlgo.system axes_async (localAlgo n tg))
    (planeState axes_async.memory)

/-- The end of the pending *Move* of robot `i` in a state. -/
noncomputable def pcPendS {n : ℕ} {tg : View .none → P} (s : PcState n tg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf =>
      (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute (s.conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2
  | .moving y => y

/-- The end of the pending *Move* of robot `i` after `t` events. -/
noncomputable def pcPend {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (i : Fin n) : P :=
  pcPendS (r.state t) i

/-- The run is frozen at time `t` exactly when no robot has a pending *Move* ending elsewhere: `FrozenAt r t` holds if and only if for every robot `i`, the end `pcPend r t i` of its pending *Move* equals its current position `r.posAt t i`. -/
theorem pc_frozen_iff {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) :
    FrozenAt r t ↔ ∀ i, pcPend r t i = r.posAt t i := by
  unfold FrozenAt
  apply forall_congr'
  intro i
  unfold pcPend pcPendS
  cases (r.state t).phase i
  · exact iff_of_true trivial rfl
  · rfl
  · rfl

/-- The *Look* of a waiting robot keeps its position and starts a cycle; the end of its *Move* is
the non-rigid stop (`delta = 1`) towards a destination allowed by Algorithm UCF. -/
theorem pc_look {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧ (r.state (t + 1)).phase i ≠ .idle ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i), ∃ τ : ℝ,
        pcPend r (t + 1) i = stopPoint (r.posAt t i) D τ 1 := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl,
    ?_, ?_⟩
  · rw [hs]
    show Function.update (r.state t).phase i _ i ≠ _
    rw [hp]
    intro h
    cases h
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩),
    hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), (r.adv t).travel i, ?_⟩
  show pcPendS (r.state (t + 1)) i = _
  rw [hs]
  simp only [pcPendS, hp]
  show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
    ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
  erw [ucf_visible_all]
  rfl

/-- Every event other than the *Look* of a waiting robot keeps the end of its pending *Move*,
and moves the robot along its pending segment. -/
theorem pc_other {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n)
    (hk : ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle)) :
    pcPend r (t + 1) k = pcPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k) := by
  show pcPendS (r.state (t + 1)) k = pcPendS (r.state t) k ∧
    ((r.state (t + 1)).conf k).1.1 ∈ segment (E := P) ℝ ((r.state t).conf k).1.1
      (pcPendS (r.state t) k)
  have hst : r.state (t + 1) = (r.state t).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv t) (r.ev t) := rfl
  rw [hst]
  generalize r.state t = s at hk ⊢
  generalize r.ev t = e at hk ⊢
  generalize r.adv t = adv
  have conf_self (v : _) : Function.update s.conf k v k = v := Function.update_self _ _ _
  have conf_other (i : Fin n) (hki : k ≠ i) (v : _) :
      Function.update s.conf i v k = s.conf k := Function.update_of_ne hki _ _
  cases e with
  | idle => exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | look i =>
    by_cases hki : k = i
    · subst i
      cases hphase : s.phase k with
      | idle => exact (hk ⟨rfl, hphase⟩).elim
      | looked a cf =>
        simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩
      | moving y =>
        simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [pcPendS, Function.update_of_ne hki] <;> first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf ha
      by_cases hki : k = i
      · subst i
        simp [pcPendS, ha, conf_self]
        exact ⟨rfl, left_mem_segment ℝ _ _⟩
      · simp [pcPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | progress i q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      split
      · rename_i hq
        by_cases hki : k = i
        · subst i
          change (q : P) ∈ segment (E := P) ℝ (s.conf k).1.1 y at hq
          simp [pcPendS, hm, conf_self]
          exact ⟨rfl, hq⟩
        · simp [pcPendS, conf_other i hki]
          first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _
      · exact ⟨rfl, left_mem_segment ℝ _ _⟩
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      by_cases hki : k = i
      · subst i
        simp [pcPendS, hm, conf_self, Function.update_self]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩
      · simp [pcPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩

/-- The end of a *Move*: the robot stands at its target, which was its pending end, and waits. -/
theorem pc_complete {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (v : ℕ) (k : Fin n) {y : P}
    (hev : r.ev v = .arrive k) (hy : (r.state v).phase k = .moving y) :
    r.posAt (v + 1) k = y ∧ pcPend r v k = y ∧ (r.state (v + 1)).phase k = .idle := by
  have hs : r.state (v + 1) = ⟨Function.update (r.state v).conf k
      ((y, ((r.state v).conf k).1.2), ((r.state v).conf k).2),
      Function.update (r.state v).phase k .idle⟩ := by
    show (r.state v).run _ _ (r.adv v) (r.ev v) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hy]
  refine ⟨?_, ?_, ?_⟩
  · show ((r.state (v + 1)).conf k).1.1 = y
    rw [hs]
    have hu := Function.update_self (f := fun j : Fin n => ((r.state v).conf j : (P × Unit) × _)) k
      ((y, ((r.state v).conf k).1.2), ((r.state v).conf k).2)
    exact congrArg (fun p => p.1.1) hu
  · unfold pcPend pcPendS
    rw [hy]
  · rw [hs]
    exact Function.update_self _ _ _

/-- The phase of a robot leaves or enters waiting only at its *Look* or at the end of its
*Move*. -/
theorem pc_phase {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (v : ℕ) (k : Fin n) :
    ((r.state (v + 1)).phase k = .idle ↔ (r.state v).phase k = .idle) ∨
      (r.ev v = .look k ∧ (r.state v).phase k = .idle) ∨
      (r.ev v = .arrive k ∧ ∃ y, (r.state v).phase k = .moving y) := by
  have hst : r.state (v + 1) = (r.state v).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv v) (r.ev v) := rfl
  rw [hst]
  generalize r.state v = s
  generalize r.ev v = e
  generalize r.adv v = adv
  cases e with
  | idle => exact Or.inl Iff.rfl
  | look i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i hph
      by_cases hki : k = i
      · subst hki
        exact Or.inr (Or.inl ⟨rfl, hph⟩)
      · left
        show Function.update s.phase i _ k = _ ↔ _
        rw [Function.update_of_ne hki]
    · exact Or.inl Iff.rfl
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf hph
      left
      by_cases hki : k = i
      · subst hki
        show Function.update s.phase k _ k = _ ↔ _
        rw [Function.update_self, hph]
        constructor <;> intro h <;> cases h
      · show Function.update s.phase i _ k = _ ↔ _
        rw [Function.update_of_ne hki]
    · exact Or.inl Iff.rfl
  | progress i q =>
    left
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact Iff.rfl
      · exact Iff.rfl
    · exact Iff.rfl
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hph
      by_cases hki : k = i
      · subst hki
        exact Or.inr (Or.inr ⟨rfl, y, hph⟩)
      · left
        show Function.update s.phase i _ k = _ ↔ _
        rw [Function.update_of_ne hki]
    · exact Or.inl Iff.rfl

/-- In a fair run every robot looks again after any time. -/
theorem pc_look_after {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (hF : r.Fair) (i : Fin n) (T : ℕ) :
    ∃ L, T ≤ L ∧ r.ev L = .look i ∧ (r.state L).phase i = .idle := by
  obtain ⟨c1, hc1, hev1, y1, hy1⟩ := hF i T
  obtain ⟨c2, hc2, -, y2, hy2⟩ := hF i (c1 + 1)
  have hid := (pc_complete r c1 i hev1 hy1).2.2
  have key : ∀ m, (r.state (c1 + 1 + m)).phase i ≠ .idle →
      ∃ L, c1 + 1 ≤ L ∧ r.ev L = .look i ∧ (r.state L).phase i = .idle := by
    intro m
    induction m with
    | zero => intro h; exact absurd hid h
    | succ m ih =>
      intro h
      rw [show c1 + 1 + (m + 1) = c1 + 1 + m + 1 by omega] at h
      by_cases hm : (r.state (c1 + 1 + m)).phase i = .idle
      · rcases pc_phase r (c1 + 1 + m) i with h' | h' | ⟨-, z, hz⟩
        · exact absurd (h'.mpr hm) h
        · exact ⟨c1 + 1 + m, by omega, h'.1, h'.2⟩
        · rw [hm] at hz; cases hz
      · exact ih hm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc2
  obtain ⟨L, hL, h⟩ := key d (by rw [← hd, hy2]; intro h; cases h)
  exact ⟨L, by omega, h⟩

/-- In a fair run a robot that has looked reaches the end of its pending *Move*. -/
theorem pc_arrives {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (hF : r.Fair) (u : ℕ) (i : Fin n)
    (hph : (r.state (u + 1)).phase i ≠ .idle) :
    ∃ c, u + 1 ≤ c ∧ r.posAt (c + 1) i = pcPend r (u + 1) i := by
  classical
  have hex : ∃ c, u + 1 ≤ c ∧ r.Completes c i := by
    obtain ⟨c, hc, hcc⟩ := hF i (u + 1)
    exact ⟨c, hc, hcc⟩
  obtain ⟨hc1, hcc⟩ := Nat.find_spec hex
  have hmin : ∀ v, u + 1 ≤ v → v < Nat.find hex → ¬ r.Completes v i :=
    fun v h1 h2 hv => Nat.find_min hex h2 ⟨h1, hv⟩
  have key : ∀ m, u + 1 + m ≤ Nat.find hex →
      (r.state (u + 1 + m)).phase i ≠ .idle ∧ pcPend r (u + 1 + m) i = pcPend r (u + 1) i := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hph, rfl⟩
    | succ m ih =>
      intro hm
      rw [show u + 1 + (m + 1) = u + 1 + m + 1 by omega] at hm ⊢
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hnc := hmin (u + 1 + m) (by omega) (by omega)
      have hnl : ¬ (r.ev (u + 1 + m) = .look i ∧ (r.state (u + 1 + m)).phase i = .idle) :=
        fun h => h1 h.2
      refine ⟨?_, (pc_other r (u + 1 + m) i hnl).1.trans h2⟩
      rcases pc_phase r (u + 1 + m) i with h | h | h
      · exact fun h' => h1 (h.mp h')
      · exact absurd h hnl
      · exact absurd h hnc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc1
  obtain ⟨-, hpe⟩ := key d (by omega)
  rw [← hd] at hpe
  obtain ⟨hev, y, hy⟩ := hcc
  refine ⟨Nat.find hex, hc1, ?_⟩
  rw [← hpe]
  obtain ⟨h1, h2, -⟩ := pc_complete r (Nat.find hex) i hev hy
  rw [h1, h2]

/-- Lemma 5.1.1 over event runs (the critical-point progress contract): in a fair collision-free
run, a cautious move started from a frozen configuration that never ends brings every mover to the
endpoint of its path. -/
theorem cautious_move_completes {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {start : ℕ} {dir : Bool} {movers : Finset (Fin n)} (hz : FrozenAt r start)
    (hP : ∀ t, start ≤ t → CautiousPrefix W Fs r start t dir movers) :
    ∃ t, start ≤ t ∧ ∀ i ∈ movers,
      r.posAt t i = (if dir then foot else antiFoot) (cfgAt r start) (r.posAt start i) := by
  -- the endpoints of the paths
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then pcEnd (cfgAt r start) dir (r.posAt start i) else r.posAt start i :=
    ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = pcEnd (cfgAt r start) dir (r.posAt start i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt start i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have hmem : ∀ v i, r.posAt v i ∈ cfgAt r v := fun v i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- the endpoint read in a later configuration of the prefix
  have hEnd : ∀ v, start ≤ v → ∀ i ∈ movers, pcEnd (cfgAt r v) dir (r.posAt v i) = E i := by
    intro v hv i hi
    obtain ⟨-, -, -, hfeet, -⟩ := (hP v hv).2 v hv le_rfl
    rw [hEm i hi]
    obtain ⟨hf, ha⟩ := hfeet i hi
    cases dir
    · exact ha
    · exact hf
  -- the commands issued in the prefix
  have F1 : ∀ v, start ≤ v → ∀ i D, D ∈ genDest W Fs Cr (cfgAt r v) (r.posAt v i) →
      D ∈ segment ℝ (r.posAt v i) (E i) ∧ (D ≠ r.posAt v i → i ∈ movers ∧
        D ∈ cautiousDest (cfgAt r v) (movers.image (r.posAt v)) (Cr (cfgAt r v)) dir
          (r.posAt v i)) := by
    intro v hv i D hD
    obtain ⟨hjob, -, -, -, -⟩ := (hP v hv).2 v hv le_rfl
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := pc_segment_spec hD
    by_cases hDx : D = r.posAt v i
    · rw [hDx]; exact ⟨left_mem_segment ℝ _ _, fun h => (h rfl).elim⟩
    obtain ⟨hxM, -⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI v hji ▸ hj
    rw [hEnd v hv i hi] at hseg
    exact ⟨hseg, fun _ => ⟨hi, hD⟩⟩
  -- one event of the prefix
  have hstep : ∀ v, start ≤ v → ∀ i, pcPend r v i ∈ segment ℝ (r.posAt v i) (E i) →
      r.posAt (v + 1) i ∈ segment ℝ (r.posAt v i) (E i) ∧
        pcPend r (v + 1) i ∈ segment ℝ (r.posAt (v + 1) i) (E i) := by
    intro v hv i h
    by_cases hL : r.ev v = .look i ∧ (r.state v).phase i = .idle
    · obtain ⟨hx, -, D, hD, τ, hpend⟩ := pc_look hT r v i hL.2 hL.1
      have hDseg := (F1 v hv i D hD).1
      rw [hx, hpend]
      exact ⟨left_mem_segment ℝ _ _, (convex_segment _ _).segment_subset
        (left_mem_segment ℝ _ _) hDseg (stopPoint_mem_segment _ _ _ _)⟩
    · obtain ⟨hpe, hpos⟩ := pc_other r v i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant
  have hinv : ∀ k i, r.posAt (start + k) i ∈ segment ℝ (r.posAt start i) (E i) ∧
      pcPend r (start + k) i ∈ segment ℝ (r.posAt (start + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Nat.add_zero, (pc_frozen_iff r start).1 hz i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro i
      obtain ⟨h1, h2⟩ := ih i
      obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  -- the remaining distances never increase
  have hmono : ∀ i, Antitone (fun t => dist (r.posAt (start + t) i) (E i)) := by
    intro i
    apply antitone_nat_of_succ_le
    intro t
    have h := (hstep (start + t) (Nat.le_add_right _ _) i (hinv t i).2).1
    have hsum := dist_add_dist_of_mem_segment h
    show dist (r.posAt (start + t + 1) i) (E i) ≤ dist (r.posAt (start + t) i) (E i)
    linarith [dist_nonneg (x := r.posAt (start + t) i) (y := r.posAt (start + t + 1) i)]
  have hmonoA : ∀ u v, start ≤ u → u ≤ v → ∀ i,
      dist (r.posAt v i) (E i) ≤ dist (r.posAt u i) (E i) := by
    intro u v hu huv i
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le huv
    have := hmono i (Nat.le_add_right a b)
    simpa [Nat.add_assoc] using this
  -- the finite stops of the move, read as distances to the endpoints
  obtain ⟨stops, hstops⟩ := hC.finite_stops (dir := dir) (movers := movers) hT r hz
  obtain ⟨stops', hstops'⟩ : ∃ s : Fin n → Finset ℝ,
      s = fun i => insert 0 ((stops i).image fun y => dist y (E i)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := cautious_reaches_endpoints stops'
    (fun t i => dist (r.posAt (start + t) i) (E i)) (fun _ _ => dist_nonneg) hmono (by
      intro t ⟨i0, hi0⟩
      have hi0' : 0 < dist (r.posAt (start + t) i0) (E i0) := hi0
      by_contra H
      have prog : ∀ u, start + t < u → ∀ i,
          dist (r.posAt u i) (E i) < dist (r.posAt (start + t) i) (E i) →
          (dist (r.posAt u i) (E i) + 1 ≤ dist (r.posAt (start + t) i) (E i) ∨
            dist (r.posAt u i) (E i) ∈ stops' i) → False := by
        intro u hu i h1 h2
        apply H
        refine ⟨u - start, by omega, i, ?_⟩
        have hu' : start + (u - start) = u := by omega
        simp only [hu']
        exact ⟨h1, h2⟩
      -- every Look after `start + t` commands staying
      have K1 : ∀ u, start + t ≤ u → ∀ i, r.ev u = .look i → (r.state u).phase i = .idle →
          pcPend r (u + 1) i = r.posAt u i := by
        intro u hu i hev hidle
        obtain ⟨-, hph, D, hD, τ, hpend⟩ := pc_look hT r u i hidle hev
        by_contra hne
        obtain ⟨c, hc, hcpos⟩ := pc_arrives r hF u i hph
        have hsu : start ≤ u := le_trans (Nat.le_add_right _ _) hu
        have hDx : D ≠ r.posAt u i := by
          intro h
          apply hne
          rw [hpend, h]
          have := stopPoint_mem_segment (r.posAt u i) (r.posAt u i) τ 1
          rwa [segment_same, Set.mem_singleton_iff] at this
        obtain ⟨hDseg, hsel⟩ := F1 u hsu i D hD
        obtain ⟨hi, hDc⟩ := hsel hDx
        have hDst : D ∈ stops i := hstops (hP u hsu) (fun s _ => hI s) i hi D hDc hDx
        have hq_seg : pcPend r (u + 1) i ∈ segment ℝ (r.posAt u i) (E i) := by
          rw [hpend]
          exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg
            (stopPoint_mem_segment _ _ _ _)
        have hsplit := dist_add_dist_of_mem_segment hq_seg
        have hpq : 0 < dist (r.posAt u i) (pcPend r (u + 1) i) := dist_pos.mpr (Ne.symm hne)
        have hmon := hmonoA (start + t) u (Nat.le_add_right _ _) hu i
        apply prog (c + 1) (by omega) i
        · rw [hcpos]; linarith
        · rw [hcpos]
          rcases stopPoint_reaches_or_far (r.posAt u i) D τ 1 with h | h
          · right
            rw [hpend, h, hstops']
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hDst)
          · left
            rw [← hpend] at h
            linarith
      -- after its first Look past `start + t` a robot never moves again
      have K3 : ∀ i (L : ℕ), start + t ≤ L → r.ev L = .look i → (r.state L).phase i = .idle →
          ∀ m, r.posAt (L + 1 + m) i = r.posAt L i ∧ pcPend r (L + 1 + m) i = r.posAt L i := by
        intro i L hL hev hid m
        induction m with
        | zero => exact ⟨(pc_look hT r L i hid hev).1, K1 L hL i hev hid⟩
        | succ m ih =>
          obtain ⟨h1, h2⟩ := ih
          rw [show L + 1 + (m + 1) = L + 1 + m + 1 by omega]
          by_cases hlk : r.ev (L + 1 + m) = .look i ∧ (r.state (L + 1 + m)).phase i = .idle
          · have := K1 (L + 1 + m) (by omega) i hlk.1 hlk.2
            exact ⟨(pc_look hT r _ i hlk.2 hlk.1).1.trans h1, this.trans h1⟩
          · obtain ⟨hpe, hpos⟩ := pc_other r (L + 1 + m) i hlk
            rw [h2, h1, segment_same, Set.mem_singleton_iff] at hpos
            exact ⟨hpos, hpe.trans h2⟩
      have K2 : ∀ i, ∃ L, start + t ≤ L ∧ r.ev L = .look i ∧ (r.state L).phase i = .idle :=
        fun i => pc_look_after r hF i (start + t)
      choose L hL using K2
      have hLle : ∀ i, L i + 1 ≤ Finset.univ.sup L + 1 := fun i =>
        Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i))
      obtain ⟨T2, hT2⟩ : ∃ T2, T2 = Finset.univ.sup L + 1 := ⟨_, rfl⟩
      have hconst : ∀ v, T2 ≤ v → r.posAt v = r.posAt T2 := by
        intro v hv
        funext i
        obtain ⟨hL1, hL2, hL3⟩ := hL i
        have hle := hLle i
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ v by omega)
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ T2 by omega)
        rw [ha, hb, (K3 i (L i) hL1 hL2 hL3 a).1, (K3 i (L i) hL1 hL2 hL3 b).1]
      have hT2t : start + t < T2 := by
        have := hLle i0
        have := (hL i0).1
        omega
      have hsT2 : start ≤ T2 := by omega
      -- some mover is still short of its endpoint at `T2`
      have hpos0 : r.posAt T2 i0 ≠ E i0 := by
        intro heq
        apply prog T2 hT2t i0
        · rw [heq, dist_self]; exact hi0'
        · right
          rw [heq, dist_self, hstops']
          exact Finset.mem_insert_self _ _
      obtain ⟨hjob2, -, -, -, hnm2⟩ := (hP T2 hsT2).2 T2 hsT2 le_rfl
      have hi0m : i0 ∈ movers := by
        by_contra hn
        exact hpos0 ((hnm2 i0 hn).trans (hEn i0 hn).symm)
      -- the selected mover
      obtain ⟨j, hj, hjmin⟩ := movers.exists_min_image
        (fun k => if dir then dist (r.posAt T2 k) (center (cfgAt r T2))
          else -dist (r.posAt T2 k) (center (cfgAt r T2))) ⟨i0, hi0m⟩
      have hfar : if dir then ∀ y ∈ movers.image (r.posAt T2),
            dist (r.posAt T2 j) (center (cfgAt r T2)) ≤ dist y (center (cfgAt r T2))
          else ∀ y ∈ movers.image (r.posAt T2),
            dist y (center (cfgAt r T2)) ≤ dist (r.posAt T2 j) (center (cfgAt r T2)) := by
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hjmin ⊢
          intro y hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          have := hjmin k hk
          linarith
        · simp only [↓reduceIte] at hjmin ⊢
          intro y hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          exact hjmin k hk
      have hbounds : ∀ k, radius (cfgAt r T2) / 3 ≤ dist (r.posAt T2 k) (center (cfgAt r T2)) ∧
          dist (r.posAt T2 k) (center (cfgAt r T2)) ≤ radius (cfgAt r T2) := fun k =>
        ⟨not_lt.mp (pc_noInt3 hjob2 _ (hmem T2 k)),
          (isSED_center ⟨_, hmem T2 k⟩).1 _ (hmem T2 k)⟩
      have hjne : pcEnd (cfgAt r T2) dir (r.posAt T2 j) ≠ r.posAt T2 j := by
        intro hfix
        have hρ := pc_end_fixed hfix (hbounds j).1 (hbounds j).2
        apply hpos0
        rw [← hEnd T2 hsT2 i0 hi0m]
        apply Eq.symm
        apply pc_end_self
        have hy := hbounds i0
        have hmemi0 : r.posAt T2 i0 ∈ movers.image (r.posAt T2) :=
          Finset.mem_image_of_mem _ hi0m
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hρ hfar ⊢
          have := hfar _ hmemi0
          exact le_antisymm (by linarith) hy.1
        · simp only [↓reduceIte] at hρ hfar ⊢
          have := hfar _ hmemi0
          exact le_antisymm hy.2 (by linarith)
      -- its next Look commands a move
      obtain ⟨L', hL'1, hL'2, hL'3⟩ := pc_look_after r hF j T2
      have hposL : r.posAt L' = r.posAt T2 := hconst L' hL'1
      have hcfgL : cfgAt r L' = cfgAt r T2 := by unfold cfgAt; rw [hposL]
      have hK1 := K1 L' (by omega) j hL'2 hL'3
      obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r L' j hL'3 hL'2
      obtain ⟨hjobL, -, -, -, -⟩ := (hP L' (by omega)).2 L' (by omega) le_rfl
      rw [genDest_eq_cautiousDest hjobL, hcfgL, hposL] at hD
      have hDne := pc_dest_ne (Finset.mem_image_of_mem _ hj) hfar hjne D hD
      rw [hposL] at hK1 hpend
      rw [hpend] at hK1
      rcases stopPoint_reaches_or_far (r.posAt T2 j) D τ 1 with h | h
      · exact hDne (h.symm.trans hK1)
      · rw [hK1, dist_self] at h
        norm_num at h)
  refine ⟨start + t, Nat.le_add_right _ _, fun i hi => ?_⟩
  have h0 : dist (r.posAt (start + t) i) (E i) = 0 := ht i
  rw [dist_eq_zero.mp h0, hEm i hi, pcEnd_eq]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
