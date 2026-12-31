module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CevRadialDist
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegDistLine
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegMemSegment
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautioussegPathcriticalLine

@[expose] public section

/-!
# Uniform circle formation in ASYNC: soundness of cautious moves (Cor. 5.1.5 over event runs)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 (Cautious Move, pp. 33-34) and §5.1
(Lemma 5.1.1, Thm 5.1.2, Lemma 5.1.3, Thm 5.1.4, Cor. 5.1.5, pp. 38-40). Subtask of #750.

`intercept_of_cover`: during one cautious move from a frozen configuration, the first time the
robots stand at a configuration contained in every critical set used so far, the swarm is frozen.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.1.2, Lemma 5.1.3, Cor 5.1.5 | `intercept_of_cover` | PROVED |

Proof, over the actual event states. Every robot stays on its radial track and its pending
end lies between its position and the track's endpoint; distances to the centre are read with
the sign `sg` of the move direction (levels). Every point `p_j` of the final configuration is a
critical point of every Look of the prefix (hypothesis `hcov`), so are its transposed copies on
the other rays (`pathCritical`) and their midpoints. Lemma 5.1.3 (`hbar` in the proof): a mover
that ends strictly above another mover `i0` never moves, because while `i0` is below its final
level a nontrivial command is issued only by a lowest robot and stops at the midpoint of the
transposed `p_{i0}` and `p_j`. Cor. 5.1.5 (`hfinal`): no pending move overshoots its robot's final
point; a robot already at its final point can get a nontrivial command only if it is lowest, and
then the configuration differs (`hnew`) only by a lower robot that never moves by Lemma 5.1.3.

The event-run facts of `AsyncCircleCautiousEvents` (`icvPend`, `icv_look`, `icv_other`,
`icv_frozen_iff`) and the segment facts of `AsyncCircleCautiousSegments` (`icvEndpoint`,
`icv_dest_segment_spec`) are local copies under new names: importing those files gives an
import closure of 69 files against the budget of 60. This file's closure is 51.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Local copies of the event-run and segment facts -/

/-- The endpoint on the ray from `center S` through `x` selected by `dir`: `foot S x`
(the point of `SEC S` co-radial with `x`) when `dir` is `true`, and `antiFoot S x`
(the point of `SEC S / 3` co-radial with `x`) when `dir` is `false`. -/
noncomputable def icvEndpoint (S : Finset P) (dir : Bool) (x : P) : P :=
  if dir then foot S x else antiFoot S x

/-- Distance along the line through `c` in direction `v`: the distance between the
points `c + t • v` and `c + k • v` is `|t - k| * ‖v‖`. No hypothesis is needed on
`t`, `k` or `v`. -/
theorem icvSeg_dist_line (c v : P) (t k : ℝ) :
    dist (c + t • v) (c + k • v) = |t - k| * ‖v‖ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.dist_line_smul_shared c v t k

/-- The endpoint `icvEndpoint S dir x` lies on the line through `center S` and `x`:
some scalar `k` gives `icvEndpoint S dir x = center S + k • (x - center S)`. -/
theorem icvSeg_endpoint_line (S : Finset P) (dir : Bool) (x : P) :
    ∃ k : ℝ, icvEndpoint S dir x = center S + k • (x - center S) := by
  unfold icvEndpoint foot antiFoot
  cases dir
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

open Classical in
/-- Every point `q` that is `e` itself or lies in `pathCritical S C e x` lies on the
line through `center S` and `x`, provided `e` does (`he` gives a scalar `k` with
`e = center S + k • (x - center S)`). The conclusion again gives such a scalar,
now for `q`. -/
theorem icvSeg_pathCritical_line {S C : Finset P} {e x q : P}
    (he : ∃ k : ℝ, e = center S + k • (x - center S))
    (hq : q ∈ insert e (pathCritical S C e x)) :
    ∃ t : ℝ, q = center S + t • (x - center S) :=
  pathCritical_line_shared he hq

/-- The point `c + t • v` lies on the segment from `c + v` to `c + k • v` when
`h1` says it is strictly closer to `c + k • v` than `c + v` is, and `h2` says
`c + v` is no farther from `c + t • v` than from `c + k • v`. -/
theorem icvSeg_mem_segment {c v : P} {t k : ℝ}
    (h1 : dist (c + t • v) (c + k • v) < dist (c + v) (c + k • v))
    (h2 : dist (c + v) (c + t • v) ≤ dist (c + v) (c + k • v)) :
    c + t • v ∈ segment ℝ (c + v) (c + k • v) :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.mem_segment_line_shared h1 h2

/-- The segment and selection facts of one cautious command, without annulus hypotheses. -/
theorem icv_dest_segment_spec {S M C : Finset P} {dir : Bool} {x d : P}
    (hd : d ∈ cautiousDest S M C dir x) :
    d ∈ segment ℝ x (icvEndpoint S dir x) ∧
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
  rw [show (if dir then foot S x else antiFoot S x) = icvEndpoint S dir x from rfl] at hd
  have hline := icvSeg_endpoint_line S dir x
  generalize icvEndpoint S dir x = e at hd hline ⊢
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
    obtain ⟨t, rfl⟩ := icvSeg_pathCritical_line hline hdmem
    obtain ⟨k, rfl⟩ := hline
    have ex : x = center S + (x - center S) := by abel
    rw [ex] at hdlt hle ⊢
    simp only [add_sub_cancel_left] at hdlt hle ⊢
    exact icvSeg_mem_segment hdlt hle
  · rw [Set.mem_singleton_iff] at hd
    subst hd
    exact right_mem_segment _ _ _

/-- The states of the event runs of `localAlgo n tg`. -/
abbrev IcvState (n : ℕ) (tg : View .none → P) :=
  MobilityMatters.Assemble.PlaneEvents.EState (PlaneAlgo.system axes_async (localAlgo n tg))
    (planeState axes_async.memory)

/-- The end of the pending *Move* of robot `i` in a state. -/
noncomputable def icvPendS {n : ℕ} {tg : View .none → P} (s : IcvState n tg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf =>
      (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute (s.conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2
  | .moving y => y

/-- The end of the pending *Move* of robot `i` after `t` events. -/
noncomputable def icvPend {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) : P :=
  icvPendS (r.state t) i

/-- The run `r` is frozen at time `t` exactly when every robot `i`'s pending move
ends where it already stands: `icvPend r t i = r.posAt t i` for all `i`. -/
theorem icv_frozen_iff {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) :
    FrozenAt r t ↔ ∀ i, icvPend r t i = r.posAt t i := by
  unfold FrozenAt
  apply forall_congr'
  intro i
  unfold icvPend icvPendS
  cases (r.state t).phase i
  · exact iff_of_true trivial rfl
  · rfl
  · rfl

/-- The *Look* of a waiting robot keeps its position; the end of the *Move* it will make lies on
the segment to a destination that Algorithm UCF allows in the current configuration. -/
theorem icv_look {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i),
        icvPend r (t + 1) i ∈ segment ℝ (r.posAt t i) D := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl, ?_⟩
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩), ?_, ?_⟩
  · exact hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · show icvPendS (r.state (t + 1)) i ∈ _
    rw [hs]
    simp only [icvPendS, hp]
    have := stopPoint_mem_segment (r.posAt t i) (F.toGlobal (target ⟨F.toLocal (r.posAt t i),
      (cfgAt r t).image F.toLocal⟩)) ((r.adv t).travel i) 1
    have e : ∀ {a b : P} {A : Set P}, a = b → b ∈ A → a ∈ A := fun h hb => h ▸ hb
    refine e ?_ this
    show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
      ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
    erw [ucf_visible_all]
    rfl

/-- Every event other than the *Look* of a waiting robot keeps the end of its pending *Move*,
and moves the robot along its pending segment. -/
theorem icv_other {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n)
    (hk : ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle)) :
    icvPend r (t + 1) k = icvPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (icvPend r t k) := by
  show icvPendS (r.state (t + 1)) k = icvPendS (r.state t) k ∧
    ((r.state (t + 1)).conf k).1.1 ∈ segment (E := P) ℝ ((r.state t).conf k).1.1
      (icvPendS (r.state t) k)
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
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      | moving y =>
        simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [icvPendS, Function.update_of_ne hki] <;> first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf ha
      by_cases hki : k = i
      · subst i
        simp [icvPendS, ha, conf_self]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · simp [icvPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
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
          simp [icvPendS, hm, conf_self]
          exact ⟨rfl, hq⟩
        · simp [icvPendS, conf_other i hki]
          first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · exact ⟨rfl, left_mem_segment ℝ _ _⟩
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      by_cases hki : k = i
      · subst i
        simp [icvPendS, hm, conf_self, Function.update_self]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · simp [icvPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩

/-! ## Radial geometry of a track -/

/-- Explicit formula for `icvEndpoint S dir x` on the ray from `center S` through
`x`: the scalar is `(radius S / dist x (center S))` when `dir` is `true` and
`(radius S / 3 / dist x (center S))` when `dir` is `false`. -/
theorem icv_endpoint_eq (S : Finset P) (dir : Bool) (x : P) :
    icvEndpoint S dir x = center S +
      ((if dir then radius S else radius S / 3) / dist x (center S)) • (x - center S) := by
  cases dir <;> simp [icvEndpoint, foot, antiFoot]

/-- The point `c + (ρ / dist x c) • (x - c)`, at scalar `ρ / dist x c` along `x - c`
from `c`, is at distance exactly `ρ` from `c`, provided `x` is off `c` (`hd`) and
`ρ` is nonnegative (`hρ`). -/
theorem icv_radial_dist {c x : P} {ρ : ℝ} (hd : 0 < dist x c) (hρ : 0 ≤ ρ) :
    dist (c + (ρ / dist x c) • (x - c)) c = ρ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.radial_dist_shared hd hρ

/-! ## Rays from the centre -/

/-- The point at distance `L` from `c` on the ray from `c` through `a`. -/
noncomputable def icvRay (c a : P) (L : ℝ) : P := c + (L / dist a c) • (a - c)

/-- The ray point `icvRay c a L` is at distance exactly `L` from `c`, provided
`a ≠ c` (so the ray from `c` through `a` is defined) and `L` is nonnegative. -/
theorem icv_ray_dist_c {c a : P} (ha : a ≠ c) {L : ℝ} (hL : 0 ≤ L) :
    dist (icvRay c a L) c = L :=
  icv_radial_dist (dist_pos.mpr ha) hL

/-- Two points on the ray from `c` through `a` are at distance `|L1 - L2|`,
provided `a ≠ c`. The parameters `L1` and `L2` may have either sign. -/
theorem icv_ray_dist {c a : P} (ha : a ≠ c) (L1 L2 : ℝ) :
    dist (icvRay c a L1) (icvRay c a L2) = |L1 - L2| := by
  have hd : 0 < dist a c := dist_pos.mpr ha
  unfold icvRay
  rw [icvSeg_dist_line, ← dist_eq_norm, ← sub_div, abs_div, abs_of_pos hd,
    div_mul_cancel₀ _ hd.ne']

/-- The ray point `icvRay c a (dist a c)`, at distance `dist a c` from `c` along
the ray from `c` through `a`, is `a` itself, provided `a ≠ c`. -/
theorem icv_ray_self {c a : P} (ha : a ≠ c) : icvRay c a (dist a c) = a := by
  unfold icvRay
  rw [div_self (dist_pos.mpr ha).ne', one_smul, add_sub_cancel]

/-- The midpoint of the ray points `icvRay c a A` and `icvRay c a B` is the ray
point at the averaged parameter `(A + B) / 2`. No hypothesis is needed on `c`, `a`,
`A` or `B`. -/
theorem icv_ray_mid {c a : P} (A B : ℝ) :
    midpoint ℝ (icvRay c a A) (icvRay c a B) = icvRay c a ((A + B) / 2) := by
  unfold icvRay
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem icv_ray_tr {c a : P} (ha : a ≠ c) {Lx : ℝ} (hLx : 0 < Lx) (Lq : ℝ) :
    c + (Lq / dist (icvRay c a Lx) c) • (icvRay c a Lx - c) = icvRay c a Lq := by
  rw [icv_ray_dist_c ha hLx.le]
  unfold icvRay
  rw [add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm Lq Lx,
    mul_div_mul_left _ _ hLx.ne']

theorem icv_ray_onRay {c a : P} {Lx L : ℝ} (hLx : 0 < Lx) (hL : 0 ≤ L) :
    OnRay c (icvRay c a Lx) (icvRay c a L) := by
  refine ⟨L / Lx, div_nonneg hL hLx.le, ?_⟩
  unfold icvRay
  rw [add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm L Lx,
    mul_div_mul_left _ _ hLx.ne']

theorem icv_ray_seg {c a x y z : P} {A B : ℝ} (hx : x = icvRay c a A) (hy : y = icvRay c a B)
    (hz : z ∈ segment ℝ x y) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z = icvRay c a ((1 - θ) * A + θ * B) := by
  subst hx hy
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  refine ⟨q, hq, by linarith, ?_⟩
  rw [show p = 1 - q by linarith]
  unfold icvRay
  module

/-- A point of a segment between two points of a ray, in signed level coordinates. -/
theorem icv_seg_H {c a x y z : P} {s A B : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : x = icvRay c a A) (hy : y = icvRay c a B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : s * A ≤ s * B) (hz : z ∈ segment ℝ x y) :
    ∃ L, z = icvRay c a L ∧ 0 ≤ L ∧ s * A ≤ s * L ∧ s * L ≤ s * B := by
  obtain ⟨θ, h0, h1, rfl⟩ := icv_ray_seg hx hy hz
  have _hs := hs
  have m1 := mul_nonneg (sub_nonneg.2 h1) hA
  have m2 := mul_nonneg h0 hB
  have m3 := mul_nonneg h0 (sub_nonneg.2 hAB)
  have m4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hAB)
  refine ⟨(1 - θ) * A + θ * B, rfl, by linarith, ?_, ?_⟩
  · have e : s * ((1 - θ) * A + θ * B) = s * A + θ * (s * B - s * A) := by ring
    rw [e]; linarith
  · have e : s * ((1 - θ) * A + θ * B) = s * B - (1 - θ) * (s * B - s * A) := by ring
    rw [e]; linarith

/-! ## Signed levels -/

theorem icv_sgpm (dir : Bool) :
    (if dir then (1 : ℝ) else -1) = 1 ∨ (if dir then (1 : ℝ) else -1) = -1 := by
  cases dir <;> simp

theorem icv_cancel {s A B : ℝ} (hs : s = 1 ∨ s = -1) (h : s * A = s * B) : A = B := by
  rcases hs with rfl | rfl <;> linarith

theorem icv_lt {s A B : ℝ} (hs : s = 1 ∨ s = -1) (h : s * A ≤ s * B) (hne : A ≠ B) :
    s * A < s * B :=
  lt_of_le_of_ne h fun e => hne (icv_cancel hs e)

theorem icv_pos {s l R L : ℝ} (hs : s = 1 ∨ s = -1) (hl : 0 < l) (hR : 0 < R)
    (h1 : s * l ≤ s * L) (h2 : s * L ≤ s * R) : 0 < L := by
  rcases hs with rfl | rfl <;> linarith

theorem icv_num1 {s X W Y R : ℝ} (hs : s = 1 ∨ s = -1) (hxw : s * X < s * W)
    (hwR : s * W ≤ s * R) (hD1 : s * X ≤ s * Y) (hD2 : s * Y ≤ s * R)
    (hd : |X - Y| ≤ |X - W|) : s * Y ≤ s * W := by
  have _h := hwR
  have _h2 := hD2
  rcases hs with rfl | rfl
  · rw [abs_of_nonpos (show X - Y ≤ 0 by linarith), abs_of_nonpos (show X - W ≤ 0 by linarith)]
      at hd
    linarith
  · rw [abs_of_nonneg (show 0 ≤ X - Y by linarith), abs_of_nonneg (show 0 ≤ X - W by linarith)]
      at hd
    linarith

theorem icv_num2 {s X W R : ℝ} (hs : s = 1 ∨ s = -1) (hxw : s * X < s * W)
    (hwR : s * W ≤ s * R) : |W - R| < |X - R| := by
  rcases hs with rfl | rfl
  · rw [abs_of_nonpos (show W - R ≤ 0 by linarith), abs_of_nonpos (show X - R ≤ 0 by linarith)]
    linarith
  · rw [abs_of_nonneg (show 0 ≤ W - R by linarith), abs_of_nonneg (show 0 ≤ X - R by linarith)]
    linarith

theorem icv_far {dir : Bool} {S M : Finset P} {x c : P} {s : ℝ}
    (hs : s = if dir then 1 else -1) (hc : center S = c)
    (hfar : if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      else ∀ y ∈ M, dist y (center S) ≤ dist x (center S)) :
    ∀ y ∈ M, s * dist x c ≤ s * dist y c := by
  subst hc hs
  intro y hy
  cases dir
  · simp only [Bool.false_eq_true, ite_false] at hfar ⊢
    linarith [hfar y hy]
  · simp only [ite_true] at hfar ⊢
    linarith [hfar y hy]

theorem icv_sgR {dir : Bool} {s R R' d : ℝ} (hs : s = if dir then 1 else -1)
    (hR' : R' = if dir then R else R / 3) (h1 : d ≤ R) (h2 : R / 3 ≤ d) : s * d ≤ s * R' := by
  subst hs hR'
  cases dir
  · simp only [Bool.false_eq_true, ite_false]; linarith
  · simp only [ite_true]; linarith

theorem icv_R'pos {dir : Bool} {R R' : ℝ} (hR' : R' = if dir then R else R / 3)
    (h : 0 < R) : 0 < R' := by
  subst hR'
  cases dir
  · simp only [Bool.false_eq_true, ite_false]; linarith
  · simp only [ite_true]; linarith

/-! ## Cautious commands -/

/-- A selected cautious job excludes a robot at the centre and robots strictly inside `SED/3`. -/
theorem icv_job_facts {W : WalkerRule} {Fs : FinishRule} {S : Finset P} {o : Bool × Finset P}
    (h : cautiousJob W Fs S = some o) : ¬ IsCentral S ∧ ∀ x ∈ S, ¬ InInt3 S x := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h
  all_goals first
    | exact ⟨‹¬ IsCentral S›, fun x hx hin => ‹¬ ∃ x ∈ S, InInt3 S x› ⟨x, hx, hin⟩⟩
    | exact ⟨‹¬ IsCentral S›, fun x hx => (‹IsValid S ∧ IsWaiting S›).2.1 x hx⟩

open Classical in
/-- A nontrivial cautious command stops no farther than any candidate of the path. -/
theorem icv_min {S M C : Finset P} {dir : Bool} {x D w : P}
    (hD : D ∈ cautiousDest S M C dir x) (hDx : D ≠ x)
    (hw : w ∈ pathCritical S C (icvEndpoint S dir x) x)
    (hwE : dist w (icvEndpoint S dir x) < dist x (icvEndpoint S dir x)) :
    dist x D ≤ dist x w := by
  unfold cautiousDest at hD
  by_cases hxM : x ∈ M
  swap
  · rw [ite_eq_right hxM, Set.mem_singleton_iff] at hD
    exact absurd hD hDx
  rw [ite_eq_left hxM] at hD
  dsimp only at hD
  rw [show (if dir then foot S x else antiFoot S x) = icvEndpoint S dir x from rfl] at hD
  generalize icvEndpoint S dir x = e at hD hw hwE
  by_cases hfar : (if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
      else ∀ y ∈ M, dist y (center S) ≤ dist x (center S))
  swap
  · rw [ite_eq_right hfar, Set.mem_singleton_iff] at hD
    exact absurd hD hDx
  rw [ite_eq_left hfar] at hD
  have hwc : w ∈ (insert e (pathCritical S C e x)).filter fun q => dist q e < dist x e :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hw, hwE⟩
  split_ifs at hD with hne
  · obtain ⟨-, hmin⟩ := hD
    exact hmin w hwc
  · exact absurd ⟨w, hwc⟩ hne

open Classical in
theorem icv_pc_ray {S C : Finset P} {d x q : P} (hq : q ∈ C) (hr : OnRay (center S) x q) :
    q ∈ pathCritical S C d x := by
  unfold pathCritical
  dsimp only
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hq), hr⟩)

open Classical in
theorem icv_pc_mid {S C : Finset P} {d x q1 q2 m : P} (h1 : q1 ∈ C) (h2 : q2 ∈ C)
    (hr1 : OnRay (center S) x
      (center S + (dist q1 (center S) / dist x (center S)) • (x - center S)))
    (hr2 : OnRay (center S) x q2)
    (hm : midpoint ℝ (center S + (dist q1 (center S) / dist x (center S)) • (x - center S)) q2 = m) :
    m ∈ pathCritical S C d x := by
  subst hm
  unfold pathCritical
  dsimp only
  exact Finset.mem_union_right _ (Finset.mem_image₂_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)), hr1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ h2), hr2⟩))

theorem intercept_of_cover {n : ℕ} (hn : 5 < n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix W Fs r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s))
    (hcov : ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s))
    (hnew : ∀ s, start ≤ s → s ≤ t → cfgAt r s ≠ cfgAt r (t + 1)) :
    FrozenAt r (t + 1) := by
  classical
  obtain ⟨hst, hpre⟩ := hp
  have hmemc : ∀ u i, r.posAt u i ∈ cfgAt r u := fun u i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpre start le_rfl hst
  have hjf := icv_job_facts hjob0
  obtain ⟨c, hc⟩ : ∃ c, c = center (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = if dir then R else R / 3 := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = if dir then 1 else -1 := ⟨_, rfl⟩
  have hsgpm : sg = 1 ∨ sg = -1 := by rw [hsg]; exact icv_sgpm dir
  have hcu : ∀ u, start ≤ u → u ≤ t → center (cfgAt r u) = c := by
    intro u h1 h2
    obtain ⟨-, hcen, -⟩ := hpre u h1 h2
    exact hcen.trans hc.symm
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
  -- the endpoints of the tracks
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i)
      else r.posAt start i := ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = icvEndpoint (cfgAt r start) dir (r.posAt start i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt start i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have hEip : ∀ i ∈ movers, E i = icvRay c (r.posAt start i) R' := by
    intro i hi
    unfold icvRay
    rw [hEm i hi, icv_endpoint_eq, ← hc, ← hR, ← hR']
  -- the commands issued in the prefix
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ i D, D ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i) →
      D ∈ segment ℝ (r.posAt u i) (E i) ∧ (D ≠ r.posAt u i → i ∈ movers ∧
        icvEndpoint (cfgAt r u) dir (r.posAt u i) = E i ∧
        D ∈ cautiousDest (cfgAt r u) (movers.image (r.posAt u)) (Cr (cfgAt r u)) dir
          (r.posAt u i) ∧
        ∀ k ∈ movers, sg * dist (r.posAt u i) c ≤ sg * dist (r.posAt u k) c) := by
    intro u h1 h2 i D hD
    obtain ⟨hjob, hcen, -, hfeet, -⟩ := hpre u h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u i
    · subst hDx
      exact ⟨left_mem_segment ℝ _ _, fun h => (h rfl).elim⟩
    obtain ⟨hxM, hfar⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u (by omega) hji ▸ hj
    have hEi : icvEndpoint (cfgAt r u) dir (r.posAt u i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, hfa⟩ := hfeet i hi
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEi] at hseg
    exact ⟨hseg, fun _ => ⟨hi, hEi, hD, fun k hk =>
      icv_far hsg (hcen.trans hc.symm) hfar _ (Finset.mem_image_of_mem _ hk)⟩⟩
  -- one event of the prefix
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (E i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (E i) := by
    intro u h1 h2 i h
    by_cases hL : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hT r u i hL.2 hL.1
      have hDseg := (F1 u h1 h2 i D hD).1
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r u i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant
  have hinvk : ∀ k, start + k ≤ t + 1 → ∀ i,
      r.posAt (start + k) i ∈ segment ℝ (r.posAt start i) (E i) ∧
        icvPend r (start + k) i ∈ segment ℝ (r.posAt (start + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [Nat.add_zero, (icv_frozen_iff r start).1 hF i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) (by omega) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  have hinv : ∀ u, start ≤ u → u ≤ t + 1 → ∀ i,
      r.posAt u i ∈ segment ℝ (r.posAt start i) (E i) ∧
        icvPend r u i ∈ segment ℝ (r.posAt u i) (E i) := by
    intro u h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact hinvk k h2
  have hmonok : ∀ k, ∀ u, start ≤ u → u + k = t + 1 → ∀ i,
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt u i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro u _ huk i
      rw [Nat.add_zero] at huk
      subst huk
      exact left_mem_segment ℝ _ _
    | succ k ih =>
      intro u h1 huk i
      have hnext := ih (u + 1) (by omega) (by omega) i
      have hst' := (hstep u h1 (by omega) i (hinv u h1 (by omega) i).2).1
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp hst').trans_right (mem_segment_iff_wbtw.mp hnext))
  have hmono : ∀ u, start ≤ u → u ≤ t + 1 → ∀ i,
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt u i) (E i) := fun u h1 _ =>
    hmonok (t + 1 - u) u h1 (by omega)
  -- the robots outside the move stay put
  have hnm : ∀ i ∉ movers, ∀ u, start ≤ u → u ≤ t + 1 →
      r.posAt u i = r.posAt start i ∧ icvPend r u i = r.posAt start i := by
    intro i hi u h1 h2
    obtain ⟨hp1, hp2⟩ := hinv u h1 h2 i
    rw [hEn i hi, segment_same, Set.mem_singleton_iff] at hp1
    rw [hEn i hi, hp1, segment_same, Set.mem_singleton_iff] at hp2
    exact ⟨hp1, hp2⟩
  -- level coordinates of the movers
  have hrep : ∀ u, start ≤ u → u ≤ t + 1 → ∀ j ∈ movers, ∃ L L' : ℝ,
      r.posAt u j = icvRay c (r.posAt start j) L ∧
      icvPend r u j = icvRay c (r.posAt start j) L' ∧ 0 ≤ L ∧ 0 ≤ L' ∧
      sg * dist (r.posAt start j) c ≤ sg * L ∧ sg * L ≤ sg * L' ∧ sg * L' ≤ sg * R' := by
    intro u h1 h2 j hj
    obtain ⟨hp1, hp2⟩ := hinv u h1 h2 j
    obtain ⟨L, hL, hL0, hL1, hL2⟩ := icv_seg_H hsgpm (icv_ray_self (ha j)).symm (hEip j hj)
      dist_nonneg hR'pos.le (hsgR j) hp1
    obtain ⟨L', hL', hL'0, hL'1, hL'2⟩ :=
      icv_seg_H hsgpm hL (hEip j hj) hL0 hR'pos.le hL2 hp2
    exact ⟨L, L', hL, hL', hL0, hL'0, hL1, hL'1, hL'2⟩
  have hprep : ∀ j ∈ movers, r.posAt (t + 1) j =
      icvRay c (r.posAt start j) (dist (r.posAt (t + 1) j) c) ∧
      sg * dist (r.posAt (t + 1) j) c ≤ sg * R' := by
    intro j hj
    obtain ⟨L, L', hL, -, hL0, -, -, hLL', hL'2⟩ := hrep (t + 1) (by omega) le_rfl j hj
    have hd : dist (r.posAt (t + 1) j) c = L := by
      rw [hL]; exact icv_ray_dist_c (ha j) hL0
    rw [hd]
    exact ⟨hL, hLL'.trans hL'2⟩
  have hC : ∀ u, start ≤ u → u ≤ t + 1 → ∀ j ∈ movers,
      sg * dist (r.posAt u j) c ≤ sg * dist (r.posAt (t + 1) j) c ∧
      (r.posAt u j ≠ r.posAt (t + 1) j →
        sg * dist (r.posAt u j) c < sg * dist (r.posAt (t + 1) j) c) := by
    intro u h1 h2 j hj
    obtain ⟨L, L', hL, -, hL0, -, -, hLL', hL'2⟩ := hrep u h1 h2 j hj
    obtain ⟨Lp, hLp, hLp0, hLp1, -⟩ := icv_seg_H hsgpm hL (hEip j hj) hL0 hR'pos.le
      (hLL'.trans hL'2) (hmono u h1 h2 j)
    rw [hLp, hL, icv_ray_dist_c (ha j) hL0, icv_ray_dist_c (ha j) hLp0]
    exact ⟨hLp1, fun hne => icv_lt hsgpm hLp1 (fun h => hne (by rw [h]))⟩
  -- a nontrivial command stops at the first candidate ahead
  have hcand : ∀ u, start ≤ u → u ≤ t → ∀ j ∈ movers, ∀ D,
      D ∈ cautiousDest (cfgAt r u) (movers.image (r.posAt u)) (Cr (cfgAt r u)) dir
        (r.posAt u j) → D ≠ r.posAt u j →
      icvEndpoint (cfgAt r u) dir (r.posAt u j) = E j → ∀ Lw : ℝ,
      sg * dist (r.posAt u j) c < sg * Lw → sg * Lw ≤ sg * R' → 0 ≤ Lw →
      icvRay c (r.posAt start j) Lw ∈
        pathCritical (cfgAt r u) (Cr (cfgAt r u)) (E j) (r.posAt u j) →
      ∃ LD, D = icvRay c (r.posAt start j) LD ∧ 0 ≤ LD ∧
        sg * dist (r.posAt u j) c ≤ sg * LD ∧ sg * LD ≤ sg * Lw := by
    intro u h1 h2 j hj D hD hDx hEu Lw hxw hwR _ hwpc
    obtain ⟨L, L', hL, -, hL0, -, -, hLL', hL'2⟩ := hrep u h1 (by omega) j hj
    have hxc : dist (r.posAt u j) c = L := by rw [hL]; exact icv_ray_dist_c (ha j) hL0
    have hDseg := (icv_dest_segment_spec hD).1
    rw [hEu] at hDseg
    obtain ⟨LD, hLD, hLD0, hLD1, hLD2⟩ :=
      icv_seg_H hsgpm hL (hEip j hj) hL0 hR'pos.le (hLL'.trans hL'2) hDseg
    rw [hxc] at hxw
    have hmin := icv_min hD hDx (w := icvRay c (r.posAt start j) Lw)
      (by rw [hEu]; exact hwpc)
      (by
        rw [hEu, hEip j hj, hL, icv_ray_dist (ha j), icv_ray_dist (ha j)]
        exact icv_num2 hsgpm hxw hwR)
    rw [hL, hLD, icv_ray_dist (ha j), icv_ray_dist (ha j)] at hmin
    rw [hxc]
    exact ⟨LD, hLD, hLD0, hLD1, icv_num1 hsgpm hxw hwR hLD1 hLD2 hmin⟩
  -- Lemma 5.1.3: a robot that ends strictly ahead of another one never moved
  have hbar : ∀ i0 ∈ movers, ∀ j ∈ movers,
      sg * dist (r.posAt (t + 1) i0) c < sg * dist (r.posAt (t + 1) j) c →
      r.posAt start j = r.posAt (t + 1) j := by
    intro i0 hi0 j hj hlt
    by_contra hne
    obtain ⟨l0, hl0⟩ : ∃ l, l = dist (r.posAt (t + 1) i0) c := ⟨_, rfl⟩
    obtain ⟨lj, hlj⟩ : ∃ l, l = dist (r.posAt (t + 1) j) c := ⟨_, rfl⟩
    have hstartlt : sg * dist (r.posAt start j) c < sg * lj := by
      rw [hlj]; exact (hC start le_rfl (by omega) j hj).2 hne
    rw [← hl0, ← hlj] at hlt
    have hl0nn : 0 ≤ l0 := by rw [hl0]; exact dist_nonneg
    have hljnn : 0 ≤ lj := by rw [hlj]; exact dist_nonneg
    obtain ⟨hpj, hpjR⟩ := hprep j hj
    obtain ⟨-, hp0R⟩ := hprep i0 hi0
    rw [← hlj] at hpj hpjR
    rw [← hl0] at hp0R
    obtain ⟨β, hβ⟩ : ∃ b : ℝ, b = max (sg * dist (r.posAt start j) c) (sg * ((l0 + lj) / 2)) :=
      ⟨_, rfl⟩
    have hmid : sg * ((l0 + lj) / 2) = (sg * l0 + sg * lj) / 2 := by ring
    have hβlt : β < sg * lj := by
      rw [hβ]; exact max_lt hstartlt (by rw [hmid]; linarith)
    have hβ1 : sg * dist (r.posAt start j) c ≤ β := by rw [hβ]; exact le_max_left _ _
    have hβ2 : sg * ((l0 + lj) / 2) ≤ β := by rw [hβ]; exact le_max_right _ _
    have hinvβ : ∀ k, start + k ≤ t + 1 → sg * dist (r.posAt (start + k) j) c ≤ β ∧
        sg * dist (icvPend r (start + k) j) c ≤ β := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.add_zero, (icv_frozen_iff r start).1 hF j]
        exact ⟨hβ1, hβ1⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have h1 : start ≤ start + k := Nat.le_add_right _ _
        have h2 : start + k ≤ t := by omega
        obtain ⟨L, L', hL, hL', hL0, hL'0, hL1, hLL', hL'2⟩ :=
          hrep (start + k) h1 (by omega) j hj
        have hxc : dist (r.posAt (start + k) j) c = L := by
          rw [hL]; exact icv_ray_dist_c (ha j) hL0
        have hpc : dist (icvPend r (start + k) j) c = L' := by
          rw [hL']; exact icv_ray_dist_c (ha j) hL'0
        rw [hxc] at ih1
        rw [hpc] at ih2
        show sg * dist (r.posAt (start + k + 1) j) c ≤ β ∧
          sg * dist (icvPend r (start + k + 1) j) c ≤ β
        by_cases hLk : r.ev (start + k) = .look j ∧ (r.state (start + k)).phase j = .idle
        · obtain ⟨hx, D, hD, hpend⟩ := icv_look hT r (start + k) j hLk.2 hLk.1
          rw [hx, hxc]
          refine ⟨ih1, ?_⟩
          obtain ⟨-, hDsel⟩ := F1 (start + k) h1 h2 j D hD
          by_cases hDx : D = r.posAt (start + k) j
          · rw [hDx, segment_same, Set.mem_singleton_iff] at hpend
            rw [hpend, hxc]
            exact ih1
          obtain ⟨-, hEu, hDc, hfar⟩ := hDsel hDx
          have hfi0 := hfar i0 hi0
          have hi0le := (hC (start + k) h1 (by omega) i0 hi0).1
          rw [hxc] at hfi0
          rw [← hl0] at hi0le
          have hLpos : 0 < L :=
            icv_pos hsgpm (dist_pos.mpr (ha j)) hR'pos hL1 (hLL'.trans hL'2)
          have hq1 : r.posAt (t + 1) i0 ∈ Cr (cfgAt r (start + k)) := hcov _ h1 h2 (hmemc _ _)
          have hq2 : r.posAt (t + 1) j ∈ Cr (cfgAt r (start + k)) := hcov _ h1 h2 (hmemc _ _)
          have hcu' := hcu (start + k) h1 h2
          have hm : icvRay c (r.posAt start j) ((l0 + lj) / 2) ∈
              pathCritical (cfgAt r (start + k)) (Cr (cfgAt r (start + k))) (E j)
                (r.posAt (start + k) j) :=
            icv_pc_mid hq1 hq2
              (by
                rw [hcu', ← hl0, hL, icv_ray_tr (ha j) hLpos]
                exact icv_ray_onRay hLpos hl0nn)
              (by
                rw [hcu', hL, hpj]
                exact icv_ray_onRay hLpos hljnn)
              (by rw [hcu', ← hl0, hL, icv_ray_tr (ha j) hLpos, hpj, icv_ray_mid])
          obtain ⟨LD, hLD, hLD0, hLD1, hLD2⟩ := hcand (start + k) h1 h2 j hj D hDc hDx hEu
            ((l0 + lj) / 2) (by rw [hxc, hmid]; linarith) (by rw [hmid]; linarith)
            (by linarith) hm
          rw [hxc] at hLD1
          obtain ⟨Lp, hLp, hLp0, -, hLp2⟩ := icv_seg_H hsgpm hL hLD hL0 hLD0 hLD1 hpend
          rw [hLp, icv_ray_dist_c (ha j) hLp0]
          linarith
        · obtain ⟨hpe, hpos⟩ := icv_other r (start + k) j hLk
          rw [hpe, hpc]
          refine ⟨?_, ih2⟩
          obtain ⟨Lq, hLq, hLq0, -, hLq2⟩ := icv_seg_H hsgpm hL hL' hL0 hL'0 hLL' hpos
          rw [hLq, icv_ray_dist_c (ha j) hLq0]
          exact hLq2.trans ih2
    have hend := (hinvβ (t + 1 - start) (by omega)).1
    rw [show start + (t + 1 - start) = t + 1 by omega, ← hlj] at hend
    linarith
  -- Cor. 5.1.5: no pending move overshoots the final point
  have hfinal : ∀ k, start + k ≤ t + 1 → ∀ j ∈ movers,
      sg * dist (icvPend r (start + k) j) c ≤ sg * dist (r.posAt (t + 1) j) c := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      rw [Nat.add_zero, (icv_frozen_iff r start).1 hF j]
      exact (hC start le_rfl (by omega) j hj).1
    | succ k ih =>
      intro hk j hj
      have h1 : start ≤ start + k := Nat.le_add_right _ _
      have h2 : start + k ≤ t := by omega
      show sg * dist (icvPend r (start + k + 1) j) c ≤ _
      by_cases hLk : r.ev (start + k) = .look j ∧ (r.state (start + k)).phase j = .idle
      · obtain ⟨-, D, hD, hpend⟩ := icv_look hT r (start + k) j hLk.2 hLk.1
        obtain ⟨-, hDsel⟩ := F1 (start + k) h1 h2 j D hD
        obtain ⟨L, L', hL, -, hL0, -, hL1, hLL', hL'2⟩ := hrep (start + k) h1 (by omega) j hj
        have hxc : dist (r.posAt (start + k) j) c = L := by
          rw [hL]; exact icv_ray_dist_c (ha j) hL0
        by_cases hDx : D = r.posAt (start + k) j
        · rw [hDx, segment_same, Set.mem_singleton_iff] at hpend
          rw [hpend]
          exact (hC (start + k) h1 (by omega) j hj).1
        obtain ⟨-, hEu, hDc, hfar⟩ := hDsel hDx
        by_cases hxp : r.posAt (start + k) j = r.posAt (t + 1) j
        · exfalso
          obtain ⟨m, hm⟩ : ∃ m, r.posAt (start + k) m ≠ r.posAt (t + 1) m := by
            by_contra hall
            push_neg at hall
            exact hnew (start + k) h1 h2 (by unfold cfgAt; rw [funext hall])
          have hmM : m ∈ movers := by
            by_contra hmM
            exact hm ((hnm m hmM (start + k) h1 (by omega)).1.trans
              (hnm m hmM (t + 1) (by omega) le_rfl).1.symm)
          have hfm := hfar m hmM
          rw [hxp] at hfm
          have hlt := (hC (start + k) h1 (by omega) m hmM).2 hm
          have hbm := hbar j hj m hmM (lt_of_le_of_lt hfm hlt)
          have w1 : Wbtw ℝ (r.posAt (t + 1) m) (r.posAt (start + k) m) (E m) := by
            rw [← hbm]; exact mem_segment_iff_wbtw.mp (hinv (start + k) h1 (by omega) m).1
          have w2 : Wbtw ℝ (r.posAt (start + k) m) (r.posAt (t + 1) m) (E m) :=
            mem_segment_iff_wbtw.mp (hmono (start + k) h1 (by omega) m)
          exact hm (w1.swap_left_iff.mp w2).symm
        · have hlt := (hC (start + k) h1 (by omega) j hj).2 hxp
          obtain ⟨hpj, hpjR⟩ := hprep j hj
          have hLpos : 0 < L :=
            icv_pos hsgpm (dist_pos.mpr (ha j)) hR'pos hL1 (hLL'.trans hL'2)
          have hcu' := hcu (start + k) h1 h2
          have hq2 : r.posAt (t + 1) j ∈ Cr (cfgAt r (start + k)) := hcov _ h1 h2 (hmemc _ _)
          have hwpc : icvRay c (r.posAt start j) (dist (r.posAt (t + 1) j) c) ∈
              pathCritical (cfgAt r (start + k)) (Cr (cfgAt r (start + k))) (E j)
                (r.posAt (start + k) j) := by
            rw [← hpj]
            exact icv_pc_ray hq2 (by rw [hcu', hL, hpj]; exact icv_ray_onRay hLpos dist_nonneg)
          obtain ⟨LD, hLD, hLD0, hLD1, hLD2⟩ := hcand (start + k) h1 h2 j hj D hDc hDx hEu
            _ hlt hpjR dist_nonneg hwpc
          rw [hxc] at hLD1
          obtain ⟨Lp, hLp, hLp0, -, hLp2⟩ := icv_seg_H hsgpm hL hLD hL0 hLD0 hLD1 hpend
          rw [hLp, icv_ray_dist_c (ha j) hLp0]
          exact hLp2.trans hLD2
      · obtain ⟨hpe, -⟩ := icv_other r (start + k) j hLk
        rw [hpe]
        exact ih (by omega) j hj
  -- every pending move ends where its robot stands
  rw [icv_frozen_iff]
  intro i
  by_cases hi : i ∈ movers
  · obtain ⟨L, L', hL, hL', hL0, hL'0, -, hLL', -⟩ := hrep (t + 1) (by omega) le_rfl i hi
    have hf := hfinal (t + 1 - start) (by omega) i hi
    rw [show start + (t + 1 - start) = t + 1 by omega, hL', hL, icv_ray_dist_c (ha i) hL'0,
      icv_ray_dist_c (ha i) hL0] at hf
    rw [hL', hL, icv_cancel hsgpm (le_antisymm hf hLL')]
  · exact (hnm i hi (t + 1) (by omega) le_rfl).2.trans
      (hnm i hi (t + 1) (by omega) le_rfl).1.symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
