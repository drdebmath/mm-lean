module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Polygons
public import MobilityMatters.Survey.EvacuationRows.UnitSpeed
public import MobilityMatters.Survey.Evacuation.Models.TriangleManyF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleManyF2f

@[expose] public section

/-!
# The split algorithms of the square and the triangle, for every team `k ≥ 2`

The three upper bounds of the survey for `k` robots that start at the centroid of a polygon
and split its boundary into `k` pieces of length `P/k` (`P` the perimeter):

| row | variant | bound | source |
|---|---|---|---|
| `obligation_Czyzowicz2015Wireless_square_many_wireless_0` | `square-many-wireless` | `3√2/2 + 4/k` | [Czyzowicz2015Wireless] Theorem 9 |
| `obligation_Czyzowicz2015Wireless_triangle_many_wireless_0` | `triangle-many-wireless` | `1 + √3/3 + 3/k` | [Czyzowicz2015Wireless] Theorem 5 |
| `obligation_Chuangpishit2020Triangles_triangle_many_f2f_0` | `triangle-many-f2f` | `√3 + 3/k` | [Chuangpishit2020Triangles] Observation 3.2 |

**The pieces.**  Robot `i` of `k` walks from the centroid `c` to the point `bd θᵢ` of the
boundary, `θᵢ = i·P/k` (the boundary walked at unit speed from a vertex, `bd`), waits there
until the time `ρ` (the largest distance from `c` to a point of the polygon), and then
walks the boundary from `θᵢ` on (`SplitData.base`).  The pieces `[θᵢ, θᵢ + P/k]` cover
`[0, P]` (`exists_piece`), so every point of the boundary is reached by the time
`ρ + P/k` (`SplitData.firstHit_le`).

**Wireless** ([Czyzowicz2015Wireless] Theorems 5 and 9; `SplitData.wireless`).  At the
**first** time `F` some robot is at the exit (`SplitData.firstHit`, the infimum of the hit
times, attained: `SplitData.firstHit_spec`) it broadcasts, and every robot walks straight
from where it is to the exit.  A robot arrives by `F + δ ≤ ρ + P/k + δ`, `δ` the diameter:
`√2/2 + 4/k + √2 = 3√2/2 + 4/k` in the square, `√3/3 + 3/k + 1` in the triangle.  It is
the papers' own argument ("all robots are at most distance `√2` from the exit at that
time").

**Face-to-face** ([Chuangpishit2020Triangles] Section 3.2.1, the *Equal-Travel* strategy;
`SplitData.faceToFace`).  Every robot explores its piece until the time `ρ + P/k`, walks
back to the centroid (it is within `ρ` of it), and waits there; at the time
`M = 2ρ + P/k` the whole team is at the centroid, the finder tells the others, and they all
walk to the exit, arriving by `M + ρ = 3ρ + 3/k = √3 + 3/k`.  (The paper equalises the
lengths of the trajectories to get *less than* `√3 + 3/k`; the pieces of equal length used
here meet the bound `√3 + 3/k` of the observation, which is what the row states.)

**What the model asks** (`Assemble/Search.lean`).  The cost of an algorithm is its
deadline `T` (`assemble.cost` is the expectation of the constant `T`), and `Solves` asks
every robot to be at an exit by `T`; so the evacuation time is the measure, and the three
theorems give the strategy with `T` equal to the survey's bound.  The causality condition
`CommOk` is met honestly: before the broadcast (wireless) or the meeting (face-to-face)
the motion does not depend on the exit; after it, the robot that found the exit is the
news, and with face-to-face communication the meeting at the centroid is the channel
(`FaceToFace`).  The witnesses are admitted on the instances of their own team, which
exist (`admitted_world_exists`).

With the lower bounds of `Polygons.lean` (`3√2/2`, `1 + √3/3`, any team) the wireless rows
give the gaps `4/k` and `3/k`; the survey records no `optimal_*` row with a value for these
variants (only `optimal_time_triangle_many_wireless`, the lower half), so no tightness row
is added.
-/

namespace MobilityMatters.Survey.EvacuationRows.Split

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polyline
open MobilityMatters.Survey.EvacuationRows.Polygons

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The pieces of the boundary cover it -/

/-- The pieces `[i·P/k, i·P/k + P/k]`, `i < k`, cover `[0, P]`. -/
theorem exists_piece {k : ℕ} (hk : 0 < k) {P σ : ℝ} (hP : 0 < P) (h0 : 0 ≤ σ) (h1 : σ ≤ P) :
    ∃ i : Fin k, (i : ℝ) * P / k ≤ σ ∧ σ ≤ (i : ℝ) * P / k + P / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set n := ⌊σ * k / P⌋₊ with hn
  have hq : 0 ≤ σ * k / P := by positivity
  have hfl : (n : ℝ) ≤ σ * k / P := Nat.floor_le hq
  have hlt : σ * k / P < n + 1 := Nat.lt_floor_add_one _
  have e1 : (n : ℝ) * P ≤ σ * k := (le_div_iff₀ hP).mp hfl
  have e2 : σ * k < (n + 1) * P := (div_lt_iff₀ hP).mp hlt
  by_cases hnk : n < k
  · refine ⟨⟨n, hnk⟩, ?_, ?_⟩
    · show (n : ℝ) * P / k ≤ σ
      rw [div_le_iff₀ hkR]
      linarith
    · show σ ≤ (n : ℝ) * P / k + P / k
      rw [← add_div, le_div_iff₀ hkR]
      linarith
  · push Not at hnk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hnk
    have hσ : σ = P := by
      have : (k : ℝ) * P ≤ σ * k := by nlinarith
      have : P ≤ σ := by nlinarith
      linarith
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · show ((k - 1 : ℕ) : ℝ) * P / k ≤ σ
      rw [hk1, hσ, div_le_iff₀ hkR]
      nlinarith
    · show σ ≤ ((k - 1 : ℕ) : ℝ) * P / k + P / k
      rw [hk1, hσ, ← add_div, le_div_iff₀ hkR]
      nlinarith

/-! ## The data of a polygon -/

/-- The data of the split algorithms: a convex domain `D`, the start `c` in it, every point
of `D` within `ρ` of `c` and within `δ` of every other, and the boundary walked at unit
speed from a vertex (`bd`), of length `P`. -/
structure SplitData where
  D : Set E
  c : E
  bd : ℝ → E
  P : ℝ
  ρ : ℝ
  δ : ℝ
  convex : Convex ℝ D
  c_mem : c ∈ D
  radius : ∀ p ∈ D, dist c p ≤ ρ
  diam : ∀ p ∈ D, ∀ q ∈ D, dist p q ≤ δ
  bd_lip : ∀ s t, s ≤ t → dist (bd s) (bd t) ≤ t - s
  bd_mem : ∀ t, bd t ∈ D
  P_pos : 0 < P

namespace SplitData

variable (S : SplitData)

/-- The radius `ρ` is nonnegative: it bounds the distance from the start `c` (a point of `D`) to itself. -/
theorem ρ_nonneg : 0 ≤ S.ρ := dist_nonneg.trans (S.radius _ S.c_mem)

/-- The point of the boundary robot `i` of `k` starts its piece from. -/
noncomputable def offset (k : ℕ) (i : Fin k) : ℝ := (i : ℝ) * S.P / k

/-- The **exploration** of robot `i` of `k`: straight to `bd θᵢ`, a wait until the time
`ρ`, then along the boundary from `θᵢ`.  It does not depend on the exit. -/
noncomputable def base (k : ℕ) (i : Fin k) : ℝ → E :=
  glue S.ρ (go S.c (S.bd (S.offset k i))) (fun s => S.bd (S.offset k i + s))

/-- The two pieces of `base` agree at the junction time `ρ`: the boundary walk from `θᵢ` at time `0` is the point `bd θᵢ` that the straight walk from `c` has reached at time `ρ`. -/
theorem base_join (k : ℕ) (i : Fin k) :
    (fun s => S.bd (S.offset k i + s)) 0 = go S.c (S.bd (S.offset k i)) S.ρ := by
  simp only [add_zero]
  exact (go_reach _ _ (S.radius _ (S.bd_mem _))).symm

/-- Every robot's exploration `base` starts at the centroid `c` at time `0`. -/
theorem base_zero (k : ℕ) (i : Fin k) : S.base k i 0 = S.c := by
  unfold base
  rw [glue_before _ _ S.ρ_nonneg, go_zero]

/-- The exploration `base` of robot `i` moves at speed at most `1` (`Lip1`): the straight walk and the boundary walk are 1-Lipschitz and they join at time `ρ`. -/
theorem base_lip (k : ℕ) (i : Fin k) : Lip1 (S.base k i) := by
  refine glue_lip S.ρ_nonneg (go_lip1 _ _) ?_ (S.base_join k i)
  intro s t _ hst
  have := S.bd_lip (S.offset k i + s) (S.offset k i + t) (by linarith)
  linarith

/-- The exploration `base` of robot `i` stays in the domain `D` at every time (convexity for the straight leg, `bd_mem` for the boundary leg). -/
theorem base_mem (k : ℕ) (i : Fin k) (t : ℝ) : S.base k i t ∈ S.D := by
  unfold base glue
  split_ifs
  · exact go_mem S.convex S.c_mem (S.bd_mem _) _
  · exact S.bd_mem _

/-- For `σ ≥ θᵢ` robot `i` is at the boundary point `bd σ` at time `ρ + (σ - θᵢ)`: after the wait it has walked `σ - θᵢ` along the boundary. -/
theorem base_hit (k : ℕ) (i : Fin k) {σ : ℝ} (h0 : S.offset k i ≤ σ) :
    S.base k i (S.ρ + (σ - S.offset k i)) = S.bd σ := by
  unfold base
  rw [glue_after (S.base_join k i) (by linarith)]
  congr 1
  ring

/-- Every point `bd σ`, `σ ∈ [0, P]`, is reached by some robot by the time `ρ + P/k`. -/
theorem covered {k : ℕ} (hk : 0 < k) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ S.P) :
    ∃ (i : Fin k) (t : ℝ), 0 ≤ t ∧ t ≤ S.ρ + S.P / k ∧ S.base k i t = S.bd σ := by
  obtain ⟨i, hi0, hi1⟩ := exists_piece hk S.P_pos h0 h1
  refine ⟨i, S.ρ + (σ - S.offset k i), ?_, ?_, S.base_hit k i hi0⟩
  · have := S.ρ_nonneg
    unfold offset
    linarith
  · unfold offset
    linarith

/-! ### The first discovery -/

/-- The times at which some robot is at the point `x`. -/
def hitSet (k : ℕ) (x : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, S.base k i t = x}

/-- The **first time** some robot is at `x` (the infimum of the hit times). -/
noncomputable def firstHit (k : ℕ) (x : E) : ℝ := sInf (S.hitSet k x)

/-- The first hit time of any point is nonnegative, since every hit time is. -/
theorem firstHit_nonneg (k : ℕ) (x : E) : 0 ≤ S.firstHit k x :=
  Real.sInf_nonneg (fun _ ht => ht.1)

/-- **The first discovery is a discovery**, and it is at most every hit time. -/
theorem firstHit_spec {k : ℕ} {x : E} (hne : (S.hitSet k x).Nonempty) :
    (∃ j, S.base k j (S.firstHit k x) = x) ∧ ∀ t ∈ S.hitSet k x, S.firstHit k x ≤ t := by
  classical
  have hsp : ∀ i, SpeedBounded 1 (S.base k i) := fun i => (S.base_lip k i).speedBounded
  choose! a ha0 hax hamin using
    fun i (h : ∃ t, 0 ≤ t ∧ S.base k i t = x) => hit_spec (hsp i) h
  obtain ⟨t₀, ht₀, j₀, hj₀⟩ := hne
  let A := Finset.univ.filter (fun i : Fin k => ∃ t, 0 ≤ t ∧ S.base k i t = x)
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, hj₀⟩⟩
  obtain ⟨i₀, hi₀A, hi₀min⟩ := A.exists_min_image a hA
  have hi₀ : ∃ t, 0 ≤ t ∧ S.base k i₀ t = x := (Finset.mem_filter.mp hi₀A).2
  have hleast : IsLeast (S.hitSet k x) (a i₀) := by
    refine ⟨⟨ha0 i₀ hi₀, i₀, hax i₀ hi₀⟩, ?_⟩
    rintro t ⟨ht0, i, hi⟩
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, hi⟩
    exact (hi₀min i hiA).trans (hamin i ⟨t, ht0, hi⟩ t ht0 hi)
  have hF : S.firstHit k x = a i₀ := hleast.csInf_eq
  refine ⟨⟨i₀, ?_⟩, fun t ht => ?_⟩
  · rw [hF]; exact hax i₀ hi₀
  · rw [hF]; exact hleast.2 ht

/-- For `σ ∈ [0, P]` the boundary point `bd σ` is hit by some robot (`hitSet` nonempty), and its first hit time is at most `ρ + P/k`. -/
theorem firstHit_le {k : ℕ} (hk : 0 < k) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ S.P) :
    (S.hitSet k (S.bd σ)).Nonempty ∧ S.firstHit k (S.bd σ) ≤ S.ρ + S.P / k := by
  obtain ⟨i, t, ht0, ht1, hit⟩ := S.covered hk h0 h1
  have hmem : t ∈ S.hitSet k (S.bd σ) := ⟨ht0, i, hit⟩
  exact ⟨⟨t, hmem⟩, ((S.firstHit_spec ⟨t, hmem⟩).2 t hmem).trans ht1⟩

/-! ## The wireless split algorithm -/

/-- Robot `i` explores until the first discovery of `x`, then walks straight to `x`. -/
noncomputable def wRun (k : ℕ) (x : E) (i : Fin k) : ℝ → E :=
  glue (S.firstHit k x) (S.base k i) (go (S.base k i (S.firstHit k x)) x)

/-- **The wireless split algorithm** of `k` robots, with the deadline `T`. -/
noncomputable def wireless (k : ℕ) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => S.wRun k w.hidden i t
  T := T
  reports := fun w i t => if S.wRun k w.hidden i t = w.hidden then some w.hidden else none

/-- In the wireless algorithm every robot starts at the centroid `c`, whatever the exit `x`. -/
theorem wRun_zero (k : ℕ) (x : E) (i : Fin k) : S.wRun k x i 0 = S.c := by
  unfold wRun
  rw [glue_before _ _ (S.firstHit_nonneg k x), S.base_zero]

/-- The wireless run of robot `i` moves at speed at most `1`: exploration up to the first discovery, then a straight walk. -/
theorem wRun_lip (k : ℕ) (x : E) (i : Fin k) : Lip1 (S.wRun k x i) :=
  glue_lip (S.firstHit_nonneg k x) (S.base_lip k i) (go_lip1 _ _) (go_zero _ _)

/-- If the exit `x` lies in the domain `D`, the wireless run of robot `i` stays in `D` at every time `t ≥ 0` (convexity covers the final straight walk). -/
theorem wRun_mem (k : ℕ) {x : E} (hx : x ∈ S.D) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    S.wRun k x i t ∈ S.D :=
  glue_mem (fun t _ => S.base_mem k i t)
    (fun t _ => go_mem S.convex (S.base_mem k i _) hx t) t ht

/-- **Every robot reaches the exit by `ρ + P/k + δ`.** -/
theorem wRun_reach {k : ℕ} (hk : 0 < k) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ S.P) (i : Fin k) :
    ∃ t, 0 ≤ t ∧ t ≤ S.ρ + S.P / k + S.δ ∧ S.wRun k (S.bd σ) i t = S.bd σ := by
  obtain ⟨-, hF⟩ := S.firstHit_le hk h0 h1
  set F := S.firstHit k (S.bd σ)
  have hd : dist (S.base k i F) (S.bd σ) ≤ S.δ := S.diam _ (S.base_mem k i F) _ (S.bd_mem σ)
  refine ⟨F + dist (S.base k i F) (S.bd σ), ?_, ?_, glue_go_reach _ _ _⟩
  · have := S.firstHit_nonneg k (S.bd σ)
    positivity
  · linarith

/-- The instances a split algorithm is run on: they start at `c`, in the domain `D`, and
their exit is a point of the boundary walk. -/
def Fits (P : Parts) : Prop :=
  ∀ w, WellFormed P w → w.start = S.c ∧ w.domain = S.D ∧
    ∃ σ, 0 ≤ σ ∧ σ ≤ S.P ∧ S.bd σ = w.hidden

/-- **The wireless split algorithm is admissible**: it starts at the centroid, moves at
unit speed in the domain, ignores the random choices, and its robots change their motion
only after the first discovery of the exit, which is broadcast (`Wireless`). -/
theorem wireless_admissible {P : Parts} (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning) {k : ℕ}
    (hk : P.robots.ok k) (hk0 : 1 ≤ k) (T : ℝ) (hfit : S.Fits P)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (S.wireless k T) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    rw [(hfit w hw).1]
    exact S.wRun_zero k _ i
  · intro w _
    rw [hs]
    exact fun i => (S.wRun_lip k _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, hD, σ, -, -, hσ⟩ := hfit w hw
    rw [hD]
    exact S.wRun_mem k (hσ ▸ S.bd_mem σ) i t ht
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : S.wRun k w.hidden i s ≠ S.wRun k w'.hidden i s := hne
    -- the motion differs only after a first discovery, in one of the two runs
    have key : ∀ (v : SearchInstance), WellFormed P v → S.firstHit k v.hidden < s →
        ∃ j, 0 ≤ S.firstHit k v.hidden ∧ S.firstHit k v.hidden ≤ s ∧
          S.wRun k v.hidden j (S.firstHit k v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨-, -, σ, h0, h1, hσ⟩ := hfit v hv
      obtain ⟨hne, -⟩ := S.firstHit_le hk0 h0 h1
      rw [← hσ] at hlt ⊢
      obtain ⟨⟨j, hj⟩, -⟩ := S.firstHit_spec hne
      refine ⟨j, S.firstHit_nonneg k _, hlt.le, ?_⟩
      unfold wRun
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ S.firstHit k w.hidden
    · by_cases h2 : s ≤ S.firstHit k w'.hidden
      · exact absurd (by unfold wRun; rw [glue_before _ _ h1, glue_before _ _ h2]) hne'
      · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' (lt_of_not_ge h2)
        exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · obtain ⟨j, hF0, hFs, hj⟩ := key w hw (lt_of_not_ge h1)
      exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-! ## The face-to-face split algorithm (Equal-Travel) -/

/-- The end of the exploration, `ρ + P/k`. -/
noncomputable def endTime (k : ℕ) : ℝ := S.ρ + S.P / k

/-- The meeting at the centroid, `2ρ + P/k`. -/
noncomputable def meetTime (k : ℕ) : ℝ := S.endTime k + S.ρ

/-- The exploration, then back to the centroid, and a wait there. -/
noncomputable def fBase (k : ℕ) (i : Fin k) : ℝ → E :=
  glue (S.endTime k) (S.base k i) (go (S.base k i (S.endTime k)) S.c)

/-- Robot `i`: `fBase` until the meeting, then straight to the exit `x`. -/
noncomputable def fRun (k : ℕ) (x : E) (i : Fin k) : ℝ → E :=
  glue (S.meetTime k) (S.fBase k i) (go S.c x)

/-- **The face-to-face split algorithm** of `k` robots, with the deadline `T`. -/
noncomputable def faceToFace (k : ℕ) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => S.fRun k w.hidden i t
  T := T
  reports := fun w i t => if S.fRun k w.hidden i t = w.hidden then some w.hidden else none

/-- The end of the exploration, `ρ + P/k`, is nonnegative (`ρ ≥ 0`, `P > 0`). -/
theorem endTime_nonneg (k : ℕ) : 0 ≤ S.endTime k := by
  have := S.ρ_nonneg
  have := S.P_pos
  unfold endTime
  positivity

/-- The meeting time `2ρ + P/k` is nonnegative. -/
theorem meetTime_nonneg (k : ℕ) : 0 ≤ S.meetTime k := by
  have := S.ρ_nonneg
  have := S.endTime_nonneg k
  unfold meetTime
  linarith

/-- At the meeting time every robot is at the centroid. -/
theorem fBase_meet (k : ℕ) (i : Fin k) : S.fBase k i (S.meetTime k) = S.c := by
  unfold fBase meetTime
  rw [glue_after (go_zero _ _) S.ρ_nonneg]
  apply go_reach
  rw [dist_comm]
  exact S.radius _ (S.base_mem k i _)

/-- The exploration-then-return motion `fBase` of robot `i` moves at speed at most `1`. -/
theorem fBase_lip (k : ℕ) (i : Fin k) : Lip1 (S.fBase k i) :=
  glue_lip (S.endTime_nonneg k) (S.base_lip k i) (go_lip1 _ _) (go_zero _ _)

/-- The face-to-face run of robot `i` moves at speed at most `1`; the two legs join at the meeting time because every robot is at `c` then (`fBase_meet`). -/
theorem fRun_lip (k : ℕ) (x : E) (i : Fin k) : Lip1 (S.fRun k x i) :=
  glue_lip (S.meetTime_nonneg k) (S.fBase_lip k i) (go_lip1 _ _)
    ((go_zero _ _).trans (S.fBase_meet k i).symm)

/-- In the face-to-face algorithm every robot starts at the centroid `c`, whatever the exit `x`. -/
theorem fRun_zero (k : ℕ) (x : E) (i : Fin k) : S.fRun k x i 0 = S.c := by
  unfold fRun fBase
  rw [glue_before _ _ (S.meetTime_nonneg k), glue_before _ _ (S.endTime_nonneg k),
    S.base_zero]

/-- If the exit `x` lies in the domain `D`, the face-to-face run of robot `i` stays in `D` at every time `t ≥ 0`. -/
theorem fRun_mem (k : ℕ) {x : E} (hx : x ∈ S.D) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    S.fRun k x i t ∈ S.D := by
  refine glue_mem (fun t _ => ?_) (fun t _ => go_mem S.convex S.c_mem hx t) t ht
  unfold fBase glue
  split_ifs
  · exact S.base_mem k i _
  · exact go_mem S.convex (S.base_mem k i _) S.c_mem _

/-- Up to the meeting time the face-to-face run equals `fBase`, so it does not depend on the exit `x`. -/
theorem fRun_before (k : ℕ) (x : E) (i : Fin k) {s : ℝ} (hs : s ≤ S.meetTime k) :
    S.fRun k x i s = S.fBase k i s := glue_before _ _ hs

/-- **Every robot reaches the exit by `3ρ + P/k`.** -/
theorem fRun_reach (k : ℕ) (x : E) (hx : x ∈ S.D) (i : Fin k) :
    ∃ t, 0 ≤ t ∧ t ≤ S.meetTime k + S.ρ ∧ S.fRun k x i t = x := by
  refine ⟨S.meetTime k + dist S.c x, ?_, ?_, ?_⟩
  · have := S.meetTime_nonneg k
    positivity
  · linarith [S.radius x hx]
  · unfold fRun
    rw [glue_after ((go_zero _ _).trans (S.fBase_meet k i).symm) dist_nonneg]
    exact go_reach _ _ le_rfl

/-- The finder of `bd σ` finds it before the meeting. -/
theorem fRun_found {k : ℕ} (hk : 0 < k) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ S.P) (x : E) :
    ∃ (j : Fin k) (t : ℝ), 0 ≤ t ∧ t ≤ S.meetTime k ∧ S.fRun k x j t = S.bd σ := by
  obtain ⟨j, t, ht0, ht1, hit⟩ := S.covered hk h0 h1
  have hm : t ≤ S.meetTime k := by
    have := S.ρ_nonneg
    unfold meetTime endTime
    linarith
  refine ⟨j, t, ht0, hm, ?_⟩
  rw [S.fRun_before k x j hm]
  unfold fBase
  rw [glue_before _ _ (show t ≤ S.endTime k from ht1)]
  exact hit

/-- **The face-to-face split algorithm is admissible**: before the meeting at the centroid
the motion does not depend on the exit; after it, the finder has met every robot there
(`FaceToFace`). -/
theorem faceToFace_admissible {P : Parts} (hc : P.communication = Model.Communication.F2f.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning) {k : ℕ}
    (hk : P.robots.ok k) (hk0 : 1 ≤ k) (T : ℝ) (hfit : S.Fits P)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (S.faceToFace k T) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    rw [(hfit w hw).1]
    exact S.fRun_zero k _ i
  · intro w _
    rw [hs]
    exact fun i => (S.fRun_lip k _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, hD, σ, -, -, hσ⟩ := hfit w hw
    rw [hD]
    exact S.fRun_mem k (hσ ▸ S.bd_mem σ) i t ht
  · intro w w' hw _
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : S.fRun k w.hidden i s ≠ S.fRun k w'.hidden i s := hne
    have hlt : S.meetTime k < s := by
      by_contra hle
      push Not at hle
      exact hne' (by rw [S.fRun_before k _ i hle, S.fRun_before k _ i hle])
    obtain ⟨-, -, σ, h0, h1, hσ⟩ := hfit w hw
    obtain ⟨j, t, ht0, htm, hj⟩ := S.fRun_found hk0 h0 h1 w.hidden
    refine ⟨j, S.meetTime k, S.meetTime_nonneg k, hlt.le, Or.inl ⟨?_, t, ht0, htm, ?_⟩⟩
    · show FaceToFace (fun i t => S.fRun k w.hidden i t) j i (S.meetTime k) s
      refine Or.inr ⟨S.meetTime k, le_rfl, hlt.le, ?_⟩
      show S.fRun k w.hidden j (S.meetTime k) = S.fRun k w.hidden i (S.meetTime k)
      rw [S.fRun_before k _ j le_rfl, S.fRun_before k _ i le_rfl]
      exact (S.fBase_meet k j).trans (S.fBase_meet k i).symm
    · show S.fRun k w.hidden j t = w.hidden
      rw [hj, hσ]
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

end SplitData

/-! ## The square -/

/-- The boundary of the square, walked from the corner `(0,0)`. -/
def sqTour : List (E × ℝ) := [(sq1, 1), (sq2, 1), (sq3, 1), (sq0, 1)]

/-- The square tour is legal from the corner `sq0`: each of its four legs of duration `1` joins corners at distance at most `1`, so it is walked at speed at most `1`. -/
theorem sqTour_legal : Legal sq0 sqTour :=
  ⟨one_pos, dist_sq01.le, one_pos, dist_sq12.le, one_pos, dist_sq23.le, one_pos, dist_sq30.le,
    trivial⟩

/-- The corner `sq0 = (0,0)` lies in the unit square. -/
theorem sq0_mem : sq0 ∈ unitSquare := sq_mem_corner 0 0 (Or.inl rfl) (Or.inl rfl)

/-- Every vertex of the square tour lies in the unit square. -/
theorem sqTour_mem : ∀ x ∈ sqTour, x.1 ∈ unitSquare := by
  intro x hx
  simp only [sqTour, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact sq_mem_corner 1 0 (Or.inr rfl) (Or.inl rfl)
  · exact sq_mem_corner 1 1 (Or.inr rfl) (Or.inr rfl)
  · exact sq_mem_corner 0 1 (Or.inl rfl) (Or.inr rfl)
  · exact sq0_mem

/-- Every point of the square is within `√2/2` of its centre. -/
theorem sq_radius : ∀ p ∈ unitSquare, dist squareCentroid p ≤ Real.sqrt 2 / 2 := by
  intro p hp
  have h0 := hp 0
  have h1 := hp 1
  rw [pt_eta p, squareCentroid, dist_pt]
  calc Real.sqrt ((1 / 2 - p 0) ^ 2 + (1 / 2 - p 1) ^ 2)
      ≤ Real.sqrt ((Real.sqrt 2 / 2) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sqrt2_sq, mul_nonneg h0.1 (sub_nonneg.mpr h0.2),
          mul_nonneg h1.1 (sub_nonneg.mpr h1.2)]
    _ = Real.sqrt 2 / 2 := Real.sqrt_sq (by positivity)

/-- The diameter of the square is `√2`. -/
theorem sq_diam : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, dist p q ≤ Real.sqrt 2 := by
  intro p hp q hq
  have a0 := hp 0
  have a1 := hp 1
  have b0 := hq 0
  have b1 := hq 1
  rw [pt_eta p, pt_eta q, dist_pt]
  apply Real.sqrt_le_sqrt
  have e0 : (p 0 - q 0) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ p 0 - q 0 + 1 by linarith [a0.1, b0.2])
      (show 0 ≤ 1 - (p 0 - q 0) by linarith [a0.2, b0.1])]
  have e1 : (p 1 - q 1) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ p 1 - q 1 + 1 by linarith [a1.1, b1.2])
      (show 0 ≤ 1 - (p 1 - q 1) by linarith [a1.2, b1.1])]
  linarith

/-- A square exit lies on one of the four sides `[sq0,sq1]`, `[sq1,sq2]`, `[sq2,sq3]`, `[sq3,sq0]`. -/
theorem sq_segments {x : E} (hx : SquareExit x) :
    x ∈ segment ℝ sq0 sq1 ∨ x ∈ segment ℝ sq1 sq2 ∨ x ∈ segment ℝ sq2 sq3 ∨
      x ∈ segment ℝ sq3 sq0 := by
  obtain ⟨hxs, i, hi⟩ := hx
  have h0 := hxs 0
  have h1 := hxs 1
  simp only [segment_eq_image_lineMap]
  have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi01 with rfl | rfl <;> rcases hi with hi | hi
  · right; right; right
    refine ⟨1 - x 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
    rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq3, sq0, hi]
  · right; left
    refine ⟨x 1, ⟨h1.1, h1.2⟩, ?_⟩
    rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq1, sq2, hi]
  · left
    refine ⟨x 0, ⟨h0.1, h0.2⟩, ?_⟩
    rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq0, sq1, hi]
  · right; right; left
    refine ⟨1 - x 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, ?_⟩
    rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq2, sq3, hi]

/-- The walk of the boundary of the square passes every exit by the time `4`. -/
theorem sq_cover {x : E} (hx : SquareExit x) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 4 ∧ poly sq0 sqTour σ = x := by
  have hl1 := sqTour_legal.2.2
  have hl2 := hl1.2.2
  have hl3 := hl2.2.2
  rcases sq_segments hx with h | h | h | h
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq2, 1), (sq3, 1), (sq0, 1)])
      one_pos h
    exact ⟨t, ht0, by linarith, hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq3, 1), (sq0, 1)]) one_pos h
    exact ⟨1 + t, by linarith, by linarith, poly_hits_tail one_pos hl1 ht0 hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq0, 1)]) one_pos h
    exact ⟨1 + (1 + t), by linarith, by linarith,
      poly_hits_tail one_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 ht0 hp)⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := []) one_pos h
    exact ⟨1 + (1 + (1 + t)), by linarith, by linarith,
      poly_hits_tail one_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 (by linarith)
        (poly_hits_tail one_pos hl3 ht0 hp))⟩

/-- The data of the unit square seen from its centre: `ρ = √2/2`, `δ = √2`, `P = 4`. -/
noncomputable def sqData : SplitData where
  D := unitSquare
  c := squareCentroid
  bd := poly sq0 sqTour
  P := 4
  ρ := Real.sqrt 2 / 2
  δ := Real.sqrt 2
  convex := convex_unitSquare
  c_mem := squareCentroid_mem_unitSquare
  radius := sq_radius
  diam := sq_diam
  bd_lip := poly_speed sq0 sqTour sqTour_legal
  bd_mem := poly_mem convex_unitSquare sq0 sqTour sq0_mem sqTour_mem
  P_pos := by norm_num

/-- For a parts record whose domain is the square, `sqData` fits `P`: every well-formed instance starts at the centroid, lies in the unit square, and has its exit on the boundary walk. -/
theorem sq_fits {P : Parts} (hd : P.domain = Family.Domain.Square.meaning) : sqData.Fits P := by
  intro w hw
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, -, hs⟩ := hdom
  obtain ⟨σ, h0, h1, hσ⟩ := sq_cover hex
  exact ⟨hs, hD, σ, h0, h1, hσ⟩

/-! ## The triangle -/

/-- The boundary of the triangle, walked from the vertex `A`. -/
noncomputable def triTour : List (E × ℝ) := [(triangleB, 1), (triangleC, 1), (triangleA, 1)]

/-- The triangle tour is legal from the vertex `A`: each of its three legs of duration `1` joins vertices at distance `1`, so it is walked at speed at most `1`. -/
theorem triTour_legal : Legal triangleA triTour :=
  ⟨one_pos, dist_AB.le, one_pos, dist_BC.le, one_pos, dist_CA.le, trivial⟩

/-- Every vertex of the triangle tour lies in the unit triangle. -/
theorem triTour_mem : ∀ x ∈ triTour, x.1 ∈ unitTriangle := by
  obtain ⟨hA, hB, hC⟩ := triangleVertices_mem_unitTriangle
  intro x hx
  simp only [triTour, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- Every point of the triangle is within `√3/3` of its centroid. -/
theorem tri_radius : ∀ p ∈ unitTriangle, dist triangleCentroid p ≤ Real.sqrt 3 / 3 := by
  intro p hp
  have hsub : unitTriangle ⊆ Metric.closedBall triangleCentroid (Real.sqrt 3 / 3) := by
    unfold unitTriangle
    refine convexHull_min ?_ (convex_closedBall _ _)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [Metric.mem_closedBall]
    rcases hv with rfl | rfl | rfl
    · show dist triangleA triangleCentroid ≤ _
      rw [dist_comm, dist_GA]
    · show dist triangleB triangleCentroid ≤ _
      rw [dist_comm, dist_GB]
    · show dist triangleC triangleCentroid ≤ _
      rw [dist_comm, dist_GC]
  have := Metric.mem_closedBall.mp (hsub hp)
  rwa [dist_comm] at this

/-- If `(a-c)² + (b-d)² ≤ 1`, the points `(a,b)` and `(c,d)` of the plane are at distance at most `1`. -/
theorem dist_le_one_of_sq {a b c d : ℝ} (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ 1) :
    dist (!₂[a, b] : E) !₂[c, d] ≤ 1 := by
  rw [dist_pt]
  exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

/-- For a vertex `v` of the triangle, the whole unit triangle lies in the closed ball of radius `1` around `v` (convex hull of vertices, each within `1` of `v`). -/
theorem tri_vertex_ball {v : E} (hv : v = triangleA ∨ v = triangleB ∨ v = triangleC) :
    unitTriangle ⊆ Metric.closedBall v 1 := by
  unfold unitTriangle
  refine convexHull_min ?_ (convex_closedBall _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [Metric.mem_closedBall]
  rcases hv with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    · simp only [triangleA, triangleB, triangleC]
      apply dist_le_one_of_sq
      nlinarith [sqrt3_sq]

/-- The diameter of the triangle is `1`. -/
theorem tri_diam : ∀ p ∈ unitTriangle, ∀ q ∈ unitTriangle, dist p q ≤ 1 := by
  intro p hp q hq
  have hsub : unitTriangle ⊆ Metric.closedBall p 1 := by
    unfold unitTriangle
    refine convexHull_min ?_ (convex_closedBall _ _)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [Metric.mem_closedBall, dist_comm]
    exact Metric.mem_closedBall.mp (tri_vertex_ball hv hp)
  rw [dist_comm]
  exact Metric.mem_closedBall.mp (hsub hq)

/-- The walk of the boundary of the triangle passes every exit by the time `3`. -/
theorem tri_cover {x : E} (hx : x ∈ frontier unitTriangle) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 3 ∧ poly triangleA triTour σ = x := by
  have hl1 := triTour_legal.2.2
  have hl2 := hl1.2.2
  rcases triangle_frontier_edges hx with h | h | h
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(triangleC, 1), (triangleA, 1)])
      one_pos h
    exact ⟨t, ht0, by linarith, hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(triangleA, 1)]) one_pos h
    exact ⟨1 + t, by linarith, by linarith, poly_hits_tail one_pos hl1 ht0 hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := []) one_pos h
    exact ⟨1 + (1 + t), by linarith, by linarith,
      poly_hits_tail one_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 ht0 hp)⟩

/-- The data of the unit equilateral triangle seen from its centroid: `ρ = √3/3`,
`δ = 1`, `P = 3`. -/
noncomputable def triData : SplitData where
  D := unitTriangle
  c := triangleCentroid
  bd := poly triangleA triTour
  P := 3
  ρ := Real.sqrt 3 / 3
  δ := 1
  convex := convex_unitTriangle
  c_mem := triangleCentroid_mem_unitTriangle
  radius := tri_radius
  diam := tri_diam
  bd_lip := poly_speed triangleA triTour triTour_legal
  bd_mem := poly_mem convex_unitTriangle triangleA triTour
    triangleVertices_mem_unitTriangle.1 triTour_mem
  P_pos := by norm_num

/-- For a parts record whose domain is the triangle, `triData` fits `P`: every well-formed instance starts at the centroid, lies in the unit triangle, and has its exit on the boundary walk. -/
theorem tri_fits {P : Parts} (hd : P.domain = Family.Domain.Triangle.meaning) :
    triData.Fits P := by
  intro w hw
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, -, hs⟩ := hdom
  obtain ⟨σ, h0, h1, hσ⟩ := tri_cover hex
  exact ⟨hs, hD, σ, h0, h1, hσ⟩

/-! ## The witnesses admit instances -/

/-- **The witnesses are not vacuous**: for every team `k ≥ 1` each of the three models has
an instance of team `k` (exit at a vertex, start at the centroid), which the witness of
team `k` admits. -/
theorem admitted_world_exists (k : ℕ) (hk : 1 ≤ k) :
    (∃ w : Models.model_square_many_wireless.World, w.1.k = k) ∧
    (∃ w : Models.model_triangle_many_wireless.World, w.1.k = k) ∧
    (∃ w : Models.model_triangle_many_f2f.World, w.1.k = k) :=
  ⟨⟨sqWorld k hk, rfl⟩, ⟨triWorld k hk, rfl⟩,
    ⟨⟨polyInstance .triangle k triangleCentroid triangleA,
      polyInstance_wf (P := Models.parts_triangle_many_f2f) (Or.inl rfl) rfl hk hk
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
        (fun h => nomatch h)⟩, rfl⟩⟩

/-! ## The three rows -/

/-- **[Czyzowicz2015Wireless] Theorem 9, upper bound**: for every `k ≥ 2`, the wireless
split algorithm of `k` robots evacuates the square from its centre by `3√2/2 + 4/k`, over
the generated model. -/
theorem Czyzowicz2015Wireless_square_many_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_square_many_wireless_0
      Models.model_square_many_wireless Models.model_square_many_wireless_assumptions := by
  intro k hk
  have hk0 : 0 < k := by omega
  let T : ℝ := 3 * Real.sqrt 2 / 2 + 4 / (k : ℝ)
  let A : Models.model_square_many_wireless.Algo :=
    ⟨sqData.wireless k T, sqData.wireless_admissible (P := Models.parts_square_many_wireless) rfl rfl rfl (show 1 ≤ k by omega)
      (show 1 ≤ k by omega) T
      (sq_fits rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  refine ⟨A, fun _ => rfl, trivial, trivial, fun w => ?_, ⟨sqWorld k (by omega), rfl⟩,
    fun w _ => ?_⟩
  · change (sqData.wireless k T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, sqData.wRun k w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, hmem, -⟩ := w.2.2.2.1
    obtain ⟨σ, h0, h1, hσ⟩ := sq_cover hex
    obtain ⟨t, ht0, htT, ht⟩ := sqData.wRun_reach hk0 h0 h1 i
    refine ⟨t, ht0, ?_, w.1.hidden, hmem, ?_⟩
    · have : sqData.ρ + sqData.P / k + sqData.δ = T := by
        show Real.sqrt 2 / 2 + 4 / (k : ℝ) + Real.sqrt 2 = 3 * Real.sqrt 2 / 2 + 4 / (k : ℝ)
        ring
      linarith
    · rw [← hσ]
      exact ht

/-- **[Czyzowicz2015Wireless] Theorem 5, upper bound**: for every `k ≥ 2`, the wireless
split algorithm of `k` robots evacuates the triangle from its centroid by
`1 + √3/3 + 3/k`, over the generated model. -/
theorem Czyzowicz2015Wireless_triangle_many_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_triangle_many_wireless_0
      Models.model_triangle_many_wireless Models.model_triangle_many_wireless_assumptions := by
  intro k hk
  have hk0 : 0 < k := by omega
  let T : ℝ := 1 + Real.sqrt 3 / 3 + 3 / (k : ℝ)
  let A : Models.model_triangle_many_wireless.Algo :=
    ⟨triData.wireless k T, triData.wireless_admissible (P := Models.parts_triangle_many_wireless) rfl rfl rfl (show 1 ≤ k by omega)
      (show 1 ≤ k by omega) T
      (tri_fits rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  refine ⟨A, fun _ => rfl, trivial, trivial, fun w => ?_, ⟨triWorld k (by omega), rfl⟩,
    fun w _ => ?_⟩
  · change (triData.wireless k T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, triData.wRun k w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, hmem, -⟩ := w.2.2.2.1
    obtain ⟨σ, h0, h1, hσ⟩ := tri_cover hex
    obtain ⟨t, ht0, htT, ht⟩ := triData.wRun_reach hk0 h0 h1 i
    refine ⟨t, ht0, ?_, w.1.hidden, hmem, ?_⟩
    · have : triData.ρ + triData.P / k + triData.δ = T := by
        show Real.sqrt 3 / 3 + 3 / (k : ℝ) + 1 = 1 + Real.sqrt 3 / 3 + 3 / (k : ℝ)
        ring
      linarith
    · rw [← hσ]
      exact ht

/-- **[Chuangpishit2020Triangles] Observation 3.2**: for every `k ≥ 2`, the face-to-face
Equal-Travel strategy of `k` robots (explore a piece of length `3/k`, meet at the
centroid, walk to the exit together) evacuates the triangle by `√3 + 3/k`, over the
generated model. -/
theorem Chuangpishit2020Triangles_triangle_many_f2f_0 :
    Claims.evacuation.obligation_Chuangpishit2020Triangles_triangle_many_f2f_0
      Models.model_triangle_many_f2f Models.model_triangle_many_f2f_assumptions := by
  intro k hk
  let T : ℝ := Real.sqrt 3 + 3 / (k : ℝ)
  let A : Models.model_triangle_many_f2f.Algo :=
    ⟨triData.faceToFace k T, triData.faceToFace_admissible (P := Models.parts_triangle_many_f2f) rfl rfl rfl
      (show 1 ≤ k by omega) (show 1 ≤ k by omega) T
      (tri_fits rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩
  refine ⟨A, fun _ => rfl, trivial, trivial, fun w => ?_, (admitted_world_exists k (by omega)).2.2.imp
      (fun w hw => hw),
    fun w _ => ?_⟩
  · change (triData.faceToFace k T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, triData.fRun k w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, hmem, -⟩ := w.2.2.2.1
    obtain ⟨t, ht0, htT, ht⟩ :=
      triData.fRun_reach k w.1.hidden (isClosed_unitTriangle.frontier_subset hex) i
    refine ⟨t, ht0, ?_, w.1.hidden, hmem, ht⟩
    have : triData.meetTime k + triData.ρ = T := by
      show Real.sqrt 3 / 3 + 3 / (k : ℝ) + Real.sqrt 3 / 3 + Real.sqrt 3 / 3 =
        Real.sqrt 3 + 3 / (k : ℝ)
      ring
    linarith


end MobilityMatters.Survey.EvacuationRows.Split
