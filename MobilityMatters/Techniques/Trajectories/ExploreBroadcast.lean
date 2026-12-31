module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Techniques.Trajectories.Hits
public import MobilityMatters.Techniques.Trajectories.UnitSpeed

@[expose] public section

/-!
# Explorations of a team, and the wireless broadcast over them (over the composed engine)

The general form of the split algorithms of `Split.lean`, for **any** exit-independent
exploration of a team of `k` robots (`Explore`): robot `i` follows the unit-speed motion
`base i` from the start `c`, inside the convex domain `D`.

* **The exploration itself** (`Explore.explore`): every robot follows its motion whatever
  the exit is.  It is admissible in every variant whose instances start at `c` in `D`, for
  every communication and every fault model (`Explore.explore_admissible`): the motion does
  not depend on the instance, so the causality condition holds trivially.  It is the
  algorithm of the goal `search`.
* **The wireless broadcast** (`Explore.wireless`): at the first time `F` some robot is at the
  exit it broadcasts, and every robot walks straight to the exit.  It is admissible in the
  fault-free wireless variants (`Explore.wireless_admissible`), as in `Split.lean`.

**The deadline of the broadcast** (`Explore.wRun_reach_one`, `Explore.wRun_reach_of`).  If
some robot is at the exit `x` at the time `τ` (not necessarily the first time), and at that
time robot `i` is within `T - τ` of `x`, then robot `i` reaches `x` by `T`
(`Explore.wRun_reach_one`): the first discovery is at `F ≤ τ`, and a robot at `base i F` is
within `τ - F` of `base i τ` (unit speed).  So the first discovery need not be located; a
witness time suffices.  `Explore.wRun_reach_of` is the case where every robot is bounded.

**Over the composed engine (task 90, 16 Nov 2026).**  The explorations and their admissibility
are stated over the parts of the composed engine (`Compose.Parts`): `Explore.explore_admissible_parts`,
`Explore.FitsParts`, `Explore.wireless_admissible_parts`.  The forms stated for an axes record of the
reference engine (`Explore.explore_admissible`, `Explore.Fits`, `Explore.wireless_admissible`) are
kept, with their statements and names unchanged, in the equality-check file
`Assemble/Search/RestateCheckCleanup.lean`, where each is proved equivalent to its form over the
parts.
-/

namespace MobilityMatters.Survey.EvacuationRows.Broadcast

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Split

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An **exploration** of a team of `k` robots: unit-speed motions from the start `c`,
inside the convex domain `D`, that do not depend on the exit. -/
structure Explore (k : ℕ) where
  D : Set E
  c : E
  base : Fin k → ℝ → E
  convex : Convex ℝ D
  base_zero : ∀ i, base i 0 = c
  base_lip : ∀ i, Lip1 (base i)
  base_mem : ∀ i t, base i t ∈ D

namespace Explore

variable {k : ℕ} (X : Explore k)

/-! ## The exploration as an algorithm -/

/-- **The exploration**, as a strategy with the deadline `T`. -/
noncomputable def explore (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ _ i t => X.base i t
  T := T
  reports := fun w i t => if X.base i t = w.hidden then some w.hidden else none

/-- **The exploration is admissible** for parts with equal speeds whose instances start at `c`
in the domain `D`, for every communication and for the faults `none`, `crash` and `byzantine`
(the form over the parts of `Explore.explore_admissible`, kept in `RestateCheckCleanup.lean`). -/
theorem explore_admissible_parts {P : Parts} (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hk : P.robots.ok k) (T : ℝ)
    (hfit : ∀ w, WellFormed P w → w.start = X.c ∧ w.domain = X.D)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (X.explore T) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun i t => X.base i t : Fin k → ℝ → E) w.hidden
        (fun i t => if X.base i t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact (X.base_zero i).trans (hfit w hw).1.symm
  · intro w _
    rw [hs]
    exact fun i => (X.base_lip i).speedBounded
  · intro w hw r i t _
    have h : X.base i t ∈ w.domain := (hfit w hw).2 ▸ X.base_mem i t
    exact h
  · intro w w' _ _ _ r i s hne
    exact absurd rfl hne
  · intro w _
    rcases hfaults with h | h | h <;> rw [h]
    · intro i; exact hrel w i
    · refine ⟨fun i _ => hrel w i, ?_⟩
      intro i _ t y hy
      exact (hrel w i).2 t y hy
    · intro i _; exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-! ## The first discovery -/

/-- The times at which some robot is at the point `x`. -/
def hitSet (x : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, X.base i t = x}

/-- The **first time** some robot is at `x`. -/
noncomputable def firstHit (x : E) : ℝ := sInf (X.hitSet x)

/-- The first time some robot is at `x` is nonnegative: it is the infimum of `hitSet x`, whose elements are all `≥ 0`. -/
theorem firstHit_nonneg (x : E) : 0 ≤ X.firstHit x :=
  Real.sInf_nonneg (fun _ ht => ht.1)

/-- **The first discovery is a discovery**, and it is at most every hit time. -/
theorem firstHit_spec {x : E} (hne : (X.hitSet x).Nonempty) :
    (∃ j, X.base j (X.firstHit x) = x) ∧ ∀ t ∈ X.hitSet x, X.firstHit x ≤ t := by
  classical
  have hsp : ∀ i, SpeedBounded 1 (X.base i) := fun i => (X.base_lip i).speedBounded
  choose! a ha0 hax hamin using
    fun i (h : ∃ t, 0 ≤ t ∧ X.base i t = x) => hit_spec (hsp i) h
  obtain ⟨t₀, ht₀, j₀, hj₀⟩ := hne
  let A := Finset.univ.filter (fun i : Fin k => ∃ t, 0 ≤ t ∧ X.base i t = x)
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, hj₀⟩⟩
  obtain ⟨i₀, hi₀A, hi₀min⟩ := A.exists_min_image a hA
  have hi₀ : ∃ t, 0 ≤ t ∧ X.base i₀ t = x := (Finset.mem_filter.mp hi₀A).2
  have hleast : IsLeast (X.hitSet x) (a i₀) := by
    refine ⟨⟨ha0 i₀ hi₀, i₀, hax i₀ hi₀⟩, ?_⟩
    rintro t ⟨ht0, i, hi⟩
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, hi⟩
    exact (hi₀min i hiA).trans (hamin i ⟨t, ht0, hi⟩ t ht0 hi)
  have hF : X.firstHit x = a i₀ := hleast.csInf_eq
  refine ⟨⟨i₀, ?_⟩, fun t ht => ?_⟩
  · rw [hF]; exact hax i₀ hi₀
  · rw [hF]; exact hleast.2 ht

/-! ## The wireless broadcast -/

/-- Robot `i` explores until the first discovery of `x`, then walks straight to `x`. -/
noncomputable def wRun (x : E) (i : Fin k) : ℝ → E :=
  glue (X.firstHit x) (X.base i) (go (X.base i (X.firstHit x)) x)

/-- **The wireless broadcast** over the exploration, with the deadline `T`. -/
noncomputable def wireless (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => X.wRun w.hidden i t
  T := T
  reports := fun w i t => if X.wRun w.hidden i t = w.hidden then some w.hidden else none

/-- Every robot of the wireless broadcast starts at the exploration start `c` at time `0`, since the first discovery time is `≥ 0` and `base i 0 = c`. -/
theorem wRun_zero (x : E) (i : Fin k) : X.wRun x i 0 = X.c := by
  unfold wRun
  rw [glue_before _ _ (X.firstHit_nonneg x), X.base_zero]

/-- Each broadcast motion `wRun x i` is `1`-Lipschitz (unit speed): the exploration glued to the straight walk to `x`. -/
theorem wRun_lip (x : E) (i : Fin k) : Lip1 (X.wRun x i) :=
  glue_lip (X.firstHit_nonneg x) (X.base_lip i) (go_lip1 _ _) (go_zero _ _)

/-- If the exit `x` lies in the domain `D`, the broadcast motion of robot `i` stays in `D` at every time `t ≥ 0`, by convexity of `D` on the straight walk. -/
theorem wRun_mem {x : E} (hx : x ∈ X.D) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    X.wRun x i t ∈ X.D :=
  glue_mem (fun t _ => X.base_mem i t)
    (fun t _ => go_mem X.convex (X.base_mem i _) hx t) t ht

/-- **The deadline of the broadcast for one robot, from a witness time.**  If robot `j` is at
`x` at the time `τ ≥ 0`, and at that time robot `i` is within `T - τ` of `x`, then robot `i`
reaches `x` by `T`.  The other robots need not be bounded (hub task 687; used by
`RowsDiskPriority.priority_claim_of_exploration`, where only the queen is bounded). -/
theorem wRun_reach_one {x : E} {τ T : ℝ} (hτ : 0 ≤ τ) {j : Fin k} (hj : X.base j τ = x)
    (i : Fin k) (hi : τ + dist (X.base i τ) x ≤ T) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ X.wRun x i t = x := by
  have hmem : τ ∈ X.hitSet x := ⟨hτ, j, hj⟩
  have hFτ : X.firstHit x ≤ τ := (X.firstHit_spec ⟨τ, hmem⟩).2 τ hmem
  have hF0 := X.firstHit_nonneg x
  set F := X.firstHit x
  refine ⟨F + dist (X.base i F) x, by positivity, ?_, glue_go_reach _ _ _⟩
  have h1 : dist (X.base i F) (X.base i τ) ≤ τ - F := X.base_lip i F τ hF0 hFτ
  have h2 := dist_triangle (X.base i F) (X.base i τ) x
  linarith

/-- **The deadline of the broadcast, from a witness time.**  If robot `j` is at `x` at the
time `τ ≥ 0`, and at that time every robot is within `T - τ` of `x`, then every robot
reaches `x` by `T` (`wRun_reach_one` for each robot). -/
theorem wRun_reach_of {x : E} {τ T : ℝ} (hτ : 0 ≤ τ) {j : Fin k} (hj : X.base j τ = x)
    (hall : ∀ i, τ + dist (X.base i τ) x ≤ T) (i : Fin k) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ X.wRun x i t = x :=
  X.wRun_reach_one hτ hj i (hall i)

/-- The instances a broadcast is run on, for parts: they start at `c`, in the domain `D`, and
some robot of the exploration passes their exit (the form over the parts of `Explore.Fits`). -/
def FitsParts (P : Parts) : Prop :=
  ∀ w, WellFormed P w → w.start = X.c ∧ w.domain = X.D ∧ w.hidden ∈ X.D ∧
    ∃ τ, 0 ≤ τ ∧ ∃ j, X.base j τ = w.hidden

/-- **The wireless broadcast is admissible** for fault-free wireless parts with equal speeds
(the form over the parts of `Explore.wireless_admissible`). -/
theorem wireless_admissible_parts {P : Parts}
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hk : P.robots.ok k) (T : ℝ) (hfit : X.FitsParts P)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (X.wireless T) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    rw [(hfit w hw).1]
    exact X.wRun_zero _ i
  · intro w _
    rw [hs]
    exact fun i => (X.wRun_lip _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, hD, hx, -⟩ := hfit w hw
    show X.wRun w.hidden i t ∈ w.domain
    rw [hD]
    exact X.wRun_mem hx i t ht
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : X.wRun w.hidden i s ≠ X.wRun w'.hidden i s := hne
    have key : ∀ (v : SearchInstance), WellFormed P v → X.firstHit v.hidden < s →
        ∃ j, 0 ≤ X.firstHit v.hidden ∧ X.firstHit v.hidden ≤ s ∧
          X.wRun v.hidden j (X.firstHit v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨-, -, -, τ, hτ, j₀, hj₀⟩ := hfit v hv
      obtain ⟨⟨j, hj⟩, -⟩ := X.firstHit_spec ⟨τ, hτ, j₀, hj₀⟩
      refine ⟨j, X.firstHit_nonneg _, hlt.le, ?_⟩
      unfold wRun
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ X.firstHit w.hidden
    · by_cases h2 : s ≤ X.firstHit w'.hidden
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

end Explore

end MobilityMatters.Survey.EvacuationRows.Broadcast
