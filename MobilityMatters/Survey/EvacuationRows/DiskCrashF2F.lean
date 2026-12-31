module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskSpread
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskCrashF2f

@[expose] public section

/-!
# `k` face-to-face robots with one crash fault evacuate the disk by `3 + 4π/k`

[Leonardos2023Symmetric] at `f = 1` (the survey's `3 + 2π(f+1)/k`), with the strategy of
[Czyzowicz2014Evacuating] algorithm A4 run on a doubled arc:

1. every robot walks the spread exploration (`DiskSpread.spread`) until the time
   `E = 1 + 4π/k`: every point of the circle is seen by two distinct robots by then
   (`spread_double_cover`), so by a robot the adversary has not made faulty (budget `1`);
2. every robot walks back to the centre (it is within `1` of it) and waits there until the
   meeting time `M = E + 1 = 2 + 4π/k`;
3. at the meeting every robot is at the centre; the non-faulty finder tells the others
   (face to face), and every robot walks to the exit, arriving by `M + 1 = 3 + 4π/k`.

**The causality condition with crash faults** (`CommOkF .crash .f2f`): before `M` the motion
does not depend on the instance; after `M` the news is the discovery of a robot the adversary
has not made faulty **in the run of `w`**, and the channel is the meeting at the centre at
`M` in that run.  A crashed robot is silent: its own discovery is not used.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskCrashF2F

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Broadcast
open MobilityMatters.Survey.EvacuationRows.Tour
open MobilityMatters.Survey.EvacuationRows.DiskSpread
open MobilityMatters.Survey.LinearSearch.Proofs

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The end of the exploration, `1 + 4π/k`. -/
noncomputable def endT (k : ℕ) : ℝ := 1 + 4 * Real.pi / k

/-- The meeting at the centre, `2 + 4π/k`. -/
noncomputable def meetT (k : ℕ) : ℝ := endT k + 1

/-- For every `k : ℕ`, the exploration end `endT k` is nonnegative. Here `endT k = 1 + 4 * Real.pi / k`; the claim uses the positivity of `Real.pi` and holds for every `k`, including `k = 0`, where the quotient is `0`. -/
theorem endT_nonneg (k : ℕ) : 0 ≤ endT k := by
  have := Real.pi_pos
  unfold endT
  positivity

/-- For every `k : ℕ`, the meeting time `meetT k` is nonnegative. Since `meetT k = endT k + 1`, this follows from `endT_nonneg k`. -/
theorem meetT_nonneg (k : ℕ) : 0 ≤ meetT k := by
  have := endT_nonneg k
  unfold meetT
  linarith

/-- The exploration, then back to the centre, and a wait there. -/
noncomputable def cBase (k : ℕ) (i : Fin k) : ℝ → E :=
  glue (endT k) (arcWalk (angle k i)) (go (arcWalk (angle k i) (endT k)) 0)

/-- Robot `i`: `cBase` until the meeting, then straight to the exit `x`. -/
noncomputable def cRun (k : ℕ) (x : E) (i : Fin k) : ℝ → E :=
  glue (meetT k) (cBase k i) (go 0 x)

/-- **The strategy**, with the deadline `T`. -/
noncomputable def crashF2F (k : ℕ) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => cRun k w.hidden i t
  T := T
  reports := fun w i t => if cRun k w.hidden i t = w.hidden then some w.hidden else none

/-- Robot `i : Fin k` is at the centre at the meeting time: `cBase k i (meetT k) = 0`. The proof uses that the endpoint `arcWalk (angle k i) (endT k)` lies in `unitDisk`, hence within distance `1` of `0`, so the return leg `go` reaches `0` by `meetT k = endT k + 1`. -/
theorem cBase_meet (k : ℕ) (i : Fin k) : cBase k i (meetT k) = 0 := by
  unfold cBase meetT
  rw [glue_after (go_zero _ _) zero_le_one]
  apply go_reach
  have h := arcWalk_mem (angle k i) (endT k)
  rw [unitDisk, Metric.mem_closedBall] at h
  exact h

/-- The pre-meeting motion `cBase k i` is `Lip1` (1-Lipschitz) for every `k : ℕ` and `i : Fin k`. It is obtained by gluing the 1-Lipschitz `arcWalk (angle k i)` to the 1-Lipschitz return leg `go (arcWalk (angle k i) (endT k)) 0` at `endT k`, using `endT_nonneg k` and the fact that the return leg starts where `arcWalk` ends. -/
theorem cBase_lip (k : ℕ) (i : Fin k) : Lip1 (cBase k i) :=
  glue_lip (endT_nonneg k) (arcWalk_lip _) (go_lip1 _ _) (go_zero _ _)

/-- For every `k : ℕ`, exit `x : E` and robot `i : Fin k`, the full motion `cRun k x i` is `Lip1` (1-Lipschitz). It glues `cBase k i` to `go 0 x` at `meetT k`, using `meetT_nonneg k`, `cBase_lip k i`, and `cBase_meet k i`, which makes the two pieces agree at the join: the return leg ends at `0`, where the leg to `x` starts. -/
theorem cRun_lip (k : ℕ) (x : E) (i : Fin k) : Lip1 (cRun k x i) :=
  glue_lip (meetT_nonneg k) (cBase_lip k i) (go_lip1 _ _)
    ((go_zero _ _).trans (cBase_meet k i).symm)

/-- For every `k : ℕ`, exit `x : E` and robot `i : Fin k`, robot `i` starts at the centre: `cRun k x i 0 = 0`. Both gluings take their before branch at `0`, by `meetT_nonneg k` and `endT_nonneg k`, reducing the statement to `arcWalk_zero`. -/
theorem cRun_zero (k : ℕ) (x : E) (i : Fin k) : cRun k x i 0 = 0 := by
  unfold cRun cBase
  rw [glue_before _ _ (meetT_nonneg k), glue_before _ _ (endT_nonneg k), arcWalk_zero]

/-- If the exit `x : E` lies in `unitDisk` (`hx : x ∈ unitDisk`), then for every `k : ℕ`, robot `i : Fin k` and time `t : ℝ` with `0 ≤ t`, the position `cRun k x i t` remains in `unitDisk`. Before the meeting, `cBase` stays in the disk because `arcWalk` does and the return leg goes from an `arcWalk` endpoint to `0` inside the convex disk; after the meeting, `go 0 x` stays in the convex disk since both `0` and `x` are in it. -/
theorem cRun_mem (k : ℕ) {x : E} (hx : x ∈ unitDisk) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    cRun k x i t ∈ unitDisk := by
  refine glue_mem (fun t _ => ?_) (fun t _ => go_mem (convex_closedBall _ _) zero_mem_unitDisk hx t)
    t ht
  unfold cBase glue
  split_ifs
  · exact arcWalk_mem _ _
  · exact go_mem (convex_closedBall _ _) (arcWalk_mem _ _) zero_mem_unitDisk _

/-- For `s : ℝ` with `hs : s ≤ endT k`, robot `i : Fin k` is still on its spread exploration: `cRun k x i s = arcWalk (angle k i) s`, for any exit `x : E`. The hypothesis gives `s ≤ endT k ≤ meetT k`, so both gluings defining `cRun` and `cBase` take their before branches. -/
theorem cRun_before (k : ℕ) (x : E) (i : Fin k) {s : ℝ} (hs : s ≤ endT k) :
    cRun k x i s = arcWalk (angle k i) s := by
  unfold cRun cBase
  rw [glue_before _ _ (hs.trans (by unfold meetT; linarith)), glue_before _ _ hs]

/-- For `s : ℝ` with `hs : s ≤ meetT k`, robot `i : Fin k` follows the pre-meeting motion: `cRun k x i s = cBase k i s`, for any exit `x : E`. This is the before branch of the gluing at `meetT k` defining `cRun`. -/
theorem cRun_before_meet (k : ℕ) (x : E) (i : Fin k) {s : ℝ} (hs : s ≤ meetT k) :
    cRun k x i s = cBase k i s := glue_before _ _ hs

/-- **Every robot reaches the exit by `3 + 4π/k`.** -/
theorem cRun_reach (k : ℕ) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) (i : Fin k) :
    cRun k x i (meetT k + 1) = x := by
  have h1 : dist (0 : E) x = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hx
  unfold cRun
  rw [glue_after ((go_zero _ _).trans (cBase_meet k i).symm) zero_le_one]
  exact go_reach _ _ h1.le

/-- **The strategy is admissible** in a disk variant with face-to-face communication, crash
faults of budget `1`, equal speeds, for every team `k ≥ 2`. -/
theorem crashF2F_admissible {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hc : P.communication = Model.Communication.F2f.meaning)
    (hf : P.faults = Model.Faults.Crash.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hb : P.budget = 1) {k : ℕ} (hk2 : 2 ≤ k) (hk : P.robots.ok k) (T : ℝ)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (crashF2F k T) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun i t => cRun k w.hidden i t : Fin k → ℝ → E) w.hidden
        (fun i t => if cRun k w.hidden i t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact (cRun_zero k _ i).trans (disk_facts hd he hw).2.1.symm
  · intro w _
    rw [hs]
    exact fun i => (cRun_lip k _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, -, hD, hS⟩ := disk_facts hd he hw
    have h : cRun k w.hidden i t ∈ w.domain :=
      hD ▸ cRun_mem k (Metric.sphere_subset_closedBall hS) i t ht
    exact h
  · intro w w' hw _
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : cRun k w.hidden i s ≠ cRun k w'.hidden i s := hne
    have hlt : meetT k < s := by
      by_contra hle
      push_neg at hle
      exact hne' (by rw [cRun_before_meet k _ i hle, cRun_before_meet k _ i hle])
    -- a non-faulty robot of the run of `w` has seen the exit by `endT`
    obtain ⟨-, -, -, hS⟩ := disk_facts hd he hw
    obtain ⟨a, b, hab, ⟨ta, ha0, haT, ha⟩, ⟨tb, hb0, hbT, hbx⟩⟩ := spread_double_cover hk2 hS
    have hcard := hw.card_faulty
    rw [hb] at hcard
    have hfind : ∃ j : Fin k, j.val ∉ w.faulty ∧ ∃ t, 0 ≤ t ∧ t ≤ endT k ∧
        arcWalk (angle k j) t = w.hidden := by
      rcases exists_reliable_of_card_le_one (w := w) (i := a.val) (j := b.val)
          (fun h => hab (Fin.ext h)) hcard with h | h
      · exact ⟨a, h, ta, ha0, haT, ha⟩
      · exact ⟨b, h, tb, hb0, hbT, hbx⟩
    obtain ⟨j, hj, t, ht0, htE, hjt⟩ := hfind
    refine ⟨j, meetT k, meetT_nonneg k, hlt.le, Or.inl ⟨?_, hj, t, ht0, ?_, ?_⟩⟩
    · show FaceToFace (fun i t => cRun k w.hidden i t) j i (meetT k) s
      refine Or.inr ⟨meetT k, le_rfl, hlt.le, ?_⟩
      show cRun k w.hidden j (meetT k) = cRun k w.hidden i (meetT k)
      rw [cRun_before_meet k _ j le_rfl, cRun_before_meet k _ i le_rfl]
      exact (cBase_meet k j).trans (cBase_meet k i).symm
    · unfold meetT; linarith
    · show cRun k w.hidden j t = w.hidden
      rw [cRun_before k _ j htE, hjt]
  · intro w _
    rw [hf]
    exact ⟨fun i _ => hrel w i, fun i _ t y hy => (hrel w i).2 t y hy⟩
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-- **`obligation_Leonardos2023Symmetric_disk_crash_f2f_0`** ([Leonardos2023Symmetric], the
survey's `3 + 2π(f+1)/k` at the model's budget `f = 1`): for every team `k ≥ 2`, over the
generated model. -/
theorem Leonardos2023Symmetric_disk_crash_f2f_0 :
    Claims.evacuation.obligation_Leonardos2023Symmetric_disk_crash_f2f_0
      Models.model_disk_crash_f2f Models.model_disk_crash_f2f_assumptions := by
  intro k hk
  let T : ℝ := 3 + 2 * Real.pi * (1 + 1) / (k : ℝ)
  let A : Models.model_disk_crash_f2f.Algo :=
    ⟨crashF2F k T, crashF2F_admissible (P := Models.parts_disk_crash_f2f) rfl rfl rfl rfl rfl
      rfl hk (show 1 ≤ k by omega) T rfl (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk (show 1 ≤ k by omega) (show 1 ≤ k by omega)
    rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w _ _ => ⟨?_, ?_⟩⟩
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, cRun k w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, -, hS⟩ := disk_facts (P := Models.parts_disk_crash_f2f) rfl rfl w.2
    refine ⟨meetT k + 1, by linarith [meetT_nonneg k], ?_, w.1.hidden,
      by rw [hex]; exact Finset.mem_singleton_self _, cRun_reach k hS i⟩
    show endT k + 1 + 1 ≤ 3 + 2 * Real.pi * (1 + 1) / (k : ℝ)
    unfold endT
    have : 4 * Real.pi / k = 2 * Real.pi * (1 + 1) / k := by ring
    linarith
  · change (crashF2F k T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

end MobilityMatters.Survey.EvacuationRows.DiskCrashF2F
