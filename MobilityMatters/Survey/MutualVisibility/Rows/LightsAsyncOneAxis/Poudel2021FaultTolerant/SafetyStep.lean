module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyFrame
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Shared.DupFbStep
public import MobilityMatters.Survey.MutualVisibility.Shared.PendingLook

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): the *Compute* in global coordinates

Piece of hub task #1727 (split).  Status: PROVED.

**The engine bridge.**  At every *Compute* of robot `i` of an admitted event run of `poudelProg`,
holding the snapshot `cf` (taken at its *Look*; its own entry is its current position), the robot
shows the colour of `grule σ` on its own entry and what it read (`gview cf i`, global
coordinates), and starts moving to the non-rigid stop (minimum `1`) on the way to the destination
of `grule σ`, for a side `σ = ±1` that is `sideS` whenever its line is nonempty.

Ingredients: the snapshot invariant (`Shared.pending_look_inv`), the frames of the
run are one-axis (`RunAdmitted`, `mem_oneAxisFrames_similarity`), the view of the lights access
`.both` with multiplicity `.none` is `(gview cf i).image` of the local map (as
`BhagatCrashOneAxisRule.br_seen`), the program never keeps its light, and
`SafetyFrame.rule_frame`.  Precedent: `BhagatCrashOneAxisRule.compute_rule`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyStep

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-- One-step preservation of the *Look* snapshot invariant of an event run. Assume `H` holds for the state `s` (every robot in phase `looked a cf` has `Q a` and its own snapshot entry `(cf i).1` equal to its current position) and `Q adv` holds for the adversary of the step. Then after running any event `e` the same holds for every robot looked in `s.run alg paths adv e`. A robot that just looked gets `adv`; a robot that computes, progresses or arrives leaves the *looked* phase, and positions of the others are unchanged. -/
theorem ss_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (Q : sys.Adv → Prop) (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → Q a ∧ (cf i).1 = (s.conf i).1.1)
    (hadv : Q adv) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      Q a ∧ (cf i).1 = ((s.run alg paths adv e).conf i).1.1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_fb_step Q s adv e H hadv

/-- Snapshot invariant along a whole event run `r`: at every time `t`, a robot `i` in phase `looked a cf` has an adversary `a` that is one of the run's adversaries `r.adv m`, and its own snapshot entry `(cf i).1` is its current position. Applies `Shared.pending_look_inv` (one proof, shared with `Bhagat2024Fat.Bridge.fb_inv`). -/
theorem ss_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.pending_look_inv r

/-- Effect of a *Compute* event of robot `j` that holds the snapshot `cf` under adversary `a` (phase `looked a cf`). After `s.run alg paths adv (.compute j)`, the light of `j` is the `paths.write` of the algorithm's new light on the view `sys.look a cf j`, and the phase of `j` is `moving` towards the `sys.move` target determined by the algorithm's output on that view. -/
theorem ss_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (j : Fin n) (a : sys.Adv)
    (cf : Fin n → sys.Pos × sys.Light) (h : s.phase j = .looked a cf) :
    ((s.run alg paths adv (.compute j)).conf j).1.2 =
        paths.write (sys.look a cf j) (s.conf j).1.2
          (alg.compute (s.conf j).2 (sys.look a cf j)).2.1 ∧
      (s.run alg paths adv (.compute j)).phase j =
        .moving (sys.move a cf j (alg.compute (s.conf j).2 (sys.look a cf j)).2.2) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_fb_compute s adv j a cf h

/-- The view built from the snapshot `cf` in local coordinates of the frame `F`: robot `i`'s own entry, consed onto the lights of the robots visible to it (unlimited visibility, opaque sight), observed with multiplicity `.none`, is the image under `x ↦ (F.toLocal x.1, x.2)` of the global view `gview cf i`. -/
theorem ss_others {k : ℕ} (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) :
    Common.Multiplicity.observe .none ((F.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) F (fun j => (cf j).1) (fun j => (cf j).2) i) =
      (gview cf i).image (fun x => (F.toLocal x.1, x.2)) := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons, Finset.mem_image]
  constructor
  · rintro (rfl | hx)
    · exact ⟨cf i, (mem_gview cf i _).2 ⟨i, Or.inl rfl, rfl⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      have hj' : j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i := hj
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj'
      exact ⟨cf j, (mem_gview cf i _).2 ⟨j, Or.inr ⟨hj'.1.1, hj'.2⟩, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj | ⟨hji, hs⟩, rfl⟩ := (mem_gview cf i y).1 hy
    · subst hj
      exact Or.inl rfl
    · right
      refine Multiset.mem_map.2 ⟨j, ?_, rfl⟩
      show j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, hs⟩

/-- **The *Compute* of an admitted run in global coordinates.** -/
theorem compute_grule {k : ℕ} (inst : PlaneInstance k) (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted inst r d) :
    ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (cf i).1 = r.posAt t i ∧
      ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
          σ = sideS (cf i).1 (gview cf i)) ∧
        ((r.state (t + 1)).conf i).1.2 = (grule σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
        (r.state (t + 1)).phase i =
          .moving (stopPoint (cf i).1 (grule σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1) := by
  intro t i a cf hev hph
  obtain ⟨-, hfr, -, -, -⟩ := hadm
  obtain ⟨⟨m, hm⟩, hpos⟩ := ss_inv r t i a cf hph
  obtain ⟨adv, rfl⟩ : ∃ adv : PlaneAdv k,
      (adv : (PlaneAlgo.system axes_lights_async_one_axis
        ((poudelProg.run k).at inst.pattern)).Adv) = a := ⟨a, rfl⟩
  have hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
    have h := hfr m i
    rw [← hm] at h
    exact mem_oneAxisFrames_similarity.1 h
  obtain ⟨σ, hσ, hside, hcol, hdest⟩ :=
    SafetyFrame.rule_frame (adv.frames i) hR.1 hR.2 (cf i).1 (cf i).2 (gview cf i)
  have hrun : r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
        ((poudelProg.run k).at inst.pattern)) (r.adv t) (.compute i) := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
  obtain ⟨hc1, hp1⟩ := ss_compute
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) i adv cf hph
  refine ⟨hpos, σ, adv.travel i, hσ, hside, ?_, ?_⟩
  · rw [hrun, hc1]
    show (rule ((adv.frames i).toLocal (cf i).1) (cf i).2
      (Common.Multiplicity.observe .none (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
        sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
          (fun j => (cf j).2) i))).1 = _
    rw [ss_others]
    exact hcol
  · rw [hrun, hp1]
    show Assemble.PlaneEvents.Phase.moving
        (sys := PlaneAlgo.system axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
        (stopPoint (cf i).1 ((adv.frames i).toGlobal (rule ((adv.frames i).toLocal (cf i).1)
          (cf i).2 (Common.Multiplicity.observe .none
            (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
              sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
                (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
                (fun j => (cf j).2) i))).2) (adv.travel i) 1) = _
    rw [ss_others, hdest]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyStep
