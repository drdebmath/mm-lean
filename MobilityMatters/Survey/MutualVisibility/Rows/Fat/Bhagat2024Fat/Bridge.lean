module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.FbSign
public import MobilityMatters.Survey.MutualVisibility.Shared.DupFbStep
public import MobilityMatters.Survey.MutualVisibility.Shared.PendingLook

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the *Compute* of `bhagatProg` in global coordinates (S6)

Piece S6 of hub task #3395 (plan of hub task #924).  **To prove** `compute_gRule`: at every
*Compute* of robot `i` of an admitted event run of `bhagatProg`, holding the snapshot `(a, cf)`
of its *Look*, its own entry is its current position, its new colour is that of `gRule σ` on its
own entry and its global view `gviewF cf i` (own entry and the robots in boundary sight), and it
moves (rigid) to the global target of `gRule σ`, for the sign `σ = ±1` of its frame's `x` axis.
Reuse the one-axis frame transport of hub tasks #1748/#1749/#1786
(`Poudel2021FaultTolerant.SafetyStep`, `SafetyFrame`, `BridgeNC.compute_gruleNC`: the files are
not imported, the generic engine helpers are copied or shared): the frame is a translation and a reflection of
`x` (scale 1, unit known), so `bRule_translate` (piece S1) and the definition of `gRule` give it.

| source | Lean name | status |
|---|---|---|
| engine bridge (as hub task #1749) | `compute_gRule` | PROVED (hub task #3397) |
| frame transport of `bRule` (one-axis frame, scale 1: `flipX` then a translation) | `rule_frameF`, `fb_local` | PROVED |

Status (hub task #3397): PROVED.  With `unit = known` every frame of an admitted run has scale `1`
(`PlaneUnit.Holds .known`), and a one-axis frame has `R = diag(e, 1)`, `e = ±1` (`fb_sign`), so
`toLocal x = flipX e x + c` (`fb_local`); `bRule_translate` then gives `rule_frameF` with `σ = e`.
The engine part follows `SafetyStep.ss_others` (as `fb_others`); `fb_inv` applies `Shared.pending_look_inv`, and `fb_step`/`fb_compute` apply the shared `Shared.dup_fb_step`/`dup_fb_compute`, with the
boundary sight `SeesFatBoundary` of `axes_fat` and the 19 colours.  The move is rigid
(`planeMove .rigid = toGlobal`).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Bridge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3397).  The frame helpers are copied from
`Poudel2021FaultTolerant.BridgeNC` (`bn_*`), the engine helpers from
`Poudel2021FaultTolerant.SafetyStep` (`ss_*`), adapted to boundary sight and 19 colours.  Those that
both files need unchanged (`fb_r10`, `fb_sign`, `fb_step`, `fb_compute`, `fb_inv`) apply `MutualVisibility/Shared`. -/

theorem fb_r10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 1 0 = 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_r10 F h01 h11

theorem fb_sign (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 0 0 = 1 ∨ F.R 0 0 = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_sign F h01 h11

theorem fb_x (F : Frame) (h01 : F.R 0 1 = 0) (a : P) :
    F.toLocal a 0 = F.scale * (F.R 0 0 * (a 0 - F.origin 0)) := by
  simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]

theorem fb_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (a : P) :
    F.toLocal a 1 = F.scale * (a 1 - F.origin 1) := by
  simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fb_r10 F h01 h11, h11]

/-- A one-axis frame of scale `1` is the reflection `flipX e` followed by a translation. -/
theorem fb_local (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (hs : F.scale = 1)
    (x : P) :
    F.toLocal x = flipX (F.R 0 0) x + !₂[-(F.R 0 0 * F.origin 0), -(F.origin 1)] := by
  ext i; fin_cases i
  · show F.toLocal x 0 = _
    rw [fb_x F h01, hs]; simp [flipX]; ring
  · show F.toLocal x 1 = _
    rw [fb_y F h01 h11, hs]; simp [flipX]; ring

theorem fb_flip_flip {e : ℝ} (he : e = 1 ∨ e = -1) (z : P) : flipX e (flipX e z) = z := by
  ext i; fin_cases i
  · show e * (e * z 0) = z 0
    rcases he with rfl | rfl <;> ring
  · rfl

/-- **`bRule` in global coordinates**: in a frame of the one-axis agreement with the global
unit, `bRule` applied to the local view gives the colour of `gRule σ` and, mapped back, its
destination, for the sign `σ = ±1` of the frame's `x` axis. -/
theorem rule_frameF (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (hs : F.scale = 1)
    (p : P) (col : Col) (O : Finset (P × Col)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (bRule (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).1 =
        (gRule σ p col O).1 ∧
      F.toGlobal (bRule (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).2 =
        (gRule σ p col O).2 := by
  have he := fb_sign F h01 h11
  have hloc := fb_local F h01 h11 hs
  have hO : O.image (fun x => (F.toLocal x.1, x.2)) =
      (O.image (fun x => (flipX (F.R 0 0) x.1, x.2))).image
        (fun y => (y.1 + !₂[-(F.R 0 0 * F.origin 0), -(F.origin 1)], y.2)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply, hloc]
  have hr : bRule (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2))) =
      ((gRule (F.R 0 0) p col O).1,
        (bRule (flipX (F.R 0 0) p) col (O.image (fun x => (flipX (F.R 0 0) x.1, x.2)))).2 +
          !₂[-(F.R 0 0 * F.origin 0), -(F.origin 1)]) := by
    rw [hO, hloc p]
    exact bRule_translate _ _ col _
  refine ⟨F.R 0 0, he, by rw [hr], ?_⟩
  rw [hr]
  show F.toGlobal (_ + _) = flipX (F.R 0 0) _
  have key : ∀ z : P, z + !₂[-(F.R 0 0 * F.origin 0), -(F.origin 1)] =
      F.toLocal (flipX (F.R 0 0) z) := by
    intro z; rw [hloc, fb_flip_flip he]
  rw [key]
  exact F.toGlobal_toLocal _

theorem fb_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (Q : sys.Adv → Prop) (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → Q a ∧ (cf i).1 = (s.conf i).1.1)
    (hadv : Q adv) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      Q a ∧ (cf i).1 = ((s.run alg paths adv e).conf i).1.1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_fb_step Q s adv e H hadv

theorem fb_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.pending_look_inv r

theorem fb_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (j : Fin n) (a : sys.Adv)
    (cf : Fin n → sys.Pos × sys.Light) (h : s.phase j = .looked a cf) :
    ((s.run alg paths adv (.compute j)).conf j).1.2 =
        paths.write (sys.look a cf j) (s.conf j).1.2
          (alg.compute (s.conf j).2 (sys.look a cf j)).2.1 ∧
      (s.run alg paths adv (.compute j)).phase j =
        .moving (sys.move a cf j (alg.compute (s.conf j).2 (sys.look a cf j)).2.2) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_fb_compute s adv j a cf h

theorem fb_mem_gviewF {k : ℕ} (cf : Fin k → P × Col) (i : Fin k) (x : P × Col) :
    x ∈ gviewF cf i ↔
      ∃ j, (j = i ∨ (j ≠ i ∧ SeesFatBoundary (fun l => (cf l).1) i j)) ∧ cf j = x := by
  simp [gviewF]

theorem fb_others {k : ℕ} (F : Frame) (cf : Fin k → P × Col) (i : Fin k) :
    Common.Multiplicity.observe .none ((F.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesFatBoundary c i j) F (fun j => (cf j).1) (fun j => (cf j).2) i) =
      (gviewF cf i).image (fun x => (F.toLocal x.1, x.2)) := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons, Finset.mem_image]
  constructor
  · rintro (rfl | hx)
    · exact ⟨cf i, (fb_mem_gviewF cf i _).2 ⟨i, Or.inl rfl, rfl⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      have hj' : j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesFatBoundary c i j) (fun j => (cf j).1) i := hj
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj'
      exact ⟨cf j, (fb_mem_gviewF cf i _).2 ⟨j, Or.inr ⟨hj'.1.1, hj'.2⟩, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj | ⟨hji, hs⟩, rfl⟩ := (fb_mem_gviewF cf i y).1 hy
    · subst hj
      exact Or.inl rfl
    · right
      refine Multiset.mem_map.2 ⟨j, ?_, rfl⟩
      show j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesFatBoundary c i j) (fun j => (cf j).1) i
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, hs⟩

/-- **The *Compute* of an admitted run of `bhagatProg` in global coordinates.** -/
theorem compute_gRule {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t i a (cf : Fin k → P × Col), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (cf i).1 = r.posAt t i ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ((r.state (t + 1)).conf i).1.2 = (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).1 ∧
        (r.state (t + 1)).phase i = .moving (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).2 := by
  intro t i a cf hev hph
  obtain ⟨-, hfr, -, -, -⟩ := hadm
  obtain ⟨⟨m, hm⟩, hpos⟩ := fb_inv r t i a cf hph
  obtain ⟨adv, rfl⟩ : ∃ adv : PlaneAdv k,
      (adv : (PlaneAlgo.system axes_fat
        ((bhagatProg.run k).at inst.pattern)).Adv) = a := ⟨a, rfl⟩
  have hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
    have h := hfr.1 m i
    rw [← hm] at h
    exact mem_oneAxisFrames_similarity.1 h
  have hsc : (adv.frames i).scale = 1 := by
    have h := hfr.2 m i
    dsimp only at h
    rw [← hm] at h
    exact h
  obtain ⟨σ, hσ, hcol, hdest⟩ :=
    rule_frameF (adv.frames i) hR.1 hR.2 hsc (cf i).1 (cf i).2 (gviewF cf i)
  have hrun : r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_fat
        ((bhagatProg.run k).at inst.pattern)) (r.adv t) (.compute i) := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
  obtain ⟨hc1, hp1⟩ := fb_compute
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat
      ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) i adv cf hph
  refine ⟨hpos, σ, hσ, ?_, ?_⟩
  · rw [hrun, hc1]
    show (bRule ((adv.frames i).toLocal (cf i).1) (cf i).2
      (Common.Multiplicity.observe .none (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
        sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesFatBoundary c i j) (adv.frames i) (fun j => (cf j).1)
          (fun j => (cf j).2) i))).1 = _
    rw [fb_others]
    exact hcol
  · rw [hrun, hp1]
    show Assemble.PlaneEvents.Phase.moving
        (sys := PlaneAlgo.system axes_fat ((bhagatProg.run k).at inst.pattern))
        ((adv.frames i).toGlobal (bRule ((adv.frames i).toLocal (cf i).1)
          (cf i).2 (Common.Multiplicity.observe .none
            (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
              sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
                (fun c i j => SeesFatBoundary c i j) (adv.frames i) (fun j => (cf j).1)
                (fun j => (cf j).2) i))).2) = _
    rw [fb_others, hdest]

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Bridge
