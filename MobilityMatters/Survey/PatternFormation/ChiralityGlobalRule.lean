module

public import MobilityMatters.Survey.PatternFormation.Models.Chirality
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.PatternFormation.Shared.DistTolocalCr

@[expose] public section

/-!
# Pattern formation with chirality: a global rule read in the robots' frames (split of hub task 1695)

The Cicerone algorithm ([Cicerone2021Solving] §IV–§VI) is a rule `D F S x`: the destination, in
global coordinates, of the robot at `x` when the robots stand at the multiset `S` and the pattern
is `F`.  `IsEquivariant D`: the rule commutes with every direct similarity (it uses only what the
robots agree on under chirality).  `globalProgram D` is the zero-colour oblivious program that
reads its local view as `S` and `x` (in local coordinates).  The lemmas below say that in every
event run whose frames are chirality frames, the destination a robot moves to is `D` applied to
the configuration at its last *Look*, in global coordinates (the frame cancels), and that the
snapshot a robot holds is that configuration.

| Statement | Lean name | Status |
| --- | --- | --- |
| a held snapshot is the configuration at the robot's last Look | `looked_snapshot` | PROVED |
| a pending move goes to `D` of the configuration at the last Look, stopped non-rigidly | `moving_target` | PROVED (for an equivariant `D`, in runs whose frames meet the chirality constraint) |
| a frame of determinant one reads the plane by a direct similarity | `toLocal_isDirect` | PROVED (helper) |
| the *Compute* of `globalProgram D` in a chirality frame moves towards `D` of the strong snapshot | `move_compute` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.PatternFormation.ChiralityRule

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- A **global rule**: pattern `F`, configuration `S` (a multiset of points), own position `x`
↦ destination. -/
abbrev GlobalRule : Type := Multiset P → Multiset P → P → P

/-- The rule commutes with every **direct similarity** (common chirality). -/
def IsEquivariant (D : GlobalRule) : Prop :=
  ∀ σ : P → P, IsDirectSimilarity σ → ∀ (F S : Multiset P) (x : P),
    D F (S.map σ) (σ x) = σ (D F S x)

/-- The zero-colour oblivious program of the variant that applies `D` to its local view
(the strong multiplicity view read as a multiset). -/
def globalProgram (D : GlobalRule) : PlaneUniformProgram axes_chirality where
  c := 1
  init := idleState axes_chirality.memory
  initLight := idleLight axes_chirality.memory
  compute := fun F v => (idleState axes_chirality.memory, idleLight axes_chirality.memory,
    D F (Finsupp.toMultiset (show P →₀ ℕ from
      (show planeView axes_chirality.multiplicity.level axes_chirality.memory.access 1 0 from v).seen))
      (show planeView axes_chirality.multiplicity.level axes_chirality.memory.access 1 0 from v).own)

/-- The program on a team of `k` robots and the pattern `F`. -/
abbrev globalAlgo (k : ℕ) (D : GlobalRule) (F : Multiset P) : PlaneAlgo axes_chirality k :=
  ((globalProgram D).run k).at F

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- A stored snapshot after an event is the old one, or the event is the robot's own *Look*
from `idle`, storing the adversary's choice and the current configuration. -/
theorem looked_step {n : ℕ} {sys : System (Fin n)} {S : Type*} (alg : Algorithm sys S)
    (paths : Paths sys) (adv : sys.Adv) (s : EState sys S) (e : Ev n sys.Pos) (i : Fin n)
    (a : sys.Adv) (cf : Fin n → sys.Pos × sys.Light)
    (h : (s.run alg paths adv e).phase i = .looked a cf) :
    s.phase i = .looked a cf ∨ (e = .look i ∧ s.phase i = .idle ∧ a = adv ∧ cf = s.seen) := by
  cases e with
  | idle => exact Or.inl h
  | look j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      · subst hij
        injection h with h1 h2
        exact Or.inr ⟨rfl, hph, h1.symm, h2.symm⟩
      · exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
  | compute j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
  | progress j q =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inl h
  | arrive j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      exact Or.inl h

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- A robot that is not moving keeps its position through any event. -/
theorem pos_step_of_not_moving {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : Paths sys} (adv : sys.Adv) (s : EState sys S) (e : Ev n sys.Pos) (j : Fin n)
    (h : ∀ y, s.phase j ≠ .moving y) :
    ((s.run alg paths adv e).conf j).1.1 = (s.conf j).1.1 := by
  rcases EState.pos_run s adv e j with h1 | ⟨y, hy, -⟩
  · exact h1
  · exact absurd hy (h y)

/-- A frame scales every distance by its unit. -/
theorem dist_toLocal_cr (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y :=
  MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- **A frame of determinant one reads the plane by a direct similarity.** -/
theorem toLocal_isDirect (F : Frame) (h : F.R.det = 1) : IsDirectSimilarity F.toLocal := by
  refine ⟨F.scale, F.scale_pos, dist_toLocal_cr F, fun x y z => ?_⟩
  rw [Matrix.det_fin_two] at h
  simp only [signedArea, Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  linear_combination (F.scale ^ 2 * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0))) * h

/-- With unlimited visibility the robot sees every robot: its local multiset is the strong
snapshot read in its frame. -/
theorem visiblePositions_unlimited {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) :
    visiblePositions .unlimited Fr c i = (strongSnapshot c).map Fr.toLocal := by
  have hf : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [visiblePositions, hf, strongSnapshot, Multiset.map_map, Finset.erase_val,
    ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons,
    Multiset.erase_cons_head]
  rfl

/-- **The destination of a *Compute* in a chirality frame**: the frame cancels. -/
theorem move_compute {k : ℕ} (D : GlobalRule) (hD : IsEquivariant D) (F : Multiset P)
    (a : PlaneAdv k) (i : Fin k) (ha : (a.frames i).R.det = 1) (cf : Fin k → P × Unit)
    (st : planeState axes_chirality.memory) :
    (PlaneAlgo.system axes_chirality (globalAlgo k D F)).move a cf i
      ((PlaneAlgo.algorithm axes_chirality (globalAlgo k D F)).compute st
        ((PlaneAlgo.system axes_chirality (globalAlgo k D F)).look a cf i)).2.2 =
      stopPoint (cf i).1 (D F (strongSnapshot (fun j => (cf j).1)) (cf i).1) (a.travel i) 1 := by
  show stopPoint (cf i).1 ((a.frames i).toGlobal (D F (Finsupp.toMultiset (Multiset.toFinsupp
    (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i)))
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1 = _
  rw [Multiset.toFinsupp_toMultiset, visiblePositions_unlimited,
    hD _ (toLocal_isDirect _ ha), Frame.toGlobal_toLocal]

/-- **A held snapshot is the configuration at the robot's last *Look***, and the robot has not
moved since. -/
theorem looked_snapshot {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_chirality (globalAlgo k D F)) (t : ℕ) (i : Fin k)
    (a : PlaneAdv k) (cf : Fin k → P × Unit)
    (h : (r.state t).phase i = .looked a cf) :
    ∃ s < t, r.Looks s i ∧ a = r.adv s ∧ (fun j => (cf j).1) = r.posAt s ∧
      ∀ u, s < u → u ≤ t → (r.state u).phase i = .looked a cf ∧ r.posAt u i = r.posAt s i := by
  induction t with
  | zero =>
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_chirality (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_chirality (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase i = .looked a cf := h
    have hpos : r.posAt (t + 1) i = r.posAt t i := by
      show (((r.state t).run (PlaneAlgo.algorithm axes_chirality (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_chirality (globalAlgo k D F)) (r.adv t)
        (r.ev t)).conf i).1.1 = ((r.state t).conf i).1.1
      rcases looked_step (sys := PlaneAlgo.system axes_chirality (globalAlgo k D F)) _ _ _ _ _ i a cf h2 with h' | ⟨-, hidle, -, -⟩
      · exact pos_step_of_not_moving _ _ _ i (fun y hy => by rw [h'] at hy; cases hy)
      · exact pos_step_of_not_moving _ _ _ i (fun y hy => by rw [hidle] at hy; cases hy)
    rcases looked_step (sys := PlaneAlgo.system axes_chirality (globalAlgo k D F)) _ _ _ _ _ i a cf h2 with h' | ⟨hev, hidle, ha, hcf⟩
    · obtain ⟨s, hs, hl, ha, hc, hu⟩ := ih h'
      refine ⟨s, by omega, hl, ha, hc, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · exact hu u hsu (by omega)
      · obtain rfl : u = t + 1 := by omega
        exact ⟨h, by rw [hpos]; exact (hu t (by omega) le_rfl).2⟩
    · refine ⟨t, by omega, ⟨hev, hidle⟩, ha, by subst hcf; rfl, fun u hsu hut => ?_⟩
      obtain rfl : u = t + 1 := by omega
      exact ⟨h, hpos⟩

/-- **A pending move goes to `D` of the configuration at the robot's last *Look***, in global
coordinates, stopped by the adversary as a non-rigid move (`stopPoint`, `δ = 1`), and the robot
stays on the segment from its Look position to that point. -/
theorem moving_target {k : ℕ} (D : GlobalRule) (hD : IsEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_chirality (globalAlgo k D F))
    (hfr : parts_chirality.framesOkRun axes_chirality (globalAlgo k D F) r.adv)
    (t : ℕ) (i : Fin k) (y : P) (h : (r.state t).phase i = .moving y) :
    ∃ s < t, r.Looks s i ∧
      y = stopPoint (r.posAt s i) (D F (strongSnapshot (r.posAt s)) (r.posAt s i))
        ((r.adv s).travel i) 1 ∧
      ∀ u, s < u → u ≤ t → (r.state u).phase i ≠ .idle ∧
        r.posAt u i ∈ segment ℝ (r.posAt s i) y := by
  have hfr' : ∀ m j, Frame.similarity ((r.adv m).frames j) ∈
      MobilityMatters.Common.Plane.chiralityFrames := hfr
  induction t with
  | zero =>
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_chirality (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_chirality (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase i = .moving y := h
    have hposr := Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes_chirality
      (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths axes_chirality
      (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i
    change r.posAt (t + 1) i = r.posAt t i ∨ ∃ y', (r.state t).phase i = .moving y' ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y' ∨ r.posAt (t + 1) i = y') at hposr
    rcases Assemble.PlaneEvents.EState.phase_run (alg := PlaneAlgo.algorithm axes_chirality
      (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths axes_chirality
      (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i with h3 | h3 | h3 | ⟨a, cf, h4, h3⟩
    · rw [h2] at h3
      obtain ⟨s, hs, hl, hy, hu⟩ := ih h3.symm
      refine ⟨s, by omega, hl, hy, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · exact hu u hsu (by omega)
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        have hmt := (hu t (by omega) le_rfl).2
        rcases hposr with hp | ⟨y', hy', hp | hp⟩
        · rw [hp]; exact hmt
        · rw [← h3] at hy'
          cases hy'
          exact (convex_segment _ _).segment_subset hmt (right_mem_segment ℝ _ _) hp
        · rw [← h3] at hy'
          cases hy'
          rw [hp]; exact right_mem_segment ℝ _ _
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3
    · rw [h2] at h3
      injection h3 with h3
      obtain ⟨s, hs, hl, ha, hc, hu⟩ := looked_snapshot D F r t i a cf h4
      have hdet : (a.frames i).R.det = 1 := by
        rw [ha]; exact MobilityMatters.Plane.mem_chiralityFrames_similarity.1 (hfr' s i)
      rw [move_compute D hD F a i hdet cf, hc, congrFun hc i, ha] at h3
      have hpos : r.posAt (t + 1) i = r.posAt t i := by
        rcases hposr with hp | ⟨y', hy', -⟩
        · exact hp
        · rw [h4] at hy'; cases hy'
      refine ⟨s, by omega, hl, h3, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · obtain ⟨hph, hp⟩ := hu u hsu (by omega)
        refine ⟨(by rw [hph]; exact fun h' => by cases h'), ?_⟩
        rw [hp]; exact left_mem_segment ℝ _ _
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        rw [hpos, (hu t (by omega) le_rfl).2]; exact left_mem_segment ℝ _ _

end MobilityMatters.Survey.PatternFormation.ChiralityRule
