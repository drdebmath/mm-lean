module

public import MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Variants.Gathering.TwoColourAwareProgram

@[expose] public section

/-!
# The native engine runs the local-aware two-colour program

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) under the **local-aware**
repair of `Variants/Gathering/TwoColourAwareProgram.lean`: every robot reads
the lights of all robots, including those at its own position.  The native
program `awarePlaneAlgorithm` reads, from the engine's full-light view, the
complete colour supports (`awarePointsOf`) and applies the rule table
`ruleCore` to them.

The bridge is a *relation*, not an equation: the native rule orders the two
endpoints of the longest-distance segment by a classical choice made in the
robot's own frame, which is not a function of the global configuration.  So
the native rule of robot `i`, read back in global coordinates, is the explicit
rule `awareRuleLP cfg i lp` at *some* longest pair `lp` of the occupied
positions (`native_rule_aware`), and every round of the native engine is a
round of `IsAwareStep 1` (`native_isAwareStep`).  The geometric input is that a
frame is a similarity: it scales distances by its unit (`Frame.dist_toLocal`),
hence carries longest pairs to longest pairs (`isLongestPair_image`), and it
preserves midpoints (`Frame.toGlobal_midpoint`).

| Source item | Lean declaration | Status |
|---|---|---|
| local-aware colour supports read from the view | `awarePointsOf`, `awarePointsOf_actual` | DEFINED, PROVED |
| Algorithm 1 on the local-aware view | `awareLightRule` | DEFINED |
| native local-aware two-colour program, all robots start A | `awarePlaneAlgorithm`, `awarePlaneAlgorithm_admissible` | DEFINED, admissibility PROVED |
| a frame is a similarity (model, PDF p. 7) | `Frame.dist_toLocal`, `toLocal_injective` | PROVED |
| the occupied positions in the own frame | `seen_actual` | PROVED |
| the LDS is frame-independent as a set | `isLongestPair_image` | PROVED |
| native rule = explicit rule at some longest pair | `ruleCoreLP_image`, `native_rule_aware` | PROVED |
| one engine round, positions and lights | `native_step_eq_aware` | PROVED |
| every engine round is an `IsAwareStep 1` round | `native_isAwareStep` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.TwoColourAwareNative

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems
open MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
open MobilityMatters.Variants.Gathering.TwoColourProgram

variable {n : ℕ}

/-! ## The native local-aware program -/

/-- Local-aware colour support read from the native view: every reported light, at every
position including the observer's own, plus the observer's own light. -/
noncomputable def awarePointsOf (v : LightView2 n) (c : Fin 2) : Finset P :=
  ((insert (v.own, v.ownLight.getD A) v.othersLights).filter fun q => q.2 = c).image Prod.fst

/-- Algorithm 1 on the local-aware view. -/
noncomputable def awareLightRule (v : LightView2 n) : Fin 2 × P :=
  ruleCore v.own (v.ownLight.getD A) v.seen (awarePointsOf v A) (awarePointsOf v B)

/-- The native local-aware two-colour program: two colours, every robot initialised A. -/
noncomputable def awarePlaneAlgorithm (n : ℕ) : PlaneAlgo axes_lights_ssync n where
  c := 2
  init := fun _ => false
  initLight := A
  compute := fun v => let r := awareLightRule v; (fun _ => false, r.1, r.2)

/-- Membership in the survey's model only (full lights, deterministic, team three-plus);
convergence is a separate matter. -/
theorem awarePlaneAlgorithm_admissible (n : ℕ) (hn : 3 ≤ n) :
    parts_lights_ssync.AlgoAdmissible axes_lights_ssync goal_lights_ssync (awarePlaneAlgorithm n) := by
  refine ⟨lightConstraint_both _, ?_, ?_⟩
  · intro s s' v
    rfl
  · simpa [TeamOk, goal_lights_ssync, GatherThreePlus] using hn

/-! ## A frame is a similarity -/

/-- A frame scales every distance by its unit. -/
theorem Frame.dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- The local coordinates of a frame are injective (the frame is invertible). -/
theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- A frame preserves the midpoint, read from global to local coordinates. -/
theorem toLocal_midpoint (F : Frame) (p q : P) :
    Plane.midpoint (F.toLocal p) (F.toLocal q) = F.toLocal (Plane.midpoint p q) := by
  have h := congrArg F.toLocal (Frame.toLocal_toGlobal_midpoint F p q)
  rwa [Frame.toLocal_toGlobal] at h

/-- Comparing distances in the local frame is comparing them in the global one. -/
theorem dist_toLocal_le_iff (F : Frame) (own x y : P) :
    dist (F.toLocal own) (F.toLocal x) ≤ dist (F.toLocal own) (F.toLocal y) ↔
      dist own x ≤ dist own y := by
  rw [Frame.dist_toLocal, Frame.dist_toLocal]
  exact mul_le_mul_iff_of_pos_left F.scale_pos

/-! ## The native view reads the global supports -/

/-- The native view of robot `i` reads the full colour supports in its own frame. -/
theorem awarePointsOf_actual (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) (c : Fin 2) :
    awarePointsOf (actualView adv cfg i) c = (support cfg c).image (adv.frames i).toLocal := by
  have hmem : ((actualView adv cfg i).own, (actualView adv cfg i).ownLight.getD A) ∈
      (actualView adv cfg i).othersLights := by
    rw [actual_lights]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  unfold awarePointsOf
  rw [Finset.insert_eq_of_mem hmem, actual_lights]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, localConfig,
    mem_support_iff]
  constructor
  · rintro ⟨q, ⟨⟨j, rfl⟩, hc⟩, rfl⟩
    exact ⟨(cfg j).1, ⟨j, hc, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨j, hc, rfl⟩, rfl⟩
    exact ⟨((adv.frames i).toLocal (cfg j).1, (cfg j).2), ⟨⟨j, rfl⟩, hc⟩, rfl⟩

/-- The seen set in the own frame. -/
theorem seen_actual (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n) (i : Fin n) :
    (actualView adv cfg i).seen = (seenSet cfg).image (adv.frames i).toLocal := by
  rw [actual_seen]
  simp only [seenSet, Finset.image_image, Function.comp_def, localConfig]

/-- A frame carries longest pairs to longest pairs. -/
theorem isLongestPair_image (F : Frame) {s : Finset P} {l : P × P}
    (hl : IsLongestPair (s.image F.toLocal) l) :
    IsLongestPair s (F.toGlobal l.1, F.toGlobal l.2) := by
  obtain ⟨h1, h2, hmax⟩ := hl
  obtain ⟨x1, hx1, hx1e⟩ := Finset.mem_image.mp h1
  obtain ⟨x2, hx2, hx2e⟩ := Finset.mem_image.mp h2
  rw [← hx1e, ← hx2e]
  refine ⟨by simpa only [Frame.toGlobal_toLocal] using hx1,
    by simpa only [Frame.toGlobal_toLocal] using hx2, fun x hx y hy => ?_⟩
  have h := hmax (F.toLocal x) (Finset.mem_image_of_mem _ hx)
    (F.toLocal y) (Finset.mem_image_of_mem _ hy)
  rw [← hx1e, ← hx2e] at h
  simp only [Frame.toGlobal_toLocal]
  rw [Frame.dist_toLocal, Frame.dist_toLocal] at h
  exact le_of_mul_le_mul_left h F.scale_pos

/-! ## The rule table commutes with a frame -/

/-- The rule table evaluated on the local images of the data, read back in global
coordinates, is the rule table on the global data. -/
theorem ruleCoreLP_image (F : Frame) (own : P) (c : Fin 2) (a b : Finset P) (lp : P × P) :
    ((ruleCoreLP (F.toLocal own) c (a.image F.toLocal) (b.image F.toLocal)
        (F.toLocal lp.1, F.toLocal lp.2)).1,
      F.toGlobal (ruleCoreLP (F.toLocal own) c (a.image F.toLocal) (b.image F.toLocal)
        (F.toLocal lp.1, F.toLocal lp.2)).2) = ruleCoreLP own c a b lp := by
  have hinj := toLocal_injective F
  have hcard : (a.image F.toLocal).card = a.card := Finset.card_image_of_injective _ hinj
  have hdist := dist_toLocal_le_iff F own lp.1 lp.2
  have hite : (if dist own lp.1 ≤ dist own lp.2 then F.toLocal lp.1 else F.toLocal lp.2) =
      F.toLocal (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) :=
    (apply_ite F.toLocal _ _ _).symm
  have hpair : (a.image F.toLocal = {F.toLocal lp.1, F.toLocal lp.2}) ↔ a = {lp.1, lp.2} := by
    rw [← Finset.image_singleton F.toLocal, ← Finset.image_insert]
    exact (Finset.image_injective hinj).eq_iff
  have hmidset : (b.image F.toLocal = {Plane.midpoint (F.toLocal lp.1) (F.toLocal lp.2)}) ↔
      b = {Plane.midpoint lp.1 lp.2} := by
    rw [toLocal_midpoint, ← Finset.image_singleton F.toLocal]
    exact (Finset.image_injective hinj).eq_iff
  have hmid : F.toGlobal (Plane.midpoint (F.toLocal lp.1) (F.toLocal lp.2)) =
      Plane.midpoint lp.1 lp.2 := Frame.toLocal_toGlobal_midpoint F lp.1 lp.2
  have honly : a.card = 1 → F.toGlobal (onlyPoint (a.image F.toLocal)) = onlyPoint a := by
    intro h1
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.image_singleton, onlyPoint_singleton, onlyPoint_singleton, Frame.toGlobal_toLocal]
  simp only [ruleCoreLP, Finset.image_eq_empty, hcard, hdist, hite, hinj.eq_iff, hpair, hmidset]
  split_ifs <;> simp only [Prod.mk.injEq, Frame.toGlobal_toLocal, hmid, true_and]
  exact honly ‹_›

/-- The native rule of robot `i`, read back in global coordinates, is the explicit rule at some
longest pair of the occupied positions. -/
theorem native_rule_aware (adv : PlaneAdv n) (cfg : Variants.Gathering.TwoColourProgram.Config n)
    (i : Fin n) :
    ∃ lp : P × P, IsLongestPair (seenSet cfg) lp ∧
      ((awareLightRule (actualView adv cfg i)).1,
        (adv.frames i).toGlobal (awareLightRule (actualView adv cfg i)).2) = awareRuleLP cfg i lp := by
  set F := adv.frames i
  set l := longestPair (actualView adv cfg i).seen with hl
  have hne : (actualView adv cfg i).seen.Nonempty := by
    rw [seen_actual]
    exact Finset.Nonempty.image ⟨_, own_mem_seenSet cfg i⟩ _
  have hlp : IsLongestPair (seenSet cfg) (F.toGlobal l.1, F.toGlobal l.2) := by
    apply isLongestPair_image
    rw [← seen_actual]
    exact longestPair_spec _ hne
  refine ⟨(F.toGlobal l.1, F.toGlobal l.2), hlp, ?_⟩
  have h := ruleCoreLP_image F (cfg i).1 (cfg i).2 (support cfg A) (support cfg B)
    (F.toGlobal l.1, F.toGlobal l.2)
  simp only [Frame.toLocal_toGlobal] at h
  rw [awareLightRule, ruleCore_eq_ruleCoreLP, awarePointsOf_actual, awarePointsOf_actual,
    actual_own, actual_ownLight, Option.getD_some, ← hl, awareRuleLP]
  exact h

/-! ## The engine rounds -/

/-- Position and light projection of one actual engine round of the local-aware program. -/
theorem native_step_eq_aware (active : Set (Fin n)) (adv : PlaneAdv n)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (awarePlaneAlgorithm n))
      (planeState axes_lights_ssync.memory)) (i : Fin n) :
    (Common.step (PlaneAlgo.system axes_lights_ssync (awarePlaneAlgorithm n))
      (PlaneAlgo.algorithm axes_lights_ssync (awarePlaneAlgorithm n)) active adv cfg i).1 =
      if i ∈ active then
        (stopPoint (cfg i).1.1 ((adv.frames i).toGlobal
            (awareLightRule (actualView adv (fun j => (cfg j).1) i)).2) (adv.travel i) 1,
          (awareLightRule (actualView adv (fun j => (cfg j).1) i)).1)
      else (cfg i).1 := by
  by_cases hi : i ∈ active
  all_goals simp only [Common.step, hi, ↓reduceIte]
  rfl

/-- Every round of the native engine is a round of `IsAwareStep 1`. -/
theorem native_isAwareStep (active : Set (Fin n)) (adv : PlaneAdv n)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (awarePlaneAlgorithm n))
      (planeState axes_lights_ssync.memory)) :
    IsAwareStep 1 active adv.travel (fun j => (cfg j).1)
      (fun j => (Common.step (PlaneAlgo.system axes_lights_ssync (awarePlaneAlgorithm n))
        (PlaneAlgo.algorithm axes_lights_ssync (awarePlaneAlgorithm n)) active adv cfg j).1) where
  act := fun i hi => by
    obtain ⟨lp, hlp, heq⟩ := native_rule_aware adv (fun j => (cfg j).1) i
    refine ⟨lp, hlp, ?_⟩
    rw [native_step_eq_aware]
    simp only [hi, ↓reduceIte]
    rw [← heq]
  idle := fun i hi => by
    rw [native_step_eq_aware]
    simp only [hi, ↓reduceIte]
    rfl

end MobilityMatters.Survey.Gathering.TwoColourAwareNative
