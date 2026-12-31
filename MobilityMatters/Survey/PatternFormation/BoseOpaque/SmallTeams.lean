module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
Teams of at most two robots: the dispatcher keeps every robot in place, and n <= 2 distinct points are similar to any pattern of n distinct points.

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency).

| Source | Lean name | Status |
| --- | --- | --- |
| Bose2021Opaque Thm 7 (§6, p. 25), teams of at most two robots | `small_forms` | PROVED |
| (helper) the dispatcher stays when `F.card ≤ 2` | `small_rule_snd`, `small_rule_target` | PROVED |
| (helper) positions never change in such a run | `smallPh_step`, `small_inv` | PROVED |
| (helper) `n ≤ 2` distinct points are similar to any `n` distinct points | `small_similar` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

/-- With at most two pattern points the dispatcher keeps the robot in place (local coordinates). -/
theorem small_rule_snd {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : F.card ≤ 2) (v : OView n) :
    (runRule phaseTwo form F v).2 = v.own := by
  simp only [runRule, dispatch, hF, true_or, ↓reduceIte]
  rfl

/-- The global target of every Compute is the robot's own position in the held snapshot. -/
theorem small_rule_target {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : F.card ≤ 2) (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n (Fin 6)) (i : Fin n) :
    Fr.toGlobal (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2 =
      (cf i).1 := by
  rw [small_rule_snd phaseTwo form F hF]
  exact MobilityMatters.Plane.Frame.toGlobal_toLocal Fr (cf i).1

/-- A phase that holds only the robot's own position `p i`. -/
def SmallPh {n : ℕ} (p : Config n) (i : Fin n) : GPh n (Fin 6) → Prop
  | .idle => True
  | .looked _ _ cf => (cf i).1 = p i
  | .moving y => y = p i

/-- One event keeps the positions `p` and the phases that hold only `p`. -/
theorem smallPh_step {n : ℕ} (rule : Rule n)
    (hrule : ∀ (Fr : MobilityMatters.Plane.Frame) (cf : OSnap n (Fin 6)) (i : Fin n),
      Fr.toGlobal (rule (oview .unlimited (opaqueSight n) Fr cf i)).2 = (cf i).1)
    (p : Config n) (g : GS n (Fin 6)) (hpos : g.pos = p) (hph : ∀ i, SmallPh p i (g.ph i))
    (fr : Fin n → MobilityMatters.Plane.Frame) (tr : Fin n → ℝ) (e : Ev n P) :
    (gstep .unlimited (opaqueSight n) .rigid rule g fr tr e).pos = p ∧
      ∀ i, SmallPh p i ((gstep .unlimited (opaqueSight n) .rigid rule g fr tr e).ph i) := by
  cases e with
  | idle => exact ⟨hpos, hph⟩
  | look j =>
    simp only [gstep]
    split
    next heq =>
      refine ⟨hpos, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        show (cur g i).1 = p i
        simp only [cur, hpos]
      · simp only [Function.update_of_ne hij]
        exact hph i
    all_goals exact ⟨hpos, hph⟩
  | compute j =>
    simp only [gstep]
    split
    next Fr τ cf heq =>
      refine ⟨hpos, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        have hc : (cf i).1 = p i := by
          have := hph i
          rw [heq] at this
          exact this
        show Fr.toGlobal (rule (oview .unlimited (opaqueSight n) Fr cf i)).2 = p i
        rw [hrule]
        exact hc
      · simp only [Function.update_of_ne hij]
        exact hph i
    all_goals exact ⟨hpos, hph⟩
  | progress j q =>
    simp only [gstep]
    split
    next y heq =>
      have hy : y = p j := by
        have := hph j
        rw [heq] at this
        exact this
      split_ifs with hq
      · refine ⟨?_, hph⟩
        have hq' : q = p j := by
          rw [hpos, hy, segment_same] at hq
          exact hq
        show Function.update g.pos j q = p
        rw [hq', hpos, Function.update_eq_self]
      · exact ⟨hpos, hph⟩
    all_goals exact ⟨hpos, hph⟩
  | arrive j =>
    simp only [gstep]
    split
    next y heq =>
      have hy : y = p j := by
        have := hph j
        rw [heq] at this
        exact this
      refine ⟨?_, fun i => ?_⟩
      · show Function.update g.pos j y = p
        rw [hy, hpos, Function.update_eq_self]
      · by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          exact True.intro
        · simp only [Function.update_of_ne hij]
          exact hph i
    all_goals exact ⟨hpos, hph⟩

/-- In a run of the dispatcher with at most two pattern points, positions never change. -/
theorem small_inv {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : F.card ≤ 2) (p : Config n)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → MobilityMatters.Plane.Frame) (tr : ℕ → Fin n → ℝ)
    (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (h0 : g 0 = initial p) :
    ∀ t, (g t).pos = p ∧ ∀ i, SmallPh p i ((g t).ph i) := by
  intro t
  induction t with
  | zero =>
    rw [h0]
    exact ⟨rfl, fun _ => True.intro⟩
  | succ t ih =>
    rw [IsRun.step hrun t]
    exact smallPh_step _ (small_rule_target phaseTwo form F hF) p _ ih.1 ih.2 _ _ _

/-- The complex plane, as the plane of the robots. -/
noncomputable abbrev smE : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr

/-- The similarity `x ↦ p + z (x - u)`, read in the complex plane. -/
noncomputable def smAff (p u z : ℂ) (x : P) : P := smE (p + z * (smE.symm x - u))

theorem smAff_dist (p u z : ℂ) (x y : P) :
    dist (smAff p u z x) (smAff p u z y) = ‖z‖ * dist x y := by
  unfold smAff
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm,
    ← LinearIsometryEquiv.norm_map smE.symm (x - y), map_sub]
  rw [show p + z * (smE.symm x - u) - (p + z * (smE.symm y - u)) =
    z * (smE.symm x - smE.symm y) by ring, norm_mul]

/-- `n ≤ 2` distinct points are similar to any pattern of `n` distinct points. -/
theorem small_similar {n : ℕ} (F : Multiset P) (hF : F.card ≤ 2) (hn : F.card = n)
    (hnd : F.Nodup) (p : Config n) (hp : Function.Injective p) :
    MobilityMatters.Specs.SimilarTo p F := by
  obtain _ | _ | _ | m := n
  · have h0 : F = 0 := Multiset.card_eq_zero.1 hn
    refine ⟨id, ⟨1, one_pos, fun x y => by simp⟩, ?_⟩
    rw [h0, Multiset.map_zero]
    simp [strongSnapshot]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hn
    refine ⟨fun x => p 0 + (x - a), ⟨1, one_pos, fun x y => ?_⟩, ?_⟩
    · rw [dist_add_left, dist_sub_right, one_mul]
    · simp only [ha, Multiset.map_singleton, sub_self, add_zero]
      show Finset.univ.val.map p = {p 0}
      rw [Fin.univ_val_map]
      rfl
  · obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.1 hn
    have hne : u ≠ v := by
      rw [huv] at hnd
      simpa using hnd
    have hpq : p 0 ≠ p 1 := fun h => absurd (hp h) (by decide)
    have hUV : smE.symm v - smE.symm u ≠ 0 :=
      sub_ne_zero.2 (fun h => hne (smE.symm.injective h).symm)
    have hPQ : smE.symm (p 1) - smE.symm (p 0) ≠ 0 :=
      sub_ne_zero.2 (fun h => hpq (smE.symm.injective h).symm)
    let z := (smE.symm (p 1) - smE.symm (p 0)) / (smE.symm v - smE.symm u)
    refine ⟨smAff (smE.symm (p 0)) (smE.symm u) z,
      ⟨‖z‖, norm_pos_iff.2 (div_ne_zero hPQ hUV), smAff_dist _ _ _⟩, ?_⟩
    have h1 : smAff (smE.symm (p 0)) (smE.symm u) z u = p 0 := by
      unfold smAff
      rw [sub_self, mul_zero, add_zero]
      exact smE.apply_symm_apply (p 0)
    have h2 : smAff (smE.symm (p 0)) (smE.symm u) z v = p 1 := by
      unfold smAff
      rw [show smE.symm (p 0) + z * (smE.symm v - smE.symm u) = smE.symm (p 1) by
        simp only [z]; field_simp; ring]
      exact smE.apply_symm_apply (p 1)
    rw [huv]
    show Finset.univ.val.map p = (u ::ₘ v ::ₘ 0).map _
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, h1, h2, Fin.univ_val_map]
    rfl
  · exfalso
    omega

theorem small_forms {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : F.card ≤ 2) (hn : F.card = n) (hnd : F.Nodup) (p : Config n)
    (hp : Function.Injective p)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    (h0 : g 0 = initial p) :
    Survey.PatternFormation.GoalTerminating (fun t => (g t).pos) F := by
  have _hax := hax
  have hinv := small_inv phaseTwo form F hF p g fr tr ev hrun h0
  refine ⟨0, fun i t' _ => ?_, ?_⟩
  · show (g t').pos i = (g 0).pos i
    rw [(hinv t').1, (hinv 0).1]
  · have hs := small_similar F hF hn hnd p hp
    rw [← (hinv 0).1] at hs
    exact hs

end MobilityMatters.Survey.PatternFormation.BoseOpaque
