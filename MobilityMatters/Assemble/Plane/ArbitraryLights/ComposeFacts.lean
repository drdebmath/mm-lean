module

public import MobilityMatters.Assemble.Plane.ArbitraryLights.Compose
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-! # Round solver facts for the arbitrary-light composed model -/
namespace MobilityMatters.Assemble.PlaneArbitraryLights.Compose
open MobilityMatters.Assemble.Plane MobilityMatters.Plane MobilityMatters.Formalization

/-- In the round branch, solving means meeting the parts' goal on every admitted run. -/
theorem solves_iff_runs (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts)
    (hne : ¬ (X.readings axes goal).events)
    (u : (composeT axes goal X).Algo) (w : (composeT axes goal X).World) :
    (composeT axes goal X).Solves u w ↔
      ∀ e : PlaneRun axes ((u.1.run w.1.base.1).at w.1.base.2.pattern),
        Admitted axes (X.readings axes goal) (u.1.run w.1.base.1) w.1 rfl e →
          (X.readings axes goal).goalRun _ _ e w.1.base.2.pattern := by
  change (if (X.readings axes goal).events then _ else _) ↔ _
  rw [ite_eq_right hne]

/-- A bounded-palette uniform solver supplies the team-aware claim. -/
theorem claimT_of_solves (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts)
    (u : (composeT axes goal X).Algo) (q : ℕ) (w₀ : (composeT axes goal X).World)
    (hc : ∀ w, (composeT axes goal X).coloursAt u w ≤ q)
    (hs : ∀ w, (composeT axes goal X).Solves u w) :
    ClaimT (composeT axes goal X) .finite (Bound.atMost (fun _ => q)) .finite .finite :=
  ⟨u, 0, ⟨w₀, trivial, trivial⟩, fun w _ => hc w, trivial, trivial, fun w _ => hs w⟩

/-- A program meeting the readings on every round run solves its team's instances. -/
theorem solves_of_runs (axes : PlaneAxes) (goal : PlaneGoal) (X : Compose.Parts)
    {k : ℕ} (p : PlaneProgram axes k)
    (hu : ∀ j, TeamOk goal.team j → X.Admissible axes goal
      ((PlaneUniformProgram.ofProgram p).run j))
    (H : ∀ (F : Multiset P) (e : PlaneRun axes (p.at F)),
      (X.readings axes goal).sched _ _ e → (X.readings axes goal).frames _ _ e →
      (X.readings axes goal).faults _ _ e → (X.readings axes goal).goalRun _ _ e F)
    (w : (composeT axes goal X).World) (hw : w.1.base.1 = k)
    (hev : ¬ (X.readings axes goal).events) :
    (composeT axes goal X).Solves ⟨PlaneUniformProgram.ofProgram p, hu⟩ w := by
  obtain ⟨⟨⟨k', inst⟩, init⟩, hwf⟩ := w
  change k' = k at hw
  subst hw
  apply (solves_iff_runs axes goal X hev _ _).2
  show ∀ e : PlaneRun axes (((PlaneUniformProgram.ofProgram p).run k').at inst.pattern),
    Admitted axes (X.readings axes goal) ((PlaneUniformProgram.ofProgram p).run k')
      ⟨⟨k', inst⟩, init⟩ rfl e → (X.readings axes goal).goalRun _ _ e inst.pattern
  rw [PlaneUniformProgram.run_ofProgram]
  rintro e ⟨-, hs, hf, hfl⟩
  exact H _ e hs hf hfl


/-- Codes the program's initial light without using the legacy assembler. -/
def lightCode (access : MobilityMatters.Common.LightAccess) {c : ℕ} (l : planeLight access c) : ℕ := by
  cases access
  · exact 0
  · exact l.val
  · exact l.val
  · exact l.val

/-- The program's initial colour survives its natural-number encoding. -/
theorem lightOfNat_lightCode (a : MobilityMatters.Common.LightAccess) (c : ℕ)
    (fallback x : planeLight a c) :
    lightOfNat a c fallback (lightCode a x) = x := by
  cases a
  · rfl
  all_goals
    apply Fin.ext
    simp [lightOfNat, lightCode, Nat.mod_eq_of_lt (x : Fin c).isLt]

/-- Embed a well-formed composed world with the program's initial colour. -/
noncomputable def liftWorld {axes : PlaneAxes} {goal : PlaneGoal} (X : Plane.Compose.Parts)
    (h : X.memory.access = axes.memory.access) (u : PlaneUniformProgram axes)
    (w : (Plane.Compose.composeT axes goal X h).World) :
    (composeT axes goal X).World :=
  ⟨⟨w.1, fun _ => lightCode axes.memory.access u.initLight⟩, w.2⟩

/-- Lifting preserves the base instance exactly. -/
theorem liftWorld_base {axes : PlaneAxes} {goal : PlaneGoal} (X : Plane.Compose.Parts)
    (h : X.memory.access = axes.memory.access) (u : PlaneUniformProgram axes)
    (w : (Plane.Compose.composeT axes goal X h).World) :
    (liftWorld X h u w).1.base = w.1 := rfl


/-- The embedded arbitrary-light world starts in exactly the base configuration. -/
theorem initialConf_liftWorld {axes : PlaneAxes} {goal : PlaneGoal} (X : Plane.Compose.Parts)
    (h : X.memory.access = axes.memory.access) (u : PlaneUniformProgram axes)
    (w : (Plane.Compose.composeT axes goal X h).World) (F : Multiset P) :
    initialConf axes ((u.run w.1.1).at F) (liftWorld X h u w).1 rfl =
      PlaneInstance.initialConf axes ((u.run w.1.1).at F) rfl w.1.2 := by
  funext i
  simp only [initialConf, PlaneInstance.initialConf, liftWorld]
  congr 2
  exact lightOfNat_lightCode _ _ _ _

end MobilityMatters.Assemble.PlaneArbitraryLights.Compose
