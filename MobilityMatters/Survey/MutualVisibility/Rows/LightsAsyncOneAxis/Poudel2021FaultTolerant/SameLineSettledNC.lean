module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0)

| source | Lean name | status |
|---|---|---|
| Lemma 5.1, same start line | `same_line_final` | STATED ONLY |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SameLineSettledNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC

/-- A moved robot of the same start line is settled at an unblocked `Off` Look. -/
theorem same_line_final {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (hsafe : ∀ s, NoCollisionOn Finset.univ (r.posAt s))
    (hseen : ∀ (c : Config k), Function.Injective c → ∀ i j : Fin k, j ≠ i →
      ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ (m = j ∨ c m ∈ openSegment ℝ (c i) (c j)) ∧
        ∃ α : ℝ, 1 ≤ α ∧ c j = c i + α • (c m - c i))
    (hrecord : ∀ t i, r.posAt t i ≠ inst.start i →
      ∃ s < t, ∃ σ : ℝ, NcRec r s σ i ∧
        ¬ blocked (inst.start i) (gview (ncC r s) i) ∧
        r.posAt t i ∈ segment ℝ (inst.start i) (NcD r s σ i)) :
    ∀ s i j, colAt r s i = cOff → ¬ blocked (inst.start i) (gview (ncC r s) i) →
      inst.start i 1 = inst.start j 1 → i ≠ j → r.posAt s j ≠ inst.start j →
        colAt r s j = cFinal := by
  classical
  have hstepNC : StepRuleNC r := hstep
  have hheight : ∀ t a b, inst.start a 1 < inst.start b 1 →
      r.posAt t a 1 < r.posAt t b 1 := by
    intro t a b hab
    by_cases hb : r.posAt t b = inst.start b
    · rw [hb]
      exact (nc_below inst r d hadm hstepNC t a).trans_lt hab
    · obtain ⟨u, hut, σ, hR, -, hseg⟩ := hrecord t b hb
      have ha := (nc_below inst r d hadm hstepNC u a).trans_lt hab
      exact (nc_mono_le inst r d hadm hstepNC hut.le a).trans_lt
        ((nc_strip r hR hseg hb).2 a ha)
  have hxne : ∀ {a b : Fin k}, a ≠ b → inst.start a 1 = inst.start b 1 →
      inst.start a 0 ≠ inst.start b 0 := by
    intro a b hab hy hx
    exact hab (hinj (Geometry.g_ext hx hy))
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j hiOff hiNb hline hij hjmove
    by_contra hjnot
    have hiStart : ∀ t ≤ s, r.posAt t i = inst.start i := by
      intro t ht
      exact (nf_off_all inst r d hadm hstepNC t i
        (nf_off_before r hstepNC ht hiOff)).1
    have hi := hiStart s le_rfl
    obtain ⟨u, hus, σj, hRj, -, hsegj⟩ := hrecord s j hjmove
    have hjStrip := nc_strip r hRj hsegj hjmove
    have hjSouth : r.posAt s j 1 < r.posAt s i 1 := by
      rw [hi, hline]
      exact hjStrip.1
    have hinjNow : Function.Injective (r.posAt s) := by
      intro a b hab
      by_contra hne
      have hc := hsafe s
      unfold NoCollisionOn at hc
      exact hc a (by simp) b (by simp) hne hab
    obtain ⟨w, hwi, hwSee, hwRay, -⟩ := hseen (r.posAt s) hinjNow i j hij.symm
    have hwSouth : r.posAt s w 1 < r.posAt s i 1 := by
      rcases hwRay with he | hseg
      · rwa [he]
      · exact (openSegment_coord_lt hseg hjSouth).2
    have hwFinal : colAt r s w = cFinal := by
      by_contra hnf
      apply hiNb
      refine ⟨ncC r s w, ?_, hnf⟩
      unfold southL
      rw [Finset.mem_filter]
      refine ⟨(mem_gview (ncC r s) i _).2 ⟨w, Or.inr ⟨hwi, hwSee⟩, rfl⟩, ?_⟩
      change r.posAt s w 1 < inst.start i 1
      simpa only [hi] using hwSouth
    have hwj : w ≠ j := by
      intro he
      apply hjnot
      simpa only [he] using hwFinal
    have hwseg := hwRay.resolve_left hwj
    have hjBelowW := (openSegment_coord_lt hwseg hjSouth).1
    have hwline : inst.start w 1 = inst.start j 1 := by
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        have hiw : inst.start i 1 < inst.start w 1 := by rwa [hline]
        exact (not_lt_of_ge hwSouth.le) (hheight s i w hiw)
      · apply le_of_not_gt
        intro h
        exact (not_lt_of_ge hjBelowW.le) (hheight s w j h)
    have hwu : r.posAt u w = inst.start w := by
      by_contra hne
      obtain ⟨a, -, σ, hR, -, hseg⟩ := hrecord u w hne
      have hSouth := (nc_strip r hR hseg hne).1
      rw [hwline] at hSouth
      exact (not_lt_of_ge hjBelowW.le)
        ((nc_mono_le inst r d hadm hstepNC hus.le w).trans_lt (hjStrip.2 w hSouth))
    have hwmove : r.posAt s w ≠ inst.start w := by
      intro he
      have hlt := hwSouth
      rw [he, hi, hwline, hline] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨v, hvs, σw, hRw, hwNb, hsegw⟩ := hrecord s w hwmove
    have hiu := hiStart u hus.le
    have hiv := hiStart v hvs.le
    have hiuj : r.posAt u i 1 = inst.start j 1 := by rw [hiu, hline]
    have hivw : r.posAt v i 1 = inst.start w 1 := by rw [hiv, hline, hwline]
    have hwuj : r.posAt u w 1 = inst.start j 1 := by rw [hwu, hwline]
    have hjxne := hxne hij.symm hline.symm
    have hwjxne := hxne hwj hwline
    have hwixne := hxne hwi (hwline.trans hline.symm)
    have hsidej := destNCσ_side σj hRj.1 (inst.start j) (gview (ncC r u) j)
      (r.posAt s j) hsegj
    have hsidew := destNCσ_side σw hRw.1 (inst.start w) (gview (ncC r v) w)
      (r.posAt s w) hsegw
    have hjMovedAtV : r.posAt v j ≠ inst.start j := by
      intro hjv
      have hjvw : r.posAt v j 1 = inst.start w 1 := by rw [hjv, hwline]
      rcases lt_or_gt_of_ne hjxne with hji | hijx
      · have hσj := nc_side_right r hRj i hiuj (by rwa [hiu])
        rw [hσj] at hsidej
        have hjx : r.posAt s j 0 < r.posAt s i 0 := by
          rw [hi]
          linarith only [hsidej, hji]
        have hwx : r.posAt s w 0 < inst.start i 0 := by
          have h := (openSegment_coord_lt hwseg hjx).2
          rwa [hi] at h
        have hjw : inst.start j 0 < inst.start w 0 := by
          rcases lt_or_gt_of_ne hwjxne with h | h
          · have hσ := nc_side_left r hRj w hwuj (by rwa [hwu])
            linarith only [hσ, hσj]
          · exact h
        have hwi' : inst.start w 0 < inst.start i 0 := by
          rcases lt_or_gt_of_ne hwixne with h | h
          · exact h
          · have hσ := nc_side_left r hRw i hivw (by rwa [hiv])
            rw [hσ] at hsidew
            linarith only [hsidew, hwx, h]
        have hσwi := nc_side_right r hRw i hivw (by rwa [hiv])
        have hσwj := nc_side_left r hRw j hjvw (by rwa [hjv])
        linarith only [hσwi, hσwj]
      · have hσj := nc_side_left r hRj i hiuj (by rwa [hiu])
        rw [hσj] at hsidej
        have hjx : r.posAt s i 0 < r.posAt s j 0 := by
          rw [hi]
          linarith only [hsidej, hijx]
        have hwx : inst.start i 0 < r.posAt s w 0 := by
          obtain ⟨α, hα, -, hcoord⟩ := openSegment_coord hwseg
          have hmul := mul_pos hα (sub_pos.mpr hjx)
          have hx := hcoord 0
          rw [hi] at hmul hx
          nlinarith only [hmul, hx]
        have hwj' : inst.start w 0 < inst.start j 0 := by
          rcases lt_or_gt_of_ne hwjxne with h | h
          · exact h
          · have hσ := nc_side_right r hRj w hwuj (by rwa [hwu])
            linarith only [hσ, hσj]
        have hiw : inst.start i 0 < inst.start w 0 := by
          rcases lt_or_gt_of_ne hwixne with h | h
          · have hσ := nc_side_right r hRw i hivw (by rwa [hiv])
            rw [hσ] at hsidew
            linarith only [hsidew, hwx, h]
          · exact h
        have hσwi := nc_side_left r hRw i hivw (by rwa [hiv])
        have hσwj := nc_side_right r hRw j hjvw (by rwa [hjv])
        linarith only [hσwi, hσwj]
    have hjFinal := ih v hvs w j hRw.2.2.2.1 hwNb hwline hwj hjMovedAtV
    have hmono := colour_mono inst r d hadm hstep hvs.le j
    rw [hjFinal] at hmono
    exact hjnot (pf_final_max hmono)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SameLineSettledNC

