module

public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-! # Gathering: transfers between team classes of the uniform models

Since 6 Nov 2026 the generated models of the family `gathering` are
`Assemble.Plane.assembleT`: one program, uniform across teams, with the team supplied by the
instance.  The proofs of the family were written for the fixed-team assembler
`Assemble.Plane.assemble` and are carried over by the transfers of `Assemble/Plane.lean`
(`assembleT_questionT_of_question`, `assembleT_questionOnT_colours_of_questionOn`,
`assembleT_claim_exact_of_solver`, …), which land on an exact team `Bound.exact j`.  This
file turns those exact-team statements into the team classes of the generated obligations:

* in a model whose every instance has the team `j` (the rendezvous variants, team `two`), the
  class of all admitted teams (`Bound.finite`) **is** the exact team `j`
  (`claimT_finite_of_exact`, `questionOnT_finite_of_exact`,
  `colourComplexityIsT_finite_of_exact`);
* an impossibility at every exact team is one on every instance-free team class
  (`questionOnT_of_exact_teams`);
* a scoped impossibility on the instances of team `j` is the impossibility with the exact
  team `j` in the agent slot (`questionOnT_true_of_covers`,
  `assembleT_questionOnT_exact_of_team`).

**Composed engine (16 Nov 2026, task 90).** The four statements about the gathering models
(`assembleT_teamAt_two`, `assembleT_questionOnT_exact_of_team`, `assembleT_met_of_old_team`,
`assembleT_coloursAt_of_old`) were stated over the legacy `assembleT axes goal` and
`assemble axes goal` for an arbitrary axes record and goal.  They are now stated, with the same
names and arguments, over `composeT axes goal (partsOf axes goal) _` and
`compose axes goal (partsOf axes goal)` (the parts of the axes,
`Assemble/Plane/Assumptions/PartsOf.lean`), and proved from the parts-level transfers of
`ComposeFacts`.  The old statements are recovered,
and the equivalences proved, in `Assemble/Plane/RestateCheck.lean` (through
`SplitCheck.assemble_eq_compose` and `SplitCheck.assembleT_eq_composeT`).
-/

namespace MobilityMatters.Survey.Gathering.TeamClass

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf_access)

/-- If every exact team is impossible, then so is any instance-free team class.
The covered witness selects one team, and the bounds are restricted to it. -/
theorem questionOnT_of_exact_teams (M : Model) (a c b t : Bound M.World)
    (ha : a.InstanceFree)
    (h : ∀ j, QuestionOnT M (fun _ => True) (Bound.exact j) c b t) :
    QuestionOnT M (fun _ => True) a c b t := by
  rintro ⟨u, C, ⟨w₀, hw₀, _⟩, hc, hb, ht, hs⟩
  have hclass : ∀ w, a.teamIn C w (M.teamAt u w₀) := (Bound.teamIn_holds ha hw₀.2).2
  have hsub : ∀ w, (Covers M (Bound.exact (M.teamAt u w₀)) C u w ∧ True) →
      (Covers M a C u w ∧ True) := by
    intro w hw
    refine ⟨⟨hw.1.1, ?_⟩, trivial⟩
    rw [show M.teamAt u w = M.teamAt u w₀ from hw.1.2]
    exact hclass w
  apply h (M.teamAt u w₀)
  refine ⟨u, C, ⟨w₀, ⟨hw₀.1, rfl⟩, trivial⟩, hc.mono hsub, hb.mono hsub,
    ht.mono hsub, fun w hw => hs w (hsub w hw)⟩

section OneTeam

variable {M : Model} {j : ℕ} (hj : ∀ u w, M.teamAt u w = j)
include hj

/-- When every instance has the team `j`, the class of all admitted teams is the exact
team `j`. -/
theorem covers_finite_iff_exact (C : ℕ) (u : M.Algo) (w : M.World) :
    Covers M .finite C u w ↔ Covers M (Bound.exact j) C u w :=
  ⟨fun h => ⟨h.1, hj u w⟩, fun h => ⟨h.1, trivial⟩⟩

/-- When every instance has the team `j` (`hj`), an upper bound claim for the exact team `j` gives
the claim for the class of all admitted teams, with the same bounds `c`, `b` and `t`. Used for
two-robot rows, for example in `FcomAlg5Solves` and `HeribanTwoLightsSolves`. -/
theorem claimT_finite_of_exact {c b t : Bound M.World}
    (h : ClaimT M (Bound.exact j) c b t) : ClaimT M .finite c b t := by
  obtain ⟨u, C, hm⟩ := h
  exact ⟨u, C, hm.congr fun w => (covers_finite_iff_exact hj C u w).symm⟩

/-- When every instance has the team `j` (`hj`), an impossibility on the instances satisfying `P` for
the exact team `j` holds for the class of all admitted teams, with the same `P`, `c`, `b` and `t`.
Used for two-robot rows, for example in `TwoRobotMirror` and `TwoRobotNormalised`. -/
theorem questionOnT_finite_of_exact {P : M.World → Prop} {c b t : Bound M.World}
    (h : QuestionOnT M P (Bound.exact j) c b t) : QuestionOnT M P .finite c b t := by
  rintro ⟨u, C, hm⟩
  exact h ⟨u, C, hm.congr fun w => and_congr_left' (covers_finite_iff_exact hj C u w)⟩

/-- When every instance has the team `j` (`hj`), a colour complexity `c` for the exact team `j` is
also the colour complexity for the class of all admitted teams. The upper half is `claimT_finite_of_exact`;
the lower half moves the covered instances through `covers_finite_iff_exact`. -/
theorem colourComplexityIsT_finite_of_exact {c : ℕ}
    (h : ColourComplexityIsT M c (Bound.exact j)) : ColourComplexityIsT M c .finite := by
  refine ⟨claimT_finite_of_exact hj h.1, fun u C hin hs => ?_⟩
  have e := covers_finite_iff_exact hj C u
  obtain ⟨w, hw, hc⟩ := h.2 u C (let ⟨w, hw⟩ := hin; ⟨w, (e w).1 hw⟩)
    (fun w hw => hs w ((e w).2 hw))
  exact ⟨w, (e w).2 hw, hc⟩

end OneTeam

/-- In a uniform model of a team-two variant, every instance has the team two. -/
theorem assembleT_teamAt_two (axes : PlaneAxes) (goal : PlaneGoal) (hg : goal.team = .two)
    (u : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo)
    (w : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World) :
    (composeT axes goal (partsOf axes goal) (memoryOf_access _)).teamAt u w = 2 := by
  have h := w.2.1
  rw [hg] at h
  exact h

/-- A precondition that every covered instance meets can be dropped. -/
theorem questionOnT_true_of_covers {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (hP : ∀ u C w, Covers M a C u w → P w) (h : QuestionOnT M P a c b t) :
    QuestionOnT M (fun _ => True) a c b t := by
  rintro ⟨u, C, hm⟩
  exact h ⟨u, C, hm.congr fun w =>
    ⟨fun hw => ⟨hw.1, hP u C w hw.1⟩, fun hw => ⟨hw.1, trivial⟩⟩⟩

/-- **A fixed-team impossibility on the instances of team `j`** (the scoped rows) is the
uniform impossibility with the exact team `j` in the agent slot. -/
theorem assembleT_questionOnT_exact_of_team (axes : PlaneAxes) (goal : PlaneGoal) (j : ℕ)
    (c b t : Bound (compose axes goal (partsOf axes goal)).World)
    (hq : QuestionOn (compose axes goal (partsOf axes goal))
      (fun w => (compose axes goal (partsOf axes goal)).team w = j)
      .finite .finite .finite .finite) :
    QuestionOnT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (fun _ => True)
      (Bound.exact j) c b t :=
  questionOnT_true_of_covers (fun _ _ _ hw => hw.2)
    (composeT_questionOnT_of_questionOn (partsOf axes goal) (memoryOf_access _) _ j c b t hq)

/-- A fixed-team witness that the goal is met on an instance of team `j` is one for the
uniform model, with the exact team `j` in the agent slot. -/
theorem assembleT_met_of_old_team (axes : PlaneAxes) (goal : PlaneGoal) (j : ℕ)
    (alg : (compose axes goal (partsOf axes goal)).Algo)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits alg w) (hj : w.1.1 = j)
    (hs : (compose axes goal (partsOf axes goal)).Solves alg w) :
    QuestionOnT.Met (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (fun _ => True)
      (Bound.exact j) := by
  have ha : alg.1 = j := hw.trans hj
  obtain ⟨u, C, w', hc, _, hs'⟩ :=
    composeT_met_exact_of_old (partsOf axes goal) (memoryOf_access _) alg w hw hs
  exact ⟨u, C, w', ⟨hc.1, hc.2.trans ha⟩, trivial, hs'⟩

/-- **A colour complexity from its two halves**: a uniform program with at most `q + 1`
colours on the team class, and no uniform program with at most `q` colours on it. -/
theorem colourComplexityIsT_of_claim_question {M : Model} {a : Bound M.World} {q : ℕ}
    (hup : ClaimT M a (Bound.atMost (fun _ => q + 1)) .finite .finite)
    (hlow : QuestionOnT M (fun _ => True) a (Bound.atMost (fun _ => q)) .finite .finite) :
    ColourComplexityIsT M (q + 1) a := by
  refine ⟨hup, fun u C hin hs => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨w₀, hw₀⟩ := hin
  exact hlow ⟨u, C, ⟨w₀, hw₀, trivial⟩, fun w hw => Nat.lt_succ_iff.mp (hn w hw.1), trivial,
    trivial, fun w hw => hs w hw.1⟩

/-- **A smaller palette exists in the uniform model**: the uniformization of an admitted
fixed-team program covers the same instance with the same palette. -/
theorem assembleT_coloursAt_of_old (axes : PlaneAxes) (goal : PlaneGoal)
    (alg : (compose axes goal (partsOf axes goal)).Algo)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits alg w) :
    ∃ u : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo,
      Covers (composeT axes goal (partsOf axes goal) (memoryOf_access _)) .finite 0 u w ∧
      (composeT axes goal (partsOf axes goal) (memoryOf_access _)).coloursAt u w =
        (compose axes goal (partsOf axes goal)).colours alg := by
  let u : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo :=
    (partsOf axes goal).uniformOf (memoryOf_access _) alg
  refine ⟨u, ⟨composeT_admits (partsOf axes goal) (memoryOf_access _) u w, trivial⟩, ?_⟩
  change (compose axes goal (partsOf axes goal)).colours
    (uniformRun axes goal ((partsOf axes goal).readings axes goal)
      ((partsOf axes goal).admitsIdle axes goal (memoryOf_access _)) u () w.1.1) = _
  rw [show w.1.1 = alg.1 from hw.symm]
  exact congrArg _ ((partsOf axes goal).uniformRun_ofProgram (memoryOf_access _) alg)

end MobilityMatters.Survey.Gathering.TeamClass
