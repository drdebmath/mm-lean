module

public import MobilityMatters.Survey.PatternSequences.LightsAsyncBinding
public import MobilityMatters.Survey.PatternSequences.Lights.Switch
public import MobilityMatters.Survey.PatternSequences.Lights.AsymmetricColours
public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricSetUp
public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPhases
public import MobilityMatters.Survey.PatternSequences.Lights.Mixed
public import MobilityMatters.Survey.PatternSequences.Lights.ClassRank

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S7: the assembly of Theorem 17 and the colour count

Hub task #6870.  This file joins the pieces S2 to S6 into [Das2020Luminous] Theorem 17 (p. 90595)
on the class `Feasible` of `model_lights_async` (hub task #6844), and into the colour bound of
`Theorem17Colours`.  It has no new geometry.

**By a different algorithm.**  The theorem says what the robots can do, and it is proved here with
the rules of this library.  Algorithms 1 to 13 of the source are NOT FORMALISED; the gaps found in
them are listed in `SymmetricDesign.lean`, `Central.lean` and `Asymmetric.lean`.

**The cases** (§IV-A to H, §IV-I, §IV-J, §VI; the merge is §IV-K, p. 90595).
* `q(Γ) = 1`: the rule of `AsymmetricColours.lean`.
* `q(Γ) > 1`, no pattern is central: `SymmetricDesign.lean`, with `Ranks` (`ranks`), `PlansExist`
  (`plansExist`), `Counts` (`counts`), `SetUps` (`setUps`) and `Phases` (`phases_of_shows` with
  `shows_formed`) all discharged here (`phases`, `target`, `targetColours`).
* `q(Γ) > 1`, all patterns are central: `Central.lean` (`centralTarget`, `centralColours`).
* `q(Γ) > 1`, both kinds: `Mixed.lean` (`mixedTarget`, `mixedColours`).

**The order of the quantifiers.**
* In `Theorem17` the protocol is fixed before the instance and reads only the sequence.  The three
  cases with `q(Γ) > 1` differ by the sequence, so the protocol can choose among them (`symRule`).
  But `q(Γ)` belongs to the start.  So `rule17` is one rule that finds out whether `q(Γ) = 1` from
  the first *Looks* (`Switch.lean`, `side17`).
* In `Theorem17Colours` the constant `K` is fixed first (`K = 8`) and the rule is chosen **after the
  instance**.  This is not one uniform algorithm: the palette, and also the plan of the rule, depend
  on the start.  No colour bound is claimed for the protocol of `theorem17`: its palette is that of
  both rules together, and the parts for `q(Γ) > 1` have a palette that depends on the largest
  pattern and not on `α`.

**The rules read less than the engine shows.**  The robots of the source do not see how many robots
of one colour share a point (p. 90580, footnote 1).  `Theorem17` and `Theorem17Colours` do not say
this, since the engine's view has the marks.  So the results to cite are `rule17_spec` and
`rule17Colours`, which also state `ReadsPairs`.

**Small teams.**  A feasible instance has at least three robots (`three_le_team`), so `n = 0, 1, 2`
lie outside the class.  With at most two robots all patterns allowed would be similar, and
`SeqInstance.consecutive` excludes that.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Theorem 17, p. 90595 | `theorem17`; with `ReadsPairs`: `rule17_spec` | PROVED on `Feasible`, by a different algorithm |
| eq. (1), p. 90595, with `max (α(Γ)) (α(S))` for `α(S)` | `theorem17Colours`; with `ReadsPairs`: `rule17Colours` | PROVED on `Feasible`, `K = 8`, OFF counted, the rule chosen after the instance |
| eq. (1) as printed | `LightsAsyncModel.eq1_false` | REFUTED there |
| row `obligation_Das2020Luminous_lights_async_0` | `row0` | PROVED for `model_lights_async` (not booked by this task) |
| §IV-A to H, `q(Γ) > 1`, `S` non-central | `target`, `targetColours` | PROVED (`α(Γ) + μ(S) + 3` colours) |
| §IV-I, `S` central | `centralTarget`, `centralColours` | PROVED (`α(Γ) + μ(S) + 3` colours) |
| §VI, mixed sequences | `mixedTarget`, `mixedColours` | PROVED (`max (α(Γ)) (α(S)) + μ(S) + 8` colours) |
| §IV-J, Lemma 16, p. 90595, `q(Γ) = 1` | `AsymmetricColours.asym_colours` | PROVED there (`max (α(Γ)) (α(S)) + μ(S) + 6` colours) |
| §IV-K, p. 90595, the merge of `q(Γ) = 1` and `q(Γ) > 1` | `rule17`, `rule17_solves` | PROVED, for our rules |
| teams of at most two robots | `three_le_team` | PROVED: not in the class |
| Algorithms 1 to 13 as printed | none | NOT FORMALISED |
| one-point patterns with `q(Γ) > 1`; one pattern (`m = 1`) | none | NOT FORMALISED (outside `Feasible`, `SeqInstance`) |
| Theorem 18, p. 90596 | none | NOT STATED: `α` of central patterns is not settled (#6844) |

Import closure: above 60, by the coordinator's ruling of 24 Dec 2026 on #6870 (pure assembly).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Assembly

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

open Classical

/-! ## The hypotheses of S4 to S6 are discharged -/

/-- The phases of design B (S4). -/
theorem phases : SymmetricDesign.Phases :=
  SymmetricPhases.phases_of_shows fun _ _ _ p q S => SymmetricDesign.shows_formed p q S

/-- S4: `q(Γ) > 1` and no central pattern. -/
theorem target : SymmetricDesign.Target :=
  SymmetricDesign.target_of SymmetricDesign.ranks SymmetricDesign.plansExist SymmetricDesign.counts
    SymmetricDesign.setUps phases

/-- S4 with the colour bound. -/
theorem targetColours : SymmetricDesign.TargetColours :=
  SymmetricDesign.targetColours_of SymmetricDesign.ranks SymmetricDesign.plansExist
    SymmetricDesign.counts SymmetricDesign.setUps phases

/-- S5: `q(Γ) > 1` and only central patterns. -/
theorem centralTarget : Central.CentralTarget :=
  Central.centralTarget_of SymmetricDesign.ranks SymmetricDesign.plansExist phases

/-- S5 with the colour bound. -/
theorem centralColours : Central.CentralColours :=
  Central.centralColours_of SymmetricDesign.ranks SymmetricDesign.plansExist phases

/-- S6: `q(Γ) > 1`, central and non-central patterns. -/
theorem mixedTarget : Mixed.MixedTarget := Mixed.mixedTarget_of SymmetricDesign.ranks

/-- S6 with the colour bound. -/
theorem mixedColours : Mixed.MixedColours := Mixed.mixedColours_of SymmetricDesign.ranks

/-! ## Small teams -/

/-- Two sets of two points are similar. -/
theorem directSim_of_card_two {V W : Finset P} (hV : V.card = 2) (hW : W.card = 2) :
    DirectSim V W := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hV
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hW
  have h1 : pgC b - pgC a ≠ 0 := sub_ne_zero.2 fun h => hab (pgC_injective h).symm
  have h2 : pgC v - pgC u ≠ 0 := sub_ne_zero.2 fun h => huv (pgC_injective h).symm
  refine SymmetricDesign.Fan.directSim_iff.2 ⟨(pgC v - pgC u) / (pgC b - pgC a),
    div_ne_zero h2 h1, pgC u - (pgC v - pgC u) / (pgC b - pgC a) * pgC a, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  congr 1
  · ring
  · congr 1; field_simp; ring

/-- The start of a feasible instance is not empty. -/
theorem start_nonempty {w : SeqWorld} (hw : Feasible w) : (startSet w).Nonempty := by
  have h := (Finset.card_pos.2 (w.2.2.nonempty ⟨0, w.2.2.length⟩)).trans_le (hw.size _)
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, h⟩)⟩

/-- **A feasible instance has at least three robots**: `n = 0, 1, 2` lie outside the class. -/
theorem three_le_team {w : SeqWorld} (hw : Feasible w) : 3 ≤ w.1 := by
  by_cases hq : symQ (startSet w) = 1
  · exact AsymmetricColours.three_le w.2.2 hw.size hq
  · by_contra hn
    have h2 : ∀ i, (w.2.2.seq i).card = 2 := fun i => by
      have h1 := Finset.card_pos.2 (w.2.2.nonempty i)
      have h2 := hw.size i
      have h3 : (w.2.2.seq i).card ≠ 1 := fun h => hq (hw.point i h)
      omega
    exact w.2.2.consecutive ⟨0, w.2.2.length⟩ (directSim_of_card_two (h2 _) (h2 _))

/-! ## The colour bound -/

/-- **The colour bound, as a statement about rules**: for every feasible instance there is a rule
that reads only the pairs of a point and a colour, has at most
`max (α(Γ)) (α(S)) + μ(S) + 8` colours and performs the sequence. -/
theorem rule17Colours (w : SeqWorld) (hw : Feasible w) : ∃ A : RuleProg, A.ReadsPairs ∧
    A.c ≤ max (alpha (startSet w)) (alphaS w.2.2.seq) + muS w.2.2.seq + 8 ∧
      SolvesAbs A.R A.off w := by
  have hm := le_max_left (alpha (startSet w)) (alphaS w.2.2.seq)
  by_cases hq : symQ (startSet w) = 1
  · obtain ⟨A, h1, h2⟩ := AsymmetricColours.asym_colours
    exact ⟨A w.2.2.data, h1 _, (h2 w hw hq).1.trans (by omega), (h2 w hw hq).2⟩
  have hq : 1 < symQ (startSet w) := by
    have := one_le_symQ (start_nonempty hw); omega
  by_cases hn : ∀ i, ¬ Central (w.2.2.seq i)
  · obtain ⟨A, h1, h2, h3⟩ := targetColours w hw hq hn
    exact ⟨A, h1, h2.trans (by omega), h3⟩
  by_cases hc : ∀ i, Central (w.2.2.seq i)
  · obtain ⟨A, h1, h2, h3⟩ := centralColours w hw hq hc
    exact ⟨A, h1, h2.trans (by omega), h3⟩
  · exact mixedColours w hw hq ⟨by_contra fun h => hn fun i hi => h ⟨i, hi⟩, not_forall.1 hc⟩

/-- **The colours of Theorem 17**, eq. (1) of the source with `max (α(Γ)) (α(S))`: the constant is
`8`, and the program is chosen after the instance. -/
theorem theorem17Colours : Theorem17Colours :=
  theorem17Colours_iff_rule.2 ⟨8, fun w hw =>
    let ⟨A, _, h2, h3⟩ := rule17Colours w hw
    ⟨A, h2, h3⟩⟩

/-! ## One protocol for all instances -/

/-- The rule for the starts with `q(Γ) > 1`, chosen by the sequence alone. -/
def symRule (S : SeqData) : RuleProg :=
  if ∀ i, ¬ Central (S.2 i) then target.choose S
  else if ∀ i, Central (S.2 i) then centralTarget.choose S
  else mixedTarget.choose S

theorem symRule_readsPairs (S : SeqData) : (symRule S).ReadsPairs := by
  unfold symRule
  split_ifs
  · exact target.choose_spec.1 S
  · exact centralTarget.choose_spec.1 S
  · exact mixedTarget.choose_spec.1 S

theorem symRule_solves (w : SeqWorld) (hw : Feasible w) (hq : 1 < symQ (startSet w)) :
    SolvesAbs (symRule w.2.2.data).R (symRule w.2.2.data).off w := by
  by_cases hn : ∀ i, ¬ Central (w.2.2.seq i)
  · rw [show symRule w.2.2.data = target.choose w.2.2.data from ite_eq_left hn]
    exact target.choose_spec.2 w hw hq hn
  by_cases hc : ∀ i, Central (w.2.2.seq i)
  · rw [show symRule w.2.2.data = centralTarget.choose w.2.2.data from
      (ite_eq_right hn).trans (ite_eq_left hc)]
    exact centralTarget.choose_spec.2 w hw hq hc
  · rw [show symRule w.2.2.data = mixedTarget.choose w.2.2.data from
      (ite_eq_right hn).trans (ite_eq_right hc)]
    exact mixedTarget.choose_spec.2 w hw hq
      ⟨by_contra fun h => hn fun i hi => h ⟨i, hi⟩, not_forall.1 hc⟩

/-- The two rules of the switch: `true` for `q(Γ) = 1`, `false` for `q(Γ) > 1`. -/
def parts17 (S : SeqData) : Bool → RuleProg
  | true => AsymmetricColours.colProg S
  | false => symRule S

/-- The property of the start that chooses the rule: `q = 1`. -/
def side17 (V : Finset P) : Bool := decide (symQ V = 1)

/-- Direct similarities keep `q`. -/
theorem side17_inv : Switch.Inv side17 := fun V hV r hr θ b => by
  unfold side17; rw [Das2015.symQ_dirSim hV hr θ b]

/-- **The protocol of Theorem 17**, as a rule: it reads the sequence only. -/
def rule17 (S : SeqData) : RuleProg := Switch.switch (parts17 S) side17 side17_inv

/-- The protocol reads only the pairs of a point and a colour. -/
theorem rule17_readsPairs (S : SeqData) : (rule17 S).ReadsPairs :=
  Switch.switch_readsPairs _ _

/-- The protocol performs every feasible instance. -/
theorem rule17_solves (w : SeqWorld) (hw : Feasible w) :
    SolvesAbs (rule17 w.2.2.data).R (rule17 w.2.2.data).off w := by
  by_cases hq : symQ (startSet w) = 1
  · exact Switch.switch_solves (k := true) w (AsymmetricColours.colProg_readsPairs _)
      (decide_eq_true hq) (AsymmetricColours.colProg_solves w hw.size hq)
  · exact Switch.switch_solves (k := false) w (symRule_readsPairs _) (decide_eq_false hq)
      (symRule_solves w hw (by have := one_le_symQ (start_nonempty hw); omega))

/-- **Theorem 17 for robots that do not see multiplicities**, p. 90595 with p. 90580, footnote 1:
one protocol, which reads the sequence and only the set of the occupied pairs of a point and a
colour, performs every feasible sequence from every start. -/
theorem rule17_spec : ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧ ∀ w, Feasible w →
    SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w :=
  ⟨rule17, rule17_readsPairs, rule17_solves⟩

/-- **Theorem 17**, p. 90595, on the class `Feasible`. -/
theorem theorem17 : Theorem17 := theorem17_iff_rule.2 ⟨rule17, rule17_solves⟩

/-- The generated row `0` over `model_lights_async`. -/
theorem row0 : Claims.pattern_sequences.obligation_Das2020Luminous_lights_async_0
    model_lights_async model_lights_async_assumptions := row_iff_theorem17.2 theorem17

end

end MobilityMatters.Survey.PatternSequences.Lights.Assembly
