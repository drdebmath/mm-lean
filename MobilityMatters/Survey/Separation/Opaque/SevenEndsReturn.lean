module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow

/-!
# The changed going-out rule: after an end has gone in from a full circle

Task #7946, continues `SevenEndsWindow` (#7929).  The program is OUR changed program `sevenEndsRuleStep` (`SevenEndsRule`).  It is neither the program printed in the paper nor `step5`.  No row of the survey is booked here.

`Goal3` is "a full circle, or the end phase with two colours".  It therefore holds at the first full circle, and the open point of #7929 was what follows when an end goes in from a full circle.
The result: a full circle comes again within `n` epochs, and from EVERY full circle the changed program separates, for every number `n` of robots.

## Idea

The changed rule differs from `rule5By` only for an end whose other end is level and which sees a robot that is lower and outside the disc (`Wide5`).  From a full circle on this never happens.  Either the ends are level and nobody is
outside their disc, or everybody is on the closed lower half of one old circle and the ends are not level (`SevenEndsReturnState`).  So a run of the changed program from a full circle on is a run of `step5`, and the accepted statements about
`step5` hold for it: `fresh5`, the grid points, `lemma5R_step5`, `lemma6R_step5`.
New for `step5` is the bound from an old half circle back to a full circle (`sevenEndsReturn_half`).  While the ends are not level only the lower end moves, and it makes them level.  After that each epoch brings at least one robot
to the circle of the ends, and at most `n - 2` robots are missing.  This replaces the open hypothesis `FiveCircleFlagGoal`, which `FiveCircleFlag` uses for all starts, by a proof for the starts that are needed.

## Status

Hypotheses in short: `X` = `Chooser χ`; `T2` = every colour on two robots (`Twice`); `2C` = two colours; `inj` = distinct places at the start; `FC` = a full circle at the start; `NE` = no empty round before `T`; `F` = the run follows the
changed program from the start until `T`; `Run` = a run of `step5` (this contains `T2`, distinct places in every round, no empty round, a fair schedule); `S` = the signs of the frames are `1` or `-1`; `E k` = `k` epochs until `T`;
`St` = the starts of `SixGoalEndsThree` with `SixGoalEndsThreeInv`.  The number `n` of robots is free where nothing is said.  Everything in the table is PROVED.  Nothing is a computation, and no search was run.

| Theorem | Says | Hypotheses |
|---|---|---|
| `sevenEndsReturn_pair` | level ends, everybody below in the disc: a `Pair` | `Diam` |
| `sevenEndsReturn_under` | then the changed program = `step5` | `Diam`, inj, S |
| `sevenEndsReturn_fallRule`, `_fall` | everybody on an old half circle, ends not level: the rule and the step are those of `step5` | `Fall`, ends not level, inj (`_fall`: S) |
| `sevenEndsReturn_two` | grid test passed, ends of two colours: a round of `revStep3` keeps the full circle | T2, col a ≠ col b, S, inj, `Ring`, `GW` |
| `sevenEndsReturn_last` | the end phase is one of the states | T2, 2C, inj, `Last3` |
| `sevenEndsReturn_same` | in the states: changed program = `step5` | state, inj, S |
| `sevenEndsReturn_next` | a round of `step5` keeps the states | X, T2, 2C, inj, S, state |
| `sevenEndsReturn_lateLevel`, `_lateNext`, `_lateEpoch` | the count that falls in every epoch | L ≠ R, level; `FiveCircleFlagState`, X, inj, no full circle, S; X, `Run`, states and no `Goal3` in the epoch, L ≠ R |
| `sevenEndsReturn_half` | `step5`: old half circle to `Goal3` in `n` epochs | X, `Run`, `FiveCircleFlagHalf`, E n |
| `sevenEndsReturn_rebuild` | `step5`: after an opening a full circle in `n` epochs, no heir, no codes | X, `Run`, 2C, FC, somebody on a heir place, next round no full circle, E n |
| `sevenEndsReturn_five` | `step5`: grid points, flag, to the final state in `91 n` | X, `Run`, 2C, `Grid3`, `SameExt3`, E (91 n) |
| `sevenEndsReturn_silent` | `step5`: full circle, no heir, no codes, to the final state in `96 n + 4` | X, `Run`, 2C, FC, `NoHeir3`, `Silent3`, E (96 n + 4) |
| `sevenEndsReturn_circleDone` | `step5`: every full circle to the final state in `99 n + 8` | X, `Run`, 2C, FC, E (99 n + 8) |
| `sevenEndsReturn_departs` | an end goes in from a full circle: two colours, somebody on a heir place, the full circle is left | T2, inj, `Ring`, S, a `Departure` in a round of `step5` |
| `sevenEndsReturn_opens` | the converse | X, T2, 2C, inj, `Ring`, S, somebody on a heir place, next round no full circle |
| `sevenEndsReturn_epochs` | epochs of a shifted schedule | the schedules agree before `T` |
| `sevenEndsReturn_run` | a run of the changed program from a full circle on is a run of `step5` | X, T2, 2C, inj, FC, NE, F |
| `sevenEndsReturn_done` | final for `step5` is final for the changed program | state, inj, `Done` |
| **`sevenEndsReturn_circle`** | **item (1)**: an end went in from a full circle; a full circle again within `n` epochs, no heir, no codes, and it is the first | X, T2, inj, FC, a `Departure` in the first round, NE, F, E n after this round |
| `sevenEndsReturn_goal` | the same with `Goal3` | the same |
| **`sevenEndsReturn_separated`** | **item (2)**: from every full circle final (separated, nobody moves again) within `99 n + 8` epochs | X, T2, inj, FC, NE, F, E (99 n + 8) |
| `sevenEndsReturn_rests` | what is final stays | F, `Done` at a round |
| `sevenEndsReturn_occurs` | the ends have two colours: an end does go in from a full circle within `2 n + 4` epochs | X, T2, inj, `Ring`, col a ≠ col b, NE, F, E (2 n + 4) |
| **`sevenEndsReturn_six`** | six robots from the starts of #7859: final within `608 = 6 + 602` epochs | X, T2, St, NE, F, E 608 |
| `sevenEndsReturn_sixDeparts` | from these starts an end goes in from a full circle within `22` epochs | X, T2, col 0 ≠ col 1, St, NE, F, E 22 |
| **`sevenEndsReturn_fair`** | every fair run from these starts separates and rests | X, T2, `IsSSync`, St, F for all `T` |

## What is not covered

* **Item (3)**: whether the six epochs of `sevenEndsWindow_reach` are best possible is OPEN.  Nothing here says anything about it.
* The bounds `n`, `99 n + 8`, `608`, `2 n + 4` and `22` are not claimed to be best possible.
* How often an end goes in during a run is not counted.  That no end goes in from a full circle if the ends have one colour is not stated.
* Before the first full circle: other starts than those of `SixGoalEndsThree`, and other numbers of robots.  That the changed program reaches a full circle from every start is OPEN, so Theorem 1 for the changed program is OPEN.
* Schedules with an empty round before `T`: the hypothesis `NE` excludes them.
* The bound `FiveCircleFlagGoal` from every start for `step5` stays open for `n ≥ 6`; proved here is only the bound from an old half circle.
* The other open points of `SevenEndsRule` (`Widenings5` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23) and the stages of its proof (pp. 17-23): Lemma 3 (pp. 18-19), Lemma 4 (p. 20), Lemma 5 (p. 21), Lemma 6 (p. 22); p. 3 for the frames and the colours, p. 4 for Definition 1; arXiv 2510.22434.  Both programs, the states and the counts are ours.
Library: `SevenEndsWindow` (`_reach`), `SevenEndsRule` (`_end`, `_mid`, `_round`), `FiveFresh` (`Fall`, `Hang`, `first_round`, `fresh5`), `FiveCircleFlag` (`_next`, `_state`, `_back`, `_opened`, and the pattern of `_grid`), `RevisedFour` (`grid_run_of`,
`to_grid_run_of`, `lemma4_flag_of`), `ThreeGrid` (`two_bridge`, `pack_next3`, `leave_round3`, and the case analysis of `grid_run3`), `FiveLemma5` (`kp_step`, `led_round`, `lemma5R_step5`), `ThreeInside` (`Phase.step`), `RevisedFive` (`lemma6R_step5`,
`phase_step5`), `FiveWaiting` (`waiting_step5`), `FiveFourAfter` (`_last`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique noH_of_gw Opened PTwo0 One two_round one_round none_round)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (Fall Hang Rises Lands Arc5 exists_fall first_round fresh5)
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp Lead kp_step led_round num_of lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl)
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow

noncomputable section

open Classical

/-! ## Where the changed program does what `step5` does -/

section Same

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : P} {ρ : ℝ} {a b L R i : Fin n}

/-- Two level ends with everybody below them in their disc are a `Pair`. -/
theorem sevenEndsReturn_pair (D : Diam p a b) : Pair (-1) p a b := by
  have hl := D.left
  refine ⟨Or.inr rfl, fun j ja => Or.inl ?_, fun j jb => Or.inl ?_, by linarith, D.level.symm, fun j ja jb => (D.below j ja jb).1⟩
  · by_cases jb : j = b
    · rw [jb]; linarith
    · linarith [(D.between ja jb).1]
  · by_cases ja : j = a
    · rw [ja]; linarith
    · linarith [(D.between ja jb).2]

/-- **Level ends with nobody outside their disc**: the changed program does what `step5` does. -/
theorem sevenEndsReturn_under (hp : Function.Injective p) (D : Diam p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    sevenEndsRuleStep χ n m col τ s p = step5 χ n m col τ s p := by
  have P := sevenEndsReturn_pair D
  have P' := fiveSettledRun_right P
  have hd : ∀ j, j ≠ a → j ≠ b → (p j 1 - p a 1) ^ 2 ≤ (p j 0 - p a 0) * (p b 0 - p j 0) := fun j ja jb => (inDisc_iff D.left).1 (D.below j ja jb).2
  funext z
  by_cases za : z = a
  · rw [za]
    rcases sevenEndsRule_end (col := col) (χ := χ) (τ := τ) hp P hs with h | ⟨-, ⟨j, ja, jb, -, hj⟩, -⟩
    · exact h.1
    · exact absurd (hd j ja jb) hj
  by_cases zb : z = b
  · rw [zb]
    rcases sevenEndsRule_end (col := col) (χ := χ) (τ := τ) hp P' hs with h | ⟨-, ⟨j, jb, ja, -, hj⟩, -⟩
    · exact h.1
    · refine absurd ?_ hj
      have := hd j ja jb
      unfold Cap; rw [← D.level]; linarith
  obtain ⟨n1, n2⟩ := mid_not_outer P za zb
  exact sevenEndsRule_mid hp hs n1 n2

/-- The rule of one robot on an old half circle, the ends not level. -/
theorem sevenEndsReturn_fallRule (F : Fall o ρ q L R) (hq : Function.Injective q) (hl : q L 1 ≠ q R 1) (i : Fin n) :
    sevenEndsRuleBy χ (q i) (globalView col q i) = rule5By χ (q i) (globalView col q i) := by
  unfold sevenEndsRuleBy rule5By
  by_cases hT : LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)
  swap
  · rw [ite_eq_right hT, ite_eq_right hT]
  rw [ite_eq_left hT, ite_eq_left hT]
  unfold sevenEndsRuleEnd endRule5
  by_cases hc : (∀ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) ∧ ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1
  swap
  · rw [ite_eq_right hc, ite_eq_right hc]
  rw [ite_eq_left hc, ite_eq_left hc]
  by_cases hL : LeftTerm (q i) ((globalView col q i).image Prod.fst)
  · have iL : i = L := by
      by_contra h
      rcases ((term_iff hq).1.1 hL) L (Ne.symm h) with h1 | h1
      · linarith [F.ext i h]
      · linarith [F.ext i h, h1.1]
    have hE : rightEnd ((globalView col q i).image Prod.fst) = q R :=
      InnerPoint.rightEnd_eq (mem_vis.2 ⟨R, by rw [iL]; exact F.ne.symm, F.sees hq (by rw [iL]; exact F.ne), rfl⟩) fun y hy hne => by
        obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
        exact F.ext' j fun h => hne (by rw [h])
    have w : ¬ Wide5 (q i) (q R) ((globalView col q i).image Prod.fst) := fun h => hl (by rw [← iL]; exact h.1)
    rw [ite_eq_left hL, ite_eq_left hL, hE, ite_eq_right w, ite_eq_right w]
  · have iR : i = R := by
      by_contra h
      rcases ((term_iff hq).2.1 (hT.resolve_left hL)) R (Ne.symm h) with h1 | h1
      · linarith [F.ext' i h]
      · linarith [F.ext' i h, h1.1]
    have hE : leftEnd ((globalView col q i).image Prod.fst) = q L :=
      InnerPoint.leftEnd_eq (mem_vis.2 ⟨L, by rw [iR]; exact F.ne, F.sees hq (by rw [iR]; exact F.ne.symm), rfl⟩) fun y hy hne => by
        obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
        exact F.ext j fun h => hne (by rw [h])
    have w : ¬ Wide5 (q L) (q i) ((globalView col q i).image Prod.fst) := fun h => hl (by rw [← iR]; exact h.1)
    rw [ite_eq_right hL, ite_eq_right hL, hE, ite_eq_right w, ite_eq_right w]

/-- **Everybody on an old half circle, the ends not level**: the changed program does what `step5` does. -/
theorem sevenEndsReturn_fall (F : Fall o ρ p L R) (hp : Function.Injective p) (hl : p L 1 ≠ p R 1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    sevenEndsRuleStep χ n m col τ s p = step5 χ n m col τ s p := by
  funext z
  by_cases h : z ∈ τ
  swap
  · exact (ite_eq_right h).trans (ite_eq_right h).symm
  have e1 : sevenEndsRuleStep χ n m col τ s p z = destOf (sevenEndsRuleFn χ) col (s z) p z := ite_eq_left h
  have e2 : step5 χ n m col τ s p z = destOf (revisedFive χ) col (s z) p z := ite_eq_left h
  rw [e1, e2, sevenEndsRule_dest (hs z), dest5 (hs z)]
  congr 1
  rcases hs z with h1 | h1 <;> rw [h1]
  · have e : fl 1 p = p := funext fun j => Distinct.flip_id _
    rw [e]; exact sevenEndsReturn_fallRule F hp hl z
  · exact sevenEndsReturn_fallRule F.mirror (fl_inj (Or.inr rfl) hp) (by simp only [flip_snd]; exact hl.symm) z

end Same

/-! ## The states of `step5` from a full circle on -/

section States

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : P} {ρ : ℝ} {a b L R i : Fin n}

/-- **With ends of two colours and the grid test passed, a round of the third revision keeps the full circle and its ends** (the first rounds of `ThreeGrid.grid_run3`, for one round). -/
theorem sevenEndsReturn_two (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p) (h : Ring p a b)
    (hgw : GW (numV n m) (unitOf (hat m p a b) a b) a b) (hq : q = revStep3 n m col τ s p) : Ring q a b := by
  have hm : 0 < m := (col a).pos
  have H := hat_world (m := m) h hp htw
  have hh := hat_ring hm h
  have hi := hat_inj hm h hp
  refine (two_bridge htw hab hs hp h hgw hq ?_).1
  set w := unitOf (hat m p a b) a b with hw
  by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w l)
  · obtain ⟨l, hla, hlb, hlA⟩ := h1
    by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w l') ∧ l ≠ l'
    · obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
      have two : ∀ x y, PTwo0 (numV n m) w col a b x y → Ring (revStep2 n m col τ s (hat m p a b)) a b := fun x y h3 =>
        (two_round (X := False) (σ := τ) htw hab hs hi hh h3 (fun h => h.elim) rfl).1
      have hpr : side (w l) * side (w l') = -1 := hgw.1 l l' hla hlb hla' hlb' hne hlA hlA'
      have hs1 : side (w l) = 1 ∨ side (w l) = -1 := by
        refine InnerPoint.side_pm fun h0 => ?_
        rw [side_zero.2 h0] at hpr; norm_num at hpr
      have hs2 : side (w l') = -side (w l) := by
        rcases hs1 with h | h <;> rw [h] at hpr ⊢ <;> linarith
      have hne' : col (endI a b (side (w l))) ≠ col (endI a b (-side (w l))) := by
        unfold endI
        rcases hs1 with h | h <;> rw [h] <;> norm_num
        · exact Ne.symm hab
        · exact hab
      by_cases h3 : SmallS col a b (side (w l))
      · refine two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3⟩
        rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
      · refine two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_⟩
        rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
        exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
    · refine (one_round (X := False) (l := l) (σ := τ) htw hab hs hi hh ⟨hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩, fun h => h.elim⟩ rfl).1
      by_contra h6
      exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
  · have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
    have hside : ∀ j, j ≠ a → j ≠ b → side (w j) = 1 ∨ side (w j) = -1 := fun j h2 h3 =>
      side_of_idx (H.onC j) (idx_pos_of hgw h2 h3 (hno j h2 h3))
    obtain ⟨x, hxa, hxb⟩ := TwoGrid.third htw ⟨a, b, hab⟩ a b
    obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (body a b) (fun j => (w j).2) ⟨x, mem_body.2 ⟨hxa, hxb⟩⟩
    obtain ⟨hla, hlb⟩ := mem_body.1 hl0
    have hel : ∃ l, Elect w col a b l := by
      by_cases h2 : SmallS col a b (side (w l0))
      · exact ⟨l0, hla, hlb, fun j h3 h4 => hmin j (mem_body.2 ⟨h3, h4⟩), fun _ _ _ _ _ => h2⟩
      by_cases h3 : ∃ l1, l1 ≠ a ∧ l1 ≠ b ∧ l1 ≠ l0 ∧ (w l1).2 = (w l0).2
      · obtain ⟨l1, h4, h5, h6, h7⟩ := h3
        refine ⟨l1, h4, h5, fun j h8 h9 => by rw [h7]; exact hmin j (mem_body.2 ⟨h8, h9⟩), fun _ _ _ _ _ => ?_⟩
        have h8 : side (w l1) ≠ side (w l0) := fun h' => h6 (H.inj (place_eq (H.onC l1) (H.onC l0) h' h7))
        unfold SmallS endI at h2 ⊢
        rcases hside l0 hla hlb with h | h <;> rcases hside l1 h4 h5 with h' | h' <;> rw [h, h'] at h8 <;> rw [h] at h2 <;> rw [h'] <;>
          first | exact absurd rfl h8 | norm_num at h2 ⊢
        · exact lt_of_le_of_ne h2 hab
        · exact lt_of_le_of_ne h2 (Ne.symm hab)
      · exact ⟨l0, hla, hlb, fun j h4 h5 => hmin j (mem_body.2 ⟨h4, h5⟩), fun j h4 h5 h6 h7 => absurd ⟨j, h4, h5, h6, h7⟩ h3⟩
    obtain ⟨l, hel⟩ := hel
    exact (none_round (σ := τ) htw hab hs hi hh ⟨hgw, hno, hel⟩ rfl).1

/-- **The states of a run from a full circle on**: a full circle; after an end has gone in, the states of `FiveCircleFlagState`; the states of the fifth stage; the end phase. -/
inductive SevenEndsReturnState (col : Fin n → Fin m) (p : Config n) : Prop
  | ring (a b : Fin n) (H : Ring p a b)
  | half (o : P) (ρ : ℝ) (L R : Fin n) (h : FiveCircleFlagState o ρ p L R)
  | five (a b : Fin n) (V : View m) (M : FiveLed.Nums V col a b) (h : Kp V col a b p)
  | last (a b : Fin n) (V : View m) (F : Fix V col a b) (I : Phase V col a b p)

theorem sevenEndsReturn_last (htw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (h : Last3 col p) : SevenEndsReturnState col p := by
  obtain ⟨a, b, V, F, I⟩ := last_phase htw h2 hp h
  exact .last a b V F I

/-- **In these states the changed program does what `step5` does.** -/
theorem sevenEndsReturn_same (h : SevenEndsReturnState col p) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    sevenEndsRuleStep χ n m col τ s p = step5 χ n m col τ s p := by
  cases h with
  | ring a b H => exact sevenEndsReturn_under hp H.diam hs
  | half o ρ L R h =>
    rcases h with ⟨F, hl⟩ | H
    · exact sevenEndsReturn_fall F hp hl hs
    · exact sevenEndsReturn_under hp H.diam hs
  | five a b V M h =>
    cases h with
    | none H _ _ => exact sevenEndsReturn_under hp H.diam hs
    | dive β r C I _ => exact sevenEndsReturn_under hp (C.sit_of I hp).diam hs
    | stage S _ => exact sevenEndsReturn_under hp S.ring.diam hs
    | lead L _ => exact sevenEndsReturn_under hp L.ring.diam hs
  | last a b V F I => exact sevenEndsReturn_under hp I.diam hs

/-- **One round of `step5` keeps these states**, for every choice and every set of active robots. -/
theorem sevenEndsReturn_next (hχ : Chooser χ) (htw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : SevenEndsReturnState col p) : SevenEndsReturnState col (step5 χ n m col τ s p) := by
  have hqi : Function.Injective (step5 χ n m col τ s p) := keepsDistinct_step5 hχ n m col htw _ _ _ hs hp
  obtain ⟨q, hq⟩ : ∃ q, q = step5 χ n m col τ s p := ⟨_, rfl⟩
  rw [← hq] at hqi ⊢
  have five : ∀ a b V, FiveLed.Nums V col a b → Kp V col a b p → SevenEndsReturnState col q := fun a b V M h => by
    rcases kp_step M hχ h hp hqi hs hq with h | h | h
    · obtain ⟨a, b, V, F, I⟩ := last_phase htw h2 hp h
      exact .last a b V F (by rw [hq, phase_step5 χ F I τ hs]; exact (I.step F τ hs).1)
    · exact sevenEndsReturn_last htw h2 hqi h
    · exact .five a b V M h
  have ring : ∀ a b, Ring p a b → SevenEndsReturnState col q := fun a b H => by
    have hm : 0 < m := (col a).pos
    have e : q = revStep3 n m col τ s p := by rw [hq, onCircle_step5 χ n m col τ s p hp H.circle hs]
    by_cases hN : NoHeir3 m p
    swap
    · obtain ⟨o, ρ, hA, hl, hr, -⟩ := first_round htw h2 hs hp H hN e
      obtain ⟨L, R, F⟩ := exists_fall hqi hA hl hr
      by_cases hC : Circle q
      · obtain ⟨a', b', D, hC⟩ := hC
        exact .ring a' b' ⟨D, hC⟩
      by_cases hlev : q L 1 = q R 1
      · exact .half o ρ L R (Or.inr (F.level hlev hC).1)
      · exact .half o ρ L R (Or.inl ⟨F, hlev⟩)
    by_cases hG : Grid3 col p
    swap
    · exact .ring a b (pack_next3 htw h2 hs hp H ((noHeir3_iff hm H).1 hN) hG e).1
    by_cases hab : col a = col b
    swap
    · exact .ring a b (sevenEndsReturn_two htw hab hs hp H ((grid3_iff H hp htw).1 hG) e)
    obtain ⟨V, W⟩ := FiveUnled.exists_num H hp htw h2 hab
    have M : FiveLed.Nums V col a b := ⟨htw, h2, W.fix.ends, W.fix.n_eq, W.fix.k_eq, W.rk⟩
    by_cases hL : ∃ l ∈ body a b, V.Arc (pl m p a b l)
    · exact .ring a b (led_round M ⟨H, ((num_of M).gridB H hp).1 hG, hL⟩ hp hs e).1
    · push Not at hL
      exact five a b V M (.none H hG hL)
  cases h with
  | ring a b H => exact ring a b H
  | half o ρ L R h =>
    by_cases hC : Circle p
    · obtain ⟨a, b, D, hC⟩ := hC
      exact ring a b ⟨D, hC⟩
    · exact .half o ρ L R (by rw [hq]; exact fiveCircleFlag_next h hχ hp hC hs)
  | five a b V M h => exact five a b V M h
  | last a b V F I => exact .last a b V F (by rw [hq, phase_step5 χ F I τ hs]; exact (I.step F τ hs).1)

end States

/-! ## From an old half circle to a full circle within `n` epochs -/

section Half

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : P} {ρ : ℝ} {L R : Fin n}
  {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u v T : ℕ}

/-- What is left to do: `n - 1` while the ends are not level; then the robots that are not on the circle of the two ends. -/
def sevenEndsReturnLate (p : Config n) (L R : Fin n) : ℕ :=
  if p L 1 = p R 1 then (Finset.univ.filter fun i => i ≠ L ∧ i ≠ R ∧ ¬ OnCirc (p L) (p R) (p i)).card else n - 1

theorem sevenEndsReturn_lateLevel (hLR : L ≠ R) (h : p L 1 = p R 1) : sevenEndsReturnLate p L R < n - 1 := by
  have hn : 2 ≤ n := by have := L.isLt; have := R.isLt; have := Fin.val_ne_of_ne hLR; omega
  unfold sevenEndsReturnLate
  rw [ite_eq_left h]
  have h1 : (Finset.univ.filter fun i => i ≠ L ∧ i ≠ R ∧ ¬ OnCirc (p L) (p R) (p i)) ⊆ (Finset.univ.erase L).erase R := fun i hi => by
    obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ i⟩⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hLR.symm, Finset.mem_univ R⟩), Finset.card_erase_of_mem (Finset.mem_univ L), Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **One round of `step5`**: nothing changes, or less is left to do. -/
theorem sevenEndsReturn_lateNext (h : FiveCircleFlagState o ρ p L R) (hχ : Chooser χ) (hp : Function.Injective p) (hC : ¬ Circle p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = step5 χ n m col τ s p) : q = p ∨ sevenEndsReturnLate q L R < sevenEndsReturnLate p L R := by
  have hin : ∀ i, i ∈ τ → q i = destOf (revisedFive χ) col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ τ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  rcases h with ⟨F, hl⟩ | H
  · have h1 : ∀ i, q i = p i ∨ Rises p L R i (q i) := fun i => by
      by_cases hi : i ∈ τ
      · rw [hin i hi]; exact F.dest hp hl (hs i) i
      · exact Or.inl (hout i hi)
    by_cases hlev : q L 1 = q R 1
    · right
      have h2 : sevenEndsReturnLate p L R = n - 1 := ite_eq_right hl
      rw [h2]; exact sevenEndsReturn_lateLevel F.ne hlev
    · left
      funext i
      refine (h1 i).resolve_right fun h => hlev ?_
      rcases h with ⟨rfl, h2, h3, -⟩ | ⟨rfl, h2, h3, -⟩
      · rcases h1 R with h4 | ⟨h4, -⟩ | ⟨-, h4, -⟩
        · rw [h3, h4]
        · exact absurd h4.symm F.ne
        · exact absurd h4 (lt_asymm h2)
      · rcases h1 L with h4 | ⟨-, h4, -⟩ | ⟨h4, -⟩
        · rw [h3, h4]
        · exact absurd h4 (lt_asymm h2)
        · exact absurd h4 F.ne
  · have h1 : ∀ i, q i = p i ∨ Lands p L R i (q i) := fun i => by
      by_cases hi : i ∈ τ
      · rw [hin i hi]; exact H.dest hp hχ (H.not_all hC) (hs i) i
      · exact Or.inl (hout i hi)
    have eL : q L = p L := (h1 L).resolve_right fun h => h.1 rfl
    have eR : q R = p R := (h1 R).resolve_right fun h => h.2.1 rfl
    by_cases he : q = p
    · exact Or.inl he
    right
    obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hi := (h1 i).resolve_left hi
    unfold sevenEndsReturnLate
    rw [eL, eR, ite_eq_left H.diam.level, ite_eq_left H.diam.level]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.1, hi.2.1, hi.2.2.1⟩, fun h => ?_⟩)
    · obtain ⟨-, h2, h3, h4⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ j, h2, h3, ?_⟩
      rcases h1 j with h5 | h5
      · rwa [h5] at h4
      · exact h5.2.2.1
    · exact (Finset.mem_filter.1 h).2.2.2 hi.2.2.2.1

/-- **One epoch of `step5`** without the goal: less is left to do. -/
theorem sevenEndsReturn_lateEpoch (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hS : ∀ r, t ≤ r → r ≤ u → FiveCircleFlagState o ρ (c r) L R)
    (hLR : L ≠ R) (hG : ∀ r, t ≤ r → r ≤ u → ¬ Goal3 n m col (c r)) (hu : RoundEpoch σ t u) : sevenEndsReturnLate (c u) L R < sevenEndsReturnLate (c t) L R := by
  have key : ∀ v, t ≤ v → v ≤ u → (∀ r, t ≤ r → r ≤ v → c r = c t) ∨ sevenEndsReturnLate (c v) L R < sevenEndsReturnLate (c t) L R := fun v h1 => by
    induction v, h1 using Nat.le_induction with
    | base => exact fun _ => Or.inl fun r h1 h2 => by rw [le_antisymm h2 h1]
    | succ v h1 ih =>
      intro h2
      obtain ⟨s, hs, e⟩ := hr.step v
      have h3 := sevenEndsReturn_lateNext (hS v h1 (by omega)) hχ (hr.inj v) (fun h => hG v h1 (by omega) (Or.inl h)) hs e
      rcases ih (by omega) with h4 | h4
      · rcases h3 with h3 | h3
        · refine Or.inl fun r h5 h6 => ?_
          rcases Nat.eq_or_lt_of_le h6 with h7 | h7
          · rw [h7, h3]; exact h4 v h1 le_rfl
          · exact h4 r h5 (by omega)
        · exact Or.inr (by rwa [h4 v h1 le_rfl] at h3)
      · rcases h3 with h3 | h3
        · exact Or.inr (by rwa [h3])
        · exact Or.inr (h3.trans h4)
  refine (key u hu.1 le_rfl).resolve_left fun h => ?_
  have hnd : ¬ Done (step5 χ) n m col (c t) := fun hD =>
    hG t le_rfl hu.1 (Or.inr (FiveFourAfter.fiveFourAfter_last hχ (hr.inj t) hr.twice ⟨L, R, hLR⟩ hD fun h => hG t le_rfl hu.1 (Or.inl h)))
  obtain ⟨i, hi⟩ := waiting_step5 hχ n m col (c t) hr.twice (hr.inj t) hnd
  obtain ⟨r, h1, h2, h3⟩ := hu.2 i
  obtain ⟨s, hs, e⟩ := hr.step r
  have h4 := hi (σ r) s hs h3
  rw [← h r h1 h2.le, ← e, h (r + 1) (by omega) h2, h r h1 h2.le] at h4
  exact h4 rfl

/-- **From an old half circle to `Goal3` within `n` epochs** of `step5`, for every number `n` of robots and every choice. -/
theorem sevenEndsReturn_half (hχ : Chooser χ) : FiveCircleFlagLeads χ n n (fun _ _ _ p => FiveCircleFlagHalf p) Goal3 := by
  rintro m col σ c hr t T ⟨o, ρ, L, R, F⟩ hT
  by_contra hno
  push Not at hno
  have hC : ∀ r, t ≤ r → r ≤ T → ¬ Circle (c r) := fun r h1 h2 h => hno r h1 h2 (Or.inl h)
  have h0 : FiveCircleFlagState o ρ (c t) L R := by
    by_cases hl : c t L 1 = c t R 1
    · exact Or.inr (F.level hl (hC t le_rfl hT.le)).1
    · exact Or.inl ⟨F, hl⟩
  have hS : ∀ r, t ≤ r → r ≤ T → FiveCircleFlagState o ρ (c r) L R := fun r h1 h2 =>
    fiveCircleFlag_state hχ hr h0 h1 fun v h3 h4 => hC v h3 (by omega)
  have key : ∀ k s, t ≤ s → sevenEndsReturnLate (c s) L R < k → EpochsBetween σ k s T → False := fun k => by
    induction k with
    | zero => exact fun s _ h _ => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      rintro s h1 h2 ⟨u, hu, hu'⟩
      have h3 := hu'.le
      have h4 := hu.1
      have h5 := sevenEndsReturn_lateEpoch hχ hr (fun r h5 h6 => hS r (by omega) (by omega)) F.ne (fun r h5 h6 => hno r (by omega) (by omega)) hu
      exact ih u (by omega) (by omega) hu'
  refine key n t le_rfl ?_ hT
  have hn := L.pos
  by_cases hl : c t L 1 = c t R 1
  · have := sevenEndsReturn_lateLevel F.ne hl; omega
  · have : sevenEndsReturnLate (c t) L R = n - 1 := ite_eq_right hl
    omega

/-- **After an opening from a full circle**: within `n` epochs of `step5` a full circle again, nobody on a heir place and no codes; before it neither a full circle nor the end phase. -/
theorem sevenEndsReturn_rebuild (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h2 : TwoColours col) (hC : Circle (c t)) (hN : ¬ NoHeir3 m (c t)) (hO : ¬ Circle (c (t + 1)))
    (hv : t + 1 ≤ v) (hT : EpochsBetween σ n v T) :
    ∃ u, t + 1 < u ∧ u ≤ T ∧ Circle (c u) ∧ NoHeir3 m (c u) ∧ Silent3 m (c u) ∧ ∀ w, t < w → w < u → ¬ Circle (c w) ∧ ¬ Last3 col (c w) := by
  obtain ⟨u, h5, h6, h7⟩ := sevenEndsReturn_half hχ m col σ c hr (t + 1) T (fiveCircleFlag_opened hr h2 hC hN) (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (c u) ∨ Last3 col (c u)) := ⟨u, h5, h6, h7.imp_right fun h => h.2⟩
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  have h13 : ∀ w, t < w → w < Nat.find hex → ¬ Circle (c w) ∧ ¬ Last3 col (c w) := fun w h11 h12 =>
    not_or.1 fun h => Nat.find_min hex h12 ⟨h11, h12.le.trans h9, h⟩
  obtain ⟨g1, g2, g3⟩ := fresh5 χ hχ n m col σ c hr h2 t _ h8 hC hN hO h13 h10
  exact ⟨Nat.find hex, lt_of_le_of_ne h8 fun h => hO (by rw [h]; exact g1), h9, g1, g2, g3, h13⟩

/-- From grid points with ends of one colour to the final state. -/
theorem sevenEndsReturn_five (hχ : Chooser χ) : FiveCircleFlagLeads χ n (90 * n + 1 * n) (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ SameExt3 col p) (Done (step5 χ)) :=
  fiveCircleFlag_trans (fiveCircleFlag_of (lemma5R_step5 hχ)) (fiveCircleFlag_of (lemma6R_step5 χ))

/-- **From a full circle with nobody on a heir place and no codes to the final state** of `step5` within `96 n + 4` epochs. -/
theorem sevenEndsReturn_silent (hχ : Chooser χ) :
    FiveCircleFlagLeads χ n (2 * n + (4 + (n + (2 * n + (90 * n + 1 * n))))) (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p) (Done (step5 χ)) := by
  have hS := onCircle_step5 χ
  refine fiveCircleFlag_trans (B := fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p) (fiveCircleFlag_imp (fiveCircleFlag_of (to_grid_silent_of hS)) fun _ _ _ h => Or.inr h) ?_
  rintro m col σ c hr t T ⟨h2, hG, hs⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have hm : 0 < m := (col a).pos
  have h : Ring (c t) a b := ⟨hD, hC⟩
  have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
  by_cases hab : col a = col b
  · exact sevenEndsReturn_five hχ m col σ c hr t T ⟨h2, hG, (gw_sameExt3 h hgw hab).1⟩ (hT.mono (by omega))
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨r, h4, h5, h6, h7, -, h8⟩ := grid_run_of (X := True) hS hr h hab hgw (fun _ => hs.honest h.circle a b hD) hT1
  have hH := fiveCircleFlag_opened hr h2 h6.circle fun h' => h7 ((noHeir3_iff hm h6).1 h')
  obtain ⟨v', hT3, hT4⟩ := epochsBetween_split hT2
  obtain ⟨u, h9, h10, h11⟩ := sevenEndsReturn_half hχ m col σ c hr (r + 1) v' hH (epochsBetween_start h5 hT3)
  rcases h11 with h11 | h11
  · have hex : ∃ u, r + 1 ≤ u ∧ Circle (c u) := ⟨u, h9, h11⟩
    obtain ⟨g1, g2⟩ := Nat.find_spec hex
    have g3 := fiveCircleFlag_back hχ hr g1 hH (h8 trivial).1 (fun w h12 h13 h14 => Nat.find_min hex h13 ⟨h12, h14⟩) g2
    have g4 := (Nat.find_min' hex ⟨h9, h11⟩).trans h10
    obtain ⟨v'', hT5, hT6⟩ := epochsBetween_split hT4
    obtain ⟨w, h15, h16, h17, h18⟩ := lemma4_flag_of hS n m col σ c hr _ v'' ⟨h2, g2, fun _ => g3⟩ (epochsBetween_start g4 hT5)
    obtain ⟨x, h19, h20, h21⟩ := sevenEndsReturn_five hχ m col σ c hr w T ⟨h2, h17, h18 rfl⟩ (epochsBetween_start h16 hT6)
    exact ⟨x, by omega, h20, h21⟩
  · obtain ⟨w, h12, h13, h14⟩ := lemma6R_step5 χ n m col σ c hr u T h11 (epochsBetween_start h10 (hT4.mono (by omega)))
    exact ⟨w, by omega, h13, h14⟩

/-- **From every full circle to the final state** of `step5` within `99 n + 8` epochs, for every number `n` of robots, every choice, two colours. -/
theorem sevenEndsReturn_circleDone (hχ : Chooser χ) :
    FiveCircleFlagLeads χ n (2 * n + (4 + (n + (2 * n + (4 + (n + (2 * n + (90 * n + 1 * n)))))))) (fun _ _ col p => TwoColours col ∧ Circle p) (Done (step5 χ)) := by
  have hS := onCircle_step5 χ
  rintro m col σ c hr t T ⟨h2, a, b, hD, hC⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (c t) a b := ⟨hD, hC⟩
  by_cases hN : NoHeir3 m (c t)
  · obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
    obtain ⟨u, h3, h4, hu, -, -, hG⟩ := to_grid_run_of hS hr h2 h ((noHeir3_iff hm h).1 hN) hT1
    have hgw := (grid3_iff hu (hr.inj u) hr.twice).1 hG
    have hT2 := epochsBetween_start h4 hT2
    by_cases hab : col a = col b
    · obtain ⟨x, h5, h6⟩ := sevenEndsReturn_five hχ m col σ c hr u T ⟨h2, hG, (gw_sameExt3 hu hgw hab).1⟩ (hT2.mono (by omega))
      exact ⟨x, by omega, h6⟩
    obtain ⟨v1, hT3, hT4⟩ := epochsBetween_split hT2
    obtain ⟨r, h5, h6, h7, h8, h9, -⟩ := grid_run_of (X := False) hS hr hu hab hgw (fun h => h.elim) hT3
    obtain ⟨v2, hT5, hT6⟩ := epochsBetween_split hT4
    obtain ⟨w, h10, h11, h12, h13, h14, -⟩ := sevenEndsReturn_rebuild hχ hr h2 h7.circle (fun h' => h8 ((noHeir3_iff hm h7).1 h')) h9.2 h6 hT5
    obtain ⟨x, h15, h16⟩ := sevenEndsReturn_silent hχ m col σ c hr w T ⟨h2, h12, h13, h14⟩ (epochsBetween_start h11 hT6)
    exact ⟨x, by omega, h16⟩
  · have hN' := hN
    rw [noHeir3_iff hm h] at hN'
    unfold TwoGrid.NoH at hN'
    push Not at hN'
    obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
    obtain ⟨v, ⟨u, hu, hu'⟩, hT2⟩ := epochsBetween_split (a := 1) (b := n + (2 * n + (4 + (n + (2 * n + (90 * n + 1 * n)))))) (hT.mono (by omega))
    have hu' : u ≤ v := hu'
    obtain ⟨v2, hT5, hT6⟩ := epochsBetween_split hT2
    obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
    obtain ⟨w, h10, h11, h12, h13, h14, -⟩ := sevenEndsReturn_rebuild hχ hr h2 (by rw [h7]; exact h.circle) (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT5
    obtain ⟨x, h15, h16⟩ := sevenEndsReturn_silent hχ m col σ c hr w T ⟨h2, h12, h13, h14⟩ (epochsBetween_start h11 hT6)
    exact ⟨x, by omega, h16⟩

end Half

/-! ## The runs of the changed program from a full circle on -/

section Runs

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b : Fin n}
  {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {u r T : ℕ}

/-- **A round of `step5` from a full circle in which an end goes in**: there are two colours, somebody is on a heir place, and the full circle is left. -/
theorem sevenEndsReturn_departs (χ : Choice) (htw : Twice col) (hp : Function.Injective p) (h : Ring p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = step5 χ n m col τ s p)
    (D : Departure p q) : TwoColours col ∧ ¬ NoHeir3 m p ∧ ¬ Circle q := by
  have hm : 0 < m := (col a).pos
  obtain ⟨o, e, ho, hO, hlt⟩ := D
  have P := sevenEndsReturn_pair h.diam
  have he : e = a ∨ e = b := by
    rcases ho with rfl | rfl
    · exact Or.inr (outer_unique hO (fiveSettledRun_right P).he)
    · exact Or.inl (outer_unique hO P.he)
  have hne : q ≠ p := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
  have h2 : TwoColours col := by
    by_contra h2
    exact hne (hq.trans ((oneColour_step5 χ n m col p htw h2 hp h.circle).2 τ s hs))
  have e' : q = revStep3 n m col τ s p := by rw [hq, onCircle_step5 χ n m col τ s p hp h.circle hs]
  have hN : ¬ NoHeir3 m p := fun hN => by
    obtain ⟨ea, eb⟩ := ends_stay htw h2 hs hp h ((noHeir3_iff hm h).1 hN) e'
    rcases he with rfl | rfl
    · rw [ea] at hlt; exact lt_irrefl _ hlt
    · rw [eb] at hlt; exact lt_irrefl _ hlt
  refine ⟨h2, hN, ?_⟩
  rw [noHeir3_iff hm h] at hN
  unfold TwoGrid.NoH at hN
  push Not at hN
  obtain ⟨j, hja, hjb, e1, he1, hj⟩ := hN
  exact ((leave_round3 htw h2 hs hp h he1 hja hjb hj e').resolve_right fun h' => hne h'.2).1.2

/-- **The converse**: if somebody is on a heir place of a full circle and a round of `step5` (and so of the changed program) leaves the full circle, an end goes in. -/
theorem sevenEndsReturn_opens (hχ : Chooser χ) (htw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (h : Ring p a b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = step5 χ n m col τ s p) (hN : ¬ NoHeir3 m p) (hC : ¬ Circle q) : Departure p q := by
  have hm : 0 < m := (col a).pos
  by_contra D
  have P := sevenEndsReturn_pair h.diam
  obtain ⟨-, -, -, -, -, -, hmv⟩ := sevenEndsRule_round hχ htw hp hs P (hq.trans (sevenEndsReturn_under hp h.diam hs).symm) D
  have hends : q a = p a ∧ q b = p b := by
    by_contra h'
    obtain ⟨j, hj, hj', -⟩ := hmv ((sixGoalEndsMove_who P).2 (by by_contra h''; push Not at h''; exact h' h''))
    exact hj' (h.diam.below j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2).2
  have e' : q = revStep3 n m col τ s p := by rw [hq, onCircle_step5 χ n m col τ s p hp h.circle hs]
  have hR := numV_n a.pos hm
  have HH := hat_world (m := m) h hp htw
  rw [noHeir3_iff hm h] at hN
  have hqp : q = p := funext fun i => by
    by_cases ha : i = a
    · rw [ha]; exact hends.1
    by_cases hb : i = b
    · rw [hb]; exact hends.2
    by_cases hi : i ∈ τ
    · have hin : q i = Revised.destOf revisedThree col (s i) p i := by rw [e']; exact ite_eq_left hi
      rw [hin]
      have hI : HeirIn (rv (unitOf (hat m p a b) a b) col (s i) i) := (TwoGrid.heirIn_iff HH (hs i) hR ha hb).2 hN
      refine (mid3_dest h hp htw (hs i) ha hb fun g => act3_eq g (Or.inl hI)).1 ?_
      unfold act2
      rw [ite_eq_right (not_le.2 (rv_k HH h2 (s i) i)), ite_eq_left hI]
    · rw [e']; exact ite_eq_right hi
  exact hC (by rw [hqp]; exact h.circle)

/-- Epochs of a schedule from round `u` on, read by a schedule that agrees with it until round `T`. -/
theorem sevenEndsReturn_epochs {σ' : RoundSchedule (Fin n)} (e : ∀ r, u + r < T → σ' r = σ (u + r)) : ∀ (k s t : ℕ), u ≤ s → t ≤ T → EpochsBetween σ k s t → EpochsBetween σ' k (s - u) (t - u)
  | 0, s, t, _, _, h => Nat.sub_le_sub_right (show s ≤ t from h) u
  | k + 1, s, t, h1, h2, ⟨v, hv, h3⟩ => by
    have h4 := hv.1
    have h5 := h3.le
    refine ⟨v - u, ⟨Nat.sub_le_sub_right h4 u, fun i => ?_⟩, sevenEndsReturn_epochs e k v t (by omega) h2 h3⟩
    obtain ⟨r, h6, h7, h8⟩ := hv.2 i
    refine ⟨r - u, by omega, by omega, ?_⟩
    rw [e (r - u) (by omega), show u + (r - u) = r by omega]; exact h8

/-- **From a full circle on, a run of the changed program is a run of `step5`** (until round `T`; the schedule has no empty round there), and stays in the states of `SevenEndsReturnState`. -/
theorem sevenEndsReturn_run (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (hσ : ∀ r, u ≤ r → r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c u T) : ∃ (σ' : RoundSchedule (Fin n)) (d : ℕ → Config n), Run (step5 χ) col σ' d ∧
      (∀ r, u + r ≤ T → d r = c (u + r) ∧ SevenEndsReturnState col (d r)) ∧ (∀ k s t, u ≤ s → t ≤ T → EpochsBetween σ k s t → EpochsBetween σ' k (s - u) (t - u)) := by
  have F' : ∀ r, ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (u + r < T → c (u + r + 1) = sevenEndsRuleStep χ n m col (σ (u + r)) s (c (u + r))) := fun r => by
    by_cases h : u + r < T
    · obtain ⟨s, hs, e⟩ := F (u + r) (Nat.le_add_right u r) h
      exact ⟨s, hs, fun _ => e⟩
    · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun h' => absurd h' h⟩
  choose s hs e using F'
  obtain ⟨i0, -⟩ := id h2
  let σ' : RoundSchedule (Fin n) := fun r => if u + r < T then σ (u + r) else Set.univ
  have hσ' : IsSSync σ' := by
    refine ⟨fun r => ?_, fun i r => ⟨r + T, Nat.le_add_right r T, ?_⟩⟩
    · by_cases h : u + r < T
      · rw [show σ' r = σ (u + r) from ite_eq_left h]; exact hσ _ (Nat.le_add_right u r) h
      · rw [show σ' r = Set.univ from ite_eq_right h]; exact ⟨i0, Set.mem_univ i0⟩
    · rw [show σ' (r + T) = Set.univ from ite_eq_right (by omega)]; exact Set.mem_univ i
  have hr := fiveNextPair_isRun hχ tw hσ' hs hp
  refine ⟨σ', _, hr, fun r => ?_, sevenEndsReturn_epochs fun r h => ite_eq_left h⟩
  induction r with
  | zero =>
    intro _
    obtain ⟨a, b, D, h⟩ := hC
    exact ⟨rfl, .ring a b ⟨D, h⟩⟩
  | succ r ih =>
    intro h
    obtain ⟨h3, h4⟩ := ih (by omega)
    have h5 : fiveNextPairRun χ col σ' s (c u) (r + 1) = step5 χ n m col (σ' r) (s r) (fiveNextPairRun χ col σ' s (c u) r) := rfl
    refine ⟨?_, by rw [h5]; exact sevenEndsReturn_next hχ tw h2 (hr.inj r) (hs r) h4⟩
    rw [h5, ← sevenEndsReturn_same h4 (hr.inj r) (hs r), h3, show σ' r = σ (u + r) from ite_eq_left (by omega), ← add_assoc]
    exact (e r (by omega)).symm

/-- In the states of a run from a full circle on, final for `step5` is final for the changed program. -/
theorem sevenEndsReturn_done (h : SevenEndsReturnState col p) (hp : Function.Injective p) (hD : Done (step5 χ) n m col p) : Done (sevenEndsRuleStep χ) n m col p :=
  ⟨hD.1, fun τ s hs => (sevenEndsReturn_same h hp hs).trans (hD.2 τ s hs)⟩

/-- **(1) After an end has gone in from a full circle, the changed program is on a full circle again within `n` epochs**, for every number `n` of robots, every choice, and every schedule without empty rounds
until `T`.  Nobody is on a heir place there and there are no codes; before it there is neither a full circle nor the end phase. -/
theorem sevenEndsReturn_circle (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (D : Departure (c u) (c (u + 1)))
    (hσ : ∀ r, u ≤ r → r < T → (σ r).Nonempty) (F : SevenEndsRuleFollows χ col σ c u T) (E : EpochsBetween σ n (u + 1) T) :
    ∃ r, u + 1 < r ∧ r ≤ T ∧ Circle (c r) ∧ NoHeir3 m (c r) ∧ Silent3 m (c r) ∧ ∀ w, u < w → w < r → ¬ Circle (c w) ∧ ¬ Last3 col (c w) := by
  have hT := E.le
  obtain ⟨s, hs, e⟩ := F u le_rfl hT
  obtain ⟨a, b, hD, hon⟩ := id hC
  obtain ⟨h2, hN, hO⟩ := sevenEndsReturn_departs χ tw hp ⟨hD, hon⟩ hs (e.trans (sevenEndsReturn_under hp hD hs)) D
  obtain ⟨σ', d, hr, hd, hE⟩ := sevenEndsReturn_run hχ tw h2 hp hC hσ F
  have d0 : d 0 = c u := (hd 0 (by omega)).1
  have d1 : d 1 = c (u + 1) := (hd 1 hT).1
  obtain ⟨r, h1, h3, h4, h5, h6, h7⟩ := sevenEndsReturn_rebuild (t := 0) (v := 1) hχ hr h2 (by rw [d0]; exact hC) (by rw [d0]; exact hN) (by rw [zero_add, d1]; exact hO) le_rfl
    (by have := hE n (u + 1) T (by omega) le_rfl E; rwa [Nat.add_sub_cancel_left] at this)
  have er : d r = c (u + r) := (hd r (by omega)).1
  rw [er] at h4 h5 h6
  refine ⟨u + r, by omega, by omega, h4, h5, h6, fun w h8 h9 => ?_⟩
  have := h7 (w - u) (by omega) (by omega)
  rwa [(hd (w - u) (by omega)).1, show u + (w - u) = w by omega] at this

/-- `Goal3` after an end has gone in (item (1) in the words of the task). -/
theorem sevenEndsReturn_goal (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (D : Departure (c u) (c (u + 1)))
    (hσ : ∀ r, u ≤ r → r < T → (σ r).Nonempty) (F : SevenEndsRuleFollows χ col σ c u T) (E : EpochsBetween σ n (u + 1) T) : ∃ r, u + 1 < r ∧ r ≤ T ∧ Goal3 n m col (c r) := by
  obtain ⟨r, h1, h2, h3, -⟩ := sevenEndsReturn_circle hχ tw hp hC D hσ F E
  exact ⟨r, h1, h2, Or.inl h3⟩

/-- **(2) From every full circle the changed program separates within `99 n + 8` epochs**: every number `n` of robots, every choice, every schedule without empty rounds until `T`, one colour or more. -/
theorem sevenEndsReturn_separated (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (hσ : ∀ r, u ≤ r → r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c u T) (E : EpochsBetween σ (99 * n + 8) u T) : ∃ r, u ≤ r ∧ r ≤ T ∧ Done (sevenEndsRuleStep χ) n m col (c r) := by
  by_cases h2 : TwoColours col
  swap
  · obtain ⟨a, b, D, h⟩ := id hC
    exact ⟨u, le_rfl, E.le, sevenEndsReturn_done (.ring a b ⟨D, h⟩) hp (oneColour_step5 χ n m col (c u) tw h2 hp hC)⟩
  have hT := E.le
  obtain ⟨σ', d, hr, hd, hE⟩ := sevenEndsReturn_run hχ tw h2 hp hC hσ F
  have d0 : d 0 = c u := (hd 0 (by omega)).1
  have E' := hE _ u T le_rfl le_rfl E
  rw [Nat.sub_self] at E'
  obtain ⟨r, -, h3, h4⟩ := sevenEndsReturn_circleDone hχ m col σ' d hr 0 (T - u) ⟨h2, by rw [d0]; exact hC⟩ (E'.mono (by omega))
  obtain ⟨h5, h6⟩ := hd r (by omega)
  refine ⟨u + r, by omega, by omega, ?_⟩
  rw [← h5]; exact sevenEndsReturn_done h6 (hr.inj r) h4

/-- What is final stays. -/
theorem sevenEndsReturn_rests (F : SevenEndsRuleFollows χ col σ c u T) (hr : u ≤ r) (hD : Done (sevenEndsRuleStep χ) n m col (c r)) : ∀ w, r ≤ w → w ≤ T → c w = c r := fun w h1 => by
  induction w, h1 using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ w h1 ih =>
    intro h2
    have h3 := ih (by omega)
    obtain ⟨s, hs, e⟩ := F w (by omega) h2
    rw [e, h3]; exact hD.2 _ s hs

/-- **An end does go in, if the ends have two colours**: from a full circle within `2 n + 4` epochs there is a round from a full circle in which an end goes in.  So `sevenEndsReturn_circle` speaks about rounds that occur. -/
theorem sevenEndsReturn_occurs (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (h : Ring (c u) a b) (hab : col a ≠ col b) (hσ : ∀ r, u ≤ r → r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c u T) (E : EpochsBetween σ (2 * n + 4) u T) : ∃ r, u ≤ r ∧ r < T ∧ Circle (c r) ∧ Departure (c r) (c (r + 1)) := by
  have hS := onCircle_step5 χ
  have hm : 0 < m := (col a).pos
  have h2 : TwoColours col := ⟨a, b, hab⟩
  have hT := E.le
  obtain ⟨σ', d, hr, hd, hE⟩ := sevenEndsReturn_run hχ tw h2 hp h.circle hσ F
  have d0 : d 0 = c u := (hd 0 (by omega)).1
  have E' := hE _ u T le_rfl le_rfl E
  rw [Nat.sub_self] at E'
  have h0 : Ring (d 0) a b := by rw [d0]; exact h
  have key : ∃ r, r + 1 ≤ T - u ∧ Ring (d r) a b ∧ ¬ NoHeir3 m (d r) ∧ ¬ Circle (d (r + 1)) := by
    by_cases hN : NoHeir3 m (d 0)
    · obtain ⟨v, hT1, hT2⟩ := epochsBetween_split E'
      obtain ⟨w, -, h4, hw, -, -, hG⟩ := to_grid_run_of hS hr h2 h0 ((noHeir3_iff hm h0).1 hN) hT1
      obtain ⟨r, -, h6, h7, h8, h9, -⟩ := grid_run_of (X := False) hS hr hw hab ((grid3_iff hw (hr.inj w) hr.twice).1 hG) (fun h => h.elim) (epochsBetween_start h4 hT2)
      exact ⟨r, h6, h7, fun h' => h8 ((noHeir3_iff hm h7).1 h'), h9.2⟩
    · have hN' := hN
      rw [noHeir3_iff hm h0] at hN'
      unfold TwoGrid.NoH at hN'
      push Not at hN'
      obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
      obtain ⟨v, hv, hv'⟩ := E'.mono (show 1 ≤ 2 * n + 4 by omega)
      have hv' : v ≤ T - u := hv'
      obtain ⟨r, -, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h0 he hja hjb hj hv
      exact ⟨r, h6.trans hv', by rw [h7]; exact h0, by rw [h7]; exact hN, h8.2⟩
  obtain ⟨r, h3, h4, h5, h6⟩ := key
  obtain ⟨s, hs, e⟩ := hr.step r
  have D := sevenEndsReturn_opens hχ tw h2 (hr.inj r) h4 hs e h5 h6
  have h7 := h4.circle
  rw [(hd r (by omega)).1, (hd (r + 1) (by omega)).1] at D
  rw [(hd r (by omega)).1] at h7
  exact ⟨u + r, by omega, by omega, h7, D⟩

end Runs

/-! ## Six robots from the starts of `SixGoalEndsThree` -/

section Six

variable {m : ℕ} {M Y W X : ℝ} {k : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- **Six robots from the starts of #7859: the changed program separates within `608` epochs**, for every choice and every schedule without empty rounds until `T`. -/
theorem sevenEndsReturn_six (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (hσ : ∀ r, r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 608 0 T) : ∃ r, r ≤ T ∧ Done (sevenEndsRuleStep χ) 6 m col (c r) ∧ ∀ w, r ≤ w → w ≤ T → c w = c r := by
  obtain ⟨v, E1, E2⟩ := epochsBetween_split (a := 6) (b := 99 * 6 + 8) E
  have hv := E2.le
  obtain ⟨r, h1, hC, -, S, -⟩ := sevenEndsWindow_reach hχ tw I c0 (fun r h1 h2 => F r h1 (by omega)) E1
  obtain ⟨w, h2, h3, h4⟩ := sevenEndsReturn_separated hχ tw S.inj hC (fun r _ h => hσ r h) (fun r' _ h => F r' (Nat.zero_le r') h) (epochsBetween_start h1 E2)
  exact ⟨w, h3, h4, sevenEndsReturn_rests F (Nat.zero_le w) h4⟩

/-- **From these starts an end does go in after a full circle, if the robots `0` and `1` have two colours**: within `22` epochs.  Then `sevenEndsReturn_circle` gives the next full circle. -/
theorem sevenEndsReturn_sixDeparts (hχ : Chooser χ) (tw : Twice col) (hab : col 0 ≠ col 1) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (hσ : ∀ r, r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 22 0 T) : ∃ r, r < T ∧ Circle (c r) ∧ Departure (c r) (c (r + 1)) := by
  obtain ⟨v, E1, E2⟩ := epochsBetween_split (a := 6) (b := 2 * 6 + 4) E
  have hv := E2.le
  obtain ⟨r, h1, hC, -, S, -⟩ := sevenEndsWindow_reach hχ tw I c0 (fun r h1 h2 => F r h1 (by omega)) E1
  obtain ⟨a, b, D, hon⟩ := id hC
  obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique (sevenEndsLandings_circle S.pair hC).1 D
  obtain ⟨w, -, h3, h4⟩ := sevenEndsReturn_occurs hχ tw S.inj ⟨D, hon⟩ hab (fun r _ h => hσ r h) (fun r' _ h => F r' (Nat.zero_le r') h) (epochsBetween_start h1 E2)
  exact ⟨w, h3, h4⟩

/-- **Every fair run of the changed program from these starts separates and then rests.** -/
theorem sevenEndsReturn_fair (hχ : Chooser χ) (tw : Twice col) (hσ : IsSSync σ) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X)
    (F : ∀ T, SevenEndsRuleFollows χ col σ c 0 T) : ∃ r, Done (sevenEndsRuleStep χ) 6 m col (c r) ∧ ∀ w, r ≤ w → c w = c r := by
  obtain ⟨T, E⟩ := exists_epochsBetween hσ.2 608 0
  obtain ⟨r, -, hD, -⟩ := sevenEndsReturn_six hχ tw I c0 (fun r _ => hσ.1 r) (F T) E
  exact ⟨r, hD, fun w h => sevenEndsReturn_rests (F w) (Nat.zero_le r) hD w h le_rfl⟩

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn
