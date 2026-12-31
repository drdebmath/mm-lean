module

public import MobilityMatters.Survey.Separation.Opaque.FiveLossKinds
public import MobilityMatters.Survey.Separation.Opaque.FiveInside
public import MobilityMatters.Survey.Separation.Opaque.FourRise

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, losses that are not wild

Hub task #7279 (continues #7270, `Opaque/FiveLossKinds.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046),
never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  No survey row is booked.

A round is a **loss** (`FiveMixedRoundsLoss`) or **wild** (`FiveMixedRoundsWild`) as in `Opaque/FiveMixedRounds.lean`.  The kinds of moves are those of
`FiveSideRoundsKind`: 3 is `sinkBy` inside the disc, 4 and 5 end on the semicircle over the two ends.  "Calm" of #7270 is not needed here: the ends may
move and a `FiveLonelyArc` is allowed.  "No end goes inside" means `o * c r e 0 ≤ o * c (r + 1) e 0` and `o * c (r + 1) f 0 ≤ o * c r f 0`.

| source | Lean name | status |
|---|---|---|
| what a robot below level ends does in a round if one other robot is below: it rests, or the state is the end phase, or both are on the semicircle and it stays on it, or it makes a short move of kind 3, 4 or 5 to a place on no line through the other one and an end | `fiveLoudLosses_move`, `fiveLoudLosses_step` | PROVED, hypotheses: `Chooser χ`, `Twice col`, distinct places, `Pair`, no other robots (`_step`: `Run`, `n = 4`, `Pair`) |
| **items (1) and (2): a loss round that is not wild.** Either both ends rest, the two lower robots were in one column, the upper one sinks (kind 3) and the lower one lands on the semicircle (kind 4 or 5); or exactly one end moves, it goes out, and the one other mover is in the disc and makes a short move onto the line through the new place of that end and the last robot, which rests outside the disc. Afterwards the two lower robots are in two columns | `fiveLoudLosses_loss` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in this round, no end goes inside in it, not wild, a loss |
| two columns below stay two columns | `fiveLoudLosses_columns` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` with the same ends in this round and the next one, the same level |
| two losses that are not wild: in the first one the lower robots were in one column | `fiveLoudLosses_first` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in the first round, no end goes inside up to the second loss round and in it |
| **item (3): at most 2 losses that are not wild, at most 1 if the lower robots start in two columns**, wild rounds between them or not | `fiveLoudLosses_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t`, no end goes inside from round `t` to `T - 1` |
| all losses `≤` wild rounds `+ 2` | `fiveLoudLosses_all` | PROVED, the same hypotheses |
| that a loss with a moving end occurs in a run | no name | OPEN, seen in the search only |
| whether 2 is attained | no name | OPEN; 1 is attained, by `FiveLossKinds.fiveLossKinds_run` |
| loss rounds in which an end goes inside | no name | OPEN, excluded by hypothesis |
| five robots or more | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

Let `e`, `f` be the level ends and `j`, `k` the two robots below.  If one of them dives, all are in the disc and the state is the end phase, in which the
two never get in line with an end.  Two places on the semicircle are not in line with an end either.  So with resting ends one robot sinks, and
this needs the other one below it in its column.  An end moves only if a robot below is outside the disc; that one rests, so the other
one is the second mover.  Different columns stay different, since a short move goes less than a third of the way.  So at most one loss begins in one
column.

Now let `e` go out in a loss that begins in two columns, `X` the old distance of the ends.  Then `j` lands on the old semicircle, at distance `U` from the
column of `f`, on the line from `k` to the new place of `e`, which is at least `4 * X` from `f`.  So the depth `h` of `k` is at most `4 / 3` of the depth of
`j`, and `9 * h ^ 2 ≤ 16 * U * (X - U)`.  If `f` goes out later, it goes so far that `k` is in the disc, and stays there.  Before that `j` lands
on a semicircle at most once for each distance of the ends, and its distance to the column of `f` is then at least `U` and at most `4 / 9` of the distance of
the ends.  A place there is too deep, or not deep enough, for a line through `k` and a later new place of `e` or of `f`.  So there is no other loss.

## The search before the proof

A scratch program in Python with the whole program, stages 3 to 5 included, about 5.5 CPU-minutes, in the notes of #7279 (not in the repository); 1500 bits,
not exact arithmetic, and `Free5` is tested by a finite list.  The control with the same code: 3038 whole runs of four robots, all end separated.
In 10907 stretches of at most 16 rounds: losses that are not wild with a moving end are an end that goes out with kind 3 (349, always from one column)
or with kind 4 (270, always in two columns), and never more than one loss in a stretch.  No pair with a dive was hit by an aimed try, and an end that goes
inside was not tried with a second mover.  This is evidence, no proof.

## What is left, as a flat list

1. Loss rounds that are not wild in which an end goes inside, for four robots.
2. Whether two losses that are not wild occur in one such series; the search has seen one at most.
3. The same for five robots or more.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLoudLosses

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl pl_world frame apart_iff world_k InFr w_others number_low)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds
open MobilityMatters.Survey.Separation.Opaque.FiveSideRounds
open MobilityMatters.Survey.Separation.Opaque.FiveLossKinds

noncomputable section

open Classical

/-! ## The move of a robot below, in its own frame -/

section Frame

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i j k a b : Fin n} {χ : Choice} {S : Finset P} {A B x z : P}

/-- The place `x` is at no rational multiple of `π` on the circle over `A`, `B`. -/
def FiveLoudLossesIrr (A B x : P) : Prop := ∀ u : ℚ, x 1 - A 1 ≠ -(radius A B * Real.sin (u * Real.pi))

/-- A good place on the semicircle is no rational one. -/
theorem fiveLoudLosses_irr (hl : A 1 = B 1) (hab : A 0 < B 0) (hA : A ∈ S) (hB : B ∈ S) (hz : z 1 ≠ A 1) (hG : Good5 S z x)
    (hC : OnCirc A B x) (hlt : x 1 < A 1) : FiveLoudLossesIrr A B x := by
  intro u hu
  have hR := (radius_pos' hab).ne'
  have e : ∀ v : P, out z v 1 = v := fun v => P_ext (by simp [out]) (by simp [out])
  have h := hG.1 A hA B hB 1 1 le_rfl le_rfl
  simp only [e] at h
  refine h hl hz.symm hab (FourRise.ratPt_of hab hC hlt (r := u) ?_)
  show (x 1 - A 1) / radius A B = _
  rw [hu]; field_simp

/-- With one other robot `k` below, a robot below sees it. -/
theorem fiveLoudLosses_sees (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (hl : q a 1 = q b 1)
    (ia : i ≠ a) (ib : i ≠ b) (ka : k ≠ a) (kb : k ≠ b) (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) : SeesOpaque q i k := by
  rw [fiveLonely_sees]
  rintro l li lk ⟨u, u0, u1, -, d1⟩
  have h1 := (hin i ia ib).1
  have h2 := (hin k ka kb).1
  have h3 : q l 1 = q a 1 := by
    rcases hall l with h | h | h | h
    · rw [h]
    · rw [h, hl]
    · exact absurd h li
    · exact absurd h lk
  rw [h3] at d1
  nlinarith

/-- **What a robot `i` below level ends `a`, `b` does if there is one other robot `k` below**, in its frame.  It stays; or it sees both ends and is in the
disc, and then it dives; or it makes a long move on the full semicircle; or it goes less than a third of the way to any other column, to a good place:
by `sinkBy` over `k` in its column, or onto the semicircle. -/
theorem fiveLoudLosses_frame (hχ : Chooser χ) (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) :
    rule5By χ (q i) (globalView col q i) = q i ∨ (SeesOpaque q i a ∧ SeesOpaque q i b ∧ InDisc (q a) (q b) (q i) ∧
      ((OnCirc (q a) (q b) (q i) ∧ (∀ u, Loose (q a) (q b) ((globalView col q i).image Prod.fst) u → InDisc (q a) (q b) u) ∧
          ∃ r, act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) = .jump r) ∨
        (OnCirc (q a) (q b) (q i) ∧ AllCirc (q a) (q b) ((globalView col q i).image Prod.fst) ∧
          OnCirc (q a) (q b) (rule5By χ (q i) (globalView col q i))) ∨
        (|rule5By χ (q i) (globalView col q i) 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧
          Good5 ((globalView col q i).image Prod.fst) (q i) (rule5By χ (q i) (globalView col q i)) ∧
          ((¬ OnCirc (q a) (q b) (q i) ∧ q k 0 = q i 0 ∧ q k 1 < q i 1 ∧
              rule5By χ (q i) (globalView col q i) =
                sinkBy χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
                  ((globalView col q i).image Prod.fst)) ∨
            OnCirc (q a) (q b) (rule5By χ (q i) (globalView col q i)))))) := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hs := fiveLossKinds_sees hl hin ia ib hall
  rcases mid_frame (col := col) hχ hq hl hab hin ia ib hs with M | ⟨sa, sb, hD, -⟩
  · exact Or.inl M
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin ia ib
  have ea := ea sa
  have eb := eb sb
  have hown := own_not (col := col) (i := i) hq
  have haS : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hbS : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, i2.ne⟩
  have low : ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1 → y = q k := fun y hy h => by
    obtain ⟨r, r1, -, rfl⟩ := mem_vis.1 hy
    rcases hall r with e | e | e | e
    · rw [e] at h; linarith
    · rw [e, ← hl] at h; linarith
    · exact absurd e r1
    · rw [e]
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h)
    · have := h.le a; linarith
    · have := h.le b; linarith
  have hAb : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := by
    rintro (h | ⟨y, hy, h1, h2, h3⟩)
    · linarith
    · obtain ⟨r, -, -, rfl⟩ := mem_vis.1 hy
      have := (hin r (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])).1; linarith
  have hAb' := not_exists.1 (not_or.1 hAb).2
  have e1 : rule5By χ (q i) (globalView col q i) = if OnCirc (q a) (q b) (q i) then
      circleRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)
      else looseRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) := by
    unfold rule5By
    rw [ite_eq_right hT, ea, eb]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right i1.ne, ite_eq_right hAb]
  rw [e1]
  have short : ∀ x, x = slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) → OnCirc (q a) (q b) (q i) →
      |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧ Good5 ((globalView col q i).image Prod.fst) (q i) x ∧
        OnCirc (q a) (q b) x := by
    rintro x rfl c5
    have hn := slide5_near hχ hab haS hown c5 i1
    exact ⟨hn, slide5_good5 hχ hab haS hbS hown c5 i1, fiveLossKinds_shift hab haS hbS c5 i1 hn⟩
  by_cases c5 : OnCirc (q a) (q b) (q i)
  · rw [ite_eq_left c5]
    unfold circleRule5By
    split_ifs with d1 d2 d3 d4
    · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
          (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
      | stay => exact Or.inl rfl
      | project =>
        have hn : |slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 0 - q i 0| <
            horiz (q i) ((globalView col q i).image Prod.fst) / 3 := (slide_short hab haS hbS hown c5 i1).2.2.1
        exact Or.inr ⟨sa, sb, hD, Or.inr (Or.inr ⟨hn, good5_of_good (slide_good hab haS hbS hown c5 i1),
          Or.inr (fiveLossKinds_shift hab haS hbS c5 i1 hn)⟩)⟩
      | jump r =>
        refine Or.inr ⟨sa, sb, hD, Or.inl ⟨c5, fun u hu => ?_, r, rfl⟩⟩
        rcases d1 with d1 | d1
        · exact absurd hu (d1 u)
        · exact d1.1.2 u hu
      | go u =>
        have hA := long_circ (globalView col q i) hab hAb' d1 h
        rcases fiveBills_go hq hm hl hab ia ib i1 c5 hA h with g | g
        · exact Or.inl g
        · exact Or.inr ⟨sa, sb, hD, Or.inr (Or.inl ⟨c5, hA, g⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := short _ rfl c5
      exact Or.inr ⟨sa, sb, hD, Or.inr (Or.inr ⟨h1, h2, Or.inr h3⟩)⟩
    · exact Or.inl rfl
    · obtain ⟨h1, h2, h3⟩ := short _ rfl c5
      exact Or.inr ⟨sa, sb, hD, Or.inr (Or.inr ⟨h1, h2, Or.inr h3⟩)⟩
    · exact Or.inl rfl
  · rw [ite_eq_right c5]
    unfold looseRule5By
    rw [ite_eq_right (not_not.2 hD)]
    split_ifs with d2 d3
    · exact Or.inl rfl
    · refine Or.inr ⟨sa, sb, hD, Or.inr (Or.inr ⟨fiveLossKinds_sink_near hχ hc, sink_good5 hχ hc hown, Or.inl ⟨c5, ?_⟩⟩)⟩
      rcases d3 with ⟨y, hy, y0, y1⟩ | ⟨⟨y, hy, y1, y0⟩, y', hy', y1', y0'⟩
      · have := low y hy y1.le
        rw [this] at y0 y1; exact ⟨y0, y1, by rw [ea, eb]⟩
      · rw [low y hy y1.le] at y0
        rw [low y' hy' y1'.le] at y0'
        linarith
    · exact Or.inr ⟨sa, sb, hD, Or.inr (Or.inr ⟨down5_near hχ hc hab hD c5, down_good5 hχ hc hab hD c5,
        Or.inr (down_low hχ hc hab hD c5 i1).1⟩)⟩

/-- **While `k` is outside, a robot on the semicircle that hides nobody and is at no rational place rests**, in its frame. -/
theorem fiveLoudLosses_frame_rest (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b) (ki : k ≠ i) (ka : k ≠ a) (kb : k ≠ b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) (c5 : OnCirc (q a) (q b) (q i)) (hk : ¬ InDisc (q a) (q b) (q k))
    (ta : turn (q a) (q k) (q i) ≠ 0) (tb : turn (q b) (q k) (q i) ≠ 0) (hI : FiveLoudLossesIrr (q a) (q b) (q i)) :
    rule5By χ (q i) (globalView col q i) = q i := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hs := fiveLossKinds_sees hl hin ia ib hall
  rcases mid_frame (col := col) hχ hq hl hab hin ia ib hs with M | ⟨sa, sb, hD, -⟩
  · exact M
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin ia ib
  have ea := ea sa
  have eb := eb sb
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h)
    · have := h.le a; linarith
    · have := h.le b; linarith
  have hAb : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := by
    rintro (h | ⟨y, hy, h1, h2, h3⟩)
    · linarith
    · obtain ⟨r, -, -, rfl⟩ := mem_vis.1 hy
      have := (hin r (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])).1; linarith
  have hkL : Loose (q a) (q b) ((globalView col q i).image Prod.fst) (q k) :=
    ⟨mem_vis.2 ⟨k, ki, fiveLoudLosses_sees hin hl ia ib ka kb hall, rfl⟩, hq.ne ka, hq.ne kb, (hin k ka kb).1, fun h => hk (le_of_eq h)⟩
  unfold rule5By
  rw [ite_eq_right hT, ea, eb]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right i1.ne, ite_eq_right hAb, ite_eq_left c5]
  unfold circleRule5By
  have d1 : ¬ ((∀ u, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) u) ∨
      (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))) := by
    rintro (h | h)
    · exact h _ hkL
    · exact hk (h.1.2 _ hkL)
  have d2 : ¬ Blocks5 (q a) (q b) (q i) ((globalView col q i).image Prod.fst) := by
    rintro ⟨u, ⟨hu, ua, ub, -⟩, -, -, w, hw, ht, -⟩
    have : u = q k := by
      obtain ⟨r, r1, -, rfl⟩ := mem_vis.1 hu
      rcases hall r with h | h | h | h
      · exact absurd (by rw [h]) ua
      · exact absurd (by rw [h]) ub
      · exact absurd h r1
      · rw [h]
    rw [this] at ht
    rcases Finset.mem_insert.1 hw with h | h
    · rw [h] at ht; exact ta ht
    · rw [Finset.mem_singleton.1 h] at ht; exact tb ht
  have d4 : ¬ RatAngle (viewAt (q a) (q b) (q i) (globalView col q i)) := by
    rintro ⟨u, hu⟩
    have hR := (radius_pos' hab).ne'
    have hu : (q i 1 - q a 1) / radius (q a) (q b) = -Real.sin (u * Real.pi) := hu
    rw [div_eq_iff hR] at hu
    exact hI u (by rw [hu]; ring)
  rw [ite_eq_right d1, ite_eq_right d2, ite_eq_right d4]
  split_ifs <;> rfl

end Frame

/-! ## The end phase: a dive puts all robots into `ThreeInside.Phase` -/

section Inside

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i j k a b e f : Fin n} {χ : Choice} {o s : ℝ} {R : View m}

/-- **If one robot of four dives, the state is the end phase**, in which nobody moves but by a dive. -/
theorem fiveLoudLosses_phase (htw : Twice col) (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (hs : s = 1 ∨ s = -1)
    {a' b' : Fin n} (hf : InFr s a b a' b') (hi : i ∈ body a b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) (see : ∀ r, r ≠ i → SeesOpaque p i r) {r : ℝ}
    (hL : act3 (chart (viewAt (fl s p a') (fl s p b') (fl s p i) (globalView col (fl s p) i)))
      (Apart3 (viewAt (fl s p a') (fl s p b') (fl s p i) (globalView col (fl s p) i))) = .jump r) :
    ∃ R : View m, Fix R col a b ∧ Phase R col a b p := by
  obtain ⟨a'', b'', hf', H', hun, hch⟩ := frame (col := col) hm H hp hs
  have hab' : a'' = a' ∧ b'' = b' := by
    rcases hf with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases hf' with ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [h] at h'; norm_num at h'
    · rw [h] at h'; norm_num at h'
    · exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hab'
  have hv : globalView col (fl s p) i = InnerPoint.allOthers (fl s p) col i := by
    unfold globalView InnerPoint.allOthers
    congr 1
    refine Finset.filter_congr fun j _ => ⟨fun h => h.1, fun h => ⟨h, (sees_flip hs p i j).2 (see j h)⟩⟩
  have e1 : viewAt (fl s p a'') (fl s p b'') (fl s p i) (InnerPoint.allOthers (fl s p) col i) =
      Revised.viewIn (fun j => Program.flip s (p j)) a'' b'' col i := viewAt_all _ _ _ _
  rw [hv, e1, hch i, propext (apart_iff hs H hp hun i)] at hL
  have U := pl_world hm H hp htw
  obtain ⟨L, hU, -⟩ := act3_jump hL
  have hRn : (rv (pl m p a b) col s i).n = n := InnerPoint.viewIn_n U hs i
  have hRk : (rv (pl m p a b) col s i).k = (Finset.univ.image col).card := world_k U s i
  have hab : col a = col b := (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).1 L.1.2.1
  have nA : ¬ ((rv (pl m p a b) col s i).Arc (rv (pl m p a b) col s i).me ∨ (rv (pl m p a b) col s i).arcs.Nonempty) := by
    rintro (h | h)
    · exact hU.1.2 h
    · have hF : follow3 (rv (pl m p a b) col s i) (ThreeWaiting.Ap p a b) ≠ .jump r := by
        unfold follow3; split_ifs <;> simp
      have hP : (rv (pl m p a b) col s i).pack ≠ .jump r := by unfold View.pack; split_ifs <;> simp
      have hD : lead3 (rv (pl m p a b) col s i) ≠ .jump r := by unfold lead3 leadTwo3 leadOne3; split_ifs <;> simp
      unfold act3 at hL
      split_ifs at hL
      all_goals first | exact hF hL | exact hP hL | exact hD hL
  have me : (rv (pl m p a b) col s i).me = InnerPoint.refl s (pl m p a b i) := rfl
  have hOn : OnC (pl m p a b i) := by have := hU.1.1; rw [me] at this; exact (ThreeWaiting.onC_frame hs _).1 this
  -- the colours
  have hsec : 1 ≤ (rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (rv (pl m p a b) col s i).me) := by
    unfold View.sect; exact Nat.le_add_left 1 _
  have hk1 : 1 < (Finset.univ.image col).card := by rw [← hRk]; exact hsec.trans_lt hU.2
  have h2 : TwoColours col := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hk1
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x', y', hxy⟩
  have ne : ∀ u v, (∀ r, r = a ∨ r = b ∨ r = u ∨ r = v) → col u ≠ col a := by
    intro u v hall h
    have hv : col v = col a := by
      obtain ⟨w, w1, w2⟩ := htw v
      rcases hall w with h' | h' | h' | h'
      · rw [← w2, h']
      · rw [← w2, h', hab]
      · rw [← w2, h', h]
      · exact absurd h' w1
    obtain ⟨x, y, hxy⟩ := h2
    have : ∀ x, col x = col a := fun x => by
      rcases hall x with h' | h' | h' | h' <;> rw [h']
      · exact hab.symm
      · exact h
      · exact hv
    exact hxy ((this x).trans (this y).symm)
  have hci := ne i k hall
  have hcard : (Finset.univ.image col).card ≤ 2 := by
    have hck := ne k i fun r => by
      rcases hall r with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
    have hik' : col k = col i := by
      obtain ⟨w, w1, w2⟩ := htw i
      rcases hall w with h' | h' | h' | h'
      · exact absurd (by rw [← w2, h']) hci
      · exact absurd (by rw [← w2, h', hab]) hci
      · exact absurd h' w1
      · rw [← w2, h']
    have : Finset.univ.image col ⊆ {col a, col i} := fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hall y with h' | h' | h' | h' <;> rw [h']
      · exact Or.inl rfl
      · exact Or.inl hab.symm
      · exact Or.inr rfl
      · exact Or.inr hik'
    exact (Finset.card_le_card this).trans Finset.card_le_two
  have hnum : Codes.number col (col a) (col i) = 1 := by
    have h1 := number_low hci
    have h3 := (Codes.number_le (col := col) (col a) i).1
    omega
  have hs1 : (rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (rv (pl m p a b) col s i).me) = 1 := by
    have := hU.2; rw [hRk] at this; omega
  have hG : ∀ j ∈ body a b, ThreeWaiting.Good (rv (pl m p a b) col s i) (pl m p a b) col a j := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]
      refine Or.inl ⟨hOn, fun h => hU.1.2 ?_, ?_, ?_, ?_⟩
      · rw [me]; exact (arc_refl hs _).2 h
      · have := L.1.1.2.2 hU.1.1 hU.1.2; rwa [me, idx_refl] at this
      · rcases L.2.1 with h | h | h
        · exact absurd h hU.1.2
        · have := h.2; rwa [me, idx_refl] at this
        · exact absurd hU.1.1 h.1
      · rw [hnum]; rwa [me, idx_refl] at hs1
    · refine legit_places U hRn hRk hs hi L (fun x hx hxi hA => nA (Or.inr ⟨(InnerPoint.refl s (pl m p a b x), col x),
        Finset.mem_filter.2 ⟨(w_others U hs).2 ⟨x, hx, hxi, rfl⟩, (arc_refl hs _).2 hA⟩⟩)) j hj hji
  refine ⟨_, ⟨hm, htw, h2, hab, hRn, hRk⟩, H, hp, L.2.2.1, hG, ?_⟩
  have hE := L.2.2.2
  rw [ite_eq_right nA] at hE
  rcases hE with ⟨x, hx⟩ | h | ⟨x, hx, h⟩ | ⟨-, h⟩
  · obtain ⟨hx, hC⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 hx).1
    exact Or.inl ⟨j, hj, fun h => hC ((ThreeWaiting.onC_frame hs _).2 h)⟩
  · exact absurd hU.1.1 h
  · obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
    rw [idx_refl] at h
    exact Or.inr ⟨j, hj, h⟩
  · rw [me, idx_refl] at h
    exact Or.inr ⟨i, hi, h⟩

/-- In the end phase two robots between the ends are in two columns. -/
theorem fiveLoudLosses_phase_columns (I : Phase R col a b p) (hj : j ∈ body a b) (hk : k ∈ body a b) (hjk : j ≠ k) : p j 0 ≠ p k 0 := by
  intro h
  have hA := (ap_iff I.diam).1 I.apart
  by_cases h1 : OnCirc (p a) (p b) (p j)
  · by_cases h2 : OnCirc (p a) (p b) (p k)
    · have l1 := (I.diam.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1
      have l2 := (I.diam.below k (mem_body.1 hk).1 (mem_body.1 hk).2).1
      unfold OnCirc at h1 h2
      rw [h] at h1
      have : (p j 1 - p k 1) * ((p a 1 - p j 1) + (p a 1 - p k 1)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hjk (I.inj (P_ext h (by linarith)))
      · linarith
    · exact (hA k j h2 hjk).1 h
  · exact (hA j k h1 hjk.symm).1 h.symm

/-- **Two robots that dive in one round are at mirror places afterwards**, so no end is on their line. -/
theorem fiveLoudLosses_phase_pair (hF : Fix R col a b) (I : Phase R col a b p) {τ : Set (Fin n)} {t : Fin n → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hjk : j ≠ k) (hj : step5 χ n m col τ t p j ≠ p j) (hk : step5 χ n m col τ t p k ≠ p k) :
    turn (step5 χ n m col τ t p j) (step5 χ n m col τ t p k) (p a) ≠ 0 ∧ turn (step5 χ n m col τ t p j) (step5 χ n m col τ t p k) (p b) ≠ 0 := by
  rw [phase_step5 χ hF I τ ht, I.step_eq hF τ ht] at hj hk ⊢
  have tj : j ∈ τ ∧ Top R col a b p j := by by_contra h; exact hj (ite_eq_right h)
  have tk : k ∈ τ ∧ Top R col a b p k := by by_contra h; exact hk (ite_eq_right h)
  simp only [ite_eq_left tj, ite_eq_left tk]
  rw [(I.tops_mirror hF tj.2 tk.2 hjk).2]
  have L := (I.lands hF tj.2).1
  have h1 := L.low
  have h2 := L.side
  have lev := I.diam.level
  generalize place R col a b p j = d at h1 h2
  have key : ∀ w : P, w 1 = p a 1 → turn d (mir (p a) (p b) d) w ≠ 0 := by
    intro w hw h
    have e0 : mir (p a) (p b) d 0 = 2 * midX (p a) (p b) - d 0 := rfl
    have e1 : mir (p a) (p b) d 1 = d 1 := rfl
    unfold turn at h
    rw [e0, e1, hw] at h
    have : (midX (p a) (p b) - d 0) * (p a 1 - d 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h2 (by linarith)
    · linarith
  exact ⟨key _ rfl, key _ lev.symm⟩

/-- The two robots of `Diam` are the two level ends above all others. -/
theorem fiveLoudLosses_diam (H : Pair o p e f) (D : Diam p a b) :
    ((a = e ∧ b = f) ∨ (a = f ∧ b = e)) ∧ ∀ i, i ≠ e → i ≠ f → Cap (p e) (p f) (p i) := by
  have lev := H.lev
  have ha : a = e ∨ a = f := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have l1 := H.low a h1 h2
    by_cases hb : b = e
    · have := D.level; rw [hb] at this; linarith
    · linarith [(D.below e (Ne.symm h1) (Ne.symm hb)).1]
  have hb : b = e ∨ b = f := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have l1 := H.low b h1 h2
    have := D.level
    rcases ha with h | h <;> rw [h] at this <;> linarith
  have hE : (a = e ∧ b = f) ∨ (a = f ∧ b = e) := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have := D.left; rw [ha, hb] at this; exact absurd this (lt_irrefl _)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · have := D.left; rw [ha, hb] at this; exact absurd this (lt_irrefl _)
  refine ⟨hE, fun i ie jf => ?_⟩
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (inDisc_iff D.left).1 (D.below i ie jf).2
  · exact (fiveBills_cap_swap H _).1 ((inDisc_iff D.left).1 (D.below i jf ie).2)

end Inside

/-! ## The move of a robot below, in the plane -/

section World

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j k a b : Fin n} {χ : Choice} {τ : Set (Fin n)} {t : Fin n → ℝ} {x y : P} {s : ℝ}

/-- The place `x` is less than a third of the way from robot `j` to any other column. -/
def FiveLoudLossesNear (p : Config n) (j : Fin n) (x : P) : Prop := ∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3

/-- The circle and the disc over the ends, in a frame. -/
theorem fiveLoudLosses_flip (H : Pair o p e f) (hs : s = 1 ∨ s = -1) (hE : (a = e ∧ b = f) ∨ (a = f ∧ b = e)) (hab : fl s p a 0 < fl s p b 0)
    (y0 : y 0 = s * x 0) (y1 : y 1 = x 1) :
    (OnCirc (fl s p a) (fl s p b) y ↔ Rim (p e) (p f) x) ∧ (InDisc (fl s p a) (fl s p b) y ↔ Cap (p e) (p f) x) ∧
      (FiveLoudLossesIrr (fl s p a) (fl s p b) y ↔ FiveLoudLossesIrr (p e) (p f) x) := by
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  have lev := H.lev
  refine ⟨?_, ?_, ?_⟩
  · rw [onCirc_iff hab, k0, k0, k1, y0, y1]
    unfold Rim
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with h | h <;> rw [h] <;> (try rw [lev]) <;> constructor <;> intro h <;> linarith
  · rw [inDisc_iff hab, k0, k0, k1, y0, y1]
    unfold Cap
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with h | h <;> rw [h] <;> (try rw [lev]) <;> constructor <;> intro h <;> linarith
  · have hr : radius (fl s p a) (fl s p b) = radius (p e) (p f) := by
      unfold radius
      rw [k0, k0]
      have e1 : ∀ u v : ℝ, |s * u - s * v| = |u - v| := fun u v => by
        rw [← mul_sub, abs_mul]; rcases hs with h | h <;> rw [h] <;> norm_num
      rw [e1]
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [abs_sub_comm]
    have hl : fl s p a 1 = p e 1 := by rw [k1]; rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, lev]
    unfold FiveLoudLossesIrr
    rw [hr, hl, y1]

/-- `turn` in a frame. -/
theorem fiveLoudLosses_turn {u v : Fin n} (y0 : y 0 = s * x 0) (y1 : y 1 = x 1) :
    turn (fl s p u) (fl s p v) y = s * turn (p u) (p v) x := by
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  unfold turn; rw [k0, k0, k1, k1, y0, y1]; ring

/-- **What a robot `j` below level ends `e`, `f` does in a round if `k` is the only other robot below**, for every choice.  It stays; or it is in the
disc, and
* the state is the end phase (only then a robot dives); or
* both `j` and `k` are on the semicircle, and `j` stays on it (a long move); or
* it goes less than a third of the way to any other column, to a place on no line through `k` and an end, and either `k` was below it in its column
  and it makes a `sinkBy` (kind 3), or it ends on the semicircle at no rational place (kinds 4 and 5). -/
theorem fiveLoudLosses_move (hχ : Chooser χ) (htw : Twice col) (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f)
    (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (hall : ∀ r, r = e ∨ r = f ∨ r = j ∨ r = k) (ht : ∀ i, t i = 1 ∨ t i = -1) :
    step5 χ n m col τ t p j = p j ∨ (Cap (p e) (p f) (p j) ∧
      ((∃ (R : View m) (a b : Fin n), Fix R col a b ∧ Phase R col a b p) ∨
        (Rim (p e) (p f) (p j) ∧ Rim (p e) (p f) (p k) ∧ Rim (p e) (p f) (step5 χ n m col τ t p j)) ∨
        (FiveLoudLossesNear p j (step5 χ n m col τ t p j) ∧ turn (p e) (p k) (step5 χ n m col τ t p j) ≠ 0 ∧
          turn (p f) (p k) (step5 χ n m col τ t p j) ≠ 0 ∧
          ((¬ Rim (p e) (p f) (p j) ∧ p k 0 = p j 0 ∧ p k 1 < p j 1 ∧ FiveLossKindsSink χ col p j (step5 χ n m col τ t p j)) ∨
            (Rim (p e) (p f) (step5 χ n m col τ t p j) ∧ FiveLoudLossesIrr (p e) (p f) (step5 χ n m col τ t p j)))))) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hm : 0 < m := Fin.pos (col j)
  have hlow := fiveInside_low (m := m) (col := col) hχ hp H (τ := τ) ht je jf
  have hs := ht j
  have e1 : step5 χ n m col τ t p j = Program.flip (t j) (rule5By χ (fl (t j) p j) (globalView col (fl (t j) p) j)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  generalize step5 χ n m col τ t p j = X at hlow e1 ⊢
  generalize t j = s at hs e1
  clear hσ ht
  have hq := fl_inj hs hp
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have sa : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have s0 : s ≠ 0 := fun h => by rw [h] at ss; norm_num at ss
  have sd : ∀ u v : ℝ, |s * u - s * v| = |u - v| := fun u v => by rw [← mul_sub, abs_mul, sa, one_mul]
  obtain ⟨a, b, hE, hl, hab, hin⟩ := fiveLossKinds_sides H hs
  have hj : j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b ∧ ∀ r, r = a ∨ r = b ∨ r = j ∨ r = k := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨je, jf, ke, kf, hall⟩
    · refine ⟨jf, je, kf, ke, fun r => ?_⟩
      rcases hall r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  obtain ⟨ja, jb, ka, kb, hall'⟩ := hj
  have K := fiveLoudLosses_frame (col := col) hχ hm hq hl hab hin ja jb hall'
  have x0 : X 0 = s * rule5By χ (fl s p j) (globalView col (fl s p) j) 0 := by rw [e1, flip_zero']
  have x1 : X 1 = rule5By χ (fl s p j) (globalView col (fl s p) j) 1 := by rw [e1, flip_one']
  have y0 : rule5By χ (fl s p j) (globalView col (fl s p) j) 0 = s * X 0 := by rw [x0, ← mul_assoc, ss, one_mul]
  have Fj := fiveLoudLosses_flip H hs hE hab (k0 j) (k1 j)
  have Fk := fiveLoudLosses_flip H hs hE hab (k0 k) (k1 k)
  have FX := fiveLoudLosses_flip H hs hE hab y0 x1.symm
  rcases K with K | ⟨va, vb, hD, K⟩
  · left; rw [e1, K]; exact Program.flip_flip hs _
  refine Or.inr ⟨Fj.2.1.1 hD, ?_⟩
  have vk := fiveLoudLosses_sees hin hl ja jb ka kb hall'
  have hkS : fl s p k ∈ (globalView col (fl s p) j).image Prod.fst := mem_vis.2 ⟨k, hjk.symm, vk, rfl⟩
  have haS : fl s p a ∈ (globalView col (fl s p) j).image Prod.fst := mem_vis.2 ⟨a, ja.symm, va, rfl⟩
  have hbS : fl s p b ∈ (globalView col (fl s p) j).image Prod.fst := mem_vis.2 ⟨b, jb.symm, vb, rfl⟩
  rcases K with ⟨c5, hLo, r, hr⟩ | ⟨c5, hA, hC⟩ | ⟨hn, hG, K⟩
  · left
    have dk : InDisc (fl s p a) (fl s p b) (fl s p k) := by
      by_cases h : OnCirc (fl s p a) (fl s p b) (fl s p k)
      · exact le_of_eq h
      · exact hLo _ ⟨hkS, hq.ne ka, hq.ne kb, (hin k ka kb).1, h⟩
    have D : Diam (fl s p) a b := ⟨hl, hab, fun i ia ib => ⟨(hin i ia ib).1, by
      rcases hall' i with h | h | h | h
      · exact absurd h ia
      · exact absurd h ib
      · rw [h]; exact hD
      · rw [h]; exact dk⟩⟩
    obtain ⟨a', b', hf, D', -, -⟩ := frame (col := col) hm D hq hs
    have ep : (fun j => Program.flip s (fl s p j)) = p := funext fun i => Program.flip_flip hs _
    rw [ep] at D'
    have hf' : InFr s a' b' a b := by
      rcases hf with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · exact Or.inl ⟨h, h1.symm, h2.symm⟩
      · exact Or.inr ⟨h, h2.symm, h1.symm⟩
    have hb : j ∈ body a' b' ∧ ∀ r, r = a' ∨ r = b' ∨ r = j ∨ r = k := by
      rcases hf with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨mem_body.2 ⟨ja, jb⟩, hall'⟩
      · refine ⟨mem_body.2 ⟨jb, ja⟩, fun r => ?_⟩
        rcases hall' r with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    obtain ⟨R, hF, I⟩ := fiveLoudLosses_phase htw hm D' hp hs hf' hb.1 hb.2 (fun r hr => by
      rcases hall' r with h | h | h | h
      · rw [h]; exact (sees_flip hs p j a).1 va
      · rw [h]; exact (sees_flip hs p j b).1 vb
      · exact absurd h hr
      · rw [h]; exact (sees_flip hs p j k).1 vk) hr
    exact ⟨R, a', b', hF, I⟩
  · right; left
    refine ⟨Fj.1.1 c5, Fk.1.1 ?_, FX.1.1 hC⟩
    rcases hA _ hkS with h | h | h
    · exact absurd (hq h) ka
    · exact absurd (hq h) kb
    · exact h.1
  · right; right
    have hT : ∀ u, u ≠ k → fl s p u ∈ (globalView col (fl s p) j).image Prod.fst → turn (p u) (p k) X ≠ 0 := fun u hu huS h => by
      refine hG.2.2 _ huS _ hkS (hq.ne hu) ?_
      rw [fiveLoudLosses_turn y0 x1.symm, h, mul_zero]
    have heS : fl s p e ∈ (globalView col (fl s p) j).image Prod.fst ∧ fl s p f ∈ (globalView col (fl s p) j).image Prod.fst := by
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      · exact ⟨haS, hbS⟩
      · exact ⟨hbS, haS⟩
    refine ⟨fun r hr => ?_, hT e ke.symm heS.1, hT f kf.symm heS.2, ?_⟩
    · have h1 := FiveLifts.horiz_all (col := col) hq (i := j) r (by
        rw [k0, k0]; exact fun h => hr (mul_left_cancel₀ s0 h))
      rw [y0, k0, sd] at hn
      rw [k0, k0, sd] at h1
      linarith
    · rcases K with ⟨c5, g0, g1, g⟩ | K
      · refine Or.inl ⟨fun h => c5 (Fj.1.2 h), ?_, ?_, s, hs, _, x0, x1, g⟩
        · rw [k0, k0] at g0; exact mul_left_cancel₀ s0 g0
        · rwa [k1, k1] at g1
      · refine Or.inr ⟨FX.1.1 K, FX.2.2.1 (fiveLoudLosses_irr hl hab haS hbS (hin j ja jb).1.ne hG K ?_)⟩
        rw [← x1, k1]
        rcases hE with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
        · exact hlow
        · rw [H.lev]; exact hlow

/-- **While `k` is outside, a robot on the semicircle that is on no line through `k` and an end, and at no rational place, rests**, for every choice. -/
theorem fiveLoudLosses_still (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f)
    (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (hall : ∀ r, r = e ∨ r = f ∨ r = j ∨ r = k) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hj : Rim (p e) (p f) (p j)) (hk : ¬ Cap (p e) (p f) (p k)) (te : turn (p e) (p k) (p j) ≠ 0) (tf : turn (p f) (p k) (p j) ≠ 0)
    (hI : FiveLoudLossesIrr (p e) (p f) (p j)) : step5 χ n m col τ t p j = p j := by
  by_cases hσ : j ∈ τ
  swap
  · exact ite_eq_right hσ
  have hs := ht j
  have e1 : step5 χ n m col τ t p j = Program.flip (t j) (rule5By χ (fl (t j) p j) (globalView col (fl (t j) p) j)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  rw [e1]
  generalize t j = s at hs
  have hq := fl_inj hs hp
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  have s0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨a, b, hE, hl, hab, hin⟩ := fiveLossKinds_sides H hs
  have Fj := fiveLoudLosses_flip H hs hE hab (k0 j) (k1 j)
  have Fk := fiveLoudLosses_flip H hs hE hab (k0 k) (k1 k)
  have T : ∀ u, turn (p u) (p k) (p j) ≠ 0 → turn (fl s p u) (fl s p k) (fl s p j) ≠ 0 := fun u h => by
    rw [fiveLoudLosses_turn (k0 j) (k1 j)]; exact mul_ne_zero s0 h
  have K : rule5By χ (fl s p j) (globalView col (fl s p) j) = fl s p j := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fiveLoudLosses_frame_rest hχ hq hl hab hin je jf hjk.symm ke kf hall (Fj.1.2 hj) (fun h => hk (Fk.2.1.1 h)) (T _ te) (T _ tf)
        (Fj.2.2.2 hI)
    · refine fiveLoudLosses_frame_rest hχ hq hl hab hin jf je hjk.symm kf ke (fun r => ?_) (Fj.1.2 hj) (fun h => hk (Fk.2.1.1 h)) (T _ tf) (T _ te)
        (Fj.2.2.2 hI)
      rcases hall r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  rw [K]; exact Program.flip_flip hs _

end World

/-! ## Sums

Along `o` the end `f` is at `0`, the end `e` at `X`, a robot `j` at `U` with depth `D`, a robot `k` at `d` with depth `h`. -/

/-- The first loss: `e` went out to `E`, `j` is on the old semicircle and on the line through `k` and `e`.  So `k` is not deep. -/
theorem fiveLoudLosses_deep {X E U D d h : ℝ} (U0 : 0 < U) (UX : U < X) (d0 : 0 < d) (D0 : 0 < D) (h0 : 0 < h) (hE : 4 * X ≤ E)
    (hD : D ^ 2 = U * (X - U)) (hl : D * (E - d) = h * (E - U)) : 9 * h ^ 2 ≤ 16 * (U * (X - U)) := by
  have h1 : 3 * h ≤ 4 * D := by
    by_contra hc
    nlinarith [mul_pos D0 d0, mul_pos h0 U0, mul_pos h0 (show 0 < E by linarith), mul_nonneg h0.le (show 0 ≤ E - 4 * U by linarith),
      mul_pos (sub_pos.2 (not_le.1 hc)) (show 0 < E by linarith)]
  rw [← hD]; nlinarith

/-- A later loss in which `e` goes out to `E` is impossible. -/
theorem fiveLoudLosses_same_end {X1 U1 X E U D d h : ℝ} (U0 : 0 < U1) (UX : U1 < X1) (d0 : 0 < d) (dX : d < X1) (D0 : 0 < D) (h0 : 0 < h)
    (hX : 4 * X1 ≤ X) (hE : X < E) (hh : 9 * h ^ 2 ≤ 16 * (U1 * (X1 - U1))) (hU : U1 ≤ U) (hUX : 9 * U ≤ 4 * X) (hk : d * (X - d) < h ^ 2)
    (hD : D ^ 2 = U * (X - U)) (hl : D * (E - d) = h * (E - U)) : False := by
  rcases le_or_gt d U with hd | hd
  · have h1 : D ≤ h := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) (show 0 < E - d by linarith), mul_nonneg h0.le (sub_nonneg.2 hd)]
    have h2 : D ^ 2 ≤ h ^ 2 := by nlinarith
    have h3 : U1 * (4 * X1) ≤ U * X := mul_le_mul hU hX (by linarith) (by linarith)
    have h4 : 0 ≤ U * (4 * X - 9 * U) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos U0 U0, mul_pos U0 (show 0 < X1 by linarith)]
  · have h1 : h < D := by
      by_contra hc
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (show 0 ≤ E - d by linarith), mul_pos h0 (sub_pos.2 hd)]
    have h2 : h ^ 2 < D ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hd) (show 0 < X - d - U by linarith)]

/-- A later loss in which `f` goes out by `F` is impossible. -/
theorem fiveLoudLosses_other_end {X1 U1 X F U D d h : ℝ} (U0 : 0 < U1) (UX : U1 < X1) (d0 : 0 < d) (D0 : 0 < D) (h0 : 0 < h)
    (hX : 4 * X1 ≤ X) (hF : 3 * X ≤ F) (hh : 9 * h ^ 2 ≤ 16 * (U1 * (X1 - U1))) (hU : U1 ≤ U) (hUX : 9 * U ≤ 4 * X)
    (hD : D ^ 2 = U * (X - U)) (hl : D * (d + F) = h * (U + F)) : False := by
  have X0 : 0 < X := by linarith
  have F0 : 0 < F := by linarith
  have a1 : D * F ≤ h * (U + F) := by nlinarith [mul_pos D0 d0]
  rcases le_or_gt (9 * U) X with hu | hu
  · have h1 : 27 * D ≤ 28 * h := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) F0, mul_nonneg h0.le (show 0 ≤ F - 27 * U by linarith)]
    have h2 : 729 * D ^ 2 ≤ 784 * h ^ 2 := by nlinarith
    have h3 : U1 * (4 * X1) ≤ U * X := mul_le_mul hU hX (by linarith) (by linarith)
    have h4 : 0 ≤ U * (X - 9 * U) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos U0 U0, mul_pos U0 (show 0 < X1 by linarith)]
  · have h1 : 27 * D ≤ 31 * h := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) F0, mul_nonneg h0.le (show 0 ≤ 4 * F - 27 * U by linarith)]
    have h2 : 729 * D ^ 2 ≤ 961 * h ^ 2 := by nlinarith
    have h3 : 0 ≤ (9 * U - X) * (4 * X - 9 * U) := mul_nonneg (by linarith) (by linarith)
    have h4 : 16 * X1 ^ 2 ≤ X ^ 2 := by nlinarith
    nlinarith [sq_nonneg (X1 - 2 * U1), mul_pos X0 X0, mul_pos X0 (sub_pos.2 hu)]

/-! ## One round of four robots -/

section Round

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T r : ℕ}

/-- The state is in the end phase, in which a robot moves only by a dive (kinds 1 and 2). -/
def FiveLoudLossesDive (col : Fin 4 → Fin m) (p : Config 4) : Prop := ∃ (R : View m) (a b : Fin 4), Fix R col a b ∧ Phase R col a b p

/-- Robot `j` makes a short move to `x`: less than a third of the way to any other column and to a place on no line through `k` and an end, and
either `k` was below it in its column and it makes a `sinkBy` (kind 3), or it ends on the semicircle, at no rational place (kinds 4 and 5). -/
def FiveLoudLossesShort (χ : Choice) (col : Fin 4 → Fin m) (p : Config 4) (e f j k : Fin 4) (x : P) : Prop :=
  FiveLoudLossesNear p j x ∧ turn (p e) (p k) x ≠ 0 ∧ turn (p f) (p k) x ≠ 0 ∧
    ((¬ Rim (p e) (p f) (p j) ∧ p k 0 = p j 0 ∧ p k 1 < p j 1 ∧ FiveLossKindsSink χ col p j x) ∨
      (Rim (p e) (p f) x ∧ FiveLoudLossesIrr (p e) (p f) x))

theorem fiveLoudLosses_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e)
    (kf : k ≠ f) (hjk : j ≠ k) : c (r + 1) j = c r j ∨ (Cap (c r e) (c r f) (c r j) ∧ (FiveLoudLossesDive col (c r) ∨
      (Rim (c r e) (c r f) (c r j) ∧ Rim (c r e) (c r f) (c r k) ∧ Rim (c r e) (c r f) (c (r + 1) j)) ∨
      FiveLoudLossesShort χ col (c r) e f j k (c (r + 1) j))) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es]
  exact fiveLoudLosses_move hχ hr.twice (hr.inj r) H je jf ke kf hjk (fiveLossKinds_all H.ne.symm je jf ke kf hjk) hs

/-- The end phase: all robots below are in the disc, their next columns differ, and two of them do not get in line with an end. -/
theorem fiveLoudLosses_dive (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hD : FiveLoudLossesDive col (c r)) :
    (∀ i, i ≠ e → i ≠ f → Cap (c r e) (c r f) (c r i)) ∧
    ∀ j k, j ≠ e → j ≠ f → k ≠ e → k ≠ f → j ≠ k → c (r + 1) j 0 ≠ c (r + 1) k 0 ∧
      (c (r + 1) j ≠ c r j → c (r + 1) k ≠ c r k →
        turn (c (r + 1) j) (c (r + 1) k) (c r e) ≠ 0 ∧ turn (c (r + 1) j) (c (r + 1) k) (c r f) ≠ 0) := by
  obtain ⟨R, a, b, F, I⟩ := hD
  obtain ⟨hE, hC⟩ := fiveLoudLosses_diam H I.diam
  obtain ⟨s, hs, es⟩ := hr.step r
  refine ⟨hC, fun j k je jf ke kf hjk => ⟨?_, fun hj hk => ?_⟩⟩
  · have B : ∀ i, i ≠ e → i ≠ f → i ∈ body a b := fun i h1 h2 => by
      rcases hE with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      exacts [mem_body.2 ⟨h1, h2⟩, mem_body.2 ⟨h2, h1⟩]
    have I' := (I.step F (σ r) hs).1
    rw [← phase_step5 χ F I (σ r) hs, ← es] at I'
    exact fiveLoudLosses_phase_columns I' (B j je jf) (B k ke kf) hjk
  · rw [es] at hj hk ⊢
    have h := fiveLoudLosses_phase_pair F I hs hjk hj hk
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h
    exacts [h, h.symm]

/-- Two robots below on the semicircle are in different columns. -/
theorem fiveLoudLosses_rim_ne {A B x y : P} (hx : Rim A B x) (hy : Rim A B y) (lx : x 1 < A 1) (ly : y 1 < A 1) (h : x ≠ y) : x 0 ≠ y 0 := by
  intro h0
  unfold Rim at hx hy
  rw [h0, ← hy] at hx
  refine h (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h0
  · show x 1 = y 1
    nlinarith

/-- Two robots in line with a third one of another column are in different columns. -/
theorem fiveLoudLosses_line_ne {x y w : P} (h : x ≠ y) (hl : turn x y w = 0) (hw : w 0 ≠ x 0) : x 0 ≠ y 0 := by
  intro h0
  unfold turn at hl
  rw [← h0, sub_self, zero_mul, zero_sub, neg_eq_zero] at hl
  rcases mul_eq_zero.1 hl with h1 | h1
  · refine h (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h0
    · show x 1 = y 1
      linarith
  · exact hw (by linarith)

theorem fiveLoudLosses_ne (H : Pair o (c r) e f) (je : j ≠ e) (jf : j ≠ f) : c r e 0 ≠ c r j 0 ∧ c r f 0 ≠ c r j 0 := by
  have h := H.strict je jf
  exact ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h.2, fun h' => by rw [h'] at h; exact lt_irrefl _ h.1⟩

theorem fiveLoudLosses_ends (H : Pair o (c r) e f) : c r e 0 ≠ c r f 0 := fun h => by
  have := H.lt; rw [h] at this; exact lt_irrefl _ this

/-- **Different columns stay different** while the ends are level and none goes inside. -/
theorem fiveLoudLosses_columns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (H' : Pair o (c (r + 1)) e f)
    (lev : c (r + 1) e 1 = c r e 1) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (h : c r j 0 ≠ c r k 0) :
    c (r + 1) j 0 ≠ c (r + 1) k 0 := by
  by_cases hD : FiveLoudLossesDive col (c r)
  · exact ((fiveLoudLosses_dive hr H hD).2 j k je jf ke kf hjk).1
  have lj := H'.low j je jf
  have lk := H'.low k ke kf
  rw [lev] at lj lk
  have hne := (hr.inj (r + 1)).ne hjk
  have key : ∀ i l, i ≠ e → i ≠ f → l ≠ e → l ≠ f → i ≠ l → c r i 0 ≠ c r l 0 →
      (Rim (c r e) (c r f) (c r i) ∧ Rim (c r e) (c r f) (c r l) ∧ Rim (c r e) (c r f) (c (r + 1) i)) ∨
        |c (r + 1) i 0 - c r i 0| < |c r i 0 - c r l 0| / 3 := fun i l h1 h2 h3 h4 h5 h6 => by
    rcases fiveLoudLosses_step hχ hr H h1 h2 h3 h4 h5 with K | ⟨-, K | K | K⟩
    · right; rw [K, sub_self, abs_zero]; have := abs_pos.2 (sub_ne_zero.2 h6); linarith
    · exact absurd K hD
    · exact Or.inl K
    · right; have := K.1 l h6.symm; rwa [abs_sub_comm (c r l 0)] at this
  -- if both are on the semicircle, both stay on it
  have both : Rim (c r e) (c r f) (c r j) → Rim (c r e) (c r f) (c r k) → c (r + 1) j 0 ≠ c (r + 1) k 0 := fun a1 a2 => by
    have g : ∀ i l, i ≠ e → i ≠ f → l ≠ e → l ≠ f → i ≠ l → Rim (c r e) (c r f) (c r i) → Rim (c r e) (c r f) (c (r + 1) i) :=
      fun i l h1 h2 h3 h4 h5 h6 => by
        rcases fiveLoudLosses_step hχ hr H h1 h2 h3 h4 h5 with K | ⟨-, K | K | K⟩
        · rw [K]; exact h6
        · exact absurd K hD
        · exact K.2.2
        · rcases K.2.2.2 with K | K
          · exact absurd h6 K.1
          · exact K.1
    exact fiveLoudLosses_rim_ne (g j k je jf ke kf hjk a1) (g k j ke kf je jf hjk.symm a2) lj lk hne
  rcases key j k je jf ke kf hjk h with K | K1
  · exact both K.1 K.2.1
  rcases key k j ke kf je jf hjk.symm h.symm with K | K2
  · exact both K.2.1 K.1
  intro h'
  rw [abs_sub_comm (c r k 0)] at K2
  rw [← h'] at K2
  have := abs_sub_le (c r j 0) (c (r + 1) j 0) (c r k 0)
  rw [abs_sub_comm (c r j 0) (c (r + 1) j 0)] at this
  have := abs_nonneg (c r j 0 - c r k 0)
  linarith

/-- **A loss with a moving end**: `e` goes out, `f` rests, `j` was in the disc and makes a short move onto the line through the new place of `e` and
the robot `k`, which rests outside the disc. -/
def FiveLoudLossesHit (χ : Choice) (col : Fin 4 → Fin m) (c : ℕ → Config 4) (e f j k : Fin 4) (r : ℕ) : Prop :=
  j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ j ≠ k ∧ c (r + 1) e ≠ c r e ∧ c (r + 1) f = c r f ∧ c (r + 1) k = c r k ∧ c (r + 1) j ≠ c r j ∧
    Cap (c r e) (c r f) (c r j) ∧ ¬ Cap (c r e) (c r f) (c r k) ∧ FiveLoudLossesShort χ col (c r) e f j k (c (r + 1) j) ∧
    turn (c (r + 1) e) (c (r + 1) j) (c r k) = 0

/-- **A loss with resting ends**: `k` was below `j` in its column, `j` sinks and `k` lands on the semicircle. -/
def FiveLoudLossesDrop (χ : Choice) (col : Fin 4 → Fin m) (c : ℕ → Config 4) (e f j k : Fin 4) (r : ℕ) : Prop :=
  j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ j ≠ k ∧ c (r + 1) e = c r e ∧ c (r + 1) f = c r f ∧ c r k 0 = c r j 0 ∧ c r k 1 < c r j 1 ∧
    FiveLoudLossesShort χ col (c r) e f j k (c (r + 1) j) ∧ FiveLossKindsSink χ col (c r) j (c (r + 1) j) ∧
    FiveLoudLossesShort χ col (c r) e f k j (c (r + 1) k) ∧ Rim (c r e) (c r f) (c (r + 1) k)

/-- One end and one robot below move. -/
theorem fiveLoudLosses_hit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (H' : Pair o (c (r + 1)) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (je : j ≠ e) (jf : j ≠ f)
    (rest : ∀ i, i ≠ e → i ≠ j → c (r + 1) i = c r i) (me : c (r + 1) e ≠ c r e) (mj : c (r + 1) j ≠ c r j)
    (w : ∃ w, w ≠ e ∧ w ≠ j ∧ turn (c (r + 1) e) (c (r + 1) j) (c r w) = 0) : ∃ k, FiveLoudLossesHit χ col c e f j k r := by
  have fe := H.ne
  have rf := rest f fe jf.symm
  have lj := H'.low j je jf
  have ne' := fiveLoudLosses_ends H'
  obtain ⟨w, we, wj, hw⟩ := w
  have wf : w ≠ f := fun h => by
    rw [h, ← rf] at hw
    unfold turn at hw
    rw [H'.lev, sub_self, mul_zero, zero_sub, neg_eq_zero] at hw
    rcases mul_eq_zero.1 hw with h | h
    · linarith
    · exact ne' (by linarith)
  rcases fiveBills_end hχ hr H he with h | ⟨-, -, i, ie, jf', hi⟩
  · exact absurd h me
  have all := fiveLossKinds_all H.ne.symm je jf we wf wj.symm
  rcases fiveLoudLosses_step hχ hr H je jf we wf wj.symm with K | ⟨hC, K⟩
  · exact absurd K mj
  have hk : ¬ Cap (c r e) (c r f) (c r w) := by
    rcases all i with h | h | h | h
    · exact absurd h ie
    · exact absurd h jf'
    · rw [h] at hi; exact absurd hC hi
    · rwa [h] at hi
  refine ⟨w, je, jf, we, wf, wj.symm, me, rf, rest w we wj, mj, hC, hk, ?_, hw⟩
  rcases K with K | K | K
  · exact absurd ((fiveLoudLosses_dive hr H K).1 w we wf) hk
  · exact absurd (le_of_eq K.2.1) hk
  · exact K

theorem fiveLoudLosses_turn_swap {x y z : P} (h : turn x y z = 0) : turn y x z = 0 := by unfold turn at h ⊢; linarith

/-- **What a loss round of four robots looks like if it is not wild.**  The ends are level and none goes inside.  Either both ends rest, or exactly
one end moves. -/
theorem fiveLoudLosses_loss (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (hW : ¬ FiveMixedRoundsWild c r)
    (hL : FiveMixedRoundsLoss c r) :
    ∃ j k, (FiveLoudLossesDrop χ col c e f j k r ∨ FiveLoudLossesHit χ col c e f j k r ∨ FiveLoudLossesHit χ col c f e j k r) ∧
      c (r + 1) j 0 ≠ c (r + 1) k 0 := by
  obtain ⟨H', lev⟩ := fiveInside_pair hχ hr H he hf
  have fe := H.ne
  have he' : -o * c r f 0 ≤ -o * c (r + 1) f 0 := by linarith
  -- one end moves
  have one : ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → (∀ i, i ≠ e → i ≠ j → c (r + 1) i = c r i) → c (r + 1) e ≠ c r e →
      (∃ w, w ≠ e ∧ w ≠ j ∧ turn (c (r + 1) e) (c (r + 1) j) (c r w) = 0) →
      ∃ j k, (FiveLoudLossesDrop χ col c e f j k r ∨ FiveLoudLossesHit χ col c e f j k r ∨ FiveLoudLossesHit χ col c f e j k r) ∧
        c (r + 1) j 0 ≠ c (r + 1) k 0 := fun j je jf mj rest me w => by
    obtain ⟨k, G⟩ := fiveLoudLosses_hit hχ hr H H' he je jf rest me mj w
    refine ⟨j, k, Or.inr (Or.inl G), ?_⟩
    obtain ⟨-, -, ke, kf, hjk, -, -, rk, -, -, -, -, hl⟩ := G
    rw [← rk] at hl
    refine fiveLoudLosses_line_ne ((hr.inj (r + 1)).ne hjk) (w := c (r + 1) e) ?_ (fiveLoudLosses_ne H' je jf).1
    unfold turn at hl ⊢; linarith
  have two : ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → (∀ i, i ≠ f → i ≠ j → c (r + 1) i = c r i) → c (r + 1) f ≠ c r f →
      (∃ w, w ≠ f ∧ w ≠ j ∧ turn (c (r + 1) f) (c (r + 1) j) (c r w) = 0) →
      ∃ j k, (FiveLoudLossesDrop χ col c e f j k r ∨ FiveLoudLossesHit χ col c e f j k r ∨ FiveLoudLossesHit χ col c f e j k r) ∧
        c (r + 1) j 0 ≠ c (r + 1) k 0 := fun j je jf mj rest me w => by
    obtain ⟨k, G⟩ := fiveLoudLosses_hit hχ hr (FiveMirror.Pair.swap H) (FiveMirror.Pair.swap H') he' jf je rest me mj w
    refine ⟨j, k, Or.inr (Or.inr G), ?_⟩
    obtain ⟨-, -, kf, ke, hjk, -, -, rk, -, -, -, -, hl⟩ := G
    rw [← rk] at hl
    refine fiveLoudLosses_line_ne ((hr.inj (r + 1)).ne hjk) (w := c (r + 1) f) ?_ (fiveLoudLosses_ne H' je jf).2
    unfold turn at hl ⊢; linarith
  -- not both ends
  have no : ∀ w, w ≠ e → w ≠ f → c (r + 1) w = c r w → turn (c (r + 1) e) (c (r + 1) f) (c r w) = 0 → False := fun w we wf rw' h => by
    rw [← rw'] at h
    unfold turn at h
    rw [H'.lev, sub_self, zero_mul, sub_zero] at h
    have := H'.low w we wf
    rcases mul_eq_zero.1 h with h | h
    · exact fiveLoudLosses_ends H' (by linarith)
    · linarith
  obtain ⟨j, k, hjk, mj, mk, rest, -, ⟨w, wj, wk, hw, hl⟩, -, -⟩ := fiveSideRounds_loss hχ hr H hW hL
  by_cases je : j = e
  · subst je
    by_cases kf : k = f
    · subst kf; exact (no w wj wk hw hl).elim
    · exact one k hjk.symm kf mk rest mj ⟨w, wj, wk, hl⟩
  by_cases jf : j = f
  · subst jf
    by_cases ke : k = e
    · subst ke; exact (no w wk wj hw (fiveLoudLosses_turn_swap hl)).elim
    · exact two k ke hjk.symm mk rest mj ⟨w, wj, wk, hl⟩
  by_cases ke : k = e
  · subst ke; exact one j je jf mj (fun i h1 h2 => rest i h2 h1) mk ⟨w, wk, wj, fiveLoudLosses_turn_swap hl⟩
  by_cases kf : k = f
  · subst kf; exact two j je jf mj (fun i h1 h2 => rest i h2 h1) mk ⟨w, wk, wj, fiveLoudLosses_turn_swap hl⟩
  -- both ends rest
  have re := rest e (Ne.symm je) (Ne.symm ke)
  have rf := rest f (Ne.symm jf) (Ne.symm kf)
  have wE : w = e ∨ w = f := by
    rcases fiveLossKinds_all fe.symm je jf ke kf hjk w with h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd h wj, absurd h wk]
  have hne := (hr.inj (r + 1)).ne hjk
  have hD : ¬ FiveLoudLossesDive col (c r) := fun hD => by
    have h := ((fiveLoudLosses_dive hr H hD).2 j k je jf ke kf hjk).2 mj mk
    rcases wE with rfl | rfl
    exacts [h.1 hl, h.2 hl]
  have lj := H'.low j je jf
  have lk := H'.low k ke kf
  rw [lev] at lj lk
  have rim : Rim (c r e) (c r f) (c (r + 1) j) → Rim (c r e) (c r f) (c (r + 1) k) → False := fun a1 a2 => by
    have h0 := fiveLoudLosses_rim_ne a1 a2 lj lk hne
    have nj := fiveLoudLosses_ne H' je jf
    have nk := fiveLoudLosses_ne H' ke kf
    rw [re, rf] at nj nk
    rcases wE with rfl | rfl
    · exact fiveLossKinds_chord H.lev (fiveLossKinds_rim H.lev.symm a1) (fiveLossKinds_rim H.lev.symm a2) (fiveLoudLosses_ends H).symm h0
        nj.1.symm nk.1.symm hl
    · exact fiveLossKinds_chord H.lev.symm a1 a2 (fiveLoudLosses_ends H) h0 nj.2.symm nk.2.symm hl
  have hcol : c (r + 1) j 0 ≠ c (r + 1) k 0 := by
    refine fiveLoudLosses_line_ne hne hl ?_
    have nj := fiveLoudLosses_ne H' je jf
    rw [re, rf] at nj
    rcases wE with rfl | rfl
    exacts [nj.1, nj.2]
  rcases fiveLoudLosses_step hχ hr H je jf ke kf hjk with K | ⟨-, K⟩
  · exact absurd K mj
  rcases fiveLoudLosses_step hχ hr H ke kf je jf hjk.symm with L | ⟨-, L⟩
  · exact absurd L mk
  rcases K with K | K | K
  · exact absurd K hD
  · rcases L with L | L | L
    · exact absurd L hD
    · exact (rim K.2.2 L.2.2).elim
    · rcases L.2.2.2 with M | M
      · exact absurd K.2.1 M.1
      · exact (rim K.2.2 M.1).elim
  rcases L with L | L | L
  · exact absurd L hD
  · rcases K.2.2.2 with M | M
    · exact absurd L.2.1 M.1
    · exact (rim M.1 L.2.2).elim
  rcases K.2.2.2 with M | M <;> rcases L.2.2.2 with N | N
  · exact absurd M.2.2.1 (lt_asymm N.2.2.1)
  · exact ⟨j, k, Or.inl ⟨je, jf, ke, kf, hjk, re, rf, M.2.1, M.2.2.1, K, M.2.2.2, L, N.1⟩, hcol⟩
  · exact ⟨k, j, Or.inl ⟨ke, kf, je, jf, hjk.symm, re, rf, N.2.1, N.2.2.1, L, N.2.2.2, K, M.1⟩, hcol.symm⟩
  · exact (rim M.1 N.1).elim

end Round

/-! ## A series of rounds in which no end goes inside -/

section Series

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T r : ℕ}

theorem fiveLoudLosses_rim_sign (ho : o = 1 ∨ o = -1) (x y z : P) :
    Rim x y z ↔ (z 1 - x 1) ^ 2 = (o * x 0 - o * z 0) * (o * z 0 - o * y 0) := by
  unfold Rim
  rcases ho with rfl | rfl
  · rw [show (1 * x 0 - 1 * z 0) * (1 * z 0 - 1 * y 0) = (z 0 - x 0) * (y 0 - z 0) by ring]
  · rw [show (-1 * x 0 - -1 * z 0) * (-1 * z 0 - -1 * y 0) = (z 0 - x 0) * (y 0 - z 0) by ring]

/-- `turn` along `o`, from a place at the level of `z`. -/
theorem fiveLoudLosses_turn_sign {x y w : P} (h : turn x y w = 0) :
    (x 1 - y 1) * (o * x 0 - o * w 0) = (x 1 - w 1) * (o * x 0 - o * y 0) := by
  unfold turn at h; linear_combination (-o) * h

/-- **A round in which the end `f` stays and an outside robot `k` is there**, seen from the other robot `j`, whose column is another one: it rests, or it
was not on the semicircle at rest, lands on it and changes its distance to the column of `f` by less than a third; the distance does not get smaller, or
it is still a third of the distance of the ends. -/
theorem fiveLoudLosses_land (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e)
    (kf : k ≠ f) (hjk : j ≠ k) (hk : ¬ Cap (c r e) (c r f) (c r k)) (h0 : c r j 0 ≠ c r k 0) (mj : c (r + 1) j ≠ c r j) :
    Rim (c r e) (c r f) (c (r + 1) j) ∧ turn (c r e) (c r k) (c (r + 1) j) ≠ 0 ∧ turn (c r f) (c r k) (c (r + 1) j) ≠ 0 ∧
      FiveLoudLossesIrr (c r e) (c r f) (c (r + 1) j) ∧
      3 * |c (r + 1) j 0 - c r j 0| < o * c r j 0 - o * c r f 0 ∧
      (Rim (c r e) (c r f) (c r j) ∨ o * c r j 0 - o * c r f 0 ≤ o * c (r + 1) j 0 - o * c r f 0 ∨
        (o * c r e 0 - o * c r f 0) / 3 ≤ o * c (r + 1) j 0 - o * c r f 0) := by
  rcases fiveLoudLosses_step hχ hr H je jf ke kf hjk with K | ⟨-, K | K | K⟩
  · exact absurd K mj
  · exact absurd ((fiveLoudLosses_dive hr H K).1 k ke kf) hk
  · exact absurd (le_of_eq K.2.1) hk
  obtain ⟨hN, t1, t2, K⟩ := K
  rcases K with K | K
  · exact absurd K.2.1.symm h0
  refine ⟨K.1, t1, t2, K.2, ?_, ?_⟩
  · have h := hN f (fiveLoudLosses_ne H je jf).2
    have hs := (H.strict je jf).1
    have e1 : |c r f 0 - c r j 0| = o * c r j 0 - o * c r f 0 := by
      rcases H.ho with h | h <;> rw [h] at hs ⊢
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    rw [e1] at h; linarith
  · obtain ⟨s, hs, es⟩ := hr.step r
    have see : SeesOpaque (c r) j f ∨ SeesOpaque (c r) j e := by
      obtain ⟨a, b, hE, hl, -, hin⟩ := fiveLossKinds_sides H (s := 1) (Or.inl rfl)
      have h1 := fiveLossKinds_all H.ne.symm je jf ke kf hjk
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((fiveLossKinds_sees hl hin je jf h1).imp (sees_flip (Or.inl rfl) _ _ _).1 (sees_flip (Or.inl rfl) _ _ _).1).symm
      · exact (fiveLossKinds_sees hl hin jf je (fun r => by
          rcases h1 r with h | h | h
          exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)])).imp (sees_flip (Or.inl rfl) _ _ _).1 (sees_flip (Or.inl rfl) _ _ _).1
    have M := pair_mid (col := col) hχ (hr.inj r) (FiveMirror.Pair.swap H) (τ := σ r) hs jf je see
    rw [← es] at M
    rcases M with M | ⟨-, -, -, M⟩
    · exact absurd M mj
    · rcases M with M | M | M
      · exact Or.inl (fiveLossKinds_rim H.lev M)
      · right; left; linarith
      · right; right; linarith

/-- The state of the rounds after a loss with a moving end: `f` and `k` are where they were in round `r₁`, `k` rests outside, and `j` is in the disc,
either not on the semicircle, or at rest on it. -/
def FiveLoudLossesAfter (o : ℝ) (p : Config 4) (e f j k : Fin 4) (F K : P) (X₁ U₁ : ℝ) : Prop :=
  p f = F ∧ p k = K ∧ 4 * X₁ ≤ o * p e 0 - o * p f 0 ∧ U₁ ≤ o * p j 0 - o * p f 0 ∧ Cap (p e) (p f) (p j) ∧ p j 0 ≠ p k 0 ∧
    ((¬ Rim (p e) (p f) (p j) ∧ 3 * (o * p j 0 - o * p f 0) ≤ o * p e 0 - o * p f 0) ∨
      (Rim (p e) (p f) (p j) ∧ turn (p e) (p k) (p j) ≠ 0 ∧ turn (p f) (p k) (p j) ≠ 0 ∧ FiveLoudLossesIrr (p e) (p f) (p j) ∧
        9 * (o * p j 0 - o * p f 0) ≤ 4 * (o * p e 0 - o * p f 0)))

/-- A robot in the disc is in the disc over ends further out, and not on its circle. -/
theorem fiveLoudLosses_wider {p q : Config 4} {x : P} (ho : o = 1 ∨ o = -1) (lev : q e 1 = p e 1) (hC : Cap (p e) (p f) x)
    (h1 : o * p f 0 < o * x 0) (h2 : o * x 0 < o * p e 0) (he : o * p e 0 ≤ o * q e 0) (hf : o * q f 0 ≤ o * p f 0) :
    Cap (q e) (q f) x ∧ (o * p e 0 < o * q e 0 → ¬ Rim (q e) (q f) x) := by
  rw [cap_sign ho] at hC ⊢
  rw [fiveLoudLosses_rim_sign ho, lev]
  have a1 := mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 (hf.trans h1.le))
  have a2 := mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 hf)
  refine ⟨by nlinarith, fun h => ?_⟩
  have a3 := mul_pos (sub_pos.2 h) (sub_pos.2 (hf.trans_lt h1))
  intro h'
  nlinarith

/-- **One more round after a loss with a moving end**, if `f` stays and `k` is still outside. -/
theorem fiveLoudLosses_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (rf : c (r + 1) f = c r f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k)
    (hk : ¬ Cap (c r e) (c r f) (c r k)) {F K : P} {X₁ U₁ : ℝ} (UX : U₁ < X₁) (U0 : 0 < U₁) (A : FiveLoudLossesAfter o (c r) e f j k F K X₁ U₁) :
    FiveLoudLossesAfter o (c (r + 1)) e f j k F K X₁ U₁ := by
  have hf : o * c (r + 1) f 0 ≤ o * c r f 0 := by rw [rf]
  obtain ⟨H', lev⟩ := fiveInside_pair hχ hr H he hf
  have rk : c (r + 1) k = c r k := by
    rcases fiveLoudLosses_step hχ hr H ke kf je jf hjk.symm with h | h
    exacts [h, absurd h.1 hk]
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := A
  have hcol := fiveLoudLosses_columns hχ hr H H' lev je jf ke kf hjk A6
  have sj := H.strict je jf
  have sj' := H'.strict je jf
  rw [rf] at sj'
  have wd := fiveBills_end hχ hr H he
  have wide : c (r + 1) e = c r e ∨ (o * c r e 0 < o * c (r + 1) e 0 ∧ 4 * (o * c r e 0 - o * c r f 0) ≤ o * c (r + 1) e 0 - o * c r f 0) := by
    rcases wd with h | ⟨-, h, -⟩
    · exact Or.inl h
    · right
      unfold fiveFarWidth at h
      have := H.lt
      constructor <;> linarith
  by_cases mj : c (r + 1) j = c r j
  · refine ⟨by rw [rf, A1], by rw [rk, A2], by rw [rf]; linarith, by rw [mj, rf]; exact A4, ?_, hcol, ?_⟩
    · rw [mj]; exact (fiveLoudLosses_wider H.ho lev A5 sj.1 sj.2 he hf).1
    · rcases wide with h | ⟨h, h4⟩
      · rw [h, rf, rk, mj]; exact A7
      · left
        rw [mj]
        refine ⟨(fiveLoudLosses_wider H.ho lev A5 sj.1 sj.2 he hf).2 h, ?_⟩
        rw [rf]
        rcases A7 with a | a
        · linarith [a.2]
        · linarith [a.2.2.2.2]
  · have L := fiveLoudLosses_land hχ hr H je jf ke kf hjk hk A6 mj
    obtain ⟨L1, L2, L3, L4, L5, L6⟩ := L
    have A7' : ¬ Rim (c r e) (c r f) (c r j) ∧ 3 * (o * c r j 0 - o * c r f 0) ≤ o * c r e 0 - o * c r f 0 := by
      rcases A7 with a | a
      · exact a
      · obtain ⟨s, hs, es⟩ := hr.step r
        refine absurd ?_ mj
        rw [es]
        exact fiveLoudLosses_still hχ (hr.inj r) H je jf ke kf hjk (fiveLossKinds_all H.ne.symm je jf ke kf hjk) hs a.1 hk a.2.1 a.2.2.1 a.2.2.2.1
    have up : 3 * (o * c (r + 1) j 0 - o * c r j 0) ≤ 3 * |c (r + 1) j 0 - c r j 0| := by
      have a1 := le_abs_self (c (r + 1) j 0 - c r j 0)
      have a2 := neg_abs_le (c (r + 1) j 0 - c r j 0)
      rcases H.ho with h | h <;> rw [h] <;> linarith
    have lo : U₁ ≤ o * c (r + 1) j 0 - o * c r f 0 := by
      rcases L6 with h | h | h
      · exact absurd h A7'.1
      · linarith
      · linarith
    have hi : 9 * (o * c (r + 1) j 0 - o * c r f 0) ≤ 4 * (o * c r e 0 - o * c r f 0) := by linarith [A7'.2]
    refine ⟨by rw [rf, A1], by rw [rk, A2], by rw [rf]; linarith, by rw [rf]; exact lo, ?_, hcol, ?_⟩
    · rcases wide with h | ⟨h, h4⟩
      · rw [h, rf]; exact le_of_eq L1
      · exact (fiveLoudLosses_wider H.ho lev (le_of_eq L1) sj'.1 (by have := H.lt; linarith) he hf).1
    · rcases wide with h | ⟨h, h4⟩
      · right; rw [h, rf, rk]; exact ⟨L1, L2, L3, L4, hi⟩
      · left
        refine ⟨(fiveLoudLosses_wider H.ho lev (le_of_eq L1) sj'.1 (by have := H.lt; linarith) he hf).2 h, ?_⟩
        rw [rf]; have := H.lt; linarith

/-- In the disc over the ends a robot stays in it, if its column is not the one of the other robot below. -/
theorem fiveLoudLosses_inside (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f)
    (hjk : j ≠ k) (h0 : c r j 0 ≠ c r k 0) (hC : Cap (c r e) (c r f) (c r j)) : Cap (c (r + 1) e) (c (r + 1) f) (c (r + 1) j) := by
  obtain ⟨H', lev⟩ := fiveInside_pair hχ hr H he hf
  have go : ∀ x : P, Cap (c r e) (c r f) x → o * c r f 0 < o * x 0 → o * x 0 < o * c r e 0 → Cap (c (r + 1) e) (c (r + 1) f) x :=
    fun x h h1 h2 => (fiveLoudLosses_wider H.ho lev h h1 h2 he hf).1
  have s1 := H.strict je jf
  have hlow := H'.low j je jf
  rw [lev] at hlow
  have rimgo : Rim (c r e) (c r f) (c (r + 1) j) → Cap (c (r + 1) e) (c (r + 1) f) (c (r + 1) j) := fun h => by
    have h' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 h
    have p0 : 0 < (c (r + 1) j 1 - c r e 1) ^ 2 := by
      have : c (r + 1) j 1 - c r e 1 ≠ 0 := by linarith
      positivity
    rw [h'] at p0
    have hlt := H.lt
    rcases (mul_pos_iff.1 p0) with ⟨a, b⟩ | ⟨a, b⟩
    · exact go _ (le_of_eq h) (by linarith) (by linarith)
    · linarith
  rcases fiveLoudLosses_step hχ hr H je jf ke kf hjk with K | ⟨-, K | K | K⟩
  · rw [K]; exact go _ hC s1.1 s1.2
  · obtain ⟨R, a, b, F, I⟩ := K
    obtain ⟨s, hs, es⟩ := hr.step r
    have I' := (I.step F (σ r) hs).1
    rw [← phase_step5 χ F I (σ r) hs, ← es] at I'
    exact (fiveLoudLosses_diam H' I'.diam).2 j je jf
  · exact rimgo K.2.2
  · rcases K.2.2.2 with K | K
    · exact absurd K.2.1.symm h0
    · exact rimgo K.1

/-- **The first loss with a moving end**, if the columns were different: `k` is not deep, and the state after it. -/
theorem fiveLoudLosses_start (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (G : FiveLoudLossesHit χ col c e f j k r) (h0 : c r j 0 ≠ c r k 0) :
    ∃ U₁, 0 < U₁ ∧ U₁ < o * c r e 0 - o * c r f 0 ∧
      9 * (c r e 1 - c r k 1) ^ 2 ≤ 16 * (U₁ * (o * c r e 0 - o * c r f 0 - U₁)) ∧
      FiveLoudLossesAfter o (c (r + 1)) e f j k (c r f) (c r k) (o * c r e 0 - o * c r f 0) U₁ := by
  obtain ⟨je, jf, ke, kf, hjk, me, rf, rk, mj, Cj, Ck, S, hl⟩ := G
  have hf : o * c (r + 1) f 0 ≤ o * c r f 0 := by rw [rf]
  obtain ⟨H', lev⟩ := fiveInside_pair hχ hr H he hf
  have L := (fiveLoudLosses_land hχ hr H je jf ke kf hjk Ck h0 mj).1
  have sj := H'.strict je jf
  have sk := H.strict ke kf
  have lj := H'.low _ je jf
  have lk := H.low _ ke kf
  have R1 := (fiveLoudLosses_rim_sign H.ho _ _ _).1 L
  have T1 := fiveLoudLosses_turn_sign (o := o) hl
  have hlt := H.lt
  have W1 : 4 * (o * c r e 0 - o * c r f 0) ≤ o * c (r + 1) e 0 - o * c r f 0 := by
    rcases fiveBills_end hχ hr H he with h | ⟨-, h, -⟩
    · exact absurd h me
    · unfold fiveFarWidth at h; linarith
  rw [rf] at sj
  rw [lev] at T1 lj
  have ux : o * c (r + 1) j 0 < o * c r e 0 := by
    by_contra hc
    have : 0 < (c (r + 1) j 1 - c r e 1) ^ 2 := by
      have : c (r + 1) j 1 - c r e 1 ≠ 0 := by linarith
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (sub_nonneg.2 sj.1.le)]
  refine ⟨o * c (r + 1) j 0 - o * c r f 0, by linarith, by linarith, ?_, rf, rk, by rw [rf]; exact W1, by rw [rf],
    fiveLoudLosses_inside hχ hr H he hf je jf ke kf hjk h0 Cj, fiveLoudLosses_columns hχ hr H H' lev je jf ke kf hjk h0, Or.inl ⟨?_, ?_⟩⟩
  · refine fiveLoudLosses_deep (E := o * c (r + 1) e 0 - o * c r f 0) (D := c r e 1 - c (r + 1) j 1) (d := o * c r k 0 - o * c r f 0)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) W1 ?_ ?_
    · linarith
    · linarith
  · exact (fiveLoudLosses_wider H.ho lev (le_of_eq L) sj.1 ux he hf).2 (by linarith)
  · rw [rf]; linarith

/-- **No second loss with a moving end** after such a state, of either end. -/
theorem fiveLoudLosses_second (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (hk : ¬ Cap (c r e) (c r f) (c r k)) {F K : P} {X₁ U₁ : ℝ}
    (U0 : 0 < U₁) (UX : U₁ < X₁) (dX : o * K 0 - o * F 0 < X₁) (deep : 9 * (c r e 1 - K 1) ^ 2 ≤ 16 * (U₁ * (X₁ - U₁)))
    (A : FiveLoudLossesAfter o (c r) e f j k F K X₁ U₁)
    (G : FiveLoudLossesHit χ col c e f j k r ∨ FiveLoudLossesHit χ col c f e j k r) : False := by
  obtain ⟨H', lev⟩ := fiveInside_pair hχ hr H he hf
  have hG : j ≠ e ∧ j ≠ f ∧ k ≠ e ∧ k ≠ f ∧ j ≠ k ∧ c (r + 1) j ≠ c r j := by
    rcases G with ⟨a1, a2, a3, a4, a5, -, -, -, a6, -⟩ | ⟨a1, a2, a3, a4, a5, -, -, -, a6, -⟩
    exacts [⟨a1, a2, a3, a4, a5, a6⟩, ⟨a2, a1, a4, a3, a5, a6⟩]
  obtain ⟨je, jf, ke, kf, hjk, mj⟩ := hG
  have lj := H'.low _ je jf
  have lk := H.low _ ke kf
  have sk := (H.strict ke kf).1
  have hlt := H.lt
  obtain ⟨M1, -, -, -, M5, M6⟩ := fiveLoudLosses_land hχ hr H je jf ke kf hjk hk A.2.2.2.2.2.1 mj
  obtain ⟨A1, A2, A3, A4, -, -, A7⟩ := A
  have A7' : ¬ Rim (c r e) (c r f) (c r j) ∧ 3 * (o * c r j 0 - o * c r f 0) ≤ o * c r e 0 - o * c r f 0 := by
    rcases A7 with a | a
    · exact a
    · obtain ⟨s, hs, es⟩ := hr.step r
      refine absurd ?_ mj
      rw [es]
      exact fiveLoudLosses_still hχ (hr.inj r) H je jf ke kf hjk (fiveLossKinds_all H.ne.symm je jf ke kf hjk) hs a.1 hk a.2.1 a.2.2.1 a.2.2.2.1
  have up : 3 * (o * c (r + 1) j 0 - o * c r j 0) ≤ 3 * |c (r + 1) j 0 - c r j 0| := by
    have a1 := le_abs_self (c (r + 1) j 0 - c r j 0)
    have a2 := neg_abs_le (c (r + 1) j 0 - c r j 0)
    rcases H.ho with h | h <;> rw [h] <;> linarith
  have N2 : U₁ ≤ o * c (r + 1) j 0 - o * c r f 0 := by
    rcases M6 with h | h | h
    · exact absurd h A7'.1
    · linarith
    · linarith
  have N3 : 9 * (o * c (r + 1) j 0 - o * c r f 0) ≤ 4 * (o * c r e 0 - o * c r f 0) := by linarith [A7'.2]
  have R2 := (fiveLoudLosses_rim_sign H.ho _ _ _).1 M1
  have K2 := not_le.1 fun h => hk ((cap_sign H.ho _ _ _).2 h)
  rw [lev] at lj
  rw [← A2] at dX deep
  rw [← A1] at dX
  rcases G with ⟨-, -, -, -, -, me, -, -, -, -, -, -, hl⟩ | ⟨-, -, -, -, -, mf, -, -, -, -, -, -, hl⟩
  · have T2 := fiveLoudLosses_turn_sign (o := o) hl
    rw [lev] at T2
    have wd : o * c r e 0 < o * c (r + 1) e 0 := by
      rcases fiveBills_end hχ hr H he with h | ⟨-, h, -⟩
      · exact absurd h me
      · unfold fiveFarWidth at h; linarith
    refine fiveLoudLosses_same_end (X := o * c r e 0 - o * c r f 0) (E := o * c (r + 1) e 0 - o * c r f 0) (d := o * c r k 0 - o * c r f 0)
      (U := o * c (r + 1) j 0 - o * c r f 0) (D := c r e 1 - c (r + 1) j 1) (h := c r e 1 - c r k 1) U0 UX (by linarith) dX (by linarith)
      (by linarith) A3 (by linarith) deep N2 N3 ?_ ?_ ?_
    · linarith
    · linarith
    · linarith
  · have T2 := fiveLoudLosses_turn_sign (o := o) hl
    rw [H'.lev, lev] at T2
    have F2 : 3 * (o * c r e 0 - o * c r f 0) ≤ o * c r f 0 - o * c (r + 1) f 0 := by
      rcases fiveBills_end hχ hr (FiveMirror.Pair.swap H) (by linarith) with h | ⟨-, h, -⟩
      · exact absurd h mf
      · unfold fiveFarWidth at h; linarith
    refine fiveLoudLosses_other_end (X := o * c r e 0 - o * c r f 0) (F := o * c r f 0 - o * c (r + 1) f 0) (d := o * c r k 0 - o * c r f 0)
      (U := o * c (r + 1) j 0 - o * c r f 0) (D := c r e 1 - c (r + 1) j 1) (h := c r e 1 - c r k 1) U0 UX (by linarith) (by linarith)
      (by linarith) A3 F2 deep N2 N3 ?_ ?_
    · linarith
    · linarith

/-- If `f` goes out after a loss with a moving end, the robot `k` is in the disc again. -/
theorem fiveLoudLosses_covered (ho : o = 1 ∨ o = -1) {q : Config 4} {K : P} {F₀ X₁ U₁ : ℝ} (U0 : 0 < U₁) (UX : U₁ < X₁)
    (d0 : 0 < o * K 0 - F₀) (dX : o * K 0 - F₀ < X₁) (deep : 9 * (q e 1 - K 1) ^ 2 ≤ 16 * (U₁ * (X₁ - U₁)))
    (h1 : 4 * X₁ ≤ o * q e 0 - F₀) (h2 : 12 * X₁ ≤ F₀ - o * q f 0) : Cap (q e) (q f) K := by
  rw [cap_sign ho]
  have b3 := mul_le_mul (show 3 * X₁ ≤ o * q e 0 - o * K 0 by linarith) (show 12 * X₁ ≤ o * K 0 - o * q f 0 by linarith) (by linarith) (by linarith)
  nlinarith [mul_pos U0 U0, mul_pos U0 (show 0 < X₁ by linarith), sq_nonneg (X₁ - 2 * U₁)]

/-- **After a loss with a moving end and different columns there is no other such loss**, of the same end or of the other one. -/
theorem fiveLoudLosses_never (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (H : Pair o (c r₁) e f)
    (he : ∀ r, r₁ ≤ r → r < r₂ + 1 → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, r₁ ≤ r → r < r₂ + 1 → o * c (r + 1) f 0 ≤ o * c r f 0)
    (G : FiveLoudLossesHit χ col c e f j k r₁) (h0 : c r₁ j 0 ≠ c r₁ k 0) {j' k' : Fin 4}
    (G' : FiveLoudLossesHit χ col c e f j' k' r₂ ∨ FiveLoudLossesHit χ col c f e j' k' r₂) : False := by
  have P := fiveInside_persist hχ hr H he hf
  obtain ⟨je, jf, ke, kf, hjk, -, -, -, -, Cj, -⟩ := id G
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  -- the columns stay different, and `j` stays in the disc
  have keep : ∀ r, r₁ ≤ r → r ≤ r₂ → c r j 0 ≠ c r k 0 ∧ Cap (c r e) (c r f) (c r j) := by
    intro r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨h0, Cj⟩
    | succ r h ih =>
      intro h'
      obtain ⟨a, b⟩ := ih (by omega)
      have H1 := (P r h (by omega)).1
      obtain ⟨H2, l2⟩ := fiveInside_pair hχ hr H1 (he r h (by omega)) (hf r h (by omega))
      exact ⟨fiveLoudLosses_columns hχ hr H1 H2 l2 je jf ke kf hjk a,
        fiveLoudLosses_inside hχ hr H1 (he r h (by omega)) (hf r h (by omega)) je jf ke kf hjk a b⟩
  -- so the mover of the second loss is `j`, and `k` is outside then
  have hj2 : j' = j ∧ k' = k := by
    have h : j' ≠ e ∧ j' ≠ f ∧ k' ≠ e ∧ k' ≠ f ∧ j' ≠ k' ∧ ¬ Cap (c r₂ e) (c r₂ f) (c r₂ k') := by
      rcases G' with ⟨a1, a2, a3, a4, a5, -, -, -, -, -, a6, -⟩ | ⟨a1, a2, a3, a4, a5, -, -, -, -, -, a6, -⟩
      · exact ⟨a1, a2, a3, a4, a5, a6⟩
      · exact ⟨a2, a1, a4, a3, a5, fun h => a6 ((fiveBills_cap_swap (P r₂ h12.le (by omega)).1 _).2 h)⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    have hk' : k' = k := by
      rcases all k' with h | h | h | h
      · exact absurd h a3
      · exact absurd h a4
      · rw [h] at a6; exact absurd (keep r₂ h12.le le_rfl).2 a6
      · exact h
    refine ⟨?_, hk'⟩
    rcases all j' with h | h | h | h
    · exact absurd h a1
    · exact absurd h a2
    · exact h
    · exact absurd (h.trans hk'.symm) a5
  obtain ⟨rfl, rfl⟩ := hj2
  -- `k` is outside in all rounds between
  have out : ∀ r, r₁ ≤ r → r ≤ r₂ → ¬ Cap (c r e) (c r f) (c r k') := by
    intro r h h' hC
    have : ∀ s, r ≤ s → s ≤ r₂ → Cap (c s e) (c s f) (c s k') := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact fun _ => hC
      | succ s hs ih =>
        intro h2
        exact fiveLoudLosses_inside hχ hr (P s (by omega) (by omega)).1 (he s (by omega) (by omega)) (hf s (by omega) (by omega)) ke kf je jf
          hjk.symm (keep s (by omega) (by omega)).1.symm (ih (by omega))
    have h3 := this r₂ h' le_rfl
    rcases G' with ⟨-, -, -, -, -, -, -, -, -, -, a6, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, a6, -⟩
    · exact a6 h3
    · exact a6 ((fiveBills_cap_swap (P r₂ h12.le (by omega)).1 _).2 h3)
  obtain ⟨U₁, U0, UX, deep, A0⟩ := fiveLoudLosses_start hχ hr H (he r₁ le_rfl (by omega)) G h0
  have sk := H.strict ke kf
  -- the rounds between
  have mid : ∀ r, r₁ + 1 ≤ r → r ≤ r₂ →
      FiveLoudLossesAfter o (c r) e f j' k' (c r₁ f) (c r₁ k') (o * c r₁ e 0 - o * c r₁ f 0) U₁ := by
    intro r hr1
    induction r, hr1 using Nat.le_induction with
    | base => exact fun _ => A0
    | succ r hr1 ih =>
      intro h2
      have A := ih (by omega)
      have Hr := (P r (by omega) (by omega)).1
      have he2 := he r (by omega) (by omega)
      have rfr : c (r + 1) f = c r f := by
        rcases fiveBills_end hχ hr (FiveMirror.Pair.swap Hr) (by linarith [hf r (by omega) (by omega)]) with h3 | ⟨-, h3, -⟩
        · exact h3
        · exfalso
          refine out (r + 1) (by omega) h2 ?_
          have rkr : c (r + 1) k' = c r k' := by
            rcases fiveLoudLosses_step hχ hr Hr ke kf je jf hjk.symm with h | h
            exacts [h, absurd h.1 (out r (by omega) (by omega))]
          obtain ⟨A1, A2, A3, -⟩ := A
          unfold fiveFarWidth at h3
          rw [A1] at A3 h3
          rw [rkr, A2]
          refine fiveLoudLosses_covered H.ho (F₀ := o * c r₁ f 0) U0 UX (by linarith) (by linarith) ?_ (by linarith) (by linarith)
          rw [(P (r + 1) (by omega) (by omega)).2]; exact deep
      exact (fiveLoudLosses_next hχ hr Hr he2 rfr je jf ke kf hjk (out r (by omega) (by omega)) UX U0 A)
  have Hr := P r₂ (by omega) (by omega)
  exact fiveLoudLosses_second hχ hr Hr.1 (he r₂ h12.le (by omega)) (hf r₂ h12.le (by omega)) (out r₂ h12.le le_rfl) U0 UX (by linarith)
    (by rw [Hr.2]; exact deep) (mid r₂ (by omega) le_rfl) G'

/-- The two robots below are in one column: once this is over it stays over. -/
theorem fiveLoudLosses_apart (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (h : ¬ FiveLossKindsSame c e f t) : ∀ r, t ≤ r → r ≤ T → ¬ FiveLossKindsSame c e f r := by
  intro r hr1
  induction r, hr1 using Nat.le_induction with
  | base => exact fun _ => h
  | succ r hr1 ih =>
    intro h2 ⟨j, k, je, jf, ke, kf, hjk, h3⟩
    have H1 := (fiveInside_persist hχ hr H he hf r hr1 (by omega)).1
    obtain ⟨H2, l2⟩ := fiveInside_pair hχ hr H1 (he r hr1 (by omega)) (hf r hr1 (by omega))
    exact fiveLoudLosses_columns hχ hr H1 H2 l2 je jf ke kf hjk (fun h4 => ih (by omega) ⟨j, k, je, jf, ke, kf, hjk, h4⟩) h3

theorem fiveLoudLosses_not_same (hef : e ≠ f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f) (hjk : j ≠ k) (h : c r j 0 ≠ c r k 0) :
    ¬ FiveLossKindsSame c e f r := by
  rintro ⟨i, l, ie, if', le, lf, hil, h'⟩
  have all := fiveLossKinds_all hef je jf ke kf hjk
  have hi : i = j ∨ i = k := by
    rcases all i with h | h | h
    exacts [absurd h ie, absurd h if', h]
  have hl : l = j ∨ l = k := by
    rcases all l with h | h | h
    exacts [absurd h le, absurd h lf, h]
  rcases hi with rfl | rfl <;> rcases hl with rfl | rfl
  exacts [hil rfl, h h', h h'.symm, hil rfl]

/-- **After a loss that is not wild the two robots below are never again in one column.** -/
theorem fiveLoudLosses_loss_apart (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (hW : ¬ FiveMixedRoundsWild c r)
    (hL : FiveMixedRoundsLoss c r) : ¬ FiveLossKindsSame c e f (r + 1) := by
  obtain ⟨j, k, G, h⟩ := fiveLoudLosses_loss hχ hr H he hf hW hL
  rcases G with ⟨je, jf, ke, kf, hjk, -⟩ | ⟨je, jf, ke, kf, hjk, -⟩ | ⟨jf, je, kf, ke, hjk, -⟩ <;>
    exact fiveLoudLosses_not_same H.ne.symm je jf ke kf hjk h

/-- **Two losses that are not wild**: in the first one the two robots below were in one column. -/
theorem fiveLoudLosses_first (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (H : Pair o (c r₁) e f)
    (he : ∀ r, r₁ ≤ r → r < r₂ + 1 → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, r₁ ≤ r → r < r₂ + 1 → o * c (r + 1) f 0 ≤ o * c r f 0)
    (W1 : ¬ FiveMixedRoundsWild c r₁) (L1 : FiveMixedRoundsLoss c r₁) (W2 : ¬ FiveMixedRoundsWild c r₂) (L2 : FiveMixedRoundsLoss c r₂) :
    FiveLossKindsSame c e f r₁ := by
  by_contra hS
  have P := fiveInside_persist hχ hr H he hf
  have nS := fiveLoudLosses_apart hχ hr H he hf hS r₂ h12.le (by omega)
  obtain ⟨j', k', G', -⟩ := fiveLoudLosses_loss hχ hr (P r₂ h12.le (by omega)).1 (he r₂ h12.le (by omega)) (hf r₂ h12.le (by omega)) W2 L2
  have G2 : FiveLoudLossesHit χ col c e f j' k' r₂ ∨ FiveLoudLossesHit χ col c f e j' k' r₂ := by
    rcases G' with ⟨je, jf, ke, kf, hjk, -, -, h, -⟩ | h
    · exact absurd ⟨j', k', je, jf, ke, kf, hjk, h.symm⟩ nS
    · exact h
  obtain ⟨j, k, G, -⟩ := fiveLoudLosses_loss hχ hr H (he r₁ le_rfl (by omega)) (hf r₁ le_rfl (by omega)) W1 L1
  rcases G with ⟨je, jf, ke, kf, hjk, -, -, h, -⟩ | G | G
  · exact hS ⟨j, k, je, jf, ke, kf, hjk, h.symm⟩
  · obtain ⟨je, jf, ke, kf, hjk, -⟩ := id G
    exact fiveLoudLosses_never hχ hr h12 H he hf G (fun h => hS ⟨j, k, je, jf, ke, kf, hjk, h⟩) G2
  · obtain ⟨jf, je, kf, ke, hjk, -⟩ := id G
    exact fiveLoudLosses_never hχ hr h12 (FiveMirror.Pair.swap H) (fun r a b => by linarith [hf r a b]) (fun r a b => by linarith [he r a b]) G
      (fun h => hS ⟨j, k, je, jf, ke, kf, hjk, h⟩) G2.symm

/-- **At most two losses that are not wild, and at most one if the two robots below start in different columns**, for four robots, in any series of
rounds after level ends in which no end goes inside, wild rounds among them or not. -/
theorem fiveLoudLosses_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) :
    fiveMixedRoundsCount (fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) t T ≤
      1 + if FiveLossKindsSame c e f t then 1 else 0 := by
  have P := fiveInside_persist hχ hr H he hf
  -- two losses in one column each cannot be, nor two in different columns
  have one : ∀ (A : ℕ → Prop), (∀ r₁ r₂, t ≤ r₁ → r₁ < r₂ → r₂ < T → A r₁ → A r₂ → False) → fiveMixedRoundsCount A t T ≤ 1 := fun A hA => by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 hb
    rcases lt_trichotomy a b with h | h | h
    exacts [(hA a b a1 h b2 ha' hb').elim, h, (hA b a b1 h a2 hb' ha').elim]
  have two : ∀ r₁ r₂, t ≤ r₁ → r₁ < r₂ → r₂ < T → (¬ FiveMixedRoundsWild c r₁ ∧ FiveMixedRoundsLoss c r₁) →
      (¬ FiveMixedRoundsWild c r₂ ∧ FiveMixedRoundsLoss c r₂) → FiveLossKindsSame c e f r₁ ∧ ¬ FiveLossKindsSame c e f r₂ :=
    fun r₁ r₂ h1 h12 h2 G1 G2 => by
      have H1 := (P r₁ h1 (by omega)).1
      refine ⟨fiveLoudLosses_first hχ hr h12 H1 (fun r a b => he r (by omega) (by omega)) (fun r a b => hf r (by omega) (by omega)) G1.1 G1.2 G2.1 G2.2, ?_⟩
      exact fiveLoudLosses_apart hχ hr (T := T) (P (r₁ + 1) (by omega) (by omega)).1 (fun r a b => he r (by omega) b) (fun r a b => hf r (by omega) b)
        (fiveLoudLosses_loss_apart hχ hr H1 (he r₁ h1 (by omega)) (hf r₁ h1 (by omega)) G1.1 G1.2) r₂ h12 h2.le
  split_ifs with hS
  · refine (fiveMixedRounds_count_or (B := fun r => (¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) ∧ FiveLossKindsSame c e f r)
      (C := fun r => (¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) ∧ ¬ FiveLossKindsSame c e f r) fun r h => ?_).trans (Nat.add_le_add ?_ ?_)
    · by_cases h' : FiveLossKindsSame c e f r
      exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]
    · exact one _ fun r₁ r₂ a b d G1 G2 => (two r₁ r₂ a b d G1.1 G2.1).2 G2.2
    · exact one _ fun r₁ r₂ a b d G1 G2 => G1.2 (two r₁ r₂ a b d G1.1 G2.1).1
  · refine one _ fun r₁ r₂ a b d G1 G2 => ?_
    exact fiveLoudLosses_apart hχ hr H he hf hS r₁ a (by omega) (two r₁ r₂ a b d G1 G2).1

/-- **All losses of four robots against the wild rounds**: at most two more. -/
theorem fiveLoudLosses_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) :
    fiveMixedRoundsCount (FiveMixedRoundsLoss c) t T ≤ fiveMixedRoundsCount (FiveMixedRoundsWild c) t T + 2 := by
  refine (fiveMixedRounds_count_or (B := FiveMixedRoundsWild c) (C := fun r => ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) fun r h => ?_).trans
    (Nat.add_le_add_left ((fiveLoudLosses_count hχ hr H he hf).trans ?_) _)
  · by_cases h' : FiveMixedRoundsWild c r
    exacts [Or.inl h', Or.inr ⟨h', h⟩]
  · split_ifs <;> omega

end Series

end

end MobilityMatters.Survey.Separation.Opaque.FiveLoudLosses
