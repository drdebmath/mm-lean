module

public import MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: which rules move the two robots of a loss round

Hub task #7257 (continues #7241, `Opaque/FiveMixedRounds.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046),
never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  **Item (1) of the task is answered by a theorem: in every loss round of a run (`FiveMixedRoundsLoss`, not wild, level ends),
each of the two movers is an end, or makes a `FiveLonelyArc`, or moves by one of five named rules of the program, and for each short move
down the reason that the program needs is given.  Which robot at rest is behind the move is NOT shown.  Items (2) and (3) are NOT reached.**  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| the five kinds of moves of a robot between the ends in its sight: `sinkBy` (with its reason), `downBy`, `slide5By`, the `.project` of `act3` (`slide`) | `FiveSideRoundsKind`, `FiveSideRoundsWhy` | DEFINED |
| the reason of a short move down: the top level of a view with ends on two levels; the level of level ends; inside the disc, a robot in sight lower in the same column, or robots in sight on both sides on the own level (`Flanked`) | `FiveSideRoundsWhy` | DEFINED |
| **a robot between the ends in its own frame stays, makes a `FiveLonelyArc`, or makes a clear move of one of the five kinds** | `fiveSideRounds_frame` | PROVED, hypotheses: `Chooser χ`, distinct places, at least one colour, robots on both sides of it |
| the same for the step of the program, with the flip of the frame | `fiveSideRounds_dest` | PROVED, hypotheses: `Chooser χ`, distinct places, signs `1` or `-1`, robots on both sides |
| each kind goes down (`sinkBy`, `downBy`) or goes up on the semicircle (`slide5By`, `slide`) | `fiveSideRounds_height` | PROVED |
| **item (1): a loss round of a run**: exactly two robots move; they saw each other; one of them saw nobody else on their line; afterwards a robot at rest is on their new line; each of the two is an end, or makes a `FiveLonelyArc`, or moves clear by one of the five kinds | `fiveSideRounds_loss` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in this round, the round is not `FiveMixedRoundsWild` and is a `FiveMixedRoundsLoss` |
| ours: a mover of `fiveSideRounds_loss` that is no end and makes no `FiveLonelyArc` goes down, or up along the semicircle | `fiveSideRounds_loss_height` | PROVED, hypothesis: `FiveSideRoundsMover` for this robot; the reason is not repeated |
| item (2): a bound on the losses between two wild rounds, or a run with losses and gains for ever | no name | OPEN |
| item (3): the same for the side rounds | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## What a loss round looks like

`fiveSideRounds_loss`: let round `r` of a run with level ends `e`, `f` be a loss round and not wild.  Then there are two robots `j ≠ k`, and
* all other robots rest (so a `FiveLonelySolo` round is no loss round);
* `j` and `k` saw each other, and one of them saw nobody else on the line through both (`FiveMixedRoundsEnd`);
* afterwards a robot `w` at rest (`w ≠ j, k`) is on the line through the new places of `j` and `k` (`FiveMixedRoundsThird`);
* each of `j`, `k` is `e` or `f`, or its move is a `FiveLonelyArc` (a dive or a long move on a semicircle), or, in its own frame
  (sign `s = ±1`), with `a`, `b` the ends in its sight, its move is one of
  1. `sinkBy` from the top level of a view whose ends are on two levels, with nobody higher in sight;
  2. `sinkBy` from the level of the level ends `a`, `b`;
  3. `sinkBy` from inside the disc over `a b`, not on its circle, because a robot in sight is lower in the same column, or robots in
     sight are on both sides on the same level (these robots are only in sight: that they rest in this round, or that `w` is one of them, is not shown);
  4. `downBy` onto the semicircle over `a b`, from inside the disc and off the circle, with nobody in sight lower in its column and not flanked;
  5. a shift up along the semicircle over `a b`: `slide5By` (from `Blocks5` or a rational angle) or the `.project` of `act3`.
  The kinds 1 to 4 go down, kind 5 goes up (`fiveSideRounds_height`).

So a move down of a robot that is no end and makes no `FiveLonelyArc` has one of the reasons 1 to 3, or it lands on the semicircle (kind 4).
By hand this speaks against the example of #7241 (`fiveMixedRounds_again`, moves straight down without a reason); no theorem says that this
example is not a run.

## No search

No search was run for this task: item (1) is answered by a proof for every choice, and items (2), (3) were not reached.

## What is left, as a flat list

1. Item (2): a bound on the losses between two wild rounds, or an exact run of the program in which losses and gains repeat.  The
   classification above gives the cases; which pairs of kinds can give a loss is open.
2. Item (3): the same for the side rounds.
3. Moves of the ends and `FiveLonelyArc` moves in a loss round are not classified further here.
4. Which robot at rest is behind each move: no link between `w` and the robots of `FiveSideRoundsWhy` is proved.
5. Whether a loss round that is not wild occurs in a run at all.
6. A theorem that `fiveMixedRounds_again` is not a run of the program.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveSideRounds

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds

noncomputable section

open Classical

/-! ## The kinds of moves -/

section Kinds

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i j : Fin n} {χ : Choice}

/-- **The reason of a short move down** of a robot at `z` between the ends `a`, `b` in its sight: the top level of a view with ends on two
levels; the level of level ends; or, inside the disc and off its circle, a robot in sight lower in the same column or robots in sight on both
sides on the own level. -/
def FiveSideRoundsWhy (a b z : P) (S : Finset P) : Prop :=
  (a 1 ≠ b 1 ∧ (z 1 = a 1 ∨ z 1 = b 1) ∧ ∀ q ∈ S, q 1 ≤ z 1) ∨ (a 1 = b 1 ∧ z 1 = a 1) ∨
    (a 1 = b 1 ∧ z 1 < a 1 ∧ InDisc a b z ∧ ¬ OnCirc a b z ∧ ((∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z))

/-- **The five kinds of moves** of a robot at `z` to `x`, between the ends `a`, `b` in its sight `S`: `sinkBy` with its reason; `downBy`
onto the semicircle; a shift up along the semicircle by `slide5By` or by the `.project` of `act3`. -/
def FiveSideRoundsKind (χ : Choice) (a b z : P) (S : Finset P) (x : P) : Prop :=
  (x = sinkBy χ a b z S ∧ x 1 < z 1 ∧ FiveSideRoundsWhy a b z S) ∨
    (x = downBy χ a b z S ∧ x 1 < z 1 ∧ OnCirc a b x ∧ a 1 = b 1 ∧ InDisc a b z ∧ ¬ OnCirc a b z ∧
      ¬ (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∧ ¬ Flanked S z) ∨
    (OnCirc a b z ∧ a 1 = b 1 ∧ z 1 < a 1 ∧ (x = slide5By χ a b z S ∨ x = slide a b z S) ∧ z 1 < x 1)

/-- Each kind goes down, or goes up from the semicircle. -/
theorem fiveSideRounds_height {a b z x : P} {S : Finset P} (h : FiveSideRoundsKind χ a b z S x) :
    x 1 < z 1 ∨ (OnCirc a b z ∧ z 1 < x 1) := by
  rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h1, -, -, -, h2⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

/-- **The moves of a robot between the ends in its sight**, in its own frame, for every choice: it stays, or makes a `FiveLonelyArc`, or
moves clear by one of the five kinds. -/
theorem fiveSideRounds_frame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hL : ∃ r, q r 0 < q i 0)
    (hR : ∃ r, q i 0 < q r 0) :
    rule5By χ (q i) (globalView col q i) = q i ∨ FiveLonelyArc q i (rule5By χ (q i) (globalView col q i)) ∨
      (FiveLonelyClear q i (rule5By χ (q i) (globalView col q i)) ∧
        FiveSideRoundsKind χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
          ((globalView col q i).image Prod.fst) (rule5By χ (q i) (globalView col q i))) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  obtain ⟨y', hy', hy0'⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0 := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  have hTm : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | ⟨h, -⟩ <;> linarith
    · rcases h y' hy' with h | ⟨h, -⟩ <;> linarith
  obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
  have xa := (ha y hy).trans_lt hy0
  have xb := hy0'.trans_le (hb y' hy')
  obtain ⟨a, a1, a2, ea⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, eb⟩ := mem_vis.1 hbS
  unfold rule5By
  rw [ite_eq_right hTm]
  rw [← ea] at haS xa ⊢
  rw [← eb] at hbS xb ⊢
  have hab := xa.trans xb
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  have good : ∀ x, Good5 ((globalView col q i).image Prod.fst) (q i) x → FiveLonelyClear q i x := fun x h k hk l hl kl => by
    obtain ⟨k1, k2⟩ := fiveLonely_mem_view.1 hk
    obtain ⟨l1, l2⟩ := fiveLonely_mem_view.1 hl
    exact h.2.2 _ (mem_vis.2 ⟨k, k1, k2, rfl⟩) _ (mem_vis.2 ⟨l, l1, l2, rfl⟩) fun e => kl (hq e)
  have sink := good _ (sink_good5 (a := q a) (b := q b) hχ hc hown)
  have slow := (sink_low (a := q a) (b := q b) hχ hc hown).1
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with h1
    · exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inl ⟨fun e => c1 ⟨e, hab⟩, h1.1, h1.2⟩⟩⟩)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, -⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inr (Or.inl ⟨hl, c3⟩)⟩⟩)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inr (Or.inr ⟨hl, hlt, d1, c5, d3⟩)⟩⟩)
    · have D := down_low hχ hc hab d1 c5 hlt
      exact Or.inr (Or.inr ⟨good _ (down_good5 hχ hc hab d1 c5),
        Or.inr (Or.inl ⟨rfl, D.2, D.1, hl, d1, c5, fun h => d3 (Or.inl h), fun h => d3 (Or.inr h)⟩)⟩)
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have hS := good _ (slide5_good5 hχ hab haS hbS hown c5 hlt)
  have hU := slide5_up hχ hab haS hown c5 hlt
  have arc : ∀ x : P, (q i 1 < x 1 ∨ ∀ k, k ≠ i → SeesOpaque q i k → k = a ∨ k = b ∨
      (q k 1 - q a 1) ^ 2 = (q k 0 - q a 0) * (q b 0 - q k 0)) → FiveLonelyArc q i x := fun x h =>
    ⟨a, b, hl, hab, hlt, a2, b2, (onCirc_iff hab).1 c5, h⟩
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project =>
      exact Or.inr (Or.inr ⟨good _ (good5_of_good (slide_good hab haS hbS hown c5 hlt)),
        Or.inr (Or.inr ⟨c5, hl, hlt, Or.inr rfl, (slide_up hab haS hbS hown c5 hlt).1⟩)⟩)
    | jump r =>
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, -⟩ := dive_strip hm hab (globalView col q i) hL hU
      rw [← hr] at r0 r1
      exact Or.inr (Or.inl (arc _ (Or.inl (dive_up hm hab haS hbS c5 hlt r0 r1))))
    | go u =>
      refine Or.inr (Or.inl (arc _ (Or.inr fun k k1 k2 => ?_)))
      rcases long_circ (globalView col q i) hab c6 d1 h (q k) (mem_vis.2 ⟨k, k1, k2, rfl⟩) with e | e | e
      · exact Or.inl (hq e)
      · exact Or.inr (Or.inl (hq e))
      · exact Or.inr (Or.inr ((onCirc_iff hab).1 e.1))
  · exact Or.inr (Or.inr ⟨hS, Or.inr (Or.inr ⟨c5, hl, hlt, Or.inl rfl, hU⟩)⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨hS, Or.inr (Or.inr ⟨c5, hl, hlt, Or.inl rfl, hU⟩)⟩)
  · exact Or.inl rfl

/-- A clear move of one of the five kinds in the frame of the robot, with sign `s`: the move `x` is the flip of the move `y` there. -/
def FiveSideRoundsMove (χ : Choice) (col : Fin n → Fin m) (p : Config n) (j : Fin n) (x : P) : Prop :=
  FiveLonelyClear p j x ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ y : P, x 0 = s * y 0 ∧ x 1 = y 1 ∧
    FiveSideRoundsKind χ (leftEnd ((globalView col (fl s p) j).image Prod.fst)) (rightEnd ((globalView col (fl s p) j).image Prod.fst))
      (fl s p j) ((globalView col (fl s p) j).image Prod.fst) y

/-- **Where a robot between the ends goes, and by which rule**: it stays, or makes a `FiveLonelyArc`, or makes a clear move of one of the
five kinds in its own frame. -/
theorem fiveSideRounds_dest (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0) :
    step5 χ n m col τ s p j = p j ∨ FiveLonelyArc p j (step5 χ n m col τ s p j) ∨
      FiveSideRoundsMove χ col p j (step5 χ n m col τ s p j) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq vs e1 k0 k1 kk
  have K := fiveSideRounds_frame (col := col) (i := j) (χ := χ) hq (Fin.pos (col j)) hχ
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
  generalize rule5By χ (q j) (globalView col q j) = y at K e1
  have x0 : step5 χ n m col τ s p j 0 = s j * y 0 := by rw [e1, flip_zero']
  have x1 : step5 χ n m col τ s p j 1 = y 1 := by rw [e1, flip_one']
  rcases K with K | ⟨a, b, hl, hab, hlt, a2, b2, hC, K⟩ | ⟨K, KK⟩
  · left; rw [e1, K]; exact kk
  · right; left
    generalize step5 χ n m col τ s p j = x at x0 x1 ⊢
    rw [k0, k0] at hab
    rw [k1, k1] at hl hlt
    rw [k0, k0, k0, k1, k1] at hC
    rcases hs j with h | h
    · rw [h] at hab hC
      refine ⟨a, b, hl, by linarith, hlt, (vs a).1 a2, (vs b).1 b2, by linarith, K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      refine (K k h1 ((vs k).2 h2)).imp id (Or.imp id fun h3 => ?_)
      rw [k0, k0, k0, k1, k1, h] at h3; linarith
    · rw [h] at hab hC
      refine ⟨b, a, hl.symm, by linarith, by rwa [← hl], (vs b).1 b2, (vs a).1 a2, by rw [← hl]; linarith,
        K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      rcases K k h1 ((vs k).2 h2) with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3
      · refine Or.inr (Or.inr ?_)
        rw [k0, k0, k0, k1, k1, h] at h3; rw [← hl]; linarith
  · right; right
    refine ⟨fun k hk l hl kl h => ?_, s j, hs j, y, x0, x1, ?_⟩
    · obtain ⟨k2, k3⟩ := fiveLonely_mem_view.1 hk
      obtain ⟨l2, l3⟩ := fiveLonely_mem_view.1 hl
      refine K k (fiveLonely_mem_view.2 ⟨k2, (vs k).2 k3⟩) l (fiveLonely_mem_view.2 ⟨l2, (vs l).2 l3⟩) kl ?_
      unfold turn at h ⊢
      rw [x0, x1] at h
      rw [k0, k0, k1, k1]
      rcases hs j with h' | h' <;> rw [h'] at h ⊢ <;> linarith
    · subst hqd; exact KK

end Kinds

/-! ## Item (1): the loss rounds of a run -/

section Loss

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

/-- A robot that moves in round `r`: an end, or a `FiveLonelyArc`, or a clear move of one of the five kinds. -/
def FiveSideRoundsMover (χ : Choice) (col : Fin n → Fin m) (e f : Fin n) (c : ℕ → Config n) (r : ℕ) (j : Fin n) : Prop :=
  (j = e ∨ j = f) ∨ FiveLonelyArc (c r) j (c (r + 1) j) ∨ FiveSideRoundsMove χ col (c r) j (c (r + 1) j)

/-- **Every robot that moves in a round of a run with level ends** is an end, or makes a `FiveLonelyArc`, or moves clear by one of the five
kinds. -/
theorem fiveSideRounds_mover (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) {j : Fin n}
    (hj : c (r + 1) j ≠ c r j) : FiveSideRoundsMover χ col e f c r j := by
  by_cases je : j = e
  · exact Or.inl (Or.inl je)
  by_cases jf : j = f
  · exact Or.inl (Or.inr jf)
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨hL, hR⟩ := fiveLonely_between H je jf
  have D := fiveSideRounds_dest (col := col) (τ := σ r) (j := j) hχ (hr.inj r) hs hL hR
  rw [← es] at D
  rcases D with D | D | D
  · exact absurd D hj
  · exact Or.inr (Or.inl D)
  · exact Or.inr (Or.inr D)

/-- **Item (1): what a loss round of a run looks like.**  Exactly two robots `j`, `k` move; they saw each other and one of them saw nobody
else on their line; afterwards a robot `w` at rest is on the line through their new places; and each of the two is an end, or makes a
`FiveLonelyArc`, or moves clear by one of the five kinds. -/
theorem fiveSideRounds_loss (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hW : ¬ FiveMixedRoundsWild c r)
    (hL : FiveMixedRoundsLoss c r) :
    ∃ j k, j ≠ k ∧ c (r + 1) j ≠ c r j ∧ c (r + 1) k ≠ c r k ∧ (∀ i, i ≠ j → i ≠ k → c (r + 1) i = c r i) ∧
      FiveMixedRoundsEnd (c r) j k ∧
      (∃ w, w ≠ j ∧ w ≠ k ∧ c (r + 1) w = c r w ∧ turn (c (r + 1) j) (c (r + 1) k) (c r w) = 0) ∧
      FiveSideRoundsMover χ col e f c r j ∧ FiveSideRoundsMover χ col e f c r k := by
  obtain ⟨j, k, hjk, hj, hk, hE, w, wj, wk, hw⟩ := hL
  have hSD : FiveLonelySolo c r ∨ FiveMixedRoundsDuo c r := by
    by_contra h
    exact hW ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  have rest : ∀ i, i ≠ j → i ≠ k → c (r + 1) i = c r i := by
    intro i ij ik
    by_contra hi
    rcases hSD with ⟨j0, h0, -⟩ | ⟨j', k', -, h', -⟩
    · have m : ∀ x, c (r + 1) x ≠ c r x → x = j0 := fun x hx => by
        by_contra hne; exact hx (h0 x hne)
      exact hjk ((m j hj).trans (m k hk).symm)
    · have m : ∀ x, c (r + 1) x ≠ c r x → x = j' ∨ x = k' := fun x hx => by
        by_contra hne
        exact hx (h' x (fun e => hne (Or.inl e)) fun e => hne (Or.inr e))
      rcases m i hi with e1 | e1 <;> rcases m j hj with e2 | e2 <;> rcases m k hk with e3 | e3 <;>
        first
        | exact ij (e1.trans e2.symm)
        | exact ik (e1.trans e3.symm)
        | exact hjk (e2.trans e3.symm)
  refine ⟨j, k, hjk, hj, hk, rest, hE, ⟨w, wj, wk, rest w wj wk, ?_⟩, fiveSideRounds_mover hχ hr H hj, fiveSideRounds_mover hχ hr H hk⟩
  rw [← rest w wj wk]; exact hw

/-- **Item (1), heights**: a mover (`FiveSideRoundsMover`) that is no end and makes no `FiveLonelyArc` goes down, or up along the semicircle
over the ends in its sight. -/
theorem fiveSideRounds_loss_height {j : Fin n} (h : FiveSideRoundsMover χ col e f c r j) :
    (j = e ∨ j = f) ∨ FiveLonelyArc (c r) j (c (r + 1) j) ∨ c (r + 1) j 1 < c r j 1 ∨
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ OnCirc (leftEnd ((globalView col (fl s (c r)) j).image Prod.fst))
        (rightEnd ((globalView col (fl s (c r)) j).image Prod.fst)) (fl s (c r) j) ∧ c r j 1 < c (r + 1) j 1 := by
  rcases h with h | h | ⟨-, s, hs, y, -, y1, K⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have k1 : fl s (c r) j 1 = c r j 1 := flip_one' _ _
    rcases fiveSideRounds_height K with h | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl (by rw [y1, ← k1]; exact h)))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, h1, by rw [y1, ← k1]; exact h2⟩))

end Loss

end

end MobilityMatters.Survey.Separation.Opaque.FiveSideRounds
