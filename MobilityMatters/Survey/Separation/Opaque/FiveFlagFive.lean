module

public import MobilityMatters.Survey.Separation.Opaque.FiveFourAfter

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, `FlagBack5` is false

Hub task #7346 (continues #7335, `Opaque/FiveFourAfter.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the flag belongs to Lemma 3, pp. 18-19, as used after the return G9).  **An end goes inside only if a robot is on a heir
place, for every number of robots; but with five robots a robot can get onto a heir place without having moved, so the open statement `FlagBack5` is false.**  This refutes a statement of our own
plan, not a statement of the source.  It is neither a proof nor a refutation of Theorem 1, and no survey row is booked.

"Every choice" means every `χ` with `Chooser χ` (there is one, `FourLevel.chooser_chooseTwo`); `Run` is a fair SSYNC run with distinct positions and every colour on two robots.
`Level`: the two ends are level.  `Circle`: all robots are on one full semicircle.  `Last3`: the end phase.  `Goal3`: `Circle`, or two colours and `Last3`.
`NoHeir3`: nobody is on a heir place over two level robots one of which is an end; `SameExt3`, the flag: `NoHeir3` and ends of one colour.  `Departure`: an end goes inside in this round.
`FiveFourAfterClear` (short: clear): nobody is on a heir place over the two level ends, or over an end and a robot between the ends on the highest level.

| source | Lean name | status |
|---|---|---|
| **(1) from a clear state no end goes inside**, for every number of robots | `fiveFlagFive_heir` | PROVED, hypotheses: `Chooser χ`, distinct robots, not all in one column, signs `1` or `-1` |
| (1) with the flag of Lemma 3 | `fiveFlagFive_flag` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs, `Level`, `NoHeir3` |
| a robot is in sight if every other robot is off the way | `fiveFlagFive_sees` | PROVED, hypothesis: the four kinds of places named there |
| two colours in the palette: a robot in the inner half of the disc has no legal view | `fiveFlagFive_illegal` | PROVED, hypotheses: the ends in order, the bound on the distance to the middle |
| the ends in the view of a robot that sees both; its view | `fiveFlagFive_ends`, `fiveFlagFive_view` | PROVED, hypotheses: `Ends`, both in sight |
| two ways to see that a state is not in the end phase | `fiveFlagFive_notLast`, `fiveFlagFive_notRat` | PROVED, hypotheses: `Ends`, both in sight; the robot is in the inner half (two colours in the palette), or it sees a robot of the semicircle at no rational point |
| the move onto the semicircle and the short move from the level of the ends, with bounds | `fiveFlagFive_down`, `fiveFlagFive_sink` | PROVED, hypotheses: `Chooser χ`, distinct robots, level `Ends`, both in sight; for `down` two colours in the palette, all others lower than the ends, the inner half of the disc, alone in its column and on its level; for `sink` on the level of the ends |
| the places, colours and schedule of the example | `fiveFlagFiveCfg`, `fiveFlagFiveH`, `fiveFlagFiveCol`, `fiveFlagFiveStart`, `fiveFlagFiveSched` | DEFINED |
| the end at the origin sees neither the other end nor `j` | `fiveFlagFive_hidden` | PROVED |
| the start has the flag | `fiveFlagFive_start_flag` | PROVED |
| the four rounds, and the semicircle at their end | `fiveFlagFive_round0`, `fiveFlagFive_round1`, `fiveFlagFive_round2`, `fiveFlagFive_round3`, `fiveFlagFive_final` | PROVED, hypotheses: `Chooser χ` (not for `round0`, `final`), distinct robots, and the places reached so far |
| **(2) the run**: five robots, two colours; flag at the start, the first `Goal3` is a full semicircle with a robot on a heir place, and then an end goes inside | `fiveFlagFive_run` | PROVED, hypothesis: `Chooser χ` |
| **(2) `FlagBack5` is false** | `fiveFlagFive_not` | PROVED (a refutation of `FiveWidenings.FlagBack5`), no hypothesis |
| Lemma 3 from four open statements | `FiveWidenings.lemma3R_of` | stays true, but one of its hypotheses is false, so it says nothing any more |
| `FlagBack5` for five robots that start on one circle, which is what the way after the return G9 needs | no name | OPEN |
| (3) the steps of `FiveFourAfter` for five robots | no name | NOT STATED, see the list below |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The run

Let `c`, `s` be the cosine and sine of `brk 2 = 3 π / 8`.  The ends are `(-9, 0)` and `e = (0, 0)`, of one colour; `u = (-2, 0)`, `h = (-c / s, -1)` and `j = (-9 c, -9 s)` have the other one.
* **Round 0**, only `e` is active.  It sees `u` and `h` only: `u` hides the other end, `h` hides `j`.  So `u` is the other end of its view, `h` is outside the disc over `u` and `e`, and `e` goes out by
  three times width and height of what it sees, `3 (2 + 1) = 9`.  Now the ends are `(-9, 0)` and `(9, 0)`, and `j`, which never moved, is on the heir place of the left end.
* **Rounds 1 and 2**, only `u`: it leaves the level of the ends by a short move, then it goes down onto the semicircle.  **Round 3**, only `h`: it goes down onto the semicircle.
* All robots are on the first full semicircle, and `j` still is on the heir place.  When the left end is active, in round 4, it goes inside.

**Why not with four robots.**  `e` has to miss the other end, else it goes out so far that `j` is too near to the other column; and it has to miss `j`, else it goes out by three times the way to `j`,
and `j` is not deep enough.  One robot cannot hide both, since `j` is lower than the ends; so there are three more robots besides the ends.

## (1): which states

With `NoHeir3` and level ends there is none, for every number of robots; so the question which of them a run reaches does not arise.  What fails for five robots is the other half of the step of `FiveFourAfter`:
clear need not stay clear.  In the example the three highest robots are level.  After an end left a full semicircle, `FiveFresh.fresh5` (accepted, not used here) gives that the first full semicircle after it has
nobody on a heir place, for every number of robots.  So the example is no run from a semicircle that has just opened.

## (3): the steps of `FiveFourAfter` for five robots, a flat list (by reading, not proved)

1. `fiveFourAfter_last`, `fiveFourAfter_clear`, `fiveFourAfter_noHeir`: hold for every number of robots as they are.
2. Lemma 5, Lemma 6, `FiveFresh.fresh5`, `FiveShallow.flagKept5_two`: hold for every number of robots.
3. `fiveFourAfter_goal` (`Goal3` within a constant number of epochs) is missing for five robots.  This is the bound on the epochs, #7341 and before.
4. `fiveFourAfter_lemma1` needs level ends within a constant number of epochs, a part of item 3; the flag then comes from `flagKept5_two`.
5. `fiveFourAfter_lemma4` and `fiveFourAfter_return` use items 2 and 3 and not `FlagBack5`.
6. `fiveFourAfter_round`, `fiveFourAfter_quiet`, `fiveFourAfter_flagBack` and `fiveFourAfter_lemma3` with the flag are of the form that is **false** for five robots.
7. `fiveFourAfter_flagged`, and with it `fiveFourAfter_grid` and `fiveFourAfter_done`, need the flag only from states with all robots on one circle.  That is open: the start of the example is not on one circle, and it is not known
   whether a run comes from one circle to such a state.

`Lemma3R (step5 χ) c` itself is not refuted here: it asks for some round within `c n` epochs, not for the first full semicircle.

## The search before the proof

Scratch program in the notes of #7346 (not in the repository), about 7 CPU-minutes; exact arithmetic in `Q(2 cos (π / 8))`; the free places of the moves are samples, and a robot on the semicircle makes only small
shifts, so the later stages in a false complete view are not modelled.  The run above was found by hand and then replayed.  Idle random starts with level ends and nobody on a heir place: 1457 with two robots on top, 1457 with three, 1503 with
four, 1424 with one above the ends, 2710 with all on one circle: no heir, and all come to a full semicircle.  Planted starts of the family of the example (one equation between the places): 1443, with a heir in 661 and a heir on the first
full semicircle in 178; these are also the control.  So a search with random starts does not see the example.  This is evidence, no proof.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFlagFive

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split holdsFrom_monotone)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle
open MobilityMatters.Survey.Separation.Opaque.FiveShallow (flagKept5_two two_le_of_twoColours)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (distinct5)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (fresh5)

open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct (unit_onC unit_neg mem_vis bend_low)
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair (fiveNextPairRun fiveNextPair_isRun fiveNextPair_goes)

noncomputable section

open Classical

/-! ## (1) An end goes inside only if somebody is on a heir place -/

section Heir

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **(1) An end goes inside only if a robot is on a heir place**, for every number of robots and every choice: over the two level ends, or over this end and a robot between the ends on the
highest level. -/
theorem fiveFlagFive_heir (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hd : Departure p (step5 χ n m col τ s p)) :
    ¬ FiveFourAfterClear m p := by
  intro K
  obtain ⟨o, e, ho, he, h⟩ := hd
  by_cases hN : ∀ o e f, ¬ Pair o p e f
  · obtain ⟨-, u, v, H, lu, xu, ve, vu, hv, -⟩ := fiveFirstPair_departs hχ hp hb hs hN ho he h
    exact K.1 ⟨o, e, u, v, ho, he, H, lu, xu, ve, vu, hv⟩
  · push Not at hN
    obtain ⟨o', e', f', H⟩ := hN
    have key : ∀ e' f', Pair o p e' f' → False := fun e' f' H => by
      obtain rfl := outer_unique H.he he
      obtain ⟨j, j1, j2, -, j3, -⟩ := fivePairRounds_heirs hp H hs h
      exact K.2 o e' f' ho H.he H.hf H.lev.symm.symm j j1 j2 j3
    have : o' = o ∨ -o' = o := by rcases H.ho with rfl | rfl <;> rcases ho with rfl | rfl <;> norm_num
    rcases this with rfl | rfl
    · exact key _ _ H
    · exact key _ _ (FiveMirror.Pair.swap H)

/-- (1) for the flag of Lemma 3: from level ends with `NoHeir3` no end goes inside in the next round. -/
theorem fiveFlagFive_flag (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : Level p) (hN : NoHeir3 m p) :
    ¬ Departure p (step5 χ n m col τ s p) := fun h => by
  obtain ⟨hb, K⟩ := fiveFourAfter_clear hL hN
  exact fiveFlagFive_heir hχ hp hb hs h K

end Heir

/-! ## Views that are not legal -/

section Views

variable {n : ℕ} {p : Config n} {i j k a b : Fin n}

/-- `j` is in sight of `i` if no other robot is where the way passes: each is below both, to one side of both, or beyond one of the two heights. -/
theorem fiveFlagFive_sees (h : ∀ l, l ≠ i → l ≠ j → (p l 1 < p i 1 ∧ p l 1 < p j 1) ∨ (p l 0 < p i 0 ∧ p l 0 < p j 0) ∨ (p i 0 < p l 0 ∧ p j 0 < p l 0) ∨
    (p j 1 < p i 1 ∧ p l 1 ≤ p j 1)) : SeesOpaque p i j := Distinct.sees_of fun l l1 l2 b b0 b1 e0 e1 => by
  have h1 : 0 < 1 - b := by linarith
  rcases h l l1 l2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · nlinarith [mul_pos h1 (sub_pos.2 h2), mul_pos b0 (sub_pos.2 h3)]
  · nlinarith [mul_pos h1 (sub_pos.2 h2), mul_pos b0 (sub_pos.2 h3)]
  · nlinarith [mul_pos h1 (sub_pos.2 h2), mul_pos b0 (sub_pos.2 h3)]
  · nlinarith [mul_pos h1 (sub_pos.2 h2)]

/-- With two colours in the palette a robot in the inner half of the disc has no legal view. -/
theorem fiveFlagFive_illegal {a b z : P} {V : Finset (P × Fin 2)} (hab : a 0 < b 0) (h : 4 * ((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2) < radius a b ^ 2) :
    ¬ LegalAt a b z V := by
  intro hL
  have hR : 0 < radius a b := radius_pos' hab
  have nC : ¬ OnC (Program.unit a b z) := fun h' => by
    have h2 := (unit_onC hab).1 h'
    unfold OnCirc at h2
    nlinarith [pow_pos hR 2]
  have hme : (chart (viewAt a b z V)).me = Program.unit a b z := by
    show bend _ (Program.unit a b z) = _
    unfold bend; exact ite_eq_right fun h => nC h.1
  rcases hL.2.1 with h1 | ⟨h1, -⟩ | ⟨-, j, j1, j2, j3⟩
  · have h2 := h1.1; rw [hme] at h2; exact nC h2
  · rw [hme] at h1; exact nC h1
  · have hk : (chart (viewAt a b z V)).k ≤ 2 := (Finset.card_le_univ _).trans (by simp)
    have k2 : (chart (viewAt a b z V)).k = 2 := by omega
    have j1' : j = 1 := by omega
    rw [hme, k2, j1'] at j3
    unfold Program.unit at j3
    simp only at j3
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_pos hR 2).ne'] at j3
    norm_num at j3
    linarith

theorem fiveFlagFive_ends {m : ℕ} {col : Fin n → Fin m} (hE : Ends p a b) (ia : i ≠ a) (ib : i ≠ b) (sa : SeesOpaque p i a) (sb : SeesOpaque p i b) :
    leftEnd ((globalView col p i).image Prod.fst) = p a ∧ rightEnd ((globalView col p i).image Prod.fst) = p b := by
  constructor
  · refine Distinct.leftEnd_eq (mem_vis.2 ⟨a, ia.symm, sa, rfl⟩) fun q hq => ?_
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hq
    by_cases la : l = a
    · rw [la]; exact Or.inr ⟨rfl, le_rfl⟩
    by_cases lb : l = b
    · rw [lb]; exact Or.inl hE.1
    · exact Or.inl (hE.2 l la lb).1
  · refine Distinct.rightEnd_eq (mem_vis.2 ⟨b, ib.symm, sb, rfl⟩) fun q hq => ?_
    obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hq
    by_cases lb : l = b
    · rw [lb]; exact Or.inr ⟨rfl, le_rfl⟩
    by_cases la : l = a
    · rw [la]; exact Or.inl hE.1
    · exact Or.inl (hE.2 l la lb).2

theorem fiveFlagFive_view {m : ℕ} {col : Fin n → Fin m} (hE : Ends p a b) (ia : i ≠ a) (ib : i ≠ b) (sa : SeesOpaque p i a) (sb : SeesOpaque p i b) :
    Revised.viewOf col 1 p i = viewAt (p a) (p b) (p i) (globalView col p i) := by
  obtain ⟨h1, h2⟩ := fiveFlagFive_ends (col := col) hE ia ib sa sb
  unfold Revised.viewOf
  simp only [Distinct.flip_id, Prod.mk.eta, Finset.image_id', h1, h2]

/-- Not in the end phase, two colours in the palette: a robot that sees both ends is in the inner half of the disc. -/
theorem fiveFlagFive_notLast {col : Fin n → Fin 2} (hE : Ends p a b) (ia : i ≠ a) (ib : i ≠ b) (sa : SeesOpaque p i a) (sb : SeesOpaque p i b)
    (h : 4 * ((p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2) < radius (p a) (p b) ^ 2) : ¬ Last3 col p := by
  rintro ⟨a', b', H, -, hL⟩
  obtain ⟨rfl, rfl⟩ := ends_unique hE (diam_ends H)
  have h1 := (hL i ia ib).1
  unfold chartOf at h1
  rw [fiveFlagFive_view hE ia ib sa sb] at h1
  exact fiveFlagFive_illegal hE.1 h h1

/-- Not in the end phase: a robot in sight is on the semicircle, but at no rational point of it. -/
theorem fiveFlagFive_notRat {m : ℕ} {col : Fin n → Fin m} (hE : Ends p a b) (ia : i ≠ a) (ib : i ≠ b) (sa : SeesOpaque p i a) (sb : SeesOpaque p i b)
    (ki : k ≠ i) (sk : SeesOpaque p i k) (hC : OnCirc (p a) (p b) (p k)) (hlt : p k 1 < p a 1) (hN : ¬ RatPt (p a) (p b) (p k)) : ¬ Last3 col p := by
  rintro ⟨a', b', H, -, hL⟩
  obtain ⟨rfl, rfl⟩ := ends_unique hE (diam_ends H)
  have hm : 0 < m := (col i).pos
  obtain ⟨L, -, hA0⟩ := hL i ia ib
  unfold chartOf at L hA0
  rw [fiveFlagFive_view hE ia ib sa sb] at L hA0
  have hR := radius_pos' hE.1
  have hz : (Program.unit (p a') (p b') (p k), col k) ∈ (viewAt (p a') (p b') (p i) (globalView col p i)).seen :=
    Finset.mem_image.2 ⟨(p k, col k), Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ki, sk⟩, rfl⟩, rfl⟩
  have zC : OnC (Program.unit (p a') (p b') (p k)) := (unit_onC hE.1).2 hC
  have z2 : (Program.unit (p a') (p b') (p k)).2 < 0 := (unit_neg hE.1).2 hlt
  have e0 : p k 0 = midX (p a') (p b') + radius (p a') (p b') * (Program.unit (p a') (p b') (p k)).1 := by
    unfold Program.unit; simp only; rw [mul_div_cancel₀ _ hR.ne']; ring
  have e1 : p k 1 = p a' 1 + radius (p a') (p b') * (Program.unit (p a') (p b') (p k)).2 := by
    unfold Program.unit; simp only; rw [mul_div_cancel₀ _ hR.ne']; ring
  generalize Program.unit (p a') (p b') (p k) = z at hz zC z2 e0 e1
  generalize viewAt (p a') (p b') (p i) (globalView col p i) = D at L hA0 hz
  have hs : (bend (unwarp D) z, col k) ∈ (chart D).seen := Finset.mem_image.2 ⟨_, hz, rfl⟩
  have hl := bend_low (D := D) hm zC z2
  have ho : (bend (unwarp D) z, col k) ∈ (chart D).others := by
    refine Finset.mem_filter.2 ⟨hs, fun e => ?_, fun e => ?_⟩ <;>
      (have := hl.2; simp only at e; rw [e] at this; exact lt_irrefl _ this)
  have hA : ¬ (chart D).Arc (bend (unwarp D) z) := fun hA => by
    have h : (bend (unwarp D) z, col k) ∈ (chart D).arcs := Finset.mem_filter.2 ⟨ho, hA⟩
    rw [hA0] at h; exact Finset.notMem_empty _ h
  have hx := L.1.1.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ho, hA⟩, hl.1⟩)
  obtain ⟨i1, i2⟩ := StageGrid.idx_spec hx
  obtain ⟨e, he, h3⟩ := InnerPoint.eq_polar hl.1 i2
  have hT : ThreeDistinct.Target ((chart D).grid e ((chart D).idx (bend (unwarp D) z))) := ThreeDistinct.target_grid hm he hx i1.le
  obtain ⟨⟨e', -, q, -, -, h4⟩, -⟩ := ThreeDistinct.target_bend (D := D) hm hT
  have h5 : (chart D).grid e ((chart D).idx (bend (unwarp D) z)) = bend (unwarp D) z := h3.symm
  rw [h5, bend_back hm] at h4
  have h6 : z.2 = -Real.sin (q * Real.pi) := by rw [h4]; simp [polar]
  have zC' : z.1 ^ 2 + z.2 ^ 2 = 1 := zC
  have h7 : z.1 = Real.cos (q * Real.pi) ∨ z.1 = -Real.cos (q * Real.pi) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [h6] at zC'
    linarith [Real.sin_sq_add_cos_sq (q * Real.pi), neg_sq (Real.sin (q * Real.pi))]
  have hz1 : -1 ≤ z.1 ∧ z.1 ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg z.2]))
  have hr : radius (p a') (p b') = (p b' 0 - p a' 0) / 2 := radius_of hE.1
  refine hN ⟨⟨?_, ?_, hlt.le⟩, ?_⟩
  · rw [e0]; have := mul_le_mul_of_nonneg_left hz1.1 hR.le; unfold midX; linarith
  · rw [e0]; have := mul_le_mul_of_nonneg_left hz1.2 hR.le; unfold midX; linarith
  · rcases h7 with h7 | h7
    · exact ⟨q, 1, by rw [e0, h7]; push_cast; ring, by rw [e1, h6]; push_cast; ring⟩
    · have e2 : ((1 - q : ℚ) : ℝ) * Real.pi = Real.pi - q * Real.pi := by push_cast; ring
      exact ⟨1 - q, 1, by rw [e0, h7, e2, Real.cos_pi_sub]; push_cast; ring, by rw [e1, h6, e2, Real.sin_pi_sub]; push_cast; ring⟩

/-- **A robot in the inner half of the disc over the two true ends, below them, alone in its column and on its level, goes down onto the semicircle**, by less than a third of the way to the column of any
robot in sight, to no rational point; two colours in the palette. -/
theorem fiveFlagFive_down {χ : Choice} {col : Fin n → Fin 2} (hχ : Chooser χ) (hp : Function.Injective p) (hE : Ends p a b) (hl : p a 1 = p b 1) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque p i a) (sb : SeesOpaque p i b) (low : ∀ l, l ≠ a → l ≠ b → p l 1 < p a 1)
    (h : 4 * ((p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2) < radius (p a) (p b) ^ 2) (hc : ∀ l, l ≠ i → p l 0 ≠ p i 0) (hv : ∀ l, l ≠ i → p l 1 ≠ p i 1) :
    OnCirc (p a) (p b) (rule5By χ (p i) (globalView col p i)) ∧ rule5By χ (p i) (globalView col p i) 1 < p i 1 ∧
      ¬ RatPt (p a) (p b) (rule5By χ (p i) (globalView col p i)) ∧
      ∃ δ, 0 < δ ∧ (∀ l, l ≠ i → SeesOpaque p i l → δ < |p l 0 - p i 0| / 3) ∧ rule5By χ (p i) (globalView col p i) 0 = p i 0 + inward (p a) (p b) (p i) * δ := by
  have hR := radius_pos' hE.1
  obtain ⟨la, lb⟩ := fiveFlagFive_ends (col := col) hE ia ib sa sb
  have hA : p a ∈ (globalView col p i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hB : p b ∈ (globalView col p i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hD : InDisc (p a) (p b) (p i) := by unfold InDisc; nlinarith [sq_nonneg (p i 0 - midX (p a) (p b)), sq_nonneg (p i 1 - p a 1)]
  have hC : ¬ OnCirc (p a) (p b) (p i) := fun h' => by unfold OnCirc at h'; nlinarith [pow_pos hR 2]
  have x := hE.2 i ia ib
  have hne : ∃ q ∈ (globalView col p i).image Prod.fst, q 0 ≠ p i 0 := ⟨p a, hA, x.1.ne⟩
  have E : rule5By χ (p i) (globalView col p i) = downBy χ (p a) (p b) (p i) ((globalView col p i).image Prod.fst) := by
    have hT : ¬ (LeftTerm (p i) ((globalView col p i).image Prod.fst) ∨ RightTerm (p i) ((globalView col p i).image Prod.fst)) := by
      rintro (h | h)
      · rcases h _ hA with h | ⟨h, -⟩ <;> linarith [x.1]
      · rcases h _ hB with h | ⟨h, -⟩ <;> linarith [x.2]
    have hAb : ¬ (p a 1 < p i 1 ∨ ∃ q, Above (p a) (p b) ((globalView col p i).image Prod.fst) q) := by
      rintro (h | ⟨q, hq, q1, q2, h⟩)
      · linarith [low i ia ib]
      · obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hq
        exact absurd h (not_le.2 (low l (fun h => q1 (by rw [h])) fun h => q2 (by rw [h])))
    have hF : ¬ ((∃ q ∈ (globalView col p i).image Prod.fst, q 0 = p i 0 ∧ q 1 < p i 1) ∨ Flanked ((globalView col p i).image Prod.fst) (p i)) := by
      rintro (⟨q, hq, h, -⟩ | ⟨⟨q, hq, h, -⟩, -⟩)
      · obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hq; exact hc l l1 h
      · obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hq; exact hv l l1 h
    unfold rule5By
    rw [ite_eq_right hT, la, lb]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hE.1⟩), ite_eq_right (low i ia ib).ne, ite_eq_right hAb, ite_eq_right hC]
    unfold looseRule5By
    rw [ite_eq_right (not_not.2 hD), ite_eq_right fun h' => fiveFlagFive_illegal hE.1 h h'.2.2, ite_eq_right hF]
  have G := down_good5 hχ hne hE.1 hD hC
  have L := down_low hχ hne hE.1 hD hC (low i ia ib)
  rw [E]
  refine ⟨L.1, L.2, good5_avoids hp G hl hE.1 (Or.inl (low i ia ib).ne'), ?_⟩
  have h1 := horiz_pos hne
  have h2 := gap_pos hE.1 hD hC
  unfold downBy aim5
  obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 ((globalView col p i).image Prod.fst) (p i)
    (lower (p a) (p b) (p i 0 + w.1 * (inward (p a) (p b) (p i) * min (horiz (p i) ((globalView col p i).image Prod.fst) / 3) (gap (p a) (p b) (p i)))))
  generalize χ _ = w at w0 w1 ⊢
  have h3 : 0 < min (horiz (p i) ((globalView col p i).image Prod.fst) / 3) (gap (p a) (p b) (p i)) := lt_min (by linarith) h2
  refine ⟨_, mul_pos w0 h3, fun l l1 sl => ?_, ?_⟩
  · have h4 := horiz_le (z := p i) (mem_vis.2 ⟨l, l1, sl, rfl⟩ : p l ∈ (globalView col p i).image Prod.fst) (hc l l1)
    have h5 := min_le_left (horiz (p i) ((globalView col p i).image Prod.fst) / 3) (gap (p a) (p b) (p i))
    nlinarith
  · show p i 0 + _ = _
    ring

/-- **A robot between level ends on their level goes down by a short move**, with the bounds in both directions. -/
theorem fiveFlagFive_sink {m : ℕ} {χ : Choice} {col : Fin n → Fin m} (hχ : Chooser χ) (hp : Function.Injective p) (hE : Ends p a b) (hl : p a 1 = p b 1) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque p i a) (sb : SeesOpaque p i b) (hi : p i 1 = p a 1) :
    ∃ δ d, 0 < δ ∧ 0 < d ∧ (∀ l, l ≠ i → SeesOpaque p i l → p l 0 ≠ p i 0 → δ < |p l 0 - p i 0| / 3 ∧ d < |p l 0 - p i 0| / 3) ∧
      rule5By χ (p i) (globalView col p i) = !₂[p i 0 + inward (p a) (p b) (p i) * δ, p i 1 - d] := by
  obtain ⟨la, lb⟩ := fiveFlagFive_ends (col := col) hE ia ib sa sb
  have hA : p a ∈ (globalView col p i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hB : p b ∈ (globalView col p i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have x := hE.2 i ia ib
  have hne : ∃ q ∈ (globalView col p i).image Prod.fst, q 0 ≠ p i 0 := ⟨p a, hA, x.1.ne⟩
  have hz : p i ∉ (globalView col p i).image Prod.fst := fun h => by
    obtain ⟨l, l1, -, h⟩ := mem_vis.1 h; exact l1 (hp h)
  have E : rule5By χ (p i) (globalView col p i) = sinkBy χ (p a) (p b) (p i) ((globalView col p i).image Prod.fst) := by
    have hT : ¬ (LeftTerm (p i) ((globalView col p i).image Prod.fst) ∨ RightTerm (p i) ((globalView col p i).image Prod.fst)) := by
      rintro (h | h)
      · rcases h _ hA with h | ⟨h, -⟩ <;> linarith [x.1]
      · rcases h _ hB with h | ⟨h, -⟩ <;> linarith [x.2]
    unfold rule5By
    rw [ite_eq_right hT, la, lb]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨hl, hE.1⟩), ite_eq_left hi]
  have h1 := horiz_pos hne
  have h2 := near_pos (z := p i) (hne.imp fun _ h => h.1) hz
  rw [E]
  unfold sinkBy aim5
  obtain ⟨⟨w0, w1⟩, v0, v1⟩ := hχ.unit fun w => Good5 ((globalView col p i).image Prod.fst) (p i)
    !₂[p i 0 + w.1 * (inward (p a) (p b) (p i) * (horiz (p i) ((globalView col p i).image Prod.fst) / 3)),
      p i 1 - w.2 * (min (near (p i) ((globalView col p i).image Prod.fst)) (horiz (p i) ((globalView col p i).image Prod.fst)) / 3)]
  generalize χ _ = w at w0 w1 v0 v1 ⊢
  have h3 : 0 < min (near (p i) ((globalView col p i).image Prod.fst)) (horiz (p i) ((globalView col p i).image Prod.fst)) := lt_min h2 h1
  refine ⟨w.1 * (horiz (p i) ((globalView col p i).image Prod.fst) / 3),
    w.2 * (min (near (p i) ((globalView col p i).image Prod.fst)) (horiz (p i) ((globalView col p i).image Prod.fst)) / 3), by positivity, by positivity,
    fun l l1 sl l0 => ?_, P_ext ?_ ?_⟩
  · have h4 := horiz_le (z := p i) (mem_vis.2 ⟨l, l1, sl, rfl⟩ : p l ∈ (globalView col p i).image Prod.fst) l0
    have h5 := min_le_right (near (p i) ((globalView col p i).image Prod.fst)) (horiz (p i) ((globalView col p i).image Prod.fst))
    constructor <;> nlinarith
  · show _ + _ = _ + _
    ring
  · rfl

end Views

/-! ## (2) The run -/

section Example

variable {χ : Choice}

/-- Five robots: the end that moves, the other end `(-9, 0)`, the robots `u` and `h`, and `j`. -/
def fiveFlagFiveCfg (e u h : P) : Config 5 := ![e, !₂[-9, 0], u, h, !₂[-9 * Real.cos (brk 2), -9 * Real.sin (brk 2)]]

/-- The place of `h`, in front of `j` as seen from the origin. -/
def fiveFlagFiveH : P := !₂[-(Real.cos (brk 2) / Real.sin (brk 2)), -1]

/-- The ends have one colour, the three others the other one. -/
def fiveFlagFiveCol : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

theorem fiveFlagFive_five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp

theorem fiveFlagFive_num : 1 / 4 ≤ Real.cos (brk 2) ∧ Real.cos (brk 2) < 1 / 2 ∧ 4 / 5 < Real.sin (brk 2) ∧ Real.sin (brk 2) < 1 ∧
    0 < Real.cos (brk 2) / Real.sin (brk 2) ∧ Real.cos (brk 2) / Real.sin (brk 2) < 5 / 8 := by
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos (m := 2) (by norm_num)
  have sq := Real.sin_sq_add_cos_sq (brk 2)
  have h : 1 / 4 ≤ Real.cos (brk 2) := by
    have e : brk 2 = Real.pi / 2 - Real.pi / 8 := by unfold brk; norm_num
    rw [e, Real.cos_pi_div_two_sub]
    have := Real.mul_le_sin (x := Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])
    have e2 : 2 / Real.pi * (Real.pi / 8) = 1 / 4 := by field_simp; norm_num
    linarith
  have s0 : 0 < Real.sin (brk 2) := by linarith
  exact ⟨h, c1, s1, by nlinarith, div_pos c0 s0, by rw [div_lt_iff₀ s0]; linarith⟩

section Coords

variable (e u h : P)

@[simp] theorem fiveFlagFive_c0 : fiveFlagFiveCfg e u h 0 = e := rfl
@[simp] theorem fiveFlagFive_c1 : fiveFlagFiveCfg e u h 1 = !₂[-9, 0] := rfl
@[simp] theorem fiveFlagFive_c2 : fiveFlagFiveCfg e u h 2 = u := rfl
@[simp] theorem fiveFlagFive_c3 : fiveFlagFiveCfg e u h 3 = h := rfl
@[simp] theorem fiveFlagFive_c4 : fiveFlagFiveCfg e u h 4 = !₂[-9 * Real.cos (brk 2), -9 * Real.sin (brk 2)] := rfl

end Coords

theorem fiveFlagFive_step {n m : ℕ} {col : Fin n → Fin m} {p : Config n} {i : Fin n} {τ : Set (Fin n)} (hi : i ∈ τ) :
    step5 χ n m col τ (fun _ => 1) p i = rule5By χ (p i) (globalView col p i) := by
  have : step5 χ n m col τ (fun _ => 1) p i = Program.flip 1 (rule5By χ (fl 1 p i) (globalView col (fl 1 p) i)) := by
    rw [← dest5 (Or.inl rfl)]; exact ite_eq_left hi
  rw [this, fl_one, Distinct.flip_id]

variable {e u h : P}

theorem fiveFlagFive_step0 : step5 χ 5 2 fiveFlagFiveCol {0} (fun _ => 1) (fiveFlagFiveCfg e u h) =
    fiveFlagFiveCfg (rule5By χ e (globalView fiveFlagFiveCol (fiveFlagFiveCfg e u h) 0)) u h := by
  funext i
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
  · exact fiveFlagFive_step (by simp)
  all_goals exact ite_eq_right (by simp)

theorem fiveFlagFive_step2 : step5 χ 5 2 fiveFlagFiveCol {2} (fun _ => 1) (fiveFlagFiveCfg e u h) =
    fiveFlagFiveCfg e (rule5By χ u (globalView fiveFlagFiveCol (fiveFlagFiveCfg e u h) 2)) h := by
  funext i
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
  on_goal 3 => exact fiveFlagFive_step (by simp)
  all_goals exact ite_eq_right (by simp)

theorem fiveFlagFive_step3 : step5 χ 5 2 fiveFlagFiveCol {3} (fun _ => 1) (fiveFlagFiveCfg e u h) =
    fiveFlagFiveCfg e u (rule5By χ h (globalView fiveFlagFiveCol (fiveFlagFiveCfg e u h) 3)) := by
  funext i
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
  on_goal 4 => exact fiveFlagFive_step (by simp)
  all_goals exact ite_eq_right (by simp)

/-- The ends of the five robots. -/
theorem fiveFlagFive_cfg_ends (he : -2 < e 0) (hu : -9 < u 0 ∧ u 0 < e 0) (hh : -9 < h 0 ∧ h 0 < e 0) : Ends (fiveFlagFiveCfg e u h) 1 0 := by
  obtain ⟨c0, c1, -⟩ := fiveFlagFive_num
  refine ⟨by simp; linarith, fun i i1 i0 => ?_⟩
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl i0
  · exact absurd rfl i1
  · simpa using hu
  · simpa using hh
  · simp; first | linarith | (constructor <;> linarith)

theorem fiveFlagFive_mid : midX (!₂[-9, 0] : P) !₂[9, 0] = 0 ∧ radius (!₂[-9, 0] : P) !₂[9, 0] = 9 := by
  constructor
  · unfold midX; simp
  · unfold radius; simp; norm_num

/-- The start. -/
def fiveFlagFiveStart : Config 5 := fiveFlagFiveCfg !₂[0, 0] !₂[-2, 0] fiveFlagFiveH

theorem fiveFlagFive_h : fiveFlagFiveH 0 = -(Real.cos (brk 2) / Real.sin (brk 2)) ∧ fiveFlagFiveH 1 = -1 := by simp [fiveFlagFiveH]

theorem fiveFlagFive_inj : Function.Injective fiveFlagFiveStart := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  intro i j h
  have g0 := congrArg (fun q : P => q 0) h
  have g1 := congrArg (fun q : P => q 1) h
  unfold fiveFlagFiveStart at g0 g1
  rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl <;> rcases fiveFlagFive_five j with rfl | rfl | rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; simp [h0, h1] at g0 g1; done)
    | (exfalso; simp [h0, h1] at g0 g1; linarith)

/-- **The left out robots**: the end at the origin does not see the other end, behind `u`, nor `j`, behind `h`. -/
theorem fiveFlagFive_hidden : ¬ SeesOpaque fiveFlagFiveStart 0 1 ∧ ¬ SeesOpaque fiveFlagFiveStart 0 4 := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have s0 : Real.sin (brk 2) ≠ 0 := by linarith
  constructor
  · intro h
    refine h 2 (by decide) (by decide) ⟨7 / 9, 2 / 9, by norm_num, by norm_num, by norm_num, P_ext ?_ ?_⟩ <;>
      simp only [fiveFlagFiveStart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_c2] <;> simp
  · intro h
    have t1 : (9 * Real.sin (brk 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine h 3 (by decide) (by decide) ⟨1 - (9 * Real.sin (brk 2))⁻¹, (9 * Real.sin (brk 2))⁻¹, by linarith, by positivity, by ring, P_ext ?_ ?_⟩ <;>
      simp only [fiveFlagFiveStart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fiveFlagFive_c0, fiveFlagFive_c4, fiveFlagFive_c3, h0, h1] <;> simp <;> field_simp

theorem fiveFlagFive_low {S : Finset P} {f : P → ℝ} {x : P} (hx : x ∈ S) (h : ∀ y ∈ S, f x ≤ f y) : lowOf S f = f x := by
  refine le_antisymm (Distinct.lowOf_le hx f) ?_
  obtain ⟨q, hq, e⟩ := lowOf_mem ⟨x, hx⟩ f
  rw [← e]; exact h q hq

theorem fiveFlagFive_high {S : Finset P} {f : P → ℝ} {x : P} (hx : x ∈ S) (h : ∀ y ∈ S, f y ≤ f x) : highOf S f = f x := by
  unfold highOf
  rw [fiveFlagFive_low (f := fun q => -f q) hx fun y hy => neg_le_neg (h y hy), neg_neg]

/-- **Round 0**: the end at the origin sees `u` on its level and `h` outside the disc, and goes out to `(9, 0)`. -/
theorem fiveFlagFive_round0 : rule5By χ (fiveFlagFiveStart 0) (globalView fiveFlagFiveCol fiveFlagFiveStart 0) = !₂[9, 0] := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have v2 : SeesOpaque fiveFlagFiveStart 0 2 := fiveFlagFive_sees fun l l1 l2 => by
    unfold fiveFlagFiveStart
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l1
    · right; left; simp; norm_num
    · exact absurd rfl l2
    · left; simp [h1]
    · left; simp; linarith
  have v3 : SeesOpaque fiveFlagFiveStart 0 3 := fiveFlagFive_sees fun l l1 l2 => by
    unfold fiveFlagFiveStart
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l1
    · right; left; simp [h0]; linarith
    · right; left; simp [h0]; linarith
    · exact absurd rfl l2
    · right; left; simp [h0]; first | linarith | (constructor <;> linarith)
  have hS : (globalView fiveFlagFiveCol fiveFlagFiveStart 0).image Prod.fst = {(!₂[-2, 0] : P), fiveFlagFiveH} := by
    ext y
    rw [mem_vis, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨l, l1, sl, rfl⟩
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl l1
      · exact absurd sl fiveFlagFive_hidden.1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd sl fiveFlagFive_hidden.2
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, v2, rfl⟩
      · exact ⟨3, by decide, v3, rfl⟩
  have hz : fiveFlagFiveStart 0 = !₂[0, 0] := rfl
  have mU : (!₂[-2, 0] : P) ∈ ({(!₂[-2, 0] : P), fiveFlagFiveH} : Finset P) := by simp
  have mH : fiveFlagFiveH ∈ ({(!₂[-2, 0] : P), fiveFlagFiveH} : Finset P) := by simp
  have all : ∀ q ∈ ({(!₂[-2, 0] : P), fiveFlagFiveH} : Finset P), -2 ≤ q 0 ∧ q 0 < 0 ∧ -1 ≤ q 1 ∧ q 1 ≤ 0 := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · simp
    · rw [Finset.mem_singleton.1 hq, h0, h1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hL : ¬ LeftTerm (!₂[0, 0] : P) {(!₂[-2, 0] : P), fiveFlagFiveH} := fun h => by
    rcases h _ mU with h | ⟨h, -⟩ <;> (simp at h; try linarith)
  have hRt : RightTerm (!₂[0, 0] : P) {(!₂[-2, 0] : P), fiveFlagFiveH} := fun q hq => Or.inl (by simpa using (all q hq).2.1)
  have hE : leftEnd ({(!₂[-2, 0] : P), fiveFlagFiveH} : Finset P) = !₂[-2, 0] := Distinct.leftEnd_eq mU fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Or.inr ⟨rfl, le_rfl⟩
    · rw [Finset.mem_singleton.1 hq, h0]; left; simp; linarith
  have hW : Wide5 (!₂[-2, 0] : P) !₂[0, 0] {(!₂[-2, 0] : P), fiveFlagFiveH} := by
    refine ⟨by simp, _, mH, by rw [h1]; simp, fun h => ?_⟩
    unfold InDisc midX radius at h
    rw [h0, h1] at h
    simp at h
    nlinarith
  have hA : ∀ q ∈ insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P), -2 ≤ q 0 ∧ q 0 ≤ 0 ∧ -1 ≤ q 1 ∧ q 1 ≤ 0 := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · simp
    · obtain ⟨a1, a2, a3, a4⟩ := all q hq; exact ⟨a1, a2.le, a3, a4⟩
  have m0 : (!₂[0, 0] : P) ∈ insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P) := Finset.mem_insert_self _ _
  have e1 : highOf (insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P)) (fun q => q 0) = 0 := by
    rw [fiveFlagFive_high m0 fun y hy => by simpa using (hA y hy).2.1]; simp
  have e2 : highOf (insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P)) (fun q => q 1) = 0 := by
    rw [fiveFlagFive_high m0 fun y hy => by simpa using (hA y hy).2.2.2]; simp
  have e3 : lowOf (insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P)) (fun q => q 0) = -2 := by
    rw [fiveFlagFive_low (Finset.mem_insert_of_mem mU) fun y hy => by simpa using (hA y hy).1]; simp
  have e4 : lowOf (insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P)) (fun q => q 1) = -1 := by
    rw [fiveFlagFive_low (Finset.mem_insert_of_mem mH) fun y hy => by rw [h1]; exact (hA y hy).2.2.1, h1]
  have e5 : (insert (!₂[0, 0] : P) ({!₂[-2, 0], fiveFlagFiveH} : Finset P)).card = 3 := by
    refine Finset.card_eq_three.2 ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
    · have := congrArg (fun q : P => q 0) h; simp at this
    · have := congrArg (fun q : P => q 1) h; simp [h1] at this
    · have := congrArg (fun q : P => q 1) h; simp [h1] at this
  unfold rule5By
  rw [hS, hz, ite_eq_left (Or.inr hRt)]
  unfold endRule5
  rw [ite_eq_left ⟨fun q hq => by simpa using (all q hq).2.1.ne, fun q hq => by simpa using (all q hq).2.2.2⟩, ite_eq_right hL, hE, ite_eq_left hW]
  unfold farR span
  rw [e1, e2, e3, e4, e5]
  norm_num

/-- **Round 1**: `u` goes down by a short move. -/
theorem fiveFlagFive_round1 (hχ : Chooser χ) (hp : Function.Injective (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH)) :
    ∃ x y : ℝ, -2 < x ∧ x < -(Real.cos (brk 2) / Real.sin (brk 2)) ∧ -(2 / 3) < y ∧ y < 0 ∧
      rule5By χ !₂[-2, 0] (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH) 2) = !₂[x, y] := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hE : Ends (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH) 1 0 := fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; norm_num) (by rw [h0]; simp; first | linarith | (constructor <;> linarith))
  have v1 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH) 2 1 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp; norm_num
    · exact absurd rfl l2
    · exact absurd rfl l1
    · left; simp [h1]
    · left; simp; linarith
  have v0 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH) 2 0 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l2
    · right; left; simp; norm_num
    · exact absurd rfl l1
    · left; simp [h1]
    · left; simp; linarith
  have v3 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH) 2 3 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp [h0]; first | linarith | (constructor <;> linarith)
    · right; left; simp [h0]; first | linarith | (constructor <;> linarith)
    · exact absurd rfl l1
    · exact absurd rfl l2
    · right; right; right; simp [h1]; linarith
  obtain ⟨δ, d, d0, d1, d2, d3⟩ := fiveFlagFive_sink (col := fiveFlagFiveCol) hχ hp hE (by simp) (i := 2) (by decide) (by decide) v1 v0 (by simp)
  obtain ⟨d4, d5⟩ := d2 3 (by decide) v3 (by simp [h0]; linarith)
  have hI : inward (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH 1) (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH 0)
      (fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH 2) = 1 := by
    unfold inward; rw [fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_mid.1]; exact ite_eq_right (by simp)
  rw [hI] at d3
  have hab : |fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH 3 0 - fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH 2 0| = 2 - Real.cos (brk 2) / Real.sin (brk 2) := by
    rw [fiveFlagFive_c3, fiveFlagFive_c2, h0, abs_of_pos] <;> simp <;> linarith
  rw [hab] at d4 d5
  refine ⟨-2 + δ, -d, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [fiveFlagFive_c2] at d3
  rw [d3]
  exact P_ext (by simp) (by simp)

variable {x y : ℝ} {v : P}

/-- **Round 2**: `u` goes down onto the semicircle, to no rational point, and stays between `j` and `h`. -/
theorem fiveFlagFive_round2 (hχ : Chooser χ) (hp : Function.Injective (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH)) (x0 : -2 < x)
    (x1 : x < -(Real.cos (brk 2) / Real.sin (brk 2))) (y0 : -(2 / 3) < y) (y1 : y < 0) {w : P}
    (hw : rule5By χ !₂[x, y] (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 2) = w) :
    OnCirc !₂[-9, 0] !₂[9, 0] w ∧ w 1 < 0 ∧ ¬ RatPt !₂[-9, 0] !₂[9, 0] w ∧ -2 < w 0 ∧ w 0 < -(Real.cos (brk 2) / Real.sin (brk 2)) := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hE : Ends (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 1 0 := fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; first | linarith | (constructor <;> linarith))
    (by rw [h0]; simp; first | linarith | (constructor <;> linarith))
  have v1 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 2 1 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp; linarith
    · exact absurd rfl l2
    · exact absurd rfl l1
    · left; simp [h1]; linarith
    · left; simp; first | linarith | (constructor <;> linarith)
  have v0 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 2 0 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l2
    · right; left; simp; linarith
    · exact absurd rfl l1
    · left; simp [h1]; linarith
    · left; simp; first | linarith | (constructor <;> linarith)
  have v3 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 2 3 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp [h0]; first | linarith | (constructor <;> linarith)
    · right; left; simp [h0]; first | linarith | (constructor <;> linarith)
    · exact absurd rfl l1
    · exact absurd rfl l2
    · right; right; right; simp [h1]; first | linarith | (constructor <;> linarith)
  obtain ⟨g1, g2, g3, δ, g4, g5, g6⟩ := fiveFlagFive_down (col := fiveFlagFiveCol) hχ hp hE (by simp) (i := 2) (by decide) (by decide) v1 v0
    (fun l l1 l0 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl l0
      · exact absurd rfl l1
      · simpa using y1
      · simp [h1]
      · simp; linarith)
    (by rw [fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_c2, fiveFlagFive_mid.1, fiveFlagFive_mid.2]; simp; nlinarith)
    (fun l l1 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · simp; intro h; linarith
      · simp; intro h; linarith
      · exact absurd rfl l1
      · simp [h0]; intro h; linarith
      · simp; intro h; linarith)
    (fun l l1 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · simp; intro h; linarith
      · simp; intro h; linarith
      · exact absurd rfl l1
      · simp [h1]; intro h; linarith
      · simp; intro h; linarith)
  have g5 := g5 3 (by decide) v3
  have hI : inward (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH 1) (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH 0)
      (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH 2) = 1 := by
    unfold inward; rw [fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_mid.1]; exact ite_eq_right (by simp; linarith)
  have hab : |fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH 3 0 - fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH 2 0| = -(Real.cos (brk 2) / Real.sin (brk 2)) - x := by
    rw [fiveFlagFive_c3, fiveFlagFive_c2, h0, abs_of_pos] <;> (simp; try linarith)
  rw [hab] at g5
  rw [hI] at g6
  rw [fiveFlagFive_c0, fiveFlagFive_c1] at g1 g3
  rw [fiveFlagFive_c2, hw] at g1 g2 g3 g6
  have e0 : (!₂[x, y] : P) 0 = x := by simp
  have e1 : (!₂[x, y] : P) 1 = y := by simp
  rw [e0] at g6
  rw [e1] at g2
  exact ⟨g1, by linarith, g3, by linarith, by linarith⟩

/-- **Round 3**: `h` goes down onto the semicircle. -/
theorem fiveFlagFive_round3 (hχ : Chooser χ) (hp : Function.Injective (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH)) (hv : OnCirc !₂[-9, 0] !₂[9, 0] v)
    (v2 : v 1 < 0) (x0 : -2 < v 0) (x1 : v 0 < -(Real.cos (brk 2) / Real.sin (brk 2))) {w : P}
    (hw : rule5By χ fiveFlagFiveH (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3) = w) :
    SeesOpaque (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3 1 ∧ SeesOpaque (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3 0 ∧ OnCirc !₂[-9, 0] !₂[9, 0] w ∧ w 1 < 0 := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hv' : v 0 ^ 2 + v 1 ^ 2 = 81 := by
    unfold OnCirc at hv; rw [fiveFlagFive_mid.1, fiveFlagFive_mid.2] at hv; simp at hv; linarith
  have v3 : v 1 < -2 := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hE : Ends (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 1 0 := fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; first | linarith | (constructor <;> linarith))
    (by rw [h0]; simp; first | linarith | (constructor <;> linarith))
  have s1' : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3 1 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp [h0]; linarith
    · exact absurd rfl l2
    · left; simp [h1]; first | linarith | (constructor <;> linarith)
    · exact absurd rfl l1
    · left; simp [h1]; first | linarith | (constructor <;> linarith)
  have s0' : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3 0 := fiveFlagFive_sees fun l l1 l2 => by
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l2
    · right; left; simp [h0]; linarith
    · left; simp [h1]; first | linarith | (constructor <;> linarith)
    · exact absurd rfl l1
    · left; simp [h1]; first | linarith | (constructor <;> linarith)
  obtain ⟨g1, g2, -⟩ := fiveFlagFive_down (col := fiveFlagFiveCol) hχ hp hE (by simp) (i := 3) (by decide) (by decide) s1' s0'
    (fun l l1 l0 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl l0
      · exact absurd rfl l1
      · simpa using v2
      · simp [h1]
      · simp; linarith)
    (by rw [fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_c3, fiveFlagFive_mid.1, fiveFlagFive_mid.2, h0, h1]; simp; nlinarith)
    (fun l l1 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · simp [h0]; intro h; linarith
      · simp [h0]; intro h; linarith
      · simp only [fiveFlagFive_c2, fiveFlagFive_c3, h0]; exact x1.ne
      · exact absurd rfl l1
      · simp [h0]; intro h; linarith)
    (fun l l1 => by
      rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
      · simp [h1]
      · simp [h1]
      · simp only [fiveFlagFive_c2, fiveFlagFive_c3, h1]; intro h; linarith
      · exact absurd rfl l1
      · simp [h1]; intro h; linarith)
  rw [fiveFlagFive_c0, fiveFlagFive_c1] at g1
  rw [fiveFlagFive_c3, hw] at g1 g2
  rw [h1] at g2
  exact ⟨s1', s0', g1, by linarith⟩

/-- The robots of the rounds: `e`, then `u` twice, then `h`, then all. -/
def fiveFlagFiveSched : RoundSchedule (Fin 5) := fun t => match t with
  | 0 => {0}
  | 1 => {2}
  | 2 => {2}
  | 3 => {3}
  | _ => Set.univ

theorem fiveFlagFive_sched : IsSSync fiveFlagFiveSched := by
  refine ⟨fun t => ?_, fun a t => ⟨t + 4, by omega, trivial⟩⟩
  match t with
  | 0 => exact ⟨0, rfl⟩
  | 1 => exact ⟨2, rfl⟩
  | 2 => exact ⟨2, rfl⟩
  | 3 => exact ⟨3, rfl⟩
  | _ + 4 => exact ⟨0, trivial⟩

theorem fiveFlagFive_start_ends : Ends fiveFlagFiveStart 1 0 := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  exact fiveFlagFive_cfg_ends (by simp) (by simp; norm_num) (by rw [fiveFlagFive_h.1]; simp; first | linarith | (constructor <;> linarith))

/-- **The start has the flag of Lemma 3**: ends of one colour, and nobody on a heir place. -/
theorem fiveFlagFive_start_flag : SameExt3 fiveFlagFiveCol fiveFlagFiveStart := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hE := fiveFlagFive_start_ends
  refine ⟨⟨1, 0, hE.1, rfl, hE.2⟩, fun a b hab _ e e' he hl j j1 j2 s _ h => ?_⟩
  obtain ⟨rfl, rfl⟩ := ends_unique hE hab
  have ee : e ≠ e' := by rcases he with ⟨rfl, h9⟩ | ⟨rfl, h9⟩; exacts [h9.symm, h9]
  have z0 : fiveFlagFiveStart 0 0 = 0 ∧ fiveFlagFiveStart 0 1 = 0 := by simp [fiveFlagFiveStart]
  have z1 : fiveFlagFiveStart 1 0 = -9 ∧ fiveFlagFiveStart 1 1 = 0 := by simp [fiveFlagFiveStart]
  have z2 : fiveFlagFiveStart 2 0 = -2 ∧ fiveFlagFiveStart 2 1 = 0 := by simp [fiveFlagFiveStart]
  have z3 : fiveFlagFiveStart 3 1 = -1 := by simp [fiveFlagFiveStart, h1]
  have z4 : fiveFlagFiveStart 4 1 = -9 * Real.sin (brk 2) := by simp [fiveFlagFiveStart]
  have h2 := congrArg Prod.snd h
  simp only [unitOf, Program.unit, polar, one_mul] at h2
  -- the three possible widths
  have key : ∀ r : ℝ, (r = 9 / 2 ∨ r = 1 ∨ r = 7 / 2) → radius (fiveFlagFiveStart e) (fiveFlagFiveStart e') = r → fiveFlagFiveStart e 1 = 0 → False := by
    intro r hr h3 h4
    have r0 : 0 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    rw [h3, h4, sub_zero, div_eq_iff r0.ne'] at h2
    rcases fiveFlagFive_five j with rfl | rfl | rfl | rfl | rfl
    · rw [z0.2] at h2; nlinarith
    · rw [z1.2] at h2; nlinarith
    · rw [z2.2] at h2; nlinarith
    · rw [z3] at h2; rcases hr with rfl | rfl | rfl <;> linarith
    · rw [z4] at h2; rcases hr with rfl | rfl | rfl <;> linarith
  rcases fiveFlagFive_five e with rfl | rfl | rfl | rfl | rfl <;> rcases fiveFlagFive_five e' with rfl | rfl | rfl | rfl | rfl <;> first
    | exact ee rfl
    | (exfalso; rw [z3] at hl; first | (rw [z0.2] at hl; linarith) | (rw [z1.2] at hl; linarith) | (rw [z2.2] at hl; linarith) | (rw [z4] at hl; linarith))
    | (exfalso; rw [z4] at hl; first | (rw [z0.2] at hl; linarith) | (rw [z1.2] at hl; linarith) | (rw [z2.2] at hl; linarith))
    | exact key (9 / 2) (Or.inl rfl) (by unfold radius; rw [z0.1, z1.1]; norm_num) (by exact z0.2)
    | exact key 1 (Or.inr (Or.inl rfl)) (by unfold radius; rw [z0.1, z2.1]; norm_num) (by exact z0.2)
    | exact key (7 / 2) (Or.inr (Or.inr rfl)) (by unfold radius; rw [z1.1, z2.1]; norm_num) (by exact z1.2)

/-- With `j` on its place and the ends at `(-9, 0)` and `(9, 0)`, `j` is on the heir place of the left end. -/
theorem fiveFlagFive_cfg_heir (u h : P) : FivePairRoundsHeir 2 (-1) (fiveFlagFiveCfg !₂[9, 0] u h) 1 0 4 := by
  unfold FivePairRoundsHeir fiveFarWidth
  constructor
  · simp
  · simp

/-- No goal of Lemma 3 while `u` is on the level of the ends. -/
theorem fiveFlagFive_top {q : Config 5} (hE : Ends q 1 0) (h : q 2 1 = q 1 1) : ¬ Goal3 5 2 fiveFlagFiveCol q := by
  rintro (⟨a, b, H, -⟩ | ⟨-, a, b, H, -⟩) <;>
  · obtain ⟨rfl, rfl⟩ := ends_unique hE (diam_ends H)
    exact absurd h (H.below 2 (by decide) (by decide)).1.ne

/-- No goal of Lemma 3 while `h` is on its first place. -/
theorem fiveFlagFive_small {u : P} (hE : Ends (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH) 1 0) (s1 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH) 3 1)
    (s0 : SeesOpaque (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH) 3 0) : ¬ Goal3 5 2 fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH) := by
  obtain ⟨-, -, -, -, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hsm : 4 * ((fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 3 0 - midX (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 1) (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 0)) ^ 2 +
      (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 3 1 - fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 1 1) ^ 2) <
      radius (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 1) (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 0) ^ 2 := by
    rw [fiveFlagFive_c0, fiveFlagFive_c1, fiveFlagFive_c3, fiveFlagFive_mid.1, fiveFlagFive_mid.2, h0, h1]; simp; nlinarith
  rintro (⟨a, b, H, hC⟩ | ⟨-, hL⟩)
  · obtain ⟨rfl, rfl⟩ := ends_unique hE (diam_ends H)
    have h := (unit_onC hE.1).1 (hC 3)
    unfold OnCirc at h
    nlinarith [sq_nonneg (radius (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 1) (fiveFlagFiveCfg !₂[9, 0] u fiveFlagFiveH 0))]
  · exact fiveFlagFive_notLast hE (by decide) (by decide) s1 s0 hsm hL

/-- After round 1 `h` sees both ends. -/
theorem fiveFlagFive_open (x0 : -2 < x) (x1 : x < -(Real.cos (brk 2) / Real.sin (brk 2))) (y0 : -(2 / 3) < y) :
    SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 3 1 ∧ SeesOpaque (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 3 0 := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  constructor
  · refine StageInside.sees_symm (Distinct.sees_of fun l l1 l2 b b0 b1 e0 e1 => ?_)
    rw [fiveFlagFive_c1, fiveFlagFive_c3, h0] at e0
    rw [fiveFlagFive_c1, fiveFlagFive_c3, h1] at e1
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · simp at e1; linarith
    · exact absurd rfl l1
    · simp at e0 e1
      nlinarith [mul_pos b0 k0]
    · exact absurd rfl l2
    · simp at e1; linarith
  · refine StageInside.sees_symm (fiveFlagFive_sees fun l l1 l2 => ?_)
    rcases fiveFlagFive_five l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl l1
    · right; left; simp [h0]; linarith
    · right; left; simp [h0]; first | linarith | (constructor <;> linarith)
    · exact absurd rfl l2
    · right; right; right; simp [h1]; linarith

/-- **The first full semicircle**: with `u` and `h` on the semicircle, `u` at no rational point, there is a heir, it is not the end phase, and the left end goes inside when it is active. -/
theorem fiveFlagFive_final (χ : Choice) {w : P} (hp : Function.Injective (fiveFlagFiveCfg !₂[9, 0] v w)) (vC : OnCirc !₂[-9, 0] !₂[9, 0] v) (v1 : v 1 < 0) (vN : ¬ RatPt !₂[-9, 0] !₂[9, 0] v)
    (wC : OnCirc !₂[-9, 0] !₂[9, 0] w) (w1 : w 1 < 0) :
    Ends (fiveFlagFiveCfg !₂[9, 0] v w) 1 0 ∧ Circle (fiveFlagFiveCfg !₂[9, 0] v w) ∧ ¬ NoHeir3 2 (fiveFlagFiveCfg !₂[9, 0] v w) ∧
      ¬ Last3 fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] v w) ∧
      fiveFlagFiveCfg !₂[9, 0] v w 1 0 < rule5By χ (fiveFlagFiveCfg !₂[9, 0] v w 1) (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] v w) 1) 0 := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  have cols : ∀ {w : P}, OnCirc !₂[-9, 0] !₂[9, 0] w → w 1 < 0 → -9 < w 0 ∧ w 0 < 9 := fun {w} wC w1 => by
    have hw' : w 0 ^ 2 + w 1 ^ 2 = 81 := by
      unfold OnCirc at wC; rw [fiveFlagFive_mid.1, fiveFlagFive_mid.2] at wC; simp at wC; linarith
    constructor <;> nlinarith [mul_pos_of_neg_of_neg w1 w1]
  have E4 : Ends (fiveFlagFiveCfg !₂[9, 0] v w) 1 0 := fiveFlagFive_cfg_ends (by simp; norm_num) (by simpa using cols vC v1) (by simpa using cols wC w1)
  have jC : OnCirc !₂[-9, 0] !₂[9, 0] !₂[-9 * Real.cos (brk 2), -9 * Real.sin (brk 2)] := by
    unfold OnCirc; rw [fiveFlagFive_mid.1, fiveFlagFive_mid.2]; simp
    linear_combination 81 * Real.sin_sq_add_cos_sq (brk 2)
  have on : ∀ i, i ≠ 1 → i ≠ 0 → fiveFlagFiveCfg !₂[9, 0] v w i 1 < fiveFlagFiveCfg !₂[9, 0] v w 1 1 ∧
      OnCirc (fiveFlagFiveCfg !₂[9, 0] v w 1) (fiveFlagFiveCfg !₂[9, 0] v w 0) (fiveFlagFiveCfg !₂[9, 0] v w i) := fun i i1 i0 => by
    have e : (!₂[-9, 0] : P) 1 = 0 := by simp
    rw [fiveFlagFive_c0, fiveFlagFive_c1, e]
    rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl i0
    · exact absurd rfl i1
    · exact ⟨v1, vC⟩
    · exact ⟨w1, wC⟩
    · exact ⟨by simp; linarith, jC⟩
  have D : Diam (fiveFlagFiveCfg !₂[9, 0] v w) 1 0 := ⟨by simp, E4.1, fun i i1 i0 => ⟨(on i i1 i0).1, le_of_eq (on i i1 i0).2⟩⟩
  have C : Circle (fiveFlagFiveCfg !₂[9, 0] v w) := ⟨1, 0, D, fun i => (unit_onC E4.1).2 (by
    by_cases i1 : i = 1
    · rw [i1, fiveFlagFive_c0, fiveFlagFive_c1]; unfold OnCirc; rw [fiveFlagFive_mid.1, fiveFlagFive_mid.2]; simp
    by_cases i0 : i = 0
    · rw [i0, fiveFlagFive_c0, fiveFlagFive_c1]; unfold OnCirc; rw [fiveFlagFive_mid.1, fiveFlagFive_mid.2]; simp
    exact (on i i1 i0).2)⟩
  have see : ∀ i j, i ≠ j → SeesOpaque (fiveFlagFiveCfg !₂[9, 0] v w) i j := fun i j h => C.sees hp h
  have J4 := fiveFlagFive_cfg_heir v w
  have O4 := fiveFourAfter_ends E4
  refine ⟨E4, C, fun hN => ?_, ?_, ?_⟩
  · obtain ⟨-, K⟩ := fiveFourAfter_clear ⟨1, 0, E4, D.level⟩ hN
    exact K.2 (-1) 1 0 (Or.inr rfl) O4.2 (by rw [neg_neg]; exact O4.1) D.level.symm 4 (by decide) (by decide) J4
  · exact fiveFlagFive_notRat (i := 4) (k := 2) E4 (by decide) (by decide) (see 4 1 (by decide)) (see 4 0 (by decide)) (by decide) (see 4 2 (by decide))
      (on 2 (by decide) (by decide)).2 (on 2 (by decide) (by decide)).1 vN
  · exact fiveNextPair_goes (col := fiveFlagFiveCol) (m := 2) (q := fiveFlagFiveCfg !₂[9, 0] v w) χ (a := 1) (b := 0) (j := 4) D.level
      (fun l hl => by
        by_cases l0 : l = 0
        · rw [l0]; exact E4.1
        · exact (E4.2 l hl l0).1)
      (fun l hl => by
        by_cases l1 : l = 1
        · rw [l1]; exact E4.1
        · exact (E4.2 l l1 hl).2)
      (by decide) (see 1 0 (by decide)) (fun l l1 l0 _ => on l l1 l0) (by decide) (see 1 4 (by decide))
      ((fiveFourAfter_place E4.1 D.level).2.2 J4) ⟨0, 2, by decide, by decide, see 1 0 (by decide), see 1 2 (by decide), by decide⟩

/-- **(2) The run**, for every `Chooser χ`: five robots, two colours, idle start with level ends, ends of one colour and nobody on a heir place; the first full semicircle is that of round `4`, no round before is
in `Goal3`, and on it a robot is on a heir place.  In round `0` no end goes inside, but a heir comes; in round `4` the left end goes inside. -/
theorem fiveFlagFive_run (hχ : Chooser χ) : ∃ (col : Fin 5 → Fin 2) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c ∧ TwoColours col ∧
    Level (c 0) ∧ SameExt3 col (c 0) ∧ FiveFourAfterClear 2 (c 0) ∧ ¬ Departure (c 0) (c 1) ∧ ¬ FiveFourAfterClear 2 (c 1) ∧
      (∀ r, r < 4 → ¬ Goal3 5 2 col (c r)) ∧ Circle (c 4) ∧ SameExt col (c 4) ∧ ¬ NoHeir3 2 (c 4) ∧ ¬ Last3 col (c 4) ∧ Departure (c 4) (c 5) := by
  obtain ⟨c0, c1, s1, s2, k0, k1⟩ := fiveFlagFive_num
  obtain ⟨h0, h1⟩ := fiveFlagFive_h
  have hs : ∀ i : Fin 5, (fun _ => 1 : Fin 5 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 5 → ℝ) i = -1 := fun _ => Or.inl rfl
  have tw : Twice fiveFlagFiveCol := by
    intro i
    rcases fiveFlagFive_five i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hr := fiveNextPair_isRun (col := fiveFlagFiveCol) hχ tw fiveFlagFive_sched (s := fun _ _ => 1) (fun _ => hs) fiveFlagFive_inj
  have r0 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 0 = fiveFlagFiveStart := rfl
  have r1 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 1 =
    step5 χ 5 2 fiveFlagFiveCol {0} (fun _ => 1) (fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 0) := rfl
  have r2 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 2 =
    step5 χ 5 2 fiveFlagFiveCol {2} (fun _ => 1) (fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 1) := rfl
  have r3 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 3 =
    step5 χ 5 2 fiveFlagFiveCol {2} (fun _ => 1) (fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 2) := rfl
  have r4 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 4 =
    step5 χ 5 2 fiveFlagFiveCol {3} (fun _ => 1) (fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 3) := rfl
  have r5 : fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 5 =
    step5 χ 5 2 fiveFlagFiveCol Set.univ (fun _ => 1) (fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart 4) := rfl
  refine ⟨fiveFlagFiveCol, fiveFlagFiveSched, _, hr, ⟨0, 2, by decide⟩, ?_⟩
  generalize fiveNextPairRun χ fiveFlagFiveCol fiveFlagFiveSched (fun _ _ => 1) fiveFlagFiveStart = c at hr r0 r1 r2 r3 r4 r5
  -- the rounds
  have hL : Level (c 0) := by rw [r0]; exact ⟨1, 0, fiveFlagFive_start_ends, by simp [fiveFlagFiveStart]⟩
  have hF : SameExt3 fiveFlagFiveCol (c 0) := by rw [r0]; exact fiveFlagFive_start_flag
  obtain ⟨-, hK⟩ := fiveFourAfter_clear hL hF.2
  have nd : ¬ Departure (c 0) (c 1) := by rw [r1]; exact fiveFlagFive_flag hχ (hr.inj 0) hs hL hF.2
  have q1 : c 1 = fiveFlagFiveCfg !₂[9, 0] !₂[-2, 0] fiveFlagFiveH := by
    rw [r1, r0]; unfold fiveFlagFiveStart; rw [fiveFlagFive_step0]
    exact congrArg (fun z => fiveFlagFiveCfg z !₂[-2, 0] fiveFlagFiveH) (fiveFlagFive_round0 (χ := χ))
  obtain ⟨x, y, x0, x1, y0, y1, hu⟩ := fiveFlagFive_round1 hχ (by rw [← q1]; exact hr.inj 1)
  have q2 : c 2 = fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH := by rw [r2, q1, fiveFlagFive_step2, hu]
  obtain ⟨v, hv⟩ : ∃ v, rule5By χ !₂[x, y] (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] !₂[x, y] fiveFlagFiveH) 2) = v := ⟨_, rfl⟩
  obtain ⟨vC, v1, vN, v2, v3⟩ := fiveFlagFive_round2 hχ (by rw [← q2]; exact hr.inj 2) x0 x1 y0 y1 hv
  have q3 : c 3 = fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH := by rw [r3, q2, fiveFlagFive_step2, hv]
  obtain ⟨w, hw⟩ : ∃ w, rule5By χ fiveFlagFiveH (globalView fiveFlagFiveCol (fiveFlagFiveCfg !₂[9, 0] v fiveFlagFiveH) 3) = w := ⟨_, rfl⟩
  obtain ⟨o1, o0, wC, w1⟩ := fiveFlagFive_round3 hχ (by rw [← q3]; exact hr.inj 3) vC v1 v2 v3 hw
  have q4 : c 4 = fiveFlagFiveCfg !₂[9, 0] v w := by rw [r4, q3, fiveFlagFive_step3, hw]
  -- the ends
  have hh : -9 < fiveFlagFiveH 0 ∧ fiveFlagFiveH 0 < (!₂[9, 0] : P) 0 := by rw [h0]; simp; first | linarith | (constructor <;> linarith)
  have E1 : Ends (c 1) 1 0 := by rw [q1]; exact fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; norm_num) hh
  have E2 : Ends (c 2) 1 0 := by rw [q2]; exact fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; first | linarith | (constructor <;> linarith)) hh
  have E3 : Ends (c 3) 1 0 := by rw [q3]; exact fiveFlagFive_cfg_ends (by simp; norm_num) (by simp; first | linarith | (constructor <;> linarith)) hh
  obtain ⟨E4, C, H4, L4, G4⟩ := fiveFlagFive_final χ (by rw [← q4]; exact hr.inj 4) vC v1 vN wC w1
  refine ⟨hL, hF, hK, nd, fun K => ?_, fun r hr4 => ?_, by rw [q4]; exact C, by rw [q4]; exact ⟨1, 0, E4.1, rfl, E4.2⟩, by rw [q4]; exact H4, by rw [q4]; exact L4,
    -1, 1, Or.inr rfl, by rw [q4]; exact (fiveFourAfter_ends E4).2, ?_⟩
  · obtain ⟨hB, hA⟩ := fiveFourAfter_ends E1
    exact K.2 (-1) 1 0 (Or.inr rfl) hA (by rw [neg_neg]; exact hB) (by rw [q1]; simp) 4 (by decide) (by decide) (by rw [q1]; exact fiveFlagFive_cfg_heir _ _)
  · obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    · rw [r0]; exact fiveFlagFive_top fiveFlagFive_start_ends (by simp [fiveFlagFiveStart])
    · exact fiveFlagFive_top E1 (by rw [q1]; simp)
    · rw [q2] at E2 ⊢
      obtain ⟨g1, g0⟩ := fiveFlagFive_open x0 x1 y0
      exact fiveFlagFive_small E2 g1 g0
    · rw [q3] at E3 ⊢
      exact fiveFlagFive_small E3 o1 o0
  · rw [r5, fiveFlagFive_step (Set.mem_univ _), q4]
    linarith

/-- **`FlagBack5` is false**: five robots, two colours, a start with level ends and the flag. -/
theorem fiveFlagFive_not : ¬ FlagBack5 := fun h => by
  obtain ⟨col, σ, c, hr, -, hL, hF, -, -, -, hG, hC, -, hN, hL3, -⟩ := fiveFlagFive_run FourLevel.chooser_chooseTwo
  rcases h _ FourLevel.chooser_chooseTwo 5 2 col σ c hr 0 4 (by omega) hL hF (fun r _ hr => hG r hr) hC with h | ⟨-, h⟩
  · exact hN h.2
  · exact hL3 h

end Example

end

end MobilityMatters.Survey.Separation.Opaque.FiveFlagFive
