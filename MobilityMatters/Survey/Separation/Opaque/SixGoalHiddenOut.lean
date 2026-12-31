module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalHidden
public import MobilityMatters.Survey.Separation.Opaque.FiveHidden

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): a departure with the closest robot hidden outside the disc

Hub task #7495 (continues #7484, `Opaque/SixGoalHidden.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is **item (1) of the task in full, with the constant 1**: let `z` be a highest robot with a single robot `f` on one side
and the four others on the other side (`SixGoalFourBase`).  Then there is **at most one departure before level ends** (`sixGoalHiddenOut_one`).  All hypotheses are on the start and on the program: no alternative in the conclusion, no hypothesis on the later run.
#7484 had this only up to the case `SixGoalHiddenFar` (a robot outside the disc is at least as close to `z` as all robots of the closed disc), which is now done.  With `sixGoalTops_two` (#7472) it gives **at most two departures from every start whose top robot is alone
on top, between the ends and alone in its column** (`sixGoalHiddenOut_lone`).  Starts with two top robots between the ends, with another robot in the column of `z`, or with an end among the top robots of the start (other than in Base) are not treated here.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round (a departure).  "On a side" means: strictly further out than `z`.
`SixGoalTurnsRound χ col τ s p q` (#7467) is "Round" in the table: `Chooser χ`, one round of `step5` from `p` to `q`, both with distinct positions, `Broad p`, `p` not `Level`.  `SixGoalFourBase o p z f e` (#7478) is "Base": `z` is a highest robot, `f` is the only
robot on the side `-o` and lower than `z`, all others are on the side `o`, `e` is its end, and only `e` may be on the level of `z`.  `SixGoalFourDead` (#7478) is "Dead", `SixGoalHiddenDone` (#7484) is "Done"; Dead implies Done.  `FiveGoalGo m o p e z h y`: what `e` sees when it goes
inwards to `y`, with `h` on the heir place.  `SixGoalHiddenOutTeam o p z e u a b`: the side is `u`, `a`, `b` and the end `e`.

The states between a departure and level ends; each contains Base and the team (`e` is the end of the side after the departure):

| state | Lean name | meaning |
|---|---|---|
| Low | `SixGoalHiddenOutLow` | `e` is lower than `z`; `u` is a closest robot, higher than `f` and lower than `g`; the line from `f` through `u` comes to the level of `z` before the place to which `e` will climb |
| Pause | `SixGoalHiddenOutPause` | `e` is level with `z`; everybody of the side sees `f` and is higher than `f` |
| High | `SixGoalHiddenOutHigh` | `e` is level with `z`; `u` is a closest robot, not strictly inside the disc, higher than `f`, at most a quarter of the width away; `a`, `b` have not come further than described by `SixGoalHiddenOutCat` (less than half of the width) |
| Firm | `SixGoalHiddenOutFirm` | `e` is level with `z`; a closest robot `u` is higher than `f` and strictly inside the disc |
| Gone | `SixGoalHiddenOutGone` | `e` is level with `z`; `u` is on the circle, `a` is lower than `f`, and `b` may have gone anywhere in the closed disc (`SixGoalHiddenOutJump`) |
| Mid | `SixGoalHiddenOutMid` | `v` is higher than `f` and has the margin of a marker, but `l` is as close to `z` or closer, and below the line from `f` to `v` |
| State | `SixGoalHiddenOutState` | one of these six, or Done |

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| the turn of a robot on the circle over the level ends of its view: it rests, or shifts a little along the circle away from the middle, or makes a short move into the closed disc with everybody in sight in it, or goes along the circle with everybody in sight on it | `sixGoalHiddenOut_circ` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct positions, the robot is active and no end, its view has the level ends `a`, `b`, all others are lower |
| a robot of the side, not the end, rests or makes one of four moves | `sixGoalHiddenOut_move` | PROVED for every `n`, hypotheses: Round, Base |
| the places before a departure with `SixGoalHiddenFar` | `sixGoalHiddenOut_places` | PROVED for `n = 6`, hypotheses: Base, distinct positions, `e` on the level of `z`, `FiveGoalGo`, `SixGoalHiddenFar` |
| in this round `l` rests or sinks from the level of `f`; `t` rests or slides up along the circle; `k` rests or slides outwards along the circle | `SixGoalHiddenOutPlaces.first`, `.second`, `.third` | PROVED, hypotheses: Round, Base, `SixGoalHiddenOutPlaces`; for `.second`, `.third` also `FiveGoalGo`; for `.third` also: `k` is in the outer half |
| **case 2: after the departure, State** | `SixGoalHiddenOutPlaces.leave` | PROVED, hypotheses: Round, Base, `SixGoalHiddenOutPlaces`, `FiveGoalGo` |
| **after every departure, State** | `sixGoalHiddenOut_leave` | PROVED for `n = 6`, hypotheses: Round, Base, the departure, not `Level` after the round |
| no departure from Low, Pause, High, Firm, Gone, Mid, and what follows each | `SixGoalHiddenOutLow.next`, `SixGoalHiddenOutPause.next`, `SixGoalHiddenOutHigh.stays`, `.next`, `SixGoalHiddenOutFirm.next`, `SixGoalHiddenOutGone.stays`, `.next`, `SixGoalHiddenOutMid.next` | PROVED for every `n` (the team fixes the side), hypotheses: Round, the state; for what follows also not `Level` after the round |
| State has no departure; State lasts | `SixGoalHiddenOutState.last`, `SixGoalHiddenOutState.next` | PROVED, the first for every `n`, the second for `n ≤ 6`, hypotheses: Round, State; for `next` also not `Level` after the round |
| **(1) from the start alone: at most one departure before level ends** | `sixGoalHiddenOut_one` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, Base in round `r`, no level ends in the rounds from `r` to `T - 1` |
| the same as a count of top levels; fewer than 60 epochs without level ends | `sixGoalHiddenOut_levels`, `sixGoalHiddenOut_epochs` | PROVED for `n = 6`, the same hypotheses; for `_epochs` also `Epochs σ N t r` |
| **at most two departures if the top robot is alone on top, between the ends and alone in its column**; fewer than 90 epochs without level ends | `sixGoalHiddenOut_lone`, `sixGoalHiddenOut_loneEpochs` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, these three conditions in round `r`, no level ends in the rounds from `r` to `T - 1`; for `_loneEpochs` also `Epochs σ N t r` |
| the hypotheses of `sixGoalHiddenOut_one` can be met with a departure of case 2, and the bound 1 is reached | `sixGoalHiddenOut_example` | PROVED for every `Chooser χ` (six robots, two colours, `T = 1`: one round of a run) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

1. *The places.*  The six robots are `f`, `z` and, from `z` outwards, `l`, `t`, `k`, `e`; `l` is outside the disc, `k` is on the circle, `t` is on the circle, or outside on the line of `e` and `k`.  `f` and `l` are hidden from `e` by robots of the circle.
2. *The round.*  `l` sees `f` and `z`.  `t` moves only if `l` hides `f` from it, `k` only if `f` is on the line of `e` and `k`; both then see somebody outside the disc, so they slide a little up along the circle.  The new end is `k`; `e` lands on the circle, closer to `z` than the heir.
   If `k` is higher than the new place of `z`, it is alone on top.
3. *`k` lower than `z`.*  If `e` is strictly the closest robot, it is a marker.  Else, with `l` on or above the line of `f` and the old place of `e`: Low.  With `l` below this line `f` is hidden from `e` by `t`, so `t` rests, and the closer one of `t` and `e` has the margin of a marker: Mid, or Dead.
4. *`k` on the new level of `z`.*  Then `k` has slid, `t` is the heir, `f`, `l` and the old places of `k` and `e` are on one line, `t` and `e` are above it, `k` is below it: everybody sees `f`, Pause.
5. *Low, Pause.*  Nobody but the end moves (in Low a robot may sink from the level of `f`), until the end has climbed.  It is then at least four times as far out as all others: High or Firm.
6. *High.*  `u` rests.  `a` and `b` sink from the level of `f`, or move when `f` is hidden from them; then they leave the line of `f` and the hider, so a short move does not repeat before the end has gone further out.  A move along the circle to a far place needs everybody in sight on the circle; after it Gone holds.  In all states no robot that
   the end could take as heir is in the outer half, or somebody is strictly inside the disc, or `f` is in sight; so the end does not go inwards.
7. *Mid.*  `v` rests; `l` rests or sinks from the level of `f`; `b` sees `v`, which is strictly inside the disc and higher than `f`, so it has no far move.  If `l` passes `v`, then `v` is a marker.

## The search before the proof

A scratch program in Python, the one of #7484 with planted departures of case 2 (eight processes of 60 seconds, about 8 CPU-minutes; NOT exact: high precision numbers, two count as equal when they agree to many digits, the free places are samples), six robots.  This is evidence, not a proof.

| what was counted | number |
|---|---|
| planted departures of case 2 | 186088 |
| followed further (in the others an end, or a tie with an end, was on top) | 184960 |
| second departures | 0 |
| runs in which a robot of the side other than the end moved later, each robot at most once, right and down | 80616 |
| runs in which none of them moved later | 104344 |

In the round of the departure the robots outside the disc rested in all runs, and robots of the circle only slid along it, and only if they did not see `f`.  The proof allows more moves than were seen (sinking from the level of `f`, and Gone).

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Item (1) for fewer than six robots: `sixGoalHiddenOut_one` is for `n = 6`; this file has nothing on the departure of case 2 for `n ≤ 5`.
* Item (2), exactly two top robots between the ends; item (3), another robot in the column of `z`; item (4), a `K` from these.
* A run in Lean with a departure of case 1 and a robot outside the disc (seen in the search of #7484 only); the example here is of case 2.
* A run in Lean in which one of the six states occurs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalHiddenOut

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
open MobilityMatters.Survey.Separation.Opaque.SixGoalSteep
open MobilityMatters.Survey.Separation.Opaque.SixGoalPassing
open MobilityMatters.Survey.Separation.Opaque.SixGoalTurns
open MobilityMatters.Survey.Separation.Opaque.SixGoalTops
open MobilityMatters.Survey.Separation.Opaque.SixGoalFour
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (aim5_eq slide5_short inward_step)
open MobilityMatters.Survey.Separation.Opaque.FiveUnled (lower_on)
open MobilityMatters.Survey.Separation.Opaque.SixGoalHidden
open MobilityMatters.Survey.Separation.Opaque.FiveHidden (fiveHidden_circleFrame)

noncomputable section

open Classical

/-! ## The rule on the circle -/

section Rule

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b i j k : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- **What a robot `j` on the circle over the level ends `a`, `b` of its view does**, if all other robots are below them: it rests; it shifts along the circle away from the middle; it makes a short move into the closed disc, and everybody in sight is in
the closed disc; or it goes to a place of the circle, and everybody in sight is on the circle. -/
def SixGoalHiddenOutCirc (o : ℝ) (p : Config n) (j a b : Fin n) (y : P) : Prop :=
  y = p j ∨
  ((p a 1 - y 1) ^ 2 = (o * y 0 - o * p a 0) * (o * p b 0 - o * y 0) ∧ (2 * (o * p j 0) < o * p a 0 + o * p b 0 → o * y 0 < o * p j 0) ∧
    (o * p a 0 + o * p b 0 < 2 * (o * p j 0) → o * p j 0 < o * y 0) ∧ SixGoalHiddenNear p j y) ∨
  ((p a 1 - y 1) ^ 2 ≤ (o * y 0 - o * p a 0) * (o * p b 0 - o * y 0) ∧ SixGoalHiddenNear p j y ∧
    ∀ k, k ≠ j → k ≠ a → k ≠ b → SeesOpaque p j k → (p a 1 - p k 1) ^ 2 ≤ (o * p k 0 - o * p a 0) * (o * p b 0 - o * p k 0)) ∨
  ((p a 1 - y 1) ^ 2 = (o * y 0 - o * p a 0) * (o * p b 0 - o * y 0) ∧
    ∀ k, k ≠ j → k ≠ a → k ≠ b → SeesOpaque p j k → (p a 1 - p k 1) ^ 2 = (o * p k 0 - o * p a 0) * (o * p b 0 - o * p k 0))

theorem sixGoalHiddenOut_rule (hχ : Chooser χ) (hq : Function.Injective q) (K : FiveGoalHull 1 q j a b) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (low : ∀ k, k ≠ a → k ≠ b → q k 1 < q a 1) (hC : (q a 1 - q j 1) ^ 2 = (1 * q j 0 - 1 * q a 0) * (1 * q b 0 - 1 * q j 0))
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst))) :
    SixGoalHiddenOutCirc 1 q j a b (rule5By χ (q j) (globalView col q j)) := by
  obtain ⟨ea, eb⟩ := fiveGoal_ends (col := col) K
  have hD : ∀ z : P, InDisc (q a) (q b) z ↔ (q a 1 - z 1) ^ 2 ≤ (1 * z 0 - 1 * q a 0) * (1 * q b 0 - 1 * z 0) := fun z => by
    rw [inDisc_iff hab]; constructor <;> intro h <;> linarith
  have hO : ∀ z : P, OnCirc (q a) (q b) z ↔ (q a 1 - z 1) ^ 2 = (1 * z 0 - 1 * q a 0) * (1 * q b 0 - 1 * z 0) := fun z => by
    rw [onCirc_iff hab]; constructor <;> intro h <;> linarith
  have near : ∀ x : P, |x 0 - q j 0| < horiz (q j) ((globalView col q j).image Prod.fst) / 3 → SixGoalHiddenNear q j x := fun x hx r hr => near_all (col := col) hq hx r hr
  have hmid : midX (q a) (q b) = (q a 0 + q b 0) / 2 := rfl
  have e : rule5By χ (q j) (globalView col q j) = midRule5By χ (q a) (q b) (q j) (globalView col q j) ((globalView col q j).image Prod.fst) := by
    unfold rule5By; rw [ite_eq_right hT, ea, eb]
  rcases fiveHidden_circleFrame (Fin.pos (col j)) hχ hq hl hab K.na.symm K.nb.symm K.sa K.sb low ((hO _).2 hC) e with h | ⟨h1, -, h3, h4⟩ | ⟨h1, -, -, h4, -, -, h7⟩ | ⟨h1, -, -, h4⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨(hO _).1 h1, fun h => ?_, fun h => ?_, near _ h3⟩)
    · have := h4 (by rw [hmid]; intro h'; linarith)
      rw [hmid] at this
      by_contra h'
      nlinarith [mul_nonneg (show 0 ≤ rule5By χ (q j) (globalView col q j) 0 - q j 0 by linarith) (show 0 ≤ (q a 0 + q b 0) / 2 - q j 0 by linarith)]
    · have := h4 (by rw [hmid]; intro h'; linarith)
      rw [hmid] at this
      by_contra h'
      nlinarith [mul_nonneg (show 0 ≤ q j 0 - rule5By χ (q j) (globalView col q j) 0 by linarith) (show 0 ≤ q j 0 - (q a 0 + q b 0) / 2 by linarith)]
  · exact Or.inr (Or.inr (Or.inl ⟨(hD _).1 h1, near _ h4, fun k k1 k2 k3 k4 => (hD _).1 (h7 k k1 k2 k3 k4)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(hO _).1 h1, fun k k1 k2 k3 k4 => (hO _).1 (h4 k k1 k2 k3 k4)⟩))

theorem sixGoalHiddenOut_swap (hl : p a 1 = p b 1) (h : SixGoalHiddenOutCirc o p j a b y) : SixGoalHiddenOutCirc (-o) p j b a y := by
  have e : ∀ x : ℝ, (-o * x - -o * p b 0) * (-o * p a 0 - -o * x) = (o * x - o * p a 0) * (o * p b 0 - o * x) := fun x => by ring
  unfold SixGoalHiddenOutCirc at h ⊢
  simp only [e, ← hl]
  rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, fun h => by linarith [h3 (by linarith)], fun h => by linarith [h2 (by linarith)], h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, fun k k1 k2 k3 => h3 k k1 k3 k2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, fun k k1 k2 k3 => h2 k k1 k3 k2⟩))

theorem sixGoalHiddenOut_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (ho : o = 1 ∨ o = -1) (h : SixGoalHiddenOutCirc (o * t) (fl t p) j a b y) : SixGoalHiddenOutCirc o p j a b (Program.flip t y) := by
  have e2 : ∀ x : ℝ, o * t * (t * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul ht ho).2]
  have vs : ∀ k, SeesOpaque (fl t p) j k ↔ SeesOpaque p j k := fun k => sees_flip ht p j k
  have e3 : o * t * y 0 = o * (t * y 0) := by ring
  have nr : SixGoalHiddenNear (fl t p) j y → SixGoalHiddenNear p j (Program.flip t y) := fun h r hr => by
    have := h r (by simp only [flip_zero']; intro h'; apply hr; rcases ht with rfl | rfl <;> linarith)
    simp only [flip_zero'] at this ⊢
    rcases ht with rfl | rfl
    · simpa using this
    · rw [show y 0 - -1 * p j 0 = -(-1 * y 0 - p j 0) by ring, show -1 * p r 0 - -1 * p j 0 = -(p r 0 - p j 0) by ring, abs_neg, abs_neg] at this; exact this
  unfold SixGoalHiddenOutCirc at h ⊢
  simp only [flip_zero', flip_one', e2, e3, vs] at h ⊢
  rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | h
  · exact Or.inl (by rw [h]; exact Program.flip_flip ht _)
  · exact Or.inr (Or.inl ⟨h1, h2, h3, nr h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, nr h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The turn of a robot of the circle in global terms.** -/
theorem sixGoalHiddenOut_circ (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (hσ : j ∈ τ) (ho : o = 1 ∨ o = -1)
    (K : FiveGoalHull o p j a b) (hl : p a 1 = p b 1) (hab : o * p a 0 < o * p b 0) (low : ∀ k, k ≠ a → k ≠ b → p k 1 < p a 1)
    (hC : (p a 1 - p j 1) ^ 2 = (o * p j 0 - o * p a 0) * (o * p b 0 - o * p j 0)) : SixGoalHiddenOutCirc o p j a b (step5 χ n m col τ s p j) := by
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) ho).2]
  have K' : FiveGoalHull (o * s j) (fl (s j) p) j a b := by
    refine ⟨K.na, K.nb, (vs a).2 K.sa, (vs b).2 K.sb, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.left k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.right k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hl' : fl (s j) p a 1 = fl (s j) p b 1 := by simp only [flip_one']; exact hl
  have low' : ∀ k, k ≠ a → k ≠ b → fl (s j) p k 1 < fl (s j) p a 1 := by simp only [flip_one']; exact low
  have hab' : o * s j * fl (s j) p a 0 < o * s j * fl (s j) p b 0 := by simp only [flip_zero', e2]; exact hab
  have hC' : (fl (s j) p a 1 - fl (s j) p j 1) ^ 2 = (o * s j * fl (s j) p j 0 - o * s j * fl (s j) p a 0) * (o * s j * fl (s j) p b 0 - o * s j * fl (s j) p j 0) := by
    simp only [flip_zero', flip_one', e2]; exact hC
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  refine sixGoalHiddenOut_flip (hs j) ho ?_
  rcases (sg_mul (hs j) ho).1 with e | e
  · rw [e] at K' hab' hC' ⊢
    exact sixGoalHiddenOut_rule hχ (fl_inj (hs j) hp) K' hl' (by linarith) low' hC' hT
  · rw [e] at K' hab' hC' ⊢
    have K2 := fiveGoal_hull_swap K'
    rw [neg_neg] at K2
    exact sixGoalHiddenOut_swap hl'.symm (sixGoalHiddenOut_rule hχ (fl_inj (hs j) hp) K2 hl'.symm (by linarith) (fun k k1 k2 => by rw [← hl']; exact low' k k2 k1) (by rw [← hl', hC']; ring) hT)

end Rule

/-! ## Who hides `f` or `z`, and the four kinds of moves of a robot of the side -/

section Moves

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l u w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- The robot next to `i` on the way to `f`, for a robot `i` of the side that does not see `f`: a robot of the side closer to `z`. -/
theorem sixGoalHiddenOut_hid (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (hi : o * p z 0 < o * p i 0) (no : ¬ SeesOpaque p i f) :
    ∃ k, o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p i 0 ∧ SeesOpaque p i k ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p i 1 - p k 1 = t * (p i 1 - p f 1) ∧ o * p i 0 - o * p k 0 = t * (o * p i 0 - o * p f 0) := by
  have xf := B.xf
  obtain ⟨k, k1, k2, x1, x2, sk, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) no
  have h1 : p i 1 - p k 1 = t * (p i 1 - p f 1) := by rw [e1]; ring
  have kz : k ≠ z := fun h => by
    rw [h] at h1
    nlinarith [B.top i, B.lf, mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 (B.top i)), mul_pos t0 (sub_pos.2 B.lf)]
  exact ⟨k, B.one k kz k2, by linarith, sk, t, t0, t1, h1, by rw [e0]; ring⟩

/-- The same for `z`. -/
theorem sixGoalHiddenOut_hidz (hp : Function.Injective p) (hi : o * p z 0 < o * p i 0) (no : ¬ SeesOpaque p i z) :
    ∃ k, o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p i 0 ∧ SeesOpaque p i k ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p i 1 - p k 1 = t * (p i 1 - p z 1) ∧ o * p i 0 - o * p k 0 = t * (o * p i 0 - o * p z 0) := by
  obtain ⟨k, k1, k2, x1, x2, sk, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) no
  exact ⟨k, by linarith, by linarith, sk, t, t0, t1, by rw [e1]; ring, by rw [e0]; ring⟩

/-- A robot of the side that sees `f` in one round and is hidden from it by nobody closer. -/
theorem sixGoalHiddenOut_first (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (hi : o * p z 0 < o * p i 0) (no : ∀ k, o * p z 0 < o * p k 0 → o * p i 0 ≤ o * p k 0) :
    SeesOpaque p i f ∧ SeesOpaque p i z := by
  constructor <;> by_contra h
  · obtain ⟨k, k1, k2, -⟩ := sixGoalHiddenOut_hid B hp hi h; exact absurd (no k k1) (not_le.2 k2)
  · obtain ⟨k, k1, k2, -⟩ := sixGoalHiddenOut_hidz hp hi h; exact absurd (no k k1) (not_le.2 k2)

/-- **The four kinds of moves of a robot `i` of the side that is not the end**, by what it sees.  1: it sees `f` on its level, and a robot further out on this level; it sinks.  2: it sees `f` higher, a robot further out on the level of `f` and nobody higher.
3: it sees `z` and `e` on one level, and not `f`.  4: it sees neither `z` nor `f`. -/
def SixGoalHiddenOutMove (o : ℝ) (p : Config n) (z f e i : Fin n) (y : P) : Prop :=
  (SeesOpaque p i f ∧ p i 1 = p f 1 ∧ (∃ c, o * p i 0 < o * p c 0 ∧ p c 1 = p f 1) ∧ FiveFirstPairSunk p i y) ∨
  (SeesOpaque p i f ∧ p i 1 < p f 1 ∧ (∃ c, o * p i 0 < o * p c 0 ∧ p c 1 = p f 1) ∧ ∀ k, k ≠ i → SeesOpaque p i k → p k 1 ≤ p f 1) ∨
  (¬ SeesOpaque p i f ∧ SeesOpaque p i z ∧ p e 1 = p z 1 ∧ SeesOpaque p i e ∧ SixGoalHiddenTurn o p i z e y ∧
    ((p z 1 - p i 1) ^ 2 = (o * p i 0 - o * p z 0) * (o * p e 0 - o * p i 0) → SixGoalHiddenOutCirc o p i z e y)) ∨
  (¬ SeesOpaque p i f ∧ ¬ SeesOpaque p i z ∧ ∃ a c, FiveGoalHull o p i a c ∧ o * p i 0 < o * p c 0 ∧ p a 1 = p c 1 ∧ p i 1 ≤ p a 1 ∧ o * p z 0 < o * p a 0)

theorem sixGoalHiddenOut_move (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hi : o * p z 0 < o * p i 0) (ie : o * p i 0 < o * p e 0) :
    q i = p i ∨ SixGoalHiddenOutMove o p z f e i (q i) := by
  have hp := V.hp
  have xf := B.xf
  have ne : i ≠ e := fun h => by rw [h] at ie; exact lt_irrefl _ ie
  have iz := B.nz hi
  have nf := B.nf hi
  have li := B.low i iz ne
  by_cases hσ : i ∈ τ
  swap
  · exact Or.inl (V.round.idle i hσ)
  obtain ⟨n1, n2⟩ := B.mid ho ne nf
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  -- the right end is further out
  have xc : o * p i 0 < o * p c 0 := by
    obtain ⟨k, ki, sk, t, t0, -, e0, -⟩ := Distinct.exists_sees hp ne.symm
    have h1 : o * p k 0 - o * p i 0 = t * (o * p e 0 - o * p i 0) := by linear_combination o * e0
    have h2 := mul_pos t0 (sub_pos.2 ie)
    rcases K.right k ki sk with h | ⟨h, -⟩
    · linarith
    · rw [← h]; linarith
  -- somebody higher is in sight
  have high : ∃ k, k ≠ i ∧ SeesOpaque p i k ∧ p i 1 < p k 1 := by
    obtain ⟨k, ki, sk, t, t0, -, -, e1⟩ := Distinct.exists_sees hp iz.symm
    exact ⟨k, ki, sk, by linarith [mul_pos t0 (sub_pos.2 li)]⟩
  have two : ¬ ∀ k, k ≠ i → SeesOpaque p i k → p k 1 ≤ p i 1 := fun h => by
    obtain ⟨k, k1, k2, k3⟩ := high; exact not_lt.2 (h k k1 k2) k3
  by_cases sf : SeesOpaque p i f
  · have af : a = f := fiveGoal_hull_outer (fiveGoal_hull_swap K) B.hf nf.symm sf
    rw [af] at hK
    rcases hK with ⟨h1, h2, h3⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, h2, -, h4⟩
    · exact Or.inr (Or.inl ⟨sf, h2, ⟨c, xc, h3.symm.trans h2⟩, h1⟩)
    · exact absurd h1 two
    · exact Or.inl h1
    · refine Or.inr (Or.inr (Or.inl ⟨sf, h2, ⟨c, xc, h1.symm⟩, fun k k1 k2 => ?_⟩))
      rcases h4 k k1 k2 with h | h | h
      · rw [h]
      · rw [h, h1]
      · exact h.le
  have anf : a ≠ f := fun h => sf (h ▸ K.sa)
  by_cases sz : SeesOpaque p i z
  · have az : a = z := by
      by_contra hne
      have h1 := B.one a hne anf
      rcases K.left z iz.symm sz with h2 | ⟨h2, -⟩
      · linarith
      · rw [h2] at h1; exact lt_irrefl _ h1
    rw [az] at hK K
    rcases hK with ⟨-, h2, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h2 li.ne
    · exact absurd h1 two
    · exact Or.inl h1
    have ce : c = e := by
      by_contra hne
      exact (B.low c (fun h => by rw [h] at xc; linarith) hne).ne h1.symm
    rw [ce] at K h1
    have T := sixGoalHidden_turn (col := col) V.ch hp V.hs n1 n2 hσ ho K h1 B.xe li
    have C := fun hC => sixGoalHiddenOut_circ (col := col) V.ch hp V.hs n1 n2 hσ ho K h1 B.xe B.low hC
    rw [← V.eq] at T C
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sf, sz, h1.symm, K.sb, T, C⟩)))
  have anz : a ≠ z := fun h => sz (h ▸ K.sa)
  rcases hK with ⟨-, h2, h3⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sf, sz, a, c, K, xc, h2.symm.trans h3, h2.le, B.one a anz anf⟩)))
  · exact absurd h1 two
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sf, sz, a, c, K, xc, h1, h2.le, B.one a anz anf⟩)))

/-- A move that is short against all columns, in `o`-coordinates. -/
theorem sixGoalHiddenOut_near (ho : o = 1 ∨ o = -1) (h : SixGoalHiddenNear p i y) : (∀ r, o * p i 0 < o * p r 0 → 3 * |o * y 0 - o * p i 0| < o * p r 0 - o * p i 0) ∧
    ∀ r, o * p r 0 < o * p i 0 → 3 * |o * y 0 - o * p i 0| < o * p i 0 - o * p r 0 := by
  have key : ∀ r, o * p r 0 ≠ o * p i 0 → 3 * |o * y 0 - o * p i 0| < |o * p r 0 - o * p i 0| := fun r hr => by
    have h1 := h r fun h' => hr (by rw [h'])
    have e : ∀ x x' : ℝ, |o * x - o * x'| = |x - x'| := fun x x' => by
      rw [← mul_sub, abs_mul]; rcases ho with rfl | rfl <;> simp
    rw [e, e]; linarith
  exact ⟨fun r hr => by have := key r hr.ne'; rwa [abs_of_pos (sub_pos.2 hr)] at this, fun r hr => by have := key r hr.ne; rwa [abs_of_neg (sub_neg.2 hr), neg_sub] at this⟩

theorem sixGoalHiddenOut_sunk (h : FiveFirstPairSunk p i y) : SixGoalHiddenNear p i y := fun r hr => (h.2 r hr).1

theorem sixGoalHiddenOut_rest (i : Fin n) : SixGoalHiddenNear p i (p i) := fun r hr => by
  rw [sub_self, abs_zero]; exact div_pos (abs_pos.2 (sub_ne_zero.2 hr)) (by norm_num)

/-- Two robots with short moves keep their order. -/
theorem sixGoalHiddenOut_order (ho : o = 1 ∨ o = -1) {y' : P} (h : SixGoalHiddenNear p i y) (h' : SixGoalHiddenNear p j y') (ij : o * p i 0 < o * p j 0) : o * y 0 < o * y' 0 := by
  have h1 := (sixGoalHiddenOut_near ho h).1 j ij
  have h2 := (sixGoalHiddenOut_near ho h').2 i ij
  linarith [le_abs_self (o * y 0 - o * p i 0), neg_abs_le (o * y' 0 - o * p j 0)]

end Moves

/-! ## The places between two climbs of the end -/

section Places

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w W W' : ℝ} {a b c e f g h i j k l u z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- The three robots `u`, `a`, `b` of the side besides the end `e`: these four are the whole side. -/
structure SixGoalHiddenOutTeam (o : ℝ) (p : Config n) (z e u a b : Fin n) : Prop where
  xu : o * p z 0 < o * p u 0
  xa : o * p z 0 < o * p a 0
  xb : o * p z 0 < o * p b 0
  ue : o * p u 0 < o * p e 0
  ae : o * p a 0 < o * p e 0
  be : o * p b 0 < o * p e 0
  ua : u ≠ a
  ub : u ≠ b
  ab : a ≠ b
  all : ∀ i, o * p z 0 < o * p i 0 → i = u ∨ i = a ∨ i = b ∨ i = e

theorem SixGoalHiddenOutTeam.swap (H : SixGoalHiddenOutTeam o p z e u a b) : SixGoalHiddenOutTeam o p z e u b a :=
  ⟨H.xu, H.xb, H.xa, H.ue, H.be, H.ae, H.ub, H.ua, H.ab.symm, fun i hi => by rcases H.all i hi with h | h | h | h <;> simp [h]⟩

/-- **The line from `f` through `u` is above the level of `z`** before it comes to the place at distance `W` from `z` on this level: from there `u` does not hide `f`. -/
def SixGoalHiddenOutLine (o : ℝ) (p : Config n) (z f u : Fin n) (W : ℝ) : Prop := (p z 1 - p u 1) * (W + (o * p z 0 - o * p f 0)) < (p z 1 - p f 1) * (W - (o * p u 0 - o * p z 0))

theorem SixGoalHiddenOutLine.mono (H : SixGoalHiddenOutLine o p z f u W) (fu : p f 1 < p u 1) (h : W ≤ W') : SixGoalHiddenOutLine o p z f u W' := by
  unfold SixGoalHiddenOutLine at H ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 fu).le]

/-- **How far a robot `i` of the side has come since the end `e` climbed to the place `w`**; `j` is the other robot besides the closest one, `u`.  1: at most a quarter of the width.  2: at most a third, alone in its column, and `f`, `u`, `i` are on no line if `j` is further out.
3: less than half, and lower than `f` if `j` is further out; if `j` is closer to `z`, then not strictly inside the disc. -/
def SixGoalHiddenOutCat (o : ℝ) (p : Config n) (z f u i j : Fin n) (w : ℝ) : Prop :=
  4 * (o * p i 0 - o * p z 0) ≤ w - o * p z 0 ∨
  (3 * (o * p i 0 - o * p z 0) ≤ w - o * p z 0 ∧ o * p i 0 ≠ o * p j 0 ∧ (o * p i 0 < o * p j 0 → (p i 1 - p f 1) * (o * p u 0 - o * p f 0) ≠ (p u 1 - p f 1) * (o * p i 0 - o * p f 0))) ∨
  (2 * (o * p i 0 - o * p z 0) < w - o * p z 0 ∧ ((o * p i 0 < o * p j 0 ∧ p i 1 < p f 1) ∨ (o * p j 0 < o * p i 0 ∧ (o * p i 0 - o * p z 0) * (w - o * p i 0) ≤ (p z 1 - p i 1) ^ 2)))

theorem SixGoalHiddenOutCat.half (H : SixGoalHiddenOutCat o p z f u i j w) (hi : o * p z 0 < o * p i 0) : 2 * (o * p i 0 - o * p z 0) < w - o * p z 0 := by
  rcases H with h | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- **The one situation in which a robot can have gone far out along the circle**: `u` is on the circle over `z` and the place `w`, `a` is lower than `f` and in the closed disc, `b` is somewhere in the closed disc and does not hide `f` from `a`. -/
structure SixGoalHiddenOutJump (o : ℝ) (p : Config n) (z f u a b : Fin n) (w : ℝ) : Prop where
  cu : (p z 1 - p u 1) ^ 2 = (o * p u 0 - o * p z 0) * (w - o * p u 0)
  wu : 4 * (o * p u 0 - o * p z 0) ≤ w - o * p z 0
  fu : p f 1 < p u 1
  li : SixGoalHiddenOutLine o p z f u (w - o * p z 0)
  fa : p a 1 < p f 1
  ca : (p z 1 - p a 1) ^ 2 ≤ (o * p a 0 - o * p z 0) * (w - o * p a 0)
  wa : 2 * (o * p a 0 - o * p z 0) < w - o * p z 0
  ua : o * p u 0 < o * p a 0
  cb : (p z 1 - p b 1) ^ 2 ≤ (o * p b 0 - o * p z 0) * (w - o * p b 0)
  bu : o * p b 0 ≠ o * p u 0
  ba : o * p b 0 ≠ o * p a 0
  wit : ((p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (w - o * p a 0) ∧ ∃ x y t : ℝ, (p z 1 - y) ^ 2 ≤ (x - o * p z 0) * (w - x) ∧ 0 < t ∧ t < 1 ∧
      o * p a 0 - o * p f 0 = t * (x - o * p f 0) ∧ p a 1 - p f 1 = t * (y - p f 1)) ∨
    ((p z 1 - p a 1) ^ 2 < (o * p a 0 - o * p z 0) * (w - o * p a 0) ∧ o * p a 0 < o * p b 0)

/-- **The state with the end `e` on the level of `z`**, wider than four times what it was before: `u` is the closest robot of the side. -/
structure SixGoalHiddenOutHigh (o : ℝ) (p : Config n) (z f e u a b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e u a b
  le : p e 1 = p z 1
  fu : p f 1 < p u 1
  la : o * p u 0 ≤ o * p a 0
  lb : o * p u 0 ≤ o * p b 0
  ta : o * p u 0 = o * p a 0 → p f 1 < p a 1
  tb : o * p u 0 = o * p b 0 → p f 1 < p b 1
  wu : 4 * (o * p u 0 - o * p z 0) ≤ o * p e 0 - o * p z 0
  li : SixGoalHiddenOutLine o p z f u (o * p e 0 - o * p z 0)
  out : (o * p u 0 - o * p z 0) * (o * p e 0 - o * p u 0) ≤ (p z 1 - p u 1) ^ 2
  ca : SixGoalHiddenOutCat o p z f u a b (o * p e 0)
  cb : SixGoalHiddenOutCat o p z f u b a (o * p e 0)

/-- **The state with the end `e` on the level of `z` and the closest robot `u` strictly inside the disc and higher than `f`.** -/
structure SixGoalHiddenOutFirm (o : ℝ) (p : Config n) (z f e u a b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e u a b
  le : p e 1 = p z 1
  fu : p f 1 < p u 1
  la : o * p u 0 ≤ o * p a 0
  lb : o * p u 0 ≤ o * p b 0
  ta : o * p u 0 = o * p a 0 → p f 1 < p a 1
  tb : o * p u 0 = o * p b 0 → p f 1 < p b 1
  ins : (p z 1 - p u 1) ^ 2 < (o * p u 0 - o * p z 0) * (o * p e 0 - o * p u 0)

theorem SixGoalHiddenOutHigh.swap (H : SixGoalHiddenOutHigh o p z f e u a b) : SixGoalHiddenOutHigh o p z f e u b a :=
  ⟨H.base, H.team.swap, H.le, H.fu, H.lb, H.la, H.tb, H.ta, H.wu, H.li, H.out, H.cb, H.ca⟩

/-- A robot hidden from `z` and from `f` is hidden by two robots. -/
theorem sixGoalHiddenOut_two {t t' : ℝ} (B : SixGoalFourBase o p z f e) (hi : p i 1 < p z 1) (hk : o * p z 0 < o * p k 0) (t0 : 0 < t) (h1 : p i 1 - p k 1 = t * (p i 1 - p f 1)) (h2 : o * p i 0 - o * p k 0 = t * (o * p i 0 - o * p f 0))
    (t0' : 0 < t') (t1' : t' < 1) (h1' : p i 1 - p k 1 = t' * (p i 1 - p z 1)) (h2' : o * p i 0 - o * p k 0 = t' * (o * p i 0 - o * p z 0)) : False := by
  have xf := B.xf
  have xi : o * p z 0 < o * p i 0 := by nlinarith
  have lt : t < t' := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ o * p i 0 - o * p f 0 by linarith), mul_pos t0' (sub_pos.2 xf)]
  have e1 := h1.symm.trans h1'
  nlinarith [mul_pos t0' (sub_pos.2 hi), mul_pos t0 (sub_pos.2 B.lf), mul_pos (sub_pos.2 lt) (sub_pos.2 hi)]

/-- The hiders of a robot that sees neither `z` nor `f`. -/
theorem sixGoalHiddenOut_both (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (hi : o * p z 0 < o * p i 0) (li : p i 1 < p z 1) (nf : ¬ SeesOpaque p i f) (nz : ¬ SeesOpaque p i z) :
    ∃ k k', k ≠ k' ∧ (o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p i 0 ∧ SeesOpaque p i k ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p i 1 - p k 1 = t * (p i 1 - p f 1) ∧ o * p i 0 - o * p k 0 = t * (o * p i 0 - o * p f 0)) ∧
      o * p z 0 < o * p k' 0 ∧ o * p k' 0 < o * p i 0 ∧ SeesOpaque p i k' ∧ p i 1 < p k' 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p i 1 - p k' 1 = t * (p i 1 - p z 1) ∧ o * p i 0 - o * p k' 0 = t * (o * p i 0 - o * p z 0) := by
  obtain ⟨k, k1, k2, k3, t, t0, t1, e1, e2⟩ := sixGoalHiddenOut_hid B hp hi nf
  obtain ⟨k', k1', k2', k3', t', t0', t1', e1', e2'⟩ := sixGoalHiddenOut_hidz hp hi nz
  refine ⟨k, k', fun h => ?_, ⟨k1, k2, k3, t, t0, t1, e1, e2⟩, k1', k2', k3', by nlinarith [mul_pos t0' (sub_pos.2 li)], t', t0', t1', e1', e2'⟩
  rw [← h] at e1' e2'
  exact sixGoalHiddenOut_two B li k1 t0 e1 e2 t0' t1' e1' e2'

/-- What the robot `a` can do in the state `High`. -/
def SixGoalHiddenOutOne (o : ℝ) (p : Config n) (z f e a b : Fin n) (y : P) : Prop :=
  y = p a ∨
  (p a 1 = p f 1 ∧ o * p a 0 < o * p b 0 ∧ p b 1 = p f 1 ∧ y 1 < p f 1 ∧ SixGoalHiddenNear p a y) ∨
  (¬ SeesOpaque p a f ∧ (p z 1 - p a 1) ^ 2 < (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0) ∧ y 1 < p a 1 ∧ o * p a 0 < o * y 0 ∧ SixGoalHiddenNear p a y ∧
    ((p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) ∨ (∃ k, k ≠ a ∧ p k 0 = p a 0) ∨ ∃ k, p k 1 = p a 1 ∧ o * p a 0 < o * p k 0)) ∨
  (¬ SeesOpaque p a f ∧ (p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) ∧ o * y 0 < o * p a 0 ∧ SixGoalHiddenNear p a y) ∨
  (¬ SeesOpaque p a f ∧ (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0) ∧ (p z 1 - y 1) ^ 2 ≤ (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) ∧
    (∀ k, k ≠ a → k ≠ z → k ≠ e → SeesOpaque p a k → (p z 1 - p k 1) ^ 2 ≤ (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0)) ∧
    (SixGoalHiddenNear p a y ∨ ((p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) ∧
      ∀ k, k ≠ a → k ≠ z → k ≠ e → SeesOpaque p a k → (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0))))

/-- With `e` on the level of `z`: a robot `a` of the side rests, or sinks from the level of `f`, or it sees `z` and `e` and not `f`. -/
theorem sixGoalHiddenOut_kinds (B : SixGoalFourBase o p z f e) (T : SixGoalHiddenOutTeam o p z e u a b) (le : p e 1 = p z 1) (fu : p f 1 < p u 1) (lua : o * p u 0 ≤ o * p a 0) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) :
    q a = p a ∨ (p a 1 = p f 1 ∧ o * p a 0 < o * p b 0 ∧ p b 1 = p f 1 ∧ q a 1 < p f 1 ∧ SixGoalHiddenNear p a (q a)) ∨
      (¬ SeesOpaque p a f ∧ SeesOpaque p a z ∧ SeesOpaque p a e ∧ SixGoalHiddenTurn o p a z e (q a) ∧
        ((p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0) → SixGoalHiddenOutCirc o p a z e (q a))) := by
  have la := B.low a (B.nz T.xa) fun h => by have := T.ae; rw [h] at this; exact lt_irrefl _ this
  have right : ∀ c, o * p a 0 < o * p c 0 → p c 1 = p f 1 → c = b := fun c h1 h2 => by
    rcases T.all c (T.xa.trans h1) with h | h | h | h
    · rw [h] at h2; exact absurd h2 fu.ne'
    · rw [h] at h1; exact absurd h1 (lt_irrefl _)
    · exact h
    · rw [h, le] at h2; exact absurd h2 B.lf.ne'
  rcases sixGoalHiddenOut_move B V ho T.xa T.ae with h | ⟨-, h1, ⟨c, h2, h3⟩, h4⟩ | ⟨sf, -, ⟨c, h2, h3⟩, h4⟩ | ⟨nf, sz, -, se, h1, h2⟩ | ⟨nf, nz, a', c, K, xc, lc, -, xa'⟩
  · exact Or.inl h
  · have cb := right c h2 h3
    rw [cb] at h2 h3
    exact Or.inr (Or.inl ⟨h1, h2, h3, by rw [← h1]; exact h4.1, sixGoalHiddenOut_sunk h4⟩)
  · exfalso
    rw [right c h2 h3] at h2
    by_cases sz : SeesOpaque p a z
    · exact absurd (h4 z (B.nz T.xa).symm sz) (not_le.2 B.lf)
    obtain ⟨k, k1, k2, k3, -⟩ := sixGoalHiddenOut_hidz V.hp T.xa sz
    rcases T.all k k1 with h | h | h | h <;> rw [h] at k2
    · exact absurd (h4 k (fun h' => by rw [← h', h] at k2; exact lt_irrefl _ k2) k3) (by rw [h]; exact not_le.2 fu)
    · exact lt_irrefl _ k2
    · linarith
    · linarith [T.ae]
  · exact Or.inr (Or.inr ⟨nf, sz, se, h1, h2⟩)
  · exfalso
    obtain ⟨k, k', kk, ⟨k1, k2, sk, -⟩, k1', k2', -⟩ := sixGoalHiddenOut_both B V.hp T.xa la nf nz
    have hc : c = e := by
      have h1 := T.all k k1
      have h2 := T.all k' k1'
      rcases T.all c (T.xa.trans xc) with h | h | h | h
      · rw [h] at xc; linarith
      · rw [h] at xc; exact absurd xc (lt_irrefl _)
      · rw [h] at xc
        have e1 : k = u := by
          rcases h1 with h | h | h | h <;> rw [h] at k2
          · exact h
          · exact absurd k2 (lt_irrefl _)
          · linarith
          · linarith [T.ae]
        have e2 : k' = u := by
          rcases h2 with h | h | h | h <;> rw [h] at k2'
          · exact h
          · exact absurd k2' (lt_irrefl _)
          · linarith
          · linarith [T.ae]
        exact absurd (e1.trans e2.symm) kk
      · exact h
    rw [hc, le] at lc
    have : o * p a' 0 ≤ o * p k 0 := by
      rcases K.left k (fun h => by rw [h] at k2; exact lt_irrefl _ k2) sk with h | ⟨h, -⟩
      · exact h.le
      · rw [h]
    exact absurd lc (B.low a' (B.nz xa') fun h => by rw [h] at this; linarith [T.ae]).ne

variable (H : SixGoalHiddenOutHigh o p z f e u a b)
include H

theorem SixGoalHiddenOutHigh.one (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : SixGoalHiddenOutOne o p z f e a b (q a) := by
  have hw := H.ca.half H.team.xa
  rcases sixGoalHiddenOut_kinds H.base H.team H.le H.fu H.la V ho with h | h | ⟨nf, -, -, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hC : (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0)
  · rcases h2 hC with h | ⟨h3, h4, -, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nf, h3, h4 (by linarith), h5⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨nf, hC, h3, h5, Or.inl h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨nf, hC, h3.le, fun k k1 k2 k3 k4 => (h4 k k1 k2 k3 k4).le, Or.inr ⟨h3, h4⟩⟩)))
  obtain ⟨t1, t2, -⟩ := h1
  rcases lt_or_gt_of_ne hC with h | h
  · rcases t2 h with h' | ⟨a1, a2, -, a4, a5⟩
    · exact Or.inl h'
    refine Or.inr (Or.inr (Or.inl ⟨nf, h, a1, a2 (by linarith), a4, ?_⟩))
    rcases a5 with a5 | ⟨k, k1, k2, -⟩ | ⟨-, k, -, k2, k3⟩
    · exact Or.inl a5
    · exact Or.inr (Or.inl ⟨k, k1, k2⟩)
    · exact Or.inr (Or.inr ⟨k, k2, k3⟩)
  · exact Or.inl (t1 h)

end Places

section High

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- A robot in the column of the closest robot `u` rests if it is higher than `f`. -/
theorem sixGoalHiddenOut_tie (B : SixGoalFourBase o p z f e) (T : SixGoalHiddenOutTeam o p z e u a b) (la : o * p u 0 ≤ o * p a 0) (lb : o * p u 0 ≤ o * p b 0) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (hi : o * p z 0 < o * p i 0) (ie : o * p i 0 < o * p e 0) (h : o * p i 0 ≤ o * p u 0) (fi : p f 1 < p i 1) : q i = p i := by
  refine sixGoalHidden_rest B V ho hi (fun h => by rw [h] at ie; exact lt_irrefl _ ie) (sixGoalHiddenOut_first B V.hp hi fun k hk => ?_).1 fi
  rcases T.all k hk with h' | h' | h' | h' <;> rw [h']
  · exact h
  · exact h.trans la
  · exact h.trans lb
  · exact ie.le

/-- With short moves `u` stays the closest robot. -/
theorem sixGoalHiddenOut_stay (B : SixGoalFourBase o p z f e) (T : SixGoalHiddenOutTeam o p z e u a b) (la : o * p u 0 ≤ o * p a 0) (lb : o * p u 0 ≤ o * p b 0) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (hu : q u = p u) (hf : q f = p f) (hi : o * p z 0 < o * p i 0) (ie : o * p i 0 < o * p e 0) (ui : o * p u 0 ≤ o * p i 0) (ti : o * p u 0 = o * p i 0 → p f 1 < p i 1) (ni : SixGoalHiddenNear p i (q i)) :
    o * q u 0 ≤ o * q i 0 ∧ (o * q u 0 = o * q i 0 → q f 1 < q i 1) := by
  rcases lt_or_eq_of_le ui with h | h
  · have := sixGoalHiddenOut_order ho (sixGoalHiddenOut_rest (p := p) u) ni h
    rw [hu]; exact ⟨this.le, fun h' => absurd h' this.ne⟩
  · have hq : q i = p i := sixGoalHiddenOut_tie B T la lb V ho hi ie h.ge (ti h)
    rw [hu, hq, hf]; exact ⟨h.le, ti⟩

variable (H : SixGoalHiddenOutHigh o p z f e u a b)
include H

/-- The closest robot rests. -/
theorem SixGoalHiddenOutHigh.closest (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : q u = p u := by
  have T := H.team
  exact sixGoalHiddenOut_tie H.base T H.la H.lb V ho T.xu T.ue le_rfl H.fu

/-- Who hides `f` from `a`. -/
theorem SixGoalHiddenOutHigh.hid (hp : Function.Injective p) (no : ¬ SeesOpaque p a f) : ∃ k, (k = u ∨ (k = b ∧ o * p b 0 < o * p a 0)) ∧ o * p k 0 < o * p a 0 ∧ SeesOpaque p a k ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p a 1 - p k 1 = t * (p a 1 - p f 1) ∧ o * p a 0 - o * p k 0 = t * (o * p a 0 - o * p f 0) := by
  have T := H.team
  obtain ⟨k, k1, k2, k3, k4⟩ := sixGoalHiddenOut_hid H.base hp T.xa no
  refine ⟨k, ?_, k2, k3, k4⟩
  rcases T.all k k1 with h | h | h | h
  · exact Or.inl h
  · rw [h] at k2; exact absurd k2 (lt_irrefl _)
  · exact Or.inr ⟨h, by rw [h] at k2; exact k2⟩
  · rw [h] at k2; linarith [T.ae]

/-- If `b` is not closer to `z`, only `u` hides `f` from `a`, and `a` is higher than `f`. -/
theorem SixGoalHiddenOutHigh.hidu (hp : Function.Injective p) (no : ¬ SeesOpaque p a f) (ab : o * p a 0 ≤ o * p b 0) :
    o * p u 0 < o * p a 0 ∧ p f 1 < p a 1 ∧ (p a 1 - p f 1) * (o * p u 0 - o * p f 0) = (p u 1 - p f 1) * (o * p a 0 - o * p f 0) := by
  obtain ⟨k, k1, k2, -, t, t0, t1, e1, e2⟩ := H.hid hp no
  rcases k1 with rfl | ⟨-, h⟩
  swap
  · linarith
  have fu := H.fu
  refine ⟨k2, by nlinarith, ?_⟩
  have h1 : p k 1 - p f 1 = (1 - t) * (p a 1 - p f 1) := by linear_combination -e1
  have h2 : o * p k 0 - o * p f 0 = (1 - t) * (o * p a 0 - o * p f 0) := by linear_combination -e2
  rw [h1, h2]; ring

/-- What a move that is no far move does to the numbers. -/
theorem SixGoalHiddenOutHigh.cat (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z) (hf : q f = p f) (hu : q u = p u) (na : SixGoalHiddenNear p a (q a)) (nb : SixGoalHiddenNear p b (q b))
    (ea : q a = p a ∨ ¬ (¬ SeesOpaque p a f ∧ (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0) ∧ ¬ (o * q a 0 < o * p a 0 ∧ (p z 1 - q a 1) ^ 2 = (o * q a 0 - o * p z 0) * (o * p e 0 - o * q a 0)))) :
    SixGoalHiddenOutCat o q z f u a b (o * p e 0) := by
  have B := H.base
  have T := H.team
  have hp := V.hp
  have xa := T.xa
  have xf := B.xf
  have za := (sixGoalHiddenOut_near ho na).2 z xa
  obtain ⟨za1, za2⟩ := abs_lt.1 (show |o * q a 0 - o * p a 0| < (o * p a 0 - o * p z 0) / 3 by linarith)
  have lt1 : o * p a 0 < o * p b 0 → o * q a 0 < o * q b 0 := sixGoalHiddenOut_order ho na nb
  have lt2 : o * p b 0 < o * p a 0 → o * q b 0 < o * q a 0 := sixGoalHiddenOut_order ho nb na
  have one := H.one V ho
  -- in one column at most one of the two moves
  have tie : o * p a 0 = o * p b 0 → q a = p a ∨ (¬ SeesOpaque p a f ∧ q b = p b) := fun h => by
    rcases one with h1 | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact absurd h1 h.not_lt
    all_goals
      refine Or.inr ⟨h1, ?_⟩
      obtain ⟨u1, u2, u3⟩ := H.hidu hp h1 h.le
      have key : ¬ SeesOpaque p b f → False := fun h2 => by
        obtain ⟨u1', u2', u3'⟩ := H.swap.hidu hp h2 h.ge
        have h3 : (p a 1 - p b 1) * (o * p u 0 - o * p f 0) = 0 := by rw [← h] at u3'; linear_combination u3 - u3'
        have h4 := (mul_eq_zero.1 h3).resolve_right (by linarith [T.xu] : (0 : ℝ) < _).ne'
        exact T.ab (hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith)))
      rcases H.swap.one V ho with h2 | ⟨-, h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact h2
      · exact absurd h2 h.le.not_gt
      all_goals exact (key h2).elim
  unfold SixGoalHiddenOutCat
  rw [hz, hf, hu]
  have C := H.ca
  unfold SixGoalHiddenOutCat at C
  rcases one with h1 | ⟨h1, h2, h3, h4, -⟩ | ⟨nf, h1, h2, h3, -, h5⟩ | ⟨nf, h1, h2, -⟩ | ⟨nf, h1, h2, -⟩
  · -- `a` rests
    rw [h1] at lt1 lt2 ⊢
    have gt : o * p a 0 < o * q b 0 → o * p a 0 ≠ o * p b 0 → o * p a 0 < o * p b 0 := fun h h' => by
      by_contra h''
      exact lt_asymm h (lt2 (lt_of_le_of_ne (not_lt.1 h'') h'.symm))
    rcases C with C | ⟨C, C1, C2⟩ | ⟨C, ⟨C1, C2⟩ | ⟨C1, C2⟩⟩
    · exact Or.inl C
    · refine Or.inr (Or.inl ⟨C, fun h => ?_, fun h => C2 (gt h C1)⟩)
      rcases lt_or_gt_of_ne C1 with h' | h'
      · exact (lt1 h').ne h
      · exact (lt2 h').ne h.symm
    · exact Or.inr (Or.inr ⟨C, Or.inl ⟨lt1 C1, C2⟩⟩)
    · exact Or.inr (Or.inr ⟨C, Or.inr ⟨lt2 C1, C2⟩⟩)
  · -- `a` sinks from the level of `f`
    refine Or.inr (Or.inr ⟨?_, Or.inl ⟨lt1 h2, h4⟩⟩)
    rcases C with C | ⟨C, -⟩ | ⟨-, ⟨-, C⟩ | ⟨C, -⟩⟩
    · linarith
    · linarith
    · exact absurd h1 C.ne
    · linarith
  · -- `a` goes down from inside
    have left : o * p a 0 ≤ o * p b 0 → (p a 1 - p f 1) * (o * p u 0 - o * p f 0) = (p u 1 - p f 1) * (o * p a 0 - o * p f 0) ∧ p f 1 < p a 1 := fun h => ⟨(H.hidu hp nf h).2.2, (H.hidu hp nf h).2.1⟩
    rcases C with C | ⟨C, C1, C2⟩ | ⟨C, ⟨C1, C2⟩ | ⟨C1, C2⟩⟩
    · refine Or.inr (Or.inl ⟨by linarith, fun h => ?_, fun h => ?_⟩)
      · rcases lt_trichotomy (o * p a 0) (o * p b 0) with h' | h' | h'
        · exact (lt1 h').ne h
        · rcases tie h' with h'' | ⟨-, h''⟩
          · rw [h''] at h3; exact lt_irrefl _ h3
          · rw [h''] at h; linarith
        · exact (lt2 h').ne h.symm
      · have ab : o * p a 0 < o * p b 0 := by
          by_contra h'
          rcases lt_or_eq_of_le (not_lt.1 h') with h' | h'
          · exact lt_asymm h (lt2 h')
          · rcases tie h'.symm with h'' | ⟨-, h''⟩
            · rw [h''] at h3; exact lt_irrefl _ h3
            · rw [h''] at h; linarith
        obtain ⟨l1, -⟩ := left ab.le
        have fu := H.fu
        refine (lt_of_lt_of_le (mul_lt_mul_of_pos_right (show q a 1 - p f 1 < p a 1 - p f 1 by linarith) (show 0 < o * p u 0 - o * p f 0 by linarith [T.xu])) ?_).ne
        rw [l1]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · have ba : o * p b 0 < o * p a 0 := by
        rcases lt_or_gt_of_ne C1 with h | h
        · exact absurd (left h.le).1 (C2 h)
        · exact h
      refine Or.inr (Or.inr ⟨by linarith, Or.inr ⟨lt2 ba, ?_⟩⟩)
      rcases h5 with h5 | ⟨k, k1, k2⟩ | ⟨k, k1, k2⟩
      · exact h5.ge
      · exfalso
        have k2' : o * p k 0 = o * p a 0 := by rw [k2]
        rcases T.all k (by rw [k2']; exact xa) with h | h | h | h
        · rw [h] at k2'; linarith [H.lb]
        · exact k1 h
        · rw [h] at k2'; linarith
        · rw [h] at k2'; linarith [T.ae]
      · exfalso
        rcases T.all k (xa.trans k2) with h | h | h | h
        · rw [h] at k2; linarith [H.lb]
        · rw [h] at k2; exact lt_irrefl _ k2
        · rw [h] at k2; linarith
        · rw [h, H.le] at k1
          exact (B.low a (B.nz xa) fun h => by have := T.ae; rw [h] at this; exact lt_irrefl _ this).ne k1.symm
    · exact absurd (left C1.le).2 (not_lt.2 C2.le)
    · exact absurd h1 (not_lt.2 C2)
  · -- `a` shifts along the circle
    have ne : q a ≠ p a := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    rcases C with C | ⟨C, C1, C2⟩ | ⟨C, ⟨C1, C2⟩ | ⟨C1, C2⟩⟩
    · exact Or.inl (by linarith)
    · have ba : o * p b 0 < o * p a 0 := by
        rcases lt_or_gt_of_ne C1 with h | h
        · exact absurd (H.hidu hp nf h.le).2.2 (C2 h)
        · exact h
      exact Or.inr (Or.inl ⟨by linarith, (lt2 ba).ne', fun h => absurd h (lt_asymm (lt2 ba))⟩)
    · exact absurd (H.hidu hp nf C1.le).2.1 (not_lt.2 C2.le)
    · exact Or.inr (Or.inr ⟨by linarith, Or.inr ⟨lt2 C1, h1.ge⟩⟩)
  · -- a far move or a dive
    rcases ea with h | h
    · -- as in the first case: nothing has changed
      rw [h] at lt1 lt2 ⊢
      rcases C with C | ⟨C, C1, C2⟩ | ⟨C, ⟨C1, C2⟩ | ⟨C1, C2⟩⟩
      · exact Or.inl C
      · have ba : o * p b 0 < o * p a 0 := by
          rcases lt_or_gt_of_ne C1 with h | h
          · exact absurd (H.hidu hp nf h.le).2.2 (C2 h)
          · exact h
        exact Or.inr (Or.inl ⟨C, (lt2 ba).ne', fun h => absurd h (lt_asymm (lt2 ba))⟩)
      · exact absurd (H.hidu hp nf C1.le).2.1 (not_lt.2 C2.le)
      · exact Or.inr (Or.inr ⟨C, Or.inr ⟨lt2 C1, C2⟩⟩)
    · push Not at h
      obtain ⟨h3, h4⟩ := h nf h1
      have ne : q a ≠ p a := fun h => by rw [h] at h3; exact lt_irrefl _ h3
      rcases C with C | ⟨C, C1, C2⟩ | ⟨C, ⟨C1, C2⟩ | ⟨C1, C2⟩⟩
      · exact Or.inl (by linarith)
      · have ba : o * p b 0 < o * p a 0 := by
          rcases lt_or_gt_of_ne C1 with h | h
          · exact absurd (H.hidu hp nf h.le).2.2 (C2 h)
          · exact h
        exact Or.inr (Or.inl ⟨by linarith, (lt2 ba).ne', fun h => absurd h (lt_asymm (lt2 ba))⟩)
      · exact absurd (H.hidu hp nf C1.le).2.1 (not_lt.2 C2.le)
      · exact Or.inr (Or.inr ⟨by linarith, Or.inr ⟨lt2 C1, h4.ge⟩⟩)

set_option maxHeartbeats 1000000 in
/-- **The far move**: if `a` leaves the circle or goes far along it, `b` is the robot that hides `f` from it, and the situation is the one of `SixGoalHiddenOutJump`. -/
theorem SixGoalHiddenOutHigh.far (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z) (hf : q f = p f) (hu : q u = p u) (nf : ¬ SeesOpaque p a f)
    (ca : (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0)) (cq : (p z 1 - q a 1) ^ 2 ≤ (o * q a 0 - o * p z 0) * (o * p e 0 - o * q a 0))
    (see : ∀ k, k ≠ a → k ≠ z → k ≠ e → SeesOpaque p a k → (p z 1 - p k 1) ^ 2 ≤ (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0))
    (how : SixGoalHiddenNear p a (q a) ∨ ((p z 1 - q a 1) ^ 2 = (o * q a 0 - o * p z 0) * (o * p e 0 - o * q a 0) ∧
      ∀ k, k ≠ a → k ≠ z → k ≠ e → SeesOpaque p a k → (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0))) :
    q b = p b ∧ SixGoalHiddenOutJump o q z f u b a (o * p e 0) := by
  have B := H.base
  have T := H.team
  have hp := V.hp
  have xa := T.xa
  have xb := T.xb
  have xu := T.xu
  have xf := B.xf
  have lf := B.lf
  have fu := H.fu
  have hw := H.ca.half xa
  have hwb := H.cb.half xb
  have ne : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have la := B.low a (B.nz xa) (ne T.ae)
  have lb := B.low b (B.nz xb) (ne T.be)
  have lu := B.low u (B.nz xu) (ne T.ue)
  -- a robot of the closed disc that is closer to `z` is higher than `a`
  have up : ∀ k, o * p z 0 < o * p k 0 → o * p k 0 < o * p a 0 → p k 1 < p z 1 → (p z 1 - p k 1) ^ 2 ≤ (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0) → p a 1 < p k 1 := fun k h1 h2 h3 h4 => by
    have h5 : (p z 1 - p k 1) ^ 2 < (p z 1 - p a 1) ^ 2 := by
      rw [ca]; refine h4.trans_lt ?_
      nlinarith [mul_pos (sub_pos.2 h2) (show 0 < (o * p e 0 - o * p z 0) - (o * p a 0 - o * p z 0) - (o * p k 0 - o * p z 0) by linarith)]
    linarith [lt_of_pow_lt_pow_left₀ 2 (by linarith) h5]
  obtain ⟨k, k1, k2, k3, t, t0, t1, e1, e2⟩ := H.hid hp nf
  have kz : k ≠ z ∧ k ≠ e ∧ o * p z 0 < o * p k 0 ∧ p k 1 < p z 1 := by
    rcases k1 with h | ⟨h, -⟩ <;> rw [h]
    · exact ⟨B.nz xu, ne T.ue, xu, lu⟩
    · exact ⟨B.nz xb, ne T.be, xb, lb⟩
  have h1 := up k kz.2.2.1 k2 kz.2.2.2 (see k (ne k2) kz.1 kz.2.1 k3)
  have af : p a 1 < p f 1 := by
    by_contra h
    nlinarith [mul_nonneg t0.le (sub_nonneg.2 (not_lt.1 h))]
  have kf : p k 1 < p f 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 af)]
  obtain ⟨rfl, ba⟩ : k = b ∧ o * p b 0 < o * p a 0 := by
    rcases k1 with h | h
    · rw [h] at kf; exact absurd kf (lt_asymm fu)
    · exact h
  have ub : o * p u 0 < o * p k 0 := lt_of_le_of_ne H.lb fun h => lt_asymm kf (H.tb h)
  -- `u` is in sight
  have su : SeesOpaque p a u := by
    by_contra hno
    obtain ⟨j, j1, j2, j3, j4, -, h5, t', t0', t1', e1'⟩ := sixGoalHidden_hider (o := o) hp (ub.trans ba) hno
    have jk : j = k := by
      rcases T.all j (xu.trans j3) with h | h | h | h
      · exact absurd h j2
      · exact absurd h j1
      · exact h
      · rw [h] at j4; linarith [T.ae]
    rw [jk] at h5 e1'
    have e2' : o * p a 0 - o * p k 0 = t' * (o * p a 0 - o * p u 0) := by
      refine mul_right_cancel₀ (show p a 1 - p u 1 ≠ 0 by linarith) ?_
      rw [h5, e1']; ring
    have h6 : t < t' := by
      by_contra h
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ o * p a 0 - o * p u 0 by linarith), mul_pos t0 (show 0 < o * p u 0 - o * p f 0 by linarith)]
    linarith [mul_pos (sub_pos.2 h6) (sub_pos.2 af), mul_pos t0' (sub_pos.2 fu), e1.symm.trans e1']
  have cu := le_antisymm (see u T.ua (B.nz xu) (ne T.ue) su) H.out
  have ck := see k (ne ba) kz.1 kz.2.1 k3
  -- `k` rests
  have sk : SeesOpaque p k f := by
    by_contra hno
    exact lt_asymm kf (H.swap.hidu hp hno ba.le).2.1
  have hk : q k = p k := by
    rcases H.swap.one V ho with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h kf.ne
    all_goals exact absurd sk h
  refine ⟨hk, ?_⟩
  have F : p k 1 - p f 1 = (1 - t) * (p a 1 - p f 1) ∧ o * p k 0 - o * p f 0 = (1 - t) * (o * p a 0 - o * p f 0) := ⟨by linear_combination -e1, by linear_combination -e2⟩
  -- the columns
  have cols : o * q a 0 ≠ o * p u 0 ∧ o * q a 0 ≠ o * p k 0 := by
    rcases how with h | ⟨h, h'⟩
    · have r := sixGoalHiddenOut_rest (p := p)
      exact ⟨(sixGoalHiddenOut_order ho (r u) h (ub.trans ba)).ne', (sixGoalHiddenOut_order ho (r k) h ba).ne'⟩
    · have key : ∀ i, i ≠ a → q i = p i → p i 1 < p z 1 → (p z 1 - p i 1) ^ 2 = (o * p i 0 - o * p z 0) * (o * p e 0 - o * p i 0) → o * q a 0 ≠ o * p i 0 := fun i ia hi li ci h3 => by
        rw [h3, ← ci] at h
        have qa : q a 1 ≤ p z 1 := by rw [V.eq]; exact sixGoalFewRounds_below V.ch hp V.hb V.hs V.hL B.top a
        have h4 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h
        exact ia (V.hq (by rw [hi]; exact P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith)))
      exact ⟨key u T.ua hu lu cu, key k (ne ba) hk lb (h' k (ne ba) kz.1 kz.2.1 k3)⟩
  refine ⟨by rw [hz, hu]; exact cu, by rw [hz, hu]; exact H.wu, by rw [hf, hu]; exact fu, ?_, by rw [hf, hk]; exact kf, by rw [hz, hk]; exact ck, by rw [hz, hk]; exact hwb, by rw [hu, hk]; exact ub,
    by rw [hz]; exact cq, by rw [hu]; exact cols.1, by rw [hk]; exact cols.2, ?_⟩
  · have := H.li
    unfold SixGoalHiddenOutLine at this ⊢
    rw [hz, hf, hu]; exact this
  rw [hz, hf, hk]
  rcases lt_or_eq_of_le ck with h | h
  · right
    refine ⟨h, ?_⟩
    rcases how with h' | ⟨-, h'⟩
    · have := sixGoalHiddenOut_order ho (sixGoalHiddenOut_rest (p := p) k) h' ba; exact this
    · exact absurd (h' k (ne ba) kz.1 kz.2.1 k3) h.ne
  · exact Or.inl ⟨h, o * p a 0, p a 1, 1 - t, ca.le, by linarith, by linarith, F.2, F.1⟩

end High

section Step

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- A round without a departure: `z` and `f` rest and Base lasts, or Dead holds. -/
theorem sixGoalHiddenOut_settle (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : ¬ FiveLosses.DepartsAt o p q) :
    (q z = p z ∧ q f = p f ∧ SixGoalFourBase o q z f e) ∨ SixGoalFourDead o q z f := by
  rcases B.next V hL' ho hd with ⟨hz, B'⟩ | H
  swap
  · exact Or.inr (Or.inr H)
  refine Or.inl ⟨hz, (sixGoalHidden_single B V ho).resolve_right fun h => ?_, B'⟩
  have := B'.lf
  rw [h, hz] at this; exact lt_irrefl _ this

/-- **An end on the level of `z` rests or goes at least four times as far out.** -/
theorem sixGoalHiddenOut_grow (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) (hd : ¬ FiveLosses.DepartsAt o p q)
    (xu : o * p z 0 < o * p u 0) (ue : o * p u 0 < o * p e 0) : q e = p e ∨ (q e 1 = p z 1 ∧ 4 * (o * p e 0 - o * p z 0) ≤ o * q e 0 - o * p z 0) := by
  have xe := B.xe
  have ez := B.nz xe
  have ne : u ≠ e := fun h => by rw [h] at ue; exact lt_irrefl _ ue
  by_cases he : q e = p e
  · exact Or.inl he
  right
  have lq : q e 1 = p z 1 := by
    rw [← le]
    rcases V.round.top o e ho V.hb B.he (fun ⟨j, h⟩ => not_le.2 h (by rw [le]; exact B.top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd h' he
    · exact h'
    · exact absurd ⟨e, B.he, h'⟩ hd
  have sz : SeesOpaque p e z := by
    by_contra hno
    obtain ⟨k, k1, k2, x1, x2, -, t, t0, t1, -, e1⟩ := sixGoalSteep_hider (o := -o) V.hp (by linarith) hno
    have hk := B.low k k2 k1
    rw [le] at e1
    nlinarith
  obtain ⟨k, ke, sk, t, t0, -, -, e1⟩ := Distinct.exists_sees V.hp ne
  have kz : z ≠ k := fun h => by
    rw [← h, le, sub_self] at e1
    have := B.low u (B.nz xu) ne
    exact (mul_neg_of_pos_of_neg t0 (sub_neg.2 this)).ne e1.symm
  refine ⟨lq, ?_⟩
  have K := fiveFourWhole_turn (χ := χ) (m := m) (col := col) V.hp V.hb ho B.he ez.symm (τ := τ) V.hs
  rw [← V.eq] at K
  rcases K with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h he
  · exact absurd ⟨e, B.he, h⟩ hd
  have h1 := h z k ez.symm ke kz sz sk
  have h2 : o * p e 0 - o * p z 0 ≤ |p e 0 - p z 0| := by
    rcases ho with rfl | rfl
    · linarith [le_abs_self (p e 0 - p z 0)]
    · linarith [neg_abs_le (p e 0 - p z 0)]
  linarith [abs_nonneg (p e 1 - p z 1)]

/-- The side after a round in which `z` rests. -/
theorem SixGoalHiddenOutTeam.next (T : SixGoalHiddenOutTeam o p z e u a b) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z)
    (hu : o * q u 0 < o * q e 0) (ha : o * q a 0 < o * q e 0) (hb : o * q b 0 < o * q e 0) : SixGoalHiddenOutTeam o q z e u a b := by
  have S := V.stay B.top hz
  exact ⟨S o ho u T.xu, S o ho a T.xa, S o ho b T.xb, hu, ha, hb, T.ua, T.ub, T.ab, fun i hi => T.all i (S.back (sixGoalFour_col B.one B.xf) ho hi)⟩

/-- The margin of a robot `g` of the old closed disc in the new, four times as wide disc. -/
theorem sixGoalHiddenOut_margin {v Q W W' : ℝ} {F : Prop} (v0 : 0 < v) (Q0 : 0 ≤ Q) (h : Q ^ 2 ≤ v * (W - v)) (hW : 4 * W ≤ W') : SixGoalFourNum v Q W' F := by
  have vW : v ≤ W := by nlinarith [sq_nonneg Q]
  have h1 : Q ≤ W / 2 := by nlinarith [sq_nonneg (2 * v - W)]
  refine sixGoalFour_num v0 Q0 (by linarith) ?_
  nlinarith [mul_nonneg v0.le (sub_nonneg.2 h1), mul_nonneg v0.le (sub_nonneg.2 hW), mul_pos v0 (v0.trans_le vW)]

/-- **The end has just come to the level of `z`, or gone further out**: everybody else is at most a quarter as far out.  Then the state is `High` or `Firm`. -/
theorem sixGoalHiddenOut_enter (B : SixGoalFourBase o p z f e) (T : SixGoalHiddenOutTeam o p z e u a b) (le : p e 1 = p z 1) (fu : p f 1 < p u 1) (la : o * p u 0 ≤ o * p a 0) (lb : o * p u 0 ≤ o * p b 0)
    (ta : o * p u 0 = o * p a 0 → p f 1 < p a 1) (tb : o * p u 0 = o * p b 0 → p f 1 < p b 1) (li : SixGoalHiddenOutLine o p z f u (o * p e 0 - o * p z 0))
    (wu : 4 * (o * p u 0 - o * p z 0) ≤ o * p e 0 - o * p z 0) (wa : 4 * (o * p a 0 - o * p z 0) ≤ o * p e 0 - o * p z 0) (wb : 4 * (o * p b 0 - o * p z 0) ≤ o * p e 0 - o * p z 0) :
    SixGoalHiddenOutHigh o p z f e u a b ∨ SixGoalHiddenOutFirm o p z f e u a b := by
  by_cases h : (p z 1 - p u 1) ^ 2 < (o * p u 0 - o * p z 0) * (o * p e 0 - o * p u 0)
  · exact Or.inr ⟨B, T, le, fu, la, lb, ta, tb, h⟩
  · exact Or.inl ⟨B, T, le, fu, la, lb, ta, tb, wu, li, not_lt.1 h, Or.inl wa, Or.inl wb⟩

/-- **From `High` no end goes inwards**: nobody is beyond the middle column. -/
theorem SixGoalHiddenOutHigh.stays (H : SixGoalHiddenOutHigh o p z f e u a b) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := fun hd => by
  obtain ⟨-, h, G⟩ := H.base.go V ho hd
  have xe := H.base.xe
  have x1 := G.x1
  have x2 := G.x2
  rcases H.team.all h (by linarith) with h' | h' | h' | h'
  · rw [h'] at x2; linarith [H.wu, H.team.xu]
  · rw [h'] at x2; linarith [H.ca.half H.team.xa]
  · rw [h'] at x2; linarith [H.cb.half H.team.xb]
  · exact G.he h'

/-- Either the move of `a` is short and harmless, or it is the far move. -/
theorem SixGoalHiddenOutHigh.split (H : SixGoalHiddenOutHigh o p z f e u a b) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z = p z) (hf : q f = p f) (hu : q u = p u) :
    (SixGoalHiddenNear p a (q a) ∧ (SixGoalHiddenNear p b (q b) → SixGoalHiddenOutCat o q z f u a b (o * p e 0))) ∨ (q b = p b ∧ SixGoalHiddenOutJump o q z f u b a (o * p e 0)) := by
  rcases H.one V ho with h | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have na : SixGoalHiddenNear p a (q a) := by rw [h]; exact sixGoalHiddenOut_rest a
    exact Or.inl ⟨na, fun nb => H.cat V ho hz hf hu na nb (Or.inl h)⟩
  · exact Or.inl ⟨h5, fun nb => H.cat V ho hz hf hu h5 nb (Or.inr fun h => absurd (H.hidu V.hp h.1 h2.le).2.1 h1.not_gt)⟩
  · exact Or.inl ⟨h5, fun nb => H.cat V ho hz hf hu h5 nb (Or.inr fun h => h2.ne h.2.1)⟩
  · exact Or.inl ⟨h4, fun nb => H.cat V ho hz hf hu h4 nb (Or.inr fun h => h.2.2 ⟨h3, h2⟩)⟩
  · exact Or.inr (H.far V ho hz hf hu h1 h2 h3 h4 h5)

/-- The state after the far move. -/
structure SixGoalHiddenOutGone (o : ℝ) (p : Config n) (z f e u a b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e u a b
  le : p e 1 = p z 1
  jump : SixGoalHiddenOutJump o p z f u a b (o * p e 0)

/-- **When the end goes further out after a far move, the closest robot is a marker.** -/
theorem SixGoalHiddenOutJump.dead (J : SixGoalHiddenOutJump o p z f u a b w) (B : SixGoalFourBase o p z f e) (T : SixGoalHiddenOutTeam o p z e u a b) (le : p e 1 = p z 1) (hw : 4 * (w - o * p z 0) ≤ o * p e 0 - o * p z 0) :
    SixGoalFourDead o p z f := by
  have key : ∀ g, o * p z 0 < o * p g 0 → g ≠ e → (∀ i, o * p z 0 < o * p i 0 → i ≠ g → o * p g 0 < o * p i 0) → (p z 1 - p g 1) ^ 2 ≤ (o * p g 0 - o * p z 0) * (w - o * p g 0) → SixGoalFourDead o p z f := fun g g1 g2 g3 g4 =>
    Or.inl ⟨e, g, B, g1, g2, g3, _, Or.inr ⟨le, rfl⟩, sixGoalHiddenOut_margin (sub_pos.2 g1) (sub_nonneg.2 (B.top g)) (by rw [show w - o * p z 0 - (o * p g 0 - o * p z 0) = w - o * p g 0 by ring]; exact g4) hw⟩
  rcases lt_or_gt_of_ne J.bu with h | h
  · refine key b T.xb (fun h => by have := T.be; rw [h] at this; exact lt_irrefl _ this) (fun i hi ib => ?_) J.cb
    rcases T.all i hi with h' | h' | h' | h'
    · rw [h']; exact h
    · rw [h']; exact h.trans J.ua
    · exact absurd h' ib
    · rw [h']; exact T.be
  · refine key u T.xu (fun h => by have := T.ue; rw [h] at this; exact lt_irrefl _ this) (fun i hi ib => ?_) J.cu.le
    rcases T.all i hi with h' | h' | h' | h'
    · exact absurd h' ib
    · rw [h']; exact J.ua
    · rw [h']; exact h
    · rw [h']; exact T.ue

/-- **The step from `High`.** -/
theorem SixGoalHiddenOutHigh.next (H : SixGoalHiddenOutHigh o p z f e u a b) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) :
    SixGoalHiddenOutHigh o q z f e u a b ∨ SixGoalHiddenOutFirm o q z f e u a b ∨ SixGoalHiddenOutGone o q z f e u a b ∨ SixGoalHiddenOutGone o q z f e u b a ∨ SixGoalFourDead o q z f := by
  have B := H.base
  have T := H.team
  have hd := H.stays V ho
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hu := H.closest V ho
  have xe := B.xe
  have S := V.stay B.top hz
  -- the end
  obtain ⟨le', grow⟩ : q e 1 = q z 1 ∧ (q e = p e ∨ 4 * (o * p e 0 - o * p z 0) ≤ o * q e 0 - o * p z 0) := by
    rcases sixGoalHiddenOut_grow B V ho H.le hd T.xu T.ue with h | ⟨h1, h2⟩
    · exact ⟨by rw [h, hz]; exact H.le, Or.inl h⟩
    · exact ⟨by rw [hz]; exact h1, Or.inr h2⟩
  have out : o * p e 0 ≤ o * q e 0 := by
    rcases grow with h | h
    · rw [h]
    · linarith
  have str : ∀ i, i ≠ e → o * q i 0 < o * q e 0 := fun i ie => fiveGoal_strict B'.he (fun j => by rw [le']; exact B'.top j) ie
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have T' : SixGoalHiddenOutTeam o q z e u a b := T.next B V ho hz (str u (nn T.ue)) (str a (nn T.ae)) (str b (nn T.be))
  have gone : ∀ {a b}, SixGoalHiddenOutTeam o q z e u a b → SixGoalHiddenOutJump o q z f u a b (o * p e 0) → SixGoalHiddenOutGone o q z f e u a b ∨ SixGoalFourDead o q z f := fun {a b} T' J => by
    rcases grow with h | h
    · exact Or.inl ⟨B', T', le', by rw [h]; exact J⟩
    · exact Or.inr (J.dead B' T' le' (by rw [hz]; exact h))
  rcases H.split V ho hz hf hu with ⟨na, ca⟩ | ⟨-, J⟩
  swap
  · rcases gone T'.swap J with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases H.swap.split V ho hz hf hu with ⟨nb, cb⟩ | ⟨-, J⟩
  swap
  · rcases gone T' J with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have ca := ca nb
  have cb := cb na
  obtain ⟨la, ta⟩ := sixGoalHiddenOut_stay B T H.la H.lb V ho hu hf T.xa T.ae H.la H.ta na
  obtain ⟨lb, tb⟩ := sixGoalHiddenOut_stay B T H.la H.lb V ho hu hf T.xb T.be H.lb H.tb nb
  have fu : q f 1 < q u 1 := by rw [hf, hu]; exact H.fu
  have li : SixGoalHiddenOutLine o q z f u (o * p e 0 - o * p z 0) := by
    have := H.li
    unfold SixGoalHiddenOutLine at this ⊢
    rw [hz, hf, hu]; exact this
  rcases grow with h | h
  · left
    refine ⟨B', T', le', fu, la, lb, ta, tb, by rw [hu, hz, h]; exact H.wu, by rw [hz, h]; exact li, by rw [hu, hz, h]; exact H.out, by rw [h]; exact ca, by rw [h]; exact cb⟩
  · have ha := ca.half T'.xa
    have hb := cb.half T'.xb
    rw [hz] at ha hb
    rcases sixGoalHiddenOut_enter B' T' le' fu la lb ta tb (li.mono fu (by rw [hz]; linarith)) (by rw [hz, hu]; linarith [H.wu, T.xu]) (by rw [hz]; linarith [T'.xa, hz ▸ T'.xa]) (by rw [hz]; linarith [hz ▸ T'.xb]) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **`Firm` lasts**, until Dead holds, and no end goes inwards. -/
theorem SixGoalHiddenOutFirm.next (H : SixGoalHiddenOutFirm o p z f e u a b) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) :
    (¬ FiveLosses.DepartsAt o p q) ∧ (¬ Level q → SixGoalHiddenOutFirm o q z f e u a b ∨ SixGoalFourDead o q z f) := by
  have B := H.base
  have T := H.team
  have hd : ¬ FiveLosses.DepartsAt o p q := fun hd => by
    obtain ⟨-, h, G⟩ := B.go V ho hd
    exact absurd (sixGoalHidden_none V.hp H.le G u) (not_le.2 H.ins)
  refine ⟨hd, fun hL' => ?_⟩
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr h
  left
  have hu : q u = p u := sixGoalHiddenOut_tie B T H.la H.lb V ho T.xu T.ue le_rfl H.fu
  obtain ⟨le', out⟩ : q e 1 = q z 1 ∧ o * p e 0 ≤ o * q e 0 := by
    rcases sixGoalHiddenOut_grow B V ho H.le hd T.xu T.ue with h | ⟨h1, h2⟩
    · exact ⟨by rw [h, hz]; exact H.le, by rw [h]⟩
    · exact ⟨by rw [hz]; exact h1, by linarith [B.xe]⟩
  have str : ∀ i, i ≠ e → o * q i 0 < o * q e 0 := fun i ie => fiveGoal_strict B'.he (fun j => by rw [le']; exact B'.top j) ie
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  -- only short moves, because `u` is strictly inside
  have near : ∀ {a b}, SixGoalHiddenOutTeam o p z e u a b → o * p u 0 ≤ o * p a 0 → SixGoalHiddenNear p a (q a) := fun {a b} T la => by
    rcases sixGoalHiddenOut_kinds B T H.le H.fu la V ho with h | h | ⟨nf, -, -, h1, h2⟩
    · rw [h]; exact sixGoalHiddenOut_rest a
    · exact h.2.2.2.2
    by_cases hC : (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0)
    · rcases h2 hC with h | h | h | h
      · rw [h]; exact sixGoalHiddenOut_rest a
      · exact h.2.2.2
      · exact h.2.1
      · exfalso
        obtain ⟨k, k1, k2, k3⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) (j := a) V.hp T.ua hC.le H.ins
        refine k3.ne (h.2 k k1 (fun h => ?_) (fun h => ?_) k2)
        · rw [h] at k3; simp at k3
        · rw [h, H.le] at k3; simp at k3
    · obtain ⟨t1, t2, -⟩ := h1
      rcases lt_or_gt_of_ne hC with h | h
      · rcases t2 h with h' | h'
        · rw [h']; exact sixGoalHiddenOut_rest a
        · exact h'.2.2.2.1
      · rw [t1 h]; exact sixGoalHiddenOut_rest a
  obtain ⟨la, ta⟩ := sixGoalHiddenOut_stay B T H.la H.lb V ho hu hf T.xa T.ae H.la H.ta (near T H.la)
  obtain ⟨lb, tb⟩ := sixGoalHiddenOut_stay B T H.la H.lb V ho hu hf T.xb T.be H.lb H.tb (near T.swap H.lb)
  refine ⟨B', T.next B V ho hz (str u (nn T.ue)) (str a (nn T.ae)) (str b (nn T.be)), le', by rw [hf, hu]; exact H.fu, la, lb, ta, tb, ?_⟩
  rw [hz, hu]
  exact H.ins.trans_le (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 T.xu).le)

end Step

section Gone

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

variable (H : SixGoalHiddenOutGone o p z f e u a b)
include H

/-- In the state after a far move `u` and `a` see `f`. -/
theorem SixGoalHiddenOutGone.sights (hp : Function.Injective p) : SeesOpaque p u f ∧ SeesOpaque p a f := by
  have B := H.base
  have T := H.team
  have J := H.jump
  have fu := J.fu
  have fa := J.fa
  have xf := B.xf
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  constructor <;> by_contra hno
  · obtain ⟨k, k1, k2, -, t, t0, t1, e1, -⟩ := sixGoalHiddenOut_hid B hp T.xu hno
    have hk : k = b := by
      rcases T.all k k1 with h | h | h | h
      · rw [h] at k2; exact absurd k2 (lt_irrefl _)
      · rw [h] at k2; exact absurd k2 (lt_asymm J.ua)
      · exact h
      · rw [h] at k2; exact absurd k2 (lt_asymm T.ue)
    rw [hk] at k2 e1
    have lb := B.low b (B.nz T.xb) (nn T.be)
    have lu := B.low u (B.nz T.xu) (nn T.ue)
    have h5 : (p z 1 - p b 1) ^ 2 < (p z 1 - p u 1) ^ 2 := by
      rw [J.cu]; refine J.cb.trans_lt ?_
      nlinarith [mul_pos (sub_pos.2 k2) (show 0 < (o * p e 0 - o * p z 0) - (o * p u 0 - o * p z 0) - (o * p b 0 - o * p z 0) by linarith [J.wu, T.xu, T.xb])]
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) h5
    nlinarith [mul_pos t0 (sub_pos.2 fu)]
  · obtain ⟨k, k1, k2, -, t, t0, t1, e1, e2⟩ := sixGoalHiddenOut_hid B hp T.xa hno
    have hk : k = b := by
      rcases T.all k k1 with h | h | h | h
      · rw [h] at e1; nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 fa)]
      · rw [h] at k2; exact absurd k2 (lt_irrefl _)
      · exact h
      · rw [h] at k2; exact absurd k2 (lt_asymm T.ae)
    rw [hk] at k2 e1 e2
    rcases J.wit with ⟨ca, x, y, t', hB, t0', t1', h1, h2⟩ | ⟨-, h⟩
    swap
    · exact lt_asymm h k2
    have d0 : 0 < 1 - (1 - t) * t' := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 t1'), mul_pos t0 t0']
    have x0 : 0 < x - o * p f 0 := by
      by_contra h
      nlinarith [mul_nonneg t0'.le (sub_nonneg.2 (not_lt.1 h)), T.xa]
    have key := sixGoalFour_convex (W := o * p e 0 - o * p z 0) (x := o * p b 0 - o * p z 0) (x' := x - o * p z 0) (y := p z 1 - p b 1) (y' := p z 1 - y) (t := t * t' / (1 - (1 - t) * t'))
      (div_pos (mul_pos t0 t0') d0) ((div_lt_one d0).2 (by nlinarith)) (J.cb.trans_eq (by ring)) (hB.trans_eq (by ring)) (Or.inl fun h => by nlinarith [mul_pos d0 x0])
    have a0 : (o * p b 0 - o * p z 0) + t * t' / (1 - (1 - t) * t') * ((x - o * p z 0) - (o * p b 0 - o * p z 0)) = o * p a 0 - o * p z 0 := by
      have h3 : (x - o * p z 0) - (o * p b 0 - o * p z 0) = (1 - (1 - t) * t') * (x - o * p f 0) := by linear_combination e2 - (1 - t) * h1
      rw [h3, ← mul_assoc, div_mul_cancel₀ _ d0.ne']; linear_combination -e2 - t * h1
    have a1 : (p z 1 - p b 1) + t * t' / (1 - (1 - t) * t') * ((p z 1 - y) - (p z 1 - p b 1)) = p z 1 - p a 1 := by
      have h3 : (p z 1 - y) - (p z 1 - p b 1) = (1 - (1 - t) * t') * (-(y - p f 1)) := by linear_combination -e1 + (1 - t) * h2
      rw [h3, ← mul_assoc, div_mul_cancel₀ _ d0.ne']; linear_combination e1 + t * h2
    rw [a0, a1] at key
    linarith

/-- **From the state after a far move no end goes inwards.** -/
theorem SixGoalHiddenOutGone.stays (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p q := fun hd => by
  have B := H.base
  have T := H.team
  have J := H.jump
  have xf := B.xf
  have xe := B.xe
  have lf := B.lf
  obtain ⟨-, h, G⟩ := B.go V ho hd
  have x1 := G.x1
  have x2 := G.x2
  have hh : h = b := by
    rcases T.all h (by linarith) with h' | h' | h' | h'
    · rw [h'] at x2; linarith [J.wu, T.xu]
    · rw [h'] at x2; linarith [J.wa]
    · exact h'
    · exact absurd h' G.he
  rw [hh] at x2
  have no : ¬ SeesOpaque p e f := fun sk => by
    nlinarith [G.circ f (B.nf xe).symm sk, sq_nonneg (p e 1 - p f 1), mul_pos (sub_pos.2 xf) (show 0 < o * p e 0 - o * p f 0 by linarith)]
  obtain ⟨k, k1, k2, k3, t, t0, t1, e1, e2⟩ := sixGoalHiddenOut_hid B V.hp xe no
  have ck := G.circ k (fun h => by rw [h] at k2; exact lt_irrefl _ k2) k3
  rw [H.le] at ck e1
  rcases T.all k k1 with h' | h' | h' | h'
  · have li := J.li
    unfold SixGoalHiddenOutLine at li
    rw [← h', e1, show o * p e 0 - o * p z 0 - (o * p k 0 - o * p z 0) = o * p e 0 - o * p k 0 by ring, e2] at li
    exact absurd li (by rw [not_lt]; exact le_of_eq (by ring))
  · rw [h'] at e1
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 lf), J.fa]
  · rw [h'] at ck e1 e2
    have h1 : (o * p e 0 - o * p b 0) ^ 2 < (p z 1 - p b 1) ^ 2 := by rw [ck, sq]; exact mul_lt_mul_of_pos_right (by linarith) (by linarith [T.be])
    have h2 := lt_of_pow_lt_pow_left₀ 2 (by linarith [B.top b]) h1
    rw [e1, e2] at h2
    have h3 := lt_of_mul_lt_mul_left h2 t0.le
    have h4 := sixGoalHidden_half (W := o * p e 0 - o * p z 0) (x := o * p a 0 - o * p z 0) (y := √((o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0))) (by linarith)
      (by rw [Real.sq_sqrt (mul_nonneg (sub_pos.2 T.xa).le (sub_pos.2 T.ae).le)]; ring)
    have h5 := Real.le_sqrt_of_sq_le J.ca
    linarith [J.fa]
  · rw [h'] at k2; exact lt_irrefl _ k2

set_option maxHeartbeats 1000000 in
/-- **The state after a far move lasts**, until Dead holds. -/
theorem SixGoalHiddenOutGone.next (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) : SixGoalHiddenOutGone o q z f e u a b ∨ SixGoalFourDead o q z f := by
  have B := H.base
  have T := H.team
  have J := H.jump
  have hp := V.hp
  have fu := J.fu
  have fa := J.fa
  have xf := B.xf
  have hd := H.stays V ho
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr h
  obtain ⟨su, sa⟩ := H.sights hp
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have low : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p e 0 → p i 1 < p z 1 := fun i h1 h2 => B.low i (B.nz h1) (nn h2)
  have hu : q u = p u := sixGoalHidden_rest B V ho T.xu (nn T.ue) su fu
  have ha : q a = p a := by
    rcases sixGoalHiddenOut_move B V ho T.xa T.ae with h | ⟨-, h, -⟩ | ⟨-, -, ⟨c, h2, h3⟩, h4⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h fa.ne
    · exfalso
      have hc : c = b := by
        rcases T.all c (T.xa.trans h2) with h | h | h | h
        · rw [h] at h3; exact absurd h3 fu.ne'
        · rw [h] at h2; exact absurd h2 (lt_irrefl _)
        · exact h
        · rw [h, H.le] at h3; exact absurd h3 B.lf.ne'
      rw [hc] at h2
      by_cases sz : SeesOpaque p a z
      · exact absurd (h4 z (B.nz T.xa).symm sz) (not_le.2 B.lf)
      obtain ⟨k, k1, k2, k3, -⟩ := sixGoalHiddenOut_hidz hp T.xa sz
      rcases T.all k k1 with h | h | h | h
      · exact absurd (h4 k (nn k2) k3) (by rw [h]; exact not_le.2 fu)
      · rw [h] at k2; exact lt_irrefl _ k2
      · rw [h] at k2; exact lt_asymm h2 k2
      · rw [h] at k2; exact lt_asymm T.ae k2
    · exact absurd sa h
    · exact absurd sa h
  -- the move of `b`
  have lb := low b T.xb T.be
  have hidb : ¬ SeesOpaque p b f → ∃ k, (k = u ∨ k = a) ∧ o * p k 0 < o * p b 0 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p b 1 - p k 1 = t * (p b 1 - p f 1) := fun h => by
    obtain ⟨k, k1, k2, -, t, t0, t1, e1, -⟩ := sixGoalHiddenOut_hid B hp T.xb h
    refine ⟨k, ?_, k2, t, t0, t1, e1⟩
    rcases T.all k k1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at k2; exact absurd k2 (lt_irrefl _)
    · rw [h] at k2; exact absurd k2 (lt_asymm T.be)
  have key : (p z 1 - q b 1) ^ 2 ≤ (o * q b 0 - o * p z 0) * (o * p e 0 - o * q b 0) ∧ (SixGoalHiddenNear p b (q b) ∨
      ((p z 1 - q b 1) ^ 2 = (o * q b 0 - o * p z 0) * (o * p e 0 - o * q b 0) ∧ (p z 1 - p a 1) ^ 2 = (o * p a 0 - o * p z 0) * (o * p e 0 - o * p a 0))) := by
    have noc : ∀ c, o * p b 0 < o * p c 0 → p c 1 ≠ p f 1 := fun c h1 h2 => by
      rcases T.all c (T.xb.trans h1) with h | h | h | h <;> rw [h] at h1 h2
      · exact fu.ne' h2
      · exact fa.ne h2
      · exact lt_irrefl _ h1
      · rw [H.le] at h2; exact B.lf.ne' h2
    rcases sixGoalHiddenOut_move B V ho T.xb T.be with h | ⟨-, -, ⟨c, h2, h3⟩, -⟩ | ⟨-, -, ⟨c, h2, h3⟩, -⟩ | ⟨nf, -, -, -, h1, h2⟩ | ⟨nf, nz, a', c, K, xc, lc, -, xa'⟩
    · rw [h]; exact ⟨J.cb, Or.inl (sixGoalHiddenOut_rest b)⟩
    · exact absurd h3 (noc c h2)
    · exact absurd h3 (noc c h2)
    · by_cases hC : (p z 1 - p b 1) ^ 2 = (o * p b 0 - o * p z 0) * (o * p e 0 - o * p b 0)
      · rcases h2 hC with h | ⟨h3, -, -, h4⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4⟩
        · rw [h]; exact ⟨J.cb, Or.inl (sixGoalHiddenOut_rest b)⟩
        · exact ⟨h3.le, Or.inl h4⟩
        · exact ⟨h3, Or.inl h4⟩
        · refine ⟨h3.le, Or.inr ⟨h3, ?_⟩⟩
          rcases J.wit with h | ⟨h, -⟩
          · exact h.1
          exfalso
          obtain ⟨k, k1, k2, k3⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) (j := b) hp T.ab hC.le h
          refine k3.ne (h4 k k1 (fun h => ?_) (fun h => ?_) k2)
          · rw [h] at k3; simp at k3
          · rw [h, H.le] at k3; simp at k3
      · obtain ⟨-, t2, -⟩ := h1
        rcases t2 (lt_of_le_of_ne J.cb hC) with h | ⟨-, -, -, h4, h5⟩
        · rw [h]; exact ⟨J.cb, Or.inl (sixGoalHiddenOut_rest b)⟩
        rcases h5 with h5 | ⟨k, k1, k2, -⟩ | ⟨-, k, -, k2, k3⟩
        · exact ⟨h5.le, Or.inl h4⟩
        · exfalso
          have k2' : o * p k 0 = o * p b 0 := by rw [k2]
          rcases T.all k (by rw [k2']; exact T.xb) with h | h | h | h
          · rw [h] at k2'; exact J.bu k2'.symm
          · rw [h] at k2'; exact J.ba k2'.symm
          · exact k1 h
          · rw [h] at k2'; exact T.be.ne' k2'
        · exfalso
          obtain ⟨i, hi, i2, t, t0, t1, e1⟩ := hidb nf
          have ua := J.ua
          rcases T.all k (T.xb.trans k3) with h | h | h | h
          · rw [h] at k3
            rcases hi with hi | hi <;> rw [hi] at i2 <;> linarith
          · rw [h] at k2 k3
            rcases hi with hi | hi
            · rw [hi, ← k2] at e1; nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 fa)]
            · rw [hi] at i2; linarith
          · rw [h] at k3; exact lt_irrefl _ k3
          · rw [h, H.le] at k2; exact lb.ne k2.symm
    · exfalso
      obtain ⟨k, k', kk, ⟨k1, k2, sk, -⟩, k1', k2', -⟩ := sixGoalHiddenOut_both B hp T.xb lb nf nz
      have cls : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p b 0 → i = u ∨ i = a := fun i h1 h2 => by
        rcases T.all i h1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at h2; exact absurd h2 (lt_irrefl _)
        · rw [h] at h2; exact absurd h2 (lt_asymm T.be)
      have hc : c = e := by
        by_contra hce
        have hcc : c = u ∨ c = a := by
          rcases T.all c (T.xb.trans xc) with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at xc; exact absurd xc (lt_irrefl _)
          · exact absurd h hce
        have h1 := cls k k1 k2
        have h2 := cls k' k1' k2'
        have h3 : c = k ∨ c = k' := by
          rcases hcc with h | h <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
        rcases h3 with h | h <;> rw [h] at xc <;> linarith
      rw [hc, H.le] at lc
      have : o * p a' 0 ≤ o * p k 0 := by
        rcases K.left k (nn k2) sk with h | ⟨h, -⟩
        · exact h.le
        · rw [h]
      exact absurd lc (low a' xa' (by linarith [T.be])).ne
  obtain ⟨cb, how⟩ := key
  have cols : o * q b 0 ≠ o * p u 0 ∧ o * q b 0 ≠ o * p a 0 := by
    have r := sixGoalHiddenOut_rest (p := p)
    rcases how with h | ⟨h, h'⟩
    · constructor
      · rcases lt_or_gt_of_ne J.bu with h1 | h1
        · exact (sixGoalHiddenOut_order ho h (r u) h1).ne
        · exact (sixGoalHiddenOut_order ho (r u) h h1).ne'
      · rcases lt_or_gt_of_ne J.ba with h1 | h1
        · exact (sixGoalHiddenOut_order ho h (r a) h1).ne
        · exact (sixGoalHiddenOut_order ho (r a) h h1).ne'
    · have key : ∀ i, i ≠ b → q i = p i → p i 1 < p z 1 → (p z 1 - p i 1) ^ 2 = (o * p i 0 - o * p z 0) * (o * p e 0 - o * p i 0) → o * q b 0 ≠ o * p i 0 := fun i ia hi li ci h3 => by
        rw [h3, ← ci] at h
        have qa : q b 1 ≤ p z 1 := by rw [V.eq]; exact sixGoalFewRounds_below V.ch hp V.hb V.hs V.hL B.top b
        have h4 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h
        exact ia (V.hq (by rw [hi]; exact P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith)))
      exact ⟨key u T.ub hu (low u T.xu T.ue) J.cu, key a T.ab ha (low a T.xa T.ae) h'⟩
  have J' : SixGoalHiddenOutJump o q z f u a b (o * p e 0) := by
    refine ⟨by rw [hz, hu]; exact J.cu, by rw [hz, hu]; exact J.wu, by rw [hf, hu]; exact fu, ?_, by rw [hf, ha]; exact fa, by rw [hz, ha]; exact J.ca, by rw [hz, ha]; exact J.wa, by rw [hu, ha]; exact J.ua,
      by rw [hz]; exact cb, by rw [hu]; exact cols.1, by rw [ha]; exact cols.2, ?_⟩
    · have := J.li
      unfold SixGoalHiddenOutLine at this ⊢
      rw [hz, hf, hu]; exact this
    rw [hz, hf, ha]
    rcases J.wit with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases how with h1 | ⟨-, h1⟩
      · exact sixGoalHiddenOut_order ho (sixGoalHiddenOut_rest (p := p) a) h1 h'
      · exact absurd h1 h.ne
  -- the end
  obtain ⟨le', grow⟩ : q e 1 = q z 1 ∧ (q e = p e ∨ 4 * (o * p e 0 - o * p z 0) ≤ o * q e 0 - o * p z 0) := by
    rcases sixGoalHiddenOut_grow B V ho H.le hd T.xu T.ue with h | ⟨h1, h2⟩
    · exact ⟨by rw [h, hz]; exact H.le, Or.inl h⟩
    · exact ⟨by rw [hz]; exact h1, Or.inr h2⟩
  have str : ∀ i, i ≠ e → o * q i 0 < o * q e 0 := fun i ie => fiveGoal_strict B'.he (fun j => by rw [le']; exact B'.top j) ie
  have T' : SixGoalHiddenOutTeam o q z e u a b := T.next B V ho hz (str u (nn T.ue)) (str a (nn T.ae)) (str b (nn T.be))
  rcases grow with h | h
  · exact Or.inl ⟨B', T', le', by rw [h]; exact J'⟩
  · exact Or.inr (J'.dead B' T' le' (by rw [hz]; exact h))

end Gone

section Low

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- **A low end rests or climbs outwards.** -/
theorem sixGoalHiddenOut_climb (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (low : p e 1 < p z 1) :
    q e = p e ∨ (p e 1 < q e 1 ∧ o * p e 0 + 3 * (q e 1 - p e 1) ≤ o * q e 0 ∧ (q e 1 = p z 1 → 4 * (o * p e 0 - o * p z 0) + 3 * (p z 1 - p e 1) ≤ o * q e 0 - o * p z 0)) := by
  have C := sixGoalPassing_climb (col := col) (τ := τ) V.ch V.hp V.hb V.hs ho B.he B.xe B.top (fun l hl => by
    by_cases h : l = e
    · rw [h]; exact low
    · exact B.low l (B.nz hl) h) ⟨f, B.xf⟩
  rwa [← V.eq] at C

/-- **The width does not shrink** in a round without a departure. -/
theorem sixGoalHiddenOut_width {W : ℝ} (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : ¬ FiveLosses.DepartsAt o p q) (hz : q z = p z) (B' : SixGoalFourBase o q z f e)
    (hW : SixGoalFourWidth o p z e W) : ∃ W', SixGoalFourWidth o q z e W' ∧ W ≤ W' := by
  obtain ⟨-, hout⟩ := sixGoal_outer V.round V.hb ho B.he hd
  rcases hW with ⟨le, hP⟩ | ⟨le, hP⟩
  · have C := sixGoalHiddenOut_climb B V ho le
    rcases lt_or_eq_of_le (B'.top e) with h | h
    · refine ⟨_, Or.inl ⟨h, rfl⟩, ?_⟩
      rw [hP, hz]
      rcases C with C | ⟨c1, c2, -⟩
      · rw [C]
      · linarith
    · refine ⟨_, Or.inr ⟨h, rfl⟩, ?_⟩
      rw [hP, hz]
      rw [hz] at h
      rcases C with C | ⟨-, -, c3⟩
      · rw [C] at h; exact absurd h le.ne
      · exact c3 h
  · have h : q e 1 = q z 1 := by
      rw [hz, ← le]
      rcases V.round.top o e ho V.hb B.he (fun ⟨j, h⟩ => not_le.2 h (by rw [le]; exact B.top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
      · rw [h']
      · exact h'
      · linarith
    exact ⟨_, Or.inr ⟨h, rfl⟩, by rw [hP, hz]; linarith⟩

/-- **The state with a low end `e`**: `u` is the closest robot, higher than `f`; `g` is higher than `u`; the line from `f` through `u` comes to the level of `z` before the place to which `e` will climb. -/
structure SixGoalHiddenOutLow (o : ℝ) (p : Config n) (z f e u g b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e u g b
  low : p e 1 < p z 1
  fu : p f 1 < p u 1
  ug : p u 1 < p g 1
  la : o * p u 0 ≤ o * p g 0
  lb : o * p u 0 ≤ o * p b 0
  tb : o * p u 0 = o * p b 0 → p f 1 < p b 1
  li : SixGoalHiddenOutLine o p z f u (4 * (o * p e 0 - o * p z 0) + 3 * (p z 1 - p e 1))

variable (H : SixGoalHiddenOutLow o p z f e u g b)
include H

/-- **While the end is low, `u` and `g` rest, and `b` rests or sinks from the level of `f`.** -/
theorem SixGoalHiddenOutLow.rest (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : q u = p u ∧ q g = p g ∧ SixGoalHiddenNear p b (q b) := by
  have B := H.base
  have T := H.team
  have hp := V.hp
  have fu := H.fu
  have ug := H.ug
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have lo : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p e 0 → p i 1 < p z 1 := fun i h1 h2 => B.low i (B.nz h1) (nn h2)
  -- if `u` is in sight, the left end of the view is not higher than `u`
  have left : ∀ {i a' c}, FiveGoalHull o p i a' c → o * p z 0 < o * p a' 0 → u ≠ i → SeesOpaque p i u → p a' 1 ≤ p u 1 := fun {i a' c} K h1 h2 h3 => by
    rcases K.left u h2 h3 with h | ⟨-, h⟩
    · exfalso
      rcases T.all a' h1 with h' | h' | h' | h' <;> rw [h'] at h
      · exact lt_irrefl _ h
      · exact not_le.2 h H.la
      · exact not_le.2 h H.lb
      · exact lt_asymm h T.ue
    · exact h
  refine ⟨sixGoalHiddenOut_tie B T H.la H.lb V ho T.xu T.ue le_rfl fu, ?_, ?_⟩
  · rcases sixGoalHiddenOut_move B V ho T.xa T.ae with h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨nf, nz, a', c, K, -, -, la, xa'⟩
    · exact h
    · linarith
    · linarith
    · exact absurd h H.low.ne
    exfalso
    obtain ⟨k, k', kk, ⟨k1, k2, sk, -⟩, k1', k2', sk', -⟩ := sixGoalHiddenOut_both B hp T.xa (lo g T.xa T.ae) nf nz
    have cls : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p g 0 → i = u ∨ i = b := fun i h1 h2 => by
      rcases T.all i h1 with h | h | h | h
      · exact Or.inl h
      · rw [h] at h2; exact absurd h2 (lt_irrefl _)
      · exact Or.inr h
      · rw [h] at h2; exact absurd h2 (lt_asymm T.ae)
    have su : SeesOpaque p g u := by
      rcases cls k k1 k2 with h | h
      · exact h ▸ sk
      rcases cls k' k1' k2' with h' | h'
      · exact h' ▸ sk'
      · exact absurd (h.trans h'.symm) kk
    linarith [left K xa' T.ua su]
  · have hidb : ¬ SeesOpaque p b f → ∃ k, (k = u ∨ k = g) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p b 1 - p k 1 = t * (p b 1 - p f 1) := fun h => by
      obtain ⟨k, k1, k2, -, t, t0, t1, e1, -⟩ := sixGoalHiddenOut_hid B hp T.xb h
      refine ⟨k, ?_, t, t0, t1, e1⟩
      rcases T.all k k1 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at k2; exact absurd k2 (lt_irrefl _)
      · rw [h] at k2; exact absurd k2 (lt_asymm T.be)
    rcases sixGoalHiddenOut_move B V ho T.xb T.be with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h4⟩ | ⟨-, -, h, -⟩ | ⟨nf, nz, a', c, K, -, -, la, xa'⟩
    · rw [h]; exact sixGoalHiddenOut_rest b
    · exact sixGoalHiddenOut_sunk h
    · exfalso
      by_cases sz : SeesOpaque p b z
      · exact absurd (h4 z (B.nz T.xb).symm sz) (not_le.2 B.lf)
      obtain ⟨k, k1, k2, k3, -⟩ := sixGoalHiddenOut_hidz hp T.xb sz
      have := h4 k (nn k2) k3
      rcases T.all k k1 with h | h | h | h
      · rw [h] at this; linarith
      · rw [h] at this; linarith
      · rw [h] at k2; exact lt_irrefl _ k2
      · rw [h] at k2; exact lt_asymm T.be k2
    · exact absurd h H.low.ne
    exfalso
    obtain ⟨i, hi, t, t0, t1, e1⟩ := hidb nf
    have fi : p f 1 < p i 1 := by rcases hi with h | h <;> rw [h] <;> linarith
    have ib : p i 1 < p b 1 := by nlinarith
    have ui : p u 1 ≤ p i 1 := by rcases hi with h | h <;> rw [h]; exact ug.le
    obtain ⟨k, k', kk, ⟨k1, k2, sk, -⟩, k1', k2', sk', -⟩ := sixGoalHiddenOut_both B hp T.xb (lo b T.xb T.be) nf nz
    have cls : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p b 0 → i = u ∨ i = g := fun i h1 h2 => by
      rcases T.all i h1 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at h2; exact absurd h2 (lt_irrefl _)
      · rw [h] at h2; exact absurd h2 (lt_asymm T.be)
    have su : SeesOpaque p b u := by
      rcases cls k k1 k2 with h | h
      · exact h ▸ sk
      rcases cls k' k1' k2' with h' | h'
      · exact h' ▸ sk'
      · exact absurd (h.trans h'.symm) kk
    linarith [left K xa' T.ub su]

/-- **The step from `Low`**: no departure, and `Low` lasts until the end has climbed to the level of `z`. -/
theorem SixGoalHiddenOutLow.next (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : (¬ FiveLosses.DepartsAt o p q) ∧ (¬ Level q →
    SixGoalHiddenOutLow o q z f e u g b ∨ SixGoalHiddenOutHigh o q z f e u g b ∨ SixGoalHiddenOutFirm o q z f e u g b ∨ SixGoalFourDead o q z f) := by
  have B := H.base
  have T := H.team
  have hd : ¬ FiveLosses.DepartsAt o p q := fun hd => H.low.ne (B.go V ho hd).1
  refine ⟨hd, fun hL' => ?_⟩
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨hu, hg, nb⟩ := H.rest V ho
  obtain ⟨-, out⟩ := sixGoal_outer V.round V.hb ho B.he hd
  have be := (sixGoalHiddenOut_near ho nb).1 e T.be
  have be1 := (abs_lt.1 (show |o * q b 0 - o * p b 0| < (o * p e 0 - o * p b 0) / 3 by linarith)).2
  have be' : o * q b 0 < o * p e 0 := by linarith [T.be]
  have T' : SixGoalHiddenOutTeam o q z e u g b := T.next B V ho hz (by rw [hu]; linarith [T.ue]) (by rw [hg]; linarith [T.ae]) (by linarith)
  obtain ⟨lb, tb⟩ := sixGoalHiddenOut_stay B T H.la H.lb V ho hu hf T.xb T.be H.lb H.tb nb
  have fu : q f 1 < q u 1 := by rw [hf, hu]; exact H.fu
  have la : o * q u 0 ≤ o * q g 0 := by rw [hu, hg]; exact H.la
  have li : SixGoalHiddenOutLine o q z f u (4 * (o * p e 0 - o * p z 0) + 3 * (p z 1 - p e 1)) := by
    have := H.li
    unfold SixGoalHiddenOutLine at this ⊢
    rw [hz, hf, hu]; exact this
  have C := sixGoalHiddenOut_climb B V ho H.low
  rcases lt_or_eq_of_le (B'.top e) with h | h
  · refine Or.inl ⟨B', T', h, fu, by rw [hu, hg]; exact H.ug, la, lb, tb, li.mono fu ?_⟩
    rw [hz]
    rcases C with C | ⟨c1, c2, -⟩
    · rw [C]
    · linarith
  · have grow : 4 * (o * p e 0 - o * p z 0) + 3 * (p z 1 - p e 1) ≤ o * q e 0 - o * p z 0 := by
      rw [hz] at h
      rcases C with C | ⟨-, -, c3⟩
      · rw [C] at h; exact absurd h H.low.ne
      · exact c3 h
    have lo := H.low
    rcases sixGoalHiddenOut_enter B' T' h fu la lb (fun _ => by rw [hf, hg]; linarith [H.fu, H.ug]) tb (li.mono fu (by rw [hz]; exact grow)) (by rw [hz, hu]; linarith [T.ue]) (by rw [hz, hg]; linarith [T.ae]) (by rw [hz]; linarith) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))

end Low

section Mid

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u v z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- **A robot of the side that sees neither `f` nor `z`** rests, or sinks, or the two ends of its view are on one level above it and nobody in sight is higher. -/
theorem sixGoalHiddenOut_blind (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hi : o * p z 0 < o * p i 0) (ie : o * p i 0 < o * p e 0)
    (nf : ¬ SeesOpaque p i f) (nz : ¬ SeesOpaque p i z) : q i = p i ∨ FiveFirstPairSunk p i (q i) ∨ ∃ a c, FiveGoalHull o p i a c ∧ o * p z 0 < o * p a 0 ∧ p a 1 = p c 1 ∧ ∀ k, k ≠ i → SeesOpaque p i k → p k 1 ≤ p a 1 := by
  have hp := V.hp
  have ne : i ≠ e := fun h => by rw [h] at ie; exact lt_irrefl _ ie
  have iz := B.nz hi
  have li := B.low i iz ne
  by_cases hσ : i ∈ τ
  swap
  · exact Or.inl (V.round.idle i hσ)
  obtain ⟨n1, n2⟩ := B.mid ho ne (B.nf hi)
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  have xa := B.one a (fun h => nz (h ▸ K.sa)) (fun h => nf (h ▸ K.sa))
  rcases hK with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h1, -, -, h4⟩
  · exact Or.inr (Or.inl h)
  · exfalso
    obtain ⟨k, ki, sk, t, t0, -, -, e1⟩ := Distinct.exists_sees hp iz.symm
    nlinarith [h k ki sk, mul_pos t0 (sub_pos.2 li)]
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨a, c, K, xa, h1, fun k k1 k2 => ?_⟩)
    rcases h4 k k1 k2 with h | h | h
    · rw [h]
    · rw [h, h1]
    · exact h.le

/-- **The state with a robot `l` below the line from `f` to the marker `v`**: `v` is higher than `f` and has the margin of a marker, but `l` is as close to `z` or closer; `b` is further out. -/
structure SixGoalHiddenOutMid (o : ℝ) (p : Config n) (z f e v l b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e v l b
  fw : p f 1 < p v 1
  lw : o * p l 0 ≤ o * p v 0
  wb : o * p v 0 < o * p b 0
  below : (p l 1 - p f 1) * (o * p v 0 - o * p f 0) < (p v 1 - p f 1) * (o * p l 0 - o * p f 0)
  num : ∃ W, SixGoalFourWidth o p z e W ∧ SixGoalFourNum (o * p v 0 - o * p z 0) (p z 1 - p v 1) W (p f 1 ≤ p v 1)

variable (H : SixGoalHiddenOutMid o p z f e v l b)
include H

/-- With `e` on the level of `z` the robot `v` is strictly inside the disc. -/
theorem SixGoalHiddenOutMid.inside (le : p e 1 = p z 1) : (p z 1 - p v 1) ^ 2 < (o * p v 0 - o * p z 0) * (o * p e 0 - o * p v 0) := by
  obtain ⟨W, h | h, N⟩ := H.num
  · exact absurd le h.1.ne
  · have := N.2.1
    rw [h.2] at this
    linarith

/-- **`v` rests, `l` rests or sinks from the level of `f`, and `b` makes a short move.** -/
theorem SixGoalHiddenOutMid.rest (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : q v = p v ∧ (q l = p l ∨ (p l 1 = p f 1 ∧ FiveFirstPairSunk p l (q l))) ∧ SixGoalHiddenNear p b (q b) := by
  have B := H.base
  have T := H.team
  have hp := V.hp
  have fw := H.fw
  have xf := B.xf
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have hl := T.xa
  have hw := T.xu
  refine ⟨?_, ?_, ?_⟩
  · refine sixGoalHidden_rest B V ho hw (nn T.ue) ?_ fw
    by_contra hno
    obtain ⟨k, k1, k2, -, t, t0, t1, e1, e2⟩ := sixGoalHiddenOut_hid B hp hw hno
    rcases T.all k k1 with h | h | h | h
    · rw [h] at k2; exact lt_irrefl _ k2
    · rw [h] at e1 e2
      have := H.below
      rw [show p l 1 - p f 1 = (1 - t) * (p v 1 - p f 1) by linear_combination -e1, show o * p l 0 - o * p f 0 = (1 - t) * (o * p v 0 - o * p f 0) by linear_combination -e2] at this
      exact absurd this (by rw [not_lt]; exact le_of_eq (by ring))
    · rw [h] at k2; exact lt_asymm k2 H.wb
    · rw [h] at k2; exact lt_asymm k2 T.ue
  · obtain ⟨sf, sz⟩ := sixGoalHiddenOut_first B hp hl fun k hk => by
      rcases T.all k hk with h | h | h | h <;> rw [h]
      · exact H.lw
      · exact H.lw.trans H.wb.le
      · exact T.ae.le
    rcases sixGoalHiddenOut_move B V ho hl T.ae with h | ⟨-, h1, -, h2⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h z (B.nz hl).symm sz) (not_le.2 B.lf)
    · exact absurd sf h
    · exact absurd sf h
  · -- `b` sees `w`
    have sw : SeesOpaque p b v := by
      by_contra hno
      obtain ⟨k, k1, k2, x1, x2, -⟩ := sixGoalHidden_hider (o := o) hp H.wb hno
      rcases T.all k (hw.trans x1) with h | h | h | h
      · exact k2 h
      · rw [h] at x1; exact absurd x1 (not_lt.2 H.lw)
      · exact k1 h
      · rw [h] at x2; exact lt_asymm x2 T.be
    have wb' : v ≠ b := T.ub
    have lb := B.low b (B.nz T.xb) (nn T.be)
    rcases sixGoalHiddenOut_move B V ho T.xb T.be with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, le, -, h1, h2⟩ | ⟨nf, nz, -⟩
    · rw [h]; exact sixGoalHiddenOut_rest b
    · exact sixGoalHiddenOut_sunk h
    · exact absurd (h v wb' sw) (not_le.2 fw)
    · have ins := H.inside le
      by_cases hC : (p z 1 - p b 1) ^ 2 = (o * p b 0 - o * p z 0) * (o * p e 0 - o * p b 0)
      · rcases h2 hC with h | ⟨-, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
        · rw [h]; exact sixGoalHiddenOut_rest b
        · exact h
        · exact h
        · exact absurd (h v wb' (B.nz hw) (nn T.ue) sw) ins.ne
      obtain ⟨t1, t2, -⟩ := h1
      rcases lt_or_gt_of_ne hC with h | h
      · rcases t2 h with h' | ⟨-, -, -, h', -⟩
        · rw [h']; exact sixGoalHiddenOut_rest b
        · exact h'
      · rw [t1 h]; exact sixGoalHiddenOut_rest b
    · rcases sixGoalHiddenOut_blind B V ho T.xb T.be nf nz with h | h | ⟨a, c, K, xa, -, hK⟩
      · rw [h]; exact sixGoalHiddenOut_rest b
      · exact sixGoalHiddenOut_sunk h
      exfalso
      obtain ⟨k, k', kk, ⟨k1, k2, sk, t, t0, t1, e1, e2⟩, k1', k2', sk', bk, t', t0', t1', e1', e2'⟩ := sixGoalHiddenOut_both B hp T.xb lb nf nz
      have cls : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p b 0 → i = v ∨ i = l := fun i h1 h2 => by
        rcases T.all i h1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at h2; exact absurd h2 (lt_irrefl _)
        · rw [h] at h2; exact absurd h2 (lt_asymm T.be)
      rcases cls k k1 k2 with rfl | rfl
      · -- `w` hides `f`, `l` hides `z`
        have hk : k' = l := (cls k' k1' k2').resolve_left (Ne.symm kk)
        rw [hk] at e1' e2' k2' bk
        have h1 := H.below
        have b0 : 0 < o * p b 0 - o * p f 0 := by linarith [T.xb]
        -- `l` is above the line from `f` to `b`
        have h2 : (p b 1 - p f 1) * (o * p l 0 - o * p f 0) < (p l 1 - p f 1) * (o * p b 0 - o * p f 0) := by
          rw [show p l 1 - p f 1 = (p b 1 - p f 1) + t' * (p z 1 - p b 1) by linear_combination -e1', show o * p l 0 - o * p f 0 = (o * p b 0 - o * p f 0) - t' * (o * p b 0 - o * p z 0) by linear_combination -e2']
          have fb : p f 1 < p b 1 := by nlinarith
          nlinarith [mul_pos t0' (mul_pos (sub_pos.2 lb) b0), mul_pos t0' (mul_pos (sub_pos.2 fb) (sub_pos.2 T.xb))]
        rw [show p k 1 - p f 1 = (1 - t) * (p b 1 - p f 1) by linear_combination -e1, show o * p k 0 - o * p f 0 = (1 - t) * (o * p b 0 - o * p f 0) by linear_combination -e2] at h1
        nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h2)]
      · -- `l` hides `f`, `w` hides `z`
        have hk : k' = v := (cls k' k1' k2').resolve_right (Ne.symm kk)
        rw [hk] at bk
        have lk : p k 1 < p v 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 fw), mul_pos t0 (sub_pos.2 bk)]
        have aw := hK v wb' sw
        have al := K.left k (nn k2) sk
        rcases T.all a xa with h | h | h | h
        · rw [h] at al
          rcases al with al | ⟨-, al⟩
          · exact absurd al (not_lt.2 H.lw)
          · exact absurd al (not_le.2 lk)
        · rw [h] at aw; exact absurd aw (not_le.2 lk)
        · exact K.na h
        · rw [h] at al
          have := T.be
          rcases al with al | ⟨al, -⟩
          · linarith
          · rw [← al] at this; linarith

/-- **The step from `Mid`**: no departure, and `Mid` lasts until Dead holds. -/
theorem SixGoalHiddenOutMid.next (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : (¬ FiveLosses.DepartsAt o p q) ∧ (¬ Level q → SixGoalHiddenOutMid o q z f e v l b ∨ SixGoalFourDead o q z f) := by
  have B := H.base
  have T := H.team
  have hd : ¬ FiveLosses.DepartsAt o p q := fun hd => by
    obtain ⟨le, h, G⟩ := B.go V ho hd
    exact absurd (sixGoalHidden_none V.hp le G v) (not_le.2 (H.inside le))
  refine ⟨hd, fun hL' => ?_⟩
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr h
  obtain ⟨hw, hl, nb⟩ := H.rest V ho
  obtain ⟨-, out⟩ := sixGoal_outer V.round V.hb ho B.he hd
  have nl : SixGoalHiddenNear p l (q l) := by
    rcases hl with h | ⟨-, h⟩
    · rw [h]; exact sixGoalHiddenOut_rest l
    · exact sixGoalHiddenOut_sunk h
  have inn : ∀ i, SixGoalHiddenNear p i (q i) → o * p i 0 < o * p e 0 → o * q i 0 < o * q e 0 := fun i h1 h2 => by
    have h3 := (sixGoalHiddenOut_near ho h1).1 e h2
    linarith [le_abs_self (o * q i 0 - o * p i 0), abs_nonneg (o * q i 0 - o * p i 0)]
  have T' : SixGoalHiddenOutTeam o q z e v l b := T.next B V ho hz (by rw [hw]; linarith [T.ue]) (inn l nl T.ae) (inn b nb T.be)
  have wb : o * q v 0 < o * q b 0 := by rw [hw]; exact sixGoalHiddenOut_order ho (sixGoalHiddenOut_rest (p := p) v) nb H.wb
  have num : ∃ W, SixGoalFourWidth o q z e W ∧ SixGoalFourNum (o * q v 0 - o * q z 0) (q z 1 - q v 1) W (q f 1 ≤ q v 1) := by
    obtain ⟨W, hW, N⟩ := H.num
    obtain ⟨W', hW', h⟩ := sixGoalHiddenOut_width B V ho hd hz B' hW
    exact ⟨W', hW', by rw [hz, hw, hf]; exact N.mono (sub_pos.2 T.xu) h id⟩
  rcases le_or_gt (o * q l 0) (o * q v 0) with lw | lw
  · refine Or.inl ⟨B', T', by rw [hf, hw]; exact H.fw, lw, wb, ?_, num⟩
    have xl : o * p f 0 < o * q l 0 := by rw [← hf]; exact B'.xf.trans T'.xa
    rcases hl with h | ⟨h1, h2⟩
    · rw [h, hf, hw]; exact H.below
    · rw [hf, hw]
      have h3 := h2.1
      nlinarith [mul_pos (sub_pos.2 H.fw) (sub_pos.2 xl), mul_pos (show 0 < p f 1 - q l 1 by linarith) (show 0 < o * p v 0 - o * p f 0 by linarith [T.xu, B.xf])]
  · refine Or.inr (Or.inl ⟨e, v, B', T'.xu, fun h => by have := T.ue; rw [h] at this; exact lt_irrefl _ this, fun i hi iw => ?_, num⟩)
    rcases T'.all i hi with h | h | h | h
    · exact absurd h iw
    · rw [h]; exact lw
    · rw [h]; exact wb
    · rw [h]; exact T'.ue

end Mid

section Pause

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o w : ℝ} {a b c e f g h i j k l u v z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- **The state with the end `e` on the level of `z` and everybody of the side in sight of `f` and higher than `f`**: nobody but the end moves. -/
structure SixGoalHiddenOutPause (o : ℝ) (p : Config n) (z f e u a b : Fin n) : Prop where
  base : SixGoalFourBase o p z f e
  team : SixGoalHiddenOutTeam o p z e u a b
  le : p e 1 = p z 1
  la : o * p u 0 ≤ o * p a 0
  lb : o * p u 0 ≤ o * p b 0
  see : ∀ i, o * p z 0 < o * p i 0 → SeesOpaque p i f ∧ p f 1 < p i 1
  li : SixGoalHiddenOutLine o p z f u (4 * (o * p e 0 - o * p z 0))

theorem SixGoalHiddenOutPause.next (H : SixGoalHiddenOutPause o p z f e u a b) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : (¬ FiveLosses.DepartsAt o p q) ∧ (¬ Level q →
    SixGoalHiddenOutPause o q z f e u a b ∨ SixGoalHiddenOutHigh o q z f e u a b ∨ SixGoalHiddenOutFirm o q z f e u a b ∨ SixGoalFourDead o q z f) := by
  have B := H.base
  have T := H.team
  have hd : ¬ FiveLosses.DepartsAt o p q := sixGoalHidden_stays B V ho (H.see e B.xe).1
  refine ⟨hd, fun hL' => ?_⟩
  rcases sixGoalHiddenOut_settle B V hL' ho hd with ⟨hz, hf, B'⟩ | h
  swap
  · exact Or.inr (Or.inr (Or.inr h))
  have nn : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  have side : ∀ i, o * p z 0 < o * p i 0 → i ≠ e → q i = p i := fun i h1 h2 => sixGoalHidden_rest B V ho h1 h2 (H.see i h1).1 (H.see i h1).2
  have hu := side u T.xu (nn T.ue)
  have ha := side a T.xa (nn T.ae)
  have hb := side b T.xb (nn T.be)
  rcases sixGoalHiddenOut_grow B V ho H.le hd T.xu T.ue with he | ⟨h1, h2⟩
  · left
    have : q = p := by
      funext l
      by_cases h1 : l = z
      · rw [h1, hz]
      by_cases h2 : l = f
      · rw [h2, hf]
      by_cases h3 : l = e
      · rw [h3, he]
      exact side l (B.one l h1 h2) h3
    rw [this]; exact H
  right
  have xe := B.xe
  have T' : SixGoalHiddenOutTeam o q z e u a b := T.next B V ho hz (by rw [hu]; linarith [T.ue]) (by rw [ha]; linarith [T.ae]) (by rw [hb]; linarith [T.be])
  have li : SixGoalHiddenOutLine o q z f u (4 * (o * p e 0 - o * p z 0)) := by
    have := H.li
    unfold SixGoalHiddenOutLine at this ⊢
    rw [hz, hf, hu]; exact this
  have fu : q f 1 < q u 1 := by rw [hf, hu]; exact (H.see u T.xu).2
  rcases sixGoalHiddenOut_enter B' T' (by rw [hz]; exact h1) fu (by rw [hu, ha]; exact H.la) (by rw [hu, hb]; exact H.lb) (fun _ => by rw [hf, ha]; exact (H.see a T.xa).2) (fun _ => by rw [hf, hb]; exact (H.see b T.xb).2)
    (li.mono fu (by rw [hz]; exact h2)) (by rw [hz, hu]; linarith [T.ue]) (by rw [hz, ha]; linarith [T.ae]) (by rw [hz, hb]; linarith [T.be]) with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Pause

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l t u v w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y y' : P}

/-- A point outside the disc over a width `W`, or on its circle, at a distance of at most five sixths of `W`, is deeper than a third of its distance. -/
theorem sixGoalHiddenOut_deep {x y W : ℝ} (x0 : 0 < x) (h : 6 * x ≤ 5 * W) (y0 : 0 ≤ y) (hy : x * (W - x) ≤ y ^ 2) : x < 3 * y := by
  by_contra hno
  nlinarith [mul_nonneg x0.le (sub_nonneg.2 h), mul_self_le_mul_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) y0) (not_lt.1 hno), mul_pos x0 x0]

/-- Along a ray from `f` the value of the line keeps its sign. -/
theorem sixGoalHiddenOut_ray {r : ℝ} (h1 : y 1 - y' 1 = r * (y 1 - p f 1)) (h2 : o * y 0 - o * y' 0 = r * (o * y 0 - o * p f 0)) :
    sixGoalHiddenLine o p z f e y' = (1 - r) * sixGoalHiddenLine o p z f e y := by
  unfold sixGoalHiddenLine
  linear_combination (p z 1 - p f 1) * h2 - (o * p e 0 - o * p f 0) * h1

/-- Along a line through `e` it grows with the distance from `e`. -/
theorem sixGoalHiddenOut_through (h : (o * p e 0 - o * y' 0) * (p z 1 - y 1) = (p z 1 - y' 1) * (o * p e 0 - o * y 0)) :
    (o * p e 0 - o * y' 0) * sixGoalHiddenLine o p z f e y = (o * p e 0 - o * y 0) * sixGoalHiddenLine o p z f e y' := by
  unfold sixGoalHiddenLine
  linear_combination -(o * p e 0 - o * p f 0) * h

/-- Of two points of the circle the one closer to `z` is the higher one, seen from `e`. -/
theorem sixGoalHiddenOut_arc (B : SixGoalFourBase o p z f e) (x0 : o * p z 0 < o * y 0) (xa : o * y 0 < o * y' 0) (aW : o * y' 0 < o * p e 0) (d0 : y' 1 < p z 1)
    (h : (p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0)) (h' : (p z 1 - y' 1) ^ 2 = (o * y' 0 - o * p z 0) * (o * p e 0 - o * y' 0)) :
    (o * p e 0 - o * y 0) * sixGoalHiddenLine o p z f e y' < (o * p e 0 - o * y' 0) * sixGoalHiddenLine o p z f e y := by
  have key := sixGoalHidden_above (x := o * y 0 - o * p z 0) (a := o * y' 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (y := p z 1 - y 1) (d := p z 1 - y' 1) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [h]; ring) (by rw [h']; ring)
  unfold sixGoalHiddenLine
  nlinarith [mul_pos (sub_pos.2 key) (show 0 < o * p e 0 - o * p f 0 by linarith [B.xf])]

/-- The line from `f` through `u` in the other form. -/
theorem sixGoalHiddenOut_line {W : ℝ} : SixGoalHiddenOutLine o p z f u W ↔ (p z 1 - p f 1) * (o * p u 0 - o * p f 0) < (p u 1 - p f 1) * (o * p z 0 + W - o * p f 0) := by
  unfold SixGoalHiddenOutLine
  constructor <;> intro h <;> linarith

/-- **The places before a departure with a robot `l` outside the disc that is the closest one**, for six robots: `z`, `f`, `e` and the other three robots `l`, `t`, `k` of the side, in this order; `k` is on the circle, `t` is on the circle, or outside on the line from
`e` through `k`; `f` and `l` are on lines through `e` and a robot of the circle; the heir `h` is `t` or `k`. -/
structure SixGoalHiddenOutPlaces (o : ℝ) (p : Config n) (z f e l t k h : Fin n) : Prop where
  le : p e 1 = p z 1
  hl : o * p z 0 < o * p l 0
  lt : o * p l 0 ≤ o * p t 0
  tk : o * p t 0 < o * p k 0
  ke : o * p k 0 < o * p e 0
  ne : l ≠ t
  ck : (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0)
  ol : (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) < (p z 1 - p l 1) ^ 2
  ll : (o * p e 0 - o * p k 0) * (p z 1 - p l 1) = (p z 1 - p k 1) * (o * p e 0 - o * p l 0) ∨
    ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∧ (o * p e 0 - o * p t 0) * (p z 1 - p l 1) = (p z 1 - p t 1) * (o * p e 0 - o * p l 0))
  tt : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∨
    ((o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) < (p z 1 - p t 1) ^ 2 ∧ (o * p e 0 - o * p k 0) * (p z 1 - p t 1) = (p z 1 - p k 1) * (o * p e 0 - o * p t 0))
  all : ∀ i, i = z ∨ i = f ∨ i = l ∨ i = t ∨ i = k ∨ i = e
  ff : sixGoalHiddenLine o p z f e (p k) = 0 ∨ ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∧ sixGoalHiddenLine o p z f e (p t) = 0)
  hh : h = k ∨ (h = t ∧ (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0))

/-- Who hides `f` from `e`, and who is the heir. -/
theorem sixGoalHiddenOut_mk (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (G : FiveGoalGo m o p e z h y) (le : p e 1 = p z 1) (hl : o * p z 0 < o * p l 0) (lt : o * p l 0 ≤ o * p t 0) (tk : o * p t 0 < o * p k 0)
    (ke : o * p k 0 < o * p e 0) (ne : l ≠ t) (ck : (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0)) (ol : (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) < (p z 1 - p l 1) ^ 2)
    (ll : (o * p e 0 - o * p k 0) * (p z 1 - p l 1) = (p z 1 - p k 1) * (o * p e 0 - o * p l 0) ∨
      ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∧ (o * p e 0 - o * p t 0) * (p z 1 - p l 1) = (p z 1 - p t 1) * (o * p e 0 - o * p l 0)))
    (tt : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∨
      ((o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) < (p z 1 - p t 1) ^ 2 ∧ (o * p e 0 - o * p k 0) * (p z 1 - p t 1) = (p z 1 - p k 1) * (o * p e 0 - o * p t 0)))
    (all : ∀ i, i = z ∨ i = f ∨ i = l ∨ i = t ∨ i = k ∨ i = e) : SixGoalHiddenOutPlaces o p z f e l t k h := by
  have xf := B.xf
  have xe := B.xe
  have x1 := G.x1
  have x2 := G.x2
  refine ⟨le, hl, lt, tk, ke, ne, ck, ol, ll, tt, all, ?_, ?_⟩
  · have no : ¬ SeesOpaque p e f := fun sk => by
      nlinarith [G.circ f (B.nf xe).symm sk, sq_nonneg (p e 1 - p f 1), mul_pos (sub_pos.2 xf) (show 0 < o * p e 0 - o * p f 0 by linarith)]
    obtain ⟨i, i1, i2, y1, y2, si, hi, -⟩ := sixGoalHidden_hider (o := o) hp (by linarith) no
    have ci := G.circ i i1 si
    rw [le] at ci hi
    rcases all i with h' | h' | h' | h' | h' | h' <;> rw [h'] at hi ci
    · exfalso
      rw [sub_self, zero_mul] at hi
      exact (mul_pos (sub_pos.2 xe) (sub_pos.2 B.lf)).ne' hi
    · exact absurd h' i2
    · exact absurd ci ol.ne'
    · exact Or.inr ⟨ci, by unfold sixGoalHiddenLine; linarith⟩
    · exact Or.inl (by unfold sixGoalHiddenLine; linarith)
    · exact absurd h' i1
  · have ch := sixGoalHidden_heir le G.heir
    rcases all h with h' | h' | h' | h' | h' | h'
    · rw [h'] at x2; linarith
    · rw [h'] at x2; linarith
    · rw [h'] at ch; exact absurd ch ol.ne'
    · rw [h'] at ch; exact Or.inr ⟨h', ch⟩
    · exact Or.inl h'
    · exact absurd h' G.he

set_option maxHeartbeats 1000000 in
theorem sixGoalHiddenOut_places (n6 : n = 6) (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (le : p e 1 = p z 1) (G : FiveGoalGo m o p e z h y) (far : SixGoalHiddenFar o p z e) :
    ∃ l t k, SixGoalHiddenOutPlaces o p z f e l t k h := by
  obtain ⟨l, hl, ol, first⟩ := far
  have N := sixGoalHidden_none hp le G
  have str : ∀ i, i ≠ e → o * p i 0 < o * p e 0 := fun i ie => fiveGoal_strict B.he (fun j => by rw [le]; exact B.top j) ie
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  -- a robot outside is hidden from `e` by a robot of the circle
  have hid : ∀ i, (o * p i 0 - o * p z 0) * (o * p e 0 - o * p i 0) < (p z 1 - p i 1) ^ 2 → ∃ k, o * p i 0 < o * p k 0 ∧ o * p k 0 < o * p e 0 ∧ (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0) ∧
      (o * p e 0 - o * p k 0) * (p z 1 - p i 1) = (p z 1 - p k 1) * (o * p e 0 - o * p i 0) := fun i oi => by
    have ie : i ≠ e := fun h => by rw [h, le] at oi; simp at oi
    have nos : ¬ SeesOpaque p e i := fun h => by
      have := G.circ i ie h
      rw [le] at this
      exact oi.ne' this
    obtain ⟨k, k1, k2, x1, x2, sk, hk, -⟩ := sixGoalHidden_hider hp (str i ie) nos
    have ck := G.circ k k1 sk
    rw [le] at ck hk
    exact ⟨k, x1, x2, ck, hk⟩
  obtain ⟨k, lk, ke, ck, hk⟩ := hid l ol
  have lne : l ≠ e := ne (lk.trans ke)
  -- the sixth robot
  obtain ⟨r, hr⟩ : ∃ r, r ∉ ({f, z, l, k, e} : Finset (Fin n)) := by
    by_contra hno
    push Not at hno
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ {f, z, l, k, e} := fun i _ => hno i
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_five
    rw [Finset.card_univ, Fintype.card_fin, n6] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨rf, rz, rl, rk, re⟩ := hr
  have all : ∀ i, i = z ∨ i = f ∨ i = l ∨ i = r ∨ i = k ∨ i = e := fun i => by
    have hcard : ({r, f, z, l, k, e} : Finset (Fin n)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using ne ke
      · simpa using ⟨ne lk, lne⟩
      · simpa using ⟨ne hl, ne (hl.trans lk), ne B.xe⟩
      · have := B.xf
        simpa using ⟨ne this, ne (this.trans hl), ne (this.trans (hl.trans lk)), ne (this.trans B.xe)⟩
      · simpa using ⟨rf, rz, rl, rk, re⟩
    have hu : ({r, f, z, l, k, e} : Finset (Fin n)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Fintype.card_fin, hcard, n6]
    have := Finset.mem_univ i
    rw [← hu] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hr := B.one r rz rf
  have lr := B.low r rz re
  have lk1 := B.low k (B.nz (hl.trans lk)) (ne ke)
  rcases lt_or_eq_of_le (N r) with or | cr
  · -- outside: on the line of `e`, `k`, `l`
    obtain ⟨k', rk', ke', ck', hk'⟩ := hid r or
    have hkk : k' = k := by
      rcases all k' with h | h | h | h | h | h
      · rw [h] at rk'; linarith
      · rw [h] at rk'; linarith [B.xf]
      · rw [h] at ck'; exact absurd ck' ol.ne'
      · rw [h] at rk'; exact absurd rk' (lt_irrefl _)
      · exact h
      · rw [h] at ke'; exact absurd ke' (lt_irrefl _)
    rw [hkk] at rk' hk'
    rcases le_total (o * p l 0) (o * p r 0) with h | h
    · exact ⟨l, r, k, sixGoalHiddenOut_mk B hp G le hl h rk' ke (Ne.symm rl) ck ol (Or.inl hk) (Or.inr ⟨or, hk'⟩) all⟩
    · exact ⟨r, l, k, sixGoalHiddenOut_mk B hp G le hr h lk ke rl ck or (Or.inl hk') (Or.inr ⟨ol, hk⟩) fun i => by rcases all i with h | h | h | h | h | h <;> simp [h]⟩
  · have lr' := first r hr cr.symm.le
    rcases lt_trichotomy (o * p r 0) (o * p k 0) with h | h | h
    · exact ⟨l, r, k, sixGoalHiddenOut_mk B hp G le hl lr' h ke (Ne.symm rl) ck ol (Or.inl hk) (Or.inl cr.symm) all⟩
    · exfalso
      rw [h, ← ck] at cr
      have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 cr
      exact rk (hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (by linarith)))
    · exact ⟨l, k, r, sixGoalHiddenOut_mk B hp G le hl lk.le h (str r re) (ne lk) cr.symm ol (Or.inr ⟨ck, hk⟩) (Or.inl ck) fun i => by rcases all i with h | h | h | h | h | h <;> simp [h]⟩

variable (H : SixGoalHiddenOutPlaces o p z f e l t k h)
include H

theorem SixGoalHiddenOutPlaces.basic (B : SixGoalFourBase o p z f e) : p l 1 < p z 1 ∧ p t 1 < p z 1 ∧ p k 1 < p z 1 := by
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  exact ⟨B.low l (B.nz a1) (ne (by linarith)), B.low t (B.nz (by linarith)) (ne (by linarith)), B.low k (B.nz (by linarith)) (ne a4)⟩

/-- `t` on the circle is above the line of `e` and `k`. -/
theorem SixGoalHiddenOutPlaces.arc (B : SixGoalFourBase o p z f e) (ct : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0)) :
    (o * p e 0 - o * p t 0) * sixGoalHiddenLine o p z f e (p k) < (o * p e 0 - o * p k 0) * sixGoalHiddenLine o p z f e (p t) :=
  sixGoalHiddenOut_arc B (H.hl.trans_le H.lt) H.tk H.ke (H.basic B).2.2 ct H.ck

/-- **`l` rests, or sinks from the level of `f`.** -/
theorem SixGoalHiddenOutPlaces.first (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : q l = p l ∨ (p l 1 = p f 1 ∧ FiveFirstPairSunk p l (q l)) := by
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  obtain ⟨sf, sz⟩ := sixGoalHiddenOut_first B V.hp a1 fun i hi => by
    rcases H.all i with h | h | h | h | h | h <;> rw [h] at hi ⊢ <;> linarith [B.xf]
  rcases sixGoalHiddenOut_move B V ho a1 (by linarith) with h | ⟨-, h1, -, h2⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h z (B.nz a1).symm sz) (not_le.2 B.lf)
  · exact absurd sf h
  · exact absurd sf h

/-- **`t` rests, or it is on the circle, hidden from `f` by `l`, and slides up along the circle.** -/
theorem SixGoalHiddenOutPlaces.second (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (G : FiveGoalGo m o p e z h y) : q t = p t ∨
    ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∧ (p z 1 - q t 1) ^ 2 = (o * q t 0 - o * p z 0) * (o * p e 0 - o * q t 0) ∧ p t 1 < q t 1 ∧ SixGoalHiddenNear p t (q t) ∧ o * p l 0 < o * p t 0 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ sixGoalHiddenLine o p z f e (p l) = r * sixGoalHiddenLine o p z f e (p t)) := by
  have hp := V.hp
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  have xf := B.xf
  have ht : o * p z 0 < o * p t 0 := by linarith
  have te : o * p t 0 < o * p e 0 := by linarith
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨ll, lt', -⟩ := H.basic B
  have N := sixGoalHidden_none hp H.le G
  have cls : ∀ i, o * p z 0 < o * p i 0 → o * p i 0 < o * p t 0 → i = l := fun i h1 h2 => by
    rcases H.all i with h | h | h | h | h | h
    · rw [h] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h] at h1; linarith
    · exact h
    · rw [h] at h2; exact absurd h2 (lt_irrefl _)
    · rw [h] at h2; linarith
    · rw [h] at h2; linarith
  by_cases sf : SeesOpaque p t f
  · rcases H.tt with ct | ⟨ot, lt2⟩
    · exact Or.inl (sixGoalHidden_between B V ho H.le ht (ne te) sf (sixGoalHidden_chord (e := e) (z := z) hp N ho ct.le (by rw [H.le]; simp) (ne te)))
    · -- everybody is on one line
      exfalso
      have k0 : sixGoalHiddenLine o p z f e (p k) = 0 := H.ff.resolve_right fun h => ot.ne' h.1
      have l1 := H.ll.resolve_right fun h => ot.ne' h.1
      have h1 := sixGoalHiddenOut_through (f := f) l1
      have h2 := sixGoalHiddenOut_through (f := f) lt2
      rw [k0, mul_zero] at h1 h2
      have ek : o * p e 0 - o * p k 0 ≠ 0 := by linarith
      have h1 := (mul_eq_zero.1 h1).resolve_left ek
      have h2 := (mul_eq_zero.1 h2).resolve_left ek
      have lt1 : o * p l 0 < o * p t 0 := lt_of_le_of_ne a2 fun h => H.ne (hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (by
        rw [h] at l1
        have := mul_left_cancel₀ ek (l1.trans lt2.symm)
        linarith)))
      unfold sixGoalHiddenLine at h1 h2
      refine sixGoalHidden_block ho (show o * p f 0 < o * p l 0 by linarith) lt1 ?_ (StageInside.sees_symm sf)
      have h3 : (o * p e 0 - o * p f 0) ≠ 0 := by linarith
      refine mul_left_cancel₀ h3 ?_
      linear_combination (o * p l 0 - o * p f 0) * h2 - (o * p t 0 - o * p f 0) * h1
  obtain ⟨i, i1, i2, si, r, r0, r1, e1, e2⟩ := sixGoalHiddenOut_hid B hp ht sf
  have il := cls i i1 i2
  rw [il] at i2 si e1 e2
  have sz : SeesOpaque p t z := by
    by_contra hno
    obtain ⟨i', i1', i2', -, r', r0', r1', e1', e2'⟩ := sixGoalHiddenOut_hidz hp ht hno
    rw [cls i' i1' i2'] at e1' e2'
    exact sixGoalHiddenOut_two B lt' a1 r0 e1 e2 r0' r1' e1' e2'
  rcases sixGoalHiddenOut_move B V ho ht te with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, se, T, -⟩ | ⟨-, h, -⟩
  · exact Or.inl h
  · exact absurd h sf
  · exact absurd h sf
  · rcases H.tt with ct | ⟨-, lt2⟩
    · rcases T.2.2 ct ⟨l, H.ne, si, ll, H.ol⟩ with h | ⟨h1, h2, -, -, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨ct, h1, h2, h3, i2, 1 - r, by linarith, by linarith, sixGoalHiddenOut_ray e1 e2⟩
    · exfalso
      refine sixGoalHidden_block ho a3 a4 ?_ se
      rw [H.le]
      linear_combination -lt2
  · exact absurd sz h

/-- **`k` rests, or `f` is on the line of `e` and `k`, and `k` slides outwards along the circle.** -/
theorem SixGoalHiddenOutPlaces.third (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (G : FiveGoalGo m o p e z h y) (hk : (o * p z 0 + o * p e 0) / 2 < o * p k 0) : q k = p k ∨
    ((p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0) ∧ p k 1 < q k 1 ∧ o * p k 0 < o * q k 0 ∧ 3 * (o * q k 0 - o * p k 0) < o * p e 0 - o * p k 0 ∧ sixGoalHiddenLine o p z f e (p k) = 0 ∧
      ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) → sixGoalHiddenLine o p z f e (p l) = 0)) := by
  have hp := V.hp
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  have xf := B.xf
  have xk : o * p z 0 < o * p k 0 := by linarith
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨ll, lt', lk⟩ := H.basic B
  have N := sixGoalHidden_none hp H.le G
  have se : SeesOpaque p k e := sixGoalHidden_chord (e := e) (z := z) hp N ho H.ck.le (by rw [H.le]; simp) (ne a4)
  have sz : SeesOpaque p k z := sixGoalHidden_chord (e := e) (z := z) hp N ho H.ck.le (by simp) (B.nz xk)
  by_cases sf : SeesOpaque p k f
  · exact Or.inl (sixGoalHidden_between B V ho H.le xk (ne a4) sf se)
  obtain ⟨i, i1, i2, si, r, r0, r1, e1, e2⟩ := sixGoalHiddenOut_hid B hp xk sf
  have R := sixGoalHiddenOut_ray (z := z) (e := e) e1 e2
  have r1' : 0 < 1 - r := by linarith
  have ek : 0 < o * p e 0 - o * p k 0 := by linarith
  -- the hider is outside, and `f` is on the line
  obtain ⟨oi, li, k0, lz⟩ : (o * p i 0 - o * p z 0) * (o * p e 0 - o * p i 0) < (p z 1 - p i 1) ^ 2 ∧ p i 1 < p z 1 ∧ sixGoalHiddenLine o p z f e (p k) = 0 ∧
      ((p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) → sixGoalHiddenLine o p z f e (p l) = 0) := by
    have notT : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) → i ≠ t := fun ct h => by
      have A := H.arc B ct
      rw [h] at R
      rcases H.ff with h1 | ⟨-, h1⟩
      · rw [h1, mul_zero] at R; rw [h1, R, mul_zero, mul_zero] at A; exact lt_irrefl _ A
      · rw [h1] at R
        have := (mul_eq_zero.1 R.symm).resolve_left r1'.ne'
        rw [h1, this, mul_zero, mul_zero] at A; exact lt_irrefl _ A
    rcases H.all i with h | h | h | h | h | h
    · rw [h] at i1; exact absurd i1 (lt_irrefl _)
    · rw [h] at i1; linarith
    · rw [h] at R ⊢
      have k0 : sixGoalHiddenLine o p z f e (p k) = 0 := by
        rcases H.ff with h1 | ⟨ct, h1⟩
        · exact h1
        exfalso
        have A := H.arc B ct
        rw [h1, mul_zero] at A
        have kn : sixGoalHiddenLine o p z f e (p k) < 0 := by
          by_contra h
          exact absurd A (not_lt.2 (mul_nonneg (by linarith) (not_lt.1 h)))
        rcases H.ll with h2 | ⟨-, h2⟩
        · have h3 := sixGoalHiddenOut_through (f := f) h2
          rw [R] at h3
          nlinarith [mul_pos_of_neg_of_neg kn (show (o * p e 0 - o * p k 0) * (1 - r) - (o * p e 0 - o * p l 0) < 0 by nlinarith)]
        · have h3 := sixGoalHiddenOut_through (f := f) h2
          rw [h1, mul_zero, R] at h3
          rcases mul_eq_zero.1 h3 with h | h
          · linarith
          · exact (mul_neg_of_pos_of_neg r1' kn).ne h
      exact ⟨H.ol, ll, k0, fun _ => by rw [R, k0, mul_zero]⟩
    · rw [h] at R ⊢
      rcases H.tt with ct | ⟨ot, -⟩
      · exact absurd h (notT ct)
      · exact ⟨ot, lt', H.ff.resolve_right fun h => ot.ne' h.1, fun ct => absurd ct ot.ne'⟩
    · rw [h] at i2; exact absurd i2 (lt_irrefl _)
    · rw [h] at i2; linarith
  rcases sixGoalHiddenOut_move B V ho xk a4 with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, T, -⟩ | ⟨-, h, -⟩
  · exact Or.inl h
  · exact absurd h sf
  · exact absurd h sf
  · rcases T.2.2 H.ck ⟨i, ne i2, si, li, oi⟩ with h | ⟨h1, h2, -, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, h3 (by linarith), ?_, k0, lz⟩
      have := (sixGoalHiddenOut_near ho h4).1 e a4
      linarith [le_abs_self (o * q k 0 - o * p k 0)]
  · exact absurd sz h

end Far

section Leave

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l t u v w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y y' : P}

/-- `l` is lower than `t`. -/
theorem SixGoalHiddenOutPlaces.lower (H : SixGoalHiddenOutPlaces o p z f e l t k h) (B : SixGoalFourBase o p z f e) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) : p l 1 < p t 1 := by
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  obtain ⟨ll, lt', lk⟩ := H.basic B
  have ek : 0 < o * p e 0 - o * p k 0 := by linarith
  have et : 0 < o * p e 0 - o * p t 0 := by linarith
  -- on a common line through `e` the closer robot is the lower one
  have key : ∀ c d : ℝ, 0 < c → 0 < d → c * (p z 1 - p l 1) = d * (o * p e 0 - o * p l 0) → c * (p z 1 - p t 1) = d * (o * p e 0 - o * p t 0) → p l 1 < p t 1 := fun c d c0 d0 h1 h2 => by
    have lt1 : o * p l 0 < o * p t 0 := lt_of_le_of_ne a2 fun h => H.ne (hp (P_ext (by rcases ho with rfl | rfl <;> linarith) (by
      rw [h] at h1
      have := mul_left_cancel₀ c0.ne' (h1.trans h2.symm)
      linarith)))
    by_contra hno
    nlinarith [mul_nonneg c0.le (sub_nonneg.2 (not_lt.1 hno)), mul_pos d0 (sub_pos.2 lt1)]
  rcases H.ll with h1 | ⟨ct, h1⟩
  · rcases H.tt with ct | ⟨-, h2⟩
    · have := sixGoalHidden_above (x := o * p t 0 - o * p z 0) (a := o * p k 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (y := p z 1 - p t 1) (d := p z 1 - p k 1) (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [ct]; ring) (by rw [H.ck]; ring)
      by_contra hno
      nlinarith [mul_nonneg ek.le (sub_nonneg.2 (not_lt.1 hno)), mul_nonneg (sub_pos.2 lk).le (sub_nonneg.2 a2)]
    · exact key _ _ ek (sub_pos.2 lk) h1 h2
  · exact key _ _ et (sub_pos.2 lt') h1 (by ring)

/-- **The states of the side between a departure and level ends**: from each of them no end goes inwards. -/
def SixGoalHiddenOutState (o : ℝ) (p : Config n) (z f : Fin n) : Prop :=
  (∃ e u a b, SixGoalHiddenOutHigh o p z f e u a b ∨ SixGoalHiddenOutFirm o p z f e u a b ∨ SixGoalHiddenOutGone o p z f e u a b ∨ SixGoalHiddenOutPause o p z f e u a b ∨ SixGoalHiddenOutLow o p z f e u a b ∨
    SixGoalHiddenOutMid o p z f e u a b) ∨ SixGoalHiddenDone o p z f

set_option maxHeartbeats 4000000 in
/-- **The round of a departure with `SixGoalHiddenFar`**, for six robots: afterwards one of the states holds. -/
theorem SixGoalHiddenOutPlaces.leave (H : SixGoalHiddenOutPlaces o p z f e l t k h) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1)
    (G : FiveGoalGo m o p e z h (q e)) : SixGoalHiddenOutState o q z f := by
  have hp := V.hp
  have xf := B.xf
  have xe := B.xe
  have a1 := H.hl
  have a2 := H.lt
  have a3 := H.tk
  have a4 := H.ke
  have x1 := G.x1
  have x2 := G.x2
  have ho' := fiveInside_neg ho
  have ne : ∀ {x y : Fin n}, o * p x 0 < o * p y 0 → x ≠ y := fun h h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨ll, lt', lk⟩ := H.basic B
  have low1 := H.lower B hp ho
  have N := sixGoalHidden_none hp H.le G
  have xh : o * p h 0 - o * p z 0 < 3 / 4 * (o * p e 0 - o * p z 0) := by
    obtain ⟨-, c1, -⟩ := fiveFourWhole_cos G.hm
    obtain ⟨g1, -⟩ := G.heir
    unfold fiveFarWidth at g1
    nlinarith [mul_lt_mul_of_pos_left c1 (show 0 < o * p e 0 - o * p z 0 by linarith)]
  have hk : o * p h 0 ≤ o * p k 0 := by
    rcases H.hh with h' | ⟨h', -⟩ <;> rw [h']
    exact a3.le
  have th : o * p t 0 ≤ o * p h 0 := by
    rcases H.hh with h' | ⟨h', -⟩ <;> rw [h']
    exact a3.le
  have cl := B.land V ho H.le G
  have dep := G.dep
  rw [H.le] at dep
  have R1 := H.first B V ho
  have R2 := H.second B V ho G
  have R3 := H.third B V ho G (by linarith)
  -- how far `z` moves
  have Z : q z = p z ∨ (FiveFirstPairSunk p z (q z) ∧ q z ≠ p z) := or_iff_not_imp_left.2 fun hz => ⟨(sixGoalFour_moves V B.top (B.zmid ho).1 (B.zmid ho).2 hz).1, hz⟩
  have near : ∀ i, o * p z 0 < o * p i 0 → 3 * (o * q z 0 - o * p z 0) < o * p i 0 - o * p z 0 ∧ 3 * (p z 1 - q z 1) < o * p i 0 - o * p z 0 := fun i hi => by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; constructor <;> linarith
    · obtain ⟨t1, -, t3⟩ := sixGoalSteep_sunk ho T hi
      exact ⟨t1, t3⟩
  obtain ⟨n1, n2⟩ := near l a1
  have η0 : q z 1 ≤ p z 1 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]
    · exact T.1.le
  -- `l`
  have nl : SixGoalHiddenNear p l (q l) ∧ q l 1 ≤ p l 1 := by
    rcases R1 with h | ⟨-, h⟩
    · rw [h]; exact ⟨sixGoalHiddenOut_rest l, le_rfl⟩
    · exact ⟨sixGoalHiddenOut_sunk h, h.1.le⟩
  obtain ⟨nl, ly⟩ := nl
  have l1 := (sixGoalHiddenOut_near ho nl).2 z a1
  have l2 := (sixGoalHiddenOut_near ho nl).1 k (by linarith)
  have l3 := le_abs_self (o * q l 0 - o * p l 0)
  have l4 := neg_abs_le (o * q l 0 - o * p l 0)
  have l5 : o * p l 0 - o * p z 0 < 3 * (p z 1 - p l 1) := sixGoalHiddenOut_deep (W := o * p e 0 - o * p z 0) (by linarith) (by linarith) (by linarith) (by
    have := H.ol
    rw [show o * p e 0 - o * p z 0 - (o * p l 0 - o * p z 0) = o * p e 0 - o * p l 0 by ring]; exact this.le)
  -- `t`
  have t0 : o * p l 0 ≤ o * q t 0 ∧ o * q t 0 < o * p k 0 ∧ 6 * (o * q t 0 - o * p z 0) ≤ 5 * (o * p e 0 - o * p z 0) ∧ p t 1 ≤ q t 1 ∧ (o * q t 0 - o * p z 0) * (o * p e 0 - o * q t 0) ≤ (p z 1 - q t 1) ^ 2 := by
    rcases R2 with h | ⟨-, c1, c2, c3, c4, -⟩
    · rw [h]; exact ⟨a2, a3, by linarith, le_rfl, N t⟩
    · have d1 := (sixGoalHiddenOut_near ho c3).2 l c4
      have d2 := (sixGoalHiddenOut_near ho c3).1 k a3
      have d3 := (sixGoalHiddenOut_near ho c3).1 e (by linarith)
      have d4 := le_abs_self (o * q t 0 - o * p t 0)
      have d5 := neg_abs_le (o * q t 0 - o * p t 0)
      exact ⟨by linarith, by linarith, by linarith, c2.le, c1.ge⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := t0
  have below : ∀ i, q i 1 ≤ p z 1 := fun i => by rw [V.eq]; exact sixGoalFewRounds_below V.ch hp V.hb V.hs V.hL B.top i
  have t6 : o * q t 0 - o * p z 0 < 3 * (p z 1 - q t 1) := sixGoalHiddenOut_deep (W := o * p e 0 - o * p z 0) (by linarith) t3 (by linarith [below t]) (by
    rw [show o * p e 0 - o * p z 0 - (o * q t 0 - o * p z 0) = o * p e 0 - o * q t 0 by ring]; exact t5)
  -- `k`
  have ck : (p z 1 - q k 1) ^ 2 = (o * q k 0 - o * p z 0) * (o * p e 0 - o * q k 0) ∧ p k 1 ≤ q k 1 ∧ o * p k 0 ≤ o * q k 0 ∧ 3 * (o * q k 0 - o * p k 0) < o * p e 0 - o * p k 0 := by
    rcases R3 with h | ⟨h1, h2, h3, h4, -⟩
    · rw [h]; exact ⟨H.ck, le_rfl, le_rfl, by linarith⟩
    · exact ⟨h1, h2.le, h3.le, h4⟩
  obtain ⟨c1, c2, c3, c4⟩ := ck
  have c5 : o * q k 0 < o * p e 0 := by linarith
  have kz : q k 1 < p z 1 := by
    refine lt_of_le_of_ne (below k) fun h => ?_
    rw [h] at c1
    have := mul_pos (show 0 < o * q k 0 - o * p z 0 by linarith) (sub_pos.2 c5)
    rw [← c1] at this; simp at this
  obtain ⟨of, xf'⟩ := sixGoal_outer V.round V.hb ho' B.hf (sixGoalFour_single V ho B.top B.one xf)
  have xfq : o * q f 0 < o * q z 0 := by
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; linarith
    · linarith [(sixGoalSteep_sunk ho' T (show -o * p z 0 < -o * p f 0 by linarith)).1]
  have side : ∀ i, i ≠ z → i ≠ f → o * q z 0 < o * q i 0 := fun i h1 h2 => by
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    all_goals linarith
  have back : ∀ i, o * q z 0 < o * q i 0 → i = l ∨ i = t ∨ i = k ∨ i = e := fun i hi => by
    rcases H.all i with rfl | rfl | h
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (not_lt.2 xfq.le)
    · exact h
  have oe : Outer o q k := fun i ik => by
    left
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · exact absurd rfl ik
    · linarith
  have lz : q l 1 < q z 1 := by linarith
  have tz : q t 1 < q z 1 := by linarith
  have ez : q e 1 < q z 1 := by linarith
  have fz : f ≠ z := ne xf
  have xk : o * p z 0 < o * p k 0 := by linarith
  have xt : o * p z 0 < o * p t 0 := by linarith
  -- `f`
  rcases sixGoalHidden_single B V ho with hf | hf
  swap
  · refine Or.inr (Or.inr (Or.inr ?_))
    rcases Z with hz | ⟨T, hz⟩
    · left
      refine ⟨⟨e, by linarith⟩, side, xfq, by rw [hz, hf], fun i h1 h2 => ?_⟩
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact lz
      · exact tz
      · rw [hz]; exact kz
      · exact ez
    · right
      refine ⟨f, ⟨-o, ho', of⟩, fun i h2 => ?_⟩
      rw [hf]
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact T.1
      · exact absurd rfl h2
      · linarith
      · linarith
      · exact kz
      · linarith
  have fq : q f 1 < q z 1 := by
    rw [hf]
    rcases Z with hz | ⟨T, -⟩
    · rw [hz]; exact B.lf
    · exact B.hidden hp ho H.le G T
  have fq' : p f 1 < q z 1 := by rw [← hf]; exact fq
  have xfq' : o * p f 0 < o * q z 0 := by rw [← hf]; exact xfq
  have base : q k 1 ≤ q z 1 → SixGoalFourBase o q z f k := fun hle => by
    have low : ∀ i, i ≠ z → i ≠ k → q i 1 < q z 1 := fun i h1 h2 => by
      rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact fq
      · exact lz
      · exact tz
      · exact absurd rfl h2
      · exact ez
    exact ⟨oe, by linarith, fun i => by
      by_cases h1 : i = z
      · rw [h1]
      by_cases h2 : i = k
      · rw [h2]; exact hle
      exact (low i h1 h2).le, side, xfq, fq, low⟩
  have zl := side l (B.nz a1) (B.nf a1)
  have zt := side t (B.nz xt) (B.nf xt)
  have zk := side k (B.nz xk) (B.nf xk)
  have ze := side e (B.nz xe) (B.nf xe)
  have lnt := H.ne
  have lne : l ≠ e := ne (by linarith)
  have tne : t ≠ e := ne (by linarith)
  have kne : k ≠ e := ne a4
  have lnk : l ≠ k := ne (by linarith)
  have tnk : t ≠ k := ne a3
  have lk' : o * q l 0 < o * q k 0 := by linarith
  have tk' : o * q t 0 < o * q k 0 := by linarith
  have ek' : o * q e 0 < o * q k 0 := by linarith
  have T1 : SixGoalHiddenOutTeam o q z k l t e := ⟨zl, zt, ze, lk', tk', ek', lnt, lne, tne, fun i hi => by rcases back i hi with h | h | h | h <;> simp [h]⟩
  have T2 : SixGoalHiddenOutTeam o q z k e l t := ⟨ze, zl, zt, ek', lk', tk', lne.symm, tne.symm, lnt, fun i hi => by rcases back i hi with h | h | h | h <;> simp [h]⟩
  have T3 : SixGoalHiddenOutTeam o q z k t l e := ⟨zt, zl, ze, tk', lk', ek', lnt.symm, tne, lne, fun i hi => by rcases back i hi with h | h | h | h <;> simp [h]⟩
  -- the line from `f` to the old place of `e`
  have E0 : 0 < o * p e 0 - o * p f 0 := by linarith
  have D0 : 0 < p z 1 - p f 1 := sub_pos.2 B.lf
  have form : ∀ y : P, sixGoalHiddenLine o p z f e y = (y 1 - p f 1) * (o * p e 0 - o * p f 0) - (p z 1 - p f 1) * (o * y 0 - o * p f 0) := fun y => by unfold sixGoalHiddenLine; ring
  have up : ∀ y : P, 0 ≤ sixGoalHiddenLine o p z f e y → o * p f 0 < o * y 0 → p f 1 < y 1 := fun y h1 h2 => by
    rw [form] at h1
    by_contra hno
    nlinarith [mul_pos D0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) E0.le]
  have line : ∀ u, 0 ≤ sixGoalHiddenLine o p z f e (q u) → o * p f 0 < o * q u 0 → ∀ W, o * p e 0 < o * q z 0 + W → SixGoalHiddenOutLine o q z f u W := fun u h1 h2 W hW => by
    have h3 := up _ h1 h2
    rw [form] at h1
    rw [sixGoalHiddenOut_line, hf]
    nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 hW), mul_nonneg (sub_nonneg.2 η0) (sub_pos.2 h2).le]
  have wide : q k 1 ≤ q z 1 → o * p e 0 < o * q z 0 + (4 * (o * q k 0 - o * q z 0) + 3 * (q z 1 - q k 1)) := fun h => by linarith
  rcases lt_trichotomy (q z 1) (q k 1) with kt | kt | kt
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ⟨o, ho, oe⟩, fun i h2 => ?_⟩)))
    rcases H.all i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kt
    · linarith
    · linarith
    · linarith
    · exact absurd rfl h2
    · linarith
  · -- `k` has come to the new level of `z`
    have B' := base kt.ge
    have hz : q z ≠ p z := fun h => by rw [h] at kt; exact kz.ne kt.symm
    have hkq : q k ≠ p k := fun h => by
      have sz : SeesOpaque p z k := sixGoalHidden_chord (e := e) (z := z) hp N ho (by simp) H.ck.le (B.nz xk).symm
      rcases sixGoalTops_level V B.top (B.zmid ho).1 (B.zmid ho).2 (B.nz xk) sz with h' | h'
      · exact hz h'
      · rw [h] at kt; exact h' kt
    obtain ⟨-, -, d3, -, k0, l0⟩ := R3.resolve_left hkq
    have ct : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) := by
      rcases H.hh with h' | ⟨-, h'⟩
      swap
      · exact h'
      exfalso
      rw [h'] at xh
      have := sixGoalHiddenOut_deep (x := o * q k 0 - o * p z 0) (y := p z 1 - q k 1) (W := o * p e 0 - o * p z 0) (by linarith) (by linarith) (by linarith) (by rw [c1]; exact le_of_eq (by ring))
      linarith
    have l0 := l0 ct
    have t0 : 0 < sixGoalHiddenLine o p z f e (p t) := by
      have := H.arc B ct
      rw [k0, mul_zero] at this
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
    have qt : q t = p t := R2.resolve_right fun ⟨_, _, _, _, _, r, r0, _, h⟩ => by
      rw [l0] at h; exact (mul_pos r0 t0).ne h
    have ql : q l = p l := R1.resolve_right fun h => (up _ l0.ge (by linarith)).ne' h.1
    have e0 : 0 < sixGoalHiddenLine o p z f e (q e) := by
      have := sixGoalHiddenOut_arc (y := q e) (y' := p k) B (by linarith) (by linarith) a4 lk cl H.ck
      rw [k0, mul_zero] at this
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
    have k1 : sixGoalHiddenLine o p z f e (q k) < 0 := by
      have := sixGoalHiddenOut_arc (y := p k) (y' := q k) B xk d3 c5 kz H.ck c1
      rw [k0, mul_zero] at this
      by_contra h
      exact absurd this (not_lt.2 (mul_nonneg (by linarith) (not_lt.1 h)))
    rw [← ql] at l0
    have et : o * q e 0 < o * q t 0 := by
      rcases H.hh with h' | ⟨h', -⟩
      · exfalso
        rw [h'] at xh
        have := sixGoalHiddenOut_deep (x := o * q k 0 - o * p z 0) (y := p z 1 - q k 1) (W := o * p e 0 - o * p z 0) (by linarith) (by linarith) (by linarith) (by rw [c1]; exact le_of_eq (by ring))
        linarith
      · rw [h'] at x2; rw [qt]; exact x2
    have xl' : o * q l 0 ≤ o * q t 0 := by rw [ql, qt]; exact a2
    have high : ∀ i, o * q z 0 < o * q i 0 → p f 1 < q i 1 := fun i hi => by
      rcases back i hi with h | h | h | h <;> rw [h]
      · exact up _ l0.ge (by linarith)
      · exact up _ (by rw [qt]; exact t0.le) (by linarith)
      · linarith
      · exact up _ e0.le (by linarith)
    have see : ∀ i, o * q z 0 < o * q i 0 → SeesOpaque q i f ∧ q f 1 < q i 1 := fun i hi => by
      refine ⟨?_, by rw [hf]; exact high i hi⟩
      by_contra hno
      obtain ⟨j, j1, j2, -, r, r0, r1, e1, e2⟩ := sixGoalHiddenOut_hid B' V.hq hi hno
      rw [hf] at e1 e2
      have R := sixGoalHiddenOut_ray (z := z) (e := e) e1 e2
      have r1' : 0 < 1 - r := by linarith
      rcases back i hi with h | h | h | h <;> rw [h] at R e1 e2 j2
      · rw [l0, mul_zero] at R
        rcases back j j1 with h | h | h | h <;> rw [h] at R j2
        · exact lt_irrefl _ j2
        · linarith
        · linarith
        · exact e0.ne' R
      · rcases back j j1 with h | h | h | h <;> rw [h] at R j2 e1 e2
        · rw [l0, qt] at R; exact (mul_pos r1' t0).ne R
        · exact lt_irrefl _ j2
        · linarith
        · have xte : o * q t 0 - o * p z 0 ≠ o * q e 0 - o * p z 0 := by linarith
          refine sixGoalHidden_two (F := o * p z 0 - o * p f 0) (D := p z 1 - p f 1) (W := o * p e 0 - o * p z 0) (x := o * q t 0 - o * p z 0) (y := p z 1 - q t 1) (x' := o * q e 0 - o * p z 0) (y' := p z 1 - q e 1)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [qt, ct]; ring) (by rw [cl]; ring) xte ?_ ?_ ?_
          · rw [qt]; unfold sixGoalHiddenLine at t0; linarith
          · unfold sixGoalHiddenLine at e0; linarith
          · linear_combination (o * q t 0 - o * p f 0) * e1 - (q t 1 - p f 1) * e2
      · rcases back j j1 with h | h | h | h <;> rw [h] at R j2
        · rw [l0] at R; exact (mul_neg_of_pos_of_neg r1' k1).ne' R
        · rw [qt] at R; linarith [mul_neg_of_pos_of_neg r1' k1]
        · exact lt_irrefl _ j2
        · linarith [mul_neg_of_pos_of_neg r1' k1]
      · rcases back j j1 with h | h | h | h <;> rw [h] at R j2
        · rw [l0] at R; exact (mul_pos r1' e0).ne R
        · linarith
        · linarith
        · exact lt_irrefl _ j2
    have wide := wide kt.ge
    rw [← kt, sub_self, mul_zero, add_zero] at wide
    rcases le_total (o * q l 0) (o * q e 0) with h | h
    · exact Or.inl ⟨k, l, t, e, Or.inr (Or.inr (Or.inr (Or.inl ⟨B', T1, kt.symm, xl', h, see, line l l0.ge (by linarith) _ wide⟩)))⟩
    · exact Or.inl ⟨k, e, l, t, Or.inr (Or.inr (Or.inr (Or.inl ⟨B', T2, kt.symm, h, et.le, see, line e e0.le (by linarith) _ wide⟩)))⟩
  · -- `k` is lower than `z`
    have B' := base kt.le
    have wide := wide kt.le
    have width : SixGoalFourWidth o q z k (4 * (o * q k 0 - o * q z 0) + 3 * (q z 1 - q k 1)) := Or.inl ⟨kt, rfl⟩
    have nume : ∀ F, SixGoalFourNum (o * q e 0 - o * q z 0) (q z 1 - q e 1) (4 * (o * q k 0 - o * q z 0) + 3 * (q z 1 - q k 1)) F := fun F => by
      have key := sixGoalFour_start (s := o * q e 0 - o * p z 0) (X := o * q k 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (d := p z 1 - q e 1) (H := p z 1 - q k 1) (η := p z 1 - q z 1)
        (v := o * q e 0 - o * q z 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [cl]; ring) (by linarith) (by rw [c1]; ring) (by linarith) (by linarith)
        (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      refine sixGoalFour_num (by linarith) (by linarith) (by linarith) ?_
      convert key using 2 <;> ring
    rcases le_or_gt 0 (sixGoalHiddenLine o p z f e (p l)) with l0 | l0
    · -- `l` is on the line or above it
      have fl := up _ l0 (by linarith)
      have ql : q l = p l := R1.resolve_right fun h => fl.ne' h.1
      rcases le_or_gt (o * q l 0) (o * q e 0) with h | h
      · refine Or.inl ⟨k, l, t, e, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B', T1, kt, by rw [hf, ql]; exact fl, by rw [ql]; linarith, by rw [ql]; exact t1, h, fun h' => ?_, line l (by rw [ql]; exact l0) (by linarith) _ wide⟩))))⟩
        rw [ql] at h'
        have ol := H.ol
        rw [h', ← cl] at ol
        have := lt_of_pow_lt_pow_left₀ 2 (by linarith) ol
        rw [hf]; linarith
      · refine Or.inr (Or.inr (Or.inl ⟨k, e, B', ze, kne.symm, fun i hi ie => ?_, _, width, nume _⟩))
        rcases back i hi with h' | h' | h' | h'
        · rw [h']; exact h
        · rw [h']; rw [ql] at h; linarith
        · rw [h']; exact ek'
        · exact absurd h' ie
    · -- `l` is below the line
      have ek : 0 < o * p e 0 - o * p k 0 := by linarith
      have eT : 0 < o * p e 0 - o * p t 0 := by linarith
      have eL : 0 < o * p e 0 - o * p l 0 := by linarith
      obtain ⟨ct, t0⟩ : (p z 1 - p t 1) ^ 2 = (o * p t 0 - o * p z 0) * (o * p e 0 - o * p t 0) ∧ sixGoalHiddenLine o p z f e (p t) = 0 := by
        refine H.ff.resolve_left fun k0 => ?_
        rcases H.ll with h1 | ⟨ct, h1⟩
        · have h2 := sixGoalHiddenOut_through (f := f) h1
          rw [k0, mul_zero] at h2
          exact (mul_neg_of_pos_of_neg ek l0).ne h2
        · have h2 := sixGoalHiddenOut_through (f := f) h1
          have h3 := H.arc B ct
          rw [k0, mul_zero] at h3
          have h4 := (pos_iff_pos_of_mul_pos h3).1 ek
          linarith [mul_neg_of_pos_of_neg eT l0, mul_pos eL h4]
      have qt : q t = p t := R2.resolve_right fun ⟨_, _, _, _, _, r, _, _, h⟩ => by
        rw [t0, mul_zero] at h; exact l0.ne h
      have te : o * q t 0 ≠ o * q e 0 := fun h => by
        rw [qt] at h
        have h3 := ct
        rw [h, ← cl] at h3
        have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h3
        exact tne (V.hq (P_ext (by rw [qt]; rcases ho with rfl | rfl <;> linarith) (by rw [qt]; linarith)))
      -- the marker `v`, and `l` closer to `z` than it or not
      have mid : ∀ v b, SixGoalHiddenOutTeam o q z k v l b → o * q v 0 < o * q b 0 → 0 ≤ sixGoalHiddenLine o p z f e (q v) →
          (∀ F, SixGoalFourNum (o * q v 0 - o * q z 0) (q z 1 - q v 1) (4 * (o * q k 0 - o * q z 0) + 3 * (q z 1 - q k 1)) F) → SixGoalHiddenOutState o q z f := fun v b T vb v0 N => by
        have xv : o * p f 0 < o * q v 0 := xfq'.trans T.xu
        have fv := up _ v0 xv
        rcases le_or_gt (o * q l 0) (o * q v 0) with h | h
        · refine Or.inl ⟨k, v, l, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨B', T, by rw [hf]; exact fv, h, vb, ?_, _, width, N _⟩))))⟩
          have xl : o * p f 0 < o * q l 0 := by linarith
          rw [hf]
          rcases R1 with ql | ⟨h1, h2⟩
          · rw [← ql, form] at l0
            rw [form] at v0
            have h3 := mul_pos (neg_pos.2 l0) (sub_pos.2 xv)
            have h4 := mul_nonneg v0 (sub_pos.2 xl).le
            by_contra hno
            have h5 := mul_nonneg E0.le (sub_nonneg.2 (not_lt.1 hno))
            linarith
          · have h3 := h2.1
            nlinarith [mul_pos (sub_pos.2 fv) (sub_pos.2 xl), mul_pos (show 0 < p f 1 - q l 1 by linarith) (sub_pos.2 xv)]
        · refine Or.inr (Or.inr (Or.inl ⟨k, v, B', T.xu, fun h => by have := T.ue; rw [h] at this; exact lt_irrefl _ this, fun i hi iv => ?_, _, width, N _⟩))
          rcases T.all i hi with h' | h' | h' | h'
          · exact absurd h' iv
          · rw [h']; exact h
          · rw [h']; exact vb
          · rw [h']; exact T.ue
      rcases lt_or_gt_of_ne te with h | h
      · refine mid t e T3 h (by rw [qt]; exact t0.ge) fun F => ?_
        obtain ⟨m1, m2⟩ := near t xt
        rw [qt] at tz ⊢
        have key := sixGoalFour_start (s := o * p t 0 - o * p z 0) (X := o * q k 0 - o * p z 0) (W := o * p e 0 - o * p z 0) (d := p z 1 - p t 1) (H := p z 1 - q k 1) (η := p z 1 - q z 1)
          (v := o * p t 0 - o * q z 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [ct]; ring) (by linarith) (by rw [c1]; ring) (by linarith) (by linarith)
          (Or.inl ⟨by linarith, by linarith⟩)
        refine sixGoalFour_num (by linarith) (by linarith) (by linarith) ?_
        convert key using 2 <;> ring
      · refine mid e t ⟨ze, zl, zt, ek', lk', tk', lne.symm, tne.symm, lnt, T2.all⟩ h ?_ nume
        rw [qt] at h
        have := sixGoalHiddenOut_arc (y := q e) (y' := p t) B (by linarith) h (by linarith) lt' cl ct
        rw [t0, mul_zero] at this
        exact ((pos_iff_pos_of_mul_pos this).1 eT).le

end Leave


/-! ## Runs -/

section States

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **After every departure one of the states holds**, for six robots. -/
theorem sixGoalHiddenOut_leave (n6 : n = 6) (B : SixGoalFourBase o p z f e) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) :
    SixGoalHiddenOutState o q z f := by
  by_cases far : SixGoalHiddenFar o p z e
  · obtain ⟨le, h, G⟩ := B.go V ho hd
    obtain ⟨l, t, k, H⟩ := sixGoalHiddenOut_places n6 B V.hp ho le G far
    exact H.leave B V ho G
  · exact Or.inr (sixGoalHidden_leave n6.le B V hL' ho hd far)

/-- **In these states no end goes inwards**, for every number of robots. -/
theorem SixGoalHiddenOutState.last (H : SixGoalHiddenOutState o p z f) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) : ¬ Departure p q := by
  rcases H with ⟨e, u, a, b, H⟩ | H
  swap
  · exact H.last V ho
  have key : SixGoalFourBase o p z f e → ¬ FiveLosses.DepartsAt o p q → ¬ Departure p q := fun B hd h => by
    obtain ⟨o', ho', h⟩ := sixGoalTops_departure.1 h
    have split : o' = o ∨ o' = -o := by rcases ho' with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
    rcases split with rfl | rfl
    · exact hd h
    · exact sixGoalFour_single V ho B.top B.one B.xf h
  rcases H with H | H | H | H | H | H
  · exact key H.base (H.stays V ho)
  · exact key H.base (H.next V ho).1
  · exact key H.base (H.stays V ho)
  · exact key H.base (H.next V ho).1
  · exact key H.base (H.next V ho).1
  · exact key H.base (H.next V ho).1

/-- **They last**, for at most six robots. -/
theorem SixGoalHiddenOutState.next (n6 : n ≤ 6) (H : SixGoalHiddenOutState o p z f) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) : SixGoalHiddenOutState o q z f := by
  have dead : SixGoalFourDead o q z f → SixGoalHiddenOutState o q z f := fun h => Or.inr (Or.inr h)
  rcases H with ⟨e, u, a, b, H⟩ | H
  swap
  · exact Or.inr (H.next n6 V hL' ho)
  rcases H with H | H | H | H | H | H
  · rcases H.next V hL' ho with h | h | h | h | h
    · exact Or.inl ⟨e, u, a, b, Or.inl h⟩
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨e, u, b, a, Or.inr (Or.inr (Or.inl h))⟩
    · exact dead h
  · rcases (H.next V ho).2 hL' with h | h
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inl h)⟩
    · exact dead h
  · rcases H.next V hL' ho with h | h
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inr (Or.inl h))⟩
    · exact dead h
  · rcases (H.next V ho).2 hL' with h | h | h | h
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨e, u, a, b, Or.inl h⟩
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inl h)⟩
    · exact dead h
  · rcases (H.next V ho).2 hL' with h | h | h | h
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact Or.inl ⟨e, u, a, b, Or.inl h⟩
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inl h)⟩
    · exact dead h
  · rcases (H.next V ho).2 hL' with h | h
    · exact Or.inl ⟨e, u, a, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · exact dead h

end States

section Runs

variable {n m r T N : ℕ} {col : Fin n → Fin m} {e f z : Fin n} {o : ℝ} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ → ℕ}

/-- **At most one departure before level ends, from every start with one robot on one side of the top robot `z`**, for six robots.  All hypotheses are on round `r` and on the program. -/
theorem sixGoalHiddenOut_one (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (departures c r T).card ≤ 1 := by
  have hb := B.broad
  have split : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → o' = o ∨ o' = -o := fun o' h => by rcases h with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
  have key : ∀ k, r ≤ k → k < T → ((∃ e, SixGoalFourBase o (c k) z f e) ∧ (departures c r k).card = 0) ∨ (SixGoalHiddenOutState o (c k) z f ∧ (departures c r k).card ≤ 1) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => Or.inl ⟨⟨e, B⟩, by unfold departures; rw [Finset.Ico_self]; simp⟩
    | succ k h1 ih =>
      intro h2
      obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 (by omega)
      have hL' := hL (k + 1) (by omega) h2
      rcases ih (by omega) with ⟨⟨e, B⟩, h0⟩ | ⟨H, h0⟩
      swap
      · exact Or.inr ⟨H.next n6.le V hL' ho, by rw [(sixGoalTops_more (c := c) h1).2 (H.last V ho)]; exact h0⟩
      have h3 := (sixGoalTops_more (c := c) h1).1
      by_cases hd : FiveLosses.DepartsAt o (c k) (c (k + 1))
      · exact Or.inr ⟨sixGoalHiddenOut_leave n6 B V hL' ho hd, by omega⟩
      have nd : ¬ Departure (c k) (c (k + 1)) := fun h => by
        obtain ⟨o', ho', h⟩ := sixGoalTops_departure.1 h
        rcases split o' ho' with rfl | rfl
        · exact hd h
        · exact sixGoalFour_single V ho B.top B.one B.xf h
      rcases B.next V hL' ho hd with ⟨-, B'⟩ | H
      · exact Or.inl ⟨⟨e, B'⟩, by rw [(sixGoalTops_more (c := c) h1).2 nd]; exact h0⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr H)), by omega⟩
  rcases Nat.lt_or_ge r T with rT | rT
  swap
  · unfold departures
    rw [Finset.Ico_eq_empty_of_le rT]; simp
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have h1 := sixGoalTops_more (c := c) (show r ≤ k by omega)
  rcases key k (by omega) (by omega) with ⟨-, h0⟩ | ⟨H, h0⟩
  · omega
  · obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (k := k) (by omega) (by omega)
    rw [h1.2 (H.last V ho)]; exact h0

/-- **At most one level of a departure**, from such a start. -/
theorem sixGoalHiddenOut_levels (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c r) z f e) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    ((departures c r T).image fun k => sixGoalFewRoundsTop (c k)).card ≤ 1 :=
  Finset.card_image_le.trans (sixGoalHiddenOut_one n6 hχ hr ho B hL)

/-- **Level ends in fewer than 60 epochs** from such a start, for six robots. -/
theorem sixGoalHiddenOut_epochs (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t r) (ho : o = 1 ∨ o = -1) (B : SixGoalFourBase o (c (t 0)) z f e)
    (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) : N < 60 := by
  have := sixGoalFewRounds_count n6.le hχ hr z hE hL (sixGoalHiddenOut_levels n6 hχ hr ho B hL)
  omega

end Runs

section Lone

variable {n m r T N : ℕ} {col : Fin n → Fin m} {e f z : Fin n} {o : ℝ} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ → ℕ}

/-- **At most two departures before level ends, from every start whose top robot `z` is alone on top, between the ends and alone in its column**, for six robots.  With one robot on one side of `z` the bound is 1 (`sixGoalHiddenOut_one`); with two or
three on each side it is `sixGoalTops_two`. -/
theorem sixGoalHiddenOut_lone (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (first : ∀ l, l ≠ z → c r l 1 < c r z 1) (hc : ∀ l, l ≠ z → c r l 0 ≠ c r z 0)
    (some : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ a, o * c r z 0 < o * c r a 0) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (departures c r T).card ≤ 2 := by
  have hp := hr.inj r
  by_cases single : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ ∃ f, o * c r f 0 < o * c r z 0 ∧ ∀ l, o * c r l 0 < o * c r z 0 → l = f
  · obtain ⟨o, ho, f, xf, one⟩ := single
    obtain ⟨e, B⟩ := sixGoalFour_base (f := f) hp ho first xf (fun l h1 h2 => by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.1 h) with h | h
      · exact h2 (one l h)
      · exact hc l h1 (by rcases ho with rfl | rfl <;> linarith)) (some o ho)
    exact (sixGoalHiddenOut_one n6 hχ hr ho B hL).trans one_le_two
  push Not at single
  refine sixGoalTops_two n6.le hχ hr ⟨fun l => ?_, hc, some, fun o ho => ?_⟩ first hL
  · by_cases h : l = z
    · rw [h]
    · exact (first l h).le
  -- two robots on the other side, so at most three on this one
  obtain ⟨a, ha⟩ := some (-o) (fiveInside_neg ho)
  obtain ⟨b, hb, ab⟩ := single o ho a (by linarith)
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun l => o * c r z 0 < o * c r l 0).card ≤ 3 := by
    have hz : ({z, a, b} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨z, a, b, fun h => by rw [← h] at ha; exact lt_irrefl _ ha, fun h => by rw [← h] at hb; exact lt_irrefl _ hb, ab.symm, rfl⟩
    have hd : Disjoint ({z, a, b} : Finset (Fin n)) ((Finset.univ : Finset (Fin n)).filter fun l => o * c r z 0 < o * c r l 0) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      have h2 := (Finset.mem_filter.1 h2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h <;> rw [h] at h2 <;> linarith
    have h1 := Finset.card_le_univ (({z, a, b} : Finset (Fin n)) ∪ (Finset.univ : Finset (Fin n)).filter fun l => o * c r z 0 < o * c r l 0)
    rw [Finset.card_union_of_disjoint hd, hz, Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg⟩ := some o ho
  have mem : ∀ l, o * c r z 0 < o * c r l 0 → l ∈ (Finset.univ : Finset (Fin n)).filter fun l => o * c r z 0 < o * c r l 0 := fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩
  have pos := Finset.card_pos.2 ⟨g, mem g hg⟩
  generalize (Finset.univ : Finset (Fin n)).filter (fun l => o * c r z 0 < o * c r l 0) = S at hcard mem pos
  obtain h | h | h : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    exact ⟨x, x, x, fun l hl => Or.inl (by simpa using mem l hl)⟩
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 h
    exact ⟨x, y, y, fun l hl => by have := mem l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto⟩
  · obtain ⟨x, y, w, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
    exact ⟨x, y, w, fun l hl => by have := mem l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto⟩

/-- **Level ends in fewer than 90 epochs** from such a start, for six robots. -/
theorem sixGoalHiddenOut_loneEpochs (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t r) (first : ∀ l, l ≠ z → c (t 0) l 1 < c (t 0) z 1) (hc : ∀ l, l ≠ z → c (t 0) l 0 ≠ c (t 0) z 0)
    (some : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ a, o * c (t 0) z 0 < o * c (t 0) a 0) (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) : N < 90 := by
  have := sixGoalFewRounds_count n6.le hχ hr z hE hL (Finset.card_image_le.trans (sixGoalHiddenOut_lone n6 hχ hr first hc some hL))
  omega

end Lone

section Example

variable {χ : Choice}

/-- **The hypotheses of `sixGoalHiddenOut_one` can be met with a departure of the case `SixGoalHiddenFar`, and the bound 1 is reached**, for every `Chooser χ`: the places of `sixGoalFour_outside`, six robots, two colours, `T = 1`. -/
theorem sixGoalHiddenOut_example (hχ : Chooser χ) : ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6) (z f e : Fin 6), Run (step5 χ) col σ c ∧ SixGoalFourBase (-1) (c 0) z f e ∧ (∀ k, 0 ≤ k → k < 1 → ¬ Level (c k)) ∧
    FiveLosses.DepartsAt (-1) (c 0) (c 1) ∧ SixGoalHiddenFar (-1) (c 0) z e ∧ (departures c 0 1).card = 1 := by
  have H := sixGoalFour_places (u := !₂[1 - 2 * Real.cos (brk 2), -2 * Real.sin (brk 2)]) (Or.inr (by simp))
  obtain ⟨col, σ, c, hr, h0, hd⟩ := H.run hχ
  rw [← h0] at H
  have h3 : c 0 3 0 = 1 - 2 * Real.cos (brk 2) ∧ c 0 3 1 = -2 * Real.sin (brk 2) := by rw [h0]; simp [sixGoalFourStart]
  have B := H.base
  have c0 := H.c0
  have c1 := H.c1
  refine ⟨col, σ, c, 1, 4, 0, hr, B, fun k _ h => ?_, ⟨0, B.he, hd⟩, ⟨3, B.one 3 (by simp) (by simp), ?_, fun g hg _ => ?_⟩, ?_⟩
  · obtain rfl : k = 0 := by omega
    exact H.level
  · rw [H.q0.1, H.q1.1, H.q1.2, h3.1, h3.2]
    nlinarith [H.sc]
  · rcases sixGoalFour_six g with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [H.q0.1, h3.1]; linarith
    · exact absurd hg (lt_irrefl _)
    · rw [H.q2.1, h3.1]; linarith
    · exact le_rfl
    · exact absurd hg (lt_asymm B.xf)
    · rw [H.q5.1, h3.1]; linarith
  · have : Departure (c 0) (c (0 + 1)) := ⟨-1, 0, Or.inr rfl, B.he, hd⟩
    unfold departures
    rw [Finset.filter_true_of_mem fun r hr => by
      obtain rfl : r = 0 := by simpa using hr
      exact this]
    simp

end Example

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalHiddenOut
