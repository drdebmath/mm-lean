module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalCircle

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the moves of robots that do not see the outside robot

Hub task #7544 (continues #7513), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1
(arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL.**  Item (1) of the task, whether the moves of robots that do not see the outside robot `z` can let `z` move without end, is decided **with one hypothesis more than the task has**: in one round `z`
moves *and the three others are on the circle over the ends*.  From that round on `z` moves in at most four rounds while the ends rest and `z` is outside, whatever the others see.  Without that hypothesis
(another robot between the ends strictly inside the disc, or a second one outside, each time `z` moves) item (1) is OPEN, and so are the items (2), (3) and (4).
`FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair (-1) p a b`: `a` (left) and
`b` (right) are the two ends, level, all others strictly lower.  "The circle" is the one over the ends, "the disc" is its disc.  "Round" means: distinct positions, `Pair`, and every robot has its view as it
is or turned over (`s i = ±1`).  "Window" means, for the rounds from `u` to before `T`: `Chooser χ`, `Run`, at most four robots between the ends (`sixGoalCircle_card`: six robots), `z` one of them, `Pair` in
the round `u`, the ends rest, `z` is outside the disc.  "Start" means: `z` moves in the round `u` and all other robots between the ends are on the circle in it.

| source | Lean name | status |
|---|---|---|
| **(1) `z` moves in at most four rounds**; nothing is asked of what the others see, and no `SixGoalCircleFree` | `sixGoalUnseen_fewMoves` | PROVED, hypotheses: Window, Start |
| (1) up to the last move of `z` no other robot between the ends moves without seeing `z`: the `N` of `sixGoalCircle_unseenBill` is 0 there | `sixGoalUnseen_noUnseen` | PROVED, hypotheses: Window, Start, `z` moves in the round `t < T`; the count is of the rounds from `u` to `t` |
| in all these rounds the others are on the circle and see `z` | `sixGoalUnseen_allSee` | PROVED, the same hypotheses |
| (1) no endless run: from some round on `z` rests | `sixGoalUnseen_restsAtLast` | PROVED, hypotheses: Window without an end `T`, Start |
| (1) without Start | no name | OPEN, neither proved nor refuted |
| (1) a bound on `N` after the last move of `z` | no name | OPEN (it is not needed for the bound on the moves of `z`) |
| (2) the case in which `SixGoalCircleFree` fails | no name | OPEN; under Window and Start it does not occur when `z` moves (`sixGoalUnseen_allSee` with `sixGoalCircle_freeOf`) |
| (3) `z` goes into the disc and out again, an end goes further out | no name | OPEN, not attempted |
| (4) a bound on the rounds with a `Departure`, then `Goal3` within a fixed number of epochs from every `Pair` | no name | OPEN |
| **once another robot of the circle is hidden from `z`, `z` rests as long as the ends rest** | `sixGoalUnseen_restAll`, `SixGoalUnseenGood.state` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in all rounds of the window, the ends rest, `SixGoalUnseenState` in the first round (it holds by `SixGoalUnseenGood.state`: distinct positions, `SixGoalUnseenGood`, `g` does not see `z`) |
| the state in one round: it stays, or it holds for the other side | `SixGoalUnseenState.next`, `SixGoalUnseenPlaces.next` | PROVED, hypotheses: `Chooser χ`, Round, `SixGoalUnseenState`; the ends and `z` rest, `Pair` and distinct positions after the round |
| in the state `z` rests | `SixGoalUnseenState.rest` | PROVED, hypotheses: `Chooser χ`, Round, `SixGoalUnseenState` |
| the round before: the three others on the circle, all see `z` | `SixGoalUnseenGood.next`, `sixGoalUnseen_atNext`, `sixGoalUnseen_track` | PROVED, hypotheses: `Chooser χ`, Round (or `Run`), `SixGoalUnseenGood` (or Window, Start); the ends rest, `z` stays outside and rests or makes a short step |
| **a robot of the circle that sees nobody off it: a short step, or along the circle, and then it passes its neighbour only if this one is at a rational place, and in the half of its side only if it is at one itself** | `sixGoalUnseen_chart`, `sixGoalUnseen_frame`, `sixGoalUnseen_long`, `SixGoalUnseenPass` | PROVED for every number of robots; hypotheses of `_long`: Round, `FiveQuietFull`, the robot moves; of `_chart` and `_frame`: in the statements (the view in its own frame) |
| the kinds of a move of a robot that sees an end, for both sides | `sixGoalUnseen_kind` | PROVED for every number of robots, hypotheses: `Chooser χ`, Round, the robot is between the ends, sees one and moves |
| a robot that sees `z` and an end goes to an irrational place of the circle | `sixGoalUnseen_mover` | PROVED for every number of robots, hypotheses: `Chooser χ`, Round, `z` is not an end and is outside the disc, the robot is between the ends, moves, and has no `FiveQuietReason` if it is off the circle |
| what the view of a robot outside the disc that moves looks like, without `SixGoalCircleFree` | `sixGoalUnseen_view` | PROVED for every number of robots, hypotheses: `Chooser χ`, Round, `z` between the ends and outside the disc, `z` moves |
| the chart: the sign of a place; on the lower semicircle further from the middle column is higher; the chart keeps the order of the columns; what is lower than a leader is on the signalling arc; a grid point or a code is a rational place | `sixGoalUnseen_side`, `sixGoalUnseen_height`, `sixGoalUnseen_mono`, `sixGoalUnseen_arc`, `sixGoalUnseen_rat` | `_side`: no hypotheses; `_height`: both places on `OnC`, both below `0`; `_mono`: `0 < m`, both places `ThreeGrid.Low`, first column less than second; `_arc`: `E.Arc z`, `z` below `0`, `z'` on `OnC` and below `0`, `(z'.1)^2 ≤ (z.1)^2`; `_rat`: `0 < m`, `OnC (cp E A C y)`, `E.idx` or `E.code` of it positive | PROVED for every number of robots |
| in the plane: two places of the lower circle in one column are one; the chart keeps the order of the columns; four places on one line; being at a rational place is a matter of the level; a place between two places is between them in width | `sixGoalUnseen_column`, `sixGoalUnseen_cp`, `sixGoalUnseen_line`, `sixGoalUnseen_ratLevel`, `sixGoalUnseen_weak` | `_column`: both on `OnCirc A C`, both below `A`, same column; `_cp`: `0 < m`, `A 0 < C 0`, both on `OnCirc`, both below `A`, `o = 1 ∨ o = -1`; `_line`: `turn Z A B = 0`, `turn Z A E = 0`, `A 0 ≠ Z 0`; `_ratLevel`: `A 1 = Y 1`; `_weak`: `StageInside.Between p i l j`, `o * p i 0 ≤ o * p j 0` | PROVED for every number of robots |
| the state `SixGoalUnseenState`: the robots are distinct; a hidden robot is hidden by one of `z`, `y`, `a`, `b`; a place between two places in the disc is in the disc and off the circle; `y`, `a` see `z`, `y`, `a` see `f`, `a` sees `y`, `b` sees `y` and `e`, `b` has no quiet reason; if `b` does not see `z` then `z`, `a`, `b` are on one line; a short step keeps the order; `B` makes the move of `SixGoalUnseenFar` | `SixGoalUnseenState.ne`, `.hider`, `.inside`, `.yz`, `.yf`, `.az`, `.af`, `.ay`, `.bY`, `.be`, `.noReason`, `.hid`, `.order`, `.far` | all: the state; `.hider`: distinct positions, `i ≠ e`, `i ≠ f`, `i` does not see `j`; `.inside`: distinct positions, `i` and `j` in the disc, `i ≠ j`, `StageInside.Between p i l j`; `.yz`, `.yf`, `.az`, `.af`, `.ay`, `.bY`, `.be`: distinct positions; `.hid`: distinct positions, `b` does not see `z`; `.order`: each of `i`, `j` rests or moves by less than a third of the way to every other column, `o * p i 0 < o * p j 0`; `.far`: `Chooser χ`, distinct positions, signs, `q z = p z`, `q = step5 χ n m col τ s p`, `a` rests or moves by less than a third of the way to every other column | PROVED for every number of robots |
| the good state: `h` and `k` see `z`; if `g` does not see `z` the state holds; a good state is a state of `SixGoalUnseenAt` | `SixGoalUnseenGood.hz`, `.kz`, `.state`, `.at'` | all: the good state; `.hz`, `.kz`, `.state`, `.at'`: distinct positions; `.state` also: `g` does not see `z` | PROVED for every number of robots |
| a blind state with `z` outside the disc and all others on the circle is a good state | `sixGoalUnseen_good` | `SixGoalCircleBlind o p e f z g h k x`, `z` not in the disc over the ends, every other robot between the ends on the circle | PROVED for every number of robots |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

`z` is outside and moves; by `sixGoalCircle_blind` the columns are those of `k`, `z`, `h`, `g`, seen from one side, `h` and `k` hide the ends, `g` and `k` are level and `h` is lower.  `h` and `k` are next to
`z` and always see it.  So the first robot that does not see `z` is `g`, behind `h`.  At this moment `z`, `h`, `g` are on one line, which meets the circle in `h` and `g` only: so `h` does not hide the end `e`
of its side.  To move again `z` needs a robot `h` that hides `e`, a robot `k` that hides the other end `f`, and a third robot level with `k`.  The state `SixGoalUnseenPlaces` says that one of the three is
missing: `k` does not hide `f`; or the robot next to `z` does not hide `e`; or the outer one is not level with `k`.

It is kept in every round.  A robot that sees `z` and an end lands on no line through both and on the level of nobody in sight, at an irrational place.  A robot that does not see `z` can come to the line from `z` to
`e` only by a long move on which it passes `h`.  Then `h` has a rational place, and if `h` is in the half of `e` the other one has a rational place too (`sixGoalUnseen_long`: a robot that is not on the grid
passes nobody of its own half).  If `h` were level with `k` it would be in the half of `e`; and the state says that `h` and the outer robot are not both at rational places with `h` level with `k`.  For at the
start `h` is lower than `k`, and who moves while it sees `z` ends at an irrational place.  So after the pass the outer robot, the old `h`, is not level with `k`.  If the long move ends on the other side of `z` the
state holds for the other side.

## What is open without Start

If a robot between the ends is strictly inside the disc a robot can go from the circle into the disc by a short step, and this can put a robot between `h` and its end, so that `h` does not see its end; then the
argument "who moves sees `z` and an end" fails.  With a second robot outside the disc the others may not see the end either.  Nothing is claimed for these cases.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen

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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle

noncomputable section

open Classical
/-! ## Who a long move can pass, in the chart -/

section Chart

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i u : Fin n} {v : ℝ × ℝ} {o : ℝ}

theorem sixGoalUnseen_side (z : ℝ × ℝ) : (0 < z.1 ∧ side z = 1) ∨ (z.1 = 0 ∧ side z = 0) ∨ (z.1 < 0 ∧ side z = -1) := by
  unfold side
  rcases lt_trichotomy z.1 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, by rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]⟩)
  · exact Or.inr (Or.inl ⟨h, by rw [h]; simp⟩)
  · exact Or.inl ⟨h, ite_eq_left h⟩

/-- On the lower semicircle, further from the middle column is higher. -/
theorem sixGoalUnseen_height {z z' : ℝ × ℝ} (h : OnC z) (h' : OnC z') (l : z.2 < 0) (l' : z'.2 < 0) : z.1 ^ 2 < z'.1 ^ 2 ↔ z.2 < z'.2 := by
  unfold OnC at h h'
  constructor <;> intro hh <;> nlinarith

/-- The chart keeps the order of the columns on the lower semicircle. -/
theorem sixGoalUnseen_mono (hm : 0 < m) {D : View m} {z z' : ℝ × ℝ} (h : ThreeGrid.Low z) (h' : ThreeGrid.Low z') (lt : z.1 < z'.1) : (bend (unwarp D) z).1 < (bend (unwarp D) z').1 := by
  have s := ThreeGrid.side_bend (D := D) hm h
  have s' := ThreeGrid.side_bend (D := D) hm h'
  obtain ⟨c, l⟩ := bend_low (D := D) hm h.1 h.2
  obtain ⟨c', l'⟩ := bend_low (D := D) hm h'.1 h'.2
  have up := fun k => (sixGoalUnseen_height c c' l l').2 (ThreeGrid.height_bend (D := D) hm h h' k)
  have dn := fun k => (sixGoalUnseen_height c' c l' l).2 (ThreeGrid.height_bend (D := D) hm h' h k)
  have e1 := sixGoalUnseen_height h.1 h'.1 h.2 h'.2
  have e2 := sixGoalUnseen_height h'.1 h.1 h'.2 h.2
  generalize bend (unwarp D) z = y at *
  generalize bend (unwarp D) z' = y' at *
  rcases sixGoalUnseen_side z with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sixGoalUnseen_side z' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2] at s <;> rw [b2] at s' <;>
    rcases sixGoalUnseen_side y with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c2] at s <;> (try (exfalso; norm_num at s; done)) <;>
    rcases sixGoalUnseen_side y' with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d2] at s' <;> (try (exfalso; norm_num at s'; done)) <;> (try linarith)
  · have := up (e1.1 (by nlinarith)); nlinarith
  · have := dn (e2.1 (by nlinarith)); nlinarith

/-- What is lower than a leader, on the lower semicircle, is on the signalling arc. -/
theorem sixGoalUnseen_arc {z z' : ℝ × ℝ} (h : E.Arc z) (l : z.2 < 0) (h' : OnC z') (l' : z'.2 < 0) (hs : z'.1 ^ 2 ≤ z.1 ^ 2) : E.Arc z' :=
  ⟨h', lt_of_le_of_lt (not_lt.1 fun k => absurd ((sixGoalUnseen_height h.1 h' l l').2 k) (not_lt.2 hs)) h.2⟩

/-- **Whom a long move passes**: the robot `i` is the last one of the circle on the side `o`, `u` is the next one, and the long move of `i` ends on the other side of `u`.  Then `u` is at a grid point or shows a
code; and so is `i` if `u` is in the half of the side `o`. -/
theorem sixGoalUnseen_chart (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I) (hu : act3 E g = .go v) (ia : i ≠ a) (ib : i ≠ b)
    (ho : o = 1 ∨ o = -1) (uB : u ∈ B) (all : ∀ j ∈ B, j ≠ i → o * (w j).1 ≤ o * (w u).1) (lt : o * (w u).1 < o * (w i).1) :
    v = w i ∨ (o * v.1 < o * (w u).1 → (0 < E.idx (w u) ∨ 0 < E.code (w u)) ∧ (0 < o * (w u).1 → 0 < E.idx (w i) ∨ 0 < E.code (w i))) := by
  rcases H.act_prot hm hN hB hu with h | ⟨hT, -, hP⟩
  · exact Or.inl h
  right
  intro cr
  have ui : u ≠ i := fun e => by rw [e] at lt; exact lt_irrefl _ lt
  have iB := H.own
  have cu := H.onC u uB
  have ci := H.onC i iB
  have nu := hN u uB
  have ni := hN i iB
  obtain ⟨cv, nv⟩ : OnC v ∧ v.2 < 0 := by
    obtain ⟨e, he, q, h0, h1, rfl⟩ := hT
    exact polar_low he h0 h1
  have Su := sixGoalUnseen_side (w u)
  have Si := sixGoalUnseen_side (w i)
  have Sv := sixGoalUnseen_side v
  -- a leader `i` in the half of `u` would be higher than `u`
  have two : E.Arc (w i) → ¬ E.Arc (w u) → 0 < o * (w u).1 → False := fun h1 h2 h3 => h2 (sixGoalUnseen_arc h1 ni cu nu (by rcases ho with rfl | rfl <;> nlinarith))
  rcases hP with ⟨-, hs⟩ | ⟨-, -, hG, -, -, -, -⟩ | ⟨-, -, hG, hA, l, hl, hli, hlA, hs, -⟩ | ⟨-, -, hG, hA, hn, -⟩ | ⟨-, -, hG, hA, l, hl, hlA, hs, t, ht, hc, -⟩ |
    ⟨-, -, hG, hA, l, hl, hlA, hn, -, -, hs, f, h1, h2, h3, -⟩ | ⟨-, -, hG, hn, -, -, -⟩
  · exact absurd hs (not_or.2 ⟨fun h => ia h.1, fun h => ib h.1⟩)
  · -- `pack`
    exfalso
    have hG' : ¬ E.GridOK := fun h => hG (H.gridOK.1 h)
    have hp : E.pack = .go v := by
      unfold act3 at hu
      split_ifs at hu
      exact hu
    unfold View.pack at hp
    split_ifs at hp with hno
    injection hp with hp
    push Not at hno
    have hc : (E.half.filter fun o => E.me.2 < o.1.2).card + 1 < E.I := by
      have h1 : (E.half.filter fun o => E.me.2 < o.1.2).card ≤ E.seen.card :=
        Finset.card_le_card ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      have h2 : E.n = E.seen.card + 1 := rfl
      unfold View.I
      nlinarith
    have sv : side v = ownSide (w i) := by rw [← hp]; unfold View.packPt; rw [side_grid (InnerPoint.ownSide_pm _) hc, H.me]
    have mem : (w u, col u) ∈ E.others := (H.mem _).2 ⟨u, uB, ui, rfl⟩
    have key : side (w u) = ownSide (w i) ∨ (side (w u) = 0 ∧ side (w i) ≠ 0) → ((w u).2 < v.2 ∧ (w u).2 < (w i).2) ∨ (v.2 < (w u).2 ∧ (w i).2 < (w u).2) := fun h => by
      have h1 : (w u, col u) ∈ E.half := Finset.mem_filter.2 ⟨mem, by rw [H.me]; exact h⟩
      have h2 := hno _ h1
      rw [hp, H.me] at h2
      by_cases h3 : min v.2 (w i).2 ≤ (w u).2
      · exact Or.inr (max_lt_iff.1 (h2 h3))
      · exact Or.inl (lt_min_iff.1 (not_le.1 h3))
    have k1 := sixGoalUnseen_height cu cv nu nv
    have k2 := sixGoalUnseen_height cv cu nv nu
    have k3 := sixGoalUnseen_height cu ci nu ni
    have k4 := sixGoalUnseen_height ci cu ni nu
    rw [← k1, ← k2, ← k3, ← k4] at key
    unfold ownSide at sv key
    rcases Si with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a2] at sv key <;> norm_num at sv key <;> rcases Sv with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c2] at sv <;> norm_num at sv <;>
      rcases Su with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [b2] at key <;> norm_num at key <;> rcases ho with rfl | rfl <;> first | (exfalso; linarith) | (rcases key with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> nlinarith)
  · have hu' : ¬ E.Arc (w u) := fun hAu => by
      have h4 := hG.1 i iB u uB ui.symm hA hAu
      rcases Si with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases Su with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases Sv with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [a2] at h4 hs <;> rw [b2] at h4 <;> rw [c2] at hs <;>
        rcases ho with rfl | rfl <;> linarith
    exact ⟨Or.inl ((hG.2 u uB).resolve_left hu'), fun h => (two hA hu' h).elim⟩
  · have hu' : ¬ E.Arc (w u) := fun hAu => ui (hn u uB hAu)
    exact ⟨Or.inl ((hG.2 u uB).resolve_left hu'), fun h => (two hA hu' h).elim⟩
  · refine ⟨?_, fun _ => Or.inl ((hG.2 i iB).resolve_left hA)⟩
    by_cases hAu : E.Arc (w u)
    swap
    · exact Or.inl ((hG.2 u uB).resolve_left hAu)
    by_cases lu : l = u
    · right; rw [← lu, hc]; have := mv_ge (E := E) (E.idx (w i)) t; omega
    exfalso
    have h4 := hG.1 l hl u uB lu hlA hAu
    have h5 := all l hl fun e => hA (e ▸ hlA)
    have Sl := sixGoalUnseen_side (w l)
    rw [hs] at h4 Sl
    rcases Si with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases Su with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases Sl with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [a2] at h4 c2 <;> rw [b2] at h4 <;>
      rcases ho with rfl | rfl <;> linarith
  · refine ⟨Or.inl ((hG.2 u uB).resolve_left fun hAu => ?_), fun _ => Or.inl ((hG.2 i iB).resolve_left hA)⟩
    have k1 : (w u).1 ^ 2 < v.1 ^ 2 := by
      by_contra h; exact not_arc_grid h1 h2 h3 (sixGoalUnseen_arc hAu nu cv nv (not_lt.1 h))
    have k2 : (w u).1 ^ 2 < (w i).1 ^ 2 := by
      by_contra h; exact hA (sixGoalUnseen_arc hAu nu ci ni (not_lt.1 h))
    rw [sq_lt_sq] at k1 k2
    have k3 := le_abs_self (w u).1
    have k4 := neg_abs_le (w u).1
    rcases Si with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases Sv with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [a2, c2] at hs <;> (try (exfalso; linarith))
    · rw [abs_of_pos a1] at k2; rw [abs_of_pos c1] at k1; rcases ho with rfl | rfl <;> linarith
    · rw [a1, abs_zero] at k2; exact absurd k2 (not_lt.2 (abs_nonneg _))
    · rw [abs_of_neg a1] at k2; rw [abs_of_neg c1] at k1; rcases ho with rfl | rfl <;> linarith
  · exact ⟨Or.inl ((hG.2 u uB).resolve_left (hn u uB)), fun _ => Or.inl ((hG.2 i iB).resolve_left (hn i iB))⟩

/-- A grid point or a code of the chart is a rational place of the circle. -/
theorem sixGoalUnseen_rat (hm : 0 < m) {A C y : P} (hO : OnC (cp E A C y)) (h : 0 < E.idx (cp E A C y) ∨ 0 < E.code (cp E A C y)) : FiveSingleBlindRat A C y := by
  rcases h with h | h
  · exact FourStates.rat_of_idx hm h hO
  · have hT := (target_bend (D := E) hm (FiveFresh.target_codes hm hO h)).1
    have h5 : bend (warp E) (cp E A C y) = Program.unit A C y := bend_back hm _
    rw [h5] at hT
    obtain ⟨_, -, r, -, -, h6⟩ := hT
    exact ⟨r, by rw [h6]; simp [polar]⟩

end Chart

/-! ## Who a long move can pass, in the plane -/

section Frame

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- Two places of the lower circle in one column are one. -/
theorem sixGoalUnseen_column {A C x y : P} (hx : OnCirc A C x) (hy : OnCirc A C y) (lx : x 1 < A 1) (ly : y 1 < A 1) (h : x 0 = y 0) : x = y := by
  refine P_ext h ?_
  unfold OnCirc at hx hy
  rw [h] at hx
  nlinarith

/-- The chart keeps the order of the columns on the circle. -/
theorem sixGoalUnseen_cp (hm : 0 < m) {D : View m} {A C x y : P} (hab : A 0 < C 0) (hx : OnCirc A C x) (hy : OnCirc A C y) (lx : x 1 < A 1) (ly : y 1 < A 1) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    (o * x 0 < o * y 0 → o * (cp D A C x).1 < o * (cp D A C y).1) ∧ (o * x 0 ≤ o * y 0 → o * (cp D A C x).1 ≤ o * (cp D A C y).1) ∧
      (0 < o * (x 0 - midX A C) → 0 < o * (cp D A C x).1) := by
  have hR := radius_pos' hab
  have lo : ∀ {z : P}, OnCirc A C z → z 1 < A 1 → ThreeGrid.Low (Program.unit A C z) := fun h l => ⟨(unit_onC hab).2 h, (unit_neg hab).2 l⟩
  have mo : ∀ {z z' : P}, OnCirc A C z → z 1 < A 1 → OnCirc A C z' → z' 1 < A 1 → z 0 < z' 0 → (cp D A C z).1 < (cp D A C z').1 := fun h l h' l' lt =>
    sixGoalUnseen_mono hm (lo h l) (lo h' l') (by unfold Program.unit; exact div_lt_div_of_pos_right (by linarith) hR)
  have s1 : o * x 0 < o * y 0 → o * (cp D A C x).1 < o * (cp D A C y).1 := fun h => by
    rcases ho with rfl | rfl
    · have := mo hx lx hy ly (by linarith); linarith
    · have := mo hy ly hx lx (by linarith); linarith
  refine ⟨s1, fun h => ?_, fun h => ?_⟩
  · rcases h.lt_or_eq with h | h
    · exact (s1 h).le
    · have : x 0 = y 0 := by rcases ho with rfl | rfl <;> linarith
      rw [sixGoalUnseen_column hx hy lx ly this]
  · have hs := ThreeGrid.side_bend (D := D) hm (lo hx lx)
    have e : (Program.unit A C x).1 = (x 0 - midX A C) / radius A C := rfl
    have h1 : 0 < o * (Program.unit A C x).1 := by rw [e, ← mul_div_assoc]; exact div_pos h hR
    show 0 < o * (bend (unwarp D) (Program.unit A C x)).1
    generalize bend (unwarp D) (Program.unit A C x) = y at hs ⊢
    rcases sixGoalUnseen_side y with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases sixGoalUnseen_side (Program.unit A C x) with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [c2, d2] at hs <;>
      rcases ho with rfl | rfl <;> linarith

/-- **A robot of the circle with a complete view**, in its frame: it makes a short step, or it goes along the circle, and then it passes a robot `u` next to it only if this one is at a rational place. -/
theorem sixGoalUnseen_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {X : P} (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) :
    X = q i ∨ |X 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∨
      (OnCirc (q a) (q b) X ∧ ∀ (o : ℝ) (u : Fin n), (o = 1 ∨ o = -1) → u ≠ a → u ≠ b → OnCirc (q a) (q b) (q u) →
        (∀ j, j ≠ a → j ≠ b → j ≠ i → OnCirc (q a) (q b) (q j) → o * q j 0 ≤ o * q u 0) → o * q u 0 < o * q i 0 → o * X 0 < o * q u 0 →
          FiveSingleBlindRat (q a) (q b) (q u) ∧ (0 < o * (q u 0 - midX (q a) (q b)) → FiveSingleBlindRat (q a) (q b) (q i))) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hLo : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at eX
  unfold circleRule5By at eX
  rw [ite_eq_left (Or.inl hLo)] at eX
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact Or.inl eX.symm
  | project => rw [h] at eX; rw [← eX]; exact Or.inr (Or.inl (slide_short hab ha hb hz hC hlt).2.2.1)
  | jump r => rw [h] at eX; rw [← eX]; exact Or.inr (Or.inl (dive_short hm hab _ ha hb hA hC hlt h).2.2.1)
  | go v =>
    rw [h] at eX
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans eN
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
    · left
      rw [← eX]
      replace h' : v = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨g1, g2, -, g4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      rw [eX] at g1 g2 g4
      by_cases hXi : X = q i
      · exact Or.inl hXi
      refine Or.inr (Or.inr ⟨g1, fun o u ho ua ub cu all lt cr => ?_⟩)
      have uB : u ∈ Bod q a b := mem_bod.2 ⟨ua, ub, cu⟩
      have e4 : cp (Num q m a b) (q a) (q b) X = v := by rw [← cp_num eN]; exact g4
      have lu := hlow u uB
      have key := (sixGoalUnseen_chart H hm hN0 hB h ia ib ho uB (fun j hj ji => ((sixGoalUnseen_cp hm hab (mem_bod.1 hj).2.2 cu (hlow j hj) lu ho).2.1
        (all j (mem_bod.1 hj).1 (mem_bod.1 hj).2.1 ji (mem_bod.1 hj).2.2))) ((sixGoalUnseen_cp hm hab cu hC lu hlt ho).1 lt)).resolve_left (fun h' => hXi (cp_inj (D := Num q m a b) hm hab (e4.trans h')))
        (by rw [← e4]; exact (sixGoalUnseen_cp hm hab g1 cu g2 lu ho).1 cr)
      rw [idx_num hN, code_num hN] at key
      exact ⟨sixGoalUnseen_rat hm (cp_low hm hab cu lu).1 key.1, fun h => sixGoalUnseen_rat hm (cp_low hm hab hC hlt).1 (key.2 ((sixGoalUnseen_cp hm hab cu hC lu hlt ho).2.2 h))⟩

end Frame

section Plane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b e f j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ}

/-- **A long move of the robot `j` from the circle to the circle**, to `x`: it passes the robot `u` next to it only if `u` is at a rational place; and `j` too, if `u` is in the half of the side `o`. -/
def SixGoalUnseenPass (p : Config n) (e f j : Fin n) (x : P) : Prop :=
  ∀ (o : ℝ) (u : Fin n), (o = 1 ∨ o = -1) → u ≠ e → u ≠ f → OnCirc (p e) (p f) (p u) → (∀ i, i ≠ e → i ≠ f → i ≠ j → OnCirc (p e) (p f) (p i) → o * p i 0 ≤ o * p u 0) →
    o * p u 0 < o * p j 0 → o * x 0 < o * p u 0 → FiveSingleBlindRat (p e) (p f) (p u) ∧ (0 < o * (p u 0 - midX (p e) (p f)) → FiveSingleBlindRat (p e) (p f) (p j))

/-- **`sixGoalUnseen_frame` in the plane.** -/
theorem sixGoalUnseen_long (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : FiveQuietFull p a b j (step5 χ n m col τ s p j)) (hj : j ∈ fiveQuietInner a b)
    (hm : step5 χ n m col τ s p j ≠ p j) : (∀ r, p r 0 ≠ p j 0 → |step5 χ n m col τ s p j 0 - p j 0| < |p r 0 - p j 0| / 3) ∨
      (OnCirc (p a) (p b) (step5 χ n m col τ s p j) ∧ SixGoalUnseenPass p a b j (step5 χ n m col τ s p j)) := by
  have sa := F.sa
  have sb := F.sb
  have hC := F.circ
  have hall := F.all
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ FiveSingleBlindRat (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev.symm
  have emid : midX (fl (s j) p a') (fl (s j) p b') = s j * midX (p a) (p b) := by
    rw [k0, k0]; unfold midX; simp only [flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have inn : ∀ k, (k ≠ a' ∧ k ≠ b') ↔ (k ≠ a ∧ k ≠ b) := fun k => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    exact and_comm
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have M := sixGoalUnseen_frame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    exact Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ((inn k).1 ⟨ka, kb⟩)) k1 ((sv k).1 k2)), low k ka kb⟩)) (hr.symm.trans hx.symm)
  rcases M with M | M | ⟨M1, M2⟩
  · exact absurd (by rw [e1, ← hx, M]; exact Program.flip_flip (hs j) _) hm
  · left
    intro r hr'
    have h1 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := r) (by simp only [flip_zero']; exact fun h => hr' (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at M h1
    linarith
  · right
    refine ⟨(cv _).1 M1, fun o u ho ua ub cu all lt cr => ?_⟩
    have ho' : o * s j = 1 ∨ o * s j = -1 := by rcases ho with rfl | rfl <;> rcases hs j with h | h <;> rw [h] <;> norm_num
    have E : ∀ y : ℝ, o * s j * (s j * y) = o * y := fun y => by linear_combination (o * y) * ss
    obtain ⟨u1, u2⟩ := (inn u).2 ⟨ua, ub⟩
    have := M2 (o * s j) u ho' u1 u2 ((cv _).2 cu) (fun i h1 h2 h3 h4 => by
      obtain ⟨i1, i2⟩ := (inn i).1 ⟨h1, h2⟩
      simp only [flip_zero', E]; exact all i i1 i2 h3 ((cv _).1 h4)) (by simp only [flip_zero', E]; exact lt) (by simp only [flip_zero', E]; exact cr)
    rw [emid] at this
    refine ⟨(rv _).1 this.1, fun h => (rv _).1 (this.2 ?_)⟩
    simp only [flip_zero']
    rw [← mul_sub, E]; exact h

/-- **The kinds of a move of a robot that sees an end**, for both sides: a step with the properties of `FiveQuietMove`; or it starts on the circle and sees nobody off it, and then it is a short step into the
disc or a move along the circle with `SixGoalUnseenPass`. -/
theorem sixGoalUnseen_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : step5 χ n m col τ s p j ≠ p j) :
    (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j)) ∨
      (OnCirc (p e) (p f) (p j) ∧ (∀ k, k ≠ e → k ≠ f → k ≠ j → SeesOpaque p j k → OnCirc (p e) (p f) (p k)) ∧ InDisc (p e) (p f) (step5 χ n m col τ s p j) ∧
        ((∀ r, p r 0 ≠ p j 0 → |step5 χ n m col τ s p j 0 - p j 0| < |p r 0 - p j 0| / 3) ∨
          (OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ SixGoalUnseenPass p e f j (step5 χ n m col τ s p j)))) := by
  by_cases h : OnCirc (p e) (p f) (p j) ∧ ∀ k, k ≠ e → k ≠ f → k ≠ j → SeesOpaque p j k → OnCirc (p e) (p f) (p k)
  swap
  · refine Or.inl (fiveQuiet_move hχ hp H hs je jf so (fun hC => ?_) hm)
    by_contra h'
    refine h ⟨hC, fun k ke kf k1 k2 => ?_⟩
    by_contra h3
    exact h' ⟨k, k1, ke, kf, k2, h3⟩
  right
  refine ⟨h.1, h.2, ?_⟩
  have main : ∀ {a b : Fin n}, Pair (-1) p a b → j ≠ a → j ≠ b → (SeesOpaque p j a ∨ SeesOpaque p j b) → OnCirc (p a) (p b) (p j) → (∀ k, k ≠ a → k ≠ b → k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) →
      InDisc (p a) (p b) (step5 χ n m col τ s p j) ∧ ((∀ r, p r 0 ≠ p j 0 → |step5 χ n m col τ s p j 0 - p j 0| < |p r 0 - p j 0| / 3) ∨
        (OnCirc (p a) (p b) (step5 χ n m col τ s p j) ∧ SixGoalUnseenPass p a b j (step5 χ n m col τ s p j))) := fun {a b} G ja jb so h1 h2 => by
    have hj : j ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨ja, jb⟩
    obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp G hs ja jb so).resolve_left hm
    have F := fiveQuiet_circle hp G hs hj sa sb h1 (fun k hk => h2 k (fiveQuiet_inner.1 hk).1 (fiveQuiet_inner.1 hk).2) hm
    exact ⟨F.land.elim (fun h => le_of_eq h) fun h => h.2, sixGoalUnseen_long hp G hs F hj hm⟩
  rcases H.ho with rfl | rfl
  · have G := Pair.swap H
    have cs : ∀ y, OnCirc (p f) (p e) y ↔ OnCirc (p e) (p f) y := fun y => fiveEndlessRun_circ_swap H.lev
    have rs : ∀ y, FiveSingleBlindRat (p f) (p e) y ↔ FiveSingleBlindRat (p e) (p f) y := fun y => fiveQuiet_rat_swap H.lev
    have ms : midX (p f) (p e) = midX (p e) (p f) := by unfold midX; ring
    obtain ⟨h1, h2⟩ := main G jf je so.symm ((cs _).2 h.1) fun k k1 k2 k3 k4 => (cs _).2 (h.2 k k2 k1 k3 k4)
    refine ⟨(fiveQuiet_disc_swap H.lev).1 h1, h2.imp id fun h3 => ⟨(cs _).1 h3.1, fun o u ho ue uf cu all lt cr => ?_⟩⟩
    have := h3.2 o u ho uf ue ((cs _).2 cu) (fun i i1 i2 i3 i4 => all i i2 i1 i3 ((cs _).1 i4)) lt cr
    rw [ms, rs, rs] at this
    exact this
  · exact main H je jf so h.1 h.2

end Plane

/-! ## The state after a move that does not see the outside robot: its places -/

section Places

variable {o : ℝ} {E F Z Y A B Y' A' B' : P}

/-- Four places on one line: if two of them are not in one column with the first, then with the first two all are on it. -/
theorem sixGoalUnseen_line (h1 : turn Z A B = 0) (h2 : turn Z A E = 0) (h : A 0 ≠ Z 0) : turn A B E = 0 := by
  have h3 : (A 0 - Z 0) * turn Z B E = 0 := by unfold turn at *; linear_combination (B 0 - Z 0) * h2 - (E 0 - Z 0) * h1
  have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
  unfold turn at *; linear_combination h1 + h4 - h2

/-- Being at a rational place is a matter of the level. -/
theorem sixGoalUnseen_ratLevel (h : A 1 = Y 1) : FiveSingleBlindRat E F A → FiveSingleBlindRat E F Y := by
  unfold FiveSingleBlindRat Program.unit; simp only [h]; exact id

/-- **The places of the four robots between the ends `E`, `F` after a move that does not see `Z`**, seen from the side `o` of `E`: `Y` is alone on the side of `F`, `A` is before `B` on the side of `E`
(or `A` is still in the column of `Z`); `Y` and `A` are on the circle; and one of three things keeps `Z` at rest: `Y` does not hide `F`; or `A` does not hide `E`; or `B` is not level with `Y`. -/
structure SixGoalUnseenPlaces (o : ℝ) (E F Z Y A B : P) : Prop where
  c1 : o * Y 0 < o * Z 0
  c2 : o * Z 0 ≤ o * A 0
  c3 : o * A 0 < o * B 0
  onY : OnCirc E F Y
  onA : OnCirc E F A
  inB : InDisc E F B
  neu : A 0 = Z 0 → OnCirc E F B ∧ turn Z B E ≠ 0
  alt : turn Z Y F ≠ 0 ∨ (turn Z A E ≠ 0 ∧ (turn Z A B = 0 → OnCirc E F B → FiveSingleBlindRat E F B → FiveSingleBlindRat E F A → A 1 ≠ Y 1)) ∨
    (turn Z A E = 0 ∧ OnCirc E F B ∧ B 1 ≠ Y 1)

/-- What `B` does in one round, to `B'`: it rests; it sees `Z`; it does not see `Z` and makes a short step; or it does not see `Z` and goes along the circle. -/
def SixGoalUnseenFar (o : ℝ) (E F Z Y A B A' B' : P) : Prop :=
  (o * Z 0 < o * B' 0 ∧ o * A' 0 < o * B' 0 ∧ (B' = B ∨ (OnCirc E F B' ∧ ¬ FiveSingleBlindRat E F B' ∧ turn Z B' E ≠ 0 ∧ B' 1 ≠ Y 1) ∨
      (turn Z A B = 0 ∧ A 0 ≠ Z 0 ∧ InDisc E F B' ∧ B' ≠ B ∧ B' ≠ A ∧ (OnCirc E F B' → ¬ FiveSingleBlindRat E F B' ∨ OnCirc E F B)))) ∨
    (turn Z A B = 0 ∧ A 0 ≠ Z 0 ∧ OnCirc E F B ∧ OnCirc E F B' ∧ B' ≠ B ∧
      (o * B' 0 < o * A 0 → FiveSingleBlindRat E F A ∧ (0 < o * (A 0 - midX E F) → FiveSingleBlindRat E F B)))

/-- **One round of the places.** -/
theorem SixGoalUnseenPlaces.next (S : SixGoalUnseenPlaces o E F Z Y A B) (ho : o = 1 ∨ o = -1) (hl : E 1 = F 1) (lA : A 1 < E 1) (lB : B 1 < E 1) (lY' : Y' 1 < E 1) (lA' : A' 1 < E 1) (lB' : B' 1 < E 1)
    (hY : Y' = Y ∨ (OnCirc E F Y' ∧ turn Z Y' F ≠ 0)) (hA : A' = A ∨ (OnCirc E F A' ∧ ¬ FiveSingleBlindRat E F A' ∧ turn Z A' E ≠ 0 ∧ A' 1 ≠ Y 1 ∧ A' 0 ≠ A 0))
    (hB : SixGoalUnseenFar o E F Z Y A B A' B') (oy : o * Y' 0 < o * Z 0) (ya : o * Y' 0 < o * A' 0) (za : o * Z 0 < o * A 0 → o * Z 0 < o * A' 0) (nAB : A' ≠ B') (nYB : Y' ≠ B')
    (nZ : ¬ OnCirc E F Z) (oz : o * Z 0 < o * E 0) :
    SixGoalUnseenPlaces o E F Z Y' A' B' ∨ SixGoalUnseenPlaces o E F Z Y' B' A' ∨ SixGoalUnseenPlaces (-o) F E Z B' A' Y' ∨ SixGoalUnseenPlaces (-o) F E Z A' B' Y' ∨
      SixGoalUnseenPlaces (-o) F E Z A' Y' B' := by
  have cE : OnCirc E F E := by unfold OnCirc midX radius; rw [div_pow, sq_abs]; ring
  have sw : ∀ y, OnCirc F E y ↔ OnCirc E F y := fun y => fiveEndlessRun_circ_swap hl.symm
  have sd : ∀ y, InDisc F E y ↔ InDisc E F y := fun y => fiveQuiet_disc_swap hl.symm
  have ne0 : ∀ {x y : P}, o * x 0 < o * y 0 → x 0 ≠ y 0 := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have eq0 : ∀ {x y : P}, o * x 0 = o * y 0 → x 0 = y 0 := fun h => by rcases ho with rfl | rfl <;> linarith
  have low : ∀ {x : P}, x 1 < E 1 → x ≠ E := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have nAB0 : A ≠ B := fun h => ne0 S.c3 (by rw [h])
  have onY' : OnCirc E F Y' := hY.elim (fun h => by rw [h]; exact S.onY) fun h => h.1
  have onA' : OnCirc E F A' := hA.elim (fun h => by rw [h]; exact S.onA) fun h => h.1
  -- if `B` does not see `Z` then `A` does not hide `E`
  have open' : turn Z A B = 0 → A 0 ≠ Z 0 → OnCirc E F B → turn Z A E ≠ 0 := fun h1 h2 h3 h4 =>
    fiveQuiet_three S.onA h3 cE nAB0 (low lA) (low lB) (sixGoalUnseen_line h1 h4 h2)
  have offA : turn Z A E ≠ 0 → turn Z A' E ≠ 0 := fun h => hA.elim (fun e => by rwa [e]) fun h => h.2.2.1
  -- a new place of `B` on the circle is not on the line of `Z` and `A`
  have third : turn Z A B = 0 → A 0 ≠ Z 0 → OnCirc E F B → OnCirc E F B' → B' ≠ B → B' ≠ A → turn Z A B' ≠ 0 := fun h1 h2 h3 h4 h5 h6 h7 =>
    fiveQuiet_three S.onA h3 h4 nAB0 h6.symm h5.symm (sixGoalUnseen_line h1 h7 h2)
  have one : turn Z Y F ≠ 0 → turn Z Y' F ≠ 0 := fun h => hY.elim (fun e => by rwa [e]) fun h => h.2
  rcases hB with ⟨zb, ab, hB⟩ | ⟨t0, a0, onB, onB', bb, pass⟩
  · -- `B` keeps its place in the order
    have inB' : InDisc E F B' := by
      rcases hB with h | h | h
      exacts [by rw [h]; exact S.inB, le_of_eq h.1, h.2.2.1]
    have neuB : A 0 = Z 0 → OnCirc E F B' ∧ turn Z B' E ≠ 0 := fun h => by
      rcases hB with h' | h' | h'
      exacts [by rw [h']; exact S.neu h, ⟨h'.1, h'.2.2.1⟩, absurd h h'.2.1]
    rcases lt_or_ge (o * A' 0) (o * Z 0) with az | az
    · -- `A` has left the column of `Z` for the side of `Y`
      have h0 : A 0 = Z 0 := by
        rcases S.c2.lt_or_eq with h | h
        · exact absurd (za h) (not_lt.2 az.le)
        · exact (eq0 h).symm
      obtain ⟨h1, h2⟩ := neuB h0
      refine Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, (sw _).2 h1, (sw _).2 onA', (sd _).2 (le_of_eq onY'), fun h => absurd h (ne0 az), Or.inl h2⟩))
    left
    refine ⟨oy, az, ab, onY', onA', inB', fun h => neuB ?_, ?_⟩
    · rcases S.c2.lt_or_eq with h' | h'
      · exact absurd h.symm (ne0 (za h'))
      · exact (eq0 h').symm
    rcases hY with ey | hy
    swap
    · exact Or.inl hy.2
    rcases S.alt with h | ⟨h, hp⟩ | ⟨h, h3, h4⟩
    · exact Or.inl (one h)
    · refine Or.inr (Or.inl ⟨offA h, fun k1 k2 k3 k4 => ?_⟩)
      rcases hA with ea | ha
      swap
      · exact absurd k4 ha.2.1
      rw [ea] at k1 k4 ⊢
      rw [ey]
      rcases hB with eb | hb | hb
      · rw [eb] at k1 k2 k3; exact hp k1 k2 k3 k4
      · exact absurd k3 hb.2.1
      · obtain ⟨j1, j2, -, j3, j4, j5⟩ := hb
        rcases j5 k2 with j5 | j5
        · exact absurd k3 j5
        · exact absurd k1 (third j1 j2 j5 k2 j3 j4)
    · rcases hA with ea | ha
      swap
      · exact Or.inr (Or.inl ⟨ha.2.2.1, fun _ _ _ k4 => absurd k4 ha.2.1⟩)
      refine Or.inr (Or.inr ⟨by rw [ea]; exact h, ?_⟩)
      rw [ey]
      rcases hB with eb | hb | hb
      · rw [eb]; exact ⟨h3, h4⟩
      · exact ⟨hb.1, hb.2.2.2⟩
      · exact absurd h (open' hb.1 hb.2.1 h3)
  · -- `B` goes along the circle
    have h0 : o * Z 0 < o * A 0 := lt_of_le_of_ne S.c2 fun h => a0 (eq0 h).symm
    have az := za h0
    have hE := open' t0 a0 onB
    have hE' := offA hE
    rcases lt_trichotomy (o * B' 0) (o * Z 0) with bz | bz | bz
    · rcases lt_trichotomy (o * B' 0) (o * Y' 0) with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, (sw _).2 onA', (sw _).2 onY', (sd _).2 (le_of_eq onB'), fun h => absurd h (ne0 oy), Or.inl hE'⟩)))
      · exact absurd (sixGoalUnseen_column onY' onB' lY' lB' (eq0 h.symm)) nYB
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, (sw _).2 onA', (sw _).2 onB', (sd _).2 (le_of_eq onY'), fun h => absurd h (ne0 bz), Or.inl hE'⟩)))
    · -- into the column of `Z`
      have e := eq0 bz
      have key : ∀ {x : P}, o * Z 0 < o * x 0 → turn Z B' x ≠ 0 := fun {x} hx h => by
        have h' : (B' 1 - Z 1) * (x 0 - Z 0) = 0 := by unfold turn at h; rw [e] at h; linarith
        rcases mul_eq_zero.1 h' with h' | h'
        · exact nZ (by rw [← P_ext e (sub_eq_zero.1 h')]; exact onB')
        · exact ne0 hx (sub_eq_zero.1 h').symm
      exact Or.inr (Or.inl ⟨oy, bz.ge, by rw [bz]; exact az, onY', onB', le_of_eq onA', fun _ => ⟨onA', hE'⟩, Or.inr (Or.inl ⟨key oz, fun h => absurd h (key az)⟩)⟩)
    have alt : turn Z Y' F ≠ 0 ∨ (Y' = Y ∧ (FiveSingleBlindRat E F B → FiveSingleBlindRat E F A → A 1 ≠ Y 1)) := by
      rcases hY with ey | hy
      · rcases S.alt with h | ⟨-, h⟩ | ⟨h, -⟩
        exacts [Or.inl (one h), Or.inr ⟨ey, h t0 onB⟩, absurd h hE]
      · exact Or.inl hy.2
    rcases lt_trichotomy (o * B' 0) (o * A' 0) with ba | ba | ba
    · -- `B` passes `A`
      refine Or.inr (Or.inl ⟨oy, bz.le, ba, onY', onB', le_of_eq onA', fun h => absurd h.symm (ne0 bz), ?_⟩)
      rcases alt with h | ⟨ey, hp⟩
      · exact Or.inl h
      rw [ey]
      by_cases hT : turn Z B' E = 0
      · refine Or.inr (Or.inr ⟨hT, onA', ?_⟩)
        rcases hA with ea | ha
        swap
        · exact ha.2.2.2.1
        rw [ea] at ba ⊢
        intro lev
        obtain ⟨p1, p2⟩ := pass ba
        refine hp (p2 ?_) p1 lev
        have oA := S.onA
        have oY := S.onY
        have ay := S.c1.trans h0
        unfold OnCirc at oA oY
        have h1 : (A 0 - Y 0) * (A 0 + Y 0 - 2 * midX E F) = 0 := by rw [lev] at oA; linear_combination oA - oY
        have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (ne0 ay).symm)
        have h3 : o * A 0 + o * Y 0 = 2 * (o * midX E F) := by linear_combination o * h2
        rw [mul_sub]; linarith
      · refine Or.inr (Or.inl ⟨hT, fun k1 _ k3 _ => ?_⟩)
        rcases hA with ea | ha
        swap
        · exact absurd k3 ha.2.1
        rw [ea] at k1 nAB
        exact absurd (by unfold turn at k1 ⊢; linarith) (third t0 a0 onB onB' bb nAB.symm)
    · exact absurd (sixGoalUnseen_column onA' onB' lA' lB' (eq0 ba.symm)) nAB
    · refine Or.inl ⟨oy, az.le, ba, onY', onA', le_of_eq onB', fun h => absurd h.symm (ne0 az), ?_⟩
      rcases alt with h | ⟨ey, hp⟩
      · exact Or.inl h
      refine Or.inr (Or.inl ⟨hE', fun k1 _ _ k4 => ?_⟩)
      rcases hA with ea | ha
      swap
      · exact absurd k4 ha.2.1
      rw [ea] at k1 nAB
      exact absurd k1 (third t0 a0 onB onB' bb nAB.symm)

end Places

/-! ## The state after a move that does not see the outside robot: one round -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l y z : Fin n}

/-- **The state after a move that does not see `z`**: `SixGoalUnseenPlaces` for the robots `y`, `a`, `b`, the only ones between the ends besides `z`, which is outside the disc. -/
structure SixGoalUnseenState (o : ℝ) (p : Config n) (e f z y a b : Fin n) : Prop where
  pair : Pair o p e f
  yi : y ≠ e ∧ y ≠ f
  ai : a ≠ e ∧ a ≠ f
  bi : b ≠ e ∧ b ≠ f
  zi : z ≠ e ∧ z ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = z ∨ j = y ∨ j = a ∨ j = b
  out : ¬ InDisc (p e) (p f) (p z)
  pl : SixGoalUnseenPlaces o (p e) (p f) (p z) (p y) (p a) (p b)

theorem sixGoalUnseen_weak (B : StageInside.Between p i l j) (hij : o * p i 0 ≤ o * p j 0) : o * p i 0 ≤ o * p l 0 ∧ o * p l 0 ≤ o * p j 0 := by
  obtain ⟨t, t0, t1, e0, -⟩ := B
  have h1 : o * p l 0 = o * p i 0 + t * (o * p j 0 - o * p i 0) := by rw [e0]; ring
  have h2 := mul_nonneg t0.le (sub_nonneg.2 hij)
  have h3 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 hij)
  constructor <;> nlinarith

/-- **The move of a robot between the ends that sees `z` and an end**, for every number of robots and every choice. -/
theorem sixGoalUnseen_mover (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (zi : z ≠ e ∧ z ≠ f)
    (out : ¬ InDisc (p e) (p f) (p z)) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (sz : SeesOpaque p j z) (nr : ¬ OnCirc (p e) (p f) (p j) → ¬ FiveQuietReason p j)
    (hm : step5 χ n m col τ s p j ≠ p j) : SixGoalCircleMove p e f z j (step5 χ n m col τ s p j) ∧ step5 χ n m col τ s p j 0 ≠ p j 0 := by
  obtain ⟨se, sf, M⟩ := fiveQuiet_move hχ hp H hs je jf so (fun _ => ⟨z, jz.symm, zi.1, zi.2, sz, fun h => out (le_of_eq h)⟩) hm
  have hC : OnCirc (p e) (p f) (step5 χ n m col τ s p j) := by
    rcases M.kind with ⟨h1, -, h2 | h2⟩ | ⟨-, -, h2 | h2, -⟩
    · exact h2
    · exact absurd h2.1 (nr h1)
    · exact h2
    · exact absurd (h2 z jz.symm sz zi.1 zi.2) out
  refine ⟨⟨se, sf, sz, M.short, M.off, M.lev, hC, M.rat hC, fun hI => ?_⟩, M.ne⟩
  rcases M.kind with ⟨h1, -⟩ | ⟨-, -, -, h2 | h2⟩
  exacts [absurd hI.1 h1, absurd h2 hI.2, h2]

namespace SixGoalUnseenState

variable (S : SixGoalUnseenState o p e f z y a b)
include S

theorem ne : y ≠ z ∧ a ≠ z ∧ b ≠ z ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b := by
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  refine ⟨?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; linarith
  · have := S.pl.onA; rw [h] at this; exact S.out (le_of_eq this)
  all_goals intro e; subst e; linarith

/-- Who hides a robot between the ends from another robot is one of the four. -/
theorem hider (hp : Function.Injective p) (ie : i ≠ e) (jf : i ≠ f) (h : ¬ SeesOpaque p i j) : ∃ l, (l = z ∨ l = y ∨ l = a ∨ l = b) ∧ l ≠ i ∧ l ≠ j ∧ StageInside.Between p i l j := by
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low i ie jf) h
  exact ⟨l, S.all l le lf, l1, l2, B⟩

omit S in
/-- Whoever is between two robots of the disc is in it, and not on the circle. -/
theorem inside (hp : Function.Injective p) (hi : InDisc (p e) (p f) (p i)) (hj : InDisc (p e) (p f) (p j)) (ij : i ≠ j) (B : StageInside.Between p i l j) :
    InDisc (p e) (p f) (p l) ∧ ¬ OnCirc (p e) (p f) (p l) := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  exact seg_in hi hj (hp.ne ij) t0 t1 e0 e1

theorem yz (hp : Function.Injective p) : SeesOpaque p y z := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.yi.1 S.yi.2 hn
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have := sixGoalCircle_betweenCol B h1
  rcases hl with rfl | rfl | rfl | rfl
  exacts [l2 rfl, l1 rfl, by linarith, by linarith]

theorem yf (hp : Function.Injective p) : SeesOpaque p y f := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.yi.1 S.yi.2 hn
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have := sixGoalCircle_betweenCol (o := -o) B (by linarith [(S.pair.strict S.yi.1 S.yi.2).1])
  rcases hl with rfl | rfl | rfl | rfl
  exacts [by linarith, l1 rfl, by linarith, by linarith]

theorem az (hp : Function.Injective p) : SeesOpaque p a z := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.ai.1 S.ai.2 hn
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have := sixGoalUnseen_weak (o := -o) B (by linarith)
  rcases hl with rfl | rfl | rfl | rfl
  exacts [l2 rfl, by linarith, l1 rfl, by linarith]

theorem af (hp : Function.Injective p) : SeesOpaque p a f := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.ai.1 S.ai.2 hn
  obtain ⟨-, cf⟩ := circ_ends S.pair.lev.symm
  obtain ⟨d1, d2⟩ := SixGoalUnseenState.inside hp (le_of_eq S.pl.onA) (le_of_eq cf) S.ai.2 B
  have h3 := S.pl.c3
  have := sixGoalCircle_betweenCol (o := -o) B (by linarith [(S.pair.strict S.ai.1 S.ai.2).1])
  rcases hl with rfl | rfl | rfl | rfl
  exacts [S.out d1, d2 S.pl.onY, l1 rfl, by linarith]

theorem ay (hp : Function.Injective p) : SeesOpaque p a y := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.ai.1 S.ai.2 hn
  obtain ⟨d1, -⟩ := SixGoalUnseenState.inside hp (le_of_eq S.pl.onA) (le_of_eq S.pl.onY) S.ne.2.2.2.1.symm B
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  rcases hl with rfl | rfl | rfl | rfl
  exacts [S.out d1, l2 rfl, l1 rfl, by linarith]

theorem bY (hp : Function.Injective p) : SeesOpaque p b y := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.bi.1 S.bi.2 hn
  obtain ⟨d1, d2⟩ := SixGoalUnseenState.inside hp S.pl.inB (le_of_eq S.pl.onY) S.ne.2.2.2.2.1.symm B
  rcases hl with rfl | rfl | rfl | rfl
  exacts [S.out d1, l2 rfl, d2 S.pl.onA, l1 rfl]

theorem be (hp : Function.Injective p) : SeesOpaque p b e := by
  by_contra hn
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.bi.1 S.bi.2 hn
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have := sixGoalCircle_betweenCol B (S.pair.strict S.bi.1 S.bi.2).2
  rcases hl with rfl | rfl | rfl | rfl
  exacts [by linarith, by linarith, by linarith, l1 rfl]

theorem noReason : ¬ FiveQuietReason p b := by
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have hs := S.pair.strict S.bi.1 S.bi.2
  have lo := S.pair.low b S.bi.1 S.bi.2
  have top : ∀ v, o * p b 0 < o * p v 0 → v = e := fun v hv => by
    by_contra ve
    by_cases vf : v = f
    · rw [vf] at hv; linarith
    rcases S.all v ve vf with rfl | rfl | rfl | rfl <;> linarith
  rintro (⟨v, vb, -, v0, -⟩ | ⟨v, v', -, -, l1, l2, v0, v1⟩)
  · have v0' : o * p v 0 = o * p b 0 := by rw [v0]
    by_cases ve : v = e
    · rw [ve] at v0'; linarith
    by_cases vf : v = f
    · rw [vf] at v0'; linarith
    rcases S.all v ve vf with rfl | rfl | rfl | rfl <;> first | exact vb rfl | linarith
  · rcases S.pair.ho with rfl | rfl
    · have := top v' (by linarith); rw [this] at l2; linarith
    · have := top v (by linarith); rw [this] at l1; linarith

/-- If `z` is hidden from `b` then by `a`. -/
theorem hid (hp : Function.Injective p) (h : ¬ SeesOpaque p b z) : turn (p z) (p a) (p b) = 0 ∧ p a 0 ≠ p z 0 := by
  obtain ⟨l, hl, l1, l2, B⟩ := S.hider hp S.bi.1 S.bi.2 h
  have h1 := S.pl.c1; have h2 := S.pl.c2; have h3 := S.pl.c3
  have hc := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  have ht := fiveQuiet_between_turn B
  rcases hl with rfl | rfl | rfl | rfl
  · exact absurd rfl l2
  · linarith
  · refine ⟨by unfold turn at ht ⊢; linarith, fun h => ?_⟩
    rw [h] at hc; exact lt_irrefl _ hc.2
  · exact absurd rfl l1

/-- Two robots that each rest or make a short step keep their order. -/
theorem order (hi : q i = p i ∨ ∀ l, p l 0 ≠ p i 0 → |q i 0 - p i 0| < |p l 0 - p i 0| / 3) (hj : q j = p j ∨ ∀ l, p l 0 ≠ p j 0 → |q j 0 - p j 0| < |p l 0 - p j 0| / 3)
    (h : o * p i 0 < o * p j 0) : o * q i 0 < o * q j 0 := by
  have h' : p j 0 ≠ p i 0 := fun e => by rw [e] at h; exact lt_irrefl _ h
  exact sixGoalCircle_order S.pair.ho h (hi.imp (fun h => by rw [h]) fun h => h j h') (hj.imp (fun h => by rw [h]) fun h => h i h'.symm)

/-- **The move of `b`**, for every choice. -/
theorem far (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (zz : q z = p z) (es : q = step5 χ n m col τ s p)
    (sA : q a = p a ∨ ∀ l, p l 0 ≠ p a 0 → |q a 0 - p a 0| < |p l 0 - p a 0| / 3) : SixGoalUnseenFar o (p e) (p f) (p z) (p y) (p a) (p b) (q a) (q b) := by
  obtain ⟨yz', az', bz', ya', yb', ab'⟩ := S.ne
  have ho := S.pair.ho
  have c1 := S.pl.c1; have c2 := S.pl.c2; have c3 := S.pl.c3
  have rest : (q b = p b ∨ ∀ l, p l 0 ≠ p b 0 → |q b 0 - p b 0| < |p l 0 - p b 0| / 3) → o * p z 0 < o * q b 0 ∧ o * q a 0 < o * q b 0 := fun sB => by
    refine ⟨?_, S.order sA sB c3⟩
    have := S.order (Or.inl zz) sB (show o * p z 0 < o * p b 0 by linarith); rwa [zz] at this
  by_cases sz : SeesOpaque p b z
  · have MB : q b = p b ∨ (SixGoalCircleMove p e f z b (q b) ∧ q b 0 ≠ p b 0) := by
      by_cases hm : q b = p b
      · exact Or.inl hm
      · rw [es] at hm ⊢; exact Or.inr (sixGoalUnseen_mover hχ hp S.pair hs S.bi.1 S.bi.2 bz' S.zi S.out (Or.inl (S.be hp)) sz (fun _ => S.noReason) hm)
    obtain ⟨r1, r2⟩ := rest (MB.imp id fun h => h.1.short)
    refine Or.inl ⟨r1, r2, MB.imp id fun ⟨M, _⟩ => Or.inl ⟨M.circ, M.irr, fun h => M.off e z S.bi.1.symm bz'.symm S.zi.1.symm M.se sz ?_, (M.lev y yb' (S.bY hp)).symm⟩⟩
    unfold turn at h ⊢; linarith
  obtain ⟨t0, a0⟩ := S.hid hp sz
  by_cases hm : q b = p b
  · obtain ⟨r1, r2⟩ := rest (Or.inl hm)
    exact Or.inl ⟨r1, r2, Or.inl hm⟩
  have short : (∀ r, p r 0 ≠ p b 0 → |q b 0 - p b 0| < |p r 0 - p b 0| / 3) → InDisc (p e) (p f) (q b) → (OnCirc (p e) (p f) (q b) → ¬ FiveSingleBlindRat (p e) (p f) (q b) ∨ OnCirc (p e) (p f) (p b)) →
      SixGoalUnseenFar o (p e) (p f) (p z) (p y) (p a) (p b) (q a) (q b) := fun h1 h2 h3 => by
    obtain ⟨r1, r2⟩ := rest (Or.inr h1)
    refine Or.inl ⟨r1, r2, Or.inr (Or.inr ⟨t0, a0, h2, hm, fun h => ?_, h3⟩)⟩
    have h' : p b 0 ≠ p a 0 := fun e => by rw [e] at c3; exact lt_irrefl _ c3
    have := h1 a h'.symm
    rw [h] at this
    linarith [abs_nonneg (p a 0 - p b 0)]
  have hm' := hm
  rw [es] at hm'
  have K := sixGoalUnseen_kind hχ hp S.pair hs S.bi.1 S.bi.2 (Or.inl (S.be hp)) hm'
  rw [← es] at K
  rcases K with ⟨-, -, M⟩ | ⟨h1, -, h3, h4 | ⟨h4, h5⟩⟩
  · refine short M.short ?_ fun h => Or.inl (M.rat h)
    rcases M.kind with ⟨-, -, h2 | h2⟩ | ⟨-, h2, -⟩
    exacts [le_of_eq h2, absurd h2.1 S.noReason, h2]
  · exact short h4 h3 fun _ => Or.inr h1
  · refine Or.inr ⟨t0, a0, h1, h4, hm, fun h => h5 o a ho S.ai.1 S.ai.2 S.pl.onA (fun i ie jf ib hi => ?_) c3 h⟩
    rcases S.all i ie jf with rfl | rfl | rfl | rfl
    exacts [absurd (le_of_eq hi) S.out, by linarith, le_rfl, absurd rfl ib]

/-- **One round of the state**, for every choice: the ends and `z` rest.  The state stays, or it holds for the other side. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hq : Function.Injective q) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (zz : q z = p z)
    (es : q = step5 χ n m col τ s p) : (∃ y a b, SixGoalUnseenState o q e f z y a b) ∨ ∃ y a b, SixGoalUnseenState (-o) q f e z y a b := by
  obtain ⟨yz', az', bz', ya', yb', ab'⟩ := S.ne
  have ho := S.pair.ho
  have c1 := S.pl.c1; have c2 := S.pl.c2; have c3 := S.pl.c3
  have mover : ∀ j, j ≠ e → j ≠ f → j ≠ z → (SeesOpaque p j e ∨ SeesOpaque p j f) → SeesOpaque p j z → (¬ OnCirc (p e) (p f) (p j) → ¬ FiveQuietReason p j) →
      q j = p j ∨ (SixGoalCircleMove p e f z j (q j) ∧ q j 0 ≠ p j 0) := fun j je jf jz so sz nr => by
    by_cases hm : q j = p j
    · exact Or.inl hm
    · rw [es] at hm ⊢; exact Or.inr (sixGoalUnseen_mover hχ hp S.pair hs je jf jz S.zi S.out so sz nr hm)
  have MY := mover y S.yi.1 S.yi.2 yz' (Or.inr (S.yf hp)) (S.yz hp) fun h => absurd S.pl.onY h
  have MA := mover a S.ai.1 S.ai.2 az' (Or.inr (S.af hp)) (S.az hp) fun h => absurd S.pl.onA h
  have sY := MY.imp (fun h => h) fun h => h.1.short
  have sA := MA.imp (fun h => h) fun h => h.1.short
  have low : ∀ j, j ≠ e → j ≠ f → q j 1 < p e 1 := fun j je jf => by rw [← ee]; exact H.low j je jf
  have oy := S.order sY (Or.inl zz) c1
  have ya := S.order sY sA (show o * p y 0 < o * p a 0 by linarith)
  have za := S.order (i := z) (Or.inl zz) sA
  rw [zz] at oy za
  have N := S.pl.next (Y' := q y) (A' := q a) (B' := q b) ho S.pair.lev.symm (S.pair.low a S.ai.1 S.ai.2) (S.pair.low b S.bi.1 S.bi.2) (low y S.yi.1 S.yi.2) (low a S.ai.1 S.ai.2) (low b S.bi.1 S.bi.2)
    (MY.imp id fun ⟨M, _⟩ => ⟨M.circ, fun h => M.off f z S.yi.2.symm yz'.symm S.zi.2.symm M.sf M.sz (by unfold turn at h ⊢; linarith)⟩)
    (MA.imp id fun ⟨M, h0⟩ => ⟨M.circ, M.irr, fun h => M.off e z S.ai.1.symm az'.symm S.zi.1.symm M.se M.sz (by unfold turn at h ⊢; linarith), (M.lev y ya' (S.ay hp)).symm, h0⟩)
    (S.far hχ hp hs zz es sA) oy ya za (hq.ne ab') (hq.ne yb') (fun h => S.out (le_of_eq h)) (S.pair.strict S.zi.1 S.zi.2).2
  have out' : ¬ InDisc (p f) (p e) (p z) := fun h => S.out ((fiveQuiet_disc_swap S.pair.lev).1 h)
  rw [← ee, ← ef, ← zz] at N out'
  have out : ¬ InDisc (q e) (q f) (q z) := by rw [ee, ef, zz]; exact S.out
  rcases N with N | N | N | N | N
  · exact Or.inl ⟨y, a, b, H, S.yi, S.ai, S.bi, S.zi, S.all, out, N⟩
  · exact Or.inl ⟨y, b, a, H, S.yi, S.bi, S.ai, S.zi, fun j je jf => by have h := S.all j je jf; clear * - h; tauto, out, N⟩
  · exact Or.inr ⟨b, a, y, Pair.swap H, S.bi.symm, S.ai.symm, S.yi.symm, S.zi.symm, fun j jf je => by have h := S.all j je jf; clear * - h; tauto, out', N⟩
  · exact Or.inr ⟨a, b, y, Pair.swap H, S.ai.symm, S.bi.symm, S.yi.symm, S.zi.symm, fun j jf je => by have h := S.all j je jf; clear * - h; tauto, out', N⟩
  · exact Or.inr ⟨a, y, b, Pair.swap H, S.ai.symm, S.yi.symm, S.bi.symm, S.zi.symm, fun j jf je => by have h := S.all j je jf; clear * - h; tauto, out', N⟩

end SixGoalUnseenState

/-- **Who moves outside the disc**, for every number of robots and every choice: `h` hides the end `e` from it, `h'` hides `f`; the robots `g`, `k` at the two sides of its view are level; and it is not so
that `g` is `h` and `k` is `h'`. -/
theorem sixGoalUnseen_view (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (zi : z ≠ e ∧ z ≠ f) (out : ¬ InDisc (p e) (p f) (p z))
    (hm : step5 χ n m col τ s p z ≠ p z) : ∃ g k h h', (g ≠ z ∧ g ≠ e ∧ g ≠ f) ∧ (k ≠ z ∧ k ≠ e ∧ k ≠ f) ∧ (h ≠ z ∧ h ≠ e ∧ h ≠ f) ∧ (h' ≠ z ∧ h' ≠ e ∧ h' ≠ f) ∧
      StageInside.Between p z h e ∧ StageInside.Between p z h' f ∧ p g 1 = p k 1 ∧ o * p k 0 < o * p z 0 ∧ o * p z 0 < o * p g 0 ∧
        (∀ y, y ≠ z → SeesOpaque p z y → o * p k 0 ≤ o * p y 0 ∧ o * p y 0 ≤ o * p g 0) ∧ SeesOpaque p z h ∧ SeesOpaque p z h' ∧ ¬ (g = h ∧ k = h') := by
  have main : ∀ {a b : Fin n}, Pair (-1) p a b → z ≠ a → z ≠ b → ¬ InDisc (p a) (p b) (p z) → ∃ l r h h', (l ≠ z ∧ l ≠ a ∧ l ≠ b) ∧ (r ≠ z ∧ r ≠ a ∧ r ≠ b) ∧ (h ≠ z ∧ h ≠ a ∧ h ≠ b) ∧
      (h' ≠ z ∧ h' ≠ a ∧ h' ≠ b) ∧ StageInside.Between p z h a ∧ StageInside.Between p z h' b ∧ p l 1 = p r 1 ∧ p l 0 < p z 0 ∧ p z 0 < p r 0 ∧
        (∀ y, y ≠ z → SeesOpaque p z y → p l 0 ≤ p y 0 ∧ p y 0 ≤ p r 0) ∧ SeesOpaque p z h ∧ SeesOpaque p z h' ∧ ¬ (l = h ∧ r = h') := fun {a b} G za zb out => by
    have hab := fiveQuiet_lt G
    have hz : z ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨za, zb⟩
    have zl := fiveQuiet_low G hz
    obtain ⟨z0, z1⟩ := fiveQuiet_strict G hz
    obtain ⟨na, nb⟩ := not_or.1 fun so => out (fiveQuiet_move hχ hp G hs za zb so (fun h => absurd (le_of_eq h) out) hm).2.2.disc
    obtain ⟨h, hh, hz', -, Bh, sh⟩ := fiveQuiet_hider hp G (Or.inl zl) na
    obtain ⟨k, hk, kz, -, Bk, sk⟩ := fiveQuiet_hider hp G (Or.inl zl) nb
    have ⟨t, t0, t1, u0, u1⟩ := Bh
    have ⟨t', t0', t1', w0, w1⟩ := Bk
    have lb := G.lev
    have h0 : p h 0 < p z 0 := by nlinarith
    have k0 : p z 0 < p k 0 := by nlinarith
    have h1 : p z 1 < p h 1 := by nlinarith
    obtain ⟨n1, n2⟩ := mid_not_outer G za zb
    obtain ⟨l, r, T⟩ := sixGoalCircle_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, hz', sh, h0⟩ ⟨k, kz, sk, k0⟩ ⟨h, hz', sh, h1⟩ hm
    refine ⟨l, r, h, k, ⟨T.nl, fun e => na (e ▸ T.sl), fun e => nb (e ▸ T.sl)⟩, ⟨T.nr, fun e => na (e ▸ T.sr), fun e => nb (e ▸ T.sr)⟩, ⟨hz', fiveQuiet_inner.1 hh⟩, ⟨kz, fiveQuiet_inner.1 hk⟩,
      Bh, Bk, T.lev, T.ll, T.rr, fun y y1 y2 => ⟨(T.outl y y1 y2).elim (fun h => h.le) fun h => h.1.ge, (T.outr y y1 y2).elim (fun h => h.le) fun h => h.1.le⟩, sh, sk, ?_⟩
    rintro ⟨rfl, rfl⟩
    obtain ⟨-, g2, -⟩ := T.kind.resolve_left h1.ne
    exact out ((inDisc_iff hab).2 (fiveQuiet_homo (x := p z) lb.symm zl t0 t1 u0 u1 w0 w1 T.lev ((inDisc_iff (h0.trans k0)).1 g2)).1)
  rcases H.ho with rfl | rfl
  · obtain ⟨l, r, h, h', l1, r1, h1, h1', B, B', lv, c1, c2, c3, s1, s2, no⟩ := main (Pair.swap H) zi.2 zi.1 fun h => out ((fiveQuiet_disc_swap H.lev).1 h)
    exact ⟨r, l, h', h, ⟨r1.1, r1.2.symm⟩, ⟨l1.1, l1.2.symm⟩, ⟨h1'.1, h1'.2.symm⟩, ⟨h1.1, h1.2.symm⟩, B', B, lv.symm, by linarith, by linarith,
      fun y y1 y2 => by obtain ⟨d1, d2⟩ := c3 y y1 y2; constructor <;> linarith, s2, s1, fun h => no h.symm⟩
  · obtain ⟨l, r, h, h', l1, r1, h1, h1', B, B', lv, c1, c2, c3, s1, s2, no⟩ := main H zi.1 zi.2 out
    exact ⟨l, r, h, h', l1, r1, h1, h1', B, B', lv, by linarith, by linarith, fun y y1 y2 => by obtain ⟨d1, d2⟩ := c3 y y1 y2; constructor <;> linarith, s1, s2, no⟩

/-- **In the state `z` rests**, for every choice. -/
theorem SixGoalUnseenState.rest (S : SixGoalUnseenState o p e f z y a b) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p z = p z := by
  by_contra hm
  obtain ⟨g, k, h, h', ⟨gz, ge, gf⟩, ⟨kz, ke, kf⟩, ⟨hz, he, hf⟩, ⟨hz', he', hf'⟩, B, B', lv, c1, c2, c3, s1, s2, no⟩ := sixGoalUnseen_view hχ hp S.pair hs S.zi S.out hm
  have e1 := S.pl.c1; have e2 := S.pl.c2; have e3 := S.pl.c3
  have b1 := (sixGoalCircle_betweenCol B (S.pair.strict S.zi.1 S.zi.2).2).1
  have b2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith [(S.pair.strict S.zi.1 S.zi.2).1])).1
  have left : ∀ v, v ≠ z → v ≠ e → v ≠ f → o * p v 0 < o * p z 0 → v = y := fun v vz ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [absurd rfl vz, rfl, by linarith, by linarith]
  have right : ∀ v, v ≠ z → v ≠ e → v ≠ f → o * p z 0 < o * p v 0 → v = a ∨ v = b := fun v vz ve vf hv => by
    rcases S.all v ve vf with rfl | rfl | rfl | rfl
    exacts [absurd rfl vz, by linarith, Or.inl rfl, Or.inr rfl]
  have hy := left h' hz' he' hf' (by linarith)
  have ky := left k kz ke kf c1
  subst hy ky
  have t2 := fiveQuiet_between_turn B'
  have t1 := fiveQuiet_between_turn B
  have gh := (c3 h hz s1).2
  rcases right h hz he hf b1 with rfl | rfl
  · rcases right g gz ge gf c2 with rfl | rfl
    · exact no ⟨rfl, rfl⟩
    · rcases S.pl.alt with h | ⟨h, -⟩ | ⟨-, -, h⟩
      exacts [h t2, h t1, h lv]
  · rcases right g gz ge gf c2 with rfl | rfl
    · linarith
    · exact no ⟨rfl, rfl⟩

end Round

/-! ## The other three on the circle: until a robot is hidden from `z`, and from then on -/

section Good

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k l z : Fin n}

/-- **The other three on the circle**, in the order of `SixGoalCircleInv`; and `h` is not level with `k` at a rational place. -/
structure SixGoalUnseenGood (o : ℝ) (p : Config n) (e f z g h k : Fin n) : Prop where
  inv : SixGoalCircleInv o p e f z g h k
  og : OnCirc (p e) (p f) (p g)
  oh : OnCirc (p e) (p f) (p h)
  ok : OnCirc (p e) (p f) (p k)
  lv : FiveSingleBlindRat (p e) (p f) (p h) → p h 1 ≠ p k 1

namespace SixGoalUnseenGood

variable (G : SixGoalUnseenGood o p e f z g h k)
include G

theorem hz (hp : Function.Injective p) : SeesOpaque p h z := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp G.inv.pair (G.inv.pair.low h G.inv.hi.1 G.inv.hi.2) hn
  have h1 := G.inv.c1; have h2 := G.inv.c2; have h3 := G.inv.c3
  have := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  rcases G.inv.all l le lf with rfl | rfl | rfl | rfl
  exacts [l2 rfl, by linarith, l1 rfl, by linarith]

theorem kz (hp : Function.Injective p) : SeesOpaque p k z := by
  by_contra hn
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp G.inv.pair (G.inv.pair.low k G.inv.ki.1 G.inv.ki.2) hn
  have h1 := G.inv.c1; have h2 := G.inv.c2; have h3 := G.inv.c3
  have := sixGoalCircle_betweenCol B h1
  rcases G.inv.all l le lf with rfl | rfl | rfl | rfl
  exacts [l2 rfl, by linarith, by linarith, l1 rfl]

/-- **If `g` does not see `z` the state of `SixGoalUnseenState` holds.** -/
theorem state (hp : Function.Injective p) (hn : ¬ SeesOpaque p g z) : SixGoalUnseenState o p e f z k h g := by
  have I := G.inv
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := I.ne
  have h1 := I.c1; have h2 := I.c2; have h3 := I.c3
  obtain ⟨cE, -⟩ := circ_ends I.pair.lev.symm
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp I.pair (I.pair.low g I.gi.1 I.gi.2) hn
  have hc := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  have ht : turn (p z) (p h) (p g) = 0 := by
    rcases I.all l le lf with rfl | rfl | rfl | rfl
    · exact absurd rfl l2
    · exact absurd rfl l1
    · have := fiveQuiet_between_turn B; unfold turn at this ⊢; linarith
    · linarith
  have col' : p h 0 ≠ p z 0 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  refine ⟨I.pair, I.ki, I.hi, I.gi, I.zi, fun j je jf => by have h := I.all j je jf; clear * - h; tauto, I.out,
    ⟨h1, h2.le, h3, G.ok, G.oh, le_of_eq G.og, fun e => absurd e col', Or.inr (Or.inl ⟨fun h => ?_, fun _ _ _ h => G.lv h⟩)⟩⟩
  exact fiveQuiet_three G.oh G.og cE (hp.ne n4.symm) (hp.ne I.hi.1) (hp.ne I.gi.1) (sixGoalUnseen_line ht h col')

/-- **One round** in which `g` sees `z` and `z` rests or makes a short step, for every choice. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hq : Function.Injective q) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f)
    (out : ¬ InDisc (q e) (q f) (q z)) (hz : q z = p z ∨ ∀ i, p i 0 ≠ p z 0 → |q z 0 - p z 0| < |p i 0 - p z 0| / 3) (es : q = step5 χ n m col τ s p) (sg : SeesOpaque p g z) :
    SixGoalUnseenGood o q e f z g h k := by
  have I := G.inv
  have mv : ∀ j, j = g ∨ j = h ∨ j = k → q j = p j ∨ SixGoalCircleMove p e f z j (q j) := fun j hj => by
    by_cases hm : q j = p j
    · exact Or.inl hm
    · rw [es] at hm ⊢
      exact Or.inr (I.move hχ hp hs hj (by rcases hj with rfl | rfl | rfl; exacts [sg, G.hz hp, G.kz hp]) hm)
  have on : ∀ j, j = g ∨ j = h ∨ j = k → OnCirc (p e) (p f) (p j) → OnCirc (q e) (q f) (q j) := fun j hj h => by
    rw [ee, ef]; exact (mv j hj).elim (fun h' => by rwa [h']) fun M => M.circ
  refine ⟨I.next hp hq H ee ef out hz mv, on g (by simp) G.og, on h (by simp) G.oh, on k (by simp) G.ok, fun hR lev => ?_⟩
  rw [ee, ef] at hR
  rcases mv h (by simp) with h1 | M
  · rcases mv k (by simp) with k1 | K
    · rw [h1] at hR lev; rw [k1] at lev; exact G.lv hR lev
    · exact K.irr (sixGoalUnseen_ratLevel lev hR)
  · exact M.irr hR

end SixGoalUnseenGood

/-- Right when `z` moves blind with the three others on the circle. -/
theorem sixGoalUnseen_good {x : P} (B : SixGoalCircleBlind o p e f z g h k x) (out : ¬ InDisc (p e) (p f) (p z)) (on : ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (p e) (p f) (p j)) :
    SixGoalUnseenGood o p e f z g h k := by
  have I := B.inv out
  obtain ⟨n1, n2, n3, -⟩ := I.ne
  exact ⟨I, on g I.gi.1 I.gi.2 n1, on h I.hi.1 I.hi.2 n2, on k I.ki.1 I.ki.2 n3, fun _ => by rw [← B.lev]; exact B.hl.ne⟩

end Good

section UnseenRun

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b e f g h j k y z : Fin n} {u v T r t : ℕ}

/-- **What holds from the first move of `z` on**: the three others are on the circle and all see `z` (`SixGoalUnseenGood`); or the state after a robot is hidden from `z`. -/
def SixGoalUnseenAt (o : ℝ) (p : Config n) (e f z : Fin n) : Prop :=
  (∃ g h k, SixGoalUnseenGood o p e f z g h k ∧ SeesOpaque p g z) ∨ ∃ y a b, SixGoalUnseenState o p e f z y a b

theorem SixGoalUnseenGood.at' {p : Config n} (G : SixGoalUnseenGood o p e f z g h k) (hp : Function.Injective p) : SixGoalUnseenAt o p e f z := by
  by_cases hs : SeesOpaque p g z
  · exact Or.inl ⟨g, h, k, G, hs⟩
  · exact Or.inr ⟨k, h, g, G.state hp hs⟩

/-- **One round of a run.** -/
theorem sixGoalUnseen_atNext (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c (r + 1)) e f) (ee : c (r + 1) e = c r e) (ef : c (r + 1) f = c r f)
    (out : ¬ InDisc (c (r + 1) e) (c (r + 1) f) (c (r + 1) z))
    (short : c (r + 1) z ≠ c r z → (∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (c r e) (c r f) (c r j)) → ∀ i, c r i 0 ≠ c r z 0 → |c (r + 1) z 0 - c r z 0| < |c r i 0 - c r z 0| / 3)
    (A : SixGoalUnseenAt o (c r) e f z) : SixGoalUnseenAt o (c (r + 1)) e f z ∨ SixGoalUnseenAt (-o) (c (r + 1)) f e z := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rcases A with ⟨g, h, k, G, sg⟩ | ⟨y, a, b, S⟩
  · refine Or.inl ((G.next hχ (hr.inj r) (hr.inj (r + 1)) hs H ee ef out ?_ es sg).at' (hr.inj (r + 1)))
    by_cases hm : c (r + 1) z = c r z
    · exact Or.inl hm
    refine Or.inr (short hm fun j je jf jz => ?_)
    rcases (G.inv.all j je jf).resolve_left jz with rfl | rfl | rfl
    exacts [G.og, G.oh, G.ok]
  · have zz : c (r + 1) z = c r z := by rw [es]; exact S.rest hχ (hr.inj r) hs
    rcases S.next hχ (hr.inj r) (hr.inj (r + 1)) hs H ee ef zz es with h | h
    exacts [Or.inl (Or.inr h), Or.inr (Or.inr h)]

/-- **A robot is hidden from `z`: then `z` rests as long as the ends rest**, for every number of robots with four between the ends and every choice. -/
theorem sixGoalUnseen_restAll (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (pr : ∀ r, u ≤ r → r < T → Pair (-1) (c r) a b) (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b)
    (S : (∃ y i j, SixGoalUnseenState (-1) (c u) a b z y i j) ∨ ∃ y i j, SixGoalUnseenState 1 (c u) b a z y i j) :
    ∀ r, u ≤ r → r < T → c r z = c u z ∧ c (r + 1) z = c r z ∧ ((∃ y i j, SixGoalUnseenState (-1) (c r) a b z y i j) ∨ ∃ y i j, SixGoalUnseenState 1 (c r) b a z y i j) := by
  have still : ∀ r, ((∃ y i j, SixGoalUnseenState (-1) (c r) a b z y i j) ∨ ∃ y i j, SixGoalUnseenState 1 (c r) b a z y i j) → c (r + 1) z = c r z := fun r S => by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es]
    rcases S with ⟨y, i, j, S⟩ | ⟨y, i, j, S⟩ <;> exact S.rest hχ (hr.inj r) hs
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, still u S, S⟩
  | succ r h1 ih =>
    intro h2
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have ea : c (r + 1) a = c r a := (rest (r + 1) (by omega) h2).1.trans (rest r h1 (by omega)).1.symm
    have eb : c (r + 1) b = c r b := (rest (r + 1) (by omega) h2).2.trans (rest r h1 (by omega)).2.symm
    have H := pr (r + 1) (by omega) h2
    obtain ⟨s, hs, es⟩ := hr.step r
    have S' : (∃ y i j, SixGoalUnseenState (-1) (c (r + 1)) a b z y i j) ∨ ∃ y i j, SixGoalUnseenState 1 (c (r + 1)) b a z y i j := by
      rcases i3 with ⟨y, i, j, S⟩ | ⟨y, i, j, S⟩
      · have := S.next hχ (hr.inj r) (hr.inj (r + 1)) hs H ea eb i2 es
        rwa [neg_neg] at this
      · exact (S.next hχ (hr.inj r) (hr.inj (r + 1)) hs (fiveSettledRun_right H) eb ea i2 es).symm
    exact ⟨i2.trans i1, still _ S', S'⟩

/-- **From a move of `z` with the three others on the circle on**, in every round of a window in which the ends rest and `z` is outside. -/
theorem sixGoalUnseen_track (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (pr : ∀ r, u ≤ r → r < T → Pair (-1) (c r) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : ∀ r, u ≤ r → r < T → SixGoalUnseenAt (-1) (c r) a b z ∨ SixGoalUnseenAt 1 (c r) b a z := by
  have sw := fun r (h1 : u ≤ r) (h2 : r < T) y => fiveEndlessRun_circ_swap (Y := y) (pr r h1 h2).lev
  have sd := fun r (h1 : u ≤ r) (h2 : r < T) y => fiveQuiet_disc_swap (y := y) (pr r h1 h2).lev
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base =>
    intro h2
    rcases sixGoalCircle_onShape hχ hr four hz (pr u le_rfl h2) (out u le_rfl h2) on hm with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩
    · exact Or.inl ((sixGoalUnseen_good B (out u le_rfl h2) fun j ja jb jz => on j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz).at' (hr.inj u))
    · exact Or.inr ((sixGoalUnseen_good B (fun h => out u le_rfl h2 ((sd u le_rfl h2 _).1 h)) fun j jb ja jz => (sw u le_rfl h2 _).2 (on j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz)).at' (hr.inj u))
  | succ r h1 ih =>
    intro h2
    have h3 : r < T := by omega
    have ea : c (r + 1) a = c r a := (rest (r + 1) (by omega) h2).1.trans (rest r h1 h3).1.symm
    have eb : c (r + 1) b = c r b := (rest (r + 1) (by omega) h2).2.trans (rest r h1 h3).2.symm
    have H := pr (r + 1) (by omega) h2
    have O := out (r + 1) (by omega) h2
    have short : c (r + 1) z ≠ c r z → (∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c r a) (c r b) (c r j)) → ∀ i, c r i 0 ≠ c r z 0 → |c (r + 1) z 0 - c r z 0| < |c r i 0 - c r z 0| / 3 := fun hm on => by
      rcases sixGoalCircle_onShape hχ hr four hz (pr r h1 h3) (out r h1 h3) on hm with ⟨g, h, k, B⟩ | ⟨g, h, k, B⟩ <;> exact B.go.short
    rcases ih h3 with A | A
    · have := sixGoalUnseen_atNext hχ hr H ea eb O (fun hm on => short hm fun j hj jz => on j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2 jz) A
      rwa [neg_neg] at this
    · exact (sixGoalUnseen_atNext hχ hr (fiveSettledRun_right H) eb ea (fun h => O ((sd (r + 1) (by omega) h2 _).1 h))
        (fun hm on => short hm fun j hj jz => (sw r h1 h3 _).1 (on j (fiveQuiet_inner.1 hj).2 (fiveQuiet_inner.1 hj).1 jz)) A).symm

/-- The ends of a `Pair` that rest stay one. -/
theorem sixGoalUnseen_pairs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) :
    ∀ r, u ≤ r → r < T → Pair (-1) (c r) a b := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => exact fun _ => H
  | succ r h1 ih =>
    intro h2
    obtain ⟨a1, b1⟩ := rest (r + 1) (by omega) h2
    obtain ⟨a2, b2⟩ := rest r h1 (by omega)
    exact sixGoalCircle_pairRest hχ hr (ih (by omega)) (a1.trans a2.symm) (b1.trans b2.symm)

/-- **Until the last move of `z` everybody that moves sees `z`**, for every choice: at most four robots between the ends of a `Pair`; the ends rest and `z` is outside their disc in the rounds from `u` to
before `T`; in the round `u` `z` moves and the three others are on the circle.  If `z` moves in the round `t` then all others between the ends see `z` in every round from `u` to `t`. -/
theorem sixGoalUnseen_allSee (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) (tT : t < T) (ht : c (t + 1) z ≠ c t z) :
    ∀ r, u ≤ r → r ≤ t → ∀ j ∈ fiveQuietInner a b, j ≠ z → SeesOpaque (c r) j z ∧ OnCirc (c r a) (c r b) (c r j) := by
  have pr := sixGoalUnseen_pairs hχ hr H rest
  intro r h1 h2 j hj jz
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have no : ¬ ((∃ y i j, SixGoalUnseenState (-1) (c r) a b z y i j) ∨ ∃ y i j, SixGoalUnseenState 1 (c r) b a z y i j) := fun S =>
    ht (sixGoalUnseen_restAll hχ hr (u := r) (T := T) (fun r' a1 a2 => pr r' (by omega) a2)
      (fun r' a1 a2 => ⟨(rest r' (by omega) a2).1.trans (rest r h1 (by omega)).1.symm, (rest r' (by omega) a2).2.trans (rest r h1 (by omega)).2.symm⟩) S t h2 tT).2.1
  have see : ∀ {o : ℝ} {e f g h k : Fin n}, SixGoalUnseenGood o (c r) e f z g h k → SeesOpaque (c r) g z → j ≠ e → j ≠ f → SeesOpaque (c r) j z ∧ OnCirc (c r e) (c r f) (c r j) :=
    fun {o e f g h k} G sg je jf => by
      rcases (G.inv.all j je jf).resolve_left jz with rfl | rfl | rfl
      exacts [⟨sg, G.og⟩, ⟨G.hz (hr.inj r), G.oh⟩, ⟨G.kz (hr.inj r), G.ok⟩]
  rcases sixGoalUnseen_track hχ hr four hz pr rest out hm on r h1 (by omega) with (⟨g, h, k, G, sg⟩ | S) | (⟨g, h, k, G, sg⟩ | S)
  · exact see G sg ja jb
  · exact absurd (Or.inl S) no
  · obtain ⟨s1, s2⟩ := see G sg jb ja
    exact ⟨s1, (fiveEndlessRun_circ_swap (pr r h1 (by omega)).lev).1 s2⟩
  · exact absurd (Or.inr S) no

/-- **At most four moves**, for every choice and with nothing asked of what the others see: at most four robots between the ends of a `Pair`; the ends rest and `z` is outside their disc in the rounds from
`u` to before `T`; in the round `u` `z` moves and the three others are on the circle.  Then `z` moves in at most four of these rounds. -/
theorem sixGoalUnseen_fewMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : (sixGoalCircleSteps c z u T).card ≤ 4 := by
  rcases (sixGoalCircleSteps c z u T).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  have pr := sixGoalUnseen_pairs hχ hr H rest
  -- the last move
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ (fun r => r) h0
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
  have hsub : sixGoalCircleSteps c z u T ⊆ sixGoalCircleSteps c z u (t + 1) := fun r hr' => by
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr'
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 r1).1, by have := hmax r hr'; omega⟩, r2⟩
  refine (Finset.card_le_card hsub).trans (sixGoalCircle_fewOn hχ hr four hz ⟨fun r a1 a2 => pr r a1 (by omega), fun r a1 a2 => (rest r a1 (by omega)).1, fun r a1 a2 => (rest r a1 (by omega)).2,
    fun r a1 a2 => out r a1 (by omega), fun r a1 a2 j ja jb jz _ => ?_⟩ (by omega) hm on)
  exact (sixGoalUnseen_allSee hχ hr four hz H rest out hm on h4 h2 r a1 (by omega) j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz).1

/-- **`N` is zero up to the last move of `z`**, under the hypotheses of `sixGoalUnseen_fewMoves`: no other robot between the ends moves without seeing `z` before `z` has made its last move. -/
theorem sixGoalUnseen_noUnseen (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) (tT : t < T) (ht : c (t + 1) z ≠ c t z) : sixGoalCircleUnseen c a b z u (t + 1) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun r hr' => ?_
  obtain ⟨r1, r2⟩ := Finset.mem_Ico.1 hr'
  rintro ⟨j, ja, jb, jz, -, hs⟩
  exact hs (sixGoalUnseen_allSee hχ hr four hz H rest out hm on tT ht r r1 (by omega) j (fiveQuiet_inner.2 ⟨ja, jb⟩) jz).1

/-- **No endless run of such moves**: if the ends rest and `z` is outside in all rounds from `u` on, and in the round `u` `z` moves with the three others on the circle, then from some round on `z` rests. -/
theorem sixGoalUnseen_restsAtLast (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (on : ∀ j ∈ fiveQuietInner a b, j ≠ z → OnCirc (c u a) (c u b) (c u j)) : ∃ v, u ≤ v ∧ ∀ r, v ≤ r → c (r + 1) z = c r z := by
  by_contra hno
  push Not at hno
  have many : ∀ w, ∃ T, u ≤ T ∧ w ≤ (sixGoalCircleSteps c z u T).card := by
    intro w
    induction w with
    | zero => exact ⟨u, le_rfl, Nat.zero_le _⟩
    | succ w ih =>
      obtain ⟨T, h1, h2⟩ := ih
      obtain ⟨r, r1, r2⟩ := hno T h1
      refine ⟨r + 1, by omega, ?_⟩
      have hsub : insert r (sixGoalCircleSteps c z u T) ⊆ sixGoalCircleSteps c z u (r + 1) := fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, r2⟩
        · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          obtain ⟨x3, x4⟩ := Finset.mem_Ico.1 x1
          exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨x3, by omega⟩, x2⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun h => by have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h).1).2; omega] at h3
      omega
  obtain ⟨T, -, hT⟩ := many 5
  have := sixGoalUnseen_fewMoves (T := T) hχ hr four hz H (fun r h1 _ => rest r h1) (fun r h1 _ => out r h1) hm on
  omega

end UnseenRun


end

end MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
