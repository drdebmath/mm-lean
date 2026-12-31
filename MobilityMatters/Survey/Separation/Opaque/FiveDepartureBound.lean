module

public import MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): five robots, at most one round with a Departure

Hub task #7408 (continues #7400, `Opaque/FiveDepartureCount.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**Five robots that start from a `Pair` have at most ONE round with a `Departure` before the full semicircle, and so reach `Goal3` within 23631 epochs.**  This is not Theorem 1: it is about our
program, five robots, a start from a `Pair`, and `Goal3`, not the separated state.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair o p e f`: `e` (side `o`)
and `f` are the two ends, level, all others strictly lower.  `Departure p q`: an end goes inwards in this round.  `Circle p`: the full semicircle.  `W` is the distance of the ends, "the circle" is
the one over them, `brk m` is the angle of the heir place, `m` the number of colours of the palette.  A round is before `Goal3` only if it is before the full semicircle.

| source | Lean name | status |
|---|---|---|
| **(3) at most one round with a `Departure` in a window without the full semicircle** | `fiveDepartureBound_card` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, a `Pair` at the start, no `Circle` in the window |
| **(4) `Goal3` within 23631 epochs** | `fiveDepartureBound_goal` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a `Pair` at the start (stated as: a window of epochs without `Goal3` has at most 23631) |
| (3) after a round with a `Departure` there is no other one before the full semicircle | `fiveDepartureBound_last` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Pair` and `Departure` in this round, no `Circle` in the window |
| (1) both ends go in, awake or asleep heirs, every choice: the invariant holds at the next pair, no `Departure` before it | `fiveDepartureBound_both` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Pair`, both ends go inwards, no `Circle` in this round |
| (2) only one end goes in: the same | `fiveDepartureBound_one` | PROVED, five robots, hypotheses: `Chooser χ`, `Run`, `Pair`, `e` goes inwards, `f` does not |
| (2) the invariant | `FiveDepartureBoundInv` | DEFINITION |
| (2) with the invariant no end goes inwards | `FiveDepartureBoundInv.stay` | PROVED for every `n`, hypotheses: distinct places, signs `1` or `-1` |
| (2) the invariant lasts one round | `FiveDepartureBoundInv.next` | PROVED, hypotheses: `Chooser χ`, `Run`, at most three robots between the ends, no `Circle` in this round |
| (2) from the invariant on no `Departure` | `FiveDepartureBoundInv.run` | PROVED, hypotheses: `Chooser χ`, `Run`, at most three robots between the ends, no `Circle` in the window |
| who goes along the circle to the height of a heir place starts from a sharp place and sees another sharp place | `fiveDepartureBound_heirMove` | PROVED for every `n`, hypotheses: distinct places, `Pair`, signs `1` or `-1`, a move of the kind `FiveQuietFull` that ends there |
| an end alone on top rests; where a robot between goes; how far an end climbs | `fiveDepartureBound_top`, `fiveDepartureBound_land`, `fiveDepartureBound_climb` | PROVED for every `n`, hypotheses in the statements |
| Departures after the full semicircle | no name | NOT TREATED; such rounds are after `Goal3` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

**The invariant** at a pair: nobody is deeper than `W`; nobody is on the circle at the height of a heir place; and no robot outside the disc is on the line through two taken sharp places (rational
places of the circle at least as deep as the heir places).  An end goes inwards only if a robot is on its heir place, so with the invariant none does.  If an end widens, `W` is four times as large
and everybody is shallow.  If the ends rest, only a long move along the circle ends on a heir place.  It starts from a sharp place and needs a second sharp robot in sight.  As not everybody is on
the circle, somebody outside is hidden behind this second robot, and that is the line the invariant excludes.

**One end goes in.**  The other end is alone on top and rests until the outermost robot `u` climbs to its level.  A robot between lands only below two level robots, of which one is `u` or the robot
next to the resting end, so it is not deep.  `u` goes out by three times the width and height of what it sees.  So at the next pair nobody is as deep as the heir places.  The one robot that can be
arbitrarily deep, behind `u`, is in sight of `u`, and then the new width is three times its depth.

**Both ends go in.**  By `fiveDepartureCount_apex` two robots are on the heir places and the fifth is on the middle column.  If the first two are level after the round, the fifth is on the middle
column of the new pair, which is no heir place, and the others are shallow.  If not, the lower one climbs as above.

## The search before the proof

A scratch program in Python (about 4 CPU-minutes, 1500 bits, not exact), about 79000 runs of five robots and two colours, about 19900 of them from the start in which both ends go in, with the heirs
asleep in that round and the choice varied.  No run had two rounds with a `Departure`, and every run reached the full semicircle within 3 epochs.  This is no proof, and no theorem uses it.

## What is left, as a flat list

1. Starts that are only `Level` and not a `Pair`: `FiveQuietLeaves` asks for a bound from there.
2. `FiveQuietWides`, and Theorem 1 for our program with five robots.
3. More than five robots.
4. Departures after the full semicircle (`Goal3` holds there): not treated, neither bounded nor shown to be unbounded.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound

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

noncomputable section

open Classical

/-! ## Who comes to a heir place -/

section Told

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n} {u : ℝ × ℝ}

/-- **A long move ends at the height of a heir place only on the command of a leader**: then the robot is on a grid point, and the leader shows a code. -/
theorem fiveDepartureBound_told (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I)
    (hu : act3 E g = .go u) : u = w i ∨ u.2 < (heirPt E 1).2 ∨ (0 < E.idx (w i) ∧ ∃ l ∈ B, l ≠ i ∧ E.Arc (w l) ∧ 0 < E.code (w l)) := by
  have cmd : ∀ (two : Prop) v, v = cmd2 E two → v = w i ∨ v.2 < (heirPt E 1).2 ∨ (0 < E.idx (w i) ∧ ∃ l ∈ B, l ≠ i ∧ E.Arc (w l) ∧ 0 < E.code (w l)) := by
    rintro two v rfl
    exact (H.cmd2_spec hm two).imp id fun h => Or.inl (TwoGrid.below_heir hm 1 (Or.inl h.1))
  rcases H.act_prot hm hN hB hu with h | ⟨-, -, hP⟩
  · exact Or.inl h
  rcases hP with ⟨h, -⟩ | ⟨hi, -, -, e, he, -, h2⟩ | ⟨hi, h0, hG, hA, l, hl, hli, hlA, -, -⟩ |
    ⟨hi, h0, hG, hA, hn, h⟩ | ⟨hi, h0, hG, hA, l, hl, hlA, hs, t, ht, hc, h⟩ |
    ⟨hi, h0, hG, hA, l, hl, hlA, hn, hc, hlow, hs, f, h1, h2, h3, -⟩ | ⟨hi, h0, hG, hn, -, -, -⟩
  · unfold act3 at hu
    split_ifs at hu <;> exact absurd (H.heir_of h) ‹_›
  · refine Or.inr ?_
    rw [h2]
    refine Or.inl (TwoGrid.grid_below_heir hm e 1 (Nat.succ_pos _) (le_trans ?_ hB.le))
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, fun h => lt_irrefl _ h.2⟩)
  · have hu' : lead3 E = .go u := by
      have hA' : E.Arc E.me := by rw [H.me]; exact hA
      have hG' := H.gridOK.2 hG
      unfold act3 at hu
      split_ifs at hu
      exact hu
    have hne : E.arcs.Nonempty := ⟨_, H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩⟩
    have hs : side (w i) = 1 ∨ side (w i) = -1 := by
      have h1 := hG.1 i H.own l hl hli.symm hA hlA
      exact InnerPoint.side_pm (z := w i) (fun h => by
        have : side (w i) = 0 := by unfold side; rw [h]; simp
        rw [this, zero_mul] at h1; norm_num at h1)
    have hme : side E.me = side (w i) := by rw [H.me]
    unfold lead3 at hu'
    split_ifs at hu' with c1 c2 c3 c4
    · injection hu' with hu'; exact cmd _ _ hu'.symm
    · injection hu' with hu'
      rw [hme] at hu'
      rw [← hu']
      exact (H.nothing_spec hm hs).imp id fun h => Or.inl (TwoGrid.below_heir hm 1 (Or.inl h.1))
    · injection hu' with hu'
      obtain ⟨f1, f2, -⟩ := H.free_target hm (side E.me) le_rfl hm
      rw [← hu']; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 f1 f2.le))
    · unfold leadTwo3 at hu'
      split_ifs at hu' with d1 d2
      · injection hu' with hu'
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        have hkn := k_lt_n (E := E)
        unfold View.leaveTo at hu'
        split_ifs at hu' with d3
        · obtain ⟨f1, f2, -⟩ := H.free_target hm (side E.me) (j := E.code d1.choose.1 - 1) (by omega) (by omega)
          rw [← hu']; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 f1 f2.le))
        · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := E.code d1.choose.1 - 1) (t := E.n + E.rank d1.choose.2)
            (by omega) (by omega) (by omega) (by omega)
          rw [← add_assoc] at f1 f2
          change 1 ≤ E.markSlot _ _ at f1
          change E.markSlot _ _ < _ at f2
          rw [← hu']; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 f1 f2.le))
      · injection hu' with hu'
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        rw [← hu', hme]
        exact Or.inr (Or.inl (TwoGrid.below_heir hm 1 (Or.inl (Reads.codePt_spec (E := E) hm hs (Reads.small_lt_G (by omega))).1)))
    · injection hu' with hu'; exact cmd _ _ hu'.symm
  · rcases h with h | ⟨-, f, h1, h2, h3, -⟩
    · exact Or.inr (Or.inl (TwoGrid.below_heir hm 1 (Or.inl h)))
    · rw [h3]; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 h1 h2.le))
  · rcases h with ⟨-, -, f, h1, h2, h3⟩ | ⟨-, h3⟩
    · rw [h3]; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 h1 h2.le))
    · refine Or.inr (Or.inr ⟨(hG.2 i hi).resolve_left hA, l, hl, fun h' => hA (h' ▸ hlA), hlA, ?_⟩)
      rw [hc]; unfold View.mv; omega
  · rw [h3]; exact Or.inr (Or.inl (TwoGrid.grid_below_heir hm _ 1 h1 h2.le))
  · have hu' : unled3 E g = .go u := by
      have hA' : ¬ E.Arc E.me := by rw [H.me]; exact hn i hi
      have hne : ¬ E.arcs.Nonempty := fun ⟨o, ho⟩ => by
        obtain ⟨j, h1, -, h3, -⟩ := H.mem_arcs.1 ho; exact hn j h1 h3
      have hG' := H.gridOK.2 hG
      unfold act3 at hu
      split_ifs at hu
      exact hu
    unfold unled3 at hu'
    split_ifs at hu' with c1 c2 c3
    · unfold goIn3 at hu'; split_ifs at hu'
    · injection hu' with hu'; exact cmd _ _ hu'.symm

end Told

section Sharp

variable {n m : ℕ} {a b y : P} {D : View m}

/-- **A sharp place**: on the circle over `a`, `b`, at a rational place, and at least as deep as the heir places. -/
structure FiveDepartureBoundSharp (m : ℕ) (a b y : P) : Prop where
  circ : OnCirc a b y
  rat : FiveSingleBlindRat a b y
  deep : radius a b * Real.sin (brk m) ≤ a 1 - y 1

theorem fiveDepartureBound_radius (hab : a 0 < b 0) : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]

theorem fiveDepartureBound_sin (hm : 0 < m) : 7 / 10 < Real.sin (brk m) := by
  obtain ⟨h1, h2⟩ := brk_bounds hm
  have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2.le h1
  rw [Real.sin_pi_div_four] at h3
  have h4 : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem fiveDepartureBound_sharpFlip {t : ℝ} (ht : t = 1 ∨ t = -1) {A B : P} (hl : A 1 = B 1)
    (hAB : (a = A ∧ b = B) ∨ (a = B ∧ b = A)) (h : FiveDepartureBoundSharp m (Program.flip t A) (Program.flip t B) (Program.flip t y)) : FiveDepartureBoundSharp m a b y := by
  have hr : radius (Program.flip t A) (Program.flip t B) = radius A B := by
    unfold radius; simp only [flip_zero']
    rw [← mul_sub, abs_mul]; rcases ht with h | h <;> rw [h] <;> norm_num
  have h1 := (fiveEndlessRun_circ_flip ht _ _ _).1 h.circ
  have h2 := (fiveQuiet_rat_flip ht A B y).1 h.rat
  have h3 := h.deep
  rw [hr] at h3
  simp only [flip_one'] at h3
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, h3⟩
  · refine ⟨(fiveEndlessRun_circ_swap hl).1 h1, (fiveQuiet_rat_swap hl).1 h2, ?_⟩
    rw [← hl]; unfold radius at h3 ⊢; rwa [abs_sub_comm]

theorem fiveDepartureBound_ratBrk (hm : 0 < m) : ∃ r : ℚ, (r : ℝ) * Real.pi = brk m := by
  refine ⟨1 / 2 - 1 / (4 * m), ?_⟩
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold brk; push_cast; field_simp

/-- The height of the heir places. -/
theorem fiveDepartureBound_ratHeir (hm : 0 < m) (hab : a 0 < b 0) (h : y 1 = a 1 - radius a b * Real.sin (brk m)) : FiveSingleBlindRat a b y := by
  obtain ⟨r, hr⟩ := fiveDepartureBound_ratBrk hm
  refine ⟨r, ?_⟩
  have := (radius_pos' hab).ne'
  rw [hr]; unfold Program.unit; simp only; rw [h]; field_simp; ring

theorem fiveDepartureBound_unwarp (hab : a 0 < b 0) (hC : OnCirc a b y) (hl : y 1 < a 1) :
    (cp D a b y).2 = -Real.sin (unwarp D (Real.arcsin (-(Program.unit a b y).2))) := by
  unfold cp bend
  rw [ite_eq_left ⟨(unit_onC hab).2 hC, (unit_neg hab).2 hl⟩]
  simp [polar]

/-- A target of the chart that is below the heir places is a sharp place. -/
theorem fiveDepartureBound_sharp (hm : 0 < m) (hab : a 0 < b 0) (hC : OnCirc a b y) (hl : y 1 < a 1) (hT : Target (cp D a b y))
    (hd : (cp D a b y).2 < -Real.sin (D.alpha / 2)) : FiveDepartureBoundSharp m a b y := by
  have hR := radius_pos' hab
  have h5 : bend (warp D) (cp D a b y) = Program.unit a b y := bend_back hm _
  have hT' := (target_bend (D := D) hm hT).1
  rw [h5] at hT'
  obtain ⟨e, -, r, -, -, h6⟩ := hT'
  refine ⟨hC, ⟨r, by rw [h6]; simp [polar]⟩, ?_⟩
  by_contra hno
  have hno := not_le.1 hno
  have u2 : -(Program.unit a b y).2 = (a 1 - y 1) / radius a b := by unfold Program.unit; simp only; ring
  have h7 : -(Program.unit a b y).2 < Real.sin (brk m) := by rw [u2, div_lt_iff₀ hR]; linarith
  have h0 : 0 < -(Program.unit a b y).2 := by rw [u2]; exact div_pos (by linarith) hR
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have hpi := Real.pi_pos
  have h8 : Real.arcsin (-(Program.unit a b y).2) < brk m := by
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith, b1.le⟩]; exact h7
  have h9 : 0 < Real.arcsin (-(Program.unit a b y).2) := Real.arcsin_pos.2 h0
  rw [fiveDepartureBound_unwarp hab hC hl] at hd
  generalize Real.arcsin (-(Program.unit a b y).2) = t at h8 h9 hd
  have b2 : 0 < brk m := by linarith
  have h10 : unwarp D t ≤ D.alpha / 2 := by
    unfold unwarp
    rw [ite_eq_left h8.le, ← mul_div_assoc, div_le_iff₀ b2]; nlinarith
  have h11 : 0 < unwarp D t := (unwarp_bounds hm h9 (by linarith)).1
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a1.le h10
  linarith

/-- The height of a heir place in the chart. -/
theorem fiveDepartureBound_heirChart (hm : 0 < m) (hab : a 0 < b 0) (hC : OnCirc a b y) (hh : y 1 = a 1 - radius a b * Real.sin (brk m)) :
    (cp D a b y).2 = -Real.sin (D.alpha / 2) := by
  have hR := radius_pos' hab
  have hu : (Program.unit a b y).2 = -Real.sin (brk m) := by unfold Program.unit; simp only; rw [hh]; field_simp; ring
  obtain ⟨e, he, h⟩ := InnerPoint.eq_polar ((unit_onC hab).2 hC) hu
  unfold cp
  rw [h, FourRise.heir_plane hm D he, TwoGrid.heir_snd, alpha_num (chart_n (D := D) hm)]

end Sharp

section Frame

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- **Who goes along the circle to the height of a heir place** starts from a sharp place and sees another robot at a sharp place; in its frame. -/
theorem fiveDepartureBound_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (hO : OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))) (hh : (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨ (FiveDepartureBoundSharp m (q a) (q b) (q i) ∧ ∃ l, l ≠ i ∧ l ≠ a ∧ l ≠ b ∧ SeesOpaque q i l ∧ FiveDepartureBoundSharp m (q a) (q b) (q l)) := by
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
  unfold midRule5By at hO hh ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at hO hh ⊢
  unfold circleRule5By at hO hh ⊢
  rw [ite_eq_left (Or.inl hLo)] at hO hh ⊢
  have nr : ∀ {T : Finset P} {x : P}, q a ∈ T → q b ∈ T → Good T (q i) x → OnCirc (q a) (q b) x → x 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m) → False := fun {T x} h1 h2 h3 h4 h5 => by
    obtain ⟨r, hr⟩ := fiveDepartureBound_ratHeir hm hab h5
    refine FourRise.good_no_ratPt h1 h2 hl hab h3 (FourRise.ratPt_of hab h4 ?_ hr)
    have := mul_pos (radius_pos' hab) (lt_trans (by norm_num) (fiveDepartureBound_sin hm))
    rw [h5]; linarith
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    rw [h] at hO hh
    exact (nr ha hb (slide_good hab ha hb hz hC hlt) hO hh).elim
  | jump r =>
    rw [h] at hO hh
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
    rw [← hr] at r0 r1 r2
    exact (nr (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (dive_good hm hab ha hb hC hlt r0 r1 r2).1 hO hh).elim
  | go u =>
    rw [h] at hO hh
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
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    have hT0 : u = cp (Num q m a b) (q a) (q b) (q i) ∨ Target u := (H.act_prot hm hN0 hB h).imp id fun h => h.1
    rcases hT0 with h' | hT
    · left
      replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨-, -, -, h4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
      have e1 : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm)
      have e2 : (cv q col a b i).alpha = (Num q m a b).alpha := alpha_num hN
      have hu := fiveDepartureBound_heirChart (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm hab hO hh
      have hmem : ∀ j ∈ Bod q a b, 0 < (cv q col a b i).idx (cp (Num q m a b) (q a) (q b) (q j)) ∨ ((cv q col a b i).Arc (cp (Num q m a b) (q a) (q b) (q j)) ∧
          0 < (cv q col a b i).code (cp (Num q m a b) (q a) (q b) (q j))) → FiveDepartureBoundSharp m (q a) (q b) (q j) := fun j hj hi => by
        have c1 := (mem_bod.1 hj).2.2
        have c2 := (cp_low (D := Num q m a b) hm hab c1 (hlow j hj)).1
        refine fiveDepartureBound_sharp (D := Num q m a b) hm hab c1 (hlow j hj) ?_ ?_
        · rcases hi with hi | ⟨-, hi⟩
          · exact FiveFresh.target_idx hm c2 hi
          · exact FiveFresh.target_codes hm c2 hi
        · have := TwoGrid.below_heir (D := cv q col a b i) hm 1 (u := cp (Num q m a b) (q a) (q b) (q j)) (hi.symm.imp (fun h => h.1) id)
          rwa [TwoGrid.heir_snd, e2] at this
      rw [h4] at hu
      rcases fiveDepartureBound_told H hm hN0 hB h with h' | h' | ⟨h1, l, h2, h3, h5, h6⟩
      · left
        replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
        rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h']; exact bend_back hm _
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · rw [TwoGrid.heir_snd, show (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha from e1, hu] at h'
        right
        exact absurd h' (lt_irrefl _)
      · right
        obtain ⟨l1, l2, l3⟩ := mem_bod.1 h2
        exact ⟨hmem i hi (Or.inl h1), l, h3, l1, l2, long_sees_circ hq hC si l3 h3, hmem l h2 (Or.inr ⟨h5, h6⟩)⟩

end Frame

section Plane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The same in the plane.** -/
theorem fiveDepartureBound_heirMove (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : FiveQuietFull p a b j (step5 χ n m col τ s p j)) (hj : j ∈ fiveQuietInner a b)
    (hm : step5 χ n m col τ s p j ≠ p j) (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j))
    (hh : step5 χ n m col τ s p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)) :
    FiveDepartureBoundSharp m (p a) (p b) (p j) ∧ ∃ l ∈ fiveQuietInner a b, l ≠ j ∧ SeesOpaque p j l ∧ FiveDepartureBoundSharp m (p a) (p b) (p l) := by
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
  have dv : ∀ y, InDisc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ InDisc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_disc_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ FiveSingleBlindRat (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have sh : ∀ y, FiveDepartureBoundSharp m (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) → FiveDepartureBoundSharp m (p a) (p b) y := fun y h =>
    fiveDepartureBound_sharpFlip (hs j) (A := p a') (B := p b') (by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [lev.symm, lev])
      (by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]) h
  have hrad : radius (fl (s j) p a') (fl (s j) p b') = radius (p a) (p b) := by
    have h : radius (fl (s j) p a') (fl (s j) p b') = radius (p a') (p b') := by
      rw [k0, k0]; unfold radius; simp only [flip_zero']
      rw [← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
    rw [h]; rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    unfold radius; rw [abs_sub_comm]
  have M := fiveDepartureBound_frame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ?_) k1 ((sv k).1 k2)), low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩) (by rw [← hr, ← hx]; exact (cv _).2 hO) (by
      rw [← hr, ← hx, hrad]; simp only [flip_one']; rw [hh, a1])
  rcases M with M | ⟨M1, l, l1, l2, l3, l4, l5⟩
  · rw [← hr] at M
    exact absurd (by rw [e1, M]; exact Program.flip_flip (hs j) _) hm
  · refine ⟨sh _ M1, l, fiveQuiet_inner.2 ?_, l1, (sv l).1 l4, sh _ l5⟩
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at l2 <;> rw [h4] at l3
    · exact ⟨l3, l2⟩
    · exact ⟨l2, l3⟩

end Plane

/-! ## The invariant -/

section Invariant

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b j y w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **A place strictly between two places of the disc is strictly inside.** -/
theorem fiveDepartureBound_inside {A B : P} (hab : A 0 < B 0) (hy : InDisc A B (p y)) (hz : InDisc A B (p z)) (h : p y ≠ p z) (hw : StageInside.Between p y w z) :
    ¬ OnCirc A B (p w) := fun hC => by
  obtain ⟨t, t0, t1, e0, e1⟩ := hw
  have h1 := (inDisc_iff hab).1 hy
  have h2 := (inDisc_iff hab).1 hz
  have h3 := (onCirc_iff hab).1 hC
  rw [e0, e1] at h3
  have h4 : 0 < (p z 0 - p y 0) ^ 2 + (p z 1 - p y 1) ^ 2 := by
    by_contra hno
    have h0 : (p z 0 - p y 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p z 0 - p y 0), sq_nonneg (p z 1 - p y 1)]
    have h0' : (p z 1 - p y 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p z 0 - p y 0), sq_nonneg (p z 1 - p y 1)]
    exact h (P_ext (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h0]) (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h0']))
  have h5 := mul_pos (mul_pos t0 (sub_pos.2 t1)) h4
  have h6 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 h1)
  have h7 := mul_nonneg t0.le (sub_nonneg.2 h2)
  nlinarith

/-- **Who may go along the circle, and everybody is not on it**: a robot of the circle hides a robot outside the disc. -/
theorem fiveDepartureBound_hider {x : P} (hp : Function.Injective p) (H : Pair (-1) p a b) (nC : ¬ Circle p) (hy : y ∈ fiveQuietInner a b) (F : FiveQuietFull p a b y x) :
    ∃ w ∈ fiveQuietInner a b, ∃ z ∈ fiveQuietInner a b, w ≠ y ∧ z ≠ y ∧ w ≠ z ∧ OnCirc (p a) (p b) (p w) ∧ ¬ InDisc (p a) (p b) (p z) ∧ StageInside.Between p y w z := by
  have hab := fiveQuiet_lt H
  obtain ⟨z, hz, nz⟩ : ∃ z ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p z) := by
    by_contra hno
    push Not at hno
    refine nC (fiveFourWhole_circle H fun i ia ib => ?_)
    have := (onCirc_iff hab).1 (hno i (fiveQuiet_inner.2 ⟨ia, ib⟩))
    linarith
  have zy : z ≠ y := fun h => nz (h ▸ F.circ)
  obtain ⟨l, hl, ly, lz, hB, sl⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hy)) fun h => nz (F.all z hz zy h)
  have cl := F.all l hl ly sl
  exact ⟨l, hl, z, hz, ly, zy, lz, cl, fun hD => fiveDepartureBound_inside hab (le_of_eq F.circ) hD (fun h => zy (hp h).symm) hB cl, hB⟩

/-- **The invariant**: two level ends with all others strictly below; nobody is deeper than the distance of the ends; nobody is on the circle at the height of a heir place; and no robot
outside the disc is on the line through two sharp places that are taken. -/
structure FiveDepartureBoundInv (m : ℕ) (p : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  deep : ∀ j ∈ fiveQuietInner a b, p a 1 - p j 1 ≤ p b 0 - p a 0
  free : ∀ j ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p j) → p j 1 ≠ p a 1 - radius (p a) (p b) * Real.sin (brk m)
  two : ∀ y ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, y ≠ w → FiveDepartureBoundSharp m (p a) (p b) (p y) →
    FiveDepartureBoundSharp m (p a) (p b) (p w) → ¬ InDisc (p a) (p b) (p z) → turn (p y) (p w) (p z) ≠ 0

/-- **It holds if nobody is deeper than a third of the width.** -/
theorem fiveDepartureBound_shallow (hm : 0 < m) (H : Pair (-1) p a b) (h : ∀ j ∈ fiveQuietInner a b, 3 * (p a 1 - p j 1) ≤ p b 0 - p a 0) : FiveDepartureBoundInv m p a b := by
  have hab := fiveQuiet_lt H
  have hs := fiveDepartureBound_sin hm
  have hR := fiveDepartureBound_radius hab
  have h7 : p b 0 - p a 0 < 3 * (radius (p a) (p b) * Real.sin (brk m)) := by rw [hR]; nlinarith
  refine ⟨H, fun j hj => by linarith [h j hj], fun j hj _ e => ?_, fun y hy _ _ _ _ _ S _ _ => ?_⟩
  · linarith [h j hj]
  · linarith [h y hy, S.deep]

/-- **As long as it holds no end goes inwards.** -/
theorem FiveDepartureBoundInv.stay (I : FiveDepartureBoundInv m p a b) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : ¬ Departure p (step5 χ n m col τ s p) := fun h => by
  have H := I.pair
  have hab := fiveQuiet_lt H
  have hR := fiveDepartureBound_radius hab
  have hm : 0 < m := Fin.pos (col a)
  have key : ∀ j, j ≠ a → j ≠ b → fiveAfterBothIn (-1) p a b (p j) = 0 → p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m) → False := fun j ja jb h1 h2 => by
    refine I.free j (fiveQuiet_inner.2 ⟨ja, jb⟩) ((onCirc_iff hab).2 ?_) h2
    unfold fiveAfterBothIn at h1; linarith
  rcases fiveDepartures_who H h with h | h
  · obtain ⟨j, ja, jb, -, hh, -⟩ := fivePairRounds_heirs hp H hs h
    refine key j ja jb (fiveAfterBoth_heir H hm hh).1 ?_
    rw [hh.2, hR]; unfold fiveFarWidth; ring
  · obtain ⟨j, jb, ja, -, hh, -⟩ := fivePairRounds_heirs hp (Pair.swap H) hs (by linarith)
    refine key j ja jb ?_ ?_
    · rw [← fiveAfterBoth_swap H]; exact (fiveAfterBoth_heir (Pair.swap H) hm hh).1
    · rw [hh.2, hR, H.lev]; unfold fiveFarWidth; ring

/-- Who moves to a sharp place did it by a long move along the circle. -/
theorem fiveDepartureBound_toSharp (R : FiveQuietRound p q a b) (hy : y ∈ fiveQuietInner a b) (h : q y ≠ p y) (hC : OnCirc (p a) (p b) (q y)) (hR : FiveSingleBlindRat (p a) (p b) (q y)) :
    FiveQuietFull p a b y (q y) := by
  rcases R.kind y hy with h' | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
  · exact absurd h' h
  · exact absurd hR (M.rat hC)
  · exact absurd hC B.land.2
  · exact F

/-- **The invariant in a round in which the ends rest.** -/
theorem FiveDepartureBoundInv.rest (I : FiveDepartureBoundInv m p a b) (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (R : FiveQuietRound p q a b)
    (e : q = step5 χ n m col τ s p) : FiveDepartureBoundInv m q a b := by
  have H := I.pair
  have hp := R.inj
  have hab := fiveQuiet_lt H
  have hm : 0 < m := Fin.pos (col a)
  have third : ∀ {y w z l}, y ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → z ∈ fiveQuietInner a b → l ∈ fiveQuietInner a b → y ≠ w → y ≠ z → w ≠ z → l = y ∨ l = w ∨ l = z :=
    fun h1 h2 h3 h4 h5 h6 h7 => fiveQuiet_third R.few h1 h2 h3 h4 h5 h6 h7
  -- who moves to a sharp place starts with the other one between it and the outside robot
  have full : ∀ y ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, y ≠ w → y ≠ z → w ≠ z → q y ≠ p y → FiveDepartureBoundSharp m (p a) (p b) (q y) →
      (¬ InDisc (p a) (p b) (p z) ∧ OnCirc (p a) (p b) (p y) ∧ OnCirc (p a) (p b) (p w) ∧ StageInside.Between p y w z) ∨ (OnCirc (p a) (p b) (p z) ∧ ¬ InDisc (p a) (p b) (p w)) :=
    fun y hy w hw z hz yw yz wz h S => by
      have F := fiveDepartureBound_toSharp R hy h S.circ S.rat
      obtain ⟨w', hw', z', hz', wy', zy', wz', cw, dz, B⟩ := fiveDepartureBound_hider hp H nC hy F
      rcases third hy hw hz hw' yw yz wz with e1 | e1 | e1
      · exact absurd e1 wy'
      · rcases third hy hw hz hz' yw yz wz with e2 | e2 | e2
        · exact absurd e2 zy'
        · exact absurd (e1.trans e2.symm) wz'
        · subst e1; subst e2; exact Or.inl ⟨dz, F.circ, cw, B⟩
      · rcases third hy hw hz hz' yw yz wz with e2 | e2 | e2
        · exact absurd e2 zy'
        · subst e1; subst e2; exact Or.inr ⟨cw, dz⟩
        · exact absurd (e1.trans e2.symm) wz'
  -- one of the two sharp robots moved, the outside robot did not
  have one : ∀ y ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, y ≠ w → y ≠ z → w ≠ z → q y ≠ p y → FiveDepartureBoundSharp m (p a) (p b) (q y) →
      FiveDepartureBoundSharp m (p a) (p b) (q w) → ¬ InDisc (p a) (p b) (p z) → turn (q y) (q w) (p z) = 0 → False := fun y hy w hw z hz yw yz wz h S S' out ht => by
    rcases full y hy w hw z hz yw yz wz h S with ⟨-, cy, cw, B⟩ | ⟨h', -⟩
    swap
    · exact out (le_of_eq h')
    have e1 : q w = p w := by
      by_contra hno
      rcases full w hw y hy z hz yw.symm wz yz hno S' with ⟨-, -, -, B'⟩ | ⟨h', -⟩
      swap
      · exact out (le_of_eq h')
      obtain ⟨t, t0, t1, u0, u1⟩ := B
      obtain ⟨r, r0, r1, v0, v1⟩ := B'
      have k : 0 < 1 - (1 - t) * (1 - r) := by nlinarith
      refine yz (hp (P_ext ?_ ?_))
      · have : (1 - (1 - t) * (1 - r)) * (p y 0 - p z 0) = 0 := by linear_combination v0 + (1 - r) * u0
        rcases mul_eq_zero.1 this with h | h <;> linarith
      · have : (1 - (1 - t) * (1 - r)) * (p y 1 - p z 1) = 0 := by linear_combination v1 + (1 - r) * u1
        rcases mul_eq_zero.1 this with h | h <;> linarith
    rw [e1] at ht
    have h1 := fiveQuiet_between_turn B
    refine fiveQuiet_three S.circ cy cw h (fun h' => yw (R.inj' (h'.trans e1.symm))) (fun h' => yw (hp h')) ?_
    have := fiveQuiet_turn_trans (fun h' => wz (hp h')) ht h1
    have h2 : turn (q y) (p y) (p z) = 0 := this
    have h3 : turn (p z) (p y) (q y) = 0 := by rw [fiveQuiet_turn_neg, fiveQuiet_turn_rot, fiveQuiet_turn_rot] at h2; linarith [fiveQuiet_turn_neg (p y) (p z) (q y), fiveQuiet_turn_rot (p y) (p z) (q y), fiveQuiet_turn_rot (p z) (q y) (p y)]
    have h4 : turn (p z) (p y) (p w) = 0 := by linarith [fiveQuiet_turn_neg (p y) (p z) (p w), fiveQuiet_turn_rot (p z) (p w) (p y), fiveQuiet_turn_rot (p w) (p y) (p z), fiveQuiet_turn_neg (p y) (p w) (p z), fiveQuiet_turn_rot (p z) (p y) (p w), fiveQuiet_turn_rot (p y) (p w) (p z)]
    have h5 := fiveQuiet_turn_trans (x := q y) (y := p z) (z := p y) (w := p w) (fun h' => yz (hp h').symm) (by linarith [fiveQuiet_turn_rot (q y) (p z) (p y)]) (by linarith [fiveQuiet_turn_rot (p w) (p z) (p y)])
    linarith [fiveQuiet_turn_neg (q y) (p w) (p y), fiveQuiet_turn_rot (p w) (q y) (p y), fiveQuiet_turn_rot (q y) (p y) (p w)]
  refine ⟨R.next, fun j hj => ?_, fun j hj hC hh => ?_, fun y hy w hw z hz yw Sy Sw out ht => ?_⟩
  · rw [R.ea, R.eb]
    rcases fiveOutside_landing (col := col) (τ := τ) hχ hp R.few hs H hj with h | h
    · rw [e, h]; exact I.deep j hj
    · rw [e]; linarith [h.f3]
  · rw [R.ea, R.eb] at hC hh
    by_cases h : q j = p j
    · rw [h] at hC hh; exact I.free j hj hC hh
    · have F := fiveDepartureBound_toSharp R hj h hC (fiveDepartureBound_ratHeir hm hab hh)
      obtain ⟨w, hw, z, hz, wj, zj, wz, cw, dz, B⟩ := fiveDepartureBound_hider hp H nC hj F
      rw [e] at F h hC hh
      obtain ⟨S, l, hl, lj, -, S'⟩ := fiveDepartureBound_heirMove hp H hs F hj h hC hh
      rcases third hj hw hz hl wj.symm zj.symm wz with h1 | h1 | h1
      · exact lj h1
      · rw [h1] at S'
        exact I.two j hj w hw z hz wj.symm S S' dz (fiveQuiet_between_turn B)
      · rw [h1] at S'
        exact dz (le_of_eq S'.circ)
  · rw [R.ea, R.eb] at Sy Sw out
    have yz : y ≠ z := fun h => out (h ▸ le_of_eq Sy.circ)
    have wz : w ≠ z := fun h => out (h ▸ le_of_eq Sw.circ)
    by_cases oz : InDisc (p a) (p b) (p z)
    · -- `z` went outside: it sank from strictly inside
      have hz' : q z ≠ p z := fun h => out (h ▸ oz)
      have M : FiveQuietMove p a b z (q z) ∧ ¬ OnCirc (p a) (p b) (p z) := by
        rcases R.kind z hz with h' | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
        · exact absurd h' hz'
        · rcases M.kind with h | h
          · exact ⟨M, h.1⟩
          · exact absurd h.2.1 out
        · exact absurd B.land.1 out
        · rcases F.land with h | h
          · exact absurd (le_of_eq h) out
          · exact absurd h.2 out
      have ey : q y = p y := by
        by_contra h
        rcases full y hy w hw z hz yw yz wz h Sy with ⟨h', -⟩ | ⟨h', -⟩
        · exact h' oz
        · exact M.2 h'
      have ew : q w = p w := by
        by_contra h
        rcases full w hw y hy z hz yw.symm wz yz h Sw with ⟨h', -⟩ | ⟨h', -⟩
        · exact h' oz
        · exact M.2 h'
      rw [ey] at Sy ht
      rw [ew] at Sw ht
      have see : ∀ y ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, y ≠ w → y ≠ z → w ≠ z → OnCirc (p a) (p b) (p y) → OnCirc (p a) (p b) (p w) → SeesOpaque p z y :=
        fun y hy w hw yw yz wz cy cw => by
          by_contra hno
          obtain ⟨l, hl, lz, ly, B, -⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hz)) hno
          rcases third hy hw hz hl yw yz wz with h1 | h1 | h1
          · exact ly h1
          · rw [h1] at B
            exact fiveDepartureBound_inside hab oz (le_of_eq cy) (fun h => yz (hp h).symm) B cw
          · exact lz h1
      exact M.1.off y w yz wz yw (see y hy w hw yw yz wz Sy.circ Sw.circ) (see w hw y hy yw.symm wz yz Sw.circ Sy.circ) ht
    · have ez := fiveQuiet_stays R hz oz
      rw [ez] at ht
      by_cases ey : q y = p y
      · by_cases ew : q w = p w
        · rw [ey] at Sy ht
          rw [ew] at Sw ht
          exact I.two y hy w hw z hz yw Sy Sw oz ht
        · exact one w hw y hy z hz yw.symm wz yz ew Sw Sy oz (by rw [fiveQuiet_turn_neg, ht, neg_zero])
      · exact one y hy w hw z hz yw yz wz ey Sy Sw oz ht

variable {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r u T : ℕ}

/-- **The invariant holds in the next round**, if not all robots are on one circle. -/
theorem FiveDepartureBoundInv.next (I : FiveDepartureBoundInv m (c r) a b) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (nC : ¬ Circle (c r)) :
    FiveDepartureBoundInv m (c (r + 1)) a b := by
  have H := I.pair
  obtain ⟨s, hs, es⟩ := hr.step r
  have nd : ¬ Departure (c r) (c (r + 1)) := by rw [es]; exact I.stay (hr.inj r) hs
  have O := fiveOutside_round hχ hr few H nd
  have hm : 0 < m := Fin.pos (col a)
  have hab := fiveQuiet_lt H
  have wide : 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 → FiveDepartureBoundInv m (c (r + 1)) a b := fun hw => by
    refine fiveDepartureBound_shallow hm O.pair fun j hj => ?_
    have : c r a 1 - c (r + 1) j 1 ≤ c r b 0 - c r a 0 := by
      rcases fiveOutside_landing (col := col) (τ := σ r) hχ (hr.inj r) few hs H hj with h | h
      · rw [es, h]; exact I.deep j hj
      · rw [es]; linarith [h.f3]
    rw [O.levA]; linarith
  rcases O.left.lt_or_eq with h | h
  · have := wide_four hr H (by linarith)
    exact wide (by linarith [O.right])
  rcases O.right.lt_or_eq with h' | h'
  · have := wide_four hr (fiveSettledRun_right H) (by linarith)
    exact wide (by linarith)
  exact I.rest hχ hs nC ⟨H, O.pair, few, hr.inj r, hr.inj (r + 1), P_ext h O.levA, P_ext h'.symm O.levB, fun j hj => by rw [es]; exact fiveQuiet_kind hχ (hr.inj r) H few hs hj⟩ es

/-- **From the invariant on there is no Departure before the full semicircle.** -/
theorem FiveDepartureBoundInv.run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (I : FiveDepartureBoundInv m (c u) a b)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)) := by
  have key : ∀ r, u ≤ r → r ≤ T → FiveDepartureBoundInv m (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => I
    | succ r h ih => exact fun h' => (ih (by omega)).next hχ hr few (nC r h (by omega))
  intro r h h'
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es]; exact (key r h h'.le).stay (hr.inj r) hs

end Invariant

/-! ## Single moves while one robot is alone on top -/

section Moves

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b e f i j y w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- What is said about a move to `x` of a robot between the two level robots `a`, `b`. -/
structure FiveDepartureBoundLand (o : ℝ) (p : Config n) (j a b : Fin n) (x : P) : Prop where
  ja : a ≠ j
  jb : b ≠ j
  lev : p a 1 = p b 1
  left : o * p b 0 < o * p j 0
  right : o * p j 0 < o * p a 0
  up : p j 1 ≤ p a 1
  top : p j 1 < p a 1 → ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p a 1
  low : x 1 < p a 1
  xl : o * p b 0 < o * x 0
  xr : o * x 0 < o * p a 0
  drop : 3 * (p a 1 - x 1) ≤ 2 * (o * p a 0 - o * p b 0)

/-- A point below the level of `A`, `B` on the circle over them. -/
theorem fiveDepartureBound_onArc {A B x : P} (hab : A 0 < B 0) (h : (x 1 - A 1) ^ 2 = (x 0 - A 0) * (B 0 - x 0)) (hl : x 1 < A 1) :
    A 0 < x 0 ∧ x 0 < B 0 ∧ 3 * (A 1 - x 1) ≤ 2 * (B 0 - A 0) := by
  have h1 : 0 < (x 0 - A 0) * (B 0 - x 0) := by rw [← h]; exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (by linarith : x 1 - A 1 ≠ 0)).symm
  have h2 : A 0 < x 0 ∧ x 0 < B 0 := by
    rcases (mul_pos_iff.1 h1) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd hab (by linarith)
  refine ⟨h2.1, h2.2, ?_⟩
  nlinarith [sq_nonneg (x 0 - A 0 - (B 0 - x 0))]

/-- A short move of a robot in the disc over `A`, `B`. -/
theorem fiveDepartureBound_near {A B z x : P} (za : A 0 < z 0) (zb : z 0 < B 0) (hD : (z 1 - A 1) ^ 2 ≤ (z 0 - A 0) * (B 0 - z 0))
    (h1 : |x 0 - z 0| < |A 0 - z 0| / 3) (h2 : |x 0 - z 0| < |B 0 - z 0| / 3) (h3 : z 1 - x 1 < |A 0 - z 0| / 3) (h4 : z 1 - x 1 < |B 0 - z 0| / 3) :
    A 0 < x 0 ∧ x 0 < B 0 ∧ 3 * (A 1 - x 1) ≤ 2 * (B 0 - A 0) := by
  rw [abs_of_neg (by linarith : A 0 - z 0 < 0)] at h1 h3
  rw [abs_of_pos (by linarith : 0 < B 0 - z 0)] at h2 h4
  have k1 := abs_lt.1 h1
  have k2 := abs_lt.1 h2
  have k3 : 2 * (A 1 - z 1) ≤ B 0 - A 0 := by nlinarith [sq_nonneg (z 0 - A 0 - (B 0 - z 0))]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Where a robot goes that has a robot on each side and one above it**, in its frame, for every choice.  `FiveBills.fiveBills_frame` with one conclusion for all kinds of a move. -/
theorem fiveDepartureBound_landFrame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hL : ∃ r, q r 0 < q i 0) (hR : ∃ r, q i 0 < q r 0) (hT : ∃ r, q i 1 < q r 1) :
    rule5By χ (q i) (globalView col q i) = q i ∨ ∃ a b, FiveDepartureBoundLand (-1) q i a b (rule5By χ (q i) (globalView col q i)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  obtain ⟨y', hy', hy0'⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0 := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  obtain ⟨z, hz, hz1⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 1 < y 1 := by
    obtain ⟨r, hr⟩ := hT
    obtain ⟨y, hy, t, t0, -, -, e0⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  have hTm : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | ⟨h, -⟩ <;> linarith
    · rcases h y' hy' with h | ⟨h, -⟩ <;> linarith
  have D := fiveBills_frame (col := col) (i := i) (χ := χ) hq hm hχ hL hR hT
  have U := fiveAfterBoth_rule (col := col) (i := i) (χ := χ) hq hm hχ hTm hL
  by_cases hstay : rule5By χ (q i) (globalView col q i) = q i
  · exact Or.inl hstay
  replace D := D.resolve_left hstay
  obtain ⟨r, hr, U⟩ := U.resolve_left hstay
  right
  have x1 : ∀ a, q i 1 ≤ q a 1 → (∀ k, k ≠ i → SeesOpaque q i k → q k 1 ≤ q a 1) → rule5By χ (q i) (globalView col q i) 1 < q a 1 := fun a hle htop => by
    rcases hr with rfl | ⟨h1, h2⟩
    · exact U.trans_le hle
    · exact U.trans_le (htop r h1 h2)
  obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
  have xa := (ha y hy).trans_lt hy0
  have xb := hy0'.trans_le (hb y' hy')
  obtain ⟨a, a1, a2, ea⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, eb⟩ := mem_vis.1 hbS
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  rw [← ea] at haS xa
  rw [← eb] at hbS xb
  have hab := xa.trans xb
  have nab : ∀ r, q r 0 ≠ q i 0 → 0 < |q r 0 - q i 0| := fun r h => abs_pos.2 (sub_ne_zero.2 h)
  have eR : rule5By χ (q i) (globalView col q i) = midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) := by
    unfold rule5By; rw [ite_eq_right hTm, ← ea, ← eb]
  have c1 : q a 1 = q b 1 := by
    by_contra h
    refine hstay ?_
    rw [eR]; unfold midRule5By
    rw [ite_eq_left (fun h' => h h'.1)]
    exact ite_eq_right fun h => by have := h.2 z hz; linarith
  have c1' : ¬ ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0) := not_not.2 ⟨c1, hab⟩
  by_cases c3 : q i 1 = q a 1
  · have eS : rule5By χ (q i) (globalView col q i) = sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) := by
      rw [eR]; unfold midRule5By; rw [ite_eq_right c1', ite_eq_left c3]
    obtain ⟨k1, -, k3⟩ := fiveSingleBlind_sink (a := q a) (b := q b) (z := q i) hχ hc hown
    have k4 := (sink_low (a := q a) (b := q b) hχ hc hown).2
    have k5 : ∀ r, q r 0 ≠ q i 0 → horiz (q i) ((globalView col q i).image Prod.fst) ≤ |q r 0 - q i 0| := fun r hr => FiveLifts.horiz_all (col := col) hq r hr
    have k6 := min_le_right (near (q i) ((globalView col q i).image Prod.fst)) (horiz (q i) ((globalView col q i).image Prod.fst))
    rw [← eS] at k1 k3 k4
    have ka := k5 a xa.ne
    have kb := k5 b xb.ne'
    obtain ⟨g1, g2, g3⟩ := fiveDepartureBound_near (A := q a) (B := q b) (z := q i) (x := rule5By χ (q i) (globalView col q i)) xa xb
      (by rw [c3, sub_self]; nlinarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨a, b, a1, b1, c1, by linarith, by linarith, c3.le, fun h => absurd c3 h.ne, by linarith, by linarith, by linarith, by linarith⟩
  have c4 : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := fun h => by
    refine hstay ?_
    rw [eR]; unfold midRule5By; rw [ite_eq_right c1', ite_eq_right c3, ite_eq_left h]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  have htop : ∀ k, k ≠ i → SeesOpaque q i k → q k 1 ≤ q a 1 := fun k k1 k2 => by
    by_contra h
    have h := not_le.1 h
    refine c6 ⟨q k, mem_vis.2 ⟨k, k1, k2, rfl⟩, fun h' => ?_, fun h' => ?_, h.le⟩
    · rw [h'] at h; exact lt_irrefl _ h
    · rw [h', c1] at h; exact lt_irrefl _ h
  obtain ⟨a', b', a1', b1', a2', b2', lev', xa', xb', D⟩ := D
  cases D with
  | circ d1 d2 d3 =>
    obtain ⟨g1, g2, g3⟩ := fiveDepartureBound_onArc (xa'.trans xb') d3 (x1 a' d1.le d2)
    exact ⟨a', b', a1', b1', lev', by linarith, by linarith, d1.le, fun _ => d2, x1 a' d1.le d2, by linarith, by linarith, by linarith⟩
  | inner d1 d2 d3 d4 d5 =>
    obtain ⟨g1, g2, g3⟩ := fiveDepartureBound_near xa' xb' d3 (d4 _ xa'.ne) (d4 _ xb'.ne') (d5 _ xa'.ne) (d5 _ xb'.ne')
    exact ⟨a', b', a1', b1', lev', by linarith, by linarith, d1.le, fun _ => d2, x1 a' d1.le d2, by linarith, by linarith, by linarith⟩
  | level d1 d4 d5 =>
    have hD : (q i 1 - q a 1) ^ 2 ≤ (q i 0 - q a 0) * (q b 0 - q i 0) := by
      by_contra h
      have h1 : ¬ InDisc (q a) (q b) (q i) := fun h' => h ((inDisc_iff hab).1 h')
      have h2 : ¬ OnCirc (q a) (q b) (q i) := fun h' => h ((onCirc_iff hab).1 h').le
      refine hstay ?_
      rw [eR]; unfold midRule5By
      rw [ite_eq_right c1', ite_eq_right c3, ite_eq_right (not_or.2 ⟨c4, c6⟩), ite_eq_right h2]
      unfold looseRule5By; rw [ite_eq_left h1]
    obtain ⟨g1, g2, g3⟩ := fiveDepartureBound_near xa xb hD (d4 _ xa.ne) (d4 _ xb.ne') (d5 _ xa.ne) (d5 _ xb.ne')
    exact ⟨a, b, a1, b1, c1, by linarith, by linarith, hlt.le, fun _ => htop, x1 a hlt.le htop, by linarith, by linarith, by linarith⟩

theorem FiveDepartureBoundLand.swap {x : P} (L : FiveDepartureBoundLand o p j a b x) : FiveDepartureBoundLand (-o) p j b a x where
  ja := L.jb
  jb := L.ja
  lev := L.lev.symm
  left := by linarith [L.right]
  right := by linarith [L.left]
  up := by rw [← L.lev]; exact L.up
  top := by rw [← L.lev]; exact L.top
  low := by rw [← L.lev]; exact L.low
  xl := by linarith [L.xr]
  xr := by linarith [L.xl]
  drop := by rw [← L.lev]; linarith [L.drop]

/-- **Where a robot goes that is no end, if somebody is higher**, for every choice: it stays, or it lands below two level robots `a`, `b`, one on each side of it, that hide everybody
higher (if it is below them). -/
theorem fiveDepartureBound_land (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0)
    (hT : ∃ r, p j 1 < p r 1) : step5 χ n m col τ s p j = p j ∨ ∃ a b, FiveDepartureBoundLand o p j a b (step5 χ n m col τ s p j) := by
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
  have K := fiveDepartureBound_landFrame (col := col) (i := j) (χ := χ) hq (Fin.pos (col j)) hχ
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by obtain ⟨r, hr⟩ := hT; exact ⟨r, by rw [k1, k1]; exact hr⟩)
  generalize rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = y at K e1
  have x0 : step5 χ n m col τ s p j 0 = s j * y 0 := by rw [e1, flip_zero']
  have x1 : step5 χ n m col τ s p j 1 = y 1 := by rw [e1, flip_one']
  rcases K with K | ⟨a, b, L⟩
  · left; rw [e1, K]; exact kk
  right
  generalize step5 χ n m col τ s p j = x at x0 x1 ⊢
  have L' : FiveDepartureBoundLand (-s j) p j a b x := by
    have l1 := L.lev; have l2 := L.left; have l3 := L.right; have l4 := L.up; have l5 := L.low; have l6 := L.xl; have l7 := L.xr; have l8 := L.drop
    have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
    have y0 : y 0 = s j * x 0 := by rw [x0, ← mul_assoc, ss, one_mul]
    simp only [k0, k1] at l1 l2 l3 l4 l5 l6 l7 l8
    rw [y0] at l6 l7
    refine ⟨L.ja, L.jb, l1, by linarith, by linarith, l4, fun h k hk hv => ?_, by rw [x1]; exact l5, by linarith, by linarith, by rw [x1]; linarith⟩
    have := L.top (by rw [k1, k1]; exact h) k hk ((vs k).2 hv)
    rwa [k1, k1] at this
  have : o = -s j ∨ o = - -s j := by rcases ho with h | h <;> rcases hs j with h' | h' <;> rw [h, h'] <;> norm_num
  rcases this with h | h
  · rw [h]; exact ⟨a, b, L'⟩
  · rw [h]; exact ⟨b, a, L'.swap⟩

/-- **An end alone on top rests.** -/
theorem fiveDepartureBound_top (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (hf : Outer o p f) (low : ∀ j, j ≠ f → p j 1 < p f 1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p f = p f := by
  by_cases hσ : f ∈ τ
  swap
  · exact ite_eq_right hσ
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho hf hs hσ
  have hq := fl_inj (hs f) hp
  have k1 : ∀ k, fl (s f) p k 1 = p k 1 := fun k => flip_one' _ _
  have hl : ∀ y ∈ (globalView col (fl (s f) p) f).image Prod.fst, y 1 < fl (s f) p f 1 := fun y hy => by
    obtain ⟨k, h1, -, rfl⟩ := mem_vis.1 hy
    rw [k1, k1]; exact low k h1
  obtain ⟨j, hj⟩ : ∃ j, j ≠ f := by
    obtain ⟨i, j, h⟩ := hb
    by_cases hi : i = f
    · exact ⟨j, fun h' => by rw [hi, h'] at h; exact lt_irrefl _ h⟩
    · exact ⟨i, hi⟩
  have hS : ((globalView col (fl (s f) p) f).image Prod.fst).Nonempty := by
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq hj
    exact ⟨y, hy⟩
  have lr := hl _ (left_mem hS).1
  have rr := hl _ (right_mem hS).1
  have key : endRule5 (fl (s f) p f) (globalView col (fl (s f) p) f) ((globalView col (fl (s f) p) f).image Prod.fst) = fl (s f) p f := by
    unfold endRule5
    rcases hv with ⟨-, hT⟩ | ⟨-, hT, hT'⟩
    · rw [ite_eq_left ⟨fun y hy => ((hT y hy).resolve_right fun h => absurd h.2 (not_le.2 (hl y hy))).ne', fun y hy => (hl y hy).le⟩, ite_eq_left hT, ite_eq_right fun h => rr.ne h.1.symm]
      exact ite_eq_right fun h => rr.ne h.1.symm
    · rw [ite_eq_left ⟨fun y hy => ((hT y hy).resolve_right fun h => absurd h.2 (not_le.2 (hl y hy))).ne, fun y hy => (hl y hy).le⟩, ite_eq_right hT', ite_eq_right fun h => lr.ne h.1]
      exact ite_eq_right fun h => lr.ne h.1
  rw [e1, key]; exact Program.flip_flip (hs f) _

/-- **How far an end climbs**, in its frame, if somebody is higher: to the highest level in sight, and out by the number of places in sight (its own one included) times their width and
height. -/
theorem fiveDepartureBound_climbFrame (hq : Function.Injective q) (hov : ∃ j, q e 1 < q j 1)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst))) {x : P}
    (hx : x = endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) :
    (∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ x 1) ∧ q e 1 < x 1 ∧ (∃ y ∈ (globalView col q e).image Prod.fst, x 1 = y 1) ∧
      ∀ y ∈ insert (q e) ((globalView col q e).image Prod.fst), ∀ y' ∈ insert (q e) ((globalView col q e).image Prod.fst), ∀ N : ℕ, N ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card →
        o * q e 0 + N * ((o * q e 0 - o * y 0) + (x 1 - y' 1)) ≤ o * x 0 := by
  obtain ⟨j, hj⟩ := hov
  obtain ⟨y0, hy0, t, t0, -, -, e1⟩ := ray_vis (col := col) hq (i := e) (r := j) fun h => by rw [h] at hj; exact lt_irrefl _ hj
  have hy1 : q e 1 < y0 1 := by have := mul_pos t0 (sub_pos.2 hj); linarith
  have hc : ¬ ((∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧ ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1) := fun h => by linarith [h.2 y0 hy0]
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hh : x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1 := by
    rw [hx]; unfold endRule5; rw [ite_eq_right hc]; split_ifs <;> rfl
  have hle : ∀ y ∈ insert (q e) ((globalView col q e).image Prod.fst), y 1 ≤ x 1 := fun y hy => by
    rw [hh]; exact Distinct.le_highOf hy fun y : P => y 1
  have hup : q e 1 < x 1 := hy1.trans_le (hle _ (Finset.mem_insert_of_mem hy0))
  refine ⟨fun y hy => hle y (Finset.mem_insert_of_mem hy), hup, ?_, fun y hy y' hy' N hN => ?_⟩
  · obtain ⟨y, hy, h⟩ := highOf_mem ⟨_, hz⟩ fun y : P => y 1
    rcases Finset.mem_insert.1 hy with h' | h'
    · rw [hh, ← h, h'] at hup; exact absurd hup (lt_irrefl _)
    · exact ⟨y, h', by rw [hh]; exact h.symm⟩
  have l1 := Distinct.lowOf_le hz fun y : P => y 0
  have l2 := Distinct.le_highOf hz fun y : P => y 0
  have l3 := Distinct.lowOf_le hy fun y : P => y 0
  have l4 := Distinct.le_highOf hy fun y : P => y 0
  have l5 := Distinct.lowOf_le hy' fun y : P => y 1
  simp only at l1 l2 l3 l4 l5
  have h0 : 0 ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    unfold span; rw [← hh]; linarith [hle y' hy']
  have hsp : (o * q e 0 - o * y 0) + (x 1 - y' 1) ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    unfold span; rw [← hh]; rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hbig : (N : ℝ) * ((o * q e 0 - o * y 0) + (x 1 - y' 1)) ≤ ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) :=
    (mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) h0)
  unfold endRule5 at hx
  rw [ite_eq_right hc] at hx
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, -, hT⟩
  · rw [ite_eq_left hT] at hx
    have : x 0 = lowOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) -
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by rw [hx]; rfl
    linarith
  · rw [ite_eq_right hT] at hx
    have : x 0 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) +
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by rw [hx]; rfl
    linarith

/-- What is said about the climb to `x` of the end `e` of the side `o`. -/
structure FiveDepartureBoundClimb (o : ℝ) (p : Config n) (e : Fin n) (x : P) : Prop where
  high : ∀ j, j ≠ e → SeesOpaque p e j → p j 1 ≤ x 1
  up : p e 1 < x 1
  who : ∃ j, j ≠ e ∧ SeesOpaque p e j ∧ x 1 = p j 1
  one : ∀ j l, j = e ∨ SeesOpaque p e j → l = e ∨ SeesOpaque p e l → o * p e 0 + 2 * ((o * p e 0 - o * p j 0) + (x 1 - p l 1)) ≤ o * x 0
  two : ∀ i k, i ≠ k → i ≠ e → k ≠ e → SeesOpaque p e i → SeesOpaque p e k → ∀ j l, j = e ∨ SeesOpaque p e j → l = e ∨ SeesOpaque p e l →
    o * p e 0 + 3 * ((o * p e 0 - o * p j 0) + (x 1 - p l 1)) ≤ o * x 0

/-- **An active end below somebody climbs.** -/
theorem fiveDepartureBound_climb (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : e ∈ τ) (hov : ∃ j, p e 1 < p j 1) :
    FiveDepartureBoundClimb o p e (step5 χ n m col τ s p e) := by
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have k0 : ∀ k, fl (s e) p k 0 = s e * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s e) p k 1 = p k 1 := fun k => flip_one' _ _
  have vs : ∀ k, SeesOpaque (fl (s e) p) e k ↔ SeesOpaque p e k := fun k => sees_flip (hs e) p e k
  obtain ⟨g1, g2, g3, g4⟩ := fiveDepartureBound_climbFrame (col := col) hq (by obtain ⟨j, hj⟩ := hov; exact ⟨j, by rw [k1, k1]; exact hj⟩) hv rfl
  generalize endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) = y at e1 g1 g2 g3 g4
  have x0 : o * s e * y 0 = o * step5 χ n m col τ s p e 0 := by rw [e1, flip_zero', ← mul_assoc]
  have x1 : step5 χ n m col τ s p e 1 = y 1 := by rw [e1, flip_one']
  generalize step5 χ n m col τ s p e = x at x0 x1 ⊢
  have mem : ∀ j, j ≠ e → SeesOpaque p e j → fl (s e) p j ∈ (globalView col (fl (s e) p) e).image Prod.fst := fun j h1 h2 => mem_vis.2 ⟨j, h1, (vs j).2 h2, rfl⟩
  have me := Finset.mem_insert_self (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)
  have mem' : ∀ j, j = e ∨ SeesOpaque p e j → fl (s e) p j ∈ insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := fun j hj => by
    by_cases h : j = e
    · rw [h]; exact me
    · exact Finset.mem_insert_of_mem (mem j h (hj.resolve_left h))
  have bd : ∀ j l, j = e ∨ SeesOpaque p e j → l = e ∨ SeesOpaque p e l → ∀ N : ℕ, N ≤ (insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)).card →
      o * p e 0 + N * ((o * p e 0 - o * p j 0) + (x 1 - p l 1)) ≤ o * x 0 := fun j l hj hl N hN => by
    have := g4 _ (mem' j hj) _ (mem' l hl) N hN
    rwa [k0, k0, k1, e2, e2, x0, ← x1] at this
  refine ⟨fun j h1 h2 => by have := g1 _ (mem j h1 h2); rwa [k1, ← x1] at this, by rwa [k1, ← x1] at g2, ?_, fun j l hj hl => ?_, fun i k ik ie ke si sk j l hj hl => ?_⟩
  · obtain ⟨y', hy, h⟩ := g3
    obtain ⟨j, h1, h2, rfl⟩ := mem_vis.1 hy
    exact ⟨j, h1, (vs j).1 h2, by rw [x1, h, k1]⟩
  · obtain ⟨y', hy, h⟩ := g3
    obtain ⟨j', h1, h2, rfl⟩ := mem_vis.1 hy
    have : 1 < (insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)).card :=
      Finset.one_lt_card.2 ⟨_, me, _, Finset.mem_insert_of_mem hy, fun h => h1 (hq h).symm⟩
    exact_mod_cast bd j l hj hl 2 this
  · have : 2 < (insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)).card :=
      Finset.two_lt_card.2 ⟨_, me, _, mem' i (Or.inr si), _, mem' k (Or.inr sk), fun h => ie (hq h).symm, fun h => ke (hq h).symm, fun h => ik (hq h)⟩
    exact_mod_cast bd j l hj hl 3 this

end Moves

/-! ## The rounds in which one robot is alone on top: five robots -/

section Phase

variable {m : ℕ} {col : Fin 5 → Fin m} {o : ℝ} {p : Config 5} {f u j y z ρ : Fin 5} {χ : Choice} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {k r t w T : ℕ}

theorem fiveDepartureBound_six {a b c d e f : Fin 5} (h1 : b ≠ a) (h2 : c ≠ a) (h3 : c ≠ b) (h4 : d ≠ a) (h5 : d ≠ b) (h6 : d ≠ c) (h7 : e ≠ a) (h8 : e ≠ b) (h9 : e ≠ c) (h10 : e ≠ d)
    (h11 : f ≠ a) (h12 : f ≠ b) (h13 : f ≠ c) (h14 : f ≠ d) (h15 : f ≠ e) : False := by
  have : ({f, e, d, c, b, a} : Finset (Fin 5)).card = 6 := by simp [*]
  have h := Finset.card_le_univ ({f, e, d, c, b, a} : Finset (Fin 5))
  rw [this, Fintype.card_fin] at h
  omega

/-- `f` is the end of the side `-o` and alone on top, `u` is the end of the side `o`. -/
structure FiveDepartureBoundState (o : ℝ) (p : Config 5) (f u : Fin 5) : Prop where
  ho : o = 1 ∨ o = -1
  out : Outer (-o) p f
  fin : Outer o p u
  low : ∀ j, j ≠ f → p j 1 < p f 1
  ne : u ≠ f

theorem FiveDepartureBoundState.pos (S : FiveDepartureBoundState o p f u) (jf : j ≠ f) : o * p f 0 < o * p j 0 := by
  rcases S.out j jf with h | ⟨-, h⟩
  · linarith
  · exact absurd h (not_lt.2 (S.low j jf).le)

theorem FiveDepartureBoundState.broad (S : FiveDepartureBoundState o p f u) : Broad p := by
  have := S.pos S.ne
  rcases S.ho with h | h <;> rw [h] at this
  · exact ⟨f, u, by linarith⟩
  · exact ⟨u, f, by linarith⟩

/-- **One round.** -/
structure FiveDepartureBoundStep (o : ℝ) (p q : Config 5) (f u : Fin 5) : Prop where
  quiet : ¬ Departure p q
  rest : q f = p f
  out : Outer (-o) q f
  fin : Outer o q u
  mid : ∀ j, j ≠ f → j ≠ u → q j = p j ∨ ∃ a b, a ≠ f ∧ b ≠ f ∧ FiveDepartureBoundLand o p j a b (q j)
  climb : q u = p u ∨ FiveDepartureBoundClimb o p u (q u)

theorem fiveDepartureBound_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : FiveDepartureBoundState o (c k) f u) : FiveDepartureBoundStep o (c k) (c (k + 1)) f u := by
  have hb := S.broad
  have hd := fiveNextPair_quiet hχ hr hb S.ho S.out S.low
  have R := run_rounds hχ hr k
  obtain ⟨s, hs, es⟩ := hr.step k
  have ho' := fiveInside_neg S.ho
  refine ⟨hd, by rw [es]; exact fiveDepartureBound_top (hr.inj k) hb ho' S.out S.low hs, R.outer hb hd ho' S.out, R.outer hb hd S.ho S.fin, fun j jf ju => ?_, ?_⟩
  · obtain ⟨n1, n2⟩ := (kinds S.ho S.fin ju).resolve_left fun h => jf (outer_unique h S.out)
    rw [es]
    rcases fiveInside_step (m := m) (col := col) hχ (hr.inj k) (τ := σ k) hs n1 n2 ⟨f, S.low j jf⟩ with h | ⟨hL, hR, -⟩
    · exact Or.inl h
    refine (fiveDepartureBound_land hχ (hr.inj k) hs S.ho hL hR ⟨f, S.low j jf⟩).imp id ?_
    rintro ⟨a, b, L⟩
    have ne : a ≠ b := fun h => by have := L.left.trans L.right; rw [h] at this; exact lt_irrefl _ this
    refine ⟨a, b, fun h => ?_, fun h => ?_, L⟩
    · have := S.low b fun h' => ne (h.trans h'.symm)
      rw [← L.lev, h] at this; exact lt_irrefl _ this
    · have := S.low a fun h' => ne (h'.trans h.symm)
      rw [L.lev, h] at this; exact lt_irrefl _ this
  · by_cases hσ : u ∈ σ k
    · right; rw [es]; exact fiveDepartureBound_climb (hr.inj k) hb S.ho S.fin hs hσ ⟨f, S.low u S.ne⟩
    · exact Or.inl (R.idle u hσ)

theorem FiveDepartureBoundStep.next {q : Config 5} (K : FiveDepartureBoundStep o p q f u) (S : FiveDepartureBoundState o p f u) :
    (∀ j, j ≠ f → j ≠ u → q j 1 < q f 1) ∧ q u 1 ≤ q f 1 ∧ o * p u 0 ≤ o * q u 0 ∧ p u 1 ≤ q u 1 := by
  rw [K.rest]
  refine ⟨fun j jf ju => ?_, ?_⟩
  · rcases K.mid j jf ju with h | ⟨a, b, af, -, L⟩
    · rw [h]; exact S.low j jf
    · exact L.low.trans (S.low a af)
  · rcases K.climb with h | C
    · rw [h]; exact ⟨(S.low u S.ne).le, le_rfl, le_rfl⟩
    · obtain ⟨j, -, -, h⟩ := C.who
      have h1 : p j 1 ≤ p f 1 := by
        by_cases jf : j = f
        · rw [jf]
        · exact (S.low j jf).le
      have := C.one u u (Or.inl rfl) (Or.inl rfl)
      exact ⟨by rw [h]; exact h1, by linarith [C.up], C.up.le⟩

/-- **All rounds until `u` comes to the level of `f`**, in round `w`. -/
structure FiveDepartureBoundPhase (o : ℝ) (c : ℕ → Config 5) (f u : Fin 5) (r w : ℕ) : Prop where
  le : r ≤ w
  state : ∀ k, r ≤ k → k ≤ w → FiveDepartureBoundState o (c k) f u
  step : ∀ k, r ≤ k → k ≤ w → FiveDepartureBoundStep o (c k) (c (k + 1)) f u
  pair : Pair o (c (w + 1)) u f

theorem fiveDepartureBound_phase (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : FiveDepartureBoundState o (c r) f u) (hv : ∃ v, r ≤ v ∧ c v u 1 = c v f 1) :
    ∃ w, FiveDepartureBoundPhase o c f u r w := by
  obtain ⟨h1, h2⟩ := Nat.find_spec hv
  have hmin : ∀ k, r ≤ k → k < Nat.find hv → c k u 1 ≠ c k f 1 := fun k a b h => Nat.find_min hv b ⟨a, h⟩
  generalize Nat.find hv = v at h1 h2 hmin
  have st : ∀ k, r ≤ k → k < v → FiveDepartureBoundState o (c k) f u := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => S
    | succ k h ih =>
      intro h'
      have S' := ih (by omega)
      have K := fiveDepartureBound_step hχ hr S'
      obtain ⟨n1, n2, -, -⟩ := K.next S'
      refine ⟨S.ho, K.out, K.fin, fun j jf => ?_, S.ne⟩
      by_cases ju : j = u
      · rw [ju]; exact lt_of_le_of_ne n2 (hmin (k + 1) (by omega) h')
      · exact n1 j jf ju
  have hne : v ≠ r := fun h => by rw [h] at h2; exact absurd h2 (S.low u S.ne).ne
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have hw : r ≤ w := by omega
  have Sw := st w hw (by omega)
  have K := fiveDepartureBound_step hχ hr Sw
  have hpos : o * c (w + 1) f 0 < o * c (w + 1) u 0 := by rw [K.rest]; exact (Sw.pos S.ne).trans_le (K.next Sw).2.2.1
  exact ⟨w, hw, fun k a b => st k a (by omega), fun k a b => fiveDepartureBound_step hχ hr (st k a (by omega)),
    ⟨S.ho, K.fin, K.out, hpos, h2.symm, fun j ju jf => by rw [h2]; exact (K.next Sw).1 j jf ju⟩⟩

namespace FiveDepartureBoundPhase

variable (F : FiveDepartureBoundPhase o c f u r w)
include F

theorem ends : ∀ k, r ≤ k → k ≤ w + 1 → c k f = c r f ∧ o * c r u 0 ≤ o * c k u 0 ∧ c r u 1 ≤ c k u 1 := fun k h => by
  induction k, h using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, le_rfl, le_rfl⟩
  | succ k h ih =>
    intro h'
    obtain ⟨a, b, d⟩ := ih (by omega)
    obtain ⟨-, -, e1, e2⟩ := (F.step k h (by omega)).next (F.state k h (by omega))
    exact ⟨(F.step k h (by omega)).rest.trans a, b.trans e1, d.trans e2⟩

theorem out : ∀ k, r ≤ k → k ≤ w → o * c k u 0 ≤ o * c w u 0 ∧ c k u 1 ≤ c w u 1 := fun k h h' => by
  have key : ∀ i, k + i ≤ w → o * c k u 0 ≤ o * c (k + i) u 0 ∧ c k u 1 ≤ c (k + i) u 1 := fun i => by
    induction i with
    | zero => exact fun _ => ⟨le_rfl, le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨-, -, i3, i4⟩ := (F.step (k + i) (by omega) (by omega)).next (F.state (k + i) (by omega) (by omega))
      exact ⟨i1.trans i3, i2.trans i4⟩
  have := key (w - k) (by omega)
  rwa [show k + (w - k) = w by omega] at this

/-- **The last climb** sees `f` and one more robot: it goes out by three times the width and the height of what is seen. -/
theorem last (hr : Run (step5 χ) col σ c) : SeesOpaque (c w) u f ∧ ∀ l, l = u ∨ SeesOpaque (c w) u l →
    4 * (o * c w u 0 - o * c w f 0) + 3 * (c w f 1 - c w l 1) ≤ o * c (w + 1) u 0 - o * c (w + 1) f 0 := by
  have S := F.state w F.le le_rfl
  have K := F.step w F.le le_rfl
  have hx : c (w + 1) u 1 = c w f 1 := by rw [← F.pair.lev, K.rest]
  have C := K.climb.resolve_left fun h => by rw [h] at hx; exact absurd hx (S.low u S.ne).ne
  have sf : SeesOpaque (c w) u f := by
    obtain ⟨j, -, h2, h3⟩ := C.who
    by_cases jf : j = f
    · rwa [jf] at h2
    · exact absurd (h3.symm.trans hx) (S.low j jf).ne
  refine ⟨sf, fun l hl => ?_⟩
  -- one more robot in sight
  obtain ⟨j, jf, ju⟩ : ∃ j : Fin 5, j ≠ f ∧ j ≠ u := by
    by_contra h
    push Not at h
    have h' := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ {f, u} from fun j _ => by
      by_cases k : j = f
      · simp [k]
      · simp [h j k])
    have := h'.trans (Finset.card_le_two)
    simp at this
  obtain ⟨g, gu, gf, sg⟩ : ∃ g, g ≠ u ∧ g ≠ f ∧ SeesOpaque (c w) u g := by
    by_cases sj : SeesOpaque (c w) u j
    · exact ⟨j, ju, jf, sj⟩
    obtain ⟨g, g1, g2, ⟨t, t0, t1, e0, -⟩, g4⟩ := StageInside.nearest (hr.inj w) sj
    refine ⟨g, g1, fun h => ?_, g4⟩
    rw [h] at e0
    have h1 := S.pos jf
    have h2 := S.pos S.ne
    have : o * c w f 0 - o * c w u 0 = t * (o * c w j 0 - o * c w u 0) := by linear_combination o * e0
    nlinarith
  have := C.two g f gf gu S.ne.symm sg sf f l (Or.inr sf) hl
  rw [hx] at this
  rw [K.rest]; linarith

/-- **Nobody but `u` moves** until `u` climbs for the first time, if no landing is possible at the start. -/
theorem still (fix : ∀ y a b x, y ≠ u → y ≠ f → a ≠ f → b ≠ f → FiveDepartureBoundLand o (c r) y a b x → False) :
    ∃ t, r ≤ t ∧ t ≤ w ∧ c t = c r ∧ (∀ j, j ≠ u → c (t + 1) j = c r j) ∧ FiveDepartureBoundClimb o (c r) u (c (t + 1) u) := by
  have hex : ∃ t, r ≤ t ∧ c (t + 1) u ≠ c t u := ⟨w, F.le, fun h => by
    have S := F.state w F.le le_rfl
    have K := F.step w F.le le_rfl
    have hx : c (w + 1) u 1 = c w f 1 := by rw [← F.pair.lev, K.rest]
    rw [h] at hx; exact absurd hx (S.low u S.ne).ne⟩
  have hle : Nat.find hex ≤ w := Nat.find_min' hex ⟨F.le, fun h => by
    have S := F.state w F.le le_rfl
    have K := F.step w F.le le_rfl
    have hx : c (w + 1) u 1 = c w f 1 := by rw [← F.pair.lev, K.rest]
    rw [h] at hx; exact absurd hx (S.low u S.ne).ne⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ k, r ≤ k → k < Nat.find hex → c (k + 1) u = c k u := fun k a b => by
    by_contra h; exact Nat.find_min hex b ⟨a, h⟩
  generalize Nat.find hex = t at h1 h2 hmin hle
  have mv : ∀ k, r ≤ k → k ≤ t → c k = c r → ∀ j, j ≠ u → c (k + 1) j = c r j := fun k a b e j ju => by
    by_cases jf : j = f
    · rw [jf, (F.step k a (by omega)).rest, e]
    rcases (F.step k a (by omega)).mid j jf ju with h | ⟨x, x', h3, h4, L⟩
    · rw [h, e]
    · rw [e] at L; exact (fix j x x' _ ju jf h3 h4 L).elim
  have key : ∀ k, r ≤ k → k ≤ t → c k = c r := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k h ih =>
      intro h'
      have e := ih (by omega)
      funext j
      by_cases ju : j = u
      · rw [ju, hmin k h (by omega), e]
      · exact mv k h (by omega) e j ju
  have et := key t h1 le_rfl
  refine ⟨t, h1, hle, et, mv t h1 le_rfl et, ?_⟩
  have := (F.step t h1 hle).climb.resolve_left h2
  rwa [et] at this

/-- **How deep the others are**: `ρ` is the one next to `f`. -/
theorem depth {M : ℝ} (ρu : ρ ≠ u) (ρf : ρ ≠ f) (near : ∀ y, y ≠ f → o * c r ρ 0 ≤ o * c r y 0) (Mu : c r f 1 - c r u 1 ≤ M) (Mρ : c r f 1 - c r ρ 1 ≤ M) :
    ∀ k, r ≤ k → k ≤ w + 1 → c k ρ = c r ρ ∧ (∀ y, y ≠ f → o * c r ρ 0 ≤ o * c k y 0) ∧
      ∀ y, y ≠ f → y ≠ u → c k y = c r y ∨ 3 * (c r f 1 - c k y 1) ≤ 3 * M + 2 * (o * c w u 0 - o * c r f 0) := fun k h => by
  induction k, h using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, near, fun y _ _ => Or.inl rfl⟩
  | succ k h ih =>
    intro h'
    have hk : k ≤ w := by omega
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have S := F.state k h hk
    have K := F.step k h hk
    obtain ⟨e1, e2, e3⟩ := F.ends k h (by omega)
    have lands : ∀ y, y ≠ f → y ≠ u → ∀ a b, a ≠ f → b ≠ f → FiveDepartureBoundLand o (c k) y a b (c (k + 1) y) → y ≠ ρ ∧ o * c r ρ 0 < o * c (k + 1) y 0 ∧
        3 * (c r f 1 - c (k + 1) y 1) ≤ 3 * M + 2 * (o * c w u 0 - o * c r f 0) := fun y yf yu a b af bf L => by
      have h1 := i2 b bf
      have yρ : y ≠ ρ := fun h => by have := L.left; rw [h, i1] at this; linarith
      refine ⟨yρ, h1.trans_lt L.xl, ?_⟩
      have h2 : o * c k a 0 ≤ o * c w u 0 := (S.fin.le a).trans (F.out k h hk).1
      have h3 := S.pos bf
      rw [e1] at h3
      have ab : a ≠ b := fun h => by have := L.left.trans L.right; rw [h] at this; exact lt_irrefl _ this
      have hd := L.drop
      have h4 : c r f 1 - c k a 1 ≤ M := by
        by_cases au : a = u
        · rw [au]; linarith
        by_cases bu : b = u
        · rw [L.lev, bu]; linarith
        by_cases aρ : a = ρ
        · rw [aρ, i1]; exact Mρ
        by_cases bρ : b = ρ
        · rw [L.lev, bρ, i1]; exact Mρ
        exact (fiveDepartureBound_six S.ne ρf ρu yf yu yρ af au aρ L.ja bf bu bρ L.jb ab.symm).elim
      linarith
    refine ⟨?_, fun y yf => ?_, fun y yf yu => ?_⟩
    · rcases K.mid ρ ρf ρu with h1 | ⟨a, b, af, bf, L⟩
      · rw [h1, i1]
      · exact absurd rfl (lands ρ ρf ρu a b af bf L).1
    · by_cases yu : y = u
      · rw [yu]; exact (near u S.ne).trans (F.ends (k + 1) (by omega) h').2.1
      rcases K.mid y yf yu with h1 | ⟨a, b, af, bf, L⟩
      · rw [h1]; exact i2 y yf
      · exact (lands y yf yu a b af bf L).2.1.le
    · rcases K.mid y yf yu with h1 | ⟨a, b, af, bf, L⟩
      · rw [h1]; exact i3 y yf yu
      · exact Or.inr (lands y yf yu a b af bf L).2.2

/-- **If everybody is below the line from `u` to `f` then `u` climbs only once.** -/
theorem once (hr : Run (step5 χ) col σ c)
    (below : ∀ y, y ≠ f → y ≠ u → (c r f 1 - c r u 1) * (o * c r y 0 - o * c r f 0) < (c r f 1 - c r y 1) * (o * c r u 0 - o * c r f 0)) : c w u = c r u := by
  have key : ∀ k, r ≤ k → k ≤ w → c k u = c r u ∧
      ∀ y, y ≠ f → y ≠ u → (c r f 1 - c r u 1) * (o * c k y 0 - o * c r f 0) < (c r f 1 - c k y 1) * (o * c r u 0 - o * c r f 0) := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, below⟩
    | succ k h ih =>
      intro h'
      have hk : k ≤ w := by omega
      obtain ⟨i1, i2⟩ := ih hk
      have S := F.state k h hk
      have S0 := F.state r le_rfl F.le
      have K := F.step k h hk
      obtain ⟨e1, -, -⟩ := F.ends k h (by omega)
      have D0 : 0 < c r f 1 - c r u 1 := sub_pos.2 (S0.low u S0.ne)
      have X0 : 0 < o * c r u 0 - o * c r f 0 := sub_pos.2 (S0.pos S0.ne)
      constructor
      · by_contra hno
        have C := K.climb.resolve_left fun h => hno (h.trans i1)
        have sf : SeesOpaque (c k) u f := by
          by_contra hns
          obtain ⟨l, l1, l2, ⟨t, t0, t1, a0, a1⟩, -⟩ := StageInside.nearest (hr.inj k) hns
          have := i2 l l2 l1
          rw [i1, e1] at a0 a1
          have g0 : o * c k l 0 - o * c r f 0 = (1 - t) * (o * c r u 0 - o * c r f 0) := by rw [a0]; ring
          have g1 : c r f 1 - c k l 1 = (1 - t) * (c r f 1 - c r u 1) := by rw [a1]; ring
          rw [g0, g1] at this
          linarith
        have h1 := C.high f S.ne.symm sf
        have h2 := (F.state (k + 1) (by omega) h').low u S.ne
        rw [K.rest] at h2; linarith
      · intro y yf yu
        rcases K.mid y yf yu with h1 | ⟨a, b, af, bf, L⟩
        · rw [h1]; exact i2 y yf yu
        have g1 : o * c (k + 1) y 0 - o * c r f 0 < o * c k a 0 - o * c r f 0 := by linarith [L.xr]
        have g2 : c r f 1 - c k a 1 < c r f 1 - c (k + 1) y 1 := by linarith [L.low]
        have g3 := mul_lt_mul_of_pos_left g1 D0
        have g4 := mul_lt_mul_of_pos_right g2 X0
        by_cases au : a = u
        · rw [au, i1] at g3 g4; linarith
        · linarith [i2 a af au]
  exact (key w F.le le_rfl).1

end FiveDepartureBoundPhase

end Phase

/-! ## When the invariant holds at the next pair -/

section Criterion

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b e f j z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

theorem fiveDepartureBound_invCore (H : Pair (-1) p a b) (z : Fin n) (h : ∀ j ∈ fiveQuietInner a b, j ≠ z → 2 * (p a 1 - p j 1) < (p b 0 - p a 0) * Real.sin (brk m))
    (hz : z ∈ fiveQuietInner a b → p a 1 - p z 1 ≤ p b 0 - p a 0 ∧ (OnCirc (p a) (p b) (p z) → 2 * (p a 1 - p z 1) ≠ (p b 0 - p a 0) * Real.sin (brk m))) :
    FiveDepartureBoundInv m p a b := by
  have hab := sub_pos.2 (fiveQuiet_lt H)
  have hR := fiveDepartureBound_radius (fiveQuiet_lt H)
  have h1 := Real.sin_le_one (brk m)
  have h2 : (p b 0 - p a 0) * Real.sin (brk m) ≤ p b 0 - p a 0 := mul_le_of_le_one_right hab.le h1
  refine ⟨H, fun j hj => ?_, fun j hj hC hh => ?_, fun y hy w hw _ _ yw Sy Sw _ => ?_⟩
  · by_cases jz : j = z
    · rw [jz] at hj ⊢; exact (hz hj).1
    · linarith [h j hj jz]
  · rw [hR] at hh
    by_cases jz : j = z
    · rw [jz] at hj hC hh; exact absurd (by linarith) ((hz hj).2 hC)
    · linarith [h j hj jz]
  · have k1 := Sy.deep
    have k2 := Sw.deep
    rw [hR] at k1 k2
    by_cases yz : y = z
    · linarith [h w hw fun h => yw (yz.trans h.symm)]
    · linarith [h y hy yz]

/-- **The invariant at a pair**, for both orders of the ends: all but at most one robot `z` are less deep than the heir places, and `z` is not on a heir place and not deeper than the
distance of the ends. -/
theorem fiveDepartureBound_inv (H : Pair o p e f) (z : Fin n) (h : ∀ j, j ≠ e → j ≠ f → j ≠ z → 2 * (p f 1 - p j 1) < (o * p e 0 - o * p f 0) * Real.sin (brk m))
    (hz : z ≠ e → z ≠ f → p f 1 - p z 1 ≤ o * p e 0 - o * p f 0 ∧
      ((p f 1 - p z 1) ^ 2 = (o * p e 0 - o * p z 0) * (o * p z 0 - o * p f 0) → 2 * (p f 1 - p z 1) ≠ (o * p e 0 - o * p f 0) * Real.sin (brk m))) :
    ∃ a b, FiveDepartureBoundInv m p a b := by
  have lev := H.lev
  rcases H.ho with rfl | rfl
  · have H' := Pair.swap H
    refine ⟨f, e, fiveDepartureBound_invCore H' z (fun j hj jz => ?_) fun hj => ?_⟩
    · obtain ⟨h1, h2⟩ := fiveQuiet_inner.1 hj
      linarith [h j h2 h1 jz]
    · obtain ⟨h1, h2⟩ := fiveQuiet_inner.1 hj
      obtain ⟨k1, k2⟩ := hz h2 h1
      refine ⟨by linarith, fun hC h => k2 ?_ (by linarith)⟩
      have := (onCirc_iff (fiveQuiet_lt H')).1 hC
      linarith
  · refine ⟨e, f, fiveDepartureBound_invCore H z (fun j hj jz => ?_) fun hj => ?_⟩
    · obtain ⟨h1, h2⟩ := fiveQuiet_inner.1 hj
      linarith [h j h1 h2 jz]
    · obtain ⟨h1, h2⟩ := fiveQuiet_inner.1 hj
      obtain ⟨k1, k2⟩ := hz h1 h2
      refine ⟨by linarith, fun hC h => k2 ?_ (by linarith)⟩
      have := (onCirc_iff (fiveQuiet_lt H)).1 hC
      rw [lev]; linarith

/-- **An end that goes inside sees two colours.** -/
theorem fiveDepartureBound_colours (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (h : o * step5 χ n m col τ s p e 0 < o * p e 0) : 2 ≤ m := by
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp (fiveInside_broad H) H.ho H.he hs hσ
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have h' : o * s e * endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) 0 < o * s e * fl (s e) p e 0 := by
    rw [e1, flip_zero'] at h
    rw [show fl (s e) p e 0 = s e * p e 0 from flip_zero' _ _, e2, mul_assoc]; exact h
  clear h e1
  by_contra hm
  have hk : ∀ D : View m, ¬ 1 < D.k := fun D h => by have := k_le D; omega
  generalize o * s e = o' at h' hv
  generalize fl (s e) p = q at h' hv
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hsp := fiveInside_span hz
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ ≤ _
    simp only at this; linarith
  have hR0 : q e 0 ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ ≤ highOf _ _ + _ * _
    simp only at this; linarith
  unfold endRule5 endDest3 at h'
  rcases hv with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · simp only [ite_eq_left hT] at h'
    split_ifs at h' with c2 c3 d
    · linarith
    · exact hk _ d.2.2.1
    · exact lt_irrefl _ h'
    · linarith
  · simp only [ite_eq_right hT'] at h'
    split_ifs at h' with c2 c3 d
    · linarith
    · exact hk _ d.2.2.1
    · exact lt_irrefl _ h'
    · linarith

/-- The sine of the angle of the heir place, for two colours or more. -/
theorem fiveDepartureBound_sinTwo (hm : 2 ≤ m) : 12 / 13 ≤ Real.sin (brk m) ∧ Real.sin (brk m) < 1 ∧ 0 < Real.cos (brk m) ∧ Real.cos (brk m) < 1 / 2 := by
  obtain ⟨h1, h2⟩ := fiveDepartureCount_slope hm
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos (show 0 < m by omega)
  have h3 := Real.sin_sq_add_cos_sq (brk m)
  have h4 : 12 / 13 ≤ Real.sin (brk m) := by nlinarith
  exact ⟨h4, by nlinarith, c0, by nlinarith⟩

/-- **A robot outside the disc rests**, for both orders of the ends. -/
theorem fiveDepartureBound_outRest (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hn : n = 5) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (out : fiveAfterBothIn o p e f (p j) < 0) : step5 χ n m col τ s p j = p j := by
  have key : ∀ a b, Pair (-1) p a b → j ≠ a → j ≠ b → ¬ InDisc (p a) (p b) (p j) → step5 χ n m col τ s p j = p j := fun a b H ja jb out => by
    rcases fiveQuiet_kind (col := col) (τ := τ) hχ hp H (fiveQuiet_card hn H.ne.symm) hs (fiveQuiet_inner.2 ⟨ja, jb⟩) with h | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
    · exact h
    · exact absurd M.disc out
    · exact absurd B.disc out
    · exact absurd (le_of_eq F.circ) out
  unfold fiveAfterBothIn at out
  rcases H.ho with rfl | rfl
  · have H' := Pair.swap H
    refine key f e H' jf je fun h => ?_
    have := (inDisc_iff (fiveQuiet_lt H')).1 h
    rw [H.lev] at this; linarith
  · refine key e f H je jf fun h => ?_
    have := (inDisc_iff (fiveQuiet_lt H)).1 h
    linarith

end Criterion

/-! ## Places on the circle, in lengths -/

section Lengths

/-- Of two places of the circle the one nearer to the right end is seen from there steeper. -/
theorem fiveDepartureBound_steep {W x x' d d' : ℝ} (h0 : 0 < x) (h : x < x') (h1 : x' < W) (d0' : 0 < d') (hd : d ^ 2 = x * (W - x)) (hd' : d' ^ 2 = x' * (W - x')) :
    d * (W - x') < d' * (W - x) := by
  have k1 : 0 < W - x' := by linarith
  have k2 : 0 < W - x := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, hd, hd']
  have : 0 < (W - x) * (W - x') * (W * (x' - x)) := by have : 0 < W := by linarith
                                                       have : 0 < x' - x := by linarith
                                                       positivity
  nlinarith

/-- A place on or outside the circle is below the line from a place of the circle further right to the left end. -/
theorem fiveDepartureBound_below {W x x' d d' : ℝ} (h0 : 0 < x) (h : x < x') (h1 : x' < W) (d0 : 0 < d) (hd : x * (W - x) ≤ d ^ 2) (hd' : d' ^ 2 = x' * (W - x')) :
    d' * x < d * x' := by
  have h2 : 0 < x' := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, hd']
  have k : x * (W - x) * x' ^ 2 ≤ d ^ 2 * x' ^ 2 := mul_le_mul_of_nonneg_right hd (by positivity)
  have : 0 < x * x' * (W * (x' - x)) := by have : 0 < W := by linarith
                                           have : 0 < x' - x := by linarith
                                           positivity
  nlinarith

theorem fiveDepartureBound_half {W x d : ℝ} (W0 : 0 < W) (hd : d ^ 2 = x * (W - x)) : 2 * d ≤ W := by nlinarith [sq_nonneg (W - 2 * x), sq_nonneg (2 * d - W), sq_nonneg (2 * d + W)]

/-- Two level places of the circle in the right half are one. -/
theorem fiveDepartureBound_same {W x x' d : ℝ} (hd : d ^ 2 = x * (W - x)) (hd' : d ^ 2 = x' * (W - x')) (h : W < 2 * x) (h' : W < 2 * x') : x = x' := by
  have : (x - x') * (W - x - x') = 0 := by linear_combination hd' - hd
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- A place behind `(x, d)` seen from the right end is not deep if `x` is not further right than the heir place `(y, D)`. -/
theorem fiveDepartureBound_behind {W x d t x' d' y D : ℝ} (h0 : 0 < x) (h : x ≤ y) (hy : y < W) (hD : 2 * D ≤ 3 * (W - y)) (D0 : 0 < D) (eD : D ^ 2 = y * (W - y)) (hd : d ^ 2 = x * (W - x))
    (t0 : 0 < t) (e0 : W - x = t * (W - x')) (e1 : d = t * d') (hx' : 0 < x') : 2 * d' < 3 * W := by
  have k1 : 0 < W - y := by linarith
  have k2 : 4 * y ≤ 9 * (W - y) := by
    have : (2 * D) ^ 2 ≤ (3 * (W - y)) ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
    have : (W - y) * (4 * y) ≤ (W - y) * (9 * (W - y)) := by nlinarith
    exact le_of_mul_le_mul_left this k1
  have k3 : 2 * d ≤ 3 * (W - x) := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    rw [mul_pow, hd]; nlinarith
  have k4 : t * (2 * d') ≤ t * (3 * (W - x')) := by rw [e0, e1] at k3; linarith
  linarith [le_of_mul_le_mul_left k4 t0]

end Lengths

/-! ## Only one end goes in -/

section OneEnd

variable {m : ℕ} {col : Fin 5 → Fin m} {o W : ℝ} {p q : Config 5} {e f u h j y z ρ : Fin 5} {χ : Choice} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {r w T : ℕ} {τ : Set (Fin 5)}
  {s : Fin 5 → ℝ}

/-- **The places just after a round in which only `e` goes in**, measured from the old place of `f`; `W` is the old distance of the ends. -/
structure FiveDepartureBoundAfter (o W : ℝ) (p q : Config 5) (e f u : Fin 5) : Prop where
  state : FiveDepartureBoundState o q f u
  W0 : 0 < W
  lev : q f 1 = p f 1
  wide : q f = p f ∨ 3 * W ≤ o * p f 0 - o * q f 0
  eu : e ≠ u
  ef : e ≠ f
  range : ∀ j, j ≠ f → 0 < o * q j 0 - o * p f 0 ∧ o * q j 0 - o * p f 0 < W ∧ (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ≤ (p f 1 - q j 1) ^ 2
  circE : (p f 1 - q e 1) ^ 2 = (o * q e 0 - o * p f 0) * (W - (o * q e 0 - o * p f 0))
  circU : (p f 1 - q u 1) ^ 2 = (o * q u 0 - o * p f 0) * (W - (o * q u 0 - o * p f 0))
  halfE : W < 2 * (o * q e 0 - o * p f 0)
  halfU : W < 2 * (o * q u 0 - o * p f 0)
  shape : ((∀ j, j ≠ f → 2 * (p f 1 - q j 1) ≤ 3 * W) ∧ (q f = p f → ∀ ρ, ρ ≠ u → ρ ≠ f → (∀ y, y ≠ f → o * q ρ 0 ≤ o * q y 0) → W < 2 * (p f 1 - q ρ 1) →
      ∀ y a b x, y ≠ u → y ≠ f → a ≠ f → b ≠ f → ¬ FiveDepartureBoundLand o q y a b x)) ∨
    ∃ z, z ≠ f ∧ z ≠ u ∧ 3 * W < 2 * (p f 1 - q z 1) ∧ SeesOpaque q u z ∧
      ∀ j, j ≠ f → j ≠ z → (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ∧ W < 2 * (o * q j 0 - o * p f 0)

/-- **From there to the next pair: the invariant holds then.** -/
theorem FiveDepartureBoundAfter.next (hr : Run (step5 χ) col σ c) (hm : 2 ≤ m) (A : FiveDepartureBoundAfter o W p (c r) e f u)
    (P : FiveDepartureBoundPhase o c f u r w) : ∃ a b, FiveDepartureBoundInv m (c (w + 1)) a b := by
  have S := A.state
  have W0 := A.W0
  obtain ⟨s1, -, -, -⟩ := fiveDepartureBound_sinTwo hm
  obtain ⟨-, hl⟩ := P.last hr
  obtain ⟨ew, ew1, ew2⟩ := P.ends w P.le (by omega)
  obtain ⟨ev, -, -⟩ := P.ends (w + 1) (by have := P.le; omega) le_rfl
  have lev := A.lev
  obtain ⟨V, hV⟩ : ∃ V, V = o * c (w + 1) u 0 - o * c (w + 1) f 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = o * c w u 0 - o * c r f 0 := ⟨_, rfl⟩
  have hl0 : 4 * X ≤ V := by
    have := hl u (Or.inl rfl)
    have h2 := (P.state w P.le le_rfl).low u S.ne
    rw [← hV, ew, ← hX] at this
    rw [ew] at h2; linarith
  -- `f` does not go inwards
  have hf : 0 ≤ o * p f 0 - o * c r f 0 := by rcases A.wide with h | h <;> [rw [h, sub_self]; linarith]
  have hXu : o * c r u 0 - o * c r f 0 ≤ X := by linarith
  have hU := A.halfU
  have X0 : 0 < X := by linarith
  have fin : (∀ j, j ≠ u → j ≠ f → 13 * (p f 1 - c (w + 1) j 1) < 6 * V) → ∃ a b, FiveDepartureBoundInv m (c (w + 1)) a b := fun h => by
    refine fiveDepartureBound_inv P.pair u (fun j ju jf _ => ?_) fun h => absurd rfl h
    rw [← hV, ev, lev]
    have := h j ju jf
    have : 12 / 13 * V ≤ V * Real.sin (brk m) := by nlinarith
    linarith
  have hu2 := fiveDepartureBound_half W0 A.circU
  obtain ⟨ρ, hρ, near⟩ := (Finset.univ.filter fun j : Fin 5 => j ≠ f).exists_min_image (fun j => o * c r j 0) ⟨u, by simp [S.ne]⟩
  have ρf : ρ ≠ f := (Finset.mem_filter.1 hρ).2
  replace near : ∀ y, y ≠ f → o * c r ρ 0 ≤ o * c r y 0 := fun y hy => near y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  have ρu : ρ ≠ u := fun h => by
    have h1 := near e A.ef
    rcases S.fin e A.eu with h2 | ⟨h2, h3⟩
    · rw [h] at h1; linarith
    · have : p f 1 - c r e 1 = p f 1 - c r u 1 := by
        have h4 := A.circE; have h5 := A.circU
        rw [h2, ← h5] at h4
        exact (pow_left_inj₀ (by linarith [S.low e A.ef]) (by linarith [S.low u S.ne]) two_ne_zero).1 h4
      linarith
  have hd := fun M => P.depth (M := M) ρu ρf near
  rw [← hX, lev] at hd
  rcases A.shape with ⟨hs, fix⟩ | ⟨z, zf, zu, hz, sz, hc⟩
  · rcases A.wide with hw | hw
    · -- `f` rests
      have hx := P.once hr (fun y yf yu => by
        obtain ⟨g1, g2, g3⟩ := A.range y yf
        obtain ⟨g4, g5, -⟩ := A.range u S.ne
        rw [lev, hw]
        rcases S.fin y yu with h | ⟨h, h'⟩
        · exact fiveDepartureBound_below g1 (by linarith) g5 (by linarith [S.low y yf]) g3 A.circU
        · -- the end is the lowest one of its column
          exfalso
          rw [h] at g3
          have : p f 1 - c r y 1 < p f 1 - c r u 1 := by linarith
          have := pow_lt_pow_left₀ this (by linarith [S.low y yf]) two_ne_zero
          rw [A.circU] at this; linarith)
      have hX' : X = o * c r u 0 - o * p f 0 := by rw [hX, hx, hw]
      have hV' : 7 * W ≤ 2 * V := by
        have h1 := hl u (Or.inl rfl)
        rw [← hV, ew, ← hX, hx, lev] at h1
        have k0 := A.circU
        have k1 := (A.range u S.ne).2.1
        have k2 := S.low u S.ne
        rw [← hX'] at k0 k1 hU
        rw [lev] at k2
        have k3 : W - X ≤ p f 1 - c r u 1 := (abs_le_of_sq_le_sq' (by rw [k0]; nlinarith) (by linarith)).2
        linarith
      have still : ∀ j, j ≠ u → j ≠ f → c (w + 1) j = c r j → 13 * (p f 1 - c (w + 1) j 1) < 6 * V := fun j _ jf h => by rw [h]; linarith [hs j jf]
      refine fin fun j ju jf => ?_
      by_cases hρ : W < 2 * (p f 1 - c r ρ 1)
      · obtain ⟨t, t1, t2, -, t4, C⟩ := P.still fun y a b x h1 h2 h3 h4 L => fix hw ρ ρu ρf near hρ y a b x h1 h2 h3 h4 L
        have : t = w := by
          by_contra hne
          have k1 := (P.out (t + 1) (by omega) (by omega)).2
          rw [hx] at k1
          linarith [C.up]
        rw [this] at t4
        exact still j ju jf (t4 j ju)
      · rcases (hd (W / 2) (by linarith) (by linarith) (w + 1) (by have := P.le; omega) le_rfl).2.2 j jf ju with h | h
        · exact still j ju jf h
        · have := (A.range u S.ne).2.1
          linarith
    · -- `f` went far out
      have hX2 : 7 * W ≤ 2 * X := by linarith
      refine fin fun j ju jf => ?_
      rcases (hd (3 / 2 * W) (by linarith) (by linarith [hs ρ ρf]) (w + 1) (by have := P.le; omega) le_rfl).2.2 j jf ju with h | h
      · rw [h]; linarith [hs j jf]
      · linarith
  · -- one deep robot, in sight of `u`; nobody can land before `u` climbs
    have half : ∀ j, j ≠ f → j ≠ z → 2 * (p f 1 - c r j 1) ≤ W := fun j jf jz => fiveDepartureBound_half W0 (hc j jf jz).1
    obtain ⟨t, t1, t2, t3, t4, C⟩ := P.still fun y a b x yu yf af bf L => by
      have ab := L.left.trans L.right
      have hl := L.lev
      by_cases az : a = z
      · by_cases bz : b = z
        · rw [az, bz] at ab; exact lt_irrefl _ ab
        · have := half b bf bz
          rw [← hl, az] at this; linarith
      · by_cases bz : b = z
        · have := half a af az
          rw [hl, bz] at this; linarith
        · obtain ⟨g1, g2⟩ := hc a af az
          obtain ⟨g3, g4⟩ := hc b bf bz
          rw [← hl] at g3
          linarith [fiveDepartureBound_same g1 g3 g2 g4]
    rcases t2.lt_or_eq with ht | ht
    · have k1 := C.one u z (Or.inl rfl) (Or.inr sz)
      have k2 := (P.out (t + 1) (by omega) (by omega)).1
      have k3 := C.up
      have k4 : 5 * (p f 1 - c r z 1) ≤ 3 * X := by linarith
      refine fin fun j ju jf => ?_
      have hz2 : ∀ j, j ≠ f → p f 1 - c r j 1 ≤ p f 1 - c r z 1 := fun j jf => by
        by_cases jz : j = z
        · rw [jz]
        · linarith [half j jf jz]
      rcases (hd (p f 1 - c r z 1) (hz2 u S.ne) (hz2 ρ ρf) (w + 1) (by have := P.le; omega) le_rfl).2.2 j jf ju with h | h
      · rw [h]; linarith [hz2 j jf]
      · linarith
    · rw [ht] at t3 t4
      have k1 := hl z (Or.inr (by rw [t3]; exact sz))
      rw [← hV, ew, ← hX, t3, lev] at k1
      refine fin fun j ju jf => ?_
      rw [t4 j ju]
      by_cases jz : j = z
      · rw [jz]; linarith
      · linarith [half j jf jz]

end OneEnd

section OneRound

variable {m : ℕ} {col : Fin 5 → Fin m} {o W : ℝ} {p q : Config 5} {e f u h j y z ρ : Fin 5} {χ : Choice} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {r w T : ℕ}

theorem fiveDepartureBound_arcRange {W x d : ℝ} (W0 : 0 < W) (hd : d ^ 2 = x * (W - x)) (d0 : 0 < d) : 0 < x ∧ x < W := by
  have h1 : 0 < x * (W - x) := by rw [← hd]; positivity
  rcases mul_pos_iff.1 h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨a, by linarith⟩
  · linarith

/-- The fifth robot. -/
theorem fiveDepartureBound_fifth {a b c d j : Fin 5} (h1 : b ≠ a) (h2 : c ≠ a) (h3 : c ≠ b) (h4 : d ≠ a) (h5 : d ≠ b) (h6 : d ≠ c) (x : Fin 5) (h7 : x ≠ a) (h8 : x ≠ b) (h9 : x ≠ c)
    (h10 : x ≠ d) (j1 : j ≠ a) (j2 : j ≠ b) (j3 : j ≠ c) (j4 : j ≠ d) : j = x := by
  by_contra h
  exact fiveDepartureBound_six h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 j1 j2 j3 j4 h

/-- **What the others do in a round in which `e` goes in**, measured from the place of `f`. -/
theorem fiveDepartureBound_mids (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hW : W = o * c r e 0 - o * c r f 0) :
    (∀ j, j ≠ e → j ≠ f → (W - (o * c r j 0 - o * c r f 0)) * (o * c r j 0 - o * c r f 0) ≤ (c r f 1 - c r j 1) ^ 2 ∧
      (((c r f 1 - c r j 1) ^ 2 = (o * c r j 0 - o * c r f 0) * (W - (o * c r j 0 - o * c r f 0)) ∧
        (c r f 1 - c (r + 1) j 1) ^ 2 = (o * c (r + 1) j 0 - o * c r f 0) * (W - (o * c (r + 1) j 0 - o * c r f 0)) ∧ c (r + 1) j 1 < c r f 1 ∧
        (W < 2 * (o * c r j 0 - o * c r f 0) → o * c r j 0 ≤ o * c (r + 1) j 0) ∧
        ∀ i, o * c r j 0 < o * c r i 0 → 3 * (o * c (r + 1) j 0 - o * c r j 0) < o * c r i 0 - o * c r j 0) ∨
      (c (r + 1) j = c r j ∧ ∃ w, w ≠ e ∧ w ≠ f ∧ (c r f 1 - c r w 1) ^ 2 = (o * c r w 0 - o * c r f 0) * (W - (o * c r w 0 - o * c r f 0)) ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ W - (o * c r w 0 - o * c r f 0) = t * (W - (o * c r j 0 - o * c r f 0)) ∧ c r f 1 - c r w 1 = t * (c r f 1 - c r j 1)))) ∧
    ∃ h, h ≠ e ∧ h ≠ f ∧ FivePairRoundsHeir m o (c r) e f h ∧ o * c (r + 1) e 0 < o * c r h 0 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hp := hr.inj r
  have lev := H.lev
  rw [es] at he
  have S0 := fiveAfterBoth_sight hχ hp H hs he
  have outs := fiveAfterBoth_outside hp H S0
  obtain ⟨h, h1, h2, -, hh, hx⟩ := fivePairRounds_heirs hp H hs he
  refine ⟨fun j je jf => ⟨?_, ?_⟩, h, h1, h2, hh, by rw [es]; exact hx⟩
  · have := outs j
    unfold fiveAfterBothIn at this
    rw [hW, lev]; linarith
  rcases fiveAfterBoth_shield hp H S0 je jf with k | ⟨k, w, we, wf, cw, t, t0, t1, e0, e1⟩
  · left
    have K := fiveAfterBoth_circle (col := col) (τ := σ r) hχ hp H hs je jf outs k hh
    rw [← es] at K
    unfold fiveAfterBothIn at k K
    refine ⟨by rw [hW, lev]; linarith, ?_⟩
    rcases K with K | ⟨k1, k2, k3, k4, -⟩
    · rw [K]
      refine ⟨by rw [hW, lev]; linarith, by rw [lev]; exact H.low j je jf, fun _ => le_rfl, fun i hi => by linarith⟩
    · refine ⟨by rw [hW, lev]; linarith, by rw [lev]; exact k2, fun h => (k4 (by linarith)).le, fun i hi => ?_⟩
      have := k3 i fun h => by rw [h] at hi; exact lt_irrefl _ hi
      have ab : ∀ y z : ℝ, |y - z| = |o * y - o * z| := fun y z => by
        rw [← mul_sub, abs_mul]; rcases H.ho with h | h <;> rw [h] <;> norm_num
      rw [ab (c (r + 1) j 0) (c r j 0), ab (c r i 0) (c r j 0), abs_of_pos (by linarith : 0 < o * c r i 0 - o * c r j 0)] at this
      linarith [(abs_lt.1 this).2]
  · right
    refine ⟨by rw [es]; exact fiveDepartureBound_outRest hχ hp H rfl hs je jf k, w, we, wf, ?_, t, t0, t1, by rw [hW]; linarith, by rw [lev]; exact e1⟩
    unfold fiveAfterBothIn at cw
    rw [hW, lev]; linarith

/-- The facts that are used about this round; `h` is on the heir place, `u` is the next end. -/
structure FiveDepartureBoundFacts (o W : ℝ) (p q : Config 5) (e f u h : Fin 5) : Prop where
  W0 : 0 < W
  inj : Function.Injective q
  levf : q f 1 = p f 1
  ef : e ≠ f
  h1 : h ≠ e
  h2 : h ≠ f
  ue : u ≠ e
  uf : u ≠ f
  strict : ∀ j, j ≠ e → j ≠ f → 0 < o * p j 0 - o * p f 0 ∧ o * p j 0 - o * p f 0 < W
  hd : ∀ j, j ≠ e → j ≠ f → p j 1 < p f 1
  flow : ∀ j, j ≠ f → q j 1 < p f 1
  hx : o * q e 0 < o * p h 0
  hY1 : W < 2 * (o * p h 0 - o * p f 0)
  ch : (p f 1 - p h 1) ^ 2 = (o * p h 0 - o * p f 0) * (W - (o * p h 0 - o * p f 0))
  sD : 2 * (p f 1 - p h 1) ≤ 3 * (W - (o * p h 0 - o * p f 0))
  E1 : W < 2 * (o * q e 0 - o * p f 0)
  E2 : (p f 1 - q e 1) ^ 2 = (o * q e 0 - o * p f 0) * (W - (o * q e 0 - o * p f 0))
  cu0 : ∀ j, j ≠ e → j ≠ f → j ≠ u → o * p j 0 < o * p u 0
  xh : o * p h 0 ≤ o * p u 0
  Cu : (p f 1 - p u 1) ^ 2 = (o * p u 0 - o * p f 0) * (W - (o * p u 0 - o * p f 0))
  Cu' : (p f 1 - q u 1) ^ 2 = (o * q u 0 - o * p f 0) * (W - (o * q u 0 - o * p f 0))
  Co : o * p u 0 ≤ o * q u 0
  M : ∀ j, j ≠ e → j ≠ f → (W - (o * p j 0 - o * p f 0)) * (o * p j 0 - o * p f 0) ≤ (p f 1 - p j 1) ^ 2 ∧
      (((p f 1 - p j 1) ^ 2 = (o * p j 0 - o * p f 0) * (W - (o * p j 0 - o * p f 0)) ∧
        (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ∧ q j 1 < p f 1 ∧
        (W < 2 * (o * p j 0 - o * p f 0) → o * p j 0 ≤ o * q j 0) ∧
        ∀ i, o * p j 0 < o * p i 0 → 3 * (o * q j 0 - o * p j 0) < o * p i 0 - o * p j 0) ∨
      (q j = p j ∧ ∃ w, w ≠ e ∧ w ≠ f ∧ (p f 1 - p w 1) ^ 2 = (o * p w 0 - o * p f 0) * (W - (o * p w 0 - o * p f 0)) ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ W - (o * p w 0 - o * p f 0) = t * (W - (o * p j 0 - o * p f 0)) ∧ p f 1 - p w 1 = t * (p f 1 - p j 1)))
  rng : ∀ j, j ≠ f → 0 < o * q j 0 - o * p f 0 ∧ o * q j 0 - o * p f 0 < W ∧ (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ≤ (p f 1 - q j 1) ^ 2

/-- Who is behind a place of the circle is not on the circle. -/
theorem fiveDepartureBound_notOn {W x d x' d' t : ℝ} (W0 : 0 < W) (hx : x' < W) (cw : d ^ 2 = x * (W - x)) (t0 : 0 < t) (t1 : t < 1) (e0 : W - x = t * (W - x')) (e1 : d = t * d')
    (ch : d' ^ 2 = x' * (W - x')) : False := by
  have b : t ^ 2 * d' ^ 2 = (W - t * (W - x')) * (t * (W - x')) := by rw [← mul_pow, ← e1, cw, ← e0]; ring
  rw [ch] at b
  have h1 : t * (1 - t) * (W - x') * W = 0 := by linear_combination -b
  have : 0 < t * (1 - t) * (W - x') * W := by have := sub_pos.2 t1; have := sub_pos.2 hx; positivity
  linarith

/-- A place strictly between a place of the circle and the left end is strictly inside. -/
theorem fiveDepartureBound_chord {W y d x : ℝ} (W0 : 0 < W) (y0 : 0 < y) (x0 : 0 < x) (x1 : x < 1) (cy : d ^ 2 = y * (W - y)) (h : (1 - x) * y * (W - (1 - x) * y) ≤ ((1 - x) * d) ^ 2) :
    False := by
  rw [mul_pow, cy] at h
  have := sub_pos.2 x1
  have : 0 < (1 - x) * y * (W * x) := by positivity
  nlinarith

/-- No three places of the circle are level. -/
theorem fiveDepartureBound_three {W x y z d : ℝ} (hx : d ^ 2 = x * (W - x)) (hy : d ^ 2 = y * (W - y)) (hz : d ^ 2 = z * (W - z)) (h1 : z < y) (h2 : y < x) : False := by
  have k1 : (x - y) * (W - x - y) = 0 := by linear_combination hy - hx
  have k2 : (z - y) * (W - z - y) = 0 := by linear_combination hy - hz
  have k3 := (mul_eq_zero.1 k1).resolve_left (by linarith)
  have k4 := (mul_eq_zero.1 k2).resolve_left (by linarith)
  linarith

/-- On the right half of the circle further out is less deep. -/
theorem fiveDepartureBound_rise {W x x' d d' : ℝ} (h : W < 2 * x) (h' : x ≤ x') (d0 : 0 ≤ d) (hd : d ^ 2 = x * (W - x)) (hd' : d' ^ 2 = x' * (W - x')) : d' ≤ d := by
  refine (abs_le_of_sq_le_sq' ?_ d0).2
  rw [hd, hd']; nlinarith

namespace FiveDepartureBoundFacts

variable (A : FiveDepartureBoundFacts o W p q e f u h)
include A

/-- A deep robot is behind the next end, and that is further out than the heir place. -/
theorem deep (zf : z ≠ f) (hz : 3 * W < 2 * (p f 1 - q z 1)) : z ≠ e ∧ q z = p z ∧ o * p h 0 < o * p u 0 ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ W - (o * p u 0 - o * p f 0) = t * (W - (o * p z 0 - o * p f 0)) ∧ p f 1 - p u 1 = t * (p f 1 - p z 1) := by
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := A
  have circ2 : ∀ {j}, (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) → 2 * (p f 1 - q j 1) ≤ W :=
    fun h => fiveDepartureBound_half W0 h
  have ze : z ≠ e := fun h => by rw [h] at hz; linarith [circ2 E2]
  rcases (M z ze zf).2 with ⟨-, k1, -⟩ | ⟨k1, w, we, wf, cw, t, t0, t1, e0, e1⟩
  · linarith [circ2 k1]
  rw [k1] at hz
  have hw : o * p h 0 < o * p w 0 := by
    by_contra hno
    have sw := strict w we wf
    have sz := strict z ze zf
    have := fiveDepartureBound_behind (y := o * p h 0 - o * p f 0) (D := p f 1 - p h 1) (by linarith) (by linarith) (strict h h1 h2).2 sD (by linarith [hd h h1 h2]) ch cw t0 e0 e1 (by linarith)
    linarith
  have hwu : w = u := by
    by_contra hwu
    have g1 := cu0 w we wf hwu
    have hzw : o * p z 0 < o * p w 0 := by
      have : 0 < W - (o * p z 0 - o * p f 0) := by linarith [(strict z ze zf).2]
      nlinarith
    exact fiveDepartureBound_six ef.symm h1 h2 ze zf (fun h' => by rw [h'] at hz; linarith [fiveDepartureBound_half W0 ch]) we wf (fun h' => by rw [h'] at hw; exact lt_irrefl _ hw)
      (fun h' => by rw [h'] at hzw; exact lt_irrefl _ hzw) ue uf (fun h' => by rw [h'] at g1; linarith) (fun h' => by rw [h'] at g1; linarith) (Ne.symm hwu)
  rw [hwu] at hw e0 e1
  exact ⟨ze, k1, hw, t, t0, t1, e0, e1⟩

/-- If one robot is deep then all others are on the right half of the circle, and further in than the old place of the next end (but this one). -/
theorem others (zf : z ≠ f) (hz : 3 * W < 2 * (p f 1 - q z 1)) : z ≠ u ∧ ∀ j, j ≠ f → j ≠ z →
    (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ∧ W < 2 * (o * q j 0 - o * p f 0) ∧ (j ≠ u → o * q j 0 < o * p u 0) := by
  obtain ⟨ze, zq, hu1, t, t0, t1, e0, e1⟩ := A.deep zf hz
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := A
  have circ2 : ∀ {j}, (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) → 2 * (p f 1 - q j 1) ≤ W :=
    fun h => fiveDepartureBound_half W0 h
  have sz := strict z ze zf
  have su := strict u ue uf
  have zu : z ≠ u := fun h => by
    rw [h] at e0
    have : 0 < W - (o * p u 0 - o * p f 0) := by linarith
    nlinarith
  have uh : u ≠ h := fun h' => by rw [h'] at hu1; exact lt_irrefl _ hu1
  have zh : z ≠ h := fun h' => by
    have := fiveDepartureBound_half W0 ch
    rw [zq, h'] at hz; linarith
  -- the robot of the heir place
  obtain ⟨-, H1, H2, H3, H4⟩ := (M h h1 h2).2.resolve_right fun ⟨_, w, we, wf, cw, t', t0', t1', e0', e1'⟩ =>
    fiveDepartureBound_notOn W0 (strict h h1 h2).2 cw t0' t1' e0' e1' ch
  have H3 := H3 (by linarith)
  have H4 := H4 u hu1
  have mem : ∀ j, j ≠ f → j ≠ z → j = e ∨ j = u ∨ j = h := fun j jf jz => by
    by_contra hno
    push Not at hno
    exact fiveDepartureBound_six ef.symm h1 h2 ze zf zh ue uf uh zu.symm hno.1 jf hno.2.2 jz hno.2.1
  have cc : ∀ j, j ≠ f → j ≠ z → (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) ∧ W < 2 * (o * q j 0 - o * p f 0) ∧ (j ≠ u → o * q j 0 < o * p u 0) :=
    fun j jf jz => by
      rcases mem j jf jz with rfl | rfl | rfl
      · exact ⟨E2, E1, fun _ => by linarith⟩
      · exact ⟨Cu', by linarith, fun h => absurd rfl h⟩
      · exact ⟨H1, by linarith, fun _ => by linarith⟩
  exact ⟨zu, cc⟩

/-- **The next end sees the deep robot.** -/
theorem sight (zf : z ≠ f) (hz : 3 * W < 2 * (p f 1 - q z 1)) : SeesOpaque q u z := by
  obtain ⟨ze, zq, hu1, t, t0, t1, e0, e1⟩ := A.deep zf hz
  obtain ⟨zu, cc⟩ := A.others zf hz
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := A
  have sz := strict z ze zf
  have su := strict u ue uf
  have du0 : 0 < p f 1 - p u 1 := by linarith [hd u ue uf]
  by_contra hns
  obtain ⟨l, lu, lz, ⟨x, x0, x1, a0, a1⟩, -⟩ := StageInside.nearest inj hns
  rw [zq] at a0 a1
  obtain ⟨dz, hdz⟩ : ∃ dz, dz = p f 1 - p z 1 := ⟨_, rfl⟩
  have dz0 : 0 < dz := by rw [hdz, ← zq]; linarith
  have hU1 : 0 < W - (o * p u 0 - o * p f 0) := by linarith
  have hU2 := (rng u uf).2.1
  have dun : 0 < p f 1 - q u 1 := by linarith [flow u uf]
  have lf : l ≠ f := fun h => by
    rw [h, levf] at a1
    nlinarith
  -- the ray from the old end
  have gu : dz * (W - (o * q u 0 - o * p f 0)) ≤ (p f 1 - q u 1) * (W - (o * p z 0 - o * p f 0)) := by
    have k : (p f 1 - p u 1) * (W - (o * q u 0 - o * p f 0)) ≤ (p f 1 - q u 1) * (W - (o * p u 0 - o * p f 0)) := by
      rcases Co.lt_or_eq with h | h
      · exact (fiveDepartureBound_steep (by linarith) (by linarith) hU2 dun Cu Cu').le
      · have h3 : p f 1 - p u 1 = p f 1 - q u 1 := by
          rw [← h, ← Cu] at Cu'
          exact ((pow_left_inj₀ dun.le du0.le two_ne_zero).1 Cu').symm
        rw [h3, h]
    rw [e0, e1, ← hdz] at k
    have k' : t * (dz * (W - (o * q u 0 - o * p f 0))) ≤ t * ((p f 1 - q u 1) * (W - (o * p z 0 - o * p f 0))) := by linarith
    exact le_of_mul_le_mul_left k' t0
  have gl : dz * (W - (o * q l 0 - o * p f 0)) ≤ (p f 1 - q l 1) * (W - (o * p z 0 - o * p f 0)) := by
    have k := mul_le_mul_of_nonneg_left gu (sub_pos.2 x1).le
    have g0 : W - (o * q l 0 - o * p f 0) = (1 - x) * (W - (o * q u 0 - o * p f 0)) + x * (W - (o * p z 0 - o * p f 0)) := by rw [a0]; ring
    have g1 : p f 1 - q l 1 = (1 - x) * (p f 1 - q u 1) + x * dz := by rw [a1, hdz]; ring
    rw [g0, g1]; linarith
  have xl : o * q l 0 < o * p u 0 := by
    exact (cc l lf lz).2.2 lu
  have hl := fiveDepartureBound_steep (rng l lf).1 (by linarith) (by linarith : o * p u 0 - o * p f 0 < W) du0 (cc l lf lz).1 Cu
  rw [e0, e1, ← hdz] at hl
  have hl' : t * ((p f 1 - q l 1) * (W - (o * p z 0 - o * p f 0))) < t * (dz * (W - (o * q l 0 - o * p f 0))) := by linarith
  linarith [lt_of_mul_lt_mul_left hl' t0.le]

/-- The case in which all but `ρ` are on the circle. -/
theorem fixOn (hq : q f = p f) (near : ∀ y, y ≠ f → o * q ρ 0 ≤ o * q y 0) (hρ : W < 2 * (p f 1 - q ρ 1)) {a b : Fin 5} {x : P} (yf : y ≠ f)
    (af : a ≠ f) (bf : b ≠ f) (L : FiveDepartureBoundLand o q y a b x)
    (cc : ∀ j, j ≠ f → j ≠ ρ → (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0))) : False := by
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := id A
  have du0 : 0 < p f 1 - p u 1 := by linarith [hd u ue uf]
  have circ2 : ∀ {j}, (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) → 2 * (p f 1 - q j 1) ≤ W :=
    fun h => fiveDepartureBound_half W0 h
  have ρe : ρ ≠ e := fun h => by rw [h] at hρ; linarith [circ2 E2]
  have ab := L.left.trans L.right
  have yρ : y ≠ ρ := fun h => by have := L.left; rw [h] at this; linarith [near b bf]
  have hlv := L.lev
  have nab : a ≠ b := fun h => by rw [h] at ab; exact lt_irrefl _ ab
  have aρ : a ≠ ρ := fun h => by
    have := circ2 (cc b bf fun h' => nab (h.trans h'.symm))
    rw [← hlv, h] at this; linarith
  have bρ : b ≠ ρ := fun h => by
    have := circ2 (cc a af aρ)
    rw [hlv, h] at this; linarith
  have ca := cc a af aρ
  have cb := cc b bf bρ
  have cy := cc y yf yρ
  have sf : SeesOpaque (q) y f := by
    by_contra hns
    obtain ⟨l, ly, lf, ⟨x, x0, x1, a0, a1⟩, -⟩ := StageInside.nearest inj hns
    rw [hq] at a0 a1
    obtain ⟨g1, g2, g3⟩ := rng l lf
    have k0 : o * q l 0 - o * p f 0 = (1 - x) * (o * q y 0 - o * p f 0) := by rw [a0]; ring
    have k1 : p f 1 - q l 1 = (1 - x) * (p f 1 - q y 1) := by rw [a1]; ring
    rw [k0, k1] at g3
    exact fiveDepartureBound_chord W0 (rng y yf).1 x0 x1 cy g3
  have hy : q y 1 = q a 1 := by
    rcases L.up.lt_or_eq with h | h
    · have := L.top h f (Ne.symm yf) sf
      rw [hq] at this
      linarith [flow a af]
    · exact h
  rw [hy] at cy
  rw [← hlv] at cb
  exact fiveDepartureBound_three ca cy cb (by linarith only [L.left]) (by linarith only [L.right])

/-- The case in which two robots are outside, both behind `u`. -/
theorem fixOut (ρu : ρ ≠ u) (ρf : ρ ≠ f) (near : ∀ y, y ≠ f → o * q ρ 0 ≤ o * q y 0) (hρ : W < 2 * (p f 1 - q ρ 1)) {a b : Fin 5} {x : P} (yu : y ≠ u) (yf : y ≠ f)
    (af : a ≠ f) (bf : b ≠ f) (L : FiveDepartureBoundLand o q y a b x) {g w w' : Fin 5} {t t' : ℝ}
    (ge : g ≠ e) (gf : g ≠ f) (mem : ∀ j, j ≠ f → j ≠ ρ → j = e ∨ j = u ∨ j = g) (ρq : q ρ = p ρ) (gq : q g = p g) (we : w ≠ e) (wf : w ≠ f) (we' : w' ≠ e) (wf' : w' ≠ f)
    (cw : (p f 1 - p w 1) ^ 2 = (o * p w 0 - o * p f 0) * (W - (o * p w 0 - o * p f 0))) (t0 : 0 < t) (t1 : t < 1) (e0 : W - (o * p w 0 - o * p f 0) = t * (W - (o * p ρ 0 - o * p f 0)))
    (e1 : p f 1 - p w 1 = t * (p f 1 - p ρ 1)) (cw' : (p f 1 - p w' 1) ^ 2 = (o * p w' 0 - o * p f 0) * (W - (o * p w' 0 - o * p f 0))) (t0' : 0 < t') (t1' : t' < 1)
    (e0' : W - (o * p w' 0 - o * p f 0) = t' * (W - (o * p g 0 - o * p f 0))) (e1' : p f 1 - p w' 1 = t' * (p f 1 - p g 1)) : False := by
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := id A
  have du0 : 0 < p f 1 - p u 1 := by linarith [hd u ue uf]
  have circ2 : ∀ {j}, (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) → 2 * (p f 1 - q j 1) ≤ W :=
    fun h => fiveDepartureBound_half W0 h
  have ρe : ρ ≠ e := fun h => by rw [h] at hρ; linarith [circ2 E2]
  have ab := L.left.trans L.right
  have yρ : y ≠ ρ := fun h => by have := L.left; rw [h] at this; linarith [near b bf]
  have hlv := L.lev
  have nab : a ≠ b := fun h => by rw [h] at ab; exact lt_irrefl _ ab
  have only : ∀ i, i ≠ e → i ≠ f → (p f 1 - p i 1) ^ 2 = (o * p i 0 - o * p f 0) * (W - (o * p i 0 - o * p f 0)) → i = u := fun i ie jf ci => by
    have k1 : i ≠ ρ := fun h => fiveDepartureBound_notOn W0 (strict ρ ρe ρf).2 cw t0 t1 e0 e1 (h ▸ ci)
    have k2 : i ≠ g := fun h => fiveDepartureBound_notOn W0 (strict g ge gf).2 cw' t0' t1' e0' e1' (h ▸ ci)
    rcases mem i jf k1 with h | h | h
    exacts [absurd h ie, h, absurd h k2]
  rw [only w we wf cw] at e0 e1
  rw [only w' we' wf' cw'] at e0' e1'
  have dρ : 0 < p f 1 - p ρ 1 := by rw [← ρq]; linarith
  have dg : 0 < p f 1 - p g 1 := by linarith [hd g ge gf]
  have dug : p f 1 - q u 1 < p f 1 - p g 1 := by
    have k1 := fiveDepartureBound_rise (by linarith : W < 2 * (o * p u 0 - o * p f 0)) (sub_le_sub_right Co _) du0.le Cu Cu'
    have k2 : p f 1 - p u 1 < p f 1 - p g 1 := by rw [e1']; exact mul_lt_of_lt_one_left dg t1'
    linarith
  have hc : ∀ j, j = e ∨ j = u → 2 * (p f 1 - q j 1) ≤ W := fun j h => by
    rcases h with rfl | rfl
    exacts [circ2 E2, circ2 Cu']
  -- no two of the four are level, but `e` and `g`
  have pairs : ∀ i k, i ≠ f → k ≠ f → q i 1 = q k 1 → o * q i 0 ≠ o * q k 0 → i = e ∨ i = g := fun i k jf kf hl hne => by
    by_contra hno
    push Not at hno
    by_cases iρ : i = ρ
    · rw [iρ] at hl hne
      by_cases kg : k = g
      · rw [kg, ρq, gq] at hl hne
        have d1 : t * (p f 1 - p ρ 1) = t' * (p f 1 - p ρ 1) := by rw [← e1, hl, ← e1']
        have tt := mul_right_cancel₀ dρ.ne' d1
        rw [← tt] at e0'
        have := mul_left_cancel₀ t0.ne' (e0.symm.trans e0')
        exact hne (by linarith)
      · by_cases kρ : k = ρ
        · rw [kρ] at hne; exact hne rfl
        · have := hc k (by rcases mem k kf kρ with h | h | h; exacts [Or.inl h, Or.inr h, absurd h kg])
          rw [← hl] at this; linarith
    · have iu : i = u := by rcases mem i jf iρ with h | h | h; exacts [absurd h hno.1, h, absurd h hno.2]
      rw [iu] at hl hne
      by_cases kρ : k = ρ
      · have := hc u (Or.inr rfl)
        rw [hl, kρ] at this; linarith
      rcases mem k kf kρ with h | h | h
      · rw [h] at hl hne
        rw [← hl] at E2
        exact hne (by linarith [fiveDepartureBound_same E2 Cu' E1 (by linarith)])
      · rw [h] at hne; exact hne rfl
      · rw [h, gq] at hl; linarith
  have ha := pairs a b af bf hlv ab.ne'
  have hb := pairs b a bf af hlv.symm ab.ne
  have hy : y = e ∨ y = g := by rcases mem y yf yρ with h | h | h; exacts [Or.inl h, absurd h yu, Or.inr h]
  have ya := L.ja
  have yb := L.jb
  rcases ha with h | h <;> rcases hb with h' | h' <;> rcases hy with h'' | h'' <;> rw [h, h''] at ya <;> rw [h', h''] at yb <;> rw [h, h'] at nab <;>
    first | exact ya rfl | exact yb rfl | exact nab rfl

/-- **Nobody can land if the robot next to the end that rests is deeper than half the width.** -/
theorem fix (hq : q f = p f) (ρu : ρ ≠ u) (ρf : ρ ≠ f) (near : ∀ y, y ≠ f → o * q ρ 0 ≤ o * q y 0) (hρ : W < 2 * (p f 1 - q ρ 1)) {a b : Fin 5} {x : P} (yu : y ≠ u) (yf : y ≠ f)
    (af : a ≠ f) (bf : b ≠ f) (L : FiveDepartureBoundLand o q y a b x) : False := by
  obtain ⟨W0, inj, levf, ef, h1, h2, ue, uf, strict, hd, flow, hx, hY1, ch, sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩ := id A
  have du0 : 0 < p f 1 - p u 1 := by linarith [hd u ue uf]
  have circ2 : ∀ {j}, (p f 1 - q j 1) ^ 2 = (o * q j 0 - o * p f 0) * (W - (o * q j 0 - o * p f 0)) → 2 * (p f 1 - q j 1) ≤ W :=
    fun h => fiveDepartureBound_half W0 h
  have ρe : ρ ≠ e := fun h => by rw [h] at hρ; linarith [circ2 E2]
  obtain ⟨ρq, w, we, wf, cw, t, t0, t1, e0, e1⟩ := (M ρ ρe ρf).2.resolve_left fun h => by linarith [circ2 h.2.1]
  have ab := L.left.trans L.right
  have yρ : y ≠ ρ := fun h => by have := L.left; rw [h] at this; linarith [near b bf]
  have hlv := L.lev
  have nab : a ≠ b := fun h => by rw [h] at ab; exact lt_irrefl _ ab
  -- the fifth robot
  obtain ⟨g, ge, gf, gu, gρ⟩ : ∃ g, g ≠ e ∧ g ≠ f ∧ g ≠ u ∧ g ≠ ρ := by
    by_contra hno
    push Not at hno
    have h' := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ {e, f, u, ρ} from fun j _ => by
      by_cases k1 : j = e
      · simp [k1]
      by_cases k2 : j = f
      · simp [k2]
      by_cases k3 : j = u
      · simp [k3]
      · simp [hno j k1 k2 k3])
    have := h'.trans (Finset.card_le_four)
    simp at this
  have mem : ∀ j, j ≠ f → j ≠ ρ → j = e ∨ j = u ∨ j = g := fun j jf jρ => by
    by_contra hno
    push Not at hno
    exact fiveDepartureBound_six ef.symm ue uf ρe ρf ρu ge gf gu gρ hno.1 jf hno.2.1 jρ hno.2.2
  rcases (M g ge gf).2 with ⟨-, G1, -⟩ | ⟨gq, w', we', wf', cw', t', t0', t1', e0', e1'⟩
  · refine A.fixOn hq near hρ yf af bf L fun j jf jρ => ?_
    rcases mem j jf jρ with h' | h' | h' <;> rw [h']
    exacts [E2, Cu', G1]
  · exact A.fixOut ρu ρf near hρ yu yf af bf L ge gf mem ρq gq we wf we' wf' cw t0 t1 e0 e1 cw' t0' t1' e0' e1'

end FiveDepartureBoundFacts

/-- **The places just after a round in which only `e` goes in**, before the full semicircle. -/
theorem fiveDepartureBound_afterOne (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∃ u, FiveAfterBothNext o (c r) e f u ∧ FiveDepartureBoundAfter o (o * c r e 0 - o * c r f 0) (c r) (c (r + 1)) e f u := by
  obtain ⟨W, hW⟩ : ∃ W, W = o * c r e 0 - o * c r f 0 := ⟨_, rfl⟩
  obtain ⟨M, h, h1, h2, hh, hx⟩ := fiveDepartureBound_mids hχ hr H he hW
  obtain ⟨u, U, hu⟩ := fiveAfterBoth_one hχ hr H he
  have W0 : 0 < W := by linarith [H.lt]
  have lev := H.lev
  have ef := H.ne.symm
  have strict := fun j (je : j ≠ e) (jf : j ≠ f) => H.strict je jf
  have hd := fun j (je : j ≠ e) (jf : j ≠ f) => H.low j je jf
  obtain ⟨-, flow⟩ := fiveDepartures_one hχ hr H he hf
  have wd : c (r + 1) f = c r f ∨ (c (r + 1) f 1 = c r f 1 ∧ 3 * W ≤ o * c r f 0 - o * c (r + 1) f 0) := by
    refine (fiveBills_end hχ hr (Pair.swap H) (by linarith)).imp id fun h => ⟨h.1, ?_⟩
    have := h.2.1; unfold fiveFarWidth at this; linarith
  have levf : c (r + 1) f 1 = c r f 1 := by rcases wd with h | h; exacts [by rw [h], h.1]
  rw [levf] at flow
  have m2 : 2 ≤ m := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at he; exact fiveDepartureBound_colours (hr.inj r) H hs he
  have hsl := (fiveDepartureCount_slope m2).2
  -- the end that went in
  obtain ⟨E1, E2⟩ : W < 2 * (o * c (r + 1) e 0 - o * c r f 0) ∧ (c r f 1 - c (r + 1) e 1) ^ 2 = (o * c (r + 1) e 0 - o * c r f 0) * (W - (o * c (r + 1) e 0 - o * c r f 0)) := by
    obtain ⟨s, hs, es⟩ := hr.step r
    have E := fiveInside_lands (m := m) (col := col) (χ := χ) (hr.inj r) H (τ := σ r) hs (by rw [← es]; exact he)
    rw [← es] at E
    refine ⟨by linarith [E.1], ?_⟩
    rw [lev, show (c r e 1 - c (r + 1) e 1) ^ 2 = (c (r + 1) e 1 - c r e 1) ^ 2 by ring, E.2.2, hW]; ring
  -- the heir place
  obtain ⟨D, hD⟩ : ∃ D, D = c r f 1 - c r h 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = o * c r h 0 - o * c r f 0 := ⟨_, rfl⟩
  have hY1 : W < 2 * Y := by linarith
  have hY2 : Y < W := by linarith [(strict h h1 h2).2]
  have D0 : 0 < D := by rw [hD, lev]; linarith [hd h h1 h2]
  have eD : D ^ 2 = Y * (W - Y) ∧ 2 * D ≤ 3 * (W - Y) := by
    obtain ⟨g1, g2⟩ := hh
    unfold fiveFarWidth at g1 g2
    rw [← hW] at g1 g2
    have k1 : Y = W / 2 * (1 + Real.cos (brk m)) := by rw [hY]; linarith
    have k2 : D = W / 2 * Real.sin (brk m) := by rw [hD, lev]; linarith
    constructor
    · rw [k1, k2]; have := Real.sin_sq_add_cos_sq (brk m); linear_combination W ^ 2 / 4 * this
    · rw [k1, k2]; nlinarith
  obtain ⟨eD, sD⟩ := eD
  -- the next end
  have Mu := (M u U.ne U.nf).2
  have cu0 : ∀ j, j ≠ e → j ≠ f → j ≠ u → o * c r j 0 < o * c r u 0 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at he
    exact (fiveAfterBoth_next (hr.inj r) H (fiveAfterBoth_sight hχ (hr.inj r) H hs he) U).2
  have xh : o * c r h 0 ≤ o * c r u 0 := U.le h h1 h2
  obtain ⟨Cu, Cu', Cl, Co, -⟩ := Mu.resolve_right fun ⟨_, w, we, wf, _, t, t0, t1, e0, _⟩ => by
    have a := U.le w we wf
    have b := (strict u U.ne U.nf).2
    have : 0 < W - (o * c r u 0 - o * c r f 0) := by linarith
    nlinarith
  have Co := Co (by linarith)
  have du0 : 0 < c r f 1 - c r u 1 := by rw [lev]; linarith [hd u U.ne U.nf]
  have rangeE := fiveDepartureBound_arcRange W0 E2 (by linarith [flow e ef])
  have rng : ∀ j, j ≠ f → 0 < o * c (r + 1) j 0 - o * c r f 0 ∧ o * c (r + 1) j 0 - o * c r f 0 < W ∧
      (o * c (r + 1) j 0 - o * c r f 0) * (W - (o * c (r + 1) j 0 - o * c r f 0)) ≤ (c r f 1 - c (r + 1) j 1) ^ 2 := fun j jf => by
    by_cases je : j = e
    · rw [je]; exact ⟨rangeE.1, rangeE.2, E2.ge⟩
    obtain ⟨k0, k⟩ := M j je jf
    rcases k with ⟨-, k1, k2, -⟩ | ⟨k1, -⟩
    · obtain ⟨g1, g2⟩ := fiveDepartureBound_arcRange W0 k1 (by linarith)
      exact ⟨g1, g2, k1.ge⟩
    · rw [k1]
      obtain ⟨g1, g2⟩ := strict j je jf
      exact ⟨by linarith, by linarith, by linarith⟩
  have fout : o * c (r + 1) f 0 ≤ o * c r f 0 := hf
  have A : FiveDepartureBoundFacts o W (c r) (c (r + 1)) e f u h := ⟨W0, hr.inj (r + 1), levf, ef, h1, h2, U.ne, U.nf,
    fun j je jf => by obtain ⟨g1, g2⟩ := strict j je jf; exact ⟨by linarith, by linarith⟩, fun j je jf => by rw [lev]; exact hd j je jf, flow, hx, by linarith, by rw [← hD, ← hY]; exact eD,
    by rw [← hD, ← hY]; exact sD, E1, E2, cu0, xh, Cu, Cu', Co, M, rng⟩
  refine ⟨u, U, ?_⟩
  rw [← hW]
  refine ⟨⟨H.ho, fun j jf => Or.inl (by linarith [(rng j jf).1]), (hu u).2 rfl, fun j jf => by rw [levf]; exact flow j jf, U.nf⟩, W0, levf, wd.imp id fun h => h.2, U.ne.symm, ef, rng, E2, Cu',
    E1, by linarith, ?_⟩
  by_cases hdeep : ∃ z, z ≠ f ∧ 3 * W < 2 * (c r f 1 - c (r + 1) z 1)
  · right
    obtain ⟨z, zf, hz⟩ := hdeep
    obtain ⟨zu, cc⟩ := A.others zf hz
    exact ⟨z, zf, zu, hz, A.sight zf hz, fun j jf jz => ⟨(cc j jf jz).1, (cc j jf jz).2.1⟩⟩
  · left
    push Not at hdeep
    exact ⟨hdeep, fun hq ρ ρu ρf near hρ y a b x yu yf af bf L => A.fix hq ρu ρf near hρ yu yf af bf L⟩

end OneRound

/-! ## Both ends go in -/

section BothEnds

variable {m : ℕ} {col : Fin 5 → Fin m} {o R μ l : ℝ} {p q : Config 5} {e f u u' h h' j y z : Fin 5} {χ : Choice} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {r w T : ℕ} {τ : Set (Fin 5)}
  {s : Fin 5 → ℝ}

/-- **The places just after a round in which both ends go in**: `R` is the radius of the old circle, `μ` its middle column, `l` the level of the old ends.  `u`, `u'` were on the heir places, `z` is on
the middle column, `e`, `f` are the old ends. -/
structure FiveDepartureBoundTwin (m : ℕ) (o R μ l : ℝ) (q : Config 5) (u u' z e f : Fin 5) : Prop where
  ho : o = 1 ∨ o = -1
  R0 : 0 < R
  all : ∀ j, j = u ∨ j = u' ∨ j = z ∨ j = e ∨ j = f
  ne : u ≠ u'
  out : Outer o q u
  out' : Outer (-o) q u'
  cu : (l - q u 1) ^ 2 = R ^ 2 - (o * q u 0 - μ) ^ 2
  du : 0 < l - q u 1
  bu : R * Real.cos (brk m) ≤ o * q u 0 - μ
  tu : 3 * (o * q u 0 - μ) ≤ R * (1 + 2 * Real.cos (brk m))
  cu' : (l - q u' 1) ^ 2 = R ^ 2 - (μ - o * q u' 0) ^ 2
  du' : 0 < l - q u' 1
  bu' : R * Real.cos (brk m) ≤ μ - o * q u' 0
  tu' : 3 * (μ - o * q u' 0) ≤ R * (1 + 2 * Real.cos (brk m))
  z0 : o * q z 0 = μ
  z1 : (1 - Real.cos (brk m)) * (l - q z 1) = R * Real.sin (brk m)
  ce : (l - q e 1) ^ 2 = R ^ 2 - (o * q e 0 - μ) ^ 2
  de : 0 < l - q e 1
  be : 0 < o * q e 0 - μ
  te : o * q e 0 - μ < R * Real.cos (brk m)
  cf : (l - q f 1) ^ 2 = R ^ 2 - (μ - o * q f 0) ^ 2
  df : 0 < l - q f 1
  bf : 0 < μ - o * q f 0
  tf : μ - o * q f 0 < R * Real.cos (brk m)

theorem FiveDepartureBoundTwin.mirror (A : FiveDepartureBoundTwin m o R μ l q u u' z e f) : FiveDepartureBoundTwin m (-o) R (-μ) l q u' u z f e where
  ho := fiveInside_neg A.ho
  R0 := A.R0
  all := fun j => by rcases A.all j with h | h | h | h | h <;> simp [h]
  ne := A.ne.symm
  out := A.out'
  out' := by rw [neg_neg]; exact A.out
  cu := by rw [A.cu']; ring
  du := A.du'
  bu := by linarith [A.bu']
  tu := by linarith [A.tu']
  cu' := by rw [A.cu]; ring
  du' := A.du
  bu' := by linarith [A.bu]
  tu' := by linarith [A.tu]
  z0 := by linarith [A.z0]
  z1 := A.z1
  ce := by rw [A.cf]; ring
  de := A.df
  be := by linarith [A.bf]
  te := by linarith [A.tf]
  cf := by rw [A.ce]; ring
  df := A.de
  bf := by linarith [A.be]
  tf := by linarith [A.te]

/-- How deep a place of the circle is at the distance `x` of the middle column, at least. -/
theorem fiveDepartureBound_arcDeep {R x d t : ℝ} (hd : d ^ 2 = R ^ 2 - x ^ 2) (d0 : 0 < d) (x0 : 0 ≤ x) (ht : x * (1 + t ^ 2) ≤ 2 * t * R) : R - t * x ≤ d :=
  (abs_le_of_sq_le_sq' (by rw [hd]; nlinarith) d0.le).2

theorem fiveDepartureBound_arcTop {R x d : ℝ} (R0 : 0 < R) (hd : d ^ 2 = R ^ 2 - x ^ 2) : d ≤ R := (abs_le_of_sq_le_sq' (by rw [hd]; nlinarith [sq_nonneg x]) R0.le).2

/-- Nearer to the middle column is deeper. -/
theorem fiveDepartureBound_arcLess {R x x' d d' : ℝ} (hd : d ^ 2 = R ^ 2 - x ^ 2) (hd' : d' ^ 2 = R ^ 2 - x' ^ 2) (h1 : 0 < d) (x0 : 0 ≤ x) (h : x < x') : d' < d := by
  by_contra hno
  have h2 := pow_lt_pow_left₀ h x0 two_ne_zero
  have := pow_le_pow_left₀ h1.le (not_lt.1 hno) 2
  linarith

/-- The robot on the middle column, against a place of the circle. -/
theorem fiveDepartureBound_middle {R x d Z k t : ℝ} (R0 : 0 < R) (hd : d ^ 2 = R ^ 2 - x ^ 2) (d0 : 0 < d) (hx : R * k ≤ x) (xR : x ≤ R) (k1 : k < 1) (kt : t ^ 2 + k ^ 2 = 1)
    (hZ : (1 - k) * Z = R * t) (ht : 2 * t ≤ 3 * (1 - k)) (k0 : 0 < k) : 2 * (Z - d) ≤ 3 * x := by
  have h1 : 0 < 1 - k := by linarith
  -- the chord to the end
  have h2 : t * (R - x) ≤ (1 - k) * d := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, hd]
    have : 0 ≤ (R - x) * (1 - k) * (2 * (x - R * k)) := by have := sub_nonneg.2 xR; have := sub_nonneg.2 hx; positivity
    have e : t ^ 2 = (1 - k) * (1 + k) := by linarith
    rw [e]; nlinarith
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h3 : (1 - k) * (2 * (Z - d)) ≤ (1 - k) * (3 * x) := by nlinarith
  exact le_of_mul_le_mul_left h3 h1

theorem FiveDepartureBoundTwin.facts (A : FiveDepartureBoundTwin m o R μ l q u u' z e f) (hm : 2 ≤ m) :
    2 * (o * q u 0 - μ) ≤ 3 / 2 * R ∧ 2 * (μ - o * q u' 0) ≤ 3 / 2 * R ∧ 0 < o * q u 0 - μ ∧ 0 < μ - o * q u' 0 ∧ R < l - q z 1 ∧ 2 * (q u 1 - q z 1) ≤ 3 * (o * q u 0 - μ) ∧
      2 * (q u' 1 - q z 1) ≤ 3 * (μ - o * q u' 0) ∧ q e 1 < q u 1 ∧ q f 1 < q u 1 ∧ q e 1 < q u' 1 ∧ q f 1 < q u' 1 := by
  obtain ⟨s1, s2, c0, c1⟩ := fiveDepartureBound_sinTwo hm
  obtain ⟨t1, t2⟩ := fiveDepartureCount_slope hm
  have hsc := Real.sin_sq_add_cos_sq (brk m)
  have R0 := A.R0
  have k := mul_pos R0 c0
  have k' : R * Real.cos (brk m) < R * (1 / 2) := mul_lt_mul_of_pos_left c1 R0
  have a1 := A.tu
  have a2 := A.tu'
  have b1 := A.bu
  have b2 := A.bu'
  have g1 := fiveDepartureBound_middle R0 A.cu A.du A.bu (by linarith) (by linarith) hsc A.z1 t2 c0
  have g2 := fiveDepartureBound_middle R0 A.cu' A.du' A.bu' (by linarith) (by linarith) hsc A.z1 t2 c0
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · by_contra hno
    have h1 : (1 - Real.cos (brk m)) * (l - q z 1) ≤ (1 - Real.cos (brk m)) * R := mul_le_mul_of_nonneg_left (not_lt.1 hno) (by linarith)
    rw [A.z1] at h1
    have := mul_lt_mul_of_pos_left t1 R0
    linarith
  · linarith [fiveDepartureBound_arcLess A.ce A.cu A.de A.be.le (by linarith [A.te])]
  · linarith [fiveDepartureBound_arcLess A.cf A.cu A.df A.bf.le (by linarith [A.tf])]
  · linarith [fiveDepartureBound_arcLess A.ce A.cu' A.de A.be.le (by linarith [A.te])]
  · linarith [fiveDepartureBound_arcLess A.cf A.cu' A.df A.bf.le (by linarith [A.tf])]

/-- **The two next ends are level at once.** -/
theorem FiveDepartureBoundTwin.level (A : FiveDepartureBoundTwin m o R μ l q u u' z e f) (hm : 2 ≤ m) (hl : q u 1 = q u' 1) : ∃ a b, FiveDepartureBoundInv m q a b := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := A.facts hm
  obtain ⟨s1, s2, c0, c1⟩ := fiveDepartureBound_sinTwo hm
  have R0 := A.R0
  have eq : o * q u 0 - μ = μ - o * q u' 0 := by
    have h1 := A.cu; have h2 := A.cu'
    rw [hl] at h1
    exact (pow_left_inj₀ f3.le f4.le two_ne_zero).1 (by linarith)
  have hz : q z 1 < q u 1 := by linarith [fiveDepartureBound_arcTop R0 A.cu]
  have H : Pair o q u u' := ⟨A.ho, A.out, A.out', by linarith, hl.symm, fun j ju ju' => by
    rcases A.all j with h | h | h | h | h
    exacts [absurd h ju, absurd h ju', by rw [h]; exact hz, by rw [h]; exact f8, by rw [h]; exact f9]⟩
  have hd := fiveDepartureBound_arcDeep (t := Real.sin (brk m)) A.cu A.du f3.le (by
    have h1 : (o * q u 0 - μ) * (1 + Real.sin (brk m) ^ 2) ≤ (o * q u 0 - μ) * 2 := mul_le_mul_of_nonneg_left (by nlinarith) f3.le
    have h2 := mul_le_mul_of_nonneg_right s1 R0.le
    linarith)
  have hW : o * q u 0 - o * q u' 0 = 2 * (o * q u 0 - μ) := by linarith
  refine fiveDepartureBound_inv H z (fun j ju ju' jz => ?_) fun _ _ => ⟨by linarith, fun hC h => ?_⟩
  · rw [hW, ← hl]
    have k1 : ∀ d, d ≤ R → d ≠ R → 2 * (q u 1 - (l - d)) < 2 * (o * q u 0 - μ) * Real.sin (brk m) := fun d h h' => by
      have := lt_of_le_of_ne h h'
      linarith
    have lt : ∀ {x d : ℝ}, d ^ 2 = R ^ 2 - x ^ 2 → 0 < x → d < R := fun {x d} h hx => by
      refine lt_of_le_of_ne (fiveDepartureBound_arcTop R0 h) fun h' => ?_
      rw [h'] at h
      have := pow_pos hx 2
      linarith
    rcases A.all j with h | h | h | h | h
    · exact absurd h ju
    · exact absurd h ju'
    · exact absurd h jz
    · rw [h]; linarith [lt A.ce A.be]
    · rw [h]; linarith [lt A.cf A.bf]
  · rw [hW] at h
    rw [A.z0, ← eq] at hC
    have h1 : q u' 1 - q z 1 = o * q u 0 - μ := (pow_left_inj₀ (by linarith) f3.le two_ne_zero).1 (by rw [hC]; ring)
    rw [h1] at h
    nlinarith

/-- **`u'` is higher**: `u` climbs, and the invariant holds at the next pair. -/
theorem FiveDepartureBoundTwin.uneven (A : FiveDepartureBoundTwin m o R μ l (c r) u u' z e f) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hm : 2 ≤ m) (hl : c r u 1 < c r u' 1)
    (hv : ∃ v, r ≤ v ∧ c v u 1 = c v u' 1) : ∃ v a b, r ≤ v ∧ FiveDepartureBoundInv m (c v) a b ∧ ∀ k, r ≤ k → k < v → ¬ Departure (c k) (c (k + 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := A.facts hm
  obtain ⟨s1, s2, c0, c1⟩ := fiveDepartureBound_sinTwo hm
  have R0 := A.R0
  have hz : c r z 1 < c r u' 1 := by linarith [fiveDepartureBound_arcTop R0 A.cu']
  have S : FiveDepartureBoundState o (c r) u' u := ⟨A.ho, A.out', A.out, fun j ju' => by
    rcases A.all j with h | h | h | h | h
    exacts [by rw [h]; exact hl, absurd h ju', by rw [h]; exact hz, by rw [h]; exact f10, by rw [h]; exact f11], A.ne⟩
  obtain ⟨w, P⟩ := fiveDepartureBound_phase hχ hr S hv
  have hw := P.le
  refine ⟨w + 1, ?_⟩
  obtain ⟨-, hlast⟩ := P.last hr
  obtain ⟨ew, ew1, ew2⟩ := P.ends w P.le (by omega)
  obtain ⟨ev, -, -⟩ := P.ends (w + 1) (by omega) le_rfl
  obtain ⟨V, hV⟩ : ∃ V, V = o * c (w + 1) u 0 - o * c (w + 1) u' 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = o * c w u 0 - o * c r u' 0 := ⟨_, rfl⟩
  have hl0 : 4 * X ≤ V := by
    have := hlast u (Or.inl rfl)
    have h2 := (P.state w P.le le_rfl).low u S.ne
    rw [← hV, ew, ← hX] at this
    rw [ew] at h2; linarith
  have hXu : μ - o * c r u' 0 < X := by linarith
  have hd := fiveDepartureBound_arcDeep (t := 1) A.cu' A.du' f4.le (by linarith)
  -- the depth of the others at the start
  have hD : ∀ j, j ≠ u' → j ≠ z → c r u' 1 - c r j 1 ≤ μ - o * c r u' 0 := fun j ju' jz => by
    rcases A.all j with h | h | h | h | h
    · rw [h]; linarith [fiveDepartureBound_arcTop R0 A.cu]
    · exact absurd h ju'
    · exact absurd h jz
    · rw [h]; linarith [fiveDepartureBound_arcTop R0 A.ce]
    · rw [h]; linarith [fiveDepartureBound_arcTop R0 A.cf]
  have fu : f ≠ u := fun h => by have := A.bf; rw [h] at this; linarith
  have fu' : f ≠ u' := fun h => by rw [h] at f11; exact lt_irrefl _ f11
  have fz : f ≠ z := fun h => by have := A.bf; rw [h, A.z0] at this; linarith
  have dep := (P.depth (M := μ - o * c r u' 0) fu fu' (fun y yu' => by
    rcases A.all y with h | h | h | h | h
    · rw [h]; linarith [A.bf]
    · exact absurd h yu'
    · rw [h, A.z0]; linarith [A.bf]
    · rw [h]; linarith [A.bf, A.be]
    · rw [h]) (hD u A.ne (fun h => by rw [h, A.z0] at f3; linarith)) (hD f fu' fz) (w + 1) (by omega) le_rfl).2.2
  rw [← hX] at dep
  have inv : ∃ a b, FiveDepartureBoundInv m (c (w + 1)) a b := by
    refine fiveDepartureBound_inv P.pair u (fun j ju ju' _ => ?_) fun h => absurd rfl h
    rw [← hV, ev]
    have : 12 / 13 * V ≤ V * Real.sin (brk m) := by nlinarith
    rcases dep j ju' ju with h | h
    · rw [h]
      by_cases jz : j = z
      · rw [jz]; linarith
      · linarith [hD j ju' jz]
    · linarith
  obtain ⟨a, b, I⟩ := inv
  exact ⟨a, b, by omega, I, fun k h1 h2 => (P.step k h1 (by omega)).quiet⟩

/-- The next end is the robot of a heir place that is further out than the others. -/
theorem fiveDepartureBound_isHeir (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (he : o * step5 χ 5 m col τ s p e 0 < o * p e 0)
    (U : FiveAfterBothNext o p e f u) (he1 : h ≠ e) (hf1 : h ≠ f) (rest : ∀ j, j ≠ e → j ≠ f → j ≠ h → o * p j 0 < o * p h 0) : u = h := by
  by_contra hne
  have := (fiveAfterBoth_next hp H (fiveAfterBoth_sight hχ hp H hs he) U).2 h he1 hf1 (Ne.symm hne)
  linarith [rest u U.ne U.nf hne]

/-- **The places just after a round in which both ends go in**, before the full semicircle; `hv`: the two next ends come to one level. -/
theorem fiveDepartureBound_afterBoth (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c r f 0 < o * c (r + 1) f 0)
    (nC : ¬ Circle (c r)) : ∃ u u' z, FiveDepartureBoundTwin m o ((o * c r e 0 - o * c r f 0) / 2) ((o * c r e 0 + o * c r f 0) / 2) (c r f 1) (c (r + 1)) u u' z e f ∧
      ∃ v, r + 1 ≤ v ∧ c v u 1 = c v u' 1 := by
  have H' := Pair.swap H
  have hf' : -o * c (r + 1) f 0 < -o * c r f 0 := by linarith
  have lev := H.lev
  have W0 : 0 < o * c r e 0 - o * c r f 0 := by linarith [H.lt]
  obtain ⟨s, hs, es⟩ := hr.step r
  have hp := hr.inj r
  have he0 := he
  have hf0 := hf
  have hf0' := hf'
  rw [es] at he0 hf0 hf0'
  have hm := fiveDepartureBound_colours hp H hs he0
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos (show 0 < m by omega)
  obtain ⟨h, h', z, G, G', K, K', z0, z1⟩ := fiveDepartureCount_apex hχ hp H hs he0 hf0 nC
  obtain ⟨g1, g2⟩ := G
  obtain ⟨g1', g2'⟩ := G'
  unfold fiveFarWidth at g1 g2 g1' g2' z1
  have k0 := mul_pos W0 c0
  have hhz : o * c r z 0 < o * c r h 0 := by linarith
  have hhz' : o * c r h' 0 < o * c r z 0 := by linarith
  have hh' : h ≠ h' := fun k => by rw [k] at hhz; linarith
  have zh : z ≠ h := fun k => by rw [k] at hhz; exact lt_irrefl _ hhz
  have zh' : z ≠ h' := fun k => by rw [k] at hhz'; exact lt_irrefl _ hhz'
  have ef := H.ne.symm
  have all : ∀ j, j = h ∨ j = h' ∨ j = z ∨ j = e ∨ j = f := fun j => by
    by_contra hno
    push Not at hno
    exact fiveDepartureBound_six ef.symm K.we K.wf K'.wf K'.we hh'.symm K.ze K.zf zh zh' hno.2.2.2.1 hno.2.2.2.2 hno.1 hno.2.1 hno.2.2.1
  have isU : ∀ u, FiveAfterBothNext o (c r) e f u → u = h := fun u U => fiveDepartureBound_isHeir hχ hp H hs he0 U K.we K.wf fun j je jf jh => by
    rcases all j with k | k | k | k | k
    exacts [absurd k jh, by rw [k]; linarith, by rw [k]; exact hhz, absurd k je, absurd k jf]
  have isU' : ∀ u, FiveAfterBothNext (-o) (c r) f e u → u = h' := fun u U => fiveDepartureBound_isHeir hχ hp H' hs hf0' U K'.we K'.wf fun j jf je jh => by
    rcases all j with k | k | k | k | k
    exacts [by rw [k]; linarith, absurd k jh, by rw [k]; linarith, absurd k je, absurd k jf]
  obtain ⟨u, u', U, U', -, O, O'⟩ := fiveAfterBoth_who hχ hr H he hf
  have O := (O u).2 rfl
  have O' := (O' u').2 rfl
  rw [isU u U] at O
  rw [isU' u' U'] at O'
  obtain ⟨u, u', v, U, U', hv, P, -, -⟩ := fiveDepartureCount_both hχ hr H he hf
  rw [isU u U, isU' u' U'] at P
  obtain ⟨M, i, i1, i2, ⟨i3, -⟩, i5⟩ := fiveDepartureBound_mids hχ hr H he rfl
  obtain ⟨M', i', i1', i2', ⟨i3', -⟩, i5'⟩ := fiveDepartureBound_mids hχ hr H' hf' rfl
  unfold fiveFarWidth at i3 i3'
  -- the robots of the heir places
  have hsc := Real.sin_sq_add_cos_sq (brk m)
  have on : (c r f 1 - c r h 1) ^ 2 = (o * c r h 0 - o * c r f 0) * (o * c r e 0 - o * c r f 0 - (o * c r h 0 - o * c r f 0)) := by
    rw [g2, g1, lev]; linear_combination (o * c r e 0 - o * c r f 0) ^ 2 / 4 * hsc
  have on' : (c r e 1 - c r h' 1) ^ 2 = (-o * c r h' 0 - -o * c r e 0) * (-o * c r f 0 - -o * c r e 0 - (-o * c r h' 0 - -o * c r e 0)) := by
    rw [g2', g1', lev]; linear_combination (o * c r e 0 - o * c r f 0) ^ 2 / 4 * hsc
  have hse := H.strict K.we K.wf
  have hse' := H'.strict K'.we K'.wf
  obtain ⟨-, H1, H2, H3, H4⟩ := (M h K.we K.wf).2.resolve_right fun ⟨_, w, we, wf, cw, t', t0', t1', e0', e1'⟩ =>
    fiveDepartureBound_notOn W0 (by linarith) cw t0' t1' e0' e1' on
  obtain ⟨-, H1', H2', H3', H4'⟩ := (M' h' K'.we K'.wf).2.resolve_right fun ⟨_, w, we, wf, cw, t', t0', t1', e0', e1'⟩ =>
    fiveDepartureBound_notOn (by linarith : 0 < -o * c r f 0 - -o * c r e 0) (by linarith) cw t0' t1' e0' e1' on'
  have H3 := H3 (by linarith)
  have H3' := H3' (by linarith)
  have H4 := H4 e hse.2
  have H4' := H4' f hse'.2
  -- the fifth robot
  have zq : c (r + 1) z = c r z := by rw [es]; exact fiveDepartureBound_outRest hχ hp H rfl hs K.ze K.zf K.out
  -- the old ends
  have E := fiveInside_lands (m := m) (col := col) (χ := χ) hp H (τ := σ r) hs he0
  have E' := fiveInside_lands (m := m) (col := col) (χ := χ) hp H' (τ := σ r) hs hf0'
  rw [← es] at E E'
  obtain ⟨E1, E2, E3⟩ := E
  obtain ⟨E1', E2', E3'⟩ := E'
  refine ⟨h, h', z, ⟨H.ho, by linarith, all, hh', O, O', ?_, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith, by rw [zq]; linarith, by rw [zq, lev]; linarith,
    ?_, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith⟩, v, hv, P.lev.symm⟩
  · rw [H1]; ring
  · rw [lev, H1']; ring
  · rw [lev, show (c r e 1 - c (r + 1) e 1) ^ 2 = (c (r + 1) e 1 - c r e 1) ^ 2 by ring, E3]; ring
  · rw [show (c r f 1 - c (r + 1) f 1) ^ 2 = (c (r + 1) f 1 - c r f 1) ^ 2 by ring, E3']; ring

end BothEnds

/-! ## At most one round with a Departure -/

section Bound

variable {m : ℕ} {col : Fin 5 → Fin m} {o : ℝ} {e f : Fin 5} {χ : Choice} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {r x T : ℕ}

/-- **Only `e` goes in: the invariant holds at the next pair**, and there is no Departure before it. -/
theorem fiveDepartureBound_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∃ v a b, r + 1 ≤ v ∧ FiveDepartureBoundInv m (c v) a b ∧ ∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1)) := by
  have hm : 2 ≤ m := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at he; exact fiveDepartureBound_colours (hr.inj r) H hs he
  obtain ⟨u, U, A⟩ := fiveDepartureBound_afterOne hχ hr H he hf
  obtain ⟨u1, v, U1, hv, P, -, -⟩ := fiveDepartureCount_one hχ hr H he hf
  have : u1 = u := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at he
    by_contra hne
    have h1 := (fiveAfterBoth_next (hr.inj r) H (fiveAfterBoth_sight hχ (hr.inj r) H hs he) U).2 u1 U1.ne U1.nf hne
    linarith [U1.le u U.ne U.nf]
  rw [this] at P
  obtain ⟨w, F⟩ := fiveDepartureBound_phase hχ hr A.state ⟨v, hv, P.lev.symm⟩
  obtain ⟨a, b, I⟩ := A.next hr hm F
  exact ⟨w + 1, a, b, by have := F.le; omega, I, fun k h1 h2 => (F.step k h1 (by omega)).quiet⟩

/-- **Both ends go in: the invariant holds at the next pair**, and there is no Departure before it. -/
theorem fiveDepartureBound_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c r f 0 < o * c (r + 1) f 0)
    (nC : ¬ Circle (c r)) : ∃ v a b, r + 1 ≤ v ∧ FiveDepartureBoundInv m (c v) a b ∧ ∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1)) := by
  have hm : 2 ≤ m := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at he; exact fiveDepartureBound_colours (hr.inj r) H hs he
  obtain ⟨u, u', z, A, v, hv, hl⟩ := fiveDepartureBound_afterBoth hχ hr H he hf nC
  rcases lt_trichotomy (c (r + 1) u 1) (c (r + 1) u' 1) with h | h | h
  · exact A.uneven hχ hr hm h ⟨v, hv, hl⟩
  · obtain ⟨a, b, I⟩ := A.level hm h
    exact ⟨r + 1, a, b, le_rfl, I, fun k h1 h2 => by omega⟩
  · exact A.mirror.uneven hχ hr hm h ⟨v, hv, hl.symm⟩

/-- **After a round with a Departure from a pair, before the full semicircle, the invariant holds at the next pair.** -/
theorem fiveDepartureBound_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hd : Departure (c r) (c (r + 1))) (nC : ¬ Circle (c r)) :
    ∃ v a b, r + 1 ≤ v ∧ FiveDepartureBoundInv m (c v) a b ∧ ∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1)) := by
  rcases fiveDepartures_round hχ hr H hd with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · exact fiveDepartureBound_one hχ hr H h1 h2
  · exact fiveDepartureBound_one hχ hr (Pair.swap H) (by linarith) (by linarith)
  · exact fiveDepartureBound_both hχ hr H h1 h2 nC

/-- **After a round with a Departure from a pair there is no other one before the full semicircle.** -/
theorem fiveDepartureBound_last (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hd : Departure (c r) (c (r + 1))) (nC : ∀ k, r ≤ k → k < T → ¬ Circle (c k)) :
    ∀ k, r < k → k < T → ¬ Departure (c k) (c (k + 1)) := fun k h1 h2 => by
  obtain ⟨v, a, b, hv, I, hq⟩ := fiveDepartureBound_next hχ hr H hd (nC r le_rfl (by omega))
  rcases Nat.lt_or_ge k v with h | h
  · exact hq k h1 h
  · exact I.run hχ hr (fiveQuiet_card rfl I.pair.ne.symm) (fun i a b => nC i (by omega) b) k h h2

/-- **Five robots, from a pair: at most one round with a Departure before the full semicircle.** -/
theorem fiveDepartureBound_card (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c x) e f) (nC : ∀ k, x ≤ k → k < T → ¬ Circle (c k)) : (departures c x T).card ≤ 1 := by
  obtain ⟨a, b, H⟩ := fiveDepartureCount_left H
  refine Finset.card_le_one.2 ?_
  have key : ∀ r ∈ departures c x T, ∀ k ∈ departures c x T, ¬ r < k := fun r hr' k hk hrk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr'
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_Ico] at h1 h3
    -- the first round with a Departure
    have hex : ∃ i, x ≤ i ∧ Departure (c i) (c (i + 1)) := ⟨r, h1.1, h2⟩
    obtain ⟨g1, g2⟩ := Nat.find_spec hex
    have g3 : Nat.find hex ≤ r := Nat.find_min' hex ⟨h1.1, h2⟩
    have g4 : ∀ i, x ≤ i → i < Nat.find hex → ¬ Departure (c i) (c (i + 1)) := fun i a b h => Nat.find_min hex b ⟨a, h⟩
    generalize Nat.find hex = i at g1 g2 g3 g4
    have P := (fiveOutside_run hχ hr (fiveQuiet_card rfl H.ne.symm) H g4 g1 le_rfl).1
    exact fiveDepartureBound_last hχ hr P g2 (fun k a b => nC k (by omega) b) k (by omega) h3.2 h4
  intro r hr' k hk
  rcases lt_trichotomy r k with h | h | h
  exacts [absurd h (key r hr' k hk), h, absurd h (key k hk r hr')]

end Bound

section Goal

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- **Five robots, from a pair: `Goal3` within 23631 epochs**, for every choice. -/
theorem fiveDepartureBound_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {N : ℕ} {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair o (c (t 0)) e f)
    (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) : N ≤ 23631 := by
  subst hn
  have h1 := fiveDepartureCount_goal hχ hr rfl hE H nG
  have h2 := fiveDepartureBound_card hχ hr H fun k a b h => nG k a b (Or.inl h)
  omega

end Goal

end

end MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
