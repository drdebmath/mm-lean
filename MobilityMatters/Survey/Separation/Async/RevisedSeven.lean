module

public import MobilityMatters.Survey.Separation.Async.RevisedSix
public import MobilityMatters.Survey.Separation.Async.ThreeSmall

@[expose] public section

/-!
# Seventh revision of the program for `separation/async`: a complete break that is only transient does no harm

Hub task 7113.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 and Lemma 6 with the algorithm and proof, pp. 186-189.  **The program here is our own (repaired) program,
never the printed one**: the printed program is not proved here, and nothing here says that the paper is right or
wrong.  No survey row is booked.

**The design is proposed, not proved right.**  Proved: the program is well defined and equivariant, no two robots ever
meet, small teams and teams of one colour are separated in time, and eight statements give Theorem 2 for all teams and all
starts.  Two of the eight are proved in `Async/SevenService.lean`; of the six about the start **four are refuted as stated**
(`PhiDrops`, `FewReturns`, `Span`, `RowOver`), `StartLength` assumes three of them and is vacuous, and `OverClean` is proved.  So the assembly of this file gives nothing
as it stands; the program itself is not refuted.

## Is the fault of the sixth revision inherent?

**That a transient complete break looks like a real one: yes.**  A view shows places, not pending targets.  A leader that
rests at the waiting place and a leader there with an old target below give every robot the same view.  No rule that sends
followers down on a complete break can avoid this.  (By hand, no Lean statement.)

**That it does harm: no.**  The sixth revision fails by three clauses.  (i) A leader that waits goes down again because a
follower comes near it, so the followers drive the leaders and the leaders drive the followers.  (ii) Rule C, which has no
memory, leads home a leader that is still breaking.  (iii) The way home crosses the way down.

## The rule

In folded grid units, for a robot at height `0`, `κ` colours, `w` the least height of a follower, and `offs` the distance
outside the base (for the middle base: the distance).  `Sound`, `Gate`, `FollowerStep` and the move of a leader in a sound
view are those of the sixth revision.  In a frame, in this order:

* **H, `HomeAt`**: all followers on one height `H`, every leader at `0 ≤ offs ≤ 2/5` and at the height `H + offs/4`, not all
  on their bases.  The leaders go to `(b, H)`, the followers stay.
* **W, `WaitAt`**: all leaders at `offs = 2/5` on one height `h`, no follower below `h - 1/10`.  The followers go to
  `h - 1/10`, the leaders stay.
* **B, `BreakAt`**, a leader in a view that is not sound.  At `2/5`: down to the other leader if that waits lower; else stay
  if no follower is more than `1/10` below; else out to `1/2`.  Not at `2/5`: sideways to `2/5` if all followers are
  `2κ + 2` higher; out to `1/2` if `offs < 2/5` and the lowest follower is more than `3/4` below; else straight down to
  `w - 2κ - 2`.

Rule C (`Line`) acts only while the places are **no** frame.  `Broken`, `Sink` and `Rise` do not act in a frame.

**Why it should work** (by hand).  The lane down is at `offs > 2/5`, the way home at `offs ≤ 2/5`: they do not meet, so a
level row by accident leads no leader home.  A waiting leader leaves only for a follower more than `1/10` below it, and
rule W sends followers only to `h - 1/10`: they cannot drive a leader.  Old targets of the sound rules are at most `κ + 1/2`
below their robot, and the way down is `2κ + 2`.

**Two drafts failed in the search.**  A leader just below all followers that goes to the waiting place at once: `n = 5`, a
drift of `1/2` per round.  The limit `1/10` instead of `3/4` in the clause "out to `1/2`": transient complete breaks, since a
follower can rise by up to `1/2`.

## The potential, and what it does not give

`phi` adds the stages of the leaders: `0` it waits, `1` it is on the lane or deep, `2` else.  `PhiDrops` says that no event
raises it before the start is over.  **`phi` alone gives no termination**: at stage `2` a leader can look without losing
potential, and no state function was found that drops at a return.  So `FewReturns` stands beside it, and `StartLength` uses
both.  From a level row with old targets of rule C `PhiDrops` is false (seen in the search), so `RowOver` is separate.

## Status

| source | Lean | status |
|---|---|---|
| p. 187, the program, seventh revision (ours) | `Step`, `worldDest`, `program` | DEFINED |
| the potential of the start (ours) | `stage`, `phi`, `Phi` | DEFINED |
| the potential is at most `4` | `phi_le` | PROVED |
| equivariance (p. 184, one common axis) | `step_map`, `worldDest_map`, `program_frame` | PROVED |
| the *Look* in the model | `program_look` | PROVED |
| exactly one destination in every case | `step_existsUnique`, `step_unique`, `worldDest_spec` | PROVED |
| a destination of the grid rules is in the robot's own cell | `gridStep_cell`, `worldDest_cell` | PROVED |
| outside a frame the third and the seventh revision have the same rules | `step_three`, `threeRun_same` | PROVED |
| in sound places the rules H and W do not act; there the sixth and the seventh revision agree | `sound_not_home`, `sound_not_wait`, `gridStep_six` | PROVED |
| p. 188, P4: signals are read rightly; for a leader only if its view is `Sound` | `p4_transit : P4_transit` | PROVED |
| P2-a to P2-d | `p2_early`, `p2_frame`, `p2_enter`, `p2_oneColour` | PROVED, no hypothesis |
| P2, order; no two robots ever meet, any start | `p2_order : P2_order`, `collisionFree : CollisionFree program` | PROVED, no hypothesis |
| P3, distinct columns within `n` epochs, for ever | `p3_columns : P3_columns` | PROVED, no hypothesis |
| P5-b1, P5-b2, the first frame | `enterRow : EnterRow`, `spacing : Spacing` | PROVED, no hypothesis |
| P6, P7-a, at most four robots, or one colour | `p6_small : P6_small`, `p7_oneColour : P7_oneColour` | PROVED, no hypothesis |
| P5-a, a frame that stays | `P5_frame` | PROVED, no hypothesis: `p5_frame` (`Async/SevenService.lean`) |
| ours, S1: the potential of the start never rises | `PhiDrops` | REFUTED: `not_phiDrops` (`Async/SevenPhi.lean`, task 7160) |
| ours, S2: no drift | `Span` | REFUTED: `not_span` (`Async/SevenLowLooks.lean`, task 7190), for `n = 6` by 0.039 grid units; larger constants and odd `n` are open |
| ours, S3: a leader comes back at most `n` times | `FewReturns` | REFUTED: `not_fewReturns`, and no function of `n` bounds the returns (`Async/SevenFewReturns.lean`, task 7173) |
| ours, S4: S1 to S3 give the length of the start | `StartLength` | VACUOUS: two of its hypotheses are false; replaced by `StartEnds` (`Async/SevenStartEnds.lean`), which needs a repair too |
| ours, S5: from a level row the start is over in time | `RowOver` | REFUTED: `not_rowOver` (`Async/SevenRowInside.lean`, task 7193), for `n = 6`, only its distance `3 κ + 3`; a larger distance and odd `n` are open |
| ours, S6: an event keeps the start over (not used by the assembly) | `OverKeeps` | STATED ONLY, searched |
| ours, S7: from the end of the start to a clean state | `OverClean` | PROVED, no hypothesis: `overClean` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours, S8: an event keeps a clean state clean (not used by the assembly) | `CleanKeeps` | PROVED, no hypothesis: `clean_keeps` (`Async/SevenService.lean`) |
| ours, S9: from a clean state to the goal | `CleanServes` | PROVED, no hypothesis, `C = 96`: `cleanServes` (`Async/SevenService.lean`) |
| a clean state in time, any start, `n ≥ 5`, two colours | `CleanInTime` by `cleanInTime_of` | PROVED (CONDITIONAL: `P5_frame`, `PhiDrops`, `FewReturns`, `Span`, `StartLength`, `RowOver`, `OverClean`); `PhiDrops`, `FewReturns`, `Span` and `RowOver` are false, so it gives nothing |
| P7 for all worlds | `P7_main` by `main_of_parts` | PROVED (CONDITIONAL: the seven above, four of them false, and `CleanServes`) |
| Theorem 2, p. 189, as an existence statement | `theorem2_of_parts` | PROVED (CONDITIONAL: the same eight, four of them false) |
| the same from the six open statements | `theorem2_of_start` (`Async/SevenService.lean`) | PROVED (CONDITIONAL: `PhiDrops`, `FewReturns`, `Span`, `StartLength`, `RowOver`, `OverClean`); four of them are false |

**No case is left out.**  At most four robots, and one colour: proved.  Else the columns become distinct (proved, also from
shared columns), a frame comes (`P5_frame`), and either the start is that frame (`StartLength`) or the first frame is a level
row (`enterRow`, `RowOver`); then `OverClean` and `CleanServes`.

## The proof tasks (a flat list)

Six statements were open when this file was written.  In the order of dependence, state of 25 Dec 2026:

1. `PhiDrops`: REFUTED (task 7160).
2. `Span`: REFUTED (task 7190); a bound with larger constants has to replace it, and it is open whether one exists.
3. `FewReturns`: REFUTED (task 7173); a count of slow returns has to replace it.
4. `StartLength`: vacuous, since 1, 2 and 3 are false.
5. `RowOver`: REFUTED (task 7193) in its distance only; the same question as for 2.
6. `OverClean`: PROVED for all `n` (task 7189).

`P5_frame`, `CleanKeeps` and `CleanServes` are proved in `Async/SevenService.lean`, which imports this file.

What the accepted lemmas of earlier revisions become:

| lemma | does it hold for this rule? |
|---|---|
| `sound_low`, `followerStep_low` (sixth) | word by word: `Sound` and `FollowerStep` are the same definitions |
| P2 (`p2_early`, `p2_enter`, `p2_frame`) | the statements yes; proved here, new cases only in `gridStep_cell` |
| P4 (`p4_transit`) | the text yes; the proof has two more cases (`sound_not_home`, `sound_not_wait`) |
| `clean_keeps`, `clean_serves` (`SixService`) | the text yes; through `gridStep_six` |
| `commit_held`, `tame_run` (`FiveBreak`) | no: a leader does not stay above the followers; `OverKeeps` and `Span` stand for them |
| `row_clean` (`SixService`) | no: rule C does not act in a frame; `RowOver` with `OverClean` stands for it |

## Tests: evidence, not a proof

Own C++ programs with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**.  In two audited runs values
taken as equal differed by at most `1.4·10⁻¹⁵` and values taken as different by at least `6.7·10⁻⁷`; no run was exact.
State graphs up to a vertical shift; stops at the special heights and abscissae, of which a run uses a **random 5 to 100 in
100**; fair strong components and their drift; cut at 300000 states.

* **Controls.**  Third revision (start of task 6994) and fourth (task 7007): fair components found; the start of task 7006
  was not run.  Fifth (task 7043): `n = 6` found, `n = 5` in 1 of 95 runs.  Sixth: the run of tasks 7103 and 7111 in 3 of
  95 runs; for the start of task 7101 the old potential rose for each of 209 heights; the second run of task 7103 only by
  the search that scores drift.  So one search without a hit says little.
* **The run of task 7104** (`Service.Drift.bad_run`).  The proved round was replayed 60 times.  Sixth revision: `3/2` lower
  in every round, never clean.  Seventh: clean after round 7, then no drift.  The search for drift found it for the sixth
  revision in 5 of 6 runs (the highest robot falls by `7.1` to `11.1`; seventh: `0.117`); the search for components did
  **not** find it (0 of 21 runs, 14 cut off), so its silence on the seventh revision (36 runs, 30 cut off) says little.
* **Seventh revision, idle starts, up to the end of the start**, two to four colours: `n = 5`: `2.9·10⁶` starts (69 cut
  off), `6`: 5574 (323), `7`: `1.7·10⁶` (66), `8`: 1352 (379).  First level rows: 2906 (195), 1633 (543), 2246 (188), 1160
  (378).  Old targets made by a run: `4.6·10⁶` (48), 37653 (245), `2.9·10⁶` (45), 5714 (328).  Planted old targets of
  followers: 3180, of which 2686 were cut off.  No fair component.
* **The statements** on about `1.6·10⁹` steps: `phi` never rose, `Settled`, `Homing` and `Clean` were never lost, at most one
  return, no robot more than `3κ + 5/2` below the start.  "Clean" is there a necessary condition for `Clean`.
* **Random walks**: `2.2·10⁷` from idle frames, `n = 5` to `10` and `12`, all clean, epochs at most `1.17` times `epochs`;
  about `3.3·10⁵` went on after the clean state until all robots rested: all separated, but 14 were stopped at a limit
  before rest.  Walks also end for refuted revisions, so this is weak.
* **Not tested**: `n > 12`; starts with shared columns or without a frame as whole runs.

## Names

The namespace is inside those of the third to the sixth revision, so their unchanged definitions are meant without a
prefix, and the names declared here hide the old ones.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

variable {m : ℕ}

/-! ## The rule in grid units (folded abscissae, heights from the robot)

`Sound`, `Gate`, `FollowerStep` and `Three.LeaderStep` are those of the sixth revision. -/

/-- How far the abscissa `u` is outside the base `b` (negative: inside; for the middle base the distance). -/
def offs (b u : ℝ) : ℝ := if b = 0 then |u| else Real.sign b * (u - b)

/-- **Homecoming** to the row `H`: all followers are on `H`, every leader is on its home line, from `2/5` outside its base
down to the base with the slope `1/4`, and not all leaders are on their bases. -/
def HomeAt (n : ℕ) (A : Finset (ℝ × ℝ)) (H : ℝ) : Prop :=
  (∀ p ∈ A, Inner n p.1 → p.2 = H) ∧
  (∀ p ∈ A, ∀ b, Base n b → Wide p.1 b → (0 ≤ offs b p.1 ∧ offs b p.1 ≤ 2 / 5) ∧ p.2 = H + offs b p.1 / 4) ∧
  ∃ p ∈ A, ∃ b, Base n b ∧ Wide p.1 b ∧ p.1 ≠ b

/-- **The break is complete** at `h`: every leader waits `2/5` outside its base on `h`, no follower is below
`h - 1/10`. -/
def WaitAt (n : ℕ) (A : Finset (ℝ × ℝ)) (h : ℝ) : Prop :=
  (∀ p ∈ A, ∀ b, Base n b → Wide p.1 b → offs b p.1 = 2 / 5 ∧ p.2 = h) ∧ ∀ p ∈ A, Inner n p.1 → h - 1 / 10 ≤ p.2

/-- `l` is the other leader; it waits at `2/5`, lower than the robot, and no follower is more than `1/10` below it. -/
def WaitLow (n : ℕ) (b w : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ Wide l.1.1 b' ∧ offs b' l.1.1 = 2 / 5 ∧ l.1.2 < 0 ∧ l.1.2 ≤ w + 1 / 10

/-- **The break**, for followers of least height `w` and `κ` colours.  At `2/5`: down to the other leader that waits lower;
else stay if no follower is more than `1/10` below; else out to `1/2`.  Not at `2/5`: sideways to `2/5` if all followers
are `2κ + 2` higher; out to `1/2` if the robot is less than `2/5` outside and more than `3/4` above the lowest follower;
else straight down to `w - 2κ - 2`. -/
def BreakAt (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u w : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (offs b u = 2 / 5)
    (Sel (∃ l ∈ Q, WaitLow n b w l) (∃ l ∈ Q, WaitLow n b w l ∧ t = (u, l.1.2))
      (Sel (0 ≤ w + 1 / 10) (t = (u, 0)) (t = (b + outward σ b u / 2, 0))))
    (Sel (2 * (κ : ℝ) + 2 ≤ w) (t = (b + outward σ b u * (2 / 5), 0))
      (Sel (offs b u < 2 / 5 ∧ w + 3 / 4 < 0) (t = (b + outward σ b u / 2, 0)) (t = (u, w - 2 * κ - 2))))

@[inherit_doc BreakAt]
def BreakMove (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ w, Bottom n (tidy n Q) w ∧ BreakAt σ n κ Q b u w t

/-- **The move of a leader** in a view that is neither a homecoming nor a complete break: as in the third revision if the
places are sound for some own colour, and a break if not. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (∃ c ∈ K, Sound n K (insert ((u, 0), c) Q)) (Three.LeaderStep σ n K Q b u t) (BreakMove σ n K.card Q b u t)

/-- **The move in a frame**, of the robot at `(u, 0)`.  Rule H, homecoming: leaders go home, followers stay.  Rule W,
complete break: followers go to `h - 1/10`, leaders stay.  Else the rules of the sixth revision, with the new break. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (∃ H, HomeAt n (pts Q u) H)
    (∃ H, HomeAt n (pts Q u) H ∧ Sel (Inner n u) (t = (u, 0)) (∃ b, Base n b ∧ Wide u b ∧ t = (b, H)))
    (Sel (∃ h, WaitAt n (pts Q u) h)
      (∃ h, WaitAt n (pts Q u) h ∧ Sel (Inner n u) (t = (u, h - 1 / 10)) (t = (u, 0)))
      (Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)))

/-! ## The rules in the plane -/

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, IsFrame (O.card + 1) α c (pos own O) ∧
    ∃ z, GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α c (own 1) O)
      (spot (O.card + 1) α c (own 1) own).1 z ∧ unit α c (own 1) t = (unfold (O.card + 1) z.1, z.2)

/-- **The seventh revision of the program**, as a relation between what a robot sees and its destination `t`.  Rule C
(`Line`) acts only while the places are no frame; the rules `Broken`, `Sink` and `Rise` do not act in a frame. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, IsFrame (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, IsFrame (O.card + 1) α c (pos own O)) (OnFrame σ own O t) (Rise own O t))))))

/-- The destination: the one that the rules give, or the own position if they do not give exactly one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P := only own (Step σ own O)

/-- **SEPARATELINES with corrections, seventh revision** (our own program), for `separation/async`. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

/-- **Outside a frame the third and the seventh revision have the same rules**; so they have for one colour and for four
robots. -/
theorem step_three {σ : ℝ} {own : P} {O : Seen m}
    (h : ((pal O).card ≤ 1 ∨ O.card = 3) ∨ (¬ ∃ α c, IsFrame (O.card + 1) α c (pos own O)) ∧
      ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (t : P) : Step σ own O t ↔ Three.Step σ own O t := by
  unfold Step Three.Step
  refine sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl ?_)
  by_cases h3 : (pal O).card ≤ 1
  · simp only [Sel, h3, true_and, not_true, false_and]
  by_cases h4 : O.card = 3
  · simp only [Sel, h4, true_and, not_true, false_and]
  obtain ⟨h5, h6⟩ := h.resolve_left fun h => h.elim h3 h4
  have h7 : ¬ ∃ α c, Three.InFrame (O.card + 1) α c (pos own O) := fun ⟨α, c, h, _⟩ => h5 ⟨α, c, h⟩
  refine sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl (sel_congr ?_ Iff.rfl ?_))
  · simp only [h5, h6]
  · simp only [Sel, h5, h7, false_and, not_false_eq_true, true_and, false_or]

/-! ## P1, the reflection in grid units -/

theorem offs_neg (b u : ℝ) : offs (-b) (-u) = offs b u := by
  unfold offs
  by_cases hb : b = 0
  · rw [ite_eq_left hb, ite_eq_left (neg_eq_zero.2 hb), abs_neg]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb (neg_eq_zero.1 h)), Real.sign_neg]; ring

theorem homeAt_mir (n : ℕ) (A : Finset (ℝ × ℝ)) (H : ℝ) : HomeAt n (A.image mir) H ↔ HomeAt n A H := by
  unfold HomeAt
  simp only [Finset.forall_mem_image, Finset.exists_mem_image, mir_fst, mir_snd, inner_neg]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun p _ => ?_) (exists_congr fun p => and_congr Iff.rfl ?_))
  · rw [all_neg]; simp only [base_neg, wide_neg, offs_neg]
  · rw [ex_neg]; simp only [base_neg, wide_neg, ne_eq, neg_inj]

theorem waitAt_mir (n : ℕ) (A : Finset (ℝ × ℝ)) (h : ℝ) : WaitAt n (A.image mir) h ↔ WaitAt n A h := by
  unfold WaitAt
  simp only [Finset.forall_mem_image, mir_fst, mir_snd, inner_neg]
  refine and_congr (forall₂_congr fun p _ => ?_) Iff.rfl
  rw [all_neg]; simp only [base_neg, wide_neg, offs_neg]

theorem waitLow_mir (n : ℕ) (b w : ℝ) (l : (ℝ × ℝ) × Fin m) :
    WaitLow n (-b) w (mir l.1, l.2) ↔ WaitLow n b w l := by
  unfold WaitLow
  rw [ex_neg]
  simp only [mir_fst, mir_snd, base_neg, wide_neg, ne_eq, neg_inj, offs_neg]

theorem breakMove_mir (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    BreakMove σ n κ (mirV Q) (-b) (-u) (mir t) ↔ BreakMove (-σ) n κ Q b u t := by
  have h1 : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  have h2 : -b + outward σ (-b) (-u) * (2 / 5) = -(b + outward (-σ) b u * (2 / 5)) := by
    rw [outward_neg]; ring
  unfold BreakMove BreakAt
  rw [h1, h2]
  simp only [tidy_mir, bottom_mir, ex_mirV, waitLow_mir, offs_neg, mir_snd, mk_neg, mir_inj]

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  refine sel_congr (exists_congr fun c => and_congr Iff.rfl ?_) (Three.leaderStep_mir ..) (breakMove_mir ..)
  rw [insert_mirV, sound_mir]

/-- **P1 in grid units**: the rules commute with the reflection, which exchanges the sides. -/
theorem gridStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    GridStep σ n K (mirV Q) (-u) (mir t) ↔ GridStep (-σ) n K Q u t := by
  unfold GridStep
  rw [pts_mir]
  simp only [homeAt_mir, waitAt_mir]
  refine sel_congr Iff.rfl (exists_congr fun H => and_congr Iff.rfl (sel_congr (inner_neg ..) ?_ ?_))
    (sel_congr Iff.rfl (exists_congr fun h => and_congr Iff.rfl (sel_congr (inner_neg ..) ?_ ?_))
      (sel_congr (inner_neg ..) (followerStep_mir ..) ?_))
  · rw [mk_neg, mir_inj]
  · rw [ex_neg]; simp only [base_neg, wide_neg, mk_neg, mir_inj]
  · rw [mk_neg, mir_inj]
  · rw [mk_neg, mir_inj]
  · rw [ex_neg]; simp only [base_neg, wide_neg, leaderStep_mir]

/-! ## P1, the changes of coordinates with a common vertical axis -/

section axis

variable (g : AxisMap)

theorem onFrame_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    OnFrame σ (g.f own) (g.map O) (g.f t) ↔ OnFrame (σ * g.ε) own O t := by
  unfold OnFrame
  rw [g.card_map, g.pal_map, g.ex_spacing]
  refine exists_congr fun α => ?_
  rw [g.ex_line]
  refine exists_congr fun c => and_congr (isFrame_map ..) ?_
  generalize O.card + 1 = n
  have ht : unit (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f t) =
      (g.ε * (unit α c (own 1) t).1, (unit α c (own 1) t).2) :=
    Prod.ext (g.x_unit α c t) (g.y_unit α t own)
  rw [ht]
  rcases g.hε with h | h
  · have hu : ∀ p, spot n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
        spot n α c (own 1) p := fun p =>
      Prod.ext (by show fold n _ = fold n _; rw [g.x_unit, h, one_mul]) (g.y_unit α p own)
    have hv : view n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
        view n α c (own 1) O := by
      unfold view AxisMap.map
      rw [Finset.image_image]
      exact Finset.image_congr fun q _ => Prod.ext (hu q.1) rfl
    rw [hu, hv, h, one_mul, mul_one]
  · have hu : ∀ p, spot n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.f p) =
        mir (spot n α c (own 1) p) := fun p =>
      Prod.ext (by show fold n _ = -fold n _; rw [g.x_unit, h, neg_one_mul, fold_neg])
        (g.y_unit α p own)
    have hv : view n (g.s * α) (g.a + g.ε * g.s * c) (g.f own 1) (g.map O) =
        mirV (view n α c (own 1) O) := by
      unfold view AxisMap.map mirV
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun q _ => Prod.ext (hu q.1) rfl
    rw [hu, hv, ex_mir]
    refine exists_congr fun z => and_congr ?_ ?_
    · rw [mir_fst, gridStep_mir, h, mul_neg_one]
    · rw [h, mir_fst, mir_snd, unfold_neg, neg_one_mul, Prod.ext_iff, Prod.ext_iff]
      simp only [neg_inj]

/-- **P1, the relation**: the rules commute with every change of coordinates that keeps the vertical axis;
a reflection only exchanges the preferred sides `σ`. -/
theorem step_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    Step σ (g.f own) (g.map O) (g.f t) ↔ Step (σ * g.ε) own O t := by
  have hF : (∃ α c, IsFrame (O.card + 1) α c (pos (g.f own) (g.map O))) ↔
      ∃ α c, IsFrame (O.card + 1) α c (pos own O) := by
    rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => isFrame_map ..
  unfold Step
  rw [g.card_map, g.pal_map]
  exact sel_congr (and_congr Iff.rfl (or_congr (g.allRow_map ..) (g.allCol_map ..)))
    g.inj.eq_iff
    (sel_congr (g.shared_map ..) (g.spread_map ..) (sel_congr Iff.rfl (g.rise_map ..)
      (sel_congr Iff.rfl (g.four_map ..) (sel_congr (and_congr (g.allRow_map ..) (not_congr hF))
        (g.line_map ..) (sel_congr hF (onFrame_map ..) (g.rise_map ..))))))

theorem worldDest_map (σ : ℝ) (own : P) (O : Seen m) :
    worldDest σ (g.f own) (g.map O) = g.f (worldDest (σ * g.ε) own O) := by
  by_cases h : ∃! t, Step (σ * g.ε) own O t
  · obtain ⟨t, ht, hu⟩ := h
    rw [show worldDest (σ * g.ε) own O = t from only_eq ht hu]
    refine only_eq ((step_map ..).2 ht) fun t' ht' => ?_
    obtain ⟨z, rfl⟩ := g.surj t'
    rw [hu z ((step_map ..).1 ht')]
  · have h' : ¬ ∃! t, Step σ (g.f own) (g.map O) t := by
      rintro ⟨t', ht', hu⟩
      obtain ⟨z, rfl⟩ := g.surj t'
      exact h ⟨z, (step_map ..).1 ht', fun y hy => g.inj (hu _ ((step_map ..).2 hy))⟩
    rw [worldDest, worldDest, only, only, dite_eq_right h, dite_eq_right h']

end axis

/-- **P1 for one frame**: the destination that the program computes in a one-axis frame `F` is,
in the plane, `worldDest` of the true positions; only the robot's own right is left of the frame. -/
theorem program_frame (F : Frame) (hF : F.similarity ∈ Common.Plane.oneAxisFrames) (own : P)
    (O : Seen m) :
    F.toGlobal (worldDest 1 (F.toLocal own) (O.image (Prod.map F.toLocal id))) =
      worldDest (F.R 0 0) own O :=
  MobilityMatters.Survey.Separation.Shared.program_frame_of_map worldDest F own O
    (worldDest_map (AxisMap.ofFrame F hF) (m := m) 1 own O)

/-- **P1 in the model** `modelAt δ`: under every frame of the axes, the computed destination of
robot `i` is `worldDest` of the configuration of its *Look*. -/
theorem program_look (δ : ℝ) {n : ℕ} (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n)
    (hF : FramesOk (framesValue (axesAt δ).frames) adv) :
    (adv.frames i).toGlobal (program.dest m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i))) =
      worldDest ((adv.frames i).R 0 0) (cfg i).1 (othersOf cfg i) :=
  MobilityMatters.Survey.Separation.Shared.program_look_of_dest worldDest δ adv cfg i
    (othersOf cfg i) rfl
    (program_frame (adv.frames i) (hF i) (cfg i).1 (othersOf cfg i))

/-! ## Exactly one destination per case, in grid units -/

section unique

variable {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}

/-- A robot that is not `Inner` stands at a base. -/
theorem base_of_not_inner (h : ¬ Inner n u) : ∃ b, Base n b ∧ Wide u b := by
  unfold Inner at h; push Not at h; exact h

theorem mem_pts {p : ℝ × ℝ} : p ∈ pts Q u ↔ p = (u, 0) ∨ ∃ q ∈ Q, q.1 = p := by
  unfold pts; rw [Finset.mem_insert, Finset.mem_image]

/-- Some robot is a follower. -/
theorem exists_inner (h : Facts n K Q u) : ∃ p ∈ pts Q u, Inner n p.1 := by
  by_cases hu : Inner n u
  · exact ⟨(u, 0), mem_pts.2 (.inl rfl), hu⟩
  · obtain ⟨b, hb, hw⟩ := base_of_not_inner hu
    obtain ⟨q, hq, hf⟩ := (h.gridLead hb hw).other_follower
    obtain ⟨h1, h2⟩ := tidy_inner h.n5 hq hf
    exact ⟨q.1, mem_pts.2 (.inr ⟨q, h1, rfl⟩), h2⟩

theorem exists_base (n : ℕ) : ∃ b, Base n b := by
  by_cases ho : Odd n
  · exact ⟨0, (base_odd ho).2 rfl⟩
  · exact ⟨half n, (base_even ho).2 (.inl rfl)⟩

/-- Some robot is a leader. -/
theorem exists_leader (h : Facts n K Q u) : ∃ p ∈ pts Q u, ∃ b, Base n b ∧ Wide p.1 b := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨j, hj, rfl, -⟩ := fcol_of_wide h.n5 hb (wide_of_near (u := b) (by unfold Near; rw [sub_self, abs_zero]; norm_num))
  have key : ∀ {v}, FCol n j v → Wide v ((j : ℝ) - half n) := by
    rintro v (⟨-, hw⟩ | ⟨hb', -⟩)
    · exact hw
    · exact absurd hb hb'
  rcases h.full j hj with hc | ⟨q, hq, hc⟩
  · exact ⟨(u, 0), mem_pts.2 (.inl rfl), _, hb, key hc⟩
  · exact ⟨q.1, mem_pts.2 (.inr ⟨q, hq, rfl⟩), _, hb, key hc⟩

theorem homeAt_unique (h : Facts n K Q u) {H H' : ℝ} (h1 : HomeAt n (pts Q u) H) (h2 : HomeAt n (pts Q u) H') :
    H = H' := by
  obtain ⟨p, hp, hf⟩ := exists_inner h
  rw [← h1.1 p hp hf, h2.1 p hp hf]

theorem waitAt_unique (h : Facts n K Q u) {H H' : ℝ} (h1 : WaitAt n (pts Q u) H) (h2 : WaitAt n (pts Q u) H') :
    H = H' := by
  obtain ⟨p, hp, b, hb, hw⟩ := exists_leader h
  rw [← (h1.1 p hp b hb hw).2, (h2.1 p hp b hb hw).2]

theorem waitLow_unique (h : Facts n K Q u) (hb : Base n b) {w : ℝ} {l l' : (ℝ × ℝ) × Fin m}
    (hl : l ∈ Q) (hl' : l' ∈ Q) (h1 : WaitLow n b w l) (h2 : WaitLow n b w l') : l = l' := by
  obtain ⟨a, ha, hab, hw, -⟩ := h1
  obtain ⟨a', ha', hab', hw', -⟩ := h2
  obtain rfl := base_third hb ha ha' hab hab'
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide h.n5 ha hw
  exact h.inj l hl l' hl' j hc (.inl ⟨ha, hw'⟩)

theorem breakMove_unique {κ : ℕ} (h : Facts n K Q u) (hb : Base n b) :
    AtMostOne (BreakMove σ n κ Q b u) := by
  rintro t t' ⟨w, ⟨⟨q, hq, hf, e⟩, hw⟩, h1⟩ ⟨w', ⟨⟨q', hq', hf', e'⟩, hw'⟩, h2⟩
  obtain rfl : w = w' := le_antisymm (e' ▸ hw q' hq' hf') (e ▸ hw' q hq hf)
  have key : AtMostOne (BreakAt σ n κ Q b u w) := by
    refine sel_unique (fun _ => sel_unique ?_ fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) fun _ =>
      sel_unique (fun _ => eq_unique) fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique
    rintro - t t' ⟨l, hl, ho, rfl⟩ ⟨l', hl', ho', rfl⟩
    rw [waitLow_unique h hb hl hl' ho ho']
  exact key t t' h1 h2

theorem breakMove_exists {κ : ℕ} (h : GridFacts n K (tidy n Q) b) : ∃ t, BreakMove σ n κ Q b u t := by
  obtain ⟨q, hq, hf⟩ := h.other_follower
  obtain ⟨a, ha, hm⟩ := ((tidy n Q).filter fun q => Foll n q.1.1).exists_min_image (fun q => q.1.2)
    ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
  rw [Finset.mem_filter] at ha
  obtain ⟨t, ht⟩ : ∃ t, BreakAt σ n κ Q b u a.1.2 t := by
    refine sel_exists (fun _ => sel_exists ?_ fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩) fun _ =>
      sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
    rintro ⟨l, hl, ho⟩
    exact ⟨_, l, hl, ho, rfl⟩
  exact ⟨t, _, ⟨⟨a, ha.1, ha.2, rfl⟩, fun q' hq' hf' => hm q' (Finset.mem_filter.2 ⟨hq', hf'⟩)⟩, ht⟩

theorem leaderStep_unique (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b)
    (hw : Wide u b) : AtMostOne (LeaderStep σ n K Q b u) :=
  sel_unique (fun _ => Three.leaderStep_unique hσ h hb hw) fun _ => breakMove_unique h hb

theorem leaderStep_exists (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b) :
    ∃ t, LeaderStep σ n K Q b u t :=
  sel_exists (fun _ => Three.leaderStep_exists h hb hw) fun _ => breakMove_exists (h.gridLead hb hw)

/-- **The grid rules give exactly one destination.** -/
theorem gridStep_existsUnique (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) :
    ∃! t, GridStep σ n K Q u t := by
  have huniq : AtMostOne (GridStep σ n K Q u) := by
    refine sel_unique (fun _ t t' => ?_) fun _ => sel_unique (fun _ t t' => ?_) fun _ =>
      sel_unique (fun hu => sel_unique (fun _ => Three.followerStep_unique h hu) fun _ => eq_unique) (fun _ t t' => ?_)
    · rintro ⟨H, hH, h1⟩ ⟨H', hH', h2⟩
      obtain rfl := homeAt_unique h hH hH'
      rcases h1 with ⟨a, rfl⟩ | ⟨a, b, hb, hw, rfl⟩ <;> rcases h2 with ⟨a', rfl⟩ | ⟨a', b', hb', hw', rfl⟩
      · rfl
      · exact absurd a a'
      · exact absurd a' a
      · rw [wide_unique h.n5 hb hb' hw hw']
    · rintro ⟨H, hH, h1⟩ ⟨H', hH', h2⟩
      obtain rfl := waitAt_unique h hH hH'
      exact sel_unique (fun _ => eq_unique) (fun _ => eq_unique) t t' h1 h2
    · rintro ⟨b, hb, hw, h1⟩ ⟨b', hb', hw', h2⟩
      obtain rfl := wide_unique h.n5 hb hb' hw hw'
      exact leaderStep_unique hσ h hb hw _ _ h1 h2
  have hex : ∃ t, GridStep σ n K Q u t := by
    refine sel_exists (fun ⟨H, hH⟩ => ?_) fun _ => sel_exists (fun ⟨H, hH⟩ => ?_) fun _ =>
      sel_exists (fun _ => sel_exists (fun _ => Three.followerStep_exists) fun _ => ⟨_, rfl⟩) fun hu => ?_
    · by_cases hu : Inner n u
      · exact ⟨_, H, hH, .inl ⟨hu, rfl⟩⟩
      · obtain ⟨b, hb, hw⟩ := base_of_not_inner hu
        exact ⟨_, H, hH, .inr ⟨hu, b, hb, hw, rfl⟩⟩
    · obtain ⟨t, ht⟩ := sel_exists (T := ℝ × ℝ) (A := Inner n u) (X := fun t => t = (u, H - 1 / 10)) (Y := fun t => t = (u, 0))
        (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
      exact ⟨t, H, hH, ht⟩
    · obtain ⟨b, hb, hw⟩ := base_of_not_inner hu
      obtain ⟨t, ht⟩ := leaderStep_exists (σ := σ) h hb hw
      exact ⟨t, b, hb, hw, ht⟩
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ht' => huniq _ _ ht' ht⟩

/-! ### Every move stays in the cell of the robot -/

/-- **A leader's destination is in its own cell**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) : Wide t.1 b := by
  have half : Wide (b + outward σ b u / 2) b := by
    rw [div_eq_mul_inv]
    exact wide_out hσ (by norm_num) (by norm_num)
  rcases ht with ⟨-, ht⟩ | ⟨-, w, -, ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ |
    ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩
  · exact Three.leaderStep_cell hσ h hb hw ht
  · exact hw
  · exact hw
  · exact half
  · exact wide_out hσ (by norm_num) (by norm_num)
  · exact half
  · exact hw

/-- **Every destination of the grid rules is in the cell of the robot** (in folded units). -/
theorem gridStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) {i : ℕ} (hi : FCol n i u) {t : ℝ × ℝ}
    (ht : GridStep σ n K Q u t) : FCol n i t.1 := by
  have lead : ∀ {b}, Base n b → Wide u b → Wide t.1 b → FCol n i t.1 := by
    intro b hb hw hw'
    obtain ⟨j, -, rfl, hj⟩ := fcol_of_wide h.n5 hb hw
    rw [hi.index h.n5 hj]
    exact .inl ⟨hb, hw'⟩
  rcases ht with ⟨-, H, -, ⟨-, rfl⟩ | ⟨-, b, hb, hw, rfl⟩⟩ | ⟨-, ⟨-, H, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
    ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, b, hb, hw, ht⟩⟩⟩
  · exact hi
  · exact lead hb hw (wide_of_near (by show |b - b| < 1 / 3; rw [sub_self, abs_zero]; norm_num))
  · exact hi
  · exact hi
  · rwa [followerStep_vertical ht]
  · exact hi
  · exact lead hb hw (leaderStep_cell hσ h hb hw ht)

/-! ### In a sound view the rules H and W do not act -/

/-- In sound places no leader waits at `2/5`. -/
theorem sound_not_wait {S : GridView m} (hs : Sound n K S) (hl : ∃ l ∈ S, ∃ b, Base n b ∧ Wide l.1.1 b) (h : ℝ) :
    ¬ WaitAt n (S.image Prod.fst) h := by
  rintro ⟨h1, -⟩
  obtain ⟨l, hl, b, hb, hw⟩ := hl
  have e := (h1 l.1 (Finset.mem_image_of_mem _ hl) b hb hw).1
  refine (hs.1 b hb l hl hw).2 ?_
  unfold offs at e
  unfold Outside
  split_ifs at e ⊢ <;> rw [e] <;> norm_num

/-- **Sound places are no homecoming.** -/
theorem sound_not_home (hn : 5 ≤ n) {S : GridView m} (hcol : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1)
    (hK : ∀ q ∈ S, q.2 ∈ K)
    (hone : ∀ b, Base n b → ∀ l ∈ S, ∀ l' ∈ S, Wide l.1.1 b → Wide l'.1.1 b → l.1 = l'.1)
    (hs : Sound n K S) (H : ℝ) : ¬ HomeAt n (S.image Prod.fst) H := by
  rintro ⟨hfo, hle, p, hp, b, hb, hw, hne⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hnear, hout⟩ := hs.1 b hb l hl hw
  obtain ⟨⟨h0, -⟩, hy⟩ := hle l.1 hp b hb hw
  have hb0 : b = 0 := by
    by_contra hb0
    unfold offs at h0
    unfold Outside at hout
    rw [ite_eq_right hb0] at h0 hout
    have e : Real.sign b * (l.1.1 - b) = 0 := le_antisymm (not_lt.1 hout) h0
    rcases sign_cases hb0 with e' | e' <;> rw [e'] at e <;> exact hne (by linarith)
  subst hb0
  have ho : offs 0 l.1.1 = |l.1.1| := by unfold offs; rw [ite_eq_left rfl]
  rw [ho] at hy
  have hd : 0 < |l.1.1| := abs_pos.2 hne
  have hd' : |l.1.1| < 1 / 3 := by unfold Near at hnear; rwa [sub_zero] at hnear
  have hbase : ∀ b, Base n b → b = 0 := by
    intro b' hb'
    by_cases hodd : Odd n
    · exact (base_odd hodd).1 hb'
    · exfalso
      have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : 0 < half n := by unfold half; linarith
      rcases (base_even hodd).1 hb with e | e <;> linarith
  -- all followers are on `H`
  have hin : ∀ q ∈ S, Foll n q.1.1 → q.1.2 = H := fun q hq hf =>
    hfo q.1 (Finset.mem_image_of_mem _ hq) fun b' hb' hw' => hf b' hb' (hs.1 b' hb' q hq hw').1
  -- a leader on a ray is at most `1/3` below `Ξ`
  have ray : ∀ {Ξ}, Reach n K S 0 Ξ l.1 → (∃ q ∈ S, Foll n q.1.1) ∧ H < Ξ ∧ Ξ - 1 / 2 < H := by
    rintro Ξ (e | ⟨q, hq, hf, hown, ⟨s, s0, s1, -, e⟩, -⟩)
    · exact absurd (congrArg Prod.fst e) hne
    obtain ⟨i, s', hi, hin', hs', hu⟩ := col_offset hb (hcol q hq hf) hown hf
    obtain ⟨p1, p2⟩ := theta_mem hi hin' (rk_pos (hK q hq)) (rk_le K q.2)
    have p3 := Real.sin_nonneg_of_nonneg_of_le_pi p1.le (by linarith [Real.pi_pos])
    have e1 : (sigOf n K 0 Ξ q).2 = Ξ - Real.sin (theta n K.card i (rk K q.2)) / 3 := by
      unfold sigOf; rw [hu, sig_eval n K.card 0 Ξ _ hi hs']
    rw [e1] at e
    have p4 := mul_nonneg s0 p3
    have p5 := mul_le_mul_of_nonneg_left (Real.sin_le_one (theta n K.card i (rk K q.2))) s0
    have e2 : l.1.2 = Ξ - s * Real.sin (theta n K.card i (rk K q.2)) / 3 := by linear_combination e
    exact ⟨⟨q, hq, hf⟩, by linarith, by linarith⟩
  have low : ∀ {Ξ} {q : (ℝ × ℝ) × Fin m}, Right K Ξ q → q.1.2 ≤ Ξ - 1 / 2 := by
    intro Ξ q h
    have : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
    rw [show q.1.2 = row Ξ (rk K q.2) from h]; unfold row; linarith
  obtain ⟨-, Ξ, ⟨⟨q, hq, q', hq', hf, hf', hcc⟩, hg, hr⟩ | ⟨-, hr⟩⟩ := hs
  · obtain ⟨-, h1, h2⟩ := ray (hr 0 hb l hl hw)
    have key : ∀ q ∈ S, Foll n q.1.1 → Own 0 q.1.1 ∧ l.1 = sigOf n K 0 Ξ q := by
      intro q hq hf
      have e := hin q hq hf
      rcases hg q hq hf with (h | h) | ⟨b', hb', ho', -, l', hl', hw', e'⟩
      · linarith [show q.1.2 = Ξ from h]
      · linarith [low h]
      · obtain rfl := hbase b' hb'
        exact ⟨ho', by rw [← e']; exact hone 0 hb l hl l' hl' hw hw'⟩
    obtain ⟨o1, e1⟩ := key q hq hf
    obtain ⟨o2, e2⟩ := key q' hq' hf'
    obtain ⟨i, s, hi, hi2, hs, hu⟩ := col_offset hb (hcol q hq hf) o1 hf
    obtain ⟨i', s', hi', hi2', hs', hu'⟩ := col_offset hb (hcol q' hq' hf') o2 hf'
    rw [e1] at e2
    unfold sigOf at e2
    rw [hu, hu'] at e2
    obtain ⟨-, -, -, r⟩ := p4_decode n K.card 0 Ξ Ξ i i' _ _ s s' hi hi' hi2 hi2' (rk_pos (hK q hq)) (rk_le K q.2)
      (rk_pos (hK q' hq')) (rk_le K q'.2) hs hs' e2
    exact hcc (rk_eq_of_mem (hK q hq) (hK q' hq') r)
  · rcases hr 0 hb l hl hw with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact hne h
    · exact hne (congrArg Prod.fst h)
    · exact hne h
    · obtain ⟨⟨q, hq, hf⟩, -, h2⟩ := ray h
      have := low (hall q hq hf)
      rw [hin q hq hf] at this
      linarith
    · exact hne h

theorem image_insert_fst (c : Fin m) : (insert (((u, 0) : ℝ × ℝ), c) Q).image Prod.fst = pts Q u := by
  unfold pts; rw [Finset.image_insert]

/-- **Where the sixth and the seventh revision agree**: in every sound view. -/
theorem gridStep_six (hn : 5 ≤ n) {c : Fin m} {t : ℝ × ℝ} (hc : c ∈ K)
    (hcol : ∀ q ∈ insert ((u, 0), c) Q, Foll n q.1.1 → OnCol n q.1.1) (hK : ∀ q ∈ insert ((u, 0), c) Q, q.2 ∈ K)
    (hone : ∀ b, Base n b → ∀ l ∈ insert ((u, 0), c) Q, ∀ l' ∈ insert ((u, 0), c) Q, Wide l.1.1 b → Wide l'.1.1 b →
      l.1 = l'.1)
    (hl : ∃ l ∈ insert ((u, 0), c) Q, ∃ b, Base n b ∧ Wide l.1.1 b)
    (h : Sound n K (insert ((u, 0), c) Q)) : GridStep σ n K Q u t ↔ Six.GridStep σ n K Q u t := by
  have h1 : ¬ ∃ H, HomeAt n (pts Q u) H := fun ⟨H, hH⟩ =>
    sound_not_home hn hcol hK hone h H (by rwa [image_insert_fst])
  have h2 : ¬ ∃ H, WaitAt n (pts Q u) H := fun ⟨H, hH⟩ => sound_not_wait h hl H (by rwa [image_insert_fst])
  have h3 : ∃ c ∈ K, Sound n K (insert ((u, 0), c) Q) := ⟨c, hc, h⟩
  have hL : ∀ b, LeaderStep σ n K Q b u t ↔ Six.LeaderStep σ n K Q b u t := fun b => by
    unfold LeaderStep Six.LeaderStep
    simp only [Sel, h3, true_and, not_true, false_and, or_false]
  unfold GridStep Six.GridStep
  simp only [hL]
  simp only [Sel, h1, h2, false_and, not_false_eq_true, true_and, false_or]

end unique

/-! ## One destination per case, in the plane -/

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

/-- **One destination per case, always.**  In every configuration of distinct positions of a world of the
model the seventh revision gives exactly one destination. -/
theorem step_existsUnique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    ∃! t, Step σ own O t := by
  have sel : ∀ {A : Prop} {X Y : P → Prop}, (A → ∃! t, X t) → (¬ A → ∃! t, Y t) →
      ∃! t, Sel A (X t) (Y t) := by
    intro A X Y hx hy
    by_cases a : A
    · simpa [Sel, a] using hx a
    · simpa [Sel, a] using hy a
  refine sel (fun _ => existsUnique_eq) fun _ => sel (fun _ => spread_existsUnique hσ h) fun h2 =>
    sel (fun _ => rise_existsUnique) fun h3 => sel (fun h4 => four_existsUnique h h3 h4) fun h4 =>
      sel (fun _ => line_existsUnique h h2) fun _ => sel ?_ fun _ => rise_existsUnique
  rintro ⟨α, c, hg⟩
  have hn : 5 ≤ O.card + 1 := by have := h.three_le h3; omega
  obtain ⟨z, hz, hu⟩ := gridStep_existsUnique hσ (facts h hn hg)
  obtain ⟨t, ht⟩ := unit_surj (c := c) (v := own 1) hg.1 (unfold (O.card + 1) z.1, z.2)
  refine ⟨t, ⟨α, c, hg, z, hz, ht⟩, ?_⟩
  rintro t' ⟨α', c', hg', z', hz', ht'⟩
  have hg1 := hg
  have hg2 := hg'
  rw [← h.card_pos] at hg1 hg2 hn
  obtain ⟨rfl, rfl⟩ := frame_unique hn hg1 hg2
  obtain rfl := hu z' hz'
  exact unit_inj hg.1 (ht'.trans ht.symm)

/-- **At most one destination.** -/
theorem step_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) {t t' : P}
    (ht : Step σ own O t) (ht' : Step σ own O t') : t = t' :=
  (step_existsUnique hσ h).unique ht ht'

/-- `worldDest` is always the destination of the rules, never a default. -/
theorem worldDest_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    Step σ own O (worldDest σ own O) := by
  obtain ⟨t, ht, hu⟩ := step_existsUnique hσ h
  rwa [show worldDest σ own O = t from only_eq ht hu]

/-- **In a frame the destination is in the cell of the robot**, in the plane. -/
theorem worldDest_cell {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) (h3 : 5 ≤ O.card + 1)
    {α c : ℝ} (hg : IsFrame (O.card + 1) α c (pos own O)) (ht : OnFrame σ own O (worldDest σ own O))
    {i : ℕ} (hin : i < O.card + 1) (hi : FCol (O.card + 1) i (fold (O.card + 1) ((own 0 - c) / α))) :
    FCol (O.card + 1) i (fold (O.card + 1) ((worldDest σ own O 0 - c) / α)) := by
  obtain ⟨α', c', hg', z, hz, e⟩ := ht
  have hg1 := hg
  have hg2 := hg'
  rw [← h.card_pos] at hg1 hg2
  obtain ⟨rfl, rfl⟩ := frame_unique (by rwa [h.card_pos]) hg1 hg2
  have hc := gridStep_cell hσ (facts h h3 hg) hi hz
  have e0 : (worldDest σ own O 0 - c) / α = unfold (O.card + 1) z.1 := congrArg Prod.fst e
  rw [e0, fold_unfold h3 hin hc]
  exact hc

end plane

/-! ## P4 carries over -/

/-- **P4 for the seventh revision** (p. 188): the text of the sixth.  At every moment of the signalling phase a *Look* of a
follower of colour `c` gives its own position or its right row.  A *Look* of a leader **whose view is `Sound`** gives a
point of its closed lower half disc, unless all followers have one colour and stand on `Ξ`. -/
def P4_transit : Prop := ∀ (m n : ℕ) (σ : ℝ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ)
  (c : Fin m) (Ξ : ℝ) (t : ℝ × ℝ), ((u, 0), c) ∉ Q → Serving n K (insert ((u, 0), c) Q) Ξ →
  (∀ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, ∀ b, Base n b → Near l.1.1 b → ¬ Outside b l.1.1) →
  GridStep σ n K Q u t →
    (Foll n u → t = (u, 0) ∨ t = (u, row Ξ (rk K c))) ∧
    (c ∈ K → Sound n K (insert ((u, 0), c) Q) → ∀ b, Base n b → Near u b →
      ((∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ) ∧
        ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → Foll n q'.1.1 → q.2 = q'.2) ∨
      (t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2))

/-- Somebody leads in a serving view. -/
theorem serving_leader {n : ℕ} {K : Finset (Fin m)} {R : GridView m} {Ξ : ℝ} (h : Serving n K R Ξ) :
    ∃ l ∈ R, ∃ b, Base n b ∧ Wide l.1.1 b := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨j, hj, rfl, -⟩ := fcol_of_wide h.n5 hb (wide_of_near (u := b) (by unfold Near; rw [sub_self, abs_zero]; norm_num))
  obtain ⟨q, hq, hc⟩ := h.full j hj
  exact ⟨q, hq, _, hb, wide_of_near hc.near⟩

/-- P4 carries over from the sixth revision. -/
theorem p4_transit : P4_transit := by
  intro m n σ K Q u c Ξ t hc h hout ht
  refine ⟨fun hf => ?_, fun hK hS b hb hu => ?_⟩
  · rcases ht with ⟨-, H, -, ⟨-, e⟩ | ⟨-, b, hb, hw, -⟩⟩ | ⟨-, ⟨-, H, hH, -⟩ | ⟨-, ht⟩⟩
    · exact .inl e
    · exact (hf b hb (h.near_of_wide hb (Finset.mem_insert_self _ _) hw)).elim
    · exfalso
      obtain ⟨l, hl, b, hb, hw⟩ := serving_leader h
      have hN := h.near_of_wide hb hl hw
      rw [← image_insert_fst c] at hH
      have e := (hH.1 l.1 (Finset.mem_image_of_mem _ hl) b hb hw).1
      refine hout l hl b hb hN ?_
      unfold offs at e
      unfold Outside
      split_ifs at e ⊢ <;> rw [e] <;> norm_num
    · refine (Six.p4_transit m n σ K Q u c Ξ t hc h hout ?_).1 hf
      rcases ht with ht | ⟨-, b, hb, hw, -⟩
      · exact .inl ht
      · exact (hf b hb (h.near_of_wide hb (Finset.mem_insert_self _ _) hw)).elim
  · refine (Six.p4_transit m n σ K Q u c Ξ t hc h hout ?_).2 hK hS b hb hu
    exact (gridStep_six h.n5 hK (fun q hq hf => h.onCol hq hf) (fun q hq => h.mem_colour hq)
      (fun b hb l hl l' hl' hw hw' => by
        rw [h.leader_unique hb hl hl' (h.near_of_wide hb hl hw) (h.near_of_wide hb hl' hw')])
      (serving_leader h) hS).1 ht

/-! ## The states of the start

`x` are the places and `y` the targets of the robots in folded grid units, heights from a fixed height. -/

section states

variable {n : ℕ}

/-- The leader `l` **waits**: its place and its target are `2/5` outside its base, and no follower has a place or a target
more than `1/10` below it.  (The target may be lower: then it goes down to the other leader.) -/
def Waits (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop :=
  (offs b (x l).1 = 2 / 5 ∧ offs b (y l).1 = 2 / 5) ∧
    ∀ f, Inner n (x f).1 → (x l).2 - 1 / 10 ≤ (x f).2 ∧ (x l).2 - 1 / 10 ≤ (y f).2

/-- The leader `l` is **deep**: place and target are `κ + 1` below all places and targets of followers. -/
def DeepAt (κ : ℕ) (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  ∀ f, Inner n (x f).1 → ((x l).2 + κ + 1 ≤ (x f).2 ∧ (x l).2 + κ + 1 ≤ (y f).2) ∧
    ((y l).2 + κ + 1 ≤ (x f).2 ∧ (y l).2 + κ + 1 ≤ (y f).2)

/-- **The break is settled**: all leaders wait. -/
def Settled (x y : Fin n → ℝ × ℝ) : Prop := ∀ b l, Leads x b l → Waits x y b l

/-- **Homecoming, and no pending move spoils it.** -/
def Homing (x y : Fin n → ℝ × ℝ) : Prop :=
  ∃ H, HomeAt n (Finset.univ.image x) H ∧ (∀ f, Inner n (x f).1 → (y f).2 = H) ∧
    ∀ b l, Leads x b l → (0 ≤ offs b (y l).1 ∧ offs b (y l).1 ≤ offs b (x l).1) ∧ (y l).2 = H + offs b (y l).1 / 4

/-- **The stage of a leader**: `0` it waits, `1` it is on the lane outside `2/5` or deep, `2` else. -/
def stage (κ : ℕ) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : ℕ :=
  if Waits x y b l then 0 else if (2 / 5 < offs b (x l).1 ∧ 2 / 5 ≤ offs b (y l).1) ∨ DeepAt κ x y l then 1 else 2

/-- **The potential of the start**: the sum of the stages of the leaders. -/
def phi (κ : ℕ) (x y : Fin n → ℝ × ℝ) : ℕ :=
  ∑ b ∈ bases n, (Finset.univ.filter fun l => Leads x b l).sup (stage κ x y b)

theorem phi_le (κ : ℕ) (x y : Fin n → ℝ × ℝ) : phi κ x y ≤ 4 := by
  have hb : (bases n).card ≤ 2 := by
    unfold bases
    split_ifs
    · rw [Finset.card_singleton]; omega
    · exact Finset.card_le_two
  have hs := Finset.sum_le_card_nsmul (bases n)
    (fun b => (Finset.univ.filter fun l => Leads x b l).sup (stage κ x y b)) 2
    fun b _ => Finset.sup_le fun l _ => by unfold stage; split_ifs <;> omega
  rw [smul_eq_mul] at hs
  unfold phi; omega

end states

section runs

variable {δ : ℝ} {w : SepWorld}

/-- The target of robot `i` at time `t`, for the seventh revision: also for a robot that has only looked. -/
def aimAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) : P := Two.aimBy program (r.state t) i

/-! ## The statements about order, frame and row; all are proved below, `P5_frame` in `Async/SevenService.lean`

`Lanes`, `Framed` and `RowPhase` are those of the third revision, `Clean` that of the sixth: they speak about places and
targets, not about the rule. -/

/-- **P2-a, before the frame**: with distinct abscissae the order of places and targets holds as long as the frame
invariant has not been reached (and always for one colour and for `n ≤ 4`). -/
def P2_early : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) →
  (5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ s ≤ t, ∀ α c, ¬ Framed α c (r.posAt s) (aimAt r s)) → Lanes (r.posAt t) (aimAt r t)

/-- **P2-b, the frame stays**, with the same `α` and `c`. -/
def P2_frame : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
    ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t)

/-- **P2-c, the frame is entered with all targets in their cells.** -/
def P2_enter : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) →
    Framed α c (r.posAt t) (aimAt r t)

/-- **P2-d, one colour**: robots of one colour never meet. -/
def P2_oneColour : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∀ i j, w.1.col i = w.1.col j) → ∀ t, Function.Injective (r.posAt t)

/-- The order of places and targets at every time with distinct abscissae. -/
def P2_lanes : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → Lanes (r.posAt t) (aimAt r t)

/-- P2, first part: distinct abscissae keep their order for ever. -/
def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

/-- P3: distinct abscissae after `C n` epochs, and for ever. -/
def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

/-- **P5-a**, PROVED: `p5_frame` (`Async/SevenService.lean`): from distinct columns to a frame that stays. -/
def P5_frame : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s, (∀ t ≥ s, Function.Injective (fun i => r.posAt t i 0)) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ α c, ∀ t ≥ T, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))

/-- **P5-b1**: a frame that is new is a level row. -/
def EnterRow : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s ≤ t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt (t + 1))) → RowPhase (r.posAt (t + 1)) (aimAt r (t + 1))

/-- **P5-b2**: the spacing of the first frame is bounded by the size of the start. -/
def Spacing : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1

/-- **P6**: teams of at most four robots. -/
def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **P7-a**: at least five robots of one colour. -/
def P7_oneColour : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n →
  (∀ i j, w.1.col i = w.1.col j) →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- P7: the seventh revision separates every world in the time of Theorem 2.  CONDITIONAL (`main_of_parts`). -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-! ## The open statements: the start, and the way to the goal

**STATED ONLY, except `CleanKeeps` and `CleanServes`, which `Async/SevenService.lean` proves.**  A search is evidence and no proof; the head of the file says what was searched. -/

/-- **The start is over** at time `t`: a clean state, or all leaders wait, or a homecoming that no pending move spoils. -/
def Over (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  Clean α c (r.posAt t) (aimAt r t) w.1.col ∨ Settled (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) ∨
    Homing (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))

/-- The potential of a run at time `t`. -/
def Phi (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : ℕ :=
  phi (palette w.1.col).card (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))

/-- **Task S1, the decrease lemma**, REFUTED (`not_phiDrops`, `Async/SevenPhi.lean`): in a run from a start that is a frame no event raises the potential
before the start is over.  The same statement from a level row with old targets of rule C is false (seen in the search), so
`RowOver` stands beside it.  **It gives no termination**: at stage `2` a leader can look without losing potential. -/
def PhiDrops : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t + 1, ¬ Over r α c s) → Phi r α c (t + 1) ≤ Phi r α c t

/-- **Task S2, no drift**, REFUTED (`SevenLowLooks.not_span`): before the first clean state no target is more than `3 κ + 3`
grid units below the
lowest robot of the start, or more than `κ + 1` above the highest one. -/
def Span : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
    lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α

/-- The view of the leader `l` at time `t` is a homecoming, or sound for some own colour. -/
def Sees (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  (∃ H, HomeAt w.1.n (Finset.univ.image (shape w.1.n α c (r.posAt t))) H) ∨
  ∃ a ∈ palette w.1.col, Sound w.1.n (palette w.1.col)
    (Finset.univ.image fun i => (shape w.1.n α c (r.posAt t) i, if i = l then a else w.1.col i))

/-- The leader `l` looks at time `t`, and the break is not complete. -/
def LeadLooks (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  r.Looks t l ∧ (∃ b, Leads (shape w.1.n α c (r.posAt t)) b l) ∧
    ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (shape w.1.n α c (r.posAt t))) h

/-- The leader `l` begins a break and later finds its view sound or a homecoming, `k` times, at the times `a i < b i`,
before the start is over. -/
def Returns (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (k : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i < k, a i < b i ∧ (LeadLooks r α c (a i) l ∧ ¬ Sees r α c (a i) l) ∧ LeadLooks r α c (b i) l ∧
    Sees r α c (b i) l ∧ ∀ s ≤ b i, ¬ Over r α c s) ∧ ∀ i, i + 1 < k → b i ≤ a (i + 1)

/-- **Task S3, few returns**, REFUTED (`not_fewReturns`, `Async/SevenFewReturns.lean`): a leader comes back from a break at
most `n` times before the start is over. -/
def FewReturns : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ l k a b, Returns r α c l k a b → k ≤ w.1.n

/-- **Task S4, the length of the start**, VACUOUS, since `PhiDrops` and `FewReturns` are false: with the three statements above, the start is over within `C` times
`epochs` epochs. -/
def StartLength : Prop := PhiDrops → FewReturns → Span → ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-- **Task S5, the other way into a frame**, REFUTED (`SevenRowInside.not_rowOver`): from a level row in a frame (leaders may
have old targets of rule
C) the start is over in time, near the height of the row. -/
def RowOver : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
  2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧
    ∀ i, |r.posAt u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α ∧
      |aimAt r u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α

/-- **Task S6**, STATED ONLY, a first step for `OverClean`, not used by the assembly: every event keeps the start over. -/
def OverKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk),
  EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  Framed α c (r.posAt t) (aimAt r t) → Over r α c t → Over r α c (t + 1)

/-- **Task S7, from the end of the start to a clean state**, PROVED (`SevenEvenClimb.overClean`); `E` bounds the spread of
places and targets in
minimum moves. -/
def OverClean : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
  Over r α c s → ∀ E : ℕ, (∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) →
  ∀ T, r.EpochsBetween (C * (E + 1)) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col

/-- **Task S8**, PROVED: `clean_keeps` (`Async/SevenService.lean`): every event keeps a clean state clean. -/
def CleanKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, Clean α c (r.posAt t) (aimAt r t) w.1.col →
    Clean α c (r.posAt (t + 1)) (aimAt r (t + 1)) w.1.col

/-- **Task S9, from a clean state to the goal**, PROVED: `cleanServes` (`Async/SevenService.lean`); it replaces `P7_service`, which is false for the sixth
revision. -/
def CleanServes : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Clean α c (r.posAt s) (aimAt r s) w.1.col → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → asyncGoal.holdsFrom w.1.col r.posAt T

/-! ## Up to the first frame the third and the seventh revision run alike

For one colour and for at most four robots they always run alike. -/

/-- Teams for which the frame rules never act. -/
def Small (w : ColouredWorld) : Prop := w.n ≤ 4 ∨ ∀ a b, w.col a = w.col b

/-- What is seen in a *Look* in which the two programs agree. -/
def Alike (w : ColouredWorld) (cf : Fin w.n → P × Fin w.m) : Prop :=
  (Function.Injective fun j => (cf j).1) ∧ (∀ j, (cf j).2 = w.col j) ∧
    (¬ Small w → ¬ ∃ α c, IsFrame w.n α c (Finset.univ.image fun j => (cf j).1))

/-- The two programs compute the same in such a *Look*. -/
theorem dest_three {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cf : Fin w.1.n → P × Fin w.1.m} (h : Alike w.1 cf) (i : Fin w.1.n) :
    program.dest w.1.m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cf i)) =
      Three.program.dest w.1.m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cf i)) := by
  obtain ⟨hp, hcol, hs⟩ := h
  have h1 := program_look δ adv cf i hF
  have h2 := Three.program_look δ adv cf i hF
  obtain ⟨p, rfl⟩ : ∃ p : Fin w.1.n → P, cf = fun j => (p j, w.1.col j) :=
    ⟨fun j => (cf j).1, funext fun j => Prod.ext rfl (hcol j)⟩
  have hv : Two.ViewOf p w.1.col i (othersOf (fun j => (p j, w.1.col j)) i) := Two.viewOf hp w.2.2.2 i
  have hsc : Scene (p i) (w.1.col i) (othersOf (fun j => (p j, w.1.col j)) i) := scene_of_world w.2 hp i
  have hsame : ∀ σ, worldDest σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) =
      Three.worldDest σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) := fun σ => by
    refine congrArg (only (p i)) (funext fun t => propext (step_three ?_ t))
    by_cases hS : Small w.1
    · left
      by_cases hK : (pal (othersOf (fun j => (p j, w.1.col j)) i)).card ≤ 1
      · exact .inl hK
      · right
        have h3 := hsc.three_le hK
        have h4 := hv.card
        rcases hS with hS | hS
        · omega
        · exact absurd (hv.pal_iff.2 hS) hK
    · right
      have hn : 5 ≤ w.1.n := by by_contra h; exact hS (.inl (by omega))
      rw [hv.card, hv.pos_eq]
      exact ⟨hs hS, fun ⟨α, c, he⟩ => hs hS ⟨α, c, equi_frame hn he⟩⟩
  have h1' := h1.trans ((hsame _).trans h2.symm)
  have := congrArg (adv.frames i).toLocal h1'
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

/-- The run of the third revision with the same events and choices. -/
def threeRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Three.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem threeRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((threeRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (threeRun_kind r t) (r.adv t) (r.ev t) i

theorem threeRun_looks (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (threeRun r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := threeRun_kind r t i
  rw [h.2] at this
  cases h' : ((threeRun r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem threeRun_completes (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (threeRun r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := threeRun_kind r t i
  rw [hy] at this
  cases h' : ((threeRun r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem threeRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (threeRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, threeRun_completes r h⟩, hr.2.2⟩

theorem threeRun_epochs {r : SepERun (axesAt δ) program w.1 w.junk} {T : ℕ} :
    ∀ {k s : ℕ}, r.EpochsBetween k s T → (threeRun r).EpochsBetween k s T
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      exact ⟨a, b, h1, h2, h3, threeRun_looks r h4, threeRun_completes r h5⟩⟩, threeRun_epochs h⟩

theorem coloured_at {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) :
    ∀ t, Columns.Coloured w.1.col (r.state t)
  | 0 => fun i => by
    show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
    rw [hr.1]; exact ⟨rfl, rfl⟩
  | t + 1 => (Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
      (r.state (t + 1)) rfl).1

/-- **As long as every *Look* is one in which the programs agree, the two runs are in the same state.** -/
theorem threeRun_until {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) :
    ∀ t, (∀ s < t, Alike w.1 (r.state s).seen) →
      (threeRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ Alike w.1 cf
  | 0, _ => ⟨rfl, fun i a cf h => by cases h⟩
  | t + 1, hT => by
    obtain ⟨he, hl⟩ := threeRun_until hr t fun s hs => hT s (by omega)
    have hA := hT t (by omega)
    have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
    show ((threeRun r).state t).run _ _ (r.adv t) (r.ev t) = (r.state t).run _ _ (r.adv t) (r.ev t) ∧
      ∀ i a cf, ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = .looked a cf → _
    rw [he]
    generalize r.state t = s at hl hA
    have upd : ∀ (j : Fin w.1.n) (p : Phase (colouredSystem (axesAt δ) w.1.n w.1.m)),
        (∀ a cf, p ≠ .looked a cf) → ∀ i a cf, Function.update s.phase j p i = .looked a cf →
          s.phase i = .looked a cf := by
      intro j p hp i a cf h
      by_cases hj : i = j
      · subst hj; rw [Function.update_self] at h; exact absurd h (hp a cf)
      · rwa [Function.update_of_ne hj] at h
    cases r.ev t with
    | idle => exact ⟨rfl, hl⟩
    | look j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle =>
        simp only [EState.run, hp] at h
        by_cases hj : i = j
        · subst hj
          rw [Function.update_self] at h
          injection h with h1 h2
          subst h1 h2
          exact ⟨hF, hA⟩
        · rw [Function.update_of_ne hj] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y => simp only [EState.run, hp] at h; exact hl i a cf h
    | compute j =>
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | moving y => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | looked a' cf' =>
        obtain ⟨h1, h2⟩ := hl j a' cf' hp
        have hd := dest_three h1 h2 j
        simp only [EState.run, hp]
        refine ⟨EState.ext' rfl ?_, fun i a cf h => hl i a cf (upd j _ (by simp) i a cf h)⟩
        exact congrArg (fun D => Function.update s.phase j
          (Phase.moving ((colouredSystem (axesAt δ) w.1.n w.1.m).move a' cf' j D))) hd.symm
    | progress j q =>
      refine ⟨rfl, fun i a cf h => hl i a cf ?_⟩
      cases hp : s.phase j with
      | idle => simpa only [EState.run, hp] using h
      | looked a' cf' => simpa only [EState.run, hp] using h
      | moving y =>
        simp only [EState.run, hp] at h
        split_ifs at h <;> exact h
    | arrive j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y =>
        simp only [EState.run, hp] at h
        exact hl i a cf (upd j _ (by simp) i a cf h)

section same

variable {r : SepERun (axesAt δ) program w.1 w.junk}

theorem big {w : SepWorld} (h : ¬ Small w.1) : 5 ≤ w.1.n ∧ ∃ i j, w.1.col i ≠ w.1.col j := by
  unfold Small at h
  push Not at h
  exact ⟨h.1, h.2⟩

theorem not_small (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) : ¬ Small w.1 := by
  rintro (h | h)
  · omega
  · obtain ⟨i, j, hij⟩ := h2; exact hij (h i j)

theorem alike_until (hr : EAdmitted (axesAt δ) w.1 r) : ∀ t,
    (¬ Small w.1 → ∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
      ∀ s < t, Alike w.1 (r.state s).seen
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | t + 1, h0, s, hs => by
    have ih := alike_until hr t fun hS s hs => h0 hS s (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
    · exact ih s h
    have he := (threeRun_until hr s ih).1
    have hpos : (threeRun r).posAt s = r.posAt s := by
      funext i
      show (((threeRun r).state s).conf i).1.1 = _
      rw [he]; rfl
    refine ⟨?_, fun j => (coloured_at hr s j).1, fun hS ⟨α, c, hF⟩ => h0 hS s hs α c hF⟩
    show Function.Injective (r.posAt s)
    rw [← hpos]
    by_cases hS : Small w.1
    · exact (loose_all (threeRun_admitted hr) hS s).injective w.2.2.1
    · have hno : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image ((threeRun r).posAt s)) := by
        rw [hpos]; exact h0 hS s hs
      cases phase_all (threeRun_admitted hr) (big hS).1 (big hS).2 s with
      | framed α' c' h => exact absurd h.isFrame (hno _ _)
      | early h _ _ => exact h.injective w.2.2.1
      | row L R k h _ => exact fun a b e => h.inj (congrArg (fun q : P => q 0) e)

/-- **Up to the first frame places and targets of the two runs agree**; for small teams at every time. -/
theorem threeRun_same (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ}
    (h0 : ¬ Small w.1 → ∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) :
    (threeRun r).posAt t = r.posAt t ∧ Three.aimAt (threeRun r) t = aimAt r t := by
  obtain ⟨he, hl⟩ := threeRun_until hr t (alike_until hr t h0)
  constructor
  · funext i
    show (((threeRun r).state t).conf i).1.1 = _
    rw [he]; rfl
  · funext i
    show Two.aimBy Three.program ((threeRun r).state t) i = Two.aimBy program (r.state t) i
    rw [he]
    unfold Two.aimBy
    cases hp : (r.state t).phase i with
    | idle => rfl
    | moving y => rfl
    | looked a cf =>
      obtain ⟨h1, h2⟩ := hl i a cf hp
      simp only [Two.stopBy]
      rw [dest_three h1 h2 i]

/-- The first frame of a run. -/
theorem first_frame {t : ℕ} (h : ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) :
    ∃ s ≤ t, (∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) ∧
      ∀ u < s, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u)) := by
  have hex : ∃ s, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt s)) := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun u hu α c hF => Nat.find_min hex hu ⟨α, c, hF⟩⟩

end same

/-! ## One event of a run -/

section events

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- In a frame the frame rules act. -/
theorem frame_rule {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {α c : ℝ} (hF : IsFrame n α c (Finset.univ.image p)) {σ : ℝ} {D : P} (h : Step σ (p i) O D) : OnFrame σ (p i) O D := by
  have hK : ¬ (pal O).card ≤ 1 := by
    rw [hv.pal_iff]; obtain ⟨a, b, hab⟩ := h2; exact fun h => hab (h a b)
  have hs : ¬ Shared (p i) O := by
    rw [hv.shared]; rintro ⟨a, b, hab, e⟩; exact hab (hx e)
  have h3 : ¬ O.card = 3 := by have := hv.card; omega
  have hf : ∃ α c, IsFrame (O.card + 1) α c (pos (p i) O) := by rw [hv.card, hv.pos_eq]; exact ⟨α, c, hF⟩
  unfold Step at h
  rcases h with ⟨⟨a, -⟩, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, ⟨⟨-, a⟩, -⟩ | ⟨-, ⟨-, b⟩ | ⟨a, -⟩⟩⟩⟩⟩⟩
  · exact absurd a hK
  · exact absurd a hs
  · exact absurd a hK
  · exact absurd a h3
  · exact absurd hf a
  · exact b
  · exact absurd hf a

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the rules, either `D`
or at least the minimum move away. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      (β = 1 ∨ δ ≤ dist (p i) (Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i)) ∧
      Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  rcases hmv.2 with e | hd
  · exact ⟨_, _, 1, hσ, zero_le_one, le_rfl, fun k => by rw [e]; ring, .inl rfl,
      worldDest_spec hσ (scene_of_world w.2 hp i)⟩
  · obtain ⟨β, h0, h1, hb⟩ := Two.Pre.seg hmv.1
    exact ⟨_, _, β, hσ, h0, h1, hb, .inr hd, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- Robot `i` looks: it was at its target, and its new target is `z`. -/
def LookAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) (z : P) : Prop :=
  ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
    r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
    Two.ViewOf (r.posAt t) w.1.col i O ∧ Scene (r.posAt t i) (w.1.col i) O ∧ (σ = 1 ∨ σ = -1) ∧
    0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
    (β = 1 ∨ δ ≤ dist (r.posAt t i) z) ∧ Step σ (r.posAt t i) O D

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks. -/
theorem run_event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t)) :
    ((r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, LookAt r t i z) ∧ ∀ i, r.Looks t i → ∃ z, LookAt r t i z := by
  have hc := coloured_at hr t
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  have look : ∀ i, (r.state t).phase i = .idle → r.posAt (t + 1) = r.posAt t →
      aimAt r (t + 1) = Function.update (aimAt r t) i (Two.stopBy program δ (r.adv t) (r.state t).seen i) →
      ∃ z, LookAt r t i z := by
    intro i hph hpos hg
    have hidle : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hph]; rfl
    rw [e] at hg
    obtain ⟨σ, D, β, hσ, h0, h1, hz, hd, hD⟩ := stop_dest (hr.2.2.left t) hp i
    exact ⟨_, σ, D, β, _, hidle, hpos, hg, Two.viewOf hp w.2.2.2 i, scene_of_world w.2 hp i, hσ, h0, h1, hz, hd, hD⟩
  constructor
  · rcases hcase with h | h | ⟨i, hph, hpos, hg⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨i, look i hph hpos hg⟩)
  · intro i hl
    refine look i hl.2 ?_ ?_
    · funext j
      show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hl.1]; simp [EState.run, hl.2]
    · funext j
      show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
      rw [hl.1]
      by_cases hj : j = i
      · subst hj
        simp [EState.run, hl.2, Two.aimBy]
      · rw [Function.update_of_ne hj]
        simp [EState.run, hl.2, Two.aimBy, aimAt, Function.update_of_ne hj]

/-- **One event keeps the frame invariant**, with the same `α` and `c`. -/
theorem framed_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {t : ℕ} {α c : ℝ} (h : Framed α c (r.posAt t) (aimAt r t)) :
    Framed α c (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  have hF := h.isFrame
  have hx := h.inj hn
  obtain ⟨hα, e, he⟩ := h
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, -, hD⟩
  · rw [hp, hg]; exact ⟨hα, e, he⟩
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨?_, (he j).2⟩⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨β, h0, h1, eq⟩ := Two.Pre.seg hq
      rw [Function.update_self, eq 0]
      exact plane_between hn hα (he j).1 (he j).2 (on_way h0 h1)
    · rw [Function.update_of_ne hj]; exact (he j).1
  · rw [hp, hg]
    refine ⟨hα, e, fun j => ⟨(he j).1, ?_⟩⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact (he j).2
    subst hj
    rw [Function.update_self, hz 0]
    refine plane_between hn hα (he j).1 ?_ (on_way h0 h1)
    have hG := frame_rule hn hv h2 hx hF hD
    have hw : worldDest σ (r.posAt t j) O = D := step_unique hσ hsc (worldDest_spec hσ hsc) hD
    have := worldDest_cell hσ hsc (by rw [hv.card]; exact hn) (α := α) (c := c)
      (by rw [hv.card, hv.pos_eq]; exact hF) (by rw [hw]; exact hG) (i := e j)
      (by rw [hv.card]; exact (e j).isLt) (by rw [hv.card]; exact (he j).1)
    rwa [hv.card, hw] at this

end events

/-! ## Order, frame, row and small teams: PROVED -/

/-- **P2-b**: the frame stays. -/
theorem p2_frame : P2_frame := by
  intro δ _ w r hr hn h2 α c s h t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact framed_succ hr hn h2 ih

/-- **P2-c**: whenever the places are a frame, all targets are in the cells of their robots. -/
theorem p2_enter : P2_enter := by
  intro δ hδ w r hr hn h2 α c t hF
  obtain ⟨s, hst, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hF⟩
  obtain ⟨e1, e2⟩ := threeRun_same hr fun _ => h0
  have hFr := Three.p2_enter δ hδ w (threeRun r) (threeRun_admitted hr) hn h2 α₀ c₀ s (by rw [e1]; exact h1)
  rw [e1, e2] at hFr
  have := p2_frame δ hδ w r hr hn h2 α₀ c₀ s hFr t hst
  obtain ⟨rfl, rfl⟩ := frame_same hn hF this.isFrame
  exact this

/-- **P5-b1**: a frame that is new is a level row. -/
theorem enterRow : EnterRow := by
  intro δ _ w r hr hn h2 α c t h0 h1
  obtain ⟨e1, -⟩ := threeRun_same hr (t := t) fun _ s hs => h0 s hs.le
  obtain ⟨f1, f2⟩ := threeRun_same hr (t := t + 1) fun _ s hs => h0 s (by omega)
  have := enter_row (threeRun_admitted hr) hn h2 (t := t) (α := α) (c := c) (by rw [e1]; exact h0 t le_rfl)
    (by rw [f1]; exact h1)
  rwa [f1, f2] at this

/-- **P5-b2**: the spacing of the first frame is bounded by the size of the start. -/
theorem spacing : Spacing := by
  intro δ _ w r hr hn h2 α c t h0 h1
  obtain ⟨e1, -⟩ := threeRun_same hr (t := t) fun _ => h0
  exact spacing_le (threeRun_admitted hr) hn h2 (t := t) (α := α) (c := c)
    (fun s hs => by rw [(threeRun_same hr (t := s) fun _ u hu => h0 u (hu.trans hs)).1]; exact h0 s hs)
    (by rw [e1]; exact h1)

/-- **P2-a**: the order before the frame, and always for small teams. -/
theorem p2_early : P2_early := by
  intro δ hδ w r hr t hinj hno
  have h0 : ¬ Small w.1 → ∀ s ≤ t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)) :=
    fun hS s hs α c hF => hno (big hS).1 (big hS).2 s hs α c (p2_enter δ hδ w r hr (big hS).1 (big hS).2 α c s hF)
  have e : ∀ s ≤ t, (threeRun r).posAt s = r.posAt s ∧ Three.aimAt (threeRun r) s = aimAt r s := fun s hs =>
    threeRun_same hr fun hS u hu => h0 hS u (by omega)
  have := Three.p2_early δ hδ w (threeRun r) (threeRun_admitted hr) t (by rw [(e t le_rfl).1]; exact hinj)
    fun hn h2 s hs α c hF => hno hn h2 s hs α c (by rw [(e s hs).1, (e s hs).2] at hF; exact hF)
  rwa [(e t le_rfl).1, (e t le_rfl).2] at this

/-- **No two robots ever meet**: P2, second part, for every start. -/
theorem collisionFree : CollisionFree program := by
  intro δ hδ w r hr t
  by_cases h : ¬ Small w.1 ∧ ∃ s ≤ t, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt s))
  · obtain ⟨hS, s, hs, α, c, hF⟩ := h
    obtain ⟨hn, h2⟩ := big hS
    have := (p2_frame δ hδ w r hr hn h2 α c s (p2_enter δ hδ w r hr hn h2 α c s hF) t hs).inj hn
    exact fun a b e => this (congrArg (fun q : P => q 0) e)
  · exact (alike_until hr (t + 1) (fun hS s hs α c hF => h ⟨hS, s, by omega, α, c, hF⟩) t (by omega)).1

/-- **P2-d**: robots of one colour never meet. -/
theorem p2_oneColour : P2_oneColour := fun δ hδ w r hr _ t => collisionFree δ hδ w r hr t

/-- Separation in the time of Theorem 2 for at most four robots, or for one colour. -/
theorem time_small (hδ : 0 < δ) (hs : Small w.1) :
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (6 * epochs δ w.1) := by
  intro r hr T hE
  have e : (threeRun r).posAt = r.posAt := funext fun t => (threeRun_same hr fun h => absurd hs h).1
  have := Three.time_small hδ hs (threeRun r) (threeRun_admitted hr) T (threeRun_epochs hE)
  rwa [e] at this

/-- **P6**: teams of at most four robots. -/
theorem p6_small : P6_small := ⟨6, fun _ hδ _ hn => time_small hδ (.inl hn)⟩

/-- **P7-a**: at least five robots of one colour. -/
theorem p7_oneColour : P7_oneColour := ⟨6, fun _ hδ _ _ hc => time_small hδ (.inr hc)⟩

/-- **P3 without "for ever"** (p. 187, repaired rule A): with at least two colours, at some time within the first `n`
epochs all abscissae are distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hE : r.EpochsBetween w.1.n 0 T) : ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have h0 : ¬ Small w.1 → ∀ s ≤ T, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)) :=
    fun hS s hs α c hF => hcon ⟨s, hs, (p2_enter δ hδ w r hr (big hS).1 (big hS).2 α c s hF).inj (big hS).1⟩
  obtain ⟨t, ht, hi⟩ := Three.exists_distinct_columns hδ (threeRun_admitted hr) h2 (threeRun_epochs hE)
  rw [(threeRun_same hr fun hS u hu => h0 hS u (by omega)).1] at hi
  exact hcon ⟨t, ht, hi⟩

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- P2-a and P2-b give the order of places and targets at every time. -/
theorem lanes_of (ha : P2_early) (hb : P2_frame) : P2_lanes := by
  intro δ hδ w r hr t hinj
  by_cases h : 5 ≤ w.1.n ∧ (∃ i j, w.1.col i ≠ w.1.col j) ∧
      ∃ s ≤ t, ∃ α c, Framed α c (r.posAt s) (aimAt r s)
  · obtain ⟨hn, h2, s, hs, α, c, hF⟩ := h
    exact (hb δ hδ w r hr hn h2 α c s hF t hs).lanes hn
  · exact ha δ hδ w r hr t hinj fun hn h2 s hs α c hF => h ⟨hn, h2, s, hs, α, c, hF⟩

/-- One event keeps the order if places and targets are in order. -/
theorem order_succ (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (h : Lanes (r.posAt t) (aimAt r t))
    {i j : Fin w.1.n} (hij : r.posAt t i 0 < r.posAt t j 0) :
    r.posAt (t + 1) i 0 < r.posAt (t + 1) j 0 := by
  have hcase := (Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl).2
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧ _) at hcase
  rcases hcase with ⟨hp, -⟩ | ⟨k, q, hq, hp, -⟩ | ⟨k, -, hp, -⟩
  · rwa [hp]
  · have hq0 : min (r.posAt t k 0) (aimAt r t k 0) ≤ q 0 ∧ q 0 ≤ max (r.posAt t k 0) (aimAt r t k 0) := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
      have e : (a • r.posAt t k + b • aimAt r t k) 0 = a * r.posAt t k 0 + b * aimAt r t k 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [e]
      have m1 := min_le_left (r.posAt t k 0) (aimAt r t k 0)
      have m2 := min_le_right (r.posAt t k 0) (aimAt r t k 0)
      have m3 := le_max_left (r.posAt t k 0) (aimAt r t k 0)
      have m4 := le_max_right (r.posAt t k 0) (aimAt r t k 0)
      obtain rfl : a = 1 - b := by linarith
      constructor <;> nlinarith
    have hl := h i j hij
    rw [hp]
    by_cases hik : i = k
    · subst hik
      have hji : j ≠ i := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      rw [Function.update_self, Function.update_of_ne hji]
      exact (hq0.2.trans_lt hl).trans_le (min_le_left _ _)
    · rw [Function.update_of_ne hik]
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self]
        exact ((le_max_left _ _).trans_lt hl).trans_le hq0.1
      · rwa [Function.update_of_ne hjk]
  · rwa [hp]

/-- **P2, the order, from the order of places and targets.** -/
theorem order_of (h : P2_lanes) : P2_order := by
  intro δ hδ w r hr t hinj
  have key : ∀ d, Function.Injective (fun i => r.posAt (t + d) i 0) ∧
      ∀ i j, r.posAt t i 0 < r.posAt t j 0 → r.posAt (t + d) i 0 < r.posAt (t + d) j 0 := by
    intro d
    induction d with
    | zero => exact ⟨hinj, fun _ _ h => h⟩
    | succ d ih =>
      have hl := h δ hδ w r hr (t + d) ih.1
      have ho : ∀ i j, r.posAt t i 0 < r.posAt t j 0 →
          r.posAt (t + (d + 1)) i 0 < r.posAt (t + (d + 1)) j 0 :=
        fun i j hij => order_succ hr hl (ih.2 i j hij)
      refine ⟨fun i j e => ?_, ho⟩
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t i 0 ≠ r.posAt t j 0) with h' | h'
      · exact (ho i j h').ne e
      · exact (ho j i h').ne' e
  intro t' ht' i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
  exact (key d).2 i j hij

/-- P2, the order, in the form used below: distinct abscissae stay distinct. -/
theorem distinct_after (h : P2_order) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) {t t' : ℕ}
    (hinj : Function.Injective (fun i => r.posAt t i 0)) (ht : t ≤ t') :
    Function.Injective (fun i => r.posAt t' i 0) := by
  intro i j e
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t i 0 ≠ r.posAt t j 0) with h' | h'
  · exact (h δ hδ w r hr t hinj t' ht i j h').ne e
  · exact (h δ hδ w r hr t hinj t' ht j i h').ne' e

/-- **P2, the order**: distinct abscissae keep their order for ever. -/
theorem p2_order : P2_order := order_of (lanes_of p2_early p2_frame)

/-- **P3**, with `C = 1`. -/
theorem p3_columns : P3_columns := by
  refine ⟨1, fun δ hδ w r hr h2 T hE t ht => ?_⟩
  rw [one_mul] at hE
  obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2 hE
  exact distinct_after p2_order hδ hr hinj (by omega)

/-! ### Epochs -/

theorem epochs_add : ∀ (a : ℕ) {b s T : ℕ}, r.EpochsBetween (a + b) s T →
    ∃ u, r.EpochsBetween a s u ∧ r.EpochsBetween b u T
  | 0, b, s, T, h => ⟨s, le_refl s, by rwa [Nat.zero_add] at h⟩
  | a + 1, b, s, T, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨u, h1, h2⟩ := epochs_add a h
    exact ⟨u, ⟨v, hv, h1⟩, h2⟩

theorem epochs_le : ∀ {a s T : ℕ}, r.EpochsBetween a s T → s ≤ T
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hv, h⟩ => hv.1.trans (epochs_le h)

theorem epochs_later : ∀ {a s T T' : ℕ}, r.EpochsBetween a s T → T ≤ T' → r.EpochsBetween a s T'
  | 0, _, _, _, h, h' => le_trans h h'
  | _ + 1, _, _, _, ⟨v, hv, h⟩, h' => ⟨v, hv, epochs_later h h'⟩

theorem epochs_fewer {a a' s T : ℕ} (h : r.EpochsBetween a s T) (ha : a' ≤ a) :
    r.EpochsBetween a' s T := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨u, h1, h2⟩ := epochs_add a' h
  exact epochs_later h1 (epochs_le h2)

/-- A fair run has any number of epochs. -/
theorem epochs_exist (hf : r.Fair) : ∀ a s, ∃ T, r.EpochsBetween a s T
  | 0, s => ⟨s, le_refl s⟩
  | a + 1, s => by
    choose x y hx hxy hl hc using fun i => r.cycle_of_fair hf i s
    obtain ⟨T, hT⟩ := epochs_exist hf a (s + Finset.univ.sup fun i => y i + 1)
    refine ⟨T, _, ⟨Nat.le_add_right _ _, fun i => ⟨x i, y i, hx i, hxy i, ?_, hl i, hc i⟩⟩, hT⟩
    have : y i + 1 ≤ Finset.univ.sup fun i => y i + 1 :=
      Finset.le_sup (f := fun i => y i + 1) (Finset.mem_univ i)
    omega

theorem epochs_earlier {s s' : ℕ} (hs : s' ≤ s) : ∀ {a T : ℕ}, r.EpochsBetween a s T → r.EpochsBetween a s' T
  | 0, _, h => hs.trans h
  | _ + 1, _, ⟨u, ⟨h1, h3⟩, h⟩ => ⟨u, ⟨hs.trans h1, fun i => by
      obtain ⟨a, b, x1, x2⟩ := h3 i
      exact ⟨a, b, hs.trans x1, x2⟩⟩, h⟩

theorem start_at (hr : EAdmitted (axesAt δ) w.1 r) : r.posAt 0 = w.1.start := by
  funext i
  show (r.c₀ i).1.1 = _
  rw [hr.1]; rfl

/-! ## The assembly: PROVED from the open statements -/

/-- Heights stay in a band that contains the start and all targets. -/
theorem band (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) {A B : ℝ} (h0 : ∀ i, A ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ B) :
    ∀ t, (∀ s < t, ∀ i, A ≤ aimAt r s i 1 ∧ aimAt r s i 1 ≤ B) → ∀ i, A ≤ r.posAt t i 1 ∧ r.posAt t i 1 ≤ B
  | 0, _, i => by rw [start_at hr]; exact h0 i
  | t + 1, h, i => by
    have ih := band hδ hr h0 t fun s hs => h s (by omega)
    rcases (run_event hr (collisionFree δ hδ w r hr t)).1 with ⟨hp, -⟩ | ⟨k, q, hq, hp, -⟩ | ⟨k, z, σ, D, β, O, -, hp, -⟩
    · rw [hp]; exact ih i
    · rw [hp]
      by_cases hk : i = k
      · subst hk
        obtain ⟨β, b0, b1, e⟩ := Two.Pre.seg hq
        rw [Function.update_self, e 1]
        obtain ⟨p1, p2⟩ := ih i
        obtain ⟨a1, a2⟩ := h t (by omega) i
        constructor <;> nlinarith
      · rw [Function.update_of_ne hk]; exact ih i
    · rw [hp]; exact ih i

/-- **From the end of the start to a clean state**, in the time of Theorem 2, if places and targets are in a band whose
width the start allows. -/
theorem clean_of_over {C : ℕ} (hC : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
      ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
      Framed α c (r.posAt s) (aimAt r s) → Over r α c s → ∀ E : ℕ,
      (∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) →
      ∀ T, r.EpochsBetween (C * (E + 1)) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col)
    (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ} {s T : ℕ}
    (hF : Framed α c (r.posAt s) (aimAt r s)) (hO : Over r α c s) {A B : ℝ}
    (ha : ∀ i, A ≤ aimAt r s i 1 ∧ aimAt r s i 1 ≤ B) (hp : ∀ i, A ≤ r.posAt s i 1 ∧ r.posAt s i 1 ≤ B)
    (hw : 2 * (B - A) + α ≤ 26 * height w.1 + 12 * width w.1) (hE : r.EpochsBetween (27 * C * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  refine hC δ hδ w hn h2 r hr α c s hF hO (26 * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊)) (fun i j => ?_) T
    (epochs_fewer hE ?_)
  · have c1 := Nat.le_ceil (height w.1 / δ)
    have c2 := Nat.le_ceil (width w.1 / δ)
    have c3 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ := Nat.cast_nonneg _
    have b1 : |aimAt r s i 1 - aimAt r s j 1| ≤ B - A := by
      rw [abs_le]; constructor <;> linarith [(ha i).1, (ha i).2, (ha j).1, (ha j).2]
    have b2 : |r.posAt s i 1 - r.posAt s j 1| ≤ B - A := by
      rw [abs_le]; constructor <;> linarith [(hp i).1, (hp i).2, (hp j).1, (hp j).2]
    calc _ ≤ (26 * height w.1 + 12 * width w.1) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
      _ = 26 * (height w.1 / δ) + 12 * (width w.1 / δ) := by ring
      _ ≤ _ := by push_cast; linarith
  · have h1 := n_le_epochs hδ w
    have h3 : ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ ≤ epochs δ w.1 := Nat.le_mul_of_pos_left _ (by omega)
    calc C * (26 * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) + 1) ≤ C * (27 * epochs δ w.1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 27 * C * epochs δ w.1 := by ring

/-- What a spacing that the start allows gives, for `κ` colours, `2 κ ≤ n`. -/
theorem spacing_budget {n κ : ℕ} {α W H : ℝ} (hα : 0 < α) (hn : 5 ≤ n) (hκ : 2 * κ ≤ n) (hs : 2 * (α * half n) ≤ W + 2 * H) :
    (12 * (κ : ℝ) + 13) * α ≤ 12 * W + 24 * H := by
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hκr : 2 * (κ : ℝ) ≤ n := by exact_mod_cast hκ
  have e : half n = ((n : ℝ) - 1) / 2 := rfl
  rw [e] at hs
  nlinarith

theorem height_bounds (w : SepWorld) : (∀ i, (⨅ i, w.1.start i 1) ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ ⨆ i, w.1.start i 1) :=
  fun i => ⟨ciInf_le (Set.finite_range fun i => w.1.start i 1).bddBelow i,
    le_ciSup (Set.finite_range fun i => w.1.start i 1).bddAbove i⟩

theorem height_nonneg (w : SepWorld) : 0 ≤ height w.1 := by
  have h := height_bounds w ⟨0, w.2.1⟩
  have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
  linarith [h.1, h.2]

/-- **A clean state in time**: at least five robots of two colours, any start. -/
def CleanInTime : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ u ≤ T, ∃ α c, Clean α c (r.posAt u) (aimAt r u) w.1.col ∧ 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1

/-- **`CleanInTime` from the open statements.**  Two ways: the start is a frame (`StartLength`), or the first frame is a
level row (`RowOver`); then `OverClean`. -/
theorem cleanInTime_of (h5 : P5_frame) (hp : PhiDrops) (hf : FewReturns) (hs : Span) (hl : StartLength) (ho : RowOver)
    (hc : OverClean) : CleanInTime := by
  obtain ⟨C₁, h5⟩ := h5
  obtain ⟨C₂, hl⟩ := hl hp hf hs
  obtain ⟨C₃, ho⟩ := ho
  obtain ⟨C₄, hc⟩ := hc
  refine ⟨(1 + C₁) + ((C₂ + C₃) + 27 * C₄), fun δ hδ w hn h2 r hr T hE => ?_⟩
  rw [add_mul, add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have hκ := two_colours_le w
  have hH := height_nonneg w
  -- a frame, and the first one
  obtain ⟨T₀, d₁, d₂⟩ := epochs_add _ e₁
  have hd : ∀ t ≥ T₀, Function.Injective (fun i => r.posAt t i 0) := by
    obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2
      (epochs_fewer d₁ (by rw [one_mul]; exact n_le_epochs hδ w))
    exact fun t ht => distinct_after p2_order hδ hr hinj (by omega)
  obtain ⟨α', c', hF'⟩ := h5 δ hδ w hn h2 r hr T₀ hd T₁ d₂
  obtain ⟨t₀, ht₀, ⟨α, c, hF₀⟩, hmin⟩ := first_frame (r := r) ⟨α', c', hF' T₁ le_rfl⟩
  have hfr := p2_frame δ hδ w r hr hn h2 α c t₀ (p2_enter δ hδ w r hr hn h2 α c t₀ hF₀)
  have hα := spacing δ hδ w r hr hn h2 α c t₀ hmin hF₀
  have hα0 : 0 < α := hF₀.1
  have hb := spacing_budget (κ := (palette w.1.col).card) hα0 hn hκ hα
  have l₂ := epochs_le e₂
  have l₃ := epochs_le e₃
  have hκ0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hκα := mul_nonneg hκ0 hα0.le
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    subst h0
    have hst : IsFrame w.1.n α c (Finset.univ.image w.1.start) := by rw [← start_at hr]; exact hF₀
    obtain ⟨u, hu, hO⟩ := hl δ hδ w hn h2 r hr α c hst T₂
      (epochs_earlier (Nat.zero_le _) (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    by_cases hcl : ∃ v ≤ u, Clean α c (r.posAt v) (aimAt r v) w.1.col
    · obtain ⟨v, hv, h⟩ := hcl
      exact ⟨v, by omega, α, c, h, hα⟩
    have hB := height_bounds w
    have ha : ∀ v ≤ u, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r v i 1 ∧
        aimAt r v i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α := fun v hv =>
      hs δ hδ w hn h2 r hr α c hst _ _ hB v fun s hs h => hcl ⟨s, by omega, h⟩
    have hpos := band hδ hr (A := (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α)
      (B := (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
      (fun i => ⟨by nlinarith [(hB i).1], by nlinarith [(hB i).2]⟩) u fun s hs => ha s hs.le
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u (Nat.zero_le _)) hO (ha u le_rfl) hpos (by
      have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
      nlinarith) (epochs_earlier hu e₃)
    exact ⟨v, hv, α, c, h, hα⟩
  · -- the first frame is a level row
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hrow := enterRow δ hδ w r hr hn h2 α c d (fun u hu => hmin u (by omega)) hF₀
    obtain ⟨u, hu1, hu2, hO, hnear⟩ := ho δ hδ w hn h2 r hr α c (d + 1) (hfr _ le_rfl) hrow hα T₂
      (epochs_earlier ht₀ (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    obtain ⟨L, R, k, hk⟩ := hrow
    have hlev : ∀ i, r.posAt (d + 1) i 1 = r.posAt (d + 1) ⟨0, w.2.1⟩ 1 := fun i => hk.row _ _
    set Y := r.posAt (d + 1) ⟨0, w.2.1⟩ 1 with hY
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u hu1) hO
      (A := Y - (3 * (palette w.1.col).card + 3) * α) (B := Y + (3 * (palette w.1.col).card + 3) * α)
      (fun i => by
        have := abs_le.1 (hnear i).2
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (fun i => by
        have := abs_le.1 (hnear i).1
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (by nlinarith) (epochs_earlier hu2 e₃)
    exact ⟨v, hv, α, c, h, hα⟩

/-- A time bound gives a solution, since an admitted run is fair. -/
theorem solves_of_time {b : ℕ} (h : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk b) :
    (modelAt δ).Solves program w := by
  intro r hr
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 b 0
  obtain ⟨a, ha, h1, h2⟩ := h r hr T hT
  exact ⟨a, ha, T, h1, h2⟩

/-- **P7 from a clean state in time and the way from it to the goal**, for every world: small teams and one colour are
proved above. -/
theorem main_of (h : CleanInTime) (hc : CleanServes) : P7_main := by
  obtain ⟨C₁, h⟩ := h
  obtain ⟨C₂, hc⟩ := hc
  refine ⟨6 + (C₁ + C₂), fun δ hδ w => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((6 + (C₁ + C₂)) * epochs δ w.1) := by
    intro r hr T hE
    by_cases hS : Small w.1
    · exact time_small hδ hS r hr T (epochs_fewer hE (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    · obtain ⟨hn, h2⟩ := big hS
      have hE := epochs_fewer hE (a' := C₁ * epochs δ w.1 + C₂ * epochs δ w.1) (by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      obtain ⟨T₁, e₁, e₂⟩ := epochs_add _ hE
      obtain ⟨u, hu, α, c, hC, hα⟩ := h δ hδ w hn h2 r hr T₁ e₁
      exact hc δ hδ w hn h2 r hr α c u hC hα T (epochs_earlier hu e₂)
  exact ⟨solves_of_time key, key⟩

/-- **The lead back**: P7 for the seventh revision gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- **The assembly**: eight statements, six of them open, give `P7_main`, for all `n` and all starts. -/
theorem main_of_parts (h5 : P5_frame) (hp : PhiDrops) (hf : FewReturns) (hs : Span) (hl : StartLength) (ho : RowOver)
    (hc : OverClean) (hg : CleanServes) : P7_main :=
  main_of (cleanInTime_of h5 hp hf hs hl ho hc) hg

/-- **The whole plan**: the eight statements give Theorem 2 (p. 189); that no two robots meet needs none of them. -/
theorem theorem2_of_parts (h5 : P5_frame) (hp : PhiDrops) (hf : FewReturns) (hs : Span) (hl : StartLength)
    (ho : RowOver) (hc : OverClean) (hg : CleanServes) : Theorem2 ∧ CollisionFree program :=
  ⟨theorem2_of_P7 (main_of_parts h5 hp hf hs hl ho hc hg), collisionFree⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
