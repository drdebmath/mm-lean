module

public import MobilityMatters.Survey.Separation.Async.RevisedFive

@[expose] public section

/-!
# Sixth revision of the program for `separation/async`: a break goes down

Hub task 7047.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 and Lemma 6 with the algorithm and proof, pp. 186-189.  **The program here is our own (repaired) program,
never the printed one**: the printed program is not proved here, and nothing here says that the paper is right or
wrong.  No survey row is booked.

**The design is proposed, not proved right.**  Proved: the program is well defined and equivariant, one *Look* cannot
undo a deep break, and the open statements below give Theorem 2.  The open statements rest on a search in floating point
numbers and on arguments by hand.

## Why a sixth revision

The fifth revision is refuted (task 7043, `Async/FiveStart.lean`): a leader that leaves its base at a height of a follower
makes an accidental level row, and rule C leads it home; for five robots an old target of a follower does the same.

## What changes

In folded grid units, for a robot at height `0`, `κ` colours, and `w` the least height of a follower.

* **S, `Sound`**: as in the fifth revision, but a leader whose colour no follower has is not below the lowest row.
* **F, `Gate`**: a follower moves, as in the third revision, only if the places are sound for some own colour and *some*
  colours of the leaders; else it stays.  With the true colours of the leaders robots got stuck for `n = 5, 7`: a leader
  on a wrong row is seen by followers only.
* **B, `BreakAt`**: a leader in a view that is not sound goes **down** to `w - 2κ - 3 - n`, on the way out to `2/5`; only
  from `κ + 1` below all followers it goes sideways to `1/2`.  So no sideways move is near a follower, and the way down is
  steeper than every ray to a signal point.
* **E, `Broken`, `Sink`**: the break is complete when all leaders are at exactly `1/2` and nobody is **lower**; then all go
  down to that height, and then rule C leads the leaders home.

**Clause (c) of rule B is needed.**  If all followers are on one height that is not above the leader, the leader goes down
on the base column.  Without it the search found a fair cycle for `n = 6`: folded colours `1,0,0,0,0,1`, the followers
level at height `0`, the leaders at `(b + 0.08, 2)` and `(b' - 0.08, 1.5 - 0.08 tan 15°)`.  A leader that goes out above
the row crosses it while the other one is on it, this makes a level row, and rule C leads the leader home.

## The start: finiteness and length are separate statements

`Phi` is a potential for a run and one height `Ξ` that is fixed for the run: first the kind of the state (service, final
phase, neither), then the sum of the ranks of the leaders.  `StartPotential`: for some `Ξ` no event raises it (`PhiDrops`),
and it drops when a leader comes back from a break (`NoReturn`).  **It speaks only about states that a run from a start
that is a frame, with all robots idle, reaches; `PhiDrops` is false from planted old targets**, for example a target
above `Ξ`.  Proved from it: at most `6 n + 20` *returns* of a leader (`phi_le`, `returns_le`).
A return counts only if the leader looks in an unsound view and later in a sound one, both times off a level row and
without a complete break (`LeadLooks`).  This is narrower than the approved contract: a leader that rule C leads home on
a level row and that then breaks again is **not** counted.

`StartLength` is the other half: with so few returns the ways add up to `O(epochs)`.  The argument by hand: `n` grid units
are about the width; a break goes down at most the height of the start and `2κ + 3 + n`; a return is at most `1/3` long.
**Gap in this argument:** it does not bound the homecomings by rule C, which `Returns` does not count; a proof of
`StartLength` must bound them too.  It needs `κ = O(n)`: every colour is there twice (`WellFormed`), so `2 κ ≤ n` (`two_colours_le`).

**Changed since the approved contract.**  The rank there was refuted by a new kind of stop, a sideways move that stops on
the abscissa of a signal point (odd `n`: rank `1` on the base column, then `2` on a ray).  In `rank` the clauses for a
leader at an inside place now depend on the parity of `n` and compare angles.  `Ξ` is not always determined by the
start, so it stands under an existence quantifier.  The rules are those of the contract.

## Status

| source | Lean | status |
|---|---|---|
| p. 187, the program, sixth revision (ours) | `Step`, `worldDest`, `program` | DEFINED |
| the potential for the start (ours) | `kind`, `rank`, `phi`, `Phi` | DEFINED |
| `Sound` is stronger than in the fifth revision | `Sound.five` | PROVED |
| the third and the sixth revision agree in sound views and before the frame | `gridStep_same`, `worldDest_early` | PROVED |
| equivariance (p. 184, one common axis) | `step_map`, `worldDest_map`, `program_frame` | PROVED |
| the *Look* in the model | `program_look` | PROVED |
| exactly one destination in every case | `step_existsUnique`, `step_unique`, `worldDest_spec` | PROVED |
| a destination of the grid rules is in the robot's own cell | `gridStep_cell`, `worldDest_cell` | PROVED |
| the grid rules never lead an outside leader back (not rule C) | `leaderStep_out` | PROVED |
| a deep leader, one *Look*: followers stay, a leader does not come up | `sound_low`, `followerStep_low`, `leaderStep_low` | PROVED |
| the potential is at most `6 n + 20`; `2 κ ≤ n` | `phi_le`, `two_colours_le` | PROVED |
| p. 187, distinct columns at some time within `n` epochs | `exists_distinct_columns` | PROVED |
| p. 188, P4: signals are read rightly; for a leader only if its view is `Sound` | `p4_transit : P4_transit` | PROVED |
| P2-a, P2-d | `P2_early`, `P2_oneColour` | STATED ONLY |
| P2-b, the frame stays | `P2_frame` | PROVED: `SixService.p2_frame` (`SixService.lean`) |
| P2-c, the frame is entered with all targets in their cells | `P2_enter` | PROVED: `SixService.p2_enter` (`SixService.lean`) |
| P5-a, a frame that stays | `P5_frame` | STATED ONLY |
| P5-b, the row and the clean states | `EnterRow`, `Spacing`, `RowClean`, `CleanKeeps` | PROVED: `SixService.enterRow`, `SixService.spacing`, `SixService.rowClean`, `SixService.clean_keeps` (`SixService.lean`) |
| P5-b, the start | `StartPotential` (with `PhiDrops`, `NoReturn`) | REFUTED: `SixPotential.not_startPotential : ¬ StartPotential` (`SixPotential.lean`, #7101), no hypothesis |
| P5-b, the start | `StartLength` | REFUTED: `SixLength.not_startLength : ¬ StartLength` (`SixLength.lean`, #7102), no hypothesis |
| P5-b, the start is over in time | `StartCommits6` | REFUTED: `SixLength.not_startCommits6 : ¬ StartCommits6` (`SixLength.lean`, #7102), no hypothesis; the implication `start_of` below is still proved |
| P5-b, the break | `CommitEnds6` | REFUTED: `SixCommit.not_commitEnds6 : ¬ CommitEnds6` (`SixCommit.lean`, #7103), no hypothesis |
| P5-b, the break | `DeepKeeps` (a first step, not used by the assembly) | PROVED: `SixCommit.deepKeeps` (`SixCommit.lean`) |
| P6, P7-a | `P6_small`, `P7_oneColour` | STATED ONLY |
| P7-b, service and final phase | `P7_service` | REFUTED: `SixServiceRefuted.not_P7_service : ¬ P7_service` (`SixServiceRefuted.lean`, #7104), no hypothesis |
| P7 | `P7_main` | REFUTED: `SixServiceRefuted.not_P7_main : ¬ P7_main` (`SixServiceRefuted.lean`, #7104), no hypothesis; the implication `main_of_parts` below is still proved |
| rule C and the break, in time | `QuietEnds` (defined in `SixRun.lean`) | REFUTED: `SixQuiet.not_quietEnds : ¬ QuietEnds` (`SixQuiet.lean`, #7111) |
| the number of returns | `returns_le` | PROVED (CONDITIONAL: `PhiDrops`, `NoReturn`) |
| the start is over in time | `StartCommits6` by `start_of` | PROVED (CONDITIONAL: `StartPotential`, `StartLength`) — both hypotheses are refuted above, so this gives no unconditional result |
| P2, order | `P2_order` by `lanes_of`, `order_of` | PROVED (CONDITIONAL: `P2_early`, `P2_frame`) |
| P2, collisions | `P2_collision` by `collision_of` | PROVED (CONDITIONAL: `P2_early`, `P2_frame`, `P2_oneColour`) |
| P3 | `P3_columns` by `columns_of` | PROVED (CONDITIONAL: `P2_early`, `P2_frame`) |
| P5-b | `P5_settle` by `settle_of` | PROVED (CONDITIONAL: `P2_frame`, `P2_enter`, `EnterRow`, `Spacing`, `RowClean`, `CleanKeeps`, `StartCommits6`, `CommitEnds6`) — `StartCommits6` and `CommitEnds6` are refuted above |
| P5 | `P5_grid` by `grid_of` | PROVED (CONDITIONAL: `P3_columns`, `P5_frame`, `P5_settle`) |
| P7 | `P7_main` by `main_of_parts` | PROVED (CONDITIONAL: `P2_early`, `P2_frame`, `P2_enter`, `P5_frame`, `EnterRow`, `Spacing`, `RowClean`, `CleanKeeps`, `StartPotential`, `StartLength`, `CommitEnds6`, `P6_small`, `P7_oneColour`, `P7_service`) — `StartPotential`, `StartLength`, `CommitEnds6` and `P7_service` are refuted above, and `P7_main` itself is refuted |
| Theorem 2, p. 189, as an existence statement, and no collision | `theorem2_of_parts` | PROVED (CONDITIONAL: the fourteen of `main_of_parts`, and `P2_oneColour`) — hypotheses include refuted statements above |

## The proof tasks, and what the accepted lemmas become

**The accepted texts were not compiled against this program**; the last column comes from reading them.

| statement | from | does it hold word by word? |
|---|---|---|
| `P2_early`, `P2_enter` | `p2_early`, `p2_enter` in `Async/ThreeEarly.lean` | statement yes; proof nearly, the case split of `Step` has the new branch `Sink` |
| `P2_frame` | `p2_frame` in `Async/ThreeFrame.lean` | statement yes, proof **no**: rule B is replaced by `Sink`, `Broken` is new; the cells come from `gridStep_cell` |
| `P2_oneColour`, `P7_oneColour` | `Async/ThreeOneColour.lean` | yes expected: one colour has no frame rule |
| `P5_frame` | `Async/ThreeReachFrame.lean` | yes expected: before the frame |
| `P6_small` | `Async/ThreeSmall.lean` | yes expected: `n ≤ 4` |
| `EnterRow`, `Spacing` | `enter_row`, `spacing_le` in `Async/ThreeClean.lean` | yes expected: up to the first frame |
| `RowClean` | `row_clean` in `Async/ThreeClean.lean` | no: `Clean` contains the new `Sound` |
| `CleanKeeps` | `clean_keeps` in `Async/FiveKeep.lean` | no: the new clause of `Sound` must be kept; then `gridStep_same` gives the third revision, for followers too |
| `P4_transit` | proved here | the text of the fifth revision |
| `StartPotential`, `StartLength` | | new; they replace `StartCommits`, which is false for the fifth revision |
| `DeepKeeps` | the three `_low` lemmas here | new; replaces `commit_held` of `Async/FiveBreak.lean`, which is about a leader **above** all followers |
| `CommitEnds6` | `DeepKeeps` | new; replaces the use of `tame_run` of `Async/FiveBreak.lean`: no bound on the height of the followers is needed, since they stay after their old targets are used up |
| `P7_service` | | REFUTED for the sixth revision: `SixServiceRefuted.not_P7_service` (#7104) |

## Tests: evidence, not a proof

A C++ search on states with places, targets and phases; **double precision, tolerance `10⁻⁷`, not exact arithmetic**.  A
move can stop at every height or abscissa that matters for the rules, also a sideways move at the abscissa of a signal
point; both preferred sides are tried at every *Look*.  Fair cycles are looked for in the strong components.  A state
counts as a goal if it is a level row with level targets, a complete break, deep, or if all robots are idle on sound
places; **that the last one is `Clean` is not proved**.

* **Controls.**  Fair cycles found again: third revision, start of task 6994; fourth, task 7007 (that of task 7006 was cut
  off); fifth, the runs of task 7043 for `n = 6` and `n = 5` (the latter with the complete state space, 22131 states).
* **The sixth revision from the start of the `n = 5` cycle** and its mirror image: complete, 5 states, no cycle.
* **Its family** (one leader, level followers, one old target of a follower): 1269 starts for `n = 5` and 1164 for `n = 7`
  with complete state spaces; 6 and 8 more were **cut off**.
* **Old targets made by a run** (states of random walks): 49843 starts for `n = 5`, 2240 for `n = 6` (74 more cut off),
  29603 for `n = 7`, 753 for `n = 8` (22 more cut off).
* **Idle starts**, `n = 5, …, 10`, two to four colours: for even `n` about 1 to 4 in 100 state spaces were cut off, for
  `n = 6` with three colours more.  In none of these searches: a fair cycle, a stuck state, or a drift of the heights.
* **The potential**, final definition: about 141000 idle starts, `n = 5, …, 9`, two and three colours, about `1.9·10⁶`
  steps: it never rose, and there was no return without a drop.  Earlier definitions failed and were changed.
* **`Deep`** was never lost in about 280000 steps.
* **Whole runs**: about 7000 fair random walks, all separated.  The search of the state space of whole runs was almost
  always cut off, so the end of a run rests on the walks.
* **Not tested**: `StartLength` as a bound; `n > 10`; starts with a shared column or before a frame; `n ≤ 4`.

## Names

The namespace is inside those of the third to the fifth revision, so their unchanged definitions are meant without a
prefix, and the names declared here hide the old ones.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six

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

/-! ## Sound places, in grid units (folded abscissae) -/

/-- Where a leader can be in the final phase, as in the fifth revision; **new** in the last clause: a leader whose colour
no follower has is not below the lowest row. -/
def LeadPlace (n : ℕ) (K : Finset (Fin m)) (S : GridView m) (b Ξ : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop :=
  Placed n K S b Ξ l ∨ l.1 = (b, Ξ) ∨
  (l.1.1 = b ∧ row Ξ (rk K l.2) ≤ l.1.2 ∧ l.1.2 ≤ Ξ ∧
    ∃ q ∈ S, Foll n q.1.1 ∧ q.2 = l.2 ∧ Calls n K S Ξ q b ∧ |off K Ξ q| = 1 / 4) ∨
  ((∀ q ∈ S, Foll n q.1.1 → Right K Ξ q) ∧
    (Reach n K S b Ξ l.1 ∨
      ((∀ q ∈ S, Foll n q.1.1 → q.2 ≠ l.2) ∧ l.1.1 = b ∧ row Ξ K.card ≤ l.1.2 ∧ l.1.2 ≤ Ξ)))

/-- **Places of the final phase** under `Ξ`. -/
def InFinal (n : ℕ) (K : Finset (Fin m)) (S : GridView m) (Ξ : ℝ) : Prop :=
  (∀ q ∈ S, Foll n q.1.1 → |off K Ξ q| ≤ 1 / 4 ∧ (off K Ξ q ≠ 0 →
    (∀ q' ∈ S, Foll n q'.1.1 → off K Ξ q' ≠ 0 → q'.2 = q.2) ∧ CallsOwn n K S Ξ q ∧ InTurn n K S Ξ q)) ∧
  ∀ b, Base n b → ∀ l ∈ S, Wide l.1.1 b → LeadPlace n K S b Ξ l

/-- **Sound places**, rule S. -/
def Sound (n : ℕ) (K : Finset (Fin m)) (S : GridView m) : Prop :=
  (∀ b, Base n b → ∀ l ∈ S, Wide l.1.1 b → Near l.1.1 b ∧ ¬ Outside b l.1.1) ∧
  ∃ Ξ, InService n K S Ξ ∨ InFinal n K S Ξ

/-- Sound places are sound for the fifth revision too. -/
theorem Sound.five {n : ℕ} {K : Finset (Fin m)} {S : GridView m} (h : Sound n K S) : Five.Sound n K S := by
  obtain ⟨h1, Ξ, h | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, Ξ, .inl h⟩
  · refine ⟨h1, Ξ, .inr ⟨h2, fun b hb l hl hw => ?_⟩⟩
    rcases h3 b hb l hl hw with h | h | h | ⟨h, h' | ⟨a, b, -, c⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h, .inl h'⟩))
    · exact .inr (.inr (.inr ⟨h, .inr ⟨a, b, c⟩⟩))

/-! ## The changed rules in grid units -/

/-- The same places, with the colour `f p` for the leader at the place `p`. -/
def Paint (n : ℕ) (f : ℝ × ℝ → Fin m) (S : GridView m) : GridView m :=
  S.image fun q => (q.1, if Inner n q.1.1 then q.2 else f q.1)

/-- **Rule F, the gate of the followers**: the places are sound for some own colour and *some* colours of the leaders. -/
def Gate (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) : Prop :=
  ∃ c ∈ K, ∃ f : ℝ × ℝ → Fin m, (∀ p, f p ∈ K) ∧ Sound n K (Paint n f (insert ((u, 0), c) Q))

/-- **Rule F.**  A follower moves as in the third revision if the gate is open, else it stays. -/
def FollowerStep (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Gate n K Q u) (Three.FollowerStep n K Q u t) (t = (u, 0))

/-- `l` is the other leader; it is at exactly `1/2`, lower than the robot, and `κ + 1` below the least height `w`. -/
def HalfLow (n κ : ℕ) (b w : ℝ) (l : (ℝ × ℝ) × Fin m) : Prop :=
  ∃ b', Base n b' ∧ b' ≠ b ∧ Wide l.1.1 b' ∧ |l.1.1 - b'| = 1 / 2 ∧ l.1.2 < 0 ∧ l.1.2 ≤ w - κ - 1

/-- **Rule B, the break**, for followers of least height `w` and `κ` colours: (a) at `1/2`, down to the other leader that
is there and lower; (b) from `κ + 1` below all followers sideways to `1/2`, or stay there; (c) not outside, and all
followers on one height that is not above the robot: down on the base column; (d) else down and out to `2/5`. -/
def BreakAt (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u w : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (|u - b| = 1 / 2 ∧ ∃ l ∈ Q, HalfLow n κ b w l) (∃ l ∈ Q, HalfLow n κ b w l ∧ t = (u, l.1.2))
    (Sel ((κ : ℝ) + 1 ≤ w)
      (Sel (|u - b| = 1 / 2) (t = (u, 0)) (t = (b + outward σ b u / 2, 0)))
      (Sel (¬ Outside b u ∧ w ≤ 0 ∧ Level n (tidy n Q)) (t = (b, w - 2 * κ - 3 - n))
        (t = (b + outward σ b u * (2 / 5), w - 2 * κ - 3 - n))))

@[inherit_doc BreakAt]
def BreakMove (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ w, Bottom n (tidy n Q) w ∧ BreakAt σ n κ Q b u w t

/-- **The move of a leader** at `(u, 0)` with base `b`: as in the third revision if the places are sound for some own
colour, and a break if not. -/
def LeaderStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (∃ c ∈ K, Sound n K (insert ((u, 0), c) Q)) (Three.LeaderStep σ n K Q b u t)
    (BreakMove σ n K.card Q b u t)

/-- The move in a frame, in folded grid units, of the robot at `(u, 0)`. -/
def GridStep (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) : Prop :=
  Sel (Inner n u) (FollowerStep n K Q u t) (∃ b, Base n b ∧ Wide u b ∧ LeaderStep σ n K Q b u t)

/-- If different robots have different places, some repainting changes nothing. -/
theorem paint_self {n : ℕ} {K : Finset (Fin m)} {S : GridView m} (hi : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q')
    (hK : ∀ q ∈ S, q.2 ∈ K) {c : Fin m} (hc : c ∈ K) :
    ∃ f : ℝ × ℝ → Fin m, (∀ p, f p ∈ K) ∧ Paint n f S = S := by
  refine ⟨fun p => if h : ∃ q ∈ S, q.1 = p then h.choose.2 else c, fun p => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hK _ h.choose_spec.1
    · exact hc
  · unfold Paint
    refine (Finset.image_congr (g := id) fun q hq => ?_).trans Finset.image_id
    refine Prod.ext rfl ?_
    dsimp only [id]
    split_ifs with h1 h2
    · rfl
    · rw [hi _ h2.choose_spec.1 _ hq h2.choose_spec.2]
    · exact absurd ⟨q, hq, rfl⟩ h2

/-- **Where the third and the sixth revision agree**: in every sound view of robots at different places. -/
theorem gridStep_same {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ} {c : Fin m} {t : ℝ × ℝ}
    (hc : c ∈ K) (hK : ∀ q ∈ Q, q.2 ∈ K)
    (hi : ∀ q ∈ insert ((u, 0), c) Q, ∀ q' ∈ insert ((u, 0), c) Q, q.1 = q'.1 → q = q')
    (h : Sound n K (insert ((u, 0), c) Q)) : GridStep σ n K Q u t ↔ Three.GridStep σ n K Q u t := by
  have hg : Gate n K Q u := by
    obtain ⟨f, hf, e⟩ := paint_self (n := n) hi
      (fun q hq => (Finset.mem_insert.1 hq).elim (fun e => e ▸ hc) (hK q)) hc
    exact ⟨c, hc, f, hf, by rwa [e]⟩
  have h' : ∃ c ∈ K, Sound n K (insert ((u, 0), c) Q) := ⟨c, hc, h⟩
  unfold GridStep Three.GridStep
  refine sel_congr Iff.rfl ?_ (exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_)
  · unfold FollowerStep
    exact ⟨fun h1 => (h1.resolve_right fun h2 => h2.1 hg).2, fun h1 => .inl ⟨hg, h1⟩⟩
  · unfold LeaderStep
    exact ⟨fun h1 => (h1.resolve_right fun h2 => h2.1 h').2, fun h1 => .inl ⟨h', h1⟩⟩

/-! ## The rules in the plane -/

/-- **Rule E, the break is complete**: every leader is exactly `α/2` outside its base, and nobody is **lower**. -/
def Broken (n : ℕ) (α c : ℝ) (S : Finset P) : Prop :=
  ∀ p ∈ S, ∀ b, Base n b → Wide (fold n ((p 0 - c) / α)) b →
    |fold n ((p 0 - c) / α) - b| = 1 / 2 ∧ ∀ q ∈ S, p 1 ≤ q 1

/-- The case of the grid rules: a frame whose break is not complete. -/
def InFrame (n : ℕ) (α c : ℝ) (S : Finset P) : Prop := IsFrame n α c S ∧ ¬ Broken n α c S

/-- **Rule E, the move**: go vertically down to the lowest robot. -/
def Sink (own : P) (O : Seen m) (t : P) : Prop :=
  t 0 = own 0 ∧ (∃ p ∈ pos own O, t 1 = p 1) ∧ ∀ p ∈ pos own O, t 1 ≤ p 1

/-- The move of a robot in a frame. -/
def OnFrame (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  ∃ α c, InFrame (O.card + 1) α c (pos own O) ∧
    ∃ z, GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α c (own 1) O)
      (spot (O.card + 1) α c (own 1) own).1 z ∧ unit α c (own 1) t = (unfold (O.card + 1) z.1, z.2)

/-- **The sixth revision of the program**, as a relation between what a robot sees and its destination `t`. -/
def Step (σ : ℝ) (own : P) (O : Seen m) (t : P) : Prop :=
  Sel ((pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)) (t = own)
    (Sel (Shared own O) (Spread σ own O t)
      (Sel ((pal O).card ≤ 1) (Rise own O t)
        (Sel (O.card = 3) (Four own O t)
          (Sel (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)) (Line own O t)
            (Sel (∃ α c, InFrame (O.card + 1) α c (pos own O)) (OnFrame σ own O t)
              (Sel (∃ α c, IsFrame (O.card + 1) α c (pos own O)) (Sink own O t) (Rise own O t)))))))

/-- The destination: the one that the rules give, or the own position if they do not give exactly one. -/
def worldDest (σ : ℝ) (own : P) (O : Seen m) : P := only own (Step σ own O)

/-- **SEPARATELINES with corrections, sixth revision** (our own program), for `separation/async`. -/
def program : ColouredProgram PlaneMultiplicity.none.level where
  dest _ v := worldDest 1 v.own v.others

/-- Before the first grid the rules are the rules of `Async/Program.lean`. -/
theorem step_early {σ : ℝ} {own : P} {O : Seen m}
    (h : Shared own O ∨ (pal O).card ≤ 1 ∨ O.card = 3 ∨
      (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O))) (t : P) :
    Step σ own O t ↔ Async.Step σ own O t := by
  unfold Step Async.Step
  refine sel_congr Iff.rfl Iff.rfl ?_
  by_cases h2 : Shared own O
  · simp only [Sel, h2, true_and, not_true, false_and]
  by_cases h3 : (pal O).card ≤ 1
  · simp only [Sel, h3, true_and, not_true, false_and]
  by_cases h4 : O.card = 3
  · simp only [Sel, h4, true_and, not_true, false_and]
  have h5 := ((h.resolve_left h2).resolve_left h3).resolve_left h4
  refine sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl (sel_congr Iff.rfl Iff.rfl ?_))
  constructor <;> rintro (h' | h')
  · exact .inl h'
  · exact absurd h5 h'.1
  · exact .inl h'
  · exact absurd h5 h'.1

/-- Before the first grid the destination is the one of `Async/Program.lean`. -/
theorem worldDest_early {σ : ℝ} {own : P} {O : Seen m}
    (h : Shared own O ∨ (pal O).card ≤ 1 ∨ O.card = 3 ∨
      (AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O))) :
    worldDest σ own O = Async.worldDest σ own O :=
  congrArg (only own) (funext fun t => propext (step_early h t))

/-! ## P1, the reflection in grid units -/

section mirror

variable (n : ℕ) (K : Finset (Fin m)) (S : GridView m) (b Ξ : ℝ)

theorem leadPlace_mir (l : (ℝ × ℝ) × Fin m) :
    LeadPlace n K (mirV S) (-b) Ξ (mir l.1, l.2) ↔ LeadPlace n K S b Ξ l := by
  unfold LeadPlace
  simp only [ex_mirV, all_mirV, mir_fst, mir_snd, foll_neg, placed_mir, off_mir, calls_mir, right_mir, reach_mir,
    mk_neg, mir_inj, neg_inj]

theorem inFinal_mir : InFinal n K (mirV S) Ξ ↔ InFinal n K S Ξ := by
  unfold InFinal
  refine and_congr ?_ ?_
  · simp only [all_mirV, mir_fst, foll_neg, off_mir, callsOwn_mir, inTurn_mir]
  · rw [all_neg]
    simp only [all_mirV, mir_fst, base_neg, wide_neg, leadPlace_mir]

theorem sound_mir : Sound n K (mirV S) ↔ Sound n K S := by
  unfold Sound
  refine and_congr ?_ (exists_congr fun Ξ => or_congr (inService_mir ..) (inFinal_mir ..))
  rw [all_neg]
  simp only [all_mirV, mir_fst, base_neg, wide_neg, near_neg, outside_neg]

theorem paint_mir (f : ℝ × ℝ → Fin m) : Paint n f (mirV S) = mirV (Paint n (fun p => f (mir p)) S) := by
  unfold Paint mirV
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun q _ => Prod.ext rfl ?_
  show (if Inner n (-q.1.1) then q.2 else f (mir q.1)) = if Inner n q.1.1 then q.2 else f (mir q.1)
  simp only [inner_neg]

theorem gate_mir (Q : GridView m) (u : ℝ) : Gate n K (mirV Q) (-u) ↔ Gate n K Q u := by
  have hm : ∀ p : ℝ × ℝ, mir (mir p) = p := fun p => Prod.ext (neg_neg _) rfl
  unfold Gate
  refine exists_congr fun c => and_congr Iff.rfl ?_
  rw [insert_mirV]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun p => f (mir p), fun p => hf _, ?_⟩
    rwa [paint_mir, sound_mir] at h
  · rintro ⟨f, hf, h⟩
    refine ⟨fun p => f (mir p), fun p => hf _, ?_⟩
    rw [paint_mir, sound_mir]
    simpa only [hm] using h

theorem halfLow_mir (κ : ℕ) (w : ℝ) (l : (ℝ × ℝ) × Fin m) :
    HalfLow n κ (-b) w (mir l.1, l.2) ↔ HalfLow n κ b w l := by
  unfold HalfLow
  rw [ex_neg]
  simp only [mir_fst, mir_snd, base_neg, wide_neg, ne_eq, neg_inj, abs_neg_sub_neg']

end mirror

theorem followerStep_mir (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    FollowerStep n K (mirV Q) (-u) (mir t) ↔ FollowerStep n K Q u t :=
  sel_congr (gate_mir ..) (Three.followerStep_mir ..) (by rw [mk_neg, mir_inj])

theorem breakMove_mir (σ : ℝ) (n κ : ℕ) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    BreakMove σ n κ (mirV Q) (-b) (-u) (mir t) ↔ BreakMove (-σ) n κ Q b u t := by
  have h1 : -b + outward σ (-b) (-u) / 2 = -(b + outward (-σ) b u / 2) := by
    rw [outward_neg]; ring
  have h2 : -b + outward σ (-b) (-u) * (2 / 5) = -(b + outward (-σ) b u * (2 / 5)) := by
    rw [outward_neg]; ring
  unfold BreakMove BreakAt
  rw [h1, h2]
  simp only [tidy_mir, bottom_mir, ex_mirV, halfLow_mir, outside_neg, level_mir, mir_snd, mk_neg, mir_inj,
    abs_neg_sub_neg']

theorem leaderStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (b u : ℝ) (t : ℝ × ℝ) :
    LeaderStep σ n K (mirV Q) (-b) (-u) (mir t) ↔ LeaderStep (-σ) n K Q b u t := by
  unfold LeaderStep
  refine sel_congr (exists_congr fun c => and_congr Iff.rfl ?_) (Three.leaderStep_mir ..) (breakMove_mir ..)
  rw [insert_mirV, sound_mir]

/-- **P1 in grid units**: the rules commute with the reflection, which exchanges the sides. -/
theorem gridStep_mir (σ : ℝ) (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) (t : ℝ × ℝ) :
    GridStep σ n K (mirV Q) (-u) (mir t) ↔ GridStep (-σ) n K Q u t := by
  unfold GridStep
  refine sel_congr (inner_neg ..) (followerStep_mir ..) ?_
  rw [ex_neg]
  simp only [base_neg, wide_neg, leaderStep_mir]

/-! ## P1, the changes of coordinates with a common vertical axis -/

section axis

variable (g : AxisMap)

theorem broken_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    Broken n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔ Broken n α c (pos own O) := by
  unfold Broken
  simp only [g.all_pos, g.x_unit, g.y_le]
  refine forall₂_congr fun p _ => ?_
  rcases g.hε with h | h <;> rw [h]
  · simp only [one_mul]
  · rw [all_neg]
    simp only [neg_one_mul, fold_neg, base_neg, wide_neg, abs_neg_sub_neg']

theorem inFrame_map (n : ℕ) (α c : ℝ) (own : P) (O : Seen m) :
    InFrame n (g.s * α) (g.a + g.ε * g.s * c) (pos (g.f own) (g.map O)) ↔ InFrame n α c (pos own O) :=
  and_congr (isFrame_map ..) (not_congr (broken_map ..))

theorem sink_map (own : P) (O : Seen m) (t : P) : Sink (g.f own) (g.map O) (g.f t) ↔ Sink own O t := by
  unfold Sink; simp only [g.ex_pos, g.all_pos, g.x_eq, g.y_eq, g.y_le]

theorem onFrame_map (σ : ℝ) (own : P) (O : Seen m) (t : P) :
    OnFrame σ (g.f own) (g.map O) (g.f t) ↔ OnFrame (σ * g.ε) own O t := by
  unfold OnFrame
  rw [g.card_map, g.pal_map, g.ex_spacing]
  refine exists_congr fun α => ?_
  rw [g.ex_line]
  refine exists_congr fun c => and_congr (inFrame_map ..) ?_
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
  unfold Step
  rw [g.card_map, g.pal_map]
  refine sel_congr (and_congr Iff.rfl (or_congr (g.allRow_map ..) (g.allCol_map ..)))
    g.inj.eq_iff
    (sel_congr (g.shared_map ..) (g.spread_map ..) (sel_congr Iff.rfl (g.rise_map ..)
      (sel_congr Iff.rfl (g.four_map ..) (sel_congr (and_congr (g.allRow_map ..) (not_congr ?_))
        (g.line_map ..) (sel_congr ?_ (onFrame_map ..) (sel_congr ?_ (sink_map ..) (g.rise_map ..)))))))
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => g.equi_map ..
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => inFrame_map ..
  · rw [g.ex_spacing]
    refine exists_congr fun α => ?_
    rw [g.ex_line]
    exact exists_congr fun c => isFrame_map ..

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

theorem halfLow_unique (h : Facts n K Q u) (hb : Base n b) {κ : ℕ} {w : ℝ} {l l' : (ℝ × ℝ) × Fin m}
    (hl : l ∈ Q) (hl' : l' ∈ Q) (h1 : HalfLow n κ b w l) (h2 : HalfLow n κ b w l') : l = l' := by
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
    refine sel_unique ?_ fun _ => sel_unique (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique) fun _ =>
      sel_unique (fun _ => eq_unique) fun _ => eq_unique
    rintro - t t' ⟨l, hl, ho, rfl⟩ ⟨l', hl', ho', rfl⟩
    rw [halfLow_unique h hb hl hl' ho ho']
  exact key t t' h1 h2

theorem breakMove_exists {κ : ℕ} (h : GridFacts n K (tidy n Q) b) : ∃ t, BreakMove σ n κ Q b u t := by
  obtain ⟨q, hq, hf⟩ := h.other_follower
  obtain ⟨a, ha, hm⟩ := ((tidy n Q).filter fun q => Foll n q.1.1).exists_min_image (fun q => q.1.2)
    ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
  rw [Finset.mem_filter] at ha
  obtain ⟨t, ht⟩ : ∃ t, BreakAt σ n κ Q b u a.1.2 t := by
    refine sel_exists ?_ fun _ => sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩) fun _ =>
      sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
    rintro ⟨-, l, hl, ho⟩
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
    refine sel_unique (fun hu => sel_unique (fun _ => Three.followerStep_unique h hu) fun _ => eq_unique)
      (fun _ t t' => ?_)
    rintro ⟨b, hb, hw, h1⟩ ⟨b', hb', hw', h2⟩
    obtain rfl := wide_unique h.n5 hb hb' hw hw'
    exact leaderStep_unique hσ h hb hw _ _ h1 h2
  have hex : ∃ t, GridStep σ n K Q u t := by
    refine sel_exists (fun _ => sel_exists (fun _ => Three.followerStep_exists) fun _ => ⟨_, rfl⟩) fun hu => ?_
    unfold Inner at hu
    push Not at hu
    obtain ⟨b, hb, hw⟩ := hu
    obtain ⟨t, ht⟩ := leaderStep_exists (σ := σ) h hb hw
    exact ⟨t, b, hb, hw, ht⟩
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ht' => huniq _ _ ht' ht⟩

/-! ### Every move stays in the cell of the robot; a leader that is outside stays outside -/

/-- **A leader's destination is in its own cell**, whatever rule applies. -/
theorem leaderStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) : Wide t.1 b := by
  rcases ht with ⟨-, ht⟩ | ⟨-, w, -, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
    ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩
  · exact Three.leaderStep_cell hσ h hb hw ht
  · exact hw
  · exact hw
  · show Wide (b + outward σ b u / 2) b
    rw [div_eq_mul_inv]
    exact wide_out hσ (by norm_num) (by norm_num)
  · exact wide_of_near (by show |b - b| < 1 / 3; rw [sub_self, abs_zero]; norm_num)
  · exact wide_out hσ (by norm_num) (by norm_num)

/-- Outwards from an outside place is outside. -/
theorem outside_out (ho : Outside b u) {x : ℝ} (hx : 1 / 3 ≤ x) : Outside b (b + outward σ b u * x) := by
  unfold Outside at ho ⊢
  unfold outward
  by_cases hb : b = 0
  · subst hb
    simp only [ite_true] at ho ⊢
    have hu : u ≠ 0 := by rintro rfl; rw [abs_zero] at ho; norm_num at ho
    rw [ite_eq_right hu, zero_add]
    rcases sign_cases hu with e | e <;> rw [e]
    · rw [one_mul, abs_of_pos (by linarith)]; exact hx
    · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; exact hx
  · rw [ite_eq_right hb] at ho ⊢
    rw [ite_eq_right hb, add_sub_cancel_left]
    rcases sign_cases hb with e | e <;> rw [e] <;> linarith

/-- **The grid rules never lead an outside leader back.**  (Rule C on an accidental level row can.) -/
theorem leaderStep_out (hb : Base n b) (hw : Wide u b) (ho : Outside b u) {t : ℝ × ℝ}
    (ht : LeaderStep σ n K Q b u t) : Outside b t.1 := by
  rcases ht with ⟨⟨c, -, hs⟩, -⟩ | ⟨-, w, -, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
    ⟨-, ⟨⟨hno, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩⟩
  · exact absurd ho (hs.1 b hb _ (Finset.mem_insert_self _ _) hw).2
  · exact ho
  · exact ho
  · show Outside b (b + outward σ b u / 2)
    rw [div_eq_mul_inv]
    exact outside_out ho (by norm_num)
  · exact absurd ho hno
  · exact outside_out ho (by norm_num)

/-- **Every destination of the grid rules is in the cell of the robot** (in folded units). -/
theorem gridStep_cell (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) {i : ℕ} (hi : FCol n i u) {t : ℝ × ℝ}
    (ht : GridStep σ n K Q u t) : FCol n i t.1 := by
  rcases ht with ⟨-, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, b, hb, hw, ht⟩
  · rwa [followerStep_vertical ht]
  · exact hi
  · obtain ⟨j, -, rfl, hj⟩ := fcol_of_wide h.n5 hb hw
    rw [hi.index h.n5 hj]
    exact .inl ⟨hb, leaderStep_cell hσ h hb hw ht⟩

/-! ### A deep leader: nobody else reads it, and it does not come up

These are the two halves of `DeepKeeps` (below) for one *Look*. -/

/-- **In sound places no leader is `κ + 1` below a follower.** -/
theorem sound_low {S : GridView m} (h : Sound n K S) (hb : Base n b) {l q : (ℝ × ℝ) × Fin m} (hl : l ∈ S)
    (hw : Wide l.1.1 b) (hq : q ∈ S) (hf : Inner n q.1.1) : q.1.2 < l.1.2 + K.card + 1 := by
  have hf' : Foll n q.1.1 := fun b' hb' hn => hf b' hb' (wide_of_near hn)
  have hr : ∀ c, (rk K c : ℝ) ≤ K.card := fun c => by exact_mod_cast rk_le K c
  have h0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  have hs : ∀ Ξ, Reach n K S b Ξ l.1 → Ξ - 1 / 3 ≤ l.1.2 := by
    rintro Ξ (e | ⟨q', -, -, -, ⟨s, s0, s1, -, e⟩, -⟩)
    · rw [e]; show Ξ - 1 / 3 ≤ Ξ; linarith
    · have e' : (sigOf n K b Ξ q').2 - Ξ = -(Real.sin (ang n K.card b q'.1.1 (rk K q'.2)) / 3) := by
        unfold sigOf sig; ring
      rw [e'] at e
      have h1 := mul_le_mul_of_nonneg_left (Real.sin_le_one (ang n K.card b q'.1.1 (rk K q'.2))) s0
      linarith
  obtain ⟨-, Ξ, ⟨-, hg, hlead⟩ | ⟨hg, hlead⟩⟩ := h
  · have h1 := hs Ξ (hlead b hb l hl hw)
    have h2 : q.1.2 ≤ Ξ := by
      rcases hg q hq hf' with (e | e) | ⟨_, -, -, ⟨-, h⟩, -⟩
      · exact e.le
      · rw [show q.1.2 = row Ξ (rk K q.2) from e]; unfold row; linarith
      · exact h.le
    linarith
  · have h2 := (abs_le.1 (hg q hq hf').1).2
    unfold off row at h2
    have h1 : Ξ - (K.card + 1 / 2) ≤ l.1.2 := by
      rcases hlead b hb l hl hw with ⟨-, -, e⟩ | e | ⟨-, h, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
      · rw [show l.1.2 = row Ξ (rk K l.2) from e]; unfold row; linarith [hr l.2]
      · rw [e]; show Ξ - (K.card + 1 / 2) ≤ Ξ; linarith
      · unfold row at h; linarith [hr l.2]
      · linarith [hs Ξ h]
      · exact h
    linarith

/-- The followers of the tidied view are the followers of the view. -/
theorem tidy_inner (hn : 5 ≤ n) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ tidy n Q) (hf : Foll n q.1.1) :
    q ∈ Q ∧ Inner n q.1.1 := by
  obtain ⟨q₀, h₀, rfl⟩ := Finset.mem_image.1 hq
  have key : ¬ (Wide q₀.1.1 (home n q₀.1.1) ∧ ¬ Near q₀.1.1 (home n q₀.1.1)) := fun h => by
    refine hf _ (home_base h.2) ?_
    show Near (snap n q₀.1).1 (home n q₀.1.1)
    unfold snap
    rw [ite_eq_left h]
    show |home n q₀.1.1 - home n q₀.1.1| < 1 / 3
    rw [sub_self, abs_zero]; norm_num
  have e : Prod.map (snap n) id q₀ = q₀ :=
    Prod.ext (by show snap n q₀.1 = q₀.1; unfold snap; exact ite_eq_right key) rfl
  rw [e] at hf ⊢
  refine ⟨h₀, fun b hb hw => ?_⟩
  have hh := home_of_wide hn hb hw
  exact key ⟨by rwa [hh], by rw [hh]; exact hf b hb⟩

theorem inner_tidy {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hf : Inner n q.1.1) : q ∈ tidy n Q :=
  Finset.mem_image.2 ⟨q, hq, Prod.ext (by
    show snap n q.1 = q.1
    unfold snap
    exact ite_eq_right fun h => hf _ (home_base h.2) h.1) rfl⟩

/-- **A follower that sees a leader `κ + 1` below itself stays**: the gate is closed. -/
theorem followerStep_low (hu : Inner n u) {l : (ℝ × ℝ) × Fin m} (hl : l ∈ Q) (hb : Base n b) (hw : Wide l.1.1 b)
    (h : l.1.2 + K.card + 1 ≤ 0) {t : ℝ × ℝ} (ht : FollowerStep n K Q u t) : t = (u, 0) := by
  rcases ht with ⟨⟨c, -, f, -, hs⟩, -⟩ | ⟨-, e⟩
  · exfalso
    have h1 := sound_low hs hb (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hl)) hw
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self ((u, 0), c) Q)) hu
    change (0 : ℝ) < l.1.2 + K.card + 1 at h1
    linarith
  · exact e

/-- **A leader that is `κ + 1` below all followers goes sideways or down**, so its target is as deep. -/
theorem leaderStep_low (hn : 5 ≤ n) (hb : Base n b) (hw : Wide u b) (hex : ∃ q ∈ Q, Inner n q.1.1)
    (h : ∀ q ∈ Q, Inner n q.1.1 → (K.card : ℝ) + 1 ≤ q.1.2) {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) :
    t.2 ≤ 0 ∧ ∀ q ∈ Q, Inner n q.1.1 → t.2 + K.card + 1 ≤ q.1.2 := by
  have ns : ¬ ∃ c ∈ K, Sound n K (insert ((u, 0), c) Q) := by
    rintro ⟨c, -, hs⟩
    obtain ⟨q, hq, hf⟩ := hex
    have h1 := sound_low hs hb (Finset.mem_insert_self _ _) hw (Finset.mem_insert_of_mem hq) hf
    change q.1.2 < (0 : ℝ) + K.card + 1 at h1
    linarith [h q hq hf]
  rcases ht with ⟨hs, -⟩ | ⟨-, w, ⟨⟨q0, h0, hf0, e0⟩, hw'⟩, ht⟩
  · exact absurd hs ns
  obtain ⟨h1, h2⟩ := tidy_inner hn h0 hf0
  have hwk := h q0 h1 h2
  rw [e0] at hwk
  have low : ∀ q ∈ Q, Inner n q.1.1 → w ≤ q.1.2 := fun q hq hf =>
    hw' q (inner_tidy hq hf) fun b' hb' hn => hf b' hb' (wide_of_near hn)
  have flat : ∀ x : ℝ, ((x, 0) : ℝ × ℝ).2 ≤ 0 ∧ ∀ q ∈ Q, Inner n q.1.1 → ((x, 0) : ℝ × ℝ).2 + K.card + 1 ≤ q.1.2 :=
    fun x => ⟨le_rfl, fun q hq hf => by show (0 : ℝ) + K.card + 1 ≤ q.1.2; linarith [h q hq hf]⟩
  rcases ht with ⟨-, l, -, ⟨_, -, -, -, -, h3, h4⟩, rfl⟩ | ⟨-, ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨hno, -⟩⟩
  · exact ⟨h3.le, fun q hq hf => by
      show l.1.2 + K.card + 1 ≤ q.1.2
      linarith [low q hq hf]⟩
  · exact flat _
  · exact flat _
  · exact absurd hwk hno

end unique

/-! ## One destination per case, in the plane -/

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

/-- Rule `Sink` gives exactly one destination. -/
theorem sink_existsUnique : ∃! t, Sink own O t := by
  obtain ⟨p, hp, hl⟩ := (pos own O).exists_min_image (fun p => p 1) ⟨own, own_mem⟩
  refine ⟨!₂[own 0, p 1], ⟨by simp, ⟨p, hp, by simp⟩, fun z hz => by simpa using hl z hz⟩, ?_⟩
  rintro t ⟨h0, ⟨p', hp', h1⟩, h2⟩
  refine AxisMap.ext_P (by simpa using h0) ?_
  have := le_antisymm (h2 p hp) (h1 ▸ hl p' hp')
  simpa using this

/-- **One destination per case, always.**  In every configuration of distinct positions of a world of the
model the sixth revision gives exactly one destination. -/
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
      sel (fun _ => line_existsUnique h h2) fun _ => sel ?_ fun _ =>
        sel (fun _ => sink_existsUnique) fun _ => rise_existsUnique
  rintro ⟨α, c, hg⟩
  have hn : 5 ≤ O.card + 1 := by have := h.three_le h3; omega
  obtain ⟨z, hz, hu⟩ := gridStep_existsUnique hσ (facts h hn hg.1)
  obtain ⟨t, ht⟩ := unit_surj (c := c) (v := own 1) hg.1.1 (unfold (O.card + 1) z.1, z.2)
  refine ⟨t, ⟨α, c, hg, z, hz, ht⟩, ?_⟩
  rintro t' ⟨α', c', hg', z', hz', ht'⟩
  have hg1 := hg.1
  have hg2 := hg'.1
  rw [← h.card_pos] at hg1 hg2 hn
  obtain ⟨rfl, rfl⟩ := frame_unique hn hg1 hg2
  obtain rfl := hu z' hz'
  exact unit_inj hg.1.1 (ht'.trans ht.symm)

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
  have hg2 := hg'.1
  rw [← h.card_pos] at hg1 hg2
  obtain ⟨rfl, rfl⟩ := frame_unique (by rwa [h.card_pos]) hg1 hg2
  have hc := gridStep_cell hσ (facts h h3 hg) hi hz
  have e0 : (worldDest σ own O 0 - c) / α = unfold (O.card + 1) z.1 := congrArg Prod.fst e
  rw [e0, fold_unfold h3 hin hc]
  exact hc

end plane

/-! ## P4 carries over -/

/-- **P4 for the sixth revision** (p. 188): the text of the fifth.  At every moment of the signalling phase a *Look* of a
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

/-- P4 carries over from the third revision. -/
theorem p4_transit : P4_transit := by
  intro m n σ K Q u c Ξ t hc h hout ht
  refine ⟨fun hf => ?_, fun hK hS b hb hu => ?_⟩
  · rcases ht with ⟨hu, ⟨-, ht⟩ | ⟨-, e⟩⟩ | ⟨-, b, hb, hw, -⟩
    · exact (Three.p4_transit m n σ K Q u c Ξ t hc h hout (.inl ⟨hu, ht⟩)).1 hf
    · exact .inl e
    · exact (hf b hb (h.near_of_wide hb (Finset.mem_insert_self _ _) hw)).elim
  · have h3 : Three.GridStep σ n K Q u t := by
      rcases ht with ⟨hi, -⟩ | ⟨hi, b', hb', hw', ⟨-, ht⟩ | ⟨hno, -⟩⟩
      · exact absurd (wide_of_near hu) (hi b hb)
      · exact .inr ⟨hi, b', hb', hw', ht⟩
      · exact absurd ⟨c, hK, hS⟩ hno
    exact (Three.p4_transit m n σ K Q u c Ξ t hc h hout h3).2 b hb hu

/-! ## Distinct columns within `n` epochs

The text of `Async/OrderTwo.lean` (task 6901) for the new program: rule A is unchanged. -/

section transfer

variable {n m : ℕ}

/-- The two programs compute the same in a *Look* in which two robots share an abscissa. -/
theorem dest_same {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cfg : Fin n → P × Fin m} (hp : Function.Injective fun j => (cfg j).1)
    (hs : ∃ i j, i ≠ j ∧ (cfg i).1 0 = (cfg j).1 0) (i : Fin n) :
    program.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) =
      Async.program.dest m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) := by
  have h1 := program_look δ adv cfg i hF
  have h2 := Async.program_look δ adv cfg i hF
  have hpos : ∀ k, (cfg k).1 ∈ pos (cfg i).1 (othersOf cfg i) := by
    intro k
    unfold pos
    by_cases hk : k = i
    · rw [hk]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hsh : Shared (cfg i).1 (othersOf cfg i) := by
    obtain ⟨a, b, hab, h⟩ := hs
    exact ⟨_, hpos a, _, hpos b, fun h' => hab (hp h'), h⟩
  rw [worldDest_early (.inl hsh), ← h2] at h1
  have := congrArg (adv.frames i).toLocal h1
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

variable {δ : ℝ} {w : SepWorld}

/-- The run of the old program with the same events and choices. -/
def oldRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Async.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem oldRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((oldRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (oldRun_kind r t) (r.adv t) (r.ev t) i

theorem oldRun_looks (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (oldRun r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := oldRun_kind r t i
  rw [h.2] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem oldRun_completes (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (oldRun r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := oldRun_kind r t i
  rw [hy] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem oldRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (oldRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, oldRun_completes r h⟩, hr.2.2⟩

theorem oldRun_epochs {r : SepERun (axesAt δ) program w.1 w.junk} {T : ℕ} :
    ∀ {k s : ℕ}, r.EpochsBetween k s T → (oldRun r).EpochsBetween k s T
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      exact ⟨a, b, h1, h2, h3, oldRun_looks r h4, oldRun_completes r h5⟩⟩, oldRun_epochs h⟩

/-- As long as two robots share an abscissa, the two runs are in the same state. -/
theorem oldRun_state (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∀ t, (∀ s < t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) →
      (oldRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          SharedIn fun j => (cf j).1 :=
  Shared.oldRunOf_state hδ hr h2 dest_same

/-- **P3 without "for ever"** (p. 187, repaired rule A), for the sixth revision: with at least two
colours, at some time within the first `n` epochs the abscissae are pairwise distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hE : r.EpochsBetween w.1.n 0 T) : ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have hT : ∀ t ≤ T, ∃ i j, i ≠ j ∧ r.posAt t i 0 = r.posAt t j 0 := by
    intro t ht
    by_contra hs
    refine hcon ⟨t, ht, fun i j hij => ?_⟩
    by_contra hne
    exact hs ⟨i, j, hne, hij⟩
  obtain ⟨t, ht, hi⟩ := Columns.exists_distinct_columns hδ (oldRun_admitted hr) h2 (oldRun_epochs hE)
  obtain ⟨i, j, hij, h⟩ := hT t ht
  refine hij (hi ?_)
  show Columns.placeOf ((oldRun r).state t) i 0 = Columns.placeOf ((oldRun r).state t) j 0
  rw [(oldRun_state hδ hr h2 t fun s hs => hT s (by omega)).1]
  exact h

end transfer

/-! ## The states: clean, deep, and a complete break

`x` are the places and `y` the targets of the robots in folded grid units, heights from a fixed height. -/

section states

variable {n : ℕ}

/-- **A clean state** for the sixth revision: clean for the third one, and the places are sound now and wherever the
pending moves are stopped (`s i` is the part of its way that robot `i` has done). -/
def Clean (α c : ℝ) (p g : Fin n → P) (col : Fin n → Fin m) : Prop :=
  Three.Clean α c p g col ∧ ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
    Sound n (palette col) (Finset.univ.image fun i =>
      (((shape n α c p i).1 + s i * ((shape n α c g i).1 - (shape n α c p i).1),
        (shape n α c p i).2 + s i * ((shape n α c g i).2 - (shape n α c p i).2)), col i))

/-- **A leader is deep**: its place and its target are at least `κ + 1` below all places and targets of followers. -/
def Deep (κ : ℕ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ∃ b l, Leads x b l ∧ ∀ f, Inner n (x f).1 →
    ((x l).2 + κ + 1 ≤ (x f).2 ∧ (x l).2 + κ + 1 ≤ (y f).2) ∧
      ((y l).2 + κ + 1 ≤ (x f).2 ∧ (y l).2 + κ + 1 ≤ (y f).2)

/-- **The break is complete, and no old target can undo it**: the leaders wait at `1/2` on one height `h`, no place or
target is lower, and who is on `h` stays there. -/
def Complete (x y : Fin n → ℝ × ℝ) : Prop :=
  ∃ h, (∀ b l, Leads x b l → |(x l).1 - b| = 1 / 2 ∧ (x l).2 = h ∧ y l = x l) ∧
    ∀ i, h ≤ (x i).2 ∧ h ≤ (y i).2 ∧ ((x i).2 = h → (y i).2 = h)

/-! ## The potential for the start -/

/-- The follower `f` rests on the height `h`. -/
def Rests (x y : Fin n → ℝ × ℝ) (f : Fin n) (h : ℝ) : Prop := (x f).2 = h ∧ (y f).2 = h

/-- **Kind 2, a service under `Ξ`**: followers of two colours, not all on their rows; each rests on `Ξ` or on its row,
except at most one in each half, whose place and target are between its row and `Ξ`. -/
def ServeKind (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∃ f f', Inner n (x f).1 ∧ Inner n (x f').1 ∧ col f ≠ col f') ∧
  (∃ f, Inner n (x f).1 ∧ (x f).2 ≠ rowOf col Ξ f) ∧
  (∀ f, Inner n (x f).1 → Rests x y f Ξ ∨ Rests x y f (rowOf col Ξ f) ∨
    ((rowOf col Ξ f ≤ (x f).2 ∧ (x f).2 ≤ Ξ) ∧ rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ Ξ)) ∧
  ∀ f f', Inner n (x f).1 → Inner n (x f').1 → ¬ (Rests x y f Ξ ∨ Rests x y f (rowOf col Ξ f)) →
    ¬ (Rests x y f' Ξ ∨ Rests x y f' (rowOf col Ξ f')) →
    (∃ b, Base n b ∧ Own b (x f).1 ∧ Own b (x f').1) → f = f'

/-- **Kind 1, a final phase under `Ξ`**: some follower rests on its row, all places and targets of followers are within
`1/4` of their rows, and those that do not rest on their rows have one colour. -/
def FinalKind (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∃ f, Inner n (x f).1 ∧ Rests x y f (rowOf col Ξ f)) ∧
  (∀ f, Inner n (x f).1 → |gap col x Ξ f| ≤ 1 / 4 ∧ |gap col y Ξ f| ≤ 1 / 4) ∧
  ∀ f f', Inner n (x f).1 → Inner n (x f').1 → ¬ Rests x y f (rowOf col Ξ f) →
    ¬ Rests x y f' (rowOf col Ξ f') → col f = col f'

/-- The kind of a state: `2` service, `1` final phase, `0` neither. -/
def kind (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : ℕ :=
  if ServeKind col x y Ξ then 2 else if FinalKind col x y Ξ then 1 else 0

/-- The followers that the leader with base `b` serves. -/
def served (x : Fin n → ℝ × ℝ) (b : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun f => Inner n (x f).1 ∧ Own b (x f).1

/-- The follower `f`, or one at most as far from the base `b`, is not on its row. -/
def Unserved (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ b : ℝ) (f : Fin n) : Prop :=
  ∃ g ∈ served x b, |(x g).1 - b| ≤ |(x f).1 - b| ∧ (x g).2 ≠ rowOf col Ξ g

/-- The angle that a leader at `l` with base `b` compares with its own: the signal angle of the follower `f` if both are
on one side of the base, and else (only for odd `n`) the greatest signal angle for the distance of `f`. -/
def turn (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (l f : Fin n) : ℝ :=
  if 0 < ((x f).1 - b) * ((x l).1 - b) then ang n (palette col).card b (x f).1 (rk (palette col) (col f))
  else |(x f).1 - b| * (Real.pi / n)

/-- The signal of `f` is not before the direction from `(b, Ξ)` to the leader `l`: the ray to `l` is not steeper. -/
def Ahead (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l f : Fin n) : Prop :=
  (Ξ - (x l).2) * Real.cos (turn col x b l f) ≤ |(x l).1 - b| * Real.sin (turn col x b l f)

/-- The signal of `f` is after the direction from `(b, Ξ)` to the leader `l`. -/
def After (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l f : Fin n) : Prop :=
  (Ξ - (x l).2) * Real.cos (turn col x b l f) < |(x l).1 - b| * Real.sin (turn col x b l f)

/-- **The rank of the leader `l`** with base `b` in a state of kind `k`: what it can still pass on its way down. -/
def rank (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (k : ℕ) (b : ℝ) (l : Fin n) : ℕ :=
  if k = 0 then
    if ∀ f, Inner n (x f).1 → (x l).2 < (x f).2 ∧ (x l).2 < (y f).2 then (if Outside b (x l).1 then 0 else 1) else 2
  else if Outside b (x l).1 then
    if ∃ h ≤ (x l).2, ∀ f, Inner n (x f).1 → h ∈ Set.uIcc (x f).2 (y f).2 then (served x b).card + 3 else 0
  else if Ξ < (x l).2 then (served x b).card + 3
  else if (x l).1 = b then
    if k = 2 ∧ (x l).2 = Ξ then 1 + ((served x b).filter (Unserved col x Ξ b)).card else 1
  else if Odd n then 1 + ((served x b).filter (Ahead col x Ξ b l)).card
  else 2 + ((served x b).filter (After col x Ξ b l)).card

/-- The bases: the middle for odd `n`, the two end columns for even `n`. -/
def bases (n : ℕ) : Finset ℝ := if Odd n then {0} else {half n, -half n}

/-- **The potential**: the kind first, then the sum of the ranks of the leaders. -/
def phi (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : ℕ :=
  kind col x y Ξ * (2 * n + 7) +
    ∑ b ∈ bases n, (Finset.univ.filter fun l => Leads x b l).sup (rank col x y Ξ (kind col x y Ξ) b)

theorem rank_le (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (k : ℕ) (b : ℝ) (l : Fin n) :
    rank col x y Ξ k b l ≤ n + 3 := by
  have hF : (served x b).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h1 := (Finset.card_filter_le (served x b) (Unserved col x Ξ b)).trans hF
  have h2 := (Finset.card_filter_le (served x b) (Ahead col x Ξ b l)).trans hF
  have h3 := (Finset.card_filter_le (served x b) (After col x Ξ b l)).trans hF
  unfold rank
  split_ifs <;> omega

/-- **The potential is at most `6 n + 20`.** -/
theorem phi_le (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : phi col x y Ξ ≤ 6 * n + 20 := by
  have hk : kind col x y Ξ ≤ 2 := by unfold kind; split_ifs <;> omega
  have hb : (bases n).card ≤ 2 := by
    unfold bases
    split_ifs
    · rw [Finset.card_singleton]; omega
    · exact Finset.card_le_two
  have hs := Finset.sum_le_card_nsmul (bases n)
    (fun b => (Finset.univ.filter fun l => Leads x b l).sup (rank col x y Ξ (kind col x y Ξ) b)) (n + 3)
    fun b _ => Finset.sup_le fun l _ => rank_le ..
  rw [smul_eq_mul] at hs
  have h1 := Nat.mul_le_mul_right (n + 3) hb
  have h2 := Nat.mul_le_mul_right (2 * n + 7) hk
  unfold phi
  omega

end states

/-- **Where the bound on the number of colours comes from**: every colour is there twice (`WellFormed`), so
`2 κ ≤ n`. -/
theorem two_colours_le (w : SepWorld) : 2 * (palette w.1.col).card ≤ w.1.n := by
  have h : ∀ a ∈ Finset.univ.image w.1.col, 2 ≤ (Finset.univ.filter fun i => w.1.col i = a).card := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, e⟩ := w.2.2.2 i
    exact Finset.one_lt_card.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, j,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, hj.symm⟩
  have := Finset.mul_card_image_le_card Finset.univ 2 h
  rwa [Finset.card_univ, Fintype.card_fin] at this

section runs

variable {δ : ℝ} {w : SepWorld}

/-- The target of robot `i` at time `t`, for the sixth revision: also for a robot that has only looked. -/
def aimAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) : P :=
  Two.aimBy program (r.state t) i

/-! ## The statements for the follow-up tasks

A name with `P` is a proposition about the sixth revision.  P4 is proved; several are REFUTED and some are STATED ONLY, as the status
table says; the assembly theorems are CONDITIONAL on the stated ones.  `Lanes`, `Framed`, `IsGrid` and `RowPhase` are those of the third
revision: they speak about places and targets, not about the rule. -/

/-- **Task P2-a, before the frame**, STATED ONLY.  With distinct abscissae the order of places and targets
holds as long as the frame invariant has not been reached (and always for one colour and for `n ≤ 4`). -/
def P2_early : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) →
  (5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ s ≤ t, ∀ α c, ¬ Framed α c (r.posAt s) (aimAt r s)) → Lanes (r.posAt t) (aimAt r t)

/-- **Task P2-b, the frame stays**, PROVED: `SixService.p2_frame` (`SixService.lean`).  From the moment the frame invariant holds it holds for
ever, with the same `α` and `c`, also through a break and the row that follows it. -/
def P2_frame : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
    ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t)

/-- **Task P2-c, the frame is entered with all targets in their cells**, PROVED: `SixService.p2_enter` (`SixService.lean`). -/
def P2_enter : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) →
    Framed α c (r.posAt t) (aimAt r t)

/-- **Task P2-d, one colour**, STATED ONLY: robots of one colour never meet. -/
def P2_oneColour : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∀ i j, w.1.col i = w.1.col j) → ∀ t, Function.Injective (r.posAt t)

/-- The order of places and targets at every time with distinct abscissae.  It follows from P2-a and P2-b
(`lanes_of`). -/
def P2_lanes : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → Lanes (r.posAt t) (aimAt r t)

/-- P2, first part: distinct abscissae keep their order for ever. -/
def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

/-- P2, second part: no two robots ever meet. -/
def P2_collision : Prop := CollisionFree program

/-- P3: distinct abscissae after `C n` epochs, and for ever. -/
def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

/-- **Task P5-a**, STATED ONLY: from distinct columns to a frame that stays. -/
def P5_frame : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s, (∀ t ≥ s, Function.Injective (fun i => r.posAt t i 0)) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ α c, ∀ t ≥ T, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))

/-- **Task P5-b**, CONDITIONAL (`settle_of`): from a frame that stays to a grid that stays. -/
def P5_settle : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s α c,
  (∀ t ≥ s, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P5: from any start to a grid that stays. -/
def P5_grid : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T →
    ∃ α c, ∀ t ≥ T, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))

/-- P6, STATED ONLY: teams of at most four robots. -/
def P6_small : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n ≤ 4 →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **Task P7-a**, STATED ONLY: at least five robots of one colour. -/
def P7_oneColour : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n →
  (∀ i j, w.1.col i = w.1.col j) →
  ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- **Task P7-b, service and final phase**, REFUTED: `SixServiceRefuted.not_P7_service : ¬ P7_service` (`SixServiceRefuted.lean`, #7104), no hypothesis.  On a grid that stays, the colours are separated and
nobody moves any more after `C` times `epochs` further epochs. -/
def P7_service : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ s α c,
  (∀ t ≥ s, IsGrid w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → asyncGoal.holdsFrom w.1.col r.posAt T

/-- P7: the sixth revision separates every world in the time of Theorem 2.  REFUTED: `SixServiceRefuted.not_P7_main : ¬ P7_main` (`SixServiceRefuted.lean`, #7104), no hypothesis. -/
def P7_main : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld,
  (modelAt δ).Solves program w ∧
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-! ### The way from a frame to a clean state, in pieces -/

/-- **Task P5-b1**, PROVED: `SixService.enterRow` (`SixService.lean`).  A frame that is new is a level row. -/
def EnterRow : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s ≤ t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt (t + 1))) → RowPhase (r.posAt (t + 1)) (aimAt r (t + 1))

/-- **Task P5-b2**, PROVED: `SixService.spacing` (`SixService.lean`).  The spacing of the first frame is bounded by the size of the start. -/
def Spacing : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t,
  (∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
  IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1

/-- **Task P5-b3**, PROVED: `SixService.rowClean` (`SixService.lean`).  From a level row in a frame to a clean state. -/
def RowClean : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c s, Framed α c (r.posAt s) (aimAt r s) →
  RowPhase (r.posAt s) (aimAt r s) → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col

/-- **Task P5-b4**, PROVED: `SixService.clean_keeps` (`SixService.lean`).  Every event keeps a clean state clean. -/
def CleanKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, Clean α c (r.posAt t) (aimAt r t) w.1.col →
    Clean α c (r.posAt (t + 1)) (aimAt r (t + 1)) w.1.col

/-! ### The start: a potential, and the length of the ways -/

/-- **The start is over** at time `t`: a clean state, a level row, a deep leader or a complete break. -/
def Over (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (Clean α c (r.posAt t) (aimAt r t) w.1.col ∨ RowPhase (r.posAt t) (aimAt r t)) ∨
    Deep (palette w.1.col).card (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) ∨
    Complete (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))

/-- The potential of a run at time `t`, for a height `Ξ` in folded grid units that is fixed for the whole run. -/
def Phi (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : ℕ :=
  phi w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ

/-- **No event raises the potential** before the start is over. -/
def PhiDrops (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) : Prop :=
  ∀ t, (∀ s ≤ t + 1, ¬ Over r α c s) → Phi r α c Ξ (t + 1) ≤ Phi r α c Ξ t

/-- The leader `l` looks at time `t`, and the grid rules apply: no level row, no complete break. -/
def LeadLooks (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  r.Looks t l ∧ (∃ b, Leads (shape w.1.n α c (r.posAt t)) b l) ∧ (∃ i j, r.posAt t i 1 ≠ r.posAt t j 1) ∧
    ¬ Broken w.1.n α c (Finset.univ.image (r.posAt t))

/-- The view of the robot `l` at time `t` is sound for some own colour. -/
def Sees (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  ∃ a ∈ palette w.1.col, Sound w.1.n (palette w.1.col)
    (Finset.univ.image fun i => (shape w.1.n α c (r.posAt t) i, if i = l then a else w.1.col i))

/-- **A leader that begins a break and later finds its view sound has lost potential in between.** -/
def NoReturn (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) : Prop :=
  ∀ l t t', t < t' → LeadLooks r α c t l → ¬ Sees r α c t l → LeadLooks r α c t' l → Sees r α c t' l →
    (∀ s ≤ t', ¬ Over r α c s) → Phi r α c Ξ t' < Phi r α c Ξ t

/-- **Task P5-b5a, finiteness**, REFUTED: `SixPotential.not_startPotential : ¬ StartPotential` (`SixPotential.lean`, #7101), no hypothesis.  For every run from a start that is a frame (all robots idle) there is one
height `Ξ` for which the potential never rises and drops whenever a leader comes back from a break. -/
def StartPotential : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
    ∃ Ξ, PhiDrops r α c Ξ ∧ NoReturn r α c Ξ

/-- The leader `l` begins a break and comes back `k` times, at the times `a i < b i`, before the start is over. -/
def Returns (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (k : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i < k, a i < b i ∧ (LeadLooks r α c (a i) l ∧ ¬ Sees r α c (a i) l) ∧ LeadLooks r α c (b i) l ∧
    Sees r α c (b i) l ∧ ∀ s ≤ b i, ¬ Over r α c s) ∧ ∀ i, i + 1 < k → b i ≤ a (i + 1)

/-- **Task P5-b5b, the length of the ways**, REFUTED: `SixLength.not_startLength : ¬ StartLength` (`SixLength.lean`, #7102), no hypothesis.  If every leader comes back at most `6 n + 20` times, then the
start is over within `C` times `epochs` epochs. -/
def StartLength : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  (∀ l k a b, Returns r α c l k a b → k ≤ 6 * w.1.n + 20) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-- P5-b5, CONDITIONAL (`start_of`): from a start that is a frame the start is over in the time of Theorem 2.  REFUTED as a statement: `SixLength.not_startCommits6 : ¬ StartCommits6` (`SixLength.lean`, #7102). -/
def StartCommits6 : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-- **Task P5-b6a**, PROVED: `SixCommit.deepKeeps` (`SixCommit.lean`) (not used by the assembly; the first step for `CommitEnds6`).  Every event keeps a deep
leader deep, until the break is complete.  For one *Look* this is `followerStep_low` and `leaderStep_low`. -/
def DeepKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, Framed α c (r.posAt t) (aimAt r t) →
  Deep (palette w.1.col).card (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) →
    Deep (palette w.1.col).card (shape w.1.n α c (r.posAt (t + 1))) (shape w.1.n α c (aimAt r (t + 1))) ∨
      Broken w.1.n α c (Finset.univ.image (r.posAt t))

/-- **Task P5-b6**, REFUTED: `SixCommit.not_commitEnds6 : ¬ CommitEnds6` (`SixCommit.lean`, #7103), no hypothesis.  From a deep leader or a complete break to a level row, in a run from a start that is a
frame. -/
def CommitEnds6 : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ s, (Deep (palette w.1.col).card (shape w.1.n α c (r.posAt s)) (shape w.1.n α c (aimAt r s)) ∨
    Complete (shape w.1.n α c (r.posAt s)) (shape w.1.n α c (aimAt r s))) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ RowPhase (r.posAt u) (aimAt r u)

/-! ## The assembly: PROVED from the statements above -/

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The number of returns is bounded**, if the potential does what `StartPotential` says. -/
theorem returns_le {α c Ξ : ℝ} (hd : PhiDrops r α c Ξ) (hn : NoReturn r α c Ξ) {l : Fin w.1.n} {k : ℕ}
    {a b : ℕ → ℕ} (h : Returns r α c l k a b) : k ≤ 6 * w.1.n + 20 := by
  have mono : ∀ {s t}, s ≤ t → (∀ u ≤ t, ¬ Over r α c u) → Phi r α c Ξ t ≤ Phi r α c Ξ s := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t _ ih => exact fun hu => (hd t hu).trans (ih fun u h => hu u (by omega))
  have key : ∀ i < k, Phi r α c Ξ (b i) + (i + 1) ≤ 6 * w.1.n + 20 := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 0 hi
      have h6 := hn l _ _ h1 h2.1 h2.2 h3 h4 h5
      have h7 : Phi r α c Ξ (a 0) ≤ 6 * w.1.n + 20 := phi_le ..
      omega
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 (i + 1) hi
      have h6 := hn l _ _ h1 h2.1 h2.2 h3 h4 h5
      have h7 := mono (h.2 i hi) fun u hu => h5 u (by omega)
      have h8 := ih (by omega)
      omega
  rcases k with _ | k
  · omega
  · have := key k (by omega); omega

/-- **`StartCommits6` from finiteness and length.** -/
theorem start_of (hp : StartPotential) (hl : StartLength) : StartCommits6 := by
  obtain ⟨C, hl⟩ := hl
  refine ⟨C, fun δ hδ w hn h2 r hr α c hF T hT => hl δ hδ w hn h2 r hr α c hF (fun l k a b h => ?_) T hT⟩
  obtain ⟨Ξ, h1, h3⟩ := hp δ hδ w hn h2 r hr α c hF
  exact returns_le h1 h3 h

/-- P2-a and P2-b give the order of places and targets at every time. -/
theorem lanes_of (ha : P2_early) (hb : P2_frame) : P2_lanes := by
  intro δ hδ w r hr t hinj
  by_cases h : 5 ≤ w.1.n ∧ (∃ i j, w.1.col i ≠ w.1.col j) ∧
      ∃ s ≤ t, ∃ α c, Framed α c (r.posAt s) (aimAt r s)
  · obtain ⟨hn, h2, s, hs, α, c, hF⟩ := h
    exact (hb δ hδ w r hr hn h2 α c s hF t hs).lanes hn
  · exact ha δ hδ w r hr t hinj fun hn h2 s hs α c hF => h ⟨hn, h2, s, hs, α, c, hF⟩

theorem coloured_at (hr : EAdmitted (axesAt δ) w.1 r) : ∀ t, Columns.Coloured w.1.col (r.state t)
  | 0 => fun i => by
    show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
    rw [hr.1]; exact ⟨rfl, rfl⟩
  | t + 1 => (Two.run_casesBy program w.junk (r.state t) (coloured_at hr t) (r.adv t) (r.ev t)
      (r.state (t + 1)) rfl).1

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

/-- As long as two robots share an abscissa, nobody meets (rule A only). -/
theorem injective_of_shared (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hT : ∀ s ≤ t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) :
    Function.Injective (r.posAt t) := by
  have hsame : ∀ s ≤ t, (oldRun r).state s = r.state s := fun s hs =>
    (oldRun_state hδ hr h2 s fun u hu => hT u (by omega)).1
  have hI := Columns.invAt_until hδ (oldRun_admitted hr) h2 (T := t) (fun s hs => by
    obtain ⟨i, j, hij, h⟩ := hT s hs
    refine ⟨i, j, hij, ?_⟩
    show Columns.placeOf ((oldRun r).state s) i 0 = Columns.placeOf ((oldRun r).state s) j 0
    rw [hsame s hs]; exact h) t le_rfl
  have h := hI.1.injective w.2.2.1
  have e : (oldRun r).posAt t = r.posAt t := by
    funext i
    show (((oldRun r).state t).conf i).1.1 = _
    rw [hsame t le_rfl]; rfl
  rwa [e] at h

/-- **P2, no collision, from the order and the case of one colour.** -/
theorem collision_of (h : P2_order) (h1 : P2_oneColour) : P2_collision := by
  intro δ hδ w r hr t
  by_cases h2 : ∃ i j, w.1.col i ≠ w.1.col j
  swap
  · push Not at h2
    exact h1 δ hδ w r hr h2 t
  by_cases hs : ∃ s ≤ t, Function.Injective (fun i => r.posAt s i 0)
  · obtain ⟨s, hs, hinj⟩ := hs
    exact fun i j e => distinct_after h hδ hr hinj hs (congrArg (fun p : P => p 0) e)
  · refine injective_of_shared hδ hr h2 fun s hs' => ?_
    by_contra hx
    refine hs ⟨s, hs', fun i j hij => ?_⟩
    by_contra hne
    exact hx ⟨i, j, hne, hij⟩

/-- **P3 from P2, with `C = 1`, for every minimum move.** -/
theorem columns_of (h : P2_order) : P3_columns := by
  refine ⟨1, fun δ hδ w r hr h2 T hE t ht => ?_⟩
  rw [one_mul] at hE
  obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2 hE
  exact distinct_after h hδ hr hinj (by omega)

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

/-- **`P5_settle` from the statements about the frame, the row, the clean states and the break.** -/
theorem settle_of (h2b : P2_frame) (h2c : P2_enter) (he : EnterRow) (hs : Spacing) (hrow : RowClean)
    (hk : CleanKeeps) (ha : StartCommits6) (hb : CommitEnds6) : P5_settle := by
  obtain ⟨C₁, ha⟩ := ha
  obtain ⟨C₂, hb⟩ := hb
  obtain ⟨C₃, hrow⟩ := hrow
  refine ⟨C₁ + (C₂ + C₃), fun δ hδ w hn h2 r hr s α c hF T hE t ht => ?_⟩
  -- the first frame
  have hex : ∃ t, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) := ⟨s, α, c, hF s le_rfl⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨α', c', hF₀⟩ := Nat.find_spec hex
  have hmin : ∀ u < t₀, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u)) :=
    fun u hu α c h => Nat.find_min hex hu ⟨α, c, h⟩
  have hts : t₀ ≤ s := Nat.find_min' hex ⟨α, c, hF s le_rfl⟩
  have hfr₀ := h2c δ hδ w r hr hn h2 α' c' t₀ hF₀
  have hfr := h2b δ hδ w r hr hn h2 α' c' t₀ hfr₀
  obtain ⟨rfl, rfl⟩ := frame_same hn (hF s le_rfl) (hfr s hts).isFrame
  have hα := hs δ hδ w r hr hn h2 α' c' t₀ hmin hF₀
  -- it is enough to reach a clean state
  suffices h : ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col by
    obtain ⟨u, hu, h⟩ := h
    have : ∀ v ≥ u, Clean α' c' (r.posAt v) (aimAt r v) w.1.col := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact h
      | succ v _ ih => exact hk δ hδ w r hr hn h2 α' c' v ih
    exact (this t (by omega)).1.isGrid
  have hE := epochs_earlier hts hE
  rw [add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have fin : ∀ u, t₀ ≤ u → u ≤ T₂ →
      (Clean α' c' (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u)) →
      ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col := by
    rintro u h1 h3 (h | h)
    · exact ⟨u, h3.trans (epochs_le e₃), h⟩
    · obtain ⟨v, -, hv, h⟩ := hrow δ hδ w hn h2 r hr α' c' u (hfr u h1) h hα T (epochs_earlier h3 e₃)
      exact ⟨v, hv, h⟩
  have l₁ := epochs_le e₁
  have l₂ := epochs_le e₂
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    have hst : IsFrame w.1.n α' c' (Finset.univ.image w.1.start) := by
      rw [← start_at hr, ← h0]; exact hF₀
    obtain ⟨u, hu, h | h⟩ := ha δ hδ w hn h2 r hr α' c' hst T₁ (epochs_earlier (Nat.zero_le _) e₁)
    · exact fin u (by omega) (by omega) h
    · obtain ⟨v, h1, h3, h⟩ := hb δ hδ w hn h2 r hr α' c' hst u h T₂ (epochs_earlier hu e₂)
      exact fin v (by omega) h3 (.inr h)
  · -- the frame is entered on a level row
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h1 := he δ hδ w r hr hn h2 α' c' d (fun u hu => hmin u (by omega)) (by
      have := hF₀; rw [← ht₀, hd] at this; exact this)
    exact fin t₀ le_rfl (by omega) (.inr (by rw [hd]; exact h1))

/-- **P5 from P3, P5-a and P5-b.** -/
theorem grid_of (h3 : P3_columns) (ha : P5_frame) (hb : P5_settle) : P5_grid := by
  obtain ⟨C₁, h3⟩ := h3
  obtain ⟨C₂, ha⟩ := ha
  obtain ⟨C₃, hb⟩ := hb
  refine ⟨C₁ + (C₂ + C₃), fun δ hδ w hn h2 r hr T hE => ?_⟩
  rw [add_mul, add_mul] at hE
  obtain ⟨s₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨s₂, e₂, e₃⟩ := epochs_add _ hE
  have hd := h3 δ hδ w r hr h2 s₁ (epochs_fewer e₁ (Nat.mul_le_mul_left _ (n_le_epochs hδ w)))
  obtain ⟨α, c, hF⟩ := ha δ hδ w hn h2 r hr s₁ hd s₂ e₂
  exact ⟨α, c, hb δ hδ w hn h2 r hr s₂ α c hF T e₃⟩

/-- A time bound gives a solution, since an admitted run is fair. -/
theorem solves_of_time {b : ℕ} (h : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk b) :
    (modelAt δ).Solves program w := by
  intro r hr
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 b 0
  obtain ⟨a, ha, h1, h2⟩ := h r hr T hT
  exact ⟨a, ha, T, h1, h2⟩

/-- **P7 from P5, P6, P7-a and P7-b.** -/
theorem main_of (h5 : P5_grid) (h6 : P6_small) (ha : P7_oneColour) (hb : P7_service) : P7_main := by
  obtain ⟨C₁, h5⟩ := h5
  obtain ⟨C₂, h6⟩ := h6
  obtain ⟨C₃, ha⟩ := ha
  obtain ⟨C₄, hb⟩ := hb
  refine ⟨C₂ + C₃ + (C₁ + C₄), fun δ hδ w => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk
      ((C₂ + C₃ + (C₁ + C₄)) * epochs δ w.1) := by
    intro r hr T hE
    rcases Nat.lt_or_ge 4 w.1.n with hn | hn
    · by_cases h2 : ∃ i j, w.1.col i ≠ w.1.col j
      · have hE' := epochs_fewer hE (a' := C₁ * epochs δ w.1 + C₄ * epochs δ w.1) (by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
        obtain ⟨s, e₁, e₂⟩ := epochs_add _ hE'
        obtain ⟨α, c, hG⟩ := h5 δ hδ w hn h2 r hr s e₁
        exact hb δ hδ w hn h2 r hr s α c hG T e₂
      · push Not at h2
        exact ha δ hδ w hn h2 r hr T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))
    · exact h6 δ hδ w hn r hr T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨solves_of_time key, key⟩

/-- **The lead back**: P7 for the sixth revision gives Theorem 2 (p. 189) as an existence statement. -/
theorem theorem2_of_P7 (h : P7_main) : Theorem2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨program, C, fun δ hδ w => ⟨(h δ hδ w).1, ?_⟩⟩
  have := (h δ hδ w).2
  rwa [epochs, ← mul_assoc] at this

/-- **The assembly**: the open statements give `P7_main`. -/
theorem main_of_parts (h2a : P2_early) (h2b : P2_frame) (h2c : P2_enter) (h5a : P5_frame) (he : EnterRow)
    (hs : Spacing) (hrow : RowClean) (hk : CleanKeeps) (hp : StartPotential) (hl : StartLength)
    (hb : CommitEnds6) (h6 : P6_small) (h7a : P7_oneColour) (h7b : P7_service) : P7_main :=
  main_of (grid_of (columns_of (order_of (lanes_of h2a h2b))) h5a
    (settle_of h2b h2c he hs hrow hk (start_of hp hl) hb)) h6 h7a h7b

/-- **The whole plan**: the open statements together give Theorem 2 (p. 189) and freedom from collisions. -/
theorem theorem2_of_parts (h2a : P2_early) (h2b : P2_frame) (h2c : P2_enter) (h2d : P2_oneColour)
    (h5a : P5_frame) (he : EnterRow) (hs : Spacing) (hrow : RowClean) (hk : CleanKeeps) (hp : StartPotential)
    (hl : StartLength) (hb : CommitEnds6) (h6 : P6_small) (h7a : P7_oneColour) (h7b : P7_service) :
    Theorem2 ∧ CollisionFree program :=
  ⟨theorem2_of_P7 (main_of_parts h2a h2b h2c h5a he hs hrow hk hp hl hb h6 h7a h7b),
    collision_of (order_of (lanes_of h2a h2b)) h2d⟩

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six
