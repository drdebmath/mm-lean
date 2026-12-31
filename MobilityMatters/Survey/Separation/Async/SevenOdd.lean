module

public import MobilityMatters.Survey.Separation.Async.SevenQuietOdd
public import MobilityMatters.Survey.Separation.Async.SevenRowsNear

@[expose] public section

/-!
# Odd teams: `Reads` along every open run, and the first class of odd teams that separates (our revised program, seventh revision)

Hub task 7410, parallel to task 7401 and after task 7396 (`SevenLateLow`, even `n`).  This is about **our** seventh revision (`RevisedSeven.lean`)
of the program for [Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals and the final phase, pp. 187-188), never about the
printed program: nothing here says that the paper is right or wrong.  No survey row is booked.

For odd `n` there is **one** leader `l`, and its base is the middle column.

## Results (odd `n`, two colours at least, admitted runs from a frame)

* `Odds.reads_run` (item 3): a `Rich` team and an idle `OnRows` start.  As long as the start is open, every sound view, signal, pattern and homecoming
  gives the height `Ξ` of the start (`SevenRowsNear.Reads`).  The leader may start anywhere.
* `Odds.unseen`, `Odds.over_of_free` (item 4, for more teams and fewer starts): if the start is `Free`, no *Look* of the leader before `Over` is in a good
  view, and the start is over within `267 · size` epochs.  Neither `Rich` nor `OnRows` is asked, and `n ≥ 5`.
* `separates`: a team with such a start (`FreeStart`) separates, in `C` times `epochs` epochs, with one `C` for all.  **This is a class of teams for which the
  way from the start to the goal has no open hypothesis.**  `nine_free`: a `Rich` team of nine robots with an `OnRows` start belongs to it.
* `over_of_pattern`: all odd starts in a frame are over in time if those that are not `Free` are (`PatternOver`, open).

`Free`: the leader does not start exactly on the middle column, **or** there is no level `M` for which all followers but one are on their rows or at most `1/4`
below them (those not exactly there equally far out, `SevenSpanMid.Pat`).

## Item 1: where `not Odd n` is used below `SevenLateLow.over_from_frame`

From a walk through all constants on which that theorem depends (2566, of which 56 use the structure `SevenCalls.Even`).  "False" means: the
statement itself fails for odd `n`.  "Follows" means: the hypothesis is used only through lemmas listed before it.

| Lemmas | What the parity gives | For odd `n` |
|---|---|---|
| `SevenRowGroups.ne_zero`, `SevenCalls.Even.ne0`, `SevenSeen.base_ne` | a base is not `0` | false; so `offs 0 u = abs u` is never negative, and "inside its base" (`offs < 0`) says nothing |
| `SevenRowGroups.dist_inj`, `SevenRichRests.fixed_of_one`, `SevenLateLow.First.lt`, `First.not_far`, `ThreeKeep.dist_one` | in one half the distance to the base tells the follower | false for the columns `u`, `-u` (`nine_mirror`); each colour can have two nearest followers |
| `SevenRowsNear.own_base`, `SevenAfterWrong.other_half`, `SevenSeenService.half_two`, `duo_of` (3 files), `SevenMixed.Duo` | each follower has one of two halves, and there are two leaders | false: one leader has all followers (`Own 0 u` always holds) |
| `SevenRowGroups.sig_point`, `sg_point`, `SevenSeenOver.sig_wide`, `ThreeEarly.mid_left`, `mid_right`, `SevenEvenClimb.base_ends` | a signal point is inside its base, on one known side | false as stated: signal points are on both sides; `SevenSpanOdd.sig_facts` and `sig_dec` replace them |
| `SevenNotFull.one_more`, `team_size`, `rich_eighteen` | a `Rich` team has `n ≥ 18` | false: `n = 9` is enough (`nine_rich`); `SevenNotFull.over_of_shown` and `over_of_alone` use it |
| `SevenRowGroups`: `Quiet.right`, `quiet_ray`, `calm_after`, `calm_ray`, `calm_next`, `lead_calm`, `lead_spot`, `foll_close`, `good_calm`, `signal_calm`, `Rests.next`; `SevenRowCalm.Wrong.circle`, `Wrong.loud` | follows | not needed: the leader calls at most one follower before `Over` (`SevenSpanOdd.Called1`) |
| `SevenRowsNear`: `reads_call`, `wrong_low`, `call_nearer`, `reads_event`, `reads_good`, `Thin.of`, `reads_low` | follows | not needed, for the same reason |
| `SevenAfterWrong`: `look_band`, `AfterCall.reads`, `AfterCall.next`, `AfterCall.height`, `wrong_band`, `desc_lead`, `signal_band`, `wrong_height`, `Firm.reads`, `good_band` | follows | not needed |
| `SevenLateLow`: `tame_call`, `Go.sinks`, `Go.lone`, `Go.passes`, `Later.next`, `Later.firm`, `Later.reads`, `ray_end`, `look_go`, `ray_high`, `Point.spec`, `High.next`, `High.later`, `High.fixed`, `look_event`, `Mode.wrong`, `high_run`, `good_go`, `down_point`, `reads_open` | follows | not needed: `Odds.reads_run` replaces them |
| `SevenNoSink.read_of`; `SevenGoodForever`: `foll_three`, `ray_end`; `SevenGoodViews`: `cross_far`, `cross_down`, `cross_down_lt`, `Heads.keeps`, `far_of_cross`, `polar`, `cross_notNear`; `SevenRestsOver`: `lead_pot`, `good_look`; `SevenRestsShared`: `look_kept`, `good_go`, `foll_back`, `bad_go`; `SevenNotFull`: `over_of_shown`, `over_of_alone` | follows (two leaders, or a leader inside its base) | not needed for `Free` starts: good views do not occur (`Odds.unseen`).  For `PatternOver` some statement of this kind is needed |
| `SevenSeen.Team.inside_view`; `SevenSeenOver`: `ray_wide`, `lead_go`, `lead_call`, `foll_go`; `SevenSeenService`: `over_or_final`, `over_of_final`, `geo_of`, `stretch` | follows | the same; for odd `n ≥ 7` there are parts in `SevenSeenOdd`, `SevenOddService`, `SevenOddRest`, `SevenOddLasts` |
| `SevenEvenClimb`: `lead_rank`, `even_look`, `ranks_of_all`, `climb`, `same_both`, `west_lead`, `east_lead`, `fol_between`, `four`, `team`, `run_ev`, `lead_col`, `fol_iff`, `same_dist` | the even case of `OverClean` | the odd case is proved in `SevenManyLooks` and `SevenRowLast`; `SevenEvenClimb.overClean` holds for all `n` |
| `base_even`, `RevisedThree.fcol_even`, `frame_ends`, and lemmas of `Decode`, `ThreeKeep`, `ThreeEarly`, `ThreeClean` with a case split | the even branch | the odd branch is there too |

So the parity is needed for the *statements* about halves and distances, and not for the two conclusions.  For odd `n` the proof is shorter.

## Why

**The leader does not come back** (`SevenSpanOdd.Inv`, used and not proved here).  Beside the middle column a break goes outwards or down.  After the first
call the leader is not nearer to the column and not higher than the signal point `P` of the call; the disc of radius `1/3` in which it could see a service, or call
again, contains no other such point.

1. **No good view** (`Odds.unseen`).  Before a call the followers are at rest.  If the leader looks, the state is idle; a sound view then shows the
   places of a service (`seen_off`), so the state is clean, and a homecoming is `Homing`; both are `Over`.  After a call a service would need the leader on `P` with
   nothing left to do (`called_unseen`), and a homecoming needs it above the row (`called_away`).  On the middle column a sound view shows a pattern of all
   followers, or a clean state (`seen_mid`); a `Free` start excludes the pattern, and without a pattern no last signal is given (`Rm.step`).
2. **The end.**  A stretch without good views ends the start (`SevenQuietOdd.quiet_ends`, task 7217).  Then `SevenEvenClimb.overClean` and `cleanServes` lead to
   the goal.
3. **`Reads`** (`Placed`).  All followers but one are on `Ξ` or within `1/4` of their rows, and of two colours at least six followers are exactly placed.  A view
   lacks at most the robot that looks, one follower on its way down and two last signals (columns `u`, `-u`), so one exact follower and one of the other
   colour remain, and they fix the height (`num_fix`, `Placed.fix`).  Each state of `SevenSpanMid.Jv` names all followers but one by a level or a height of its
   own; by the same count this is `Ξ`, so the next state is `Placed` for the same `Ξ` (`Placed.step`).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| a sound view of the leader, beside and on the middle column | `seen_off`, `seen_mid` | PROVED, one state | odd `n ≥ 5`, places in the cells of a frame |
| no service and no homecoming after a call | `called_unseen`, `called_away` | PROVED, one state | the state `Called1`; the first: the leader at its target; the second: no complete break |
| no good view before `Over` | `Odds.unseen` | PROVED | `Odds`, `Free` start, open up to `T` |
| the start is over in `267 · size` epochs | `Odds.over_of_free` | PROVED | `Odds`, `Free` start |
| `Reads` along every open run | `Odds.reads_run` | PROVED | `Odds`, `S : Solo` (follows from `Odds`, `Odds.solo`; it names the cells `e`), `Rich`, `OnRows` at time `0`, open up to `T` |
| such a team separates in time | `separates` | PROVED | `n ≥ 5`, odd, two colours, `FreeStart` |
| the class contains a `Rich` team with an `OnRows` start | `nine_free`, `nine_ok` | PROVED | none |
| the start from a pattern, leader exactly on the middle column | `PatternOver` | **STATED ONLY, OPEN** | |
| every odd start in a frame is over in time | `over_of_pattern` | PROVED (CONDITIONAL: `PatternOver`) | |
| `over_from_frame` for **all** `Rich` `OnRows` starts of odd `n` | | **NOT PROVED**: the starts that are not `Free` are left | |
| Theorem 2 of the paper | | NOT STATED here | |

`Odds` is the setting: `δ > 0`, an admitted run, odd `n ≥ 5`, two colours, the start is a frame (`IsFrame`), and `l` is the leader.  `Placed`, `Fours`, `Rm` are
states or counts that are proved along the run, not assumptions of a result.

## Item 2: the search, before the proof (evidence, not a proof)

C++, exact arithmetic (integer vectors over a basis of a real cyclotomic field), the rules of our program written out by hand, idle `OnRows` starts of
`Rich` teams, random asynchronous schedulers with stops on the way and with one slow robot.  `(n, colours) = (9, 2)`, seeds 1 and 2, and `(11, 2)`, seed 3:
60649 starts, 53 CPU-seconds.  **All were over**, the longest after 2909 events, and `Reads` was never violated (about 1.8 million readings of sound
views).  All good views before `Over` were on the middle column and from starts that are not `Free`.  Control: with teams that are not `Rich`,
`(5, 2)` and `(7, 2)`, the same test finds violations of `Reads`, already at the start.  Limits: no homecoming was seen before `Over`; `(11, 3)` was not run (the
program has no room for that field).

**Discarded runs.**  The first runs, 47 CPU-seconds, used the program of task 7224, which has a wrong rule for odd `n` (`SevenOddLate`, on task 7231:
`Three.Reply` asks for `Legit` only for even `n`).  They stopped in idle states that are no states of rest of our program.  They are not counted above.

## What still separates this from the row

* `PatternOver`: the leader exactly on the middle column, all followers but one near the rows of one level.  There the leader can see final phases, begin a
  break and see them again; that this stops in time is not proved.
* Even `n` with teams that are not `Rich` (task 7401), and starts that are not `OnRows` for even `n`.
* Runs that enter the frame as a level row (`RowOver` is refuted as stated).

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenOdd

open SevenSpan (Look Event Calm Rest Back plc tgt)
open SevenSpanOdd (Srv Out Called1 Silent Inv foll_iff on_col same_col fourth sig_facts sig_dec offs_mid own_mid)
open SevenSpanMid (Pat Gd Fl Ctx Mv Jv Tail rr row_eq rr_one ev_cases col_move)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd)

/-! ## What the leader sees in a sound view -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a : Fin n}
  {M Ξ Ξ' L V : ℝ} {k : ℕ} {P : ℝ × ℝ}

/-- **A sound view of a leader beside the middle column shows the places of a service** (`SevenSpanOdd.leader_look` has this for
the move and not for the view). -/
theorem seen_off (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0)
    (h : Snd col x l) : Near (x l).1 0 ∧ ∃ Ξ, Srv col x l Ξ := by
  obtain ⟨a, -, hN, Ξ, hS⟩ := h
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  have hlS : (x l, a) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) :=
    Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩
  have near := (hN 0 hb0 _ hlS hl.2).1
  have hout : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (x j, col j) := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact absurd near (hf 0 hb0)
    · exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  have hld : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Wide q.1.1 0 → q.1 = x l := by
    intro q hq hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; rfl
    · exact absurd hw (inn hj 0 hb0)
  refine ⟨near, Ξ, ?_⟩
  generalize (Finset.univ.image fun j => (x j, if j = l then a else col j)) = S at *
  have key : Reach n (palette col) S 0 Ξ (x l) →
      (∀ j, j ≠ l → Good (palette col) Ξ (x j, col j) ∨ Descends n (palette col) S Ξ (x j, col j)) → Srv col x l Ξ := by
    intro hR hG
    rcases hR with h | ⟨q₀, hq₀, hf₀, -, ⟨t, t0, t1, e1, e2⟩, hcl⟩
    · exact absurd (congrArg Prod.fst h) h0
    obtain ⟨q, hq, rfl⟩ := hout q₀ hq₀ hf₀
    refine ⟨q, hq, ⟨t, t0, t1, Prod.ext ?_ ?_⟩, fun j hj hlt => ?_, fun j hj => ?_⟩
    · have e1 : (x l).1 - 0 = t * ((signalFor col x 0 Ξ q).1 - 0) := e1
      unfold onWay; simp only; linarith
    · have e2 : (x l).2 - Ξ = t * ((signalFor col x 0 Ξ q).2 - Ξ) := e2
      unfold onWay; simp only; linarith
    · exact hcl _ (hin hj) (inn hj).foll (own_mid _) (by
        show |(x j).1 - 0| < |(x q).1 - 0|
        rwa [sub_zero, sub_zero])
    · rcases hG j hj with (h | h) | ⟨b', hb', -, ⟨d1, d2⟩, l', hl', hw', e'⟩
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨d1, d2, ?_⟩)
        obtain rfl := (base_odd ho).1 hb'
        rw [← hld _ hl' hw']; exact e'
  rcases hS with ⟨-, hg, hr⟩ | ⟨-, hr⟩
  · exact key (hr 0 hb0 _ hlS hl.2) fun j hj => hg _ (hin hj) (inn hj).foll
  · rcases hr 0 hb0 _ hlS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨ha, h | ⟨-, h, -⟩⟩
    · exact absurd h h0
    · exact absurd (congrArg Prod.fst h) h0
    · exact absurd h h0
    · exact key h fun j hj => .inl (.inr (ha _ (hin hj) (inn hj).foll))
    · exact absurd h h0

/-- **A sound view of a leader on the middle column** shows a pattern of all followers, or the leader is on `(0, Ξ)` and all
followers are good for `Ξ`. -/
theorem seen_mid (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (h : Snd col x l) : (∃ M, Pat col x (fun j => j ≠ l) M) ∨ ∀ j, j ≠ l → Gd col x (x l).2 j := by
  obtain ⟨a, -, hN, Ξ, hS⟩ := h
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  have hlS : (x l, a) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) :=
    Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩
  have hld : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Wide q.1.1 0 → q.1 = x l := by
    intro q hq hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; rfl
    · exact absurd hw (inn hj 0 hb0)
  have hfo : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (x j, col j) := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact absurd (hN 0 hb0 _ hq hl.2).1 (hf 0 hb0)
    · exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  generalize (Finset.univ.image fun j => (x j, if j = l then a else col j)) = S at *
  -- no signal point is on the middle column
  have nosig : ∀ {j}, j ≠ l → x l ≠ signalFor col x 0 Ξ j := fun {j} hj h =>
    (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
      ((congrArg Prod.fst h).symm.trans h0)
  rcases hS with ⟨-, hg, hr⟩ | ⟨hf, -⟩
  · right
    have e2 : (x l).2 = Ξ := by
      rcases hr 0 hb0 _ hlS hl.2 with h | ⟨q₀, hq₀, hf₀, -, ⟨t, t0, t1, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h
      obtain ⟨q, hq, rfl⟩ := hfo q₀ hq₀ hf₀
      have sq := (sig_facts ho (on_col hc (inn hq)) (inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) Ξ).2.2.2.1
      have e1 : (x l).1 - 0 = t * ((signalFor col x 0 Ξ q).1 - 0) := e1
      have e2 : (x l).2 - Ξ = t * ((signalFor col x 0 Ξ q).2 - Ξ) := e2
      have ht : t = 0 := by
        rcases mul_eq_zero.1 (show t * (signalFor col x 0 Ξ q).1 = 0 by linarith) with h | h
        · exact h
        · exact absurd h sq
      rw [ht] at e2; linarith
    intro j hj
    rw [e2]
    rcases hg _ (hin hj) (inn hj).foll with h | ⟨b', hb', -, -, l', hl', hw', e'⟩
    · exact h
    · obtain rfl := (base_odd ho).1 hb'
      exact absurd ((hld _ hl' hw').symm.trans e') (nosig hj)
  · left
    have eo : ∀ j, off (palette col) Ξ (x j, col j) = (x j).2 - (Ξ - 1 / 2 - rr col j) := fun j => by
      unfold off row; simp only; ring
    have base : ∀ j, j ≠ l → |off (palette col) Ξ (x j, col j)| ≤ 1 / 4 ∧ (off (palette col) Ξ (x j, col j) ≠ 0 →
        (∀ g, g ≠ l → off (palette col) Ξ (x g, col g) ≠ 0 → col g = col j) ∧ off (palette col) Ξ (x j, col j) < 0 ∧
          ∀ g, g ≠ l → col g = col j → |(x j).1| ≤ |(x g).1|) := fun j hj => by
      obtain ⟨h1, h2⟩ := hf _ (hin hj) (inn hj).foll
      refine ⟨h1, fun h0 => ?_⟩
      obtain ⟨g1, ⟨b, -, -, -, -, hb, hC, h3⟩, -⟩ := h2 h0
      obtain rfl := (base_odd ho).1 hb
      refine ⟨fun g hg => g1 _ (hin hg) (inn hg).foll, (h3.resolve_right fun h => h.2 (own_mid _)).1, fun g hg e => ?_⟩
      have := hC _ (hin hg) (inn hg).foll e
      rwa [sub_zero, sub_zero] at this
    refine ⟨Ξ - 1 / 2, fun j hj => ?_, fun j g hj hg h1 h2 => ?_⟩
    · obtain ⟨h1, h2⟩ := base j hj
      rw [eo] at h1 h2
      refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
      by_cases h0 : (x j).2 - (Ξ - 1 / 2 - rr col j) = 0
      · linarith
      · linarith [(h2 h0).2.1]
    · have j0 : off (palette col) Ξ (x j, col j) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h1
      have g0 : off (palette col) Ξ (x g, col g) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h2
      have ec := ((base j hj).2 j0).1 g hg g0
      exact le_antisymm (((base j hj).2 j0).2.2 g hg ec) (((base g hg).2 g0).2.2 j hj ec.symm)

/-- **After a call the leader sees no service**, if it is at its target. -/
theorem called_unseen (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hs : ∀ j, j ≠ l → (x j).1 = (s j).1) (h : Called1 col x y s l a Ξ k P) (hi : y l = x l) : ¬ Srv col x l Ξ' := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have ca : OnCol n (s a).1 := hs a h.al ▸ on_col hc (inn h.al)
  have fa : Foll n (s a).1 := hs a h.al ▸ (inn h.al).foll
  have hfa := sig_facts ho ca fa h.k1 h.k2 Ξ
  rw [← h.hP] at hfa
  obtain ⟨p1, p2, p3, p4, p5⟩ := hfa
  rintro ⟨q, hq, ⟨t, t0, t1, ht⟩, hnear, hall⟩
  have rq := rk_pos (mem_palette col q)
  have sq := sig_facts ho (on_col hc (inn hq)) (inn hq).foll rq (rk_le (palette col) (col q)) Ξ'
  obtain ⟨S, hSS⟩ : ∃ S, S = signalFor col x 0 Ξ' q := ⟨_, rfl⟩
  change (signalFor col x 0 Ξ' q).1 ^ 2 + ((signalFor col x 0 Ξ' q).2 - Ξ') ^ 2 = 1 / 9 ∧
    (signalFor col x 0 Ξ' q).2 < Ξ' ∧ _ at sq
  rw [← hSS] at sq ht
  have e1 : (x l).1 = t * S.1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 - Ξ' = t * (S.2 - Ξ') := by rw [ht]; unfold onWay; simp only; ring
  have hdisc : (x l).1 ^ 2 + ((x l).2 - Ξ') ^ 2 = t ^ 2 / 9 := by
    rw [e1, e2]; linear_combination t ^ 2 * sq.1
  obtain ⟨j₁, hj₁, hja₁, -⟩ := fourth hn l a a
  obtain ⟨j₂, hj₂, hja₂, h12⟩ := fourth hn l a j₁
  have good : ∃ j, j ≠ l ∧ j ≠ a ∧ ((x j).2 = Ξ' ∨ (x j).2 = rowOf col Ξ' j) := by
    rcases hall j₁ hj₁ with g | g | ⟨-, -, g₁⟩
    · exact ⟨j₁, hj₁, hja₁, .inl g⟩
    · exact ⟨j₁, hj₁, hja₁, .inr g⟩
    rcases hall j₂ hj₂ with g | g | ⟨-, -, g₂⟩
    · exact ⟨j₂, hj₂, hja₂, .inl g⟩
    · exact ⟨j₂, hj₂, hja₂, .inr g⟩
    exact absurd (same_col hc (inn hj₂) (inn hj₁) (sig_dec ho (on_col hc (inn hj₂)) (inn hj₂).foll (on_col hc (inn hj₁))
      (inn hj₁).foll (rk_pos (mem_palette col j₂)) (rk_le _ _) (rk_pos (mem_palette col j₁)) (rk_le _ _)
      (g₂.symm.trans g₁)).1) h12
  obtain ⟨j, hj, hja, hg⟩ := good
  obtain ⟨rfl, hXP⟩ := h.back ⟨p1, p2, p3⟩ (by rw [hdisc]; nlinarith) (by nlinarith [sq.2.1]) hj hja hg
  rw [hXP, p1] at hdisc
  have t1' : t = 1 := by nlinarith
  rw [t1', onWay_one, hXP, hSS, h.hP] at ht
  obtain ⟨d1, d2⟩ := sig_dec ho ca fa (on_col hc (inn hq)) (inn hq).foll h.k1 h.k2 rq (rk_le (palette col) (col q)) ht
  obtain rfl : q = a := same_col hc (inn hq) (inn h.al) (by rw [← d1, hs a h.al])
  refine h.ns (hi.trans hXP) ⟨d2, fun g hg hga hlt => ?_⟩
  rw [← (h.rest g hg hga).1.1]
  refine hnear g hg ?_
  rw [hs g hg, hs q h.al]; exact hlt

/-- **After a call the leader sees no homecoming**, if the break is not complete. -/
theorem called_away (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (h : Called1 col x y s l a Ξ k P) (hs : ∀ j, j ≠ l → (x j).1 = (s j).1) : ¬ HomeX x V := by
  rintro ⟨v1, v2, -⟩
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hfa := sig_facts ho (hs a h.al ▸ on_col hc (inn h.al)) (hs a h.al ▸ (inn h.al).foll) h.k1 h.k2 Ξ
  rw [← h.hP] at hfa
  obtain ⟨p1, p2, p3, p4, p5⟩ := hfa
  obtain ⟨⟨-, v2⟩, v3⟩ := v2 0 l hl
  rw [offs_mid] at v2 v3
  obtain ⟨j, hj, hja, -⟩ := fourth hn l a a
  have hr := rr_one col j
  rcases v2.lt_or_eq with hlt | heq
  · have k1 := h.low hlt
    have k3 := abs_nonneg (x l).1
    have k4 := v1 j (inn hj)
    rw [(h.rest j hj hja).1.1] at k4
    rcases (h.rest j hj hja).2 with g | g
    · linarith
    · rw [row_eq] at g
      have k5 := (h.lev j hj hja (by intro h'; linarith) hlt).1
      linarith
  · refine hW ⟨V + 1 / 10, fun b l' hb => ?_, fun f hf => by rw [v1 f hf]; linarith⟩
    obtain rfl := (base_odd ho).1 hb.1
    obtain rfl := SevenSpan.lead_one hn hc hb hl
    rw [offs_mid]
    exact ⟨heq, by rw [v3, heq]; norm_num⟩

/-! ## The leader waits on the middle column, and nobody has moved -/

/-- All followers are at their start `s`, and the leader is on the middle column; it goes straight along it or sideways. -/
structure Rm (x y s : Fin n → ℝ × ℝ) (l : Fin n) : Prop where
  rest : ∀ j, j ≠ l → x j = s j ∧ y j = s j
  mid : (x l).1 = 0
  ld : (y l).1 = 0 ∨ (y l).2 = (x l).2

/-- **The start lets no pattern show**: the leader is beside the middle column, or no level has all followers but one near
their rows. -/
def Free (col : Fin n → Fin m) (s : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  (s l).1 ≠ 0 ∨ ∀ i, i ≠ l → ∀ M, ¬ Pat col s (fun j => j ≠ l ∧ j ≠ i) M

/-- **One event** in such a state, if no pattern shows. -/
theorem Rm.step (h : Rm x y s l) (C : Ctx col x y e l) (np : ∀ i, i ≠ l → ∀ M, ¬ Pat col s (fun j => j ≠ l ∧ j ≠ i) M)
    (hE : Event col x y x' y') : Rm x' y' s l ∨ Silent x' y' s l := by
  have np' : ∀ i, i ≠ l → ∀ M, ¬ Pat col x (fun j => j ≠ l ∧ j ≠ i) M := fun i hi M hP =>
    np i hi M (hP.congr fun j hj => (h.rest j hj.1).1.symm)
  rcases ev_cases hE with ⟨rfl, hm⟩ | ⟨i, hi, rfl, hy, hK⟩
  · have fx : ∀ j, j ≠ l → x' j = s j ∧ y' j = s j := fun j hj =>
      ⟨(hm.fix ((h.rest j hj).2.trans (h.rest j hj).1.symm)).trans (h.rest j hj).1, (h.rest j hj).2⟩
    rcases col_move (F := fun j => j ≠ l) (s := s) hm h.mid h.ld with ⟨h1, h2⟩ | hO
    · exact .inl ⟨fx, h1, h2.imp_right fun h => h.1.trans h.2.symm⟩
    · exact .inr ⟨fx, hO⟩
  · by_cases hil : i = l
    · subst hil
      have fx : ∀ j, j ≠ i → x' j = s j ∧ y' j = s j := fun j hj => ⟨(h.rest j hj).1, (hy j hj).trans (h.rest j hj).2⟩
      have hyx := Ctx.idle (fun j hj => (h.rest j hj).2.trans (h.rest j hj).1.symm) hi
      refine .inl ⟨fx, h.mid, ?_⟩
      rcases SevenSpanMid.col_look C.ho C.hn C.hc C.hl h.mid hK with h1 | h1 | ⟨-, M, hP⟩ | ⟨Ξ, h1, -, h2⟩
      · exact .inl h1.1
      · exact .inr h1
      · obtain ⟨j, hj, -⟩ := fourth C.hn i i i
        exact absurd (hP.mono fun g hg => hg.1) (np' j hj M)
      · exact h2.imp_right fun h2 => absurd h1 (C.nm hyx h.mid Ξ h2)
    · have hyl := hy l (Ne.symm hil)
      refine .inl ⟨fun j hj => ⟨(h.rest j hj).1, ?_⟩, h.mid, by rw [hyl]; exact h.ld⟩
      by_cases hji : j = i
      · subst hji
        rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h.mid hj C.nw hK with hz | ⟨M, k, hz⟩
        · rw [hz]; exact (h.rest j hj).1
        · exact absurd hz.pat (np' j hj M)
      · exact (hy j hji).trans (h.rest j hj).2

end states

/-! ## Runs: no good view before the start is over -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c L V : ℝ} {l : Fin w.1.n} {T t : ℕ}

/-- **What is fixed in a run**: an admitted run from a frame, odd `n ≥ 5`, two colours, and the leader `l`. -/
structure Odds (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  odd : Odd w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  lead : Leads (plc r α c 0) 0 l

namespace Odds

variable (D : Odds r α c l)
include D

theorem framed (t : ℕ) : Framed α c (r.posAt t) (aimAt r t) :=
  p2_frame δ D.pos w r D.adm D.n5 D.two α c 0 (SevenFirstTargets.start_framed D.adm D.n5 D.frame).1 t (Nat.zero_le t)

theorem stays : ∃ e, ∀ t, SevenReturns.Stay r α c e t := by
  obtain ⟨e, h0⟩ := SevenReturns.stay_start D.pos D.adm D.n5 D.two D.frame
  exact ⟨e, fun t => SevenReturns.stay_run D.adm D.n5 D.two h0 t (Nat.zero_le _)⟩

theorem solo : ∃ e, SevenQuiet.Solo r α c e l := by
  obtain ⟨e, hst⟩ := D.stays
  exact ⟨e, D.pos, D.adm, D.n5, D.two, D.odd, hst, fun t => SevenReturns.lead_same D.n5 (hst 0) (hst t) D.lead⟩

/-- **A calm state is over.** -/
theorem over_of_calm (h : Calm V (plc r α c t) (tgt r α c t)) : Over r α c t := by
  obtain ⟨e, S⟩ := D.solo
  have hc := S.cells t
  have hl := S.lead t
  have only : ∀ {b l'}, Leads (plc r α c t) b l' → b = 0 ∧ l' = l := fun hb => S.third hb
  rcases h with h | h
  · refine .inr (.inl fun b l' hb => ?_)
    obtain ⟨rfl, rfl⟩ := only hb
    obtain ⟨k1, k2, -, -⟩ := h.lead _ _ hl
    obtain ⟨b, l'', h1, h3⟩ := h.low
    obtain ⟨rfl, rfl⟩ := only h1
    refine ⟨⟨k1, ?_⟩, fun f hf => ?_⟩
    · show offs 0 (tgt r α c t l'').1 = 2 / 5
      rw [k2]; exact k1
    · obtain ⟨k3, k4, -⟩ := h.foll f hf
      exact ⟨by show (plc r α c t l'').2 - 1 / 10 ≤ (plc r α c t f).2; linarith,
        by show (plc r α c t l'').2 - 1 / 10 ≤ (tgt r α c t f).2; linarith⟩
  · obtain ⟨s, s0, s1, ⟨o0, o1⟩, e1, e2, e3⟩ := h.lead 0 l hl
    rw [offs_mid] at o0 o1 e1 e3
    by_cases h0 : (plc r α c t l).1 = 0
    · -- idle on the middle column: clean
      refine .inl ?_
      have a1 : (plc r α c t l).2 = V := by rw [e1, h0, abs_zero]; ring
      have a2 : tgt r α c t l = plc r α c t l := by
        refine Prod.ext ?_ ?_
        · rw [e2, h0]; ring
        · rw [e3, a1, h0, abs_zero]; ring
      have fo : ∀ j, j ≠ l → Inner w.1.n (plc r α c t j).1 := fun j hj => (foll_iff D.odd D.n5 hc hl).2 hj
      have hyx : tgt r α c t = plc r α c t := Ctx.idle (fun j hj => by
        obtain ⟨c1, c2⟩ := h.foll j (fo j hj)
        refine Prod.ext ?_ (c2.trans c1.symm)
        have hcy : ∀ j, FCol w.1.n (e j) (tgt r α c t j).1 := fun j => ((S.stay t).2 j).2
        rw [SevenSpanOdd.col_at hc (fo j hj), SevenSpanOdd.col_at hcy (SevenSpan.inner_same D.n5 hc hcy (fo j hj))]) a2
      exact SevenSpanMid.clean_mid D.odd D.n5 D.two w.2.2.2 (D.framed t) hyx hl h0 a1 fun j hj => .inl (h.foll j (fo j hj)).1
    · refine .inr (.inr ⟨V, (SevenOver.homeAt_iff (SevenSpan.image_iff _)).2 ⟨fun f hf => ?_, fun b l' hb => ?_, 0, l, hl, h0⟩,
        fun f hf => (h.foll f hf).2, fun b l' hb => ?_⟩)
      · rw [add_zero]; exact (h.foll f hf).1
      · obtain ⟨rfl, rfl⟩ := only hb
        rw [offs_mid, add_zero]; exact ⟨⟨o0, o1⟩, e1⟩
      · obtain ⟨rfl, rfl⟩ := only hb
        have e4 : |(tgt r α c t l').1| = s * |(plc r α c t l').1| := by
          rw [e2, sub_zero, zero_add, abs_mul, abs_of_nonneg s0]
        show (0 ≤ offs 0 (tgt r α c t l').1 ∧ offs 0 (tgt r α c t l').1 ≤ offs 0 (plc r α c t l').1) ∧
          (tgt r α c t l').2 = V + offs 0 (tgt r α c t l').1 / 4
        rw [offs_mid, offs_mid, e4]
        exact ⟨⟨mul_nonneg s0 o0, by nlinarith⟩, e3⟩

/-- What an open state is not. -/
theorem open_ctx {e : Fin w.1.n ≃ Fin w.1.n} (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t ≤ T) :
    (¬ Clean α c (r.posAt t) (aimAt r t) w.1.col ∧ ¬ SevenSpan.Complete r α c t) ∧ Ctx w.1.col (plc r α c t) (tgt r α c t) e l := by
  have hC : ¬ Clean α c (r.posAt t) (aimAt r t) w.1.col := fun h => hO t ht (.inl h)
  have hW : ¬ SevenSpan.Complete r α c t := fun h =>
    SevenQuiet.noWait_of D.pos D.adm D.n5 D.odd D.two D.frame hO t ht (SevenMixed.wait_x.1 h)
  exact ⟨⟨hC, hW⟩, D.odd, D.n5, D.two, w.2.2.2, S.cells t, S.lead t, hW,
    fun hyx h0 hN Ξ hS => hC (SevenSpanOdd.srv_clean D.odd D.n5 D.two w.2.2.2 (D.framed t) hyx (S.lead t) h0 hN hS),
    fun hyx h0 Ξ hv hG => hC (SevenSpanMid.clean_mid D.odd D.n5 D.two w.2.2.2 (D.framed t) hyx (S.lead t) h0 hv hG)⟩

theorem idle0 : tgt r α c 0 = plc r α c 0 := by
  unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 D.frame).2]

/-- **The state of an open run, if the start lets no pattern show**: the leader waits on the middle column, or the followers but
one are at their start. -/
theorem free_run (hs : Free w.1.col (plc r α c 0) l) (hL : ∀ j, L ≤ (plc r α c 0 j).2) (hO : ∀ u ≤ T, ¬ Over r α c u) :
    ∀ t ≤ T, Rm (plc r α c t) (tgt r α c t) (plc r α c 0) l ∧ (plc r α c 0 l).1 = 0 ∨
      Inv w.1.col (plc r α c t) (tgt r α c t) (plc r α c 0) l L := by
  obtain ⟨e, S⟩ := D.solo
  have hs' : ∀ t j, j ≠ l → (plc r α c t j).1 = (plc r α c 0 j).1 := fun t j hj =>
    S.column t ((foll_iff D.odd D.n5 (S.cells 0) (S.lead 0)).2 hj)
  intro t
  induction t with
  | zero =>
    intro _
    by_cases h0 : (plc r α c 0 l).1 = 0
    · exact .inl ⟨⟨fun j _ => ⟨rfl, by rw [D.idle0]⟩, h0, .inr (by rw [D.idle0])⟩, h0⟩
    · exact .inr (.inr (.inl ⟨fun j _ => ⟨rfl, by rw [D.idle0]⟩, by rw [D.idle0]; exact Out.self h0⟩))
  | succ t ih =>
    intro ht
    obtain ⟨⟨hC, hW⟩, X⟩ := D.open_ctx S hO (show t ≤ T by omega)
    have hE := SevenSpan.run_units D.adm D.n5 D.two (D.framed t)
    rcases ih (by omega) with ⟨h, h0⟩ | ⟨V, hV, hcalm⟩ | hI
    · rcases h.step X (hs.resolve_left fun h => h h0) hE with h | h
      · exact .inl ⟨h, h0⟩
      · exact .inr (.inr (.inl h))
    · exact absurd (D.over_of_calm hcalm) (hO t (by omega))
    · exact .inr (SevenSpanOdd.inv_step D.odd D.n5 (S.cells t) (S.lead t) (hs' t) (fun j _ => hL j) hW X.ns hI hE)

/-- **In an open run from such a start no *Look* of the leader is in a good view.** -/
theorem unseen (hs : Free w.1.col (plc r α c 0) l) (hO : ∀ u ≤ T, ¬ Over r α c u) (l' : Fin w.1.n) :
    SevenStartEnds.Unseen r α c 0 T l' := by
  rintro t - ht ⟨hk, ⟨b, hb⟩, hW⟩ hS
  obtain ⟨e, S⟩ := D.solo
  obtain ⟨rfl, rfl⟩ := S.third hb
  have hy := (S.look hk).1
  have hW : ¬ ∃ h, WaitX (plc r α c t) h := fun h => hW (SevenMixed.wait_x.2 h)
  obtain ⟨⟨hC, -⟩, X⟩ := D.open_ctx S hO ht.le
  have hs' : ∀ j, j ≠ l' → (plc r α c t j).1 = (plc r α c 0 j).1 := fun j hj =>
    S.column t ((foll_iff D.odd D.n5 (S.cells 0) (S.lead 0)).2 hj)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => (plc r α c 0 j).2) ⟨l', Finset.mem_univ _⟩
  have hS := SevenMixed.Duo.sees_iff.1 hS
  rcases D.free_run hs (fun j => hj₀ j (Finset.mem_univ _)) hO t ht.le with ⟨h, h0⟩ | ⟨V, -, h⟩ | h | ⟨a, Ξ, k, P, h⟩
  · -- the leader waits on the middle column
    have hyx := Ctx.idle (fun j hj => (h.rest j hj).2.trans (h.rest j hj).1.symm) hy
    rcases hS with ⟨H, -, -, b, l₁, h1, h2⟩ | hS
    · obtain ⟨rfl, rfl⟩ := S.third h1
      exact h2 h.mid
    · rcases seen_mid D.odd D.n5 (S.cells t) (S.lead t) h.mid hS with ⟨M, hP⟩ | hG
      · obtain ⟨j, hj, -⟩ := fourth D.n5 l' l' l'
        exact hs.resolve_left (fun h => h h0) j hj M ((hP.congr fun g hg => (h.rest g hg).1.symm).mono fun g hg => hg.1)
      · exact X.nm hyx h.mid _ rfl hG
  · exact hO t ht.le (D.over_of_calm h)
  · have hyx := Ctx.idle (fun j hj => (h.1 j hj).2.trans (h.1 j hj).1.symm) hy
    have h0 : (plc r α c t l').1 ≠ 0 := left_ne_zero_of_mul h.2.side.ne'
    rcases hS with ⟨H, hH⟩ | hS
    · refine hO t ht.le (.inr (.inr ⟨H, (SevenOver.homeAt_iff (SevenSpan.image_iff _)).2 (by rw [add_zero]; exact hH),
        fun f hf => ?_, fun b l₁ h1 => ?_⟩))
      · show (tgt r α c t f).2 = H
        rw [hyx]; exact hH.1 f hf
      · obtain ⟨h3, h4⟩ := hH.2.1 b l₁ h1
        show (0 ≤ offs b (tgt r α c t l₁).1 ∧ offs b (tgt r α c t l₁).1 ≤ offs b (plc r α c t l₁).1) ∧
          (tgt r α c t l₁).2 = H + offs b (tgt r α c t l₁).1 / 4
        rw [hyx]; exact ⟨⟨h3.1, le_rfl⟩, h4⟩
    · obtain ⟨hN, Ξ, h3⟩ := seen_off D.odd D.n5 (S.cells t) (S.lead t) h0 hS
      exact X.ns hyx h0 hN Ξ h3
  · have h0 : (plc r α c t l').1 ≠ 0 := left_ne_zero_of_mul h.out.side.ne'
    rcases hS with ⟨H, hH⟩ | hS
    · exact called_away D.odd D.n5 (S.cells t) (S.lead t) hW h hs' hH
    · obtain ⟨-, Ξ', h3⟩ := seen_off D.odd D.n5 (S.cells t) (S.lead t) h0 hS
      exact called_unseen D.odd D.n5 (S.cells t) (S.lead t) hs' h hy h3

/-- **The start is over in `267 · size` epochs**, for every odd team of two colours whose start lets no pattern show. -/
theorem over_of_free (hs : Free w.1.col (plc r α c 0) l) (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1) 0 T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  exact hno (SevenQuietOdd.quiet_ends D.pos w D.n5 D.odd D.two r D.adm D.frame hE
    (D.unseen hs fun u hu h => hno ⟨u, hu, h⟩))

end Odds

end runs

/-! ## Numbers and counting for `Reads` -/

section count

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {i l a f g p q : Fin n}
  {Ξ X M v : ℝ} {k k' : ℕ} {h h' : ℝ} {cc cd : Fin m}

open SevenRowGroups (colOf Fol Far Rich Shows fol_iff at_col)
open SevenRowsNear (Reads OnRows shown foll_of good_iff rk_ne desc_one rowOf_eq)
open SevenRowCalm (AtRow)

/-- **Two followers of different ranks fix the reading**, if one is exactly placed for `Ξ` and for `X`, and the other one is placed
up to `1/4`. -/
theorem num_fix (k1 : 1 ≤ k) (k1' : 1 ≤ k') (hk : k ≠ k') (a1 : h = Ξ ∨ h = Ξ - ((k : ℝ) + 1 / 2)) (a2 : h = X ∨ h = X - ((k : ℝ) + 1 / 2))
    (b1 : h' = Ξ ∨ |h' - (Ξ - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4) (b2 : h' = X ∨ |h' - (X - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4) : X = Ξ := by
  have r1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have r1' : (1 : ℝ) ≤ k' := by exact_mod_cast k1'
  have K : (k : ℝ) + 1 ≤ k' ∨ (k' : ℝ) + 1 ≤ k := by
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr (by exact_mod_cast h)
  rw [abs_le] at b1 b2
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · linarith
  · exfalso
    rcases b1 with b1 | ⟨b1, b3⟩ <;> rcases b2 with b2 | ⟨b2, b4⟩ <;> rcases K with K | K <;> linarith
  · exfalso
    rcases b1 with b1 | ⟨b1, b3⟩ <;> rcases b2 with b2 | ⟨b2, b4⟩ <;> rcases K with K | K <;> linarith
  · linarith

/-- The followers of the colour `c`. -/
def fols (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (c : Fin m) : Finset (Fin n) := Finset.univ.filter fun f => Fol e f ∧ col f = c

theorem mem_fols {c : Fin m} : f ∈ fols e col c ↔ Fol e f ∧ col f = c := by
  unfold fols; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The followers are near their places for `Ξ`**: besides `a` all are on `Ξ` or within `1/4` of their rows, and of the two colours
`cc`, `cd` at least six followers `E` are exactly on `Ξ` or on their rows (`a` may be one of them). -/
def Placed (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (cc cd : Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  ∃ a, ∃ E : Finset (Fin n), E ⊆ fols e col cc ∪ fols e col cd ∧ 6 ≤ E.card ∧ (∀ f ∈ E, f ≠ a → Gd col x Ξ f) ∧
    ∀ f, Fol e f → f ≠ a → (x f).2 = Ξ ∨ |(x f).2 - rowOf col Ξ f| ≤ 1 / 4

/-- Two colours with four followers each. -/
structure Fours (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (cc cd : Fin m) : Prop where
  ne : cc ≠ cd
  c4 : 4 ≤ (fols e col cc).card
  d4 : 4 ≤ (fols e col cd).card

/-- **Counting**: `x` is placed for `Ξ`; besides at most three robots `W` all followers are placed up to `1/4` for `X`, and besides at
most two more, `B`, exactly.  Then `X = Ξ`. -/
theorem Placed.fix (hN : Placed e col cc cd Ξ x) (hT : Fours e col cc cd) {U B : Finset (Fin n)} (hU : U.card ≤ 2) (hB : B.card ≤ 2)
    (h1 : ∀ f, Fol e f → f ∉ U → (x f).2 = X ∨ |(x f).2 - rowOf col X f| ≤ 1 / 4)
    (h2 : ∀ f, Fol e f → f ∉ U → f ∉ B → Gd col x X f) : X = Ξ := by
  obtain ⟨a, E, hE, h6, hx, hw⟩ := hN
  have c1 : (insert a (U ∪ B)).card ≤ 5 := (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le U B; omega)
  obtain ⟨p, hp, hpW⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt c1 h6)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hpW
  obtain ⟨p1, p2, p3⟩ := hpW
  have c2 : (insert a U).card < 4 := lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
  have other : ∃ q, Fol e q ∧ col q ≠ col p ∧ q ≠ a ∧ q ∉ U := by
    have pick : ∀ c, 4 ≤ (fols e col c).card → c ≠ col p → ∃ q, Fol e q ∧ col q ≠ col p ∧ q ≠ a ∧ q ∉ U := fun c hc hne => by
      obtain ⟨q, hq, hqW⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le c2 hc)
      simp only [Finset.mem_insert, not_or] at hqW
      obtain ⟨q1, q2⟩ := mem_fols.1 hq
      exact ⟨q, q1, by rw [q2]; exact hne, hqW⟩
    by_cases h : cc = col p
    · exact pick cd hT.d4 fun h' => hT.ne (h.trans h'.symm)
    · exact pick cc hT.c4 h
  obtain ⟨q, q1, q2, q3, q4⟩ := other
  have pF : Fol e p := by
    rcases Finset.mem_union.1 (hE hp) with h | h
    · exact (mem_fols.1 h).1
    · exact (mem_fols.1 h).1
  exact num_fix (rk_pos (mem_palette col p)) (rk_pos (mem_palette col q)) (rk_ne (Ne.symm q2)) (hx p hp p1) (h2 p pF p2 p3)
    (hw q q1 q3) (h1 q q1 q4)

/-- The same if all followers but two are exactly placed for `X`. -/
theorem Placed.fix_gd (hN : Placed e col cc cd Ξ x) (hT : Fours e col cc cd) {U : Finset (Fin n)} (hU : U.card ≤ 2)
    (h : ∀ f, Fol e f → f ∉ U → Gd col x X f) : X = Ξ :=
  hN.fix hT hU (B := ∅) (by simp) (fun f hf hfU => (h f hf hfU).imp_right fun h => by rw [h, sub_self, abs_zero]; norm_num)
    fun f hf hfU _ => h f hf hfU

/-- At most two followers have one distance from the middle column. -/
theorem mirror_two (I : Finset (Fin n)) (hI : ∀ f ∈ I, ∀ g ∈ I, |colOf e f| = |colOf e g|) : I.card ≤ 2 := by
  by_contra hcon
  obtain ⟨p, q, g, hp, hq, hg, h1, h2, h3⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  have inj : ∀ {f g : Fin n}, colOf e f = colOf e g → f = g := fun h => SevenRowGroups.col_inj h
  rcases abs_eq_abs.1 (hI p hp q hq) with a | a
  · exact h1 (inj a)
  rcases abs_eq_abs.1 (hI p hp g hg) with b | b
  · exact h2 (inj b)
  · exact h3 (inj (by linarith))

theorem Placed.congr (h : Placed e col cc cd Ξ x) (hx : ∀ f, Fol e f → (x' f).2 = (x f).2) : Placed e col cc cd Ξ x' := by
  obtain ⟨a, E, hE, h6, h1, h2⟩ := h
  refine ⟨a, E, hE, h6, fun f hf hfa => ?_, fun f hf hfa => by rw [hx f hf]; exact h2 f hf hfa⟩
  have : Fol e f := by
    rcases Finset.mem_union.1 (hE hf) with h | h
    · exact (mem_fols.1 h).1
    · exact (mem_fols.1 h).1
  unfold Gd
  rw [hx f this]; exact h1 f hf hfa

theorem Fours.card (hT : Fours e col cc cd) : 8 ≤ (fols e col cc ∪ fols e col cd).card := by
  rw [Finset.card_union_of_disjoint]
  · have := hT.c4; have := hT.d4; omega
  · exact Finset.disjoint_left.2 fun f h1 h2 => hT.ne ((mem_fols.1 h1).2.symm.trans (mem_fols.1 h2).2)

/-- All followers but `a` good for `Ξ`. -/
theorem Placed.of_gd (hT : Fours e col cc cd) (h : ∀ f, Fol e f → f ≠ a → Gd col x Ξ f) : Placed e col cc cd Ξ x := by
  refine ⟨a, _, Finset.Subset.refl _, by have := hT.card; omega, fun f hf hfa => h f ?_ hfa, fun f hf hfa =>
    (h f hf hfa).imp_right fun h => by rw [h, sub_self, abs_zero]; norm_num⟩
  rcases Finset.mem_union.1 hf with h | h
  · exact (mem_fols.1 h).1
  · exact (mem_fols.1 h).1

section pattern

variable (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hfo : ∀ f, Fol e f ↔ f ≠ l)
include hn hc hfo

theorem pat_facts (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    (Finset.univ.filter fun f => (f ≠ l ∧ f ≠ i) ∧ (x f).2 ≠ M - rr col f).card ≤ 2 ∧
      (∀ f, Fol e f → f ≠ i → |(x f).2 - rowOf col (M + 1 / 2) f| ≤ 1 / 4) := by
  refine ⟨mirror_two (e := e) _ fun f hf g hg => ?_, fun f hf hfi => ?_⟩
  · replace hf := (Finset.mem_filter.1 hf).2
    replace hg := (Finset.mem_filter.1 hg).2
    have := hP.2 f g hf.1 hg.1 hf.2 hg.2
    rwa [at_col hn hc ((hfo f).2 hf.1.1), at_col hn hc ((hfo g).2 hg.1.1)] at this
  · obtain ⟨h1, h2⟩ := hP.1 f ⟨(hfo f).1 hf, hfi⟩
    rw [row_eq, abs_le]; constructor <;> linarith

theorem Placed.pat_fix (hN : Placed e col cc cd Ξ x) (hT : Fours e col cc cd) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    M + 1 / 2 = Ξ := by
  obtain ⟨h1, h2⟩ := pat_facts hn hc hfo hP
  refine hN.fix hT (U := {i}) (by simp) h1 (fun f hf hfU => .inr (h2 f hf (by simpa using hfU))) fun f hf hfU hfB => .inr ?_
  by_contra hne
  refine hfB (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(hfo f).1 hf, by simpa using hfU⟩, fun h => hne ?_⟩)
  rw [h, row_eq]; ring

theorem Placed.of_pat (hT : Fours e col cc cd) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : Placed e col cc cd (M + 1 / 2) x := by
  obtain ⟨h1, h2⟩ := pat_facts hn hc hfo hP
  refine ⟨i, (fols e col cc ∪ fols e col cd) \ Finset.univ.filter fun f => (f ≠ l ∧ f ≠ i) ∧ (x f).2 ≠ M - rr col f,
    Finset.sdiff_subset, ?_, fun f hf hfi => .inr ?_, fun f hf hfi => .inr (h2 f hf hfi)⟩
  · have := Finset.le_card_sdiff (Finset.univ.filter fun f => (f ≠ l ∧ f ≠ i) ∧ (x f).2 ≠ M - rr col f)
      (fols e col cc ∪ fols e col cd)
    have := hT.card
    omega
  · obtain ⟨g1, g2⟩ := Finset.mem_sdiff.1 hf
    have gF : Fol e f := by
      rcases Finset.mem_union.1 g1 with h | h
      · exact (mem_fols.1 h).1
      · exact (mem_fols.1 h).1
    by_contra hne
    refine g2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(hfo f).1 gF, hfi⟩, fun h => hne ?_⟩)
    rw [h, row_eq]; ring

end pattern

/-- **Two colours of a `Rich` team of odd `n`**: three far followers each, and one more. -/
theorem fours_of_rich (hb : Base n 0) (hR : Rich e col) : ∃ cc cd, Fours e col cc cd ∧
    3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = cc).card ∧ 3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = cd).card := by
  obtain ⟨cc, cd, hne, h1, h2⟩ := hR 0 hb
  have far : ∀ c, 3 ≤ (Finset.univ.filter fun f => SevenRowGroups.Ex e col 0 f ∧ col f = c).card →
      3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = c).card := fun c h =>
    h.trans (Finset.card_le_card fun f hf => by
      have hf := (Finset.mem_filter.1 hf).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.1.1, hf.2⟩)
  have four : ∀ c, 3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = c).card → 4 ≤ (fols e col c).card := fun c h => by
    have ne : (fols e col c).Nonempty := by
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h)
      have hf := (Finset.mem_filter.1 hf).2
      exact ⟨f, mem_fols.2 ⟨hf.1.1, hf.2⟩⟩
    obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (fols e col c) (fun f => |colOf e f - 0|) ne
    have hsub : insert g (Finset.univ.filter fun f => Far e col f ∧ col f = c) ⊆ fols e col c := by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hg
      · have hf := (Finset.mem_filter.1 hf).2
        exact mem_fols.2 ⟨hf.1.1, hf.2⟩
    have hnot : g ∉ Finset.univ.filter fun f => Far e col f ∧ col f = c := fun hf => by
      have hf := (Finset.mem_filter.1 hf).2
      obtain ⟨f, f1, f2, f3⟩ := hf.1.2 0 hb
      exact absurd (hmin f (mem_fols.2 ⟨f1, f2.trans hf.2⟩)) (not_le.2 f3)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  exact ⟨cc, cd, ⟨hne, four _ (far _ h1), four _ (far _ h2)⟩, far _ h1, far _ h2⟩

/-- **An `OnRows` start is placed.** -/
theorem Placed.of_rows (hb : Base n 0) (hne : cc ≠ cd) (h1 : 3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = cc).card)
    (h2 : 3 ≤ (Finset.univ.filter fun f => Far e col f ∧ col f = cd).card) (h : OnRows e col Ξ x) : Placed e col cc cd Ξ x := by
  obtain ⟨g, hg⟩ := h.most 0 hb
  refine ⟨g, (Finset.univ.filter fun f => Far e col f ∧ col f = cc) ∪ Finset.univ.filter fun f => Far e col f ∧ col f = cd,
    fun f hf => ?_, ?_, fun f hf hfg => ?_, fun f hf hfg => (hg f hf (own_mid _) hfg).imp_right fun h => h.1⟩
  · rcases Finset.mem_union.1 hf with hf | hf
    · have hf := (Finset.mem_filter.1 hf).2
      exact Finset.mem_union_left _ (mem_fols.2 ⟨hf.1.1, hf.2⟩)
    · have hf := (Finset.mem_filter.1 hf).2
      exact Finset.mem_union_right _ (mem_fols.2 ⟨hf.1.1, hf.2⟩)
  · rw [Finset.card_union_of_disjoint]
    · omega
    · exact Finset.disjoint_left.2 fun f a b => hne ((Finset.mem_filter.1 a).2.2.symm.trans (Finset.mem_filter.1 b).2.2)
  · have far : Far e col f := by
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (Finset.mem_filter.1 hf).2.1
      · exact (Finset.mem_filter.1 hf).2.1
    exact (hg f far.1 (own_mid _) hfg).imp_right fun h => h.2 far

/-- **`Reads` for odd `n`**: followers that are placed for `Ξ` give this reading in every view. -/
theorem Placed.reads (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hN : Placed e col cc cd Ξ x) (hT : Fours e col cc cd) :
    Reads e col Ξ x := by
  have hb0 : Base n 0 := (base_odd ho).2 rfl
  have gd : ∀ {f v X}, Good (palette col) X (((x f).1, (x f).2 - v), col f) → Gd col x (X + v) f := fun {f v X} h =>
    (good_iff (Ξ := X + v) (v := v)).1 (by rwa [add_sub_cancel_right])
  -- a view with places near the rows
  have near : ∀ {i v X}, (∀ f, Fol e f → f ≠ i → |off (palette col) X (((x f).1, (x f).2 - v), col f)| ≤ 1 / 4) →
      (∀ f g, Fol e f → Fol e g → f ≠ i → g ≠ i → off (palette col) X (((x f).1, (x f).2 - v), col f) ≠ 0 →
        off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 → |colOf e f| ≤ |colOf e g|) → X = Ξ - v := fun {i v X} h1 h2 => by
    have eo : ∀ f, off (palette col) X (((x f).1, (x f).2 - v), col f) = (x f).2 - rowOf col (X + v) f := fun f => by
      rw [rowOf_eq]; unfold off row; ring
    have hB := mirror_two (e := e)
      (Finset.univ.filter fun f => (Fol e f ∧ f ≠ i) ∧ off (palette col) X (((x f).1, (x f).2 - v), col f) ≠ 0) fun f hf g hg => by
        obtain ⟨⟨f1, f2⟩, f3⟩ := (Finset.mem_filter.1 hf).2
        obtain ⟨⟨g1, g2⟩, g3⟩ := (Finset.mem_filter.1 hg).2
        exact le_antisymm (h2 f g f1 g1 f2 g2 f3 g3) (h2 g f g1 f1 g2 f2 g3 f3)
    have := hN.fix (X := X + v) hT (U := {i}) (by simp) hB (fun f hf hfU => .inr (by rw [← eo]; exact h1 f hf (by simpa using hfU)))
      fun f hf hfU hfB => .inr (by
        by_contra hne
        exact hfB (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hf, by simpa using hfU⟩, by rw [eo]; exact sub_ne_zero.2 hne⟩))
    linarith
  refine ⟨fun {i v X S} hV hX => ?_, fun {b i v X} hb _ h => ?_, fun {i v X R} hH hP => ?_, fun {H} hH => ?_⟩
  · rcases hX with hX | ⟨hf, -⟩
    · by_cases hd : ∃ d, Fol e d ∧ d ≠ i ∧ ¬ Good (palette col) X (((x d).1, (x d).2 - v), col d)
      · obtain ⟨d, d1, d2, d3⟩ := hd
        have := hN.fix_gd (X := X + v) hT (U := {i, d}) Finset.card_le_two fun f hf hfU => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfU
          by_contra hno
          exact hfU.2 (desc_one hn hc hb0 hV hX hf hfU.1 (own_mid _) (fun h => hno (gd h)) d1 d2 (own_mid _) d3)
        linarith
      · push Not at hd
        have := hN.fix_gd (X := X + v) hT (U := {i}) (by simp) fun f hf hfU => gd (hd f hf (by simpa using hfU))
        linarith
    · refine near (i := i) (fun f h1 h2 => (hf _ (shown hn hc hV h1 h2) (foll_of hn hc h1)).1) fun f g f1 g1 f2 g2 f3 g3 => ?_
      obtain ⟨ec, ⟨b, -, -, -, -, hb, hC, -⟩, -⟩ := (hf _ (shown hn hc hV f1 f2) (foll_of hn hc f1)).2 f3
      obtain rfl := (base_odd ho).1 hb
      have := hC _ (shown hn hc hV g1 g2) (foll_of hn hc g1) (ec _ (shown hn hc hV g1 g2) (foll_of hn hc g1) g3)
      rwa [sub_zero, sub_zero, at_col hn hc f1, at_col hn hc g1] at this
  · obtain rfl := (base_odd ho).1 hb
    have := hN.fix_gd (X := X + v) hT (U := {i}) (by simp) fun f hf hfU =>
      gd (h f (by simpa using hfU) hf (foll_of hn hc hf) (own_mid _))
    linarith
  · refine near (i := i) (fun f h1 h2 => (hP.1.2.1 _ (hH f h2) (foll_of hn hc h1)).1) fun f g f1 g1 f2 g2 f3 g3 => ?_
    obtain ⟨b, hb, hC, -⟩ := (hP.1.2.1 _ (hH f f2) (foll_of hn hc f1)).2 f3
    obtain rfl := (base_odd ho).1 hb
    have := hC _ (hH g g2) (foll_of hn hc g1) (hP.2 _ (hH g g2) _ (hH f f2) (foll_of hn hc g1) (foll_of hn hc f1) g3 f3)
    rwa [sub_zero, sub_zero, at_col hn hc f1, at_col hn hc g1] at this
  · exact hN.fix_gd hT (U := ∅) (by simp) fun f hf _ => .inl (hH.1 f ((fol_iff hn hc).1 hf))

end count

/-! ## `Reads` along every open run -/

section step

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {l : Fin n} {Ξ L : ℝ} {cc cd : Fin m}

open SevenRowGroups (Fol)

/-- **One event keeps the followers placed for the same `Ξ`**, in every state of `SevenSpanMid.Jv` that is not calm. -/
theorem Placed.step (hN : Placed e col cc cd Ξ x) (hT : Fours e col cc cd) (hfo : ∀ f, Fol e f ↔ f ≠ l) (C : Ctx col x y e l)
    (hc' : ∀ j, FCol n (e j) (x' j).1) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hJ : Jv col x y l L) (hq : ¬ ∃ V, Calm V x y)
    (hE : Event col x y x' y') : Placed e col cc cd Ξ x' := by
  rcases ev_cases hE with ⟨-, hm⟩ | ⟨-, -, rfl, -⟩
  swap
  · exact hN
  have hn := C.hn
  have hc := C.hc
  rcases hJ with h | ⟨i, k, M, h⟩ | ⟨M, h⟩ | ⟨i, k, M, h⟩ | ⟨s, -, -, ⟨V, -, h⟩ | h | ⟨a, X, k, P, h⟩⟩
  · exact hN.congr fun f hf => by rw [hm.fix (h.idle f ((hfo f).1 hf))]
  · obtain rfl := hN.pat_fix hn hc hfo hT h.pat
    exact Placed.of_pat hn hc' hfo hT (h.pat.congr fun j hj => hm.fix (h.idle j hj.1 hj.2))
  · obtain rfl := hN.pat_fix (i := l) hn hc hfo hT (h.fl.pat.mono fun j hj => hj.1)
    exact Placed.of_pat (i := l) hn hc' hfo hT ((h.fl.mv hm hab).pat.mono fun j hj => hj.1)
  · obtain rfl := hN.pat_fix hn hc hfo hT h.fl.pat
    exact Placed.of_pat hn hc' hfo hT (h.fl.mv hm fun j hj => hab j hj.1).pat
  · exact absurd ⟨V, h⟩ hq
  · exact hN.congr fun f hf => by
      have := h.1 f ((hfo f).1 hf)
      rw [hm.fix (this.2.trans this.1.symm)]
  · have gd : ∀ f, Fol e f → f ≠ a → Gd col x X f := fun f hf hfa => by
      obtain ⟨⟨h1, -⟩, h2⟩ := h.rest f ((hfo f).1 hf) hfa
      unfold Gd; rw [h1]; exact h2
    obtain rfl := hN.fix_gd hT (U := {a}) (by simp) fun f hf hfU => gd f hf (by simpa using hfU)
    refine Placed.of_gd hT (a := a) fun f hf hfa => ?_
    obtain ⟨⟨h1, h2⟩, -⟩ := h.rest f ((hfo f).1 hf) hfa
    unfold Gd
    rw [hm.fix (h2.trans h1.symm)]; exact gd f hf hfa

end step

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c H Ξ : ℝ} {l : Fin w.1.n} {T t : ℕ}
  {e : Fin w.1.n ≃ Fin w.1.n}

open SevenRowGroups (Fol Rich)
open SevenRowsNear (Reads OnRows)

namespace Odds

variable (D : Odds r α c l)
include D

/-- **The state of an open run for odd `n`**, wherever the leader starts. -/
theorem state (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t ≤ T) :
    ∃ L, Jv w.1.col (plc r α c t) (tgt r α c t) l L := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => (plc r α c 0 j).2) ⟨l, Finset.mem_univ _⟩
  have hL : ∀ j, (plc r α c 0 j₀).2 ≤ (plc r α c 0 j).2 := fun j => hj₀ j (Finset.mem_univ _)
  obtain ⟨hF, hg⟩ := SevenFirstTargets.start_framed D.adm D.n5 D.frame
  have hq := fun s (hs : s < t) => (D.open_ctx S hO (show s ≤ T by omega)).1
  by_cases h0 : (plc r α c 0 l).1 = 0
  · exact ⟨_, (SevenSpanMid.jv_run D.pos D.adm D.n5 D.odd D.two hF hg D.lead h0 hL t hq).2⟩
  · obtain ⟨-, h1, h2⟩ := SevenSpanOdd.inv_run D.pos D.adm D.n5 D.odd D.two hF hg D.lead h0 hL t hq
    refine ⟨(plc r α c 0 j₀).2 + 1 / 4, .inr (.inr (.inr (.inr ⟨plc r α c 0, h1, fun j _ => ?_, ?_⟩)))⟩
    · rw [add_sub_cancel_right]; exact hL j
    · rw [add_sub_cancel_right]; exact h2

/-- **The followers stay placed for the `Ξ` of the start**, as long as the start is open. -/
theorem placed_run (S : SevenQuiet.Solo r α c e l) (hR : Rich e w.1.col) (h0 : OnRows e w.1.col Ξ (plc r α c 0))
    (hO : ∀ u ≤ T, ¬ Over r α c u) : ∃ cc cd, Fours e w.1.col cc cd ∧ ∀ t ≤ T, Placed e w.1.col cc cd Ξ (plc r α c t) := by
  have hb0 : Base w.1.n 0 := (base_odd D.odd).2 rfl
  obtain ⟨cc, cd, hT, h1, h2⟩ := fours_of_rich hb0 hR
  have hfo : ∀ f, Fol e f ↔ f ≠ l := fun f =>
    (SevenRowGroups.fol_iff D.n5 (S.cells 0)).trans (foll_iff D.odd D.n5 (S.cells 0) (S.lead 0))
  refine ⟨cc, cd, hT, fun t => ?_⟩
  induction t with
  | zero => exact fun _ => Placed.of_rows hb0 hT.ne h1 h2 h0
  | succ t ih =>
    intro ht
    obtain ⟨L, hJ⟩ := D.state S hO (show t ≤ T by omega)
    exact (ih (by omega)).step hT hfo (D.open_ctx S hO (show t ≤ T by omega)).2 (S.cells (t + 1))
      (fun j hj => S.column (t + 1) ((foll_iff D.odd D.n5 (S.cells t) (S.lead t)).2 hj)) hJ
      (fun ⟨V, h⟩ => hO t (by omega) (D.over_of_calm h)) (SevenSpan.run_units D.adm D.n5 D.two (D.framed t))

/-- **`Reads` along every open run**, item (3): odd `n`, a `Rich` team, an idle `OnRows` start in a frame, wherever the leader
starts. -/
theorem reads_run (S : SevenQuiet.Solo r α c e l) (hR : Rich e w.1.col) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t ≤ T) : Reads e w.1.col Ξ (placesAt r α c t) := by
  obtain ⟨cc, cd, hT, h⟩ := D.placed_run S hR h0 hO
  exact (h t ht).reads D.odd D.n5 (S.cells t) hT

end Odds

/-! ## From the start to the goal -/

/-- **The start of the world lets no pattern show**: it is a frame, and its leader is beside the middle column, or no level has all
followers but one near their rows. -/
def FreeStart (w : ColouredWorld) : Prop := ∃ α c l, IsFrame w.n α c (Finset.univ.image w.start) ∧
  Leads (shape w.n α c w.start) 0 l ∧ Free w.col (shape w.n α c w.start) l

theorem free_odds (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hl : Leads (shape w.1.n α c w.1.start) 0 l) : Odds r α c l :=
  ⟨hδ, hr, hn, ho, h2, hF, by unfold plc; rw [start_at hr]; exact hl⟩

/-- **The first class of odd teams that separates**, item (4) and more: two colours, odd `n ≥ 5`, a start in a frame that lets no
pattern show.  Neither `Rich` nor `OnRows` is asked. -/
theorem separates : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    FreeStart w.1 → (modelAt δ).Solves program w ∧
      ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨C₁, hc⟩ := SevenEvenClimb.overClean
  obtain ⟨C₂, hg⟩ := cleanServes
  refine ⟨267 + (27 * C₁ + C₂), fun δ hδ w hn ho h2 ⟨α, c, l, hF, hl, hfree⟩ => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((267 + (27 * C₁ + C₂)) * epochs δ w.1) := by
    intro r hr T hE
    rw [add_mul, add_mul] at hE
    obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
    obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
    have D : Odds r α c l := free_odds hδ hr hn ho h2 hF hl
    have hsz : SevenStartEnds.size δ w.1 ≤ epochs δ w.1 := by
      unfold SevenStartEnds.size epochs
      exact Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨u, hu, hO⟩ := D.over_of_free (by unfold plc; rw [start_at hr]; exact hfree)
      (epochs_fewer e₁ (Nat.mul_le_mul_left _ hsz))
    have hκ := two_colours_le w
    have hH := height_nonneg w
    have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at hr]; exact hF
    have hα := spacing δ hδ w r hr hn h2 α c 0 (fun s hs => absurd hs (Nat.not_lt_zero _)) hF₀
    have hα0 : 0 < α := hF.1
    have hb := spacing_budget (κ := (palette w.1.col).card) hα0 hn hκ hα
    have hκα := mul_nonneg (Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _) hα0.le
    have clean : ∃ v ≤ T₂, Clean α c (r.posAt v) (aimAt r v) w.1.col := by
      have l₂ := epochs_le e₂
      by_cases hcl : ∃ v ≤ u, Clean α c (r.posAt v) (aimAt r v) w.1.col
      · obtain ⟨v, hv, h⟩ := hcl
        exact ⟨v, by omega, h⟩
      have hB := height_bounds w
      have ha : ∀ v ≤ u, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r v i 1 ∧
          aimAt r v i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α := fun v hv =>
        SevenQuietOdd.spanOdd δ hδ w hn ho h2 r hr α c hF _ _ hB v fun s hs h => hcl ⟨s, by omega, h⟩
      have hpos := band hδ hr (A := (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α)
        (B := (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
        (fun i => ⟨by nlinarith [(hB i).1], by nlinarith [(hB i).2]⟩) u fun s hs => ha s hs.le
      obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (D.framed u) hO (ha u le_rfl) hpos (by
        have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
        nlinarith) (epochs_earlier hu e₂)
      exact ⟨v, hv, h⟩
    obtain ⟨v, hv, h⟩ := clean
    exact hg δ hδ w hn h2 r hr α c v h hα T (epochs_earlier hv e₃)
  exact ⟨solves_of_time key, key⟩

/-- **What is left for odd starts in a frame**, STATED ONLY, OPEN: the leader starts exactly on the middle column, and all followers but
one are near their rows for one level. -/
def PatternOver : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ l, Leads (plc r α c 0) 0 l → ¬ Free w.1.col (plc r α c 0) l →
  ∀ T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-- **All odd starts in a frame from the rest**, the only hypothesis. -/
theorem over_of_pattern (h : PatternOver) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
    ∀ T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) 0 T → ∃ u ≤ T, Over r α c u := by
  obtain ⟨C, h⟩ := h
  refine ⟨267 + C, fun δ hδ w hn ho h2 r hr α c hF T hE => ?_⟩
  obtain ⟨-, e, he⟩ := (SevenFirstTargets.start_framed hr hn hF).1
  obtain ⟨l, hl⟩ := SevenLateLooks.leader_at (x := plc r α c 0) hn (fun j => (he j).1) ((base_odd ho).2 rfl)
  have D : Odds r α c l := ⟨hδ, hr, hn, ho, h2, hF, hl⟩
  by_cases hs : Free w.1.col (plc r α c 0) l
  · exact D.over_of_free hs (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))
  · exact h δ hδ w hn ho h2 r hr α c hF l hl hs T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega)))

end runs

/-! ## The class is not empty -/

section nine

open SevenRowGroups (colOf Fol Far Rich Ex)
open SevenRowsNear (OnRows)

/-- The colours of the nine robots, from left to right. -/
def hue : Fin 9 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1, 1]

/-- The abscissae: robot `4`, the leader, stands `1/10` beside the middle column. -/
def spotAt (i : Fin 9) : ℝ := ((i : ℕ) : ℝ) - 4 + if i = 4 then 1 / 10 else 0

/-- Nine robots on one line, two colours. -/
def nine : ColouredWorld := ⟨9, 2, hue, fun i => !₂[spotAt i, 0]⟩

theorem odd_nine : Odd 9 := by decide

theorem half_nine : half 9 = 4 := by unfold half; norm_num

theorem nine_shape : shape 9 1 0 (fun i => !₂[spotAt i, 0]) = fun i => (spotAt i, 0) := by
  funext i
  unfold shape spot
  rw [fold_odd odd_nine]
  refine Prod.ext ?_ ?_ <;> simp

theorem nine_cells (i : Fin 9) : FCol 9 i (spotAt i) := by
  unfold FCol spotAt
  rw [half_nine, base_odd odd_nine]
  by_cases h : i = 4
  · subst h
    refine .inl ⟨by norm_num, ?_⟩
    unfold Wide; norm_num [abs_of_pos]
  · refine .inr ⟨fun h' => h (Fin.ext ?_), by simp [h]⟩
    have : ((i : ℕ) : ℝ) = (4 : ℕ) := by push_cast; linarith
    exact_mod_cast this

theorem nine_ok : nine.WellFormed := by
  refine ⟨by show 0 < 9; norm_num, fun i j h => ?_, ?_⟩
  · have e : spotAt i = spotAt j := by
      have h0 : (!₂[spotAt i, 0] : P) = !₂[spotAt j, 0] := h
      simpa using congrArg (fun p : P => p 0) h0
    exact Fin.ext ((nine_cells i).index (by norm_num) (e ▸ nine_cells j))
  · show ∀ i : Fin 9, ∃ j, j ≠ i ∧ hue j = hue i
    decide

theorem nine_col (i : Fin 9) : colOf (Equiv.refl (Fin 9)) i = ((i : ℕ) : ℝ) - 4 := by unfold colOf; rw [half_nine]; rfl

theorem nine_fol {i : Fin 9} (hi : i ≠ 4) : Fol (Equiv.refl (Fin 9)) i := fun h => hi (Fin.ext (by
  rw [nine_col, base_odd odd_nine] at h
  have : ((i : ℕ) : ℝ) = (4 : ℕ) := by push_cast; linarith
  exact_mod_cast this))

theorem nine_far {i g : Fin 9} (hi : i ≠ 4) (hg : g ≠ 4) (hc : hue g = hue i) (hlt : |((g : ℕ) : ℝ) - 4| < |((i : ℕ) : ℝ) - 4|) :
    Ex (Equiv.refl (Fin 9)) hue 0 i :=
  ⟨⟨nine_fol hi, fun b hb => ⟨g, nine_fol hg, hc, by rw [(base_odd odd_nine).1 hb, nine_col, nine_col, sub_zero, sub_zero]; exact hlt⟩⟩,
    own_mid _⟩

theorem nine_three {a b c : Fin 9} {k : Fin 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ i, i = a ∨ i = b ∨ i = c → Ex (Equiv.refl (Fin 9)) hue 0 i ∧ hue i = k) :
    3 ≤ (Finset.univ.filter fun f => Ex (Equiv.refl (Fin 9)) hue 0 f ∧ hue f = k).card := by
  rw [← Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h i ?_⟩
  simpa using hi

theorem nine_rich : Rich (Equiv.refl (Fin 9)) hue := by
  intro b hb
  obtain rfl := (base_odd odd_nine).1 hb
  refine ⟨0, 1, by decide, nine_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) ?_,
    nine_three (a := 6) (b := 7) (c := 8) (by decide) (by decide) (by decide) ?_⟩
  · rintro i (rfl | rfl | rfl) <;> refine ⟨nine_far (g := 3) (by decide) (by decide) (by decide) ?_, by decide⟩ <;>
      norm_num [abs_of_neg]
  · rintro i (rfl | rfl | rfl) <;> refine ⟨nine_far (g := 5) (by decide) (by decide) (by decide) ?_, by decide⟩ <;>
      norm_num [abs_of_pos]

/-- **The class of `separates` contains a `Rich` team with an `OnRows` start**: this world, with `Ξ = 0`. -/
theorem nine_free : FreeStart nine ∧ Rich (Equiv.refl (Fin 9)) nine.col ∧
    OnRows (Equiv.refl (Fin 9)) nine.col 0 (shape nine.n 1 0 nine.start) := by
  have hs : shape nine.n 1 0 nine.start = fun i => (spotAt i, 0) := nine_shape
  have h4 : spotAt 4 = 1 / 10 := by unfold spotAt; norm_num
  refine ⟨⟨1, 0, (4 : Fin 9), ⟨one_pos, fun i hi => ⟨nine.start ⟨i, hi⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩, ?_, ?_⟩,
    nine_rich, ?_⟩
  · have := nine_cells ⟨i, hi⟩
    have e : (shape nine.n 1 0 nine.start ⟨i, hi⟩).1 = spotAt ⟨i, hi⟩ := by rw [hs]; rfl
    rw [← e] at this
    exact this
  · rw [hs]
    refine ⟨(base_odd odd_nine).2 rfl, ?_⟩
    show Wide (spotAt 4) 0
    rw [h4]; unfold Wide; norm_num [abs_of_pos]
  · rw [hs]
    refine .inl ?_
    show spotAt 4 ≠ 0
    rw [h4]; norm_num
  · rw [hs]
    refine ⟨fun _ _ => ⟨(0 : Fin 9), fun f _ _ _ => .inl rfl⟩, fun f _ => ?_⟩
    have : (0 : ℝ) ≤ (palette nine.col).card := Nat.cast_nonneg _
    constructor <;> simp only <;> linarith

/-- For odd `n` the distance to the base does not tell the follower: `SevenRowGroups.dist_inj` needs its parity hypothesis. -/
theorem nine_mirror : (3 : Fin 9) ≠ 5 ∧ |colOf (Equiv.refl (Fin 9)) 3 - 0| = |colOf (Equiv.refl (Fin 9)) 5 - 0| := by
  refine ⟨by decide, ?_⟩
  rw [nine_col, nine_col]
  norm_num [abs_of_neg, abs_of_pos]

end nine

end SevenOdd

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
