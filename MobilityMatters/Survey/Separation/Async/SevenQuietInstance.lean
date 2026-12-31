module

public import MobilityMatters.Survey.Separation.Async.SevenPendingQuiet
public import MobilityMatters.Survey.Separation.Async.SevenIdleLoss
public import MobilityMatters.Survey.Separation.Async.SevenLowWide

@[expose] public section

/-!
# Seventh revision for `separation/async`: a run with a last view of a robot that is not at home (`n = 7`)

Hub task 7334, continues tasks 7324 (`Async/SevenRestingView.lean`) and 7330 (`Async/SevenPendingQuiet.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.
**The program is our own revised program**, the seventh revision (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  No survey row is booked.

`SevenRestingView.resting_view_ends` and `SevenPendingQuiet.pending_quiet_ends` have hypotheses of which nobody had shown that they can hold
together (an earlier theorem of this kind, `SevenPendingView.pending_view_ends`, is vacuous).  **Here they hold together**, in one admitted run from
idle robots: `n = 7`, three colours, spacing `1`, least move `0 < δ <= 1/100`.  So both theorems say something about runs, the second one also in
its case of a target sideways.

| source | Lean | status |
|---|---|---|
| ours, on p. 188, final phase: a follower on the row of any colour has a last view, if the leader is on `(0, Ξ)` and all others are on their rows | `SevenQuietInstance.last_foll` | PROVED for odd `n ≥ 5`, for every state in cells |
| ours: the leader has no last view if one follower is right and another one is a row too low | `SevenQuietInstance.no_last_lead` | PROVED (same) |
| ours: the call for a wrong rank, with any old target left | `SevenQuietInstance.wrong_call` | PROVED under the hypotheses of `SevenQuarterOther.hush_call`; there the target is `1/4` below the right row |
| ours: chains of grid events are stretches of event runs, for every colouring of the seven robots | `SevenQuietInstance.chain_ext` | PROVED (three colours, each one twice, robots `0` and `1` of different colours, `0 < δ`, in the frame at some earlier time) |
| ours: an event run from the idle start reaches a dropped row with old targets at `Z` | `SevenQuietInstance.reach_dropped` | PROVED (same colourings, `-1/10 ≤ Z ≤ -1/100`, `0 < δ ≤ 1/100`) |
| ours: `Framed`, `Dropped`, `FarCall` at `a < t`, `Quiet` up to `t' > t`, a last view at `t` and at `t'` of a follower not at home; the leader rests at `t` and has a target sideways at `t'` | `SevenQuietInstance.quiet_instance`, with `ended_views` | PROVED (`n = 7`, ranks `3, 2, 1, 1, 1, 2, 3`, `0 < δ ≤ 1/100`) |
| ours: both theorems apply to this run | `SevenQuietInstance.quiet_ends` | PROVED (same) |
| ours: after a dropped row the leader leads at all times | `SevenQuietInstance.leads_on` | PROVED for odd `n ≥ 7` under `Framed`, `Dropped` |
| ours: if the resting leader looks at such a view, its next target is sideways and the start ends within `2 + 2 N` epochs from then | `SevenQuietInstance.sideways_ends` | PROVED for odd `n ≥ 7` under the hypotheses of `resting_then_pending`: `Framed`, `Dropped`, `FarCall`, `Quiet`, the last view, a resting leader, a viewer not at home, a look of the leader at `t` |
| ours: an instance for other sizes, for two colours, or with the viewer at distance at least 3 | none | NOT STATED, open |

## The run

The columns are `-3, ..., 3`, `τ = π / 21`, `Z = (sin τ - sin 3τ) / 3` (`deep`, about `-0.095`).  All robots are idle on the row `0`, the leader (robot
`3`) at `3/5`; the places are in no frame.

* Rule C sends the leader to `(0, 0)`, and it is stopped at `cos 3τ / 3`.  While it passes `2/5` all followers but robot `4` look: rule W, destination
  `-1/10`, stopped at `Z`.  When the leader stops the row is `Dropped`: time `s`.
* The leader goes down to the signal point of robot `4` for rank `3`.  Robot `4` has rank `1`; it obeys, gets the target `-7/2`, and pauses on its
  right row under `Z`.
* Two followers come to `Z`, the leader goes out to the signal point of robot `4` for its right rank under `Z`, the others come to `Z`.  Then the leader
  serves all others.  The followers in columns `-3` and `3` are called on the way: `FarCall`.
* Now all are on their rows, the leader rests on `(0, Z)`, and robot `4` still has its old target.  It goes on by `1`, to the row of rank `2`: time
  `t`.  If it takes the colour of rank `2` for its own, it sees a final phase in which all are right.
* The leader looks.  Robot `4` spoils its view, so it breaks and goes to `(1/2, Z)`: time `t'`.

**Why another colouring** than in `SevenIdleLoss` (ranks `1, 3, 2, 1, 2, 3, 1`): there a nearest follower has rank `2`, and the only wrong call this chain
gives is for rank `3` under `0`, whose row is above the row of rank `3` under `Z`; so the robot cannot reach a row that is not its own.  The world of that
file has its colouring built in, so the steps from grid events to event runs are proved here again, with the same proofs, for every colouring
with three colours; the lemmas on single events and on gluing are used from there.

## The search that came first

One directed run, posted before the proof: literal rules, integer vectors over a basis of a cyclotomic field, no tolerance, less than one CPU-second.
**The start is idle**, nothing is planted; rule C is computed too.  Every hypothesis was checked at its time, and all hold.  It differs from the
chain of task 7324 by one small step less.  It says nothing about other runs.  Control: the homecoming of task 7160 (`n = 6`, idle starts) was found 19617
times in 20 seconds by the program of task 7311, not by this one, which is for odd `n`.  The proofs do not use the search.

## What is left (a flat list)

1. An instance with the viewer at distance at least 3, above its row, the other case of `resting_view_ends`.
2. Instances for other sizes, for two colours, and for starts that are not level.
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

namespace SevenQuietInstance

open Settle (Cells lead_one)
open SevenOver (WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (sight_ex cells_move obeys_any)
open SevenColumnHeight (row_le FarCall FixedAt)
open SevenHeightFinal (LastView home_of facts_of)
open SevenFollowerView (AtHome)
open SevenLossRun (Act leads_of tau seat pos_l pos_a pos_in pos_out upd_l upd_a upd_o pos_skip cells_pos numbers half_seven seat_far seat_four
  tau_bds move_full look_full toward_down no_wait goes_down goes_wide split_unsound sig_one)
open SevenQuarterOther (Hush hush_move hush_look hush_all hush_pos hush_serves off_axis)
open SevenIdleLoss (look_act move_act level level_lead level_foll level_cells passing join join_state join_adv join_succ ev_look ev_compute
  ev_nothing ev_progress ev_arrive rest join_fair plane first first_lead first_foll first_lt first_lt_iff first_inj first_no_frame first_left
  first_right St halt halt_ok place vis stop_toward Fr)

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g a : Fin n} {col : Fin n → Fin m} {Ξ q : ℝ}

/-! ## A last view of a follower on a wrong row -/

/-- **A follower `i` has a last view on the row of any colour `c`** if the leader is on `(0, Ξ)` and all other followers are on their rows: with
`c` for its own colour it sees a final phase in which all are right. -/
theorem last_foll (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hx : x l = (0, Ξ)) (hil : i ≠ l) {c : Fin m}
    (hcK : c ∈ palette col) (hi : (x i).2 = row Ξ (rk (palette col) c)) (hr : ∀ f, f ≠ l → f ≠ i → (x f).2 = rowOf col Ξ f) :
    LastView col x i := by
  have x0 : (x l).1 = 0 := by rw [hx]
  have hb : Base n 0 := (base_odd ho).2 rfl
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have fol : ∀ {j}, Foll n (x j).1 → j ≠ l := fun {j} hf e' => hf 0 hb (by rw [e', x0]; unfold Near; norm_num)
  obtain ⟨Q, hQ⟩ := sight_ex x col i (x i).2
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one hn hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  have right : ∀ p ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n p.1.1 → Inner n p.1.1 ∧ Right (palette col) (Ξ - (x i).2) p := fun p hp hf => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · refine ⟨inn i hil, ?_⟩
      show (0 : ℝ) = Ξ - (x i).2 - ((rk (palette col) c : ℕ) + 1 / 2)
      have : (x i).2 = Ξ - ((rk (palette col) c : ℕ) + 1 / 2) := hi
      linarith
    · obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
      have hjl : j ≠ l := fol hf
      refine ⟨inn j hjl, ?_⟩
      show (x j).2 - (x i).2 = Ξ - (x i).2 - ((rk (palette col) (col j) : ℕ) + 1 / 2)
      have : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := hr j hjl hj
      linarith
  have lead : ∀ p ∈ insert (((x i).1, (0 : ℝ)), c) Q, Wide p.1.1 0 → p.1 = (0, Ξ - (x i).2) := fun p hp hw => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact absurd hw (inn i hil 0 hb)
    · obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
      have : j = l := lead_one hn hc (show Leads x 0 j from ⟨hb, hw⟩) hl
      rw [this]; show ((x l).1, (x l).2 - (x i).2) = _
      rw [hx]
  refine ⟨home_of ho hn hc hl x0, .inr ⟨inn i hil, Q, hQ, ⟨c, hcK, fun _ => c, fun _ => hcK, fun b hb' p hp hw => ?_, Ξ - (x i).2,
    .inr ⟨fun p hp hf => ?_, fun b hb' p hp hw => .inr (.inl ?_)⟩⟩, c, hcK, Ξ - (x i).2, ?_⟩⟩
  · obtain rfl := (base_odd ho).1 hb'
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    have := lead p hp' hw
    show Near p.1.1 0 ∧ ¬ Outside 0 p.1.1
    rw [this]; unfold Near Outside; norm_num
  · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := right p hp' hf
    have h0 : off (palette col) (Ξ - (x i).2) (p.1, if Inner n p.1.1 then p.2 else c) = 0 := by
      rw [ite_eq_left h1]; exact sub_eq_zero.2 h2
    exact ⟨by rw [h0, abs_zero]; norm_num, fun h => absurd h0 h⟩
  · obtain rfl := (base_odd ho).1 hb'
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    exact lead p hp' hw
  · rw [hT]
    exact SevenLowWide.reading_right ⟨_, Finset.mem_insert_self _ _, foll_of (inn i hil)⟩ fun p hp hf => (right p hp hf).2

/-- **The leader has no last view** if one follower is on its row under `Ξ` and another one is a whole row below its own. -/
theorem no_last_lead (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hf : f ≠ l) (hg : g ≠ l) (ef : (x f).2 = rowOf col Ξ f)
    (eg : (x g).2 = rowOf col Ξ g - 1) : ¬ LastView col x l := by
  rintro ⟨-, ⟨-, v, S, Ξ', hV, hF⟩ | ⟨hi, -⟩⟩
  · have key : ∀ j, j ≠ l → |(x j).2 - v - row Ξ' (rk (palette col) (col j))| ≤ 1 / 4 := fun j hj => by
      have hin := (inner_ne ho hn hc hl).2 hj
      obtain ⟨c, h1, h2⟩ := hV.all j
      rw [← h2 hin hj]
      exact (hF.1 _ h1 (foll_of hin)).1
    have a1 := abs_le.1 (key f hf)
    have a2 := abs_le.1 (key g hg)
    unfold rowOf row at ef eg
    unfold row at a1 a2
    rw [ef] at a1
    rw [eg] at a2
    linarith [a1.2, a2.1, a1.1, a2.2]
  · exact hi 0 hl.1 hl.2

/-! ## The wrong call, with a far target -/

variable {u : Fin n → ℝ} {Z : ℝ}

/-- **The wrong call with any target**, `SevenQuarterOther.hush_call` with a free stop `w` of the called robot `a` between the row of the
wrong rank `r` under `0` and its right row under `Z` (there `w` is `1/4` below the right row).  The robot is moved to its right row and keeps the
old target `w`. -/
theorem wrong_call (ho : Odd n) (hn : 5 ≤ n) (hal : a ≠ l) {s d₁ d d₁' d' : ℝ} {r : ℕ} {w : ℝ} (hs : s = 1 ∨ s = -1) (a0 : 0 < d₁') (a1 : d₁' < d₁)
    (a2 : d₁ < 1 / 3) (b0 : 0 < d) (b1 : d < d') (b2 : d' < 1 / 3) (hZ : Z = d - d') (hZ1 : -(1 / 10) ≤ Z)
    (hsig : sig n (palette col).card 0 0 (u a) r = (s * d₁', 0 - d')) (hkr : rk (palette col) (col a) < r) (hr : r ≤ (palette col).card)
    (hc : Cells (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) e) (hnear : ∀ g, g ≠ l → g ≠ a → |u a| ≤ |u g|)
    (hot : ∃ g, g ≠ l ∧ g ≠ a ∧ rk (palette col) (col g) ≠ r) {f f' g g' : Fin n} (hf : f ≠ l ∧ f ≠ a) (hf' : f' ≠ l ∧ f' ≠ a)
    (hg : g ≠ l ∧ g ≠ a) (hg' : g' ≠ l ∧ g' ≠ a) (hff : f ≠ f') (hgg : g ≠ g') (hgf : (g ≠ f ∧ g ≠ f') ∧ g' ≠ f ∧ g' ≠ f')
    (hw : row 0 r ≤ w ∧ w < rowOf col Z a) (hq : 0 ≤ q ∧ q ≤ d' ∧ q ≤ d₁ - d₁' ∧ q ≤ 1) :
    Relation.ReflTransGen (Hush col q l) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁, -d') (u a, rowOf col Z a) Finset.univ, SevenLossRun.pos u l a Z (s * d₁, -d') (u a, w) Finset.univ) := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  obtain ⟨v1, v2⟩ := hw
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sabs : ∀ z : ℝ, 0 ≤ z → |s * z| = z := fun z hz => by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hz]
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have w1 : |s * d₁'| < 2 / 5 := by rw [sabs _ a0.le]; linarith
  have w2 : |s * d₁| < 2 / 5 := by rw [sabs _ (by linarith)]; linarith
  have w0 : s * d₁' ≠ 0 := mul_ne_zero s0 a0.ne'
  have hl : Leads (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; linarith)
  have hcc : ∀ (L A : ℝ × ℝ) (T : Finset (Fin n)), |L.1| ≤ 1 / 2 → A.1 = u a → Cells (SevenLossRun.pos u l a Z L A T) e := fun L A T h1 h2 =>
    cells_pos hn hal hc hl h1 h2 T
  have hK : (1 : ℝ) ≤ (rk (palette col) (col a) : ℕ) := by exact_mod_cast rk_pos (mem_palette col a)
  have eR : rowOf col Z a = Z - ((rk (palette col) (col a) : ℕ) + 1 / 2) := rfl
  have card0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  set R := rowOf col Z a with hRdef
  -- 1, 2: the leader goes down
  have E1 : Act col q (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) := by
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) col l (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2
    have lev : ∀ j, j ≠ l → (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ j).2 = (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅ l).2 := fun j hj => by
      rw [pos_l]
      by_cases hja : j = a
      · rw [hja, pos_a hal]
      · rw [pos_out hj hja (Finset.notMem_empty _)]
    have h := goes_down (σ := 1) ho hn hc hl (by rw [pos_l]; exact w1) (by rw [pos_l]; exact w0) hf.1 hf'.1 hff lev hQ
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) Finset.univ) l (s * d₁', -d') Q _
      (by rw [pos_l, pos_l]) hQ h (by
        rw [pos_l]
        have := toward_down (p := (s * d₁', (0 : ℝ))) (D := 0 - 2 * ((palette col).card : ℝ) - 2) (w := -d') (by linarith) (by linarith) (by linarith) q0
          (by linarith)
        rwa [show ((s * d₁', (0 : ℝ)).1, (s * d₁', (0 : ℝ)).2 + -d') = (s * d₁', -d') from by rw [zero_add]] at this)
    rwa [upd_l] at this
  have E2 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', 0) (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) l pos_l
  rw [upd_l] at E2
  -- 3, 4: the wrong call
  have E3 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, 0) ∅ (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) col a (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅ a).2
    have h := obeys_any (σ := 1) (Ξ := 0) (k := r) ho hn hc2 hl2 hal ⟨by omega, hr⟩ (by rw [pos_l, pos_a hal, hsig, zero_sub])
      (by rw [pos_a hal]; unfold row; constructor <;> linarith)
      (fun j hj hja => .inr (by
        rw [pos_out hj hja (Finset.notMem_empty _), pos_a hal]
        exact ⟨rfl, not_lt.2 (hnear j hj hja)⟩)) hot hQ
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) Finset.univ) a (u a, w) Q _
      (by rw [pos_a hal, pos_a hal]) hQ h (by
        rw [pos_a hal]
        have := toward_down (p := (u a, (0 : ℝ))) (D := row 0 r - 0) (w := w) (by linarith) (by linarith)
          (by linarith) q0 (by linarith)
        rwa [show ((u a, (0 : ℝ)).1, (u a, (0 : ℝ)).2 + (w)) = (u a, w) from by rw [zero_add]] at this)
    rwa [upd_a hal] at this
  have E4 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) ∅, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ) := by
    have hD : w < 0 := by linarith
    have := Act.move (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, 0) ∅) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ) a
      (R / (w)) (div_nonneg_of_nonpos (by linarith) hD.le) ((div_le_one_of_neg hD).2 (by linarith))
    have e1 : partWay (u a, (0 : ℝ)) (u a, w) (R / (w)) = (u a, R) := by
      have := div_mul_cancel₀ R hD.ne
      unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination this
    rwa [pos_a hal, pos_a hal, e1, upd_a hal] at this
  -- 5: two old moves end; 6: the leader breaks outwards
  have M1 := hush_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁', -d'))
    (A' := (u a, w)) w1 ∅ {f, f'}
  rw [Finset.empty_union] at M1
  have E6 : Act col q (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ)
      (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}, SevenLossRun.pos u l a Z (s * d₁, -d') (u a, w) Finset.univ) := by
    have hc2 := hcc (s * d₁', -d') (u a, R) {f, f'} (by show |s * d₁'| ≤ _; linarith) rfl
    have hl2 : Leads (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) 0 l := leads_of ho (by rw [pos_l]; show |s * d₁'| ≤ _; linarith)
    obtain ⟨Q, hQ⟩ := sight_ex (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) col l (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).2
    have n1 : g ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.1.1 hgf.1.2
    have n2 : g' ∉ ({f, f'} : Finset (Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim hgf.2.1 hgf.2.2
    have m1 : f ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_self _ _
    have m2 : f' ∈ ({f, f'} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have l0 : (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'} l).1 ≠ 0 := by rw [pos_l]; exact w0
    have h := goes_wide (σ := 1) ho hn hc2 hl2 (by rw [pos_l]; exact w1) l0 hal
      (by rw [pos_l, pos_a hal]; show R + 3 / 4 < -d'; linarith)
      (by
        rintro ⟨H, h1, -⟩
        have e1 := h1 f ((inner_ne ho hn hc2 hl2).2 hf.1)
        have e2 := h1 g ((inner_ne ho hn hc2 hl2).2 hg.1)
        rw [pos_in hf.1 hf.2 m1] at e1
        rw [pos_out hg.1 hg.2 n1] at e2
        have e1 : Z = H := e1
        have e2 : (0 : ℝ) = H := e2
        linarith)
      (fun S hV => split_unsound ho hn hc2 hl2 l0 hf.1 hf'.1 hff hg.1 hg'.1 hgg (H := Z) (H' := 0) (by rw [pos_in hf.1 hf.2 m1])
        (by rw [pos_in hf'.1 hf'.2 m2]) (by rw [pos_out hg.1 hg.2 n1]) (by rw [pos_out hg'.1 hg'.2 n2])
        (by rw [pos_l]; show -d' ≤ Z; linarith) (by rw [pos_l]; show -d' ≤ 0; linarith) (by linarith) hV) hQ
    have sg : Real.sign (s * d₁') = s := by
      rcases hs with rfl | rfl
      · rw [one_mul]; exact Real.sign_of_pos a0
      · exact Real.sign_of_neg (by linarith)
    rw [pos_l] at hQ h
    have den : 0 < 1 / 2 - d₁' := by linarith
    have := Act.look (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) {f, f'}) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, w) Finset.univ) l (s * d₁, -d') Q _
      (by rw [pos_l, pos_l]) (by rw [pos_l]; exact hQ) (by rw [pos_l]; exact h) (by
        rw [pos_l]
        refine ⟨(d₁ - d₁') / (1 / 2 - d₁'), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
        · have := div_mul_cancel₀ (d₁ - d₁') den.ne'
          show _ = partWay (s * d₁', -d') (Real.sign (s * d₁') / 2, 0 + -d') _
          rw [sg]; unfold partWay
          refine Prod.ext ?_ (by simp)
          simp only
          linear_combination (-s) * this
        · unfold Six.Service.sqDist; simp only
          have : (s * d₁' - s * d₁) ^ 2 = (d₁ - d₁') ^ 2 := by linear_combination (d₁ - d₁') ^ 2 * s2
          nlinarith)
    rwa [upd_l] at this
  -- 7: the other old moves end; 8: the leader comes to the signal point
  have M2 := hush_all (col := col) (q := q) (u := u) (l := l) (a := a) (Z := Z) (L := (s * d₁', -d')) (A := (u a, R)) (L' := (s * d₁, -d'))
    (A' := (u a, w)) w1 {f, f'} Finset.univ
  rw [Finset.union_eq_right.2 (Finset.subset_univ _)] at M2
  have E8 := move_full (col := col) (q := q) (SevenLossRun.pos u l a Z (s * d₁', -d') (u a, R) Finset.univ) (SevenLossRun.pos u l a Z (s * d₁, -d') (u a, w) Finset.univ) l pos_l
  rw [upd_l] at E8
  exact (hush_pos ho E1 w1 w1 w0).trans ((hush_pos ho E2 w1 w1 w0).trans ((hush_pos ho E3 w1 w1 w0).trans ((hush_pos ho E4 w1 w1 w0).trans
    (M1.trans ((hush_pos ho E6 w1 w1 w0).trans (M2.trans (hush_pos ho E8 w1 w2 w0)))))))

end grid

/-! ## Event runs of seven robots with any colouring

`SevenIdleLoss` has these statements for one colouring, `SevenHeightLoss.hue`, built into its world.  Here the colouring `col` is free, each
colour is there twice (`tw`), and the height `Z` of the old targets is free too.  The places of the start and the lemmas on single events
and on gluing are those of `SevenIdleLoss`; the proofs follow the ones there. -/

section runs

variable {col : Fin 7 → Fin 3} {tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {δ Z : ℝ}

/-- The places `SevenIdleLoss.level` do not depend on the height of the old targets. -/
theorem level_eq (Z : ℝ) (L : ℝ × ℝ) : level L = SevenLossRun.pos seat 3 4 Z L (seat 4, 0) ∅ := funext fun j => by
  by_cases h3 : j = 3
  · rw [h3, level_lead, pos_l]
  · rw [level_foll L h3]
    by_cases h4 : j = 4
    · rw [h4, pos_a (by decide)]
    · rw [pos_out h3 h4 (Finset.notMem_empty _)]

/-- The targets, if the robots in `T` (but the leader and robot `4`) have the target of rule W, stopped at `Z`. -/
def sunk (Z : ℝ) (T : Finset (Fin 7)) : Fin 7 → ℝ × ℝ := SevenLossRun.pos seat 3 4 Z (1 * (Real.cos (3 * tau) / 3), 0) (seat 4, 0) T

/-- **Rule W for one follower**, while the leader passes `(2/5, 0)`: it gets the destination `-1/10` and is stopped at `Z`. -/
theorem wait_look {q : ℝ} (hZ : -(1 / 10) ≤ Z ∧ Z ≤ -(1 / 100)) (hq : 0 ≤ q ∧ q ≤ 1 / 100) {i : Fin 7} (h3 : i ≠ 3) (h4 : i ≠ 4) {T : Finset (Fin 7)} (hT : i ∉ T) :
    Act col q (level (2 / 5, 0), sunk Z T) (level (2 / 5, 0), sunk Z (insert i T)) := by
  have ho : Odd 7 := by decide
  have hc := level_cells passing
  have hl : Leads (level (2 / 5, 0)) 0 3 := leads_of ho (by rw [level_lead]; exact passing)
  have xi := level_foll (2 / 5, 0) h3
  have in0 := inner_ne ho (by norm_num) hc hl (f := 0)
  obtain ⟨Q, hQ⟩ := sight_ex (level (2 / 5, 0)) col i (level (2 / 5, 0) i).2
  have hv := view_pts hQ
  have hwt : WaitX (level (2 / 5, 0)) (0 + (level (2 / 5, 0) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd ho).1 h.1
      obtain rfl := lead_one (by norm_num) hc h hl
      rw [level_lead, offs_mid]
      exact ⟨abs_of_pos (by norm_num), by norm_num⟩
    · rw [level_foll _ ((inner_ne ho (by norm_num) hc hl).1 hf)]; norm_num
  have hwt := (waitAt_iff hv).2 hwt
  have hs : GridStep 1 7 (palette col) Q (level (2 / 5, 0) i).1 ((level (2 / 5, 0) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨(inner_ne ho (by norm_num) hc hl).2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hv).1 h
    have a1 := h1 0 (in0.2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_foll _ (by decide)] at a1
    rw [level_lead, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(2 / 5 : ℝ)| / 4 := a2
    rw [abs_of_pos (by norm_num)] at a2
    linarith
  have hy : sunk Z T i = level (2 / 5, 0) i := by rw [xi]; exact pos_out h3 h4 hT
  refine look_act hy hQ hs (upd_o h3 h4).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := Z) (by norm_num) (by linarith [hZ.1]) (by linarith [hZ.2]) hq.1
    (by linarith [hZ.2, hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + Z) = (seat i, Z) from by rw [zero_add]] at this

/-- **From the leader at `(2/5, 0)` to a dropped row**, by literal events of the grid rules: five looks by rule W, one move. -/
theorem to_dropped {q : ℝ} (hZ : -(1 / 10) ≤ Z ∧ Z ≤ -(1 / 100)) (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    Relation.ReflTransGen (Act col q) (level (2 / 5, 0), sunk Z ∅) (sunk Z ∅, sunk Z Finset.univ) := by
  have key : ∀ S : Finset (Fin 7), Relation.ReflTransGen (Act col q) (level (2 / 5, 0), sunk Z ∅) (level (2 / 5, 0), sunk Z S) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact .refl
    | insert i S hi ih =>
      by_cases h : i = 3 ∨ i = 4
      · have e1 : sunk Z (insert i S) = sunk Z S := pos_skip h
        rw [e1]; exact ih
      · exact ih.tail (wait_look hZ hq (fun k => h (.inl k)) (fun k => h (.inr k)) hi)
  refine (key Finset.univ).tail ?_
  have := move_full (col := col) (q := q) (level (2 / 5, 0)) (sunk Z Finset.univ) 3 pos_l
  rw [level_eq Z, upd_l] at this
  exact this

/-- The world of the runs: the start of `SevenIdleLoss`, colours `col`. -/
abbrev World (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : SepWorld := ⟨⟨7, 3, col, plane first⟩, ⟨by show 0 < 7; norm_num, first_inj, tw⟩⟩

/-- The event runs of the program on this world. -/
abbrev Run (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) := SepERun (axesAt δ) program (World tw).1 (World tw).junk

/-- One event, with compass frames and stops at the fraction `τ`. -/
def go (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (s : St δ) (τ : ℝ) (e : Ev 7 P) : St δ :=
  s.run (progAlg (axesAt δ) program 7 3 (World tw).junk) (colouredPaths (axesAt δ) 7 3) (halt τ) e

theorem places_vis (r : Run tw δ) (t : ℕ) : placesAt r 1 0 t = (vis (r.state t)).1 := by
  funext i
  show (fold 7 ((r.posAt t i 0 - 0) / 1), (r.posAt t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

theorem aims_vis (r : Run tw δ) (t : ℕ) : aimsAt r 1 0 t = (vis (r.state t)).2 := by
  funext i
  show (fold 7 ((aimAt r t i 0 - 0) / 1), (aimAt r t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

/-- **Between two cycles**: the places are `p.1`; every robot is idle with its place for its target, or it is on its way to its target `p.2`. -/
def Norm (col : Fin 7 → Fin 3) (s : St δ) (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  (∀ j, s.conf j = ((plane p.1 j, col j), col j)) ∧ ∀ j, (s.phase j = .idle ∧ p.2 j = p.1 j) ∨ s.phase j = .moving (plane p.2 j)

variable {R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop} {r r' r'' : Run tw δ} {N N' N'' s : ℕ}
  {x y : Fin 7 → ℝ × ℝ} {i : Fin 7}

theorem Norm.vis {s : St δ} {p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (h : Norm col s p) : vis s = p := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · show (place s j 0, place s j 1) = _
    have e : place s j = plane p.1 j := by unfold place; rw [h.1 j]
    rw [e]; simp [plane]
  · show (Two.aimBy program s j 0, Two.aimBy program s j 1) = _
    have e : Two.aimBy program s j = plane p.2 j := by
      rcases h.2 j with ⟨h1, h2⟩ | h1
      · unfold Two.aimBy; rw [h1]
        show (s.conf j).1.1 = _
        rw [h.1 j]; unfold plane; rw [h2]
      · unfold Two.aimBy; rw [h1]
    rw [e]; simp [plane]

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run tw δ) : Prop where
  start : r.c₀ = startConf (axesAt δ) (World tw).1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and at each event the places and targets do not change or change by `R`. -/
structure Ext (R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop) (r r' : Run tw δ) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  step : ∀ k, N ≤ k → k < N' → vis (r'.state (k + 1)) = vis (r'.state k) ∨ R (vis (r'.state k)) (vis (r'.state (k + 1)))

theorem Ext.refl (r : Run tw δ) (N : ℕ) : Ext R r r N N := ⟨le_rfl, fun _ _ => rfl, fun _ h h' => absurd h (not_le.2 h')⟩

theorem Ext.trans (h : Ext R r r' N N') (h' : Ext R r' r'' N' N'') : Ext R r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k < N'
  · rw [h'.old k hk.le, h'.old (k + 1) hk]; exact h.step k h1 hk
  · exact h'.step k (not_lt.1 hk) h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev 7 P)
    (h : vis (go tw (r.state N) τ e) = vis (r.state N) ∨ R (vis (r.state N)) (vis (go tw (r.state N) τ e))) :
    ∃ r', Good r' ∧ Ext R r r' N (N + 1) ∧ r'.state (N + 1) = go tw (r.state N) τ e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k h1 h2 => ?_⟩, hs⟩
  obtain rfl : k = N := by omega
  rw [hs, ho k le_rfl]; exact h

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hR : R (x, y) (Function.update x i (partWay (x i) (y i) β), y)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (Function.update x i (partWay (x i) (y i) β), y) := by
  rcases hN.2 i with ⟨h1, h2⟩ | h1
  · refine ⟨r, N, hG, Ext.refl r N, ?_⟩
    have h2 : y i = x i := h2
    have e : Function.update x i (partWay (x i) (y i) β) = x := by
      have : partWay (x i) (y i) β = x i := by rw [h2]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · set x' := Function.update x i (partWay (x i) (y i) β) with hx'
    have x'i : x' i = partWay (x i) (y i) β := Function.update_self ..
    have hq : (colouredPaths (axesAt δ) 7 3).on ((r.state N).conf i).1.1 (plane y i) (plane x' i) := by
      rw [hN.1 i]
      show plane x' i ∈ segment ℝ (plane x i) (plane y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      unfold plane; rw [x'i]
      refine eq_pt ?_ ?_
      · show (pt (x i).1 (x i).2) 0 + β * ((pt (y i).1 (y i).2) 0 - (pt (x i).1 (x i).2) 0) = _
        rw [pt_zero, pt_zero]; rfl
      · show (pt (x i).1 (x i).2) 1 + β * ((pt (y i).1 (y i).2) 1 - (pt (x i).1 (x i).2) 1) = _
        rw [pt_one, pt_one]; rfl
    have e1 : go tw (r.state N) 1 (.progress i (plane x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((plane x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (plane y i) (plane x' i) h1 hq
    have n1 : Norm col (go tw (r.state N) 1 (.progress i (plane x' i))) (x', y) := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.1 j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.1 j)).trans ?_
          show ((plane x j, col j), col j) = ((plane x' j, col j), col j)
          unfold plane; rw [hx', Function.update_of_ne hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h1
        · refine (hN.2 j).imp (fun h => ⟨h.1, ?_⟩) id
          show y j = x' j
          rw [hx', Function.update_of_ne hj]; exact h.2
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.progress i (plane x' i)) (.inr (by rw [n1.vis, hN.vis]; exact hR))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) (hy : y i = x i) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (x, y) ∧ (r'.state N').phase i = .idle := by
  rcases hN.2 i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r N, hN, h1⟩
  · have e1 : go tw (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((plane y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (plane y i) h1
    have p1 : (go tw (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm col (go tw (r.state N) 1 (.arrive i)) (x, y) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.1 j]
          show ((plane y j, col j), col j) = ((plane x j, col j), col j)
          unfold plane; rw [hy]
        · exact (Function.update_of_ne hj _ _).trans (hN.1 j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go tw (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.2 j
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.arrive i) (.inl (by rw [n1.vis, hN.vis]))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events; the target changes at the *Look*. -/
theorem look_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) (hy : y i = x i) {z d : ℝ × ℝ}
    (hD : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, col j)) i) = pt d.1 d.2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z) (hR : R (x, y) (x, Function.update y i z)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (x, Function.update y i z) := by
  obtain ⟨r₁, N₁, g₁, E₁, n₁, hi⟩ := idle_ext (R := R) hG hN hy
  set cfg : Fin 7 → P × Fin 3 := fun j => (plane x j, col j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = pt z.1 z.2 := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    rw [← stop_toward b0 b1 hz h, ← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.1 j)
  -- the Look
  have e1 : go tw (r₁.state N₁) β (.look i) = { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go tw (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go tw (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go tw (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : vis (go tw (r₁.state N₁) β (.look i)) = (x, Function.update y i z) := by
    have hv := n₁.vis
    refine Prod.ext ?_ (funext fun j => ?_)
    · have : (vis (go tw (r₁.state N₁) β (.look i))).1 = (vis (r₁.state N₁)).1 := by
        have hp : place (go tw (r₁.state N₁) β (.look i)) = place (r₁.state N₁) := by unfold place; rw [c1]
        show (fun j => (place (go tw (r₁.state N₁) β (.look i)) j 0, place (go tw (r₁.state N₁) β (.look i)) j 1)) = _
        rw [hp]; rfl
      rw [this, hv]
    · show (Two.aimBy program (go tw (r₁.state N₁) β (.look i)) j 0, Two.aimBy program (go tw (r₁.state N₁) β (.look i)) j 1) = Function.update y i z j
      by_cases hj : j = i
      · subst hj
        have : Two.aimBy program (go tw (r₁.state N₁) β (.look j)) j = pt z.1 z.2 := by unfold Two.aimBy; rw [p1]; exact hstop
        rw [this, Function.update_self, pt_zero, pt_one]
      · have : Two.aimBy program (go tw (r₁.state N₁) β (.look i)) j = Two.aimBy program (r₁.state N₁) j := by
          unfold Two.aimBy; rw [o1 j hj, c1]
        rw [this, Function.update_of_ne hj]
        exact congrFun (congrArg Prod.snd hv) j
  obtain ⟨r₂, g₂, E₂, s₂⟩ := one (R := R) g₁ N₁ β (.look i) (.inr (by rw [v1, n₁.vis]; exact hR))
  -- the Compute
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : vis (r₂.state (N₁ + 1)) = (x, Function.update y i z) := by rw [s₂]; exact v1
  have e2 : go tw (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm col (go tw (r₂.state (N₁ + 1)) β (.compute i)) (x, Function.update y i z) := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.1 j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.1 j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ Function.update y i z j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (plane (Function.update y i z) j)
      by_cases hj : j = i
      · subst hj; refine .inr ((Function.update_self ..).trans ?_)
        unfold plane; rw [Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, o2 j hj]
        have : plane (Function.update y i z) j = plane y j := by unfold plane; rw [Function.update_of_ne hj]
        rw [this]; exact n₁.2 j
  obtain ⟨r₃, g₃, E₃, s₃⟩ := one (R := R) g₂ (N₁ + 1) β (.compute i) (.inl (by rw [n2.vis, v2]))
  exact ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2⟩

/-- Two colours, from the robots `0` and `1`. -/
theorem two_cols (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h01 : col 0 ≠ col 1) : ∃ i j, (World tw).1.col i ≠ (World tw).1.col j :=
  ⟨(0 : Fin 7), (1 : Fin 7), h01⟩

variable (h01 : col 0 ≠ col 1)

include h01

/-- **The destination of the program in a frame** with spacing `1` about `x = 0` is the one of the grid rules. -/
theorem dest_grid (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {e : Fin 7 ≃ Fin 7} (hc : Cells x e) {Q : GridView 3} {t : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q)
    (ht : GridStep 1 7 (palette col) Q (x i).1 t) :
    worldDest 1 (plane x i) (othersOf (fun j => (plane x j, col j)) i) = pt t.1 (t.2 + (x i).2) := by
  have ho : Odd 7 := by decide
  have he : ∀ i, FCol (World tw).1.n (e i) (fold (World tw).1.n ((plane x i 0 - 0) / 1)) := fun i => by
    show FCol 7 (e i) (fold 7 ((plane x i 0 - 0) / 1))
    rw [fold_odd ho, sub_zero, div_one]; unfold plane; rw [pt_zero]; exact hc i
  have hFr : Framed 1 0 (plane x) (plane x) := ⟨one_pos, e, fun i => ⟨he i, he i⟩⟩
  have hinj : Function.Injective (plane x) := fun a b h => hFr.inj (by norm_num) (congrArg (fun q : P => q 0) h)
  have hv := Two.viewOf (c := col) hinj tw i
  have sp := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (World tw).2 (p := plane x) hinj i)
  obtain ⟨Q', t', hQ', ht', hsp, -⟩ := step_units (w := World tw) (by show 5 ≤ 7; norm_num) (two_cols tw h01) hFr he hv (.inl rfl) sp
  have hsh : shape 7 1 0 (plane x) = x := funext fun j => by
    show (fold 7 ((plane x j 0 - 0) / 1), (plane x j 1 - 0) / 1) = _
    rw [fold_odd ho, sub_zero, div_one, sub_zero, div_one]; simp [plane]
  have hQ' : Sight (lower (x i).2 x) col i Q' := by rw [← hsh]; exact hQ'
  have ht' : GridStep 1 7 (palette col) Q' (x i).1 t' := by rw [← hsh]; exact ht'
  obtain rfl : Q' = Q := by ext q; rw [hQ', hQ]
  obtain rfl := (gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of (by norm_num) hc hQ)).unique ht' ht
  refine eq_pt ?_ ?_
  · have h := congrArg Prod.fst hsp
    unfold spot at h
    simp only [fold_odd ho, sub_zero, div_one] at h; exact h
  · have h := congrArg Prod.snd hsp
    unfold spot at h
    simp only [div_one] at h
    have e1 : plane x i 1 = (x i).2 := pt_one _ _
    rw [e1] at h
    exact sub_eq_iff_eq_add.1 h

omit h01 in
/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run tw δ, EAdmitted (axesAt δ) (World tw).1 r' ∧ ∀ k ≤ N, r'.state k = r.state k :=
  ⟨join r N rest (fun _ => halt 1), ⟨hG.start, join_fair r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩, join_state r N _ _⟩

/-- The frame is kept, so that the places are in cells. -/
theorem cells_at (hδ : 0 < δ) (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) : ∃ e, Cells (vis (r.state N)).1 e := by
  obtain ⟨r₁, h1, h2⟩ := fair_run hG N
  have hF' : Fr (r₁.state s) := by rw [h2 s hs]; exact hF
  obtain ⟨e, h⟩ := cells_run hδ h1 (by show 5 ≤ 7; norm_num) (two_cols tw h01) (s := s) (α := 1) (c := 0) hF'
  refine ⟨e, ?_⟩
  have := h N hs
  rw [places_vis, h2 N le_rfl] at this
  exact this

/-- **Every chain of literal events of the grid rules is a stretch of an event run**, once the robots are in the frame. -/
theorem chain_ext (hδ : 0 < δ) {p p' : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (hS : ∀ p p', R p p' → Act col δ p p')
    (h : Relation.ReflTransGen R p p') (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) (hN : Norm col (r.state N) p) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') p' := by
  induction h with
  | refl => exact ⟨r, N, hG, Ext.refl r N, hN⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r₁, N₁, g₁, E₁, n₁⟩ := ih
    have hA := hS b c hbc
    have hF₁ : Fr (r₁.state s) := by rw [E₁.old s hs]; exact hF
    obtain ⟨e, hc⟩ := cells_at h01 hδ g₁ (hs.trans E₁.le) hF₁
    rw [n₁.vis] at hc
    suffices H : ∃ r' N', Good r' ∧ Ext R r₁ r' N₁ N' ∧ Norm col (r'.state N') c by
      obtain ⟨r₂, N₂, g₂, E₂, n₂⟩ := H
      exact ⟨r₂, N₂, g₂, E₁.trans E₂, n₂⟩
    cases hA with
    | move x y i β b0 b1 => exact move_ext g₁ n₁ b0 b1 hbc
    | look x y i z Q t hy hQ ht hT =>
      obtain ⟨β, b0, b1, hz, h⟩ := hT
      exact look_ext g₁ n₁ hy (d := (t.1, t.2 + (x i).2)) (dest_grid h01 tw hc hQ ht) b0 b1 hz h hbc

/-! ## The start: rule C, and the way to a dropped row -/

/-- **Rule C at the start**: the leader has three robots on each side, so its place is the middle; no robot is on its way. -/
theorem first_dest (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : worldDest 1 (plane first 3) (othersOf (fun j => (plane first j, col j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := col) first_inj tw 3
  have hsc := scene_of_world (World tw).2 (p := plane first) first_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 3) (othersOf (fun j => (plane first j, col j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane first j, col j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane first j, col j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨col 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, col 1, Finset.mem_image.2 ⟨_, mO 1 (by decide), rfl⟩, h01⟩
  have hS : pos (plane first 3) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, first_lead]
    · rw [first_foll hj]
  have f0 : (first 0).1 = -3 := by rw [first_foll (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (first 6).1 = 3 := by rw [first_foll (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 3 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, first_foll hj, first_lead] at h
      have h : (seat j - 3 / 5) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

/-- **An event run from the idle start reaches a dropped row** at a time `s`, and the robots are in the frame there. -/
theorem reach_dropped (hZ : -(1 / 10) ≤ Z ∧ Z ≤ -(1 / 100)) (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ (r : Run tw δ) (s : ℕ), Good r ∧ Fr (r.state s) ∧ Norm col (r.state s) (sunk Z ∅, sunk Z Finset.univ) := by
  let any : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ _ => True
  obtain ⟨n1, n2, n3, -⟩ := numbers
  set C := Real.cos (3 * tau) / 3 with hC
  have C3 : C < 1 / 3 := by linarith
  -- time 0
  let r₀ : Run tw δ := ⟨startConf (axesAt δ) (World tw).1, fun _ => .arrive (0 : Fin 7), fun _ => halt 1⟩
  have g₀ : Good r₀ := ⟨rfl, fun _ => halt_ok δ 1⟩
  have m₀ : Norm col (r₀.state 0) (first, first) := ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
  -- the leader looks
  have den : 0 < 3 / 5 - C := by linarith
  have b0 : 0 ≤ 1 - 5 / 3 * C := by linarith
  have ez : ((1 * C, (0 : ℝ)) : ℝ × ℝ) = partWay (first 3) (0, 0) (1 - 5 / 3 * C) := by
    rw [first_lead]; unfold partWay
    exact Prod.ext (by simp only; ring) (by simp)
  obtain ⟨r₁, N₁, g₁, -, m₁⟩ := look_ext (R := any) (i := 3) (d := (0, 0)) (z := (1 * C, 0)) g₀ m₀ rfl (first_dest h01 tw) b0 (by linarith) ez
    (.inr (by
      rw [first_lead]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (1 * C - 3 / 5) ^ 2 + (0 - 0) ^ 2
      nlinarith)) trivial
  have e₁ : Function.update first 3 (1 * C, 0) = sunk Z ∅ := by
    show Function.update (level (3 / 5, 0)) 3 _ = _
    rw [level_eq Z]; exact upd_l
  rw [e₁] at m₁
  -- it passes (2/5, 0)
  have s3 : sunk Z ∅ 3 = (1 * C, 0) := pos_l
  obtain ⟨r₂, N₂, g₂, -, m₂⟩ := move_ext (R := any) (i := 3) (β := 1 / 5 / (3 / 5 - C)) g₁ m₁ (by positivity) ((div_le_one den).2 (by linarith)) trivial
  have e₂ : Function.update first 3 (partWay (first 3) (sunk Z ∅ 3) (1 / 5 / (3 / 5 - C))) = level (2 / 5, 0) := by
    have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
    have e : partWay (first 3) (sunk Z ∅ 3) (1 / 5 / (3 / 5 - C)) = (2 / 5, 0) := by
      rw [first_lead, s3]; unfold partWay
      refine Prod.ext ?_ (by simp)
      simp only
      linear_combination -this
    rw [e, level_eq Z (2 / 5, 0)]
    show Function.update (level (3 / 5, 0)) 3 _ = _
    rw [level_eq Z]; exact upd_l
  rw [e₂] at m₂
  -- now there is a frame
  have ho : Odd 7 := by decide
  have F₂ : Fr (r₂.state N₂) := by
    have c1 := level_cells passing
    have c2 : Cells (sunk Z ∅) (Equiv.refl _) := by
      rw [show sunk Z ∅ = level (1 * C, 0) from (level_eq Z _).symm]
      exact level_cells (L := (1 * C, 0)) (by show |1 * C| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)
    have hv := m₂.vis
    have key : ∀ (p : P) (a : ℝ × ℝ) (i : ℕ), (p 0, p 1) = a → FCol 7 i a.1 → FCol 7 i (fold 7 ((p 0 - 0) / 1)) := fun p a i h h' => by
      have h0 : p 0 = a.1 := congrArg Prod.fst h
      rw [fold_odd ho, sub_zero, div_one, h0]; exact h'
    exact ⟨one_pos, Equiv.refl _, fun i => ⟨key (place (r₂.state N₂) i) (level (2 / 5, 0) i) _ (congrFun (congrArg Prod.fst hv) i) (c1 i),
      key (Two.aimBy program (r₂.state N₂) i) (sunk Z ∅ i) _ (congrFun (congrArg Prod.snd hv) i) (c2 i)⟩⟩
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h01 h0 (fun _ _ h => h) (to_dropped hZ ⟨h0.le, h1⟩) g₂ le_rfl F₂ m₂
  obtain ⟨r₄, a₄, st⟩ := fair_run g₃ N₃
  refine ⟨r₃, N₃, g₃, ?_, m₃⟩
  have F₃ : Fr (r₄.state N₂) := by rw [st N₂ E₃.le, E₃.old N₂ le_rfl]; exact F₂
  have := p2_frame δ h0 (World tw) r₄ a₄ (by show 5 ≤ 7; norm_num) (two_cols tw h01) 1 0 N₂ F₃ N₃ E₃.le
  have : Fr (r₄.state N₃) := this
  rwa [st N₃ le_rfl] at this

end runs

/-! ## The run -/

section final

variable {δ : ℝ}

/-- The colours of the columns `-3, ..., 3`: ranks `3, 2, 1, 1, 1, 2, 3`. -/
def tint : Fin 7 → Fin 3 := ![2, 1, 0, 0, 0, 1, 2]

theorem tint_twice : ∀ i : Fin 7, ∃ j, j ≠ i ∧ tint j = tint i := by decide

/-- The height of the row after rule W, `(sin τ - sin 3τ) / 3` with `τ = π / 21`: about `-0.095`. -/
def deep : ℝ := Real.sin tau / 3 - Real.sin (3 * tau) / 3

/-- The numbers of the chain. -/
theorem deep_numbers : 1 / 100 ≤ Real.cos tau / 3 - Real.cos (3 * tau) / 3 ∧ Real.cos tau / 3 < 1 / 3 ∧ 0 < Real.sin tau / 3 ∧
    Real.sin tau / 3 < Real.sin (3 * tau) / 3 ∧ -(1 / 10) ≤ deep ∧ deep ≤ -(1 / 100) := by
  obtain ⟨t1, t2⟩ := tau_bds
  have p := Real.pi_gt_d2
  obtain ⟨-, n2, -⟩ := numbers
  have c1 : Real.cos tau < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := tau) le_rfl (by linarith) (by linarith)
    rwa [Real.cos_zero] at this
  have c2 : Real.cos (2 * tau) < Real.cos tau := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have s1 := Real.sin_gt_sub_cube (x := tau) (by linarith)
  have s1' := Real.sin_lt (x := tau) (by linarith)
  have q3 : tau ^ 3 < 0.003375 := by
    have : tau ^ 3 = tau ^ 2 * tau := by ring
    nlinarith [sq_nonneg tau]
  have e3 := Real.sin_three_mul tau
  have b1 : 0.148 < Real.sin tau := by linarith
  have b2 : Real.sin tau < 0.15 := by linarith
  set s := Real.sin tau
  have k1 : 0.0219 < s ^ 2 := by nlinarith
  have k2 : s ^ 2 < 0.0225 := by nlinarith
  have k3 : s ^ 3 = s ^ 2 * s := by ring
  have k4 : s ^ 2 * s < 0.0225 * s := by nlinarith
  have k5 : 0.0219 * s < s ^ 2 * s := by nlinarith
  unfold deep
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩ <;> rw [e3, k3] <;> linarith

/-- The last places: robot `4` stands on the row of rank `2`, one row below its own; all others are on their rows, the leader on `(0, deep)`. -/
def ended (j : Fin 7) : ℝ × ℝ := if j = 3 then (0, deep) else if j = 4 then (seat 4, rowOf tint deep 4 - 1) else (seat j, rowOf tint deep j)

theorem ended_lead : ended 3 = (0, deep) := ite_eq_left rfl

theorem ended_four : ended 4 = (seat 4, rowOf tint deep 4 - 1) := (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem ended_foll {j : Fin 7} (h3 : j ≠ 3) (h4 : j ≠ 4) : ended j = (seat j, rowOf tint deep j) := (ite_eq_right h3).trans (ite_eq_right h4)

/-- The last targets: robot `4` has its old one, the row of rank `3` under `0`; the leader has `L`, the others rest. -/
def aims (L : ℝ × ℝ) (j : Fin 7) : ℝ × ℝ := if j = 3 then L else if j = 4 then (seat 4, row 0 3) else ended j

theorem aims_lead (L : ℝ × ℝ) : aims L 3 = L := ite_eq_left rfl

theorem aims_four (L : ℝ × ℝ) : aims L 4 = (seat 4, row 0 3) := (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem aims_foll (L : ℝ × ℝ) {j : Fin 7} (h3 : j ≠ 3) (h4 : j ≠ 4) : aims L j = ended j := (ite_eq_right h3).trans (ite_eq_right h4)

theorem ended_seat {j : Fin 7} (h : j ≠ 3) : (ended j).1 = seat j := by
  by_cases h4 : j = 4
  · rw [h4, ended_four]
  · rw [ended_foll h h4]

theorem ended_cells : Cells ended (Equiv.refl _) := fun j => by
  by_cases h : j = 3
  · subst h
    have := level_cells (L := (0, 0)) (by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num) 3
    rw [level_lead] at this
    rw [ended_lead]; exact this
  · have := level_cells (L := (0, 0)) (by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num) j
    rw [level_foll _ h] at this
    rw [ended_seat h]; exact this

theorem ended_leads : Leads ended 0 3 := leads_of (by decide) (by rw [ended_lead]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num)

/-- **Robot `4` has a last view and is not at home; the leader has no last view.** -/
theorem ended_views : LastView tint ended 4 ∧ ¬ AtHome tint ended deep 4 ∧ ¬ LastView tint ended 3 := by
  have ho : Odd 7 := by decide
  have r4 : rk (palette tint) (tint 4) = 1 := by decide
  have r5 : rk (palette tint) (tint 5) = 2 := by decide
  refine ⟨last_foll (c := tint 5) ho (by norm_num) ended_cells ended_leads ended_lead (by decide) (by decide) ?_ fun f h3 h4 => by rw [ended_foll h3 h4],
    fun h => ?_, no_last_lead (f := 0) (g := 4) (Ξ := deep) ho (by norm_num) ended_cells ended_leads (by decide) (by decide)
      (by rw [ended_foll (by decide) (by decide)]) (by rw [ended_four])⟩
  · rw [ended_four]; unfold rowOf row; rw [r4, r5]; push_cast; ring
  · have h := h.1
    rw [ended_four] at h
    have h : rowOf tint deep 4 - 1 / 4 ≤ rowOf tint deep 4 - 1 := h
    linarith

/-- The state is `SevenRestingView.Held`: robot `4` spoils every view but its own. -/
theorem ended_held : SevenRestingView.Held tint deep ended (aims (0, deep)) 3 4 := by
  have pK : (palette tint).card = 3 := by decide
  have r4 : rk (palette tint) (tint 4) = 1 := by decide
  obtain ⟨-, -, -, -, d1, d2⟩ := deep_numbers
  have e4 : rowOf tint deep 4 = deep - 3 / 2 := by unfold rowOf row; rw [r4]; push_cast; ring
  have e0 : row 0 3 = -(7 / 2) := by unfold row; push_cast; ring
  have rb : ∀ f : Fin 7, deep - 7 / 2 ≤ rowOf tint deep f ∧ rowOf tint deep f ≤ deep - 3 / 2 := fun f => by
    have h1 : (1 : ℝ) ≤ (rk (palette tint) (tint f) : ℕ) := by exact_mod_cast rk_pos (mem_palette tint f)
    have h2 : ((rk (palette tint) (tint f) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast pK ▸ rk_le (palette tint) (tint f)
    unfold rowOf row; constructor <;> linarith
  refine ⟨ended_leads, by decide, ⟨ended_lead, by rw [aims_lead, ended_lead]⟩, fun f h3 => ?_, fun f h3 h4 _ => ?_, .inl ?_⟩
  · rw [pK]; push_cast
    by_cases h4 : f = 4
    · subst h4
      rw [aims_four, ended_four, e4, e0]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
    · obtain ⟨b1, b2⟩ := rb f
      rw [aims_foll _ h3 h4, ended_foll h3 h4]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩ <;> simp only <;> linarith
  · rw [aims_foll _ h3 h4, ended_foll h3 h4]; exact ⟨rfl, rfl⟩
  · rw [aims_four, ended_four, e4, e0, seat_four]
    refine ⟨by simp, ?_, ?_⟩ <;> simp only <;> linarith

/-- **From the dropped row to the end of the service**, by quiet events: robot `4` obeys the signal for rank `3` and keeps the target `-7/2`. -/
theorem to_served {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    ∃ x y, Relation.ReflTransGen (Hush tint q 3) (sunk deep ∅, sunk deep Finset.univ) (x, y) ∧ x 3 = (0, deep) ∧
      (∀ f, f ≠ 3 → x f = (seat f, rowOf tint deep f)) ∧ y 4 = (seat 4, row 0 3) ∧ ∀ f, f ≠ 4 → y f = x f := by
  obtain ⟨n1, -, -, -, -, n6, -, n8⟩ := numbers
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := deep_numbers
  have ho : Odd 7 := by decide
  have pK : (palette tint).card = 3 := by decide
  have pK' : (palette SevenHeightLoss.hue).card = 3 := by decide
  have r4 : rk (palette tint) (tint 4) = 1 := by decide
  have hs : ∀ (Ξ : ℝ) (k : ℕ), sig 7 (palette tint).card 0 Ξ (seat 4) k = (1 * (Real.cos (k * tau) / 3), Ξ - Real.sin (k * tau) / 3) := fun Ξ k => by
    rw [pK, ← pK']; exact sig_one Ξ k
  have e4 : rowOf tint deep 4 = deep - 3 / 2 := by unfold rowOf row; rw [r4]; push_cast; ring
  have e0 : row 0 3 = -(7 / 2) := by unfold row; push_cast; ring
  have c0 : Cells (sunk deep ∅) (Equiv.refl _) := by
    rw [show sunk deep ∅ = level (1 * (Real.cos (3 * tau) / 3), 0) from (level_eq deep _).symm]
    exact level_cells (by show |1 * (Real.cos (3 * tau) / 3)| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)
  have near : ∀ g : Fin 7, g ≠ 3 → g ≠ 4 → |seat 4| ≤ |seat g| := fun g h _ => by rw [seat_four, abs_one]; exact seat_far g h
  have H₁ := wrong_call (u := seat) (l := 3) (a := 4) (Z := deep) (col := tint) (e := Equiv.refl _) (q := q) (r := 3) (w := row 0 3)
    (f := 0) (f' := 1) (g := 2) (g' := 5) (s := 1) (d₁ := Real.cos tau / 3) (d := Real.sin tau / 3) (d₁' := Real.cos (3 * tau) / 3)
    (d' := Real.sin (3 * tau) / 3) ho (by norm_num) (by decide) (.inl rfl) n1 (by linarith) a2 a3 a4 n6 rfl a5
    (by rw [hs]; norm_num) (by rw [r4]; norm_num) (by rw [pK]) c0 near ⟨2, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨le_rfl, by rw [e4, e0]; linarith⟩ ⟨hq.1, by linarith, by linarith, by linarith⟩
  set x₀ := SevenLossRun.pos seat 3 4 deep (1 * (Real.cos tau / 3), -(Real.sin (3 * tau) / 3)) (seat 4, rowOf tint deep 4) Finset.univ with hx₀
  have xl : x₀ 3 = (1 * (Real.cos tau / 3), -(Real.sin (3 * tau) / 3)) := pos_l
  have xa : x₀ 4 = (seat 4, rowOf tint deep 4) := pos_a (by decide)
  have xo : ∀ j : Fin 7, j ≠ 3 → j ≠ 4 → x₀ j = (seat j, deep) := fun j h1 h2 => pos_in h1 h2 (Finset.mem_univ _)
  have xu : ∀ j : Fin 7, j ≠ 3 → (x₀ j).1 = seat j := fun j h1 => by
    by_cases h2 : j = 4
    · rw [h2, xa]
    · rw [xo j h1 h2]
  have w1 : |(1 * (Real.cos tau / 3), -(Real.sin (3 * tau) / 3)).1| ≤ 1 / 2 := by
    show |1 * (Real.cos tau / 3)| ≤ _
    rw [one_mul, abs_of_pos (by linarith)]; linarith
  have l0 : Leads (sunk deep ∅) 0 3 := leads_of ho (by
    rw [show sunk deep ∅ 3 = _ from pos_l]; show |1 * (Real.cos (3 * tau) / 3)| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)
  have hH : SevenLossRun.Held tint (Equiv.refl _) 3 4 deep (seat 4, row 0 3) seat x₀
      (SevenLossRun.pos seat 3 4 deep (1 * (Real.cos tau / 3), -(Real.sin (3 * tau) / 3)) (seat 4, row 0 3) Finset.univ) 4 := by
    refine ⟨cells_pos (L' := (1 * (Real.cos tau / 3), -(Real.sin (3 * tau) / 3))) (A' := (seat 4, rowOf tint deep 4)) (by norm_num) (by decide) c0 l0 w1 rfl
      Finset.univ, leads_of ho (by rw [xl]; exact w1), by decide, ?_, by rw [xa],
      fun j hj hlt => ?_, fun j hj => ?_, fun j hj => ?_, pos_a (by decide), by rw [xa], xu⟩
    · unfold signalFor
      rw [xl, xa, r4, hs]
      unfold deep
      exact Prod.ext (by norm_num) (by push_cast; rw [one_mul]; ring)
    · by_cases hja : j = 4
      · rw [hja, xa]
      · rw [xu j hj, xu 4 (by decide)] at hlt
        exact absurd hlt (not_lt.2 (near j hj hja))
    · by_cases hja : j = 4
      · rw [hja, xa]; exact .inr rfl
      · rw [xo j hj hja]; exact .inl rfl
    · by_cases hjl : j = 3
      · rw [hjl, xl]; exact pos_l
      · rw [xo j hjl hj]; exact pos_in hjl hj (Finset.mem_univ _)
  obtain ⟨x, y, h1, -, h2, h3, h4, h5⟩ := hush_serves ho (by norm_num) (by decide) tint_twice (by decide) q _ _ _ _ hH le_rfl
  exact ⟨x, y, H₁.trans h1, h2, h3, h4, h5⟩

/-- **Robot `4` goes on to the row of rank `2`**, a quiet event. -/
theorem to_ended {q : ℝ} {x y : Fin 7 → ℝ × ℝ} (hx : x 3 = (0, deep)) (hr : ∀ f, f ≠ 3 → x f = (seat f, rowOf tint deep f))
    (h4 : y 4 = (seat 4, row 0 3)) (hy : ∀ f, f ≠ 4 → y f = x f) : Hush tint q 3 (x, y) (ended, aims (0, deep)) := by
  obtain ⟨-, -, -, -, d1, d2⟩ := deep_numbers
  have r4 : rk (palette tint) (tint 4) = 1 := by decide
  have e4 : rowOf tint deep 4 = deep - 3 / 2 := by unfold rowOf row; rw [r4]; push_cast; ring
  have e0 : row 0 3 = -(7 / 2) := by unfold row; push_cast; ring
  have den : 0 < deep + 2 := by linarith
  have ya : y = aims (0, deep) := funext fun j => by
    by_cases h3 : j = 3
    · rw [h3, aims_lead, hy 3 (by decide), hx]
    · by_cases h : j = 4
      · rw [h, aims_four, h4]
      · rw [aims_foll _ h3 h, ended_foll h3 h, hy j h, hr j h3]
  have ex : ended = Function.update x 4 (partWay (x 4) (y 4) (1 / (deep + 2))) := funext fun j => by
    by_cases h : j = 4
    · subst h
      rw [Function.update_self, ended_four, h4, hr 4 (by decide), e4, e0]
      have := div_mul_cancel₀ (1 : ℝ) den.ne'
      unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination this
    · rw [Function.update_of_ne h]
      by_cases h3 : j = 3
      · rw [h3, ended_lead, hx]
      · rw [ended_foll h3 h, hr j h3]
  rw [← ya]
  refine hush_move ⟨move_act (by positivity) ((div_le_one den).2 (by linarith)) ex, ?_, ?_⟩
  · show |(x 3).1| < _; rw [hx]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  · show |(ended 3).1| < _; rw [ended_lead]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num

/-- **The look of the leader**: it gets the target `(1/2, deep)`, a quiet event. -/
theorem to_sideways (q : ℝ) : Hush tint q 3 (ended, aims (0, deep)) (ended, aims (1 / 2, deep)) := by
  have ho : Odd 7 := by decide
  have w : |(ended 3).1| < 2 / 5 := by rw [ended_lead]; show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have ea : ∀ j : Fin 7, j ≠ 3 → aims (1 / 2, deep) j = aims (0, deep) j := fun j h3 => by
    by_cases h : j = 4
    · rw [h, aims_four, aims_four]
    · rw [aims_foll _ h3 h, aims_foll _ h3 h]
  obtain ⟨Q, hQ⟩ := sight_ex ended tint 3 (ended 3).2
  obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (facts_of (by norm_num) ended_cells hQ)
  have es := ended_held.break ho le_rfl (by rw [half_seven]; norm_num) ended_cells hQ hs
  have E := look_full (q := q) (y := aims (0, deep)) (by rw [aims_lead, ended_lead]) hQ hs
  have eu : Function.update (aims (0, deep)) 3 (s.1, s.2 + (ended 3).2) = aims (1 / 2, deep) := funext fun j => by
    by_cases h : j = 3
    · rw [h, Function.update_self, aims_lead, es, ended_lead]; exact Prod.ext rfl (zero_add _)
    · rw [Function.update_of_ne h, ea j h]
  rw [eu] at E
  refine ⟨⟨E, w, w⟩, fun i hi => ?_⟩
  by_cases h : i = 3
  · rw [h]; exact ended_views.2.2
  · exact absurd (ea i h) hi

/-- **An admitted run from idle robots with a last view of a robot not at home**, `n = 7`, three colours, `δ ≤ 1/100` of the spacing.  From the
level row with the leader at `3/5`: at `s` the run is framed and `Dropped`; at `a < t` a far follower is called; `Quiet` holds up to `t'`, so also
up to `t < t'`; at `t` and at `t'` the follower `4` has a last view and is not at home.  At `t` the leader rests on `(0, deep)`, at `t'` it has the
target `(1/2, deep)`.  These are all hypotheses of `SevenRestingView.resting_view_ends` at `t`, and of `SevenPendingQuiet.pending_quiet_ends`, in the
case of a target sideways, at `t'`. -/
theorem quiet_instance (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run tint_twice δ, EAdmitted (axesAt δ) (World tint_twice).1 r ∧ ∃ s a t t', s ≤ a ∧ a < t ∧ t < t' ∧
      Framed 1 0 (r.posAt s) (aimAt r s) ∧ Dropped r 1 0 0 s ∧ FarCall r 1 0 0 a ∧ SevenHeightFinal.Quiet r 1 0 s t' ∧
      (placesAt r 1 0 t = ended ∧ aimsAt r 1 0 t = aims (0, deep)) ∧ (placesAt r 1 0 t' = ended ∧ aimsAt r 1 0 t' = aims (1 / 2, deep)) := by
  obtain ⟨-, -, -, -, d1, d2⟩ := deep_numbers
  have ho : Odd 7 := by decide
  have h01 : tint 0 ≠ tint 1 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  have r6 : rk (palette tint) (tint 6) = 3 := by decide
  have s6 : seat 6 = 3 := by unfold seat; show ((6 : ℕ) : ℝ) - 3 = 3; norm_num
  have row6 : rowOf tint deep 6 = deep - 7 / 2 := by unfold rowOf row; rw [r6]; push_cast; ring
  have B3 : sunk deep ∅ 3 = (1 * (Real.cos (3 * tau) / 3), 0) := pos_l
  have O3 : sunk deep Finset.univ 3 = (1 * (Real.cos (3 * tau) / 3), 0) := pos_l
  obtain ⟨n1, -, -, -, -, -, -, -⟩ := numbers
  have n0 : Real.cos (3 * tau) / 3 < 1 / 3 := by have := deep_numbers; linarith [this.1, this.2.1]
  have w3 : |(sunk deep ∅ 3).1| < 2 / 5 := by
    rw [B3]; show |1 * (Real.cos (3 * tau) / 3)| < _; rw [one_mul, abs_of_pos n1]; linarith
  have c0 : Cells (sunk deep ∅) (Equiv.refl _) := by
    rw [show sunk deep ∅ = level (1 * (Real.cos (3 * tau) / 3), 0) from (level_eq deep _).symm]
    exact level_cells (by show |1 * (Real.cos (3 * tau) / 3)| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)
  have l0 : Leads (sunk deep ∅) 0 3 := leads_of ho (by linarith)
  have drop : SevenRowRest.Drop (sunk deep ∅) (sunk deep Finset.univ) 0 := by
    refine ⟨fun l h => ?_, fun f hf => ?_⟩
    · obtain rfl := lead_one (by norm_num) c0 h l0
      exact ⟨by rw [B3], by rw [O3]⟩
    · have hne : f ≠ 3 := (inner_ne ho (by norm_num) c0 l0).1 hf
      by_cases h4 : f = 4
      · have a1 : sunk deep ∅ 4 = (seat 4, 0) := pos_a (by decide)
        have a2 : sunk deep Finset.univ 4 = (seat 4, 0) := pos_a (by decide)
        rw [h4, a1, a2]; norm_num
      · have a1 : sunk deep ∅ f = (seat f, 0) := pos_out hne h4 (Finset.notMem_empty _)
        have a2 : sunk deep Finset.univ f = (seat f, deep) := pos_in hne h4 (Finset.mem_univ _)
        rw [a1, a2]
        exact ⟨by show (0 : ℝ) - 1 / 10 ≤ deep; linarith, by show deep ≤ (0 : ℝ); linarith, le_rfl⟩
  obtain ⟨r₁, s, g₁, F₁, m₁⟩ := reach_dropped (tw := tint_twice) h01 ⟨d1, d2⟩ h0 h1
  obtain ⟨x, y, H₁, hx, hr, h4, hy⟩ := to_served hq
  obtain ⟨r₂, a, g₂, E₂, m₂⟩ := chain_ext (R := Hush tint δ 3) h01 h0 (fun _ _ h => h.1.1) H₁ g₁ le_rfl F₁ m₁
  -- an event that changes nothing, so that the call is before the view
  have still : ∀ {r : Run tint_twice δ} {N : ℕ} {p}, Norm tint (r.state N) p → go tint_twice (r.state N) 1 (.compute (3 : Fin 7)) = r.state N :=
    fun {r N p} m => ev_nothing (r.state N) (halt 1) 3 fun b cf h => by rcases m.2 3 with ⟨h', -⟩ | h' <;> rw [h'] at h <;> cases h
  obtain ⟨r₃, g₃, E₃, st₃⟩ := one (R := Hush tint δ 3) g₂ a 1 (.compute (3 : Fin 7)) (.inl (by rw [still m₂]))
  rw [still m₂] at st₃
  have E₁₃ := E₂.trans E₃
  obtain ⟨r₄, t, g₄, E₄, m₄⟩ := chain_ext (R := Hush tint δ 3) h01 h0 (fun _ _ h => h.1.1) (.single (to_ended (q := δ) hx hr h4 hy)) g₃ E₁₃.le
    (by rw [E₁₃.old s le_rfl]; exact F₁) (by rw [st₃]; exact m₂)
  have E₁₄ := E₁₃.trans E₄
  obtain ⟨r₅, g₅, E₅, st₅⟩ := one (R := Hush tint δ 3) g₄ t 1 (.compute (3 : Fin 7)) (.inl (by rw [still m₄]))
  rw [still m₄] at st₅
  have E₁₅ := E₁₄.trans E₅
  obtain ⟨r₆, t', g₆, E₆, m₆⟩ := chain_ext (R := Hush tint δ 3) h01 h0 (fun _ _ h => h.1.1) (.single (to_sideways δ)) g₅ E₁₅.le
    (by rw [E₁₅.old s le_rfl]; exact F₁) (by rw [st₅]; exact m₄)
  have E := E₁₅.trans E₆
  obtain ⟨r, hr', st⟩ := fair_run g₆ t'
  have i1 := E₂.le
  have i2 := E₄.le
  have i3 := E₆.le
  have Vs : vis (r.state s) = (sunk deep ∅, sunk deep Finset.univ) := by rw [st s E.le, E.old s le_rfl, m₁.vis]
  have Va : vis (r.state a) = (x, y) := by
    rw [st a (by omega), E₆.old a (by omega), E₅.old a (by omega), E₄.old a (by omega), E₃.old a le_rfl, m₂.vis]
  have Vt : vis (r.state t) = (ended, aims (0, deep)) := by rw [st t (by omega), E₆.old t (by omega), E₅.old t le_rfl, m₄.vis]
  have Vt' : vis (r.state t') = (ended, aims (1 / 2, deep)) := by rw [st t' le_rfl, m₆.vis]
  have S : ∀ k, s ≤ k → k < t' → vis (r.state (k + 1)) = vis (r.state k) ∨ Hush tint δ 3 (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st k h'.le, st (k + 1) h']; exact E.step k h h'
  have near : ∀ k, s ≤ k → k ≤ t' → |((vis (r.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [Vs]; exact w3
    | succ k hk ih =>
      intro hT
      rcases S k hk hT with h | h
      · rw [h]; exact ih (by omega)
      · exact h.1.2.2
  refine ⟨r, hr', s, a, t, t', i1, by omega, by omega, ?_, ⟨?_, ?_⟩, ⟨(6 : Fin 7), ?_, ?_, .inl ?_⟩, fun u h h' => ⟨?_, fun i hi => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have : Fr (r.state s) := by rw [st s E.le, E.old s le_rfl]; exact F₁
    exact this
  · rw [places_vis, aims_vis, Vs]; exact drop
  · intro l h
    rw [places_vis, Vs] at h
    obtain rfl := lead_one (by norm_num) c0 h l0
    rw [places_vis, aims_vis, Vs]
    exact ⟨O3.trans B3.symm, w3⟩
  · rw [places_vis, Va]; show Inner 7 (x 6).1
    rw [hr 6 (by decide), ← ended_seat (j := 6) (by decide)]
    exact (inner_ne ho (by norm_num) ended_cells ended_leads).2 (by decide)
  · rw [places_vis, Va]; show 2 < |(x 6).1|; rw [hr 6 (by decide), s6]; show (2 : ℝ) < |3|; rw [abs_of_pos (by norm_num)]; norm_num
  · rw [aims_vis, Va]; show (y 6).2 < 0 - 1 / 10; rw [hy 6 (by decide), hr 6 (by decide)]; show rowOf tint deep 6 < _; rw [row6]; linarith
  · rw [places_vis]; exact no_wait ho (near u h h'.le)
  · rw [aims_vis, aims_vis] at hi
    rw [places_vis]
    rcases S u h h' with h | h
    · exact absurd (by rw [h]) hi
    · exact h.2 i hi
  · rw [places_vis, Vt]
  · rw [aims_vis, Vt]
  · rw [places_vis, Vt']
  · rw [aims_vis, Vt']

/-- **The hypotheses of `resting_view_ends` and of `pending_quiet_ends` hold together**, and both theorems apply to one run: the start of the run of
`quiet_instance` is over after `t` and after `t'` in a settled complete break. -/
theorem quiet_ends (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run tint_twice δ, EAdmitted (axesAt δ) (World tint_twice).1 r ∧ ∃ s a t t', s ≤ a ∧ a < t ∧ t < t' ∧
      Framed 1 0 (r.posAt s) (aimAt r s) ∧ Dropped r 1 0 0 s ∧ FarCall r 1 0 0 a ∧ SevenHeightFinal.Quiet r 1 0 s t' ∧
      (∀ u, u = t ∨ u = t' → Leads (placesAt r 1 0 u) 0 (3 : Fin 7) ∧ LastView tint (placesAt r 1 0 u) 4 ∧
        ¬ AtHome tint (placesAt r 1 0 u) (placesAt r 1 0 u (3 : Fin 7)).2 4 ∧
        ∃ v, u ≤ v ∧ Settled (placesAt r 1 0 v) (aimsAt r 1 0 v) ∧ Over r 1 0 v) ∧
      aimsAt r 1 0 t (3 : Fin 7) = placesAt r 1 0 t (3 : Fin 7) ∧
      (aimsAt r 1 0 t' (3 : Fin 7)).2 = (placesAt r 1 0 t' (3 : Fin 7)).2 ∧ (aimsAt r 1 0 t' (3 : Fin 7)).1 ≠ (placesAt r 1 0 t' (3 : Fin 7)).1 := by
  obtain ⟨r, hr, s, a, t, t', i1, i2, i3, hF, hD, hC, hQ, ⟨p1, p2⟩, p3, p4⟩ := quiet_instance h0 h1
  have ho : Odd (World tint_twice).1.n := by show Odd 7; decide
  have hn : 7 ≤ (World tint_twice).1.n := le_refl 7
  have h2 := two_cols tint_twice (by decide)
  obtain ⟨v1, v2, v3⟩ := ended_views
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 * ((palette (World tint_twice).1.col).card : ℝ) + 4 ≤ N * min (δ / 1) (1 / 10) := by
    have hm : 0 < min (δ / 1) (1 / 10 : ℝ) := lt_min (by rw [div_one]; exact h0) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_ge ((3 * ((palette (World tint_twice).1.col).card : ℝ) + 4) / min (δ / 1) (1 / 10))
    exact ⟨N, (div_le_iff₀ hm).1 hN⟩
  have z : ∀ {Z : ℝ}, ended 3 = (0, Z) → Z = deep := fun h => by rw [ended_lead] at h; exact (congrArg Prod.snd h).symm
  refine ⟨r, hr, s, a, t, t', i1, i2, i3, hF, hD, hC, hQ, ?_, by rw [p1, p2, aims_lead, ended_lead], by rw [p3, p4, aims_lead, ended_lead],
    by rw [p3, p4, aims_lead, ended_lead]; norm_num⟩
  rintro u (rfl | rfl)
  · refine ⟨by rw [p1]; exact ended_leads, by rw [p1]; exact v1, by rw [p1, ended_lead]; exact v2, ?_⟩
    obtain ⟨Z, -, hZ, h⟩ := SevenRestingView.resting_view_ends h0 hr ho hn h2 hF hD i1 hC i2 (hQ.sub i3.le) (l := (3 : Fin 7)) (i := (4 : Fin 7))
      (by rw [p1]; exact ended_leads) (by decide) (by rw [p1]; exact v1)
    rw [p1] at hZ
    obtain rfl := z hZ
    obtain ⟨-, h⟩ := h (by rw [p1, p2, aims_lead, ended_lead]) (by rw [p1]; exact v2)
    obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (1 + (1 + (1 + N + N))) u
    obtain ⟨v, h3, -, h4⟩ := h N T hN hT
    exact ⟨v, h3, h4⟩
  · refine ⟨by rw [p3]; exact ended_leads, by rw [p3]; exact v1, by rw [p3, ended_lead]; exact v2, ?_⟩
    obtain ⟨Z, -, hZ, h, -⟩ := SevenPendingQuiet.pending_quiet_ends h0 hr ho hn h2 hF hD i1 hC (i2.trans i3) hQ (l := (3 : Fin 7)) (i := (4 : Fin 7))
      (by rw [p3]; exact ended_leads) (by rw [p3]; exact v1)
    rcases h with h | ⟨-, -, h⟩
    · rw [p3, p4, aims_lead, ended_lead] at h
      exact absurd (congrArg Prod.fst h) (by norm_num)
    · obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (1 + (1 + N + N)) u
      obtain ⟨v, h3, -, h4⟩ := h N T hN hT
      exact ⟨v, h3, h4⟩

end final

/-! ## The step from a resting leader to a target sideways, for every run -/

section general

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t a : ℕ}

/-- **The leader leads at every time after the row**, for odd `n ≥ 7`: with this, `SevenPendingQuiet.resting_then_pending` gives all hypotheses of
`pending_quiet_ends` at `t + 1`. -/
theorem leads_on (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) {l : Fin w.1.n} {u : ℕ} (hl : Leads (placesAt r α c t) 0 l) (ht : s ≤ t)
    (hu : s ≤ u) : Leads (placesAt r α c u) 0 l := by
  obtain ⟨e, l', -, h, -⟩ := SevenColumnHeight.run_held hδ hr ho hn h2 hFr hD
  obtain ⟨hc, hl', -⟩ := h t ht
  obtain rfl := lead_one (by omega) hc hl hl'
  exact (h u hu).2.1

/-- **A resting leader at a last view of a robot not at home, that looks next**: at `t + 1` the leader leads, its target is beside the middle column,
and the start ends in a settled complete break within `2 + 2 N` epochs from `t + 1`. -/
theorem sideways_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hil : i ≠ l) (hV : LastView w.1.col (placesAt r α c t) i)
    (hy : aimsAt r α c t l = placesAt r α c t l) (hH : ¬ AtHome w.1.col (placesAt r α c t) (placesAt r α c t l).2 i) (hk : r.Looks t l) :
    Leads (placesAt r α c (t + 1)) 0 l ∧ (aimsAt r α c (t + 1) l).1 ≠ 0 ∧
      ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + N + N)) (t + 1) T →
        ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u := by
  obtain ⟨b1, b2, -, -, b5, b6⟩ := SevenPendingQuiet.resting_then_pending hδ hr ho hn h2 hFr hD ha hC hat hO hl hil hV hy hH hk
  have hl' := leads_on hδ hr ho hn h2 hFr hD (u := t + 1) hl (by omega) (by omega)
  refine ⟨hl', b6, ?_⟩
  obtain ⟨Z, -, -, h, -⟩ := SevenPendingQuiet.pending_quiet_ends hδ hr ho hn h2 hFr hD ha hC (by omega) b1 hl' b2
  rcases h with h | ⟨-, -, h⟩
  · exact absurd (by rw [h]; exact b5) b6
  · exact h

end general

end SevenQuietInstance

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
