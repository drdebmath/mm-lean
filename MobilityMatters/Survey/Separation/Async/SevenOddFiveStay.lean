module

public import MobilityMatters.Survey.Separation.Async.SevenOddFiveLast
public import MobilityMatters.Survey.Separation.Async.SevenOddLevelTime

/-!
# Seventh revision, odd teams, five colours or more: the level of the final phase persists

Hub task 7626, continues task 7620.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The states and the argument are ours and are not in the paper.  No survey row is booked.

**The question.**  `SevenOddFiveLast` shows the state at the first time in the final phase (`SevenOddWrongCalls.LastPhase`): a level `Z`, and at most three followers off their rows for it.  Later events call more followers.  Can so many leave their rows that a robot reads another level?

**The answer: no, until the run is over** (`five_persist` for every odd `n ≥ 11` and five colours or more; `eleven_persist` for eleven robots and five colours).  From the first time `u` in the final phase on, and up to the first time at which the run is over (this time included), at most **four** followers are off their rows for the same `Z`.
So whatever robot is left out, a good view, a pattern of last signals and a service of the leader have the level `Z` only (`OnlyLevel`).

**The join** (`firstLast_persist`): at the time `u` of `SevenOddLevelTime.FirstLast` every pattern is `M = Z - 1/2`.  So for these teams the case `ρ + 9/10 ≤ M` of `SevenOddLevelTime.first_pattern` does not occur, `Z` is fixed, and the level persists.  `goal_or_persist` puts this into the time bound of `SevenOddLevelTime.goal_or_last`.

## Why four are enough

One invariant (`Stays`) is closed under every event: a move (`Stays.move`), a *Look* of a follower (`Stays.foll`), a *Look* of the leader (`Stays.lead`).  All levels that are read are `Z`, by `view_one` and `pattern_one`, as long as at most four followers are off their rows; so the invariant can use this at each step.
* **Before a wrong call** (`Before`) the followers are in one of two phases (`Fo`).  Either one follower farther out than `1` is still above its row, and the others that far out rest: with the two next to the middle, three.  This follower spoils each last signal for the others.  Or no follower is above its row; then a last signal lets a
follower go down only if it has the leader's colour and is closest to the middle among these.  There are at most two such followers, and two next to the middle: four.
* **A wrong call** (the leader is at a signal point for a rank that is not the right one) can add one more.  A leader on a ray of the signals under `Z` makes only right calls.  To leave the rays it needs a reason, and the reason is a follower that pays (`Safe`): one that spoils the call, or that rests again and is not counted any more.
Otherwise at most three followers were off their rows (`Ld`).  So there are four at most again (`Before.wrong`).
* **After a wrong call** (`Gone`) the leader is not inside the circle of the signals and goes outwards, or it is more than `1/3` below the level.  It gives no signal again but the one at the point where it is, and never comes back to the middle column.  So no other follower gets a new target.
* **A complete break is settled** (`Bas.settled`): a leader goes to `2/5` or beyond only when some follower stays more than `1/10` below it (`Cap`), or when it is below all targets.  So rule W acts only in a run that is over.

## Status

`Run` below: `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, `NoBig` (besides the robots of any one colour there are seven more).  `Drop`: a frame and `Dropped` at `t₀`, the leader `l` on the middle base at `t₀`, `t₀ ≤ u`, `SevenOddLevelLost.Early` from `t₀` up to `u`, `LastPhase` at `u`.  `Fix`: the facts on columns, colours and the leader that hold at all times of a run.

| Statement | Status | Hypotheses |
|---|---|---|
| `fiveStay_see`: a leader with a good view does not break | PROVED | odd `n ≥ 5`, cells, the leader on the middle base, no complete break, a good view |
| `fiveStay_low`: a break sideways has a reason | PROVED | the same with a view that is not good; the followers not all on one height; not from the distance `2/5` |
| `Fo.few`, `Stays.few`: at most four followers off their rows | PROVED | the state; `Fix` |
| `Stays.move`, `Stays.foll`, `Stays.lead`: one event keeps the state | PROVED | the state before; `Fix`; for a *Look* also `NoBig`, no complete break, and that the robot is at its target; for the leader also a positive least move |
| `Bas.settled` | PROVED | the bounds `Bas`; `Fix`; a complete break |
| `Stays.only`: only the level `Z` can be read | PROVED | the state; `Fix`; `NoBig` |
| `first_stays`: the first time in the final phase has the state | PROVED | `Run`, `Drop` |
| `Stays.step` | PROVED | `Run` (`n ≥ 5` is enough), a frame at `t₀` with the leader `l`, `t₀ ≤ t`, the run is not over at `t`, the state at `t` |
| `persist` (item (1), from a dropped row) | PROVED | `Run`, `Drop`; the conclusion at `t` is for runs that are not over from `u` up to and without `t` |
| `entry_persist` (item (1), from an entry) | PROVED | `Run`, an `Entry` at `s`, `Held` from `s` to `t₁`; the conclusion is for each `u` with `Early` up to `u` and `LastPhase` at `u`, and then as in `persist` |
| `five_persist` (item (1), five colours or more) | PROVED | as `entry_persist`, with odd `n ≥ 11` and at least five colours in place of `NoBig` |
| `eleven_persist` (the team of the task) | PROVED | as `entry_persist`, with `n = 11` and five colours in place of `NoBig` |
| `firstLast_persist` (item (2)) | PROVED | `Run`, `FirstLast` at `u` with the level `Z` |
| `goal_or_persist` | PROVED | odd `n ≥ 11`, `κ ≥ 5` colours, `0 < δ`, an admitted run, an `Entry` at `s`, `Held` from `s` to `t₁`, `K * epochs` epochs from `t₁` to `T` |
| that a run is over or at its goal some time after the first `LastPhase`; `PerSizeEnds 11 5` | OPEN | not treated here |
| that a run with four followers off their rows exists | OPEN in Lean | seen in a simulation only, see below |

## Computation, not proof

Before the proof the rules were simulated (own program, equality modulo a 60-bit prime, order in long doubles) from planted states `LastRows`, which need not be reached by a run.  For `n = 11` and five colours: 1,211,226 runs with 65.65 million events; for `n = 13` and five colours: 204,295 runs with 14.16 million events.
At most four followers were off their rows, four did occur, and no robot read another level.  No theorem here uses these numbers.

## Limits

Nothing is said about how long the final phase lasts, or that it ends, and nothing about times after the first one at which the run is over.  `Entry`, `Held`, `Early` and `LastPhase` are hypotheses on the run, and `LastPhase` may never come; no example run is given.  `NoBig` is a condition on the team: it holds for all teams with five colours or more.
For the teams without it, all of them with four colours or fewer, nothing is said here.
-/

@[expose] public section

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

namespace SevenOddFiveStay

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff on_col same_col sig_facts sig_dec sig_up offs_mid own_mid mix_abs)
open SevenSpanMid (rr row_eq rr_one rr_col Gd Pat Mv pat_of sound_step LastSig)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Dn rad Brk Sd lead_see)
open SevenOddEnter (Entry Held)
open SevenOddWrongCalls (LastPhase)
open SevenRowRest (Dropped)
open SevenColumnHeight (Geo Team' geo hts Under FixedAt under_of fixed_of col_dist)
open SevenOddLevelLost (Early quiet fixed rests)
open SevenOddFiveLast (NoBig noBig_five atDist mem_atDist atDist_two LastRows view_one pattern_one first_lastRows)
open SevenOddLevelTime (FirstLast LevelAt)

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {z : ℝ × ℝ} {ρ : ℝ}

/-- **A leader with a good view does not break**: one *Look* is a homecoming or acts by the good view.  `SevenOddHeld.lead_see` leaves open that it breaks as well. -/
theorem fiveStay_see (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hG : Snd col x l) (hT : Turn col x l ρ z) :
    ((x l).1 ≠ 0 ∧ ∃ V, (∀ j, j ≠ l → (x j).2 = V) ∧ |(x l).1| ≤ 2 / 5 ∧ (x l).2 = V + |(x l).1| / 4) ∨ Sd col x l z := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have ld : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hb => by
    obtain rfl := (base_odd ho).1 hb.1
    exact ⟨rfl, SevenSpan.lead_one hn hc hb hl⟩
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have stay : t = ((x l).1, 0) → z = x l := fun ht => by rw [hz, ht]; exact SevenSpan.way_self (x l) β
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · obtain ⟨h1, h3, b, l', hl', hne⟩ := (SevenSpan.home_iff hA).1 hH
    obtain ⟨rfl, rfl⟩ := ld hl'
    have := h3 0 l' hl
    rw [offs_mid] at this
    exact .inl ⟨hne, H + (x l').2, fun j hj => by linarith [h1 j (inn hj)], this.1.2, by linarith [this.2]⟩
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS⟩, hT⟩ | ⟨hno, -⟩
  swap
  · exfalso
    obtain ⟨c, hcK, hS⟩ := hG
    refine hno ⟨c, hcK, ?_⟩
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS
  right
  have hSnd := hG
  have hO : ¬ Outside 0 (x l).1 := (hS.1 0 hb0 _ (Finset.mem_insert_self _ _) hl.2).2
  have up : ∀ (Ξ : ℝ) j, signalFor col x 0 (Ξ + (x l).2) j =
      ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1, (sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).2 + (x l).2) :=
    fun Ξ j => sig_up _ _ _ _ _
  by_cases hz0 : z = x l
  · exact .inl hz0
  have nst : t ≠ ((x l).1, 0) := fun h => hz0 (stay h)
  -- the signal is not still to be obeyed
  have hlive : ∀ Ξ, (x l).1 ≠ 0 → Srv col x l Ξ → ∀ j, j ≠ l → Gd col x Ξ j := by
    rintro Ξ - ⟨-, -, -, -, hfs⟩ j hj
    rcases hfs j hj with h | h | ⟨d1, d2, d3⟩
    · exact .inl h
    · exact .inr h
    exfalso
    have rj := rk_pos (mem_palette col j)
    have hLive : Two.Live n (palette col) Q 0 ((x l).1, 0) (Ξ - (x l).2) := by
      refine ⟨_, hQ.mem hj, rk (palette col) (col j), ⟨?_, rj, rk_le _ _, own_mid _, (inn hj).foll, fun q hq _ _ hne => ?_⟩, ?_, ?_⟩
      · have := sig_up (n := n) (palette col).card (Ξ - (x l).2) (x j).1 (x l).2 (rk (palette col) (col j))
        rw [sub_add_cancel] at this
        have d3 : x l = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := d3
        rw [this] at d3
        refine Prod.ext (congrArg Prod.fst d3 :) ?_
        have := congrArg Prod.snd d3
        simp only at this
        show (0 : ℝ) = (sig n (palette col).card 0 (Ξ - (x l).2) (x j).1 (rk (palette col) (col j))).2
        linarith
      · obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
        rcases hfs g hg with h | h | ⟨-, -, h⟩
        · exact SevenSpanMid.of_gd (.inl h)
        · exact SevenSpanMid.of_gd (.inr h)
        · exfalso
          refine hne ?_
          have := (sig_dec ho (on_col hc (inn hg)) (inn hg).foll (on_col hc (inn hj)) (inn hj).foll
            (rk_pos (mem_palette col g)) (rk_le _ _) rj (rk_le _ _) (h.symm.trans d3)).1
          rw [same_col hc (inn hg) (inn hj) this]
      · show row _ _ < (x j).2 - (x l).2
        rw [row_eq] at d1; unfold row; linarith
      · show (x j).2 - (x l).2 ≤ _; linarith
    have hT' := hT
    unfold Three.LeaderStep at hT'
    rw [hTq] at hT'
    rcases hT' with ⟨-, ht⟩ | ⟨hno, -⟩
    · exact nst ht
    · exact hno ⟨_, hLive⟩
  refine .inr ⟨hlive, ?_⟩
  have hgood : ∃ Ξ, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ ∨
      ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
    by_cases h0 : (x l).1 = 0
    · obtain ⟨-, Ξ, ⟨-, hg, -⟩ | h⟩ := hS
      · refine ⟨Ξ, .inr fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
        rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
        obtain rfl := (base_odd ho).1 hb
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · exact (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
            ((congrArg Prod.fst e').symm.trans h0)
        · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
          exact inn hg 0 hb0 hw
      · exact ⟨Ξ, .inl h⟩
    · obtain ⟨-, Ξ, hSrv⟩ := SevenOdd.seen_off ho hn hc hl h0 hSnd
      refine ⟨Ξ - (x l).2, .inr fun q hq _ => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact SevenSpanMid.of_gd (hlive Ξ h0 hSrv j hj)
  rcases sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, ht⟩
  · exact absurd ht nst
  · refine .inl ⟨_, pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP,
      fun h0 => ⟨β, b0, b1, ?_⟩⟩
    rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
    · rw [hz, ht, sub_add_cancel]
    · exact absurd (.inl h0) h
  · have hgd := (SevenSpanMid.serves ho hn hc hl hQ hSv).1
    have hrow : ∀ {j}, Right (palette col) Ξ (lower (x l).2 x j, col j) → (x j).2 = rowOf col (Ξ + (x l).2) j := fun {j} h => by
      have h : (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j)) := h
      rw [row_eq]; unfold row at h; linarith
    refine .inr ⟨Ξ + (x l).2, hgd, β, b0, b1, ?_⟩
    rcases ht with ⟨-, ⟨⟨h0, h0'⟩, ⟨-, q, hq, hTd, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨h00, ⟨-, q, hq, hTd, ⟨s, s0, s1, s2⟩, ht⟩ | ⟨hno, ht⟩⟩⟩ | ⟨hnR, ht⟩
    · left
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      refine ⟨h0, by rw [← h0', zero_add], j, hj, ?_⟩
      rw [hz, ht, up]
      unfold partWay onWay
      refine Prod.ext ?_ ?_ <;> simp only
      · rw [h0]
      · rw [← h0']; ring
    · exact absurd ht nst
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have s1 : (x l).1 - 0 = _ := s1
      have hx : x l = onWay 0 (Ξ + (x l).2) (signalFor col x 0 (Ξ + (x l).2) j) s := by
        rw [up]; unfold onWay
        refine Prod.ext ?_ ?_ <;> simp only
        · linarith
        · linear_combination s2
      by_cases h0 : (x l).1 = 0
      · exfalso
        have hne := (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
        rw [h0, sub_self, sub_zero] at s1
        exact (mul_ne_zero s0.ne' hne) s1.symm
      · refine .inr (.inl ⟨h0, j, hj, s, s0, hx, ?_⟩)
        rw [hz, ht, up]
    · refine .inr (.inr ⟨fun q hq _ hx => ?_, by rw [hz, ht]⟩)
      by_contra hr
      refine hno ⟨_, hQ.mem hq, ⟨(inn hq).foll, own_mid _, fun h => hr (hrow h)⟩, 1, one_pos, ?_, ?_⟩
      · rw [up] at hx
        have := congrArg Prod.fst hx
        simp only at this
        rw [one_mul, ← this]
      · rw [up] at hx
        have := congrArg Prod.snd hx
        simp only at this
        linarith
    · refine .inr (.inr ⟨fun q hq h0 hx => ?_, by rw [hz, ht]⟩)
      exfalso
      obtain ⟨c1, c2, -, -, -⟩ := sig_facts ho (on_col hc (inn hq)) (inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) (Ξ + (x l).2)
      have hx' : x l = sig n (palette col).card 0 (Ξ + (x l).2) (x q).1 (rk (palette col) (col q)) := hx
      rw [← hx'] at c1 c2
      refine hnR ⟨⟨fun q hq hf _ => ?_, ?_, ?_, fun h => absurd h h0⟩, fun b hb hne => absurd ((base_odd ho).1 hb) hne⟩
      · rw [hTq] at hq; exact hSv.1 q hq hf
      · show (0 : ℝ) ≤ Ξ; linarith
      · show |(x l).1 - 0| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2
        rw [sq_abs]; nlinarith

/-- **A leader that breaks sideways, not from the distance `2/5`**: some follower is more than `3/4` lower, or all are far above. -/
theorem fiveStay_low (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hS' : ¬ Snd col x l) (hH : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V)
    (hT : Turn col x l ρ z) (h25 : |(x l).1| ≠ 2 / 5) (hz1 : z.1 ≠ (x l).1) :
    (∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) ∨ ∀ j, j ≠ l → (x l).2 + 2 * (palette col).card + 2 ≤ (x j).2 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd (fun j hj => by linarith [((SevenSpan.home_iff hA).1 hH').1 j (inn hj)]) (hH (H + (x l).2))
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS⟩, -⟩ | ⟨-, w, hBot, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS'
    rw [Length.sight_insert _ hQ rfl] at hS
    have h := Length.sound_down (-(x l).2) hS
    have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
      unfold Length.down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [back] at h
  rw [hTq] at hBot
  obtain ⟨⟨q₀, hq₀, -, hw₀⟩, hmin⟩ := hBot
  obtain ⟨j₀, hj₀, rfl⟩ := (hQ q₀).1 hq₀
  have hw₀ : (x j₀).2 - (x l).2 = w := hw₀
  have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (hQ.mem hj) (inn hj).foll
  unfold BreakAt at hB
  rw [offs_mid] at hB
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨hd, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd h h25
  · exact .inr fun j hj => by linarith [hw j hj]
  · exact .inl ⟨j₀, hj₀, by linarith [h.2]⟩
  · exact absurd (by rw [e1, ht]; simp) hz1

end look

/-! ## The state -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {Z ρ : ℝ}

/-- Follower `j` is below the height `q` and comes above it only by a new target: it goes down from `q - 1/4` or lower, or `q` is a row and place and target are not above it. -/
def Cap (x y : Fin n → ℝ × ℝ) (Z : ℝ) (j : Fin n) (q : ℝ) : Prop :=
  ((y j).2 ≤ (x j).2 ∧ (x j).2 ≤ q - 1 / 4) ∨ ((x j).2 ≤ q ∧ (y j).2 ≤ q ∧ ∃ k : ℕ, q = Z - 1 / 2 - k)

/-- **Bounds, and what makes a complete break a settled one.** -/
structure Bas (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop where
  lo : ∀ j, j ≠ l → Z - (palette col).card - 3 / 4 ≤ (x j).2 ∧ Z - (palette col).card - 3 / 4 ≤ (y j).2
  wd : ∀ j, j ≠ l → (y j).2 ≤ (x j).2 ∨ ∃ k : ℕ, Z - 1 / 2 - k - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Z - 1 / 2 - k ∧ (y j).2 ≤ Z - 1 / 2 - k
  side : 0 ≤ (x l).1 * (y l).1
  far : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ((∃ j, j ≠ l ∧ ∃ q < (x l).2 - 1 / 10, Cap x y Z j q) ∨
    (|(y l).1| = 2 / 5 ∧ (x l).2 ≤ Z - (palette col).card - 3 / 4)))

/-- `j` is a follower of the leader's colour, and closest to the middle column among these. -/
def Cl (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l j : Fin n) : Prop := rr col j = rr col l ∧ ∀ g, g ≠ l → rr col g = rr col l → |(x j).1| ≤ |(x g).1|

/-- **The followers in the final phase.**  Those next to the middle are not above their rows.  Either one follower `i` farther out is still above its row, and all others farther out rest on their rows; or no follower is above its row, and all rest there but those next to the middle and the closest ones of the leader's colour. -/
structure Fo (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop where
  one : ∀ j, j ≠ l → |(x j).1| = 1 → (x j).2 ≤ rowOf col Z j ∧ (y j).2 ≤ rowOf col Z j
  ph : (∃ i, i ≠ l ∧ |(x i).1| ≠ 1 ∧ rowOf col Z i < (x i).2 ∧ rowOf col Z i ≤ (y i).2 ∧ ∀ j, j ≠ l → j ≠ i → |(x j).1| ≠ 1 → Dn col x y Z j) ∨
    ∀ j, j ≠ l → ((x j).2 ≤ rowOf col Z j ∧ (y j).2 ≤ rowOf col Z j) ∧ (|(x j).1| ≠ 1 → ¬ Cl col x l j → Dn col x y Z j)

/-- The leader is more than `1/3` below the level, and stays there: it reaches no signal point. -/
def Low (Z : ℝ) (a b : ℝ × ℝ) : Prop := a.2 < Z - 1 / 3 ∧ b.2 < Z - 1 / 3

/-- Outwards on one height. -/
def Hor (a b : ℝ × ℝ) : Prop := b.2 = a.2 ∧ 0 ≤ a.1 * b.1 ∧ |a.1| ≤ |b.1|

/-- A follower of the leader's colour that is below its row does not come back to it. -/
def Pn (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop :=
  ∀ j, j ≠ l → rr col j = rr col l → (x j).2 < rowOf col Z j → (y j).2 < rowOf col Z j

/-- **The follower that pays for a wrong call.**  It is below its row and stays there; or it is next to the middle, has not the leader's colour, and does not leave its row any more. -/
def Safe (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) (c : Fin n) : Prop :=
  c ≠ l ∧ ((rr col c = rr col l ∧ (x c).2 < rowOf col Z c ∧ (y c).2 < rowOf col Z c) ∨
    (rr col c ≠ rr col l ∧ |(x c).1| = 1 ∧ (((x c).2 < rowOf col Z c ∧ (y c).2 ≤ rowOf col Z c) ∨ Dn col x y Z c)))

/-- Place and target of the leader are on one ray of the signals under `Z`. -/
def Ray (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) (a b : ℝ × ℝ) : Prop :=
  ∃ q, q ≠ l ∧ ∃ t t', (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ t' ∧ t' ≤ 1) ∧ a = onWay 0 Z (signalFor col x 0 Z q) t ∧ b = onWay 0 Z (signalFor col x 0 Z q) t'

/-- All followers outside a set of at most `N` rest on their rows. -/
def But (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) (B : Finset (Fin n)) (N : ℕ) : Prop :=
  B.card ≤ N ∧ ∀ j, j ≠ l → j ∉ B → Dn col x y Z j

/-- **The leader before a wrong call**: on a ray; or outwards not below the level; or some follower is `Safe`; or low; or outwards, with at most three followers off their rows. -/
def Ld (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop :=
  Ray col x l Z (x l) (y l) ∨ (Hor (x l) (y l) ∧ Z ≤ (x l).2) ∨
    (Z - 1 / 3 ≤ (x l).2 ∧ (∃ c, Safe col x y l Z c) ∧ (Hor (x l) (y l) ∨ ((x l).1 = 0 ∧ (y l).1 = 0 ∧ (y l).2 ≤ (x l).2))) ∨
    Low Z (x l) (y l) ∨ (0 < (x l).1 * (y l).1 ∧ Hor (x l) (y l) ∧ Z - 1 / 3 ≤ (x l).2 ∧ ∃ B, But col x y l Z B 3)

/-- **Before a wrong call.** -/
def Before (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop :=
  Fo col x y l Z ∧ (Low Z (x l) (y l) ∨ Pn col x y l Z) ∧ Ld col x y l Z

/-- **The leader has left for ever**: beside the middle column, low, or far, or outwards and not inside the circle of the signals; on the circle it is at a signal point for a wrong rank of a follower that is counted. -/
def Gone (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop :=
  0 < (x l).1 * (y l).1 ∧ ∃ B, But col x y l Z B 4 ∧ (Low Z (x l) (y l) ∨ (2 / 5 ≤ |(x l).1| ∧ 2 / 5 ≤ |(y l).1|) ∨
    (Hor (x l) (y l) ∧ 1 / 9 ≤ rad Z (x l) ∧ (rad Z (x l) = 1 / 9 → ∃ T ∈ B, T ≠ l ∧ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ k ≠ rr col T ∧
      x l = sig n (palette col).card 0 Z (x T).1 k)))

/-- **The state of the final phase** for the level `Z`. -/
def Stays (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop := Bas col x y l Z ∧ (Before col x y l Z ∨ Gone col x y l Z)

/-! ## Numbers -/

theorem rank_le {M p : ℝ} {k r : ℕ} (h1 : M - k - 1 / 4 ≤ p) (h2 : p ≤ M - r) : (r : ℝ) ≤ k := by
  have h : (r : ℝ) < k + 1 := by linarith
  have h : r < k + 1 := by exact_mod_cast h
  exact_mod_cast Nat.lt_succ_iff.1 h

theorem rank_lt {k r : ℕ} (h : (k : ℝ) < r) : (k : ℝ) + 1 ≤ r := by
  have h : k < r := by exact_mod_cast h
  exact_mod_cast h

theorem mix_le {a b c β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a ≤ c) (h' : b ≤ c) : a + β * (b - a) ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h), mul_nonneg b0 (sub_nonneg.2 h')]

theorem mix_ge {a b c β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : c ≤ a) (h' : c ≤ b) : c ≤ a + β * (b - a) := by
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h), mul_nonneg b0 (sub_nonneg.2 h')]

theorem mix_lt {a b c β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a < c) (h' : b < c) : a + β * (b - a) < c := by
  have := mix_le b0 b1 (le_max_left a b) (le_max_right a b)
  exact this.trans_lt (max_lt h h')

/-- From below, with a target not above: still below, or arrived. -/
theorem mix_arr {a b c β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a < c) (h' : b ≤ c) : a + β * (b - a) < c ∨ (a + β * (b - a) = c ∧ b = c) := by
  rcases h'.lt_or_eq with h' | rfl
  · exact .inl (mix_lt b0 b1 h h')
  · rcases (mix_le b0 b1 h.le le_rfl).lt_or_eq with h1 | h1
    · exact .inl h1
    · exact .inr ⟨h1, rfl⟩

theorem mix_arr' {a b c β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : c < a) (h' : c ≤ b) : c < a + β * (b - a) ∨ (a + β * (b - a) = c ∧ b = c) := by
  rcases mix_arr (a := -a) (b := -b) (c := -c) b0 b1 (by linarith) (by linarith) with h1 | ⟨h1, h3⟩
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

theorem row_le (col : Fin n → Fin m) (Z : ℝ) (j : Fin n) : rowOf col Z j ≤ Z - 3 / 2 := by rw [row_eq]; linarith [rr_one col j]

/-! ## Few followers are off their rows -/

theorem cl_two (C : Fix col x y e l) : (Finset.univ.filter fun j => j ≠ l ∧ Cl col x l j).card ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun j => j ≠ l ∧ Cl col x l j) with h | ⟨g, hg⟩
  · rw [h]; simp
  · obtain ⟨-, g1, g2, g3⟩ := Finset.mem_filter.1 hg
    refine (Finset.card_le_card fun j hj => ?_).trans (atDist_two C |(x g).1|)
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hj
    exact mem_atDist.2 ⟨h1, le_antisymm (h3 g g1 g2) (g3 j h1 h2)⟩

/-- The followers next to the middle, and the closest ones of the leader's colour. -/
def Gs (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) : Finset (Fin n) := atDist x l 1 ∪ Finset.univ.filter fun j => j ≠ l ∧ Cl col x l j

theorem gs_four (C : Fix col x y e l) : (Gs col x l).card ≤ 4 := (Finset.card_union_le _ _).trans (Nat.add_le_add (atDist_two C 1) (cl_two C))

theorem not_gs (hj : j ≠ l) (h : j ∉ Gs col x l) : |(x j).1| ≠ 1 ∧ ¬ Cl col x l j := by
  simp only [Gs, Finset.mem_union, mem_atDist, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at h
  exact ⟨h.1 hj, h.2 hj⟩

theorem Fo.few (F : Fo col x y l Z) (C : Fix col x y e l) : ∃ B, But col x y l Z B 4 := by
  rcases F.ph with ⟨i, -, -, -, -, h⟩ | h
  · refine ⟨insert i (atDist x l 1), (Finset.card_insert_le _ _).trans (by have := atDist_two C 1; omega), fun j hj hB => ?_⟩
    simp only [Finset.mem_insert, mem_atDist, not_or, not_and] at hB
    exact h j hj hB.1 (hB.2 hj)
  · exact ⟨Gs col x l, gs_four C, fun j hj hB => (h j hj).2 (not_gs hj hB).1 (not_gs hj hB).2⟩

/-- **At most four followers are off their rows.** -/
theorem Stays.few (S : Stays col x y l Z) (C : Fix col x y e l) : ∃ B, But col x y l Z B 4 := by
  rcases S.2 with h | ⟨-, B, h, -⟩
  · exact h.1.few C
  · exact ⟨B, h⟩

theorem But.dn {B : Finset (Fin n)} (h : But col x y l Z B 4) (H : NoBig col) : ∃ f g, f ≠ l ∧ g ≠ l ∧ Dn col x y Z f ∧ Dn col x y Z g ∧ rr col f ≠ rr col g := by
  obtain ⟨f, g, hf, hg, hr⟩ := H.two (insert l B) ((Finset.card_insert_le _ _).trans (by have := h.1; omega)) l
  rw [Finset.mem_insert, not_or] at hf hg
  exact ⟨f, g, hf.1, hg.1, h.2 f hf.1 hf.2, h.2 g hg.1 hg.2, hr⟩

/-- **A complete break is settled.** -/
theorem Bas.settled (A : Bas col x y l Z) (C : Fix col x y e l) (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ Z - (palette col).card - 3 / 4 := by
    rcases A.bk (.inl h1.le) with h' | ⟨-, ⟨j, hj, q, hq, h'⟩ | h'⟩
    · exact absurd (A.far h1.ge) (not_le.2 h')
    · have := h3 j (C.inn hj)
      rcases h' with h' | h' <;> linarith [h'.1, h'.2]
    · exact h'
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [key.2, (A.lo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).2]

/-! ## Moves -/

theorem Mv.co (h : Mv x y x') (j : Fin n) : ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ x' j = partWay (x j) (y j) β ∧ (x' j).1 = (x j).1 + β * ((y j).1 - (x j).1) ∧ (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by
  obtain ⟨β, b0, b1, h⟩ := h j
  exact ⟨β, b0, b1, h, by rw [h]; rfl, by rw [h]; rfl⟩

theorem dn_move (h : Mv x y x') (hD : Dn col x y Z j) : Dn col x' y Z j := by
  obtain ⟨β, -, -, -, e1, e2⟩ := Mv.co h j
  have : x' j = x j := by rw [hD.1] at e1 e2; exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)
  unfold Dn; rw [this]; exact hD

theorem But.move {B : Finset (Fin n)} {N : ℕ} (h : But col x y l Z B N) (hM : Mv x y x') : But col x' y l Z B N := ⟨h.1, fun j a b => dn_move hM (h.2 j a b)⟩

theorem Bas.move (A : Bas col x y l Z) (h : Mv x y x') : Bas col x' y l Z := by
  have cap : ∀ {j q}, Cap x y Z j q → Cap x' y Z j q := fun {j q} hc => by
    obtain ⟨β, b0, b1, -, -, e2⟩ := Mv.co h j
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by rw [e2]; exact mix_ge b0 b1 h1 le_rfl, by rw [e2]; exact mix_le b0 b1 h2 (h1.trans h2)⟩
    · exact .inr ⟨by rw [e2]; exact mix_le b0 b1 h1 h2, h2, h3⟩
  obtain ⟨β, b0, b1, -, e1, e2⟩ := Mv.co h l
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨γ, c0, c1, -, -, f2⟩ := Mv.co h j
    exact ⟨by rw [f2]; exact mix_ge c0 c1 (A.lo j hj).1 (A.lo j hj).2, (A.lo j hj).2⟩
  · obtain ⟨γ, c0, c1, -, -, f2⟩ := Mv.co h j
    by_cases hy : (y j).2 ≤ (x j).2
    · exact .inl (by rw [f2]; exact mix_ge c0 c1 hy le_rfl)
    · obtain ⟨k, h1, h2, h3⟩ := (A.wd j hj).resolve_left hy
      exact .inr ⟨k, by rw [f2]; exact mix_ge c0 c1 h1 (h1.trans (not_le.1 hy).le), by rw [f2]; exact mix_le c0 c1 h2 h3, h3⟩
  · rw [e1, show ((x l).1 + β * ((y l).1 - (x l).1)) * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) A.side) (mul_nonneg b0 (sq_nonneg _))
  · by_cases hc : 2 / 5 ≤ |(x l).1|
    · exact A.far hc
    by_contra hn
    have h1 := SevenOddHeld.abs_mix (X := (x l).1) (Y := (y l).1) b0 b1
    rw [← e1] at h1
    linarith [mix_lt b0 b1 (not_le.1 hc) (not_le.1 hn)]
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      rw [e1, (mix_abs (lt_of_le_of_ne A.side (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
      have := mix_lt (a := -|(x l).1|) (b := -|(y l).1|) (c := -(2 / 5)) b0 b1 (by linarith) (by linarith)
      linarith
    refine (A.bk hx').imp_right fun ⟨h1, h2⟩ => ?_
    have e : (x' l).2 = (x l).2 := by rw [e2, h1]; ring
    rw [e]
    exact ⟨h1, h2.imp_left fun ⟨j, hj, q, hq, hc⟩ => ⟨j, hj, q, hq, cap hc⟩⟩

theorem Hor.move {a b a' : ℝ × ℝ} {β : ℝ} (h : Hor a b) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e1 : a'.1 = a.1 + β * (b.1 - a.1)) (e2 : a'.2 = a.2 + β * (b.2 - a.2)) :
    Hor a' b ∧ a'.2 = a.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : a'.2 = a.2 := by rw [e2, h1]; ring
  refine ⟨⟨by rw [e, h1], ?_, ?_⟩, e⟩
  · rw [e1, show (a.1 + β * (b.1 - a.1)) * b.1 = (1 - β) * (a.1 * b.1) + β * b.1 ^ 2 by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) h2) (mul_nonneg b0 (sq_nonneg _))
  · rw [e1]; exact SevenOddHeld.abs_mix b0 b1 |>.trans (mix_le b0 b1 h3 le_rfl)

theorem Fo.move (F : Fo col x y l Z) (h : Mv x y x') (C : Fix col x y e l) (C' : Fix col x' y e l) : Fo col x' y l Z := by
  have cl : ∀ {j}, j ≠ l → (Cl col x' l j ↔ Cl col x l j) := fun {j} hj => by
    unfold Cl
    rw [C.same C' hj]
    exact and_congr_right fun _ => forall_congr' fun g => ⟨fun h hg => by have := h hg; rwa [C.same C' hg] at this, fun h hg => by rw [C.same C' hg]; exact h hg⟩
  have le : ∀ {j}, (x j).2 ≤ rowOf col Z j ∧ (y j).2 ≤ rowOf col Z j → (x' j).2 ≤ rowOf col Z j ∧ (y j).2 ≤ rowOf col Z j := fun {j} hj => by
    obtain ⟨β, b0, b1, -, -, e2⟩ := Mv.co h j
    exact ⟨by rw [e2]; exact mix_le b0 b1 hj.1 hj.2, hj.2⟩
  refine ⟨fun j hj h1 => le (F.one j hj (by rwa [C.same C' hj] at h1)), ?_⟩
  rcases F.ph with ⟨i, hi, i1, i2, i3, i4⟩ | hP
  · obtain ⟨β, b0, b1, -, -, e2⟩ := Mv.co h i
    rcases mix_arr' b0 b1 i2 i3 with hh | ⟨h1, h2⟩
    · exact .inl ⟨i, hi, by rwa [C.same C' hi], by rw [e2]; exact hh, i3, fun j hj hji h1 => dn_move h (i4 j hj hji (by rwa [C.same C' hj] at h1))⟩
    · have di : Dn col x' y Z i := rests C' hi (e2.trans h1) h2
      have all : ∀ j, j ≠ l → |(x j).1| ≠ 1 → Dn col x' y Z j := fun j hj h1 => by
        by_cases hji : j = i
        · rw [hji]; exact di
        · exact dn_move h (i4 j hj hji h1)
      refine .inr fun j hj => ⟨?_, fun h1 _ => all j hj (by rwa [C.same C' hj] at h1)⟩
      by_cases h1 : |(x j).1| = 1
      · exact le (F.one j hj h1)
      · have := all j hj h1; exact ⟨this.2.le, by rw [this.1]; exact this.2.le⟩
  · exact .inr fun j hj => ⟨le (hP j hj).1, fun h1 h2 => dn_move h ((hP j hj).2 (by rwa [C.same C' hj] at h1) fun h => h2 ((cl hj).2 h))⟩

theorem Safe.move {c : Fin n} (h : Safe col x y l Z c) (hM : Mv x y x') (C : Fix col x y e l) (C' : Fix col x' y e l) : Safe col x' y l Z c := by
  obtain ⟨hc, h⟩ := h
  obtain ⟨β, b0, b1, -, -, e2⟩ := Mv.co hM c
  refine ⟨hc, h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [e2]; exact mix_lt b0 b1 h2 h3, h3⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, by rwa [C.same C' hc], ?_⟩⟩
  rcases h3 with ⟨h3, h4⟩ | h3
  · rcases mix_arr b0 b1 h3 h4 with h5 | ⟨h5, h6⟩
    · exact .inl ⟨by rw [e2]; exact h5, h4⟩
    · exact .inr (rests C' hc (e2.trans h5) h6)
  · exact .inr (dn_move hM h3)

theorem Low.move {a b a' : ℝ × ℝ} {β : ℝ} (h : Low Z a b) (b0 : 0 ≤ β) (b1 : β ≤ 1) (e2 : a'.2 = a.2 + β * (b.2 - a.2)) : Low Z a' b :=
  ⟨by rw [e2]; exact mix_lt b0 b1 h.1 h.2, h.2⟩

theorem signal_same (C : Fix col x y e l) (C' : Fix col x' y' e l) (hj : j ≠ l) : signalFor col x' 0 Z j = signalFor col x 0 Z j := by
  unfold signalFor; rw [C.same C' hj]

/-- **A move keeps the state.** -/
theorem Stays.move (S : Stays col x y l Z) (h : Mv x y x') (C : Fix col x y e l) (C' : Fix col x' y e l) : Stays col x' y l Z := by
  obtain ⟨β, b0, b1, e0, e1, e2⟩ := Mv.co h l
  refine ⟨S.1.move h, ?_⟩
  rcases S.2 with ⟨F, hP, hL⟩ | ⟨hs, B, hB, hL⟩
  · refine .inl ⟨F.move h C C', hP.imp (fun h => h.move b0 b1 e2) fun hP j hj hr hx => ?_, ?_⟩
    · obtain ⟨γ, c0, c1, -, -, f2⟩ := Mv.co h j
      by_contra hy
      by_cases hx' : (x j).2 < rowOf col Z j
      · exact hy (hP j hj hr hx')
      · rw [f2] at hx
        exact absurd hx (not_lt.2 (mix_ge c0 c1 (not_lt.1 hx') (not_lt.1 hy)))
    rcases hL with ⟨q, hq, t, t', ht, ht', h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, ⟨c, hc⟩, h2⟩ | h1 | ⟨h0, h1, h2, B, hB⟩
    · refine .inl ⟨q, hq, t + β * (t' - t), t', ⟨mix_ge b0 b1 ht.1 ht'.1, mix_le b0 b1 ht.2 ht'.2⟩, ht', ?_, ?_⟩
      · rw [signal_same C C' hq, e0, h1, h2]; exact SevenOddHeld.way_ray _ _ _ _ _
      · rw [signal_same C C' hq]; exact h2
    · obtain ⟨a1, a2⟩ := h1.move b0 b1 e1 e2
      exact .inr (.inl ⟨a1, a2 ▸ h2⟩)
    · rcases h2 with h2 | ⟨p1, p2, p3⟩
      · obtain ⟨a1, a2⟩ := h2.move b0 b1 e1 e2
        exact .inr (.inr (.inl ⟨a2 ▸ h1, ⟨c, hc.move h C C'⟩, .inl a1⟩))
      · by_cases hz : Z - 1 / 3 ≤ (x' l).2
        · exact .inr (.inr (.inl ⟨hz, ⟨c, hc.move h C C'⟩, .inr ⟨by rw [e1, p1, p2]; ring, p2, by rw [e2]; exact mix_ge b0 b1 p3 le_rfl⟩⟩))
        · have : (y l).2 ≤ (x' l).2 := by rw [e2]; exact mix_ge b0 b1 p3 le_rfl
          exact .inr (.inr (.inr (.inl ⟨not_le.1 hz, this.trans_lt (not_le.1 hz)⟩)))
    · exact .inr (.inr (.inr (.inl (h1.move b0 b1 e2))))
    · obtain ⟨a1, a2⟩ := h1.move b0 b1 e1 e2
      exact .inr (.inr (.inr (.inr ⟨by rw [e1]; exact (mix_abs h0 b0 b1).2, a1, a2 ▸ h2, B, hB.move h⟩)))
  · have hs' : 0 < (x' l).1 * (y l).1 := by rw [e1]; exact (mix_abs hs b0 b1).2
    refine .inr ⟨hs', B, hB.move h, ?_⟩
    rcases hL with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl (h1.move b0 b1 e2)
    · exact .inr (.inl ⟨by rw [e1, (mix_abs hs b0 b1).1]; exact mix_ge b0 b1 h1 h2, h2⟩)
    · obtain ⟨a1, a2⟩ := h1.move b0 b1 e1 e2
      have ab : |(x l).1| ≤ |(x' l).1| := by rw [e1, (mix_abs hs b0 b1).1]; exact mix_ge b0 b1 le_rfl h1.2.2
      have sq := sq_le_sq.2 ab
      have ra : rad Z (x l) ≤ rad Z (x' l) := by unfold SevenOddHeld.rad; rw [a2]; linarith
      refine .inr (.inr ⟨a1, h2.trans ra, fun hr => ?_⟩)
      have hr0 : rad Z (x l) = 1 / 9 := le_antisymm (ra.trans hr.le) h2
      obtain ⟨T, hT, hTl, k, k1, k2, k3, k4⟩ := h3 hr0
      refine ⟨T, hT, hTl, k, k1, k2, k3, ?_⟩
      have e : (x' l).1 = (x l).1 := by
        have : (x' l).1 ^ 2 = (x l).1 ^ 2 := by unfold SevenOddHeld.rad at hr hr0; rw [a2] at hr; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
        · exact h
        · rw [h] at hs'; linarith
      rw [C.same C' hTl, ← k4]
      exact Prod.ext e a2

/-! ## A follower looks -/

/-- **A last signal in the final phase** has the level `Z`: the rank `k` that is read, with the places of the leader that it needs. -/
theorem col_look (C : Fix col x y e l) (H : NoBig col) {B : Finset (Fin n)} (hB : But col x y l Z B 4) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h0 : (x l).1 = 0) (hi : i ≠ l) {z : ℝ × ℝ} (hL : Look col x i z) :
    z = x i ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (Z - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ Z - 1 / 2 - k) ∧ (Z - 1 / 2 - k - 1 / 4 ≤ z.2 ∧ z.2 ≤ Z - 1 / 2 - k) ∧
      Pat col x (fun j => j ≠ l ∧ j ≠ i) (Z - 1 / 2) ∧ z.2 ≠ (x i).2 ∧ ((x i).2 < z.2 → k = rr col l → (x l).2 = Z - 1 / 2 - k) ∧
      (z.2 < (x i).2 → k = rr col l ∧ ∀ j, j ≠ l → j ≠ i → rr col j = k → |(x i).1| ≤ |(x j).1|) := by
  rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, S⟩
  · exact .inl h
  obtain rfl : M = Z - 1 / 2 := pattern_one C H hB.1 hB.2 i S.pat
  by_cases hz : z.2 = (x i).2
  · exact .inl (Prod.ext S.side hz)
  refine .inr ⟨k, S.k1, S.k2, S.own, S.new, S.pat, hz, fun hup hk => ?_, fun hd => ⟨(S.down hd).1, (S.down hd).2.1⟩⟩
  obtain ⟨M, k', -, -, h1, h2, h3, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz
  obtain rfl : M = Z - 1 / 2 := pattern_one C H hB.1 hB.2 i h2
  obtain rfl : k = k' := SevenOddMany.rank_eq S.own h1
  exact (h3 hup).2 hk

/-- **A call in the final phase** has the level `Z`. -/
theorem off_look (C : Fix col x y e l) (H : NoBig col) {B : Finset (Fin n)} (hB : But col x y l Z B 4) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h0 : (x l).1 ≠ 0) (hi : i ≠ l) {z : ℝ × ℝ} (hL : Look col x i z) :
    z = x i ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Z (x i).1 k ∧ (∀ j, j ≠ l → j ≠ i → Gd col x Z j) ∧
      Z - k - 1 / 2 ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, h1, h2, -, -, -, h3, h4⟩
  · exact .inl h
  obtain rfl : Ξ = Z := view_one H hB.1 hB.2 i h2
  refine .inr ⟨k, k1, k2, h1, h2, ?_, h4⟩
  unfold row at h3; linarith

/-- A new target of one follower, not above its place, or in the window of a last signal, keeps the bounds. -/
theorem Bas.foll (A : Bas col x y l Z) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (h : (Z - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ (x i).2) ∨
      ∃ k : ℕ, k ≤ (palette col).card ∧ (Z - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ Z - 1 / 2 - k) ∧ (Z - 1 / 2 - k - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Z - 1 / 2 - k)) :
    Bas col x y' l Z := by
  have cap : ∀ {j q}, Cap x y Z j q → ∃ q' ≤ q, Cap x y' Z j q' := fun {j q} hc => by
    by_cases hji : j = i
    swap
    · refine ⟨q, le_rfl, ?_⟩; unfold Cap; rw [hy j hji]; exact hc
    subst hji
    rcases h with ⟨-, h⟩ | ⟨k, -, ⟨a1, a2⟩, b1, b2⟩
    · rcases hc with ⟨-, h2⟩ | ⟨h1, -, h3⟩
      · exact ⟨q, le_rfl, .inl ⟨h, h2⟩⟩
      · exact ⟨q, le_rfl, .inr ⟨h1, h.trans h1, h3⟩⟩
    · rcases hc with ⟨-, h2⟩ | ⟨h1, -, k', rfl⟩
      · exact ⟨Z - 1 / 2 - k, by linarith, .inr ⟨a2, b2, k, rfl⟩⟩
      · have := rank_le a1 h1
        exact ⟨_, le_rfl, .inr ⟨h1, by linarith, k', rfl⟩⟩
  have hyl := hy l hi.symm
  refine ⟨fun j hj => ⟨(A.lo j hj).1, ?_⟩, fun j hj => ?_, by rw [hyl]; exact A.side, by rw [hyl]; exact A.far, by
    rw [hyl]; exact fun hx => (A.bk hx).imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp_left fun ⟨j, hj, q, hq, hc⟩ => by
      obtain ⟨q', h3, h4⟩ := cap hc
      exact ⟨j, hj, q', h3.trans_lt hq, h4⟩⟩⟩
  · by_cases hji : j = i
    · rw [hji]
      rcases h with h | ⟨k, hk, -, b1, -⟩
      · exact h.1
      · have : (k : ℝ) ≤ (palette col).card := by exact_mod_cast hk
        linarith
    · rw [hy j hji]; exact (A.lo j hj).2
  · by_cases hji : j = i
    · rw [hji]
      rcases h with h | ⟨k, -, a, b⟩
      · exact .inl h.2
      · exact .inr ⟨k, a.1, a.2, b.2⟩
    · rw [hy j hji]; exact A.wd j hj

/-- On the middle column, on a ray, is at the level. -/
theorem Ray.home {a b : ℝ × ℝ} (h : Ray col x l Z a b) (C : Fix col x y e l) (h0 : a.1 = 0) : a.2 = Z := by
  obtain ⟨q, hq, t, -, -, -, h1, -⟩ := h
  obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 Z q) (Ξ := Z) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  rw [h1] at h0 ⊢
  unfold onWay at h0 ⊢
  simp only [sub_zero, zero_add] at h0 ⊢
  rw [(mul_eq_zero.1 h0).resolve_right c4]; ring

/-- On the middle column, more than `1/3` below the level, the leader is low. -/
theorem Ld.low (L : Ld col x y l Z) (C : Fix col x y e l) (h0 : (x l).1 = 0) (h : (x l).2 < Z - 1 / 3) : Low Z (x l) (y l) := by
  rcases L with h1 | ⟨-, h1⟩ | ⟨h1, -⟩ | h1 | ⟨h1, -⟩
  · have := h1.home C h0; linarith
  · linarith
  · linarith
  · exact h1
  · rw [h0, zero_mul] at h1; exact absurd h1 (lt_irrefl _)

/-- **A follower looks while the leader is on the middle column.** -/
theorem Before.last (S : Before col x y l Z) (C : Fix col x y e l) (h0 : (x l).1 = 0) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) {k : ℕ}
    (own : Z - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ Z - 1 / 2 - k) (new : Z - 1 / 2 - k - 1 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ Z - 1 / 2 - k)
    (pat : Pat col x (fun j => j ≠ l ∧ j ≠ i) (Z - 1 / 2)) (ne : (y' i).2 ≠ (x i).2) (up : (x i).2 < (y' i).2 → k = rr col l → (x l).2 = Z - 1 / 2 - k)
    (dn : (y' i).2 < (x i).2 → k = rr col l ∧ ∀ j, j ≠ l → j ≠ i → rr col j = k → |(x i).1| ≤ |(x j).1|) : Before col x y' l Z := by
  obtain ⟨F, hP, L⟩ := S
  have dy : ∀ {j}, j ≠ i → Dn col x y Z j → Dn col x y' Z j := fun hj h => by unfold Dn; rw [hy _ hj]; exact h
  have hyl := hy l hi.symm
  have r0 := rr_one col i
  -- not above the row: the rank that is read is not smaller
  have le : (x i).2 ≤ rowOf col Z i → (rr col i : ℝ) ≤ k ∧ (y' i).2 ≤ rowOf col Z i := fun h => by
    rw [row_eq] at h ⊢
    have := rank_le (M := Z - 1 / 2) (r := rr col i) own.1 (by linarith)
    exact ⟨this, by linarith⟩
  -- on the row no other place is reached but from the closest one of the leader's colour
  have rest : (x i).2 = rowOf col Z i → k = rr col i ∧ (y' i).2 < (x i).2 := fun h => by
    obtain ⟨h1, h2⟩ := le h.le
    refine ⟨le_antisymm ?_ (by exact_mod_cast h1), lt_of_le_of_ne (h ▸ h2) ne⟩
    rw [row_eq] at h
    exact_mod_cast (by linarith [own.2] : (k : ℝ) ≤ rr col i)
  -- the target stays strictly below, or the leader is low
  have strict : rr col i = rr col l → (x i).2 < rowOf col Z i → (y' i).2 < rowOf col Z i ∨ (x l).2 < Z - 1 / 3 := fun hr hx => by
    obtain ⟨h1, -⟩ := le hx.le
    rcases h1.lt_or_eq with h1 | h1
    · left
      have := rank_lt h1
      rw [row_eq]; linarith [new.2]
    · have hk : k = rr col i := (by exact_mod_cast h1 : rr col i = k).symm
      rcases lt_or_gt_of_ne ne with h | h
      · exact .inl (h.trans hx)
      · right
        rw [up h (hk.trans hr), hk]; linarith
  refine ⟨⟨fun j hj h1 => ?_, ?_⟩, ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; exact ⟨(F.one j hj h1).1, (le (F.one j hj h1).1).2⟩
    · rw [hy j hji]; exact F.one j hj h1
  · rcases F.ph with ⟨i₀, a1, a2, a3, a4, a5⟩ | hA
    · by_cases hi0 : i₀ = i
      · subst hi0
        refine .inl ⟨i₀, a1, a2, a3, ?_, fun j hj hji h1 => dy hji (a5 j hj hji h1)⟩
        rw [row_eq] at a3 ⊢
        have : (k : ℝ) < rr col i₀ := by linarith [own.2]
        linarith [rank_lt this, new.1]
      · exfalso
        have := (pat.1 i₀ ⟨a1, hi0⟩).2
        rw [row_eq] at a3; linarith
    · refine .inr fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        refine ⟨⟨(hA j hj).1.1, (le (hA j hj).1.1).2⟩, fun h1 h2 => ?_⟩
        exfalso
        obtain ⟨hk, hd⟩ := rest ((hA j hj).2 h1 h2).2
        obtain ⟨d1, d2⟩ := dn hd
        refine h2 ⟨hk.symm.trans d1, fun g hg hr => ?_⟩
        by_cases hgj : g = j
        · rw [hgj]
        · exact d2 g hg hgj (hr.trans d1.symm)
      · rw [hy j hji]
        exact ⟨(hA j hj).1, fun h1 h2 => dy hji ((hA j hj).2 h1 h2)⟩
  · rw [hyl]
    rcases hP with h | hP
    · exact .inl h
    by_cases hlow : (x l).2 < Z - 1 / 3
    · exact .inl (L.low C h0 hlow)
    refine .inr fun j hj hr hx => ?_
    by_cases hji : j = i
    · subst hji; exact (strict hr hx).resolve_right hlow
    · rw [hy j hji]; exact hP j hj hr hx
  · unfold Ld
    rw [hyl]
    rcases L with h1 | h1 | ⟨h1, ⟨c, hc, h2⟩, h3⟩ | h1 | ⟨h1, -⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr (.inl ⟨h1, ⟨c, hc, ?_⟩, h3⟩))
      by_cases hci : c = i
      · subst hci
        refine h2.imp (fun ⟨d1, d2, d3⟩ => ⟨d1, d2, (strict d1 d2).resolve_right (not_lt.2 h1)⟩) fun ⟨d1, d2, d3⟩ => ⟨d1, d2, ?_⟩
        rcases d3 with ⟨d3, -⟩ | d3
        · exact .inl ⟨d3, (le d3.le).2⟩
        · obtain ⟨hk, hd⟩ := rest d3.2
          exact absurd (hk.symm.trans (dn hd).1) d1
      · rw [hy c hci]
        exact h2.imp id fun ⟨d1, d2, d3⟩ => ⟨d1, d2, d3.imp id (dy hci)⟩
    · exact .inr (.inr (.inr (.inl h1)))
    · rw [h0, zero_mul] at h1; exact absurd h1 (lt_irrefl _)

/-- **A call for the right rank keeps the state.** -/
theorem Before.right (S : Before col x y l Z) (C' : Fix col x y' e l) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (h1 : (y' i).2 ≤ (x i).2) (h2 : rowOf col Z i ≤ (y' i).2) : Before col x y' l Z := by
  obtain ⟨F, hP, L⟩ := S
  have dy : ∀ {j}, Dn col x y Z j → Dn col x y' Z j := fun {j} h => by
    by_cases hj : j = i
    · subst hj; exact rests C' hi h.2 (le_antisymm (h1.trans h.2.le) h2)
    · unfold Dn; rw [hy _ hj]; exact h
  have hyl := hy l hi.symm
  have le : ∀ {j}, (x j).2 ≤ rowOf col Z j ∧ (y j).2 ≤ rowOf col Z j → (x j).2 ≤ rowOf col Z j ∧ (y' j).2 ≤ rowOf col Z j := fun {j} h => by
    by_cases hj : j = i
    · subst hj; exact ⟨h.1, h1.trans h.1⟩
    · rw [hy _ hj]; exact h
  refine ⟨⟨fun j hj h => le (F.one j hj h), ?_⟩, ?_, ?_⟩
  · rcases F.ph with ⟨i₀, a1, a2, a3, a4, a5⟩ | hA
    · refine .inl ⟨i₀, a1, a2, a3, ?_, fun j hj hji h => dy (a5 j hj hji h)⟩
      by_cases hj : i₀ = i
      · subst hj; exact h2
      · rw [hy _ hj]; exact a4
    · exact .inr fun j hj => ⟨le (hA j hj).1, fun h h' => dy ((hA j hj).2 h h')⟩
  · rw [hyl]
    refine hP.imp id fun hP j hj hr hx => ?_
    by_cases hji : j = i
    · subst hji; exact h1.trans_lt hx
    · rw [hy _ hji]; exact hP j hj hr hx
  · unfold Ld
    rw [hyl]
    refine L.imp id (Or.imp id (Or.imp (fun ⟨h1', ⟨c, hc, h2'⟩, h3⟩ => ⟨h1', ⟨c, hc, ?_⟩, h3⟩) (Or.imp id fun ⟨a, b, c, B, hB⟩ => ⟨a, b, c, B, hB.1, fun j hj hb => dy (hB.2 j hj hb)⟩)))
    refine h2'.imp (fun ⟨d1, d2, d3⟩ => ⟨d1, d2, ?_⟩) fun ⟨d1, d2, d3⟩ => ⟨d1, d2, d3.imp (fun ⟨d3, d4⟩ => le ⟨d3.le, d4⟩ |>.2 |> fun h => ⟨d3, h⟩) dy⟩
    by_cases hci : c = i
    · subst hci; exact h1.trans_lt d2
    · rw [hy _ hci]; exact d3

/-- **A call for a wrong rank**: the leader has left, and with the called follower still at most four followers are off their rows. -/
theorem Before.wrong (S : Before col x y l Z) (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) {k : ℕ}
    (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hk : k ≠ rr col i) (hs : x l = sig n (palette col).card 0 Z (x i).1 k) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Z j) :
    Gone col x y' l Z := by
  obtain ⟨F, -, L⟩ := S
  obtain ⟨f1, f2, f3, -, -⟩ := C.facts hi k1 k2 hs
  have hyl := hy l hi.symm
  have dy : ∀ {j}, j ≠ i → Dn col x y Z j → Dn col x y' Z j := fun hj h => by unfold Dn; rw [hy _ hj]; exact h
  suffices h : Hor (x l) (y l) ∧ ∃ B, i ∈ B ∧ But col x y l Z B 4 by
    obtain ⟨hH, B, hiB, hB⟩ := h
    refine ⟨?_, B, ⟨hB.1, fun j hj hb => dy (fun h => hb (h ▸ hiB)) (hB.2 j hj hb)⟩, .inr (.inr ⟨by rw [hyl]; exact hH, f1.ge, fun _ => ⟨i, hiB, hi, k, k1, k2, hk, hs⟩⟩)⟩
    rw [hyl]
    refine lt_of_le_of_ne hH.2.1 (mul_ne_zero h0 fun h => ?_).symm
    have := hH.2.2
    rw [h, abs_zero] at this
    exact h0 (abs_nonpos_iff.1 this)
  -- the first phase: one more
  have first : (∃ i, i ≠ l ∧ |(x i).1| ≠ 1 ∧ rowOf col Z i < (x i).2 ∧ rowOf col Z i ≤ (y i).2 ∧ ∀ j, j ≠ l → j ≠ i → |(x j).1| ≠ 1 → Dn col x y Z j) → ∃ B, i ∈ B ∧ But col x y l Z B 4 :=
    fun ⟨i₀, _, _, _, _, a5⟩ => ⟨insert i (insert i₀ (atDist x l 1)), Finset.mem_insert_self _ _,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (atDist_two C 1)))), fun j hj hb => by
        simp only [Finset.mem_insert, mem_atDist, not_or, not_and] at hb
        exact a5 j hj hb.2.1 (hb.2.2 hj)⟩
  rcases L with ⟨q, hq, t, -, ⟨t0, t1⟩, -, h1, -⟩ | ⟨-, h1⟩ | ⟨h1, ⟨c, hc, h2⟩, h3⟩ | h1 | ⟨-, h1, -, B, hB⟩
  · exfalso
    obtain ⟨r0, -, -, -⟩ := C.ray hq t0 t1 h1
    obtain rfl : t = 1 := by nlinarith
    rw [onWay_one] at h1
    obtain ⟨rfl, h⟩ := C.dec hi hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) hs h1
    exact hk h
  · linarith
  · refine ⟨h3.resolve_right fun h => h0 h.1, ?_⟩
    rcases F.ph with h | hA
    · exact first h
    have hR := row_le col Z
    by_cases hg : i ∈ Gs col x l
    · exact ⟨Gs col x l, hg, gs_four C, fun j hj hB => (hA j hj).2 (not_gs hj hB).1 (not_gs hj hB).2⟩
    have di := (hA i hi).2 (not_gs hi hg).1 (not_gs hi hg).2
    -- a follower below its row spoils the call
    have no : (x c).2 < rowOf col Z c → False := fun h => by
      by_cases hci : c = i
      · subst hci; exact absurd di.2 h.ne
      · rcases hG c hc hci with h' | h'
        · linarith [hR c]
        · exact absurd h' h.ne
    rcases h2 with ⟨-, h2, -⟩ | ⟨-, d1, ⟨h2, -⟩ | h2⟩
    · exact (no h2).elim
    · exact (no h2).elim
    · have hcG : c ∈ Gs col x l := Finset.mem_union_left _ (mem_atDist.2 ⟨hc, d1⟩)
      refine ⟨insert i ((Gs col x l).erase c), Finset.mem_insert_self _ _, (Finset.card_insert_le _ _).trans ?_, fun j hj hB => ?_⟩
      · rw [Finset.card_erase_of_mem hcG]
        have := gs_four C
        have := Finset.card_pos.2 ⟨c, hcG⟩
        omega
      · rw [Finset.mem_insert, not_or, Finset.mem_erase, not_and_or, not_not] at hB
        rcases hB.2 with rfl | h
        · exact h2
        · exact (hA j hj).2 (not_gs hj h).1 (not_gs hj h).2
  · linarith [h1.1]
  · exact ⟨h1, insert i B, Finset.mem_insert_self _ _, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hB.1), fun j hj hb => by
      rw [Finset.mem_insert, not_or] at hb; exact hB.2 j hj hb.2⟩

/-- **A follower looks.** -/
theorem Stays.foll (S : Stays col x y l Z) (C : Fix col x y e l) (C' : Fix col x y' e l) (H : NoBig col) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : Stays col x y' l Z := by
  obtain ⟨B, hB⟩ := S.few C
  have same : y' i = x i → Stays col x y' l Z := fun h => by
    have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact S
  by_cases h0 : (x l).1 = 0
  · rcases col_look C H hB hW h0 hi hL with h | ⟨k, k1, k2, own, new, pat, ne, up, dn⟩
    · exact same h
    refine ⟨S.1.foll hi hyi hy (.inr ⟨k, k2, own, new⟩), .inl ?_⟩
    rcases S.2 with h | h
    · exact h.last C h0 hi hy own new pat ne up dn
    · have := h.1; rw [h0, zero_mul] at this; exact absurd this (lt_irrefl _)
  · rcases off_look C H hB hW h0 hi hL with h | ⟨k, k1, k2, hs, hG, h1, h2⟩
    · exact same h
    have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    refine ⟨S.1.foll hi hyi hy (.inl ⟨by linarith, h2⟩), ?_⟩
    rcases S.2 with h | ⟨g1, B, g2, g3⟩
    · by_cases hr : k = rr col i
      · exact .inl (h.right C' hi hy h2 (by rw [row_eq, ← hr]; linarith))
      · exact .inr (h.wrong C h0 hi hy k1 k2 hr hs hG)
    · right
      obtain ⟨f1, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
      have hyl := hy l hi.symm
      unfold Gone
      rw [hyl]
      rcases g3 with g3 | g3 | ⟨g3, g4, g5⟩
      · linarith [g3.1]
      · linarith [g3.1]
      obtain ⟨T, hT, hTl, k', a1, a2, -, a4⟩ := g5 f1
      obtain rfl := (C.dec hi hTl k1 k2 a1 a2 hs a4).1
      exact ⟨g1, B, ⟨g2.1, fun j hj hb => by
        unfold Dn; rw [hy j fun h => hb (h ▸ hT)]; exact g2.2 j hj hb⟩, .inr (.inr ⟨g3, g4, g5⟩)⟩

/-! ## The leader looks -/

/-- **What the leader does in the final phase**: it stays; or it goes on a ray of the signals under `Z`; or, on the middle column, it goes down, and then some follower is exactly `1/4` below its row; or it breaks, and then its view is not good. -/
theorem lead_new (C : Fix col x y e l) (H : NoBig col) {B : Finset (Fin n)} (hB : But col x y l Z B 4) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ)
    {z : ℝ × ℝ} (hT : Turn col x l ρ z) :
    z = x l ∨ Ray col x l Z (x l) z ∨ ((x l).1 = 0 ∧ z.1 = 0 ∧ z.2 ≤ (x l).2 ∧ ∃ f, f ≠ l ∧ (x f).2 = rowOf col Z f - 1 / 4) ∨ (¬ Snd col x l ∧ Brk col x l z) := by
  obtain ⟨f, g, hf, hg, df, dg, hr⟩ := hB.dn H
  have noV : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V := fun V h => hr (by
    have h1 := (h f hf).trans (h g hg).symm
    rw [df.2, dg.2, row_eq, row_eq] at h1
    exact_mod_cast (by linarith : (rr col f : ℝ) = rr col g))
  by_cases hS : Snd col x l
  swap
  · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h, -⟩ | K | ⟨h, -⟩
    · exact absurd h (noV V)
    · exact .inr (.inr (.inr ⟨hS, K⟩))
    · exact absurd h hS
  have hSd := (fiveStay_see C.ho C.hn C.hc C.hl hW hS hT).resolve_left fun ⟨_, V, h, _⟩ => noV V h
  by_cases hz : z = x l
  · exact .inl hz
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, q, hq, hG, t, t', t0, t1, t0', t1', h1, h2, -⟩ := SevenOddSink.serve C h0 hS hSd hz
    obtain rfl : Ξ = Z := view_one H hB.1 hB.2 l fun j hj _ => hG j hj
    exact .inr (.inl ⟨q, hq, t, t', ⟨t0, t1⟩, ⟨t0', t1'⟩, h1, h2⟩)
  -- the old targets play no part in a *Look*
  set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
  have hne : y₁ ≠ x := fun h => by
    have := congrArg Prod.snd (congrFun h l)
    simp only [hy₁] at this; linarith
  have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
  have hV := (SevenOddPattern.lead_look K h0 hρ hT).resolve_left fun h => h.1 hS
  have hV := hV.2
  have pM : ∀ {M}, Pat col x (fun j => j ≠ l) M → M = Z - 1 / 2 := fun h => pattern_one C H hB.1 hB.2 l (h.mono fun j hj => hj.1)
  rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, a, h⟩ | hG
  · obtain rfl := pM h.pat
    obtain ⟨z1, -, z2, h3⟩ := hV _ a h
    refine .inr (.inr (.inl ⟨h0, z1, z2, ?_⟩))
    by_contra hno
    refine hz (h3 fun f hf hc hx => hno ⟨f, hf, ?_⟩)
    rw [hx, row_eq, ← hc]; unfold rr; ring
  · have hx : (x l).2 = Z := view_one H hB.1 hB.2 l fun j hj _ => hG j hj
    rw [hx] at hG
    have ex : x l = (0, Z) := Prod.ext h0 hx
    rcases hSd.resolve_left hz with ⟨-, ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, ⟨-, -, q, hq, h⟩ | ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · obtain rfl := pM hP
      have on : ∀ j, j ≠ l → (x j).2 = Z - 1 / 2 - rr col j := fun j hj => by
        have := (hP.1 j hj).2
        have r := rr_one col j
        rcases hG j hj with h | h
        · linarith
        · rw [h, row_eq]; ring
      refine absurd ((hV (Z - 1 / 2) (col l) ⟨mem_palette col l, hP.1, fun j hj h => absurd (on j hj) h, h0, ?_, by linarith, .inl (by linarith)⟩).2.2.2 fun f hf hc hx => ?_) hz
      · have : (1 : ℝ) ≤ rk (palette col) (col l) := rr_one col l
        linarith
      · rw [on f hf, ← hc] at hx; unfold rr at hx; linarith
    · obtain rfl : Ξ = Z := view_one H hB.1 hB.2 l fun j hj _ => hG' j hj
      exact .inr (.inl ⟨q, hq, 0, β, ⟨le_rfl, zero_le_one⟩, ⟨b0, b1⟩, by rw [onWay_zero, ex], h⟩)
    · exact absurd h0 h
    · obtain rfl : Ξ = Z := view_one H hB.1 hB.2 l fun j hj _ => hG' j hj
      refine absurd ?_ hz
      rw [h, ex]; unfold partWay; simp

/-- A break from a height at most `1/3` below the level, less than `2/5` from the middle, goes outwards on one height. -/
theorem brk_hor {z : ℝ × ℝ} (K : Brk col x l z) {f : Fin n} (hf : f ≠ l) (df : Dn col x y Z f) (h1 : Z - 1 / 3 ≤ (x l).2) (h2 : |(x l).1| < 2 / 5) : Hor (x l) z := by
  have e : z.2 = (x l).2 := by
    by_contra h
    have := K.dn h2 (lt_of_le_of_ne K.le h) f hf
    rw [df.2] at this
    linarith [row_le col Z f]
  by_cases h0 : (x l).1 = 0
  · exact ⟨e, by rw [h0, zero_mul], by rw [h0, abs_zero]; exact abs_nonneg _⟩
  · exact ⟨e, (K.out h0).side.le, ((K.out h0).near h2).1⟩

/-- A new target of the leader keeps the bounds. -/
theorem Bas.lead (A : Bas col x y l Z) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    {f g : Fin n} (hf : f ≠ l) (hg : g ≠ l) (df : Dn col x y Z f) (dg : Dn col x y Z g) (hr : rr col f ≠ rr col g) (hT : Turn col x l ρ (y' l))
    (h : Ray col x l Z (x l) (y' l) ∨ ((x l).1 = 0 ∧ (y' l).1 = 0) ∨ (¬ Snd col x l ∧ Brk col x l (y' l))) : Bas col x y' l Z := by
  have lo : ∀ j, j ≠ l → Z - (palette col).card - 3 / 4 ≤ (x j).2 ∧ Z - (palette col).card - 3 / 4 ≤ (y' j).2 := fun j hj => by rw [hy j hj]; exact A.lo j hj
  have wd : ∀ j, j ≠ l → (y' j).2 ≤ (x j).2 ∨ ∃ k : ℕ, Z - 1 / 2 - k - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Z - 1 / 2 - k ∧ (y' j).2 ≤ Z - 1 / 2 - k := fun j hj => by
    rw [hy j hj]; exact A.wd j hj
  have small : |(x l).1| < 2 / 5 → 0 ≤ (x l).1 * (y' l).1 → |(y' l).1| < 2 / 5 → Bas col x y' l Z := fun a b c => ⟨lo, wd, b, fun h => absurd h (not_le.2 a), fun _ => .inl c⟩
  rcases h with ⟨q, hq, t, t', ⟨t0, t1⟩, ⟨t0', t1'⟩, h1, h2⟩ | ⟨h1, h2⟩ | ⟨hS, K⟩
  · refine small (by linarith [(C.ray hq t0 t1 h1).2.2.2]) ?_ (by linarith [(C.ray hq t0' t1' h2).2.2.2])
    have e1 : (x l).1 = t * (signalFor col x 0 Z q).1 := by rw [h1]; unfold onWay; simp only; ring
    have e2 : (y' l).1 = t' * (signalFor col x 0 Z q).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [e1, e2, show t * (signalFor col x 0 Z q).1 * (t' * (signalFor col x 0 Z q).1) = t * t' * (signalFor col x 0 Z q).1 ^ 2 by ring]
    exact mul_nonneg (mul_nonneg t0 t0') (sq_nonneg _)
  · exact small (by rw [h1, abs_zero]; norm_num) (by rw [h1, zero_mul]) (by rw [h2, abs_zero]; norm_num)
  have far : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y' l).1| := fun h => (K.out fun h' => by rw [h', abs_zero] at h; norm_num at h).far h
  refine ⟨lo, wd, ?_, far, fun hx => ?_⟩
  · by_cases h0 : (x l).1 = 0
    · rw [h0, zero_mul]
    · exact (K.out h0).side.le
  by_cases hlt : |(y' l).1| < 2 / 5
  · exact .inl hlt
  right
  have κ0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have third : (∀ j, j ≠ l → (x l).2 + 2 * (palette col).card + 2 ≤ (x j).2) → (x l).2 ≤ Z - (palette col).card - 3 / 4 := fun h => by
    have := h f hf
    rw [df.2] at this
    linarith [row_le col Z f]
  by_cases h25 : |(x l).1| = 2 / 5
  · -- at `2/5`: what made the leader come here still holds
    rcases K.bk (.inl h25.le) with h | ⟨h1, j, hj, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd h hlt
    · refine ⟨h1, ?_⟩
      rcases A.bk (.inl h25.le) with h | ⟨-, ⟨i, hi, q, hq, hc⟩ | ⟨-, h⟩⟩
      · rw [hyl, h25] at h; exact absurd h (lt_irrefl _)
      · exact .inl ⟨i, hi, q, hq, by unfold Cap; rw [hy i hi]; exact hc⟩
      · linarith [(A.lo j hj).1]
    · exact ⟨h2, .inr ⟨h1, third h3⟩⟩
  have hz1 : (y' l).1 ≠ (x l).1 := fun h => by
    rw [h] at hlt hx
    exact h25 (le_antisymm (hx.elim id id) (not_lt.1 hlt))
  have noV : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V := fun V h => hr (by
    have h1 := (h f hf).trans (h g hg).symm
    rw [df.2, dg.2, row_eq, row_eq] at h1
    exact_mod_cast (by linarith : (rr col f : ℝ) = rr col g))
  rcases fiveStay_low C.ho C.hn C.hc C.hl hW hS noV hT h25 hz1 with ⟨j, hj, hlow⟩ | hhigh
  · have e : (y' l).2 = (x l).2 := by
      rcases K.bk hx with h | h | h
      · exact absurd h hlt
      · exact h.1
      · exact h.2.1
    refine ⟨e, .inl ⟨j, hj, ?_⟩⟩
    unfold Cap
    rw [hy j hj]
    rcases A.wd j hj with h | ⟨k, k1, k2, k3⟩
    · exact ⟨(x j).2 + 1 / 4, by linarith, .inl ⟨h, by linarith⟩⟩
    · exact ⟨Z - 1 / 2 - k, by linarith, .inr ⟨k2, k3, k, rfl⟩⟩
  · rcases K.bk hx with h | ⟨h1, j, hj, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd h hlt
    · linarith [hhigh j hj]
    · exact ⟨h2, .inr ⟨h1, third h3⟩⟩

/-- **The leader looks.** -/
theorem Stays.lead (S : Stays col x y l Z) (C : Fix col x y e l) (H : NoBig col) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ)
    (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : Stays col x y' l Z := by
  obtain ⟨B, hB⟩ := S.few C
  obtain ⟨f, g, hf, hg, df, dg, hr⟩ := hB.dn H
  have dy : ∀ {j}, j ≠ l → Dn col x y Z j → Dn col x y' Z j := fun hj h => by unfold Dn; rw [hy _ hj]; exact h
  have bt : ∀ {B N}, But col x y l Z B N → But col x y' l Z B N := fun h => ⟨h.1, fun j hj hb => dy hj (h.2 j hj hb)⟩
  have hR := row_le col Z
  have hres := lead_new C H hB hW hρ hT
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact S
  replace hres := hres.resolve_left hz
  refine ⟨S.1.lead C hW hyl hy hf hg df dg hr hT (hres.imp id (Or.imp (fun h => ⟨h.1, h.2.1⟩) id)), ?_⟩
  -- far out
  have away : Brk col x l (y' l) → 2 / 5 ≤ |(x l).1| → Gone col x y' l Z := fun K h => by
    have K := K.out fun h' => by rw [h', abs_zero] at h; norm_num at h
    exact ⟨K.side, B, bt hB, .inr (.inl ⟨h, K.far h⟩)⟩
  rcases S.2 with ⟨F, hP, L⟩ | ⟨g1, B', g2, g3⟩
  · have F' : Fo col x y' l Z := ⟨fun j hj h => by rw [hy j hj]; exact F.one j hj h, by
      rcases F.ph with ⟨i, a1, a2, a3, a4, a5⟩ | hA
      · exact .inl ⟨i, a1, a2, a3, by rw [hy i a1]; exact a4, fun j hj hji h => dy hj (a5 j hj hji h)⟩
      · exact .inr fun j hj => ⟨by rw [hy j hj]; exact (hA j hj).1, fun h h' => dy hj ((hA j hj).2 h h')⟩⟩
    have sf : ∀ {c}, Safe col x y l Z c → Safe col x y' l Z c := fun ⟨hc, h⟩ => ⟨hc, by
      rw [hy _ hc]; exact h.imp id fun ⟨a, b, c⟩ => ⟨a, b, c.imp id (dy hc)⟩⟩
    have pn : Z - 1 / 3 ≤ (x l).2 → Pn col x y l Z := fun h => hP.resolve_left fun h' => absurd h (not_le.2 h'.1)
    have pn' : Z - 1 / 3 ≤ (x l).2 → Low Z (x l) (y' l) ∨ Pn col x y' l Z := fun h => .inr fun j hj a b => by rw [hy j hj]; exact pn h j hj a b
    have low : (x l).2 < Z - 1 / 3 → (y' l).2 ≤ (x l).2 → Before col x y' l Z := fun h h' =>
      ⟨F', .inl ⟨h, h'.trans_lt h⟩, .inr (.inr (.inr (.inl ⟨h, h'.trans_lt h⟩)))⟩
    rcases hres with h | ⟨h0, h1, h2, f', hf', h3⟩ | ⟨hS, K⟩
    · -- on a ray
      have : Z - 1 / 3 ≤ (x l).2 := by
        obtain ⟨q, hq, t, -, ht, -, h1, -⟩ := h
        exact (C.ray hq ht.1 ht.2 h1).2.1
      exact .inl ⟨F', pn' this, .inl h⟩
    · -- down, for the follower `f'`
      left
      by_cases hlow : (x l).2 < Z - 1 / 3
      · exact low hlow h2
      rw [not_lt] at hlow
      have hx : (x f').2 < rowOf col Z f' := by linarith
      have nd : ¬ Dn col x y Z f' := fun h => absurd h.2 hx.ne
      refine ⟨F', pn' hlow, .inr (.inr (.inl ⟨hlow, ⟨f', sf ⟨hf', ?_⟩⟩, .inr ⟨h0, h1, h2⟩⟩))⟩
      by_cases hc : rr col f' = rr col l
      · exact .inl ⟨hc, hx, pn hlow f' hf' hc hx⟩
      · have h1 : |(x f').1| = 1 := by
          by_contra h1
          rcases F.ph with ⟨i, a1, a2, a3, a4, a5⟩ | hA
          · by_cases hi : f' = i
            · rw [hi] at hx; linarith
            · exact nd (a5 f' hf' hi h1)
          · exact nd ((hA f' hf').2 h1 fun h => hc h.1)
        exact .inr ⟨hc, h1, .inl ⟨hx, (F.one f' hf' h1).2⟩⟩
    · -- a break
      by_cases hlow : (x l).2 < Z - 1 / 3
      · exact .inl (low hlow K.le)
      rw [not_lt] at hlow
      by_cases h25 : 2 / 5 ≤ |(x l).1|
      · exact .inr (away K h25)
      have hH := brk_hor K hf df hlow (not_le.1 h25)
      refine .inl ⟨F', pn' hlow, ?_⟩
      rcases L with h | ⟨-, h⟩ | ⟨-, ⟨c, hc⟩, -⟩ | h | ⟨h, -, -, B₃, h3⟩
      · by_cases h0 : (x l).1 = 0
        · exact .inr (.inl ⟨hH, (h.home C h0).ge⟩)
        obtain ⟨q, hq, t, -, ht, -, h1, -⟩ := h
        rcases F.ph with ⟨i, a1, a2, a3, a4, a5⟩ | hA
        · refine .inr (.inr (.inr (.inr ⟨(K.out h0).side, hH, hlow, insert i (atDist x l 1), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (atDist_two C 1)), fun j hj hb => ?_⟩)))
          simp only [Finset.mem_insert, mem_atDist, not_or, not_and] at hb
          exact dy hj (a5 j hj hb.1 (hb.2 hj))
        · -- some follower is below its row, or the view would be good
          obtain ⟨j, hj, hne⟩ : ∃ j, j ≠ l ∧ (x j).2 ≠ rowOf col Z j := by
            by_contra hno
            push Not at hno
            exact hS (SevenOddSingle.snd_ray C (fun j hj => by rw [hno j hj, row_eq]) hq ht.1 ht.2 h1)
          have hx := lt_of_le_of_ne (hA j hj).1.1 hne
          refine .inr (.inr (.inl ⟨hlow, ⟨j, sf ⟨hj, ?_⟩⟩, .inl hH⟩))
          by_cases hc : rr col j = rr col l
          · exact .inl ⟨hc, hx, pn hlow j hj hc hx⟩
          · have h1 : |(x j).1| = 1 := by
              by_contra h1
              exact hne ((hA j hj).2 h1 fun h => hc h.1).2
            exact .inr ⟨hc, h1, .inl ⟨hx, (hA j hj).1.2⟩⟩
      · exact .inr (.inl ⟨hH, h⟩)
      · exact .inr (.inr (.inl ⟨hlow, ⟨c, sf hc⟩, .inl hH⟩))
      · linarith [h.1]
      · have h0 : (x l).1 ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact absurd h (lt_irrefl _)
        exact .inr (.inr (.inr (.inr ⟨(K.out h0).side, hH, hlow, B₃, bt h3⟩)))
  · -- the leader has left
    right
    have h0 : (x l).1 ≠ 0 := fun h' => by rw [h', zero_mul] at g1; exact absurd g1 (lt_irrefl _)
    rcases hres with ⟨q, hq, t, -, ⟨t0, t1⟩, -, h1, -⟩ | ⟨h, -⟩ | ⟨-, K⟩
    · exfalso
      obtain ⟨r0, r1, -, r3⟩ := C.ray hq t0 t1 h1
      rcases g3 with g3 | g3 | ⟨-, g4, g5⟩
      · linarith [g3.1]
      · linarith [g3.1]
      obtain rfl : t = 1 := by nlinarith
      rw [onWay_one] at h1
      obtain ⟨T, -, hT, k, k1, k2, k3, k4⟩ := g5 (by rw [r0]; norm_num)
      obtain ⟨rfl, h⟩ := C.dec hT hq k1 k2 (rk_pos (mem_palette col q)) (rk_le _ _) k4 h1
      exact k3 h
    · exact absurd h h0
    · by_cases hlow : (x l).2 < Z - 1 / 3
      · exact ⟨(K.out h0).side, B', bt g2, .inl ⟨hlow, K.le.trans_lt hlow⟩⟩
      rw [not_lt] at hlow
      by_cases h25 : 2 / 5 ≤ |(x l).1|
      · exact away K h25
      refine ⟨(K.out h0).side, B', bt g2, .inr (.inr ?_)⟩
      rcases g3 with g3 | g3 | ⟨-, g4⟩
      · linarith [g3.1]
      · exact absurd g3.1 h25
      · exact ⟨brk_hor K hf df hlow (not_le.1 h25), g4⟩

end state

/-! ## The levels that can be read -/

section levels

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {Z : ℝ}

/-- **Only the level `Z` can be read**: at most four followers are off their rows for `Z`; and whatever robot `a` is left out, a good view of the others has the level `Z`, a pattern of last signals of the others is that of `Z`, and so is a service of the leader. -/
def OnlyLevel (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (Z : ℝ) : Prop :=
  (∃ B : Finset (Fin n), B.card ≤ 4 ∧ ∀ j, j ≠ l → j ∉ B → Dn col x y Z j) ∧
    (∀ a Ξ, (∀ j, j ≠ l → j ≠ a → Gd col x Ξ j) → Ξ = Z) ∧ (∀ a M, Pat col x (fun j => j ≠ l ∧ j ≠ a) M → M = Z - 1 / 2) ∧ ∀ Ξ, Srv col x l Ξ → Ξ = Z

theorem Stays.only (S : Stays col x y l Z) (C : Fix col x y e l) (H : NoBig col) : OnlyLevel col x y l Z := by
  obtain ⟨B, hB⟩ := S.few C
  refine ⟨⟨B, hB⟩, fun a Ξ => view_one H hB.1 hB.2 a, fun a M => pattern_one C H hB.1 hB.2 a, fun Ξ ⟨_, _, _, _, h⟩ => ?_⟩
  -- the leader is at the signal point of one follower only
  by_cases hs : ∃ i, i ≠ l ∧ x l = signalFor col x 0 Ξ i
  · obtain ⟨i, hi, e1⟩ := hs
    refine view_one H hB.1 hB.2 i fun j hj hji => ?_
    rcases h j hj with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (C.dec hj hi (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col i)) (rk_le _ _) h e1).1 hji
  · refine view_one H hB.1 hB.2 l fun j hj _ => ?_
    rcases h j hj with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd ⟨j, hj, h⟩ hs

end levels

/-! ## Runs -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z : ℝ} {l : Fin w.1.n} {s t₀ t t₁ u : ℕ}

/-- **The first time in the final phase has the state.** -/
theorem first_stays (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀) (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t)
    (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ Z, Under r α c ρ Z t ∧ (∀ i M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M → M = Z - 1 / 2 ∧ LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z) ∧
      Stays w.1.col (plc r α c t) (tgt r α c t) l Z := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨Z, hU, hZ⟩ := first_lastRows hδ hr ho hn h2 H hFr hD hl ht hE hL
  refine ⟨Z, hU, hZ, ?_⟩
  obtain ⟨h0, i, M, hP⟩ := id hL
  obtain ⟨-, R⟩ := hZ i M hP
  have hQ := quiet hδ hr ho hn h2 hFr hD hl ht hE
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨-, C⟩ := fx t ht
  obtain ⟨e, l', hle, h1, h3⟩ := SevenLossBound.run_floor hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2.1 hl
  obtain ⟨hc, hl', -⟩ := h1 t ht
  obtain ⟨ζ, hζ, -⟩ := h3 t ht hQ
  obtain ⟨hI, -⟩ := hζ t ht le_rfl
  generalize ζ t = Z' at hI
  have cd : ∀ {j} (hj : j ≠ l'), |(plc r α c t j).1| = |(geo ho hn w.1.col hle).u ⟨j, hj⟩| := fun hj => col_dist ho hn w.1.col hle hc (C.inn hj) hj
  have ex : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ j, ∃ hj : j ≠ l', j ≠ i ∧ |(geo ho hn w.1.col hle).u ⟨j, hj⟩| = d := fun d hd' => by
    obtain ⟨f, f1, f2⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) d hd'
    obtain ⟨g, g1, g2⟩ := (geo ho hn w.1.col hle).ex (-1) (.inr rfl) d hd'
    by_cases hf : f.1 = i
    · refine ⟨g.1, g.2, fun hg => ?_, g2⟩
      have : f = g := Subtype.ext (hf.trans hg.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, f.2, hf, f2⟩
  -- the leader: on a ray, or outwards at the level or higher
  have lead : Ray w.1.col (plc r α c t) l' Z (plc r α c t l') (tgt r α c t l') ∨ (Hor (plc r α c t l') (tgt r α c t l') ∧ Z ≤ (plc r α c t l').2) := by
    rcases hI.2 with hO | hT
    · exfalso
      obtain ⟨j, hj, hji, hd⟩ := ex 3 (.inr (.inr rfl))
      have hy : ρ - 1 / 10 ≤ (tgt r α c t j).2 := hO.1 ⟨j, hj⟩ hd.ge
      have dj := R.dn j hj hji (by rw [cd hj, hd]; norm_num)
      rw [dj.1, dj.2] at hy
      linarith [row_le w.1.col Z j, hU.high]
    obtain rfl : Z' = Z := by
      obtain ⟨j, hj, hji, hd⟩ := ex 2 (.inr (.inl rfl))
      have a1 : (plc r α c t j).2 = row Z' (rk (palette w.1.col) (w.1.col j)) := hT.1 ⟨j, hj⟩ hd
      have a2 := (R.dn j hj hji (by rw [cd hj, hd]; norm_num)).2
      rw [a2] at a1
      have a1 : row Z (rk (palette w.1.col) (w.1.col j)) = row Z' (rk (palette w.1.col) (w.1.col j)) := a1
      unfold row at a1; linarith
    rcases hT.2.2 with ⟨g, a, a', -, ha, ha', r1, r2, -⟩ | ⟨a, -, τ, -, ⟨h, -⟩ | ⟨-, hq, -, hz, -⟩⟩
    · obtain ⟨k1, k2⟩ := (geo ho hn w.1.col hle).rank g
      exact .inl ⟨g.1, g.2, a, a', ha, ha', (SevenColumnHeight.ray_iff ho hn w.1.col hle hc g (C.inn g.2) k1 k2).2 r1,
        (SevenColumnHeight.ray_iff ho hn w.1.col hle hc g (C.inn g.2) k1 k2).2 r2⟩
    · have h : 2 / 5 ≤ τ * (plc r α c t l').1 := h
      rw [h0, mul_zero] at h; norm_num at h
    · exact .inr ⟨⟨hq, by rw [h0, zero_mul], by rw [h0, abs_zero]; exact abs_nonneg _⟩, hz h0⟩
  have z0 : |(plc r α c t l').1| = 0 := by rw [h0, abs_zero]
  refine ⟨⟨fun j hj => ?_, fun j hj => .inl (R.bot j hj).2, by rw [h0, zero_mul], fun h => by rw [z0] at h; norm_num at h, fun _ => ?_⟩, .inl ⟨⟨fun j hj h1 => ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := R.bot j hj
    exact ⟨by linarith, by linarith⟩
  · rcases lead with ⟨q, hq, -, a', -, ha', -, r2⟩ | ⟨h, h'⟩
    · exact .inl (by linarith [(C.ray hq ha'.1 ha'.2 r2).2.2.2])
    · obtain ⟨f, -, ⟨hf, -, -, -, df⟩, -⟩ := R.rest C H l' l'
      refine .inr ⟨h.1, .inl ⟨f, hf, (plc r α c t f).2, ?_, .inr ⟨le_rfl, by rw [df.1], rr w.1.col f, ?_⟩⟩⟩
      · rw [df.2]; linarith [row_le w.1.col Z f]
      · rw [df.2, row_eq]; ring
  · have := R.one j hj h1
    exact ⟨this, (R.bot j hj).2.trans this⟩
  · by_cases hi : i ≠ l' ∧ |(plc r α c t i).1| ≠ 1 ∧ rowOf w.1.col Z i < (plc r α c t i).2
    · exact .inl ⟨i, hi.1, hi.2.1, hi.2.2, not_lt.1 fun h => hi.2.1 (R.low i hi.1 h), fun j hj hji h1 => R.dn j hj hji h1⟩
    · have dn : ∀ j, j ≠ l' → |(plc r α c t j).1| ≠ 1 → Dn w.1.col (plc r α c t) (tgt r α c t) Z j := fun j hj h1 => by
        by_cases hji : j = i
        · subst hji
          have a1 : (plc r α c t j).2 ≤ rowOf w.1.col Z j := not_lt.1 fun h => hi ⟨hj, h1, h⟩
          have a2 : rowOf w.1.col Z j ≤ (tgt r α c t j).2 := not_lt.1 fun h => h1 (R.low j hj h)
          have a3 := (R.bot j hj).2
          exact rests C hj (le_antisymm a1 (a2.trans a3)) (le_antisymm (a3.trans a1) a2)
        · exact R.dn j hj hji h1
      refine .inr fun j hj => ⟨?_, fun h1 _ => dn j hj h1⟩
      have : (plc r α c t j).2 ≤ rowOf w.1.col Z j := by
        by_cases h1 : |(plc r α c t j).1| = 1
        · exact R.one j hj h1
        · exact (dn j hj h1).2.le
      exact ⟨this, (R.bot j hj).2.trans this⟩
  · exact .inr fun j hj _ hx => (R.bot j hj).2.trans_lt hx
  · exact lead.elim .inl fun h => .inr (.inl h)

/-- **One event keeps the state** while the run is not over. -/
theorem Stays.step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hO : ¬ Over r α c t)
    (S : Stays w.1.col (plc r α c t) (tgt r α c t) l Z) : Stays w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l Z := by
  obtain ⟨e, fx⟩ := fixed hr ho hn h2 hFr hl
  obtain ⟨sy, C⟩ := fx t ht
  have C' := (fx (t + 1) (by omega)).2
  have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => hO (.inr (.inl (S.1.settled C h)))
  rcases SevenOddHeld.event hδ hr hn h2 sy with ⟨h1, hM⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢; exact S.move hM C C'
  · rw [h3] at C' ⊢
    by_cases hi : i = l
    · subst hi; exact S.lead C H hW (div_pos hδ hFr.1) h1 h4 hT
    · exact S.foll C C' H hW hi h1 h4 (SevenOddPattern.look_of hT)

/-- **From the time `u` until the run is over, only the level `Z` can be read**, and at most four followers are off their rows for `Z`.  The time at which the run is first over is included. -/
def Persists (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u : ℕ) (Z : ℝ) : Prop :=
  ∀ t ≥ u, (∀ v, u ≤ v → v < t → ¬ Over r α c v) → OnlyLevel w.1.col (plc r α c t) (tgt r α c t) l Z

/-- **Persistence**, from a dropped row: after the first time `u` in the final phase and until the run is over, at most four followers are off their rows for one level `Z`, and no robot reads another level. -/
theorem persist (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀) (hl : Leads (plc r α c t₀) 0 l) (hu : t₀ ≤ u) (hE : Early r α c l t₀ u)
    (hL : LastPhase w.1.col (plc r α c u) l) :
    ∃ Z, Under r α c ρ Z u ∧ (∀ i M, Pat w.1.col (plc r α c u) (fun j => j ≠ l ∧ j ≠ i) M → M = Z - 1 / 2 ∧ LastRows w.1.col (plc r α c u) (tgt r α c u) l i Z) ∧
      Persists r α c l u Z := by
  obtain ⟨Z, hU, hZ, S⟩ := first_stays hδ hr ho hn h2 H hFr hD hl hu hE hL
  obtain ⟨e, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  refine ⟨Z, hU, hZ, fun t ht hO => ?_⟩
  suffices h : Stays w.1.col (plc r α c t) (tgt r α c t) l Z from h.only (fx t (hu.trans ht)).2 H
  induction t, ht using Nat.le_induction with
  | base => exact S
  | succ t ht ih => exact (ih fun v a b => hO v a (by omega)).step hδ hr ho (by omega) h2 H hFr hl (hu.trans ht) (hO t ht (Nat.lt_succ_self t))

/-- **Persistence from an `Entry` and `Held`**: every odd `n ≥ 7`, no colour too large. -/
theorem entry_persist (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ u ≥ t₀, Early r α c l t₀ u → LastPhase w.1.col (plc r α c u) l → ∃ Z, (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧ Persists r α c l u Z := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hFr := p2_frame δ hδ w r hr (by omega) h2 α c s hEn.framed t₀ h1
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hEn.framed hH.lead
  refine ⟨t₀, h1, h3, fun u hu hE hL => ?_⟩
  obtain ⟨Z, hU, -, h⟩ := persist hδ hr ho hn h2 H hFr hD (fx t₀ h1).2.hl hu hE hL
  exact ⟨Z, ⟨hU.low, hU.high⟩, h⟩

/-- **Persistence for five colours or more**, every odd `n ≥ 11`, from an `Entry` and `Held`. -/
theorem five_persist (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 11 ≤ w.1.n) (c5 : 5 ≤ (palette w.1.col).card)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ u ≥ t₀, Early r α c l t₀ u → LastPhase w.1.col (plc r α c u) l → ∃ Z, (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧ Persists r α c l u Z :=
  entry_persist hδ hr ho (by omega) (SevenOddSink.two_of_three (by omega)) (noBig_five w.2.2.2 c5) hEn hH

/-- **The team of the task**: eleven robots, five colours. -/
theorem eleven_persist (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h11 : w.1.n = 11) (c5 : (palette w.1.col).card = 5)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ u ≥ t₀, Early r α c l t₀ u → LastPhase w.1.col (plc r α c u) l → ∃ Z, (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧ Persists r α c l u Z :=
  five_persist hδ hr (by rw [h11]; decide) h11.ge c5.ge hEn hH

/-! ## The join with the first final phase of `SevenOddLevelTime` -/

/-- **The first final phase, no colour too large**: at the time `u` of `FirstLast` every pattern is that of the level `Z` of `FirstLast`; so the second case of `SevenOddLevelTime.first_pattern`, a pattern `9/10` or more above the row, does not occur, and `Z` is fixed; and the level persists until the run is over. -/
theorem firstLast_persist (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (h : FirstLast r α c ρ l s t₁ u Z) :
    (plc r α c u l).1 = 0 ∧ (∃ i, Pat w.1.col (plc r α c u) (fun j => j ≠ l ∧ j ≠ i) (Z - 1 / 2)) ∧
      (∀ i M, Pat w.1.col (plc r α c u) (fun j => j ≠ l ∧ j ≠ i) M → M = Z - 1 / 2 ∧ M < ρ + 9 / 10 ∧ LastRows w.1.col (plc r α c u) (tgt r α c u) l i Z) ∧
      FixedAt r α c ρ Z u ∧ Persists r α c l u Z := by
  obtain ⟨h0, i, M, hP, -, hM⟩ := SevenOddLevelTime.first_pattern hr ho hn h2 h
  obtain ⟨t₀, ⟨-, -, hu⟩, hFr, hD, hl, hE, hL, S⟩ := h
  obtain ⟨Z', hU, hZ, hK⟩ := persist hδ hr ho hn h2 H hFr hD hl hu hE hL
  obtain ⟨e, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  have C := (fx u hu).2
  obtain ⟨m1, R⟩ := hZ i M hP
  have hF : FixedAt r α c ρ Z u := by
    rcases hM with h | ⟨-, h⟩
    · exact h.1
    · linarith [hU.high]
  obtain rfl : Z' = Z := by
    obtain ⟨j, hj, hji, hd⟩ := S.ex 2 (.inl rfl) i
    have a1 : (plc r α c u j).2 = rowOf w.1.col Z j := (hF.two j (C.inn hj) hd).1
    have a2 := (R.dn j hj hji (by rw [hd]; norm_num)).2
    rw [a2, row_eq, row_eq] at a1; linarith
  exact ⟨h0, ⟨i, m1 ▸ hP⟩, fun i M hP => ⟨(hZ i M hP).1, by linarith [(hZ i M hP).1, hU.high], (hZ i M hP).2⟩, hF, hK⟩

end run

/-- **Goal, or a final phase with one level.**  For every odd `n ≥ 11` and every number `κ ≥ 5` of colours there is a constant `K` such that every admitted run has separated the robots within `K * epochs` epochs after `Held`, or has come to its first final phase; and then the level `Z` of this phase is fixed, and until the run is over no robot reads another one. -/
theorem goal_or_persist (n κ : ℕ) (ho : Odd n) (hn : 11 ≤ n) (hκ : 5 ≤ κ) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = κ →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → asyncGoal.holdsFrom w.1.col r.posAt T ∨
      ∃ u Z, u ≤ T ∧ FirstLast r α c ρ l s t₁ u Z ∧ FixedAt r α c ρ Z u ∧ Persists r α c l u Z := by
  obtain ⟨K, hK⟩ := SevenOddLevelTime.goal_or_last n κ ho (by omega)
  refine ⟨K, fun δ hδ w hw hc r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := SevenOddSink.two_of_three (by omega)
  refine (hK δ hδ w hw h2 hc r hr α c ρ s t₁ l hEn hH T hT).imp_right fun ⟨u, Z, hu, h⟩ => ⟨u, Z, hu, h, ?_⟩
  have := firstLast_persist hδ hr (by rw [hw]; exact ho) (by omega) h2 (noBig_five w.2.2.2 (by omega)) h
  exact this.2.2.2

end SevenOddFiveStay

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
