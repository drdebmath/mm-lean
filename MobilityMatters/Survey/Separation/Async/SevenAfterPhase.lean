module

public import MobilityMatters.Survey.Separation.Async.SevenRoundExits

@[expose] public section

/-!
# Seventh revision for `separation/async`: what follows a last phase, the new level and the loss (even `n`)

Hub task 7249, which continues task 7240 (`Async/SevenRoundExits.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Item (1) of the task is proved.  Item (2) is open for runs.
Of item (3) the way out `LastPhase` is replaced by two other events, `Sunk` and `Raised`; it is not removed.  That they are rarer than
`LastPhase` is not proved: `Raised` is every new target of `f` above its place, also one from a signal.

`κ` is the number of colours; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  `f` is *low* for `l` (`SevenLowWide.Low`): its target
is not above its place, and place and target of `l` are more than `3/4` above its place.  *The premises of a run* are those of
`SevenRoundExits.calls_floor`: the start is a frame, `n ≥ 5`, two colours, `b ≠ 0` (so `n` is even), no clean state and no complete break up
to the time in question, and at time `s`: `l` leads `b` and is not outside its base, `f` is a follower of **the half of `l`** and low for
`l`, `l` is at or above `B` with place and target, and the target of `f` is not below its row under `B`.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| p. 188, **item (1), the leader**: all that one *Look* from the base column can do; in a last phase under `Ξ` it goes to `(b, Ξ)` or to the row of a follower that is off its row by exactly `1/4` | `SevenAfterPhase.leader_base`, in short `base_low` | PROVED (one *Look*); premises: the cells (`FCol`), `n ≥ 5`, `b ≠ 0` |
| its loss in one *Look*: at most `1/3` below its place, or at most `1/4` below the last row under `B` | `SevenAfterPhase.leader_loss` | PROVED (one *Look*); premises: the same, and a low follower not below its row under `B` |
| p. 188, **item (1), the follower**: with all leaders on their base columns, place and new target are within `1/4` of one row, so it moves by at most `1/2` | `SevenAfterPhase.follower_phase`, `follower_loss` | PROVED (one *Look*); premises: the cells, no complete break |
| what sinks a leader: a call from a follower of a rank not smaller than that of `f`, or the height of `f` | `SevenAfterPhase.sunk_look` | PROVED (one *Look*); premises: the cells, `n ≥ 5`, `b ≠ 0`, `f` low |
| **item (1) on runs**: when the leader is sunk for the first time, its new target is at most `1/4` below the last row under `B'`, and the level of the followers is at least `B' - 1/4`, or they are all on the height of `f` or on their rows under it; `B'` is `B` less the losses before | `SevenAfterPhase.sunk_run` | PROVED, the premises of a run, `f` not raised before, and a follower gets a new target later |
| a leader on or outside its base column shows no signal | `SevenAfterPhase.Side.sig` | PROVED |
| **item (3), one low follower**: every new target is at most `1/2 + N (κ - 1) + M/2` below the last row under `B`; `N` counts the calls of `f` for a larger rank, `M` the last phases that lower `f`; all other last phases cost nothing | `SevenAfterPhase.phase_floor` | PROVED, the premises of a run; ways out, strictly before the time in question: `Sunk`, `Raised` |
| **item (3), two low followers of one half**: at most `1/2 + M/2` below, with any number of calls and of wrong ranks | `SevenAfterPhase.two_phase_floor` | PROVED, the premises of a run for both, `l` at or above `B + κ - 1`; ways out: `Sunk`, `Raised` for one of the two |
| item (2): on runs, whether the loss can repeat after `Sunk` or `Raised` | | NOT PROVED, not refuted |
| a bound for `M` or `N` | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.

## Why a last phase of the leader costs nothing

A signal point of an end base is strictly inside.  So a leader on or outside its base column shows no signal, at whatever height it
stands.  When it goes inside again, it does so in a sound view under some `Ξ`, and then every low follower of its half is exactly on its
row under `Ξ`: the follower holds the level, not the leader.  This fails only if the pair is no longer low.  That is `Sunk`, a call to a row
not above `f`, or `Raised`.  A last phase of `f` itself moves `f` by at most `1/2`.

## Search: evidence, not a proof

The program of task 7240 (residues modulo a 61-bit prime with a double beside them; signs from the double; a state is dropped after a
comparison of unequal numbers closer than `10⁻⁹`) with new bookkeeping, about 5 CPU-minutes.

* **Idle starts**, the only starts of a run in the model: 616 runs of 3 to 4 seconds (`n = 6` with 2 colours: 372, with 3 colours: 140;
  `n = 8` with 2 colours: 104); 578 ended by themselves.  The floors were tested `3.7·10⁷` times without a violation, with `5.8·10⁶` last
  phases that lowered `f`.  After a last phase had touched the pair, no later signal had a level below the level `B` held before.
* **Planted old targets**: the loss repeats.  `n = 6`, colours `2 2 | 1 2`, both leaders of colour `2`; all robots are in place under
  `Ξ = 0`, and the follower of colour `1` has an old target `32` below.  Both leaders are called to the row of colour `2`; the old target
  brings the last follower to this height; the service starts again there, `κ + 1/2 = 5/2` lower.  The loss was `4.93` after 8 last phases, when the
  run was cut.  No run from an idle start that reaches this state was found.  So it refutes neither `LowWide` nor a theorem about runs;
  it shows that an argument about what follows `Sunk` has to use a bound for the old targets.
* **The loss `1/2` of a follower is attained** from an idle start: `n = 6`, colours `1 2 | 2 2`, both leaders of colour `1` at `(b, 0)`, heights
  `-5/4, -5/2, -5/2, -5/2`: the first follower goes from `1/4` above its row to `1/4` below it.  (By the program, no Lean statement.)
  Whether the `1/4` of the leader is attained was not examined.
* **Control**: the transient homecoming of task 7160 is found.  Three short runs with `n = 5` gave no violation, so they are no control.
* Limits: robots stop only at special heights; states with a leader out over a low follower were dropped.

## What is left (a flat list)

1. What follows `Sunk` and `Raised` on runs: the pair is no longer low there (item (2)).
2. A bound for the targets that are older than `s`, and with it for the number of rounds.
3. Bounds for `N` and `M`.
4. `LowWide` for even `n`.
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

namespace SevenAfterPhase

open SevenSpan (Look plc tgt)
open SevenLowWide (Low Kept Fair offs_sign)
open SevenSecondRound (New Raised)
open SevenRoundExits (Held TooLow calls col_of)

/-! ## One *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i f l : Fin n} {z p : ℝ × ℝ} {b B β : ℝ}

/-- **All that a leader does from its base column**, `b ≠ 0`, in the order of the text: it keeps its height and does not go inside; or it
goes straight down, and then no follower is more than `3/4` below it; or it serves under its own height, all followers of its half
being on this height or on their rows under it; or it goes to `(b, Ξ)` for a service, all followers being on `Ξ` or on their rows
under `Ξ`; or it is in a **last phase** under `Ξ`, all followers being within `1/4` of their rows and those
off their rows of one colour, and goes to `(b, Ξ)` or to the row of a
follower that is off its row by exactly `1/4`. -/
theorem leader_base (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hx : (x l).1 = b)
    (hL : Look col x l z) :
    (z.2 = (x l).2 ∧ 0 ≤ offs b z.1) ∨
    (z.1 = b ∧ z.2 ≤ (x l).2 ∧ ∀ g, Inner n (x g).1 → (x l).2 ≤ (x g).2 + 3 / 4) ∨
    ((∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 = (x l).2 ∨ (x g).2 = row (x l).2 (rk (palette col) (col g))) ∧
      (x l).2 - 1 / 3 ≤ z.2 ∧ Kept e col b (x l).2 (x l) z) ∨
    (∃ Ξ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (b, Ξ) β ∧
      ∀ g, Inner n (x g).1 → (x g).2 = Ξ ∨ (x g).2 = row Ξ (rk (palette col) (col g))) ∨
    ∃ Ξ h β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (b, h) β ∧
      (∀ g, Inner n (x g).1 → |(x g).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4) ∧
      (∀ g g', Inner n (x g).1 → Inner n (x g').1 → (x g).2 ≠ row Ξ (rk (palette col) (col g)) →
        (x g').2 ≠ row Ξ (rk (palette col) (col g')) → col g = col g') ∧
      (h = Ξ ∨ ∃ g, Inner n (x g).1 ∧ |(x g).2 - row Ξ (rk (palette col) (col g))| = 1 / 4 ∧ h = row Ξ (rk (palette col) (col g))) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hne : ∀ {g}, Inner n (x g).1 → g ≠ l := fun hg h => SevenSpan.not_lead hg (h ▸ hl)
  have hm : ∀ {g}, Inner n (x g).1 → (lower (x l).2 x g, col g) ∈ Q := fun hg => hQ.mem (hne hg)
  have o0 : offs b (x l).1 = 0 := by rw [hx, offs_sign h0, sub_self, mul_zero]
  have lev : t.2 = 0 → 0 ≤ offs b t.1 → ((partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 ∧
      0 ≤ offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1) := fun h h' => by
    refine ⟨by unfold partWay; simp only; rw [h]; ring, ?_⟩
    rw [SevenLevels.offs_part h0, o0]
    have := mul_nonneg b0 h'
    simpa using this
  have stay : t = ((x l).1, 0) → _ := fun h => lev (by rw [h]) (by rw [h]; exact o0.ge)
  have out : ∀ a : ℝ, 0 ≤ a → t = (b + outward σ b (x l).1 * a, 0) → _ := fun a ha h => lev (by rw [h]) (by
    rw [h, offs_sign h0]; unfold outward; rw [ite_eq_right h0]; simp only
    rcases sign_cases h0 with h | h <;> rw [h] <;> linarith)
  have nout : ¬ Three.Outside b (x l).1 := fun h => by
    unfold Three.Outside at h
    rw [ite_eq_right h0, hx, sub_self, mul_zero] at h
    exact lt_irrefl _ h
  rcases hs with ⟨-, H, hH, ht⟩ | ⟨-, ⟨-, h, -, ht⟩ | ⟨-, ht⟩⟩
  · left
    have h1 : (0 : ℝ) = H + offs b (x l).1 / 4 := (hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2).2
    rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · have hbb := wide_unique hn hb' hl.1 hw' hl.2
      refine stay ?_
      rw [ht, hbb, hx]
      exact Prod.ext rfl (by simp only; linarith)
  · left
    rcases ht with ⟨hu, -⟩ | ⟨-, ht⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact stay ht
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  rw [wide_unique hn hb' hl.1 hw' hl.2] at ht
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  swap
  · rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hk, ⟨-, ht⟩ | ⟨h, ht⟩⟩⟩
    · rw [o0] at h; norm_num at h
    · exact .inl (out _ (by norm_num) ht)
    · exact .inl (out (1 / 2) (by norm_num) (by rw [ht]; exact Prod.ext (by simp only; ring) rfl))
    · refine .inr (.inl ⟨?_, ?_, fun g hg => ?_⟩)
      · rw [ht]; unfold partWay; simp only; rw [hx]; ring
      · rw [ht]; unfold partWay; simp only
        nlinarith [mul_nonneg b0 (by linarith [not_le.1 hk] : 0 ≤ -(w - 2 * (palette col).card - 2))]
      · have h1 : w ≤ (x g).2 - (x l).2 := hw _ (inner_tidy (hm hg) hg) hg.foll
        by_contra h2
        exact h ⟨by rw [o0]; norm_num, by linarith⟩
  have near : ∀ q ∈ Q, ∀ b₁, Base n b₁ → Wide q.1.1 b₁ → Near q.1.1 b₁ := fun q hq b₁ h1 h2 =>
    (hS.1 b₁ h1 q (Finset.mem_insert_of_mem hq) h2).1
  have hT : tidy n Q = Q := tidy_eq near
  have rob : ∀ q ∈ Q, Foll n q.1.1 → ∃ j, Inner n (x j).1 ∧ q = (lower (x l).2 x j, col j) := fun q hq hqf => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact ⟨j, fun b₁ h1 h2 => hqf _ h1 (near _ hq _ h1 h2), rfl⟩
  have good : ∀ {Ξ : ℝ} {g}, Good (palette col) Ξ (lower (x l).2 x g, col g) →
      (x g).2 = Ξ + (x l).2 ∨ (x g).2 = row (Ξ + (x l).2) (rk (palette col) (col g)) := fun {Ξ g} h => by
    rcases h with h | h
    · have h : (x g).2 - (x l).2 = Ξ := h
      left; linarith
    · have h : (x g).2 - (x l).2 = row Ξ (rk (palette col) (col g)) := h
      right; rw [SevenSecondRound.row_shift]; linarith
  have brk : Three.BreakMove σ n Q b (x l).1 t → ((partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 ∧
      0 ≤ offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1) := fun hB => by
    obtain ⟨v, -, h⟩ := hB
    rcases h with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩
    · exact absurd h.1 nout
    · exact out _ (by norm_num) ht
    · exact absurd (not_not.1 h).1 nout
  -- the service at the own height
  have serve : ∀ Ξ, SideOK n (palette col) Q b ((x l).1, 0) Ξ → SignalStep σ n (palette col) Q b (x l).1 Ξ t →
      ((partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 ∧ 0 ≤ offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1) ∨
      ((∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 = (x l).2 ∨ (x g).2 = row (x l).2 (rk (palette col) (col g))) ∧
        (x l).2 - 1 / 3 ≤ (partWay (x l) (t.1, t.2 + (x l).2) β).2 ∧
        Kept e col b (x l).2 (x l) (partWay (x l) (t.1, t.2 + (x l).2) β)) := fun Ξ hO ht => by
    have hΞ : (0 : ℝ) = Ξ := hO.2.2.2 hx
    subst hΞ
    rcases ht with ⟨-, ⟨-, q, hq, ⟨hqf, hqo, -⟩, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨h, -⟩
    · right
      obtain ⟨j, hj, rfl⟩ := rob q hq hqf
      have a := col_of hc hj
      have hjo : Own b (x j).1 := hqo
      have sh := SevenSecondRound.sig_shift n (palette col).card b 0 (x l).2 (x j).1 (rk (palette col) (col j))
      rw [zero_add] at sh
      have fair : Fair e col b (x l).2 (t.1, t.2 + (x l).2) := by
        refine ⟨j, a ▸ hj.foll, a ▸ hjo, ?_⟩
        rw [← a, sh, ht]; rfl
      refine ⟨fun g hg hgo => ?_, ?_, ?_⟩
      · have := good (hO.1 _ (hm hg) hg.foll hgo)
        rwa [zero_add] at this
      · have h1 : (0 : ℝ) - 1 / 3 ≤ t.2 := by
          rw [ht]; exact SevenLowWide.sig_floor n (palette col).card (rk (palette col) (col j)) b 0 (x j).1
        unfold partWay; simp only
        nlinarith
      · have K0 := Kept.ray (β := β) hl.1 fair le_rfl zero_le_one b0 b1
        rwa [show partWay (b, (x l).2) (t.1, t.2 + (x l).2) 0 = x l from
          Prod.ext (by unfold partWay; simp only; rw [hx]; ring) (by unfold partWay; simp only; ring)] at K0
    · exact .inl (stay ht)
    · exact absurd ⟨hx, rfl⟩ h
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, Ξ, ⟨-, hO⟩, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, Ξ, ⟨hRd, -⟩, ht⟩ | ⟨-, ⟨-, Ξ, hG, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact .inl (stay ht)
  · exact .inl (brk ht)
  · exact (serve Ξ hO ht).imp_right fun h => .inr (.inl h)
  · exact .inl (stay ht)
  · -- the final phase
    have off_eq : ∀ g, off (palette col) Ξ (lower (x l).2 x g, col g) =
        (x g).2 - row (Ξ + (x l).2) (rk (palette col) (col g)) := fun g => by
      rw [SevenSecondRound.row_shift]
      show (x g).2 - (x l).2 - row Ξ (rk (palette col) (col g)) = _
      ring
    have hall : ∀ g, Inner n (x g).1 → |(x g).2 - row (Ξ + (x l).2) (rk (palette col) (col g))| ≤ 1 / 4 := fun g hg => by
      rw [← off_eq]; exact (hRd.1.1.2.1 _ (hm hg) hg.foll).1
    have lone : ∀ g g', Inner n (x g).1 → Inner n (x g').1 → (x g).2 ≠ row (Ξ + (x l).2) (rk (palette col) (col g)) →
        (x g').2 ≠ row (Ξ + (x l).2) (rk (palette col) (col g')) → col g = col g' := fun g g' hg hg' h h' =>
      hRd.1.2 _ (hm hg) _ (hm hg') hg.foll hg'.foll (by rw [off_eq]; exact sub_ne_zero.2 h) (by rw [off_eq]; exact sub_ne_zero.2 h')
    rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, k, ⟨q, hq, hqf, hk, h⟩, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
    · exact .inr (.inr (.inr (.inr ⟨Ξ + (x l).2, Ξ + (x l).2, β, b0, b1, by rw [ht], hall, lone, .inl rfl⟩)))
    · obtain ⟨j, hj, rfl⟩ := rob q hq hqf
      have hk : rk (palette col) (col j) = k := hk
      refine .inr (.inr (.inr (.inr ⟨Ξ + (x l).2, row (Ξ + (x l).2) k, β, b0, b1, ?_, hall, lone, .inr ⟨j, hj, ?_, by rw [hk]⟩⟩)))
      · rw [ht, SevenSecondRound.row_shift]
      · rw [← off_eq]
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        · rw [abs_neg, abs_of_pos (by norm_num)]
        · rw [abs_of_pos (by norm_num)]
    · exact .inr (.inr (.inr (.inr ⟨Ξ + (x l).2, Ξ + (x l).2, β, b0, b1, by rw [ht], hall, lone, .inl rfl⟩)))
    · exact .inl (stay ht)
  · rcases ht with ⟨hR, ht⟩ | ⟨-, ht⟩
    · have hO := hR.1
      rw [hT] at hO
      exact (serve Ξ hO ht).imp_right fun h => .inr (.inl h)
    · exact .inr (.inr (.inr (.inl ⟨Ξ + (x l).2, β, b0, b1, by rw [ht], fun g hg => good (hG.1 _ (hm hg) hg.foll)⟩)))
  · exact .inl (brk ht)

/-- **A leader on its base column, in short**: it keeps its height and does not go inside; or it stays on the base
column; or it serves under its own height, and every low follower of its half is exactly on its row under it. -/
theorem base_low (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hx : (x l).1 = b)
    (hL : Look col x l z) :
    (z.2 = (x l).2 ∧ 0 ≤ offs b z.1) ∨ z.1 = b ∨
      ((∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 + 3 / 4 < (x l).2 → (x g).2 = row (x l).2 (rk (palette col) (col g))) ∧
        (x l).2 - 1 / 3 ≤ z.2 ∧ Kept e col b (x l).2 (x l) z) := by
  have on : ∀ (h β : ℝ), (partWay (x l) (b, h) β).1 = b := fun h β => by unfold partWay; simp only; rw [hx]; ring
  rcases leader_base hn hc hl h0 hx hL with h | ⟨h, -⟩ | ⟨h1, h2⟩ | ⟨Ξ, β, -, -, h, -⟩ | ⟨Ξ, h', β, -, -, h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨fun g hg hgo hgl => (h1 g hg hgo).resolve_left fun h => by linarith, h2⟩)
  · exact .inr (.inl (by rw [h]; exact on _ _))
  · exact .inr (.inl (by rw [h]; exact on _ _))

/-- **The new level of the leader and its loss in one *Look*.**  From its base column over a low follower `f` of its half that is not below
its row under `B`, the new target of a leader is at most `1/3` below its place, or at most `1/4` below the last row under `B`. -/
theorem leader_loss (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hx : (x l).1 = b)
    (hf : Inner n (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hB : row B (rk (palette col) (col f)) ≤ (x f).2)
    (hL : Look col x l z) : (x l).2 - 1 / 3 ≤ z.2 ∨ row B (palette col).card - 1 / 4 ≤ z.2 := by
  have r1 := SevenSecondRound.row_anti (rk_le (palette col) (col f)) B
  have way : ∀ {h β : ℝ}, 0 ≤ β → β ≤ 1 → row B (palette col).card - 1 / 4 ≤ h →
      row B (palette col).card - 1 / 4 ≤ (partWay (x l) (b, h) β).2 := fun {h β} b0 b1 hh =>
    Settle.le_mix b0 b1 (by linarith) hh
  rcases leader_base hn hc hl h0 hx hL with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨Ξ, β, b0, b1, rfl, h⟩ | ⟨Ξ, h', β, b0, b1, rfl, h1, -, h2⟩
  · left; linarith
  · linarith [h f hf]
  · exact .inl h
  · right
    refine way b0 b1 ?_
    have k0 : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
    rcases h f hf with h | h
    · linarith
    · unfold row at h hB r1 ⊢; linarith
  · right
    refine way b0 b1 ?_
    have a := (abs_le.1 (h1 f hf)).2
    have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases h2 with rfl | ⟨g, -, -, rfl⟩
    · unfold row at a hB ⊢; linarith
    · have r2 := SevenSecondRound.row_anti (rk_le (palette col) (col g)) Ξ
      unfold row at a hB r2 ⊢; linarith

/-- **What sinks a leader.**  If a leader on its base column over a low follower `f` of its half takes a new target on this column that is at most `3/4`
above `f`, then this is a last phase under some `Ξ` with all followers within `1/4` of their rows, in which it is called to the row of a follower `g`
whose rank is not smaller than that of `f`; or it goes to the height of `f`, all followers being on this height or on their rows under it. -/
theorem sunk_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hx : (x l).1 = b)
    (hf : Inner n (x f).1) (ho : Own b (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : Look col x l z) (hz : z.2 ≤ (x f).2 + 3 / 4) :
    (∃ Ξ g β, 0 ≤ β ∧ β ≤ 1 ∧ (∀ j, Inner n (x j).1 → |(x j).2 - row Ξ (rk (palette col) (col j))| ≤ 1 / 4) ∧
      Inner n (x g).1 ∧ rk (palette col) (col f) ≤ rk (palette col) (col g) ∧
      |(x g).2 - row Ξ (rk (palette col) (col g))| = 1 / 4 ∧ z = partWay (x l) (b, row Ξ (rk (palette col) (col g))) β) ∨
    ∀ j, Inner n (x j).1 → (x j).2 = (x f).2 ∨ (x j).2 = row (x f).2 (rk (palette col) (col j)) := by
  have r1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette _ f)
  have low : ∀ {h β : ℝ}, 0 ≤ β → β ≤ 1 → (partWay (x l) (b, h) β).2 ≤ (x f).2 + 3 / 4 → h ≤ (x f).2 + 3 / 4 := fun {h β} b0 b1 h1 => by
    by_contra h2
    have h3 : (partWay (x l) (b, h) β).2 = (x l).2 + β * (h - (x l).2) := rfl
    have := SevenLevels.lt_part b0 b1 hlow (not_le.1 h2)
    linarith
  rcases leader_base hn hc hl h0 hx hL with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, h', -⟩ | ⟨Ξ, β, b0, b1, rfl, h⟩ |
    ⟨Ξ, h', β, b0, b1, rfl, h1, h3, h2⟩
  · linarith
  · linarith [h f hf]
  · have a := (h f hf ho).resolve_left fun h => by linarith
    unfold row at a; linarith
  · right
    have a := low b0 b1 hz
    rcases h f hf with h' | h'
    · rw [h']; exact h
    · unfold row at h'; linarith
  · left
    have a := low b0 b1 hz
    have p := abs_le.1 (h1 f hf)
    rcases h2 with rfl | ⟨g, hg, hq, rfl⟩
    · unfold row at p; linarith [p.2]
    · refine ⟨Ξ, g, β, b0, b1, h1, hg, ?_, hq, rfl⟩
      by_cases hfr : (x f).2 = row Ξ (rk (palette col) (col f))
      · by_contra hk
        have hk : ((rk (palette col) (col g) : ℕ) : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast not_le.1 hk
        rw [hfr] at a; unfold row at a; linarith
      · exact (congrArg (rk (palette col)) (h3 f g hf hg hfr fun h => by
          rw [h, sub_self, abs_zero] at hq; norm_num at hq)).le

/-- **One *Look* of a follower while all leaders are on their base columns.**  A new target comes from a last phase under one `Ξ`: all other
followers are within `1/4` of their rows, and place and new target of the follower itself are within `1/4` of the row of one rank `k`,
the rank that it takes for its own. -/
theorem follower_phase (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hA : ∀ b l, Leads x b l → (x l).1 = b) (hz : z ≠ x i) :
    ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧
      (∀ g, g ≠ i → Inner n (x g).1 → |(x g).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4) ∧
      |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |z.2 - row Ξ k| ≤ 1 / 4 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hP := SevenSpan.pts_iff hQ
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hP).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨hsig, k1, k2, hO, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    have h1 := hA b j ⟨hb, wide_of_near hnear⟩
    have h2 := (SevenLowWide.sig_circle (Ξ := Ξ) hb ⟨e i, (e i).isLt, col_of hc hi⟩ hO hfo k1 k2).2.1
    rw [← hsig] at h2
    exact h2 h1
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have p1 := (abs_le.1 (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi.foll).1)
  change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') ∧ (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 1 / 4 at p1
  have fl : ∀ τ : ℝ, t = ((x i).1, τ) → |τ - row Ξ (rk (palette col) c')| ≤ 1 / 4 →
      |(partWay (x i) (t.1, t.2 + (x i).2) β).2 - row (Ξ + (x i).2) (rk (palette col) c')| ≤ 1 / 4 := fun τ h h1 => by
    obtain ⟨h1, h2⟩ := abs_le.1 h1
    rw [h, SevenSecondRound.row_shift, abs_le]; unfold partWay; simp only
    constructor
    · nlinarith [mul_nonneg b0 (by linarith : 0 ≤ τ - row Ξ (rk (palette col) c') + 1 / 4),
        mul_nonneg (sub_nonneg.2 b1) (by linarith [p1.1] : 0 ≤ (0 : ℝ) - row Ξ (rk (palette col) c') + 1 / 4)]
    · nlinarith [mul_nonneg b0 (by linarith : 0 ≤ 1 / 4 - (τ - row Ξ (rk (palette col) c'))),
        mul_nonneg (sub_nonneg.2 b1) (by linarith [p1.2] : 0 ≤ 1 / 4 - ((0 : ℝ) - row Ξ (rk (palette col) c')))]
  refine ⟨Ξ + (x i).2, rk (palette col) c', rk_pos hc', rk_le _ _, fun g hg hgi => ?_, ?_, ?_⟩
  · have a := (hR.1.1.2.1 _ (Finset.mem_insert_of_mem (hQ.mem hg)) hgi.foll).1
    change |(x g).2 - (x i).2 - row Ξ (rk (palette col) (col g))| ≤ 1 / 4 at a
    rw [SevenSecondRound.row_shift]
    rwa [show (x g).2 - (row Ξ (rk (palette col) (col g)) + (x i).2) = (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) by ring]
  · rw [SevenSecondRound.row_shift, abs_le]; constructor <;> linarith [p1.1, p1.2]
  · rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · refine fl _ ht ?_
      rw [show row Ξ (rk (palette col) c') - 1 / 4 - row Ξ (rk (palette col) c') = -(1 / 4) by ring, abs_neg, abs_of_pos (by norm_num)]
    · refine fl _ ht ?_
      rw [show row Ξ (rk (palette col) c') + 1 / 4 - row Ξ (rk (palette col) c') = 1 / 4 by ring, abs_of_pos (by norm_num)]
    · exact absurd ht stay
    · refine fl _ ht ?_
      rw [sub_self, abs_zero]; norm_num

/-- **The loss of a follower in one last phase** is at most `1/2`. -/
theorem follower_loss (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hA : ∀ b l, Leads x b l → (x l).1 = b) : |z.2 - (x i).2| ≤ 1 / 2 := by
  by_cases hz : z = x i
  · rw [hz, sub_self, abs_zero]; norm_num
  obtain ⟨Ξ, k, -, -, -, h1, h2⟩ := follower_phase hc hi hL hW hA hz
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The leader is held over `B`, or on or outside its base column** with its place and its target. -/
def Side (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b B : ℝ) (p z : ℝ × ℝ) : Prop :=
  Held e col b B p z ∨ (0 ≤ offs b p.1 ∧ 0 ≤ offs b z.1)

theorem Side.mono {B' : ℝ} (h : Side e col b B p z) (hB : B' ≤ B) : Side e col b B' p z := h.imp_left fun h => h.mono hB

theorem Side.move (h0 : b ≠ 0) (h : Side e col b B p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Side e col b B (partWay p z β) z :=
  h.imp (fun h => h.move b0 b1) fun ⟨h1, h2⟩ => ⟨by
    rw [SevenLevels.offs_part h0]; exact Settle.le_mix b0 b1 h1 h2, h2⟩

/-- **A leader on or outside its base column shows no signal**; so `Side` is as good as `Held` for the signals. -/
theorem Side.sig {k : ℕ} {Ξ : ℝ} (hb : Base n b) (h0 : b ≠ 0) (h : Side e col b B p z) (hf : Foll n ((e i : ℕ) - half n))
    (ho : Own b ((e i : ℕ) - half n)) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hp : p = sig n (palette col).card b Ξ ((e i : ℕ) - half n) k) : B ≤ Ξ := by
  rcases h with h | ⟨h, -⟩
  · exact h.sig hb h0 hf ho k1 k2 hp
  · have := SevenLowWide.sig_inside (Ξ := Ξ) hb h0 ⟨e i, (e i).isLt, rfl⟩ ho hf k1 k2
    rw [← hp] at this
    linarith

/-- **One *Look* of the leader over a low follower `f`** keeps `Side`, whatever the phase; and if it takes a new way in a sound view that is
neither on nor outside the base column, every low follower of its half is on its row under one `Ξ`. -/
theorem side_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 ≤ 0)
    (hf : Inner n (x f).1) (ho : Own b (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : Look col x l z) :
    (0 ≤ offs b (x l).1 ∧ 0 ≤ offs b z.1) ∨ (z.2 = (x l).2 ∧ offs b (x l).1 ≤ offs b z.1) ∨
      ∃ Ξ, (∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 + 3 / 4 < (x l).2 → (x g).2 = row Ξ (rk (palette col) (col g))) ∧
        Kept e col b Ξ (x l) z := by
  by_cases hx : (x l).1 = b
  · have o0 : ∀ {u : ℝ}, u = b → 0 ≤ offs b u := fun {u} h => by rw [h, offs_sign h0, sub_self, mul_zero]
    rcases base_low hn hc hl h0 hx hL with ⟨-, h⟩ | h | ⟨h1, -, h2⟩
    · exact .inl ⟨o0 hx, h⟩
    · exact .inl ⟨o0 hx, o0 h⟩
    · exact .inr (.inr ⟨_, h1, h2⟩)
  · rcases SevenRoundExits.leader_look hn hc hl h0 hin hf ho hlow hL with h | h | h
    · exact .inr (.inl h)
    · exact absurd h.1 hx
    · exact .inr (.inr h)

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The leader `l` is sunk to its follower `f`** at time `u`: from its base column it takes a new target on this column that is at most `3/4`
above `f`.  In a last phase this is a call to a row that is not above the row of `f`. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (u : ℕ) : Prop :=
  New r α c l u ∧ (plc r α c u l).1 = b ∧ (tgt r α c (u + 1) l).1 = b ∧ (tgt r α c (u + 1) l).2 ≤ (plc r α c u f).2 + 3 / 4

/-- **A last phase lowers `f`** at time `u`: all leaders are on their base columns, and `f` takes a new target below its place. -/
def Lowered (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop :=
  New r α c f u ∧ (∀ b' l', Leads (plc r α c u) b' l' → (plc r α c u l').1 = b') ∧ (tgt r α c (u + 1) f).2 < (plc r α c u f).2

/-- **How often a last phase lowers `f`** at the times `v` with `s ≤ v < t`. -/
def lows (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) (s t : ℕ) : ℕ :=
  ((Finset.Ico s t).filter fun v => Lowered r α c f v).card

theorem count_succ (P : ℕ → Prop) {s t : ℕ} (h : s ≤ t) :
    ((Finset.Ico s (t + 1)).filter P).card = ((Finset.Ico s t).filter P).card + if P t then 1 else 0 := by
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} (h0 : b ≠ 0) {f g l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  (he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1)
include hδ hr hn h2 hF h0 he

/-- **The low state of a pair in one half goes through last phases**: it stays at each event that neither sinks the leader nor raises the
follower, as long as the leader has not gone outside in a low state. -/
theorem low_step {t : ℕ} (hl : Leads (plc r α c t) b l) (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hin : offs b (plc r α c t l).1 ≤ 0) (low : Low (plc r α c t) (tgt r α c t) f l) (hS : ¬ Sunk r α c b l f t)
    (hR : ¬ Raised r α c f t)
    (hO : ∀ u, t ≤ u → u ≤ t + 1 → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l)) :
    Low (plc r α c (t + 1)) (tgt r α c (t + 1)) f l ∧ offs b (plc r α c (t + 1) l).1 ≤ 0 := by
  have raise : (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 := not_lt.1 fun h =>
    hR ⟨fun h' => by rw [h'] at h; exact absurd low.1 (not_le.2 h), h⟩
  rcases SevenLevels.low_or hδ hr hn h2 hF h0 hl hf hin low (t + 1) t.le_succ with h | ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h⟩
  · exact h
  · exact absurd h (hO u u1 u2)
  obtain rfl : u = t := by omega
  rcases h with ⟨hi, ⟨hx, -⟩ | ⟨b', l', Ξ, k, hne, hl₁, ho₁, -⟩⟩ | ⟨-, h⟩
  · rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le) with
      ⟨hx', hy⟩ | ⟨i, β, β0, β1, hp, hj, hy⟩ | ⟨i, -, hx', hj, hK⟩
    · rw [hx', hy]; exact ⟨low, hin⟩
    · have pl : plc r α c (u + 1) l = plc r α c u l := by
        by_cases h : l = i
        · subst h; rw [hp, hi]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
        · exact hj l h
      have pf : (tgt r α c u f).2 ≤ (plc r α c (u + 1) f).2 ∧ (plc r α c (u + 1) f).2 ≤ (plc r α c u f).2 := by
        by_cases h : f = i
        · subst h; rw [hp]; exact ⟨Settle.le_mix β0 β1 low.1 le_rfl, Settle.mix_le β0 β1 le_rfl low.1⟩
        · rw [hj f h]; exact ⟨low.1, le_rfl⟩
      unfold Low
      rw [hy, pl]
      exact ⟨⟨pf.1, by linarith [pf.2, low.2.1], by linarith [pf.2, low.2.2]⟩, hin⟩
    · rw [hx']
      refine ⟨⟨raise, low.2.1, ?_⟩, hin⟩
      by_cases hN : New r α c l u
      swap
      · rw [not_not.1 hN]; exact low.2.2
      have hli : l = i := by by_contra h; exact hN (hj l h)
      subst hli
      rcases base_low hn (he u) hl h0 hx hK with ⟨h, -⟩ | h | ⟨h1, h2, -⟩
      · rw [h]; exact low.2.1
      · by_contra h'
        exact hS ⟨hN, hx, h, not_lt.1 h'⟩
      · have a := h1 f hf ho low.2.1
        have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
        unfold row at a; linarith
  · exact absurd (SevenLowWide.own_one hl.1 h0 hl₁.1 ⟨e f, (e f).isLt, col_of (he u) hf⟩ ho ho₁) hne
  · exact absurd raise (not_le.2 h)

/-- What a new target of `f` comes from: a last phase, in which it moves by at most `1/2`; or its own leader stands on a signal point. -/
theorem follower_new {u : ℕ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l) (hf : Inner w.1.n (plc r α c u f).1)
    (ho : Own b (plc r α c u f).1) (hN : New r α c f u) :
    ((∀ b' l', Leads (plc r α c u) b' l' → (plc r α c u l').1 = b') ∧ (plc r α c u f).2 - 1 / 2 ≤ (tgt r α c (u + 1) f).2) ∨
    ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧
      plc r α c u l = sig w.1.n (palette w.1.col).card b Ξ ((e f : ℕ) - half w.1.n) k ∧
      (∀ g, g ≠ f → Inner w.1.n (plc r α c u g).1 → Own b (plc r α c u g).1 → (plc r α c u g).2 = Ξ ∨
        (plc r α c u g).2 = row Ξ (rk (palette w.1.col) (w.1.col g))) ∧ row Ξ k ≤ (tgt r α c (u + 1) f).2 := by
  obtain ⟨h1, -, hK⟩ := hN.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le)
  have hx := col_of (he u) hf
  rcases SevenRoundExits.follower_signal (he u) hf hK hW with h | h | ⟨b', l', Ξ, k, hl', ho', k1, k2, hs, hg, hz⟩
  · exact absurd (h.trans h1.symm) hN
  · exact .inl ⟨h, by linarith [(abs_le.1 (follower_loss (he u) hf hK hW h)).1]⟩
  · obtain rfl := SevenLowWide.own_one hl.1 h0 hl'.1 ⟨e f, (e f).isLt, hx⟩ ho ho'
    obtain rfl := SevenSpan.lead_one hn (he u) hl hl'
    exact .inr ⟨Ξ, k, k1, k2, by rw [hs, hx], hg, hz⟩

/-- **The floor of one new target, in every phase.**  If `l` is held over `B` or is on or outside its base column, and the target of its low
follower `f` is not below its row under `B`, then no new target of any follower is more than `1/2` below the last row under `B`. -/
theorem side_floor (ho2 : ¬ Odd w.1.n) {u : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l)
    (hf : Inner w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hlow : Low (plc r α c u) (tgt r α c u) f l)
    (hH : Side e w.1.col b B (plc r α c u l) (tgt r α c u l))
    (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c u f).2) {h : Fin w.1.n}
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 := by
  have hx := col_of (he u) hf
  have hfo : Foll w.1.n ((e f : ℕ) - half w.1.n) := hx ▸ hf.foll
  have hoo : Own b ((e f : ℕ) - half w.1.n) := hx ▸ ho
  have key : ∀ {Ξ : ℝ} {k : ℕ} {z : ℝ}, B ≤ Ξ → k ≤ (palette w.1.col).card → row Ξ k ≤ z → row B (palette w.1.col).card - 1 / 2 ≤ z :=
    fun h1 h2 h3 => by
      have a := SevenSecondRound.row_anti h2 B
      unfold row at a h3 ⊢; linarith
  have hpf := hB.trans hlow.1
  have ra := SevenSecondRound.row_anti (rk_le (palette w.1.col) (w.1.col f)) B
  by_cases hhf : h = f
  · subst hhf
    rcases follower_new hδ hr hn h2 hF h0 he hW hl hf ho hN with ⟨-, h1⟩ | ⟨Ξ, k, k1, k2, hs, -, hz⟩
    · linarith
    · exact key (hH.sig hl.1 h0 hfo hoo k1 k2 hs) k2 hz
  obtain ⟨Ξ, h1 | h1⟩ := SevenSecondRound.level_run hr hn ho2 h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le) hW hh hN
  · obtain ⟨-, -, ⟨k, -, k2, hz⟩, -, hall⟩ := h1
    refine key ?_ k2 hz
    rcases hall f (Ne.symm hhf) hf with a | ⟨a, a'⟩ | ⟨-, -, b', l', hl', ho', hs⟩
    · rw [a] at hpf; unfold row at hpf; linarith
    · have := (a' b l hl).2
      linarith [hlow.2.1]
    · obtain rfl := SevenLowWide.own_one hl.1 h0 hl'.1 ⟨e f, (e f).isLt, hx⟩ ho ho'
      obtain rfl := SevenSpan.lead_one hn (he u) hl hl'
      rw [hx] at hs
      exact hH.sig hl.1 h0 hfo hoo (rk_pos (mem_palette _ f)) (rk_le _ _) hs
  · have a := (abs_le.1 (h1.2.2 f (Ne.symm hhf) hf)).2
    have hz := h1.2.1
    unfold row at a hz hpf ⊢
    linarith

/-- **One step of the way of `l`** over a low follower `f`: `Side` stays. -/
theorem side_step {t : ℕ} {B : ℝ} (hl : Leads (plc r α c t) b l) (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (low : Low (plc r α c t) (tgt r α c t) f l) (hin : offs b (plc r α c t l).1 ≤ 0)
    (i1 : Side e w.1.col b B (plc r α c t l) (tgt r α c t l))
    (i2 : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) :
    Side e w.1.col b B (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
  rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
    ⟨hx', hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx', hj, hK⟩
  · rw [hx', hy]; exact i1
  · rw [hy]
    by_cases h1 : l = i
    · subst h1; rw [hi]; exact i1.move h0 β0 β1
    · rw [hj l h1]; exact i1
  · rw [hx']
    by_cases h1 : l = i
    swap
    · rw [hj l h1]; exact i1
    subst h1
    rcases side_look hn (he t) hl h0 hin hf ho low.2.1 hK with h | ⟨a1, a2⟩ | ⟨Ξ, a1, a2⟩
    · exact .inr h
    · exact i1.imp (fun h => h.out hl.1 h0 a1 a2) fun h => ⟨h.1, h.1.trans a2⟩
    · refine .inl (.inr ⟨Ξ, ?_, a2⟩)
      have a := (i2.trans low.1).trans (a1 f hf ho low.2.1).le
      unfold row at a; linarith

/-- **One step of the target of `f`**: it stays at or above its row under `B`; or `f` was called too low, and it is not below the last row
under `B`; or a last phase has lowered `f`, by at most `1/2`. -/
theorem target_step {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (low : Low (plc r α c t) (tgt r α c t) f l)
    (i1 : Side e w.1.col b B (plc r α c t l) (tgt r α c t l))
    (i2 : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) :
    row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 ∨
      (TooLow r α c b l f t ∧ row B (palette w.1.col).card ≤ (tgt r α c (t + 1) f).2) ∨
      (Lowered r α c f t ∧ row B (rk (palette w.1.col) (w.1.col f)) - 1 / 2 ≤ (tgt r α c (t + 1) f).2) := by
  by_cases hN : New r α c f t
  swap
  · rw [not_not.1 hN]; exact .inl i2
  have hx := col_of (he t) hf
  rcases follower_new hδ hr hn h2 hF h0 he hW hl hf ho hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, -, hz⟩
  · rcases le_or_gt (plc r α c t f).2 (tgt r α c (t + 1) f).2 with h | h
    · exact .inl ((i2.trans low.1).trans h)
    · exact .inr (.inr ⟨⟨hN, hA, h⟩, by linarith [low.1]⟩)
  · have h1 := i1.sig hl.1 h0 (hx ▸ hf.foll) (hx ▸ ho) k1 k2 hs
    rcases le_or_gt k (rk (palette w.1.col) (w.1.col f)) with hk | hk
    · have := SevenSecondRound.row_anti hk B
      left; unfold row at this hz ⊢; linarith
    · have := SevenSecondRound.row_anti k2 B
      refine .inr (.inl ⟨⟨hN, Ξ, k, hk, k2, by rw [hs, hx]⟩, ?_⟩)
      unfold row at this hz ⊢; linarith

/-- **One low follower, through all last phases**: until the leader is sunk to `f` or `f` is raised, the pair stays low, and `B` falls by
`κ - 1` each time `f` is called too low and by `1/2` each time a last phase lowers `f`. -/
theorem side_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hin : offs b (plc r α c s l).1 ≤ 0) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hH : Side e w.1.col b B (plc r α c s l) (tgt r α c s l))
    (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ Sunk r α c b l f u ∧ ¬ Raised r α c f u) →
      (∀ u, s ≤ u → u ≤ t → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l)) →
      (Low (plc r α c t) (tgt r α c t) f l ∧ offs b (plc r α c t l).1 ≤ 0) ∧
      Side e w.1.col b (B - (calls r α c b l f s t * ((palette w.1.col).card - 1) + lows r α c f s t / 2)) (plc r α c t l) (tgt r α c t l) ∧
        row (B - (calls r α c b l f s t * ((palette w.1.col).card - 1) + lows r α c f s t / 2)) (rk (palette w.1.col) (w.1.col f)) ≤
          (tgt r α c t f).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; simpa [calls, lows] using ⟨⟨hlow, hin⟩, hH, hB⟩
  | succ t ht ih =>
    intro hE hO
    obtain ⟨⟨low, hin'⟩, i1, i2⟩ := ih (fun u h1 h2 => hE u h1 (by omega)) fun u h1 h2 => hO u h1 (by omega)
    obtain ⟨hW, hS, hR⟩ := hE t ht t.lt_succ_self
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    refine ⟨low_step hδ hr hn h2 hF h0 he hl' hf' ho' hin' low hS hR fun u h1 h2 => hO u (ht.trans h1) h2, ?_⟩
    have a1 := side_step hδ hr hn h2 hF h0 he hl' hf' ho' low hin' i1 i2
    have a2 := target_step hδ hr hn h2 hF h0 he hW hl' hf' ho' low i1 i2
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
    have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
      exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
    have cs : calls r α c b l f s (t + 1) = calls r α c b l f s t + if TooLow r α c b l f t then 1 else 0 := count_succ _ ht
    have cl : lows r α c f s (t + 1) = lows r α c f s t + if Lowered r α c f t then 1 else 0 := count_succ _ ht
    rw [cs, cl]
    split_ifs with h h' h'
    · push_cast
      refine ⟨a1.mono (by nlinarith), ?_⟩
      rcases a2 with a2 | ⟨-, a2⟩ | ⟨-, a2⟩ <;> unfold row at a2 ⊢ <;> nlinarith
    · push_cast
      refine ⟨a1.mono (by nlinarith), ?_⟩
      rcases a2 with a2 | ⟨-, a2⟩ | ⟨a3, -⟩
      · unfold row at a2 ⊢; nlinarith
      · unfold row at a2 ⊢; nlinarith
      · exact absurd a3 h'
    · push_cast
      refine ⟨a1.mono (by nlinarith), ?_⟩
      rcases a2 with a2 | ⟨a3, -⟩ | ⟨-, a2⟩
      · unfold row at a2 ⊢; nlinarith
      · exact absurd a3 h
      · unfold row at a2 ⊢; nlinarith
    · rw [Nat.add_zero, Nat.add_zero]
      exact ⟨a1, a2.resolve_right fun h3 => h3.elim (fun h3 => h h3.1) fun h3 => h' h3.1⟩

/-- The state of two low followers `f` and `g` of the leader `l`, through all phases (`SevenRoundExits.Pair` with `Side`). -/
def Both (e : Fin w.1.n ≃ Fin w.1.n) (r : SepERun (axesAt δ) program w.1 w.junk) (α c b B : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop :=
  Side e w.1.col b (B + (palette w.1.col).card - 1) (plc r α c t l) (tgt r α c t l) ∨
    ∃ Ξ, B ≤ Ξ ∧ Kept e w.1.col b Ξ (plc r α c t l) (tgt r α c t l) ∧
      (plc r α c t f).2 ≤ row Ξ (rk (palette w.1.col) (w.1.col f)) ∧ (plc r α c t g).2 ≤ row Ξ (rk (palette w.1.col) (w.1.col g))

/-- A new target of one of two low followers is not below its row under `B`, or a last phase has lowered it by at most `1/2`. -/
theorem both_target {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l) (lowg : Low (plc r α c t) (tgt r α c t) g l)
    (h : Both e r α c b B l f g t) (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) :
    row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 ∨
      (Lowered r α c f t ∧ row B (rk (palette w.1.col) (w.1.col f)) - 1 / 2 ≤ (tgt r α c (t + 1) f).2) := by
  by_cases hN : New r α c f t
  swap
  · rw [not_not.1 hN]; exact .inl hB
  have hx := col_of (he t) hf
  have hfo : Foll w.1.n ((e f : ℕ) - half w.1.n) := hx ▸ hf.foll
  have hoo : Own b ((e f : ℕ) - half w.1.n) := hx ▸ ho
  rcases follower_new hδ hr hn h2 hF h0 he hW hl hf ho hN with ⟨hA, h1⟩ | ⟨Ξ, k, k1, k2, hs, hgood, hz⟩
  · rcases le_or_gt (plc r α c t f).2 (tgt r α c (t + 1) f).2 with h | h
    · exact .inl ((hB.trans low.1).trans h)
    · exact .inr ⟨⟨hN, hA, h⟩, by linarith [low.1]⟩
  left
  rcases h with h | ⟨Ξ₀, h1, h3, -, h4⟩
  · have a := h.sig hl.1 h0 hfo hoo k1 k2 hs
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
    have k2' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
    unfold row at hz ⊢; linarith
  · have hle : Ξ ≤ Ξ₀ := by
      rcases hgood g hfg hg hgo with a | a
      · have := (SevenLowWide.sig_circle (Ξ := Ξ) hl.1 ⟨e f, (e f).isLt, rfl⟩ hoo hfo k1 k2).2.2
        rw [← hs] at this
        linarith [lowg.2.1]
      · rw [a] at h4; unfold row at h4; linarith
    obtain ⟨rfl, rfl⟩ := h3.start.right hl.1 h0 hfo hoo k1 k2 hs hle
    unfold row at hz ⊢; linarith

/-- One step of the state `Both`. -/
theorem both_step {t : ℕ} {B : ℝ} (hl : Leads (plc r α c t) b l) (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hg : Inner w.1.n (plc r α c t g).1) (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l)
    (low' : Low (plc r α c t) (tgt r α c t) g l) (hin : offs b (plc r α c t l).1 ≤ 0) (i1 : Both e r α c b B l f g t)
    (i2 : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) : Both e r α c b B l f g (t + 1) := by
  unfold Both
  rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
    ⟨hx', hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx', hj, hK⟩
  · rw [hx', hy]; exact i1
  · have down : ∀ {j : Fin w.1.n} {v : ℝ}, (tgt r α c t j).2 ≤ (plc r α c t j).2 → (plc r α c t j).2 ≤ v →
        (plc r α c (t + 1) j).2 ≤ v := fun {j v} h1 h2 => by
      by_cases h : j = i
      · subst h; rw [hi]; exact Settle.mix_le β0 β1 h2 (h1.trans h2)
      · rw [hj j h]; exact h2
    rw [hy]
    refine i1.imp (fun h => ?_) fun ⟨Ξ, a1, a2, a3, a4⟩ => ⟨Ξ, a1, ?_, down low.1 a3, down low'.1 a4⟩
    · by_cases h1 : l = i
      · subst h1; rw [hi]; exact h.move h0 β0 β1
      · rw [hj l h1]; exact h
    · by_cases h1 : l = i
      · subst h1; rw [hi]; exact a2.move β0 β1
      · rw [hj l h1]; exact a2
  · rw [hx']
    by_cases h1 : l = i
    swap
    · rw [hj l h1]; exact i1
    subst h1
    rcases side_look hn (he t) hl h0 hin hf ho low.2.1 hK with h | ⟨a1, a2⟩ | ⟨Ξ, a1, a2⟩
    · exact .inl (.inr h)
    · exact i1.imp (fun h => h.imp (fun h => h.out hl.1 h0 a1 a2) fun h => ⟨h.1, h.1.trans a2⟩)
        fun ⟨Ξ, c1, c2, c3⟩ => ⟨Ξ, c1, Kept.out hl.1 h0 c2.start a1 a2, c3⟩
    · have ef := a1 f hf ho low.2.1
      have eg := a1 g hg hgo low'.2.1
      refine .inr ⟨Ξ, ?_, a2, ef.le, eg.le⟩
      have a := (i2.trans low.1).trans ef.le
      unfold row at a; linarith

/-- **Two low followers of one half, through all last phases.**  Until the leader is sunk to one of them or one of them is raised, both
stay low, and `B` falls only by `1/2` each time a last phase lowers `f` or `g`. -/
theorem both_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (hin : offs b (plc r α c s l).1 ≤ 0) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hlow' : Low (plc r α c s) (tgt r α c s) g l)
    (hH : Both e r α c b B l f g s) (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hB' : row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ (¬ Sunk r α c b l f u ∧ ¬ Raised r α c f u) ∧
        ¬ Sunk r α c b l g u ∧ ¬ Raised r α c g u) →
      (∀ u, s ≤ u → u ≤ t → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l) ∧
        ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) g l)) →
      (Low (plc r α c t) (tgt r α c t) f l ∧ Low (plc r α c t) (tgt r α c t) g l ∧ offs b (plc r α c t l).1 ≤ 0) ∧
      Both e r α c b (B - (lows r α c f s t + lows r α c g s t : ℝ) / 2) l f g t ∧
        row (B - (lows r α c f s t + lows r α c g s t : ℝ) / 2) (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2 ∧
        row (B - (lows r α c f s t + lows r α c g s t : ℝ) / 2) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c t g).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; simpa [lows] using ⟨⟨hlow, hlow', hin⟩, hH, hB, hB'⟩
  | succ t ht ih =>
    intro hE hO
    obtain ⟨⟨low, low', hin'⟩, i1, i2, i3⟩ := ih (fun u h1 h2 => hE u h1 (by omega)) fun u h1 h2 => hO u h1 (by omega)
    obtain ⟨hW, ⟨hS, hR⟩, hS', hR'⟩ := hE t ht t.lt_succ_self
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have hg' := SevenSpan.inner_same hn (he s) (he t) hg
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    have hgo' : Own b (plc r α c t g).1 := by rw [col_of (he t) hg', ← col_of (he s) hg]; exact hgo
    obtain ⟨j1, j2⟩ := low_step hδ hr hn h2 hF h0 he hl' hf' ho' hin' low hS hR fun u h1 h2 => (hO u (ht.trans h1) h2).1
    obtain ⟨j3, -⟩ := low_step hδ hr hn h2 hF h0 he hl' hg' hgo' hin' low' hS' hR' fun u h1 h2 => (hO u (ht.trans h1) h2).2
    refine ⟨⟨j1, j3, j2⟩, ?_⟩
    have a1 := both_step hδ hr hn h2 hF h0 he hl' hf' ho' hg' hgo' low low' hin' i1 i2
    have a2 := both_target hδ hr hn h2 hF h0 he hW hl' hfg hf' ho' hg' hgo' low low' i1 i2
    have a3 := both_target hδ hr hn h2 hF h0 he hW hl' hfg.symm hg' hgo' hf' ho' low' low
      (i1.imp_right fun ⟨Ξ, a1, a2, a3, a4⟩ => ⟨Ξ, a1, a2, a4, a3⟩) i3
    have mono : ∀ {B' B'' : ℝ}, B'' ≤ B' → Both e r α c b B' l f g (t + 1) → Both e r α c b B'' l f g (t + 1) := fun hb h =>
      h.imp (fun h => h.mono (by linarith)) fun ⟨Ξ, h1, h2⟩ => ⟨Ξ, hb.trans h1, h2⟩
    have cl : ∀ j, lows r α c j s (t + 1) = lows r α c j s t + if Lowered r α c j t then 1 else 0 := fun j => count_succ _ ht
    rw [cl f, cl g]
    split_ifs with h h' h' <;> push_cast
    · refine ⟨mono (by linarith) a1, ?_, ?_⟩
      · rcases a2 with a2 | ⟨-, a2⟩ <;> unfold row at a2 ⊢ <;> linarith
      · rcases a3 with a3 | ⟨-, a3⟩ <;> unfold row at a3 ⊢ <;> linarith
    · refine ⟨mono (by linarith) a1, ?_, ?_⟩
      · rcases a2 with a2 | ⟨-, a2⟩ <;> unfold row at a2 ⊢ <;> linarith
      · have a3 := a3.resolve_right fun h3 => h' h3.1
        unfold row at a3 ⊢; linarith
    · refine ⟨mono (by linarith) a1, ?_, ?_⟩
      · have a2 := a2.resolve_right fun h3 => h h3.1
        unfold row at a2 ⊢; linarith
      · rcases a3 with a3 | ⟨-, a3⟩ <;> unfold row at a3 ⊢ <;> linarith
    · simp only [add_zero]
      exact ⟨a1, a2.resolve_right fun h3 => h h3.1, a3.resolve_right fun h3 => h' h3.1⟩

end runs

/-! ## The floors, in runs from a frame -/

section floors

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b B : ℝ} {f g l h : Fin w.1.n} {s u : ℕ}

/-- **The floor through last phases, one low follower** (items (1) and (3) of task 7249), even `n`, in a run from a frame, before the first
clean state and the first complete break.  At time `s` the follower `f` is low for the leader `l` of its own half, `l` is not outside and is with its
place and its target at or above `B`, and the target of `f` is not below its row under `B`.  Then **before** `u` the leader was sunk to `f`
or `f` was raised; or the new target of any follower `h` at time `u` is at most `1/2 + N (κ - 1) + M/2` below the last row under `B`.  Here `N`
counts the calls of `f` for a rank larger than its own, and `M` the last phases that lowered `f`.  All other last phases cost nothing. -/
theorem phase_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v < u ∧ (Sunk r α c b l f v ∨ Raised r α c f v)) ∨
      row B (palette w.1.col).card - (1 / 2 + calls r α c b l f s u * ((palette w.1.col).card - 1) + lows r α c f s u / 2) ≤
        (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < u ∧ (Sunk r α c b l f v ∨ Raised r α c f v)
  · exact .inl hE
  right
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have hO := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  obtain ⟨⟨low, -⟩, i1, i2⟩ := side_run hδ hr hn h2 hF0 h0 he hl hf ho hin hlow (.inl (.inl hlB)) hfB u hsu
    (fun v v1 v2 => ⟨(hB v (by omega)).2, fun h3 => hE ⟨v, v1, v2, .inl h3⟩, fun h3 => hE ⟨v, v1, v2, .inr h3⟩⟩) hO
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  have a := side_floor hδ hr hn h2 hF0 h0 he (fun ho => h0 ((base_odd ho).1 hl.1)) (hB u u.lt_succ_self).2
    (SevenSpan.lead_same hn (he s) (he u) hl) hf' (by rw [col_of (he u) hf', ← col_of (he s) hf]; exact ho) low i1 i2 hh hN
  unfold row at a ⊢
  linarith

/-- **The floor through last phases, two low followers of one half** (item (3) of task 7249): `SevenRoundExits.two_low_floor` without the way
out `LastPhase`.  Before `u` the leader was sunk to `f` or to `g`, or one of them was raised; or every new target at time `u` is at most
`1/2 + M/2` below the last row under `B`, where `M` counts the last phases that lowered `f` or `g`.  Any number of signals, for right or
wrong ranks, and of last phases that do not lower `f` or `g` costs nothing. -/
theorem two_phase_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hlow' : Low (plc r α c s) (tgt r α c s) g l)
    (hlB : B + (palette w.1.col).card - 1 ≤ (plc r α c s l).2 ∧ B + (palette w.1.col).card - 1 ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hgB : row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v < u ∧ ((Sunk r α c b l f v ∨ Raised r α c f v) ∨ Sunk r α c b l g v ∨ Raised r α c g v)) ∨
      row B (palette w.1.col).card - (1 / 2 + (lows r α c f s u + lows r α c g s u : ℝ) / 2) ≤ (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < u ∧ ((Sunk r α c b l f v ∨ Raised r α c f v) ∨ Sunk r α c b l g v ∨ Raised r α c g v)
  · exact .inl hE
  right
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have hO := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  have hO' := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hg hh hN
  obtain ⟨⟨low, -, -⟩, i1, i2, -⟩ := both_run hδ hr hn h2 hF0 h0 he hl hfg hf ho hg hgo hin hlow hlow' (.inl (.inl (.inl hlB))) hfB hgB u hsu
    (fun v v1 v2 => ⟨(hB v (by omega)).2, ⟨fun h3 => hE ⟨v, v1, v2, .inl (.inl h3)⟩, fun h3 => hE ⟨v, v1, v2, .inl (.inr h3)⟩⟩,
      fun h3 => hE ⟨v, v1, v2, .inr (.inl h3)⟩, fun h3 => hE ⟨v, v1, v2, .inr (.inr h3)⟩⟩)
    fun v v1 v2 => ⟨hO v v1 v2, hO' v v1 v2⟩
  have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  have i1 : Side e w.1.col b (B - (lows r α c f s u + lows r α c g s u : ℝ) / 2) (plc r α c u l) (tgt r α c u l) :=
    i1.elim (fun h => h.mono (by linarith)) fun ⟨Ξ, a1, a2, _⟩ => .inl (.inr ⟨Ξ, a1, a2⟩)
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  have a := side_floor hδ hr hn h2 hF0 h0 he (fun ho => h0 ((base_odd ho).1 hl.1)) (hB u u.lt_succ_self).2
    (SevenSpan.lead_same hn (he s) (he u) hl) hf' (by rw [col_of (he u) hf', ← col_of (he s) hf]; exact ho) low i1 i2 hh hN
  unfold row at a ⊢
  linarith

/-- **The loss at the last phase that sinks the leader** (item (1) of task 7249), in the runs of `phase_floor`.  Let `v` be the first time at which the leader
is sunk to `f`, with no raise of `f` before, and let some follower still get a new target at a time `u ≥ v`.  With `B'` for `B` less the losses up to `v`:
the new target of `l` is at most `1/4` below the last row under `B'`, and either all followers are within `1/4` of their rows under one
`Ξ ≥ B' - 1/4`; or all are on the height of `f` or on their rows under this height, and `f` is not below its row under `B'`. -/
theorem sunk_run {v : ℕ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsv : s ≤ v) (hvu : v ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hE : ∀ t, s ≤ t → t < v → ¬ Sunk r α c b l f t ∧ ¬ Raised r α c f t) (hS : Sunk r α c b l f v)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) {B' : ℝ}
    (hB' : B' = B - (calls r α c b l f s v * ((palette w.1.col).card - 1) + lows r α c f s v / 2)) :
    row B' (palette w.1.col).card - 1 / 4 ≤ (tgt r α c (v + 1) l).2 ∧
      ((∃ Ξ, B' - 1 / 4 ≤ Ξ ∧ ∀ j, Inner w.1.n (plc r α c v j).1 →
          |(plc r α c v j).2 - row Ξ (rk (palette w.1.col) (w.1.col j))| ≤ 1 / 4) ∨
        (row B' (rk (palette w.1.col) (w.1.col f)) ≤ (plc r α c v f).2 ∧ ∀ j, Inner w.1.n (plc r α c v j).1 →
          (plc r α c v j).2 = (plc r α c v f).2 ∨
            (plc r α c v j).2 = row (plc r α c v f).2 (rk (palette w.1.col) (w.1.col j)))) := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have hO := SevenRoundExits.not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  obtain ⟨⟨low, -⟩, -, i2⟩ := side_run hδ hr hn h2 hF0 h0 he hl hf ho hin hlow (.inl (.inl hlB)) hfB v hsv
    (fun t t1 t2 => ⟨(hB t (by omega)).2, hE t t1 t2⟩) fun t t1 t2 => hO t t1 (t2.trans hvu)
  rw [← hB'] at i2
  have hf' := SevenSpan.inner_same hn (he s) (he v) hf
  have hl' := SevenSpan.lead_same hn (he s) (he v) hl
  have ho' : Own b (plc r α c v f).1 := by rw [col_of (he v) hf', ← col_of (he s) hf]; exact ho
  obtain ⟨hNl, hx, -, hz⟩ := hS
  obtain ⟨-, -, hK⟩ := hNl.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF0 v v.zero_le)
  have fl := i2.trans low.1
  have ra := SevenSecondRound.row_anti (rk_le (palette w.1.col) (w.1.col f)) B'
  refine ⟨?_, ?_⟩
  · rcases leader_loss hn (he v) hl' h0 hx hf' low.2.1 fl hK with h | h
    · linarith [low.2.1]
    · exact h
  · rcases sunk_look hn (he v) hl' h0 hx hf' ho' low.2.1 hK hz with ⟨Ξ, -, -, -, -, h, -⟩ | h
    · refine .inl ⟨Ξ, ?_, h⟩
      have := (abs_le.1 (h f hf')).2
      unfold row at this fl; linarith
    · exact .inr ⟨fl, h⟩

end floors

end SevenAfterPhase

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
