module

public import MobilityMatters.Survey.Separation.Async.SevenOddElevenOne

/-!
# Seventh revision, two colours, odd `n ≥ 11`: a homecoming during a call

Hub task 7616, after tasks 7608 (`SevenOddTwoEleven.lean`) and 7615 (`SevenOddElevenOne.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals
p. 187, the last signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The account, the states and the numbers are ours.  No survey row is booked.

A *homecoming*: the leader sees all followers at one height `H` from the place `(x, H + |x|/4)` with `|x| < 2/5`, and goes to `(0, H)`.  If this happens at a signal point, during a call, the level falls to `H`.  For `n ≤ 31` a homecoming there costs more than
the `1/10` that all calls together may cost, so it does not occur (`eleven_too_low_of`).  For `n ≥ 33` the price can be below `1/10`.

**Results**, for every admitted run, two colours and odd `n ≥ 11`.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `homecoming_account`: **the account goes on through a homecoming**, for every odd `n ≥ 5`; no bound on `n` from above.
* `homecoming_three`, `homecoming_solved_four`: **if each colour is used by at least four robots, every team is solved from every start**, for every odd `n ≥ 11`, with one constant for all `n`.  For one leader it is enough that two followers have the first rank and three the last.
* `homecoming_per_size`, `homecoming_solved_31`: **`n = 31`, every team**, with the sharper estimate `eleven_too_low_of`; `n ≤ 29` was known.
* `homecoming_two`: if two followers have the colour of the leader, the run ends or its first final phase is the state `HomecomingLeft`.

**What is left (not proved here).**

* **`HomecomingLeft`, `n ≥ 33`.**  The state has exactly two followers of the last rank (`HomecomingLeft.pair`): `a`, next to the middle column, is still on its way down from its call, and the other one is `i`.  All followers are `1/12` or more
  below the row of the entry.  The proof reaches this state with `i` outside the pattern and a pattern whose level is not that of the account; neither is a field of `HomecomingLeft`, and `homecoming_two` does not state them.  So `eleven_two` is **not** proved for teams with exactly two followers of the last rank and `n ≥ 33`.
* **Whether a homecoming during a call occurs for `n ≥ 33` is not decided in Lean.**  A sequence by hand says that it does (below).  The theorems above do not need the answer.
* One follower of the colour of the leader, `n ≥ 33` (`SevenOddTwoEleven.ElevenLeft`), was not part of the task.

## The proof

**1. The account.**  `eleven_lead_any`: a homecoming from the signal point `p` goes to `p.2 - |p.1|/4` or lower, and this is lower than the level by more than the price of the call (`SevenOddCount.homecoming_pays`).  So the call is paid and `H` is the new level.
All targets are at the old `V - 5/2` or higher, so they are strictly above `H - 5/2`, and `ElevenStrict` goes on.  The companion `Sid` of the account does not go on: it says that the leader stays on the side of a called follower next to the middle column until this follower is on its row,
and a homecoming takes the leader to the middle.  So `homecoming_account` is `SevenOddTwoEleven.eleven_account_with` with another companion: `SevenOddLarge.Sides` allows this, and says that all followers are then `1/12` below the row, so that a second homecoming, `1/6` below it, cannot be paid.

**2. The first final phase** (`homecoming_rest`).  The leader is on the middle column and all followers but `i` show a pattern.  If an unpaid follower of the pattern has an old target, then each follower of the pattern with another rank has the last rank, is called and is above its row; by
`Sides` it is next to the middle column, and there cannot be two of them.  With three followers of the last rank there would be two.  So all unpaid followers of the pattern rest on their rows, the pattern has the level of the account (`eleven_rows_of`), and `eleven_ends_of` ends the run.

**3. By hand, not in Lean and not simulated: a homecoming for `n = 33`.**  Prices from Taylor bounds in rationals: `.10011` for `n = 31`; for `n = 33` `.09910` (rank 1, next to the middle) and `.11464` (rank 2).  The row is `0`.  The followers have old targets at about `-1/10` and are still at `0`.
The leader breaks down from the row at `|x| = .33296`; at `(.33296, -.01586)` a follower `q` of rank 2 next to the middle *Looks* and reads rank 1.  The leader stops at a height `v` between `-.01677` and `-.01586`.  When all followers pass or rest at `H = v - .08324`, which is `-1/10` or higher, the leader *Looks* and goes to `(0, H)`.

## Status

`Run`: `0 < δ`, an admitted run, `n` odd, two different colours, `palette` of size `2`, an `Entry` at `s`.  `Account`: `StopAcc`.  `Quiet`: no complete break (`WaitAt`).  `Ranks`: whatever follower is left out, two others have different ranks.  `Team`: `HomecomingTeam`, two followers of the first rank
and three of the last.

| statement | status | hypotheses |
|---|---|---|
| `homecoming_move` | PROVED | `Sides`, `Account`, `Fix` before and after, a move |
| `homecoming_foll` | PROVED | `Sides`, `Account`, `Fix`, two colours, `Quiet`, one *Look* of a follower at rest; **alternative in the conclusion**: `LastPhase` |
| `homecoming_goes` | PROVED | `Account`, `Fix`, two colours, `Quiet`, one *Look* of the leader on the side of a follower next to the middle that is above its row for `ρ` |
| `homecoming_lead` | PROVED | `Sides`, `Account`, `Fix`, two colours, `Quiet`, one *Look* of the leader |
| `homecoming_rest` | PROVED | two ranks among the followers without `i`, `Account`, `Sides`, `Fix`, two colours, the leader on the middle column, a pattern without `i`; **alternative in the conclusion**: `HomecomingLeft` |
| `homecoming_team` | PROVED | `Team` |
| `HomecomingLeft.not_team` | PROVED | `HomecomingLeft`, `Team` |
| `HomecomingLeft.pair` | PROVED | `HomecomingLeft`, `Ranks`, two colours |
| `homecoming_account` | PROVED | `Run`, `n ≥ 5`, `l` leads at `s`, `Dropped` at `t₀ ≥ s`; it holds until the run was over or in `LastPhase` before `t` |
| `homecoming_last_ends` | PROVED | `Run`, `n ≥ 11`, `Ranks`, `l` leads at `s`, `Dropped` at `t₀ ≥ s`, the first `LastPhase` at `t`, `9 + SevenOddEqual.time` epochs; **alternative in the conclusion**: `HomecomingLeft` |
| `homecoming_held` | PROVED | `Run`, `n ≥ 11`, `Ranks`, `Held`, `stoppedTime` epochs; **alternative in the conclusion**: a first `LastPhase` with `HomecomingLeft` |
| `homecoming_held_31` | PROVED | `Run`, `11 ≤ n ≤ 31`, `Held`, `612 * epochs` epochs |
| `homecoming_two` | PROVED | `Run`, `n ≥ 11`, `Held`, `ElevenMates`, `558 * epochs` epochs; **alternative in the conclusion**: a first `LastPhase` with `HomecomingLeft` |
| `homecoming_three` | PROVED | `Run`, `n ≥ 11`, `Held`, `Team`, `558 * epochs` epochs |
| `homecoming_four` | PROVED | each colour is used by at least four robots, two colours |
| `homecoming_solved_four` | PROVED | `n ≥ 11` odd, two colours, each used by at least four robots |
| `homecoming_per_size`, `homecoming_solved_31` | PROVED | `n` odd, `11 ≤ n ≤ 31`; for the second a team of `n` robots with two colours |
| the end from `HomecomingLeft`, `n ≥ 33` | OPEN | |
| a run with a homecoming during a call, `n ≥ 33` | OPEN | by hand only |

**Adapted, not reused.**  `homecoming_move`, `homecoming_foll`, `homecoming_goes`, `homecoming_lead` and `homecoming_rest` follow `Sides.move`, `Sides.foll`, `lead_goes`, `Sides.lead` and `last_rest` of `SevenOddLarge.lean`, which are stated for the account of three colours.

**No search was run for this file.**  Import closure: 183 modules of this library with this file (limit 190).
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

open scoped Classical

noncomputable section

namespace SevenOddHomecoming

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff same_col)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Dn lead_see)
open SevenOddShort (goal)
open SevenOddSink (wt)
open SevenOddAfterLast (Md)
open SevenOddEnter (Entry Soon Held)
open SevenRowRest (Dropped)
open SevenOddWrongCalls (LastPhase same_side nearer)
open SevenOddLarge (Cl Gone Sides row_le sig_low one_of beside)
open SevenOddStopped
open SevenOddTwoEleven
open SevenOddElevenOne
open SevenOddPerSize
open SevenOddExact (separates_of_any_at)

/-! ## Where the leader is while followers are called -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V Ξ M δ : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **A move keeps `SevenOddLarge.Sides`.** -/
theorem homecoming_move (S : Sides col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : Sides col x' y l ρ := by
  have le : ∀ j, j ≠ l → (x' j).2 ≤ (x j).2 := fun j hj => h.le le_rfl (I.fo j hj).2.1
  have cl : ∀ {a}, a ≠ l → Cl col x' y ρ a → Cl col x y ρ a := fun {a} ha h => ⟨h.1, h.2.trans_le (le a ha)⟩
  refine ⟨fun a ha h1 j hj hlt => ?_, fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · rw [C.same C' hj, C.same C' ha] at hlt
    exact (le j hj).trans (S.nr a ha (cl ha h1) j hj hlt)
  · rw [C.same C' ha] at h3 ⊢
    rcases S.one a ha (cl ha h1) h3 with ⟨s, G⟩ | h'
    · obtain ⟨g1, g2⟩ := G.move h
      have a1 : 0 < (x a).1 * (x l).1 := by linarith
      have := same_side a1 g2
      exact .inl ⟨by linarith, g1⟩
    · exact .inr fun j hj => (le j hj).trans (h' j hj)
  · rw [C.same C' ha] at h3 h4
    rw [C.same C' hb] at h4
    exact ((S.two a b ha hb (cl ha h1) (cl hb h2) h3 h4).move h).1

/-- **A follower looks.** -/
theorem homecoming_foll (S : Sides col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l)
    (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sides col x y' l ρ := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact .inr S
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  right
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le (by linarith)
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hO := stop_call_out I C c2 h0 hi k1 k2 hs hG z1 z2 z3 hz
  have hlow := sig_low C hi k1 k2 hs
  have hsd : 0 < (x l).1 * (x i).1 := by rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc hi) (C.fol hi) k1 k2 Ξ
  have hyl : y' l = y l := hy l hi.symm
  have old : ∀ {a}, a ≠ i → Cl col x y' ρ a → Cl col x y ρ a := fun {a} ha h => ⟨by rw [← hy a ha]; exact h.1, h.2⟩
  have gn : ∀ {b}, Gone x y l b → Gone x y' l b := fun {b} G => ⟨by rw [hyl]; exact G.1, G.2⟩
  -- the other follower next to the middle was called before: a homecoming lies between the two calls
  have pair : ∀ b, b ≠ l → b ≠ i → Cl col x y ρ b → |(x b).1| = 1 → (x b).1 = -(x i).1 → Gone x y' l (ρ - 1 / 6) := fun b hb hbi h1 h3 h4 => by
    refine ⟨by rw [hyl]; exact hO, fun _ => ?_⟩
    rcases S.one b hb h1 h3 with ⟨s, -⟩ | h
    · rw [h4] at s; linarith
    · rcases hG b hb hbi with g | g
      · linarith [h b hb]
      · linarith [h1.2, row_le (col := col) hρ b]
  refine ⟨fun a ha h1 j hj hlt => ?_, fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · by_cases hai : a = i
    · subst hai; exact (hN j hj hlt).le.trans (row_le hρ j)
    · exact S.nr a ha (old hai h1) j hj hlt
  · by_cases hai : a = i
    · subst hai; exact .inl ⟨hsd, by rw [hyl]; exact hO, fun _ => by linarith⟩
    · exact (S.one a ha (old hai h1) h3).imp_left fun ⟨s, G⟩ => ⟨s, gn G⟩
  · have hab : a ≠ b := fun h => by
      rw [← h] at h4
      have : (x a).1 = 0 := by linarith
      rw [this, abs_zero] at h3; norm_num at h3
    by_cases hai : a = i
    · subst hai
      exact pair b hb hab.symm (old hab.symm h2) (by rw [h4, abs_neg]; exact h3) h4
    by_cases hbi : b = i
    · subst hbi
      exact pair a ha hai (old hai h1) h3 (by rw [h4, neg_neg])
    · exact gn (S.two a b ha hb (old hai h1) (old hbi h2) h3 h4)

/-- **The leader looks on the side of a follower next to the middle that is above its row**: it is a homecoming, at `ρ - 1/10` or higher, or the leader goes outwards or down. -/
theorem homecoming_goes (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l δ (y' l))
    (ha : a ≠ l) (h2 : rowOf col ρ a < (x a).2) (h3 : |(x a).1| = 1) (u1 : 0 < (x l).1 * (x a).1) :
    (∃ H, (∀ j, j ≠ l → (x j).2 = H) ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ ρ - 1 / 10 ≤ H) ∨ Out (x l) (y' l) (fun _ : Fin n => False) x := by
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at u1; exact lt_irrefl _ u1
  have hr := rr_one col
  have hlv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, b1, b2, b3⟩ | K | ⟨hS, hSd⟩
  · have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne b2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [b1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), b3, h]; linarith
    obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c2 l
    refine .inl ⟨H, b1, hlt, b3, ?_⟩
    rw [← b1 j j1]
    rcases I.gd j j1 j3 j4 with g | ⟨g1, g2⟩
    · exact g.trans (I.fo j j1).2.1
    · exfalso
      rw [b1 j j1, row_eq] at g2
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j3 j4
        rw [g1, b1 j j1] at this
        linarith [hr j, I.top C]
  · exact .inr ((K.out h0).mono fun j hj => hj.elim)
  right
  by_cases hz : y' l = x l
  · rw [hz]; exact Out.self h0
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := (hSd.resolve_left hz).1 Ξ h0 hSr
  obtain ⟨g, hg', ⟨t, t0, t1, ht⟩, hN, -⟩ := hSr
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg' t0 t1 ht
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hg j h
  obtain ⟨-, v2, -⟩ := I.level C c2 hG' a1 a2 hlt
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hne : (x a).2 ≠ rowOf col Ξ a := fun h => by linarith [row_le (col := col) hρ a]
  have hg1 : |(x g).1| = 1 := le_antisymm (not_lt.1 fun h => hne (hN a ha (by rw [h3]; exact h))) (one_of C hg')
  have tp : 0 < t := t0.lt_of_ne fun h => h0 (by rw [ht, ← h, onWay_zero])
  have hs : 0 < (x l).1 * (x g).1 := by
    have h4 : 0 < (signalFor col x 0 Ξ g).1 * (x g).1 := SevenSpanMid.sig_side C.ho (C.onc hg') (C.fol hg') (rk_pos (mem_palette col g)) (rk_le _ _) Ξ
    have h5 : (x l).1 = t * (signalFor col x 0 Ξ g).1 := by rw [ht]; unfold onWay; simp only; ring
    rw [h5, mul_assoc]; exact mul_pos tp h4
  have hag : a = g := by
    refine same_col C.hc (C.inn ha) (C.inn hg') ?_
    have h6 : 0 < (x a).1 * (x g).1 := same_side (by linarith) hs
    rcases abs_eq_abs.1 (h3.trans hg1.symm) with h | h
    · exact h
    · rw [h, neg_mul] at h6; exact absurd h6 (not_lt.2 (neg_nonpos.2 (mul_self_nonneg _)))
  subst hag
  exact SevenOddAfterLast.ray_keeps C h0 hW hS hT hg ha tp t1 ht hne

/-- **The leader looks.** -/
theorem homecoming_lead (S : Sides col x y l ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : Sides col x y' l ρ := by
  have old : ∀ {a}, a ≠ l → Cl col x y' ρ a → Cl col x y ρ a := fun {a} ha h => ⟨by rw [← hy a ha]; exact h.1, h.2⟩
  refine ⟨fun a ha h1 => S.nr a ha (old ha h1), fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · rcases S.one a ha (old ha h1) h3 with ⟨s, G⟩ | h
    · rcases homecoming_goes I C c2 hW hT ha h1.2 h3 s with ⟨H, g1, g2, g3, -⟩ | h
      · exact .inr fun j hj => by rw [g1 j hj]; linarith [G.2 g2]
      · exact .inl ⟨s, h, G.2⟩
    · exact .inr h
  · have G := S.two a b ha hb (old ha h1) (old hb h2) h3 h4
    have a0 : (x a).1 ≠ 0 := fun h => by rw [h, abs_zero] at h3; norm_num at h3
    have key : (∃ H, (∀ j, j ≠ l → (x j).2 = H) ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ ρ - 1 / 10 ≤ H) ∨ Out (x l) (y' l) (fun _ : Fin n => False) x := by
      rcases lt_or_gt_of_ne (mul_ne_zero G.off a0) with h | h
      · exact homecoming_goes I C c2 hW hT hb h2.2 (by rw [h4, abs_neg]; exact h3) (by rw [h4]; linarith)
      · exact homecoming_goes I C c2 hW hT ha h1.2 h3 h
    rcases key with ⟨H, -, g2, g3, g4⟩ | h
    · exfalso; linarith [G.2 g2]
    · exact ⟨h, G.2⟩

/-! ## The first final phase -/

/-- **The state that is left**: the leader is on the middle column, a homecoming has brought all followers `1/12` below the row `ρ`, the follower `a` of the last rank next to the middle column is still called and above its row, and `a` and perhaps `i` are
the only followers of the last rank. -/
structure HomecomingLeft (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i a : Fin n) (ρ : ℝ) : Prop where
  mid : (x l).1 = 0
  ne : a ≠ l ∧ a ≠ i
  last : rr col a = 2
  near : |(x a).1| = 1
  call : Cl col x y ρ a
  low : ∀ j, j ≠ l → (x j).2 ≤ ρ - 1 / 12
  first : ∀ j, j ≠ l → j ≠ i → j ≠ a → rr col j = 1

/-- **What a first pattern of all followers but `i` says**: no call is pending, and the unpaid followers of the pattern rest on their rows for `V`, or the state is `HomecomingLeft`. -/
theorem homecoming_rest (T : ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) (I : StopAcc col x y e l ρ V P q k) (S : Sides col x y l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0)
    (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : q = l ∧ ((∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j) ∨ ∃ a, HomecomingLeft col x y l i a ρ) := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  refine ⟨ql, ?_⟩
  by_cases hc : ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P ∧ ρ - 1 / 10 ≤ (y j).2
  swap
  · exact .inl fun j j1 j2 j3 => (I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left fun h => hc ⟨j, j1, j2, j3, h⟩
  obtain ⟨j₀, a1, a2, -, near⟩ := hc
  obtain ⟨-, n2, n3⟩ := I.fo j₀ a1
  obtain ⟨m1, m2⟩ := hP.1 j₀ ⟨a1, a2⟩
  have hr₀ := hr j₀
  have rk1 : ∀ j, 1 ≤ rr col j := fun j => rk_pos (mem_palette col j)
  have rk2 : ∀ j, rr col j ≤ 2 := fun j => by rw [← c2]; exact rk_le _ _
  have up : ∀ j, j ≠ l → j ≠ i → rowOf col ρ j < (x j).2 := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).1]
  have called : ∀ j, j ≠ l → j ≠ i → rr col j ≠ rr col j₀ → rr col j₀ = 1 ∧ Cl col x y ρ j ∧ |(x j).1| = 1 := fun j j1 j2 hne => by
    obtain ⟨b1, b2⟩ := hP.1 j ⟨j1, j2⟩
    obtain ⟨-, d2, d3⟩ := I.fo j j1
    have hj : (rr col j₀ : ℝ) + 1 ≤ rr col j := by
      rcases SevenOddSeveral.rank_gap hne with h | h <;> linarith
    have hj' : rr col j₀ + 1 ≤ rr col j := by exact_mod_cast hj
    refine ⟨by have := rk1 j₀; have := rk2 j; omega, ⟨by linarith, up j j1 j2⟩, ?_⟩
    by_contra h1
    have h1 : 1 < |(x j).1| := lt_of_le_of_ne (one_of C j1) (Ne.symm h1)
    obtain ⟨a, b, ha, hb, hab, xa, xb⟩ := beside C
    have hi : ∀ c, c ≠ l → |(x c).1| = 1 → c = i := fun c hc' xc => by
      by_contra hne
      exact absurd (S.nr j j1 ⟨by linarith, up j j1 j2⟩ c hc' (by rw [xc]; exact h1)) (not_le.2 (up c hc' hne))
    exact hab ((hi a ha xa).trans (hi b hb xb).symm)
  obtain ⟨a, b1, b2, b3⟩ : ∃ a, a ≠ l ∧ a ≠ i ∧ rr col a ≠ rr col j₀ := by
    obtain ⟨p, g, p1, p2, g1, g2, h⟩ := T
    by_cases hp : rr col p = rr col j₀
    · exact ⟨g, g1, g2, fun h' => h (hp.trans h'.symm)⟩
    · exact ⟨p, p1, p2, hp⟩
  obtain ⟨r0, ca, xa⟩ := called a b1 b2 b3
  refine .inr ⟨a, h0, ⟨b1, b2⟩, by have := rk1 a; have := rk2 a; omega, xa, ca, ?_, fun j j1 j2 j3 => ?_⟩
  · refine (S.one a b1 ca xa).resolve_left fun ⟨h, _⟩ => ?_
    rw [h0, zero_mul] at h; exact lt_irrefl _ h
  · by_contra hj
    obtain ⟨-, cj, xj⟩ := called j j1 j2 (by rw [r0]; exact hj)
    exact (S.two a j b1 j1 ca cj xa ((abs_eq_abs.1 (xj.trans xa.symm)).resolve_left fun h => j3 (same_col C.hc (C.inn j1) (C.inn b1) h))).off h0

/-- **The teams for which nothing is left**, for the leader `l`: two followers of the first rank and three of the last. -/
def HomecomingTeam (col : Fin n → Fin m) (l : Fin n) : Prop := (∃ a b, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ rr col a = 1 ∧ rr col b = 1) ∧
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ l ∧ b ≠ l ∧ c ≠ l ∧ rr col a = 2 ∧ rr col b = 2 ∧ rr col c = 2

/-- Whatever follower is left out of a pattern, two followers of the last rank and one of the first are in it. -/
theorem homecoming_team (H : HomecomingTeam col l) (i : Fin n) : (∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) ∧ ∀ a, a ≠ i → ∃ g, g ≠ l ∧ g ≠ i ∧ g ≠ a ∧ rr col g = 2 := by
  obtain ⟨⟨a, b, ab, a1, b1, a2, b2⟩, c, d, f, cd, cf, df, c1, d1, f1, c2, d2, f2⟩ := H
  have key : ∀ a, a ≠ i → ∃ g, g ≠ l ∧ g ≠ i ∧ g ≠ a ∧ rr col g = 2 := fun a ha => by
    by_cases h : c = i ∨ c = a
    · by_cases h' : d = i ∨ d = a
      · refine ⟨f, f1, fun hf => ?_, fun hf => ?_, f2⟩ <;> subst hf <;> rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | exact cd rfl | exact cf rfl | exact df rfl
      · exact ⟨d, d1, fun h => h' (.inl h), fun h => h' (.inr h), d2⟩
    · exact ⟨c, c1, fun h' => h (.inl h'), fun h' => h (.inr h'), c2⟩
  refine ⟨?_, key⟩
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ l ∧ p ≠ i ∧ rr col p = 1 := by
    by_cases h : a = i
    · exact ⟨b, b1, fun h' => ab (h.trans h'.symm), b2⟩
    · exact ⟨a, a1, h, a2⟩
  obtain ⟨g, g1, g2, -, g3⟩ := key p p2
  exact ⟨p, g, p1, p2, g1, g2, by rw [p3, g3]; decide⟩

/-- For such a team nothing is left. -/
theorem HomecomingLeft.not_team (L : HomecomingLeft col x y l i a ρ) (H : HomecomingTeam col l) : False := by
  obtain ⟨g, g1, g2, g3, g4⟩ := (homecoming_team H i).2 a L.ne.2
  have := L.first g g1 g2 g3
  omega

/-- **The state has exactly two followers of the last rank**, `a` and `i`, if every follower left out leaves two ranks. -/
theorem HomecomingLeft.pair (L : HomecomingLeft col x y l i a ρ) (c2 : (palette col).card = 2) (T : ∀ i, ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) : i ≠ l ∧ ∀ j, j ≠ l → (rr col j = 2 ↔ j = a ∨ j = i) := by
  have hi : ∃ g, g ≠ l ∧ g ≠ a ∧ rr col g ≠ 1 := by
    obtain ⟨p, g, p1, p2, g1, g2, h⟩ := T a
    by_cases hp : rr col p = 1
    · exact ⟨g, g1, g2, fun h' => h (hp.trans h'.symm)⟩
    · exact ⟨p, p1, p2, hp⟩
  obtain ⟨g, g1, g2, g3⟩ := hi
  have hg : g = i := by_contra fun h => g3 (L.first g g1 h g2)
  subst hg
  have h1 : 1 ≤ rr col g := rk_pos (mem_palette col g)
  have h2 : rr col g ≤ 2 := by rw [← c2]; exact rk_le _ _
  refine ⟨g1, fun j j1 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hj
    rw [not_or] at hj
    have := L.first j j1 hj.2 hj.1
    omega
  · rcases h with rfl | rfl
    · exact L.last
    · omega

end state

/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ t₁ t T : ℕ}

/-- **The account of `SevenOddTwoEleven` with `Sides` in the place of `Sid`, along every run after an `Entry`**, for every odd `n ≥ 5` and two colours: no bound on `n`, for a homecoming during a call is allowed.  It holds as long as the run has not been over or in the final phase **before** the time `t`. -/
theorem homecoming_account (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Sides w.1.col (plc r α c t) (tgt r α c t) l ρ ∧ ∃ V P q k, StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k ∧ ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q ∧ Md (plc r α c t) (tgt r α c t) l ρ V P)) :=
  eleven_account_with (Z := fun x y => Sides w.1.col x y l ρ) hδ hr ho hn h2 c2 hEn hl hs hD
    (fun h => have no := fun a ha (h' : Cl w.1.col _ _ ρ a) => absurd h'.1 (not_lt.2 (h a ha)); ⟨fun a ha h => absurd h (no a ha), fun a ha h => absurd h (no a ha), fun a _ ha _ h => absurd h (no a ha)⟩)
    (fun S I C h C' => homecoming_move S I C h C') (fun S I C hW _ h4 hT => homecoming_lead S I C c2 hW h4 hT) fun S I C hW hi h1 h4 hT => homecoming_foll S I C c2 hW hi h1 h4 hT

/-- **From the first `LastPhase` the run ends, or the state is `HomecomingLeft`**, for every odd `n ≥ 11`, two colours and two followers of each rank (`hT`: every follower left out leaves two ranks). -/
theorem homecoming_last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hT : ∀ i, ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr w.1.col p ≠ rr w.1.col g)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) : (∃ Y, Soon r α c Y t T) ∨ ∃ i a, HomecomingLeft w.1.col (plc r α c t) (tgt r α c t) l i a ρ := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho hn h2 c2 hEn hl hs hD
  obtain ⟨C, ⟨u, u1, u2, h⟩ | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨h0, i, M, hP⟩ := hL
  have R : q = l ∧ ((∀ j, j ≠ l → j ≠ i → j ∉ P → Dn w.1.col (plc r α c t) (tgt r α c t) V j) ∨ ∃ a, HomecomingLeft w.1.col (plc r α c t) (tgt r α c t) l i a ρ) := by
    clear hE H hno
    exact homecoming_rest (hT i) I S C c2 h0 hP
  obtain ⟨ql, all | ⟨a, L⟩⟩ := R
  swap
  · exact .inr ⟨i, a, L⟩
  left
  have hF : ElevenFree l P := ⟨by omega, fun Q hQ => eleven_dear c2 C h11 I.nl (by linarith [I.lv, I.pay]) Q hQ⟩
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (by omega)
  have key : ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P ∨ ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P ∨ SevenOddHeld.In w.1.col (plc r α c t) (tgt r α c t) l V (fun j => j ≠ l) := by
    clear hE H hno
    exact eleven_final_of ⟨ql, eleven_rows_of C hF hP all, all⟩ I D W C c2 h0 hP
  exact eleven_ends_of hδ hr ho hn h2 c2 hFr C hF key (fun _ _ _ hN G S => elevenOne_low_end hN G hF c2 S) hE

/-- **From `Held` the run ends, or its first final phase is `HomecomingLeft`.** -/
theorem homecoming_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hT : ∀ i, ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr w.1.col p ≠ rr w.1.col g)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (stoppedTime w.1.n (δ / α)) t₁ T) :
    (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u i a, s ≤ t₀ ∧ t₀ ≤ u ∧ u ≤ T ∧ Dropped r α c ρ t₀ ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧
      HomecomingLeft w.1.col (plc r α c u) (tgt r α c u) l i a ρ := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ (epochs_earlier h3 hE)
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho (by omega) h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, h5, -⟩
  · exact .inl ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  · rcases homecoming_last_ends hδ hr ho h11 h2 c2 hT hEn hH.lead h1 hD u1 h4 h5 (epochs_earlier u2 e2) with ⟨Y, u', g1, g2, h⟩ | ⟨i, a, L⟩
    · exact .inl ⟨Y, u', h1.trans (u1.trans g1), g2, h⟩
    · exact .inr ⟨t₀, u, i, a, h1, u1, u2.trans l2, hD, h4, h5, L⟩

/-- **From `Held` the run ends**: 11 to 31 robots, two colours, any team. -/
theorem homecoming_held_31 (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h31 : w.1.n ≤ 31) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (612 * epochs δ w.1) t₁ T) : ∃ Y, Soon r α c Y s T :=
  elevenOne_held_of (B := 8) (by have : (w.1.n : ℝ) ≤ 31 := by exact_mod_cast h31
                                 linarith) hδ hr ho h11 h31 h2 c2 hEn hH (epochs_fewer hE (elevenOne_time_of le_rfl hδ hEn.framed.1 h11 hEn.size))

end run

/-! ## The results for worlds -/

/-- **Two colours, every odd `n ≥ 11`, two followers of the colour of the leader: the run ends from `Held`, or its first final phase is `HomecomingLeft`**, within `558 * epochs` epochs; one constant for all `n`. -/
theorem homecoming_two : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 11 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ElevenMates w l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → (∃ Y, Soon r α c Y s T) ∨ ∃ t₀ u i a, s ≤ t₀ ∧ t₀ ≤ u ∧ u ≤ T ∧ Dropped r α c ρ t₀ ∧
      (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l ∧ HomecomingLeft w.1.col (plc r α c u) (tgt r α c u) l i a ρ := by
  refine ⟨558, fun δ hδ w h11 ho c2 r hr α c ρ s t₁ l hEn hH hm T hT => ?_⟩
  have h2 := perSize_differ c2.ge
  obtain ⟨t₀, h1, -, hD, -⟩ := hH.drop
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho (by omega) h2 c2 hEn hH.lead h1 hD
  exact homecoming_held hδ hr ho h11 h2 c2 (stopped_two (H t₀ le_rfl).1 hm) hEn hH (epochs_fewer hT (eleven_time hδ hEn.framed.1 (by omega) hEn.size))

/-- **Two colours, every odd `n ≥ 11`, two followers of the first rank and three of the last: the run ends from `Held`** within `558 * epochs` epochs; one constant for all `n`. -/
theorem homecoming_three : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 11 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → HomecomingTeam w.1.col l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨558, fun δ hδ w h11 ho c2 r hr α c ρ s t₁ l hEn hH hm T hT => ?_⟩
  exact (homecoming_held hδ hr ho h11 (perSize_differ c2.ge) c2 (fun i => (homecoming_team hm i).1) hEn hH (epochs_fewer hT (eleven_time hδ hEn.framed.1 (by omega) hEn.size))).resolve_right
    fun ⟨_, _, _, _, _, _, _, _, _, _, L⟩ => L.not_team hm

/-- **Every colour is used by at least four robots.** -/
def HomecomingFour (w : SepWorld) : Prop := ∀ i : Fin w.1.n, 4 ≤ (Finset.univ.filter fun j => w.1.col j = w.1.col i).card

/-- Then every leader has such a team. -/
theorem homecoming_four {w : SepWorld} (H : HomecomingFour w) (c2 : (palette w.1.col).card = 2) (l : Fin w.1.n) : HomecomingTeam w.1.col l := by
  have rk1 : ∀ j, 1 ≤ rr w.1.col j := fun j => rk_pos (mem_palette _ j)
  have rk2 : ∀ j, rr w.1.col j ≤ 2 := fun j => by rw [← c2]; exact rk_le _ _
  have three : ∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ l ∧ b ≠ l ∧ c ≠ l ∧ rr w.1.col a = rr w.1.col i ∧ rr w.1.col b = rr w.1.col i ∧ rr w.1.col c = rr w.1.col i := fun i => by
    have h := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun j => w.1.col j = w.1.col i) (a := l)
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (by have := H i; omega : 2 < ((Finset.univ.filter fun j => w.1.col j = w.1.col i).erase l).card)
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have r : ∀ {j}, w.1.col j = w.1.col i → rr w.1.col j = rr w.1.col i := fun h => by unfold rr; rw [h]
    exact ⟨a, b, c, ab, ac, bc, ha.1, hb.1, hc.1, r ha.2, r hb.2, r hc.2⟩
  obtain ⟨u, v, huv⟩ := perSize_differ c2.ge
  have hne : rr w.1.col u ≠ rr w.1.col v := fun h => huv (SevenSpanMid.rr_col h)
  obtain ⟨i, j, hi, hj⟩ : ∃ i j, rr w.1.col i = 1 ∧ rr w.1.col j = 2 := by
    have := rk1 u; have := rk1 v; have := rk2 u; have := rk2 v
    by_cases h : rr w.1.col u = 1
    · exact ⟨u, v, h, by omega⟩
    · exact ⟨v, u, by omega, by omega⟩
  obtain ⟨a, b, -, ab, -, -, a1, b1, -, a2, b2, -⟩ := three i
  obtain ⟨c, d, f, h⟩ := three j
  rw [hi] at a2 b2
  rw [hj] at h
  exact ⟨⟨a, b, ab, a1, b1, a2, b2⟩, c, d, f, h⟩

/-- **Two colours, each used by at least four robots, every odd `n ≥ 11`: solved from every start** and for every `δ`, within a constant times `epochs`; one constant for all `n`. -/
theorem homecoming_solved_four : ∃ C : ℕ, ∀ w : SepWorld, 11 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 → HomecomingFour w → PerSizeSolved C w := by
  obtain ⟨K, h⟩ := homecoming_three
  obtain ⟨C, h'⟩ := separates_of_any_at
  exact ⟨C + K, fun w h11 ho c2 H δ hδ => h' K δ hδ w ho fun _ _ r hr α c ρ s t₁ l hEn _ _ hH _ T hT => h δ hδ w h11 ho c2 r hr α c ρ s t₁ l hEn hH (homecoming_four H c2 l) T hT⟩

/-- **`SevenOddPerSize.PerSizeTwoAt n` for every odd `n` from 11 to 31**, every team; new for `n = 31`. -/
theorem homecoming_per_size {n : ℕ} (h11 : 11 ≤ n) (h31 : n ≤ 31) (ho : Odd n) : PerSizeTwoAt n :=
  ⟨612, fun _ hδ _ hw c2 _ hr _ _ _ _ _ _ hEn _ _ hH _ _ hT _ _ _ => homecoming_held_31 hδ hr (hw ▸ ho) (hw ▸ h11) (hw ▸ h31) (perSize_differ c2.ge) c2 hEn hH hT⟩

/-- **Two colours, every odd `n` from 11 to 31: all teams are solved**, from every start and for every `δ`. -/
theorem homecoming_solved_31 {n : ℕ} (h11 : 11 ≤ n) (h31 : n ≤ 31) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 2 → PerSizeSolved C w :=
  perSize_solved_colours ho ⟨612, fun _ hδ _ hw c2 _ hr _ _ _ _ _ _ hEn _ _ hH _ _ hT => homecoming_held_31 hδ hr (hw ▸ ho) (hw ▸ h11) (hw ▸ h31) (perSize_differ c2.ge) c2 hEn hH hT⟩

end SevenOddHomecoming

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
