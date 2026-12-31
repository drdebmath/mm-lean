module

public import MobilityMatters.Survey.Separation.Async.SevenOddWider

/-!
# Seventh revision, seven robots, three colours: what wrong calls after an `Entry` cost together

A leader beside the middle column calls a follower from a signal point; the call is *wrong* if the point belongs to another rank than the one of the follower.  `SevenOddWider` ends the run from a wider start `Wide`, and asks for the
invariant of the runs that come to it.  Task 7552 suggested: (1) *the present level and the least prices of all wrong calls so far are together at most the height of the row*.

**Results** (task 7555).  Seven robots, three colours, all admitted runs after an `Entry`.

* `nearer` (first step): **a follower obeys a call only if all followers nearer to the middle are on their rows** for the level of the call.  For every odd `n ≥ 5` and any number of colours, for right and wrong calls.
* `called_twice`: **(1), as it is worded, is REFUTED.**  A follower can get the same wrong call twice while the level sinks by only `1/100`.
* `wrong_sum`: **(1), corrected, is PROVED for every run.**  At a wrong call of `i` under `Ξ`: `Ξ` and the least prices of all other followers that had a wrong call, **each follower counted once**, are at most the height `ρ` of
  the row, and `Ξ ≥ ρ - 1/10`.
* `view_sum`: the same in a good view, with **all** followers that had a wrong call.  They are **at most two, none of an outermost column, and one is next to the middle column**.  Every other follower has a target at
  `ρ - 1/10` or higher, or rests on its row, or has its right call.  So item (2) holds for **every** column of a far target: once a call is paid, no old target of rule W is `3/50` or more below the level.
  And item (3): **beside a far target at most one more follower is paid**, so two followers of `P` outside the outermost columns, beside `a`, do not
  occur.  Two paid followers in all do occur, in the run of `SevenOddArrive.two_far`.
* `soon_view`: item (4) in part.  From a good view with a far target **next to the middle column** the state is `Wide`, and the run ends within `time 7 (δ / α)` epochs.

**What this does not say.**  `SevenOddDrain.LooseDrain` stays OPEN, also for `n = 7` and three colours: arrival at a good view with a far target is not proved, nor the final phase, see "Limits".

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W
is ours.  The states, the prices and the account are ours and are not in the paper.

## Why (1) is not true as it is worded

A called follower can be stopped soon after its place.  In `called_twice` the leader falls from the row `0` to the signal point of robot `2` for the wrong rank `3`; robot `2` obeys and is stopped at `-1/100`; robot `4` comes to
`-1/100` with an old target of rule W; now the view of the leader is not sound, it falls on by `1/100`; the others come to `-1/100`; and robot `2` gets the same call under the level `-1/100`.  The price of the first call is about `.0464`.
Already without the last call the sum is above `0`.  A second call of the **same** follower for the **same** rank costs nothing; every other next call or good view does pay the price (`pays`).

## The account

`Acc` is the state that every event keeps: a present level `V`, the set `P` of followers whose calls are paid, and the follower `q` that is called now, or none.

* The prices of `P` and `V` are together at most `ρ`, and `V ≥ ρ - 1/10`: `P` has at most two elements, so there is always a follower with an old target or at rest that fixes the next level (`pin`, `level`).
* After a call the leader goes outwards or down until the next call or good view (`Pend`, `Fl`); a homecoming is not possible, because a signal point is too low (`too_low`).
* `q` goes to `P` when the level sinks (`paid`).  All nearer followers were on their rows at its call (`nearer`), and those are in `P` when the level has sunk, but for the one that looks.  So `q` is not in an outermost column: three nearer ones
  would be paid.  And if it is in a column `±2`, one next to the middle is paid.
* A follower of the first rank that was called for the last rank costs two steps, `.0688` (`deep_call`, field `lw`).

`P` can also have followers with a right call that were left behind.  `Had` lists the wrong calls, and `P` and `q` contain all of them.

## Status

`Run`: `0 < δ`, an admitted run, `n = 7`, three colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`, `t ≥ t₀`, and **not `Ended`** between `t₀` and `t`.  `Fix`: as in `SevenOddHeld`.
`View`: at `t` the leader is at a place of a service under `Ξ` (`Srv`), and all followers are on `Ξ` or on their rows for `Ξ`.

| statement | status | hypotheses |
|---|---|---|
| `nearer` (first step of item (1)) | PROVED | `Fix`, `n` odd, `n ≥ 5`, no complete break, the leader beside the middle column, a follower that looks and gets a new target |
| `pays` | PROVED | `Fix`, a call of `q` under `V`, the leader outwards or down since then (`Fl`), now on a ray under `Ξ` |
| `too_low` | PROVED | `Fix`, `n = 7`, three colours, a signal point |
| item (1), "level and prices of all wrong calls so far at most the row" | **REFUTED** by `called_twice` | `0 < δ ≤ 1/100`, spacing `1` |
| `Acc.move`, `Acc.foll_look`, `Acc.lead_look` | PROVED | `Acc`, `Fix`, `n = 7`, three colours; for looks no complete break |
| `account` | PROVED | `Run` without "not `Ended`"; the conclusion is `Ended` or `Acc` |
| `wrong_sum` (item (1) corrected) | PROVED | `Run`, a wrong call at `t` |
| `view_sum` (items (1), (2), (3)) | PROVED | `Run`, `View` |
| `soon_view` (item (4), part) | PROVED | `Run`, `View`, the leader at rest, **`a` next to the middle column**, not above its row, with a target more than `3/50` below it; for a leader of the last rank also: every follower but `a` of the first rank has a target above `Ξ - 5/2` |
| `deep_call` | PROVED | `Fix`, `n = 7`, three colours, `q` of the first rank, not in an outermost column, called for the last rank under `V`, the leader outwards or down since then, now on a ray under `Ξ`, not for `q` or for the rank of `q` |
| `view_sum_low`: `view_sum`, and a follower of the first rank with a target at `Ξ - 5/2` or lower has cost `.0688` | PROVED | `Run`, `View` |
| the end from a far target in any column, without the condition on the first rank | PROVED in `SevenOddPastPhase.far_view` | `Run`, `View`, the leader at rest, `a` not above its row |
| arrival from every `Entry`; `SevenOddDrain.LooseDrain` for `n = 7`, three colours | OPEN | |

## Limits

* `Ended` means: over (`Over`), or in `LastPhase`, at some time since `t₀`.  `LastPhase`: the leader is on the middle column and all followers but at most one show a pattern of last signals.  **After `LastPhase` nothing is said here.**
* The calls are counted from `t₀` on, where the leader first rests on the row nearer than `2/5` to the middle.  `SevenOddEnter.soon_or_held` gives this time, or the run is soon over.  Before it no call is possible, by hand: the leader is on the
  row and no follower is higher.
* In `called_twice` it is proved that the run is not `Over` at the second call, not that it was not over at an earlier time.
* No search was run: the refuting run and the account were found by hand, and Lean checks both.
* Two colours, other `n` (but for `nearer` and `pays`) and even teams are not treated.  Import closure: 154 modules of this library with this file.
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

namespace SevenOddWrongCalls

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff same_col col_at mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn Going rad lead_see way_ray event)
open SevenOddShort (goal)
open SevenOddSink (Rl wt wt_eq wt_le wt_pos stays price inside serve)
open SevenOddMates (Oc form cn cn_pos cn_lt sn sn_nn sn_lt drop)
open SevenOddTwo (cost)
open SevenColumnFixed (view_gate sound_facts)
open SevenOddEnter (Entry Soon)
open SevenRowRest (Dropped)

/-! ## Which followers are on their rows when a call is obeyed -/

section call

variable {n m k k' : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {p z : ℝ × ℝ} {V Ξ t ρ : ℝ}

/-- **A follower obeys a call only if all followers nearer to the middle are on their rows**, for the level `Ξ` of the call; the other ones are on `Ξ` or on their rows.  For every odd `n ≥ 5` and any number of
colours, for right and wrong calls.  (`SevenSpanMid.call_look` has everything but the nearer followers.) -/
theorem nearer (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (hL : Look col x i z) (hz : z ≠ x i) :
    ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧ (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) ∧
      (∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) ∧ row Ξ k ≤ (x i).2 ∧ (x i).2 ≤ Ξ ∧ z.1 = (x i).1 ∧ row Ξ k ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨Ξ, k, k1, k2, hs, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  refine ⟨Ξ, k, k1, k2, hs, hG, ?_, r1, r2, z1, z2, z3⟩
  obtain ⟨Q, σ, β, s, hQ, hst, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : s ≠ ((x i).1, 0) := fun h => hz (by rw [h]; exact SevenSpan.way_self (x i) β)
  have gate : Gate n (palette col) Q (x i).1 := by
    rcases hst with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hst⟩⟩
    · exact absurd ht stay
    · exact absurd (C.inn hi) hu
    · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
      exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
        ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
    rcases hst with ⟨-, ⟨hg, -⟩ | ⟨-, ht⟩⟩ | ⟨hu, -⟩
    · exact hg
    · exact absurd ht stay
    · exact absurd (C.inn hi) hu
  obtain ⟨S, hV, hS⟩ := view_gate hQ gate
  obtain ⟨-, Ξ', hd, H⟩ := sound_facts C.ho C.hn C.hc C.hl h0 hV hS
  obtain ⟨c1, c2, c3, -, -⟩ := C.facts hi k1 k2 hs
  have hd' : |(x l).2 - Ξ'| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x l).1]) (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hd'
  have lev : ∀ {j}, j ≠ l → j ≠ i → (x j).2 = Ξ' ∨ (x j).2 = rowOf col Ξ' j → Ξ' = Ξ := fun {j} j1 j2 h => by
    have := rr_one col j
    rcases hG j j1 j2 with g | g <;> rcases h with h | h
    · exact h.symm.trans g
    · rw [row_eq] at h; linarith
    · rw [row_eq] at g; linarith
    · rw [row_eq] at g h; linarith
  rcases H with H | ⟨H, f, hf, c, hc, s', s0, s1, hx, hn⟩
  · intro j j1 j2
    have ji : j ≠ i := fun h => by rw [h] at j2; exact lt_irrefl _ j2
    obtain ⟨c, hc, h⟩ := H j (C.inn j1)
    rw [hc.2 ji] at h
    rw [← lev j1 ji (.inr h)]; exact h
  · obtain ⟨g₁, a1, a2, -⟩ := SevenSpanOdd.fourth C.hn l i i
    obtain ⟨g₂, b1', b2', b3'⟩ := SevenSpanOdd.fourth C.hn l i g₁
    have e' : Ξ' = Ξ := by
      obtain ⟨c, hc, h⟩ := H g₁ (C.inn a1)
      rw [hc.2 a2] at h
      rcases or_assoc.2 h with h | ⟨-, -, h⟩
      · exact lev a1 a2 h
      obtain ⟨c', hc', h'⟩ := H g₂ (C.inn b1')
      rw [hc'.2 b2'] at h'
      rcases or_assoc.2 h' with h' | ⟨-, -, h'⟩
      · exact lev b1' b2' h'
      · exact absurd (C.dec b1' a1 (rk_pos (mem_palette col g₂)) (rk_le _ _) (rk_pos (mem_palette col g₁)) (rk_le _ _) h' h).1 b3'
    subst e'
    have fl : f ≠ l := fun h => by rw [h] at hf; exact hf 0 C.hl.1 C.hl.2
    have r1' := rk_pos hc.1
    have r2' := rk_le (palette col) c
    have hr : rad Ξ' (x l) = s' ^ 2 / 9 := by
      have q1 := (C.facts fl r1' r2' (Ξ := Ξ') rfl).1
      unfold rad at q1 ⊢
      have e1 : (x l).1 = s' * (sig n (palette col).card 0 Ξ' (x f).1 (rk (palette col) c)).1 := by rw [hx]; unfold onWay; simp only; ring
      have e2 : (x l).2 = Ξ' + s' * ((sig n (palette col).card 0 Ξ' (x f).1 (rk (palette col) c)).2 - Ξ') := by rw [hx]; rfl
      rw [e1, e2]; linear_combination s' ^ 2 * q1
    have : s' = 1 := by rw [c1] at hr; nlinarith
    rw [this, onWay_one] at hx
    obtain ⟨rfl, -⟩ := C.dec fl hi r1' r2' k1 k2 hx hs
    exact fun j j1 j2 => hn j (C.inn j1) j2 fun h => by rw [h] at j2; exact lt_irrefl _ j2

/-- **The way home from a homecoming**: the target of the leader is on the way to `(0, H)`, where `H` is the height of all followers. -/
theorem home_turn (C : Fix col x y e l) (hT : Turn col x l ρ z) (h0 : (x l).1 ≠ 0) (h1 : ∀ j, j ≠ l → (x j).2 = V) (h2 : |(x l).1| ≤ 2 / 5) (h3 : (x l).2 = V + |(x l).1| / 4) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, V) β := by
  obtain ⟨Q, σ, β, s, -, hQ, hst, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  obtain ⟨g, g1, -, -⟩ := SevenSpanOdd.fourth C.hn l l l
  refine ⟨β, b0, b1, ?_⟩
  rcases hst with ⟨-, H, hH, ⟨hu, -⟩ | ⟨-, b, hb, -, ht⟩⟩ | ⟨hno, -⟩
  · exact absurd C.hl.2 (hu 0 C.hl.1)
  · obtain rfl := (base_odd C.ho).1 hb
    have := ((SevenSpan.home_iff hA).1 hH).1 g (C.inn g1)
    rw [h1 g g1] at this
    rw [hz, ht]
    exact congrArg (fun q => partWay (x l) q β) (Prod.ext rfl (by simp only; linarith))
  · refine absurd ⟨V - (x l).2, (SevenSpan.home_iff hA).2 ⟨fun j hj => by rw [h1 j ((foll_iff C.ho C.hn C.hc C.hl).1 hj)], fun b j hj => ?_, 0, l, C.hl, h0⟩⟩ hno
    obtain ⟨rfl, rfl⟩ := C.ld hj
    rw [offs_mid]
    exact ⟨⟨abs_nonneg _, h2⟩, by rw [h3]; ring⟩

/-- The leader has been at `p` and is at `z`: on the same side, and not further in and not higher as long as it is less than `2/5` out.  Other than in `SevenOddSink.Rl` it can have fallen. -/
def Fl (p z : ℝ × ℝ) : Prop := 0 < p.1 * z.1 ∧ (|z.1| < 2 / 5 → |p.1| ≤ |z.1| ∧ z.2 ≤ p.2)

theorem Fl.self (h : p.1 ≠ 0) : Fl p p := ⟨by have := sq_pos_of_ne_zero h; nlinarith, fun _ => ⟨le_rfl, le_rfl⟩⟩

/-- **What a call has cost at the next one, or at the next good view**, also if the leader has fallen: the level is lower by the price, or the leader is at a signal point for the same follower and the same rank. -/
theorem pays (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (hp : p = sig n (palette col).card 0 V (x q).1 k) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t) :
    Ξ + cost n (palette col).card (x q).1 k ≤ V ∨ (Ξ ≤ V ∧ t = 1 ∧ i = q ∧ k' = k) := by
  obtain ⟨c1, c2, -, -, -⟩ := C.facts hq k1 k2 hp
  obtain ⟨d1, d2, -, -, d5⟩ := C.facts (p := sig n (palette col).card 0 Ξ (x i).1 k') hi k1' k2' rfl
  have e1 : (x l).1 = t * (sig n (palette col).card 0 Ξ (x i).1 k').1 := by rw [ht]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + t * ((sig n (palette col).card 0 Ξ (x i).1 k').2 - Ξ) := by rw [ht]; rfl
  have hr : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 ≤ 1 / 9 := by
    unfold rad at d1
    have : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = t ^ 2 / 9 := by rw [e1, e2]; linear_combination t ^ 2 * d1
    rw [this]; nlinarith
  have hlt : |(x l).1| < 2 / 5 := by
    rw [e1, abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg (sig n (palette col).card 0 Ξ (x i).1 k').1]
  obtain ⟨f1, f2⟩ := hF.2 hlt
  -- the signal point of the same follower at the height of the leader
  obtain ⟨V', hV'⟩ : ∃ V', V' = V + ((x l).2 - p.2) := ⟨_, rfl⟩
  have hp' : (p.1, (x l).2) = sig n (palette col).card 0 V' (x q).1 k := by
    rw [hV', SevenSpanOdd.sig_up, ← hp]; exact Prod.ext rfl (by simp only; ring)
  have hR : Rl (p.1, (x l).2) (x l) := ⟨hF.1, fun _ => ⟨f1, rfl⟩⟩
  have hle : Ξ ≤ V' := by
    have a1 : p.1 ^ 2 ≤ (x l).1 ^ 2 := sq_le_sq.2 f1
    unfold rad at c1
    have a2 : (Ξ - (x l).2) ^ 2 ≤ (V - p.2) ^ 2 := by nlinarith
    have := (abs_le_of_sq_le_sq a2 (by linarith)); have := (abs_le.1 this).2
    linarith
  rcases hle.lt_or_eq with h | h
  · left
    linarith [price C hq hi k1 k2 k1' k2' hp' hR t0 t1 ht h]
  · right
    rw [h] at ht
    obtain ⟨s1, s2, s3, -⟩ := stays C hq hi k1 k2 k1' k2' hp' hR t0 t1 ht
    exact ⟨by linarith, s1, s2, s3⟩

/-- **A follower of the first rank that was called for the last rank costs more than two steps**, seven robots, three colours, not in an outermost column: the next call of another follower, or the next good view, has a
level that is lower by `.0688`.  The two signal points in between belong to the same follower. -/
theorem deep_call (h7 : n = 7) (c3 : (palette col).card = 3) (C : Fix col x y e l) (hq : q ≠ l) (hi : i ≠ l) (k1' : 1 ≤ k') (k2' : k' ≤ 3) (r1 : rr col q = 1) (no : ¬ Oc e q)
    (hp : p = sig n (palette col).card 0 V (x q).1 3) (hF : Fl p (x l)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig n (palette col).card 0 Ξ (x i).1 k') t)
    (hne : i ≠ q ∨ k' = rr col q) : Ξ + 0.0688 ≤ V := by
  obtain ⟨u, s, ⟨u1, u2⟩, hs1, e1, hu, f1⟩ := form h7 c3 C hq
  obtain ⟨u', s', ⟨u1', u2'⟩, hs2, e2, -, f2⟩ := form h7 c3 C hi
  have hu3 : u ≠ 3 := fun h => no (hu.2 h)
  rw [f2] at ht
  rw [f1] at hp
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * (u' - 1) + k' := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 3 * (u - 1) + 3 := ⟨_, rfl⟩
  rw [← hM] at ht
  rw [← hN] at hp
  obtain ⟨cM, cM'⟩ := cn_pos (N := M) (by omega)
  obtain ⟨cN, -⟩ := cn_pos (N := N) (by omega)
  have sM := sn_nn (N := M) (by omega)
  have x1 : (x l).1 = t * (s' * cn M) := by rw [ht]; unfold onWay; simp only; ring
  have x2 : (x l).2 = Ξ - t * sn M := by rw [ht]; unfold onWay; simp only; ring
  have as : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have x3 : |(x l).1| = t * cn M := by rw [x1, abs_mul, abs_mul, as hs2, abs_of_nonneg t0, abs_of_pos cM, one_mul]
  obtain ⟨r1', r2'⟩ := hF
  obtain ⟨r3, r4⟩ := r2' (by rw [x3]; nlinarith)
  rw [x3, hp] at r3
  rw [hp, x2] at r4
  rw [hp, x1] at r1'
  simp only at r1' r3 r4
  rw [abs_mul, as hs1, one_mul, abs_of_pos cN] at r3
  have hss : s = s' := by
    have := mul_pos cN cM
    have := mul_nonneg t0 this.le
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
  have tM : t * cn M ≤ cn M := by nlinarith
  have hMN : M ≤ N := by
    by_contra h
    linarith [cn_lt (not_le.1 h) (by omega)]
  have same : u' = u → k' = 1 := fun hu' => by
    have hiq : i = q := same_col C.hc (C.inn hi) (C.inn hq) (by rw [e1, e2, hss, hu'])
    rw [← r1]; exact hne.resolve_left fun h => h hiq
  have h1 : M + 2 ≤ N := by
    by_contra h
    have hu' : u' = u := by omega
    have := same hu'
    omega
  have tS : t * sn M ≤ sn M := by nlinarith
  obtain ⟨d1, d2⟩ := drop
  have hN' : N = 6 ∨ N = 3 := by omega
  rcases hN' with hN' | hN' <;> rw [hN'] at r4 h1
  · have : sn M ≤ sn 4 := by
      rcases (by omega : M < 4 ∨ M = 4) with h | h
      · exact (sn_lt h (by norm_num)).le
      · rw [h]
    linarith
  · have : sn M ≤ sn 1 := by
      rcases (by omega : M < 1 ∨ M = 1) with h | h
      · exact (sn_lt h (by norm_num)).le
      · rw [h]
    linarith

end call

/-! ## Seven robots: columns and prices -/

section seven

variable {m : ℕ} {x y : Fin 7 → ℝ × ℝ} {col : Fin 7 → Fin m} {e : Fin 7 ≃ Fin 7} {i j l q : Fin 7} {p : ℝ × ℝ} {V : ℝ} {k : ℕ}

/-- `j` is in a column next to the middle. -/
def Nx {n : ℕ} (e : Fin n ≃ Fin n) (j : Fin n) : Prop := (e j : ℕ) = 2 ∨ (e j : ℕ) = 4

theorem col_seven (C : Fix col x y e l) (hj : j ≠ l) : (x j).1 = ((e j : ℕ) : ℝ) - 3 := by
  rw [col_at C.hc (C.inn hj)]; unfold half; norm_num

theorem not_mid (C : Fix col x y e l) (hj : j ≠ l) : (e j : ℕ) ≠ 3 := fun h =>
  SevenSpanMid.foll_zero C.ho C.hn C.hc C.hl hj (by rw [col_seven C hj, h]; norm_num)

theorem col_lead (C : Fix col x y e l) : (e l : ℕ) = 3 := by
  have hj : e (e.symm 3) = 3 := by simp
  by_contra h
  have hne : e.symm 3 ≠ l := fun h' => h (by rw [← h', hj]; rfl)
  exact not_mid C hne (by rw [hj]; rfl)

theorem mid_col (C : Fix col x y e l) (h : (e j : ℕ) ≠ 3) : j ≠ l := fun h' => h (h' ▸ col_lead C)

theorem nx_of (C : Fix col x y e l) (hj : j ≠ l) (h : |(x j).1| = 1) : Nx e j := by
  have h1 := (e j).isLt
  have h3 := not_mid C hj
  rw [col_seven C hj] at h
  have : (e j : ℕ) = 0 ∨ (e j : ℕ) = 1 ∨ (e j : ℕ) = 2 ∨ (e j : ℕ) = 4 ∨ (e j : ℕ) = 5 ∨ (e j : ℕ) = 6 := by omega
  rcases this with h' | h' | h' | h' | h' | h'
  · rw [h'] at h; norm_num at h
  · rw [h'] at h; norm_num at h
  · exact .inl h'
  · exact .inr h'
  · rw [h'] at h; norm_num at h
  · rw [h'] at h; norm_num at h

/-- **The prices**: more than `.045` next to the middle. -/
theorem wt_near (c3 : (palette col).card = 3) (hj : Nx e j) : 0.045 ≤ wt 7 (palette col).card e j := by
  have hu : |((e j : ℕ) : ℝ) - half 7| = 1 := by
    unfold half; rcases hj with h | h <;> rw [h] <;> norm_num
  have hd := SevenOddArrive.bounds.2.2.2.2.2.2.1
  have e3 : ang 7 3 0 (((e j : ℕ) : ℝ) - half 7) 3 = ((3 : ℕ) : ℝ) * SevenOddArrive.tau := by unfold ang SevenOddArrive.tau; rw [sub_zero, hu]; push_cast; ring
  have : wt 7 (palette col).card e j = SevenOddArrive.D 3 - SevenOddArrive.D 2 := by
    unfold wt
    rw [c3]
    unfold cost SevenOddArrive.D
    rw [e3, show ((3 : ℕ) : ℝ) * SevenOddArrive.tau - Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) * SevenOddArrive.tau from by unfold SevenOddArrive.tau; push_cast; ring]
    ring
  rw [this]; exact hd

theorem wt_mid (c3 : (palette col).card = 3) (C : Fix col x y e l) (hj : j ≠ l) (ho : ¬ Oc e j) : 0.0319 ≤ wt 7 (palette col).card e j :=
  (SevenOddSink.wt_seven rfl c3 C hj).2.resolve_left ho

theorem one_le_add {S c : ℝ} (hS : 0 < S) (hc : 0 < c) (h : S ^ 2 + c ^ 2 = 1) : 1 ≤ S + c := by
  by_contra h'
  nlinarith [mul_pos hS hc]

/-- **A signal point is too low for a homecoming**: after a call the followers would have to be more than `1/10` below the level. -/
theorem too_low (c3 : (palette col).card = 3) (C : Fix col x y e l) (hq : q ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig 7 (palette col).card 0 V (x q).1 k) :
    p.2 < V - 1 / 10 + |p.1| / 4 ∧ |p.1| < 1 / 3 := by
  obtain ⟨N, s, N1, hs, -, hlt, hsig⟩ := SevenOddTwo.sig_form C.ho (C.onc hq) (C.fol hq) k1 k2
  refine ⟨?_, (C.facts hq k1 k2 hp).2.2.2.2⟩
  rw [hsig V] at hp
  have hU : Real.pi / (((7 : ℕ) : ℝ) * ((palette col).card : ℝ)) = SevenOddArrive.tau := by rw [c3]; unfold SevenOddArrive.tau; push_cast; ring
  rw [hU] at hp hlt
  have t0 : 0 < SevenOddArrive.tau := by unfold SevenOddArrive.tau; positivity
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have hb := SevenOddArrive.bounds.2.2.2.1.1
  have h2 : SevenOddArrive.D 2 = 2 * Real.sin SevenOddArrive.tau * Real.cos SevenOddArrive.tau / 3 := by
    unfold SevenOddArrive.D; push_cast; rw [Real.sin_two_mul]
  have hpi := Real.pi_pos
  have t2 : SevenOddArrive.tau < Real.pi / 2 := by unfold SevenOddArrive.tau; linarith
  have s0 : 0 < Real.sin SevenOddArrive.tau := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have c1 := Real.cos_le_one SevenOddArrive.tau
  have s1 : 0.145 ≤ Real.sin SevenOddArrive.tau := by
    rw [h2] at hb
    have := mul_le_mul_of_nonneg_left c1 s0.le
    norm_num at hb ⊢; linarith
  have hle : SevenOddArrive.tau ≤ N * SevenOddArrive.tau := le_mul_of_one_le_left t0.le N1'
  have s2 : Real.sin SevenOddArrive.tau ≤ Real.sin (N * SevenOddArrive.tau) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hlt.le hle
  have cA : 0 < Real.cos (N * SevenOddArrive.tau) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  have h3 := Real.sin_sq_add_cos_sq (N * SevenOddArrive.tau)
  have e4 : |p.1| = Real.cos (N * SevenOddArrive.tau) / 3 := by
    rw [hp]; simp only; rw [abs_mul, abs_of_pos (by linarith : 0 < Real.cos (N * SevenOddArrive.tau) / 3)]
    rcases hs with rfl | rfl <;> simp
  rw [e4, hp]
  simp only
  generalize Real.sin (N * SevenOddArrive.tau) = S at *
  generalize Real.cos (N * SevenOddArrive.tau) = c at *
  have hS := s1.trans s2
  norm_num at hS
  have := one_le_add (by linarith) cA h3
  linarith

end seven

/-! ## Wrong calls in a run -/

/-- **A wrong call**: at the time `t` the follower `i` looks and gets a target below its place, while the leader `l` is at the signal point of `i` for the rank `k` under the level `Ξ`, and `k` is not the rank of
`i`. -/
def Wrong {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l i : Fin w.1.n) (Ξ : ℝ) (k t : ℕ) : Prop :=
  r.Looks t i ∧ i ≠ l ∧ (1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ k ≠ rk (palette w.1.col) (w.1.col i)) ∧
    plc r α c t l = sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c t i).1 k ∧ tgt r α c t i = plc r α c t i ∧ (tgt r α c (t + 1) i).2 < (plc r α c t i).2

/-! ## The account of the calls: the state -/

/-- What makes a complete break settled: the leader comes to `2/5` only beside a follower that is lower, or far below all of them. -/
def Bk {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop := |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨
  ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 7)

/-- **No call is pending**: the leader goes outwards; or it is on the ray of the service under `V`, and leaves a signal point only if its follower has been on its row; or it is on the middle column; or it comes home
from a homecoming, above all followers. -/
def Free {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) : Prop :=
  ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨
  (∃ g, g ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V g) t ∧ y l = onWay 0 V (signalFor col x 0 V g) t' ∧ (t = 1 → t' = 1 ∨ (x g).2 ≤ rowOf col V g)) ∨
  ((x l).1 = 0 ∧ (y l).2 ≤ (x l).2 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2)) ∨
  (|(x l).1| < 2 / 5 ∧ 0 ≤ (x l).1 * (y l).1 ∧ |(y l).1| ≤ |(x l).1| ∧ (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) ∧ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2)

/-- **`q` is called for the rank `k`** under `V`: the leader was at the signal point `p` and has gone outwards or down; all followers nearer than `q` have been called before, or are on their rows. -/
def Pend {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ (palette col).card ∧ (∃ p, p = sig n (palette col).card 0 V (x q).1 k ∧ Fl p (x l)) ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ V - k - 1 / 2 ≤ (y q).2 ∧
    ∀ j, j ≠ l → |(x j).1| < |(x q).1| → j ∈ P ∨ Dn col x y V j

/-- **The account.**  `ρ` is the height of the row, `V` the level of the last call that was obeyed or of the last good view, `P` the followers whose calls are paid, `q` the follower that is called now, for the rank
`k`, or the leader if there is none, and `B` the followers that had a wrong call.  `lw`: a follower of the first rank with a target at `V - 5/2` or lower was called for the last rank, and this has cost `.0688`. -/
structure Acc {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) (B : Fin n → Prop) : Prop where
  lv : ρ - 1 / 10 ≤ V
  pay : V + ∑ j ∈ P, wt n (palette col).card e j ≤ ρ
  nl : l ∉ P
  no : ∀ j ∈ P, ¬ Oc e j
  nr : P.Nonempty → ∃ j ∈ P, Nx e j
  fo : ∀ j, j ≠ l → V - 7 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  gd : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y V j
  ba : ∀ j, B j → j ∈ P ∨ (j = q ∧ q ≠ l ∧ k ≠ rr col q)
  xl : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ
  hh : |(x l).1| < 2 / 5 → (V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2) ∨ ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
  bk : Bk x y l ρ
  ld : (q = l ∧ Free col x y l ρ V P) ∨ (q ≠ l ∧ Pend col x y l V P q k)
  lw : ∀ j, j ≠ l → j ≠ q → rr col j = 1 → V - 5 / 2 < (y j).2 ∨ (j ∈ P ∧ V + 0.0688 + ∑ i ∈ P.erase j, wt n (palette col).card e i ≤ ρ)

/-- The final phase: the leader is on the middle column and all followers but one show a pattern of last signals. -/
def LastPhase {n m : ℕ} (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) : Prop := (x l).1 = 0 ∧ ∃ i M, Pat col x (fun j => j ≠ l ∧ j ≠ i) M

section state

variable {m : ℕ} {x y x' y' : Fin 7 → ℝ × ℝ} {col : Fin 7 → Fin m} {e : Fin 7 ≃ Fin 7} {i j l q : Fin 7} {p z : ℝ × ℝ} {ρ V Ξ t δ : ℝ} {k : ℕ} {P : Finset (Fin 7)} {B B' : Fin 7 → Prop}

/-- A place on a ray under `V` and on the circle of the signals under a level that is not higher. -/
theorem on_ring (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : rad V z = t ^ 2 / 9) (h' : rad Ξ z = 1 / 9) (hz : z.2 < Ξ) (hV : Ξ ≤ V) : t = 1 ∧ Ξ = V := by
  unfold rad at h h'
  have a1 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  have a2 : (V - z.2) ^ 2 ≤ (Ξ - z.2) ^ 2 := by linarith [show (V - z.2) ^ 2 = (z.2 - V) ^ 2 from by ring, show (Ξ - z.2) ^ 2 = (z.2 - Ξ) ^ 2 from by ring]
  have a3 := (abs_le.1 (abs_le_of_sq_le_sq a2 (by linarith))).2
  have e : Ξ = V := le_antisymm hV (by linarith)
  subst e
  refine ⟨le_antisymm t1 ?_, rfl⟩
  have : (1 : ℝ) ^ 2 ≤ t ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ zero_le_one t0 two_ne_zero).1 this

theorem same_side {a b c : ℝ} (h : 0 < a * b) (h' : 0 < b * c) : 0 < a * c := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos h1 ((mul_pos_iff_of_pos_left h2).1 h')
  · exact mul_pos_of_neg_of_neg h1 (neg_of_mul_pos_right h' h2.le)

/-- **At most two calls can be paid** within `1/10`, if none is of an outermost column and one is next to the middle. -/
theorem few (C : Fix col x y e l) (c3 : (palette col).card = 3) (hl : l ∉ P) (hv : ρ - 1 / 10 ≤ V) (hp : V + ∑ j ∈ P, wt 7 (palette col).card e j ≤ ρ) (hn : ∀ j ∈ P, ¬ Oc e j)
    (hx : P.Nonempty → ∃ j ∈ P, Nx e j) : P.card ≤ 2 := by
  by_contra h
  obtain ⟨g, hg, hn'⟩ := hx (Finset.card_pos.1 (by omega))
  have h1 := Finset.add_sum_erase P (fun j => wt 7 (palette col).card e j) hg
  have h2 := Finset.card_nsmul_le_sum (P.erase g) (fun j => wt 7 (palette col).card e j) 0.0319 fun j hj =>
    wt_mid c3 C (fun h => hl (h ▸ (Finset.mem_erase.1 hj).2)) (hn j (Finset.mem_erase.1 hj).2)
  have h3 : (2 : ℝ) ≤ ((P.erase g).card : ℝ) := by rw [Finset.card_erase_of_mem hg]; exact_mod_cast (by omega : 2 ≤ P.card - 1)
  rw [nsmul_eq_mul] at h2
  have h4 := wt_near c3 (e := e) hn'
  norm_num at h2 h4
  nlinarith

namespace Acc

variable (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3)
include I C

theorem pos (hj : j ∈ P) : 0 < wt 7 (palette col).card e j := wt_pos C fun h => I.nl (h ▸ hj)

theorem top : V ≤ ρ := by
  have := Finset.sum_nonneg fun j (hj : j ∈ P) => (I.pos C hj).le
  linarith [I.pay]

include c3

/-- **At most two followers have paid calls.** -/
theorem card_two : P.card ≤ 2 := few C c3 I.nl I.lv I.pay I.no I.nr

/-- A follower that rests or has an old target. -/
theorem pin (i : Fin 7) : ∃ j, j ≠ l ∧ j ≠ i ∧ j ≠ q ∧ j ∉ P := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin 7)) ⊆ insert l (insert i (insert q P)) := fun j _ => by
    simp only [Finset.mem_insert]
    by_cases h1 : j = l
    · exact .inl h1
    by_cases h2 : j = i
    · exact .inr (.inl h2)
    by_cases h3 : j = q
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr (h j h1 h2 h3)))
  have h1 := Finset.card_le_card this
  have h2 := Finset.card_insert_le l (insert i (insert q P))
  have h3 := Finset.card_insert_le i (insert q P)
  have h4 := Finset.card_insert_le q P
  have := I.card_two C c3
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **The level of a call or of a good view** is between `ρ - 1/10` and the present level, and it is the present one if some follower rests on its row for this. -/
theorem level (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V ∧ ∀ j, j ≠ l → j ≠ i → Dn col x y V j → Ξ = V := by
  obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 i
  have hr := rr_one col j
  have hv := I.top C
  have hx := I.xl.1
  have hl := I.lv
  have key : ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V := by
    obtain ⟨-, f2, f3⟩ := I.fo j j1
    rcases I.gd j j1 j3 j4 with h | ⟨h, h'⟩
    · rcases hG j j1 j2 with g | g
      · exact ⟨by linarith, by linarith⟩
      · rw [row_eq] at g; linarith
    · have hh := (I.hh h3).resolve_right fun h5 => by have := h5 j j1 j3 j4; rw [h, h', row_eq] at this; linarith
      rcases hG j j1 j2 with g | g
      · rw [h', row_eq] at g; linarith [hh.1]
      · rw [h', row_eq, row_eq] at g; exact ⟨by linarith, by linarith⟩
  refine ⟨key.1, key.2, fun j j1 j2 ⟨_, h'⟩ => ?_⟩
  have hr := rr_one col j
  rcases hG j j1 j2 with g | g
  · rw [h', row_eq] at g; linarith [key.1]
  · rw [h', row_eq, row_eq] at g; linarith

/-- **A call is paid.**  `q` was called, and the next call (of `i`) or the next good view has a level lower by the price: `q` goes to the paid followers. -/
theorem paid (hq : q ≠ l) (H : Pend col x y l V P q k) (hc : Ξ + cost 7 (palette col).card (x q).1 k ≤ V) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (h1 : Ξ - 1 / 3 ≤ (x l).2) (h2 : (x l).2 ≤ Ξ) (h3 : |(x l).1| < 2 / 5) :
    Ξ < V ∧ Ξ + ∑ j ∈ insert q P, wt 7 (palette col).card e j ≤ ρ ∧ (∀ j ∈ insert q P, ¬ Oc e j) ∧ (∃ j ∈ insert q P, Nx e j) ∧ ∀ j, j ≠ l → j ≠ i → j ∉ insert q P → ρ - 1 / 10 ≤ (y j).2 := by
  obtain ⟨k1, k2, -, -, -, hn⟩ := H
  obtain ⟨-, -, hd⟩ := I.level C c3 hG h1 h2 h3
  have w1 := wt_le C hq k1 k2
  have w0 := wt_pos C hq
  have hlt : Ξ < V := by linarith
  have nd : ∀ j, j ≠ l → j ≠ i → ¬ Dn col x y V j := fun j j1 j2 h => hlt.ne (hd j j1 j2 h)
  have near : ∀ j, j ≠ l → j ≠ i → |(x j).1| < |(x q).1| → j ∈ P := fun j j1 j2 h => (hn j j1 h).resolve_right (nd j j1 j2)
  have hl3 := not_mid C hq
  have at_ : ∀ c : Fin 7, (c : ℕ) ≠ 3 → e.symm c ≠ l ∧ (x (e.symm c)).1 = ((c : ℕ) : ℝ) - 3 := fun c hc => by
    have h : e.symm c ≠ l := mid_col C (by rw [Equiv.apply_symm_apply]; exact hc)
    exact ⟨h, by rw [col_seven C h, Equiv.apply_symm_apply]⟩
  have xq := col_seven C hq
  have no : ¬ Oc e q := fun ho => by
    have hu : |(x q).1| = 3 := by rw [xq]; rcases ho with h | h <;> rw [h] <;> norm_num
    have hS : ((({1, 2, 4, 5} : Finset (Fin 7)).image e.symm).erase i) ⊆ P := fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 j2
      have hc3 : (c : ℕ) ≠ 3 ∧ |((c : ℕ) : ℝ) - 3| < 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨by decide, by show |((1 : ℕ) : ℝ) - 3| < 3; norm_num [abs_lt]⟩
        · exact ⟨by decide, by show |((2 : ℕ) : ℝ) - 3| < 3; norm_num [abs_lt]⟩
        · exact ⟨by decide, by show |((4 : ℕ) : ℝ) - 3| < 3; norm_num [abs_lt]⟩
        · exact ⟨by decide, by show |((5 : ℕ) : ℝ) - 3| < 3; norm_num [abs_lt]⟩
      obtain ⟨a1, a2⟩ := at_ c hc3.1
      exact near _ a1 j1 (by rw [a2, hu]; exact hc3.2)
    have h5 := Finset.card_le_card hS
    have h6 := Finset.pred_card_le_card_erase (s := ({1, 2, 4, 5} : Finset (Fin 7)).image e.symm) (a := i)
    rw [Finset.card_image_of_injective _ e.symm.injective, show ({1, 2, 4, 5} : Finset (Fin 7)).card = 4 from by decide] at h6
    have := I.card_two C c3
    omega
  refine ⟨hlt, ?_, fun j hj => ?_, ?_, fun j j1 j2 j3 => ?_⟩
  · have hp := I.pay
    by_cases hP : q ∈ P
    · rw [Finset.insert_eq_of_mem hP]; linarith
    · rw [Finset.sum_insert hP]; linarith
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact no
    · exact I.no j hj
  · by_cases hN : Nx e q
    · exact ⟨q, Finset.mem_insert_self _ _, hN⟩
    · have hu : |(x q).1| = 2 := by
        have h7 := (e q).isLt
        have : (e q : ℕ) = 1 ∨ (e q : ℕ) = 5 := by unfold Oc at no; unfold Nx at hN; omega
        rw [xq]; rcases this with h | h <;> rw [h] <;> norm_num
      obtain ⟨a1, a2⟩ := at_ 2 (by decide)
      obtain ⟨b1, b2⟩ := at_ 4 (by decide)
      have a2 : (x (e.symm 2)).1 = ((2 : ℕ) : ℝ) - 3 := a2
      have b2 : (x (e.symm 4)).1 = ((4 : ℕ) : ℝ) - 3 := b2
      by_cases hi : e.symm 2 = i
      · have hi' : e.symm 4 ≠ i := fun h => absurd (e.symm.injective (hi.trans h.symm)) (by decide)
        exact ⟨_, Finset.mem_insert_of_mem (near _ b1 hi' (by rw [b2, hu]; norm_num)), .inr (by rw [Equiv.apply_symm_apply]; rfl)⟩
      · exact ⟨_, Finset.mem_insert_of_mem (near _ a1 hi (by rw [a2, hu]; norm_num)), .inl (by rw [Equiv.apply_symm_apply]; rfl)⟩
  · have hj := fun h => j3 (Finset.mem_insert.2 h)
    exact (I.gd j j1 (fun h => hj (.inl h)) fun h => hj (.inr h)).resolve_right (nd j j1 j2)

/-- **What `paid` says about the low targets** (`lw`) under the new level. -/
theorem paid_low {k' : ℕ} (hq : q ≠ l) (H : Pend col x y l V P q k) (hc : Ξ + cost 7 (palette col).card (x q).1 k ≤ V) (no : ¬ Oc e q) (hi : i ≠ l) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 Ξ (sig 7 (palette col).card 0 Ξ (x i).1 k') t) (hj : j ≠ l) (r1 : rr col j = 1) (hne : i ≠ j ∨ k' = rr col j) :
    Ξ - 5 / 2 < (y j).2 ∨ (j ∈ insert q P ∧ Ξ + 0.0688 + ∑ i ∈ (insert q P).erase j, wt 7 (palette col).card e i ≤ ρ) := by
  obtain ⟨k1, k2, ⟨p, hp, hF⟩, -, hy, -⟩ := H
  have w1 := wt_le C hq k1 k2
  have w0 := wt_pos C hq
  have hpay := I.pay
  by_cases hjq : j = q
  · subst hjq
    by_cases hk : k = 3
    · right
      subst hk
      have h1 := deep_call rfl c3 C hq hi k1' (k2'.trans c3.le) r1 no hp hF t0 t1 ht hne
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => wt 7 (palette col).card e i) (Finset.erase_subset j P) fun i hi _ => (I.pos C hi).le
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      rw [Finset.erase_insert_eq_erase]
      linarith
    · left
      have : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
      linarith
  · rcases I.lw j hj hjq r1 with h | ⟨h1, h2⟩
    · exact .inl (by linarith)
    · refine .inr ⟨Finset.mem_insert_of_mem h1, ?_⟩
      rw [Finset.erase_insert_of_ne (Ne.symm hjq)]
      by_cases hP : q ∈ P.erase j
      · rw [Finset.insert_eq_of_mem hP]; linarith
      · rw [Finset.sum_insert hP]; linarith

omit c3

/-- The sides of the leader, and that it does not come back over `2/5`. -/
theorem sides : 0 ≤ (x l).1 * (y l).1 ∧ (2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|) := by
  rcases I.ld with ⟨-, ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, t0', -, h1, h2, -⟩ | ⟨h, -⟩ | ⟨h1, h2, -⟩⟩ | ⟨-, -, -, -, h, -⟩
  · exact ⟨h.side.le, h.far⟩
  · refine ⟨?_, fun h => by linarith [(C.ray hg t0 t1 h1).2.2.2]⟩
    have e1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [h1]; unfold onWay; simp only; ring
    have e2 : (y l).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [e1, e2]; have := mul_nonneg (mul_nonneg t0 t0') (sq_nonneg (signalFor col x 0 V g).1); nlinarith
  · exact ⟨by rw [h, zero_mul], fun h' => by rw [h, abs_zero] at h'; norm_num at h'⟩
  · exact ⟨h2, fun h => absurd h (not_le.2 h1)⟩
  · exact ⟨h.side.le, h.far⟩

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt 7 (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := (I.sides C).2 h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ - 7 := by
    rcases I.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have := (I.fo f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1
  linarith [key.2, I.lv]

/-- **A move keeps the account.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Acc col x' y e l ρ V P q k B := by
  have dn : ∀ {j}, Dn col x y V j → Dn col x' y V j := fun {j} ⟨h1, h3⟩ => by
    have hx := h.fix h1
    exact ⟨by rw [hx]; exact h1, by rw [hx]; exact h3⟩
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  obtain ⟨sd, fa⟩ := I.sides C
  have lt : |(x' l).1| < 2 / 5 → |(x l).1| < 2 / 5 := fun hx => by
    by_contra hc
    have hc := not_lt.1 hc
    have hy := fa hc
    have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hc; norm_num at hc
    have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at hy; norm_num at hy
    rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
    nlinarith [mul_nonneg b0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hc)]
  refine ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => ?_, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_right dn, I.ba, ⟨h.le I.xl.1 I.xl.2, I.xl.2⟩,
    fun hx => (I.hh (lt hx)).imp_left fun h' => ⟨h.ge h'.1 h'.2, h'.2⟩, fun hx => ?_, ?_, I.lw⟩
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨f1, h.ge f2 le_rfl, h.le f3 (f2.trans f3)⟩
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by rw [e2, h']; ring
    rcases I.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (h.le le_rfl (I.fo j hj).2.1) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)
  have out : (x l).1 ≠ 0 → Out (x l) (y l) (fun _ : Fin 7 => False) x → (x' l).1 ≠ 0 ∧ Out (x' l) (y l) (fun _ : Fin 7 => False) x' := fun h0 h1 => by
    have hm := h1.move b0 b1
    rw [← hβ] at hm
    exact ⟨fun h' => by have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩
  have hs : ∀ {g}, g ≠ l → signalFor col x' 0 V g = signalFor col x 0 V g := fun {g} hg => by unfold signalFor; rw [C.same C' hg]
  rcases I.ld with ⟨hq, h1⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, ho, hy, hn⟩
  · refine .inl ⟨hq, ?_⟩
    rcases h1 with ⟨h0, h1⟩ | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h3, h4⟩ | ⟨h0, h1, h3⟩ | ⟨h1, h3, h4, h5, h6⟩
    · exact .inl (out h0 h1)
    · refine .inr (.inl ⟨g, hg, t + β * (t' - t), t', ?_, ?_, t0', t1', ?_, ?_, fun ht => ?_⟩)
      · nlinarith [mul_nonneg b0 t0', mul_nonneg (sub_nonneg.2 b1) t0]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 t1)]
      · rw [hs hg, hβ, ← way_ray, ← h1, ← h3]
      · rw [hs hg]; exact h3
      · rcases t1.lt_or_eq with ht1 | ht1
        · left
          rcases b1.lt_or_eq with hb | hb
          · nlinarith [mul_nonneg b0 (sub_nonneg.2 t1'), mul_pos (sub_pos.2 hb) (sub_pos.2 ht1)]
          · rw [hb] at ht; linarith
        · exact (h4 ht1).imp_right fun h5 => h.le h5 ((I.fo g hg).2.1.trans h5)
    · by_cases h0' : (x' l).1 = 0
      · refine .inr (.inr (.inl ⟨h0', by rw [e2]; nlinarith, h3.imp_right fun h3 => ?_⟩))
        rw [e2, h3]; ring
      · have h3 : (y l).2 = (x l).2 := h3.resolve_left fun h3 => h0' (by rw [e1, h0, h3]; ring)
        exact .inl ⟨h0', by rw [hβ]; exact SevenSpanMid.out_of_col b0 b1 h0 h3 (by rw [← hβ]; exact h0')⟩
    · have a1 : (x' l).1 * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 := by rw [e1]; ring
      have a2 : |(y l).1| ≤ |(x' l).1| ∧ |(x' l).1| ≤ |(x l).1| := by
        by_cases hy0 : (y l).1 = 0
        · refine ⟨by rw [hy0, abs_zero]; exact abs_nonneg _, ?_⟩
          rw [e1, hy0, show (x l).1 + β * (0 - (x l).1) = (1 - β) * (x l).1 from by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          nlinarith [abs_nonneg (x l).1]
        · have hx0 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h4; exact hy0 (abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _)))
          rw [e1, (mix_abs (lt_of_le_of_ne sd (mul_ne_zero hx0 hy0).symm) b0 b1).1]
          constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h4)]
      refine .inr (.inr (.inr ⟨a2.2.trans_lt h1, by rw [a1]; exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) h3) (mul_nonneg b0 (sq_nonneg _)), a2.1, fun j hj => ?_, h6⟩))
      obtain ⟨g1, g2⟩ := h5 j hj
      have := h.le le_rfl (I.fo j hj).2.1
      exact ⟨this.trans (h.ge g1 g2), this.trans g2⟩
  · refine .inr ⟨hq, k1, k2, ⟨p, by rw [C.same C' hq]; exact hp, ?_⟩, ?_, hy, fun j j1 j2 => (hn j j1 (by rwa [C.same C' j1, C.same C' hq] at j2)).imp_right dn⟩
    · have hw := SevenOddHeld.out_step (x := x) ho b0 b1
      rw [← hβ] at hw
      refine ⟨?_, fun hx => ?_⟩
      · have a1 := hF.1
        have a2 := hw.side
        exact same_side a1 a2
      · obtain ⟨w1, w2, -⟩ := hw.near (lt hx)
        obtain ⟨f1, f2⟩ := hF.2 (lt hx)
        exact ⟨f1.trans w1, w2.trans f2⟩
    · exact (out (fun h' => by have := ho.side; rw [h', zero_mul] at this; exact lt_irrefl _ this) ho).2


/-- **The account with a new call.** -/
theorem of_call {P' : Finset (Fin 7)} {k' : ℕ} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (c3 : (palette col).card = 3) (hs : x l = sig 7 (palette col).card 0 Ξ (x i).1 k')
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hN : ∀ j, j ≠ l → |(x j).1| < |(x i).1| → (x j).2 = rowOf col Ξ j) (r1 : (x i).2 ≤ Ξ) (r2 : row Ξ k' ≤ (y' i).2) (r3 : (y' i).2 ≤ (x i).2)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt 7 (palette col).card e j ≤ ρ) (hl : l ∉ P') (hn : ∀ j ∈ P', ¬ Oc e j) (hx : P'.Nonempty → ∃ j ∈ P', Nx e j)
    (ho : ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hh : Ξ - 1 / 3 ≤ (y l).2 ∨ ∀ j, j ≠ l → j ≠ i → j ∉ P' → ρ - 1 / 10 ≤ (y j).2)
    (hO : Out (x l) (y l) (fun _ : Fin 7 => False) x) (hB : ∀ j, B' j → j ∈ P' ∨ (j = i ∧ k' ≠ rr col i))
    (hw : ∀ j, j ≠ l → j ≠ i → rr col j = 1 → Ξ - 5 / 2 < (y j).2 ∨ (j ∈ P' ∧ Ξ + 0.0688 + ∑ i ∈ P'.erase j, wt 7 (palette col).card e i ≤ ρ)) : Acc col x y' e l ρ Ξ P' i k' B' := by
  have hyl : y' l = y l := hy l hi.symm
  have hr := rr_one col
  have hk : (k' : ℝ) ≤ 3 := by exact_mod_cast k2.trans c3.le
  have hG' : ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ Ξ := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  have dn : ∀ {j}, j ≠ i → Dn col x y Ξ j → Dn col x y' Ξ j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  have hρ : Ξ ≤ ρ := by linarith [I.top C]
  obtain ⟨-, -, h3, h4, -⟩ := C.facts hi k1 k2 hs
  unfold row at r2
  refine ⟨hv, hp, hl, hn, hx, fun j hj => ?_, fun j j1 j2 j3 => ?_, fun j hj => (hB j hj).imp_right fun h => ⟨h.1, hi, h.2⟩, by rw [hyl]; exact I.xl, fun _ => ?_, by unfold Bk; rw [hyl]; exact I.bk,
    .inr ⟨hi, k1, k2, ⟨_, hs, Fl.self h4⟩, by rw [hyl]; exact hO, by linarith, fun j j1 j2 => ?_⟩, fun j j1 j2 j3 => by rw [hy j j2]; exact hw j j1 j2 j3⟩
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨by linarith, r3, r1⟩
    · rw [hy j hj']
      exact ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, hG' j hj hj'⟩
  · rw [hy j j2]; exact (ho j j1 j2 j3).imp_right fun h => by have := dn j2 h; exact this
  · rcases hh with h | h
    · exact .inl ⟨h3.le, by rw [hyl]; exact h⟩
    · exact .inr fun j j1 j2 j3 => by rw [hy j j2]; exact h j j1 j2 j3
  · have hj : j ≠ i := fun h => by rw [h] at j2; exact lt_irrefl _ j2
    by_contra hc
    push Not at hc
    rcases ho j j1 hj hc.1 with h | h
    · have a1 := hN j j1 j2
      rw [row_eq] at a1
      linarith [hr j, (I.fo j j1).2.1]
    · exact hc.2 (dn hj h)

include c3

/-- **A follower looks**: the final phase, or the account goes on, and a wrong call of this follower is in it. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i))
    (hB : ∀ j, B' j → B j ∨ (j = i ∧ (y' i).2 < (x i).2 ∧ ∃ Ξ k', 1 ≤ k' ∧ k' ≤ (palette col).card ∧ k' ≠ rr col i ∧ x l = sig 7 (palette col).card 0 Ξ (x i).1 k')) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acc col x y' e l ρ V' P' q' k' B' := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]
    exact .inr ⟨V, P, q, k, { I with ba := fun j hj => I.ba j ((hB j hj).resolve_right fun h => by rw [hz] at h; exact lt_irrefl _ h.2.1) }⟩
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
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c3 hG f3.le f2.le hlt
  have bad : ∀ j, B' j → B j ∨ (j = i ∧ k' ≠ rr col i) := fun j hj => (hB j hj).imp_right fun ⟨h1, _, Ξ', k'', a1, a2, a3, a4⟩ =>
    ⟨h1, by rw [(C.dec hi hi k1 k2 a1 a2 hs a4).2]; exact a3⟩
  have hdn : ∀ {j}, Ξ = V → Dn col x y V j → Dn col x y Ξ j := fun {j} h h' => by rw [h]; exact h'
  -- the call at the present level, or with a new level, without a payment
  have same : (∀ j, j ≠ l → j ≠ i → j ≠ q) → Out (x l) (y l) (fun _ : Fin 7 => False) x → (∀ j, B' j → j ∈ P ∨ (j = i ∧ k' ≠ rr col i)) →
      ∃ V' P' q' k', Acc col x y' e l ρ V' P' q' k' B' := fun hq hO hb => by
    refine ⟨Ξ, P, i, k', I.of_call C hi hy k1 k2 c3 hs hG hN r2 z2 z3 v1 v2 (by linarith [I.pay]) I.nl I.no I.nr (fun j j1 j2 j3 => ?_) ?_ hO hb
      fun j j1 j2 j3 => (I.lw j j1 (hq j j1 j2) j3).imp (fun h => by linarith) fun h => ⟨h.1, by linarith [h.2]⟩⟩
    · exact (I.gd j j1 (hq j j1 j2) j3).imp_right fun h => hdn (v3 j j1 j2 h) h
    · rcases I.hh hlt with h | h
      · exact .inl (by linarith [h.2])
      · exact .inr fun j j1 j2 j3 => h j j1 (hq j j1 j2) j3
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  · refine same (fun j j1 _ => j1) ?_ fun j hj => (bad j hj).imp_left fun h => (I.ba j h).resolve_right fun h' => h'.2.1 rfl
    rcases H with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
    · exact h
    · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
      obtain ⟨ht, hV⟩ := on_ring t0 t1 g1 f1 f2 v2
      rw [ht, onWay_one] at h1
      obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
      rcases h4 ht with h4 | h4
      · rw [h4, onWay_one, ← h1] at h3
        rw [h3]; exact Out.self h0
      · exfalso
        have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
        have : (y' i).2 = (x i).2 := le_antisymm z3 (hr.trans z2)
        exact hz (Prod.ext z1 this)
    · exact absurd h h0
    · exfalso
      obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c3 i
      have hr := rr_one col j
      rcases hG j j1 j2 with g | g
      · linarith [(h5 j j1).1]
      · rw [row_eq] at g
        linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]
  · obtain ⟨m1, m2, ⟨p, hp, hF⟩, hO, hyq, hn⟩ := id H
    rcases pays C hq hi m1 m2 k1 k2 hp hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, rfl⟩
    · obtain ⟨w1, w2, w3, w4, w5⟩ := I.paid C c3 hq H hc hG f3.le f2.le hlt
      refine ⟨Ξ, insert q P, i, k', I.of_call C hi hy k1 k2 c3 hs hG hN r2 z2 z3 v1 v2 w2 (fun h => ?_) w3 (fun _ => w4)
        (fun j j1 j2 j3 => .inl (w5 j j1 j2 j3)) (.inr w5) hO (fun j hj => ?_)
        fun j j1 j2 j3 => I.paid_low C c3 hq H hc (w3 q (Finset.mem_insert_self _ _)) hi k1 k2 zero_le_one le_rfl (by rw [onWay_one]; exact hs) j1 j3 (.inl j2.symm)⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hq h.symm
        · exact I.nl h
      · refine (bad j hj).imp_left fun h => ?_
        rcases I.ba j h with h | h
        · exact Finset.mem_insert_of_mem h
        · rw [h.1]; exact Finset.mem_insert_self _ _
    · refine same (fun j _ j2 => j2) hO fun j hj => ?_
      rcases bad j hj with h | h
      · exact (I.ba j h).imp_right fun h => ⟨h.1, h.2.2⟩
      · exact .inr h

omit c3 in
/-- **The account with a good view.** -/
theorem of_view {P' : Finset (Fin 7)} {g : Fin 7} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g)
    (hv : ρ - 1 / 10 ≤ Ξ) (hV : Ξ ≤ V) (hp : Ξ + ∑ j ∈ P', wt 7 (palette col).card e j ≤ ρ) (hl : l ∉ P') (hn : ∀ j ∈ P', ¬ Oc e j) (hx : P'.Nonempty → ∃ j ∈ P', Nx e j)
    (ho : ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) (hB : ∀ j, B' j → j ∈ P')
    (hw : ∀ j, j ≠ l → rr col j = 1 → Ξ - 5 / 2 < (y j).2 ∨ (j ∈ P' ∧ Ξ + 0.0688 + ∑ i ∈ P'.erase j, wt 7 (palette col).card e i ≤ ρ)) : Acc col x y' e l ρ Ξ P' l 0 B' := by
  have hr := rr_one col
  have hρ := I.top C
  obtain ⟨-, a1, a2, -⟩ := C.ray hg t0 t1 h1
  obtain ⟨-, b1, b2, b3⟩ := C.ray hg t0' t1' h2
  refine ⟨hv, hp, hl, hn, hx, fun j hj => ?_, fun j j1 _ j3 => ?_, fun j hj => .inl (hB j hj), ⟨by linarith, by linarith⟩, fun _ => .inl ⟨a1, b1⟩, fun _ => .inl (by linarith),
    .inl ⟨rfl, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, fun h => .inr (h3 h).le⟩)⟩, fun j j1 _ j3 => by rw [hy j j1]; exact hw j j1 j3⟩
  · rw [hy j hj]
    refine ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1, ?_⟩
    rcases hG j hj with h | h
    · exact h.le
    · rw [h, row_eq]; linarith [hr j]
  · have := ho j j1 j3
    unfold Dn at this ⊢; rw [hy j j1]; exact this

/-- **A good view under `Ξ`**: no call is pending under the new level, and the call before is paid if it was not the right one. -/
theorem good_view {g : Fin 7} {t t' : ℝ} (hy : ∀ j, j ≠ l → y' j = y j) (hB : ∀ j, B' j → B j) (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) (h2 : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) t') (h3 : t = 1 → (x g).2 = rowOf col Ξ g) : ∃ P', Acc col x y' e l ρ Ξ P' l 0 B' := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C c3 hG' a1 a2 hlt
  have hdn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y Ξ j := fun {j} j1 h' => by rw [v3 j j1 j1 h']; exact h'
  have same : (∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j) → (∀ j, B' j → j ∈ P) → (∀ j, j ≠ l → rr col j = 1 → j = q → Ξ - 5 / 2 < (y j).2) →
      ∃ P', Acc col x y' e l ρ Ξ P' l 0 B' := fun h h' h'' => by
    refine ⟨P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 (by linarith [I.pay]) I.nl I.no I.nr h h' fun j j1 j3 => ?_⟩
    by_cases hj : j = q
    · exact .inl (h'' j j1 j3 hj)
    · exact (I.lw j j1 hj j3).imp (fun h => by linarith) fun h => ⟨h.1, by linarith [h.2]⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact same (fun j j1 j3 => (I.gd j j1 j1 j3).imp_right (hdn j1)) (fun j hj => (I.ba j (hB j hj)).resolve_right fun h => h.2.1 rfl) fun j j1 _ h => absurd h j1
  obtain ⟨m1, m2, ⟨p, hp, hF⟩, -, hyq, -⟩ := id H
  rcases pays C hq hg m1 m2 (rk_pos (mem_palette col g)) (rk_le _ _) hp hF t0 t1 h1 with hc | ⟨-, ht, rfl, hk⟩
  · obtain ⟨w1, w2, w3, w4, w5⟩ := I.paid C c3 hq H hc hG' a1 a2 hlt
    refine ⟨insert q P, I.of_view C hy hg hG t0 t1 t0' t1' h1 h2 h3 v1 v2 w2 (fun h => ?_) w3 (fun _ => w4) (fun j j1 j3 => .inl (w5 j j1 j1 j3)) (fun j hj => ?_)
      fun j j1 j3 => I.paid_low C c3 hq H hc (w3 q (Finset.mem_insert_self _ _)) hg (rk_pos (mem_palette col g)) (rk_le _ _) t0 t1 h1 j1 j3 ?_⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hq h.symm
      · exact I.nl h
    · rcases I.ba j (hB j hj) with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h.1]; exact Finset.mem_insert_self _ _
    · by_cases h : g = j
      · exact .inr (by rw [h])
      · exact .inl h
  · have hk : k = rr col g := hk.symm
    have xg := h3 ht
    refine same (fun j j1 j3 => ?_) (fun j hj => (I.ba j (hB j hj)).resolve_right fun h => h.2.2 (by rw [h.1] at *; exact hk)) fun j _ j3 h => ?_
    swap
    · rw [h] at j3 ⊢
      rw [hk, j3] at hyq; push_cast at hyq; linarith
    by_cases hj : j = g
    · right
      subst hj
      refine ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 ?_), xg⟩
      rw [xg, row_eq, ← hk]; linarith
    · exact (I.gd j j1 hj j3).imp_right (hdn j1)

/-- **The leader looks**: the final phase, or the account goes on. -/
theorem lead_look (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (hB : ∀ j, B' j → B j) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acc col x y' e l ρ V' P' q' k' B' := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, { I with ba := fun j hj => I.ba j (hB j hj) }⟩
  have hr := rr_one col
  have hρ := I.top C
  have hlv := I.lv
  have dn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y' V j := fun {j} j1 h => by unfold Dn at h ⊢; rw [hy j j1]; exact h
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · -- a homecoming
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne h2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith
    have old : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 j3 => (I.gd j j1 j2 j3).resolve_right fun ⟨g1, g2⟩ => by
      have a1 := h1 j j1
      rw [g2, row_eq] at a1
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j2 j3
        rw [g1, g2, row_eq] at this; linarith [hr j]
    obtain ⟨j, j1, -, j3, j4⟩ := I.pin C c3 l
    have hH : ρ - 1 / 10 ≤ H := by rw [← h1 j j1]; exact (old j j1 j3 j4).trans (I.fo j j1).2.1
    rcases I.ld with ⟨rfl, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -⟩
    · obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
      have e1 : (y' q).1 = (1 - β) * (x q).1 := by rw [hβ]; unfold partWay; simp only; ring
      have e2 : (y' q).2 = H + (1 - β) * (|(x q).1| / 4) := by rw [hβ]; unfold partWay; simp only; rw [h3]; ring
      have a0 := abs_nonneg (x q).1
      have e3 : |(y' q).1| ≤ |(x q).1| := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]; exact mul_le_of_le_one_left a0 (by linarith)
      have e4 : 0 ≤ (1 - β) * (|(x q).1| / 4) := mul_nonneg (sub_nonneg.2 b1) (by linarith)
      have e6 : (1 - β) * (|(x q).1| / 4) ≤ |(x q).1| / 4 := mul_le_of_le_one_left (by linarith) (by linarith)
      have e5 : (y' q).2 ≤ (x q).2 := by rw [e2, h3]; linarith
      have old' : ∀ j, j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y' j).2 := fun j j1 j3 => by rw [hy j j1]; exact old j j1 j1 j3
      refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 _ j3 => .inl (old' j j1 j3), fun j hj => I.ba j (hB j hj),
        ⟨I.xl.1, e5.trans I.xl.1⟩, fun _ => .inr fun j j1 _ j3 => old' j j1 j3, fun _ => .inl (e3.trans_lt hlt),
        .inl ⟨rfl, .inr (.inr (.inr ⟨hlt, ?_, e3, fun j hj => ?_, fun j j1 j3 => old' j j1 j3⟩))⟩, fun j j1 j2 j3 => by rw [hy j j1]; exact I.lw j j1 j2 j3⟩⟩
      · rw [e1, show (x q).1 * ((1 - β) * (x q).1) = (1 - β) * (x q).1 ^ 2 from by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
      · rw [h1 j hj, e2, h3]; constructor <;> linarith
    · exfalso
      obtain ⟨f1, f2⟩ := hF.2 hlt
      have := (too_low c3 C hq m1 m2 hp).1
      linarith
  · -- a break
    refine .inr ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, fun j hj => I.ba j (hB j hj), ⟨I.xl.1, K.le.trans I.xl.1⟩, fun hx => ?_,
      fun hx => ?_, ?_, fun j j1 j2 j3 => by rw [hy j j1]; exact I.lw j j1 j2 j3⟩⟩
    · have := I.gd j j1 j2 j3
      unfold Dn at this ⊢; rw [hy j j1]; exact this
    · by_cases hc : ∀ j, j ≠ l → j ≠ q → j ∉ P → ρ - 1 / 10 ≤ (y j).2
      · exact .inr fun j j1 j2 j3 => by rw [hy j j1]; exact hc j j1 j2 j3
      · left
        obtain ⟨h, -⟩ := (I.hh hx).resolve_right hc
        push Not at hc
        obtain ⟨j, j1, j2, j3, j4⟩ := hc
        have hd := ((I.gd j j1 j2 j3).resolve_left (not_le.2 j4)).2
        rw [row_eq] at hd
        have : (y' l).2 = (x l).2 := le_antisymm K.le (not_lt.1 fun h' => by linarith [K.dn hx h' j j1, hr j])
        exact ⟨h, by rw [this]; exact h⟩
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, j1, -⟩ := I.pin C c3 l
        have h3 := h3 j j1
        rw [c3] at h3
        push_cast at h3
        exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2]⟩)
    · have out : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin 7 => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
      rcases I.ld with ⟨hq, -⟩ | ⟨hq, m1, m2, ⟨p, hp, hF⟩, -, hyq, hn⟩
      · refine .inl ⟨hq, ?_⟩
        by_cases h0 : (x l).1 = 0
        · exact .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))
        · exact .inl ⟨h0, out h0⟩
      · exact .inr ⟨hq, m1, m2, ⟨p, hp, hF⟩, out fun h => (by have := hF.1; rw [h, mul_zero] at this; exact lt_irrefl _ this), by rw [hy q hq]; exact hyq,
          fun j j1 j2 => (hn j j1 j2).imp_right (dn j1)⟩
  -- a good view
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', t0, t1, t0', t1', b1, b2, b3⟩ := serve C h0 hS hSd hz
    obtain ⟨P', h⟩ := I.good_view C c3 hy hB hg hG t0 t1 t0' t1' b1 b2 b3
    exact .inr ⟨Ξ, P', l, 0, h⟩
  rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl h0 hS with ⟨M, hP⟩ | hG
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG', β, b0, b1, h⟩
  · exact .inl ⟨h0, l, M, hP.mono fun j hj => hj.1⟩
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG p hp) (hG p' hp') (hG' p hp) (hG' p' hp') hne
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · have hx : x l = onWay 0 (x l).2 (signalFor col x 0 (x l).2 f) 0 := by rw [onWay_zero]; exact Prod.ext h0 rfl
    obtain ⟨P', h⟩ := I.good_view C c3 hy hB hf hG le_rfl zero_le_one b0 b1 hx h3 fun h => absurd h zero_ne_one
    exact .inr ⟨_, P', l, 0, h⟩
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-! ### What follows from the account -/

/-- **The account in a good view** under `Ξ`, before the leader has moved: `P'` are the paid followers, all followers that had a wrong call are among them, and a follower that is not paid has an old target, or
rests on its row, or has its right call and a target not below its row.  A follower of the first rank with a target at `Ξ - 5/2` or lower has cost `.0688`. -/
theorem view_lowest {g : Fin 7} {t : ℝ} (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) :
    ∃ P' : Finset (Fin 7), (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V) ∧ l ∉ P' ∧ Ξ + ∑ j ∈ P', wt 7 (palette col).card e j ≤ ρ ∧ (∀ j ∈ P', ¬ Oc e j) ∧ (P'.Nonempty → ∃ j ∈ P', Nx e j) ∧ (∀ j, B j → j ∈ P') ∧
      (∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j ∨ (x l = signalFor col x 0 Ξ j ∧ rowOf col Ξ j ≤ (y j).2)) ∧
      ∀ j, j ≠ l → rr col j = 1 → Ξ - 5 / 2 < (y j).2 ∨ (j ∈ P' ∧ Ξ + 0.0688 + ∑ i ∈ P'.erase j, wt 7 (palette col).card e i ≤ ρ) := by
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg t0 t1 h1
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hG j h
  obtain ⟨v1, v2, v3⟩ := I.level C c3 hG' a1 a2 hlt
  have hdn : ∀ {j}, j ≠ l → Dn col x y V j → Dn col x y Ξ j := fun {j} j1 h' => by rw [v3 j j1 j1 h']; exact h'
  have hp := I.pay
  have old : ∀ j, j ≠ l → j ≠ q → rr col j = 1 → Ξ - 5 / 2 < (y j).2 ∨ (j ∈ P ∧ Ξ + 0.0688 + ∑ i ∈ P.erase j, wt 7 (palette col).card e i ≤ ρ) := fun j j1 j2 j3 =>
    (I.lw j j1 j2 j3).imp (fun h => by linarith) fun h => ⟨h.1, by linarith [h.2]⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact ⟨P, ⟨v1, v2⟩, I.nl, by linarith, I.no, I.nr, fun j hj => (I.ba j hj).resolve_right fun h => h.2.1 rfl, fun j j1 j3 => (I.gd j j1 j1 j3).imp_right fun h => .inl (hdn j1 h),
      fun j j1 j3 => old j j1 j1 j3⟩
  obtain ⟨m1, m2, ⟨p, hp', hF⟩, -, hyq, -⟩ := id H
  rcases pays C hq hg m1 m2 (rk_pos (mem_palette col g)) (rk_le _ _) hp' hF t0 t1 h1 with hc | ⟨-, ht, rfl, hk⟩
  · obtain ⟨-, w2, w3, w4, w5⟩ := I.paid C c3 hq H hc hG' a1 a2 hlt
    refine ⟨insert q P, ⟨v1, v2⟩, fun h => ?_, w2, w3, fun _ => w4, fun j hj => ?_, fun j j1 j3 => .inl (w5 j j1 j1 j3),
      fun j j1 j3 => I.paid_low C c3 hq H hc (w3 q (Finset.mem_insert_self _ _)) hg (rk_pos (mem_palette col g)) (rk_le _ _) t0 t1 h1 j1 j3 ?_⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hq h.symm
      · exact I.nl h
    · rcases I.ba j hj with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h.1]; exact Finset.mem_insert_self _ _
    · by_cases h : g = j
      · exact .inr (by rw [h])
      · exact .inl h
  · have hk : k = rr col g := hk.symm
    refine ⟨P, ⟨v1, v2⟩, I.nl, by linarith, I.no, I.nr, fun j hj => (I.ba j hj).resolve_right fun h => h.2.2 hk, fun j j1 j3 => ?_, fun j j1 j3 => ?_⟩
    · by_cases hj : j = g
      · subst hj
        rw [ht, onWay_one] at h1
        exact .inr (.inr ⟨h1, by rw [row_eq, ← hk]; linarith⟩)
      · exact (I.gd j j1 hj j3).imp_right fun h => .inl (hdn j1 h)
    · by_cases hj : j = g
      · left
        subst hj
        rw [hk, j3] at hyq; push_cast at hyq; linarith
      · exact old j j1 hj j3

/-- The same without the last part. -/
theorem view {g : Fin 7} {t : ℝ} (hg : g ≠ l) (hG : ∀ j, j ≠ l → Gd col x Ξ j) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : x l = onWay 0 Ξ (signalFor col x 0 Ξ g) t) :
    ∃ P' : Finset (Fin 7), (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V) ∧ l ∉ P' ∧ Ξ + ∑ j ∈ P', wt 7 (palette col).card e j ≤ ρ ∧ (∀ j ∈ P', ¬ Oc e j) ∧ (P'.Nonempty → ∃ j ∈ P', Nx e j) ∧ (∀ j, B j → j ∈ P') ∧
      ∀ j, j ≠ l → j ∉ P' → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y Ξ j ∨ (x l = signalFor col x 0 Ξ j ∧ rowOf col Ξ j ≤ (y j).2) := by
  obtain ⟨P', h1, h2, h3, h4, h5, h6, h7, -⟩ := I.view_lowest C c3 hg hG t0 t1 h1
  exact ⟨P', h1, h2, h3, h4, h5, h6, h7⟩

/-- **The account at a call** of `i` under `Ξ`, right or wrong: the prices of the followers that had a wrong call before, but not of `i`, are paid. -/
theorem call_sum {S : Finset (Fin 7)} {k' : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (hs : x l = sig 7 (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j)
    (hS : ∀ j ∈ S, B j) (hiS : i ∉ S) : (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ V) ∧ Ξ + ∑ j ∈ S, wt 7 (palette col).card e j ≤ ρ := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, -⟩ := I.level C c3 hG f3.le f2.le hlt
  have hp := I.pay
  have sub : (∀ j ∈ S, j ∈ P) → Ξ + ∑ j ∈ S, wt 7 (palette col).card e j ≤ ρ := fun h => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => wt 7 (palette col).card e j) (fun j hj => h j hj : S ⊆ P) fun j hj _ => (I.pos C hj).le
    linarith
  refine ⟨⟨v1, v2⟩, ?_⟩
  rcases I.ld with ⟨rfl, -⟩ | ⟨hq, H⟩
  · exact sub fun j hj => (I.ba j (hS j hj)).resolve_right fun h => h.2.1 rfl
  obtain ⟨m1, m2, ⟨p, hp', hF⟩, -⟩ := id H
  rcases pays C hq hi m1 m2 k1 k2 hp' hF zero_le_one le_rfl (by rw [onWay_one]; exact hs) with hc | ⟨-, -, rfl, -⟩
  · obtain ⟨-, w2, -⟩ := I.paid C c3 hq H hc hG f3.le f2.le hlt
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => wt 7 (palette col).card e j) (fun j hj => by
      rcases I.ba j (hS j hj) with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h.1]; exact Finset.mem_insert_self _ _ : S ⊆ insert q P) fun j hj _ => (wt_pos C fun h => by
        rcases Finset.mem_insert.1 hj with h' | h'
        · exact hq (h'.symm.trans h)
        · exact I.nl (h ▸ h')).le
    linarith
  · exact sub fun j hj => (I.ba j (hS j hj)).resolve_right fun h => hiS (h.1 ▸ hj)

end Acc

end state
/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l a : Fin w.1.n} {s t₀ t T : ℕ}

/-- **The wrong calls so far**: `j` had a wrong call after the time `t₀` and before the time `t`. -/
def Had (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t₀ t : ℕ) (j : Fin w.1.n) : Prop := ∃ t' Ξ k, t₀ ≤ t' ∧ t' < t ∧ Wrong r α c l j Ξ k t'

/-- The run has been over, or in the final phase, at a time between `t₀` and `t`. -/
def Ended (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t₀ t : ℕ) : Prop := ∃ u, t₀ ≤ u ∧ u ≤ t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)

/-- **The account holds along every run after an `Entry`**, from the time `t₀` at which the leader rests nearer than `2/5` to the middle on the row (`Dropped`, one of the parts of `SevenOddEnter.Held`), until the run
is over or in the final phase.  Seven robots, three colours, every admitted run. -/
theorem account (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧
      (Ended r α c l t₀ t ∨ ∃ V P q k, Acc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k (Had r α c l t₀ t)) := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have ho : Odd 7 := by decide
  have hn : 5 ≤ 7 := by decide
  obtain ⟨hα, e, he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have fx : ∀ t ≥ s, Fix col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
    ⟨ho, hn, h2, hw.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩
  refine ⟨e, fun t ht => ⟨fx t (hs.trans ht), ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := fx t₀ hs
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    obtain ⟨d1, d2⟩ := D.lead l C.hl
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    have hx1 : tgt r α c t₀ l = plc r α c t₀ l := hx1
    have hx2 : |(plc r α c t₀ l).1| < 2 / 5 := hx2
    have d1 : (plc r α c t₀ l).2 = ρ := d1
    refine ⟨ρ, ∅, l, 0, ⟨by linarith, by simp, by simp, by simp, by simp, fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1, fun j ⟨t', _, _, h1, h3, _⟩ => by omega,
      by rw [hx1, d1]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hx1, d1]; constructor <;> linarith), fun _ => .inl (by rw [hx1]; exact hx2), .inl ⟨rfl, ?_⟩,
      fun j hj _ _ => .inl (by linarith [df j hj])⟩⟩
    by_cases h0 : (plc r α c t₀ l).1 = 0
    · exact .inr (.inr (.inl ⟨h0, by rw [hx1], .inr (by rw [hx1])⟩))
    · exact .inl ⟨h0, by rw [hx1]; exact Out.self h0⟩
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨V, P, q, k, I⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := fx t (hs.trans ht)
    have C' := fx (t + 1) (by omega)
    by_cases hW : ∃ h, WaitAt 7 (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C hW)))⟩
    have fin : LastPhase col (plc r α c t) l → Ended r α c l t₀ (t + 1) := fun h => ⟨t, ht, by omega, .inr h⟩
    have had : ∀ j, Had r α c l t₀ (t + 1) j → Had r α c l t₀ t j ∨ ∃ Ξ k', Wrong r α c l j Ξ k' t := fun j ⟨t', Ξ, k', h1, h3, h4⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
      · exact .inl ⟨t', Ξ, k', h1, h, h4⟩
      · subst h; exact .inr ⟨Ξ, k', h4⟩
    have only : ∀ {j Ξ k'}, tgt r α c (t + 1) j = tgt r α c t j → ¬ Wrong r α c l j Ξ k' t := fun {j Ξ k'} h ⟨_, _, _, _, h3, h4⟩ => by
      rw [h, h3] at h4; exact lt_irrefl _ h4
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      have J := I.move C h3 ⟨C'.ho, C'.hn, C'.h2, C'.tw, C'.hc, C.hy, C'.hl⟩
      rw [h1]
      exact ⟨V, P, q, k, { J with ba := fun j hj => J.ba j ((had j hj).resolve_right fun ⟨_, _, h⟩ => only (congrFun h1 j) h) }⟩
    · rw [h3]
      by_cases hi : i = l
      · subst hi
        exact (I.lead_look C c3 hW h1 h4 hT fun j hj => (had j hj).resolve_right fun ⟨_, _, h⟩ => only (h4 j h.2.1) h).imp_left fin
      · refine (I.foll_look C c3 hW hi h1 h4 hT fun j hj => (had j hj).imp_right fun ⟨Ξ, k', h⟩ => ?_).imp_left fin
        have hj : j = i := by by_contra hne; exact only (h4 j hne) h
        subst hj
        obtain ⟨-, -, ⟨g1, g2, g3⟩, g4, -, g5⟩ := h
        exact ⟨rfl, g5, Ξ, k', g1, g2, g3, g4⟩

section corollaries

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
  (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
include hδ hr h7 c3 hEn hl hs hD ht hE

/-- **Item (1), corrected.**  A wrong call of `i` at the time `t`, under the level `Ξ`: `Ξ` and the least prices of all **other** followers that had a wrong call since `t₀`, **each counted once**, are together at
most the height `ρ` of the row, and `Ξ ≥ ρ - 1/10`. -/
theorem wrong_sum {i : Fin w.1.n} {k : ℕ} (hC : Wrong r α c l i Ξ k t) {S : Finset (Fin w.1.n)} (hS : ∀ j ∈ S, Had r α c l t₀ t j) (hi : i ∉ S) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ + SevenOddWider.paid r α c S t ≤ ρ := by
  obtain ⟨e, H⟩ := account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k₀, I⟩ := hA.resolve_left hE
  have hlS : l ∉ S := fun h => by obtain ⟨_, _, _, -, -, h'⟩ := hS l h; exact h'.2.1 rfl
  rw [SevenOddWider.paid_eq C hlS]
  obtain ⟨hL, il, ⟨k1, k2, -⟩, hx, hy, hlow⟩ := hC
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have hF : Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ _ r hr (show 5 ≤ 7 by decide) h2 α c s hEn.framed t (hs.trans ht)
  have hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image (plc r α c t)) h := fun h => hE ⟨t, ht, le_rfl, .inl (.inr (.inl (I.settled C h)))⟩
  obtain ⟨e', he⟩ := hF.2
  obtain ⟨-, Q, σ, β, z, -, hQ, hz, b0, b1, hT, -⟩ := SevenOddHeld.look_turn hδ hr (show 5 ≤ 7 by decide) h2 (e := e') ⟨hF.1, he⟩ hL
  obtain ⟨Ξ', k', k1', k2', hx', hG, -⟩ := nearer C hW (C.facts il k1 k2 hx).2.2.2.1 il ⟨Q, σ, β, z, hQ, hz, b0, b1, hT⟩ fun h => by rw [h] at hlow; exact lt_irrefl _ hlow
  obtain ⟨-, rfl⟩ := C.dec il il k1 k2 k1' k2' hx hx'
  obtain rfl : Ξ = Ξ' := by
    have := congrArg Prod.snd (hx.symm.trans hx')
    unfold sig at this; simp only at this; linarith
  obtain ⟨⟨v1, -⟩, h⟩ := I.call_sum C c3 il k1 k2 hx hG hS hi
  exact ⟨v1, h⟩

/-- **Items (1), (2) and (3) in a good view** at the time `t`, under the level `Ξ`: all followers are on `Ξ` or on their rows, the leader is on a ray.  There is a set `P` of followers with every follower that had a wrong call
since `t₀`; `Ξ` and their least prices are together at most `ρ`; `P` has at most two elements, none of an outermost column, and, if it is not empty, one next to the middle column; every other follower has a target
at `ρ - 1/10` or higher, so less than `3/50` below `Ξ` if `P` is not empty, or rests on its row, or has its right call.
**And** a follower of the first rank has a target above `Ξ - 5/2`, or it is in `P` and has cost `.0688`. -/
theorem view_sum_low (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) : ∃ P : Finset (Fin w.1.n), l ∉ P ∧ (∀ j, Had r α c l t₀ t j → j ∈ P) ∧
    ρ - 1 / 10 ≤ Ξ ∧ Ξ + SevenOddWider.paid r α c P t ≤ ρ ∧ P.card ≤ 2 ∧ (∀ j ∈ P, |(plc r α c t j).1| ≤ 2) ∧ (P.Nonempty → ∃ j ∈ P, |(plc r α c t j).1| = 1) ∧
      (∀ j ∈ P, |(plc r α c t j).1| = 1 → 0.045 ≤ cost w.1.n (palette w.1.col).card (plc r α c t j).1 (palette w.1.col).card) ∧
      (∀ j, j ≠ l → Ξ - 7 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧
      (∀ j, j ≠ l → j ∉ P → (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∧ (P.Nonempty → Ξ - 3 / 50 < (tgt r α c t j).2)) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j ∨
        (plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ j ∧ rowOf w.1.col Ξ j ≤ (tgt r α c t j).2)) ∧
      ∀ j, j ≠ l → rr w.1.col j = 1 → Ξ - 5 / 2 < (tgt r α c t j).2 ∨ (j ∈ P ∧ Ξ + 0.0688 + SevenOddWider.paid r α c (P.erase j) t ≤ ρ) := by
  obtain ⟨e, H⟩ := account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k₀, I⟩ := hA.resolve_left hE
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := hSr
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  obtain ⟨P', ⟨v1, v2⟩, hl', hp, hn, hx, hb, ho, hw'⟩ := I.view_lowest C c3 hg hG u0 u1 hu
  have ne : ∀ {j}, j ∈ P' → j ≠ l := fun hj h => hl' (h ▸ hj)
  refine ⟨P', hl', hb, v1, by rw [SevenOddWider.paid_eq C hl']; exact hp, few C c3 hl' v1 hp hn hx, fun j hj => ?_, fun h => ?_, fun j hj h => ?_, fun j hj => ⟨by linarith [(I.fo j hj).1], (I.fo j hj).2.1⟩,
    fun j j1 j3 => (ho j j1 j3).imp_left fun h => ⟨h, fun hP => ?_⟩,
    fun j j1 j3 => by rw [SevenOddWider.paid_eq C fun h => hl' (Finset.mem_of_mem_erase h)]; exact hw' j j1 j3⟩
  · have h1 : (e j : ℕ) < 7 := (e j).isLt
    have h3 := not_mid C (ne hj)
    have h4 : ¬ ((e j : ℕ) = 0 ∨ (e j : ℕ) = 6) := hn j hj
    have : (e j : ℕ) = 1 ∨ (e j : ℕ) = 2 ∨ (e j : ℕ) = 4 ∨ (e j : ℕ) = 5 := by omega
    rw [col_seven C (ne hj)]
    rcases this with h | h | h | h <;> rw [h] <;> norm_num
  · obtain ⟨j, hj, h⟩ := hx h
    refine ⟨j, hj, ?_⟩
    rw [col_seven C (ne hj)]
    rcases h with h | h <;> rw [h] <;> norm_num
  · have := wt_near (e := e) c3 (nx_of C (ne hj) h)
    rwa [wt_eq C (ne hj)] at this
  · obtain ⟨g, hg, hn'⟩ := hx hP
    have h1 := Finset.single_le_sum (f := fun j => wt 7 (palette col).card e j) (fun j hj => (wt_pos C (ne hj)).le) hg
    have h2 := wt_near c3 (e := e) hn'
    have hp : Ξ + ∑ j ∈ P', wt 7 (palette col).card e j ≤ ρ := hp
    norm_num at h2
    linarith

/-- **Items (1), (2) and (3) in a good view** (`view_sum_low` without the last part) at the time `t`, under the level `Ξ`: all followers are on `Ξ` or on their rows, the leader is on a ray.  There is a set `P` of followers with every follower that had a wrong call
since `t₀`; `Ξ` and their least prices are together at most `ρ`; `P` has at most two elements, none of an outermost column, and, if it is not empty, one next to the middle column; every other follower has a target
at `ρ - 1/10` or higher, so less than `3/50` below `Ξ` if `P` is not empty, or rests on its row, or has its right call. -/
theorem view_sum (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) : ∃ P : Finset (Fin w.1.n), l ∉ P ∧ (∀ j, Had r α c l t₀ t j → j ∈ P) ∧
    ρ - 1 / 10 ≤ Ξ ∧ Ξ + SevenOddWider.paid r α c P t ≤ ρ ∧ P.card ≤ 2 ∧ (∀ j ∈ P, |(plc r α c t j).1| ≤ 2) ∧ (P.Nonempty → ∃ j ∈ P, |(plc r α c t j).1| = 1) ∧
      (∀ j ∈ P, |(plc r α c t j).1| = 1 → 0.045 ≤ cost w.1.n (palette w.1.col).card (plc r α c t j).1 (palette w.1.col).card) ∧
      (∀ j, j ≠ l → Ξ - 7 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧
      ∀ j, j ≠ l → j ∉ P → (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∧ (P.Nonempty → Ξ - 3 / 50 < (tgt r α c t j).2)) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j ∨
        (plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ j ∧ rowOf w.1.col Ξ j ≤ (tgt r α c t j).2) := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := view_sum_low hδ hr h7 c3 hEn hl hs hD ht hE hSr hG
  exact ⟨P, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Item (4), in part: from a good view with a far target next to the middle the run ends in time.**  At the time `t` the leader rests in a good view under `Ξ`; the follower `a` next to the middle column is not above
its row and has a target more than `3/50` below it; the leader does not have the last rank, or no follower but `a` of the first rank has a target at `Ξ - 5/2` or lower.  Then the state is `SevenOddWider.Wide`, and
the start is over or all robots rest within `time 7 (δ / α)` epochs. -/
theorem soon_view (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l) (h1 : |(plc r α c t a).1| = 1)
    (hx : (plc r α c t a).2 ≤ rowOf w.1.col Ξ a) (hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50)
    (hL : rr w.1.col l = (palette w.1.col).card → ∀ j, j ≠ l → j ≠ a → rr w.1.col j = 1 → Ξ - 5 / 2 < (tgt r α c t j).2) :
    ∃ P, SevenOddWider.Wide r α c Ξ l a P t ∧ ∀ T, r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c ((Ξ + SevenOddWider.paid r α c P t) * α) t T := by
  obtain ⟨P, hl', -, v1, hp, -, h2, -, hw, hlo, ho⟩ := view_sum hδ hr h7 c3 hEn hl hs hD ht hE hSr hG
  have hr1 := rr_one w.1.col a
  have ne : ∀ {j}, j ∈ P → j ≠ l := fun hj h => hl' (h ▸ hj)
  obtain ⟨e, H⟩ := account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, -⟩ := H t ht
  have p0 := SevenOddWider.paid_nonneg C (P := P.erase a) fun h => hl' (Finset.mem_of_mem_erase h)
  have p1 := SevenOddWider.paid_nonneg C hl'
  have haP : a ∈ P := by
    by_contra h
    rw [row_eq] at hy
    rcases ho a ha h with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨-, h⟩
    · linarith
    · rw [h, h', row_eq] at hy; linarith
    · rw [row_eq] at h; linarith
  have hsum : cost w.1.n (palette w.1.col).card (plc r α c t a).1 (palette w.1.col).card + SevenOddWider.paid r α c (P.erase a) t = SevenOddWider.paid r α c P t := Finset.add_sum_erase P (fun j => cost w.1.n (palette w.1.col).card (plc r α c t j).1 (palette w.1.col).card) haP
  have hwa := hw a haP h1
  norm_num at hwa
  have W : SevenOddWider.Wide r α c Ξ l a (P.erase a) t := by
    refine ⟨hSr, by rw [hyl]; exact ⟨rfl, mul_self_nonneg _, le_rfl⟩, ha, fun h => hl' (Finset.mem_of_mem_erase h), by linarith, hx, by linarith, fun j hj => ⟨?_, (hlo j hj).2⟩, fun j j1 j2 j3 => ?_, fun hL' j hj j2 => ?_⟩
    · have := (hlo j hj).1
      rw [c3]; unfold row; push_cast; linarith
    · rcases ho j j1 fun h => j3 (Finset.mem_erase.2 ⟨j2, h⟩) with ⟨h, -⟩ | h
      · exact .inl (by linarith)
      · exact .inr h
    · have hjP := Finset.mem_of_mem_erase hj
      exact ⟨fun h => absurd (h2 j hjP) (by rw [h]; norm_num), fun h => hL hL' j (ne hjP) j2 h⟩
  exact ⟨_, W, fun T hT => W.after hδ hr h7 c3.ge hEn hl (hs.trans ht) hT⟩

end corollaries

end run

/-! ## A run that breaks the first invariant -/

section twice

open SevenOddArrive (shade shade_twice two_shades card_shade C D Z bounds sig_two sig_five rk_mid rk_shade row_shade row_mid rows_eq Ch mid_hts falls lead_goes opened_ex olds
  olds_all st_team abs_neg_pos Runs numbers all)
open SevenOddLoose (plane World Norm Ext vis Fr look_ext chain_ext dest_grid fair_run third_unsound Go)
open SevenOddEntry (odd7 seven seat st hts st_l st_f st_cells st_leads seat_two seat_five far hts_g upd_st near_two level level_hts first first_inj)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act toward_down break_step bottom_ex)
open SevenOver (HomeX)
open SevenCalledEnds (inner_ne)

variable {δ A : ℝ}

/-- **The leader falls on**: two followers are at the height `H`, robot `4` is a little lower, and no follower is `3/4` lower than the leader. -/
theorem sinks {q s v v' H c : ℝ} {k : Fin 7 → ℝ} (s0 : 1 / 100 < s) (s1 : s < 1 / 3) (hv : v ≤ H) (c1 : c < H) (c2 : H - 1 / 2 < c) (v0 : c - 6 ≤ v') (v1 : v' ≤ v) (v2 : q ≤ v - v') (v3 : H - 1 / 2 ≤ v) (q0 : 0 ≤ q)
    (m1 : SevenOddArrive.Mid A (st (-s, v) (hts H c H), st (-s, v') k)) (m2 : SevenOddArrive.Mid A (st (-s, v') (hts H c H), st (-s, v') k)) :
    Ch q A (st (-s, v) (hts H c H), st (-s, v) k) (st (-s, v') (hts H c H), st (-s, v') k) := by
  have aL : |((-s, v) : ℝ × ℝ).1| = s := abs_neg_pos (by linarith)
  have hc := st_cells (L := (-s, v)) (h := hts H c H) (by rw [aL]; linarith)
  have hl := st_leads (L := (-s, v)) (h := hts H c H) (by rw [aL]; linarith)
  have L0 : (st (-s, v) (hts H c H) 3).1 ≠ 0 := by rw [st_l]; show -s ≠ 0; linarith
  obtain ⟨w, w1, w2, w3⟩ : ∃ w, c ≤ w ∧ w ≤ c ∧ ∀ Q, Sight (lower (st (-s, v) (hts H c H) 3).2 (st (-s, v) (hts H c H))) shade 3 Q →
      GridStep 1 7 (palette shade) Q (st (-s, v) (hts H c H) 3).1 (-s, w - v - 2 * ((palette shade).card : ℝ) - 2) := by
    refine ⟨c, le_rfl, le_rfl, fun Q hQ => break_step odd7 hl (by rw [st_l, aL]; linarith) ?_ (fun S hV => ?_) hQ ?_⟩
    · rintro ⟨V, e1, -⟩
      have a1 := e1 0 ((inner_ne odd7 seven hc hl).2 (by decide))
      have a2 := e1 4 ((inner_ne odd7 seven hc hl).2 (by decide))
      have a1 : H = V := a1
      have a2 : c = V := a2
      linarith
    · refine third_unsound (f := 0) (g := 1) (a := 4) (H := H) odd7 seven hc hl L0 (by decide) (by decide) (by decide) (by decide) rfl rfl hv (by show c ≠ H; linarith)
        (by rw [row_mid (.inr rfl)]; show c ≠ _; intro h; linarith) ?_ hV
      unfold signalFor
      rw [st_f (j := 4) (by decide), SevenOddArrive.sig_four, st_l]
      intro h
      have h : -s = C _ := congrArg Prod.fst h
      rw [rk_mid (.inr rfl)] at h
      linarith [bounds.1.1]
    · obtain ⟨j, hj, hjf, hB⟩ := bottom_ex odd7 seven hc hl (f := 4) (by decide) hQ
      have hjf : (st (-s, v) (hts H c H) j).2 ≤ c := hjf
      have e4 : (st (-s, v) (hts H c H) j).2 = c := le_antisymm hjf (by
        rw [st_f hj]; exact all (P := fun _ t => c ≤ t) c1.le le_rfl (fun _ _ _ _ => c1.le) j hj)
      rw [e4] at hB
      refine ⟨_, hB, ?_⟩
      unfold BreakAt
      rw [offs_mid, st_l, aL, card_shade]
      push_cast
      exact .inr ⟨by linarith, .inr ⟨by show ¬ (2 * (3 : ℝ) + 2 ≤ c - v); linarith, .inr ⟨fun h => by have h := h.2; change c - v + 3 / 4 < 0 at h; linarith, rfl⟩⟩⟩
  refine lead_goes (d := (-s, w - v - 2 * ((palette shade).card : ℝ) - 2)) w3 ?_ m1 m2
  have := toward_down (q := q) (p := (-s, v)) (D := w - v - 2 * ((palette shade).card : ℝ) - 2) (w := v' - v) (by rw [card_shade]; push_cast; linarith)
    (by rw [card_shade]; push_cast; linarith) (by linarith) q0 (by linarith)
  rwa [show ((-s, v).1, (-s, v).2 + (v' - v)) = (-s, v') from Prod.ext rfl (by simp)] at this

/-- **One wrong call of robot `2` for the rank `3`** in a stretch of an event run; all followers are at the height `Ξ` of the level. -/
theorem call_two {r : Runs δ} {N : ℕ} {Ξ t c g : ℝ} (h0 : 0 < δ) (hG : SevenOddLoose.Good r)
    (hN : Norm shade (r.state N) (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ)) (st (-C 3, Ξ - D 3) (hts Ξ c g))) (t1 : Ξ - 7 / 2 ≤ t) (t2 : δ ≤ Ξ - t)
    (m1 : SevenOddArrive.Mid A (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ), st (-C 3, Ξ - D 3) (hts Ξ c g))) (m2 : SevenOddArrive.Mid A (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ), st (-C 3, Ξ - D 3) (hts t c g))) :
    ∃ (r' : Runs δ) (N' : ℕ), SevenOddLoose.Good r' ∧ Ext (SevenOddArrive.Mid A) r r' N N' ∧ Norm shade (r'.state N') (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ)) (st (-C 3, Ξ - D 3) (hts t c g)) ∧
      ∃ k, N ≤ k ∧ k < N' ∧ r'.Looks k 2 ∧ vis (r'.state k) = (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ), st (-C 3, Ξ - D 3) (hts Ξ c g)) ∧
        vis (r'.state (k + 1)) = (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ), st (-C 3, Ξ - D 3) (hts t c g)) := by
  have b3 := bounds.2.1
  have aL : |((-C 3, Ξ - D 3) : ℝ × ℝ).1| = C 3 := abs_neg_pos (by linarith)
  have hL : |((-C 3, Ξ - D 3) : ℝ × ℝ).1| ≤ 1 / 2 := by rw [aL]; linarith
  have hc := st_cells (h := hts Ξ Ξ Ξ) hL
  obtain ⟨Q, hQ⟩ := sight_ex (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ)) shade 2 (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ) 2).2
  have hs := obeys_any (σ := 1) (k := 3) (Ξ := Ξ) odd7 seven hc (st_leads hL) (f := 2) (by decide) ⟨by norm_num, by rw [card_shade]⟩ (sig_two Ξ 3).symm
    (by rw [(rows_eq Ξ).2]; exact ⟨by show _ < Ξ; linarith, le_rfl⟩)
    (fun j hj _ => .inr ⟨by rw [st_f hj]; exact all (P := fun _ t => t = Ξ) rfl rfl (fun _ _ _ _ => rfl) j hj, by
      rw [st_f hj, st_f (by decide)]; show ¬ |seat j| < |seat 2|; rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
    ⟨4, by decide, by decide, by rw [rk_mid (.inr rfl)]; norm_num⟩ hQ
  have hd := dest_grid odd7 seven two_shades shade_twice hc hQ hs
  have e1 : row Ξ 3 - (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ) 2).2 + (st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ) 2).2 = Ξ - 7 / 2 := by rw [(rows_eq Ξ).2]; ring
  simp only at hd
  rw [e1] at hd
  obtain ⟨r', N', g', E', m', k, k1, k2, kL, kv, kv', -⟩ := look_ext (O := SevenOddArrive.Mid A) (i := 2) (z := (seat 2, t)) (d := (seat 2, Ξ - 7 / 2)) (β := (Ξ - t) / (7 / 2)) odd7 hG hN rfl hd
    (by apply div_nonneg <;> linarith) ((div_le_one (by norm_num)).2 (by linarith))
    (by show _ = partWay (seat 2, Ξ) _ _; unfold partWay; exact Prod.ext (by simp) (by simp only; ring))
    (.inr (by show _ ≤ Six.Service.sqDist (seat 2, Ξ) _; unfold Six.Service.sqDist; simp only; nlinarith))
    (upd_st (h' := hts t c g) (by decide) rfl fun j j1 j2 => by
      by_cases j4 : j = 4
      · subst j4; rfl
      · rw [hts_g j j1 j2 j4, hts_g j j1 j2 j4]) m1 m2
  exact ⟨r', N', g', E', m', k, k1, k2, kL, kv, kv'⟩

/-- **The state before the second call is not over**: robot `5` is on its way with an old target. -/
theorem open_two {r : Runs δ} {t : ℕ} (ex : plc r 1 0 t = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))))
    (ey : tgt r 1 0 t = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) : ¬ Over r 1 0 t := by
  have b3 := bounds.2.1
  have b4 := bounds.2.2.1
  have d3 := bounds.2.2.2.2.1
  have ex : shape 7 1 0 (r.posAt t) = _ := ex
  have ey : shape 7 1 0 (aimAt r t) = _ := ey
  have aL : |((-C 3, -(1 / 100) - D 3) : ℝ × ℝ).1| = C 3 := abs_neg_pos (by linarith)
  have hL : |((-C 3, -(1 / 100) - D 3) : ℝ × ℝ).1| ≤ 1 / 2 := by rw [aL]; linarith
  have F : Fix shade (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100)))) (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) (Equiv.refl _) 3 :=
    ⟨odd7, seven, two_shades, shade_twice, st_cells hL, st_cells hL, st_leads hL⟩
  have fo : ∀ {j}, j ≠ 3 → Foll 7 (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))) j).1 := fun hj => SevenSideEnds.foll_of (F.inn hj)
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, -, Ξ, hS | hF⟩, -⟩ := hc
    · have hS : Serve shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hS
      rw [ex, ey] at hS
      obtain ⟨g1, g2⟩ := hS.foll 5 (fo (by decide))
      rcases g2 with ⟨h3, -⟩ | h3
      · have h3 : (-(1 / 10) : ℝ) = -(1 / 100) := congrArg Prod.snd h3
        norm_num at h3
      · obtain ⟨-, -, -, b, l, hl, -, h1, -⟩ := h3
        obtain ⟨rfl, rfl⟩ := F.ld hl
        have h1 := congrArg Prod.fst h1
        unfold signalFor at h1
        rw [st_f (j := 5) (by decide), show rk (palette shade) (shade 5) = 1 from by rw [rk_shade]; rfl, sig_five] at h1
        have h1 : -C 3 = C 4 := h1
        linarith
    · have hF : Finish shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hF
      rw [ex, ey] at hF
      have g0 := abs_le.1 (hF.foll 0 (fo (by decide))).2.1
      have g2 := abs_le.1 (hF.foll 2 (fo (by decide))).2.1
      unfold gap at g0 g2
      rw [row_shade, st_f (by decide)] at g0
      rw [row_mid (.inl rfl), st_f (by decide)] at g2
      have g0 : -(1 / 4) ≤ -(1 / 100) - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ∧ -(1 / 100) - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ≤ 1 / 4 := g0
      have g2 : -(1 / 4) ≤ -(1 / 100) - (Ξ - 5 / 2) ∧ -(1 / 100) - (Ξ - 5 / 2) ≤ 1 / 4 := g2
      push_cast at g0
      linarith [g0.1, g0.2, g2.1, g2.2]
  · have hs : Settled (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hs
    rw [ex, ey] at hs
    have h1 := (hs 0 3 F.hl).1.2
    rw [offs_mid, st_l] at h1
    have h1 : |-C 3| = 2 / 5 := h1
    rw [abs_neg_pos (by linarith)] at h1
    linarith
  · have hm : Homing (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hm
    rw [ex, ey] at hm
    obtain ⟨H, hH, -⟩ := hm
    obtain ⟨h1, h2, -⟩ := (SevenSpan.home_iff (SevenSpan.image_iff _)).1 hH
    have a1 : -(1 / 100) - 0 = H := h1 0 (F.inn (by decide))
    have a2 := (h2 0 3 F.hl).2
    rw [offs_mid, st_l] at a2
    have a2 : -(1 / 100) - D 3 - 0 = H + |-C 3| / 4 := a2
    rw [abs_neg_pos (by linarith)] at a2
    linarith

/-- The least price of a call of robot `2`. -/
theorem price_two : 0.045 ≤ cost 7 (palette shade).card (-1) 3 := by
  have hd := bounds.2.2.2.2.2.2.1
  unfold cost
  rw [card_shade]
  have e3 : ang 7 3 0 (-1) 3 = ((3 : ℕ) : ℝ) * SevenOddArrive.tau := by unfold ang SevenOddArrive.tau; push_cast; norm_num
  rw [e3, show ((3 : ℕ) : ℝ) * SevenOddArrive.tau - Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) * SevenOddArrive.tau from by unfold SevenOddArrive.tau; push_cast; ring]
  unfold D at hd
  linarith

/-- Every state of the run is of this form. -/
theorem form_mid {v v' a c g ka kc : ℝ} (v1 : -(1 / 2) ≤ v) (v2 : v ≤ 0) (k1 : kc < 0) (a1 : -(1 / 2) ≤ a) (c1 : -(1 / 2) ≤ c) (_ : -(1 / 2) ≤ g) (g2 : -(1 / 10) < g) :
    SevenOddArrive.Mid 0 (st (-C 3, v) (hts a c g), st (-C 3, v') (hts ka kc (-(1 / 10)))) := by
  have b3 := bounds.2.1
  exact mid_hts (by show |-C 3| < _; rw [abs_neg_pos (by linarith)]; linarith) ⟨v1, v2⟩ k1 (by norm_num) (by linarith) (.inl (by linarith)) (.inl (by linarith)) (.inr g2)

/-- The leader goes down to the wrong signal point of robot `2` under `0`. -/
theorem chain_one (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) : Ch δ 0 (st (-C 3, 0) (hts 0 0 0), st (-C 3, 0) (hts 0 Z (-(1 / 10)))) (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts 0 Z (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hZ : Z = D 2 - D 3 := rfl
  have b3 := bounds.2.1
  have aL : ∀ v : ℝ, |((-C 3, v) : ℝ × ℝ).1| < 2 / 5 := fun v => by show |-C 3| < _; rw [abs_neg_pos (by linarith)]; linarith
  have hi : ∀ {t : ℝ} {p : Prop}, -(1 / 2) ≤ t → -1 ≤ t ∨ p := fun h => .inl (by linarith)
  have hZ0 : Z < 0 := by linarith
  refine lead_goes (d := (-C 3, 0 - 2 * ((palette shade).card : ℝ) - 2)) (fun Q hQ => ?_) ?_
    (form_mid (by norm_num) le_rfl hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact SevenLossRun.goes_down (f := 0) (g := 1) odd7 seven (st_cells (by linarith [aL 0])) (st_leads (by linarith [aL 0])) (by rw [st_l]; exact aL 0)
      (by rw [st_l]; show -C 3 ≠ 0; linarith) (by decide) (by decide) (by decide)
      (fun j hj => by rw [st_f hj, st_l]; exact all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj) hQ
  · have := toward_down (q := δ) (p := (-C 3, (0 : ℝ))) (D := 0 - 2 * ((palette shade).card : ℝ) - 2) (w := 0 - D 3) (by rw [card_shade]; norm_num)
      (by rw [card_shade]; push_cast; linarith) (by linarith) h0.le (by linarith)
    rwa [show ((-C 3, (0 : ℝ)).1, (-C 3, (0 : ℝ)).2 + (0 - D 3)) = (-C 3, 0 - D 3) from Prod.ext rfl (by simp)] at this


/-- After the first wrong call: robot `4` comes to `-1/100`, the leader falls on, the others come to `-1/100`. -/
theorem chain_two (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) : Ch δ 0 (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts (-(1 / 100)) Z (-(1 / 10))))
      (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))), st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hZ : Z = D 2 - D 3 := rfl
  have b3 := bounds.2.1
  have aL : ∀ v : ℝ, |((-C 3, v) : ℝ × ℝ).1| < 2 / 5 := fun v => by show |-C 3| < _; rw [abs_neg_pos (by linarith)]; linarith
  have hi : ∀ {t : ℝ} {p : Prop}, -(1 / 2) ≤ t → -1 ≤ t ∨ p := fun h => .inl (by linarith)
  have hZ0 : Z < 0 := by linarith
  have s1 : Ch δ 0 (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts (-(1 / 100)) Z (-(1 / 10))))
      (st (-C 3, 0 - D 3) (hts 0 (-(1 / 100)) 0), st (-C 3, 0 - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) :=
    falls (by norm_num) le_rfl (by linarith) (by norm_num) (by norm_num) le_rfl (aL _) ⟨by simp only; linarith, by simp only; linarith⟩ hZ0 (by norm_num) (by norm_num) (hi (by norm_num)) (hi (by norm_num)) (hi (by norm_num))
  have s2 := sinks (A := 0) (q := δ) (s := C 3) (v := 0 - D 3) (v' := -(1 / 100) - D 3) (H := 0) (c := -(1 / 100)) (k := hts (-(1 / 100)) Z (-(1 / 10))) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) h0.le
    (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have s3 : Ch δ 0 (st (-C 3, -(1 / 100) - D 3) (hts 0 (-(1 / 100)) 0), st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10))))
      (st (-C 3, -(1 / 100) - D 3) (hts 0 (-(1 / 100)) (-(1 / 100))), st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) :=
    falls (by norm_num) le_rfl (by linarith) le_rfl (by norm_num) (by norm_num) (aL _) ⟨by simp only; linarith, by simp only; linarith⟩ hZ0 (by norm_num) (by norm_num) (hi (by norm_num)) (hi (by norm_num)) (hi (by norm_num))
  refine (s1.trans (s2.trans s3)).tail ⟨?_, form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have := Act.move (col := shade) (q := δ) (st (-C 3, -(1 / 100) - D 3) (hts 0 (-(1 / 100)) (-(1 / 100)))) (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) 2 1 zero_le_one le_rfl
  rwa [show partWay (st (-C 3, -(1 / 100) - D 3) (hts 0 (-(1 / 100)) (-(1 / 100))) 2) (st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10))) 2) 1 = (seat 2, -(1 / 100)) from by
      show partWay (seat 2, (0 : ℝ)) (seat 2, -(1 / 100)) 1 = _; unfold partWay; exact Prod.ext (by simp) (by simp),
    upd_st (i := 2) (t := -(1 / 100)) (h' := hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))) (by decide) rfl fun j j1 j2 => by
      by_cases j4 : j = 4
      · subst j4; rfl
      · rw [hts_g j j1 j2 j4]; exact (hts_g j j1 j2 j4).symm] at this


/-- The shared shape of the two wrong calls. -/
theorem wrong_two {r : Runs δ} {k : ℕ} {Ξ t c g : ℝ} (hL : r.Looks k (2 : Fin 7)) (p : plc r 1 0 k = st (-C 3, Ξ - D 3) (hts Ξ Ξ Ξ)) (p' : tgt r 1 0 k = st (-C 3, Ξ - D 3) (hts Ξ c g))
    (p'' : tgt r 1 0 (k + 1) = st (-C 3, Ξ - D 3) (hts t c g)) (ht : t < Ξ) : Wrong r 1 0 (3 : Fin 7) (2 : Fin 7) Ξ 3 k := by
  have ne : (3 : ℕ) ≠ rk (palette shade) (shade 2) := by rw [rk_mid (.inl rfl)]; norm_num
  have c3 : 3 ≤ (palette shade).card := card_shade.ge
  have e1 : plc r 1 0 k (3 : Fin 7) = (-C 3, Ξ - D 3) := congrFun p 3
  have e2 : plc r 1 0 k (2 : Fin 7) = (seat 2, Ξ) := congrFun p 2
  have e3 : tgt r 1 0 k (2 : Fin 7) = (seat 2, Ξ) := congrFun p' 2
  have e4 : tgt r 1 0 (k + 1) (2 : Fin 7) = (seat 2, t) := congrFun p'' 2
  refine ⟨hL, (by decide : (2 : Fin 7) ≠ 3), ⟨by norm_num, c3, ne⟩, ?_, e3.trans e2.symm, ?_⟩
  · rw [e1, e2]; exact (sig_two Ξ 3).symm
  · rw [e4, e2]; exact ht

/-- **The invariant of the wrong calls, as it is worded, is REFUTED: a follower can get the same wrong call twice.**  Seven robots, three colours, spacing `1`, `δ ≤ 1/100`.  There is an admitted run from idle robots
with an `Entry` at the time `s`, all robots at the height `0` then, and two wrong calls of robot `2` at the times `t₁ < t₂` after it, under the level `0` and under the level `-1/100`; the run is not over at `t₂`.
The level sinks only by `1/100` between them, less than the price of the first call: `-1/100` and this price are together more than `0`. -/
theorem called_twice (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t₂, s ≤ t₁ ∧ t₁ < t₂ ∧ Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ (palette shade).card = 3 ∧
      Wrong r 1 0 (3 : Fin 7) (2 : Fin 7) 0 3 t₁ ∧ Wrong r 1 0 (3 : Fin 7) (2 : Fin 7) (-(1 / 100)) 3 t₂ ∧ ¬ Over r 1 0 t₂ ∧
      0 < -(1 / 100) + cost 7 (palette shade).card (plc r 1 0 t₁ (2 : Fin 7)).1 3 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hZ : Z = D 2 - D 3 := rfl
  have b3 := bounds.2.1
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  have hZ0 : Z < 0 := by linarith
  have el := level_hts (-C 3)
  have eo := olds_all
  rw [el, eo] at m₁
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_shades h0 (chain_one h0 h1) (form_mid (by norm_num) le_rfl hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  have d3 : SevenOddArrive.Mid 0 (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts (-(1 / 100)) Z (-(1 / 10)))) :=
    form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r₃, N₆, g₃, E₃, m₃, k, k1, k2, kL, kv, kv'⟩ := call_two (A := 0) (Ξ := 0) (t := -(1 / 100)) h0 g₂ m₂ (by norm_num) (by linarith) d2 d3
  have i₅ : N₂ ≤ N₅ := iN.trans E₂.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ i₅]; exact F₂
  obtain ⟨r₄, N₇, g₄, E₄, m₄, d4⟩ := chain_ext odd7 two_shades h0 (chain_two h0 h1) d3 g₃ (i₅.trans E₃.le) F₃ m₃
  obtain ⟨r₅, N₈, g₅, E₅, m₅, k', k1', k2', kL', kv₂, kv₂'⟩ := call_two (A := 0) (Ξ := -(1 / 100)) (t := -(1 / 100) - 7 / 2) h0 g₄ m₄ (by norm_num) (by linarith) d4
    (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₅ N₈
  have j4 := E₂.le
  have j5 := E₃.le
  have j6 := E₄.le
  have j7 := E₅.le
  have s4 : ∀ t ≤ N₇, r.state t = r₄.state t := fun t h => (sr t (h.trans j7)).trans (E₅.old t h)
  have s3 : ∀ t ≤ N₆, r.state t = r₃.state t := fun t h => (s4 t (h.trans j6)).trans (E₄.old t h)
  have s2 : ∀ t ≤ N₅, r.state t = r₂.state t := fun t h => (s3 t (h.trans j5)).trans (E₃.old t h)
  have s1 : ∀ t ≤ N₄, r.state t = r₁.state t := fun t h => (s2 t (h.trans j4)).trans (E₂.old t h)
  obtain ⟨s, sN, hE, hρ, -⟩ := (O₁.congr s1).entry h0 hr
  have v1 := (congrArg vis (s3 k k2.le)).trans kv
  have v1' := (congrArg vis (s3 (k + 1) k2)).trans kv'
  have v2 := (congrArg vis (sr k' k2'.le)).trans kv₂
  have v2' := (congrArg vis (sr (k' + 1) k2')).trans kv₂'
  have p1 : plc r 1 0 k = st (-C 3, 0 - D 3) (hts 0 0 0) := congrArg Prod.fst v1
  have p1' : tgt r 1 0 k = st (-C 3, 0 - D 3) (hts 0 Z (-(1 / 10))) := congrArg Prod.snd v1
  have p1'' : tgt r 1 0 (k + 1) = st (-C 3, 0 - D 3) (hts (-(1 / 100)) Z (-(1 / 10))) := congrArg Prod.snd v1'
  have p2 : plc r 1 0 k' = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))) := congrArg Prod.fst v2
  have p2' : tgt r 1 0 k' = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10))) := congrArg Prod.snd v2
  have p2'' : tgt r 1 0 (k' + 1) = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100) - 7 / 2) Z (-(1 / 10))) := congrArg Prod.snd v2'
  have L1 : r.Looks k (2 : Fin 7) := ⟨(ev k (by omega)).trans ((E₅.evs k (by omega)).trans ((E₄.evs k k2).trans kL.1)), by rw [s3 k k2.le]; exact kL.2⟩
  have L2 : r.Looks k' (2 : Fin 7) := ⟨(ev k' k2').trans kL'.1, by rw [sr k' k2'.le]; exact kL'.2⟩
  have hp : plc r 1 0 k (2 : Fin 7) = (seat 2, 0) := congrFun p1 2
  refine ⟨r, hr, s, k, k', by omega, by omega, hE, hρ, card_shade, wrong_two L1 p1 p1' p1'' (by norm_num), wrong_two L2 p2 p2' p2'' (by norm_num), open_two p2 p2', ?_⟩
  rw [hp, seat_two]
  linarith [price_two]

end twice

end SevenOddWrongCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
