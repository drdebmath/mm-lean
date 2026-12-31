module

public import MobilityMatters.Survey.Separation.Async.SevenOddPastPhase

/-!
# Seventh revision, seven robots, three colours: from the first last phase to the end, but for two named states

Hub task 7576, after task 7569 (`SevenOddPastPhase.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenOddWrongCalls.account` follows a run after an `Entry` until it is over or in `LastPhase` (the leader on the middle column, all followers but at most one, `i`, in a pattern of last signals).  Task 7576 asks what comes then.

**Results.**  Seven robots, three colours, a leader of any rank.

* **The second case of task 7569 does not occur** (`last_rows`).  Task 7569 left open by hand that at the first `LastPhase` three unpaid followers of one rank could stand near the row while the paid ones are on their way far above their rows.
  At the first `LastPhase` no call is pending, the pattern is that of the level `V` of the account, and every unpaid follower of the pattern **rests on its row** for `V`.
* **From there to the end** (`after_last`): within `SevenOddRank.time 7 (δ / α)` epochs the run is over or all robots rest, **or the state at this time is one of two** (`LeftLast`).
  (1) All followers but `i` rest on their rows, and `i` is still above its row, with a target more than `1/10` below `V`.  Then `V ≤ ρ - .0319`, `i` is not in an outermost column, and it is next to the middle column and at most on its row for `ρ`,
  or two columns out with `V ≤ ρ - .0769`.
  (2) The target of `i` is below `V` and at least `ρ - 1/10`, so less than `.0232` below `V`; `V ≤ ρ - .0769`; `i` is not in an outermost column; and exactly two other followers `a` and `b`, also outside the outermost columns, have targets below
  their rows, by no more than the target of `i` is below `V`; the other three followers rest on their rows.
* **All followers on their rows and the leader at `(0, V)`, with any target** (`rest_mid`), is a state of the final phase, so such a run ends.
* **A follower that was never called may be counted as paid** (`sk_pay`).  `SevenOddSink.Sk` allows a paid follower to be above its row.  So one follower above its row does no harm as long as its price fits below `.0681` together with the others.

So item (1) of the task is proved **in part**: it is not proved that a run ends from `LeftLast`, and no run is given that does not.

## Why

*A called follower that is above its row* (`Sid`).  The leader can signal a follower only if all followers nearer to the middle are on their rows (`SevenOddWrongCalls.nearer`).  So such a follower two or three columns out has both followers next to
the middle at or below their rows, and at most one of these can be missing in a pattern.  If it is next to the middle itself, the leader stays on its side until it has come to its row: it is too deep for a homecoming, a break goes outwards, and in a
good view the leader is on the ray of this very follower and does not go home from there (`ray_keeps`; `SevenOddHeld.Sd` does not say this).  Hence it is not on the middle column.  So, if no unpaid follower rested on its row, all five followers of the
pattern would be near the row and have one rank; but three colours, each used twice, leave no five followers of one colour (`two_in`).

*The leader at home is at the level* (`Md`).  It leaves the level on the middle column only by a break downwards, and then no follower is on a row.

*The ends.*  A target below its row gives the state `SevenOddSink.Sk` with `SevenOddMates.Km` (`sk_last`), with the margin that the prices of the paid followers leave.  Five followers at rest on their rows give the state `SevenOddHeld.In` (`in_last`).

## Status

| statement | status | hypotheses |
|---|---|---|
| `ray_keeps` | PROVED | `Fix` (odd `n ≥ 5`, two colours, each used twice), the leader off the middle column, no complete break, its view sound, all followers good for `Ξ`, the leader on the ray of `a` under `Ξ`, `a` not on its row |
| `call_out` | PROVED | `Acc`, `Fix`, three colours, a call that is obeyed |
| `Sid.move`, `Sid.foll`, `Sid.lead` | PROVED | `Sid`, `Acc`, `Fix` (any `n` for `Sid.move`; the *Look* lemmas use `WaitAt 7`); for a *Look* also three colours and no complete break; `Sid.foll` or `LastPhase` |
| `Md.move`, `lead_mid`, `look_md` | PROVED | `Md`, `Acc`, `Fix` (any `n` for `Md.move`); for a *Look* also three colours and no complete break; or `LastPhase` |
| `two_in` | PROVED | `Fix`, `n = 7`, three colours |
| `last_rows` | PROVED | `Acc`, `Sid`, `Fix`, three colours, the leader on the middle column, a pattern of all followers but `i` |
| `sk_last` | PROVED | `Acc` with no pending call, `Fix`, three colours, the leader at `(0, V)`, its target not below `V - 1/3`, `a` not above its row and with a target below its row for `u`, `ρ - 1/10 ≤ u ≤ V`, every other unpaid follower not below `u` or at rest on its row |
| `in_last` | PROVED | the same for the leader; all followers but `i` at rest on their rows; `i` too or with a target at least `V - 1/10`; the leader rests or some follower has such a target |
| `rest_mid` | PROVED | `Fix`, three colours or more (since task 7614); every `n` (since task 7596); all followers at rest on their rows for `V`, the leader at `(0, V)`, its target on a ray to a right signal point or at the height `V` |
| `lead_why` | PROVED | `Acc` with no pending call, `Fix`, the leader at `(0, V)`, a target on the middle column is `(0, V)` |
| `wt_up`, `wt_out` | PROVED | three colours, `n = 7`; for `wt_out` an outermost column |
| `one_of` | PROVED | `Fix`, `n = 7`, a follower (its column is at distance at least `1` from the middle) |
| `row_mono` | PROVED | `V ≤ ρ`, any `n` (the row for `V` is not above the row for `ρ`) |
| `fix_one` | PROVED | two `Fix` of one state, `n = 7` (the order of the robots is the same) |
| `inner_two` | PROVED | `Fix`, a follower outside the outermost columns |
| `sk_pay` | PROVED | `Acc` with no pending call, `Fix`, three colours, the leader at `(0, V)`, its target not below `V - 1/3`, `a` paid, not above its row and with a target below it, every follower outside `P'` but `a` at rest on its row, the price of `P'` at most `η ≤ .0681`, `FewPaid` and `InnPaid` for `η` and `P'`, no target below its row in `P'` in an outermost column |
| `pay_two` | PROVED | `Acc`, `Fix`, three colours, two paid followers, one of them next to the middle column |
| `account_more` | PROVED | `0 < δ`, an admitted run, `n = 7`, three colours, an `Entry` at `s ≤ t₀`, `l` leads at `s`, `Dropped` at `t₀` |
| `after_last` | PROVED | the same; `t` is the first time since `t₀` with the run over or in `LastPhase`, and it is in `LastPhase` |
| item (1): the end from the states `LeftLast`, or a run that does not end | OPEN | |
| item (2): `SevenOddPastPhase.far_view` for a follower above its row | OPEN | |
| item (3): arrival from every `Entry`; `SevenOddDrain.LooseDrain` for `n = 7`, three colours | OPEN | |

## Limits

* That runs reach the states `LeftLast` is neither proved nor excluded.
* The height `v` at which all ends is between `ρ - 1/10` and `ρ + .07`; it is above `ρ` only if `sk_pay` is used.
* What is not covered in `LeftLast`: `i` above its row can get a last signal **upwards** while the leader is on the middle column, and then `SevenOddHeld.Base` (targets not above places), so also `SevenOddHeld.Ex`, does not hold.
  In state (2) the prices of `i` and of one of `a`, `b` are together above the bound for `sk_pay` or fail `InnPaid`.
* `after_last` speaks about the **first** `LastPhase`; `SevenOddLastPhase.last_left` shows that this phase can be left.  "All robots rest" is said of one moment.
* Search before the proof (evidence only): own copy of the C++ rules of task 7569, long double with tolerance `1e-11`, about 14 CPU-minutes, about 38 million short random schedules, many of them restarts, from states after an `Entry`, only for
  colourings with three followers of one colour.  Two called followers of higher ranks were never both still near the row.  The schedules were made for the second case only and are not exhaustive; the first 19 million left out most levels at
  which the leader is on a ray.  No new search was run for `rest_mid`, `sk_pay` and the narrower `LeftLast`.
* Two colours, other `n` (but for `ray_keeps`, `rest_mid`, `row_mono` and the `move` lemmas of `Sid` and `Md`, which are for any `n`) and even teams are not treated.  Import closure: 157 modules of this library with this file.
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

namespace SevenOddAfterLast

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff same_col col_at mix_abs on_col sig_facts sig_dec sig_up own_mid)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd sound_step)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Brk Sd Dn rad lead_see event)
open SevenOddShort (goal)
open SevenOddEnter (Entry Soon)
open SevenOddMates (Oc)
open SevenOddWrongCalls (Acc Nx Ended Had LastPhase Fl same_side too_low nearer)
open SevenRowRest (Dropped)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a : Fin n} {z : ℝ × ℝ} {ρ Ξ t : ℝ}

/-- **A leader on the ray of a follower that is not served yet does not go home.** -/
theorem ray_keeps (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hS : Snd col x l) (hT : Turn col x l ρ z)
    (hg : ∀ j, j ≠ l → Gd col x Ξ j) (ha : a ≠ l) (t0 : 0 < t) (t1 : t ≤ 1) (hx : x l = onWay 0 Ξ (signalFor col x 0 Ξ a) t) (hr : (x a).2 ≠ rowOf col Ξ a) :
    Out (x l) z (fun _ : Fin n => False) x := by
  obtain ⟨ho, hn, h2, htw, hc, -, hl⟩ := id C
  obtain ⟨Q, σ, β, u, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (inn hj b hb)
  obtain ⟨c1, c2, -, c4, -⟩ := C.facts (p := signalFor col x 0 Ξ a) (Ξ := Ξ) ha (rk_pos (mem_palette col a)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 Ξ a).1 := by rw [hx]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + t * ((signalFor col x 0 Ξ a).2 - Ξ) := by rw [hx]; rfl
  have hlow : (x l).2 < Ξ := by rw [e2]; nlinarith
  have self : z = x l → Out (x l) z (fun _ : Fin n => False) x := fun h => by rw [h]; exact Out.self h0
  have stay : u = ((x l).1, 0) → z = x l := fun ht => by rw [hz, ht]; exact SevenSpan.way_self (x l) β
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨h1, h3, -⟩ := (SevenSpan.home_iff hA).1 hH
    have := h3 0 l hl
    rw [offs_mid] at this
    obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks h2 htw l
    have hh : ∀ j, j ≠ l → Gd col x (H + (x l).2) j := fun j hj => .inl (by have := h1 j (inn hj); linarith)
    have := SevenOddHeld.gd_two (hg p hp) (hg p' hp') (hh p hp) (hh p' hp') hne
    have a0 := abs_nonneg (x l).1
    linarith [(h3 0 l hl).2, offs_mid (x l).1]
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  have hSs : ∃ c ∈ palette col, Sound n (palette col) (insert (((x l).1, 0), c) Q) := by
    obtain ⟨c, hcK, h⟩ := hS
    exact ⟨c, hcK, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ h⟩
  rcases hs with ⟨⟨c, hcK, hSo⟩, hT⟩ | ⟨h, -⟩
  swap
  · exact absurd hSs h
  have hO : ¬ Outside 0 (x l).1 := (hSo.1 0 hb0 _ (Finset.mem_insert_self _ _) hl.2).2
  have up : ∀ (Ξ : ℝ) j, signalFor col x 0 (Ξ + (x l).2) j =
      ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1, (sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).2 + (x l).2) :=
    fun Ξ j => sig_up _ _ _ _ _
  have hgood : ∃ Ξ, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q :=
    ⟨Ξ - (x l).2, .inr fun q hq _ => by
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact SevenSpanMid.of_gd (hg j hj)⟩
  rcases sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ', hP, ht⟩ | ⟨Ξ', hSv, ht⟩
  · exact self (stay ht)
  · exact absurd ((SevenSpanMid.pat_good ho hn h2 htw hc hl (SevenSpanMid.pat_of ho (F := fun j => j ≠ l) (v := (x l).2) (fun j hj => hQ.mem hj) (fun j hj => (inn hj).foll) hP) hg).2 a ha) hr
  have hgd := (SevenSpanMid.serves ho hn hc hl hQ hSv).1
  obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks h2 htw l
  have eΞ : Ξ' + (x l).2 = Ξ := SevenOddHeld.gd_two (hg p hp) (hg p' hp') (hgd p hp) (hgd p' hp') hne
  have hs1 : (x l).1 - 0 = t * ((sigOf n (palette col) 0 Ξ' (lower (x l).2 x a, col a)).1 - 0) := by
    have := up Ξ' a
    rw [eΞ] at this
    rw [e1, this]; ring
  have hs2 : 0 - Ξ' = t * ((sigOf n (palette col) 0 Ξ' (lower (x l).2 x a, col a)).2 - Ξ') := by
    have := up Ξ' a
    rw [eΞ] at this
    rw [this] at e2
    simp only at e2
    linear_combination (t - 1) * eΞ + e2
  have hTd : Todo n (palette col) 0 Ξ' (lower (x l).2 x a, col a) := ⟨(inn ha).foll, own_mid _, fun h => hr (by
    have h : (x a).2 - (x l).2 = row Ξ' (rk (palette col) (col a)) := h
    rw [row_eq]; unfold row at h; linarith)⟩
  rcases ht with ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, q, hq, -, ⟨s, s0, s1, s2⟩, ht⟩ | ⟨hno, -⟩⟩⟩ | ⟨hnR, -⟩
  · exact absurd h h0
  · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    have hj' : x l = onWay 0 Ξ (signalFor col x 0 Ξ j) s := by
      rw [← eΞ, up]; unfold onWay
      refine Prod.ext ?_ ?_ <;> simp only
      · linarith
      · linear_combination s2
    obtain ⟨d1, d2, -, d4, -⟩ := C.facts (p := signalFor col x 0 Ξ j) (Ξ := Ξ) hj (rk_pos (mem_palette col j)) (rk_le _ _) rfl
    have r1 : rad Ξ (x l) = s ^ 2 / 9 := by
      have q1 : (x l).1 = s * (signalFor col x 0 Ξ j).1 := by rw [hj']; unfold onWay; simp only; ring
      have q2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ j).2 - Ξ) := by rw [hj']; rfl
      unfold rad at d1 ⊢; rw [q1, q2]; linear_combination s ^ 2 * d1
    have r2 := (C.ray ha t0.le t1 hx).1
    have st : s ≤ 1 := by nlinarith
    have hzz : z = onWay 0 Ξ (signalFor col x 0 Ξ j) (s + β * (1 - s)) := by
      rw [← SevenOddHeld.way_ray, ← hj', onWay_one, hz, ht, ← eΞ, up]
    have q1 : (x l).1 = s * (signalFor col x 0 Ξ j).1 := by rw [hj']; unfold onWay; simp only; ring
    have q2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ j).2 - Ξ) := by rw [hj']; rfl
    have q3 : z.1 = (s + β * (1 - s)) * (signalFor col x 0 Ξ j).1 := by rw [hzz]; unfold onWay; simp only; ring
    have q4 : z.2 = Ξ + (s + β * (1 - s)) * ((signalFor col x 0 Ξ j).2 - Ξ) := by rw [hzz]; rfl
    have hle : s ≤ s + β * (1 - s) := by nlinarith
    have hab : |(x l).1| ≤ |z.1| := by
      rw [q1, q3, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le hle)]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    refine ⟨?_, fun _ => ⟨hab, by rw [q2, q4]; nlinarith, fun _ _ h => h.elim⟩, fun h => h.trans hab⟩
    rw [q1, q3]
    have := mul_pos (mul_pos s0 (s0.trans_le hle)) (sq_pos_of_ne_zero d4)
    nlinarith
  · exact absurd ⟨_, hQ.mem ha, hTd, t, t0, hs1, hs2⟩ hno
  · exfalso
    have r2 := (C.ray ha t0.le t1 hx).1
    unfold rad at r2
    refine hnR ⟨⟨fun q hq hf _ => ?_, ?_, ?_, fun h => absurd h h0⟩, fun b hb hne => absurd ((base_odd ho).1 hb) hne⟩
    · rw [hTq] at hq; exact hSv.1 q hq hf
    · show (0 : ℝ) ≤ Ξ'; linarith
    · show |(x l).1 - 0| ^ 2 + (0 - Ξ') ^ 2 ≤ (1 / 3) ^ 2
      have : 0 - Ξ' = (x l).2 - Ξ := by linarith
      rw [this, sq_abs, sub_zero]; nlinarith

/-- **All followers rest on their rows and the leader is at `(0, V)`, with any target**: the state is one of the final phase, `SevenOddMany.Sl` for a leader that does not have the last rank, `SevenOddRank.Fp` with no follower off its row
for a leader of the last rank. -/
theorem rest_mid {V : ℝ} (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (hd : ∀ j, j ≠ l → Dn col x y V j) (h0 : (x l).1 = 0) (hx : (x l).2 = V)
    (hr : SevenOddSingle.Ray col x y l V ∨ (y l).2 = V) :
    (rr col l < (palette col).card ∧ ∃ b, SevenOddMany.Sl col x y l V b) ∨ (rr col l = (palette col).card ∧ ∃ p, SevenOddRank.Fp col x y l V ∅ p) := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast c3
  have r1 := rr_one col
  have le3 : ∀ j, rr col j ≤ (palette col).card := fun j => rk_le _ _
  have r3 : ∀ j, ((rr col j : ℕ) : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast le3 j
  have hd' : ∀ j, j ≠ l → y j = x j ∧ (x j).2 = V - rr col j - 1 / 2 := fun j hj => ⟨(hd j hj).1, by rw [(hd j hj).2, row_eq]⟩
  have hy : V - 1 / 3 ≤ (y l).2 ∧ (y l).2 ≤ V := by
    rcases hr with ⟨g, hg, t, t', -, -, t0', t1', -, b2⟩ | h
    · have := C.ray hg t0' t1' b2; exact ⟨this.2.1, this.2.2.1⟩
    · rw [h]; constructor <;> linarith
  have go : SevenOddExact.Go x y l := .inr ⟨h0, .inr (by rw [hx]; exact hy.2)⟩
  by_cases hl : rr col l < (palette col).card
  · left
    obtain ⟨b, hb, rb⟩ := SevenOddMany.has_low C
    have rb' : ((rr col b : ℕ) : ℝ) + 1 = (palette col).card := by exact_mod_cast rb
    have tl : SevenOddFresh.tilt y b (V - (palette col).card + 2) l = y l := SevenOddFresh.tilt_ne hb.symm
    refine ⟨hl, b, ⟨⟨hb, rb, hl, fun j j1 j2 => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, fun _ => .inl ?_, .inl ?_⟩, ?_⟩, fun j hj => ?_, fun _ => .inl (by rw [hx]; exact hy.2)⟩
    · have hjb : j ≠ b := fun h => by rw [h] at j2; omega
      have j3 : ((rr col j : ℕ) : ℝ) = (palette col).card := by exact_mod_cast j2
      rw [SevenOddFresh.tilt_ne hjb, ← j3]
      exact hd' j j1
    · rw [(hd' j hj).2]; constructor <;> linarith [r3 j]
    · by_cases h : j = b
      · rw [h, SevenOddFresh.tilt_self]; simp only; constructor <;> linarith
      · rw [SevenOddFresh.tilt_ne h, (hd' j hj).1, (hd' j hj).2]; constructor <;> linarith [r3 j]
    · rw [SevenOddFresh.tilt_self]; simp only; linarith
    · rw [hx]; constructor <;> linarith
    · rw [tl]; constructor <;> linarith [hy.1, hy.2]
    · rw [tl, hx]; constructor <;> linarith [hy.1]
    · unfold SevenOddExact.Go at go ⊢
      rw [tl]; exact go
    · rw [(hd' b hb).1, (hd' b hb).2]; constructor <;> linarith
    · rw [(hd' j hj).1, (hd' j hj).2]; constructor <;> linarith
  · right
    have rlc : rr col l = (palette col).card := le_antisymm (rk_le _ _) (not_lt.1 hl)
    obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := SevenOddBottom.two_of C rlc (k := 1) le_rfl (by omega)
    have r5 : ((rr col g₁ : ℕ) : ℝ) = 1 := by exact_mod_cast g5
    have cm : SevenOddRank.Cm col x y l V := by
      refine ⟨c3, rlc, fun j hj => ?_, fun j hj => ?_, ?_, ?_, fun _ => ?_, .inl go⟩
      · rw [(hd' j hj).2]; constructor <;> linarith [r3 j]
      · rw [(hd' j hj).1, (hd' j hj).2]; constructor <;> linarith [r3 j]
      · rw [hx]; constructor <;> linarith
      · constructor <;> linarith [hy.1, hy.2]
      · rcases hr with ⟨g, hg, t, t', -, -, t0', t1', -, b2⟩ | h
        · exact .inl (by linarith [(C.ray hg t0' t1' b2).2.2.2])
        · exact .inr (.inl ⟨h.trans hx.symm, by rw [hx]; linarith⟩)
    refine ⟨rlc, g₁, cm, fun j hj => absurd hj (Finset.notMem_empty j), fun i => ?_, ⟨⟨g4, by omega⟩, ?_, ?_⟩, fun j j1 _ _ => hd' j j1, fun _ => .inr (.inr (.inl hy.1)), fun _ => .inl (by rw [hx]; exact hy.2),
      fun _ g j1 _ => by rw [(hd' g j1).1], fun _ => hr.imp id fun h => .inl ⟨hx, h⟩⟩
    · by_cases h : g₁ = i
      · exact ⟨g₂, g6, Finset.notMem_empty _, fun h' => g3 (h.trans h'.symm), by omega⟩
      · exact ⟨g₁, g4, Finset.notMem_empty _, h, by omega⟩
    · rw [(hd' g₁ g4).2, r5]; linarith
    · rw [(hd' g₁ g4).1, (hd' g₁ g4).2, r5]; linarith

end state

section seven

variable {m : ℕ} {x y x' y' : Fin 7 → ℝ × ℝ} {col : Fin 7 → Fin m} {e : Fin 7 ≃ Fin 7} {i j l q a : Fin 7} {ρ V δ M : ℝ} {k : ℕ} {P : Finset (Fin 7)} {B : Fin 7 → Prop}

/-- **The state of a called follower that is still above its row** for the level `ρ` of the entry: all followers nearer to the middle are not above their rows, and if it is next to the middle column then the leader is on its side, goes
outwards or down, and is too deep for a homecoming. -/
def Sid {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop :=
  ∀ a, a ≠ l → (y a).2 < ρ - 1 / 10 → rowOf col ρ a < (x a).2 → (∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j) ∧
    (|(x a).1| = 1 → 0 < (x l).1 * (x a).1 ∧ Out (x l) (y l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → (x l).2 < ρ - 1 / 10 + |(x l).1| / 4))

/-- The columns next to the middle. -/
theorem one_of (C : Fix col x y e l) (hj : j ≠ l) : 1 ≤ |(x j).1| := by
  rw [SevenOddWrongCalls.col_seven C hj]
  have := SevenOddWrongCalls.not_mid C hj
  rcases lt_or_gt_of_ne this with h | h
  · have : ((e j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (e j : ℕ) ≤ 2)
    rw [abs_of_neg (by linarith)]; linarith
  · have : (4 : ℝ) ≤ ((e j : ℕ) : ℝ) := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

theorem row_mono {n m : ℕ} {col : Fin n → Fin m} {V ρ : ℝ} (h : V ≤ ρ) (j : Fin n) : rowOf col V j ≤ rowOf col ρ j := by rw [row_eq, row_eq]; linarith

/-- **A move keeps it.** -/
theorem Sid.move (S : Sid col x y l ρ) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : Sid col x' y l ρ := by
  intro a ha h1 h2
  have le : ∀ j, j ≠ l → (x' j).2 ≤ (x j).2 := fun j hj => h.le le_rfl (I.fo j hj).2.1
  obtain ⟨s1, s2⟩ := S a ha h1 (h2.trans_le (le a ha))
  refine ⟨fun j hj hlt => (le j hj).trans (s1 j hj (by rwa [C.same C' hj, C.same C' ha] at hlt)), fun h3 => ?_⟩
  rw [C.same C' ha] at h3 ⊢
  obtain ⟨u1, u2, u3⟩ := s2 h3
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hw := u2.way b0 b1
  have hm := u2.move b0 b1
  have hst := (SevenOddHeld.out_step (x := x) u2 b0 b1).side
  rw [← hβ] at hw hm hst
  refine ⟨?_, hm.mono fun j hj => hj.elim, fun hx => ?_⟩
  · have a1 : 0 < (x a).1 * (x l).1 := by linarith
    have := same_side a1 hst
    linarith
  · obtain ⟨w1, w2, w3⟩ := hw.1 hx
    linarith [u3 w1]

/-- **When a call is obeyed the leader is on its way outwards or down.** -/
theorem call_out (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) {Ξ : ℝ} {k' : ℕ} {z : ℝ × ℝ} (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig 7 (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (z1 : z.1 = (x i).1) (z2 : row Ξ k' ≤ z.2) (z3 : z.2 ≤ (x i).2) (hz : z ≠ x i) :
    Out (x l) (y l) (fun _ : Fin 7 => False) x := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c3 hG f3.le f2.le hlt
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  swap
  · exact H.2.2.2.1
  rcases H with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
  · exact h
  · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
    obtain ⟨ht, hV⟩ := SevenOddWrongCalls.on_ring t0 t1 g1 f1 f2 v2
    rw [ht, onWay_one] at h1
    obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
    rcases h4 ht with h4 | h4
    · rw [h4, onWay_one, ← h1] at h3
      rw [h3]; exact Out.self h0
    · exfalso
      have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
      exact hz (Prod.ext z1 (le_antisymm z3 (hr.trans z2)))
  · exact absurd h h0
  · exfalso
    obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c3 i
    have hr := rr_one col j
    rcases hG j j1 j2 with g | g
    · linarith [(h5 j j1).1]
    · rw [row_eq] at g
      linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]

/-- **A follower looks.** -/
theorem Sid.foll (S : Sid col x y l ρ) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sid col x y' l ρ := by
  have old : ∀ a, a ≠ l → a ≠ i → (y' a).2 < ρ - 1 / 10 → rowOf col ρ a < (x a).2 → (∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j) ∧
      (|(x a).1| = 1 → 0 < (x l).1 * (x a).1 ∧ Out (x l) (y' l) (fun _ : Fin 7 => False) x ∧ (|(x l).1| < 2 / 5 → (x l).2 < ρ - 1 / 10 + |(x l).1| / 4)) :=
    fun a ha hai h1 h2 => by rw [hy a hai] at h1; rw [hy l hi.symm]; exact S a ha h1 h2
  by_cases hz : y' i = x i
  · refine .inr fun a ha h1 h2 => ?_
    by_cases hai : a = i
    · subst hai
      rw [hz, ← hyi] at h1; rw [hy l hi.symm]; exact S a ha h1 h2
    · exact old a ha hai h1 h2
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
  obtain ⟨v1, v2, v3⟩ := I.level C c3 hG f3.le f2.le (by linarith)
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  intro a ha h1 h2
  by_cases hai : a = i
  · subst hai
    refine ⟨fun j hj hlt => (hN j hj hlt).le.trans (row_mono hρ j), fun _ => ⟨?_, ?_, fun _ => ?_⟩⟩
    · rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc ha) (C.fol ha) k1 k2 Ξ
    · rw [hy l hi.symm]; exact call_out I C c3 h0 hi k1 k2 hs hG z1 z2 z3 hz
    · linarith [(too_low c3 C hi k1 k2 hs).1]
  · exact old a ha hai h1 h2

/-- **The leader looks.** -/
theorem Sid.lead (S : Sid col x y l ρ) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (hyl : y l = x l)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : Sid col x y' l ρ := by
  intro a ha h1 h2
  rw [hy a ha] at h1
  obtain ⟨s1, s2⟩ := S a ha h1 h2
  refine ⟨s1, fun h3 => ?_⟩
  obtain ⟨u1, -, u3⟩ := s2 h3
  refine ⟨u1, ?_, u3⟩
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at u1; exact lt_irrefl _ u1
  have hr := rr_one col
  have hlv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, b1, b2, b3⟩ | K | ⟨hS, hSd⟩
  · exfalso
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne b2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [b1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), b3, h]; linarith
    obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 l
    have hH : ρ - 1 / 10 ≤ H := by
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
    linarith [u3 hlt]
  · exact (K.out h0).mono fun j hj => hj.elim
  by_cases hz : y' l = x l
  · rw [hz]; exact Out.self h0
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := (hSd.resolve_left hz).1 Ξ h0 hSr
  obtain ⟨g, hg', ⟨t, t0, t1, ht⟩, hN, -⟩ := hSr
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg' t0 t1 ht
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hg j h
  obtain ⟨-, v2, -⟩ := I.level C c3 hG' a1 a2 hlt
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hne : (x a).2 ≠ rowOf col Ξ a := fun h => by linarith [row_mono (col := col) hρ a]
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
  exact ray_keeps C h0 hW hS hT hg ha tp t1 ht hne

/-- **Any five followers have two ranks**: only two robots are left, and each of the three colours is used twice. -/
theorem two_in (C : Fix col x y e l) (c3 : (palette col).card = 3) (i : Fin 7) : ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g := by
  by_contra hc
  push Not at hc
  obtain ⟨j₁, a1, a2, -⟩ := SevenSpanOdd.fourth (by decide : 5 ≤ 7) l i i
  have hcard : ∀ s : Finset (Fin m), s.card ≤ 2 → ∃ g, col g ∉ s := fun s hs => by
    obtain ⟨c, hc1, hc2⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hs (by rw [c3]; norm_num : 2 < (palette col).card))
    unfold palette at hc1
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hc1
    exact ⟨g, hc2⟩
  have out : ∀ g, col g ≠ col j₁ → g = l ∨ g = i := fun g hg => by
    by_contra hne
    push Not at hne
    exact hg (SevenSpanMid.rr_col (hc g j₁ hne.1 hne.2 a1 a2))
  obtain ⟨g₁, b1⟩ := hcard {col j₁} (by simp)
  obtain ⟨g₂, b2⟩ := hcard {col j₁, col g₁} Finset.card_le_two
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at b1 b2
  obtain ⟨g₃, b3, b4⟩ := C.tw g₁
  have o1 := out g₁ b1
  have o2 := out g₂ b2.1
  have o3 := out g₃ (by rw [b4]; exact b1)
  have n1 : g₂ ≠ g₁ := fun h => b2.2 (by rw [h])
  have n2 : g₂ ≠ g₃ := fun h => b2.2 (by rw [h, b4])
  rcases o1 with h1 | h1 <;> rcases o2 with h2 | h2 <;> rcases o3 with h3 | h3 <;> first | exact n1 (h2.trans h1.symm) | exact n2 (h2.trans h3.symm) | exact b3 (h3.trans h1.symm)

/-- **At a `LastPhase` the second case does not occur.**  If the account and `Sid` hold and all followers but `i` show a pattern under `M` with the leader on the middle column, then no call is pending, the level is `V = M + 1/2`, and
every pattern follower that is not paid rests on its row for `V`. -/
theorem last_rows (I : Acc col x y e l ρ V P q k B) (S : Sid col x y l ρ) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    q = l ∧ M = V - 1 / 2 ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  -- some pattern follower rests on its row
  have key : ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P ∧ (y j).2 < ρ - 1 / 10 := by
    by_contra hc
    push Not at hc
    obtain ⟨j₁, a1, a2, -, a4⟩ := I.pin C c3 i
    have hM : ρ + 9 / 10 ≤ M := by linarith [hc j₁ a1 a2 a4, (I.fo j₁ a1).2.1, (hP.1 j₁ ⟨a1, a2⟩).2, hr j₁]
    have up : ∀ j, j ≠ l → j ≠ i → rowOf col ρ j < (x j).2 := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).1]
    have high : ∀ j, j ≠ l → j ≠ i → ρ - 1 / 10 ≤ (y j).2 := fun j j1 j2 => by
      by_contra hlow
      obtain ⟨s1, s2⟩ := S j j1 (not_le.1 hlow) (up j j1 j2)
      by_cases h1 : |(x j).1| = 1
      · have := (s2 h1).1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
      have h1 : 1 < |(x j).1| := lt_of_le_of_ne (one_of C j1) (Ne.symm h1)
      have near : ∀ c : Fin 7, (c : ℕ) = 2 ∨ (c : ℕ) = 4 → e.symm c = i := fun c hc => by
        by_contra hne
        have e1 : e (e.symm c) = c := e.apply_symm_apply c
        have hl : e.symm c ≠ l := SevenOddWrongCalls.mid_col C (by rw [e1]; omega)
        have : |(x (e.symm c)).1| = 1 := by
          rw [SevenOddWrongCalls.col_seven C hl, e1]
          rcases hc with h | h <;> rw [h] <;> norm_num
        exact absurd (s1 _ hl (by rw [this]; exact h1)) (not_le.2 (up _ hl hne))
      have := (near 2 (.inl rfl)).trans (near 4 (.inr rfl)).symm
      exact absurd (e.symm.injective this) (by decide)
    have same : ∀ j g, j ≠ l → j ≠ i → g ≠ l → g ≠ i → rr col j = rr col g := fun j g j1 j2 g1 g2 => by
      have a1 := hP.1 j ⟨j1, j2⟩
      have a2 := hP.1 g ⟨g1, g2⟩
      have a3 := high j j1 j2
      have a4 := high g g1 g2
      have a5 := I.fo j j1
      have a6 := I.fo g g1
      by_contra hne
      rcases SevenOddSeveral.rank_gap hne with h | h <;> linarith
    obtain ⟨p, g, p1, p2, g1, g2, hne⟩ := two_in C c3 i
    exact hne (same p g p1 p2 g1 g2)
  obtain ⟨j₀, a1, a2, a3, a4⟩ := key
  have d0 := (I.gd j₀ a1 (by rw [ql]; exact a1) a3).resolve_left (not_le.2 a4)
  have b0 := hP.1 j₀ ⟨a1, a2⟩
  have b1 := d0.2
  rw [row_eq] at b1
  have all : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := fun j j1 j2 j3 => (I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left fun h => by
    linarith [(I.fo j j1).2.1, (hP.1 j ⟨j1, j2⟩).2, hr j]
  refine ⟨ql, ?_, all⟩
  by_contra hM
  have hS : 2 < ((Finset.univ \ (insert l (insert i P))) : Finset (Fin 7)).card := by
    have h1 := Finset.le_card_sdiff (insert l (insert i P)) (Finset.univ : Finset (Fin 7))
    have h2 := Finset.card_insert_le l (insert i P)
    have h3 := Finset.card_insert_le i P
    have h4 := I.card_two C c3
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 hS
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at ha hb hc
  have off : ∀ j, j ≠ l ∧ j ≠ i ∧ j ∉ P → (x j).2 ≠ M - rr col j := fun j hj h => hM (by
    have := (all j hj.1 hj.2.1 hj.2.2).2
    rw [row_eq] at this; linarith)
  have eab := hP.2 a b ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (off a ha) (off b hb)
  have eac := hP.2 a c ⟨ha.1, ha.2.1⟩ ⟨hc.1, hc.2.1⟩ (off a ha) (off c hc)
  have col_ne : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun {f g} h1 h2 h h' => h (same_col C.hc (C.inn h1) (C.inn h2) h')
  have p1 := (abs_eq_abs.1 eab).resolve_left (col_ne ha.1 hb.1 ab)
  have p2 := (abs_eq_abs.1 eac).resolve_left (col_ne ha.1 hc.1 ac)
  exact col_ne hb.1 hc.1 bc (by linarith)

/-- **On the middle column the leader is at the level**, and a target on this column is the level too; or no unpaid follower has a low target. -/
def Md {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) : Prop :=
  (x l).1 = 0 → ((x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) ∨ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2

theorem Md.move (D : Md x y l ρ V P) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (h : Mv x y x') : Md x' y l ρ V P := by
  intro h0'
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  by_cases h0 : (x l).1 = 0
  · refine (D h0).imp_left fun ⟨d1, d2⟩ => ⟨?_, d2⟩
    by_cases hy : (y l).1 = 0
    · rw [e2, d2 hy, d1]; ring
    · rw [h0'] at e1
      have : β = 0 := (mul_eq_zero.1 (by linarith : β * ((y l).1 - (x l).1) = 0)).resolve_right (by rw [h0, sub_zero]; exact hy)
      rw [e2, this, d1]; ring
  have out : ¬ Out (x l) (y l) (fun _ : Fin 7 => False) x := fun ho => by
    have := (ho.move b0 b1).side
    rw [← hβ, h0', zero_mul] at this; exact lt_irrefl _ this
  rcases I.ld with ⟨rfl, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, -⟩ | ⟨h, -⟩ | h⟩ | ⟨-, h⟩
  · exact absurd h.2 out
  · left
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
    have q1 : x' q = onWay 0 V (signalFor col x 0 V g) (t + β * (t' - t)) := by rw [hβ, ← SevenOddHeld.way_ray, ← h1, ← h2]
    have q2 : (x' q).1 = (t + β * (t' - t)) * (signalFor col x 0 V g).1 := by rw [q1]; unfold onWay; simp only; ring
    have q3 : t + β * (t' - t) = 0 := (mul_eq_zero.1 (q2.symm.trans h0')).resolve_right c4
    refine ⟨by rw [q1, q3, onWay_zero], fun hy => ?_⟩
    have q4 : (y q).1 = t' * (signalFor col x 0 V g).1 := by rw [h2]; unfold onWay; simp only; ring
    rw [h2, (mul_eq_zero.1 (q4.symm.trans hy)).resolve_right c4, onWay_zero]
  · exact absurd h h0
  · exact .inr h.2.2.2.2
  · exact absurd h.2.2.2.1 out

/-- **The leader looks on the middle column.** -/
theorem lead_mid {B' : Fin 7 → Prop} (D : Md x y l ρ V P) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h0 : (x l).1 = 0) (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h)
    (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) (hB : ∀ j, B' j → B j) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acc col x y' e l ρ V' P' q' k' B' ∧ Md x y' l ρ V' P' := by
  have hr := rr_one col
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨V, P, q, k, { I with ba := fun j hj => I.ba j (hB j hj) }, D⟩
  have hlt : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K | ⟨hS, hSd⟩
  · exact absurd h0 h
  · right
    have low : (y' l).2 < (x l).2 → ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 := fun h j j1 j3 => by
      by_contra hc
      have hd := ((I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left hc).2
      rw [row_eq] at hd
      have h1 := ((I.hh hlt).resolve_right fun h' => hc (h' j j1 (by rw [ql]; exact j1) j3)).1
      linarith [K.dn hlt h j j1, hr j]
    refine ⟨V, P, q, k, ⟨I.lv, I.pay, I.nl, I.no, I.nr, fun j hj => by rw [hy j hj]; exact I.fo j hj, fun j j1 j2 j3 => ?_, fun j hj => I.ba j (hB j hj), ⟨I.xl.1, K.le.trans I.xl.1⟩, fun _ => ?_,
      fun hx => ?_, .inl ⟨ql, .inr (.inr (.inl ⟨h0, K.le, K.mid h0⟩))⟩, fun j j1 j2 j3 => by rw [hy j j1]; exact I.lw j j1 j2 j3⟩, fun _ => ?_⟩
    · have := I.gd j j1 j2 j3
      unfold Dn at this ⊢; rw [hy j j1]; exact this
    · rcases K.le.lt_or_eq with h | h
      · exact .inr fun j j1 j2 j3 => by rw [hy j j1]; exact low h j j1 j3
      · exact (I.hh hlt).imp (fun h' => ⟨h'.1, by rw [h]; exact h'.1⟩) fun h' j j1 j2 j3 => by rw [hy j j1]; exact h' j j1 j2 j3
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, j1, -⟩ := I.pin C c3 l
        have h3 := h3 j j1
        rw [c3] at h3
        push_cast at h3
        exact .inr (.inr ⟨h1, h2, by linarith [(I.fo j j1).2.2, I.top C]⟩)
    · rcases K.le.lt_or_eq with h | h
      · exact .inr fun j j1 j3 => by rw [hy j j1]; exact low h j j1 j3
      · refine (D h0).imp (fun h' => ⟨h'.1, fun _ => h.trans h'.1⟩) fun h' j j1 j3 => by rw [hy j j1]; exact h' j j1 j3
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
    refine .inr ⟨_, P', l, 0, h, fun _ => .inl ⟨rfl, fun hy0 => ?_⟩⟩
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 (x l).2 f) (Ξ := (x l).2) hf (rk_pos (mem_palette col f)) (rk_le _ _) rfl
    have q4 : (y' l).1 = β * (signalFor col x 0 (x l).2 f).1 := by rw [h3]; unfold onWay; simp only; ring
    rw [h3, (mul_eq_zero.1 (q4.symm.trans hy0)).resolve_right c4, onWay_zero]
  · exact absurd h0 h1
  · refine absurd ?_ hz
    have : ((0 : ℝ), (x l).2) = x l := Prod.ext h0.symm rfl
    rw [h1, this]; exact mix_self _ _

/-- **Any *Look*, with `Md`.** -/
theorem look_md {B' : Fin 7 → Prop} (D : Md x y l ρ V P) (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i))
    (hB : ∀ j, B' j → B j ∨ (j = i ∧ i ≠ l ∧ (y' i).2 < (x i).2 ∧ ∃ Ξ k', 1 ≤ k' ∧ k' ≤ (palette col).card ∧ k' ≠ rr col i ∧ x l = sig 7 (palette col).card 0 Ξ (x i).1 k')) :
    LastPhase col x l ∨ ∃ V' P' q' k', Acc col x y' e l ρ V' P' q' k' B' ∧ Md x y' l ρ V' P' := by
  by_cases hi : i = l
  · subst hi
    have hB' : ∀ j, B' j → B j := fun j hj => (hB j hj).resolve_right fun h => h.2.1 rfl
    by_cases h0 : (x i).1 = 0
    · exact lead_mid D I C c3 h0 hW hyi hy hT hB'
    · exact (I.lead_look C c3 hW hyi hy hT hB').imp_right fun ⟨V', P', q', k', h⟩ => ⟨V', P', q', k', h, fun h' => absurd h' h0⟩
  have hB' : ∀ j, B' j → B j ∨ (j = i ∧ (y' i).2 < (x i).2 ∧ ∃ Ξ k', 1 ≤ k' ∧ k' ≤ (palette col).card ∧ k' ≠ rr col i ∧ x l = sig 7 (palette col).card 0 Ξ (x i).1 k') :=
    fun j hj => (hB j hj).imp_right fun h => ⟨h.1, h.2.2⟩
  by_cases h0 : (x l).1 = 0
  swap
  · exact (I.foll_look C c3 hW hi hyi hy hT hB').imp_right fun ⟨V', P', q', k', h⟩ => ⟨V', P', q', k', h, fun h' => absurd h' h0⟩
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]
    exact .inr ⟨V, P, q, k, { I with ba := fun j hj => I.ba j ((hB' j hj).resolve_right fun h => by rw [hz] at h; exact lt_irrefl _ h.2.1) }, D⟩
  rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
  · exact .inl ⟨h0, i, M, h⟩
  · exact absurd h0 h

/-- Two descriptions of the columns are the same. -/
theorem fix_one {e' : Fin 7 ≃ Fin 7} (C : Fix col x y e l) (C' : Fix col x y e' l) : e = e' := Equiv.ext fun j => Fin.ext (by
  by_cases hj : j = l
  · rw [hj, SevenOddWrongCalls.col_lead C, SevenOddWrongCalls.col_lead C']
  · have h := (SevenOddWrongCalls.col_seven C hj).symm.trans (SevenOddWrongCalls.col_seven C' hj)
    exact_mod_cast (by linarith : ((e j : ℕ) : ℝ) = ((e' j : ℕ) : ℝ)))

/-- **A low target below its right row, the leader at home**: the state of `SevenOddSink` and `SevenOddMates`.  `u` is a height within `1/10` of `ρ` below which no unpaid follower has a target, except those on their rows. -/
theorem sk_last {u : ℝ} (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h0 : (x l).1 = 0) (ql : q = l) (hm : (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) (hyl : V - 1 / 3 ≤ (y l).2)
    (ha : a ≠ l) (hu : ρ - 1 / 10 ≤ u ∧ u ≤ V) (hx : (x a).2 ≤ rowOf col V a) (hy : (y a).2 < rowOf col u a) (ho : ∀ j, j ≠ l → j ≠ a → j ∉ P → (u ≤ (x j).2 ∧ u ≤ (y j).2) ∨ Dn col x y V j) :
    ∃ v η P', (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ (0 ≤ η ∧ η ≤ 681 / 10000) ∧ SevenOddSink.Sk col x y e l v η V a P' l ∧ SevenOddMates.Km col x y e l V a l ∧
      SevenOddSink.FewPaid 7 (palette col).card e l η P' ∧ SevenOddMates.InnPaid 7 (palette col).card e l η P' := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ne : ∀ {j}, j ∈ P → j ≠ l := fun hj h => I.nl (h ▸ hj)
  have kk : ((palette col).card : ℝ) = 3 := by rw [c3]; norm_num
  have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  have haP : a ∈ P := by
    by_contra h
    rw [row_eq] at hy
    rcases I.gd a ha (by rw [ql]; exact ha) h with h | ⟨h, h'⟩
    · linarith [hr a]
    · rw [h, h', row_eq] at hy; linarith
  have hsum := Finset.add_sum_erase P (fun j => SevenOddSink.wt 7 (palette col).card e j) haP
  have hwa := SevenOddWrongCalls.wt_mid c3 C ha (I.no a haP)
  have hS0 := Finset.sum_nonneg fun j (hj : j ∈ P.erase a) => (SevenOddSink.wt_pos C (ne (Finset.mem_of_mem_erase hj))).le
  have hpay := I.pay
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ P.erase a, SevenOddSink.wt 7 (palette col).card e j := ⟨_, rfl⟩
  rw [← hS] at hsum hS0
  norm_num at hwa
  have h1 : V + S + SevenOddSink.wt 7 (palette col).card e a ≤ ρ := by linarith
  have e0 : 0 ≤ V + S - u := by linarith
  have e1 : V + S - u ≤ 1 / 10 - SevenOddSink.wt 7 (palette col).card e a := by linarith
  have price : SevenOddSink.FewPaid 7 (palette col).card e l (V + S - u) (P.erase a) ∧ SevenOddMates.InnPaid 7 (palette col).card e l (V + S - u) (P.erase a) := by
    obtain ⟨η, h2, D1, D2⟩ : ∃ η, V + S - u ≤ η ∧ SevenOddSink.FewPaid 7 (palette col).card e l η (P.erase a) ∧ SevenOddMates.InnPaid 7 (palette col).card e l η (P.erase a) := by
      by_cases hNa : Nx e a
      · have h2 := SevenOddWrongCalls.wt_near c3 (e := e) hNa
        norm_num at h2
        exact ⟨3 / 50, by linarith, (SevenOddSink.dear_seven rfl c3 C).few _, SevenOddMates.inn_seven C rfl c3 _⟩
      · obtain ⟨p, hp, hNp⟩ := I.nr ⟨a, haP⟩
        have hpE : p ∈ P.erase a := Finset.mem_erase.2 ⟨fun h => hNa (h ▸ hNp), hp⟩
        exact ⟨681 / 10000, by linarith, SevenOddPastPhase.few_near c3 C hpE hNp, SevenOddPastPhase.inn_near c3 C hpE hNp⟩
    exact ⟨fun Q q1 q2 q3 => lt_of_le_of_lt h2 (D1 Q q1 q2 q3), fun Q q1 q2 f hf g hg q3 q4 q5 => lt_of_le_of_lt h2 (D2 Q q1 q2 f hf g hg q3 q4 q5)⟩
  have fo : ∀ j, j ≠ l → V - 7 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V := fun j hj => I.fo j hj
  have hv : V + S - (V + S - u) = u := by ring
  have rd : SevenOddSink.Rd col x y l V ∧ (y l).2 ≤ V := by
    rcases I.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | h | h⟩ | ⟨h, -⟩
    · exact absurd h0 h.1
    · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
      have q1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [b1]; unfold onWay; simp only; ring
      have q2 : t = 0 := (mul_eq_zero.1 (q1.symm.trans h0)).resolve_right c4
      exact ⟨.inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, fun h => absurd (q2.symm.trans h) zero_ne_one⟩), (C.ray hg t0' t1' b2).2.2.1⟩
    · exact ⟨.inr (.inr h), h.2.1.trans hm.1.le⟩
    · have h3 := h.2.2.1
      rw [h0, abs_zero] at h3
      have h4 : (y l).1 = 0 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
      exact ⟨.inr (.inr ⟨h0, by rw [hm.2 h4, hm.1], .inl h4⟩), (hm.2 h4).le⟩
    · exact absurd ql h
  refine ⟨V + S, V + S - u, P.erase a, ⟨by linarith, by linarith⟩, ⟨e0, by linarith⟩, ?_, ?_, price⟩
  · refine ⟨e0, by linarith, ?_, ⟨by linarith, by linarith⟩, fun j hj => ?_, ⟨hm.1.le, rd.2⟩, fun _ => ⟨by linarith [hm.1], hyl⟩, by rw [row_eq] at hx; exact hx, fun j j1 _ => .inl (fo j j1).2.1, fun j j1 j2 _ j4 => ?_,
      fun j hj => ne (Finset.mem_of_mem_erase hj), by rw [← hS]; linarith, .inl ⟨rfl, rd.1⟩⟩
    · rw [hv]
      rw [row_eq] at hx hy
      refine ⟨ha, by linarith [hr a], hy, fun j hj => ?_, fun j hj => ?_, ?_, ?_, by rw [h0, zero_mul], fun _ => .inl ⟨by linarith [hm.1], by linarith⟩⟩
      · obtain ⟨f1, f2, f3⟩ := fo j hj
        rw [kk]; constructor <;> linarith
      · obtain ⟨f1, f2, f3⟩ := fo j hj
        rw [kk]; constructor <;> linarith
      · rw [kk, hm.1]; constructor <;> linarith
      · rw [kk]; constructor <;> linarith [rd.2]
    · obtain ⟨f1, f2, f3⟩ := fo j hj
      rw [kk]; exact ⟨⟨by linarith, f3⟩, by linarith, by linarith⟩
    · unfold SevenOddSink.Fit
      rw [hv]; exact ho j j1 j2 fun h => j4 (Finset.mem_erase.2 ⟨j2, h⟩)
  · refine ⟨fun _ => hm, fun h => absurd h0 h, fun h => absurd rfl h, fun j j1 j2 _ => ⟨fun hO => ?_, fun h3 => ?_⟩⟩
    · rcases I.gd j j1 (by rw [ql]; exact j1) (fun h => I.no j h hO) with h | ⟨h, h'⟩
      · linarith [hr j]
      · rw [h, h', row_eq]
    · refine (I.lw j j1 (by rw [ql]; exact j1) h3).resolve_right fun ⟨_, h⟩ => ?_
      have := Finset.single_le_sum (f := fun j => SevenOddSink.wt 7 (palette col).card e j) (s := P.erase j) (fun i hi => (SevenOddSink.wt_pos C (ne (Finset.mem_of_mem_erase hi))).le) (Finset.mem_erase.2 ⟨Ne.symm j2, haP⟩)
      norm_num at h this
      linarith

/-- **Five followers on their rows, the leader at home**: the state `In` of `SevenOddHeld`, if the last follower rests on its row or has a target not lower than `V - 1/10`, and the leader rests if no follower has such a target. -/
theorem in_last (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h0 : (x l).1 = 0) (ql : q = l) (hm : (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) (hyl : V - 1 / 3 ≤ (y l).2)
    (hd : ∀ j, j ≠ l → j ≠ i → Dn col x y V j) (hi : i ≠ l → V - 1 / 10 ≤ (y i).2 ∨ Dn col x y V i) (hz : y l = x l ∨ ∃ f, f ≠ l ∧ V - 1 / 10 ≤ (y f).2) :
    SevenOddHeld.In col x y l V (fun j => j ≠ l ∧ j ≠ i) := by
  have kk : ((palette col).card : ℝ) = 3 := by rw [c3]; norm_num
  have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  have hlv := I.lv
  have ld : ((∃ q, q ≠ l ∧ ∃ t t', 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ x l = onWay 0 V (signalFor col x 0 V q) t ∧ y l = onWay 0 V (signalFor col x 0 V q) t' ∧ (t = 1 → t' = 1 ∨ Dn col x y V q)) ∨
      ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 = (x l).2))) ∧ (y l).2 ≤ V := by
    rcases I.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | h | h⟩ | ⟨h, -⟩
    · exact absurd h0 h.1
    · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
      have q1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [b1]; unfold onWay; simp only; ring
      have q2 : t = 0 := (mul_eq_zero.1 (q1.symm.trans h0)).resolve_right c4
      exact ⟨.inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, fun h => absurd (q2.symm.trans h) zero_ne_one⟩, (C.ray hg t0' t1' b2).2.2.1⟩
    · exact ⟨.inr ⟨h0, h.2.2⟩, h.2.1.trans hm.1.le⟩
    · have h3 := h.2.2.1
      rw [h0, abs_zero] at h3
      have h4 : (y l).1 = 0 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
      exact ⟨.inr ⟨h0, .inl h4⟩, (hm.2 h4).le⟩
    · exact absurd ql h
  refine ⟨⟨fun j hj => ?_, ?_, ?_, by rw [h0, zero_mul], fun h => absurd h (not_le.2 a0), fun h => ?_⟩, fun j hj => ?_, fun j hj => .inl ⟨(hd j hj.1 hj.2).1, .inr (hd j hj.1 hj.2).2⟩, fun _ _ => ⟨by linarith [hm.1], hyl⟩, .inr ld.1, fun _ => hz⟩
  · obtain ⟨f1, f2, f3⟩ := I.fo j hj
    rw [kk]; exact ⟨by linarith, f2, f3⟩
  · rw [kk, hm.1]; constructor <;> linarith
  · rw [kk]; exact ⟨by linarith, ld.2⟩
  · rcases I.bk h with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · linarith [hm.1]
  · by_cases hj' : j = i
    · rw [hj'] at hj ⊢
      exact (hi hj).imp_right .inl
    · exact .inr (.inl (hd j hj hj'))

/-- **Why the leader leaves `(0, V)`**: its target is on a ray to a right signal point, or at the height `V`. -/
theorem lead_why (I : Acc col x y e l ρ V P q k B) (_ : Fix col x y e l) (h0 : (x l).1 = 0) (ql : q = l) (hm : (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) :
    SevenOddSingle.Ray col x y l V ∨ (y l).2 = V := by
  rcases I.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, -⟩ | h | h⟩ | ⟨h, -⟩
  · exact absurd h0 h.1
  · exact .inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2⟩
  · exact .inr (h.2.2.elim hm.2 fun h => h.trans hm.1)
  · have h3 := h.2.2.1
    rw [h0, abs_zero] at h3
    exact .inr (hm.2 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))))
  · exact absurd ql h

/-- **A price is at most `.05`**: `(sin θ - sin (θ - π / 21)) / 3 ≤ π / 63`. -/
theorem wt_up (c3 : (palette col).card = 3) (e : Fin 7 ≃ Fin 7) (j : Fin 7) : SevenOddSink.wt 7 (palette col).card e j ≤ 1 / 20 := by
  have key : ∀ θ : ℝ, Real.sin θ - Real.sin (θ - Real.pi / 21) ≤ Real.pi / 21 := fun θ => by
    rw [Real.sin_sub_sin, show (θ - (θ - Real.pi / 21)) / 2 = Real.pi / 42 by ring]
    have h0 := Real.pi_pos
    have h1 := Real.sin_le (x := Real.pi / 42) (by positivity)
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 42) (by positivity) (by linarith)
    have h4 := Real.cos_le_one ((θ + (θ - Real.pi / 21)) / 2)
    nlinarith [mul_nonneg h3 (sub_nonneg.2 h4)]
  rw [c3]
  unfold SevenOddSink.wt SevenOddTwo.cost
  rw [show Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = Real.pi / 21 by norm_num]
  linarith [key (ang 7 3 0 (((e j : ℕ) : ℝ) - half 7) 3), Real.pi_lt_d2]

/-- **The price of an outermost column is at most `.016`.** -/
theorem wt_out (c3 : (palette col).card = 3) (hO : Oc e j) : SevenOddSink.wt 7 (palette col).card e j ≤ 16 / 1000 := by
  have hu : |((e j : ℕ) : ℝ) - half 7 - 0| = 3 := by
    unfold half
    rcases hO with h | h <;> rw [h] <;> norm_num
  have ha : ang 7 3 0 (((e j : ℕ) : ℝ) - half 7) 3 = 9 * (Real.pi / 21) := by
    unfold ang; rw [hu]; push_cast; ring
  rw [c3]
  unfold SevenOddSink.wt SevenOddTwo.cost
  rw [show Real.pi / (((7 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = Real.pi / 21 by norm_num, ha, Real.sin_sub_sin, show (9 * (Real.pi / 21) - (9 * (Real.pi / 21) - Real.pi / 21)) / 2 = Real.pi / 42 by ring,
    ← Real.sin_pi_div_two_sub, show Real.pi / 2 - (9 * (Real.pi / 21) + (9 * (Real.pi / 21) - Real.pi / 21)) / 2 = 4 * (Real.pi / 42) by ring]
  have h0 := Real.pi_pos
  have h1 := Real.sin_le (x := Real.pi / 42) (by positivity)
  have h2 := Real.sin_le (x := 4 * (Real.pi / 42)) (by positivity)
  have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 4 * (Real.pi / 42)) (by positivity) (by linarith)
  have h4 := mul_le_mul h1 h2 h3 (by positivity : 0 ≤ Real.pi / 42)
  have h5 := Real.pi_lt_d2
  have h6 : Real.pi * Real.pi ≤ 3.15 * 3.15 := mul_le_mul h5.le h5.le h0.le (by norm_num)
  norm_num at h6
  nlinarith

/-- A follower outside the outermost columns. -/
theorem inner_two (C : Fix col x y e l) (hj : j ≠ l) (h : ¬ Oc e j) : |(x j).1| ≤ 2 := by
  rw [SevenOddWrongCalls.col_seven C hj]
  have h7 := (e j).isLt
  unfold Oc at h
  push Not at h
  have h1 : (1 : ℝ) ≤ ((e j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (e j : ℕ))
  have h2 : ((e j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : (e j : ℕ) ≤ 5)
  rw [abs_le]; constructor <;> linarith

/-- **A low target below its right row, and a follower that nobody has paid for**: `sk_last` with a free choice of the paid followers `P'`.  `SevenOddSink.Sk` allows a paid follower to be above its row, so a follower that has not been called
may be put into `P'` as long as the prices of `P'` stay below `.0681`; the height of the state is then up to `.0681` above `V`. -/
theorem sk_pay {η : ℝ} (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h0 : (x l).1 = 0) (ql : q = l) (hm : (x l).2 = V ∧ ((y l).1 = 0 → (y l).2 = V)) (hyl : V - 1 / 3 ≤ (y l).2)
    (ha : a ≠ l) (haP : a ∈ P) (hx : (x a).2 ≤ rowOf col V a) (hy : (y a).2 < rowOf col V a) (P' : Finset (Fin 7)) (hl' : ∀ j ∈ P', j ≠ l) (hO' : ∀ j ∈ P', Oc e j → rowOf col V j ≤ (y j).2)
    (ho : ∀ j, j ≠ l → j ≠ a → j ∉ P' → Dn col x y V j) (hS : ∑ j ∈ P', SevenOddSink.wt 7 (palette col).card e j ≤ η) (hη : η ≤ 681 / 10000)
    (F : SevenOddSink.FewPaid 7 (palette col).card e l η P') (N : SevenOddMates.InnPaid 7 (palette col).card e l η P') :
    ∃ v η P', (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ (0 ≤ η ∧ η ≤ 681 / 10000) ∧ SevenOddSink.Sk col x y e l v η V a P' l ∧ SevenOddMates.Km col x y e l V a l ∧
      SevenOddSink.FewPaid 7 (palette col).card e l η P' ∧ SevenOddMates.InnPaid 7 (palette col).card e l η P' := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have kk : ((palette col).card : ℝ) = 3 := by rw [c3]; norm_num
  have a0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
  have e0 : 0 ≤ η := (Finset.sum_nonneg fun j hj => (SevenOddSink.wt_pos C (hl' j hj)).le).trans hS
  have hv : V + η - η = V := by ring
  have fo := I.fo
  have rd : SevenOddSink.Rd col x y l V ∧ (y l).2 ≤ V := by
    rcases lead_why I C h0 ql hm with ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2⟩ | h
    · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
      have q1 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [b1]; unfold onWay; simp only; ring
      have q2 : t = 0 := (mul_eq_zero.1 (q1.symm.trans h0)).resolve_right c4
      exact ⟨.inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', b1, b2, fun h => absurd (q2.symm.trans h) zero_ne_one⟩), (C.ray hg t0' t1' b2).2.2.1⟩
    · exact ⟨.inr (.inr ⟨h0, by rw [h, hm.1], .inr (h.trans hm.1.symm)⟩), h.le⟩
  refine ⟨V + η, η, P', ⟨by linarith, by linarith⟩, ⟨e0, hη⟩, ?_, ?_, F, N⟩
  · refine ⟨e0, by linarith, ?_, ⟨by linarith, by linarith⟩, fun j hj => ?_, ⟨hm.1.le, rd.2⟩, fun _ => ⟨by linarith [hm.1], hyl⟩, by rw [row_eq] at hx; exact hx, fun j j1 _ => .inl (fo j j1).2.1,
      fun j j1 j2 _ j4 => .inr (ho j j1 j2 j4), hl', by linarith, .inl ⟨rfl, rd.1⟩⟩
    · rw [hv]
      rw [row_eq] at hx hy
      refine ⟨ha, by linarith [hr a], hy, fun j hj => ?_, fun j hj => ?_, ?_, ?_, by rw [h0, zero_mul], fun _ => .inl ⟨by linarith [hm.1], by linarith⟩⟩
      · obtain ⟨f1, f2, f3⟩ := fo j hj
        rw [kk]; constructor <;> linarith
      · obtain ⟨f1, f2, f3⟩ := fo j hj
        rw [kk]; constructor <;> linarith
      · rw [kk, hm.1]; constructor <;> linarith
      · rw [kk]; constructor <;> linarith [rd.2]
    · obtain ⟨f1, f2, f3⟩ := fo j hj
      rw [kk]; exact ⟨⟨by linarith, f3⟩, by linarith, by linarith⟩
  · refine ⟨fun _ => hm, fun h => absurd h0 h, fun h => absurd rfl h, fun j j1 j2 _ => ⟨fun hO => ?_, fun h3 => ?_⟩⟩
    · rw [← row_eq]
      by_cases hj : j ∈ P'
      · exact hO' j hj hO
      · obtain ⟨h, h'⟩ := ho j j1 j2 hj
        rw [h, h']
    · refine (I.lw j j1 (by rw [ql]; exact j1) h3).resolve_right fun ⟨_, h⟩ => ?_
      have h6 := Finset.single_le_sum (f := fun j => SevenOddSink.wt 7 (palette col).card e j) (s := P.erase j) (fun i hi => (SevenOddSink.wt_pos C fun h => I.nl (h ▸ Finset.mem_of_mem_erase hi)).le)
        (Finset.mem_erase.2 ⟨Ne.symm j2, haP⟩)
      have h7 := SevenOddWrongCalls.wt_mid c3 C ha (I.no a haP)
      norm_num at h h6 h7
      linarith

/-- **Two paid followers, one of them next to the middle column, lower the level by more than `.0769`.** -/
theorem pay_two {p : Fin 7} (I : Acc col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) (hp : p ∈ P) (hN : Nx e p) (ha : a ∈ P) (hne : a ≠ p) : V ≤ ρ - 769 / 10000 := by
  have h1 := Finset.add_sum_erase P (fun j => SevenOddSink.wt 7 (palette col).card e j) hp
  have h2 := Finset.single_le_sum (f := fun j => SevenOddSink.wt 7 (palette col).card e j) (s := P.erase p) (fun i hi => (SevenOddSink.wt_pos C fun h => I.nl (h ▸ Finset.mem_of_mem_erase hi)).le)
    (Finset.mem_erase.2 ⟨hne, ha⟩)
  have h3 := SevenOddWrongCalls.wt_near c3 (e := e) hN
  have h4 := SevenOddWrongCalls.wt_mid c3 C (fun h => I.nl (h ▸ ha)) (I.no a ha)
  have h5 := I.pay
  norm_num at h2 h3 h4
  linarith

end seven

/-! ## Along the run -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ : ℕ}

/-- `Sid` for a world of seven robots, without the numeral `7` in the types. -/
def SidAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ a, a ≠ l → (tgt r α c t a).2 < ρ - 1 / 10 → rowOf w.1.col ρ a < (plc r α c t a).2 →
    (∀ j, j ≠ l → |(plc r α c t j).1| < |(plc r α c t a).1| → (plc r α c t j).2 ≤ rowOf w.1.col ρ j) ∧
    (|(plc r α c t a).1| = 1 → 0 < (plc r α c t l).1 * (plc r α c t a).1 ∧ Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧
      (|(plc r α c t l).1| < 2 / 5 → (plc r α c t l).2 < ρ - 1 / 10 + |(plc r α c t l).1| / 4))

/-- `Md` for a world. -/
def MdAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (l : Fin w.1.n) (V : ℝ) (P : Finset (Fin w.1.n)) (t : ℕ) : Prop :=
  (plc r α c t l).1 = 0 → ((plc r α c t l).2 = V ∧ ((tgt r α c t l).1 = 0 → (tgt r α c t l).2 = V)) ∨ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (tgt r α c t j).2

/-- **The account together with `Sid` and `Md`**, along every run after an `Entry`, as long as the run has not been over or in the final phase **before** the time `t`; so it still holds at the first time of `LastPhase`. -/
theorem account_more (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (SidAt r α c ρ l t ∧ ∃ V P q k, Acc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k (fun _ => False) ∧ MdAt r α c ρ l V P t)) := by
  obtain ⟨e, H⟩ := SevenOddWrongCalls.account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have hn : 5 ≤ 7 := by decide
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  refine ⟨e, fun t ht => ⟨(H t ht).1, ?_⟩⟩
  suffices h : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) ∨ (Sid col (plc r α c t) (tgt r α c t) l ρ ∧ ∃ V P q k, Acc col (plc r α c t) (tgt r α c t) e l ρ V P q k (fun _ => False) ∧ Md (plc r α c t) (tgt r α c t) l ρ V P) from h
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := (H t₀ le_rfl).1
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    have d1 : (plc r α c t₀ l).2 = ρ := (D.lead l C.hl).1
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    have hx1 : tgt r α c t₀ l = plc r α c t₀ l := hx1
    have hx2 : |(plc r α c t₀ l).1| < 2 / 5 := hx2
    refine ⟨fun a ha h1 => absurd h1 (not_lt.2 (df a ha).1), ρ, ∅, l, 0, ⟨by linarith, by simp, by simp, by simp, by simp, fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1, fun _ h => h.elim,
      by rw [hx1, d1]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hx1, d1]; constructor <;> linarith), fun _ => .inl (by rw [hx1]; exact hx2), .inl ⟨rfl, ?_⟩,
      fun j hj _ _ => .inl (by linarith [df j hj])⟩, fun _ => .inr fun j j1 _ => (df j j1).1⟩
    by_cases h0 : (plc r α c t₀ l).1 = 0
    · exact .inr (.inr (.inl ⟨h0, by rw [hx1], .inr (by rw [hx1])⟩))
    · exact .inl ⟨h0, by rw [hx1]; exact Out.self h0⟩
  | succ t ht ih =>
    have mono : (∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)) → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun ⟨u, u1, u2, h⟩ => ⟨u, u1, by omega, h⟩
    rcases ih with h | ⟨S, V, P, q, k, I, D⟩
    · exact .inl (mono h)
    have C := (H t ht).1
    have C' := (H (t + 1) (by omega)).1
    by_cases hW : ∃ h, WaitAt 7 (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C hW)))⟩
    have fin : LastPhase col (plc r α c t) l → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun h => ⟨t, ht, by omega, .inr h⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨S.move I C h3 C', V, P, q, k, I.move C h3 C', D.move I C h3⟩
    · rw [h3]
      rcases look_md D I C c3 hW h1 h4 hT (B' := fun _ => False) fun _ h => h.elim with h | h
      · exact .inl (fin h)
      by_cases hi : i = l
      · subst hi
        exact .inr ⟨S.lead I C c3 hW h1 h4 hT, h⟩
      · exact (S.foll I C c3 hW hi h1 h4 hT).imp fin fun h' => ⟨h', h⟩

/-- **What is left at the first time of `LastPhase`**, for the level `V` and the follower `i` outside the pattern.  (1) All followers but `i` rest on their rows, and `i` is above its row on its way to a target more than `1/10` below `V`; it is
next to the middle column and at most on its row for `ρ`, or two columns out, and then `V` is at least `.0769` below `ρ`.  (2) `i` has a target below `V` but not below `ρ - 1/10`; two other followers `a` and `b` have targets below their rows, by no more than
that of `i` is below `V`; the others rest on their rows; `i`, `a` and `b` are outside the outermost columns, and `V` is at least `.0769` below `ρ`. -/
def LeftLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ V : ℝ) (l i : Fin w.1.n) (t : ℕ) : Prop :=
  (i ≠ l ∧ (∀ j, j ≠ l → j ≠ i → Dn w.1.col (plc r α c t) (tgt r α c t) V j) ∧ rowOf w.1.col V i < (plc r α c t i).2 ∧ (tgt r α c t i).2 < V - 1 / 10 ∧
    V ≤ ρ - 319 / 10000 ∧ |(plc r α c t i).1| ≤ 2 ∧ (|(plc r α c t i).1| = 1 → (plc r α c t i).2 ≤ rowOf w.1.col ρ i) ∧ (|(plc r α c t i).1| ≠ 1 → V ≤ ρ - 769 / 10000)) ∨
  (i ≠ l ∧ ρ - 1 / 10 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < V ∧ V ≤ ρ - 769 / 10000 ∧ |(plc r α c t i).1| ≤ 2 ∧ ∃ a b, a ≠ b ∧ (∀ j, j ≠ l → j ≠ i → j ≠ a → j ≠ b → Dn w.1.col (plc r α c t) (tgt r α c t) V j) ∧
    ∀ j, j = a ∨ j = b → j ≠ l ∧ j ≠ i ∧ |(plc r α c t j).1| ≤ 2 ∧ (tgt r α c t j).2 < rowOf w.1.col V j ∧ rowOf w.1.col (tgt r α c t i).2 j ≤ (tgt r α c t j).2)

/-- **From the first `LastPhase` to the end**, but for the states `LeftLast`.  Seven robots, three colours, a leader of any rank: `t` is the first time since `t₀` at which the run is over or in the final phase, and it is in the final
phase.  Then there is a level `V` within `1/10` of the row such that within `time 7 (δ / α)` epochs all is over or at rest, or the state at `t` is one of `LeftLast`. -/
theorem after_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) {t : ℕ} (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ V i, (ρ - 1 / 10 ≤ V ∧ V ≤ ρ) ∧ (LeftLast r α c ρ V l i t ∨
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T) := by
  obtain ⟨e, H⟩ := account_more hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, h | ⟨S, V, P, q, k, I, D⟩⟩ := H t ht
  · obtain ⟨u, u1, u2, h⟩ := h
    exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three c3.ge
  have hn : 5 ≤ 7 := by decide
  obtain ⟨e₀, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hEn.framed
  have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed t (hs.trans ht)
  have hl' : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t (hs.trans ht)) hl
  obtain ⟨h0, i, M, hP⟩ := hL
  have hlv := I.lv
  have hρ := I.top C
  have hr1 := rr_one col
  obtain ⟨ql, hM, hrow⟩ := last_rows I S C c3 h0 hP
  -- an unpaid follower of the pattern
  obtain ⟨j₀, a1, a2, -, a4⟩ := I.pin C c3 i
  have d0 := hrow j₀ a1 a2 a4
  have low0 : (tgt r α c t j₀).2 < ρ - 1 / 10 := by
    have := d0.2
    rw [d0.1, this, row_eq]; linarith [hr1 j₀]
  have hm := (D h0).resolve_right fun h => absurd (h j₀ a1 a4) (not_le.2 low0)
  have hyl := ((I.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => absurd (h j₀ a1 (by rw [ql]; exact a1) a4) (not_le.2 low0)).2
  -- the two ends
  have finish : ∀ a, (∃ v η P', (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ (0 ≤ η ∧ η ≤ 681 / 10000) ∧ SevenOddSink.Sk col (plc r α c t) (tgt r α c t) e l v η V a P' l ∧ SevenOddMates.Km col (plc r α c t) (tgt r α c t) e l V a l ∧
      SevenOddSink.FewPaid 7 (palette col).card e l η P' ∧ SevenOddMates.InnPaid 7 (palette col).card e l η P') →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun a h => by
    obtain ⟨v, η, P', hv, ⟨e1, e2⟩, J, K, F, N⟩ := h
    refine ⟨v, hv, fun T hE => ?_⟩
    by_contra hno
    obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr (show Odd 7 by decide) hn h2 hFr hl' hno
    obtain rfl := fix_one C (G.fix le_rfl)
    by_cases hr3 : rr col l < (palette col).card
    · refine SevenOddSink.sk_soon hno G c3.ge F (.inl hr3) J (epochs_fewer hE ?_)
      change SevenOddSink.time 7 (δ / α) ≤ SevenOddRank.time 7 (δ / α)
      unfold SevenOddSink.time SevenOddRank.time SevenOddRank.top
      have : 4 ≤ SevenOddShort.cap (δ / α) := by unfold SevenOddShort.cap; omega
      omega
    · have hr3 := le_antisymm (rk_le (palette col) (col l)) (not_lt.1 hr3)
      exact SevenOddMates.sk_mates_of hno G e2 F N rfl c3 (hr3.trans c3) J K hE
  have far : ∀ a u, a ≠ l → (ρ - 1 / 10 ≤ u ∧ u ≤ V) → (plc r α c t a).2 ≤ rowOf col V a → (tgt r α c t a).2 < rowOf col u a →
      (∀ j, j ≠ l → j ≠ a → j ∉ P → (u ≤ (plc r α c t j).2 ∧ u ≤ (tgt r α c t j).2) ∨ Dn col (plc r α c t) (tgt r α c t) V j) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun a u ha hu hx hy ho => by
    obtain ⟨v, η, P', hv, h⟩ := sk_last I C c3 h0 ql hm hyl ha hu hx hy ho
    exact finish a ⟨v, η, P', ⟨hv.1, by linarith [hv.2]⟩, h⟩
  have near : (∀ j, j ≠ l → j ≠ i → Dn col (plc r α c t) (tgt r α c t) V j) → (i ≠ l → V - 1 / 10 ≤ (tgt r α c t i).2 ∨ Dn col (plc r α c t) (tgt r α c t) V i) →
      (tgt r α c t l = plc r α c t l ∨ ∃ f, f ≠ l ∧ V - 1 / 10 ≤ (tgt r α c t f).2) →
      ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun g1 g2 g3 => by
    refine ⟨V, ⟨hlv, by linarith⟩, fun T hE => ?_⟩
    by_contra hno
    obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr (show Odd 7 by decide) hn h2 hFr hl' hno
    obtain ⟨p, g, p1, p2, q1, q2, hne⟩ := two_in C c3 i
    have crew : SevenOddHeld.Three3 col l (fun j => j ≠ l ∧ j ≠ i) := by
      refine ⟨fun _ h => h.1, fun f g => ?_, p, g, ⟨p1, p2⟩, ⟨q1, q2⟩, hne⟩
      have : (({l, i, f, g} : Finset (Fin 7))).card < (Finset.univ : Finset (Fin 7)).card := lt_of_le_of_lt Finset.card_le_four (by decide)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, ⟨hj.1, hj.2.1⟩, hj.2.2⟩
    have G' : SevenOddHeld.Going r α c V e' l (fun j => j ≠ l ∧ j ≠ i) t T := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, crew, G.goes⟩
    refine G'.short (in_last I C c3 h0 ql hm hyl g1 g2 g3) (epochs_fewer hE ?_)
    unfold SevenOddRank.time; omega
  refine ⟨V, i, ⟨hlv, hρ⟩, ?_⟩
  have inP : ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 j3 => I.gd j j1 (by rw [ql]; exact j1) j3
  have xrow : ∀ j, j ≠ l → j ≠ i → (plc r α c t j).2 ≤ rowOf col V j := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2]
  have dn : ∀ j, j ≠ l → (plc r α c t j).2 ≤ rowOf col V j → rowOf col V j ≤ (tgt r α c t j).2 → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 g1 g2 =>
    ⟨Prod.ext (C.yx j1) (le_antisymm (I.fo j j1).2.1 (g1.trans g2)), le_antisymm g1 (g2.trans (I.fo j j1).2.1)⟩
  by_cases hA : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf col V a
  · obtain ⟨a, b1, b2, b3⟩ := hA
    by_cases hi : i ≠ l ∧ i ∉ P ∧ (tgt r α c t i).2 < V ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V i
    · obtain ⟨c1, c2, c4, c5⟩ := hi
      have c6 := (inP i c1 c2).resolve_right c5
      by_cases hy : ∃ a, a ≠ l ∧ a ≠ i ∧ (tgt r α c t a).2 < rowOf col (tgt r α c t i).2 a
      · obtain ⟨a, b1, b2, hy⟩ := hy
        refine .inr (far a _ b1 ⟨c6, c4.le⟩ (xrow a b1 b2) hy fun j j1 j2 j3 => ?_)
        by_cases hj : j = i
        · rw [hj]; exact .inl ⟨(I.fo i c1).2.1, le_rfl⟩
        · exact .inr (hrow j j1 hj j3)
      push Not at hy
      have nd : ∀ j, j ≠ l → j ≠ i → ¬ Dn col (plc r α c t) (tgt r α c t) V j → j ∈ P ∧ (tgt r α c t j).2 < rowOf col V j := fun j j1 j2 h =>
        ⟨by_contra fun h' => h (hrow j j1 j2 h'), not_le.1 fun h' => h (dn j j1 (xrow j j1 j2) h')⟩
      have haP := (nd a b1 b2 fun d => by rw [d.1, d.2] at b3; exact lt_irrefl _ b3).1
      have cP : P.card ≤ 2 := I.card_two C c3
      have hiO : Oc e i → rowOf col V i ≤ (tgt r α c t i).2 := fun _ => by rw [row_eq]; linarith [hr1 i]
      by_cases hb : ∃ b, b ≠ l ∧ b ≠ i ∧ b ≠ a ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V b
      · obtain ⟨b, d1, d2, d3, d4⟩ := hb
        obtain ⟨dP, dl⟩ := nd b d1 d2 d4
        have hP2 : ∀ j ∈ P, j = a ∨ j = b := fun j hj => by
          by_contra h
          push Not at h
          have h3 : ({a, b, j} : Finset (Fin 7)).card ≤ P.card := Finset.card_le_card fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          rw [Finset.card_eq_three.2 ⟨a, b, j, Ne.symm d3, Ne.symm h.1, Ne.symm h.2, rfl⟩] at h3
          omega
        have others : ∀ j, j ≠ l → j ≠ i → j ≠ a → j ≠ b → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 j2 j3 j4 => by
          by_contra h
          exact (hP2 j (nd j j1 j2 h).1).elim j3 j4
        obtain ⟨p, hp, hN⟩ := I.nr ⟨a, haP⟩
        by_cases hO : Oc e i
        · right
          have go : ∀ a, a ≠ l → a ≠ i → a ∈ P → (tgt r α c t a).2 < rowOf col V a → a ≠ p → p ≠ l → p ≠ i → (∀ j, j ≠ l → j ≠ i → j ≠ a → j ≠ p → Dn col (plc r α c t) (tgt r α c t) V j) →
              ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 7 / 100) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time 7 (δ / α)) t T → Soon r α c (v * α) t T := fun a a1 a2 aP a3 _ p1 p2 ho => by
            have hpm : p ∈ ({i, p} : Finset (Fin 7)) := by simp
            refine finish a (sk_pay I C c3 h0 ql hm hyl a1 aP (xrow a a1 a2) a3 {i, p} (fun j hj => ?_) (fun j hj hO' => ?_) (fun j j1 j2 j3 => ?_) (η := 681 / 10000) ?_ le_rfl
              (SevenOddPastPhase.few_near c3 C hpm hN) (SevenOddPastPhase.inn_near c3 C hpm hN))
            · rcases Finset.mem_insert.1 hj with h | h
              · rw [h]; exact c1
              · rw [Finset.mem_singleton.1 h]; exact p1
            · rcases Finset.mem_insert.1 hj with h | h
              · rw [h]; exact hiO hO
              · rw [Finset.mem_singleton.1 h] at hO'; exact absurd hO' (I.no p hp)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at j3
              exact ho j j1 j3.1 j2 j3.2
            · rw [Finset.sum_pair (Ne.symm p2)]
              linarith [wt_out c3 (j := i) (e := e) hO, wt_up c3 e p]
          rcases hP2 p hp with h | h
          · rw [← h] at b1 b2 d3 others
            exact go b d1 d2 dP dl d3 b1 b2 fun j j1 j2 j3 j4 => others j j1 j2 j4 j3
          · rw [← h] at d1 d2 d3 others
            exact go a b1 b2 haP b3 (Ne.symm d3) d1 d2 others
        · refine .inl (.inr ⟨c1, c6, c4, ?_, inner_two C c1 hO, a, b, Ne.symm d3, others, fun j hj => ?_⟩)
          · rcases hP2 p hp with h | h
            · exact pay_two I C c3 hp hN dP (by rw [h]; exact d3)
            · exact pay_two I C c3 hp hN haP (by rw [h]; exact Ne.symm d3)
          · rcases hj with rfl | rfl
            · exact ⟨b1, b2, inner_two C b1 (I.no _ haP), b3, hy _ b1 b2⟩
            · exact ⟨d1, d2, inner_two C d1 (I.no _ dP), dl, hy _ d1 d2⟩
      · push Not at hb
        refine .inr (finish a (sk_pay I C c3 h0 ql hm hyl b1 haP (xrow a b1 b2) b3 {i} (fun j hj => ?_) (fun j hj hO' => ?_) (fun j j1 j2 j3 => hb j j1 (fun h => j3 (Finset.mem_singleton.2 h)) j2) (η := 3 / 50) ?_
          (by norm_num) ((SevenOddSink.dear_seven rfl c3 C).few _) (SevenOddMates.inn_seven C rfl c3 _)))
        · rw [Finset.mem_singleton.1 hj]; exact c1
        · rw [Finset.mem_singleton.1 hj] at hO' ⊢; exact hiO hO'
        · rw [Finset.sum_singleton]; linarith [wt_up c3 e i]
    · refine .inr (far a V b1 ⟨hlv, le_rfl⟩ (xrow a b1 b2) b3 fun j j1 j2 j3 => ?_)
      by_cases hj : j = i
      · subst hj
        by_cases c5 : Dn col (plc r α c t) (tgt r α c t) V j
        · exact .inr c5
        · have : V ≤ (tgt r α c t j).2 := not_lt.1 fun h => hi ⟨j1, j3, h, c5⟩
          exact .inl ⟨this.trans (I.fo j j1).2.1, this⟩
      · exact .inr (hrow j j1 hj j3)
  push Not at hA
  have hd : ∀ j, j ≠ l → j ≠ i → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 j2 => dn j j1 (xrow j j1 j2) (hA j j1 j2)
  by_cases hi : i ≠ l ∧ ¬ Dn col (plc r α c t) (tgt r α c t) V i
  · obtain ⟨c1, c2⟩ := hi
    by_cases c3' : V - 1 / 10 ≤ (tgt r α c t i).2
    · exact .inr (near hd (fun _ => .inl c3') (.inr ⟨i, c1, c3'⟩))
    by_cases c4 : (plc r α c t i).2 ≤ rowOf col V i
    · exact .inr (far i V c1 ⟨hlv, le_rfl⟩ c4 (not_le.1 fun h => c2 (dn i c1 c4 h)) fun j j1 j2 _ => .inr (hd j j1 j2))
    · have hiP : i ∈ P := by
        by_contra h
        rcases inP i c1 h with h | h
        · linarith
        · exact c2 h
      have hwi := Finset.single_le_sum (f := fun j => SevenOddSink.wt 7 (palette col).card e j) (s := P) (fun j hj => (SevenOddSink.wt_pos C fun h => I.nl (h ▸ hj)).le) hiP
      have hwm := SevenOddWrongCalls.wt_mid c3 C c1 (I.no i hiP)
      have hpay := I.pay
      refine .inl (.inl ⟨c1, hd, not_le.1 c4, not_le.1 c3', ?_, inner_two C c1 (I.no i hiP), fun h1 => ?_, fun h1 => ?_⟩)
      · norm_num at hwi hwm
        linarith
      · by_contra h
        have := ((S i c1 (by linarith [not_le.1 c3']) (not_le.1 h)).2 h1).1
        rw [h0, zero_mul] at this; exact lt_irrefl _ this
      · obtain ⟨p, hp, hN⟩ := I.nr ⟨i, hiP⟩
        refine pay_two I C c3 hp hN hiP fun h => h1 ?_
        rw [SevenOddWrongCalls.col_seven C c1, h]
        rcases hN with h | h <;> rw [h] <;> norm_num
  have hall : ∀ j, j ≠ l → Dn col (plc r α c t) (tgt r α c t) V j := fun j j1 => by
    by_cases hj : j = i
    · subst hj; by_contra h; exact hi ⟨j1, h⟩
    · exact hd j j1 hj
  have hxl : plc r α c t l = (0, V) := Prod.ext h0 hm.1
  by_cases hy0 : (tgt r α c t l).1 = 0
  · exact .inr (near hd (fun h => .inr (hall i h)) (.inl (by rw [hxl]; exact Prod.ext hy0 (hm.2 hy0))))
  · refine .inr ⟨V, ⟨hlv, by linarith⟩, fun T hE => ?_⟩
    by_contra hno
    obtain ⟨e', G⟩ := SevenOddSeveral.going_of hδ hr (show Odd 7 by decide) hn h2 hFr hl' hno
    have G' : SevenOddHeld.Going r α c V e' l (fun j => j ≠ l) t T := ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, G.goes⟩
    rcases rest_mid C c3.ge hall h0 hm.1 (lead_why I C h0 ql hm) with ⟨-, b, J⟩ | ⟨-, p, J⟩
    · refine hno (SevenOddMany.fs_soon G' ⟨le_rfl, by linarith⟩ (.inr J) (epochs_fewer hE ?_))
      change 3 + 8 * (7 * SevenOddShort.cap (δ / α) + 1) ≤ SevenOddRank.time 7 (δ / α)
      unfold SevenOddRank.time SevenOddRank.top
      omega
    · refine hno (SevenOddRank.fp_soon (q := l) (g₁ := l) (g₂ := l) G' ⟨le_rfl, by linarith⟩ (.inl J) (epochs_fewer hE ?_))
      change 8 * (SevenOddRank.top 7 (δ / α) + 1) ≤ SevenOddRank.time 7 (δ / α)
      unfold SevenOddRank.time
      omega

end run

end SevenOddAfterLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
