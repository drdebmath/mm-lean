module

public import MobilityMatters.Survey.Separation.Async.SevenOddLastPhase

/-!
# Seventh revision, seven robots, three colours: a far target in any column, and what is known past the last phase

`SevenOddWrongCalls.soon_view` ends a run from a good view with a far target (more than `3/50` below its row) only if this target is **next to the middle column**, and for a leader of the last rank only if no other follower of the
first rank has a target at the level `- 5/2` or lower.  Task 7569 asks for (1) the end of the run from `LastPhase`, although this phase can be left (`SevenOddLastPhase.last_left`); (2) the end from a far target in a column `±2`; (3) the
case of the low target of a follower of the first rank.

**Results.**  Seven robots, three colours, a leader of any rank.

* `far_end`: **items (2) and (3) in full.**  In a good view under `Ξ`, with the leader at rest, a follower `a` in any column that is not above its row and has a target more than `3/50` below it: the start is over or all robots rest within
  `time 7 (δ / α)` epochs.  Nothing is asked of the column of `a`, of the rank of the leader or of the other targets.  The account `Acc` is assumed **at this time only**, so the theorem also holds after a last phase, as long as there is an
  account.
* `far_view`: the same for a run after an `Entry` that has not been `Ended`; there the account is a theorem.
* `first_high`: **item (3)**.  Beside such an `a` no other follower of the first rank has a target at `Ξ - 5/2` or lower: it does not occur.
* `wide_of_acc`: the state behind both.  It is `SevenOddWider.WideAt` with the margin `3/50`, or with `.0681` if a paid follower stands next to the middle column.

**What this does not say.**  Item (1) is **OPEN**: from `LastPhase` on nothing is proved about the end.  The search below supports the end.  `SevenOddDrain.LooseDrain` stays OPEN, also for `n = 7` and three colours: arrival at a good view with
a far target is not proved.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper.  The
states, the prices and the margins are ours and are not in the paper.

## Why a column `±2` needs a larger margin, and why it is allowed

The level and the prices of the paid followers are together at most the height `ρ` of the row, and an old target is at `ρ - 1/10` or higher.  If `a` is in a column `±2`, its price is only `.0319`.  So beside it the old targets can be
`.1 - .0319 = .0681` below the level before the other call.  `SevenOddSink.Sk` allowed `3/50`, because **any** three followers cost more than `.061` and no more is true (`.0319 + 2 (.01455)`).

But if `a` is in a column `±2` and paid, a follower `p` next to the middle column is paid too (`Acc.nr`).  The proof uses the prices only for sets that contain the paid followers.  With `p` among them three followers cost at least
`.045 + 2 (.01455) = .0741` (`few_near`), and two outside the outermost columns at least `.045 + .0319 = .0769` (`inn_near`).  For this the hypothesis `Dear` of `SevenOddSink`, `SevenOddRank` and `SevenOddMates` was weakened to `FewPaid` and `InnPaid`, which
speak of such sets only; the statements for `3/50` are as before.

## Why a low target of the first rank does not occur beside `a`

A follower of the first rank gets a target at the level `- 5/2` or lower only from a call for the last rank.  The two next signal points on this side belong to the same follower.  So the next call of another one, or the next good view, costs
two steps, at least `.0688` (`SevenOddWrongCalls.deep_call`), and with `.0319` for `a` this is more than `1/10`.  The account has a new field for this (`Acc.lw`).

## The search for item (1), before the proof (evidence, not a proof)

C++, long double with the tolerance `1e-11`, **not exact arithmetic**, the rules of our program written out by hand (the port of task 7521), random asynchronous schedules, stops at the heights that matter, the least move `δ` not enforced; about
3 CPU-minutes.  All starts were **planted**.

* The state of `last_left` before and after `t'` (its heights rounded): 497688 schedules.
* 942724 states with the leader at home under `-1/10`, all others at rest on `-1/10` or on their rows, and one or two called followers, in the columns `±1` and `±2` only, with targets that the prices allow; 215995 came to `LastPhase` before they were over.  It is not checked that
  each such state follows an `Entry`.

From the first `LastPhase` **no schedule took more than 2 completed epochs** until it was over or all robots were at rest, also when the phase was left; less than 1 in 1000 of the first kind and about 1 in 23
of the second were cut after 600 events, with at most 2 epochs completed, so their end was not seen.  No homecoming
occurred.  Wrongly called followers that were still on their way **inside** the pattern: none, one or two; and at least three followers of the pattern were at rest on their rows.  No cycle was found.

## Status

`World`: `0 < δ`, an admitted run, `n = 7`, three colours.  `Run`: `World`, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`, `t ≥ t₀`, and not `Ended` between `t₀` and `t`.  `Fix`: as in `SevenOddHeld`.
`View`: at `t` the leader rests at a place of a service under `Ξ` (`Srv`), all followers are on `Ξ` or on their rows for `Ξ`, `a ≠ l` **is not above its row** and has a target more than `3/50` below it.

| statement | status | hypotheses |
|---|---|---|
| `few_near`, `inn_near` | PROVED | `Fix`, `n = 7`, three colours, a follower of `P` next to the middle column |
| `wide_of_acc` | PROVED | `n = 7`, three colours, `Fix` and `Acc` at `t`, `View` |
| `far_end` (items (2) and (3)) | PROVED | `World`, an `Entry` at `s ≤ t`, `l` leads at `s`, `Fix` and `Acc` at `t`, `View` |
| `far_view` | PROVED | `Run`, `View` |
| `first_high` (item (3)) | PROVED | `Run`, `View` |
| item (1): from `Acc` at the first time of `LastPhase` the run is `Soon` over or at rest, or a run that is not | OPEN | |
| the end from a good view in which the follower with the far target is still **above** its row | OPEN | |
| arrival from every `Entry`; `SevenOddDrain.LooseDrain` for `n = 7`, three colours | OPEN | |

Limits.  "All robots rest" is said of one moment.  Two colours, other `n` and even teams are not treated.  Import closure: 156 modules of this library with this file.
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

namespace SevenOddPastPhase

open SevenSpan (plc tgt)
open SevenSpanOdd (Srv)
open SevenSpanMid (rr row_eq rr_one Gd)
open SevenOddHeld (Fix)
open SevenOddEnter (Entry Soon)
open SevenOddSink (FewPaid wt wt_eq wt_pos wt_seven)
open SevenOddMates (Oc InnPaid)
open SevenOddWider (WideAt paid paid_eq)
open SevenOddWrongCalls (Acc Nx Ended Had account wt_near wt_mid nx_of col_seven not_mid)
open SevenRowRest (Dropped)

/-! ## A paid follower next to the middle column allows the margin `.0681` -/

section prices

variable {m : ℕ} {x y : Fin 7 → ℝ × ℝ} {col : Fin 7 → Fin m} {e : Fin 7 ≃ Fin 7} {l p : Fin 7} {P : Finset (Fin 7)}

/-- **Three followers, one of them next to the middle column, cost more than `.0681`**: `.045 + 2 (.01455) = .0741`. -/
theorem few_near (c3 : (palette col).card = 3) (C : Fix col x y e l) (hp : p ∈ P) (hN : Nx e p) : FewPaid 7 (palette col).card e l (681 / 10000) P := fun Q hQ hl hc => by
  have h1 := Finset.add_sum_erase Q (fun j => wt 7 (palette col).card e j) (hQ hp)
  have h2 := Finset.card_nsmul_le_sum (Q.erase p) (fun j => wt 7 (palette col).card e j) 0.01455 fun j hj => (wt_seven rfl c3 C (hl j (Finset.mem_of_mem_erase hj))).1
  have h3 : (2 : ℝ) ≤ ((Q.erase p).card : ℝ) := by rw [Finset.card_erase_of_mem (hQ hp)]; exact_mod_cast (by omega : 2 ≤ Q.card - 1)
  have h4 := wt_near c3 (e := e) hN
  rw [nsmul_eq_mul] at h2
  norm_num at h2 h4 ⊢
  linarith

/-- **Two followers outside the outermost columns, together with one next to the middle column, cost more than `.0681`**: `.045 + .0319 = .0769`. -/
theorem inn_near (c3 : (palette col).card = 3) (C : Fix col x y e l) (hp : p ∈ P) (hN : Nx e p) : InnPaid 7 (palette col).card e l (681 / 10000) P := fun Q hQ hl f hf g hg hfg f1 g1 => by
  obtain ⟨h, hh, hne, h1⟩ : ∃ h ∈ Q, h ≠ p ∧ ¬ Oc e h := by
    by_cases h : f = p
    · exact ⟨g, hg, fun h' => hfg (h.trans h'.symm), g1⟩
    · exact ⟨f, hf, h, f1⟩
  have h2 := Finset.add_sum_erase Q (fun j => wt 7 (palette col).card e j) (hQ hp)
  have h3 := Finset.single_le_sum (f := fun j => wt 7 (palette col).card e j) (s := Q.erase p) (fun j hj => (wt_pos C (hl j (Finset.mem_of_mem_erase hj))).le) (Finset.mem_erase.2 ⟨hne, hh⟩)
  have h4 := wt_near c3 (e := e) hN
  have h5 := wt_mid c3 C (hl h hh) h1
  norm_num at h3 h4 h5 ⊢
  linarith

end prices

/-! ## A far target of any follower -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ V : ℝ} {l a q : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {P : Finset (Fin w.1.n)} {B : Fin w.1.n → Prop}
  {s t₀ t T k : ℕ}

/-- **What a far target says about the others.**  The account holds at `t`, all followers are on `Ξ` or on their rows, the leader is at a place of a service under `Ξ`, and `a` has a target more than `3/50` below its row.
Then `a` is in the paid set, in a column `±1` or `±2`; with a set `P₀` of at most one other follower the state is `WideAt`, with the margin `3/50`, or with `.0681` if the follower in `P₀` is next to the middle column. -/
theorem wide_of_acc (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (I : Acc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k B)
    (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l)
    (hx : (plc r α c t a).2 ≤ rowOf w.1.col Ξ a) (hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50) :
    ρ - 1 / 10 ≤ Ξ ∧ (∀ j, j ≠ l → j ≠ a → rr w.1.col j = 1 → Ξ - 5 / 2 < (tgt r α c t j).2) ∧
      ∃ P₀ η, WideAt η r α c Ξ l a P₀ t ∧ Ξ + paid r α c P₀ t ≤ ρ ∧ (0 ≤ η ∧ η ≤ 681 / 10000) ∧
        ∀ e', Fix w.1.col (plc r α c t) (tgt r α c t) e' l → FewPaid w.1.n (palette w.1.col).card e' l η P₀ ∧ InnPaid w.1.n (palette w.1.col).card e' l η P₀ := by
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := id hSr
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  obtain ⟨P', ⟨v1, -⟩, hl', hp, hn, hN, -, ho, hlow⟩ := I.view_lowest C c3 hg hG u0 u1 hu
  have ne : ∀ {j}, j ∈ P' → j ≠ l := fun hj h => hl' (h ▸ hj)
  have hr1 := rr_one col a
  have haP : a ∈ P' := by
    by_contra h
    rw [row_eq] at hy
    rcases ho a ha h with h | ⟨h, h'⟩ | ⟨-, h⟩
    · have := SevenOddWrongCalls.few C c3 hl' v1 hp hn hN
      have hv := I.top C
      have hlv := I.lv
      have : Ξ ≤ ρ := by
        have := Finset.sum_nonneg fun j (hj : j ∈ P') => (wt_pos C (ne hj)).le
        linarith
      linarith
    · rw [h, h', row_eq] at hy; linarith
    · rw [row_eq] at h; linarith
  have hl0 : l ∉ P'.erase a := fun h => hl' (Finset.mem_of_mem_erase h)
  have hsum := Finset.add_sum_erase P' (fun j => wt 7 (palette col).card e j) haP
  have hwa := wt_mid c3 C ha (hn a haP)
  have hpd : paid r α c (P'.erase a) t = ∑ j ∈ P'.erase a, wt 7 (palette col).card e j := paid_eq C hl0
  have hS0 := Finset.sum_nonneg fun j (hj : j ∈ P'.erase a) => (wt_pos C (ne (Finset.mem_of_mem_erase hj))).le
  -- the low targets of the first rank
  have low : ∀ j, j ≠ l → j ≠ a → rr col j = 1 → Ξ - 5 / 2 < (tgt r α c t j).2 := fun j j1 j2 j3 => by
    refine (hlow j j1 j3).resolve_right fun h' => ?_
    have h := h'.2
    have := Finset.single_le_sum (f := fun j => wt 7 (palette col).card e j) (s := P'.erase j) (fun i hi => (wt_pos C (ne (Finset.mem_of_mem_erase hi))).le) (Finset.mem_erase.2 ⟨Ne.symm j2, haP⟩)
    norm_num at h this hwa
    linarith
  refine ⟨v1, low, P'.erase a, ?_⟩
  have key : ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 8 → 1 / 10 - wt 7 (palette col).card e a ≤ η → η - ∑ j ∈ P'.erase a, wt 7 (palette col).card e j ≤ 3 / 50 → WideAt η r α c Ξ l a (P'.erase a) t := fun η e0 e1 e2 e3 => by
    refine ⟨hSr, by rw [hyl]; exact ⟨rfl, mul_self_nonneg _, le_rfl⟩, ha, hl0, by rw [hpd]; linarith, hx, by rw [hpd]; linarith, fun j hj => ⟨?_, (I.fo j hj).2.1⟩, fun j j1 j2 j3 => ?_, fun _ j hj j2 => ?_⟩
    · have := (I.fo j hj).1
      have hv : Ξ ≤ V := by
        obtain ⟨-, a1, a2, a3⟩ := C.ray hg u0 u1 hu
        exact (I.level C c3 (i := l) (fun j h _ => hG j h) a1 a2 (by linarith)).2.1
      change row Ξ (palette col).card ≤ _
      rw [c3]; unfold row; push_cast; linarith
    · rcases ho j j1 fun h => j3 (Finset.mem_erase.2 ⟨j2, h⟩) with h | h
      · exact .inl (by rw [hpd]; linarith)
      · exact .inr h
    · have hjP := Finset.mem_of_mem_erase hj
      refine ⟨fun h => absurd (hn j hjP) (not_not.2 ?_), low j (ne hjP) j2⟩
      rw [col_seven C (ne hjP)] at h
      have h1 : (e j : ℕ) < 7 := (e j).isLt
      have : (e j : ℕ) = 0 ∨ (e j : ℕ) = 1 ∨ (e j : ℕ) = 2 ∨ (e j : ℕ) = 3 ∨ (e j : ℕ) = 4 ∨ (e j : ℕ) = 5 ∨ (e j : ℕ) = 6 := by omega
      rcases this with h' | h' | h' | h' | h' | h' | h'
      · exact .inl h'
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · exact .inr h'
  have hle : Ξ + paid r α c (P'.erase a) t ≤ ρ := by rw [hpd]; norm_num at hwa; linarith
  by_cases hNa : Nx e a
  · have h1 := wt_near c3 (e := e) hNa
    norm_num at h1
    exact ⟨3 / 50, key _ (by norm_num) (by norm_num) (by linarith) (by linarith), hle, by norm_num, fun e' C' => ⟨(SevenOddSink.dear_seven rfl c3 C').few _, SevenOddMates.inn_seven C' rfl c3 _⟩⟩
  · obtain ⟨p, hp', hNp⟩ := hN ⟨a, haP⟩
    have hpE : p ∈ P'.erase a := Finset.mem_erase.2 ⟨fun h => hNa (h ▸ hNp), hp'⟩
    have h1 := wt_near c3 (e := e) hNp
    have h2 := Finset.single_le_sum (f := fun j => wt 7 (palette col).card e j) (s := P'.erase a) (fun i hi => (wt_pos C (ne (Finset.mem_of_mem_erase hi))).le) hpE
    norm_num at h1 h2 hwa
    refine ⟨681 / 10000, key _ (by norm_num) (by norm_num) (by linarith) (by linarith), hle, by norm_num, fun e' C' => ?_⟩
    have hN' : Nx e' p := nx_of C' (ne hp') (by rw [col_seven C (ne hp')]; rcases hNp with h | h <;> rw [h] <;> norm_num)
    exact ⟨few_near c3 C' hpE hN', inn_near c3 C' hpE hN'⟩

/-- **From a good view with a far target the run ends in time**, whatever the column of the far target and the rank of the leader.  The account is assumed at the time `t` only: **nothing is asked of the
time before**, also not that the run has not been in the last phase. -/
theorem far_end (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (I : Acc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k B)
    (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l)
    (hx : (plc r α c t a).2 ≤ rowOf w.1.col Ξ a) (hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  obtain ⟨v1, -, P₀, η, W, h1, ⟨h2, h3⟩, h4⟩ := wide_of_acc h7 c3 C I hSr hG hyl ha hx hy
  have hn : 5 ≤ w.1.n := by omega
  have k3 := c3.ge
  have p0 := SevenOddWider.paid_nonneg C W.nl
  obtain ⟨e', hce⟩ := SevenRowRest.cells_run hδ hr hn (SevenOddSink.two_of_three k3) hEn.framed
  exact ⟨_, ⟨by linarith, h1⟩, fun T hT => W.soon h2 h3 h4 hδ hr h7 k3 (p2_frame δ hδ w r hr hn (SevenOddSink.two_of_three k3) α c s hEn.framed t hs)
    (Settle.same_lead hn (hce s le_rfl) (hce t hs) hl) hT⟩

/-- **The same along a run after an `Entry`** that has not been over or in the last phase. -/
theorem far_view (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
    (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l)
    (hx : (plc r α c t a).2 ≤ rowOf w.1.col Ξ a) (hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ ∀ T, r.EpochsBetween (SevenOddRank.time w.1.n (δ / α)) t T → Soon r α c (v * α) t T := by
  obtain ⟨e, H⟩ := account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k, I⟩ := hA.resolve_left hE
  exact far_end hδ hr h7 c3 hEn hl (hs.trans ht) C I hSr hG hyl ha hx hy

/-- **Item (3): beside a far target no other follower of the first rank has a target at `Ξ - 5/2` or lower.**  It would have cost `.0688`, and the far target at least `.0319`. -/
theorem first_high (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
    (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (hyl : tgt r α c t l = plc r α c t l) (ha : a ≠ l)
    (hx : (plc r α c t a).2 ≤ rowOf w.1.col Ξ a) (hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50) {j : Fin w.1.n} (hj : j ≠ l) (hja : j ≠ a) (h1 : rr w.1.col j = 1) :
    Ξ - 5 / 2 < (tgt r α c t j).2 := by
  obtain ⟨e, H⟩ := account hδ hr h7 c3 hEn hl hs hD
  obtain ⟨C, hA⟩ := H t ht
  obtain ⟨V, P, q, k, I⟩ := hA.resolve_left hE
  exact (wide_of_acc h7 c3 C I hSr hG hyl ha hx hy).2.1 j hj hja h1

end run

end SevenOddPastPhase
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
