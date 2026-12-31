module

public import MobilityMatters.Survey.Separation.Async.SevenOddWait

/-!
# Seventh revision, seven robots, two colours: after the first signal of the follower that waits

`SevenOddWait.first_signal` says that the first low target of the waiting follower `f` is a signal under a level `L` for which all other followers are good.  This file says what follows such a signal, for the right and for the wrong rank,
**if two other followers rest at that time, `f` is on the level, and points 3 and 4 of `Signal` below hold**.  The general case is open, and so is `SevenOddLeft.LooseTwo`.

**Results.**

* `shown_ends` (any odd `n ≥ 5`, any number of colours, no `Entry`): the leader rests on the signal point of `f` for any rank `k` under `v`, or is on its way out of the circle of the signals; two other followers `a`, `b` rest on `v` or on their
  rows; **the others can have any pending target between the lowest row and their places, also old wrong calls**.  Within **five** epochs the start is over or all robots rest, or `f` is served (`Answered`): it rests on its right row, all others
  are good for `v`, and the leader rests on the signal point.  `f` can be served only if `k` is its right rank.
* `shown_two` (two colours): with `SevenOddFresh.called` the last case is left only if, when `f` is served, **two** other followers are pending, or exactly one, on `v` with a target between its row and `v`.
* `signal_ends`, `wrong_ends`: the same after an `Entry`, for `n = 7`, two colours, while `f` waits and the start is not over.  The bounds on all heights and what the leader does are derived, not assumed.  **A signal for a wrong rank ends the
  run within five epochs, with no exception** (`wrong_ends`): for rank `2` with a signal for rank `1`, and for rank `1` with a signal for rank `2`, the case left out by `SevenOddWait.first_served`.

**Why.**  While the leader rests on the signal point of `f`, no other follower gets a new target (`Shown.foll_look`), and `f` none below the row of the signal.  So after one epoch only `f` is pending, and when it stops, all robots rest.  The leader can
leave before.  `a` and `b` fix the level, so its view is good only if `f` is on its right row and all others are good; else it breaks and leaves the circle for ever (`SevenOddHeld.Ex`), and three epochs are enough (`ex_short`).

After an entry: a new target is at most `5/2` under `f`, a target of the leader at most `17/2` (`Under`); a follower with a partner of its colour reads no last signal (`partner_calm`).  On a ray the leader meets a signal point under the height of `f`
only at the end of the ray of `f` (`SevenOddPrice.Ray.sig`), and it goes home from there only if `f` is on its row (`Course`).  So at the signal it rests or is on its way outwards.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states and the numbers here are ours and are not in the paper.

## Status

`Run` is: `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`, `f ≠ l`, `f` not `Alone`.  `Near f` is: at all times from `s` to the last time of the statement (`t`) `f` is at
most `1/10` lower than at `s`.  `Open` is: the start is not `Over` at any of these times.  `Fix` is the hypothesis on places of `SevenOddHeld`, `Inv` the invariant of `SevenOddCalm`.  `Frame` is: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a
frame at `s`, `l` leads.  `Signal` is: at the time `t` `f` *Looks*, the leader is on the signal point of `f` for the rank `k` (`1` or `2`) under `v`, all other followers are good for `v`, and

1. `f` is on the height `v`;
2. two followers `a ≠ b`, not `l` or `f`, rest;
3. a follower that is the only one of its colour (`Alone`) has no target above its place;
4. if the target of the leader is lower than its place, `a` and `b` are on `v`, not on their rows.

| statement | status | hypotheses |
|---|---|---|
| `Shown.move`, `Shown.foll_look`, `Shown.lead_look` | PROVED | `Shown`, `Fix`, one event; for a *Look* no complete break |
| `partner_calm` | PROVED | `Inv`, `Fix`, two colours, `f` at most `1/10` under `R`, the follower not `Alone` |
| `Under.move`, `lead_under`, `Under.look` | PROVED | `Under`; for a move `f` not `Alone`; for a *Look* `Inv`, `Fix`, two colours, `f` at most `1/10` under `R`, and (`Under.look`) no complete break with the leader under `R` |
| `course_look`, `Course.move`, `Course.signal` | PROVED | `Fix`; for a move `f` does not rise; for `signal` the leader on the signal point of `f` under the height of `f` |
| `shown_step`, `ex_short` | PROVED | `SevenOddHeld.Going` and the state `Shown`, or `Ex` and three epochs |
| `shown_ends` | PROVED | `Frame`, `Shown` or `Ex` at `s`, five epochs; **alternative in the conclusion**: `Answered`, only for the right rank |
| `shown_two` | PROVED | the same, exactly two colours, `5 + SevenOddEqual.time n (δ / α)` epochs; the alternative is `Answered` with two other pending followers, or with exactly one, on `v` with a target between its row and `v` |
| `entry_under`, `under_run`, `course_run` | PROVED | `entry_under`: an `Entry`, odd `n ≥ 5`, `l` leads; `course_run`: `Run`, `Near f` before `t`; `under_run`: also `Open` before `t` |
| `signal_state` | PROVED | `Run`, `Near f`, `Open`, `Signal` |
| `wrong_ends` | PROVED | `Run`, `Near f`, `Open`, `Signal`, `k` not the rank of `f`, five epochs from `t` |
| `signal_ends` | PROVED | `Run`, `Near f`, `Open`, `Signal`, `257` times `epochs` epochs from `t`; the same alternative as in `shown_two` |
| the same without any one of 1, 2, 3, 4 of `Signal` | OPEN | |
| the epoch bound while `f` is never called (item (3) of task 7539) | OPEN, not attempted | |
| `SevenOddLeft.LooseTwo` | OPEN | |

`signal_ends` is about any signal while `f` waits, not only the first one with a low target.  "All robots rest" is said of one moment.

**No search was run for this file**: the statements are proved for every run, and none was in doubt after the proof by hand.  No run is given in which the hypotheses hold or fail, except the next remark.

## Open

1. **Fewer than two other followers rest at the signal**, so at least four of five are on their way.  This is not excluded.  In the run of `SevenOddEntry`, step 2, `a` is called for the wrong rank while the other followers have pending targets of rule
   W, so `wrong_ends` does not apply there.  Then the others can come to a lower level while `f` is on its way, and the leader can show a further signal under that level.
2. `f` lower than the level of the signal (`first_signal` allows this).  Then the bound `5/2` under `f` does not give the lowest row of the level.  `shown_ends` still applies if the bounds are known.
3. After `Answered` with two other old targets, or one that ends between a row and `v`.
4. The epoch bound while `f` is never called; `f` `Alone`; `n = 5` after an entry; three colours or more after an entry.

Import closure: 133 files of `MobilityMatters`, this one included (`SevenOddWait` has 132).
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

namespace SevenOddSignal

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff offs_mid)
open SevenSpanMid (rr row_eq rr_one Gd Mv LastSig)
open SevenMixed (Turn)
open SevenOddHeld (Fix Pin Dn Ex rad rad_eq lev gd_two lead_see event)
open SevenOddFresh (two_or)
open SevenOddPrice (Raised Free foll_low gd_le way_end Ray Way lead_kind)
open SevenOddCalm (Inv Alone wait_look)

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f i a b : Fin n} {z : ℝ × ℝ} {R ρ v : ℝ}

/-- **The leader rests on the signal point of `f`** for the rank `k`, right or wrong, under the level `v`; `f` has its target not below the row of this signal; the followers `a` and `b` rest on `v` or on their rows.  The other followers can have
any pending target between the lowest row and their places (`Base`), also old wrong calls. -/
structure Shown (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f a b : Fin n) (k : ℕ) : Prop where
  ba : SevenOddHeld.Base col x y l v
  fl : f ≠ l
  al : a ≠ l
  bl : b ≠ l
  af : a ≠ f
  bf : b ≠ f
  ab : a ≠ b
  pa : Pin col x y v a
  pb : Pin col x y v b
  rest : y l = x l
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  sg : x l = sig n (palette col).card 0 v (x f).1 k
  tg : row v k ≤ (y f).2

/-- **`f` is served**: it rests on its right row for `v`, all others are good for `v`, and the leader rests on the signal point of `f`, at a place of the service under `v`.  Other followers can still have pending targets. -/
structure Answered (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (f : Fin n) : Prop where
  ba : SevenOddHeld.Base col x y l v
  srv : Srv col x l v
  good : ∀ j, j ≠ l → Gd col x v j
  rowf : (x f).2 = rowOf col v f
  stop : y f = x f
  rest : y l = x l
  sg : x l = signalFor col x 0 v f

/-- A move keeps the state. -/
theorem Shown.move (S : Shown col x y l v f a b k) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) :
    Shown col x' y l v f a b k ∧ ∀ j, y j = x j → y j = x' j := by
  have pin : ∀ {j}, Pin col x y v j → Pin col x' y v j := fun {j} p => by
    have e := h.fix p.1
    exact ⟨by rw [e]; exact p.1, by unfold Gd; rw [e]; exact p.2⟩
  refine ⟨⟨S.ba.move h, S.fl, S.al, S.bl, S.af, S.bf, S.ab, pin S.pa, pin S.pb, by rw [h.fix S.rest]; exact S.rest, S.k1, S.k2, ?_, S.tg⟩,
    fun j hj => by rw [h.fix hj]; exact hj⟩
  rw [h.fix S.rest, C.same C' S.fl]; exact S.sg

/-- **A follower looks**: only `f` can get a new target, and this is not below the row of the signal. -/
theorem Shown.foll_look (S : Shown col x y l v f a b k) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) : Shown col x y' l v f a b k ∧ ∀ j, j ≠ f → y j = x j → y' j = x j := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := C.facts S.fl S.k1 S.k2 S.sg
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl s4 hi hW hL with h | ⟨Ξ, k', k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact ⟨S, fun _ _ h => h⟩
  obtain ⟨c1, c2, c3, -, -⟩ := C.facts hi k1 k2 k3
  obtain ⟨rfl, hkk⟩ := C.dec hi S.fl k1 k2 S.k1 S.k2 k3 S.sg
  subst hkk
  have hv : Ξ = v := lev S.pa.2 (hG a S.al S.af) c3.le c2.le S.ba.xl.2 fun _ => s3.le
  subst hv
  have hk : (k' : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  refine ⟨⟨S.ba.follow hi hy (by unfold row at z2; linarith) z3, hi, S.al, S.bl, S.af, S.bf, S.ab, ⟨by rw [hy a S.af]; exact S.pa.1, S.pa.2⟩,
    ⟨by rw [hy b S.bf]; exact S.pb.1, S.pb.2⟩, by rw [hy l hi.symm]; exact S.rest, k1, k2, k3, z2⟩, fun j hj h => by rw [hy j hj]; exact h⟩

/-- **The leader looks**: it stays; or it leaves the circle of the signals for ever; or `f` is served, and `k` is its right rank. -/
theorem Shown.lead_look (S : Shown col x y l v f a b k) (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    y' = y ∨ Ex col x y' l v f a b ∨ (k = rr col f ∧ Answered col x y l v f) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := C.facts S.fl S.k1 S.k2 S.sg
  by_cases hz : y' l = x l
  · refine .inl (funext fun j => ?_)
    by_cases hj : j = l
    · rw [hj, hz, S.rest]
    · exact hy j hj
  right
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, V, h1, h2, h3⟩ | K | ⟨hSnd, hSd⟩
  · exact (C.no_home hW S.al S.pa.2 S.ba.xl.2 (fun _ _ => c3.le) h0 h1 h2 h3).elim
  · left
    have hO := K.out c4
    have low : ∀ {j}, j ≠ l → (x j).2 = rowOf col v j → v - 1 / 3 ≤ (y' l).2 := fun {j} hj hd => by
      have : ¬ (y' l).2 < (x l).2 := fun h => by
        have h1 := K.dn (by linarith) h j hj
        rw [row_eq] at hd
        linarith [rr_one col j]
      linarith [not_lt.1 this]
    refine ⟨S.ba.brk S.al hy K, S.fl, S.al, S.bl, S.af, S.bf, S.ab, ⟨by rw [hy a S.al]; exact S.pa.1, S.pa.2⟩, ⟨by rw [hy b S.bl]; exact S.pb.1, S.pb.2⟩,
      c4, hO.mono fun j ⟨hj, _⟩ => ⟨?_, rfl⟩, c1.ge, not_le.1 fun h => hz (rad_eq hO c2 c1 h), fun _ => ⟨k, S.k1, S.k2, S.sg⟩, fun h _ => ⟨c3.le, ?_⟩⟩
    · rcases hj with rfl | rfl
      · exact S.al
      · exact S.bl
    · rcases h with h | h
      · exact low S.al h.2
      · exact low S.bl h.2
  · right
    obtain ⟨-, Ξ, hS⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl c4 hSnd
    obtain ⟨hv, q, hq, t, t0, t1, ht⟩ := C.srv_lev S.al S.bl S.ab S.pa.2 S.pb.2 hS S.ba.xl.2 fun _ _ => c3.le
    subst hv
    obtain ⟨hgd, hSd⟩ := hSd.resolve_left hz
    have hg := hgd Ξ c4 hS
    have one : ∀ {q : Fin n} {t : ℝ}, q ≠ l → 0 ≤ t → rad Ξ (x l) = t ^ 2 / 9 → t = 1 := fun {q t} _ t0 h => by
      rw [c1] at h; nlinarith
    have e1 : t = 1 := one hq t0 (C.ray hq t0 t1 ht).1
    rw [e1, onWay_one] at ht
    obtain ⟨rfl, hk⟩ := C.dec S.fl hq S.k1 S.k2 (rk_pos (mem_palette col q)) (rk_le _ _) S.sg ht
    have hrow : (x f).2 = rowOf col Ξ f := by
      rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ', hG, β, b0, b1, h⟩
      · exact (SevenSpanMid.pat_good C.ho C.hn C.h2 C.tw C.hc C.hl hP hg).2 f S.fl
      obtain ⟨p, p', hp, hp', hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
      obtain rfl := gd_two (hg p hp) (hg p' hp') (hG p hp) (hG p' hp') hne
      rcases h with ⟨h1, -⟩ | ⟨-, g, hg', s, s0, h1, h3⟩ | ⟨h1, -⟩
      · exact absurd h1 c4
      · exfalso
        have es : s = 1 := one hg' s0.le (SevenOddPrice.ray_rad C hg' h1)
        rw [es, onWay_one] at h1
        refine hz ?_
        rw [h3, ← h1]
        unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      · exact h1 f S.fl c4 ht
    refine ⟨hk, S.ba, hS, hg, hrow, Prod.ext (C.yx S.fl) (le_antisymm (S.ba.fo f S.fl).2.1 ?_), S.rest, ht⟩
    have := S.tg
    rw [hk] at this
    rw [hrow]; exact this

/-- **A follower with a partner of its colour reads no last signal**, whichever follower it is, as long as `f` is near the height of the entry. -/
theorem partner_calm (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hi : i ≠ l) (ha : ¬ Alone col l i) : ¬ Raised col x l i := by
  rintro ⟨x0, z, M, k, S, -⟩
  obtain ⟨-, U⟩ := I.level hκ hf h0 hi S
  have two : ∀ {b}, b ≠ l → b ≠ i → rr col b = 2 → R + 3 / 2 ≤ M := fun {b} hb hbi rb => by
    have h1 := (S.pat.1 b ⟨hb, hbi⟩).2
    rw [rb] at h1; push_cast at h1
    by_cases hbf : b = f
    · rw [hbf] at h1; linarith
    · linarith [U.high x0 hb hbf rb]
  have one : ∀ {b}, b ≠ l → b ≠ i → rr col b = 1 → M ≤ R + 5 / 4 := fun {b} hb hbi rb => by
    have h1 := (S.pat.1 b ⟨hb, hbi⟩).1
    rw [rb] at h1; push_cast at h1
    linarith [(I.top b hb).1]
  obtain ⟨j, j1, j2, j3⟩ : ∃ j, j ≠ l ∧ j ≠ i ∧ col j = col i := by
    unfold Alone at ha; push Not at ha; exact ha
  have ej : rr col j = rr col i := by unfold rr; rw [j3]
  obtain ⟨g, g1, g2⟩ : ∃ g, g ≠ l ∧ rr col g ≠ rr col i := by
    obtain ⟨p, q, hp, hq, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
    by_cases h : rr col p = rr col i
    · exact ⟨q, hq, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨p, hp, h⟩
  have g3 : g ≠ i := fun h => g2 (by rw [h])
  rcases two_or hκ i with hi' | hi' <;> rcases two_or hκ g with hg | hg
  · exact g2 (hg.trans hi'.symm)
  · linarith [two g1 g3 hg, one j1 j2 (ej.trans hi')]
  · linarith [one g1 g3 hg, two j1 j2 (ej.trans hi')]
  · exact g2 (hg.trans hi'.symm)

/-- **Bounds from the height of `f`**, not from the height of the entry: every follower and its target are at most `5/2` under `f`, the leader at most `17/2`; a follower with a partner of its colour has no target above its place. -/
structure Under (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l f : Fin n) : Prop where
  foll : ∀ j, j ≠ l → (x f).2 - 5 / 2 ≤ (x j).2 ∧ (x f).2 - 5 / 2 ≤ (y j).2
  lead : (x f).2 - 17 / 2 ≤ (x l).2 ∧ (x f).2 - 17 / 2 ≤ (y l).2
  down : ∀ j, j ≠ l → ¬ Alone col l j → (y j).2 ≤ (x j).2

theorem Under.move (U : Under col x y l f) (hf : f ≠ l) (ha : ¬ Alone col l f) (hm : Mv x y x') : Under col x' y l f := by
  have hd : (x' f).2 ≤ (x f).2 := hm.le le_rfl (U.down f hf ha)
  refine ⟨fun j hj => ?_, ?_, fun j hj h => hm.ge (U.down j hj h) le_rfl⟩
  · have := hm.ge (U.foll j hj).1 (U.foll j hj).2
    constructor <;> linarith [(U.foll j hj).2]
  · have := hm.ge U.lead.1 U.lead.2
    constructor <;> linarith [U.lead.2]

/-- The new target of the leader is at most `17/2` under `f` (as `SevenOddWait.lead_floor`, but from the height of `f`). -/
theorem lead_under (U : Under col x y l f) (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hT : Turn col x l ρ z) : (x f).2 - 17 / 2 ≤ z.2 := by
  have between : ∀ {t : ℝ × ℝ} {β : ℝ}, 0 ≤ β → β ≤ 1 → (x f).2 - 17 / 2 ≤ t.2 → z = partWay (x l) t β → (x f).2 - 17 / 2 ≤ z.2 := fun {t β} b0 b1 h hz => by
    have : z.2 = (x l).2 + β * (t.2 - (x l).2) := by rw [hz]; rfl
    rw [this]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 U.lead.1)]
  obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz, hh⟩ := id hT
  have hA := SevenSpan.pts_iff hQ
  by_cases hH : ∃ H, HomeAt n (pts Q (x l).1) H
  · rcases hs with ⟨-, H, hH', ⟨hu, -⟩ | ⟨-, b', -, -, hs⟩⟩ | ⟨hno, -⟩
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · have h1 := ((SevenSpan.home_iff hA).1 hH').1 f (C.inn hf)
      exact between b0 b1 (by rw [hs]; simp only; linarith) hz
    · exact absurd hH hno
  by_cases hW : ∃ h, WaitAt n (pts Q (x l).1) h
  · rcases hs with ⟨h, -⟩ | ⟨-, ⟨-, h, -, ⟨hu, -⟩ | ⟨-, hs⟩⟩ | ⟨hno, -⟩⟩
    · exact absurd h hH
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · exact between b0 b1 (by rw [hs]; simp only; linarith [U.lead.1]) hz
    · exact absurd hW hno
  have hW' : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun ⟨h, hw⟩ => hW ⟨h - (x l).2, by
    obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw
    exact (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW' hT with ⟨hne, V, h1, h2, h3⟩ | h | ⟨-, h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hg, β, b0, b1, h⟩⟩⟩
  · refine absurd ⟨V - (x l).2, (SevenSpan.home_iff hA).2 ⟨fun j hj => by rw [h1 j ((foll_iff C.ho C.hn C.hc C.hl).1 hj)], fun b j hb => ?_, 0, l, C.hl, hne⟩⟩ hH
    obtain ⟨h4, h5⟩ := C.ld hb
    rw [h4, h5, offs_mid]
    exact ⟨⟨abs_nonneg _, h2⟩, by linarith⟩
  · have := h.ge ((x f).2 - 5 / 2) fun j hj => (U.foll j hj).1
    rw [hκ] at this; push_cast at this
    linarith [this (by linarith [U.lead.1])]
  · rw [h]; exact U.lead.1
  · by_cases x0 : (x l).1 = 0
    · exact absurd hP (I.no_pat C hκ hf h0 x0 M)
    · obtain ⟨β, b0, b1, h⟩ := h x0
      have := (hP.1 f hf).2
      exact between b0 b1 (by simp only; linarith [rr_one col f]) h
  · have hΞ := gd_le (hg f hf)
    rcases h with ⟨-, -, q, hq, h⟩ | ⟨-, q, hq, -, -, -, h⟩ | ⟨-, h⟩
    · linarith [(C.ray hq b0 b1 h).2.1]
    · exact between b0 b1 (by linarith [(C.ray (p := signalFor col x 0 Ξ q) hq zero_le_one le_rfl way_end.symm).2.1]) h
    · exact between b0 b1 (by simp only; linarith) h

/-- **A *Look* keeps the bounds**, unless a complete break is under `R`. -/
theorem Under.look (U : Under col x y l f) (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hN : (∃ h, WaitAt n (Finset.univ.image x) h) → R ≤ (x l).2) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i ρ (y' i)) : Under col x y' l f := by
  by_cases hi : i = l
  · subst hi
    exact ⟨fun j hj => by rw [hy j hj]; exact U.foll j hj, ⟨U.lead.1, lead_under U I C hκ hf h0 hT⟩, fun j hj h => by rw [hy j hj]; exact U.down j hj h⟩
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have top := (I.top f hf).1
  refine ⟨fun j hj => ⟨(U.foll j hj).1, ?_⟩, by rw [hy l fun h => hi h.symm]; exact U.lead, fun j hj h => ?_⟩
  swap
  · by_cases hj' : j = i
    · subst hj'; exact foll_low C hj (partner_calm I C hκ hf h0 hj h) hL
    · rw [hy j hj']; exact U.down j hj h
  by_cases hj' : j = i
  swap
  · rw [hy j hj']; exact (U.foll j hj).2
  subst hj'
  by_cases hw : ∃ h, WaitAt n (Finset.univ.image x) h
  · linarith [(wait_look C hw hj hL).2.2, hN hw]
  by_cases x0 : (x l).1 = 0
  · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl x0 hj hw hL with h | ⟨M, k, S⟩
    · rw [h]; exact (U.foll j hj).1
    · have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ S.k2
      linarith [(I.level hκ hf h0 hj S).1, S.new.1]
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl x0 hj hw hL with h | ⟨Ξ, k, -, k2, -, h3, -, h4, -, h5, -⟩
    · rw [h]; exact (U.foll j hj).1
    · have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ k2
      have hΞ : (x f).2 ≤ Ξ := by
        by_cases h : f = j
        · rw [h]; exact h4
        · exact gd_le (h3 f hf h)
      unfold row at h5
      linarith

/-- **The way of the leader with one clause more than `SevenOddPrice.Way`**: on a ray it does not go home from the signal point of `f` itself while `f` is on the level of the ray. -/
def Course (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l f : Fin n) (z : ℝ × ℝ) : Prop :=
  Free x l z ∨ ((x f).2 ≤ (x l).2 ∧ (x f).2 ≤ z.2) ∨ ∃ Ξ q t t', (x f).2 ≤ Ξ ∧ Ray col x l z Ξ q t t' ∧ (t ≤ t' ∨ t < 1 ∨ q ≠ f ∨ (x f).2 < Ξ)

theorem Course.way (h : Course col x l f z) : Way col x l f z :=
  h.imp_right fun h => h.imp_right fun ⟨Ξ, q, t, t', h1, h3, _⟩ => ⟨Ξ, q, t, t', h1, h3⟩

theorem course_look (C : Fix col x y e l) (hf : f ≠ l) (hT : Turn col x l ρ z) : Course col x l f z := by
  rcases lead_kind C hT with h | ⟨Ξ, hg, h | ⟨q, t, t', h, h'⟩⟩
  · exact .inl h
  · have h1 := gd_le (hg f hf)
    exact .inr (.inl ⟨h1.trans h.high.1, h1.trans h.high.2⟩)
  · refine .inr (.inr ⟨Ξ, q, t, t', gd_le (hg f hf), h, ?_⟩)
    rcases h' with h' | ⟨-, h'⟩
    · exact .inl h'
    rcases h.t1.lt_or_eq with h1 | h1
    · exact .inr (.inl h1)
    by_cases hq : q = f
    · subst hq
      have := h' q hf (by rw [h.at_x, h1, way_end])
      rw [row_eq] at this
      exact .inr (.inr (.inr (by linarith [rr_one col q])))
    · exact .inr (.inr (.inl hq))

theorem Course.move {β : ℝ} (h : Course col x l f z) (C : Fix col x y e l) (C' : Fix col x' y' e l) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β)
    (hle : (x' f).2 ≤ (x f).2) : Course col x' l f z := by
  rcases h with h | ⟨h, h'⟩ | ⟨Ξ, q, t, t', hfΞ, h, hc⟩
  · exact .inl (h.move b0 b1 hm)
  · have e2 : (x' l).2 = (x l).2 + β * (z.2 - (x l).2) := by rw [hm]; rfl
    exact .inr (.inl ⟨by rw [e2]; nlinarith, by linarith⟩)
  · refine .inr (.inr ⟨Ξ, q, _, t', hle.trans hfΞ, h.move C C' b0 b1 hm, ?_⟩)
    rcases le_total t t' with ht | ht
    · exact .inl (by nlinarith)
    rcases hc with hc | hc | hc | hc
    · exact .inl (by nlinarith)
    · exact .inr (.inl (by nlinarith))
    · exact .inr (.inr (.inl hc))
    · exact .inr (.inr (.inr (hle.trans_lt hc)))

/-- **A signal under the height of `f` for `f`, right or wrong**: the leader rests, or it is on its way outwards and does not go up. -/
theorem Course.signal (h : Course col x l f z) (C : Fix col x y e l) (hf : f ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 (x f).2 (x f).1 k) : z = x l ∨ (Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2) := by
  obtain ⟨-, c2, -, c4, -⟩ := C.facts hf k1 k2 hs
  rcases h with h | ⟨h, -⟩ | ⟨Ξ, q, t, t', hfΞ, h, hc⟩
  · exact .inr (h.out c4)
  · linarith
  · obtain ⟨h1, h3, -, h4⟩ := h.sig C hf k1 k2 hs hfΞ
    have ht : t ≤ t' := by
      rcases hc with hc | hc | hc | hc
      · exact hc
      · linarith
      · exact absurd h3.symm hc
      · linarith
    left
    rw [h.at_z, h.at_x, h1, le_antisymm h.s1 (h1 ▸ ht)]

end grid

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddHeld (Going ExAt look_turn)
open SevenOddEnter (Entry entry_shape Soon rests_of_units near_of_close)
open SevenOddPrice (entry_fix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v : ℝ} {l f a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {k s t u T : ℕ}
  {A : Fin w.1.n → Prop}

/-- The state at time `t` is `Shown`. -/
abbrev ShownAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f a b : Fin w.1.n) (k t : ℕ) : Prop :=
  Shown w.1.col (plc r α c t) (tgt r α c t) l v f a b k

/-- The state at time `t` is `Answered`. -/
abbrev AnsweredAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  Answered w.1.col (plc r α c t) (tgt r α c t) l v f

/-- **One event.** -/
theorem shown_step (G : Going r α c v e l A s T) (ht : s ≤ t) (hT : t ≤ T) (S : ShownAt r α c v l f a b k t) :
    (ShownAt r α c v l f a b k (t + 1) ∧ ∀ j, j ≠ f → tgt r α c t j = plc r α c t j → tgt r α c (t + 1) j = plc r α c (t + 1) j) ∨
      ExAt r α c v l (t + 1) f a b ∨ (k = rr w.1.col f ∧ AnsweredAt r α c v l f t) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  obtain ⟨-, hW⟩ := G.goes t ht hT S.ba
  unfold ShownAt ExAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    obtain ⟨h, h'⟩ := S.move C h3 C'
    exact .inl ⟨h, fun j _ => h' j⟩
  · rw [h3]
    by_cases hi : i = l
    · subst hi
      rcases S.lead_look C hW h4 hT with h | h | h
      · rw [h]; exact .inl ⟨S, fun _ _ h => h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      exact .inl (S.foll_look C hW hi h1 h4 ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩)

/-- **After the leader has left the circle the run is over or at rest within three epochs.** -/
theorem ex_short (G : Going r α c v e l A s T) (ht : s ≤ t) (E : ExAt r α c v l t f a b) (hE : r.EpochsBetween 3 t T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have rest : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h =>
    (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  obtain ⟨t1, x1, x2, x3⟩ := looks_in e1 l
  have E1 := G.ex_run ht E x1 (by omega)
  have far1 : 1 / 9 < rad v (plc r α c t1 l) := by rw [← rest (by omega) x3]; exact E1.dy
  have h5 : ∀ i, i ≠ l → tgt r α c u2 i = plc r α c u2 i := fun i hi => by
    obtain ⟨t2, z1, z2, z3⟩ := looks_in e2 i
    have E2 := G.ex_run (by omega) E1 (u := t2) (by omega) (by omega)
    exact (G.far_run (by omega) E2 (G.far_run (by omega) E1 far1 (by omega) (by omega)).1 z2.le (by omega)).2 i hi (rest (by omega) z3)
  obtain ⟨t3, z1, z2, z3⟩ := looks_in e3 l
  have E2 := G.ex_run (by omega) E1 (u := u2) (by omega) (by omega)
  have E3 := G.ex_run (by omega) E2 z1 (by omega)
  have f3 := (G.far_run (by omega) E2 (G.far_run (by omega) E1 far1 (by omega) (by omega)).1 z1 (by omega)).2
  refine (G.goes t3 (by omega) (by omega) E3.ba).1 (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi]; exact rest (by omega) z3
  · exact f3 i hi (h5 i hi)

/-- **From a signal to `f`, right or wrong, any odd `n ≥ 5` and any number of colours: within five epochs the start is over or all robots rest, or `f` is served**, and then the signal was for its right rank.  At the time `s` the leader rests on
the signal point (`Shown`) or is on its way out of the circle of the signals (`Ex`). -/
theorem shown_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : ShownAt r α c v l f a b k s ∨ ExAt r α c v l s f a b)
    (hE : r.EpochsBetween 5 s T) :
    Soon r α c (v * α) s T ∨ (k = rr w.1.col f ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ AnsweredAt r α c v l f t ∧ tgt r α c t ≠ plc r α c t) := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hA⟩ := hno
  obtain ⟨e, G⟩ := SevenOddLeft.going_of hδ hr ho hn h2 hFr hl (SevenOddPending.crew_all hn h2 w.2.2.2 l) hno
  have hA : ∀ t, s ≤ t → t ≤ T → ¬ (k = rr w.1.col f ∧ AnsweredAt r α c v l f t) := fun t t1 t2 ⟨h1, h3⟩ =>
    (G.goes t t1 t2 h3.ba).1 (hA h1 t t1 t2 h3)
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u2, e2, e3⟩ := epochs_add 1 (b := 3) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have rest : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i := fun ht h =>
    (look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h).1
  have step : ∀ t, s ≤ t → t ≤ T → ShownAt r α c v l f a b k t ∨ ExAt r α c v l t f a b := fun t h1 h3 => by
    induction t, h1 using Nat.le_induction with
    | base => exact H
    | succ t h1 ih =>
      rcases ih (by omega) with h | h
      · rcases shown_step G h1 (by omega) h with h | h | h
        · exact .inl h.1
        · exact .inr h
        · exact absurd h (hA t h1 (by omega))
      · exact .inr (G.ex_step h1 (by omega) h).1
  -- a robot at rest stays at rest, except `f`
  have keep : ∀ {j t}, j ≠ f → s ≤ t → tgt r α c t j = plc r α c t j → ∀ u, t ≤ u → u ≤ T →
      tgt r α c u j = plc r α c u j ∨ ExAt r α c v l u f a b := fun {j t} hj ht h u hu hT => by
    induction u, hu using Nat.le_induction with
    | base => exact .inl h
    | succ u hu ih =>
      rcases ih (by omega) with h | h
      · rcases step u (by omega) (by omega) with S | E
        · rcases shown_step G (by omega) (by omega) S with h' | h' | h'
          · exact .inl (h'.2 j hj h)
          · exact .inr h'
          · exact absurd h' (hA u (by omega) (by omega))
        · exact .inr (G.ex_step (by omega) (by omega) E).1
      · exact .inr (G.ex_step (by omega) (by omega) h).1
  obtain ⟨d, d1, d2, d3⟩ := looks_in e2 f
  have hd : ExAt r α c v l d f a b := by
    by_contra hx
    have hS := (step d (by omega) (by omega)).resolve_right hx
    refine (G.goes d (by omega) (by omega) hS.ba).1 (funext fun j => ?_)
    by_cases hj : j = f
    · rw [hj]; exact rest (by omega) d3
    · obtain ⟨t1, x1, x2, x3⟩ := looks_in e1 j
      exact (keep hj x1 (rest x1 x3) d (by omega) (by omega)).resolve_right hx
  exact ex_short G (by omega) (G.ex_run (by omega) hd d2.le (by omega)) e3

/-- `EpochsBetween` from an earlier time. -/
theorem signal_early : ∀ {N s s' t : ℕ}, s' ≤ s → r.EpochsBetween N s t → r.EpochsBetween N s' t
  | 0, _, _, _, h, h' => le_trans h h'
  | _ + 1, _, _, _, h, ⟨u, ⟨h1, h2⟩, h3⟩ => ⟨u, ⟨h.trans h1, fun i => by
      obtain ⟨a, b, c1, c⟩ := h2 i
      exact ⟨a, b, h.trans c1, c⟩⟩, h3⟩

/-- **Two colours: what is left when `f` is served.**  Either the start is over or all robots rest in time, or `f` is served while **two** other followers have pending targets, or while exactly one has, which is on `v` with a target between its row and `v`. -/
theorem shown_two (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l)
    (H : ShownAt r α c v l f a b k s ∨ ExAt r α c v l s f a b) (hE : r.EpochsBetween (5 + SevenOddEqual.time w.1.n (δ / α)) s T) :
    (∃ Y, Soon r α c Y s T) ∨ (k = rr w.1.col f ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ AnsweredAt r α c v l f t ∧
      ((∃ i j, i ≠ j ∧ (i ≠ l ∧ i ≠ f ∧ tgt r α c t i ≠ plc r α c t i) ∧ j ≠ l ∧ j ≠ f ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ i, i ≠ l ∧ i ≠ f ∧ (∀ j, j ≠ i → tgt r α c t j = plc r α c t j) ∧ (plc r α c t i).2 = v ∧ rowOf w.1.col v i ≤ (tgt r α c t i).2 ∧
          (tgt r α c t i).2 < v)) := by
  obtain ⟨u, e1, e2⟩ := epochs_add 5 hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  rcases shown_ends hδ hr ho hn h2 hFr hl H e1 with ⟨t, t1, t2, h⟩ | ⟨hk, t, t1, t2, hA, hne⟩
  · exact .inl ⟨_, t, t1, by omega, h⟩
  obtain ⟨-, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hFr.1, he⟩
  have st := SevenReturns.stay_run hr hn h2 hst t t1
  have hl' : Leads (plc r α c t) 0 l := SevenReturns.lead_same hn hst st hl
  obtain ⟨i, hi⟩ : ∃ i, tgt r α c t i ≠ plc r α c t i := by
    by_contra h; push Not at h; exact hne (funext h)
  have il : i ≠ l := fun h => hi (by rw [h]; exact hA.rest)
  have hif : i ≠ f := fun h => hi (by rw [h]; exact hA.stop)
  by_cases hj : ∃ j, j ≠ i ∧ tgt r α c t j ≠ plc r α c t j
  · obtain ⟨j, j1, j2⟩ := hj
    exact .inr ⟨hk, t, t1, by omega, hA, .inl ⟨i, j, j1.symm, ⟨il, hif, hi⟩, fun h => j2 (by rw [h]; exact hA.rest), fun h => j2 (by rw [h]; exact hA.stop), j2⟩⟩
  push Not at hj
  obtain ⟨f1, f2, f3⟩ := hA.ba.fo i il
  by_cases hlow : (tgt r α c t i).2 < rowOf w.1.col v i
  · left
    obtain ⟨Y, t', a1, a2, a3⟩ := SevenOddFresh.called hδ hr ho hn h2 hκ st.framed hl'
      ⟨v, i, il, hA.srv, hj, by unfold row; linarith, f2, hlow⟩ (signal_early t2 e2)
    exact ⟨Y, t', by omega, a2, a3⟩
  · push Not at hlow
    have C : Fix w.1.col (plc r α c t) (tgt r α c t) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (st.2 j).1, fun j => (st.2 j).2, hl'⟩
    have hx : (plc r α c t i).2 ≠ rowOf w.1.col v i := fun h => hi (Prod.ext (C.yx il) (le_antisymm f2 (by rw [h]; exact hlow)))
    have hv := (hA.good i il).resolve_right hx
    exact .inr ⟨hk, t, t1, by omega, hA, .inr ⟨i, il, hif, hj, hv, hlow, lt_of_le_of_ne (f2.trans f3) fun h => hi (Prod.ext (C.yx il) (h.trans hv.symm))⟩⟩

/-- The bounds hold at an entry. -/
theorem entry_under (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) :
    Under w.1.col (plc r α c s) (tgt r α c s) l f := by
  obtain ⟨h1, h3, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
  have e1 : ∀ i j, (plc r α c s i).2 = (plc r α c s j).2 := fun i j => by
    show (r.posAt s i 1 - 0) / α = (r.posAt s j 1 - 0) / α
    rw [h1 i j]
  have e2 : ∀ j, j ≠ l → tgt r α c s j = plc r α c s j := fun j hj => by unfold tgt plc shape; rw [(h3 j hj).1]
  have e3 : (tgt r α c s l).2 = (plc r α c s l).2 := by
    show (aimAt r s l 1 - 0) / α = (r.posAt s l 1 - 0) / α
    rw [h4]
  refine ⟨fun j hj => ?_, ?_, fun j hj _ => by rw [e2 j hj]⟩
  · rw [e2 j hj, e1 j f]; constructor <;> linarith
  · rw [e3, e1 l f]; constructor <;> linarith

/-- **The bounds along the run**, as long as `f` waits and the start is not over. -/
theorem under_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t) :
    (∀ u, s ≤ u → u < t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) → (∀ u, s ≤ u → u < t → ¬ Over r α c u) →
    Under w.1.col (plc r α c t) (tgt r α c t) l f := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  induction t, st using Nat.le_induction with
  | base => exact fun _ _ => entry_under ho hn hE hl
  | succ t st ih =>
    intro hB hO
    have U := ih (fun v v1 v2 => hB v v1 (by omega)) fun v v1 v2 => hO v v1 (by omega)
    have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf st fun v v1 v2 => hB v v1 (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
    · rw [e1]; exact U.move hf ha hm
    · rw [h3]
      exact U.look I F hκ hf (by linarith [hB t st (by omega)])
        (SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hf st (fun u u1 u2 => hB u u1 (by omega)) fun u u1 u2 => hO u u1 (by omega)) h4 hT

/-- The course of the leader along the run, as long as `f` waits. -/
theorem course_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t) :
    (∀ u, s ≤ u → u < t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) → Course w.1.col (plc r α c t) l f (tgt r α c t l) := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  induction t, st using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨h1, -, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
    refine .inr (.inl ⟨?_, ?_⟩)
    · show (r.posAt s f 1 - 0) / α ≤ (r.posAt s l 1 - 0) / α
      rw [h1 f l]
    · show (r.posAt s f 1 - 0) / α ≤ (aimAt r s l 1 - 0) / α
      rw [h4, h1 f l]
  | succ t st ih =>
    intro hB
    have hB' := fun v (v1 : s ≤ v) (v2 : v < t) => hB v v1 (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      rw [e1]
      exact (ih hB').move F (C (t + 1) (by omega)).2 b0 b1 hx (hm.le le_rfl (SevenOddCalm.falls hδ hr h7 h2 hκ hE hl hf ha st hB').2)
    · rw [h3]
      by_cases hi : i = l
      · subst hi; exact course_look F hf hT
      · rw [h4 l fun h => hi h.symm]; exact ih hB'

/-- **After an entry, a signal under the height of the waiting follower `f`** gives the state `Shown`, or `Ex` if the leader is on its way outwards. -/
theorem signal_state (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hg : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 = v)
    (hal : ∀ j, j ≠ l → Alone w.1.col l j → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hdn : (tgt r α c t l).2 < (plc r α c t l).2 → (plc r α c t a).2 = v ∧ (plc r α c t b).2 = v) :
    ShownAt r α c v l f a b k t ∨ ExAt r α c v l t f a b := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have hB' := fun u (u1 : s ≤ u) (u2 : u < t) => hB u u1 u2.le
  have hO' := fun u (u1 : s ≤ u) (u2 : u < t) => hO u u1 u2.le
  have U := under_run hδ hr h7 h2 hκ hE hl hf ha st hB' hO'
  have P := SevenOddWait.pre_run hδ hr h7 h2 hκ hE hl hf st hB' fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hf u1 (fun u' a1 a2 => hB u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf st hB'
  have rf : tgt r α c t f = plc r α c t f := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  have k2' : k ≤ (palette w.1.col).card := by rw [hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 k2' hs
  have hR : v ≤ (plc r α c s f).2 := by rw [← hx]; exact (I.top f hf).1
  have hR' : (plc r α c s f).2 - 1 / 10 ≤ v := by rw [← hx]; linarith [hB t st le_rfl]
  have le : ∀ j, j ≠ l → (plc r α c t j).2 ≤ v := fun j hj => by
    by_cases h : j = f
    · rw [h]; exact hx.le
    · exact gd_le (hg j hj h)
  have fo : ∀ j, j ≠ l → v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ v := fun j hj => by
    refine ⟨?_, ?_, le j hj⟩
    · have := (U.foll j hj).2
      rw [hx] at this; rw [hK]; linarith
    · by_cases h : Alone w.1.col l j
      · exact hal j hj h
      · exact U.down j hj h
  have xl : v - 3 * (palette w.1.col).card - 5 / 2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ v := by rw [hK]; constructor <;> linarith
  by_cases rest : tgt r α c t l = plc r α c t l
  · left
    refine ⟨⟨fo, xl, by rw [rest]; exact xl, by rw [rest]; exact mul_self_nonneg _, fun h => by rw [rest]; exact h, fun _ => .inl (by rw [rest]; linarith)⟩,
      hf, al, bl, af, bf, ab, ⟨ra, hg a al af⟩, ⟨rb, hg b bl bf⟩, rest, k1, k2', hs, ?_⟩
    rw [rf, hx]; unfold row; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  right
  -- the leader goes outwards and not up
  have hO1 : Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 :=
    ((course_run hδ hr h7 h2 hκ hE hl hf ha st hB').signal F hf k1 k2' (by rw [hx]; exact hs)).resolve_left rest
  obtain ⟨hO1, hO2⟩ := hO1
  have hyl : v - 3 * (palette w.1.col).card - 5 / 2 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ v := by
    have := U.lead.2
    rw [hx] at this
    rw [hK]; constructor <;> linarith
  have bk : |(tgt r α c t l).1| < 2 / 5 ∨ ((tgt r α c t l).2 = (plc r α c t l).2 ∧ ∃ j, j ≠ l ∧ (plc r α c t j).2 < (plc r α c t l).2 - 1 / 10) := by
    rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
    · linarith
    · rcases p1.lt_or_eq with h | h
      · exact .inl h
      · linarith [p3 h]
    · exact .inr ⟨p1, j, hj, p2⟩
    · linarith
    · linarith
  refine ⟨⟨fo, xl, hyl, hO1.side.le, fun h => by linarith, fun _ => bk.imp_right .inl⟩, hf, al, bl, af, bf, ab, ⟨ra, hg a al af⟩, ⟨rb, hg b bl bf⟩, c4,
    ⟨hO1.side, fun h => ⟨(hO1.near h).1, hO2, fun hlt j ⟨hj, hd⟩ => ?_⟩, hO1.far⟩, c1.ge, not_le.1 fun h => rest (rad_eq hO1 c2 c1 h),
    fun _ => ⟨k, k1, k2', hs⟩, fun h _ => ⟨c3.le, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := hdn hlt
    rcases hj with rfl | rfl
    · linarith
    · linarith
  · by_contra hlt
    obtain ⟨h1, h3⟩ := hdn (by linarith)
    rcases h with h | h
    · have := h.2; rw [row_eq] at this; linarith [rr_one w.1.col a]
    · have := h.2; rw [row_eq] at this; linarith [rr_one w.1.col b]

/-- **After an entry a signal for a wrong rank, seen by the waiting follower `f`, ends the run within five epochs**, if two other followers rest: the start is over or all robots rest, near `v`. -/
theorem wrong_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hk : k ≠ rr w.1.col f) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hg : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 = v)
    (hal : ∀ j, j ≠ l → Alone w.1.col l j → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hdn : (tgt r α c t l).2 < (plc r α c t l).2 → (plc r α c t a).2 = v ∧ (plc r α c t b).2 = v)
    (hT : r.EpochsBetween 5 t T) : Soon r α c (v * α) t T := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  exact (shown_ends hδ hr ho hn h2 (C t st).1.framed (C t st).2.hl
    (signal_state hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hg hx hal al bl af bf ab ra rb hdn) hT).resolve_right fun h => hk h.1

/-- **After the first signal of the waiting follower, seven robots, two colours.**  See the docstring of this file for the hypotheses. -/
theorem signal_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hg : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 = v)
    (hal : ∀ j, j ≠ l → Alone w.1.col l j → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hdn : (tgt r α c t l).2 < (plc r α c t l).2 → (plc r α c t a).2 = v ∧ (plc r α c t b).2 = v)
    (hT : r.EpochsBetween (257 * epochs δ w.1) t T) :
    (∃ Y, Soon r α c Y t T) ∨ (k = rr w.1.col f ∧ ∃ t', t ≤ t' ∧ t' ≤ T ∧ AnsweredAt r α c v l f t' ∧
      ((∃ i j, i ≠ j ∧ (i ≠ l ∧ i ≠ f ∧ tgt r α c t' i ≠ plc r α c t' i) ∧ j ≠ l ∧ j ≠ f ∧ tgt r α c t' j ≠ plc r α c t' j) ∨
        ∃ i, i ≠ l ∧ i ≠ f ∧ (∀ j, j ≠ i → tgt r α c t' j = plc r α c t' j) ∧ (plc r α c t' i).2 = v ∧ rowOf w.1.col v i ≤ (tgt r α c t' i).2 ∧
          (tgt r α c t' i).2 < v)) := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have hN := SevenOddEqual.time_le hδ hE.framed.1 hn hE.size
  have h1 := (SevenRowRest.budget hδ hE.framed.1 hn hE.size).1
  exact shown_two hδ hr ho hn h2 hκ (C t st).1.framed (C t st).2.hl
    (signal_state hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hg hx hal al bl af bf ab ra rb hdn) (epochs_fewer hT (by omega))

end runs

end SevenOddSignal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
