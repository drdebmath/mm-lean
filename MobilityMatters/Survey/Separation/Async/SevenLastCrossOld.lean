module

public import MobilityMatters.Survey.Separation.Async.SevenLastCrossTrue
public import MobilityMatters.Survey.Separation.Async.SevenLastManyOld

@[expose] public section

/-!
# Even teams, a last step with one follower pending: no target is older than the entry

Hub task 7723, after 7710 (`SevenLastCrossTrue.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  Even teams with `n ≥ 8`; `n = 6` is not treated.

`SevenLastCrossTrue.over_or_left_true` takes any time `s` with `LooseOrder` and leaves case D of the first last step `t` after `s` only if the pending follower `f` had its old target already at `s` and did
not look since.  `LooseOrder` is a property of one state, so this alone does not exclude case D.  Here the way into `LooseOrder` is used.

## Results

1. **The clause** `OldRooted` at `s`: at some `s₀ ≤ s` there is `LooseOrder` and no follower has an old target, and from `s₀` to `s` (`s` not counted) there is no last step.  Followers may have old targets at `s`.
2. **From `OldRooted` case D is gone** (`over_or_left_old`): in time the start is over, or the first last step after `s` is `OldLeft`, one of the cases A, B and C.  Of case C the kind with a foreign reading (C2, foreign,
   of `SevenLastManyOld.over_or_left_many`, the state (D2) for one or two followers) is gone too.
3. **Every entry to `LooseOrder` in the library gives `OldRooted`, or ends the start** (list below).  So **`start_left_old`**: from a start in a frame with no leader outside, and with no hypothesis on old targets, the
   start is over in time or the first last step is A, B or C.

## Why

The first last step after `s` is the first one after `s₀`, so `s₀` can take the place of `s`, and at `s₀` nobody has an old target.

## The entries

All lemmas whose conclusion is `LooseOrder`, found by a text search of the library on 29 Dec 2026.

| Entry | Can a follower have an old target there? | Here |
|---|---|---|
| `SevenLooseInner.start_order` (time 0 of a frame, no leader outside) | no, all robots rest | `rooted_start` |
| `SevenLastPending.order_of_rest` (a rest at any time, no leader outside) | no | `rooted_rest` |
| `SevenLooseInner.order_of_pending` with `SevenLoosePending.pendingOrder_of_rest` or `start_pendingOrder` (a rest, both leaders strictly inside) | no | `rooted_rest`, `rooted_start` |
| `order_of_pending` with `pendingOrder_on` or `start_pendingOrder_on` (later, both leaders strictly inside all the time) | yes | `rooted_within` |
| `SevenLastPending.order_upto`, `order_at`, `SevenLooseInner.kept_through` (later, up to the first last step) | yes | `rooted_upto` |
| `SevenLastSixBelow.order_of_begins` (a service begins, `SevenLastHeld.Begins`) | yes, exactly one, `g` | `begins_false`: for `n ≥ 8` the start is over in time |

`LooseOrder.symm` only exchanges the two halves.  The other theorems that mention `LooseOrder` in a conclusion give it at times from their own entry `s` on, up to the first last step, and are the fifth line.

## Status

`D : Duo` is an admitted run of an even team with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`: `SevenLastPending.leftEpochs` epochs from `s`
up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_old`** | `D`, `8 ≤ n`, Bounds, `K : OldRooted` at `s`, Epochs: over, or `OldLeft` | PROVED here, over time; what `OldLeft` leaves is OPEN |
| **`start_left_old`** | `D`, `8 ≤ n`, Bounds, `W` (no leader outside at time 0), Epochs from 0: over, or `OldLeft` | PROVED here, over time |
| **`rest_left_old`** | `D`, `8 ≤ n`, Bounds, `h0` (all robots rest at `s`), `W` (no leader outside at `s`), Epochs: over, or `OldLeft` | PROVED here, over time |
| **`begins_false`** | `K : Base6` (an open run up to `T` with the sizes, `a` the colour of all followers beside `g`), `8 ≤ n`, `M : Nook`, `B : Begins` at `s`, `hE` (`SevenLastStart.startEpochs` epochs): `False` | PROVED here, over time, from `SevenLastStart.begins_ends` |
| `rooted_start` | `D`, `6 ≤ n`, `hF`, `W` at time 0 | PROVED here, one state |
| `rooted_rest` | `D`, `6 ≤ n`, `h0`, `W` | PROVED here, one state |
| `rooted_upto` | `K : OldRooted` at `s`, `s ≤ v`, `first` (no last step from `s` to `v`, `v` not counted) | PROVED here, over time |
| `rooted_within` | `D`, `K : OldRooted` at `s`, `W : Within` from `s` to `v`, `s ≤ v` | PROVED here, over time |
| `look_of_old` | `D`, `K : OldRooted` at `s`, `s ≤ t`, `hi` (`i` is a follower), `old` (its target is not its place at `t`): `i` looked before `t`, after the time `s₀` of `K` | PROVED here, over time |
| `next_of_nook` | `K : Base6`, `M : Nook`: `g` is `SevenLastHeld.NextToBase` | PROVED here, columns only |
| `OldRooted`, `OldLeft` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  Only the list of entries is a text search.

**Not covered here.**

* **What `OldLeft` leaves**: A (the last step is of the second kind only: no follower is called at `t` with all leaders on their base columns); B (a leader with an old target off its base column); C1 and C2 with the true colour of
  `SevenLastManyOld.over_or_left_many`.
* **A `LooseOrder` that is not `OldRooted`.**  For it `over_or_left_true` stays the best result, with case D.  Whether such a state is reached from a start is not decided.
* **After a last step.**  No lemma gives `LooseOrder` after a last step.  A later one that does has to prove `OldRooted` as well; `rooted_upto` does not go past a last step.
* A start with a leader outside, and a first frame reached with old targets of the rules that act before a frame.
* `n = 6`; odd teams; the correctness of the whole program and the headline row.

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

namespace SevenLastCrossOld

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenLooseBreak (Low)
open SevenLooseCut (Within)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLooseHalves (Nearest KeptAt)
open SevenLastPending (TwoHues)
open SevenLastTwoOld (offRows RemainsMany)
open SevenLastSix (Base6 Nook)
open SevenLastHeld (Begins NextToBase)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H R : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i k : Fin w.1.n} {a : Fin w.1.m}
  {s t v T J N : ℕ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-! ## The clause, and what a last step looks like -/

/-- **`LooseOrder` with a known origin**: at some `s₀ ≤ s` there is `LooseOrder` and no follower has an old target, and there is no last step from `s₀` to `s`, `s` not counted. -/
def OldRooted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s : ℕ) : Prop :=
  ∃ s₀ ≤ s, LooseOrder r α c b b' l l' s₀ ∧ (∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i) ∧ ∀ v, s₀ ≤ v → v < s → ¬ LastStep r α c v

/-- **What is left at the first last step `t` after `s`**, up to `T`: `Loose` holds at `t`, `LooseOrder` holds from `s` to `t` unless a leader has its target outside at `t`, and one of these is true.
(A) No follower is called at `t` with all leaders on their base columns.  (B) Some leader has its target off its base column.  (C) All leaders are on their base columns with their targets, `g` is called and
reads `a` and `X`, two followers have old targets, `RemainsMany` holds, and it is C1 or C2 with the true colour, as in `SevenLastManyOld.over_or_left_many`.  There is no case D, and no foreign kind of C2. -/
def OldLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
    ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
      (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
      ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g a X i j, SevenLooseCut.Called r α c t g ∧
        i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j ∧
        Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t ∧
        (((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧
              ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧ j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∧
            (∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
            ∃ β p ν d, Leads (plc r α c t) β p ∧ Nearest (plc r α c t) w.1.col β ν d ∧ KeptAt r α c β p ν d t ∧
              row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2) ∨
          (a = w.1.col g ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
            ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))))

/-! ## The entries -/

/-- **A rest with no leader outside** is `OldRooted`. -/
theorem rooted_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c s = plc r α c s)
    (W : offs b (plc r α c s l).1 ≤ 0 ∧ offs b' (plc r α c s l').1 ≤ 0) : OldRooted r α c b b' l l' s :=
  ⟨s, le_rfl, SevenLastPending.order_of_rest D hn h0 W, fun i _ => by rw [h0], fun _ h1 h2 => absurd h1 (not_le.2 h2)⟩

/-- **The start of a run in a frame** with no leader outside is `OldRooted`. -/
theorem rooted_start (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) : OldRooted r α c b b' l l' 0 :=
  rooted_rest D hn (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W

/-- **`OldRooted` lasts up to the first last step**, and holds at this step itself. -/
theorem rooted_upto (K : OldRooted r α c b b' l l' s) (sv : s ≤ v) (first : ∀ u, s ≤ u → u < v → ¬ LastStep r α c u) : OldRooted r α c b b' l l' v := by
  obtain ⟨s₀, h1, h2, h3, h4⟩ := K
  exact ⟨s₀, h1.trans sv, h2, h3, fun u h5 h6 => (lt_or_ge u s).elim (h4 u h5) fun h => first u h h6⟩

/-- **`OldRooted` lasts while both leaders are strictly inside**: a last step needs a leader on its base column. -/
theorem rooted_within (D : Duo r α c e b b' l l') (K : OldRooted r α c b b' l l' s) (W : Within r α c b b' l l' s v) (sv : s ≤ v) : OldRooted r α c b b' l l' v := by
  refine rooted_upto K sv fun u h1 h2 h => ?_
  have key : ∀ β p, Leads (plc r α c u) β p → (plc r α c u p).1 = β → False := fun β p hp h => by
    have h3 := SevenLooseCut.Within.all D W h1 h2.le β p hp
    rw [h, SevenOver.offs_self] at h3
    exact h3.false
  rcases h with ⟨g, -, h⟩ | ⟨β, p, hp, h, -⟩
  · exact key b l (D.lead u) (h b l (D.lead u))
  · exact key β p hp h

/-- **In `Nook` the follower `g` is closest to the base `b` among all followers**, also those of the other half. -/
theorem next_of_nook (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) : NextToBase x₀ g := by
  have D := K.O.duo
  have hb := (D.lead 0).1
  refine ⟨b, hb, fun j hj hi => ?_⟩
  have hg := K.back (M.fg 0)
  have cg := (K.keep hg 0).2
  have cj := (K.keep hi 0).2
  have og := M.og 0
  rw [← cg, ← cj]
  by_cases oj : Own b (plc r α c 0 j).1
  · exact (M.close 0 j hj (K.keep hi 0).1 oj).le
  -- `g` is between `0` and `b`, and `j` is on the other side of `0`
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have bd : |(plc r α c 0 g).1| ≤ half w.1.n := by
    rw [Settle.inner_at D.n5 (D.cells 0) (M.fg 0)]
    have h1 : ((e g : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e g).isLt
    have h2 : (0 : ℝ) ≤ (e g : ℕ) := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨d1, d2⟩ := abs_le.1 bd
  have n6 : (6 : ℝ) ≤ w.1.n := by exact_mod_cast K.n6
  have h0 : 0 < half w.1.n := by linarith
  unfold Own at og oj
  rw [not_le] at oj
  rcases (base_even D.even).1 hb with h | h <;> rw [h] at og oj ⊢
  · have g0 : 0 ≤ (plc r α c 0 g).1 := by by_contra h1; nlinarith [not_le.1 h1]
    have j0 : (plc r α c 0 j).1 < 0 := by by_contra h1; nlinarith [not_lt.1 h1]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have g0 : (plc r α c 0 g).1 ≤ 0 := by by_contra h1; nlinarith [not_le.1 h1]
    have j0 : 0 < (plc r α c 0 j).1 := by by_contra h1; nlinarith [not_lt.1 h1]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **The entry with an old target of a follower**, `n ≥ 8`: a run that is open for `startEpochs` more epochs is not in the state `Begins`, from which `SevenLastSixBelow.order_of_begins` gives `LooseOrder`. -/
theorem begins_false (K : Base6 r α c e b b' l l' g a H N J x₀ T) (n8 : 8 ≤ w.1.n) (M : Nook r α c b g k) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False :=
  SevenLastStart.begins_ends ⟨K.O, n8, K.low, K.hN, K.hJ, K.hP, K.tm, K.cells, K.hg, K.mem, K.ne, K.one⟩ (next_of_nook K M) B hE

/-- **Every old target of a follower is younger than the root**: the follower looked after `s₀`. -/
theorem look_of_old (D : Duo r α c e b b' l l') (K : OldRooted r α c b b' l l' s) (st : s ≤ t) (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) :
    ∃ s₀ ≤ s, LooseOrder r α c b b' l l' s₀ ∧ (∀ v, s₀ ≤ v → v < s → ¬ LastStep r α c v) ∧ ∃ v, s₀ ≤ v ∧ v < t ∧ r.Looks v i := by
  obtain ⟨s₀, h1, h2, h3, h4⟩ := K
  refine ⟨s₀, h1, h2, h4, by_contra fun hno => ?_⟩
  have key : ∀ u, s₀ ≤ u → u ≤ t → tgt r α c u i = plc r α c u i := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => h3 i (D.inner s₀ hi)
    | succ u hu ih =>
      intro h
      have h5 := ih (by omega)
      rcases D.one u i with ⟨β, -, -, e1, e2⟩ | ⟨h6, -⟩
      · rw [e2, e1, h5, mix_self]
      · exact absurd ⟨u, hu, by omega, h6⟩ hno
  exact old (key t (h1.trans st) le_rfl)

/-! ## Case D is gone -/

/-- **From `OldRooted`: the start is over in time, or A, B or C** (even `n ≥ 8`).  The version of `SevenLastCrossTrue.over_or_left_true` and `SevenLastManyOld.over_or_left_many` without case D and without the foreign
kind of case C. -/
theorem over_or_left_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : OldRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ OldLeft r α c b b' l l' s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have most := SevenLastCrossTrue.over_or_left_true_of_still D n8 hF hH hN hJ h2 still (T := T)
  have many := SevenLastManyOld.over_or_left_many D n8 hF hH hN hJ h2 (T := T)
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE most many
  have E := epochs_earlier h1 hE
  rcases many E with h | ⟨t, t1, tT, hL, first, S, LO, h⟩
  · exact .inl h
  rcases most E with h' | ⟨t', t1', -, hL', first', -, -, h'⟩
  · exact .inl h'
  obtain rfl : t' = t := by
    rcases Nat.lt_trichotomy t' t with h5 | h5 | h5
    · exact absurd hL' (first t' t1' h5)
    · exact h5
    · exact absurd hL (first' t t1 h5)
  have st : s ≤ t' := not_lt.1 fun h5 => h4 t' t1 h5 hL
  refine .inr ⟨t', st, tT, hL, fun v h5 => first v (h1.trans h5), S, fun h5 v h6 => LO h5 v (h1.trans h6), ?_⟩
  rcases h with h | h | ⟨hb, g, a, X, i, j, hc, ij, hi, hj, oi, oj, V, Q, h⟩ | ⟨hb, g, f, a, X, hc, hf, -, rest, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨hb, g, a, X, i, j, hc, ij, hi, hj, oi, oj, V, Q, ?_⟩)
    rcases h with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (still i (D.inner s₀ hi)) (h i hi oi).1
  · -- case D of one theorem is none of the cases of the other
    exfalso
    rcases h' with h' | ⟨β, p, hp, h'⟩ | ⟨i, j, ij, hi, hj, oi, oj⟩
    · exact h' ⟨g, hc, fun β p hp => (hb β p hp).1⟩
    · exact h' (hb β p hp).2
    · by_cases h6 : i = f
      · exact oj (rest j (fun h7 => ij (h6.trans h7.symm)) hj)
      · exact oi (rest i h6 hi)

/-- **From a rest with no leader outside**, at any time `s`: the start is over in time, or A, B or C. -/
theorem rest_left_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h0 : tgt r α c s = plc r α c s) (W : offs b (plc r α c s l).1 ≤ 0 ∧ offs b' (plc r α c s l').1 ≤ 0)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ OldLeft r α c b b' l l' s T := by
  have left := over_or_left_old D n8 hF hH hN hJ (rooted_rest D (by omega) h0 W) (T := T)
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **From the start of a run** in a frame with no leader outside, with no hypothesis on old targets: the start is over in time, or A, B or C. -/
theorem start_left_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ OldLeft r α c b b' l l' 0 T := by
  have left := over_or_left_old D n8 hF hH hN hJ (rooted_start D (by omega) hF W) (T := T)
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastCrossOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
