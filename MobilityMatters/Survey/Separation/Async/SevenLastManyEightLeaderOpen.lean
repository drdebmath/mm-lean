module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLeaderClose

/-!
# Even teams, eight robots, three or more colours: a leader's last step at a state that is not closing

Hub task 8150, after 8135 (`SevenLastManyEightLeaderClose.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: a smaller residual, `LeaderOpenLeft`, which is OPEN.**

* **A wider closing state** (`LeaderOpenState`), a condition on the state at one time.  From it the start is over in time, for every even team, any palette and every admitted continuation (`LeaderOpenState.over`).  Every closing state of 8135 is one (`LeaderOpenState.of_close`).
* **The smaller residual** (`LeaderOpenLeft`): `LeaderCloseLeft` without the wider closing states.  The containment is proved, and what is taken out is over in time (`leaderOpen_join`).  No run in the difference is given.
* **Item (1), which conditions can fail at a last step of a leader** (part (L), `LeadStep` with `LeaderLeftClose`): answered in part, see the table.  Part (L) is **not** closed, in neither alternative.

## The conditions of the closing state, one by one

`f` is the follower below its row, in the half of `l`; `k` and `k'` rest exactly on their rows; `X` is the height that is read.

| Condition in `LeaderCloseState` | Here | What can still fail at a stop of part (L) |
|---|---|---|
| `f` and its target are `1/4` or more below its row | below its row, by any amount | no follower is below its row in place |
| `f` does not have the colour of `l` | or `k` or `k'` has the colour of `f` and is nearer to the base of `l` | `f` calls its leader rightly |
| `k` and `k'` have one colour | or they are in one half, or neither has the colour of the leader of the other half, or `f` and its target are more than `1/4` below its row (`LeaderOpenLock`) | both can call across at once (`leaderOpen_unlock`); or fewer than two followers rest on their rows |
| `l'` is at the height `X`, or in one of three other cases | not needed if `k` and `k'` have two colours; else `l'` and its target are more than `3/4` above the height of `k`, or both below it, or in one of the two cases outside | one colour, and `l'` or its target near the height of `k` |

**What a last step of a leader is** (`leaderOpen_kinds`): the leader `p` that looks takes a colour `a` for its own, and (A) a follower of the colour `a` in its half is exactly `1/4` below its row, or (B) one in the other half is exactly `1/4` above its row, or (C) `p` is below `X`.
In kind (A) with a wrong `a` this follower is an `f` as wanted.  So at a stop that is not a wider closing state only the pair `k`, `k'` or the height of `l'` can fail (`leaderOpen_wrong`).

**The two alternatives of `LeaderLeftClose`.**  In the first one at most two followers rest on their rows (`leaderOpen_two`), and two such followers have the colours of the two leaders, one each (`leaderOpen_firsts`).  In the second one all such followers have one colour, so the lock never fails
(`leaderOpen_one_hue`); there only `f`, the number of such followers, or the height of `l'` can.

## Why

1. **A leader has one caller in a view.**  So at most two followers are off the rows that are read.  If a view reads `Z ≠ X`, then `k` and `k'` are both off, they call different leaders, and `f` is exactly on its row (`LeaderOpenRead.level`).  So `Z` is below `X`, by at most `1/4`, and `k` and `k'`
   both call across.  The lock, or `f` more than `1/4` below its row, excludes this.  So every view reads `X`.
2. **Under `X`** the follower `f` calls `l`, and only `l`, which does not know its own colour, can believe it.  So `l'` has no final view, and `k` and `k'` stay.
3. **No service and no homecoming.**  Followers of two colours that rest on their rows are at two heights.  A homecoming needs one height.  In a service under `Z` both would be at `Z`, or one on its row, and then `Z = X`, where `f` does not fit.  With one colour the height of `l'` excludes both.
4. A leader without a good view for ever, beside a follower that rests, ends the start (`SevenLastHomeAlone.blind_over`).

## Status

*Duo* is `D : Duo` (an admitted run of an even team with two leaders `l`, `l'` on the bases `b`, `b'`).  *Open* is `O : Opn` up to `T` (Duo, a frame at the start, and not over up to `T`) with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame` at the start, `hH : Low` with the bound `H`, and `hN`, `hJ` (`N`, `J` large for `H`, the number `κ` of
colours and `δ / α`); *Bounds+* are the same with `H + 1` in `hN`, `hJ`.  *Wide* is `S : LeaderOpenState` at `t`.  *View* is `C : LeaderOpenView`, the same for one view with both leaders on their base columns.  *Read* is `R : LeaderOpenRead`, a view with the colours `h` that reads `Z`.  *Home* is `home`: both leaders and their
targets are on the base columns at `t`.  *Pair* is `kk`, `kk'`, `kne`, `row`, `row'`: two followers that rest on their rows under `X`.  *Not wide* is `no : ¬ LeaderOpenAny`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`LeaderOpenState.over`** | Wide, Duo, Bounds, `hE` (`leaderCloseEpochs` epochs from `t` to `T`) | PROVED here, over time, every even team, any palette |
| **`LeaderOpenState.of_close`**, `LeaderOpenAny.of_close` | a closing state of 8135 | PROVED here: it is a wider closing state |
| **`over_or_leaderOpen`** | Duo, `n8 : n = 8`, Bounds+, `K : RestRooted` at `s`, `W : HomeLed`, `c3 : 3 ≤ κ`, `hE` (`leaderSmallEpochs + leaderCloseEpochs` epochs from `s` to `T`, as in 8135) | PROVED here, over time: over, or `LeaderOpenLeft`, or `HomeRayLeft`; the last two are OPEN |
| **`leaderOpen_join`** (what is taken out) | Duo, Bounds, `h : LeaderCloseLeft` up to `T₁`, `hE` (`leaderCloseEpochs` epochs from `T₁` to `T`) | PROVED here, over time: over, or `LeaderOpenLeft` |
| **`LeaderOpenLeft.old`** | `h : LeaderOpenLeft` | PROVED here: it is part of `LeaderCloseLeft` |
| **`leaderOpen_kinds`** | Duo, `n6 : 6 ≤ n`, `home` (both leaders are on their base columns), `St : LeadStep` | PROVED here, one step: kind (A), (B) or (C) |
| **`leaderOpen_wrong`** | Duo, `S : Stop`, Home, `ff`, `own`, `q` (`f` in the half of `l`, `1/4` below its row), `bad` (it does not have the colour of `l`), Not wide, Pair | PROVED here, one state: no lock, or one colour and `l'` near the height of `k` |
| `leaderOpen_fail` | Duo, Home, `ff`, `half`, `shy`, `low` (`f` as in Wide), Pair, Not wide | PROVED here, one state: the same, and `f` or its target is at most `1/4` below its row if there is no lock |
| `leaderOpen_unlock` | `h` (no lock) | PROVED here, one state |
| `leaderOpen_firsts` | Duo, `tm : Team`, `firsts` (the first alternative of `LeaderLeftClose`), Pair | PROVED here, one state |
| `leaderOpen_two` | Duo, `tm`, `firsts`, `rest` (three followers rest on their rows) | PROVED here, one state: two of them are the same |
| `leaderOpen_one_hue` | `hues` (from the second alternative), `kk`, `kk'`, `row`, `row'` | PROVED here, one state |
| `leaderOpen_rest` | `row` (one follower rests on its row) | PROVED here, one state |
| `LeaderOpenState.next`, `.rests`, `.rests'`, `.sinks`, `.sides` | Wide, Open | PROVED here, one event |
| `LeaderOpenState.away_next` | Wide, Open, `rim`, `away` (the second case of `kind`) | PROVED here, one event |
| `LeaderOpenState.lasts` | Wide, `O : Opn` up to `T`, `t ≤ u ≤ T` | PROVED here, over time |
| `LeaderOpenState.view` | Wide, Duo, `z`, `z'` (no leader outside) | PROVED here, one state |
| `LeaderOpenState.blind` | Wide, Duo | PROVED here, one state |
| `LeaderOpenState.no_home` | Wide, Duo, `hW` (no complete break) | PROVED here, one state |
| `LeaderOpenState.at_k`, `.at_k'` | Wide | PROVED here, one state |
| `LeaderOpenRead.of_final` | `tm`, `hp` (a leader), `hF : InFinal` | PROVED here, one view |
| `LeaderOpenRead.of_views` | `tm`, `hi` (a follower), `V : Views` | PROVED here, one view |
| **`LeaderOpenRead.level`** | Read, `tm`, `ho` (even), `fk`, `fk'`, `ff`, `ne`, `nk`, `nk'` (three followers), `hk`, `hk'` (true colours), `on`, `on'` (on their rows under `X`), `hZ : Z ≠ X` | PROVED here, one view |
| `LeaderOpenView.level` | View, Read, `hf`, `hk`, `hk'`, `tru` (true colours of the three followers and of one leader) | PROVED here, one view: `Z = X` |
| `LeaderOpenView.wrong` | View, Read at `X`, `hf`, `hk`, `hk'` | PROVED here, one view |
| `LeaderOpenView.final`, `.no_service` | View, `hp`, `hF : InFinal` or `hI : InService` | PROVED here, one view |
| `LeaderOpenView.blind`, `.swap`, `.homes`, `.f_ne`, `.f_ne'`, `.lead_ne` | View | PROVED here, one view |
| `LeaderOpenView.lead_or`, `.own` | View, `hp`; for `own` also `h` (`f` is in its half) | PROVED here, one view |
| `LeaderOpenView.look` | View, `hT` (a look of `l`), `hH`, `hW` (no homecoming, no complete break), `hS` (a good view) | PROVED here, one look |
| `LeaderOpenView.still`, `.sink` | View, `hT` (a look of `k`, of `f`) | PROVED here, one look |
| `leaderOpenHue_self`, `leaderOpenHue_ne`, `leaderOpenLift_true` | none; `hj` | PROVED here |
| `LeaderOpenRead`, `LeaderOpenLock`, `LeaderOpenShy`, `LeaderOpenView`, `LeaderOpenAway`, `LeaderOpenState`, `LeaderOpenAny`, `LeaderOpenLeft`, `leaderOpenLift`, `leaderOpenHue` | | DEFINED |

Everything is a proof.  No search and no simulation was made for this file; the argument was found by hand.  The order of the steps, and parts of the proofs of `look`, `no_service`, `no_home`, `rests`, `sides`, `away_next` and `over`, follow `SevenLastManyEightLeaderClose.lean`, whose state is a special case.

## Not covered here

* **`LeaderOpenLeft`**, OPEN, in both parts, each at a state that is not a wider closing state in either order of the leaders:
  * **(B)** `Astray` with `HomeSmall` and `Joined`: nothing new but that the wider closing states are out.  If the targets of both leaders are off their base columns, it is still not shown that `HomeSmall` and `Joined` speak of the same leader (item (3) of the task: not examined);
  * **(L)** `LeadStep` with `LeaderLeftClose`, both alternatives.  Left are:
    * kind (A) with a wrong own colour, if fewer than two followers rest on their rows; or if two do, and they can call across at once; or if they have one colour and `l'` or its target is near the height of `k`;
    * kind (A) with the true own colour, kind (B), and kind (C), unless some follower `f` and a pair `k`, `k'` as in `LeaderOpenState` happen to be there.
* That no run reaches (L) without a wider closing state: neither shown nor excluded.  No run that reaches `LeaderOpenLeft` is given, in either part, and none that is never over.
* That `LeaderOpenLeft` is strictly smaller than `LeaderCloseLeft` as a statement on runs: no run in `LeaderCloseLeft` with a wider closing state is given.
* That the second alternative of `LeaderLeftClose` occurs in a run, or is ever a wider closing state in one: not shown.
* **`HomeRayLeft`**: OPEN, of other tasks.  So it is not proved that the start is over in the class `HomeLed`.
* `over_or_leaderOpen` for two colours only (`κ ≤ 2`), for `n ≥ 10`, outside `HomeLed`, and for starts that are not `RestRooted`.
* The numbers of epochs are not claimed to be sharp.
* Odd teams, `n = 4`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastManyEightLeaderOpen

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenSeenInside (lev seenBy)
open SevenSeenOver (lev_gap Full)
open SevenHaltSix (base_of_offs)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLooseBreak (Low Opn)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastOutsideOld (RestRooted)
open SevenLastMono (team_in out_stay)
open SevenLastHomeAlone (blind_over)
open SevenLastTwoOld (offRows mem_off)
open SevenLastPending (First TwoHues)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastBareJoin (HomeSmall bareEpochs)
open SevenLastHueAfterOld (over_or_huesEight)
open SevenLastManyEightTwoWear (HomeLed)
open SevenLastManyEightHomeNext (HomeRayLeft)
open SevenLastHomeInPerchJoin (Joined)
open SevenLastManyEightLeaderLeft (LeaderLeftClose)
open SevenLastManyEightLeaderSmall (LeaderSmallLeft leaderSmallEpochs)
open SevenLastManyEightLeaderClose

/-! ## 1. What one view reads -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col h : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Z : ℝ} {l l' f k k' p i j : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- The height of `j` over the row of the colour `h j` under `Z`. -/
def leaderOpenLift (x : Fin n → ℝ × ℝ) (col h : Fin n → Fin m) (Z : ℝ) (j : Fin n) : ℝ := (x j).2 - row Z (rk (palette col) (h j))

/-- **A view reads `Z`**, seen with the colours `h`: every follower is at most `1/4` off its row, and who is off its row is the closest one of its colour to the base of a leader of this colour, on the side that calls it. -/
structure LeaderOpenRead (x : Fin n → ℝ × ℝ) (col h : Fin n → Fin m) (Z : ℝ) : Prop where
  near : ∀ j, Foll n (x j).1 → |leaderOpenLift x col h Z j| ≤ 1 / 4
  call : ∀ j, Foll n (x j).1 → leaderOpenLift x col h Z j ≠ 0 → ∃ β q, Leads x β q ∧ h q = h j ∧ Towards x β j (leaderOpenLift x col h Z j) ∧
    ∀ i, Foll n (x i).1 → h i = h j → |(x j).1 - β| ≤ |(x i).1 - β|

/-- The true colours, but `a` for the robot `p` that looks. -/
def leaderOpenHue (col : Fin n → Fin m) (p : Fin n) (a : Fin m) (j : Fin n) : Fin m := if j = p then a else col j

theorem leaderOpenHue_self : leaderOpenHue col p a p = a := ite_eq_left rfl

theorem leaderOpenHue_ne (hj : j ≠ p) : leaderOpenHue col p a j = col j := ite_eq_right hj

theorem leaderOpenLift_true (hj : h j = col j) : leaderOpenLift x col h Z j = gap col x Z j := by unfold leaderOpenLift gap rowOf; rw [hj]

/-- A final view of a leader. -/
theorem LeaderOpenRead.of_final (tm : Team x col e) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p a) Z) : LeaderOpenRead x col (leaderOpenHue col p a) Z := by
  refine ⟨fun j hj => ?_, fun j hj h0 => ?_⟩
  · rw [leaderOpenLift_true (leaderOpenHue_ne (ne_of tm hj hp)), ← lev_gap]
    exact SevenSeenInside.final_near hF (inner_of tm hj) (ne_of tm hj hp)
  · have nj := ne_of tm hj hp
    rw [leaderOpenLift_true (leaderOpenHue_ne nj)] at h0 ⊢
    obtain ⟨γ, q, hq, h1, h2, h3⟩ := SevenSeenInside.final_off hF (inner_of tm hj) nj (SevenHaltSix.lev_ne h0)
    rw [leaderOpenHue_ne nj]
    refine ⟨γ, q, hq, h1, SevenHaltSix.towards_lev h3, fun i hi hc => ?_⟩
    have ni := ne_of tm hi hp
    rw [leaderOpenHue_ne ni] at hc
    exact h2 i ni (inner_of tm hi) hc

/-- A view of a follower. -/
theorem LeaderOpenRead.of_views (tm : Team x col e) (hi : Foll n (x i).1) (V : Views col x i a Z) : LeaderOpenRead x col (leaderOpenHue col i a) Z := by
  have lead : ∀ {γ q}, Leads x γ q → leaderOpenHue col i a q = col q := fun hq => leaderOpenHue_ne (ne_of tm hi hq).symm
  refine ⟨fun j hj => ?_, fun j hj h0 => ?_⟩
  · by_cases ji : j = i
    · subst ji
      unfold leaderOpenLift; rw [leaderOpenHue_self]; exact V.own.1
    · rw [leaderOpenLift_true (leaderOpenHue_ne ji)]; exact (V.others j ji hj).1
  · by_cases ji : j = i
    · subst ji
      unfold leaderOpenLift at h0 ⊢
      rw [leaderOpenHue_self] at h0 ⊢
      obtain ⟨γ, q, hq, h1, h2, h3⟩ := V.own.2 h0
      refine ⟨γ, q, hq, (lead hq).trans h1, h2, fun i hi hc => ?_⟩
      by_cases ij : i = j
      · rw [ij]
      · rw [leaderOpenHue_ne ij] at hc; exact h3 i ij hi hc
    · rw [leaderOpenLift_true (leaderOpenHue_ne ji)] at h0 ⊢
      obtain ⟨γ, q, hq, h1, h2, h3, h4⟩ := (V.others j ji hj).2 h0
      rw [leaderOpenHue_ne ji]
      refine ⟨γ, q, hq, (lead hq).trans h1, h2, fun g hg hc => ?_⟩
      by_cases gi : g = i
      · subst gi; rw [leaderOpenHue_self] at hc; exact h4 hc
      · rw [leaderOpenHue_ne gi] at hc; exact h3 g gi hg hc

/-- **Two followers that rest on their rows under `X`, in a view that reads another height `Z`**: they call different leaders, and so every third follower is exactly on its row. -/
theorem LeaderOpenRead.level (R : LeaderOpenRead x col h Z) (tm : Team x col e) (ho : ¬ Odd n) (fk : Foll n (x k).1) (fk' : Foll n (x k').1) (ff : Foll n (x f).1) (ne : k ≠ k') (nk : f ≠ k) (nk' : f ≠ k')
    (hk : h k = col k) (hk' : h k' = col k') (on : gap col x X k = 0) (on' : gap col x X k' = 0) (hZ : Z ≠ X) :
    leaderOpenLift x col h Z f = 0 ∧ |X - Z| ≤ 1 / 4 ∧ ∃ β q β' q', β ≠ β' ∧ (Leads x β q ∧ Leads x β' q') ∧ (h q = col k ∧ h q' = col k') ∧ (Towards x β k (X - Z) ∧ Towards x β' k' (X - Z)) ∧
      (col k = col k' → |(x k).1 - β| ≤ |(x k').1 - β| ∧ |(x k').1 - β'| ≤ |(x k).1 - β'|) := by
  have ek : leaderOpenLift x col h Z k = X - Z := by rw [leaderOpenLift_true hk, SevenLastHomeFew.gap_shift (X := X), on]; ring
  have ek' : leaderOpenLift x col h Z k' = X - Z := by rw [leaderOpenLift_true hk', SevenLastHomeFew.gap_shift (X := X), on']; ring
  have d0 : X - Z ≠ 0 := sub_ne_zero.2 (Ne.symm hZ)
  -- a leader has one caller
  have one : ∀ {i j : Fin n} {γ : ℝ} {q q' : Fin n}, Foll n (x i).1 → Foll n (x j).1 → Leads x γ q → Leads x γ q' → h q = h i → h q' = h j →
      (∀ g, Foll n (x g).1 → h g = h i → |(x i).1 - γ| ≤ |(x g).1 - γ|) → (∀ g, Foll n (x g).1 → h g = h j → |(x j).1 - γ| ≤ |(x g).1 - γ|) → i = j := fun {i j γ q q'} fi fj hq hq' c c' m m' => by
    obtain rfl := tm.lead_one hq hq'
    have hc : h i = h j := c.symm.trans c'
    exact tm.foll_inj fi fj (dist_one ho hq.1 (tm.onCol fi) (tm.onCol fj) (le_antisymm (m j fj hc.symm) (m' i fi hc)))
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call k fk (by rw [ek]; exact d0)
  obtain ⟨γ', q', hq', c', t', mi'⟩ := R.call k' fk' (by rw [ek']; exact d0)
  have hne : γ ≠ γ' := by rintro rfl; exact ne (one fk fk' hq hq' c c' mi mi')
  refine ⟨by_contra fun g0 => ?_, by rw [← ek]; exact R.near k fk, γ, q, γ', q', hne, ⟨hq, hq'⟩, ⟨c.trans hk, c'.trans hk'⟩, ⟨ek ▸ t, ek' ▸ t'⟩, fun hc =>
    ⟨mi k' fk' (by rw [hk, hk', hc]), mi' k fk (by rw [hk, hk', hc])⟩⟩
  obtain ⟨γ'', q'', hq'', c'', -, mi''⟩ := R.call f ff g0
  by_cases h1 : γ'' = γ
  · subst h1; exact nk (one ff fk hq'' hq c'' c mi'' mi)
  · have h2 : γ'' = γ' := (SevenLastHomeWide.bases ho hq.1 hq''.1 (Ne.symm h1)).trans (SevenLastHomeWide.bases ho hq.1 hq'.1 hne).symm
    subst h2; exact nk' (one ff fk' hq'' hq' c'' c' mi'' mi')

/-- **`k` and `k'` cannot call across at once**: they are in one half, or have one colour, or neither of them has the colour of the leader of the other half. -/
def LeaderOpenLock (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b b' : ℝ) (l l' k k' : Fin n) : Prop :=
  0 < (x k).1 * (x k').1 ∨ col k = col k' ∨ ∀ j, j = k ∨ j = k' → (¬ Own b (x j).1 → col l ≠ col j) ∧ (¬ Own b' (x j).1 → col l' ≠ col j)

/-- **Only `l` can take `f` for a caller**: `f` does not have the colour of `l`, or `k` or `k'` has the colour of `f` and is nearer to the base of `l`. -/
def LeaderOpenShy (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (l f k k' : Fin n) : Prop :=
  col f ≠ col l ∨ ∃ g, (g = k ∨ g = k') ∧ col g = col f ∧ |(x g).1 - b| < |(x f).1 - b|

/-- **Both leaders on their base columns; `f`, in the half of `l`, is below its row; `k` and `k'` are on their rows, and have two colours or `l'` is not at the height of `k`.** -/
structure LeaderOpenView (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' f k k' : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  home : (x l).1 = b
  home' : (x l').1 = b'
  ff : Inner n (x f).1
  half : 0 < (x f).1 * b
  low : gap col x X f < 0
  kk : Inner n (x k).1
  kk' : Inner n (x k').1
  kne : k ≠ k'
  on : gap col x X k = 0
  on' : gap col x X k' = 0
  shy : LeaderOpenShy x col b l f k k'
  lock : LeaderOpenLock x col b b' l l' k k' ∨ gap col x X f < -(1 / 4)
  kind : col k ≠ col k' ∨ (x l').2 ≠ (x k).2

namespace LeaderOpenView

variable (C : LeaderOpenView x col e b b' l l' f k k' X)

include C

theorem lead_or (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · obtain rfl : β = b' := (SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)).trans (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne).symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

theorem homes : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.home, C.home']

/-- Only `l` is the leader of the half of `f`. -/
theorem own (hp : Leads x β p) (h : Own β (x f).1) : p = l := by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    have h1 := SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne
    have h2 := C.half
    unfold Own at h
    rw [h1] at h
    linarith

theorem f_ne : f ≠ k := fun h => by
  have h1 := C.low
  have h2 := C.on
  rw [← h] at h2; linarith

theorem f_ne' : f ≠ k' := fun h => by
  have h1 := C.low
  have h2 := C.on'
  rw [← h] at h2; linarith

theorem swap : LeaderOpenView x col e b b' l l' f k' k X := by
  have hk : (x k').2 = (x k).2 ∨ col k ≠ col k' := by
    by_cases h : col k = col k'
    · left
      have h1 := C.on
      have h2 := C.on'
      unfold gap rowOf at h1 h2
      rw [h] at h1; linarith
    · exact .inr h
  refine ⟨C.tm, C.even, C.lead, C.lead', C.ne, C.home, C.home', C.ff, C.half, C.low, C.kk', C.kk, C.kne.symm, C.on', C.on, ?_, ?_, ?_⟩
  · exact C.shy.imp id fun ⟨g, h1, h2⟩ => ⟨g, h1.symm, h2⟩
  · refine C.lock.imp (fun h => ?_) id
    rcases h with h | h | h
    · exact .inl (by rw [mul_comm]; exact h)
    · exact .inr (.inl h.symm)
    · exact .inr (.inr fun j hj => h j hj.symm)
  · rcases C.kind with h | h
    · exact .inl (Ne.symm h)
    · rcases hk with hk | hk
      · exact .inr (by rw [hk]; exact h)
      · exact .inl (Ne.symm hk)

/-- **Every view reads `X`**, if it has the true colours of `f`, `k`, `k'` and of one of the leaders. -/
theorem level (R : LeaderOpenRead x col h Z) (hf : h f = col f) (hk : h k = col k) (hk' : h k' = col k') (tru : h l = col l ∨ h l' = col l') : Z = X := by
  by_contra hZ
  obtain ⟨g0, d, γ, q, γ', q', hne, ⟨hq, hq'⟩, ⟨c, c'⟩, ⟨t, t'⟩, cl⟩ := R.level C.tm C.even C.kk.foll C.kk'.foll C.ff.foll C.kne C.f_ne C.f_ne' hk hk' C.on C.on' hZ
  rw [leaderOpenLift_true hf, SevenLastHomeFew.gap_shift (X := X)] at g0
  have low := C.low
  have pos : 0 < X - Z := by linarith
  have o : ¬ Own γ (x k).1 := (t.resolve_left fun h => by linarith [h.1]).2
  have o' : ¬ Own γ' (x k').1 := (t'.resolve_left fun h => by linarith [h.1]).2
  rcases C.lock with (h1 | h1 | h1) | h1
  · have hb := SevenLastHomeWide.bases C.even hq.1 hq'.1 hne
    subst hb
    unfold Own at o o'
    push Not at o o'
    nlinarith [mul_pos_of_neg_of_neg o o', mul_nonneg h1.le (sq_nonneg γ)]
  · exact leaderClose_clash C.tm C.even C.kk C.kk' C.kne hq.1 hq'.1 o o' (cl h1).1 (cl h1).2
  · have key : ∀ {β p g}, Leads x β p → ¬ Own β (x g).1 → (g = k ∨ g = k') → h p = col g → h p ≠ col p := fun {β p g} hp o hg c hc => by
      rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h1 g hg).1 o (hc.symm.trans c)
      · exact (h1 g hg).2 o (hc.symm.trans c)
    have a1 := key hq o (.inl rfl) c
    have a2 := key hq' o' (.inr rfl) c'
    rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases C.lead_or hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact tru.elim a1 a2
    · exact tru.elim a2 a1
    · exact hne rfl
  · have := (abs_le.1 d).2
    linarith

/-- **A view that reads `X`** takes `l` for a robot of the colour of `f`, and this is not the colour of `l`. -/
theorem wrong (R : LeaderOpenRead x col h X) (hf : h f = col f) (hk : h k = col k) (hk' : h k' = col k') : h l = col f ∧ col f ≠ col l := by
  have low := C.low
  have ef := leaderOpenLift_true (x := x) (Z := X) hf
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call f C.ff.foll (by rw [ef]; exact low.ne)
  rw [ef] at t
  obtain rfl := C.own hq (t.resolve_right fun h => by linarith [h.1]).2
  obtain rfl := C.tm.lead_base hq C.lead
  refine ⟨c.trans hf, C.shy.resolve_right ?_⟩
  rintro ⟨g, rfl | rfl, h1, h2⟩
  · exact absurd (mi g C.kk.foll (by rw [hk, hf, h1])) (not_le.2 h2)
  · exact absurd (mi g C.kk'.foll (by rw [hk', hf, h1])) (not_le.2 h2)

theorem lead_ne : l ≠ l' := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))

/-- **A final view of a leader `p` reads `X`, and `p` is `l`.** -/
theorem final (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p a) Z) : Z = X ∧ p = l := by
  have R := LeaderOpenRead.of_final C.tm hp hF
  have hf := leaderOpenHue_ne (col := col) (a := a) (ne_of C.tm C.ff.foll hp)
  have hk := leaderOpenHue_ne (col := col) (a := a) (ne_of C.tm C.kk.foll hp)
  have hk' := leaderOpenHue_ne (col := col) (a := a) (ne_of C.tm C.kk'.foll hp)
  have tru : leaderOpenHue col p a l = col l ∨ leaderOpenHue col p a l' = col l' := by
    by_cases h : l = p
    · exact .inr (leaderOpenHue_ne fun h' => C.lead_ne (h.trans h'.symm))
    · exact .inl (leaderOpenHue_ne h)
  obtain rfl := C.level R hf hk hk' tru
  refine ⟨rfl, by_contra fun h => ?_⟩
  obtain ⟨h1, h2⟩ := C.wrong R hf hk hk'
  rw [leaderOpenHue_ne (Ne.symm h)] at h1
  exact h2 h1.symm

/-- **No leader sees a service.** -/
theorem no_service (hp : Leads x β p) (hI : InService n (palette col) (seenBy col x p a) Z) : False := by
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
  have at_ : ∀ {g}, Inner n (x g).1 → (x g).2 = Z ∨ (x g).2 = rowOf col Z g := fun {g} hg => by
    rcases (S.foll g hg.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
    · exact h
    · exact (SevenMixed.sig_off hq.1 (C.tm.onCol hg.foll) ho hg.foll (rk_pos (mem_palette col g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (C.homes ρ q hq))).elim
  have low := C.low
  have on := C.on
  have on' := C.on'
  have hf := rowOf_le col X f
  by_cases hZ : Z = X
  · subst hZ
    unfold gap at low
    rcases at_ C.ff with h | h <;> linarith
  have up : ∀ {g}, gap col x X g = 0 → (x g).2 = Z ∨ (x g).2 = rowOf col Z g → (x g).2 = Z := fun {g} h1 h2 => h2.resolve_right fun h2 => hZ (by
    unfold gap rowOf row at h1; unfold rowOf row at h2; linarith)
  have ek := up on (at_ C.kk)
  have ek' := up on' (at_ C.kk')
  rcases C.kind with h | h
  · refine h (rk_close (mem_palette col k) (mem_palette col k') ?_)
    unfold gap rowOf row at on on'
    rw [show (rk (palette col) (col k) : ℝ) - rk (palette col) (col k') = 0 by linarith, abs_zero]; exact one_pos
  · obtain ⟨g, hg, ho, s, -, -, -, -, -, ex, -⟩ := S.lead b' l' C.lead'
    have hsig : (signalFor col x b' Z g).1 ≠ b' := SevenMixed.sig_off C.lead'.1 (C.tm.onCol hg) ho hg (rk_pos (mem_palette col g)) (rk_le _ _)
    have hx := C.home'
    rw [ex] at hx
    have h6 : b' + s * ((signalFor col x b' Z g).1 - b') = b' := hx
    have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Z g).1 - b') = 0)).resolve_right (sub_ne_zero.2 hsig)
    refine h ?_
    rw [ek, ex, hs]
    show Z + 0 * ((signalFor col x b' Z g).2 - Z) = Z
    ring

/-- **`l'` has no good view.** -/
theorem blind : ¬ Snd col x l' := by
  rintro ⟨c, -, -, Z, hI | hF⟩
  · exact C.no_service C.lead' hI
  · exact C.lead_ne (C.final C.lead' hF).2.symm

/-- **A good view of `l` leaves it on its base column.** -/
theorem look (hT : Turn col x l ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hc, -, Z, hI | hF⟩ := hS
  · exact (C.no_service C.lead hI).elim
  obtain ⟨rfl, -⟩ := C.final C.lead hF
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT hH hW (fun β p hp => by rw [C.homes β p hp]; exact not_out (ne_zero C.tm.n5 C.even hp.1) (offs_base (ne_zero C.tm.n5 C.even hp.1)).le) hc hF ⟨k, C.kk.foll, C.on⟩
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **`k` stays.** -/
theorem still (hT : Turn col x k ρ z) : z = x k := by
  rcases SevenLastFalls.look_read C.tm C.even C.kk.foll hT C.homes with h | ⟨a, Z, V, -⟩
  · exact h
  exfalso
  -- `k` knows its own colour, since `k'` is near its row
  have ea : a = col k := by
    have h1 := (V.others k' C.kne.symm C.kk'.foll).1
    rw [SevenLastHomeFew.gap_shift (X := X), C.on'] at h1
    have h2 := V.own.1
    have h3 := C.on
    unfold gap rowOf row at h3
    unfold row at h2
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    exact rk_close V.mem (mem_palette col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
  subst ea
  have R := LeaderOpenRead.of_views C.tm C.kk.foll V
  have all : ∀ j, leaderOpenHue col k (col k) j = col j := fun j => by
    by_cases h : j = k
    · rw [h, leaderOpenHue_self]
    · exact leaderOpenHue_ne h
  obtain rfl := C.level R (all _) (all _) (all _) (.inl (all _))
  obtain ⟨h1, h2⟩ := C.wrong R (all _) (all _) (all _)
  exact h2 (h1.symm.trans (all _))

/-- **`f` stays below its row**, and more than `1/4` below if it is. -/
theorem sink (hT : Turn col x f ρ z) : z.2 - rowOf col X f < 0 ∧ (gap col x X f < -(1 / 4) → z.2 - rowOf col X f < -(1 / 4)) := by
  have low : (x f).2 - rowOf col X f < 0 := C.low
  rcases SevenLastFalls.look_read C.tm C.even C.ff.foll hT C.homes with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
  · rw [h]; exact ⟨low, id⟩
  have R := LeaderOpenRead.of_views C.tm C.ff.foll V
  have hk := leaderOpenHue_ne (col := col) (a := a) C.f_ne.symm
  have hk' := leaderOpenHue_ne (col := col) (a := a) C.f_ne'.symm
  have lead : ∀ {β p}, Leads x β p → leaderOpenHue col f a p = col p := fun hp => leaderOpenHue_ne (ne_of C.tm C.ff.foll hp).symm
  have ha : a ≠ col f := by
    rintro rfl
    obtain rfl := C.level R leaderOpenHue_self hk hk' (.inl (lead C.lead))
    obtain ⟨h1, h2⟩ := C.wrong R leaderOpenHue_self hk hk'
    exact h2 (h1.symm.trans (lead C.lead))
  have hz := (V.others k C.f_ne.symm C.kk.foll).1
  rw [SevenLastHomeFew.gap_shift (X := X), C.on] at hz
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hR : rowOf col X f = X - (rk (palette col) (col f) + 1 / 2) := rfl
  have hr : row Z (rk (palette col) a) = Z - (rk (palette col) a + 1 / 2) := rfl
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨-, s2⟩ := abs_le.1 hs
  have hk : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by
    rcases Nat.lt_trichotomy (rk (palette col) (col f)) (rk (palette col) a) with h | h | h
    · exact_mod_cast h
    · exact absurd (rk_eq_of_mem V.mem (mem_palette col f) h.symm) ha
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast h
      linarith
  have aim : row Z (rk (palette col) a) + s - rowOf col X f ≤ -(1 / 2) := by linarith
  have deep : (x f).2 - rowOf col X f ≤ -(1 / 2) := by linarith
  have key : z.2 - rowOf col X f ≤ -(1 / 2) := by
    rw [ez]
    nlinarith [mul_nonneg g0 (sub_nonneg.2 aim), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 deep)]
  exact ⟨by linarith, fun _ => by linarith⟩

end LeaderOpenView

end static

/-! ## 2. The state that lasts -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k k' : Fin w.1.n}
  {s t u T N J : ℕ} {H X : ℝ}

/-- **Where `l'` is if `k` and `k'` have one colour**, place and target; `y` is the height of `k`.  (A) More than `3/4` above `y`.  (B) More than `2/5` outside.  (C) Below `y`.  (D) Both leaders are at `2/5` or farther outside. -/
def LeaderOpenAway (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (y : ℝ) (t : ℕ) : Prop :=
  (y + 3 / 4 < (plc r α c t l').2 ∧ y + 3 / 4 < (tgt r α c t l').2) ∨
  (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
  ((plc r α c t l').2 < y ∧ (tgt r α c t l').2 < y) ∨
  ((2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧ 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1)

/-- **The wider closing state**, a condition on places and targets at one time `t`: `f`, in the half of `l`, is below its row under `X`, with its target, and only `l` can take it for a caller (`LeaderOpenShy`); `k` and `k'` rest on their rows under `X`;
they cannot call across at once (`LeaderOpenLock`), or `f` is more than `1/4` below its row, with its target; no leader is inside; and `k` and `k'` have two colours, or `l'` is in one of the four cases of `LeaderOpenAway`. -/
structure LeaderOpenState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f k k' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  ff : Inner w.1.n (plc r α c t f).1
  half : 0 < (plc r α c t f).1 * b
  shy : LeaderOpenShy (plc r α c t) w.1.col b l f k k'
  low : gap w.1.col (plc r α c t) X f < 0 ∧ gap w.1.col (tgt r α c t) X f < 0
  kk : Inner w.1.n (plc r α c t k).1
  kk' : Inner w.1.n (plc r α c t k').1
  kne : k ≠ k'
  row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k
  row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k'
  lock : LeaderOpenLock (plc r α c t) w.1.col b b' l l' k k' ∨ (gap w.1.col (plc r α c t) X f < -(1 / 4) ∧ gap w.1.col (tgt r α c t) X f < -(1 / 4))
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  /-- In the second case, if `l` is at `2/5` or farther, so is its target. -/
  kind : w.1.col k ≠ w.1.col k' ∨ (2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) ∧ LeaderOpenAway r α c b b' l l' (rowOf w.1.col X k) t

/-- **A closing state of task 8135 is one of this kind.** -/
theorem LeaderOpenState.of_close (S : LeaderCloseState r α c b b' l l' f k k' X t) : LeaderOpenState r α c b b' l l' f k k' X t := by
  have hr := rowOf_le w.1.col X k
  refine ⟨S.ff, S.half, .inl S.hue, ⟨S.low.1.trans_lt (by norm_num), S.low.2.trans_lt (by norm_num)⟩, S.kk, S.kk', S.kne, S.row, S.row', .inl (.inr (.inl S.same)), S.side, ?_, .inr ⟨S.rim, ?_⟩⟩
  · rcases S.away with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨⟨h, h'⟩, -⟩ | ⟨-, h, h'⟩
    · exact h
    all_goals exact ⟨by linarith, by linarith⟩
  · rcases S.away with ⟨⟨h, h'⟩, -⟩ | h | ⟨-, h⟩ | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

namespace LeaderOpenState

variable (S : LeaderOpenState r α c b b' l l' f k k' X t)

include S

/-- The height of `k`. -/
theorem at_k : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 S.row.1

theorem at_k' : (plc r α c t k').2 = rowOf w.1.col X k' := sub_eq_zero.1 S.row'.1

/-- While no leader is outside the places are those of `LeaderOpenView`. -/
theorem view (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) : LeaderOpenView (plc r α c t) w.1.col e b b' l l' f k k' X := by
  refine ⟨team_in D z z', D.even, D.lead t, D.lead' t, D.ne, base_of_offs D.b0 (le_antisymm z S.side.1), base_of_offs D.b0' (le_antisymm z' S.side'.1),
    S.ff, S.half, S.low.1, S.kk, S.kk', S.kne, S.row.1, S.row'.1, S.shy, S.lock.imp id And.left, S.kind.imp id fun h => ?_⟩
  rw [S.at_k]
  rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · intro h'; linarith
  · linarith
  · exact h.ne
  · linarith

/-- **`l'` has no good view**, wherever the leaders are. -/
theorem blind (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) l' := fun h => by
  obtain ⟨z, z'⟩ := in_of_snd D h
  exact (S.view D z z').blind h

/-- **No homecoming.** -/
theorem no_home (D : Duo r α c e b b' l l') (hW : ¬ ∃ h, WaitX (plc r α c t) h) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, -⟩
  have hk := (h1 k S.kk).symm.trans S.at_k
  have hk' := (h1 k' S.kk').symm.trans S.at_k'
  rcases S.kind with h | ⟨-, h⟩
  · refine h (rk_close (mem_palette _ k) (mem_palette _ k') ?_)
    have h3 := hk.symm.trans hk'
    unfold rowOf Async.row at h3
    rw [show (rk (palette w.1.col) (w.1.col k) : ℝ) - rk (palette w.1.col) (w.1.col k') = 0 by linarith, abs_zero]; exact one_pos
  obtain ⟨⟨-, a2⟩, a3⟩ := h2 b l (D.lead t)
  obtain ⟨⟨a1', a2'⟩, a3'⟩ := h2 b' l' (D.lead' t)
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, h', -⟩
  · linarith
  · linarith
  · linarith
  · refine hW ⟨H + 1 / 10, fun β p hp => ?_, fun g hg => by rw [h1 g hg]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := le_antisymm a2 h
      exact ⟨this, by rw [a3, this]; ring⟩
    · have := le_antisymm a2' h'
      exact ⟨this, by rw [a3', this]; ring⟩

/-- `k` rests after one event. -/
theorem rests (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2, S.row.2]
    exact ⟨by unfold partWay; simp, rfl⟩
  · refine ⟨by rw [e1], ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact out_stay O ht S.kk hT (D.lead t) z
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact out_stay O ht S.kk hT (D.lead' t) z'
    exact (S.view D z z').still hT

/-- So does `k'`. -/
theorem rests' (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : plc r α c (t + 1) k' = plc r α c t k' ∧ tgt r α c (t + 1) k' = plc r α c t k' := by
  have D := O.duo
  rcases D.one t k' with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2, S.row'.2]
    exact ⟨by unfold partWay; simp, rfl⟩
  · refine ⟨by rw [e1], ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact out_stay O ht S.kk' hT (D.lead t) z
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact out_stay O ht S.kk' hT (D.lead' t) z'
    exact (S.view D z z').swap.still hT

/-- `f` stays below its row, and more than `1/4` below if it is. -/
theorem sinks (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : (gap w.1.col (plc r α c (t + 1)) X f < 0 ∧ gap w.1.col (tgt r α c (t + 1)) X f < 0) ∧
    (gap w.1.col (plc r α c t) X f < -(1 / 4) ∧ gap w.1.col (tgt r α c t) X f < -(1 / 4) → gap w.1.col (plc r α c (t + 1)) X f < -(1 / 4) ∧ gap w.1.col (tgt r α c (t + 1)) X f < -(1 / 4)) := by
  have D := O.duo
  obtain ⟨l1, l2⟩ := S.low
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · have mix : ∀ v : ℝ, gap w.1.col (plc r α c t) X f < v → gap w.1.col (tgt r α c t) X f < v → gap w.1.col (partWay (plc r α c t f) (tgt r α c t f) β |> fun q => fun _ => q) X f < v := fun v h1 h2 => by
      unfold gap at *
      show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) - _ < _
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1.le)]
    have g1 : gap w.1.col (plc r α c (t + 1)) X f = gap w.1.col (partWay (plc r α c t f) (tgt r α c t f) β |> fun q => fun _ => q) X f := by unfold gap; rw [e1]
    have g2 : gap w.1.col (tgt r α c (t + 1)) X f = gap w.1.col (tgt r α c t) X f := by unfold gap; rw [e2]
    rw [g1, g2]
    exact ⟨⟨mix 0 l1 l2, l2⟩, fun h => ⟨mix _ h.1 h.2, h.2⟩⟩
  · rw [e1]
    suffices h : gap w.1.col (tgt r α c (t + 1)) X f < 0 ∧ (gap w.1.col (plc r α c t) X f < -(1 / 4) → gap w.1.col (tgt r α c (t + 1)) X f < -(1 / 4)) from ⟨⟨l1, h.1⟩, fun h' => ⟨h'.1, h.2 h'.1⟩⟩
    have same : tgt r α c (t + 1) f = plc r α c t f → gap w.1.col (tgt r α c (t + 1)) X f = gap w.1.col (plc r α c t) X f := fun h => by unfold gap; rw [h]
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · rw [same (out_stay O ht S.ff hT (D.lead t) z)]; exact ⟨l1, id⟩
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · rw [same (out_stay O ht S.ff hT (D.lead' t) z')]; exact ⟨l1, id⟩
    exact (S.view D z z').sink hT

/-- **Neither leader goes inside.** -/
theorem sides (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (t + 1) l).1) ∧ (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) ∧
    ((2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) → 2 / 5 ≤ offs b (plc r α c (t + 1) l).1 → 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home D hW
  obtain ⟨s1, s2⟩ := S.side
  obtain ⟨s1', s2'⟩ := S.side'
  have right : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have h : offs b' (partWay (plc r α c t l') (tgt r α c t l') β).1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := offs_mix D.b0' _ _ β
      rw [e1, e2, h]
      exact ⟨by nlinarith [mul_nonneg b0 s2', mul_nonneg (sub_nonneg.2 b1) s1'], s2'⟩
    · rw [e1]
      exact ⟨s1', (le_min (by norm_num) s1').trans (D.bad_mono hl ⟨hH, S.blind D⟩).1⟩
  suffices h : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (t + 1) l).1) ∧
      ((2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) → 2 / 5 ≤ offs b (plc r α c (t + 1) l).1 → 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) from ⟨h.1, right, h.2⟩
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · have h : offs b (partWay (plc r α c t l) (tgt r α c t l) β).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := offs_mix D.b0 _ _ β
    rw [e1, e2, h]
    refine ⟨⟨by nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1], s2⟩, fun rim h1 => ?_⟩
    by_contra h2
    have h3 : offs b (plc r α c t l).1 < 2 / 5 := not_le.1 fun h => h2 (rim h)
    have h2 := not_le.1 h2
    rcases b0.eq_or_lt with rfl | b0
    · linarith
    · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3.le)]
  · rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨z, z'⟩ := in_of_snd D hS
      have h := (S.view D z z').look hT hH hW hS
      rw [h, offs_base D.b0]
      exact ⟨⟨s1, le_rfl⟩, fun _ h => by linarith⟩
    · have m1 := (D.symm.bad_mono hl ⟨hH, hS⟩).1
      exact ⟨⟨s1, (le_min (by norm_num) s1).trans m1⟩, fun _ h => (le_min le_rfl h).trans m1⟩

/-- **The position of `l'` lasts**, if `k` and `k'` have one colour. -/
theorem away_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (away : LeaderOpenAway r α c b b' l l' (rowOf w.1.col X k) t) :
    LeaderOpenAway r α c b b' l l' (rowOf w.1.col X k) (t + 1) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home D hW
  have hS := S.blind D
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hk := S.at_k
  generalize rowOf w.1.col X k = y at hk away ⊢
  by_cases hd : (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧ 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1
  · exact .inr (.inr (.inr ⟨leaderClose_hold D.symm hH hd.1, leaderClose_hold D hH hd.2⟩))
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · have mix : ∀ {p q v : ℝ}, v < p → v < q → v < p + β * (q - p) := fun {p q v} h1 h2 => by
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1.le)]
    have mix' : ∀ {p q v : ℝ}, p < v → q < v → p + β * (q - p) < v := fun {p q v} h1 h2 => by
      have := mix (neg_lt_neg h1) (neg_lt_neg h2)
      nlinarith
    unfold LeaderOpenAway
    rw [e1, e2]
    rcases away with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · exact .inl ⟨mix h1 h2, h2⟩
    · refine .inr (.inl ⟨?_, h2⟩)
      show 2 / 5 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact mix h1 h2
    · exact .inr (.inr (.inl ⟨mix' h1 h2, h2⟩))
    · exact absurd h hd
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  obtain ⟨W, hWf, hlo, o₁, h₁, β, b0, b1, hA, e3, e4, -⟩ := O.bad_look ht hl hH hS
  have hWk := hlo k S.kk
  -- outside by more than `2/5`: straight down, or sideways far below
  have far : 2 / 5 < offs b' (plc r α c t l').1 → LeaderOpenAway r α c b b' l l' y (t + 1) := fun h => by
    unfold LeaderOpenAway
    rw [e1]
    rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -, k2⟩ | ⟨-, -, k1, -⟩
    · linarith
    · linarith
    · rw [k2, sub_self, mul_zero, add_zero] at e4
      exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
    · rw [k1, sub_self, mul_zero, add_zero] at e3
      exact .inr (.inl ⟨h, by linarith⟩)
  rcases away with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · by_cases h5 : 2 / 5 < offs b' (plc r α c t l').1
    · exact far h5
    rcases leaderClose_level D.n5 (D.lead' t) hT hH hW hS hWf (not_lt.1 h5) (by linarith) with h6 | ⟨h6, γ, q, hne, hq, h7⟩
    · refine .inl ?_
      rw [e1]
      exact ⟨h1, by rw [h6]; exact h1⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .inr (.inr (.inr ⟨leaderClose_hold D.symm hH ⟨h7.ge, rim h7.ge⟩, ?_⟩))
        rw [e1]
        exact ⟨h6.ge, (le_min le_rfl h6.ge).trans m1⟩
      · exact absurd rfl hne
  · exact far h1
  · refine .inr (.inr (.inl ?_))
    rw [e1]
    exact ⟨h1, m2.trans_lt h1⟩
  · exact absurd h hd

/-- **The state lasts** while the start is open. -/
theorem next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : LeaderOpenState r α c b b' l l' f k k' X (t + 1) := by
  have D := O.duo
  obtain ⟨k1, k2⟩ := S.rests O ht
  obtain ⟨k1', k2'⟩ := S.rests' O ht
  obtain ⟨low, deep⟩ := S.sinks O ht
  obtain ⟨sl, sl', rim⟩ := S.sides O ht
  have cf := D.column (t + 1) S.ff
  refine ⟨D.inner _ S.ff, by rw [cf]; exact S.half, ?_, low, D.inner _ S.kk, D.inner _ S.kk', S.kne, ⟨?_, by rw [k1, k2]⟩, ⟨?_, by rw [k1', k2']⟩, S.lock.imp (fun h => ?_) deep, sl, sl', ?_⟩
  · refine S.shy.imp id fun ⟨g, h1, h2, h3⟩ => ⟨g, h1, h2, ?_⟩
    rw [cf]
    rcases h1 with rfl | rfl
    · rw [k1]; exact h3
    · rw [k1']; exact h3
  · have := S.row.1
    unfold gap at *; rw [k1]; exact this
  · have := S.row'.1
    unfold gap at *; rw [k1']; exact this
  · refine h.imp (fun h => by rw [k1, k1']; exact h) (Or.imp id fun h j hj => ?_)
    have e : plc r α c (t + 1) j = plc r α c t j := by rcases hj with rfl | rfl; exacts [k1, k1']
    rw [e]; exact h j hj
  · exact S.kind.imp id fun h => ⟨rim h.1, S.away_next O ht h.1 h.2⟩

theorem lasts (O : Opn r α c e b b' l l' T) : ∀ u, t ≤ u → u ≤ T → LeaderOpenState r α c b b' l l' f k k' X u := fun u tu => by
  induction u, tu using Nat.le_induction with
  | base => exact fun _ => S
  | succ u _ ih => exact fun h => (ih (by omega)).next O (by omega)

end LeaderOpenState

/-- **From this state the start is over in time**, every even team, any palette. -/
theorem LeaderOpenState.over (S : LeaderOpenState r α c b b' l l' f k k' X t) (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (leaderCloseEpochs J N) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  have L := S.lasts O
  exact blind_over (g := k) (y := rowOf w.1.col X k) O hH hN hJ (D.inner 0 S.kk) (fun τ h1 h2 => (L τ h1 h2).no_home D (O.no_wait h2)) (fun τ h1 h2 _ => (L τ h1 h2).blind D)
    (fun τ h1 h2 => ⟨(L τ h1 h2).at_k, by rw [(L τ h1 h2).row.2]; exact (L τ h1 h2).at_k⟩) hE

/-! ## 3. The smaller residual -/

/-- The wider closing state for some followers and some height, in either order of the leaders. -/
def LeaderOpenAny (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f k k' X, LeaderOpenState r α c b b' l l' f k k' X t ∨ LeaderOpenState r α c b' b l' l f k k' X t

theorem LeaderOpenAny.of_close (h : LeaderCloseAny r α c b b' l l' t) : LeaderOpenAny r α c b b' l l' t := by
  obtain ⟨f, k, k', X, h⟩ := h
  exact ⟨f, k, k', X, h.imp .of_close .of_close⟩

/-- **What is left of `LeaderCloseLeft`**: the state at the first last step `t` is not a wider closing state. -/
def LeaderOpenLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t) ∧ Joined r α c b b' l l' t) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeaderLeftClose r α c b b' l l' t)) ∧ ¬ LeaderOpenAny r α c b b' l l' t

/-- **Containment.** -/
theorem LeaderOpenLeft.old (h : LeaderOpenLeft r α c b b' l l' s T) : LeaderCloseLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h, no⟩ := h
  exact ⟨s₀, t, tT, S, h, fun h => no (.of_close h)⟩

/-- **What is taken out is over in time**, every even team, any palette. -/
theorem leaderOpen_join {T₁ : ℕ} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : LeaderCloseLeft r α c b b' l l' s T₁)
    (hE : r.EpochsBetween (leaderCloseEpochs J N) T₁ T) : (∃ u ≤ T, Over r α c u) ∨ LeaderOpenLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h, -⟩ := h
  by_cases hC : LeaderOpenAny r α c b b' l l' t
  · obtain ⟨f, k, k', X, C | C⟩ := hC
    · exact .inl (C.over D hF hH hN hJ (epochs_earlier tT hE))
    · exact .inl (C.over D.symm hF hH.symm hN hJ (epochs_earlier tT hE))
  · exact .inr ⟨s₀, t, tT.trans (epochs_le hE), S, h, hC⟩

/-- **From a rest, eight robots, three colours or more, the class `HomeLed`**: over in time, or `LeaderOpenLeft`, or `HomeRayLeft`. -/
theorem over_or_leaderOpen (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (leaderSmallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + leaderCloseEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderOpenLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  have close := over_or_leaderClose (T := T) D n8 hF hH hN hJ K W c3 hE
  have hues := fun T' => over_or_huesEight (T := T') D n8.ge hF hH hN₀ hJ₀ K
  unfold leaderSmallEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastHueAfter.afterEpochs J N = L₁ at hE hues
  rw [Nat.add_assoc] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases close with h | ⟨s₁, t₁, -, S₁, h, no⟩ | h
  · exact .inl h
  · rcases hues T₁ hE₁ with ⟨u, hu, h'⟩ | ⟨s₀, t, tT, S, -⟩
    · exact .inl ⟨u, hu.trans T1, h'⟩
    · obtain rfl := leaderClose_stop S₁ S
      exact (leaderOpen_join D hF hH hN₀ hJ₀ ⟨s₁, t₁, tT, S₁, h, no⟩ (epochs_fewer hE₂ (Nat.le_add_left _ _))).imp id .inl
  · exact .inr (.inr h)

/-! ## 4. Part (L): which of the conditions can fail at such a stop -/

/-- **What a last step of a leader is**, every even `n ≥ 6`: the leader `p` of the base `β` reads `X` with the own colour `a`, and one of these is true.
(A) A follower of the colour `a` in its half is exactly `1/4` below its row.  (B) One in the other half is exactly `1/4` above its row.  (C) `p` is below `X`. -/
theorem leaderOpen_kinds (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (St : LeadStep r α c t) :
    ∃ β p a X, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧ tgt r α c t p = plc r α c t p ∧
      ((∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ Own β (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = -(1 / 4)) ∨
        (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ ¬ Own β (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 1 / 4) ∨ (plc r α c t p).2 < X) := by
  obtain ⟨β, p, a, X, hp, hx, hl, idle, ha, hF, hne, -⟩ := St
  obtain ⟨-, -, hT⟩ := D.look hl
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨_, _, _, γ, q, hq, h⟩ => h (home γ q hq)
  have hW : ¬ ∃ h, WaitX (plc r α c t) h := fun ⟨_, h, _⟩ => by
    have := (h β p hp).1
    rw [hx, offs_base (ne_zero D.n5 D.even hp.1)] at this
    norm_num at this
  have in_ : ∀ γ q, Leads (plc r α c t) γ q → offs γ (plc r α c t q).1 ≤ 0 := fun γ q hq => by rw [home γ q hq, offs_base (ne_zero D.n5 D.even hq.1)]
  have tm := SevenLoosePending.team_le D in_
  have R := LeaderOpenRead.of_final tm hp hF
  have key : ∀ g, Foll w.1.n (plc r α c t g).1 → gap w.1.col (plc r α c t) X g ≠ 0 → ∃ γ q, Leads (plc r α c t) γ q ∧ leaderOpenHue w.1.col p a q = w.1.col g ∧ Towards (plc r α c t) γ g (gap w.1.col (plc r α c t) X g) ∧
      ∀ i, Foll w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → |(plc r α c t g).1 - γ| ≤ |(plc r α c t i).1 - γ| := fun g hg h0 => by
    have ng := ne_of tm hg hp
    have eg := leaderOpenLift_true (x := plc r α c t) (Z := X) (leaderOpenHue_ne (col := w.1.col) (a := a) ng)
    obtain ⟨γ, q, hq, h1, h2, h3⟩ := R.call g hg (by rw [eg]; exact h0)
    rw [eg] at h2
    rw [leaderOpenHue_ne ng] at h1 h3
    exact ⟨γ, q, hq, h1, h2, fun i hi hc => h3 i hi (by rw [leaderOpenHue_ne (ne_of tm hi hp)]; exact hc)⟩
  have hex : ∃ g, Foll w.1.n (plc r α c t g).1 ∧ gap w.1.col (plc r α c t) X g = 0 := by
    obtain ⟨g, -, h1, h2⟩ := SevenHaltSix.row_two tm n6 D.even (fun g hg h0 => by obtain ⟨γ, q, hq, -, -, h⟩ := key g hg h0; exact ⟨γ, hq.1, h⟩)
      (fun g g' hg hg' h h' => SevenLooseHalt.one_colour tm hp hF hg' hg (SevenHaltSix.lev_ne h') (SevenHaltSix.lev_ne h)) p
    exact ⟨g, h1, h2⟩
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even hp hT hH hW (fun γ q hq => not_out (ne_zero D.n5 D.even hq.1) (in_ γ q hq)) ha hF hex
  refine ⟨β, p, a, X, hp, ha, hF, idle, ?_⟩
  have le : (plc r α c t p).2 ≤ X := by
    rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hF hp hx with ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · rw [h]; unfold row
      exact sub_le_self X (by positivity)
    · exact h.le
    · exact h
    · exact h
  -- a target `(β, X)` that is not the place
  have climb : zt = (β, X) → (plc r α c t p).2 < X := fun h => lt_of_le_of_ne le fun h' => hne (by
    have : zt = plc r α c t p := by rw [h]; exact Prod.ext hx.symm h'.symm
    rw [ez, this]; unfold partWay; simp)
  have caller : (∃ f, Foll w.1.n (plc r α c t f).1 ∧ SevenSeenOver.Full w.1.col (plc r α c t) β X f) → (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ Own β (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = -(1 / 4)) ∨
      ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ ¬ Own β (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 1 / 4 := by
    rintro ⟨f, hf, h⟩
    have hi := inner_of tm hf
    obtain ⟨γ, q, hq, hc, ht, -⟩ := key f hf (by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num)
    have same : γ = β → w.1.col f = a := fun h => by
      subst h
      obtain rfl := tm.lead_one hq hp
      rw [← hc, leaderOpenHue_self]
    rcases h with ⟨o, h⟩ | ⟨o, h⟩
    · have o' := (ht.resolve_right fun h' => by linarith [h'.1]).2
      exact .inl ⟨f, hi, same (own_unique hq.1 hp.1 (tm.onCol hf) o' o), o, h⟩
    · have o' := (ht.resolve_left fun h' => by linarith [h'.1]).2
      exact .inr ⟨f, hi, same (not_own_one hq.1 hp.1 o' o), o, h⟩
  rcases h with ⟨-, h⟩ | ⟨-, h1, ⟨f, hf, h2, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩
  · exact .inr (.inr (climb h))
  · exact (caller ⟨f, hf, h2⟩).imp id .inl
  · exact absurd (by rw [ez, h2]; unfold partWay; simp) hne
  · exact .inr (.inr (climb (Prod.ext h1 h2)))

/-- **What can fail beside a follower `f` as wanted**: both leaders are home with their targets, `f` in the half of `l` is below its row, with its target, and only `l` can take it for a caller; `k` and `k'` rest on their rows.  If the state is not a wider closing state, then
`k` and `k'` can call across at once and `f` or its target is at most `1/4` below its row; or `k` and `k'` have one colour, and the place or the target of `l'` is between the height of `k` and `3/4` above it, or they are on two sides of this. -/
theorem leaderOpen_fail (D : Duo r α c e b b' l l') (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (ff : Inner w.1.n (plc r α c t f).1) (half : 0 < (plc r α c t f).1 * b)
    (shy : LeaderOpenShy (plc r α c t) w.1.col b l f k k') (low : gap w.1.col (plc r α c t) X f < 0 ∧ gap w.1.col (tgt r α c t) X f < 0)
    (kk : Inner w.1.n (plc r α c t k).1) (kk' : Inner w.1.n (plc r α c t k').1) (kne : k ≠ k') (row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k)
    (row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k') (no : ¬ LeaderOpenAny r α c b b' l l' t) :
    (¬ LeaderOpenLock (plc r α c t) w.1.col b b' l l' k k' ∧ ¬ (gap w.1.col (plc r α c t) X f < -(1 / 4) ∧ gap w.1.col (tgt r α c t) X f < -(1 / 4))) ∨
      (w.1.col k = w.1.col k' ∧ ¬ ((plc r α c t k).2 + 3 / 4 < (plc r α c t l').2 ∧ (plc r α c t k).2 + 3 / 4 < (tgt r α c t l').2) ∧ ¬ ((plc r α c t l').2 < (plc r α c t k).2 ∧ (tgt r α c t l').2 < (plc r α c t k).2)) := by
  have hk : (plc r α c t k).2 = rowOf w.1.col X k := sub_eq_zero.1 row.1
  obtain ⟨h1, h2⟩ := home b l (D.lead t)
  obtain ⟨h1', h2'⟩ := home b' l' (D.lead' t)
  by_contra hno
  push Not at hno
  obtain ⟨lock, kind⟩ := hno
  refine no ⟨f, k, k', X, .inl ⟨ff, half, shy, low, kk, kk', kne, row, row', ?_, ?_, ?_, ?_⟩⟩
  · by_cases h : LeaderOpenLock (plc r α c t) w.1.col b b' l l' k k'
    · exact .inl h
    · exact .inr (lock h)
  · rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
  · rw [h1', h2', offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩
  · by_cases hc : w.1.col k = w.1.col k'
    swap
    · exact .inl hc
    refine .inr ⟨fun h => by rw [h1, offs_base D.b0] at h; norm_num at h, ?_⟩
    rw [hk] at kind
    by_cases h : rowOf w.1.col X k + 3 / 4 < (plc r α c t l').2 ∧ rowOf w.1.col X k + 3 / 4 < (tgt r α c t l').2
    · exact .inl h
    · exact .inr (.inr (.inl (kind hc fun h3 => not_lt.1 fun h4 => h ⟨h3, h4⟩)))

/-- **Kind (A) with a wrong own colour gives the follower `f`**: `l` takes `a` for its own, this is not its colour, and `f` of the colour `a` in its half is `1/4` below its row.  So at a stop that is not a wider closing state only the pair `k`, `k'` can fail, as in `leaderOpen_fail`. -/
theorem leaderOpen_wrong {s₀ : ℕ} (D : Duo r α c e b b' l l') (S : Stop r α c b b' l l' s₀ s t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (ff : Inner w.1.n (plc r α c t f).1) (own : Own b (plc r α c t f).1) (q : gap w.1.col (plc r α c t) X f = -(1 / 4)) (bad : w.1.col f ≠ w.1.col l) (no : ¬ LeaderOpenAny r α c b b' l l' t)
    (kk : Inner w.1.n (plc r α c t k).1) (kk' : Inner w.1.n (plc r α c t k').1) (kne : k ≠ k') (row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k)
    (row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k') :
    ¬ LeaderOpenLock (plc r α c t) w.1.col b b' l l' k k' ∨
      (w.1.col k = w.1.col k' ∧ ¬ ((plc r α c t k).2 + 3 / 4 < (plc r α c t l').2 ∧ (plc r α c t k).2 + 3 / 4 < (tgt r α c t l').2) ∧ ¬ ((plc r α c t l').2 < (plc r α c t k).2 ∧ (tgt r α c t l').2 < (plc r α c t k).2)) := by
  have tm := SevenLoosePending.team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have half : 0 < (plc r α c t f).1 * b := by
    refine lt_of_le_of_ne own (Ne.symm (mul_ne_zero (fun h0 => ?_) D.b0))
    -- a follower on the middle column would be in both halves
    have hb := SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ff.foll) own (by unfold Own; rw [h0, zero_mul]))
  have low : gap w.1.col (tgt r α c t) X f ≤ -(1 / 4) := by
    have := S.loose.sink f ff
    unfold gap at q ⊢
    linarith
  exact (leaderOpen_fail D home ff half (.inl bad) ⟨by rw [q]; norm_num, low.trans_lt (by norm_num)⟩ kk kk' kne row row' no).imp And.left id

/-- What it means that `k` and `k'` can call across at once: they are in different halves, have different colours, and one of them has the colour of the leader of the other half. -/
theorem leaderOpen_unlock {x : Fin w.1.n → ℝ × ℝ} (h : ¬ LeaderOpenLock x w.1.col b b' l l' k k') : (x k).1 * (x k').1 ≤ 0 ∧ w.1.col k ≠ w.1.col k' ∧
    ∃ j, (j = k ∨ j = k') ∧ ((¬ Own b (x j).1 ∧ w.1.col l = w.1.col j) ∨ (¬ Own b' (x j).1 ∧ w.1.col l' = w.1.col j)) := by
  unfold LeaderOpenLock at h
  push Not at h
  obtain ⟨h1, h2, j, hj, h3⟩ := h
  refine ⟨h1, h2, j, hj, ?_⟩
  by_cases h4 : ¬ Own b (x j).1 ∧ w.1.col l = w.1.col j
  · exact .inl h4
  · exact .inr (h3 fun h5 h6 => h4 ⟨h5, h6⟩)

/-- A follower that rests on its row is not in `offRows`. -/
theorem leaderOpen_rest (row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k) : k ∉ offRows r α c X t := fun h => by
  have h1 := (mem_off.1 h).2
  have h2 : (tgt r α c t k).2 - rowOf w.1.col X k = 0 := by rw [row.2]; exact row.1
  rw [h2, abs_zero] at h1; norm_num at h1

/-- **The first alternative of `LeaderLeftClose`**: two followers that rest on their rows are `First` for different leaders, whose colours they have. -/
theorem leaderOpen_firsts (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e)
    (firsts : ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k)
    (kk : Inner w.1.n (plc r α c t k).1) (kk' : Inner w.1.n (plc r α c t k').1) (kne : k ≠ k') (row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k)
    (row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k') :
    (w.1.col k = w.1.col l ∧ w.1.col k' = w.1.col l') ∨ (w.1.col k = w.1.col l' ∧ w.1.col k' = w.1.col l) := by
  obtain ⟨β, p, hp, h1, h2⟩ := firsts k (leaderOpen_rest row) kk row.2 row.1
  obtain ⟨β', p', hp', h1', h2'⟩ := firsts k' (leaderOpen_rest row') kk' row'.2 row'.1
  have ne : β ≠ β' := by
    rintro rfl
    obtain rfl := tm.lead_one hp hp'
    have hc := h1.symm.trans h1'
    exact kne (tm.foll_inj kk.foll kk'.foll (dist_one D.even hp.1 (tm.onCol kk.foll) (tm.onCol kk'.foll)
      (le_antisymm (h2 k' (leaderOpen_rest row') kk'.foll hc.symm) (h2' k (leaderOpen_rest row) kk.foll hc))))
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl ne
  · exact .inl ⟨h1.symm, h1'.symm⟩
  · exact .inr ⟨h1.symm, h1'.symm⟩
  · exact absurd rfl ne

/-- **So at most two followers rest on their rows** in the first alternative. -/
theorem leaderOpen_two {k₁ k₂ k₃ : Fin w.1.n} (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e)
    (firsts : ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k)
    (rest : ∀ k, k = k₁ ∨ k = k₂ ∨ k = k₃ → Inner w.1.n (plc r α c t k).1 ∧ gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k) : k₁ = k₂ ∨ k₁ = k₃ ∨ k₂ = k₃ := by
  have fst : ∀ k, k = k₁ ∨ k = k₂ ∨ k = k₃ → ∃ β p, ((β = b ∧ p = l) ∨ (β = b' ∧ p = l')) ∧ Leads (plc r α c t) β p ∧ w.1.col p = w.1.col k ∧
      ∀ i, i = k₁ ∨ i = k₂ ∨ i = k₃ → w.1.col i = w.1.col k → |(plc r α c t k).1 - β| ≤ |(plc r α c t i).1 - β| := fun k hk => by
    obtain ⟨h1, h2⟩ := rest k hk
    obtain ⟨β, p, hp, h3, h4⟩ := firsts k (leaderOpen_rest h2) h1 h2.2 h2.1
    exact ⟨β, p, D.third hp, hp, h3, fun i hi hc => h4 i (leaderOpen_rest (rest i hi).2) (rest i hi).1.foll hc⟩
  have one : ∀ {i j : Fin w.1.n} {β : ℝ} {p : Fin w.1.n}, (i = k₁ ∨ i = k₂ ∨ i = k₃) → (j = k₁ ∨ j = k₂ ∨ j = k₃) → Leads (plc r α c t) β p → w.1.col p = w.1.col i → w.1.col p = w.1.col j →
      (∀ g, g = k₁ ∨ g = k₂ ∨ g = k₃ → w.1.col g = w.1.col i → |(plc r α c t i).1 - β| ≤ |(plc r α c t g).1 - β|) →
      (∀ g, g = k₁ ∨ g = k₂ ∨ g = k₃ → w.1.col g = w.1.col j → |(plc r α c t j).1 - β| ≤ |(plc r α c t g).1 - β|) → i = j := fun {i j β p} hi hj hp c1 c2 m1 m2 => by
    have fi := (rest i hi).1.foll
    have fj := (rest j hj).1.foll
    exact tm.foll_inj fi fj (dist_one D.even hp.1 (tm.onCol fi) (tm.onCol fj) (le_antisymm (m1 j hj (c2.symm.trans c1)) (m2 i hi (c1.symm.trans c2))))
  have i1 : k₁ = k₁ ∨ k₁ = k₂ ∨ k₁ = k₃ := .inl rfl
  have i2 : k₂ = k₁ ∨ k₂ = k₂ ∨ k₂ = k₃ := .inr (.inl rfl)
  have i3 : k₃ = k₁ ∨ k₃ = k₂ ∨ k₃ = k₃ := .inr (.inr rfl)
  obtain ⟨β₁, p₁, o₁, h₁, c₁, m₁⟩ := fst k₁ i1
  obtain ⟨β₂, p₂, o₂, h₂, c₂, m₂⟩ := fst k₂ i2
  obtain ⟨β₃, p₃, o₃, h₃, c₃, m₃⟩ := fst k₃ i3
  rcases o₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (one i1 i2 h₁ c₁ c₂ m₁ m₂)
  · exact .inl (one i1 i2 h₁ c₁ c₂ m₁ m₂)
  · exact .inr (.inl (one i1 i3 h₁ c₁ c₃ m₁ m₃))
  · exact .inr (.inr (one i2 i3 h₂ c₂ c₃ m₂ m₃))
  · exact .inr (.inr (one i2 i3 h₂ c₂ c₃ m₂ m₃))
  · exact .inr (.inl (one i1 i3 h₁ c₁ c₃ m₁ m₃))
  · exact .inl (one i1 i2 h₁ c₁ c₂ m₁ m₂)
  · exact .inl (one i1 i2 h₁ c₁ c₂ m₁ m₂)

/-- **The second alternative of `LeaderLeftClose`**: followers that rest on their rows have one colour.  So there the lock never fails, only `f` or the height of the other leader can. -/
theorem leaderOpen_one_hue (hues : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (kk : Inner w.1.n (plc r α c t k).1) (kk' : Inner w.1.n (plc r α c t k').1)
    (row : gap w.1.col (plc r α c t) X k = 0 ∧ tgt r α c t k = plc r α c t k) (row' : gap w.1.col (plc r α c t) X k' = 0 ∧ tgt r α c t k' = plc r α c t k') :
    w.1.col k = w.1.col k' ∧ LeaderOpenLock (plc r α c t) w.1.col b b' l l' k k' := by
  have h : w.1.col k = w.1.col k' := by_contra fun h => hues ⟨k, k', ⟨leaderOpen_rest row, kk⟩, ⟨leaderOpen_rest row', kk'⟩, h⟩
  exact ⟨h, .inr (.inl h)⟩

end time

end SevenLastManyEightLeaderOpen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
