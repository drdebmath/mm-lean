module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLeaderOpen

/-!
# Even teams, eight robots, three or more colours: the kinds of a leader's last step put together

Hub task 8165, after 8150 (`SevenLastManyEightLeaderOpen.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: a smaller residual, `LeaderKindsLeft`, which is OPEN.**

* **A second closing state** (`LeaderKindsClose`), a condition on the state at one time, in the class `HomeLed`.  From it the start is over in time, for every even `n ≥ 6`, any palette and every admitted continuation (`LeaderKindsClose.over`).
* **The smaller residual** (`LeaderKindsLeft`): `LeaderOpenLeft` without these states, and with a list of what is left of a last step of a leader (`LeaderKindsLast`), a condition on the state at that step.  The containment is proved (`LeaderKindsLeft.old`), and what is taken out is over in time
  (`leaderKinds_join`).  No run in the difference is given.
* **No item of the task is closed in full.**  Items (1) and (3), kind (A) with a wrong own colour in the two alternatives of `LeaderLeftClose`, are answered up to two conditions on the state (`LeaderKindsWrong`).  Of item (2), kind (B) is answered in part (`leaderKinds_over`), kind (C) is not.
  Item (4) is not answered.

## What is left of a last step of a leader

The leader `l` looks, takes `a` for its own colour and reads `X`; `f` is a follower of the colour `a`.  "Rests" means that the target is the place.  *High* is `LeaderKindsHigh`: the nearest follower of a half is at most `1/3` above its row under its leader and under the target of its leader.

| Kind | Closed here | Left |
|---|---|---|
| (A), wrong `a`: `f` is in the half of `l`, `1/4` below its row | a follower rests on its row, and a second one rests off its row or has another colour | (1) both halves are High, and no follower rests on its row, or exactly one follower rests, and it is on its row; (2) `f` is pending, the half of `l'` is not High (and in the first alternative that of `l` is), two or more followers rest, all on their rows and of one colour, and the place or the target of `l'` is from their height to `3/4` above it, or they are on two sides of this |
| (A), true `a` | nothing beyond the closing states | all of it |
| (B): `f` is in the other half, `1/4` above its row | `f` rests, and a follower rests on its row | `f` is pending, or no follower rests on its row |
| (C): `l` is below `X` | nothing beyond the closing states | all of it |

**The two alternatives of `LeaderLeftClose`** name a level of their own.  In the class `HomeLed` it is the level `X` that is read (`leaderKinds_alternative`), since any two final views of leaders read one level (`leaderKinds_level`).

## Why

1. **A leader whose colour is read rightly is never called from the other half.**  In the class `HomeLed` its own half has a follower of its colour, and this one is nearer (`LeaderKindsView.no_across`).
2. **No view with the true colours is good.**  Let `i` rest on its row under `X`, and let `f` in the half of `l` be below its row, not of the colour of `l`.  A view that reads `Z ≥ X` with the colour of `l` right has `f` as a caller of `l`, which is false.  If it reads `Z < X`, then `i` calls a leader from across, against 1, or
   there are too many callers.  So only the colour of the robot that looks can be wrong, and it is wrong.
3. **Who is blind.**  If `i` is in the half of `l'`, then `l'` has no good view (`final'`).  If `i` is in the half of `l`, then `l` can only read `X`, and every other follower below its row must be the caller of `l'` (`final`).  Two followers are pending at a last step, so another one sinks, and `l` has no good view.
4. **No service and no homecoming.**  A second follower `j` that rests, off its row by at most `1/4` or of another colour, is not at the height of `i` as both would need (`heights`, `no_service`).  Here `j = f` is allowed.
5. **The state lasts**: `i` and `j` protect each other, and who is below its row stays below it (`rests_i`, `rests_j`, `sinks`).  A leader without a good view for ever, beside a follower that rests, ends the start (`SevenLastHomeAlone.blind_over`).
6. **Kind (B).**  Its follower never has the colour of `l`, by 1.  If it rests, and `i` rests on its row, it takes the place of `j`, and `l'` has no good view: `Z ≤ X` fails by `f`, and `Z > X` has three callers (`three`).
7. **The list.**  A half that is not High has two followers that rest (`leaderKinds_two`, from `HalfKept`, for `n ≥ 8`).  With 3 and the lemma `leaderOpen_wrong` of 8150 this gives `LeaderKindsWrong`.

## Status

*Duo* is `D : Duo` (an admitted run of an even team with two leaders `l`, `l'` on the bases `b`, `b'`).  *Led* is `W : HomeLed`.  *Open* is `O : Opn` up to `T` (Duo, a frame at the start, and not over up to `T`) with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame` at the start, `hH : Low` with the bound `H`, and `hN`, `hJ` (`N`, `J` large for
`H`, the number `κ` of colours and `δ / α`); *Bounds+* are the same with `H + 1` in `hN`, `hJ`.  *State* is `S : LeaderKindsState` at `t`.  *View* is `C : LeaderKindsView`, the same for one view with both leaders on their base columns.  *Read* is `R : LeaderOpenRead`, a view with the colours `h` that reads `Z`.  *Team* is `tm : Team`.
*Home* is `home`: both leaders and their targets are on the base columns at `t`.  *Not closing* is `no : ¬ LeaderOpenAny` and `no' : ¬ LeaderKindsAny`.  *Final* is `hF : InFinal`, a final view of `l` with the own colour `a` under `X`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`LeaderKindsClose.over`** | `C : LeaderKindsClose` at `t`, Duo, `n6 : 6 ≤ n`, Led, Bounds, `hE` (`leaderKindsEpochs` epochs from `t` to `T`) | PROVED here, over time, every even `n ≥ 6`, any palette |
| **`over_or_leaderKinds`** | Duo, `n8 : n = 8`, Bounds+, `K : RestRooted` at `s`, Led, `c3 : 3 ≤ κ`, `hE` (`leaderSmallEpochs + leaderKindsEpochs` epochs from `s` to `T`) | PROVED here, over time: over, or `LeaderKindsLeft`, or `HomeRayLeft`; the last two are OPEN |
| **`leaderKinds_join`** (what is taken out) | Duo, `n8 : 8 ≤ n`, Bounds, Led, `h : LeaderOpenLeft` up to `T₁`, `hE` (`leaderKindsEpochs` epochs from `T₁` to `T`) | PROVED here, over time: over, or `LeaderKindsLeft` |
| **`LeaderKindsLeft.old`** | `h : LeaderKindsLeft` | PROVED here: it is part of `LeaderOpenLeft` |
| **`leaderKinds_last`** (the kinds together) | Duo, `n8 : 8 ≤ n`, Led, `S : Stop`, Home, `two : TwoPending`, `St : LeadStep`, Not closing | PROVED here, one state: `LeaderKindsLast` for one of the leaders |
| **`leaderKinds_wrong`** (kind (A), wrong) | Duo, `n8 : 8 ≤ n`, Led, Home, `sink : AllSink`, `K`, `K' : HalfKept` for both halves, `two : TwoPending`, Final, `ff`, `fa`, `own`, `q` (`f`, of the colour `a`, in the half of `l`, `1/4` below its row), `bad` (not of the colour of `l`), Not closing | PROVED here, one state: `LeaderKindsWrong` |
| **`leaderKinds_over`** (kind (B)) | Duo, `n8 : 8 ≤ n`, Led, Home, `sink : AllSink`, Final, `ff`, `fa`, `own`, `q` (`f`, of the colour `a`, in the other half, `1/4` above its row), `no' : ¬ LeaderKindsAny` | PROVED here, one state |
| **`leaderKinds_level`** | Duo, `n6 : 6 ≤ n`, Led, Team, `hp`, `hF`, `hp'`, `hF'` (two final views of leaders) | PROVED here, one state |
| **`leaderKinds_alternative`** | Duo, `n6 : 6 ≤ n`, Led, Team, `hp`, `hF` (a final view of a leader under `X`), `h : LeaderLeftClose` | PROVED here, one state |
| `leaderKinds_off` | Team, `ho` (even), `hl`, `hl'`, `ne` (two leaders), `led'` (the half of `l'` has a follower of its colour), Final, `hu`, `h0` (a follower off its row) | PROVED here, one view |
| `leaderKinds_two` | Duo, `n8 : 8 ≤ n`, `K : HalfKept`, `nh` (the half is not High) | PROVED here, one state |
| `leaderKinds_half` | Duo, `n8 : 8 ≤ n` | PROVED here, one state |
| `leaderKinds_strict` | Duo, Team, `hu`, `own` (a follower in the half of `b`) | PROVED here, one state |
| `leaderKinds_either` | Duo | PROVED here, one state |
| `leaderKinds_led` | Duo, Led | PROVED here, each time |
| `leaderKinds_side_next` | Duo, `hH` (no homecoming), `good` (a good view of `l'` leaves it on its base column), `h` (`l'` is not inside) | PROVED here, one event |
| `LeaderKindsState.next` | State, Open, `n6 : 6 ≤ n`, Led | PROVED here, one event |
| `LeaderKindsState.rests_i`, `.rests_j` | State, Open, Led | PROVED here, one event |
| `LeaderKindsState.sinks` | State, Open, Led, `hu`, `ne` (a follower `u ≠ i`), `v1`, `v2` (`-1/2 < v ≤ 1/4`), `h` (`u` and its target are less than `v` above its row) | PROVED here, one event |
| `LeaderKindsState.lasts` | State, `O : Opn` up to `T`, `n6 : 6 ≤ n`, Led, `t ≤ u ≤ T` | PROVED here, over time |
| `LeaderKindsState.view` | State, Duo, Led, `z`, `z'` (no leader outside) | PROVED here, one state |
| `LeaderKindsState.no_home` | State | PROVED here, one state |
| `LeaderKindsState.blind'` | State, Duo, Led, `hs` (`i` is in the half of `l'`, or `f` is) | PROVED here, one state |
| `LeaderKindsState.blind` | State, Duo, Led, `hs`, `half` (`i` and `f` are in the half of `l`), `hg`, `sunk` (another follower has sunk) | PROVED here, one state |
| `LeaderKindsView.lead_or`, `.led_of` | View, `hp` (a leader) | PROVED here, one view |
| `LeaderKindsView.homes`, `.lead_ne`, `.heights` | View | PROVED here, one view |
| `LeaderKindsView.side`, `.side'` | View, `hp`, `h` (the side of `u`) | PROVED here, one view |
| `LeaderKindsView.three` | View, Read, three followers `i`, `g`, `g'` (`fi`, `fg`, `fg'`, `n1`, `n2`, `n3`) off their rows under `Z` | PROVED here, one view: impossible |
| `LeaderKindsView.below` | View, Read, `hf` (true colours of the followers), `hl` (and of `l`) | PROVED here, one view: `Z < X` |
| `LeaderKindsView.no_across` | View, `hf`, `hq`, `hc` (a leader read rightly), `c`, `o` (`i` has its colour and is in the other half) | PROVED here, one view: impossible |
| `LeaderKindsView.no_true` | View, Read, `all` (true colours) | PROVED here, one view: impossible |
| `LeaderKindsView.final'` | View, `hs` (as in `blind'`), `hF` (a final view of `l'`) | PROVED here, one view: impossible |
| `LeaderKindsView.final` | View, `hs`, `half`, `low` (`f` is below its row), `hF` (a final view of `l`) | PROVED here, one view |
| `LeaderKindsView.no_service` | View, `hp`, `hI : InService` | PROVED here, one view: impossible |
| `LeaderKindsView.look` | View, `n6 : 6 ≤ n`, `hp`, `hT` (a look of a leader), `hH`, `hW` (no homecoming, no complete break), `hS` (a good view) | PROVED here, one look |
| `LeaderKindsView.still_of` | View, `hu`, `hg`, `ne`, `near` (`u` and `g` are together at most `1/4` off their rows), `hT` (a look of `u`) | PROVED here, one look |
| `LeaderKindsView.still_i`, `.still_j` | View, `hT` (a look of `i`, of `j`) | PROVED here, one look |
| `LeaderKindsView.sink` | View, `hu`, `ne`, `low` (less than `1/4` above its row), `hT` (a look of `u`) | PROVED here, one look |
| `leaderKinds_side` | `ho` (even), `hb`, `hb'`, `ne`, `hβ` (bases), `h` | PROVED here |
| `leaderKinds_one` | Team, `ho` (even), `fi`, `fj`, `hq`, `hq'`, `c`, `c'`, and that `i` and `j` are the nearest callers of the leaders `q`, `q'` of one base | PROVED here, one view |
| `leaderKinds_across` | Team, `hq`, `led`, `o`, `c`, and that `i` is the nearest of its colour | PROVED here, one view: impossible |
| `leaderKinds_lift` | `c` (the colour of `g` is read rightly) | PROVED here |
| `LeaderKindsWhy`, `LeaderKindsView`, `LeaderKindsState`, `leaderKindsEpochs`, `LeaderKindsSunk`, `LeaderKindsClose`, `LeaderKindsAny`, `LeaderKindsRests`, `LeaderKindsHigh`, `LeaderKindsFirsts`, `LeaderKindsWrong`, `LeaderKindsLast`, `LeaderKindsLeft` | | DEFINED |

Everything is a proof.  No search and no simulation was made for this file; the argument was found by hand.  The order of the steps from the closing state to the end of the start follows `SevenLastManyEightLeaderOpen.lean`.

## Not covered here

* **`LeaderKindsLeft`**, OPEN, in both parts, each at a state that is a closing state neither of `LeaderOpenAny` nor of `LeaderKindsAny`:
  * **(B)** `Astray` with `HomeSmall` and `Joined`: nothing new but that both sorts of closing states are out.  If the targets of both leaders are off their base columns, it is still not shown that `HomeSmall` and `Joined` speak of the same leader (item (4) of the task: open);
  * **(L)** `LeadStep` with `LeaderLeftClose`, both alternatives, with `LeaderKindsLast` for one leader.  Left are:
    * kind (A) with a wrong own colour, in the two cases (1) and (2) of `LeaderKindsWrong` (see the first table);
    * kind (A) with the true own colour: all of it;
    * kind (B), if its follower is pending or no follower rests on its row;
    * kind (C), `l` below `X`: all of it.
* That no run reaches (L) or (B) without a closing state: neither shown nor excluded.  No run that reaches `LeaderKindsLeft` is given, in either part, and none that is never over.
* That `LeaderKindsLeft` is strictly smaller than `LeaderOpenLeft` as a statement on runs: no run in the difference is given.
* That the second alternative of `LeaderLeftClose` occurs in a run: not shown.
* **`HomeRayLeft`**: OPEN, of other tasks.  So it is not proved that the start is over in the class `HomeLed`.
* `over_or_leaderKinds` for two colours only (`κ ≤ 2`), for `n ≥ 10`, outside `HomeLed`, and for starts that are not `RestRooted`.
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

namespace SevenLastManyEightLeaderKinds

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenSeenInside (seenBy)
open SevenHaltSix (base_of_offs)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseBreak (Low Opn)
open SevenSeenService (halfOf mem_half below)
open SevenLooseHalves (Nearest KeptAt)
open SevenLoosePending (HalfKept)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastOutsideOld (RestRooted)
open SevenLastMono (team_in out_stay)
open SevenLastHomeAlone (blind_over)
open SevenLastTwoOld (offRows)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastBareJoin (HomeSmall bareEpochs)
open SevenLastHueAfterOld (over_or_huesEight)
open SevenLastManyEightTwoWear (HomeLed)
open SevenLastManyEightHomeNext (HomeRayLeft)
open SevenLastHomeInPerchJoin (Joined)
open SevenLastManyEightLeaderLeft (LeaderLeftClose)
open SevenLastManyEightLeaderSmall (leaderSmallEpochs)
open SevenLastManyEightLeaderClose
open SevenLastManyEightLeaderOpen

/-! ## 1. What one view reads, if each half has a follower of the colour of its leader -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col h : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β γ ρ X Z : ℝ} {l l' f g g' i j u p q q' : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- The half of a follower strictly on the side of `b`. -/
theorem leaderKinds_side (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hβ : Base n β) {v : ℝ} (h : 0 < v * b) : (Own β v → β = b) ∧ (¬ Own β v → β = b') := by
  have e' := SevenLastHomeWide.bases ho hb hb' ne
  by_cases hc : β = b
  · subst hc
    exact ⟨fun _ => rfl, fun h' => absurd h.le h'⟩
  · have e'' := SevenLastHomeWide.bases ho hb hβ (Ne.symm hc)
    refine ⟨fun h' => ?_, fun _ => e''.trans e'.symm⟩
    unfold Own at h'
    rw [e''] at h'
    linarith

/-- A leader has one caller. -/
theorem leaderKinds_one (tm : Team x col e) (ho : ¬ Odd n) (fi : Foll n (x i).1) (fj : Foll n (x j).1) (hq : Leads x γ q) (hq' : Leads x γ q') (c : h q = h i) (c' : h q' = h j)
    (mi : ∀ g, Foll n (x g).1 → h g = h i → |(x i).1 - γ| ≤ |(x g).1 - γ|) (mj : ∀ g, Foll n (x g).1 → h g = h j → |(x j).1 - γ| ≤ |(x g).1 - γ|) : i = j := by
  obtain rfl := tm.lead_one hq hq'
  have hc : h i = h j := c.symm.trans c'
  exact tm.foll_inj fi fj (dist_one ho hq.1 (tm.onCol fi) (tm.onCol fj) (le_antisymm (mi j fj hc.symm) (mj i fi hc)))

/-- **A leader whose colour is read rightly is not called from across**, if its half has a follower of its colour: that one is nearer. -/
theorem leaderKinds_across (tm : Team x col e) (hq : Leads x γ q) (led : ∃ w, Foll n (x w).1 ∧ Own γ (x w).1 ∧ col w = col q) (o : ¬ Own γ (x i).1) (c : col q = col i)
    (mi : ∀ g, Foll n (x g).1 → col g = col i → |(x i).1 - γ| ≤ |(x g).1 - γ|) : False := by
  obtain ⟨w, w1, w2, w3⟩ := led
  exact absurd (mi w w1 (w3.trans c)) (not_le.2 (own_closer hq.1 (tm.onCol w1) w2 o))

/-- The lift over the row of the true colour, with the level `X` in the place of `Z`. -/
theorem leaderKinds_lift (c : h g = col g) : leaderOpenLift x col h Z g = gap col x X g + (X - Z) := by
  rw [leaderOpenLift_true c, SevenLastHomeFew.gap_shift (X := X)]; ring

/-- **Why a view that has `l` right reads below `X`**: `f` does not have the colour of `l`; and it is in the half of `l`, below its row under `X`; or it is in the other half, exactly `1/4` above its row, it is `j`, and beside `i` two other followers are less than `1/4` above their rows. -/
def LeaderKindsWhy (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (l f i j : Fin n) (X : ℝ) : Prop :=
  col f ≠ col l ∧ ((0 < (x f).1 * b ∧ gap col x X f < 0) ∨
    ((x f).1 * b < 0 ∧ j = f ∧ gap col x X f = 1 / 4 ∧ ∃ g g', (Inner n (x g).1 ∧ Inner n (x g').1) ∧ (g ≠ g' ∧ g ≠ i ∧ g' ≠ i) ∧ gap col x X g < 1 / 4 ∧ gap col x X g' < 1 / 4))

/-- **Both leaders on their base columns, each with a follower of its colour in its half; `i` is on its row under `X`; `j` is at most `1/4` off its row, and if it is on its row it does not have the colour of `i`**; and `f` as in `LeaderKindsWhy`. -/
structure LeaderKindsView (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' f i j : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  home : (x l).1 = b
  home' : (x l').1 = b'
  led : ∃ w, Foll n (x w).1 ∧ Own b (x w).1 ∧ col w = col l
  led' : ∃ w, Foll n (x w).1 ∧ Own b' (x w).1 ∧ col w = col l'
  ff : Inner n (x f).1
  ii : Inner n (x i).1
  jj : Inner n (x j).1
  ij : i ≠ j
  on : gap col x X i = 0
  off : |gap col x X j| ≤ 1 / 4 ∧ (gap col x X j = 0 → col j ≠ col i)
  why : LeaderKindsWhy x col b l f i j X

namespace LeaderKindsView

variable (C : LeaderKindsView x col e b b' l l' f i j X)

include C

theorem lead_or (hp : Leads x β p) : (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
  by_cases h : β = b
  · subst h; exact .inl ⟨rfl, C.tm.lead_one hp C.lead⟩
  · obtain rfl : β = b' := (SevenLastHomeWide.bases C.even C.lead.1 hp.1 (Ne.symm h)).trans (SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne).symm
    exact .inr ⟨rfl, C.tm.lead_one hp C.lead'⟩

theorem homes : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.home, C.home']

theorem led_of (hp : Leads x β p) : ∃ w, Foll n (x w).1 ∧ Own β (x w).1 ∧ col w = col p := by
  rcases C.lead_or hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.led, C.led']

theorem lead_ne : l ≠ l' := fun h => C.ne (C.tm.lead_base C.lead (h ▸ C.lead'))

theorem side (hp : Leads x β p) (h : 0 < (x u).1 * b) : (Own β (x u).1 → p = l) ∧ (¬ Own β (x u).1 → p = l') := by
  obtain ⟨h1, h2⟩ := leaderKinds_side C.even C.lead.1 C.lead'.1 C.ne hp.1 h
  exact ⟨fun h => C.tm.lead_one hp (h1 h ▸ C.lead), fun h => C.tm.lead_one hp (h2 h ▸ C.lead')⟩

theorem side' (hp : Leads x β p) (h : 0 < (x u).1 * b') : (Own β (x u).1 → p = l') ∧ (¬ Own β (x u).1 → p = l) := by
  obtain ⟨h1, h2⟩ := leaderKinds_side C.even C.lead'.1 C.lead.1 C.ne.symm hp.1 h
  exact ⟨fun h => C.tm.lead_one hp (h1 h ▸ C.lead'), fun h => C.tm.lead_one hp (h2 h ▸ C.lead)⟩

/-- Three followers cannot all be off the rows of one view. -/
theorem three (R : LeaderOpenRead x col h Z) (fi : Foll n (x i).1) (fg : Foll n (x g).1) (fg' : Foll n (x g').1) (n1 : g ≠ g') (n2 : g ≠ i) (n3 : g' ≠ i)
    (o : leaderOpenLift x col h Z i ≠ 0) (o1 : leaderOpenLift x col h Z g ≠ 0) (o2 : leaderOpenLift x col h Z g' ≠ 0) : False := by
  obtain ⟨γ₀, q₀, hq₀, c₀, -, m₀⟩ := R.call i fi o
  obtain ⟨γ₁, q₁, hq₁, c₁, -, m₁⟩ := R.call g fg o1
  obtain ⟨γ₂, q₂, hq₂, c₂, -, m₂⟩ := R.call g' fg' o2
  have key : γ₀ = γ₁ ∨ γ₀ = γ₂ ∨ γ₁ = γ₂ := by
    rcases C.lead_or hq₀ with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rcases C.lead_or hq₁ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases C.lead_or hq₂ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp [h0, h1, h2]
  rcases key with h | h | h <;> subst h
  · exact n2 (leaderKinds_one C.tm C.even fi fg hq₀ hq₁ c₀ c₁ m₀ m₁).symm
  · exact n3 (leaderKinds_one C.tm C.even fi fg' hq₀ hq₂ c₀ c₂ m₀ m₂).symm
  · exact n1 (leaderKinds_one C.tm C.even fg fg' hq₁ hq₂ c₁ c₂ m₁ m₂)

/-- **A view that has all followers and `l` right reads below `X`**, and only in the first case of `LeaderKindsWhy`. -/
theorem below (R : LeaderOpenRead x col h Z) (hf : ∀ g, Foll n (x g).1 → h g = col g) (hl : h l = col l) : 0 < X - Z ∧ 0 < (x f).1 * b := by
  have lf := leaderKinds_lift (x := x) (X := X) (Z := Z) (hf f C.ff.foll)
  -- `f` cannot call `l`
  have no : ∀ {γ q}, Leads x γ q → h q = h f → q ≠ l := fun hq c hq' => by
    subst hq'
    exact C.why.1 (by rw [← hf f C.ff.foll, ← c, hl])
  rcases C.why.2 with ⟨half, low⟩ | ⟨half, rfl, up, g, g', ⟨ig, ig'⟩, ⟨n1, n2, n3⟩, lg, lg'⟩
  · refine ⟨?_, half⟩
    by_contra hz
    have neg : leaderOpenLift x col h Z f < 0 := by rw [lf]; linarith [not_lt.1 hz]
    obtain ⟨γ, q, hq, c, t, -⟩ := R.call f C.ff.foll neg.ne
    exact no hq c ((C.side hq half).1 (t.resolve_right fun h => by linarith [h.1]).2)
  · exfalso
    have li := leaderKinds_lift (x := x) (X := X) (Z := Z) (hf i C.ii.foll)
    rw [C.on, zero_add] at li
    rw [up] at lf
    have nf := abs_le.1 (R.near j C.ff.foll)
    have ni := abs_le.1 (R.near i C.ii.foll)
    rw [lf] at nf
    rw [li] at ni
    have half' : 0 < (x j).1 * b' := by rw [SevenLastHomeWide.bases C.even C.lead.1 C.lead'.1 C.ne]; linarith
    rcases (by linarith : (0 : ℝ) ≤ 1 / 4 + (X - Z)).eq_or_lt with h0 | h0
    · refine C.three R C.ii.foll ig.foll ig'.foll n1 n2 n3 (by rw [li]; intro h; linarith) ?_ ?_
      · rw [leaderKinds_lift (X := X) (hf g ig.foll)]; exact (by linarith : gap col x X g + (X - Z) < 0).ne
      · rw [leaderKinds_lift (X := X) (hf g' ig'.foll)]; exact (by linarith : gap col x X g' + (X - Z) < 0).ne
    · obtain ⟨γ, q, hq, c, t, -⟩ := R.call j C.ff.foll (by rw [lf]; exact h0.ne')
      rw [lf] at t
      exact no hq c ((C.side' hq half').2 (t.resolve_left fun h => by linarith [h.1]).2)

/-- `i` is not the caller of a leader that is read rightly, from across. -/
theorem no_across (hf : ∀ g, Foll n (x g).1 → h g = col g) (hq : Leads x γ q) (hc : h q = col q) (c : h q = h i) (o : ¬ Own γ (x i).1)
    (mi : ∀ g, Foll n (x g).1 → h g = h i → |(x i).1 - γ| ≤ |(x g).1 - γ|) : False := by
  have hi := hf i C.ii.foll
  exact leaderKinds_across C.tm hq (C.led_of hq) o (by rw [← hc, c, hi]) fun g hg hgc => mi g hg (by rw [hf g hg, hi, hgc])

/-- **No view has all robots right.** -/
theorem no_true (R : LeaderOpenRead x col h Z) (all : ∀ g, h g = col g) : False := by
  have hf : ∀ g, Foll n (x g).1 → h g = col g := fun g _ => all g
  obtain ⟨d, -⟩ := C.below R hf (all l)
  have li := leaderKinds_lift (x := x) (X := X) (Z := Z) (all i)
  rw [C.on, zero_add] at li
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call i C.ii.foll (by rw [li]; exact d.ne')
  rw [li] at t
  exact C.no_across hf hq (all q) c (t.resolve_left fun h => by linarith [h.1]).2 mi

/-- **`l'` sees no final phase** if `i` is in its half, or `f` is. -/
theorem final' (hs : 0 < (x i).1 * b' ∨ (x f).1 * b < 0) (hF : InFinal n (palette col) (seenBy col x l' a) Z) : False := by
  have R := LeaderOpenRead.of_final C.tm C.lead' hF
  have hf : ∀ g, Foll n (x g).1 → leaderOpenHue col l' a g = col g := fun g hg => leaderOpenHue_ne (ne_of C.tm hg C.lead')
  have hl : leaderOpenHue col l' a l = col l := leaderOpenHue_ne C.lead_ne
  obtain ⟨d, half⟩ := C.below R hf hl
  have hs := hs.resolve_right (by linarith)
  have li := leaderKinds_lift (x := x) (X := X) (Z := Z) (hf i C.ii.foll)
  rw [C.on, zero_add] at li
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call i C.ii.foll (by rw [li]; exact d.ne')
  rw [li] at t
  have o := (t.resolve_left fun h => by linarith [h.1]).2
  obtain rfl := (C.side' hq hs).2 o
  exact C.no_across hf hq hl c o mi

/-- **`l` reads only `X`** if `i` and `f` are in its half and `f` is below its row; and then every other follower that is below its row calls `l'`. -/
theorem final (hs : 0 < (x i).1 * b) (half : 0 < (x f).1 * b) (low : gap col x X f < 0) (hF : InFinal n (palette col) (seenBy col x l a) Z) :
    Z = X ∧ ∀ g, Inner n (x g).1 → g ≠ f → gap col x X g < 0 → Caller col x b' l' g := by
  have R := LeaderOpenRead.of_final C.tm C.lead hF
  have hf : ∀ g, Foll n (x g).1 → leaderOpenHue col l a g = col g := fun g hg => leaderOpenHue_ne (ne_of C.tm hg C.lead)
  have hl : leaderOpenHue col l a l' = col l' := leaderOpenHue_ne C.lead_ne.symm
  have li := leaderKinds_lift (x := x) (X := X) (Z := Z) (hf i C.ii.foll)
  rw [C.on, zero_add] at li
  -- while `Z` is not below `X`, `f` calls `l`
  have callf : X - Z ≤ 0 → ∃ γ, Leads x γ l ∧ leaderOpenHue col l a l = leaderOpenHue col l a f ∧
      ∀ g, Foll n (x g).1 → leaderOpenHue col l a g = leaderOpenHue col l a f → |(x f).1 - γ| ≤ |(x g).1 - γ| := fun hz => by
    have neg : leaderOpenLift x col (leaderOpenHue col l a) Z f < 0 := by rw [leaderKinds_lift (X := X) (hf f C.ff.foll)]; linarith
    obtain ⟨γ, q, hq, c, t, mi⟩ := R.call f C.ff.foll neg.ne
    obtain rfl := (C.side hq half).1 (t.resolve_right fun h => by linarith [h.1]).2
    exact ⟨γ, hq, c, mi⟩
  have hZ : Z = X := by
    by_contra hZ
    have d0 : X - Z ≠ 0 := sub_ne_zero.2 (Ne.symm hZ)
    obtain ⟨γ, q, hq, c, t, mi⟩ := R.call i C.ii.foll (by rw [li]; exact d0)
    rw [li] at t
    rcases t with ⟨d, o⟩ | ⟨d, o⟩
    · obtain rfl := (C.side hq hs).1 o
      obtain ⟨γ', hq', c', mi'⟩ := callf d.le
      obtain rfl := C.tm.lead_base hq hq'
      have := leaderKinds_one C.tm C.even C.ii.foll C.ff.foll hq hq' c c' mi mi'
      have on := C.on
      rw [this] at on
      linarith
    · obtain rfl := (C.side hq hs).2 o
      exact C.no_across hf hq hl c o mi
  subst hZ
  refine ⟨rfl, fun g hg ne hlow => ?_⟩
  have lg := leaderKinds_lift (x := x) (X := Z) (Z := Z) (hf g hg.foll)
  rw [sub_self, add_zero] at lg
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call g hg.foll (by rw [lg]; exact hlow.ne)
  rcases C.lead_or hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨γ', hq', c', mi'⟩ := callf (sub_self Z).le
    obtain rfl := C.tm.lead_base hq hq'
    exact absurd (leaderKinds_one C.tm C.even hg.foll C.ff.foll hq hq' c c' mi mi') ne
  · rw [hl, hf g hg.foll] at c
    exact ⟨hg.foll, c.symm, fun k hk hkc => mi k hk (by rw [hf k hk, hf g hg.foll, hkc, c])⟩

/-- The same for all places: `i` and `j` are at two heights. -/
theorem heights : (x i).2 ≠ (x j).2 := fun h => by
  have on := C.on
  obtain ⟨o1, o2⟩ := C.off
  have h3 := abs_le.1 o1
  have hc : col j = col i := by
    refine rk_close (mem_palette col j) (mem_palette col i) ?_
    unfold gap rowOf row at on h3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine o2 ?_ hc
  unfold gap rowOf at on ⊢
  rw [hc, ← h]; exact on

/-- **No leader sees a service.** -/
theorem no_service (hp : Leads x β p) (hI : InService n (palette col) (seenBy col x p a) Z) : False := by
  obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
  have at_ : ∀ {g}, Inner n (x g).1 → (x g).2 = Z ∨ (x g).2 = rowOf col Z g := fun {g} hg => by
    rcases (S.foll g hg.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
    · exact h
    · exact (SevenMixed.sig_off hq.1 (C.tm.onCol hg.foll) ho hg.foll (rk_pos (mem_palette col g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (C.homes ρ q hq))).elim
  have r1 : ∀ g, (1 : ℝ) ≤ rk (palette col) (col g) := fun g => by exact_mod_cast rk_pos (mem_palette col g)
  have on := C.on
  obtain ⟨o1, o2⟩ := abs_le.1 C.off.1
  by_cases hZ : Z = X
  · subst hZ
    have hr := r1 f
    have : gap col x Z f < 0 ∨ gap col x Z f = 1 / 4 := C.why.2.imp And.right fun h => h.2.2.1
    unfold gap rowOf row at this
    rcases at_ C.ff with h | h
    · rcases this with h' | h' <;> linarith
    · unfold rowOf row at h
      rcases this with h' | h' <;> linarith
  have hi : (x i).2 = Z := (at_ C.ii).resolve_right fun h => hZ (by unfold gap rowOf row at on; unfold rowOf row at h; linarith)
  rcases at_ C.jj with h | h
  · exact C.heights (hi.trans h.symm)
  · have := r1 i
    unfold gap rowOf row at on o1 o2
    unfold rowOf row at h
    linarith

/-- **A good view leaves a leader on its base column.** -/
theorem look (n6 : 6 ≤ n) (hp : Leads x β p) (hT : Turn col x p ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p) : z.1 = β := by
  obtain ⟨c, hc, -, Z, hI | hF⟩ := hS
  · exact (C.no_service hp hI).elim
  have R := LeaderOpenRead.of_final C.tm hp hF
  have hex : ∃ g, Foll n (x g).1 ∧ gap col x Z g = 0 := by
    obtain ⟨g, -, h1, h2⟩ := SevenHaltSix.row_two (Ξ := Z) C.tm n6 C.even (fun g hg h0 => by
        have ng := leaderOpenHue_ne (col := col) (a := c) (ne_of C.tm hg hp)
        obtain ⟨γ, q, hq, -, -, h⟩ := R.call g hg (by rw [leaderOpenLift_true ng]; exact h0)
        exact ⟨γ, hq.1, fun k hk hkc => h k hk (by rw [ng, leaderOpenHue_ne (ne_of C.tm hk hp), hkc])⟩)
      (fun g g' hg hg' h h' => SevenLooseHalt.one_colour C.tm hp hF hg' hg (SevenHaltSix.lev_ne h') (SevenHaltSix.lev_ne h)) p
    exact ⟨g, h1, h2⟩
  obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even hp hT hH hW
    (fun β p hp => by rw [C.homes β p hp]; exact not_out (ne_zero C.tm.n5 C.even hp.1) (offs_base (ne_zero C.tm.n5 C.even hp.1)).le) hc hF hex
  have h1 : zt.1 = β := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.homes β p hp]; ring

/-- A follower stays if it is near its row and another one is. -/
theorem still_of (hu : Inner n (x u).1) (hg : Inner n (x g).1) (ne : g ≠ u) (near : |gap col x X u| + |gap col x X g| ≤ 1 / 4) (hT : Turn col x u ρ z) : z = x u := by
  rcases SevenLastFalls.look_read C.tm C.even hu.foll hT C.homes with h | ⟨a, Z, V, -⟩
  · exact h
  exfalso
  have ea : a = col u := by
    have h1 := (V.others g ne hg.foll).1
    rw [SevenLastHomeFew.gap_shift (X := X)] at h1
    have h2 := V.own.1
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    have p5 := neg_abs_le (gap col x X u)
    have p6 := le_abs_self (gap col x X u)
    have p7 := neg_abs_le (gap col x X g)
    have p8 := le_abs_self (gap col x X g)
    have eu : gap col x X u = (x u).2 - (X - (rk (palette col) (col u) + 1 / 2)) := rfl
    unfold row at p3 p4
    exact rk_close V.mem (mem_palette col u) (abs_lt.2 ⟨by linarith, by linarith⟩)
  subst ea
  exact C.no_true (LeaderOpenRead.of_views C.tm hu.foll V) fun g => by
    by_cases h : g = u
    · rw [h, leaderOpenHue_self]
    · exact leaderOpenHue_ne h

theorem still_i (hT : Turn col x i ρ z) : z = x i := C.still_of C.ii C.jj C.ij.symm (by rw [C.on, abs_zero, zero_add]; exact C.off.1) hT

theorem still_j (hT : Turn col x j ρ z) : z = x j := C.still_of C.jj C.ii C.ij (by rw [C.on, abs_zero, add_zero]; exact C.off.1) hT

/-- **Who is less than `1/4` above its row stays, or goes to `1/2` or more below it.** -/
theorem sink (hu : Inner n (x u).1) (ne : u ≠ i) (low : gap col x X u < 1 / 4) (hT : Turn col x u ρ z) : z = x u ∨ z.2 - rowOf col X u ≤ -(1 / 2) := by
  rcases SevenLastFalls.look_read C.tm C.even hu.foll hT C.homes with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
  · exact .inl h
  right
  have ha : a ≠ col u := by
    rintro rfl
    exact C.no_true (LeaderOpenRead.of_views C.tm hu.foll V) fun g => by
      by_cases h : g = u
      · rw [h, leaderOpenHue_self]
      · exact leaderOpenHue_ne h
  have hz := (V.others i ne.symm C.ii.foll).1
  rw [SevenLastHomeFew.gap_shift (X := X), C.on] at hz
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hR : rowOf col X u = X - (rk (palette col) (col u) + 1 / 2) := rfl
  have hr : row Z (rk (palette col) a) = Z - (rk (palette col) a + 1 / 2) := rfl
  have low' : (x u).2 - rowOf col X u < 1 / 4 := low
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨-, s2⟩ := abs_le.1 hs
  have hk : (rk (palette col) (col u) : ℝ) + 1 ≤ rk (palette col) a := by
    rcases Nat.lt_trichotomy (rk (palette col) (col u)) (rk (palette col) a) with h | h | h
    · exact_mod_cast h
    · exact absurd (rk_eq_of_mem V.mem (mem_palette col u) h.symm) ha
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col u) := by exact_mod_cast h
      linarith
  have aim : row Z (rk (palette col) a) + s - rowOf col X u ≤ -(1 / 2) := by linarith
  have deep : (x u).2 - rowOf col X u ≤ -(1 / 2) := by linarith
  rw [ez]
  nlinarith [mul_nonneg g0 (sub_nonneg.2 aim), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 deep)]

end LeaderKindsView

end static

/-! ## 2. The state that lasts -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j u p : Fin w.1.n} {s s₀ t v T N J : ℕ} {H X y : ℝ}

/-- **The closing state of the class `HomeLed`**, a condition on places and targets at one time `t`.  `i` rests on its row under `X`.  `j` rests at most `1/4` off its row, and if it is on its row it does not have the colour of `i`.  `f` does not have the colour of `l`; and
(1) `f` is in the half of `l`, below its row, with its target; or (2) `f = j` is in the other half, `1/4` above its row, and beside `i` two other followers are less than `1/4` above their rows, with their targets.  No leader is inside. -/
structure LeaderKindsState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f i j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  ff : Inner w.1.n (plc r α c t f).1
  ii : Inner w.1.n (plc r α c t i).1
  jj : Inner w.1.n (plc r α c t j).1
  ij : i ≠ j
  row : gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i = plc r α c t i
  near : (|gap w.1.col (plc r α c t) X j| ≤ 1 / 4 ∧ (gap w.1.col (plc r α c t) X j = 0 → w.1.col j ≠ w.1.col i)) ∧ tgt r α c t j = plc r α c t j
  hue : w.1.col f ≠ w.1.col l
  why : (0 < (plc r α c t f).1 * b ∧ gap w.1.col (plc r α c t) X f < 0 ∧ gap w.1.col (tgt r α c t) X f < 0) ∨
    ((plc r α c t f).1 * b < 0 ∧ j = f ∧ gap w.1.col (plc r α c t) X f = 1 / 4 ∧ ∃ g g', (Inner w.1.n (plc r α c t g).1 ∧ Inner w.1.n (plc r α c t g').1) ∧ (g ≠ g' ∧ g ≠ i ∧ g' ≠ i) ∧
      (gap w.1.col (plc r α c t) X g < 1 / 4 ∧ gap w.1.col (tgt r α c t) X g < 1 / 4) ∧ gap w.1.col (plc r α c t) X g' < 1 / 4 ∧ gap w.1.col (tgt r α c t) X g' < 1 / 4)
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

/-- One look of a leader that has only views that leave it on its base column. -/
theorem leaderKinds_side_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (good : Turn w.1.col (plc r α c t) l' (δ / α) (tgt r α c (t + 1) l') → Snd w.1.col (plc r α c t) l' → (tgt r α c (t + 1) l').1 = b')
    (h : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  obtain ⟨s1, s2⟩ := h
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · have h : offs b' (partWay (plc r α c t l') (tgt r α c t l') β).1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := offs_mix D.b0' _ _ β
    rw [e1, e2, h]
    exact ⟨by nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1], s2⟩
  · rw [e1]
    refine ⟨s1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · rw [good hT hS, offs_base D.b0']
    · exact (le_min (by norm_num) s1).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- The followers of the colours of the leaders, at each time. -/
theorem leaderKinds_led (D : Duo r α c e b b' l l') (W : HomeLed r α c b b' l l') (t : ℕ) :
    (∃ v, Foll w.1.n (plc r α c t v).1 ∧ Own b (plc r α c t v).1 ∧ w.1.col v = w.1.col l) ∧ ∃ v, Foll w.1.n (plc r α c t v).1 ∧ Own b' (plc r α c t v).1 ∧ w.1.col v = w.1.col l' := by
  obtain ⟨⟨v, h1, h2, h3⟩, v', h1', h2', h3'⟩ := W
  exact ⟨⟨v, (D.inner t h1).foll, by rw [D.column t h1]; exact h2, h3⟩, v', (D.inner t h1').foll, by rw [D.column t h1']; exact h2', h3'⟩

namespace LeaderKindsState

variable (S : LeaderKindsState r α c b b' l l' f i j X t)

include S

/-- While no leader is outside the places are those of `LeaderKindsView`. -/
theorem view (D : Duo r α c e b b' l l') (W : HomeLed r α c b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    LeaderKindsView (plc r α c t) w.1.col e b b' l l' f i j X := by
  obtain ⟨w1, w2⟩ := leaderKinds_led D W t
  refine ⟨team_in D z z', D.even, D.lead t, D.lead' t, D.ne, base_of_offs D.b0 (le_antisymm z S.side.1), base_of_offs D.b0' (le_antisymm z' S.side'.1), w1, w2, S.ff, S.ii, S.jj, S.ij, S.row.1, S.near.1, S.hue, ?_⟩
  refine S.why.imp (fun h => ⟨h.1, h.2.1⟩) fun ⟨h1, h2, h3, g, g', h4, h5, h6, h7⟩ => ⟨h1, h2, h3, g, g', h4, h5, h6.1, h7.1⟩

/-- **No homecoming**, wherever the leaders are. -/
theorem no_home : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  have h := (h1 i S.ii).trans (h1 j S.jj).symm
  have on := S.row.1
  obtain ⟨o1, o2⟩ := S.near.1
  have h3 := abs_le.1 o1
  have hc : w.1.col j = w.1.col i := by
    refine rk_close (mem_palette _ j) (mem_palette _ i) ?_
    unfold gap rowOf Async.row at on h3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine o2 ?_ hc
  unfold gap rowOf at on ⊢
  rw [hc, ← h]; exact on

/-- `i` rests after one event. -/
theorem rests_i (O : Opn r α c e b b' l l' T) (W : HomeLed r α c b b' l l') (ht : t ≤ T) : plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2, S.row.2]
    exact ⟨by unfold partWay; simp, rfl⟩
  · refine ⟨by rw [e1], ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact out_stay O ht S.ii hT (D.lead t) z
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact out_stay O ht S.ii hT (D.lead' t) z'
    exact (S.view D W z z').still_i hT

/-- So does `j`. -/
theorem rests_j (O : Opn r α c e b b' l l' T) (W : HomeLed r α c b b' l l') (ht : t ≤ T) : plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = plc r α c t j := by
  have D := O.duo
  rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2, S.near.2]
    exact ⟨by unfold partWay; simp, rfl⟩
  · refine ⟨by rw [e1], ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact out_stay O ht S.jj hT (D.lead t) z
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact out_stay O ht S.jj hT (D.lead' t) z'
    exact (S.view D W z z').still_j hT

/-- **Who is less than `v` above its row, with its target, stays so**, for every `v` from `-1/2` to `1/4`. -/
theorem sinks {v : ℝ} (O : Opn r α c e b b' l l' T) (W : HomeLed r α c b b' l l') (ht : t ≤ T) (hu : Inner w.1.n (plc r α c t u).1) (ne : u ≠ i) (v1 : -(1 / 2) < v) (v2 : v ≤ 1 / 4)
    (h : gap w.1.col (plc r α c t) X u < v ∧ gap w.1.col (tgt r α c t) X u < v) : gap w.1.col (plc r α c (t + 1)) X u < v ∧ gap w.1.col (tgt r α c (t + 1)) X u < v := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := h
  unfold gap at h1 h2 ⊢
  rcases D.one t u with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · rw [e1, e2]
    refine ⟨?_, h2⟩
    show (plc r α c t u).2 + β * ((tgt r α c t u).2 - (plc r α c t u).2) - _ < _
    rcases b0.eq_or_lt with rfl | b0
    · linarith
    · nlinarith [mul_pos b0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1.le)]
  · rw [e1]
    refine ⟨h1, ?_⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · rw [out_stay O ht hu hT (D.lead t) z]; exact h1
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · rw [out_stay O ht hu hT (D.lead' t) z']; exact h1
    rcases (S.view D W z z').sink hu ne (by unfold gap; linarith) hT with h | h
    · rw [h]; exact h1
    · linarith

/-- **The state lasts** while the start is open. -/
theorem next (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (W : HomeLed r α c b b' l l') (ht : t ≤ T) : LeaderKindsState r α c b b' l l' f i j X (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have hW := O.no_wait ht
  obtain ⟨i1, i2⟩ := S.rests_i O W ht
  obtain ⟨j1, j2⟩ := S.rests_j O W ht
  have gi : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i := by unfold gap; rw [i1]
  have gj : gap w.1.col (plc r α c (t + 1)) X j = gap w.1.col (plc r α c t) X j := by unfold gap; rw [j1]
  have cf := D.column (t + 1) S.ff
  have on := S.row.1
  refine ⟨D.inner _ S.ff, D.inner _ S.ii, D.inner _ S.jj, S.ij, ⟨by rw [gi]; exact on, by rw [i1, i2]⟩, ⟨by rw [gj]; exact S.near.1, by rw [j1, j2]⟩, S.hue, ?_, ?_, ?_⟩
  · rw [cf]
    rcases S.why with ⟨h1, h2⟩ | ⟨h1, h2, h3, g, g', ⟨h4, h4'⟩, ⟨n1, n2, n3⟩, h6, h7⟩
    · exact .inl ⟨h1, S.sinks O W ht S.ff (fun h => by rw [h] at h2; linarith [h2.1]) (by norm_num) (by norm_num) h2⟩
    · refine .inr ⟨h1, h2, ?_, g, g', ⟨D.inner _ h4, D.inner _ h4'⟩, ⟨n1, n2, n3⟩, S.sinks O W ht h4 n2 (by norm_num) le_rfl h6, S.sinks O W ht h4' n3 (by norm_num) le_rfl h7⟩
      subst h2; rw [gj]; exact h3
  · refine leaderKinds_side_next D.symm hH (fun hT hS => ?_) S.side
    obtain ⟨z, z'⟩ := in_of_snd D hS
    exact (S.view D W z z').look n6 (D.lead t) hT hH hW hS
  · refine leaderKinds_side_next D hH (fun hT hS => ?_) S.side'
    obtain ⟨z, z'⟩ := in_of_snd D hS
    exact (S.view D W z z').look n6 (D.lead' t) hT hH hW hS

theorem lasts (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (W : HomeLed r α c b b' l l') : ∀ u, t ≤ u → u ≤ T → LeaderKindsState r α c b b' l l' f i j X u := fun u tu => by
  induction u, tu using Nat.le_induction with
  | base => exact fun _ => S
  | succ u _ ih => exact fun h => (ih (by omega)).next O n6 W (by omega)

/-- **`l'` has no good view**, if `i` is in its half, or `f` is. -/
theorem blind' (D : Duo r α c e b b' l l') (W : HomeLed r α c b b' l l') (hs : 0 < (plc r α c t i).1 * b' ∨ (plc r α c t f).1 * b < 0) : ¬ Snd w.1.col (plc r α c t) l' := fun h => by
  obtain ⟨z, z'⟩ := in_of_snd D h
  have C := S.view D W z z'
  obtain ⟨a, -, -, Z, hI | hF⟩ := h
  · exact C.no_service C.lead' hI
  · exact C.final' hs hF

/-- **`l` has no good view**, if `i` and `f` are in its half and another follower `g` has sunk. -/
theorem blind (D : Duo r α c e b b' l l') (W : HomeLed r α c b b' l l') (hs : 0 < (plc r α c t i).1 * b) (half : 0 < (plc r α c t f).1 * b) (hg : Inner w.1.n (plc r α c t g).1)
    (sunk : gap w.1.col (plc r α c t) X g < -(1 / 4) ∨ (g ≠ f ∧ gap w.1.col (plc r α c t) X g < 0 ∧ ¬ Caller w.1.col (plc r α c t) b' l' g)) : ¬ Snd w.1.col (plc r α c t) l := fun h => by
  obtain ⟨z, z'⟩ := in_of_snd D h
  have C := S.view D W z z'
  have low := (S.why.resolve_right fun h => by linarith [h.1]).2.1
  obtain ⟨a, -, -, Z, hI | hF⟩ := h
  · exact C.no_service C.lead hI
  · obtain ⟨rfl, h⟩ := C.final hs half low hF
    rcases sunk with h1 | ⟨h1, h2, h3⟩
    · have := (abs_le.1 ((LeaderOpenRead.of_final C.tm C.lead hF).near g hg.foll)).1
      rw [leaderOpenLift_true (leaderOpenHue_ne (ne_of C.tm hg.foll C.lead))] at this
      linarith
    · exact h3 (h g hg h1 h2)

end LeaderKindsState

/-- The number of epochs that the closing state needs. -/
def leaderKindsEpochs (J N : ℕ) : ℕ := leaderCloseEpochs J N + 1

/-- **Another follower sinks**: `g` is not `f`, its target is below its row, and it is not the caller of `l'`; or its target is more than `1/4` below its row. -/
def LeaderKindsSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Inner w.1.n (plc r α c t g).1 ∧ (gap w.1.col (tgt r α c t) X g < -(1 / 4) ∨ (g ≠ f ∧ gap w.1.col (tgt r α c t) X g < 0 ∧
    (w.1.col g ≠ w.1.col l' ∨ ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col g ∧ |(plc r α c t k).1 - b'| < |(plc r α c t g).1 - b'|)))

/-- **The closing state with a leader that becomes blind**: `i` is in the half of `l'`, or `f` is not in the half of `l`, or another follower sinks. -/
def LeaderKindsClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f i j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  LeaderKindsState r α c b b' l l' f i j X t ∧ (0 < (plc r α c t i).1 * b' ∨ (plc r α c t f).1 * b < 0 ∨ (0 < (plc r α c t i).1 * b ∧ ∃ g, LeaderKindsSunk r α c b' l' f g X t))

/-- **From this state the start is over in time**, every even `n ≥ 6`, any palette, in the class `HomeLed`. -/
theorem LeaderKindsClose.over (C : LeaderKindsClose r α c b b' l l' f i j X t) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (W : HomeLed r α c b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (leaderKindsEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hno ⟨u, hu, h⟩⟩
  obtain ⟨S, h⟩ := C
  have L := S.lasts O n6 W
  have hy : ∀ τ, t ≤ τ → τ ≤ T → (plc r α c τ i).2 = rowOf w.1.col X i ∧ (tgt r α c τ i).2 = rowOf w.1.col X i := fun τ h1 h2 => by
    have := (L τ h1 h2).row
    exact ⟨sub_eq_zero.1 this.1, by rw [this.2]; exact sub_eq_zero.1 this.1⟩
  have now : (0 < (plc r α c t i).1 * b' ∨ (plc r α c t f).1 * b < 0) → False := fun h =>
    blind_over (g := i) (y := rowOf w.1.col X i) O hH hN hJ (D.inner 0 S.ii) (fun τ h1 h2 => (L τ h1 h2).no_home)
      (fun τ h1 h2 _ => (L τ h1 h2).blind' D W (by rw [D.column τ S.ii, D.column τ S.ff]; exact h)) hy (epochs_fewer hE (Nat.le_succ _))
  rcases h with h | h | ⟨hs, g, hg, sunk⟩
  · exact now (.inl h)
  · exact now (.inr h)
  rcases S.why with ⟨half, -⟩ | h
  swap
  · exact now (.inr h.1)
  obtain ⟨u₁, E, hE⟩ := hE
  have hu : u₁ ≤ T := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E g
  have vT : v ≤ T := by omega
  -- the place and the target of `g` at `v` are the old target
  have e1 : gap w.1.col (plc r α c v) X g = gap w.1.col (tgt r α c t) X g := by unfold gap; rw [v3]
  have e2 : gap w.1.col (tgt r α c v) X g = gap w.1.col (tgt r α c t) X g := by unfold gap; rw [v4]
  have keep : ∀ x : ℝ, -(1 / 2) < x → x ≤ 0 → gap w.1.col (tgt r α c t) X g < x → ∀ τ, v ≤ τ → τ ≤ T → gap w.1.col (plc r α c τ) X g < x ∧ gap w.1.col (tgt r α c τ) X g < x := fun x x1 x2 h τ vτ => by
    have ne : g ≠ i := fun h' => by
      have := (L t le_rfl (v1.trans vT)).row
      rw [h'] at h
      unfold gap at h this
      rw [this.2] at h
      linarith [this.1]
    induction τ, vτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [e1]; exact h, by rw [e2]; exact h⟩
    | succ τ h1 ih => exact fun h2 => (L τ (v1.trans h1) (by omega)).sinks O W (by omega) (D.inner τ hg) ne x1 (by linarith) (ih (by omega))
  refine blind_over (g := i) (y := rowOf w.1.col X i) (v := v) O.symm hH.symm hN hJ (D.inner 0 S.ii) (fun τ h1 h2 => (L τ (v1.trans h1) h2).no_home)
    (fun τ h1 h2 _ => (L τ (v1.trans h1) h2).blind (g := g) D W (by rw [D.column τ S.ii]; exact hs) (by rw [D.column τ S.ff]; exact half) (D.inner τ hg) ?_) (fun τ h1 h2 => hy τ (v1.trans h1) h2)
    (epochs_earlier v2.le hE)
  rcases sunk with h | ⟨ne, h, h'⟩
  · exact .inl (keep _ (by norm_num) (by norm_num) h τ h1 h2).1
  · refine .inr ⟨ne, (keep 0 (by norm_num) le_rfl h τ h1 h2).1, fun ⟨_, c1, c2⟩ => ?_⟩
    rcases h' with h' | ⟨k, k1, k2, k3⟩
    · exact h' c1
    · refine absurd (c2 k (D.inner τ k1).foll (k2.trans c1)) (not_le.2 ?_)
      rw [D.column τ k1, D.column τ hg]; exact k3

/-! ## 3. A last step of a leader: what is left -/

/-- The closing state for some followers and some height, in either order of the leaders. -/
def LeaderKindsAny (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f i j X, LeaderKindsClose r α c b b' l l' f i j X t ∨ LeaderKindsClose r α c b' b l' l f i j X t

/-- The follower `k` rests. -/
def LeaderKindsRests (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (k : Fin w.1.n) : Prop := Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k

/-- **The half of `l` is in the second case of `HalfKept`**: its nearest follower is at most `1/3` above its row under `l` and under the target of `l`. -/
def LeaderKindsHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop := ∃ ν d, Nearest (plc r α c t) w.1.col b ν d ∧ KeptAt r α c b l ν d t

/-- The first alternative of `LeaderLeftClose` under `X`, without `Present`. -/
def LeaderKindsFirsts (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k

/-- **What is left of kind (A) with a wrong own colour**: `f`, in the half of `l`, is `1/4` below its row under `X` and does not have the colour of `l`; and one of these is true.
1. Both halves are `LeaderKindsHigh`, and no follower rests on its row, or exactly one follower rests, and it is on its row.
2. `f` is pending, the half of `l'` is not `LeaderKindsHigh`, and in the first alternative of `LeaderLeftClose` the half of `l` is; two or more followers rest, all of them on their rows and of one colour; and the place or the target of `l'` is between
their height and `3/4` above it, or they are on two sides of this. -/
def LeaderKindsWrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (Inner w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ w.1.col l ∧ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = -(1 / 4)) ∧
    (((LeaderKindsHigh r α c b l t ∧ LeaderKindsHigh r α c b' l' t) ∧ ((∀ k, LeaderKindsRests r α c t k → gap w.1.col (plc r α c t) X k ≠ 0) ∨
        ∃ k, LeaderKindsRests r α c t k ∧ gap w.1.col (plc r α c t) X k = 0 ∧ ∀ k', LeaderKindsRests r α c t k' → k' = k)) ∨
      ((tgt r α c t f ≠ plc r α c t f ∧ ¬ LeaderKindsHigh r α c b' l' t ∧ (LeaderKindsFirsts r α c X t → LeaderKindsHigh r α c b l t)) ∧ ∃ k k', (LeaderKindsRests r α c t k ∧ LeaderKindsRests r α c t k' ∧ k ≠ k') ∧
        (∀ g, LeaderKindsRests r α c t g → gap w.1.col (plc r α c t) X g = 0 ∧ w.1.col g = w.1.col k) ∧
        ¬ ((plc r α c t k).2 + 3 / 4 < (plc r α c t l').2 ∧ (plc r α c t k).2 + 3 / 4 < (tgt r α c t l').2) ∧ ¬ ((plc r α c t l').2 < (plc r α c t k).2 ∧ (tgt r α c t l').2 < (plc r α c t k).2)))

/-- **What is left of a last step of the leader `l`**, a condition on the state at `t`: `l` rests and reads `X` with the own colour `a`, and one of these is true.
(A, wrong) `LeaderKindsWrong` for a follower of the colour `a`.  (A, true) `a` is the colour of `l`, and a follower of this colour in its half is `1/4` below its row.
(B) `a` is not the colour of `l`, a follower `f` of the colour `a` in the other half is `1/4` above its row, and `f` is pending or no follower rests on its row.  (C) `l` is below `X`. -/
def LeaderKindsLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ a X, (a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X ∧ tgt r α c t l = plc r α c t l) ∧
    ((∃ f, w.1.col f = a ∧ LeaderKindsWrong r α c b b' l l' f X t) ∨
      (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ a = w.1.col l ∧ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = -(1 / 4)) ∨
      (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ a ≠ w.1.col l ∧ ¬ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 1 / 4 ∧
        (tgt r α c t f ≠ plc r α c t f ∨ ∀ k, LeaderKindsRests r α c t k → gap w.1.col (plc r α c t) X k ≠ 0)) ∨
      (plc r α c t l).2 < X)

/-- **Who is off its row in a final view of `l`**, if the half of `l'` has a follower of its colour: the caller of the robot that looks, or the caller of `l'` in its own half. -/
theorem leaderKinds_off {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' X : ℝ} {l l' u : Fin n} {a : Fin m} (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b')
    (led' : ∃ w, Foll n (x w).1 ∧ Own b' (x w).1 ∧ col w = col l') (hF : InFinal n (palette col) (seenBy col x l a) X) (hu : Foll n (x u).1) (h0 : gap col x X u ≠ 0) :
    (col u = a ∧ Towards x b u (gap col x X u) ∧ ∀ g, Foll n (x g).1 → col g = a → |(x u).1 - b| ≤ |(x g).1 - b|) ∨
      (gap col x X u < 0 ∧ Own b' (x u).1 ∧ col u = col l' ∧ ∀ g, Foll n (x g).1 → col g = col l' → |(x u).1 - b'| ≤ |(x g).1 - b'|) := by
  have R := LeaderOpenRead.of_final tm hl hF
  have hf : ∀ g, Foll n (x g).1 → leaderOpenHue col l a g = col g := fun g hg => leaderOpenHue_ne (ne_of tm hg hl)
  have eu := leaderOpenLift_true (x := x) (Z := X) (hf u hu)
  obtain ⟨γ, q, hq, c, t, mi⟩ := R.call u hu (by rw [eu]; exact h0)
  rw [eu] at t
  by_cases hc : γ = b
  · subst hc
    obtain rfl := tm.lead_one hq hl
    rw [leaderOpenHue_self, hf u hu] at c
    exact .inl ⟨c.symm, t, fun g hg hgc => mi g hg (by rw [hf g hg, hf u hu, hgc, c])⟩
  · obtain rfl : γ = b' := (SevenLastHomeWide.bases ho hl.1 hq.1 (Ne.symm hc)).trans (SevenLastHomeWide.bases ho hl.1 hl'.1 ne).symm
    obtain rfl := tm.lead_one hq hl'
    have hql : q ≠ l := fun h => hc (tm.lead_base (h ▸ hq) hl)
    rw [leaderOpenHue_ne hql, hf u hu] at c
    have mi' : ∀ g, Foll n (x g).1 → col g = col u → |(x u).1 - γ| ≤ |(x g).1 - γ| := fun g hg hgc => mi g hg (by rw [hf g hg, hf u hu, hgc])
    rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · exact .inr ⟨t1, t2, c.symm, fun g hg hgc => mi' g hg (hgc.trans c)⟩
    · exact (leaderKinds_across tm hq led' t2 c mi').elim

/-- **Two final views of leaders read one level**, if each half has a follower of the colour of its leader. -/
theorem leaderKinds_level (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (W : HomeLed r α c b b' l l') (tm : Team (plc r α c t) w.1.col e) {β' : ℝ} {p p' : Fin w.1.n} {a a' : Fin w.1.m} {X' : ℝ}
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hp' : Leads (plc r α c t) β' p')
    (hF' : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p' a') X') : X = X' := by
  have key : ∀ {β β' : ℝ} {p p' : Fin w.1.n} {a a' : Fin w.1.m} {X X' : ℝ}, Leads (plc r α c t) β p → InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X → Leads (plc r α c t) β' p' →
      InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p' a') X' → ¬ X < X' := fun {β β' p p' a a' X X'} hp hF hp' hF' hlt => by
    obtain ⟨g, hg, hlev⟩ := SevenLooseHalt.above_ex tm (D.cells t) n6 D.even hp.1 hp' hF' hlt
    obtain ⟨gf, go⟩ := mem_half.1 hg
    have pos : 0 < gap w.1.col (plc r α c t) X g := by rw [← SevenSeenOver.lev_gap]; exact sub_pos.2 hlev
    obtain ⟨w1, w2⟩ := leaderKinds_led D W t
    have off : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Leads (plc r α c t) b l → Leads (plc r α c t) b' l' → b ≠ b' → (∃ v, Foll w.1.n (plc r α c t v).1 ∧ Own b' (plc r α c t v).1 ∧ w.1.col v = w.1.col l') →
        β = b → p = l → False := fun hl hl' ne led h1 h2 => by
      subst h1 h2
      rcases leaderKinds_off tm D.even hl hl' ne led hF gf pos.ne' with ⟨-, h | h, -⟩ | ⟨h, -⟩
      · linarith [h.1]
      · exact h.2 go
      · linarith
    rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact off (D.lead t) (D.lead' t) D.ne w2 h1 h2
    · exact off (D.lead' t) (D.lead t) D.ne.symm w1 h1 h2
  exact le_antisymm (not_lt.1 (key hp' hF' hp hF)) (not_lt.1 (key hp hF hp' hF'))

/-- **The two alternatives of `LeaderLeftClose` speak of the level that is read at the last step.** -/
theorem leaderKinds_alternative (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (W : HomeLed r α c b b' l l') (tm : Team (plc r α c t) w.1.col e) {a : Fin w.1.m} (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (h : LeaderLeftClose r α c b b' l l' t) :
    LeaderKindsFirsts r α c X t ∨ (¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) := by
  obtain ⟨-, X', ⟨β', p', a', hp', -, hF'⟩, -, -, -, h⟩ := h
  obtain rfl := leaderKinds_level D n6 W tm hp hF hp' hF'
  exact h.imp And.right And.left

/-- A follower in the half of `b` is strictly on its side. -/
theorem leaderKinds_strict (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hu : Inner w.1.n (plc r α c t u).1) (own : Own b (plc r α c t u).1) : 0 < (plc r α c t u).1 * b := by
  refine lt_of_le_of_ne own (Ne.symm (mul_ne_zero (fun h0 => ?_) D.b0))
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hu.foll) own (by unfold Own; rw [h0, zero_mul]))

/-- A follower is in one of the two halves. -/
theorem leaderKinds_either (D : Duo r α c e b b' l l') (t : ℕ) (u : Fin w.1.n) : Own b (plc r α c t u).1 ∨ Own b' (plc r α c t u).1 := by
  rw [SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne]
  unfold Own
  rcases le_total 0 ((plc r α c t u).1 * b) with h | h
  · exact .inl h
  · exact .inr (by linarith)

/-- Each half has two followers beside any robot, for `n ≥ 8`. -/
theorem leaderKinds_half (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (t : ℕ) (ν : Fin w.1.n) :
    ∃ q q', (q ≠ q' ∧ q ≠ ν ∧ q' ≠ ν) ∧ (Inner w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1) ∧ Inner w.1.n (plc r α c t q').1 ∧ Own b (plc r α c t q').1 := by
  obtain ⟨φ, -, h2, -, h4⟩ := SevenPoor.half_index e D.n5 D.even (D.lead t).1
  have mem : ∀ {g}, 1 ≤ φ g ∧ 2 * φ g < w.1.n → Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 := fun hg => by
    have hg := (h2 _).2 hg
    exact ⟨(SevenRowGroups.fol_iff D.n5 (D.cells t)).1 hg.1, by rw [SevenRowGroups.at_col D.n5 (D.cells t) hg.1]; exact hg.2⟩
  obtain ⟨f₁, e₁⟩ := h4 1 (by omega)
  obtain ⟨f₂, e₂⟩ := h4 2 (by omega)
  obtain ⟨f₃, e₃⟩ := h4 3 (by omega)
  have m₁ := mem (g := f₁) (by omega)
  have m₂ := mem (g := f₂) (by omega)
  have m₃ := mem (g := f₃) (by omega)
  have n12 : f₁ ≠ f₂ := fun h => by rw [h] at e₁; omega
  have n13 : f₁ ≠ f₃ := fun h => by rw [h] at e₁; omega
  have n23 : f₂ ≠ f₃ := fun h => by rw [h] at e₂; omega
  by_cases h1 : f₁ = ν
  · exact ⟨f₂, f₃, ⟨n23, fun h => n12 (h1.trans h.symm), fun h => n13 (h1.trans h.symm)⟩, m₂, m₃⟩
  by_cases h2 : f₂ = ν
  · exact ⟨f₁, f₃, ⟨n13, h1, fun h => n23 (h2.trans h.symm)⟩, m₁, m₃⟩
  · exact ⟨f₁, f₂, ⟨n12, h1, h2⟩, m₁, m₂⟩

/-- **A half that is not `LeaderKindsHigh` has two followers that rest**, for `n ≥ 8` (`HalfKept`). -/
theorem leaderKinds_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (K : HalfKept r α c b l t) (nh : ¬ LeaderKindsHigh r α c b l t) :
    ∃ q q', q ≠ q' ∧ (LeaderKindsRests r α c t q ∧ Own b (plc r α c t q).1) ∧ LeaderKindsRests r α c t q' ∧ Own b (plc r α c t q').1 := by
  obtain ⟨ν, d, V, ⟨-, rest⟩ | K⟩ := K
  · obtain ⟨q, q', ⟨n1, n2, n3⟩, ⟨i1, o1⟩, i2, o2⟩ := leaderKinds_half D n8 t ν
    exact ⟨q, q', n1, ⟨⟨i1, rest q (mem_half.2 ⟨i1.foll, o1⟩) n2⟩, o1⟩, ⟨i2, rest q' (mem_half.2 ⟨i2.foll, o2⟩) n3⟩, o2⟩
  · exact absurd ⟨ν, d, V, K⟩ nh

/-- **What is left of kind (A) with a wrong own colour**, every even `n ≥ 8`, any palette, in the class `HomeLed`. -/
theorem leaderKinds_wrong {a : Fin w.1.m} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (W : HomeLed r α c b b' l l') (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (K : HalfKept r α c b l t) (K' : HalfKept r α c b' l' t) (two : TwoPending r α c t) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X)
    (ff : Inner w.1.n (plc r α c t f).1) (fa : w.1.col f = a) (own : Own b (plc r α c t f).1) (q : gap w.1.col (plc r α c t) X f = -(1 / 4)) (bad : w.1.col f ≠ w.1.col l)
    (no : ¬ LeaderOpenAny r α c b b' l l' t) (no' : ¬ LeaderKindsAny r α c b b' l l' t) : LeaderKindsWrong r α c b b' l l' f X t := by
  have tm := SevenLoosePending.team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have led' := (leaderKinds_led D W t).2
  have half := leaderKinds_strict D tm ff own
  have own' : ¬ Own b' (plc r α c t f).1 := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ff.foll) own h)
  have off := fun u hu h0 => leaderKinds_off (u := u) tm D.even (D.lead t) (D.lead' t) D.ne led' hF hu h0
  have R := LeaderOpenRead.of_final tm (D.lead t) hF
  have near : ∀ u, Inner w.1.n (plc r α c t u).1 → |gap w.1.col (plc r α c t) X u| ≤ 1 / 4 := fun u hu => by
    have := R.near u hu.foll
    rwa [leaderOpenLift_true (leaderOpenHue_ne (ne_of tm hu.foll (D.lead t)))] at this
  have mf := ((off f ff.foll (by rw [q]; norm_num)).resolve_right fun h => own' h.2.1).2.2
  -- who is off its row is `f` or the caller of `l'` in its own half
  have offA : ∀ u, Inner w.1.n (plc r α c t u).1 → gap w.1.col (plc r α c t) X u ≠ 0 → u = f ∨ (gap w.1.col (plc r α c t) X u < 0 ∧ Own b' (plc r α c t u).1 ∧ w.1.col u = w.1.col l' ∧
      ∀ g, Foll w.1.n (plc r α c t g).1 → w.1.col g = w.1.col l' → |(plc r α c t u).1 - b'| ≤ |(plc r α c t g).1 - b'|) := fun u hu h0 =>
    (off u hu.foll h0).imp (fun h => SevenLastManyLeader.closest_one tm D.even (D.lead t).1 hu.foll ff.foll (h.2.2 f ff.foll fa) (mf u hu.foll h.1)) id
  have low : gap w.1.col (tgt r α c t) X f ≤ -(1 / 4) := by
    have := sink f ff
    unfold gap at q ⊢; linarith
  have drop : ∀ u, Inner w.1.n (plc r α c t u).1 → tgt r α c t u ≠ plc r α c t u → gap w.1.col (tgt r α c t) X u < gap w.1.col (plc r α c t) X u := fun u hu old => by
    have := lt_of_le_of_ne (sink u hu) (SevenLastManyTrue.height_ne D hu old)
    unfold gap; linarith
  -- another follower sinks
  have sunk : ∃ g, LeaderKindsSunk r α c b' l' f g X t := by
    by_cases old : tgt r α c t f = plc r α c t f
    swap
    · exact ⟨f, ff, .inl (by have := drop f ff old; linarith)⟩
    obtain ⟨u, v, ne, hu, hv, ou, ov⟩ := two
    have key : ∀ u, Inner w.1.n (plc r α c t u).1 → tgt r α c t u ≠ plc r α c t u → u ≠ f ∧ gap w.1.col (tgt r α c t) X u < 0 := fun u hu ou => by
      have nf : u ≠ f := fun h => ou (h ▸ old)
      refine ⟨nf, (drop u hu ou).trans_le ?_⟩
      by_cases h0 : gap w.1.col (plc r α c t) X u = 0
      · exact h0.le
      · exact ((offA u hu h0).resolve_left nf).1.le
    obtain ⟨nu, lu⟩ := key u hu ou
    obtain ⟨nv, lv⟩ := key v hv ov
    by_contra hno
    have call : ∀ u, Inner w.1.n (plc r α c t u).1 → u ≠ f → gap w.1.col (tgt r α c t) X u < 0 → w.1.col u = w.1.col l' ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col u → |(plc r α c t u).1 - b'| ≤ |(plc r α c t k).1 - b'| :=
      fun u hu nu lu => by
        refine ⟨by_contra fun h => hno ⟨u, hu, .inr ⟨nu, lu, .inl h⟩⟩, fun k hk hkc => not_lt.1 fun h => hno ⟨u, hu, .inr ⟨nu, lu, .inr ⟨k, hk, hkc, h⟩⟩⟩⟩
    obtain ⟨c1, m1⟩ := call u hu nu lu
    obtain ⟨c2, m2⟩ := call v hv nv lv
    exact ne (SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 hu.foll hv.foll (m1 v hv (c2.trans c1.symm)) (m2 u hu (c1.trans c2.symm)))
  obtain ⟨h1, h2⟩ := home b l (D.lead t)
  obtain ⟨h1', h2'⟩ := home b' l' (D.lead' t)
  -- a second follower that rests closes the state
  have cl : ∀ i j, LeaderKindsRests r α c t i → gap w.1.col (plc r α c t) X i = 0 → LeaderKindsRests r α c t j → i ≠ j → (gap w.1.col (plc r α c t) X j = 0 → w.1.col j ≠ w.1.col i) → False := fun i j hi i0 hj ij hc => by
    refine no' ⟨f, i, j, X, .inl ⟨⟨ff, hi.1, hj.1, ij, ⟨i0, hi.2⟩, ⟨⟨near j hj.1, hc⟩, hj.2⟩, bad, .inl ⟨half, by rw [q]; norm_num, by linarith⟩, ?_, ?_⟩, ?_⟩⟩
    · rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
    · rw [h1', h2', offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩
    · rcases leaderKinds_either D t i with h | h
      · exact .inr (.inr ⟨leaderKinds_strict D tm hi.1 h, sunk⟩)
      · exact .inl (leaderKinds_strict D.symm tm hi.1 h)
  -- of two followers of one half that rest one is on its row
  have onrow : ∀ g g', g ≠ g' → LeaderKindsRests r α c t g → LeaderKindsRests r α c t g' → (Own b (plc r α c t g).1 ∧ Own b (plc r α c t g').1) ∨ (Own b' (plc r α c t g).1 ∧ Own b' (plc r α c t g').1) →
      ∃ i, LeaderKindsRests r α c t i ∧ gap w.1.col (plc r α c t) X i = 0 := fun g g' ne hg hg' ho => by
    by_contra hno
    push Not at hno
    have o1 := offA g hg.1 (hno g hg)
    have o2 := offA g' hg'.1 (hno g' hg')
    have apart : ∀ u, Inner w.1.n (plc r α c t u).1 → Own b (plc r α c t u).1 → ¬ Own b' (plc r α c t u).1 := fun u hu h h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hu.foll) h h')
    rcases ho with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ne ((o1.resolve_right fun k => apart g hg.1 h k.2.1).trans (o2.resolve_right fun k => apart g' hg'.1 h' k.2.1).symm)
    · have k1 := o1.resolve_left fun k => own' (k ▸ h)
      have k2 := o2.resolve_left fun k => own' (k ▸ h')
      exact ne (SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 hg.1.foll hg'.1.foll (k1.2.2.2 g' hg'.1.foll k2.2.2.1) (k2.2.2.2 g hg.1.foll k1.2.2.1))
  refine ⟨⟨ff, bad, own, q⟩, ?_⟩
  by_cases none : ∀ k, LeaderKindsRests r α c t k → gap w.1.col (plc r α c t) X k ≠ 0
  · refine .inl ⟨⟨by_contra fun h => ?_, by_contra fun h => ?_⟩, .inl none⟩
    · obtain ⟨g, g', ne, ⟨r1, o1⟩, r2, o2⟩ := leaderKinds_two D n8 K h
      obtain ⟨i, hi, i0⟩ := onrow g g' ne r1 r2 (.inl ⟨o1, o2⟩)
      exact none i hi i0
    · obtain ⟨g, g', ne, ⟨r1, o1⟩, r2, o2⟩ := leaderKinds_two D.symm n8 K' h
      obtain ⟨i, hi, i0⟩ := onrow g g' ne r1 r2 (.inr ⟨o1, o2⟩)
      exact none i hi i0
  push Not at none
  obtain ⟨i, hi, i0⟩ := none
  have all : ∀ g, LeaderKindsRests r α c t g → gap w.1.col (plc r α c t) X g = 0 ∧ w.1.col g = w.1.col i := fun g hg => by
    by_cases gi : g = i
    · rw [gi]; exact ⟨i0, rfl⟩
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by_contra fun h => cl i g hi i0 hg (Ne.symm gi) fun h' => absurd h' h
    exact ⟨g0, by_contra fun h => cl i g hi i0 hg (Ne.symm gi) fun _ => h⟩
  by_cases one : ∀ k', LeaderKindsRests r α c t k' → k' = i
  · refine .inl ⟨⟨by_contra fun h => ?_, by_contra fun h => ?_⟩, .inr ⟨i, hi, i0, one⟩⟩
    · obtain ⟨g, g', ne, ⟨r1, -⟩, r2, -⟩ := leaderKinds_two D n8 K h
      exact ne ((one g r1).trans (one g' r2).symm)
    · obtain ⟨g, g', ne, ⟨r1, -⟩, r2, -⟩ := leaderKinds_two D.symm n8 K' h
      exact ne ((one g r1).trans (one g' r2).symm)
  push Not at one
  obtain ⟨k', hk', kne⟩ := one
  obtain ⟨k0', kc⟩ := all k' hk'
  have band := ((leaderOpen_fail D home ff half (.inl bad) ⟨by rw [q]; norm_num, by linarith⟩ hi.1 hk'.1 (Ne.symm kne) ⟨i0, hi.2⟩ ⟨k0', hk'.2⟩ no).resolve_left fun h => h.1 (.inr (.inl kc.symm))).2
  have nh' : ¬ LeaderKindsHigh r α c b' l' t := fun ⟨ν, d, V, k1, k2, _⟩ => by
    refine band.1 ?_
    have hν := inner_of tm (mem_half.1 V.mem).1
    have h3 := (abs_le.1 (near ν hν)).1
    have h4 : rowOf w.1.col X ν = X - below w.1.col ν := rfl
    have h5 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem_palette w.1.col i)
    unfold gap at h3 i0
    have h6 : rowOf w.1.col X i = X - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := rfl
    constructor <;> linarith
  refine .inr ⟨⟨fun h => ?_, nh', fun fs => by_contra fun nh => ?_⟩, i, k', ⟨hi, hk', Ne.symm kne⟩, all, band⟩
  · have := (all f ⟨ff, h⟩).1
    rw [q] at this; norm_num at this
  · obtain ⟨g₁, g₂, ne, ⟨r1, o1⟩, r2, o2⟩ := leaderKinds_two D n8 K nh
    obtain ⟨g₃, -, -, ⟨r3, o3⟩, -⟩ := leaderKinds_two D.symm n8 K' nh'
    have apart : ∀ u, Inner w.1.n (plc r α c t u).1 → Own b (plc r α c t u).1 → u ≠ g₃ := fun u hu h h' => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hu.foll) h (h' ▸ o3))
    rcases leaderOpen_two (k₁ := g₁) (k₂ := g₂) (k₃ := g₃) D tm fs (by rintro k (rfl | rfl | rfl); exacts [⟨r1.1, (all _ r1).1, r1.2⟩, ⟨r2.1, (all _ r2).1, r2.2⟩, ⟨r3.1, (all _ r3).1, r3.2⟩]) with h | h | h
    · exact ne h
    · exact apart g₁ r1.1 o1 h
    · exact apart g₂ r2.1 o2 h

/-- **What is left of kind (B)**: its follower does not have the colour of `l`; and it is pending, or no follower rests on its row. -/
theorem leaderKinds_over {a : Fin w.1.m} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (W : HomeLed r α c b b' l l') (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X)
    (ff : Inner w.1.n (plc r α c t f).1) (fa : w.1.col f = a) (own : ¬ Own b (plc r α c t f).1) (q : gap w.1.col (plc r α c t) X f = 1 / 4) (no' : ¬ LeaderKindsAny r α c b b' l l' t) :
    a ≠ w.1.col l ∧ (tgt r α c t f ≠ plc r α c t f ∨ ∀ k, LeaderKindsRests r α c t k → gap w.1.col (plc r α c t) X k ≠ 0) := by
  have tm := SevenLoosePending.team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨led, led'⟩ := leaderKinds_led D W t
  have off := fun u hu h0 => leaderKinds_off (u := u) tm D.even (D.lead t) (D.lead' t) D.ne led' hF hu h0
  have mf := ((off f ff.foll (by rw [q]; norm_num)).resolve_right fun h => by linarith [h.1]).2.2
  have bad : a ≠ w.1.col l := fun h => leaderKinds_across tm (D.lead t) led own (h.symm.trans fa.symm) fun g hg hgc => mf g hg (hgc.trans fa)
  refine ⟨bad, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨rest, i, hi, i0⟩ := hno
  obtain ⟨g, g', ⟨n1, n2, n3⟩, ⟨i1, o1⟩, i2, o2⟩ := leaderKinds_half D n8 t i
  have le : ∀ u, Inner w.1.n (plc r α c t u).1 → Own b (plc r α c t u).1 → gap w.1.col (plc r α c t) X u < 1 / 4 ∧ gap w.1.col (tgt r α c t) X u < 1 / 4 := fun u hu ho => by
    have h : gap w.1.col (plc r α c t) X u < 1 / 4 := by
      by_cases h0 : gap w.1.col (plc r α c t) X u = 0
      · rw [h0]; norm_num
      · rcases off u hu.foll h0 with h | h
        · exact absurd (SevenLastManyLeader.closest_one tm D.even (D.lead t).1 hu.foll ff.foll (h.2.2 f ff.foll fa) (mf u hu.foll h.1)) fun h => own (h ▸ ho)
        · linarith [h.1]
    refine ⟨h, ?_⟩
    have := sink u hu
    unfold gap at h ⊢; linarith
  have neg : (plc r α c t f).1 * b < 0 := not_le.1 own
  obtain ⟨h1, h2⟩ := home b l (D.lead t)
  obtain ⟨h1', h2'⟩ := home b' l' (D.lead' t)
  refine no' ⟨f, i, f, X, .inl ⟨⟨ff, hi.1, ff, fun h => by rw [h, q] at i0; norm_num at i0, ⟨i0, hi.2⟩, ⟨⟨by rw [q, abs_of_pos (by norm_num)], fun h => by rw [q] at h; norm_num at h⟩, rest⟩, by rw [fa]; exact bad,
    .inr ⟨neg, rfl, q, g, g', ⟨i1, i2⟩, ⟨n1, n2, n3⟩, le g i1 o1, le g' i2 o2⟩, ?_, ?_⟩, .inr (.inl neg)⟩⟩
  · rw [h1, h2, offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩
  · rw [h1', h2', offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩

/-- **What is left of a last step of a leader**, every even `n ≥ 8`, any palette, in the class `HomeLed`: both leaders are home with their targets, two followers are pending, and the state is neither a closing state of `LeaderOpenAny` nor of `LeaderKindsAny`.  Then `LeaderKindsLast` holds for one of the leaders. -/
theorem leaderKinds_last (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (W : HomeLed r α c b b' l l') (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (two : TwoPending r α c t) (St : LeadStep r α c t)
    (no : ¬ LeaderOpenAny r α c b b' l l' t) (no' : ¬ LeaderKindsAny r α c b b' l l' t) : LeaderKindsLast r α c b b' l l' t ∨ LeaderKindsLast r α c b' b l' l t := by
  have K := (S.order (fun β p hp => by rw [(home β p hp).2, offs_base (ne_zero D.n5 D.even hp.1)]) t (S.root.trans S.late) le_rfl).2
  have key : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Duo r α c e b b' l l' → HomeLed r α c b b' l l' → HalfKept r α c b l t → HalfKept r α c b' l' t → ¬ LeaderOpenAny r α c b b' l l' t → ¬ LeaderKindsAny r α c b b' l l' t →
      ∀ {a : Fin w.1.m} {X : ℝ}, a ∈ palette w.1.col → InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X → tgt r α c t l = plc r α c t l →
      ((∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = -(1 / 4)) ∨
        (∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = a ∧ ¬ Own b (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 1 / 4) ∨ (plc r α c t l).2 < X) → LeaderKindsLast r α c b b' l l' t :=
    fun {b b' l l'} D W K K' no no' {a X} ha hF idle h => by
      refine ⟨a, X, ⟨ha, hF, idle⟩, ?_⟩
      rcases h with ⟨f, ff, fa, own, q⟩ | ⟨f, ff, fa, own, q⟩ | h
      · by_cases bad : w.1.col f = w.1.col l
        · exact .inr (.inl ⟨f, ff, fa, fa.symm.trans bad, own, q⟩)
        · exact .inl ⟨f, fa, leaderKinds_wrong D n8 W home S.loose.sink K K' two hF ff fa own q bad no no'⟩
      · obtain ⟨h1, h2⟩ := leaderKinds_over D n8 W home S.loose.sink hF ff fa own q no'
        exact .inr (.inr (.inl ⟨f, ff, fa, h1, own, q, h2⟩))
      · exact .inr (.inr (.inr h))
  obtain ⟨β, p, a, X, hp, ha, hF, idle, h⟩ := leaderOpen_kinds D (by omega) (fun β p hp => (home β p hp).1) St
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (key D W K.half K.half' no no' ha hF idle h)
  · exact .inr (key D.symm ⟨W.2, W.1⟩ K.half' K.half (fun ⟨f, k, k', X, h⟩ => no ⟨f, k, k', X, h.symm⟩) (fun ⟨f, i, j, X, h⟩ => no' ⟨f, i, j, X, h.symm⟩) ha hF idle h)

/-! ## 4. The smaller residual -/

/-- **What is left of `LeaderOpenLeft`**: the state at the first last step `t` is not a closing state of `LeaderKindsAny` either; and if a leader makes the step, `LeaderKindsLast` holds for one of the leaders. -/
def LeaderKindsLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t) ∧ Joined r α c b b' l l' t) ∨
    ((TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeaderLeftClose r α c b b' l l' t) ∧ (LeaderKindsLast r α c b b' l l' t ∨ LeaderKindsLast r α c b' b l' l t))) ∧ ¬ LeaderOpenAny r α c b b' l l' t ∧ ¬ LeaderKindsAny r α c b b' l l' t

/-- **Containment.** -/
theorem LeaderKindsLeft.old (h : LeaderKindsLeft r α c b b' l l' s T) : LeaderOpenLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h, no, -⟩ := h
  exact ⟨s₀, t, tT, S, h.imp id And.left, no⟩

/-- **What is taken out is over in time**, every even `n ≥ 8`, any palette, in the class `HomeLed`. -/
theorem leaderKinds_join {T₁ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') (h : LeaderOpenLeft r α c b b' l l' s T₁)
    (hE : r.EpochsBetween (leaderKindsEpochs J N) T₁ T) : (∃ u ≤ T, Over r α c u) ∨ LeaderKindsLeft r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h, no⟩ := h
  by_cases hC : LeaderKindsAny r α c b b' l l' t
  · obtain ⟨f, i, j, X, C | C⟩ := hC
    · exact .inl (C.over D (by omega) W hF hH hN hJ (epochs_earlier tT hE))
    · exact .inl (C.over D.symm (by omega) ⟨W.2, W.1⟩ hF hH.symm hN hJ (epochs_earlier tT hE))
  · exact .inr ⟨s₀, t, tT.trans (epochs_le hE), S, h.imp id fun h => ⟨h, leaderKinds_last D n8 W S h.2.2.1 h.1 h.2.2.2.1 no hC⟩, no, hC⟩

/-- **From a rest, eight robots, three colours or more, the class `HomeLed`**: over in time, or `LeaderKindsLeft`, or `HomeRayLeft`. -/
theorem over_or_leaderKinds (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (leaderSmallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + leaderKindsEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderKindsLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  have opn := over_or_leaderOpen (T := T) D n8 hF hH hN hJ K W c3 (epochs_fewer hE (Nat.add_le_add_left (Nat.le_succ _) _))
  have hues := fun T' => over_or_huesEight (T := T') D n8.ge hF hH hN₀ hJ₀ K
  unfold leaderSmallEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastHueAfter.afterEpochs J N = L₁ at hE hues
  rw [Nat.add_assoc] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases opn with h | ⟨s₁, t₁, -, S₁, h, no⟩ | h
  · exact .inl h
  · rcases hues T₁ hE₁ with ⟨u, hu, h'⟩ | ⟨s₀, t, tT, S, -⟩
    · exact .inl ⟨u, hu.trans T1, h'⟩
    · obtain rfl := leaderClose_stop S₁ S
      exact (leaderKinds_join D n8.ge hF hH hN₀ hJ₀ W ⟨s₁, t₁, tT, S₁, h, no⟩ (epochs_fewer hE₂ (Nat.le_add_left _ _))).imp id .inl
  · exact .inr (.inr h)

end time

end SevenLastManyEightLeaderKinds

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
