module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutArrived

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the state `Inside`

Hub task 7860, after 7852 (`SevenLastHomeOutArrived.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: with one colour among the followers `Inside` is over in time, in full; with two colours or more it is reduced to a new condition at one
time, `Crossing`, up to a false start or `Rising`.

In **`Inside`** all followers rest on `H` with their targets, `l'` rests exactly at its end `(b', H)`, `l` is not outside, and the place or the target of `l` is strictly inside.  A leader is *outside* if it is off its base column on the side away from the
followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  A *good view* (`Snd`) is a view of a service or a final view.  A **homecoming** (`HomeX`), a *false start* (`SomeFalse`, `Falsely`) and
`Rising` are as in `SevenLastHomeOutArrived.lean`: in `Rising`, `l'` begins a service while `l`, exactly at its end, has an old target straight above.

## Results

1. **`inside_one`**, one colour: from `Inside` the start is over in time.  More is proved, **`keep_ends`**: it is enough that the followers of the half of `l'` rest on `H` and that `l'` is not inside, place and target; nothing is asked of `l`, of its
   target, or of the followers of its own half.
2. **`inside_ends`**, any colours: from `Inside` the start is over in time, or there is a false start, or `Rising`, or **`Crossing`**, which needs two colours: all followers rest on `H`, `l'` is on its base column and not above `H`, `l` is not outside,
   and at this time (a) a leader looks and has the good view of a service on the level `H`, with `l'` exactly at its end; or (b) a follower gets a new target; or (c) both leaders are exactly at their ends, `l'` rests, and `l` has an old target outside.
3. **`rest_or_crossing`**: `rest_or_inside` of `SevenLastHomeOutArrived.lean` with `Crossing` in place of `Inside`.
4. **The residual** (`over_or_homeCross`, for case B with both leaders home): over in time, or `OutCross`, which has `Crossing` where `OutLast` has `Inside`; or `InLess`, as it is.  `OutCross` is contained in `OutCalled`.

## Why

* **One colour.**  Two followers on `H` fix the only final view, of the level `level` = `H` + rank + 1/2, at least `H + 3/2` (`view_level`).  The half of `l'` is never called while `l'` is not inside: `l` inside calls its own half only (`stays_beside`), and
  if no leader is inside, a look of a follower keeps the side of `H` (`look_level`).  So this half rests for ever (`Keep.on`).  A leader does not stay inside: it has a good view in time (`sees_inside`), and each good look moves it towards the end of the
  level, so that the distance plus the height grows by a least step; bad looks in between go level and outwards, since a leader that goes down is too low for a good view.  So there are at most `N` of them (`climb_ends`, `exits`).  Then no leader is
  inside, and each follower of the other half stays on its side of `H`.  If all are on `H`, `one_ends` ends the start; if one is not, there is no homecoming and no good view of `l'`, and `SevenLastHomeAlone.blind_over` ends it.
* **Two colours or more.**  While all followers rest on `H` there is no final view (`one_hue`), and a service is on the level `H` itself, with `l'` at its end (`service_view`); this is `Crossing`, and so is a call of a follower.  Without them the
  followers rest and both leaders are blind.  Within one epoch `l'` looks and goes straight down (`goes_down`), and stays below the home line (`Sunk`).  If `l` is outside by then, or gets out later, `SevenLastHomeOutLess.Falls.ends` or `falls_low` ends
  the start or gives a false start; and `l` cannot stay inside without a good view (`sees_inside`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Eight* is `n8 : 8 ≤ n`.  *One colour* is `h1 : ¬ Hues`, *Two colours* is `hu : Hues` (two followers have different
colours).  *Rest* is `F : AllAt` (all followers on `H` with their targets).  *Pair* is `hf`, `hf'`, `ff` (two different followers) and `fH`, `fH'` (both on `H` at `t`); *Pair over time* has `hP` (both on `H` from `s` to `T`) instead.  `hE` gives the
number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCross`** | Duo, Eight, Bounds, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCross` for one of the two leaders; `lastEpochs` |
| `outCross_of`; `left_of` | Open (no `ht`), Eight, Low, `h : OutLast` up to `σ`; `h : SevenLastHomeOutArrived.Left` up to `σ`; `hE` from `σ` on | PROVED: `OutCross`; `Left`; `insideEpochs` |
| `OutCross.outCalled` | `h : OutCross` | PROVED: `OutCalled` |
| **`rest_or_crossing`** | Open (no `ht`), Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `Left`; `restEpochs` |
| **`inside_ends`** | Open (no `ht`), Eight, Low, `h : Inside`, `hE` | PROVED: `SomeFalse`, or `Rising` or `Crossing` at some `τ`; `insideEpochs` |
| `sunk_ends` | Open (no `ht`), Eight, Two colours, Low, Rest, `S : Sunk`, `o` (`l` is not outside), `hE` | PROVED: `SomeFalse`, or `Crossing` at some `τ`; `sunkEpochs` |
| `falls_low` | Open (no `ht`), Eight, Low, `S : Falls`, `h` (the place of `l` is `Under` the home line), `hE` | PROVED: contradiction; `goneEpochs` |
| `Sunk.next`; `Sunk.calm`; `Sunk.under` | `S : Sunk`, Duo; for the first two also Rest, Eight, `o`; for the first also Two colours | PROVED, one event; one state; one state |
| `goes_down` | Rest, Open, `hp` (`l'` is at its end), `hl` (it looks), `hH` (no homecoming), `hS` (no good view) | PROVED, one look |
| `service_view` | Rest, Duo, Two colours, `o'` (`l'` is not inside), `low` (on its base column it is not above `H`), `hp`, `hS` (a leader has a good view) | PROVED, one state |
| `all_next` | Rest, Duo, `h` (a follower that looks stays) | PROVED, one event |
| **`inside_one`** | Open (no `ht`), Eight, One colour, Low, `h : Inside`, `hE` | PROVED: contradiction, so over in time; `keepEpochs` |
| **`keep_ends`** | Open (no `ht`), Eight, One colour, Low, `S : Keep`, `hE` | PROVED: contradiction, so over in time; `keepEpochs` |
| `exits` | Open (no `ht`), One colour, Low, Pair over time, `hE` | PROVED: at some time `l'` is not inside, place and target; `exitEpochs` |
| `climb_ends` | Open (no `ht`), One colour, Low, Pair over time, `hin` (`l'` is inside from `s` to `T`), a good look of `l'` at `a`, the sum at `a` is at most `m` steps under `level`, `hE` | PROVED: contradiction; `climbEpochs J N m` |
| `bad_inside` | Open, `hf`, `fH` (a follower on `H`), `hl` (`l'` looks), `o` (it is inside), `hS` (no good view) | PROVED, one look |
| `sees_inside` | Open (no `ht`), Low, `hl` (`l'` looks at `s`), `hin`, `hE` | PROVED: a good look of `l'`; `blindEpochs` |
| `wide_low` | Duo | PROVED, any time |
| `Keep.on`; `Keep.next`; `Keep.look` | `S : Keep`, Open (no `ht` in the first), Eight, One colour; for the last `hi`, `hl` (a follower looks) and `h` (`l` is not inside, or the follower is in the half of `l'`) | PROVED, over time; one event; one look |
| `stays_beside` | Open, `o` (`l` is inside), `o'` (`l'` is not), `hi`, `own` (a follower of the half of `l'`), `hl` (it looks) | PROVED, one look |
| `look_level` | Duo, One colour, `z`, `z'` (both leaders on their base columns), `hi`, `hl` (a follower looks), `hf`, `fi`, `fH` (another one is on `H`) | PROVED, one look |
| `side_next`; `look_out` | Open, One colour, Pair, `o` (`l'` is not inside; in the first also its target); for the second `hl` (it looks) | PROVED, one event; one look |
| `good_go` | Open, One colour, Pair, `hH` (no homecoming), `hl`, `hS` (`l'` looks with a good view) | PROVED, one look |
| `view_level` | Duo, One colour, Pair, `hp`, `hS` (a leader has a good view) | PROVED, one state |
| `half_ex`; `one_col`; `gap_level`; `level_high` | Duo, Eight; One colour, two followers; the same; none | PROVED: numbers and names |
| `inside_low`; `half_near` | as stated, for any team | PROVED, one state |
| `level`, `Keep`, `Sunk`, `Crossing`, `Left`, `OutCross`, `HomeCross`, `blindEpochs`, `climbEpochs`, `exitEpochs`, `keepEpochs`, `sunkEpochs`, `insideEpochs`, `restEpochs`, `lastEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Crossing`**, all three alternatives, two colours or more: a good view of a service on the level `H`, a call of a follower, or an old target of `l` outside while both leaders are exactly at their ends.  Nothing is proved from it on; neither a run with
  it is given, nor a proof that there is none.  It is stated at a time after `Inside`, and it does not say that `l` is strictly inside; that it is strictly smaller than `Inside` is not proved.
* **`Rising`**, taken over from `SevenLastHomeOutArrived.lean`.  Nothing is proved from it on.
* **A false start** (`SomeFalse`), of either leader, and `Falsely`, taken over from `SevenLastHomeOutBack.lean`.  Nothing is proved from it on.
* **`OldFoll`, an old target of a follower**, taken over from `SevenLastHomeOutCalled.lean` as it is.
* Whether `OutCross` occurs at a first last step.  Only its containment in `OutCalled` is proved, not that in `OutLast`, nor that it is strictly smaller.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeCross` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutInside

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_end)
open SevenSeenInside (seenBy final_off)
open SevenHaltSix (Fit)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Falls)
open SevenLastHomeOutBack (Past Flat Falsely homes_of absent_of gone_ends goneEpochs look_home)
open SevenLastHomeOutCalled (AllAt SomeFalse Arrived OldFoll)
open SevenLastHomeOutArrived (Inside Rising one_ends oneEpochs breaks_at)

/-- A leader strictly inside in a final view is not above the level. -/
theorem inside_low {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β β' Y : ℝ} {p i : Fin n} {a : Fin m} (tm : Team x col e) (even : ¬ Odd n) (hp : Leads x β' p)
    (hI : InFinal n (palette col) (seenBy col x p a) Y) (hb : Leads x β i) (hin : (x i).1 ≠ β) : (x i).2 ≤ Y := by
  have hm : (x i, if i = p then a else col i) ∈ seenBy col x p a := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rcases hI.2 β hb.1 _ hm hb.2 with h1 | h1 | h1 | ⟨-, h1 | h1⟩
  · exact absurd h1.2.1 hin
  · exact absurd (congrArg Prod.fst h1) hin
  · exact absurd h1.1 hin
  · rcases h1 with h1 | ⟨q, hq, hf, ho, ⟨s, s0, -, -, h2⟩, -⟩
    · exact absurd (congrArg Prod.fst h1) hin
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have jp : j ≠ p := SevenLooseHalt.ne_of tm hf hp
      rw [ite_eq_right jp] at h2
      have k := (SevenRowGroups.sig_point (Ξ := Y) tm.n5 even hb.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col j)) (rk_le (palette col) (col j))).2.1
      have k' : (sigOf n (palette col) β Y (x j, col j)).2 < Y := k
      have h2 : (x i).2 - Y = s * ((sigOf n (palette col) β Y (x j, col j)).2 - Y) := h2
      nlinarith [mul_nonneg s0 (sub_nonneg.2 k'.le)]
  · exact absurd h1.2.1 hin

/-- A follower of the half of `b` is nearer to `b` than one of the other half. -/
theorem half_near {n : ℕ} {b u v : ℝ} (n5 : 5 ≤ n) (even : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (hv : OnCol n v) (ho : Own b v) (hn : ¬ Own b u) : |v - b| < |u - b| := by
  have h0 : 0 < half n := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast n5
    unfold half; linarith
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs hu)
  obtain ⟨v1, v2⟩ := abs_le.1 (onCol_abs hv)
  unfold Own at ho hn
  have hn := not_le.1 hn
  rcases (base_even even).1 hb with rfl | rfl
  · have a1 : 0 ≤ v := by by_contra h; nlinarith [not_le.1 h]
    have a2 : u < 0 := by by_contra h; nlinarith [not_lt.1 h]
    rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
  · have a1 : v ≤ 0 := by by_contra h; nlinarith [not_le.1 h]
    have a2 : 0 < u := by by_contra h; nlinarith [not_lt.1 h]
    rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f f' p i : Fin w.1.n}
  {s t σ T N J τ m : ℕ} {H B X β : ℝ}

/-! ## 1. One colour: the views -/

/-- The level of the only final view, if all followers have the colour of `f` and one of them is on `H`. -/
def level (w : SepWorld) (f : Fin w.1.n) (H : ℝ) : ℝ := H + (rk (palette w.1.col) (w.1.col f) + 1 / 2)

theorem level_high (f : Fin w.1.n) (H : ℝ) : H + 3 / 2 ≤ level w f H := by
  have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  unfold level; linarith

/-- The half of `l'` has a follower other than `i`. -/
theorem half_ex (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (i : Fin w.1.n) : ∃ g, g ≠ i ∧ Fo r α c g ∧ Own b' (plc r α c 0 g).1 := by
  obtain ⟨g, gi, h1, h2⟩ := SevenPoor.other_foll (e := e) (by omega) D.even (D.lead' 0).1 i
  exact ⟨g, gi, (SevenRowGroups.fol_iff D.n5 (D.cells 0)).1 h1, by rw [SevenRowGroups.at_col D.n5 (D.cells 0) h1]; exact h2⟩

theorem one_col (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hg : Fo r α c g) : w.1.col g = w.1.col f := by
  by_contra h; exact h1 ⟨g, f, hg, hf, h⟩

theorem gap_level (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hg : Fo r α c g) : gap w.1.col (plc r α c t) (level w f H) g = (plc r α c t g).2 - H := by
  unfold gap rowOf row level
  rw [one_col h1 hf hg]; ring

/-- **One colour: a good view of a leader is final, of the level given by two followers on `H`.** -/
theorem view_level (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (fH : (plc r α c t f).2 = H) (fH' : (plc r α c t f').2 = H)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) (level w f H) := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  refine ⟨tm, ?_⟩
  have fo : ∀ {i}, Foll w.1.n (plc r α c t i).1 → Fo r α c i := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  obtain ⟨a, ha, Y, hI⟩ := SevenLastAloneRest.final_of_hue tm (fun i j hi hj => one_col h1 (fo hj) (fo hi)) hp hS
  have F := (D.inner t hf).foll
  have F' := (D.inner t hf').foll
  have ab := absent_of D h1
  have zero : ∀ {k}, Fo r α c k → Fit w.1.col (plc r α c t) k (gap w.1.col (plc r α c t) Y k) → gap w.1.col (plc r α c t) Y k = 0 := fun {k} hk h => by
    by_contra h0
    obtain ⟨_, q, hq, hc, -⟩ := h.2 h0
    exact ab k hk q ((D.third hq).imp And.right And.right) hc.2.1
  have key : Y = level w f H := by
    by_cases h : Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Y f)
    · have := zero hf h
      unfold gap rowOf row at this
      unfold level; linarith
    · have h' : Fit w.1.col (plc r α c t) f' (gap w.1.col (plc r α c t) Y f') := by
        by_contra h'
        exact ff (SevenLastAloneRest.one_wrong tm D.even hp hI F' h' F h)
      have := zero hf' h'
      unfold gap rowOf row at this
      rw [one_col h1 hf hf'] at this
      unfold level; linarith
  exact ⟨a, ha, key ▸ hI⟩

/-- **One colour: a good look of `l'`** has its target on the way to the base column; strictly inside, on the way to the end of the level. -/
theorem good_go (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (fH : (plc r α c t f).2 = H)
    (fH' : (plc r α c t f').2 = H) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    ∃ β, (0 ≤ β ∧ β ≤ 1) ∧ offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (0 - offs b' (plc r α c t l').1) ∧
      ((plc r α c t l').1 ≠ b' → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + β * (level w f H - (plc r α c t l').2)) ∧
      (β = 1 ∨ (δ / α) ^ 2 ≤ Service.sqDist (plc r α c t l') (tgt r α c (t + 1) l')) := by
  have D := O.duo
  obtain ⟨tm, a, ha, hI⟩ := view_level D h1 hf hf' ff fH fH' (D.lead' t) hS
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastHomeOld.not_out D.b0 z
    · exact SevenLastHomeOld.not_out D.b0' z'
  obtain ⟨zt, β, b0, b1, ez, hd, hc⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 hH (O.no_wait ht) hin ha hI
    ⟨f, (D.inner t hf).foll, by rw [gap_level h1 hf hf, fH, sub_self]⟩
  have m : ∀ {q : ℝ × ℝ}, q.1 = b' → offs b' (partWay (plc r α c t l') q β).1 = offs b' (plc r α c t l').1 + β * (0 - offs b' (plc r α c t l').1) := fun {q} hq => by
    rw [← offs_base D.b0', ← hq]
    conv_rhs => rw [hq]
    rw [← hq]
    exact offs_mix (hq ▸ D.b0') _ _ _
  refine ⟨β, ⟨b0, b1⟩, ?_, fun hne => ?_, hd⟩
  · rw [ez]
    rcases hc with ⟨-, rfl⟩ | ⟨-, h2, -⟩
    · exact m rfl
    · exact m h2
  · rcases hc with ⟨-, rfl⟩ | ⟨h2, -⟩
    · rw [ez]; rfl
    · exact absurd h2 hne

/-- **One colour: `l'` does not go inside.** -/
theorem look_out (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (fH : (plc r α c t f).2 = H)
    (fH' : (plc r α c t f').2 = H) (hl : r.Looks t l') (o : 0 ≤ offs b' (plc r α c t l').1) : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    exact (look_home D hl hH).1.1.1
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨β, ⟨b0, b1⟩, h2, -⟩ := good_go O ht h1 hf hf' ff fH fH' hH hl hS
    rw [h2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) o]
  · exact (le_min (by norm_num) o).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- One event keeps `l'` from being inside. -/
theorem side_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h1 : ¬ Hues r α c) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (fH : (plc r α c t f).2 = H)
    (fH' : (plc r α c t f').2 = H) (o : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, o.2⟩
    show 0 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 o.2, mul_nonneg (sub_nonneg.2 b1) o.1]
  · rw [e1]; exact ⟨o.1, look_out O ht h1 hf hf' ff fH fH' hl o.1⟩

/-! ## 2. One colour: the followers -/

/-- **One colour, both leaders on their base columns: a look of a follower keeps the side of `H`**, below, on or above it, if another follower is on `H`. -/
theorem look_level (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) (z : offs b (plc r α c t l).1 = 0) (z' : offs b' (plc r α c t l').1 = 0) (hi : Fo r α c i) (hl : r.Looks t i)
    (hf : Fo r α c f) (fi : f ≠ i) (fH : (plc r α c t f).2 = H) : ((plc r α c t i).2 < H → (tgt r α c (t + 1) i).2 < H) ∧
      ((plc r α c t i).2 = H → (tgt r α c (t + 1) i).2 = H) ∧ (H < (plc r α c t i).2 → H < (tgt r α c (t + 1) i).2) := by
  have tm := SevenLastMono.team_in D z.le z'.le
  have ab := absent_of D h1
  rcases SevenLastFalls.look_read tm D.even (D.inner t hi).foll (D.look hl).2.2 (homes_of D z z') with h | ⟨a, Y, V, β, s, b0, b1, ez, hs, hc⟩
  · rw [h]; exact ⟨id, id, id⟩
  have no : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p ≠ w.1.col f := fun hp h => ab f hf _ ((D.third hp).imp And.right And.right) h.symm
  have g0 : gap w.1.col (plc r α c t) Y f = 0 := by
    by_contra h0
    obtain ⟨_, p, hp, hq, -⟩ := (V.others f fi (D.inner t hf).foll).2 h0
    exact no hp hq
  unfold gap rowOf row at g0
  rw [fH] at g0
  have c1 := sub_nonneg.2 b1
  rcases lt_trichotomy (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col f)) with h | h | h
  · have h' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    unfold row at o1 o2 ez
    have y : H + 3 / 4 ≤ (plc r α c t i).2 := by linarith
    refine ⟨fun k => by linarith, fun k => by linarith, fun _ => ?_⟩
    rw [ez]
    nlinarith [mul_nonneg c1 (sub_nonneg.2 y), mul_nonneg b0 (by linarith : 0 ≤ Y - (rk (palette w.1.col) a + 1 / 2) + s - (H + 3 / 4))]
  · obtain rfl : a = w.1.col f := rk_eq_of_mem V.mem (mem_palette _ f) h
    have own0 : (plc r α c t i).2 - row Y (rk (palette w.1.col) (w.1.col f)) = 0 := by
      by_contra h0
      obtain ⟨_, p, hp, hq, -⟩ := V.own.2 h0
      exact no hp hq
    have s0 : s = 0 := by
      by_contra h0
      obtain ⟨_, p, hp, hq, -⟩ := hc h0
      exact no hp hq
    have y : (plc r α c t i).2 = H := by unfold row at own0; linarith
    have : (tgt r α c (t + 1) i).2 = H := by rw [ez, s0, show row Y (rk (palette w.1.col) (w.1.col f)) = (plc r α c t i).2 by linarith, y]; ring
    exact ⟨fun k => absurd y k.ne, fun _ => this, fun k => absurd y k.ne'⟩
  · have h' : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    unfold row at o1 o2 ez
    have y : (plc r α c t i).2 ≤ H - 3 / 4 := by linarith
    refine ⟨fun _ => ?_, fun k => by linarith, fun k => by linarith⟩
    rw [ez]
    nlinarith [mul_nonneg c1 (sub_nonneg.2 y), mul_nonneg b0 (by linarith : 0 ≤ (H - 3 / 4) - (Y - (rk (palette w.1.col) a + 1 / 2) + s))]

/-- **A follower of the half of `l'` is not called while `l'` is not inside and `l` is**: it stays. -/
theorem stays_beside (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : offs b (plc r α c t l).1 < 0) (o' : 0 ≤ offs b' (plc r α c t l').1) (hi : Fo r α c i) (own : Own b' (plc r α c 0 i).1)
    (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hT := (D.look hl).2.2
  rcases o'.eq_or_lt with z' | z'
  swap
  · exact SevenLastInsideOld.out_still O ht (D.inner t hi) hT (D.lead' t) z'
  have tm := SevenLastMono.team_in D o.le z'.ge
  have hF := (D.inner t hi).foll
  have hin : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [o.le, z'.ge]
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (SevenLooseOver.no_home hin D.even D.n5) hF hT with h | h | ⟨β, q, hq, ho, Y, k, k1, k2, hs, -⟩
  · exact h
  · rw [h b l (D.lead t), offs_base D.b0] at o
    exact absurd o (lt_irrefl _)
  · exfalso
    rw [← D.column t hi] at own
    obtain rfl : β = b' := own_unique hq.1 (D.lead' t).1 (tm.onCol hF) ho own
    obtain rfl : q = l' := SevenSpan.lead_one D.n5 (D.cells t) hq (D.lead' t)
    have : (plc r α c t q).1 = β := offs_inj D.b0' (z'.symm.trans (offs_base D.b0').symm)
    exact SevenMixed.sig_off hq.1 (tm.onCol hF) ho hF k1 k2 ((congrArg Prod.fst hs).symm.trans this)

/-- **The half of `l'` rests on `H`**, and `l'` is not inside. -/
structure Keep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  side : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

/-- **A look of a follower keeps the side of `H`** as long as `l'` is not inside, and `l` is not inside either or the follower is in the half of `l'`. -/
theorem Keep.look (S : Keep r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hi : Fo r α c i) (hl : r.Looks t i)
    (h : 0 ≤ offs b (plc r α c t l).1 ∨ Own b' (plc r α c 0 i).1) : ((plc r α c t i).2 < H → (tgt r α c (t + 1) i).2 < H) ∧
      ((plc r α c t i).2 = H → (tgt r α c (t + 1) i).2 = H) ∧ (H < (plc r α c t i).2 → H < (tgt r α c (t + 1) i).2) := by
  have D := O.duo
  have still : tgt r α c (t + 1) i = plc r α c t i → _ := fun h => (by rw [h]; exact ⟨id, id, id⟩ : ((plc r α c t i).2 < H → (tgt r α c (t + 1) i).2 < H) ∧
      ((plc r α c t i).2 = H → (tgt r α c (t + 1) i).2 = H) ∧ (H < (plc r α c t i).2 → H < (tgt r α c (t + 1) i).2))
  have hT := (D.look hl).2.2
  rcases lt_trichotomy (offs b (plc r α c t l).1) 0 with z | z | z
  · exact still (stays_beside O ht z S.side.1 hi (h.resolve_left (not_le.2 z)) hl)
  · rcases S.side.1.eq_or_lt with z' | z'
    · obtain ⟨f, fi, hf, fo⟩ := half_ex D n8 i
      exact look_level D h1 z z'.symm hi hl hf fi (S.foll f hf fo).1
    · exact still (SevenLastInsideOld.out_still O ht (D.inner t hi) hT (D.lead' t) z')
  · exact still (SevenLastInsideOld.out_still O ht (D.inner t hi) hT (D.lead t) z)

theorem Keep.next (S : Keep r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) : Keep r α c b' l' H (t + 1) := by
  have D := O.duo
  obtain ⟨f, -, hf, fo⟩ := half_ex D n8 l
  obtain ⟨f', ff, hf', fo'⟩ := half_ex D n8 f
  refine ⟨fun j hj own => ?_, side_next O ht h1 hf hf' ff (S.foll f hf fo).1 (S.foll f' hf' fo').1 S.side⟩
  obtain ⟨i1, i2⟩ := S.foll j hj own
  rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [i1, i2]; ring, i2⟩
  · rw [e1]; exact ⟨i1, (S.look O ht n8 h1 hj hl (.inr own)).2.1 i1⟩

theorem Keep.on (S : Keep r α c b' l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) : ∀ t, s ≤ t → t ≤ T → Keep r α c b' l' H t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) n8 h1

/-! ## 3. One colour: a leader does not stay inside -/

/-- The epochs of `Opn.inside_end` for `K = N` and `N₁ = J`. -/
def blindEpochs (J N : ℕ) : ℕ := N * (J + N + 5) + (N + 3)

theorem wide_low (D : Duo r α c e b b' l l') (t : ℕ) : -(1 / 3) < offs b' (plc r α c t l').1 := by
  have h := (D.lead' t).2
  unfold Wide at h
  rw [ite_eq_right D.b0'] at h
  rw [offs_end D.b0']; exact h.1

/-- **A leader strictly inside has a good view in time**: `SevenLooseBreak.Opn.inside_end` with the numbers of this file. -/
theorem sees_inside (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hl : r.Looks s l') (hin : ∀ τ, s ≤ τ → τ ≤ T → offs b' (plc r α c τ l').1 < 0) (hE : r.EpochsBetween (blindEpochs J N) s T) :
    ∃ τ, s ≤ τ ∧ τ < T ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l' := by
  by_contra no
  push Not at no
  obtain ⟨h0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ρ0 := O.duo.step_pos
  have B0 := hB.1
  exact O.inside_end h0 hR (N := N) (N₁ := J) (by linarith) (by linarith) N s hl hin no (by linarith [wide_low O.duo s]) hE

/-- **One bad look of a leader strictly inside**, some follower on `H`: level and outwards, or down from at most `H + 3/4`. -/
theorem bad_inside (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (fH : (plc r α c t f).2 = H) (hl : r.Looks t l') (o : offs b' (plc r α c t l').1 < 0)
    (hS : ¬ Snd w.1.col (plc r α c t) l') : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 ∧
      ((tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∨ (plc r α c t l').2 ≤ H + 3 / 4 ∧ (tgt r α c (t + 1) l').2 ≤ H + 3 / 4) := by
  have D := O.duo
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => by linarith [(hH.2.1 b' l' (D.lead' t)).1.1]
  have m := D.bad_mono hl ⟨hH, hS⟩
  refine ⟨by rw [min_eq_right (by linarith)] at m; exact m.1, ?_⟩
  obtain ⟨W, -, hlo, o₁, h₁, β, b0, b1, hA, -, q2, -⟩ := breaks_at O ht hl hH hS
  have W1 := hlo f (D.inner t hf)
  rw [fH] at W1
  have lev : h₁ = (plc r α c t l').2 → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := fun h => by rw [q2, h]; ring
  rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨-, -, k3⟩ | ⟨-, -, k4⟩ | ⟨⟨-, k1⟩, -⟩
  · linarith
  · linarith
  · exact .inl (lev k3)
  · exact .inl (lev k4)
  · have : (plc r α c t l').2 ≤ W + 3 / 4 := not_lt.1 fun h => k1 ⟨by linarith, h⟩
    exact .inr ⟨by linarith, by linarith [m.2]⟩

/-- `m` good looks of a leader strictly inside. -/
def climbEpochs (J N : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + (1 + (blindEpochs J N + climbEpochs J N m))

/-- **The count of the good looks of a leader strictly inside.**  A good look is above `H + 3/4` and goes towards the end of the level, so the sum of the distance and the height grows by at least one least step; the bad looks in
between go level and outwards, since after a look that goes down the leader is too low for a good one. -/
theorem climb_ends (O : Opn r α c e b b' l l' T) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (hP : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ f).2 = H ∧ (plc r α c τ f').2 = H)
    (hin : ∀ τ, s ≤ τ → τ ≤ T → offs b' (plc r α c τ l').1 < 0) : ∀ (m a : ℕ), s ≤ a → r.Looks a l' → Snd w.1.col (plc r α c a) l' →
      level w f H ≤ offs b' (plc r α c a l').1 + (plc r α c a l').2 + m * (δ / α) → r.EpochsBetween (climbEpochs J N m) a T → False := by
  have D := O.duo
  have ρ0 := D.step_pos
  have L := level_high f H
  have off : ∀ {τ}, s ≤ τ → τ ≤ T → (plc r α c τ l').1 ≠ b' := fun h2 h3 h => by
    have := hin _ h2 h3
    rw [h, offs_base D.b0'] at this
    exact lt_irrefl _ this
  have ends : ∀ {τ}, s ≤ τ → τ ≤ T → Snd w.1.col (plc r α c τ) l' → level w f H - 1 / 3 ≤ (plc r α c τ l').2 ∧ (plc r α c τ l').2 ≤ level w f H := fun {τ} h2 h3 hS => by
    obtain ⟨tm, a, ha, hI⟩ := view_level D h1 hf hf' ff (hP τ h2 h3).1 (hP τ h2 h3).2 (D.lead' τ) hS
    exact ⟨SevenLastMono.inside_high hI (D.lead' τ) (off h2 h3), inside_low tm D.even (D.lead' τ) hI (D.lead' τ) (off h2 h3)⟩
  intro m
  induction m with
  | zero =>
    intro a sa hl hS hm hE
    have aT := epochs_le hE
    have := (ends sa aT hS).2
    push_cast at hm
    linarith [hin a sa aT]
  | succ m ih =>
    intro a sa hl hS hm hE
    unfold climbEpochs at hE
    obtain ⟨u₁, ⟨u₁', E₀, hu₁⟩, hE⟩ := epochs_add 1 hE
    have hu₁ : u₁' ≤ u₁ := hu₁
    have au : a + 1 ≤ u₁ := by
      obtain ⟨q, q1, q2, -⟩ := SevenLooseCut.next_look D E₀ l'
      omega
    obtain ⟨u, E, hE⟩ := epochs_add 1 (epochs_earlier au hE)
    obtain ⟨u', E, hu⟩ := E
    have hu : u' ≤ u := hu
    obtain ⟨T₂, hE₁, hE₂⟩ := epochs_add _ hE
    have a1 := epochs_le hE₁
    have a2 := epochs_le hE₂
    have au' := E.1
    have aT : a ≤ T := by omega
    have hH : ¬ ∃ H, HomeX (plc r α c a) H := fun ⟨H, hH⟩ => by linarith [(hH.2.1 b' l' (D.lead' a)).1.1, hin a sa aT]
    obtain ⟨β, ⟨b0, b1⟩, g1, g2, g3⟩ := good_go O aT h1 hf hf' ff (hP a sa aT).1 (hP a sa aT).2 hH hl hS
    have g2 := g2 (off sa aT)
    have up := (ends sa aT hS).2
    have o := hin a sa aT
    -- the next look
    obtain ⟨v, v1, v2, vl, pv, zv⟩ : ∃ v, a < v ∧ v ≤ u ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c (a + 1) l' ∧ tgt r α c v l' = tgt r α c (a + 1) l' := by
      obtain ⟨v, v1, v2, v3, v4, v5, -⟩ := SevenLooseBreak.leg D hl E
      exact ⟨v, v1, by omega, v3, v4, v5⟩
    have ov := hin v (by omega) (by omega)
    have grow : offs b' (plc r α c a l').1 + (plc r α c a l').2 + δ / α ≤ offs b' (plc r α c v l').1 + (plc r α c v l').2 := by
      rw [pv] at ov ⊢
      rcases g3 with g3 | g3
      · rw [g1, g3] at ov; linarith
      have x1 : 0 ≤ offs b' (tgt r α c (a + 1) l').1 - offs b' (plc r α c a l').1 := by rw [g1]; nlinarith [mul_nonneg b0 (neg_nonneg.2 o.le)]
      have x2 : 0 ≤ (tgt r α c (a + 1) l').2 - (plc r α c a l').2 := by rw [g2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 up)]
      have x3 : ((tgt r α c (a + 1) l').1 - (plc r α c a l').1) ^ 2 = (offs b' (tgt r α c (a + 1) l').1 - offs b' (plc r α c a l').1) ^ 2 := by
        rw [offs_end D.b0', offs_end D.b0']
        linear_combination (-((tgt r α c (a + 1) l').1 - (plc r α c a l').1) ^ 2) * SevenReturns.sign_sq D.b0'
      unfold Service.sqDist at g3
      rw [x3] at g3
      have := abs_le_of_sq_le_sq' (a := δ / α) (b := (offs b' (tgt r α c (a + 1) l').1 - offs b' (plc r α c a l').1) + ((tgt r α c (a + 1) l').2 - (plc r α c a l').2))
        (by nlinarith [mul_nonneg x1 x2]) (by linarith)
      linarith [this.2]
    -- the next good look
    obtain ⟨x, x1, x2, x3, x4⟩ := sees_inside (O.mono (t := T₂) a2) hB hN hJ vl (fun τ h2 h3 => hin τ (by omega) (by omega)) (epochs_earlier (by omega : v ≤ u) hE₁)
    have hex : ∃ x, v ≤ x ∧ r.Looks x l' ∧ Snd w.1.col (plc r α c x) l' := ⟨x, x1, x3, x4⟩
    obtain ⟨y, ⟨y1, y2, y3⟩, ymin⟩ : ∃ y, (v ≤ y ∧ r.Looks y l' ∧ Snd w.1.col (plc r α c y) l') ∧ ∀ z < y, ¬ (v ≤ z ∧ r.Looks z l' ∧ Snd w.1.col (plc r α c z) l') :=
      ⟨Nat.find hex, Nat.find_spec hex, fun z => Nat.find_min hex⟩
    have yx : y ≤ x := not_lt.1 fun h => ymin x h ⟨x1, x3, x4⟩
    have run : ∀ τ, v ≤ τ → τ ≤ y → (offs b' (plc r α c v l').1 ≤ offs b' (plc r α c τ l').1 ∧ offs b' (plc r α c v l').1 ≤ offs b' (tgt r α c τ l').1) ∧
        (((plc r α c τ l').2 = (plc r α c v l').2 ∧ (tgt r α c τ l').2 = (plc r α c v l').2) ∨ (plc r α c τ l').2 ≤ H + 3 / 4 ∧ (tgt r α c τ l').2 ≤ H + 3 / 4) := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [pv, zv]; exact ⟨⟨le_rfl, le_rfl⟩, .inl ⟨rfl, rfl⟩⟩
      | succ τ hτ ih' =>
        intro h2
        obtain ⟨⟨i1, i2⟩, i3⟩ := ih' (by omega)
        rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
        · have q1 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + γ * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
            rw [e1]; exact offs_mix D.b0' _ _ _
          have q2 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + γ * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
          rw [e2, q1, q2]
          have c2 := sub_nonneg.2 c1
          refine ⟨⟨by nlinarith [mul_nonneg c0 (sub_nonneg.2 i2), mul_nonneg c2 (sub_nonneg.2 i1)], i2⟩, ?_⟩
          rcases i3 with ⟨i3, i4⟩ | ⟨i3, i4⟩
          · exact .inl ⟨by rw [i3, i4]; ring, i4⟩
          · exact .inr ⟨by nlinarith [mul_nonneg c0 (sub_nonneg.2 i4), mul_nonneg c2 (sub_nonneg.2 i3)], i4⟩
        · obtain ⟨m1, m2⟩ := bad_inside O (by omega) hf (hP τ (by omega) (by omega)).1 hlk (hin τ (by omega) (by omega)) fun k => ymin τ (by omega) ⟨hτ, hlk, k⟩
          rw [e1]
          refine ⟨⟨i1, i1.trans m1⟩, ?_⟩
          rcases m2 with m2 | m2
          · rw [m2]
            exact i3.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩
          · exact .inr m2
    obtain ⟨⟨r1, -⟩, r2⟩ := run y y1 le_rfl
    have lowy := (ends (by omega) (by omega) y3).1
    have hy : (plc r α c y l').2 = (plc r α c v l').2 := by
      rcases r2 with r2 | r2
      · exact r2.1
      · linarith [r2.1]
    refine ih y (by omega) y2 y3 ?_ (epochs_earlier (by omega) hE₂)
    push_cast at hm
    rw [hy]; linarith

/-! ## 4. One colour: `Inside` is over in time -/

/-- The epochs of `exits`. -/
def exitEpochs (J N : ℕ) : ℕ := 1 + (blindEpochs J N + climbEpochs J N N)

/-- **One colour: at some time `l'` is not inside**, place and target, whatever they were before; two followers are on `H` all the time. -/
theorem exits (O : Opn r α c e b b' l l' T) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hf : Fo r α c f) (hf' : Fo r α c f') (ff : f' ≠ f) (hP : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ f).2 = H ∧ (plc r α c τ f').2 = H)
    (hE : r.EpochsBetween (exitEpochs J N) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ 0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1 := by
  have D := O.duo
  by_contra no
  push Not at no
  unfold exitEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have a1 := epochs_le hE₁
  have a2 := epochs_le hE₂
  obtain ⟨v, v1, v2, vl, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have inv : ∀ τ, v ≤ τ → τ ≤ T → 0 ≤ offs b' (plc r α c τ l').1 → 0 ≤ offs b' (tgt r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3, v4]; exact id
    | succ τ hτ ih =>
      intro h2 h3
      rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
      · rw [e2]
        by_contra h4
        have h4 := not_le.1 h4
        have h5 : offs b' (plc r α c τ l').1 < 0 := not_le.1 fun h => absurd (ih (by omega) h) (not_le.2 h4)
        have q1 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + γ * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        have := SevenLastBadInside.mix_lt c0 c1 h5 h4
        linarith
      · rw [e1] at h3
        obtain ⟨p1, p2⟩ := hP τ (by omega) (by omega)
        exact look_out O (by omega) h1 hf hf' ff p1 p2 hlk h3
  have hin : ∀ τ, v ≤ τ → τ ≤ T → offs b' (plc r α c τ l').1 < 0 := fun τ h2 h3 =>
    not_le.1 fun h => absurd (inv τ h2 h3 h) (not_le.2 (no τ (by omega) h3 h))
  obtain ⟨x, x1, x2, x3, x4⟩ := sees_inside (O.mono (t := T₁) a2) hB hN hJ vl (fun τ h2 h3 => hin τ h2 (by omega)) (epochs_earlier (by omega) hE₁)
  have ox := hin x x1 (by omega)
  obtain ⟨p1, p2⟩ := hP x (by omega) (by omega)
  obtain ⟨tm, a, ha, hI⟩ := view_level D h1 hf hf' ff p1 p2 (D.lead' x) x4
  have hi := SevenLastMono.inside_high hI (D.lead' x) fun h => by rw [h, offs_base D.b0'] at ox; exact lt_irrefl _ ox
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have ρ0 := D.step_pos
  have B0 := hB.1
  exact climb_ends (s := v) O h1 hB hN hJ hf hf' ff (fun τ h2 h3 => hP τ (by omega) h3) hin N x x1 x3 x4 (by linarith [wide_low D x]) (epochs_earlier (by omega) hE₂)

/-- The epochs of `keep_ends`. -/
def keepEpochs (J N : ℕ) : ℕ := exitEpochs J N + (1 + (oneEpochs J N + (J + (N + 2 + 1) + 1)))

/-- **One colour: over in time, if the half of `l'` rests on one height `H` and `l'` is not inside.**  Nothing is asked of `l`, of its target, or of the followers of its half. -/
theorem keep_ends (S : Keep r α c b' l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keepEpochs J N) s T) : False := by
  have D := O.duo
  have K := S.on O n8 h1
  obtain ⟨f, -, hf, fo⟩ := half_ex D n8 l
  obtain ⟨f', ff, hf', fo'⟩ := half_ex D n8 f
  have hP : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ f).2 = H ∧ (plc r α c τ f').2 = H := fun τ a b => ⟨((K τ a b).foll f hf fo).1, ((K τ a b).foll f' hf' fo').1⟩
  unfold keepEpochs at hE
  obtain ⟨T₁, hE₁, hE⟩ := epochs_add _ hE
  have a1 := epochs_le hE
  obtain ⟨v, v1, v2, v3⟩ := exits (O.mono (t := T₁) a1).symm h1 hB.symm hN hJ hf hf' ff (fun τ a b => hP τ a (by omega)) hE₁
  have side : ∀ τ, v ≤ τ → τ ≤ T → 0 ≤ offs b (plc r α c τ l).1 ∧ 0 ≤ offs b (tgt r α c τ l).1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => v3
    | succ τ hτ ih => exact fun h => side_next O.symm (by omega) h1 hf hf' ff (hP τ (by omega) (by omega)).1 (hP τ (by omega) (by omega)).2 (ih (by omega))
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 (epochs_earlier v2 hE)
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  -- a follower stays on its side of `H`
  have zone : ∀ (Z : ℝ → Prop), (∀ y z β : ℝ, 0 ≤ β → β ≤ 1 → Z y → Z z → Z (y + β * (z - y))) →
      (∀ τ i, v ≤ τ → τ ≤ T → Fo r α c i → r.Looks τ i → Z (plc r α c τ i).2 → Z (tgt r α c (τ + 1) i).2) →
      ∀ i, Fo r α c i → ∀ x, v ≤ x → Z (plc r α c x i).2 → Z (tgt r α c x i).2 → ∀ τ, x ≤ τ → τ ≤ T → Z (plc r α c τ i).2 ∧ Z (tgt r α c τ i).2 := by
    intro Z hc hL i hi x hx z1 z2 τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨z1, z2⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]; exact ⟨hc _ _ β b0 b1 i1 i2, i2⟩
      · rw [e1]; exact ⟨i1, hL τ i (by omega) (by omega) hi hl i1⟩
  have look : ∀ τ i, v ≤ τ → τ ≤ T → Fo r α c i → r.Looks τ i → _ := fun τ i a b hi hl => (K τ (by omega) b).look O b n8 h1 hi hl (.inl (side τ a b).1)
  by_cases hall : ∀ j, Fo r α c j → (plc r α c u j).2 = H ∧ (tgt r α c u j).2 = H
  · exact one_ends ⟨hall, side u (by have := E.1; omega) uT, (K u (by have := E.1; omega) uT).side⟩ O n8 h1 hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))
  push Not at hall
  obtain ⟨g, hg, ne⟩ := hall
  obtain ⟨y, y1, y2, -, y3, y4⟩ := SevenLooseCut.next_look D E g
  have off : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ g).2 ≠ H := by
    intro τ a b
    rcases lt_trichotomy (plc r α c y g).2 H with z | z | z
    · refine ((zone (· < H) (fun y z β b0 b1 h2 h3 => ?_) (fun τ i a b hi hl => (look τ i a b hi hl).1) g hg y y1 z (by rw [y4, ← y3]; exact z) τ (by omega) b).1).ne
      have := SevenLastBadInside.mix_lt b0 b1 h2 h3
      exact this
    · obtain ⟨z1, z2⟩ := zone (· = H) (fun y z β b0 b1 h2 h3 => by rw [h2, h3]; ring) (fun τ i a b hi hl => (look τ i a b hi hl).2.1) g hg y y1 z (by rw [y4, ← y3]; exact z) u (by omega) uT
      exact absurd z2 (ne z1)
    · refine ((zone (H < ·) (fun y z β b0 b1 h2 h3 => ?_) (fun τ i a b hi hl => (look τ i a b hi hl).2.2) g hg y y1 z (by rw [y4, ← y3]; exact z) τ (by omega) b).1).ne'
      have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg h2) (neg_lt_neg h3)
      show H < y + β * (z - y)
      linarith
  have su : s ≤ u := by have := E.1; omega
  refine SevenLastHomeAlone.blind_over (g := f) (y := H) (v := u) O hB hN hJ hf ?_ ?_ (fun τ a b => (K τ (by omega) b).foll f hf fo) (epochs_fewer hE (Nat.le_add_left _ _))
  · rintro τ a b ⟨H', hH⟩
    obtain rfl : H' = H := (hH.1 f (D.inner τ hf)).symm.trans (hP τ (by omega) b).1
    exact off τ a b (hH.1 g (D.inner τ hg))
  · intro τ a b _ hS
    obtain ⟨p1, p2⟩ := hP τ (by omega) b
    obtain ⟨tm, d, -, hI⟩ := view_level D h1 hf hf' ff p1 p2 (D.lead' τ) hS
    have hF := (D.inner τ hf).foll
    have hG := (D.inner τ hg).foll
    have g0 : gap w.1.col (plc r α c τ) (level w f H) g ≠ 0 := by rw [gap_level h1 hf hg]; exact sub_ne_zero.2 (off τ a b)
    obtain ⟨β, q, hq, hc, h3, -⟩ := final_off hI (D.inner τ hg) (SevenLooseHalt.ne_of tm hG (D.lead' τ)) (SevenHaltSix.lev_ne g0)
    by_cases hq' : q = l'
    · subst hq'
      obtain rfl : β = b' := wide_unique D.n5 hq.1 (D.lead' τ).1 hq.2 (D.lead' τ).2
      have near := h3 f (SevenLooseHalt.ne_of tm hF (D.lead' τ)) (D.inner τ hf) (one_col h1 hg hf)
      have own : ¬ Own β (plc r α c τ g).1 := fun h => off τ a b ((K τ (by omega) b).foll g hg (by rwa [D.column 0 (D.inner τ hg)])).1
      exact absurd near (not_le.2 (half_near D.n5 D.even hq.1 (tm.onCol hG) (tm.onCol hF) (by rw [D.column τ hf]; exact fo) own))
    · rw [ite_eq_right hq'] at hc
      exact absent_of D h1 g hg q ((D.third hq).imp And.right And.right) hc.symm

/-- **`Inside` with one colour is over in time.** -/
theorem inside_one (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keepEpochs J N) s T) : False :=
  keep_ends ⟨fun j hj _ => h.foll j hj, by rw [h.home.1, h.home.2]; exact ⟨(offs_base O.duo.b0').ge, (offs_base O.duo.b0').ge⟩⟩ O n8 h1 hB hN hJ hE

/-! ## 5. Two colours or more: the views while all followers rest on `H` -/

/-- **All followers on `H`, two colours, `l'` not inside, and on its base column not above `H`**: a good view of a leader is that of a service on the level `H`, and `l'` is exactly at its end. -/
theorem service_view (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (o' : 0 ≤ offs b' (plc r α c t l').1) (low : offs b' (plc r α c t l').1 = 0 → (plc r α c t l').2 ≤ H)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    offs b (plc r α c t l).1 ≤ 0 ∧ plc r α c t l' = (b', H) ∧ Serve w.1.col (plc r α c t) (plc r α c t) H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have z' := le_antisymm z' o'
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' (z'.trans (offs_base D.b0').symm)
  refine ⟨z, ?_⟩
  obtain ⟨q, -, -, Ξ, hI | hF⟩ := id hS
  swap
  · obtain ⟨f, f', hf, hf', hc⟩ := hu
    have gp : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Ξ j| ≤ 1 / 4 := fun {j} hj => by
      rw [← SevenSeenOver.lev_gap]
      exact SevenSeenInside.final_near hF (D.inner t hj) (SevenLooseHalt.ne_of tm (D.inner t hj).foll hp)
    exact absurd (SevenLastHomeOutLess.one_hue (gp hf) (gp hf') (by rw [(F f hf).1, (F f' hf').1, sub_self, abs_zero]; norm_num)) hc
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) hb').1
  obtain ⟨S, -⟩ := SevenSeenService.serve_of tm hp hI
  obtain ⟨f, -, hf, -⟩ := hu
  have up : H ≤ Ξ := by
    rw [← (F f hf).1]
    have k : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := Nat.cast_nonneg _
    rcases (S.foll f (D.inner t hf).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; unfold rowOf row; linarith
    · exact h
  obtain rfl : H = Ξ := le_antisymm up (top ▸ low z')
  exact ⟨Prod.ext hb' top, S⟩

/-- One event, if no follower gets a new target.  (`SevenLastHomeOutCalled.AllAt.next` asks for a leader outside.) -/
theorem all_next (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (h : ∀ i, Fo r α c i → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) : AllAt r α c H (t + 1) := by
  intro j hj
  obtain ⟨i1, i2⟩ := F j hj
  rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact i2⟩
    rw [e1]
    exact (by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [i1, i2]; ring)
  · exact ⟨by rw [e1]; exact i1, by rw [h j hj hl]; exact i1⟩

/-- **`l` comes to the signal points while all followers rest on `H`**, two colours or more: a condition on the state and the event at `t` only.  The leader `l'` is on its base column, not above `H`, and `l` is not outside.  Then one of three
things happens at `t`: a leader looks and has the good view of a service on the level `H`; or a follower gets a new target; or both leaders are exactly at their ends, `l'` rests, and `l` has an old target outside. -/
structure Crossing (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  hues : Hues r α c
  foll : AllAt r α c H t
  base : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 ≤ H
  lead : offs b (plc r α c t l).1 ≤ 0
  why : (plc r α c t l' = (b', H) ∧ Serve w.1.col (plc r α c t) (plc r α c t) H ∧ ∃ p, (p = l ∨ p = l') ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p) ∨
    (∃ i, SevenLooseCut.Called r α c t i) ∨
    ((plc r α c t l = (b, H) ∧ 0 < offs b (tgt r α c t l).1) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H))

/-- A bad look of `l'` at rest at its end, all followers on `H`: straight down. -/
theorem goes_down (F : AllAt r α c H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', H)) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hS : ¬ Snd w.1.col (plc r α c t) l') : (tgt r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').2 < H := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨W, ⟨q, hq, rfl⟩, -, o₁, h₁, β, b0, b1, hA, q1, q2, q3⟩ := breaks_at O ht hl hH hS
  rw [(F q (D.inner 0 hq)).1] at hA
  have p0 : offs b' (plc r α c t l').1 = 0 := by rw [hp]; exact offs_base D.b0'
  have p1 : (plc r α c t l').2 = H := by rw [hp]
  rw [p0, p1] at hA
  rw [p0] at q1
  rw [p1] at q2
  rcases hA with ⟨⟨k1, -⟩, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨⟨-, k1⟩, -⟩ | ⟨-, k3, k4, k5⟩
  · norm_num at k1
  · norm_num at k1
  · linarith
  · linarith
  have z0 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [q1, k4]; ring
  have z1 : (tgt r α c (t + 1) l').1 = b' := offs_inj D.b0' (z0.trans (offs_base D.b0').symm)
  refine ⟨z1, ?_⟩
  have βp : 0 < β := by
    rcases b0.eq_or_lt with h0 | h0
    · exfalso
      rcases q3 with q3 | q3
      · rw [← h0] at q3; norm_num at q3
      · have eq : tgt r α c (t + 1) l' = plc r α c t l' := Prod.ext (by rw [z1, hp]) (by rw [q2, ← h0, p1]; ring)
        rw [eq] at q3
        have : Service.sqDist (plc r α c t l') (plc r α c t l') = 0 := by unfold Service.sqDist; ring
        rw [this] at q3
        exact absurd (pow_pos D.step_pos 2) (not_lt.2 q3)
    · exact h0
  rw [q2, k5]
  nlinarith

/-- **`l'` has left its end downwards**: it is still there with its target straight below, or place and target are below the home line. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (plc r α c t l' = (b', H) ∧ (tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < H) ∨ (SevenLastHomeOutLess.Under b' H (plc r α c t l') ∧ SevenLastHomeOutLess.Under b' H (tgt r α c t l'))

theorem Sunk.under (S : Sunk r α c b' l' H t) (D : Duo r α c e b b' l l') : (0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ H + min (2 / 5) (offs b' (plc r α c t l').1) / 4) ∧
    SevenLastHomeOutLess.Under b' H (tgt r α c t l') := by
  rcases S with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · unfold SevenLastHomeOutLess.Under
    rw [h1, h2, offs_base D.b0']; norm_num; exact h3
  · exact ⟨⟨h1.1, h1.2.le⟩, h2⟩

/-- While `l'` is `Sunk` and `l` is not outside, there is no homecoming. -/
theorem Sunk.calm (S : Sunk r α c b' l' H t) (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (o : offs b (plc r α c t l).1 ≤ 0) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain ⟨f, -, hf, -⟩ := half_ex D n8 l
  obtain rfl : H' = H := (hH.1 f (D.inner t hf)).symm.trans (F f hf).1
  have P := hH.2.1 b l (D.lead t)
  have P' := hH.2.1 b' l' (D.lead' t)
  rcases S with ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨β, p, hp, ne⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne (offs_inj D.b0 ((le_antisymm o P.1.1).trans (offs_base D.b0).symm))
    · exact ne (by rw [h1])
  · have := h1.2
    rw [min_eq_right P'.1.2, P'.2] at this
    exact lt_irrefl _ this

/-- One event of a `Sunk` leader. -/
theorem Sunk.next (S : Sunk r α c b' l' H t) (F : AllAt r α c H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (o : offs b (plc r α c t l).1 ≤ 0) :
    Sunk r α c b' l' H (t + 1) := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · obtain ⟨⟨u1, u2⟩, u3⟩ := S.under D
    obtain ⟨m1, m2, m3⟩ := SevenLastHomeOutLess.under_mix D.b0' u1 u2 u3 b0 b1
    unfold Sunk
    rw [e1, e2]
    rcases S with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rcases b0.eq_or_lt with rfl | b0
      · rw [SevenRowGroups.part_zero]; exact .inl ⟨h1, h2, h3⟩
      · refine .inr ⟨⟨m1, ?_⟩, u3⟩
        have x : offs b' (partWay (plc r α c t l') (tgt r α c t l') β).1 = 0 := by
          show offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1)) = 0
          rw [h1, h2, sub_self, mul_zero, add_zero]; exact offs_base D.b0'
        rw [x]; norm_num
        show (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) < H
        rw [h1]; simp only; nlinarith [mul_pos b0 (sub_pos.2 h3)]
    · exact .inr ⟨m3 h1, h2⟩
  · have U : SevenLastHomeOutLess.Under b' H (plc r α c t l') := by
      rcases S with ⟨h1, -, h3⟩ | ⟨h1, -⟩
      · rw [e0, h1] at h3; exact absurd h3 (lt_irrefl _)
      · exact h1
    have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
      have low : offs b' (plc r α c t l').1 = 0 → (plc r α c t l').2 < H := fun h => by
        have := U.2; rw [h] at this; norm_num at this; exact this
      have h := (service_view F D hu U.1 (fun h => (low h).le) (D.lead' t) hS).2.1
      have := low (by rw [h]; exact offs_base D.b0')
      rw [h] at this; exact lt_irrefl _ this
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.calm F D n8 o, hS⟩
    right
    rw [e1]
    refine ⟨U, (le_min (by norm_num) U.1).trans m1, ?_⟩
    have := U.2
    have k : min (2 / 5) (offs b' (plc r α c t l').1) ≤ min (2 / 5) (offs b' (tgt r α c (t + 1) l').1) := le_min (min_le_left _ _) m1
    linarith

/-! ## 6. Two colours or more: `l` inside, `l'` leaves its end -/

/-- **`Falls` with the place below the home line**: over in time. -/
theorem falls_low (S : Falls r α c b b' l l' H s) (h : SevenLastHomeOutLess.Under b H (plc r α c s l)) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → Falls r α c b b' l l' H τ ∧ SevenLastHomeOutLess.Under b H (plc r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, h⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨S', h'⟩ := ih (by omega)
      obtain ⟨S₂, U⟩ := S'.next O (by omega) n8 fun _ => (S'.quiet D n8 h').2.2
      exact ⟨S₂, U h'⟩
  obtain ⟨g, hg, tg⟩ := SevenLastHomeOutLess.rests_one D n8 (r := r)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := s) O.symm hB.symm hN hJ hg (fun τ a1 a2 => ((run τ a1 a2).1.quiet D n8 (run τ a1 a2).2).1)
    (fun τ a1 a2 _ => ((run τ a1 a2).1.quiet D n8 (run τ a1 a2).2).2.1) (fun τ a1 a2 => ((run τ a1 a2).1.foll g hg).2 tg) (epochs_fewer hE (by unfold goneEpochs; omega))

/-- The epochs of `sunk_ends`. -/
def sunkEpochs (J N : ℕ) : ℕ := 1 + (blindEpochs J N + goneEpochs J N)

/-- **`l'` is `Sunk` and `l` is not outside**, all followers at rest on `H`, two colours or more: over in time, or a false start, or `Crossing`. -/
theorem sunk_ends (F : AllAt r α c H s) (S : Sunk r α c b' l' H s) (o : offs b (plc r α c s l).1 ≤ 0) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (sunkEpochs J N) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Crossing r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  unfold sunkEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have a1 := epochs_le hE₁
  have a2 := epochs_le hE₂
  -- `l` is not outside, place and target not both out
  have out : ∀ τ, s ≤ τ → τ ≤ T₁ → AllAt r α c H τ → Sunk r α c b' l' H τ → 0 ≤ offs b (plc r α c τ l).1 → 0 ≤ offs b (tgt r α c τ l).1 → False := by
    intro τ h1 h2 F S o1 o2
    obtain ⟨⟨u1, u2⟩, u3⟩ := S.under D
    have Fa : Falls r α c b' b l' l H τ := ⟨fun j hj => ⟨(F j hj).by, fun _ => F j hj⟩, u1, u2, u3, ⟨o1, o2⟩, .inl hu⟩
    have E' := epochs_earlier h2 hE₂
    rcases S with ⟨h3, h4, -⟩ | ⟨h3, -⟩
    · obtain ⟨-, x, x1, x2, x3⟩ := Fa.ends O.symm n8 hB.symm hN hJ (by rw [h3, h4]) E'
      exact no1 ⟨x, h1.trans x1, x2, .inr x3⟩
    · exact falls_low Fa h3 O.symm n8 hB.symm hN hJ E'
  have low : ∀ {τ}, Sunk r α c b' l' H τ → offs b' (plc r α c τ l').1 = 0 → (plc r α c τ l').2 ≤ H := fun S h => by
    have := (S.under D).1.2; rw [h] at this; norm_num at this; exact this
  have blind : ∀ τ, s ≤ τ → τ ≤ T → AllAt r α c H τ → Sunk r α c b' l' H τ → r.Looks τ l → ¬ Snd w.1.col (plc r α c τ) l := fun τ h1 h2 F S hl hS => by
    obtain ⟨k1, k2, k3⟩ := service_view F D hu (S.under D).1.1 (low S) (D.lead τ) hS
    exact no2 τ h1 h2 ⟨hu, F, by rw [k2]; exact ⟨rfl, le_rfl⟩, k1, .inl ⟨k2, k3, l, .inl rfl, hl, hS⟩⟩
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → AllAt r α c H τ ∧ Sunk r α c b' l' H τ ∧ offs b (plc r α c τ l).1 ≤ 0 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨F, S, o⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨F, S, o⟩ := ih (by omega)
      have F' : AllAt r α c H (τ + 1) := by
        refine all_next F D fun i hi hl => ?_
        rcases (S.under D).1.1.eq_or_lt with z | z
        · by_contra ne
          exact no2 τ hτ (by omega) ⟨hu, F, ⟨offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm), low S z.symm⟩, o, .inr (.inl ⟨i, D.inner τ hi, hl, ne⟩)⟩
        · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hi) (D.look hl).2.2 (D.lead' τ) z
      have S' := S.next F D n8 hu o
      refine ⟨F', S', ?_⟩
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
      · by_contra k
        have k := (not_le.1 k).le
        refine out (τ + 1) (by omega) h F' S' k ?_
        rw [e2]
        have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
        by_contra k2
        have k2 := not_le.1 k2
        rcases b0.eq_or_lt with rfl | b0
        · rw [q1] at k
          have o0 : offs b (plc r α c τ l).1 = 0 := by linarith
          have : offs b (plc r α c (τ + 1) l).1 = 0 := by rw [q1, o0]; ring
          linarith [not_le.1 ‹_›]
        · nlinarith [mul_neg_of_pos_of_neg b0 k2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) o]
      · rw [e1]; exact o
  obtain ⟨v, v1, v2, vl, v3, v4⟩ := SevenLooseCut.next_look D E l
  have hin : ∀ τ, v ≤ τ → τ ≤ T₁ → offs b (plc r α c τ l).1 < 0 := by
    have key : ∀ τ, v ≤ τ → τ ≤ T₁ → 0 ≤ offs b (plc r α c τ l).1 → 0 ≤ offs b (tgt r α c τ l).1 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [v3, v4]; exact id
      | succ τ hτ ih =>
        intro h2 h3
        obtain ⟨F, S, o⟩ := run τ (by omega) (by omega)
        rcases D.one τ l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hlk, -, e1, -⟩
        · rw [e2]
          by_contra h4
          have h4 := not_le.1 h4
          have h5 : offs b (plc r α c τ l).1 < 0 := not_le.1 fun h => absurd (ih (by omega) h) (not_le.2 h4)
          have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + γ * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by
            rw [e1]; exact offs_mix D.b0 _ _ _
          have := SevenLastBadInside.mix_lt c0 c1 h5 h4
          linarith
        · rw [e1] at h3
          exact (le_min (by norm_num) h3).trans (D.symm.bad_mono hlk ⟨S.calm F D n8 o, blind τ (by omega) (by omega) F S hlk⟩).1
    intro τ h1 h2
    obtain ⟨F, S, -⟩ := run τ (by omega) h2
    exact not_le.1 fun h => out τ (by omega) h2 F S h (key τ h1 h2 h)
  obtain ⟨x, x1, x2, x3, x4⟩ := sees_inside (O.mono (t := T₁) a2).symm hB.symm hN hJ vl hin (epochs_earlier (by omega) hE₁)
  obtain ⟨F, S, -⟩ := run x (by omega) x2.le
  exact blind x (by omega) (by omega) F S x3 x4

/-- The epochs of `inside_ends`. -/
def insideEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := keepEpochs J N + (1 + (sunkEpochs J N + SevenLastHomeOutArrived.hueEpochs n κ ρ B J N S))

/-- **`Inside` with any colours: over in time, or a false start, or `Rising`, or `Crossing`.** -/
theorem inside_ends (h : Inside r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (insideEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Crossing r α c b b' l l' H τ) := by
  have D := O.duo
  unfold insideEpochs at hE
  by_cases hu : Hues r α c
  swap
  · exact (inside_one h O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_right _ _))).elim
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 (epochs_fewer hE (Nat.le_add_left _ _))
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  have ES : ∀ {τ}, τ ≤ u → r.EpochsBetween (sunkEpochs J N) τ T := fun h => epochs_fewer (epochs_earlier h hE) (Nat.le_add_right _ _)
  have EG : ∀ {τ}, τ ≤ u → r.EpochsBetween (goneEpochs J N) τ T := fun h => epochs_fewer (ES h) (by unfold sunkEpochs; omega)
  obtain ⟨g, -, hg, -⟩ := half_ex D n8 l
  -- what holds until `l'` looks
  let I : ℕ → Prop := fun τ => AllAt r α c H τ ∧ (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ (offs b (plc r α c τ l).1 ≤ 0 ∨ 0 < offs b (plc r α c τ l).1 ∧ 0 < offs b (tgt r α c τ l).1)
  have z' : ∀ {τ}, I τ → offs b' (plc r α c τ l').1 = 0 := fun h => by rw [h.2.1.1]; exact offs_base D.b0'
  have calm : ∀ {τ}, τ ≤ u → I τ → ¬ ∃ H, HomeX (plc r α c τ) H := by
    rintro τ h2 ⟨F, ⟨k1, k2⟩, o⟩ ⟨H', hH⟩
    obtain rfl : H' = H := (hH.1 g (D.inner τ hg)).symm.trans (F g hg).1
    have P := hH.2.1 b l (D.lead τ)
    have off : offs b (plc r α c τ l).1 ≠ 0 := fun z => by
      obtain ⟨β, p, hp, ne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne (offs_inj D.b0 (z.trans (offs_base D.b0).symm))
      · exact ne (by rw [k1])
    rcases o with o | ⟨o1, o2⟩
    · exact off (le_antisymm o P.1.1)
    rcases SevenLastHomeOutBack.kinds_home O.symm (by omega) hH with k | ⟨-, k⟩ | ⟨k, -⟩
    · refine O.opn τ (by omega) (SevenLastHomeOutLess.homing D hH (fun j hj => (F j (D.inner 0 hj)).2) k ?_)
      rw [k1, k2]; exact ⟨SevenMixed.Line.base b' H', le_rfl⟩
    · exact gone_ends O.symm hB.symm hN hJ (SevenLastHomeOutBack.edge_of_line P o1) k hg (F g hg) (EG h2)
    · exact off (by rw [k]; exact offs_base D.b0)
  have view : ∀ {τ p}, s ≤ τ → τ ≤ u → I τ → (p = l ∨ p = l') → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p := fun {τ p} h1 h2 h hp hl hS => by
    have hp' : ∃ β, Leads (plc r α c τ) β p := by
      rcases hp with rfl | rfl
      exacts [⟨b, D.lead τ⟩, ⟨b', D.lead' τ⟩]
    obtain ⟨β, hp'⟩ := hp'
    obtain ⟨k1, k2, k3⟩ := service_view h.1 D hu (z' h).ge (fun _ => by rw [h.2.1.1]) hp' hS
    exact (no2 τ h1 (by omega)).2 ⟨hu, h.1, by rw [k2]; exact ⟨rfl, le_rfl⟩, k1, .inl ⟨k2, k3, p, hp, hl, hS⟩⟩
  -- `l'` does not look
  have quiet : ∀ {τ}, s ≤ τ → τ < u → I τ → AllAt r α c H (τ + 1) → ¬ r.Looks τ l' := fun {τ} h1 h2 h F' hl => by
    obtain ⟨d1, d2⟩ := goes_down h.1 O (by omega) h.2.1.1 hl (calm h2.le h) (view h1 h2.le h (.inr rfl) hl)
    have e1 := (D.look hl).2.1
    have S' : Sunk r α c b' l' H (τ + 1) := .inl ⟨by rw [e1]; exact h.2.1.1, d1, d2⟩
    rcases h.2.2 with o | ⟨o1, o2⟩
    · rcases sunk_ends F' S' (by rw [e1]; exact o) O n8 hu hB hN hJ (ES (by omega)) with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩
      · exact no1 ⟨x, by omega, x2, x3⟩
      · exact (no2 x (by omega) x2).2 x3
    · obtain ⟨⟨u1, u2⟩, u3⟩ := S'.under D
      have ot : 0 ≤ offs b (tgt r α c (τ + 1) l).1 := by
        rcases D.one τ l with ⟨β, -, -, -, e3⟩ | ⟨hl', -, -, -⟩
        · rw [e3]; exact o2.le
        · exact (le_min (by norm_num) o1.le).trans (D.symm.bad_mono hl' ⟨calm h2.le h, view h1 h2.le h (.inl rfl) hl'⟩).1
      have Fa : Falls r α c b' b l' l H (τ + 1) := ⟨fun j hj => ⟨(F' j hj).by, fun _ => F' j hj⟩, u1, u2, u3, ⟨by rw [e1]; exact o1.le, ot⟩, .inl hu⟩
      obtain ⟨-, x, x1, x2, x3⟩ := Fa.ends O.symm n8 hB.symm hN hJ (by rw [e1, h.2.1.1, d1]) (EG (by omega))
      exact no1 ⟨x, by omega, x2, .inr x3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ u → I τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h.foll, h.home, .inl h.not_out⟩
    | succ τ hτ ih =>
      intro a
      have h := ih (by omega)
      have F' : AllAt r α c H (τ + 1) := by
        refine all_next h.1 D fun i hi hl => ?_
        rcases h.2.2 with o | ⟨o1, -⟩
        · by_contra ne
          exact (no2 τ hτ (by omega)).2 ⟨hu, h.1, by rw [h.2.1.1]; exact ⟨rfl, le_rfl⟩, o, .inr (.inl ⟨i, D.inner τ hi, hl, ne⟩)⟩
        · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hi) (D.look hl).2.2 (D.lead τ) o1
      have R' : plc r α c (τ + 1) l' = (b', H) ∧ tgt r α c (τ + 1) l' = (b', H) := by
        rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, h.2.1.1, h.2.1.2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (quiet hτ (by omega) h F')
      refine ⟨F', R', ?_⟩
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have q1 : offs b (plc r α c (τ + 1) l).1 = offs b (plc r α c τ l).1 + β * (offs b (tgt r α c τ l).1 - offs b (plc r α c τ l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
        rcases h.2.2 with o | ⟨o1, o2⟩
        · by_cases k : offs b (plc r α c (τ + 1) l).1 ≤ 0
          · exact .inl k
          · have k := not_le.1 k
            refine .inr ⟨k, ?_⟩
            rw [e2]
            by_contra k2
            have k2 := not_lt.1 k2
            nlinarith [mul_nonpos_of_nonneg_of_nonpos b0 k2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) o]
        · refine .inr ⟨?_, by rw [e2]; exact o2⟩
          have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 o1) (neg_lt_zero.2 o2)
          rw [q1]; linarith
      · rw [e1]
        refine h.2.2.imp id fun ⟨o1, o2⟩ => ⟨o1, ?_⟩
        exact (lt_min (by norm_num) o1).trans_le (D.symm.bad_mono hl ⟨calm (by omega) h, view hτ (by omega) h (.inl rfl) hl⟩).1
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l'
  have hv := run v v1 (by omega)
  exact quiet v1 (by omega) hv (run (v + 1) (by omega) (by omega)).1 vl

/-! ## 7. The residual of case B -/

/-- **What is left after a homecoming with all followers at rest**: between `s` and `T` a false start, or `Rising`, or `Crossing`. -/
def Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Crossing r α c b b' l l' H τ)

/-- `SevenLastHomeOutArrived.Left` up to `σ`, and `insideEpochs` more: `Inside` is replaced by `Crossing`. -/
theorem left_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.Left r α c b b' l l' H s σ)
    (hE : r.EpochsBetween (insideEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : Left r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · rcases inside_ends h3 O n8 hB hN hJ (epochs_earlier h2 hE) with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2, x3⟩
    · exact .inl ⟨x, h1.trans x1, x2, x3⟩
    · exact .inr ⟨x, h1.trans x1, x2, x3⟩

/-- The epochs of `rest_or_crossing`. -/
def restEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.restEpochs n κ ρ B J N S + insideEpochs n κ ρ B J N S

/-- **`rest_or_inside` without `Inside`**: any homecoming on `H` with all followers at rest and `l'` outside, any old target of `l`. -/
theorem rest_or_crossing (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H) (out : 0 < offs b' (plc r α c s l').1)
    (hE : r.EpochsBetween (restEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : Left r α c b b' l l' H s T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  exact left_of O n8 hB hN hJ (SevenLastHomeOutArrived.rest_or_inside (O.mono (t := T₁) (epochs_le hE₂)) n8 hB hN hJ hH rest out hE₁) hE₂

/-- **`OutLast` with `Crossing` in place of `Inside`**: an old target of a follower, or an old target of `l` with all followers at rest, and then `Left`; or `Falsely`. -/
structure OutCross (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ Left r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- `OutLast` up to `σ`, and `insideEpochs` more. -/
theorem outCross_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t σ)
    (hE : r.EpochsBetween (insideEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : OutCross r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, left_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **`OutCross` is contained in `OutCalled`.** -/
theorem OutCross.outCalled (h : OutCross r α c b b' l l' X t T) : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  refine ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, ?_⟩, h4⟩) id⟩
  rcases h3 with h3 | h3 <;> exact h3.1

/-- The epochs of `over_or_homeCross`. -/
def lastEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.lastEpochs n κ ρ B J N S + insideEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCross`, or `InLess` as it is. -/
def HomeCross (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCross r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCross` for one of the leaders. -/
theorem over_or_homeCross (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (lastEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCross r α c b b' l l' t T ∨ HomeCross r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold lastEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCross_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCross_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutInside

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
