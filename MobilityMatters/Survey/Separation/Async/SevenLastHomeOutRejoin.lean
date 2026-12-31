module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutReunion

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Rejoin`

Hub task 7922, after 7905 (`SevenLastHomeOutReunion.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task, `Rejoin` with three or more colours, is reduced to a smaller condition on one state, `Ajar`; it is not closed.  Item (2), leaders `Apart` with one of them inside, is closed for a leader that is
`Shut`, for any number of colours; the rest is open, also for two colours.  Item (3), whether a `Dip` occurs: not settled.

The words of `SevenLastHomeOutReunion.lean` are used: *homecoming* (`HomeX`), *home line*, *good view* (`Snd`), *final view* (`SeesFinal`), *service*, `Below`, `Past`, `Mixed`, `Split`, `Dip`, `Apart`, `Free`.  `κ` is the number of colours, and the *lowest row under `Z`* is `floor w Z = Z - κ - 1/2`.

## Results

1. **`shut_ends`**: the leaders are `Apart`, the place of `l'` is not inside, and `l'` is **`Shut`** out.  Then the start is over in time.  Nothing is asked of the other leader, which may be inside with any target, and nothing of the other followers but what `Shut` says.  `Shut` is a condition on one state:
   three followers of the half of `l'` rest exactly on their own rows under one height `Z` (`Seated`), and one of four holds, where `R` is the row of the first of the three, `g`:
   (a) the target of `l'` is not inside and under the lowest row under `Z` (`deep_ends`); (b) it is `Past` the home line for `R` (`past_ends`); (c) it is outside, and the second of the three has another colour than `g`, or some follower is and aims under `R` (`out_ends`);
   (d) it is `Below` the home line for `R`, and some follower is and aims more than `1/4` under its own row under `Z` (`lag_ends`).  Three followers of one colour on one height are `Seated` too (`three_of_level`).
2. **`rejoin_ajar`**: a `Rejoin` is over in time, or it is **`Ajar`**: a `Rejoin` in which neither leader is `Shut`.  The containment in `Rejoin` is the field `Ajar.rejoin`.
3. **`apart_ajar`**: the leaders are `Apart` and `Free`.  Then the start is over in time, or an `Ajar` state comes.
4. **`Ajar.calm`**: what an `Ajar` state looks like if all followers are at rest and the target of `l'` is `Below` its home line.  Either all followers are on `X`, the half of `l'` in one colour of the least rank, and `l'` is on a way straight down that was cut short.
   Or the half of `l'` is all on its rows, and `l'` is on a way straight down that was cut short, or it goes out beside a half of one colour that has no follower on its own row under it.
5. **The residual** (`over_or_homeAjar`, for case B with both leaders home): `HomeAjar` is `HomeReunion` of 7905 (a field, so it is not larger) with 3 added at every state up to `T₁`, and with: no leader that is `Apart` and not inside is `Shut` at a state up to `T₁`.

## Why

* **The three stay** (`look_row`, `Seated.next`), as long as `l'` is not inside.  A follower that moves without a signal to it has read all others exactly on their rows under one height; one of the three gives this height as `Z`.  It takes no colour but that of the leaders for its own by mistake, and their row is `1` or more
  away from its place, while a mistake needs `1/4`.
* **What `l'` reads beside them** (`Seated.seen`).  At most one follower is off its row in a final view, so two of the three give the height `Z`; then `l'` is not under the lowest row, and every follower is within `1/4` of its row.  In a service `l'` is not under `g`.
* **A bad view does not bring `l'` back**: it lowers `l'` or takes it out.  So in each of the four cases `l'` has no good view again and there is no homecoming, and `blind_over` of `SevenLastHomeAlone.lean` ends the start (`blind_frame`).
* **The low follower of (c) and (d) stays low** (`low_next`): a signal lowers it, and if it takes the colour of the leaders for its own it stays within `1/4` of their row.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more
than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns
at `t`).  *Apart* is `A : Apart`, *Free* is `F : Free` at `s`.  *Seated* is `S : Seated`, *Place* is `hp` or `h0`: the place of `l'` is not inside, both at `s` (at `t` in `look_row`, `Seated.next`, `Seated.seen`).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeAjar`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeAjar` for one of the two leaders; `allEpochs`, then `homeAjarEpochs` |
| **`apart_ajar`** | Open, Eight, Low, Apart, Free, `hE` | PROVED: an `Ajar` state; `ajarEpochs` |
| **`rejoin_ajar`** | Open, Low, `h : Rejoin` at `s`, `hE` | PROVED: `Ajar` at `s`; `goneEpochs` |
| **`shut_ends`** | Open, Low, Apart, Place, `h : Shut` (`l'` at `s`), `hE` | PROVED: contradiction; `goneEpochs` |
| `deep_ends` | Open, Low, Apart, Seated, Place, `hz` (target of `l'` as in (a)), `hE` | PROVED: contradiction; `goneEpochs` |
| `past_ends` | Open, Low, Apart, Seated, Place, `hz` (as in (b)), `hE` | PROVED: contradiction; `goneEpochs` |
| `out_ends` | Open, Low, Apart, Seated, Place, `hz` (the target of `l'` is outside), `ne` (two colours, or a follower under `R`, as in (c)), `hE` | PROVED: contradiction; `goneEpochs` |
| `lag_ends` | Open, Low, Apart, Seated, Place, `hz` (`Below`), `hf` (`f` is a follower), `lag` (place and target of `f`, as in (d)), `hE` | PROVED: contradiction; `goneEpochs` |
| `blind_frame` | Open, Low, `hg` (`g` is a follower), for a condition `K` on times and `P` on points: `k0`, `next` (`K` at `s`, and it lasts while `l'` is not inside), `rest` (`g` rests at `y`), `out`, `mix` (`P` is not inside, and convex), `calm`, `dark` (no homecoming, no good view of `l'`), `step` (a bad look keeps `P`), Place, `hz` (`P` for the target), `hE` | PROVED: contradiction; `goneEpochs` |
| **`Ajar.calm`** | `h : Ajar` at `t`, Duo, Eight, `rest` (each follower has its target at the height of its place), `hz : Below` (target of `l'`) | PROVED: the two shapes of 4 |
| `Seated.seen` | Seated, Duo, Apart, Place, `hS : Snd` (good view of `l'`) | PROVED: `l'` is not under `g`, or not under the lowest row with every follower within `1/4` of its row |
| `Seated.next` | Seated, Open, `ht : t ≤ T`, Apart, Place | PROVED: Seated at `t + 1` |
| `look_row` | Open, `ht : t ≤ T`, Apart, Place, `hi`, `ho` (`i` is a follower of the half of `l'`), `hj`, `ji` (`j` is another follower), `ri`, `rj` (both on their rows under `Z`), `hl` (`i` looks) | PROVED: `i` stays at its height |
| `low_next` | Seated, Open, `ht : t ≤ T`, Apart, `hf`, `fg` (`f` is a follower other than `g`), `far` (`F` is `3/4` or more from the row of the leaders), `h` (place and target of `f` under `F`) | PROVED: the same at `t + 1` |
| `three_of_level` | `C : Trio`, `h1`, `h2` (one colour), `hg`, `hk`, `hq` (at rest on `H`) | PROVED: Seated |
| `row_topOf` | `h` (`f` and `g` have one colour) | PROVED: the row of `f` under `topOf w g H` is `H` |
| `Ajar.symm` | `h : Ajar` | PROVED: `Ajar` with the leaders exchanged |
| `Seated`, `topOf`, `Shut`, `Ajar`, `HomeAjar`, `ajarEpochs`, `homeAjarEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  `blind_frame` follows `mixed_ends` (7905) and `dip_of` (7876); the accepted files are not changed.

**Not covered here.**

* **`Ajar`**, what is left of `Rejoin`, with three colours or more in all: nothing is proved from there on; it is not shown that it occurs, nor that it does not come again and again.  Left are a service with a leader whose target is not `Below` its home line (on `X` or above it on the base column, or outside and too high);
  followers with old targets, if no three of a half are `Seated`; and at rest the shapes of `Ajar.calm`: a way straight down of `l'` that is cut short above the lowest row, and a way out beside a half of one colour on its rows.
* **Leaders that are `Apart` with one of them inside**, item (2): closed only by `shut_ends`, `mixed_ends` and `low_ends`, so also for two colours open.
* **Whether a `Dip` occurs at all**, item (3): not settled.  The hand analysis in the hub notes suggests that one can; this is not proved.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`** (another task): taken over as it is.
* **`GoodOld`** and **`Swing`**: taken over; the results here apply at such a state only if their hypotheses hold there.
* **`Meets` with too few followers at rest on `H`**: two colours or more, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour without a `Pair`.
* **`Meets` with the leader `l` inside, or above `H`, or with a target above `H`**, but for what `pair_ends` closes.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is; `rest_over` closes `Arrived` and a false start only for `Apart`, `Free` leaders.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeAjar` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* Whether `Ajar` or `HomeAjar` occurs, and whether they are strictly smaller than `Rejoin` and `HomeReunion` (a run that reaches a `Rejoin` with a leader `Shut`), is not proved.  `HomeAjar`, like `HomeReunion`, speaks of all states up to `T₁`; only `Ajar` is a condition on one state.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutRejoin

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Past past_mix goneEpochs look_out)
open SevenLastHomeOutCalled
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutServed
open SevenLastHomeOutHalf (Free leadRow leadRow_far view_exact rowOf_sub off_one near_final rest_next floor floor_le apart_symm lead_col steepMoves)
open SevenLastHomeOutReunion (Mixed Rejoin HomeReunion rejoinEpochs reunionEpochs apart_rejoin)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j : Fin w.1.n}
  {s t u v T T₁ N J τ : ℕ} {H B X Z F y : ℝ}

/-! ## 1. Three followers of one half at rest on their rows -/

/-- **Three followers `g`, `k`, `q` of the half of the base `b'` rest exactly on their own rows under `Z`.**  Three followers of one colour that rest on one height are such a triple too (`three_of_level`). -/
structure Seated (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Z : ℝ) (g k q : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c g ∧ Fo r α c k ∧ Fo r α c q
  own : Own b' (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 k).1 ∧ Own b' (plc r α c 0 q).1
  ne : g ≠ k ∧ q ≠ g ∧ q ≠ k
  rest : At r α c (rowOf w.1.col Z g) t g ∧ At r α c (rowOf w.1.col Z k) t k ∧ At r α c (rowOf w.1.col Z q) t q

/-- The height under which `H` is the row of the colour of `g`. -/
def topOf (w : SepWorld) (g : Fin w.1.n) (H : ℝ) : ℝ := H + rk (palette w.1.col) (w.1.col g) + 1 / 2

theorem row_topOf (h : w.1.col f = w.1.col g) : rowOf w.1.col (topOf w g H) f = H := by
  unfold rowOf row topOf; rw [h]; ring

/-- Three followers of one colour at rest on `H`. -/
theorem three_of_level (C : Trio r α c b' g k q) (h1 : w.1.col k = w.1.col g) (h2 : w.1.col q = w.1.col g) (hg : At r α c H t g) (hk : At r α c H t k) (hq : At r α c H t q) :
    Seated r α c b' (topOf w g H) g k q t :=
  ⟨C.foll, C.own, C.ne, by rwa [row_topOf rfl], by rwa [row_topOf h1], by rwa [row_topOf h2]⟩

/-- **A follower on its row that looks beside another one on its row**, `l'` not inside, the leaders `Apart`: it stays.  Nothing is asked of `l`. -/
theorem look_row (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) (hi : Fo r α c i) (ho : Own b' (plc r α c 0 i).1)
    (hj : Fo r α c j) (ji : j ≠ i) (ri : (plc r α c t i).2 = rowOf w.1.col Z i) (rj : (plc r α c t j).2 = rowOf w.1.col Z j) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  rcases look_half O ht h0 hi ho hl with h | ⟨a, X, V, β, s, -, -, ez, -, hs0⟩
  · rw [h]
  have e1 := view_exact D A V hj ji
  have e2 := rowOf_sub (w := w) Z X j
  obtain rfl : Z = X := by linarith
  by_cases ha : a = w.1.col l
  · exfalso
    subst ha
    have h1 := V.own.1
    rw [ri] at h1
    have h2 := leadRow_far A hi Z
    unfold leadRow at h2
    linarith
  have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
  have h1 : s = 0 := by
    by_contra h
    obtain ⟨β, p, hp, hc, -⟩ := hs0 h
    exact no β p hp hc
  have h2 : (plc r α c t i).2 - row Z (rk (palette w.1.col) a) = 0 := by
    by_contra h
    obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
    exact no β p hp hc
  rw [ez, h1]
  linear_combination -β * h2

/-- **One event: the three rest on**, as long as `l'` is not inside. -/
theorem Seated.next (S : Seated r α c b' Z g k q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) :
    Seated r α c b' Z g k q (t + 1) := by
  have D := O.duo
  obtain ⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, rg, rk', rq⟩ := S
  exact ⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, rest_next D rg fun hl => look_row O ht A h0 fg og fk gk.symm rg.1 rk'.1 hl,
    rest_next D rk' fun hl => look_row O ht A h0 fk ok fg gk rk'.1 rg.1 hl, rest_next D rq fun hl => look_row O ht A h0 fq oq fg qg.symm rq.1 rg.1 hl⟩

/-- **What a leader at its base column reads beside the three**: a service, and then it is not under the row of `g`; or a final phase under `Z`, and then it is not under the lowest row, and every follower is within `1/4` of its row under `Z`. -/
theorem Seated.seen (S : Seated r α c b' Z g k q t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) (hS : Snd w.1.col (plc r α c t) l') :
    rowOf w.1.col Z g ≤ (plc r α c t l').2 ∨ (floor w Z ≤ (plc r α c t l').2 ∧ ∀ f, Fo r α c f → |(plc r α c t f).2 - rowOf w.1.col Z f| ≤ 1 / 4) := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hL := D.lead' t
  have fg := S.foll.1
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  · left
    have top := (SevenLastHomeOutRest.serve_top tm hL hI hL home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hL hI
    have hrow := rowOf_le w.1.col Y g
    have hg := S.rest.1.1
    rcases (Sv.foll g (D.inner t fg).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  · right
    obtain rfl : Z = Y := by
      by_cases h : (plc r α c t g).2 = rowOf w.1.col Y g
      · have := rowOf_sub (w := w) Z Y g
        rw [S.rest.1.1] at h; linarith
      by_cases h' : (plc r α c t k).2 = rowOf w.1.col Y k
      · have := rowOf_sub (w := w) Z Y k
        rw [S.rest.2.1.1] at h'; linarith
      exact absurd (off_one D A tm hL hF fg h S.foll.2.1 h') S.ne.1
    refine ⟨?_, fun f hf => near_final D hL hF hf⟩
    have low : ∀ c ∈ palette w.1.col, floor w Z ≤ row Z (rk (palette w.1.col) c) ∧ row Z (rk (palette w.1.col) c) ≤ Z := fun c _ => by
      have h : (rk (palette w.1.col) c : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      exact ⟨by unfold floor row; linarith, Service.row_card_le _ _⟩
    have pl := SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hL) hF hL home'
    simp only [↓reduceIte] at pl
    obtain ⟨m1, m2⟩ := low a ha
    rcases pl with ⟨h, -⟩ | h | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · rw [h]; exact m1
    · rw [h]; exact m1.trans m2
    · exact m1.trans h
    · exact h

/-! ## 2. A follower that stays low -/

/-- **One event: a follower whose place and target are below `F` stays below `F`**, if `F` is `3/4` or more away from the row of the leaders.  Only a follower that takes the colour of the leaders for its own goes up, and it stays by their row. -/
theorem low_next (S : Seated r α c b' Z g k q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hf : Fo r α c f) (fg : f ≠ g) (far : 3 / 4 ≤ |F - leadRow w l Z|)
    (h : (plc r α c t f).2 < F ∧ (tgt r α c t f).2 < F) : (plc r α c (t + 1) f).2 < F ∧ (tgt r α c (t + 1) f).2 < F := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := h
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e1, e2]; exact ⟨SevenLastBadInside.mix_lt b0 b1 h1 h2, h2⟩
  rw [e1]
  refine ⟨h1, ?_⟩
  have hf' := D.inner t hf
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hf' hT (D.lead t) z]; exact h1
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hf' hT (D.lead' t) z']; exact h1
  have tm := SevenLastMono.team_in D z z'
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne (offs_inj D.b0' ((le_antisymm z' h1).trans (offs_base D.b0').symm))
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hf'.foll hT with h | home | ⟨β, p, -, -, Ξ, k, -, -, -, -, -, -, low⟩
  · rw [h]; exact h1
  swap
  · exact low.trans_lt h1
  rcases SevenLastFalls.look_read tm D.even hf'.foll hT home with h | ⟨a, Y, V, γ, σ, g0, g1, ez, hs, hs0⟩
  · rw [h]; exact h1
  have e1 := view_exact D A V S.foll.1 fg.symm
  have e2 := rowOf_sub (w := w) Z Y g
  rw [S.rest.1.1] at e1
  obtain rfl : Z = Y := by linarith
  by_cases ha : a = w.1.col l
  · subst ha
    have o := V.own.1
    unfold leadRow at far
    generalize row Z (rk (palette w.1.col) (w.1.col l)) = R at o ez far
    obtain ⟨a1, a2⟩ := abs_le.1 o
    obtain ⟨a3, a4⟩ := abs_le.1 hs
    have := (SevenLastHomeFew.hull a1 a2 a3 a4 g0 g1).2
    rcases le_abs.1 far with k | k
    · rw [ez]; linarith
    · linarith
  · have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
    have k1 : σ = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := hs0 h
      exact no β p hp hc
    have k2 : (plc r α c t f).2 - row Z (rk (palette w.1.col) a) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
      exact no β p hp hc
    have : (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := by rw [ez, k1]; linear_combination -γ * k2
    rw [this]; exact h1

/-! ## 3. A leader that stays blind ends the start -/

/-- **The frame of all cases**: `K` says how the followers are, `P` where `l'` is; `K` lasts while `l'` is not inside; from a place in `P` the leader `l'` has no good view, there is no homecoming, and its next target is in `P` again.  Nothing is asked of `l`. -/
theorem blind_frame (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (K : ℕ → Prop) (P : ℝ × ℝ → Prop) (k0 : K s)
    (next : ∀ t ≤ T, K t → 0 ≤ offs b' (plc r α c t l').1 → K (t + 1)) (rest : ∀ t, K t → At r α c y t g) (out : ∀ z, P z → 0 ≤ offs b' z.1)
    (mix : ∀ p z β, P p → P z → 0 ≤ β → β ≤ 1 → P (partWay p z β)) (calm : ∀ t, K t → P (plc r α c t l') → ¬ ∃ H, HomeX (plc r α c t) H)
    (dark : ∀ t, K t → P (plc r α c t l') → ¬ Snd w.1.col (plc r α c t) l')
    (step : ∀ t ≤ T, K t → r.Looks t l' → P (plc r α c t l') → (¬ ∃ H, HomeX (plc r α c t) H) → ¬ Snd w.1.col (plc r α c t) l' → P (tgt r α c (t + 1) l'))
    (hp : 0 ≤ offs b' (plc r α c s l').1) (hz : P (tgt r α c s l')) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → K τ ∧ 0 ≤ offs b' (plc r α c τ l').1 ∧ P (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨k0, hp, hz⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      refine ⟨next τ (by omega) i1 i2, ?_⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e2, e1]
        refine ⟨?_, i3⟩
        have o := out _ i3
        show 0 ≤ offs b' ((plc r α c τ l').1 + β * ((tgt r α c τ l').1 - (plc r α c τ l').1))
        rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 o, mul_nonneg (sub_nonneg.2 b1) i2]
      · rw [e0] at i3
        rw [e1]
        exact ⟨i2, step τ (by omega) i1 hl i3 (calm τ i1 i3) (dark τ i1 i3)⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → P (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact mix _ _ _ (ih (by omega)) (run τ (by omega) (by omega)).2.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := y) (v := v) O hB hN hJ hg (fun τ a1 a2 => calm τ (run τ (by omega) a2).1 (low τ a1 a2))
    (fun τ a1 a2 _ => dark τ (run τ (by omega) a2).1 (low τ a1 a2)) (fun τ a1 a2 => rest τ (run τ (by omega) a2).1) (epochs_earlier (by omega) hE)

/-- **A target under the lowest row**: over in time. -/
theorem deep_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Seated r α c b' Z g k q s) (hp : 0 ≤ offs b' (plc r α c s l').1)
    (hz : 0 ≤ offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 < floor w Z) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have fl := floor_le Z g
  refine blind_frame (g := g) (y := rowOf w.1.col Z g) O hB hN hJ S.foll.1 (Seated r α c b' Z g k q) (fun z => 0 ≤ offs b' z.1 ∧ z.2 < floor w Z) S (fun t ht K h => K.next O ht A h)
    (fun t K => K.rest.1) (fun z h => h.1) (fun p z β h1 h2 b0 b1 => ⟨?_, SevenLastBadInside.mix_lt b0 b1 h1.2 h2.2⟩) (fun t K h => ?_) (fun t K h hS => ?_) (fun t _ _ hl h hH hS => ?_) hp hz hE
  · show 0 ≤ offs b' (p.1 + β * (z.1 - p.1))
    rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 h2.1, mul_nonneg (sub_nonneg.2 b1) h1.1]
  · rintro ⟨H, hH⟩
    have h1 := hH.1 g (D.inner t K.foll.1)
    have h2 := (hH.2.1 b' l' (D.lead' t)).2
    rw [K.rest.1.1] at h1
    linarith [h.1, h.2]
  · rcases K.seen D A h.1 hS with h1 | h1
    · linarith [h.2]
    · linarith [h.2, h1.1]
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
    exact ⟨(le_min (by norm_num) h.1).trans m1, m2.trans_lt h.2⟩

/-- **A target `Past` the home line for the row of `g`**: over in time. -/
theorem past_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Seated r α c b' Z g k q s) (hp : 0 ≤ offs b' (plc r α c s l').1)
    (hz : Past b' (rowOf w.1.col Z g) (tgt r α c s l')) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  refine blind_frame (g := g) (y := rowOf w.1.col Z g) O hB hN hJ S.foll.1 (Seated r α c b' Z g k q) (Past b' (rowOf w.1.col Z g)) S (fun t ht K h => K.next O ht A h)
    (fun t K => K.rest.1) (fun z h => h.1.le) (fun p z β h1 h2 b0 b1 => (past_mix D.b0' h1.edge h2 b0 b1).2 h1) (fun t K h => h.no_home D K.foll.1 K.rest.1.1)
    (fun t K h hS => absurd h.1 (not_lt.2 (in_of_snd D hS).2)) (fun t ht K hl h hH hS => ?_) hp hz hE
  rcases look_out O ht hl hH hS K.foll.1 K.rest.1.1 h.1.le h.edge.2 with k | ⟨-, -, k⟩
  · exact k
  · rw [k h.1]; exact h

/-- **A target outside, and a follower of another height than `g`**: over in time.  The other follower is `k`, with another colour. -/
theorem out_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Seated r α c b' Z g k q s) (hp : 0 ≤ offs b' (plc r α c s l').1)
    (hz : 0 < offs b' (tgt r α c s l').1) (ne : w.1.col g ≠ w.1.col k ∨ ∃ f, Fo r α c f ∧ (plc r α c s f).2 < rowOf w.1.col Z g ∧ (tgt r α c s f).2 < rowOf w.1.col Z g)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have pos : ∀ p z : ℝ × ℝ, ∀ β, 0 < offs b' p.1 → 0 < offs b' z.1 → 0 ≤ β → β ≤ 1 → 0 < offs b' (partWay p z β).1 := fun p z β h1 h2 b0 b1 => by
    show 0 < offs b' (p.1 + β * (z.1 - p.1))
    rw [offs_mix D.b0']; exact SevenLastHomeOutReunion.pos_mix b0 b1 h1 h2
  have stp : ∀ t ≤ T, r.Looks t l' → 0 < offs b' (plc r α c t l').1 → (¬ ∃ H, HomeX (plc r α c t) H) → ¬ Snd w.1.col (plc r α c t) l' → 0 < offs b' (tgt r α c (t + 1) l').1 :=
    fun t _ hl h hH hS => (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨hH, hS⟩).1
  have drk : ∀ t, 0 < offs b' (plc r α c t l').1 → ¬ Snd w.1.col (plc r α c t) l' := fun t h hS => absurd h (not_lt.2 (in_of_snd D hS).2)
  rcases ne with ne | ⟨f, hf, h1, h2⟩
  · refine blind_frame (g := g) (y := rowOf w.1.col Z g) O hB hN hJ S.foll.1 (Seated r α c b' Z g k q) (fun z => 0 < offs b' z.1) S (fun t ht K h => K.next O ht A h)
      (fun t K => K.rest.1) (fun z h => h.le) pos (fun t K h => ?_) (fun t K h => drk t h) (fun t ht K hl h hH hS => stp t ht hl h hH hS) hp hz hE
    rintro ⟨H, hH⟩
    have h1 := hH.1 g (D.inner t K.foll.1)
    have h2 := hH.1 k (D.inner t K.foll.2.1)
    rw [K.rest.1.1] at h1
    rw [K.rest.2.1.1] at h2
    refine ne (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_)
    unfold rowOf row at h1 h2
    exact_mod_cast (by linarith : (rk (palette w.1.col) (w.1.col g) : ℝ) = rk (palette w.1.col) (w.1.col k))
  · have fg : f ≠ g := fun h => by rw [h, S.rest.1.1] at h1; exact lt_irrefl _ h1
    refine blind_frame (g := g) (y := rowOf w.1.col Z g) O hB hN hJ S.foll.1
      (fun t => Seated r α c b' Z g k q t ∧ (plc r α c t f).2 < rowOf w.1.col Z g ∧ (tgt r α c t f).2 < rowOf w.1.col Z g) (fun z => 0 < offs b' z.1) ⟨S, h1, h2⟩
      (fun t ht K h => ⟨K.1.next O ht A h, low_next K.1 O ht A hf fg (by linarith [leadRow_far A S.foll.1 Z]) K.2⟩)
      (fun t K => K.1.rest.1) (fun z h => h.le) pos (fun t K h => ?_) (fun t K h => drk t h) (fun t ht K hl h hH hS => stp t ht hl h hH hS) hp hz hE
    rintro ⟨H, hH⟩
    have h3 := hH.1 g (D.inner t K.1.foll.1)
    have h4 := hH.1 f (D.inner t hf)
    rw [K.1.rest.1.1] at h3
    linarith [K.2.1]

/-- **A target `Below` the home line for the row of `g`, and a follower more than `1/4` under its own row under `Z`**, place and target: over in time. -/
theorem lag_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Seated r α c b' Z g k q s) (hp : 0 ≤ offs b' (plc r α c s l').1)
    (hz : Below b' (rowOf w.1.col Z g) (tgt r α c s l')) (hf : Fo r α c f) (lag : (plc r α c s f).2 < rowOf w.1.col Z f - 1 / 4 ∧ (tgt r α c s f).2 < rowOf w.1.col Z f - 1 / 4)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have fg : f ≠ g := fun h => by have := lag.1; rw [h, S.rest.1.1] at this; linarith
  have far : 3 / 4 ≤ |rowOf w.1.col Z f - 1 / 4 - leadRow w l Z| := by
    rcases le_abs.1 (leadRow_far A hf Z) with h | h
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith))
  refine blind_frame (g := g) (y := rowOf w.1.col Z g) O hB hN hJ S.foll.1
    (fun t => Seated r α c b' Z g k q t ∧ (plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 ∧ (tgt r α c t f).2 < rowOf w.1.col Z f - 1 / 4) (Below b' (rowOf w.1.col Z g)) ⟨S, lag⟩
    (fun t ht K h => ⟨K.1.next O ht A h, low_next K.1 O ht A hf fg far K.2⟩) (fun t K => K.1.rest.1) (fun z h => h.1) (fun p z β h1 h2 b0 b1 => h1.mix D.b0' h2 b0 b1)
    (fun t K h => h.no_home D K.1.foll.1 K.1.rest.1.1) (fun t K h hS => ?_) (fun t ht K hl h hH hS => ?_) hp hz hE
  · rcases K.1.seen D A h.1 hS with h1 | ⟨-, h1⟩
    · linarith [h.lt (le_antisymm (in_of_snd D hS).2 h.1)]
    · linarith [(abs_le.1 (h1 f hf)).1, K.2.1]
  · rcases look_out O ht hl hH hS K.1.foll.1 K.1.rest.1.1 h.1 h.beneath.2 with k | ⟨k1, k2, k3⟩
    · exact .of_past k
    · rcases h.1.eq_or_lt with z | z
      · have := h.lt z.symm
        refine ⟨by rw [k1]; exact h.1, .inl ?_⟩
        rw [k1, ← z, min_eq_right (by norm_num)]; linarith
      · rw [k3 z]; exact h

/-! ## 4. The states taken out, a condition on one state -/

/-- **The leader `l'` is shut out**: three followers of its half rest on their rows under one height `Z`, and its target, not inside, is under the lowest row under `Z`; or `Past` the home line for the row of `g`; or outside, while `k` has another colour than `g`
or some follower is and aims under the row of `g`; or `Below` this home line, while some follower is and aims more than `1/4` under its own row under `Z`. -/
def Shut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ Z g k q, Seated r α c b' Z g k q t ∧
    ((0 ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 < floor w Z) ∨ Past b' (rowOf w.1.col Z g) (tgt r α c t l') ∨
    (0 < offs b' (tgt r α c t l').1 ∧ (w.1.col g ≠ w.1.col k ∨ ∃ f, Fo r α c f ∧ (plc r α c t f).2 < rowOf w.1.col Z g ∧ (tgt r α c t f).2 < rowOf w.1.col Z g)) ∨
    (Below b' (rowOf w.1.col Z g) (tgt r α c t l') ∧ ∃ f, Fo r α c f ∧ (plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 ∧ (tgt r α c t f).2 < rowOf w.1.col Z f - 1 / 4))

/-- **Leaders `Apart`, `l'` not inside and `Shut`: over in time.**  The other leader may be anywhere, also inside, with any target; nothing is asked of the other followers. -/
theorem shut_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hp : 0 ≤ offs b' (plc r α c s l').1) (h : Shut r α c b' l' s)
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  obtain ⟨Z, g, k, q, S, h | h | ⟨h, h'⟩ | ⟨h, f, hf, h'⟩⟩ := h
  · exact deep_ends O hB hN hJ A S hp h hE
  · exact past_ends O hB hN hJ A S hp h hE
  · exact out_ends O hB hN hJ A S hp h h' hE
  · exact lag_ends O hB hN hJ A S hp h hf h' hE

/-- **What is left of `Rejoin`**, a condition on one state: a `Rejoin` in which neither leader is `Shut`. -/
structure Ajar (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  rejoin : Rejoin r α c b b' l l' X t
  shut : ¬ Shut r α c b l t
  shut' : ¬ Shut r α c b' l' t

theorem Ajar.symm (h : Ajar r α c b b' l l' X t) : Ajar r α c b' b l' l X t := ⟨h.rejoin.symm, h.shut', h.shut⟩

/-- **`Rejoin`: over in time, or `Ajar`.** -/
theorem rejoin_ajar (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rejoin r α c b b' l l' X s) (hE : r.EpochsBetween (goneEpochs J N) s T) : Ajar r α c b b' l l' X s :=
  ⟨h, fun S => shut_ends O.symm hB.symm hN hJ (apart_symm h.apart) h.free.1.1 S hE, fun S => shut_ends O hB hN hJ h.apart h.free.2.1 S hE⟩

/-- The epochs of `apart_ajar`. -/
def ajarEpochs (J N S : ℕ) : ℕ := rejoinEpochs J N S + goneEpochs J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or an `Ajar` state. -/
theorem apart_ajar (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (ajarEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ X t, s ≤ t ∧ t ≤ T ∧ Ajar r α c b b' l l' X t := by
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, t, h1, h2, h⟩ := apart_rejoin (O.mono hT) n8 hB hN hJ A F E₁
  exact ⟨X, t, h1, h2.trans hT, rejoin_ajar O hB hN hJ h (epochs_earlier h2 E₂)⟩

/-! ## 5. What an `Ajar` state at rest looks like -/

/-- **An `Ajar` state with all followers at rest and the target of `l'` `Below` its home line.**  With `κ` colours, one of two:
(1) all followers are on `X`; those of the half of `l'` have one colour, of the least rank `k` of all followers; `l'` is on a way straight down that ends at `X + k - κ` or higher.
(2) all followers of the half of `l'` are on their rows; and `l'` is on a way straight down that ends at the lowest row or higher, or on its way out, and then this half has one colour, and no follower on its own row is lower than this half. -/
theorem Ajar.calm (h : Ajar r α c b b' l l' X t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (rest : ∀ f, Fo r α c f → (tgt r α c t f).2 = (plc r α c t f).2) (hz : Below b' X (tgt r α c t l')) :
    ∃ g, (Fo r α c g ∧ Own b' (plc r α c 0 g).1) ∧
      (((∀ f, Fo r α c f → (plc r α c t f).2 = X ∧ rk (palette w.1.col) (w.1.col g) ≤ rk (palette w.1.col) (w.1.col f)) ∧
          (∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → w.1.col f = w.1.col g) ∧
          (tgt r α c t l').1 = b' ∧ X + rk (palette w.1.col) (w.1.col g) - (palette w.1.col).card ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 < X) ∨
        ((∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c t f).2 = rowOf w.1.col X f) ∧
          (((tgt r α c t l').1 = b' ∧ floor w X ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 < X) ∨
            (0 < offs b' (tgt r α c t l').1 ∧ (∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → w.1.col f = w.1.col g) ∧
              ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f → rk (palette w.1.col) (w.1.col f) ≤ rk (palette w.1.col) (w.1.col g))))) := by
  obtain ⟨nM, nS⟩ := h.rejoin.half' hz
  have rows := h.rejoin.rows
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, kind⟩ := id C
  have at' : ∀ {f y}, Fo r α c f → (plc r α c t f).2 = y → At r α c y t f := fun hf hy => ⟨hy, (rest _ hf).trans hy⟩
  have base : ¬ 0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').1 = b' ∧ (tgt r α c t l').2 < X := fun h0 => by
    have o := le_antisymm (not_lt.1 h0) hz.1
    exact ⟨offs_inj D.b0' (o.trans (offs_base D.b0').symm), hz.lt o⟩
  refine ⟨g, ⟨fg, og⟩, ?_⟩
  by_cases gX : (plc r α c t g).2 = X
  · -- the half of `l'` is on `X`, in one colour
    left
    have onX : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c t f).2 = X := fun f hf of =>
      (rows f hf).resolve_right fun hr => nM ⟨g, f, ⟨fg, og, at' fg gX⟩, hf, of, at' hf hr⟩
    have hold : ∀ {g k q}, Trio r α c b' g k q → w.1.col q = w.1.col g := fun {g k q} C => by
      by_contra hc
      have a1 := at' C.foll.1 (onX g C.foll.1 C.own.1)
      have a2 := at' C.foll.2.1 (onX k C.foll.2.1 C.own.2.1)
      have a3 := at' C.foll.2.2 (onX q C.foll.2.2 C.own.2.2)
      exact nS ⟨g, k, q, C, ⟨a1, a2.by, a3.by, fun _ => a2⟩, hc⟩
    have cq := hold C
    have ck := (kind.resolve_left fun h => h.1 cq).1.1
    have hue : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → w.1.col f = w.1.col g := fun f hf of => by
      by_contra hc
      have fg' : f ≠ g := fun h => hc (by rw [h])
      have fk' : f ≠ k := fun h => hc (by rw [h, ck])
      exact hc (hold ⟨⟨fg, fk, hf⟩, ⟨og, ok, of⟩, ⟨gk, fg', fk'⟩, .inl ⟨hc, fun h => hc (h.trans ck)⟩⟩)
    have S := three_of_level C ck cq (at' fg gX) (at' fk (onX k fk ok)) (at' fq (onX q fq oq))
    have e1 : rowOf w.1.col (topOf w g X) g = X := row_topOf rfl
    have n0 : ¬ 0 < offs b' (tgt r α c t l').1 := fun h0 => h.shut' ⟨_, g, k, q, S, .inr (.inl (by rw [e1]; exact ⟨h0, hz.2⟩))⟩
    obtain ⟨t1, t2⟩ := base n0
    have nl : ∀ f, Fo r α c f → ¬ (plc r α c t f).2 < rowOf w.1.col (topOf w g X) f - 1 / 4 := fun f hf hl =>
      h.shut' ⟨_, g, k, q, S, .inr (.inr (.inr ⟨by rw [e1]; exact hz, f, hf, hl, by rw [rest f hf]; exact hl⟩))⟩
    have kg : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    refine ⟨fun f hf => ?_, hue, t1, ?_, t2⟩
    · have h1 := not_lt.1 (nl f hf)
      unfold rowOf row topOf at h1
      have fX : (plc r α c t f).2 = X := (rows f hf).resolve_right fun hr => by
        unfold rowOf row at hr; linarith
      refine ⟨fX, ?_⟩
      have : (rk (palette w.1.col) (w.1.col g) : ℝ) < (rk (palette w.1.col) (w.1.col f) + 1 : ℕ) := by push_cast; linarith
      have := Nat.cast_lt.1 this
      omega
    · by_contra hc
      refine h.shut' ⟨_, g, k, q, S, .inl ⟨hz.1, ?_⟩⟩
      unfold floor row topOf
      linarith [not_le.1 hc]
  · -- the half of `l'` is on its rows
    right
    have gr := (rows g fg).resolve_left gX
    have onR : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → (plc r α c t f).2 = rowOf w.1.col X f := fun f hf of =>
      (rows f hf).resolve_left fun hx => nM ⟨f, g, ⟨hf, of, at' hf hx⟩, fg, og, at' fg gr⟩
    have mk : ∀ {g k q}, (Fo r α c g ∧ Fo r α c k ∧ Fo r α c q) → (Own b' (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 k).1 ∧ Own b' (plc r α c 0 q).1) → (g ≠ k ∧ q ≠ g ∧ q ≠ k) →
        Seated r α c b' X g k q t := fun F O ne =>
      ⟨F, O, ne, at' F.1 (onR _ F.1 O.1), at' F.2.1 (onR _ F.2.1 O.2.1), at' F.2.2 (onR _ F.2.2 O.2.2)⟩
    have S := mk C.foll C.own C.ne
    refine ⟨onR, ?_⟩
    by_cases h0 : 0 < offs b' (tgt r α c t l').1
    · refine .inr ⟨h0, fun f hf of => ?_, fun f hf hr => ?_⟩
      · by_contra hc
        have gf : g ≠ f := fun h => hc (by rw [h])
        have three : ∃ i, (Fo r α c i ∧ Own b' (plc r α c 0 i).1) ∧ i ≠ g ∧ i ≠ f := by
          by_cases kf : k = f
          · exact ⟨q, ⟨fq, oq⟩, qg, fun h => qk (h.trans kf.symm)⟩
          · exact ⟨k, ⟨fk, ok⟩, gk.symm, kf⟩
        obtain ⟨i, ⟨fi, oi⟩, i1, i2⟩ := three
        exact h.shut' ⟨X, g, f, i, mk ⟨fg, hf, fi⟩ ⟨og, of, oi⟩ ⟨gf, i1, i2⟩, .inr (.inr (.inl ⟨h0, .inl fun h => hc h.symm⟩))⟩
      · by_contra hc
        have lt : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col f) := by exact_mod_cast not_le.1 hc
        have low : (plc r α c t f).2 < rowOf w.1.col X g := by rw [hr]; unfold rowOf row; linarith
        exact h.shut' ⟨X, g, k, q, S, .inr (.inr (.inl ⟨h0, .inr ⟨f, hf, low, by rw [rest f hf]; exact low⟩⟩))⟩
    · obtain ⟨t1, t2⟩ := base h0
      refine .inl ⟨t1, ?_, t2⟩
      by_contra hc
      exact h.shut' ⟨X, g, k, q, S, .inl ⟨hz.1, not_le.1 hc⟩⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`HomeReunion`, and from every state up to `T₁` with the leaders `Apart` and neither inside there comes an `Ajar` state.** -/
structure HomeAjar (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  reunion : HomeReunion r α c b b' l l' t T₁ T
  ajar : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Ajar r α c b b' l l' X v
  shut : ∀ s ≤ T₁, Apart r α c l l' → (0 ≤ offs b (plc r α c s l).1 → ¬ Shut r α c b l s) ∧ (0 ≤ offs b' (plc r α c s l').1 → ¬ Shut r α c b' l' s)

/-- The epochs of `over_or_homeAjar` after `T₁`. -/
def homeAjarEpochs (J N S m : ℕ) : ℕ := reunionEpochs J N S m + ajarEpochs J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeAjar` for one of the leaders. -/
theorem over_or_homeAjar (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeAjarEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeAjar r α c b b' l l' t T₁ T ∨ HomeAjar r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  have E' := epochs_fewer E (Nat.le_add_left _ _)
  have R : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Ajar r α c b b' l l' X v := fun s hs A F => apart_ajar O n8 hB hN hJ A F (epochs_earlier hs E)
  have S : ∀ s ≤ T₁, Apart r α c l l' → (0 ≤ offs b (plc r α c s l).1 → ¬ Shut r α c b l s) ∧ (0 ≤ offs b' (plc r α c s l').1 → ¬ Shut r α c b' l' s) := fun s hs A =>
    ⟨fun p h => shut_ends O.symm hB.symm hN hJ (apart_symm A) p h (epochs_earlier hs E'), fun p h => shut_ends O hB hN hJ A p h (epochs_earlier hs E')⟩
  rcases SevenLastHomeOutReunion.over_or_homeReunion D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, R, S⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => (R s hs (apart_symm A) F.symm).imp fun X ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.symm⟩, fun s hs A => (S s hs (apart_symm A)).symm⟩)

end time

end SevenLastHomeOutRejoin

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
