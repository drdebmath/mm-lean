module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeets
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfway

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: a service while old targets are pending

Hub task 7876, after 7862 (`SevenLastHomeOutMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: `ServedOld`, item (1) of the task, is reduced to two smaller residuals, `GoodOld` and `Swing`; of item (3), the leader that goes
down beside a half of one colour is reduced to `Dip`; item (2), `HalfServed`, is not reduced.

The words of `SevenLastHomeOutMeets.lean` are used: a **homecoming** (`HomeX`) on `H` has all followers on `H` and each leader on its *home line*, not both at their *ends* `(b, H)`, `(b', H)`.  *Beneath* the home line: not inside and not above it; *Below*:
`Beneath`, and strictly under the line or more than `2/5` outside.  *Past*: `Below` and outside.  An *old target* is one from a look before the present state.  A *good view* (`Snd`) is a view of a service or of a final phase.  `Firm` says that the followers at rest
on `H` show two colours to every robot; `Split` that a half holds `H` with two colours; `HalfHolds` that a half holds `H`, with any colours.

## Results

1. **`firm_looks`**, item (1): both leaders are `Beneath` their home lines, place and target, and `Firm` holds.  Then the start is over in time, or one of two states comes:
   * **`GoodOld`**: a leader looks and reads a service on `H`, both leaders are exactly at their ends, every follower is on `H` or on its own row under `H`, and *some robot has a target that is not its place*;
   * **`Swing`**: a homecoming on `H` at which every target of a follower is within `1/4` of `H`, and some target is not on `H`; each leader goes in along its home line, or it is at its end with its target `Below`.
   So the homecoming case of `ServedOld` is closed but for `Swing`, and so is the service without old targets.  `Firm` still holds at the end.  Both states are contained in `ServedOld` (`GoodOld.servedOld`, `Swing.servedOld`).
2. **`dip_of`**, a part of item (3): a leader is `Beneath` its home line with its target `Below`, and its half holds `H`, also with one colour.  Then the start is over in time, or **`Dip`**: this leader looks from its base column strictly below `H`, and every
   follower is within `1/4` of its row under one fixed height, the one for which `H` is the row of the follower that rests there.  Nothing is asked of the other leader nor of the other followers.  (`low_ends` of 7862 asks for two colours, and has no `Dip`.)
3. **`sunk_of`**: if besides the heights are `Level` (all followers of the half of `l` within `1/4` of `H`, no follower above `H + 1/4`, no leader above `H`, the target of `l` below `H`, a leader outside has its target outside), the start is over in time, or the
   leaders are `Apart`: they share a colour that no follower has.  This is `SevenLastHomeOutHalfway.Kept.ends` (7864).
4. **The residual** (`meetsServed_of`, and `over_or_homeServed` for case B with both leaders home): `MeetsServed` is `MeetsLeft` with 1, 2 and 3 added.  Each new residual is contained in the old one.

## Why

* **Homecomings are passed** (`keeps_looks`).  At a homecoming a follower that looks stays, and a leader that looks goes in along its home line, so both leaders stay `Beneath`.  So the run goes on until a leader has a good view.  If this never happens, then after one
  epoch every follower that always sees two colours by `H` rests.  Without a later homecoming `SevenLastHomeAlone.blind_over` ends the start.  At a later homecoming with all followers at rest, `SevenLastHomeOutCalled.meet` gives a false start, which is a good view; what is
  left is a target of a follower off `H`: `Swing`.
* **A good view with no old target** is over at once (`rest_over`): with two colours by one height it is a view of a service, and the places fit it.
* **`Dip`** (`dip_at`): a service has each leader on its base column exactly at its height, which is not under a follower; so a leader below `H` reads a final phase.  There only the closest follower to a base may be off its row; the middle one of three followers of one
  colour is closest to no base, so it is exactly on its row, and this fixes the height.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader
is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base
columns at `t`).  *Under both* is `p`, `z`, `p'`, `z'` (places and targets of both leaders are `Beneath` at `s`).  *Anchor* is `hg`, `gH` (a follower on `H`).  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeServed`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeServed` for one of the two leaders; `allEpochs` |
| `outServed_of`; `follServed_of` | Open, Eight, Low, `h : OutMeets`, or `h : FollMeets`, up to `T₁`, `hE` from `T₁` on | PROVED: `OutServed`; `FollServed`; `servedEpochs` |
| **`meetsServed_of`** | Open, Eight, Low, `hH : HomeX` at `s`, `h : Meets`, `hE` from `τ` on | PROVED: `MeetsServed`; `servedEpochs` |
| `endServed_of` | Open, Eight, Low, `h : EndLeft` at `τ`, `hE` | PROVED: `EndServed`; `passEpochs + (goneEpochs + keptEpochs)` |
| `HomeServed.homeMeets`; `OutServed.outMeets`; `FollServed.follMeets`; `MeetsServed.meetsLeft` | `h`, the smaller residual | PROVED: the residual of 7862 |
| **`firm_looks`** | Open, Eight, Low, `F : Firm` at `s`, Under both, `hE` | PROVED: `GoodOld` or `Swing`; `passEpochs` |
| `keeps_looks` | Open, Eight, Low, `K0` (`K` holds at `s`), `next` (`K` is kept while no leader is inside), `firm`, `hg`, `rest`, `mark`, `who` (what `K` gives: `Firm`; `g` rests on `H`; a `Mark`; each follower is by `H` or sees a `Mark`), Under both, `hE` | PROVED: `GoodOld` or `Swing`; `passEpochs` |
| `GoodOld.servedOld`; `Swing.servedOld` | `h : GoodOld`; Duo, `h : Swing` | PROVED: `ServedOld` |
| **`dip_of`** | Open, Low, `S : HalfHolds` for the half of `l'`, `hp : Beneath` (place of `l'`), `hz : Below` (its target), `hE` | PROVED: `Dip`; `goneEpochs` |
| **`sunk_of`** | Open, Eight, Low, `hE` | PROVED: `Sunk`; `goneEpochs + keptEpochs` |
| `dip_at` | Duo, `C : Trio`, `h : Holds` at `t`, `eq` (`q` has the colour of `g`), `hp : Below` (place of `l'`), `hl : Looks`, `hS : Snd` | PROVED: `Dip` at `t` |
| `rest_over` | Open, `ht : t ≤ T`, `M : Mark`, `hp : Leads`, `hS : Snd`, `h` (all targets are the places) | PROVED: contradiction |
| `beneath_step` | Open, `ht : t ≤ T`, `hp`, `hz` (place and target of `l'` are `Beneath`), `hS` (no good view of `l'` at `t`), Anchor | PROVED: both are `Beneath` at `t + 1` |
| `lead_kind` | Open, `ht : t ≤ T`, `hH : HomeX` at `t`, `hz : Beneath` (target of `l'`) | PROVED: the three kinds of a leader |
| `Dip`, `Level`, `Sunk`, `Under2`, `GoodOld`, `Swing`, `EndServed`, `MeetsServed`, `FollServed`, `OutServed`, `HomeServed`, `passEpochs`, `servedEpochs`, `allEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  The proofs of `keeps_looks`, `firm_looks` and `dip_of` follow those of `keeps_serves`, `firm_serves` and `low_ends`, whose conclusions do not carry what is needed here; the accepted
file is not changed.

**Not covered here.**

* **`GoodOld`**: a service on `H` begins while a follower or a leader has an old target.  Closed is only the case that a leader has its target `Below` beside a half of its own that holds `H` with two colours, or with one colour in a `Level` state whose leaders are not `Apart`; with one
  colour otherwise a `Dip` is reached.
* **`Swing`**: a homecoming with a target of a follower off `H`, at most `1/4` away.  (With one such follower that is `Lone`, both leaders `Homeward`, and both on their base columns at some time, `SevenLastHomeOutBack.lone_ends` applies; this is not used here.)
* **`Dip`**: nothing is proved from there on; it is not shown that it occurs.  Leaders that are `Apart` in a `Level` state.
* **`HalfServed`**, item (2), with `l` anywhere: taken over as it is.
* **`Meets` with too few followers at rest on `H`**, item (3), both leaders at rest at their ends or not:
  * two colours or more among the followers, and neither `Split` for the half of `l'` nor `Firm` holds.  This includes halves that hold `H` with one colour each, the same one, and the case that only one or two followers rest on `H`;
  * one colour, and there is no `Pair`.
* **`Meets` with the other leader `l` inside, with its place or its target, or above `H` on its base column, or with a target above `H`**: if the half of `l'` is `Split`, only `HalfServed` is reached; if it is not, nothing is proved, but for one colour with a `Pair` and `l` not
  inside (`pair_ends`).
* **`Meets` with `l` going down on its base column** or outside: if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`, nothing is proved; if its half holds `H` with one colour, only `Dip` is reached, but for 3 above.
* **`Back`** with no follower at rest on `H`; **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* Whether `MeetsServed` occurs at a first last step: neither a run with it is given, nor a proof that there is none.  That the new residuals are strictly smaller is not proved.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean`.  If the targets of both leaders are off their base columns, `HomeServed` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutServed

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Past Falsely goneEpochs dropEpochs loneEpochs look_out look_home kinds_home gone_ends edge_of_line)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (InHalf Crew Apart Kept keptEpochs)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X β : ℝ}

/-! ## 1. A leader below its home line, beside a half that holds `H` -/

/-- **`l'` looks below `H` and reads a final phase**: it rests on its base column strictly below `H`; a follower `g` of its half rests on `H`; and every follower is within `1/4` of its row under the one height for which `H` is the row of `g`. -/
structure Dip (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  look : r.Looks t l' ∧ Snd w.1.col (plc r α c t) l'
  place : (plc r α c t l').1 = b' ∧ (plc r α c t l').2 < H
  rest : tgt r α c t l' = plc r α c t l'
  rows : ∃ g, (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ At r α c H t g) ∧
    ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) (H + rk (palette w.1.col) (w.1.col g) + 1 / 2) f| ≤ 1 / 4

/-- **A good view of a leader `Below` its home line is a `Dip`**, if its half holds `H` with one colour. -/
theorem dip_at (D : Duo r α c e b b' l l') (C : Trio r α c b' g k q) (h : Holds r α c H g k q t) (eq : w.1.col q = w.1.col g) (hp : Below b' H (plc r α c t l'))
    (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') : Dip r α c b' l' H t := by
  have hS0 := hS
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' hp.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have low := hp.lt o
  have hL := D.lead' t
  have ig := D.inner t C.foll.1
  have ne' : ∀ {j}, Fo r α c j → j ≠ l' := fun {j} hj h' => D.inner t hj b' hL.1 (h' ▸ hL.2)
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  · exfalso
    have top := (SevenLastHomeOutRest.serve_top tm hL hI hL home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hL hI
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have hrow : rowOf w.1.col Z g ≤ Z := by unfold rowOf row; linarith
    have gH := h.1.1
    have le : H ≤ Z := by rcases (Sv.foll g ig.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
    linarith
  have conv : ∀ j, SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j := fun j => by
    unfold SevenSeenInside.lev gap rowOf row; ring
  have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
    rw [← conv]; exact SevenSeenInside.final_near hF (D.inner t hj) (ne' hj)
  obtain ⟨⟨ck, cq⟩, d1, d2⟩ := C.kind.resolve_left fun h => h.1 eq
  have e2 := farther D C.foll.1 C.foll.2.2 d2
  have mid : SevenSeenInside.lev w.1.col (plc r α c t) g = Z := by
    by_contra hne
    obtain ⟨β, p, hq, -, far, -⟩ := SevenSeenInside.final_off hF ig (ne' C.foll.1) hne
    have fk := far k (ne' C.foll.2.1) (D.inner t C.foll.2.1) ck
    have fq := far q (ne' C.foll.2.2) (D.inner t C.foll.2.2) cq
    rw [D.column t C.foll.1, D.column t C.foll.2.1] at fk
    rw [D.column t C.foll.1, D.column t C.foll.2.2] at fq
    rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd fq (not_le.2 e2)
    · exact absurd fk (not_le.2 d1)
  have hZ : Z = H + rk (palette w.1.col) (w.1.col g) + 1 / 2 := by
    unfold SevenSeenInside.lev at mid; rw [← mid, h.1.1]
  exact ⟨⟨hl, hS0⟩, ⟨home', low⟩, (D.look hl).1, g, ⟨C.foll.1, C.own.1, h.1⟩, fun f hf => hZ ▸ near hf⟩

/-- **A leader with its target below its home line, beside a half of its own that holds `H`**, with one colour or more: over in time, or a `Dip`.  Nothing is asked of the other leader nor of the other followers. -/
theorem dip_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b' H s) (hp : Beneath b' H (plc r α c s l')) (hz : Below b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Dip r α c b' l' H τ := by
  have D := O.duo
  obtain ⟨g, k, q, C, F⟩ := S
  by_cases eq : w.1.col q = w.1.col g
  swap
  · exact (low_ends O hB hN hJ ⟨g, k, q, C, F, eq⟩ hp hz hE).elim
  by_contra no
  have blind : ∀ τ, s ≤ τ → τ ≤ T → Below b' H (plc r α c τ l') → Holds r α c H g k q τ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' :=
    fun τ a1 a2 a3 a4 a5 a6 => no ⟨τ, a1, a2, dip_at D C a4 eq a3 a5 a6⟩
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l')) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O (by omega) i1.1⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2.beneath b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i2.no_home D C.foll.1 i3.1.1) (blind τ hτ (by omega) i2 i3 hl) C.foll.1 i3.1.1 i1.1 i1.2 with k | ⟨k1, k2, k3⟩
        · exact .of_past k
        · rcases i1.1.eq_or_lt with z | z
          · have := i2.lt z.symm
            refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
            rw [k1, ← z, min_eq_right (by norm_num)]; linarith
          · rw [k3 z]; exact i2
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Below b' H (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run τ (by omega) (by omega)).1.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ C.foll.1 (fun τ a1 a2 => (low τ a1 a2).no_home D C.foll.1 (run τ (by omega) a2).2.1.1)
    (fun τ a1 a2 hl => blind τ (by omega) a2 (low τ a1 a2) (run τ (by omega) a2).2 hl) (fun τ a1 a2 => (run τ (by omega) a2).2.1)
    (epochs_earlier (by omega) hE)

/-- **The heights around a leader `l` that goes down**: all followers of its half are within `1/4` of `H`, no follower is above `H + 1/4`, no leader is above `H`, place and target; the target of `l` is below `H`; a leader outside has its target outside. -/
structure Level (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → By r α c H t j
  low : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ H + 1 / 4 ∧ (tgt r α c t j).2 ≤ H + 1 / 4
  lead : (plc r α c t l).2 ≤ H ∧ (tgt r α c t l).2 < H
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1
  out' : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

/-- **What is left when the target of `l` is `Below` its home line and its half holds `H`**: a `Dip` comes; and if the state is `Level`, the leaders are `Apart` (they share a colour that no follower has). -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  Beneath b H (plc r α c s l) → Below b H (tgt r α c s l) → HalfHolds r α c b H s →
    (∃ τ, s ≤ τ ∧ τ ≤ T ∧ Dip r α c b l H τ) ∧ (Level r α c b b' l l' H s → Apart r α c l l')

/-- **`Sunk` holds at every state of an open run** with enough epochs left. -/
theorem sunk_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    Sunk r α c b b' l l' H s T := by
  have hE₁ : r.EpochsBetween (goneEpochs J N) s T := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ : r.EpochsBetween (keptEpochs J N (SevenStartEnds.size δ w.1)) s T := epochs_fewer hE (Nat.le_add_left _ _)
  intro p z S
  refine ⟨dip_of O.symm hB.symm hN hJ S p z hE₁, fun L => ?_⟩
  obtain ⟨g, k, q, C, F⟩ := S
  by_cases eq : w.1.col q = w.1.col g
  swap
  · exact (low_ends O.symm hB.symm hN hJ ⟨g, k, q, C, F, eq⟩ p z hE₁).elim
  obtain ⟨⟨ck, cq⟩, d1, d2⟩ := C.kind.resolve_left fun h => h.1 eq
  have hg : InHalf r α c b g := ⟨C.foll.1, C.own.1⟩
  have K : Crew r α c b g g := ⟨hg, hg, .inl ⟨rfl, k, q, ⟨⟨C.foll.2.1, C.own.2.1⟩, ck⟩, ⟨⟨C.foll.2.2, C.own.2.2⟩, cq⟩, d1, d2⟩⟩
  have hK : Kept r α c b b' l l' g g H s := ⟨fun j hj => L.half j hj.1 hj.2, L.low, fun j hj => by rcases hj with rfl | rfl <;> exact F.1, ⟨p.1, L.lead.1⟩, ⟨z.1, L.lead.2⟩, L.other, L.out, L.out'⟩
  obtain ⟨u, -, -, h⟩ := hK.ends O n8 K hB hN hJ hE₂
  exact h.apart

/-! ## 2. Both leaders `Beneath` their home lines: homecomings are passed -/

/-- **Nobody has an old target at a good view beside a `Mark`**: then the start is over. -/
theorem rest_over (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (M : Mark r α c t x y) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (h : tgt r α c t = plc r α c t) : False := by
  have D := O.duo
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  · have hC : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) Z := by
      rw [h]
      have h1 := SevenSeenService.serve_of tm hp hI
      exact ⟨.inl h1, SevenSeenService.serve_notLow tm h1.1⟩
    exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, Z, hC⟩))
  · have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj β hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact M.2.2.1 (SevenLastHomeOutLess.one_hue (near M.1) (near M.2.1) M.2.2.2)

/-- What both states below share: both leaders are `Beneath` their home lines, place and target; the followers at rest on `H` are `Firm`; each follower is on the way that it had at `s`, or it was and is within `1/4` of `H`. -/
structure Under2 (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  late : s ≤ σ
  firm : Firm r α c b b' H σ
  place : Beneath b H (plc r α c σ l) ∧ Beneath b' H (plc r α c σ l')
  aim : Beneath b H (tgt r α c σ l) ∧ Beneath b' H (tgt r α c σ l')
  way : ∀ f, Fo r α c f → OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f)

/-- **A leader looks at `σ` and reads a service on `H`, and some robot has an old target**: both leaders are exactly at their ends, and every follower is on `H` or on its own row under `H`. -/
structure GoodOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  under : Under2 r α c b b' l l' H s σ
  home : plc r α c σ l = (b, H) ∧ plc r α c σ l' = (b', H)
  view : ∃ β p, Leads (plc r α c σ) β p ∧ r.Looks σ p ∧ Snd w.1.col (plc r α c σ) p
  rows : ∀ f, Fo r α c f → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f
  old : ∃ i, tgt r α c σ i ≠ plc r α c σ i

/-- **A homecoming on `H` at which some follower has its target off `H`, but at most `1/4` away**; all targets of followers are so near, and each leader goes in along its home line, or it is exactly at its end with its target `Below`. -/
structure Swing (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  under : Under2 r α c b b' l l' H s σ
  home : HomeX (plc r α c σ) H
  near : ∀ f, Fo r α c f → By r α c H σ f
  old : ∃ f, Fo r α c f ∧ (tgt r α c σ f).2 ≠ H
  lead : Along b H (plc r α c σ l) (tgt r α c σ l) ∨ (plc r α c σ l = (b, H) ∧ Below b H (tgt r α c σ l))
  lead' : Along b' H (plc r α c σ l') (tgt r α c σ l') ∨ (plc r α c σ l' = (b', H) ∧ Below b' H (tgt r α c σ l'))

/-- **`GoodOld` is contained in `ServedOld`.** -/
theorem GoodOld.servedOld (h : GoodOld r α c b b' l l' H s σ) : ServedOld r α c b b' l l' H s σ :=
  ⟨h.under.late, h.under.place, h.under.aim, .inr ⟨h.home, h.view⟩, h.rows, h.under.way⟩

/-- **`Swing` is contained in `ServedOld`.** -/
theorem Swing.servedOld (D : Duo r α c e b b' l l') (h : Swing r α c b b' l l' H s σ) : ServedOld r α c b b' l l' H s σ :=
  ⟨h.under.late, h.under.place, h.under.aim, .inl ⟨H, h.home⟩, fun f hf => .inl (h.home.1 f (D.inner σ hf)), h.under.way⟩

/-- One event of a leader `Beneath` its home line that has no good view, also at a homecoming. -/
theorem beneath_step (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : Beneath b' H (plc r α c t l')) (hz : Beneath b' H (tgt r α c t l'))
    (hS : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) :
    Beneath b' H (plc r α c (t + 1) l') ∧ Beneath b' H (tgt r α c (t + 1) l') := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  swap
  · exact beneath_next O ht hp hz hH hS hg gH
  obtain ⟨H', hh⟩ := hH
  obtain rfl : H = H' := gH.symm.trans (hh.1 g (D.inner t hg))
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨hp.mix D.b0' hz b0 b1, hz⟩
  · rw [e1]; exact ⟨hp, .of_line (look_home D hl hh).1⟩

/-- **A leader at a homecoming**, `Beneath` its home line with its target: it goes in along the line, or its target is `Past` the line, or it goes straight down from its end. -/
theorem lead_kind (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : HomeX (plc r α c t) H) (hz : Beneath b' H (tgt r α c t l')) :
    Along b' H (plc r α c t l') (tgt r α c t l') ∨ (Past b' H (tgt r α c t l') ∧ (0 < offs b' (plc r α c t l').1 ∨ plc r α c t l' = (b', H))) ∨
      (Sinks b' H (plc r α c t l') (tgt r α c t l') ∧ plc r α c t l' = (b', H)) := by
  have D := O.duo
  have hL := hH.2.1 b' l' (D.lead' t)
  rcases kinds_home O ht hH with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact .inl ⟨hL, k.1, k.2⟩
  · exact .inr (.inl ⟨k2, .inl k1⟩)
  have o : offs b' (plc r α c t l').1 = 0 := by rw [k1]; exact offs_base D.b0'
  have h2 : (plc r α c t l').2 = H := by rw [k1]
  rcases hz.1.eq_or_lt with h | h
  swap
  · exact .inr (.inl ⟨k2 h, .inr k1⟩)
  rcases (beneath_le hz h.symm).lt_or_eq with h3 | h3
  · exact .inr (.inr ⟨⟨⟨o, h.symm⟩, h2.le, h3⟩, k1⟩)
  · exact .inl ⟨hL, ⟨⟨h.le, by rw [← h]; norm_num⟩, by rw [h3, ← h]; ring⟩, by rw [o, ← h]⟩

/-- The epochs of `keeps_looks`. -/
def passEpochs (J N : ℕ) : ℕ := 1 + ((J + (N + 2 + 1) + 1) + dropEpochs J N)

/-- **The general step**, as `SevenLastHomeOutMeets.keeps_serves`, but homecomings are passed, and the condition `K` is still there at the end: over in time, or `GoodOld`, or `Swing`. -/
theorem keeps_looks (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : ℕ → Prop) (K0 : K s)
    (next : ∀ t, t ≤ T → K t → 0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b' (plc r α c t l').1 → K (t + 1)) (firm : ∀ t, K t → Firm r α c b b' H t) (hg : Fo r α c g)
    (rest : ∀ t, K t → At r α c H t g) (mark : ∀ t, K t → ∃ x y, Mark r α c t x y)
    (who : ∀ i, Fo r α c i → (∀ t, K t → By r α c H t i) ∨ ∀ t, K t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (passEpochs J N) s T) : ∃ σ ≤ T, GoodOld r α c b b' l l' H s σ ∨ Swing r α c b b' l l' H s σ := by
  have D := O.duo
  by_contra no
  push Not at no
  have blind : ∀ τ, s ≤ τ → τ ≤ T → K τ → (Beneath b H (plc r α c τ l) ∧ Beneath b H (tgt r α c τ l)) → (Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l')) →
      (∀ f, Fo r α c f → OnWay r α c s τ f ∨ ∀ t, K t → By r α c H t f) → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p := by
    intro τ a1 a2 a3 a4 a5 a6 β p hp hl hS
    obtain ⟨x, y, M⟩ := mark τ a3
    obtain ⟨m1, m2⟩ := M.level D.symm hp hS hg (rest τ a3).1 a4.1
    obtain ⟨m3, m4⟩ := M.level D hp hS hg (rest τ a3).1 a5.1
    refine (no τ a2).1 ⟨⟨a1, firm τ a3, ⟨a4.1, a5.1⟩, ⟨a4.2, a5.2⟩, fun f hf => (a6 f hf).imp id fun h => ⟨h s K0, h τ a3⟩⟩, ⟨m1, m3⟩, ⟨β, p, hp, hl, hS⟩,
      fun f hf => (SevenLastCaseOne.half_own D (plc r α c 0 f).1).elim (m2 f hf) (m4 f hf), ?_⟩
    by_contra h
    push Not at h
    exact rest_over O a2 M hp hS (funext h)
  have run : ∀ τ, s ≤ τ → τ ≤ T → K τ ∧ (Beneath b H (plc r α c τ l) ∧ Beneath b H (tgt r α c τ l)) ∧ (Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l')) ∧
      ∀ f, Fo r α c f → OnWay r α c s τ f ∨ ∀ t, K t → By r α c H t f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K0, ⟨p, z⟩, ⟨p', z'⟩, fun f _ => .inl (way_zero r α c s f)⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have c2 := blind τ hτ (by omega) i1 i2 i3 i4
      have gH := (rest τ i1).1
      refine ⟨next τ (by omega) i1 i2.1.1 i3.1.1, beneath_step O.symm (by omega) i2.1 i2.2 (c2 b l (D.lead τ)) hg gH,
        beneath_step O (by omega) i3.1 i3.2 (c2 b' l' (D.lead' τ)) hg gH, fun f hf => ?_⟩
      rcases who f hf with h1 | h1
      · exact .inr h1
      refine (i4 f hf).imp (fun h2 => way_next D h2 fun hl => ?_) id
      obtain ⟨x, y, hx, hy, M⟩ := h1 τ i1
      exact (look_free O (by omega) i2.1.1 i3.1.1 hf hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
  have dark := fun τ a1 a2 => blind τ a1 a2 (run τ a1 a2).1 (run τ a1 a2).2.1 (run τ a1 a2).2.2.1 (run τ a1 a2).2.2.2
  unfold passEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have uT := epochs_le hE₁
  have TT := epochs_le hE₂
  have su : s ≤ u := by
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l
    omega
  -- after one epoch a follower that always sees a `Mark` rests
  have still : ∀ f, Fo r α c f → (∀ t, K t → ∃ x y, x ≠ f ∧ y ≠ f ∧ Mark r α c t x y) → ∀ τ, u ≤ τ → τ ≤ T → tgt r α c τ f = plc r α c τ f := by
    intro f hf h1
    have stay : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ f → tgt r α c (τ + 1) f = plc r α c (τ + 1) f := fun τ a1 a2 hl => by
      obtain ⟨i1, i2, i3, -⟩ := run τ a1 a2
      obtain ⟨x, y, hx, hy, M⟩ := h1 τ i1
      rw [(D.look hl).2.1]
      exact (look_free O a2 i2.1.1 i3.1.1 hf hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
    obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E f
    have all : ∀ τ, v + 1 ≤ τ → τ ≤ T → tgt r α c τ f = plc r α c τ f := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => stay v v1 (by omega) v3
      | succ τ hτ ih =>
        intro h
        rcases D.one τ f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, ih (by omega)]
          unfold partWay; exact Prod.ext (by simp) (by simp)
        · exact stay τ (by omega) (by omega) hl
    exact fun τ a1 a2 => all τ (by omega) a2
  by_cases hh : ∃ τ, u ≤ τ ∧ τ ≤ T₁ ∧ ∃ H, HomeX (plc r α c τ) H
  swap
  · exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u) (O.mono TT) hB hN hJ hg (fun τ a1 a2 h => hh ⟨τ, a1, a2, h⟩)
      (fun τ a1 a2 hl => dark τ (by omega) (by omega) b' l' (D.lead' τ) hl) (fun τ a1 a2 => rest τ (run τ (by omega) (by omega)).1) hE₁
  obtain ⟨τ, a1, a2, H', hH⟩ := hh
  have sτ : s ≤ τ := su.trans a1
  have τT : τ ≤ T := a2.trans TT
  obtain ⟨i1, i2, i3, i4⟩ := run τ sτ τT
  have gH := rest τ i1
  obtain rfl : H = H' := gH.1.symm.trans (hH.1 g (D.inner τ hg))
  have pl : ∀ f, Fo r α c f → (plc r α c τ f).2 = H := fun f hf => hH.1 f (D.inner τ hf)
  have hE₃ := epochs_earlier a2 hE₂
  have hE₄ : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) τ T := epochs_fewer hE₃ (by unfold dropEpochs goneEpochs; omega)
  have kl' := lead_kind O τT hH i3.2
  have kl := lead_kind O.symm τT hH i2.2
  by_cases F : AllAt r α c H τ
  · -- all followers rest: a false start, which is a good look
    have some : ¬ (Sinks b H (plc r α c τ l) (tgt r α c τ l) ∧ Sinks b' H (plc r α c τ l') (tgt r α c τ l')) := fun ⟨h, h'⟩ => by
      obtain ⟨β, m, hm, off⟩ := hH.2.2
      rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (offs_inj D.b0 (h.1.1.trans (offs_base D.b0).symm))
      · exact off (offs_inj D.b0' (h'.1.1.trans (offs_base D.b0').symm))
    obtain ⟨v, v1, v2, h | h⟩ := meet O n8 hB hN hJ F i2.1 i3.1 (kl.imp id (Or.imp And.left And.left)) (kl'.imp id (Or.imp And.left And.left)) some hE₃
    · exact dark v (by omega) v2 b' l' (D.lead' v) h.1.1 h.1.2
    · exact dark v (by omega) v2 b l (D.lead v) h.1.1 h.1.2
  refine (no τ τT).2 ⟨⟨sτ, firm τ i1, ⟨i2.1, i3.1⟩, ⟨i2.2, i3.2⟩, fun f hf => (i4 f hf).imp id fun h => ⟨h s K0, h τ i1⟩⟩, hH, fun f hf => ?_, ?_, ?_, ?_⟩
  · rcases who f hf with h | h
    · exact h τ i1
    · exact At.by ⟨pl f hf, by rw [still f hf h τ a1 τT]; exact pl f hf⟩
  · by_contra h
    push Not at h
    exact F fun f hf => ⟨pl f hf, h f hf⟩
  · rcases kl with k | ⟨k, k1 | k1⟩ | ⟨k, k1⟩
    · exact .inl k
    · exact (gone_ends O.symm hB.symm hN hJ (edge_of_line (hH.2.1 b l (D.lead τ)) k1) k hg gH hE₄).elim
    · exact .inr ⟨k1, .of_past k⟩
    · exact .inr ⟨k1, k.1.2.ge, .inl (by rw [k.1.2, min_eq_right (by norm_num)]; linarith [k.2.2])⟩
  · rcases kl' with k | ⟨k, k1 | k1⟩ | ⟨k, k1⟩
    · exact .inl k
    · exact (gone_ends O hB hN hJ (edge_of_line (hH.2.1 b' l' (D.lead' τ)) k1) k hg gH hE₄).elim
    · exact .inr ⟨k1, .of_past k⟩
    · exact .inr ⟨k1, k.1.2.ge, .inl (by rw [k.1.2, min_eq_right (by norm_num)]; linarith [k.2.2])⟩

/-- **Both leaders `Beneath` their home lines, and `Firm`**: over in time, or `GoodOld`, or `Swing`. -/
theorem firm_looks (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Firm r α c b b' H s)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (passEpochs J N) s T) : ∃ σ ≤ T, GoodOld r α c b b' l l' H s σ ∨ Swing r α c b b' l l' H s σ := by
  have D := O.duo
  have split : ∀ {γ g k q}, Trio r α c γ g k q → w.1.col q ≠ w.1.col g → ∀ i, Fo r α c i → (∀ t, Holds r α c H g k q t → By r α c H t i) ∨
      ∀ t, Holds r α c H g k q t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y := fun {γ g k q} C ne i _ => by
    by_cases h1 : i = g
    · exact .inl fun t h => h1 ▸ h.1.by
    by_cases h2 : i = q
    · exact .inl fun t h => h2 ▸ h.2.2.1
    exact .inr fun t h => ⟨q, g, Ne.symm h2, Ne.symm h1, mark_of C h ne⟩
  rcases F with (⟨g, k, q, C, h, ne⟩ | ⟨g, k, q, C, h, ne⟩) | ⟨g, k, q, g', k', q', ⟨C, h⟩, ⟨C', h'⟩, ne⟩ | all
  · exact keeps_looks O n8 hB hN hJ (Holds r α c H g k q) h (fun t ht h o _ => h.next C O.symm ht o) (fun t h => .inl (.inl ⟨g, k, q, C, h, ne⟩)) C.foll.1 (fun t h => h.1)
      (fun t h => ⟨q, g, mark_of C h ne⟩) (split C ne) p z p' z' hE
  · exact keeps_looks O n8 hB hN hJ (Holds r α c H g k q) h (fun t ht h _ o => h.next C O ht o) (fun t h => .inl (.inr ⟨g, k, q, C, h, ne⟩)) C.foll.1 (fun t h => h.1)
      (fun t h => ⟨q, g, mark_of C h ne⟩) (split C ne) p z p' z' hE
  · have M : ∀ t, Holds r α c H g k q t ∧ Holds r α c H g' k' q' t → Mark r α c t g g' := fun t h => ⟨C.foll.1, C'.foll.1, ne, by rw [h.1.1.1, h.2.1.1]; norm_num⟩
    refine keeps_looks O n8 hB hN hJ (fun t => Holds r α c H g k q t ∧ Holds r α c H g' k' q' t) ⟨h, h'⟩ (fun t ht h o o' => ⟨h.1.next C O.symm ht o, h.2.next C' O ht o'⟩)
      (fun t h => .inr (.inl ⟨g, k, q, g', k', q', ⟨C, h.1⟩, ⟨C', h.2⟩, ne⟩)) C.foll.1 (fun t h => h.1.1) (fun t h => ⟨g, g', M t h⟩) (fun i _ => ?_) p z p' z' hE
    by_cases h1 : i = g
    · exact .inl fun t h => h1 ▸ h.1.1.by
    by_cases h2 : i = g'
    · exact .inl fun t h => h2 ▸ h.2.1.by
    exact .inr fun t h => ⟨g, g', Ne.symm h1, Ne.symm h2, M t h⟩
  · obtain ⟨g, -, -, -, hg, -⟩ := all l
    have A : ∀ t, (∀ j, Fo r α c j → At r α c H s j → At r α c H t j) →
        ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ (Fo r α c x ∧ At r α c H t x) ∧ (Fo r α c y ∧ At r α c H t y) ∧ w.1.col x ≠ w.1.col y := fun t h i => by
      obtain ⟨x, y, hx, hy, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := all i
      exact ⟨x, y, hx, hy, ⟨x1, h x x1 x2⟩, ⟨y1, h y y1 y2⟩, ne⟩
    have M : ∀ t, (∀ j, Fo r α c j → At r α c H s j → At r α c H t j) → ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y := fun t h i => by
      obtain ⟨x, y, hx, hy, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := A t h i
      exact ⟨x, y, hx, hy, x1, y1, ne, by rw [x2.1, y2.1]; norm_num⟩
    refine keeps_looks O n8 hB hN hJ (fun t => ∀ j, Fo r α c j → At r α c H s j → At r α c H t j) (fun _ _ h => h) (fun t ht h o o' j hj h0 => ?_) (fun t h => .inr (.inr (A t h)))
      hg.1 (fun t h => h g hg.1 hg.2) (fun t h => by obtain ⟨x, y, -, -, m⟩ := M t h l; exact ⟨x, y, m⟩) (fun i _ => .inr fun t h => M t h i) p z p' z' hE
    obtain ⟨j1, j2⟩ := h j hj h0
    rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold At
      rw [e1, e2]
      exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [j1, j2]; ring, j2⟩
    · obtain ⟨x, y, hx, hy, m⟩ := M t h j
      have := (look_free O ht o o' hj hl).resolve_right fun ⟨a, X, V⟩ => m.no_views D hx hy V
      unfold At
      rw [this, e1]; exact ⟨j1, j1⟩

/-! ## 3. What is left of `MeetsLeft` -/

/-- **`EndLeft`, and more**, for `l'` at rest at its end at `τ`:

* `sunk`: if `l` is `Beneath` its home line, its target `Below`, and its half holds `H`, then `Dip` comes, and `Level` leaves only leaders that are `Apart`;
* `both`: if `l` is `Beneath` its home line, place and target, and `Firm` holds, then `GoodOld` or `Swing` comes, and `Sunk` holds there for both leaders. -/
structure EndServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  left : EndLeft r α c b b' l l' H τ T
  sunk : Sunk r α c b b' l l' H τ T
  both : Beneath b H (plc r α c τ l) → Beneath b H (tgt r α c τ l) → Firm r α c b b' H τ →
    ∃ σ ≤ T, (GoodOld r α c b b' l l' H τ σ ∨ Swing r α c b b' l l' H τ σ) ∧ Sunk r α c b b' l l' H σ T ∧ Sunk r α c b' b l' l H σ T

/-- The epochs of `meetsServed_of`. -/
def servedEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := meetEpochs n κ ρ B J N S + (passEpochs J N + (goneEpochs J N + keptEpochs J N S))

/-- One half of `meetsServed_of`. -/
theorem endServed_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : EndLeft r α c b b' l l' H τ T)
    (hE : r.EpochsBetween (passEpochs J N + (goneEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1))) τ T) : EndServed r α c b b' l l' H τ T := by
  have D := O.duo
  refine ⟨h, sunk_of O n8 hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _)), fun p z F => ?_⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have TT := epochs_le hE₂
  have P' : Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by rw [h.home.1, h.home.2]; exact ⟨beneath_end b' H D.b0', beneath_end b' H D.b0'⟩
  obtain ⟨σ, h1, h2⟩ := firm_looks (O.mono TT) n8 hB hN hJ F p z P'.1 P'.2 hE₁
  have hE₃ := epochs_earlier h1 hE₂
  exact ⟨σ, h1.trans TT, h2, sunk_of O n8 hB hN hJ hE₃, sunk_of O.symm n8 hB.symm hN hJ hE₃⟩

/-- **What is left of `Meets`**: `Meets`, and `EndServed` for the leader that rests at its end. -/
structure MeetsServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s τ T : ℕ) : Prop where
  meets : Meets r α c b b' l l' H s τ
  ends : EndServed r α c b b' l l' H τ T ∨ EndServed r α c b' b l' l H τ T

/-- **`MeetsServed` is contained in `MeetsLeft`.** -/
theorem MeetsServed.meetsLeft (h : MeetsServed r α c b b' l l' H s τ T) : MeetsLeft r α c b b' l l' H s τ T := ⟨h.meets, h.ends.imp EndServed.left EndServed.left⟩

/-- **`Meets`: over in time, or `MeetsServed`.** -/
theorem meetsServed_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (h : Meets r α c b b' l l' H s τ)
    (hE : r.EpochsBetween (servedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : MeetsServed r α c b b' l l' H s τ T := by
  unfold servedEpochs at hE
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  refine ⟨h, (meets_left O n8 hB hN hJ hH h (epochs_fewer hE (Nat.le_add_right _ _))).ends.imp (fun k => ?_) fun k => ?_⟩
  · exact endServed_of O n8 hB hN hJ k hE₂
  · exact endServed_of O.symm n8 hB.symm hN hJ k hE₂

/-! ## 4. The residual of case B with both leaders home -/

/-- **What is left of `OldFoll` at `s`**: as `FollMeets`, with `MeetsServed` in place of `MeetsLeft`. -/
structure FollServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Ended r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsServed r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **`FollServed` is contained in `FollMeets`.** -/
theorem FollServed.follMeets (h : FollServed r α c b b' l l' H s T) : FollMeets r α c b b' l l' H s T :=
  ⟨h.old, h.aim, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, h2.imp (fun h => ⟨h.1, h.2.meetsLeft⟩) id⟩⟩

/-- `FollMeets` up to `T₁`, and `servedEpochs` more: over in time, or `FollServed`. -/
theorem follServed_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : FollMeets r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (servedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : FollServed r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  refine ⟨h.old, h.aim, h.why.imp (fun h => h.mono le_rfl h1) fun ⟨τ, a1, a2⟩ => ⟨τ, a1.trans h1, a2.imp (fun a => ⟨a.1, ?_⟩) id⟩⟩
  exact meetsServed_of O n8 hB hN hJ h.old.1.home a.2.meets (epochs_earlier a1 hE)

/-- **What is left of `OutMeets`**: as `OutMeets`, with `FollServed` in place of `FollMeets`. -/
structure OutServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, FollServed r α c b b' l l' H σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`OutServed` is contained in `OutMeets`.** -/
theorem OutServed.outMeets (h : OutServed r α c b b' l l' X t T) : OutMeets r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.follMeets) id⟩, h4⟩) id⟩

/-- `OutMeets` up to `T₁`, and `servedEpochs` more: over in time, or `OutServed`. -/
theorem outServed_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutMeets r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (servedEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutServed r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, h10⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => follServed_of O n8 hB hN hJ h hE) fun h => oldLead_mono h hT⟩, h6⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, h10⟩

/-- The epochs of `over_or_homeServed`. -/
def allEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := meetsEpochs n κ ρ B J N S + servedEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutServed`, or `InLess` as it is. -/
def HomeServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutServed r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeServed` is contained in `HomeMeets`.** -/
theorem HomeServed.homeMeets (h : HomeServed r α c b b' l l' t T) : HomeMeets r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutServed.outMeets id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeServed` for one of the leaders. -/
theorem over_or_homeServed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeServed r α c b b' l l' t T ∨ HomeServed r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeMeets D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outServed_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outServed_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutServed
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
