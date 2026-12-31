module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyAfter

/-!
# Even teams, case C1: many places and targets at the last step, every even `n ≥ 8`

Hub task 7779, after 7752 (`SevenLastManyRoot.lean`) and 7763 (`SevenLastManyAfter.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: two colours, every even `n ≥ 8`, no old
target of a follower with the colour of a leader.  Then C1 ends the start in time, or the state at the last step is one of three named kinds, which stay OPEN.**

## Results

`t` is a last step of a follower `g` that reads the level `X`; followers with an old target are called pending.

1. **C1 ends the start in time from every state `Last` at `t`** (`over_of_places`): every even `n ≥ 8`, two colours, all places and all targets that `Last` allows, every scheduler after `t`.  `Last` speaks only about the
   places and targets at `t`.  The number of epochs is the one of `SevenLastManyAfter`.
2. **What is left of C1** (`over_or_open`), under the hypotheses that `SevenLastManyTrue.RootLeft` gives in case C1, two colours, and `pend`: over in time, or at `t` (a) some half has no follower with the colour of its
   leader, or (b) some pending follower has a target under `X - 5/2`, the lowest row, or (c) some leader has a target above its place, or one under `X - 3/2` from a place that is not.  No run with (a), (b) or (c) is given,
   and none is excluded.
3. **The hypotheses can hold together** (`last_reached`): the run of task 7752 is admitted, starts at rest, and has a state `Last` at its first last step.

So item (1) of the task (`n = 8`) and item (2) (every even `n ≥ 8`) are proved but for (a), (b), (c) and for more than two colours; item (3) is not touched.  The revision is not refuted here.

## Why

* **The state at `t`** (`Last.inv`).  No leader has the colour `mu` of the pending followers; so the leaders share the other colour `la`.  A reading puts every `mu` but `g` exactly on its row, and C1 says that each of them is
  pending.  `g` takes `la` for its own colour, else it would stay.  All `la` followers rest near their row, so by C1 each half has only one (`Cast`).  If `la` had rank `1`, a pending follower would have a target under the
  lowest row.  So `mu` is on `X - 3/2` with targets anywhere in `[X - 5/2, X - 3/2)`, not only on a row, and `la` is at most `1/4` under `X - 5/2`; so is `g` if it has the colour `mu`.
* **The leaders at `t`** (`lead_heights`), from the open gate of `g`, where the leaders may be given wrong colours: they are not above `X`, and strictly between the rows only if the `la` follower of their half is off its row.
* **The invariant** (`Inv`) is that of task 7763 for the two halves of a team `Cast` instead of eight named robots, with these targets (`BandAt`, `BentAt`): `mu` followers never go up, and at most one of them, `j₀`, goes on from
  `X - 5/2`, while others are still on `X - 3/2`.
* **The end** (`Inv.ends`).  A home line or a service with all robots on `X - 5/2` ends the start (`Inv.stops`).  Else all `mu` but `j₀` rest after two epochs.  If `j₀` has gone on, no view of a leader is good.  If the `mu`
  followers rest on different heights, one leader never has a good view (`two_finals`); both cases end by `SevenLastAloneAfter.dark_over`.  If they rest on one height `Ξ - 3/2`, then a `la` follower above `Ξ - 5/2` rests for
  ever and the leaders are blind again, or the places are those of a final phase under `Ξ`, which ends by `SevenHaltSix.over_of_fit`, or by `SevenLooseBreak.over_or_home` if a leader is outside.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame`; *Low* is `hH : Low` (at time `0` each leader is at most `H` above each robot);
*Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours; *Epochs* is `hE`: that many epochs follow, up to `T`.  *Two colours* is `card : (palette w.1.col).card = 2`.  `C : Cast` is the
team; that a run has one is proved only in `Last.inv`.  `O : Op` is Duo, Frame, that the start is not over up to `T`, and that `C` is the team of the run; so what has it is a step of a proof by contradiction, and `False` as a
conclusion says that the start is over up to `T`.  *One view* is `hx : On C x` and `tm : Team x col e` (`hx` alone for the lemmas on `On`, `final_gap`, `final_far`, `half_final`, `two_finals`).  *Home* is `home`: both leaders are
exactly on their base columns.  *Level half* is `hp` (`p` is a leader) and `hh` (the followers of its half are on `A - 5/2`).

`S : Last` has the fields `home` (places and targets of the leaders on the base columns), `sink` (no target of a follower above its place), `call` (`g` gets a new target), `view` (`g` reads `X`), `two` (two pending followers),
`c1` (C1), all parts of `RootLeft` or of `Loose`; and `pend` (no pending follower has the colour of a leader), `some` (not (a)), `deep` (not (b)), `keep` (not (c)), which are **not** proved for a run.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_places`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Two colours, `S : Last` at `t`, Epochs (`afterEpochs`) | PROVED here, over time |
| **`over_or_open`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Two colours, `home`, `sink`, `call`, `view`, `two`, `c1`, `pend`, Epochs (`afterEpochs`); (a), (b), (c) are in the conclusion | PROVED here, over time |
| **`last_reached`** | `0 < δ ≤ 1/50` | PROVED here, from `SevenLastManyRoot.root_reached`: a run is given |
| `Last.inv` | `S : Last` at `t`, Duo, Frame, `8 ≤ n`, Two colours, `hO` (the start is not over up to `T`), `t ≤ T` | PROVED here, one state |
| `lead_heights` | One view, Home, `hc`, `hcf` (the colours of the gate), `hS` (a service or a final phase), `hP`, `hK` (the heights of the followers), `hg` (the leader of `g`, if `g` is `1/4` under its row), `hp` (a leader) | PROVED here, one view |
| `cast_ex` | `8 ≤ n`, `n` even, `tm : Team`, `hc : Cells`, Two colours, `rkm`, `rkl` (the ranks), `mem` (the two colours), `ldc` (the leaders have `la`), `some`, `one` (exactly one `la` follower in each half) | PROVED here |
| `Inv.ends` | `I : Inv` at `s`, `O`, Low, Sizes, Epochs (`afterEpochs`) | PROVED here, over time |
| `Inv.stops` | `I : Inv` at `s`, `O`, Low, Sizes, `h` (no `Calm` at `s`), Epochs (`goneEpochs`) | PROVED here, over time |
| `Inv.next`, `Inv.lead_next`, `Inv.foll_next` | `I : Inv` at `t`, `O`, `t ≤ T`; not for `foll_next`: `M : Calm` at `t`; `lead_next` also `hp` (a leader) | PROVED here, one event |
| `Inv.kd`, `Inv.some`, `Inv.pd_top`, `Inv.low` | `I : Inv` and a follower of the colour that the statement names | PROVED here, one state |
| `two_finals` | `hx`, `hx'` (two states of the team), `hp`, `hq`, `hpq` (two leaders), `same` (the `mu` followers have the same heights), `hI`, `hI'` (a final phase for each) | PROVED here, two views |
| `flat_ends` | `O`, Low, Sizes, `hf` (all followers rest on `A - 5/2`), `L : Lead` for both leaders, `h` (a home line, or `Level` and a good view of a leader), Epochs (`goneEpochs`) | PROVED here, over time |
| `Gone.ends` | `G : Gone`, `O`, Low, Sizes, `hp` (a leader), Epochs (`goneEpochs`) | PROVED here, over time |
| `Gone.next`, `Gone.dark` | `G : Gone`, `O`, `hp`; `next`: `t ≤ T`; `dark`: `h` (the place is strictly below the line) | PROVED here, one event; one state |
| `dark_ends` | `O`, Low, Sizes, `hp` (a leader), `hk` (a follower), `S : Dark`, `u ≤ T`, `top`, Epochs (`darkEpochs`) | PROVED here, from `SevenLastAloneAfter.dark_over` |
| `Op.lead_ev`, `Op.foll_ev` | `O`, and a leader `hp`; or `t ≤ T`, a follower `hi` and `h0` (no leader inside) | PROVED here, one event |
| `Op.lds`, `Op.inn`, `Op.side`, `Op.team_of`, `Op.out_blind`, `Op.snd_team`, `Op.home_of`, `at_base` | `O` (not for `at_base`) and the leader, follower, place or good view that the statement names | PROVED here, one state |
| `foll_home` | One view, `hi` (a follower), `hT` (its look), Home | PROVED here, one look |
| `good_band` | One view, `hp` (a leader), `hT` (its look), Home, `hW` (no wait), `hB : Band`, `hS` (a good view) | PROVED here, one look |
| `good_final`, `good_bent` | One view, `hp`, Home, `hS`; `good_final`: `hB : Band`; `good_bent`: `h0 : Pd j`, `hB : Bent` | PROVED here, one view |
| `final_gap`, `final_far`, `final_step`, `svc_all` | One view, `hp`, `hI` (a final phase; for `svc_all` a service); `final_far` also `hq`; `final_step` also `hT`, Home, `hW`, `ha`; `svc_all` also Home | PROVED here, one view |
| `half_final`, `half_service` | One view, Level half, `hq` (a leader), `hI`; for `half_service` also `h0` (`p` on its base column) and `low` (`p` not above `A - 5/2`); `half_final` says that there is no final phase | PROVED here, one view |
| `half_foll` | One view, `hc : Cells`, `hW` (no wait), `hH` (no home line), Level half, `h0`, `low`, `hi`, `hT` | PROVED here, one look |
| `On.views`, `On.own_view` | `hx`, `V : Views`; `own_view`: `hi` (a follower), and the colour read is `la` | PROVED here, one view |
| `On.across`, `On.own_iff`, `On.near` | `hx` and the robots and distances that the statement names | PROVED here, geometry |
| `side_*`, `own_side`, `lead_side`, `col_ne`, `col_range` | `n` even (not for `col_range`), `5 ≤ n` for `own_side`, `side_lead`, `lead_side`, and `hc : Cells` for `lead_side` | PROVED here, geometry |
| the other lemmas on `Cast` (`ne`, `col_mem`, `fo_or`, `not_both`, `third_*`, `pd_other`, `bs_ne`, `gap0`, `gap1`, `row0`, `row1`) and `Lead.out'` | as stated | PROVED here |
| `Cast`, `On`, `Cast.Pd`, `Cast.Kd`, `Reads`, `Level`, `Band`, `Bent`, `ox`, `oy`, `Op`, `Gone`, `Lead`, `Far`, `BandAt`, `BentAt`, `Inv`, `Calm`, `side`, `C1`, `Last` | | DEFINED |
| C1 with (a), (b) or (c), with three colours, or with a pending follower in the colour of a leader; C2 | | OPEN |

**Not covered here.**

* **(a) A half without a follower of the colour of its leader.**  Then a `la` follower of the other half may be called `1/4` above its row, which the invariant does not allow.
* **(b) A target under the lowest row `X - 5/2`**, from an earlier call at a level under `X`.  Then `mu` followers pass `X - 5/2` with old targets, and a service may begin there.  This includes all of C1 with `la` of rank `1`.
* **(c) A leader with an old target** that goes up, or from `X - 3/2` or higher to under `X - 3/2`, on its base column.
* **Three colours or more**, and **pending followers with the colour of a leader** (item (3) of the task): then the pending ones need not be on one height in a reading, and `foll_home` fails.
* That a run from `RestRooted` has none of (a), (b), (c) at its first last step: not proved, and no run with one of them is known to us.
* **C2** with the true colour, and the cases A, B and D of `SevenLastManyTrue.RootLeft`: not touched.
* That a run comes from every entry of the start to such a last step, so a bound for the whole start; `n = 4` and `n = 6`; odd teams; the correctness of the whole program and the headline row for Theorem 2.
* The number of epochs is not claimed to be sharp.

All statements marked PROVED are proofs; no simulation and no search was run for this file.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyPlaces

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (gap_eq Views)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

/-! ## The team -/

/-- **An even team of two colours** whose two leaders have the colour `la` of rank `2`, with exactly one follower of this colour in each half (`third`) and at least two followers of the other colour `mu` in each half
(`two`).  `Fo` are the followers, `Ld` the leaders, `chief j` is the leader of the half of `j`, `bs j` its base, and `cl` are the columns of the followers. -/
structure Cast {n m : ℕ} (col : Fin n → Fin m) where
  Fo : Fin n → Prop
  Ld : Fin n → Prop
  chief : Fin n → Fin n
  third : Fin n → Fin n
  bs : Fin n → ℝ
  cl : Fin n → ℝ
  mu : Fin m
  la : Fin m
  n5 : 5 ≤ n
  odd : ¬ Odd n
  card : (palette col).card = 2
  rkm : rk (palette col) mu = 1
  rkl : rk (palette col) la = 2
  mem : ∀ a ∈ palette col, a = mu ∨ a = la
  not_fo : ∀ {j}, ¬ Fo j → Ld j
  ld_not : ∀ {j}, Ld j → ¬ Fo j
  ld_col : ∀ {j}, Ld j → col j = la
  chief_ld : ∀ j, Ld (chief j)
  chief_of : ∀ {j}, Ld j → chief j = j
  third_fo : ∀ j, Fo (third j) ∧ col (third j) = la
  third_chief : ∀ j, chief (third j) = chief j
  third_of : ∀ {j k}, Fo k → col k = la → chief k = chief j → third j = k
  two : ∀ {p}, Ld p → ∃ u v, (Fo u ∧ col u = mu) ∧ (Fo v ∧ col v = mu) ∧ u ≠ v ∧ chief u = p ∧ chief v = p
  bs_base : ∀ j, Base n (bs j)
  bs_chief : ∀ j, bs (chief j) = bs j
  base_or : ∀ {β}, Base n β → ∃ q, Ld q ∧ β = bs q
  own : ∀ {f p}, Fo f → Ld p → (Own (bs p) (cl f) ↔ p = chief f)
  half_lt : ∀ {f g q}, Fo f → Fo g → Ld q → chief f = q → chief g ≠ q → |cl f - bs q| < |cl g - bs q|
  dist_ne : ∀ {f g}, Fo f → Fo g → f ≠ g → chief f = chief g → |cl f - bs f| ≠ |cl g - bs f|

/-- The places `x` are those of the team `C`: the followers are on their columns and the leaders at their bases. -/
structure On {n m : ℕ} {col : Fin n → Fin m} (C : Cast col) (x : Fin n → ℝ × ℝ) : Prop where
  col : ∀ {f}, C.Fo f → (x f).1 = C.cl f
  inner : ∀ {f}, Inner n (x f).1 ↔ C.Fo f
  leads : ∀ {β p}, Leads x β p ↔ C.Ld p ∧ β = C.bs p

section static

variable {n m : ℕ} {col : Fin n → Fin m} {C : Cast col} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {A β b X ρ : ℝ} {i j k f p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- A follower of the other colour. -/
def Cast.Pd (C : Cast col) (j : Fin n) : Prop := C.Fo j ∧ col j = C.mu
/-- A follower with the colour of the leaders. -/
def Cast.Kd (C : Cast col) (j : Fin n) : Prop := C.Fo j ∧ col j = C.la

theorem Cast.ne (C : Cast col) : C.mu ≠ C.la := fun h => by
  have h1 := C.rkm
  rw [h, C.rkl] at h1; exact absurd h1 (by norm_num)

theorem Cast.col_mem (C : Cast col) (j : Fin n) : col j = C.mu ∨ col j = C.la := C.mem _ (mem_palette _ _)

theorem Cast.fo_or (C : Cast col) (h : C.Fo j) : C.Pd j ∨ C.Kd j := (C.col_mem j).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

theorem Cast.not_both (C : Cast col) (hj : C.Pd j) (hk : C.Kd k) : j ≠ k := fun h => by
  subst h; exact C.ne (hj.2.symm.trans hk.2)

theorem Cast.third_kd (C : Cast col) (j : Fin n) : C.Kd (C.third j) := C.third_fo j
theorem Cast.third_kk (C : Cast col) (hk : C.Kd k) : C.third k = k := C.third_of hk.1 hk.2 rfl

theorem Cast.third_eq (C : Cast col) (h : C.chief i = C.chief j) : C.third i = C.third j :=
  C.third_of (C.third_fo j).1 (C.third_fo j).2 ((C.third_chief j).trans h.symm)

theorem Cast.pd_other (C : Cast col) (i : Fin n) : ∃ g, C.Pd g ∧ g ≠ i ∧ C.chief g = C.chief i := by
  obtain ⟨u, v, hu, hv, huv, h1, h2⟩ := C.two (C.chief_ld i)
  by_cases h : u = i
  · exact ⟨v, hv, fun h' => huv (h.trans h'.symm), h2⟩
  · exact ⟨u, hu, h, h1⟩

theorem Cast.bs_ne (C : Cast col) (j : Fin n) : C.bs j ≠ 0 := ne_zero C.n5 C.odd (C.bs_base j)

/-- Across, a follower with the colour of the leaders is nearer. -/
theorem On.across (hx : On C x) (hf : C.Fo f) (hβ : Base n β) (ho : ¬ Own β (x f).1) : ∃ k, C.Kd k ∧ k ≠ f ∧ |(x k).1 - β| < |(x f).1 - β| := by
  obtain ⟨q, hq, rfl⟩ := C.base_or hβ
  rw [hx.col hf, C.own hf hq] at ho
  have h1 : C.chief (C.third q) = q := (C.third_chief q).trans (C.chief_of hq)
  refine ⟨C.third q, C.third_kd q, fun h => ho ?_, ?_⟩
  · rw [← h, h1]
  · rw [hx.col hf, hx.col (C.third_fo q).1]
    exact C.half_lt (C.third_fo q).1 hf hq h1 fun h => ho h.symm

theorem On.own_iff (hx : On C x) (hf : C.Fo f) (hp : C.Ld p) : Own (C.bs p) (x f).1 ↔ p = C.chief f := by rw [hx.col hf]; exact C.own hf hp

/-- A follower that is not farther than `third` is the nearest one among those with the colour of the leaders. -/
theorem On.near (hx : On C x) (hf : C.Fo f) (h : C.third f ≠ f → |(x f).1 - C.bs f| < |(x (C.third f)).1 - C.bs f|) (hk : C.Kd k) : |(x f).1 - C.bs f| ≤ |(x k).1 - C.bs f| := by
  by_cases hkf : k = f
  · rw [hkf]
  by_cases hc : C.chief k = C.chief f
  · have e := C.third_of hk.1 hk.2 hc
    rw [← e]; exact (h (by rw [e]; exact hkf)).le
  · have := C.half_lt hf hk.1 (C.chief_ld f) rfl hc
    rw [C.bs_chief] at this
    rw [hx.col hf, hx.col hk.1]; exact this.le

theorem Cast.gap0 (C : Cast col) (h : col f = C.mu) : gap col x X f = (x f).2 + 3 / 2 - X := by rw [gap_eq, h, C.rkm]; push_cast; ring
theorem Cast.gap1 (C : Cast col) (h : col f = C.la) : gap col x X f = (x f).2 + 5 / 2 - X := by rw [gap_eq, h, C.rkl]; push_cast; ring
theorem Cast.row0 (C : Cast col) : row X (rk (palette col) C.mu) = X - 3 / 2 := by rw [C.rkm]; unfold row; push_cast; ring
theorem Cast.row1 (C : Cast col) : row X (rk (palette col) C.la) = X - 5 / 2 := by rw [C.rkl]; unfold row; push_cast; ring

/-- **What a follower `i` that moves has read**, with both leaders at home: the followers of the other colour but `i` are on one height `Y`, the others are at most `1/4` under `Y - 1`, and so is `i`; it goes to
`Y - 1` if its leader is there, and else to `Y - 5/4`, or it stops on the way. -/
def Reads (C : Cast col) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) : Prop :=
  ∃ Y, (∀ j, C.Pd j → j ≠ i → (x j).2 = Y) ∧ (∀ k, C.Kd k ∨ k = i → Y - 5 / 4 ≤ (x k).2 ∧ (x k).2 ≤ Y - 1) ∧ (C.third i ≠ i → (x (C.third i)).2 = Y - 1) ∧
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ((v = (x i).2 + β * (Y - 5 / 4 - (x i).2) ∧ (x (C.chief i)).2 ≠ Y - 1) ∨ (v = (x i).2 + β * (Y - 1 - (x i).2) ∧ (x (C.chief i)).2 = Y - 1))

/-- **What a reading says about the heights**: the other colour is exact beside `i`, and the colour of the leaders is at most `1/4` under its row, beside `i`. -/
theorem On.views (hx : On C x) (V : Views col x i a X) : (∀ j, C.Pd j → j ≠ i → (x j).2 = X - 3 / 2) ∧
    ∀ k, C.Kd k → k ≠ i → (i ∈ ({j | C.Kd j → a = C.la} : Set (Fin n))) → -(1 / 4) ≤ (x k).2 - (X - 5 / 2) ∧ (x k).2 - (X - 5 / 2) ≤ 0 := by
  have inn : ∀ {j}, C.Fo j → Foll n (x j).1 := fun h => (hx.inner.2 h).foll
  refine ⟨fun j hj hji => ?_, fun k hk hki ha => ?_⟩
  · obtain ⟨-, h⟩ := V.others j hji (inn hj.1)
    by_contra hne
    obtain ⟨β, p, hp, hpc, -⟩ := h (by rw [C.gap0 hj.2]; intro h; apply hne; linarith)
    rw [C.ld_col (hx.leads.1 hp).1, hj.2] at hpc; exact C.ne hpc.symm
  · have h := V.others k hki (inn hk.1)
    rw [C.gap1 hk.2] at h
    refine ⟨by linarith [(abs_le.1 h.1).1], not_lt.1 fun h0 => ?_⟩
    obtain ⟨β, p, hp, -, ht, hcl, hcl'⟩ := h.2 (by linarith [h0] : (x k).2 + 5 / 2 - X > 0).ne'
    obtain ⟨g, hg, hgk, hlt⟩ := hx.across hk.1 hp.1 (ht.resolve_left fun h => by linarith [h.1]).2
    by_cases hgi : g = i
    · subst hgi
      exact absurd (hcl' ((ha hg).trans hk.2.symm)) (not_le.2 hlt)
    · exact absurd (hcl g hgi (inn hg.1) (hg.2.trans hk.2.symm)) (not_le.2 hlt)

/-- The height of the reader itself, if it takes the colour of the leaders for its own. -/
theorem On.own_view (hx : On C x) (hi : C.Fo i) (V : Views col x i C.la X) : -(1 / 4) ≤ (x i).2 - (X - 5 / 2) ∧ (x i).2 - (X - 5 / 2) ≤ 0 := by
  have h := V.own
  rw [C.row1] at h
  refine ⟨(abs_le.1 h.1).1, not_lt.1 fun h0 => ?_⟩
  obtain ⟨β, p, hp, -, ht, hcl⟩ := h.2 h0.ne'
  obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 (ht.resolve_left fun h => absurd h.1 (not_lt.2 h0.le)).2
  exact absurd (hcl k hki (hx.inner.2 hk.1).foll hk.2) (not_le.2 hlt)

theorem foll_home (hx : On C x) (tm : Team x col e) (hi : C.Fo i) (hT : Turn col x i ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) : z.2 = (x i).2 ∨ Reads C x i z.2 := by
  have inn : ∀ {j}, C.Fo j → Foll n (x j).1 := fun h => (hx.inner.2 h).foll
  have lh : ∀ {β p}, Leads x β p → col p = C.la := fun h => C.ld_col (hx.leads.1 h).1
  rcases SevenLastDown.look_why tm C.odd (inn hi) hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl (by rw [h])
  obtain ⟨pd, kd⟩ := hx.views V
  rcases C.mem a V.mem with rfl | rfl
  · left
    have own : (x i).2 - row X (rk (palette col) C.mu) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h0
      rw [lh hp] at hpc; exact C.ne hpc.symm
    have s0 : s = 0 := by
      rcases hs with ⟨-, ⟨β, p, hp, hpc, -⟩, -⟩ | ⟨-, β, p, hp, hpc, -⟩ | ⟨h, -⟩
      · rw [lh hp] at hpc; exact absurd hpc.symm C.ne
      · rw [lh hp] at hpc; exact absurd hpc.symm C.ne
      · exact h
    rw [hz, s0]; linear_combination (-β) * own
  have own := hx.own_view hi V
  have kd := fun k hk hki => kd k hk hki fun _ => rfl
  have hcl : Leads x (C.bs (C.chief i)) (C.chief i) := hx.leads.2 ⟨C.chief_ld i, rfl⟩
  by_cases hfar : C.third i ≠ i ∧ ¬ |(x i).1 - C.bs i| < |(x (C.third i)).1 - C.bs i|
  · -- `third` is nearer: `i` stays
    left
    obtain ⟨hne, hge⟩ := hfar
    have hk := C.third_kd i
    have lt : |(x (C.third i)).1 - C.bs i| < |(x i).1 - C.bs i| := lt_of_le_of_ne (not_lt.1 hge) fun h => by
      rw [hx.col hi, hx.col hk.1] at h
      exact C.dist_ne hi hk.1 (Ne.symm hne) (C.third_chief i).symm h.symm
    have cl : ∀ β p, Leads x β p → Own β (x i).1 → ¬ ∀ k, k ≠ i → Foll n (x k).1 → col k = C.la → |(x i).1 - β| ≤ |(x k).1 - β| := fun β p hp ho h => by
      obtain ⟨h1, rfl⟩ := hx.leads.1 hp
      rw [(hx.own_iff hi h1).1 ho, C.bs_chief] at h
      exact absurd (h _ hne (inn hk.1) hk.2) (not_le.2 lt)
    have o0 : (x i).2 - row X (rk (palette col) C.la) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, -, ht, h⟩ := V.own.2 h0
      rcases ht with ⟨-, ho⟩ | ⟨h1, -⟩
      · exact cl β p hp ho h
      · rw [C.row1] at h1; linarith [own.2]
    have s0 : s = 0 := by
      rcases hs with ⟨-, ⟨β, p, hp, -, ho, -, h⟩, -⟩ | ⟨-, β, p, hp, -, ho, h⟩ | ⟨h, -⟩
      · exact absurd h (cl β p hp ho)
      · obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 ho
        exact absurd (h k hki (inn hk.1) hk.2) (not_le.2 hlt)
      · exact h
    rw [hz, s0]; linear_combination (-β) * o0
  right
  have nr : C.third i ≠ i → |(x i).1 - C.bs i| < |(x (C.third i)).1 - C.bs i| := fun h => by_contra fun h' => hfar ⟨h, h'⟩
  have ex : C.third i ≠ i → (x (C.third i)).2 = X - 5 / 2 := fun hne => by
    have hk := C.third_kd i
    have h := V.others _ hne (inn hk.1)
    rw [C.gap1 hk.2] at h
    by_contra h0
    obtain ⟨β, p, hp, -, ht, -, hcl⟩ := h.2 (by intro h; apply h0; linarith)
    have h1 := (kd _ hk hne).2
    have ho := (ht.resolve_right fun h => by linarith [h.1]).2
    obtain ⟨hp1, rfl⟩ := hx.leads.1 hp
    have e := (hx.own_iff hk.1 hp1).1 ho
    rw [C.third_chief] at e
    rw [e, C.bs_chief] at hcl
    exact absurd (hcl hk.2.symm) (not_le.2 (nr hne))
  refine ⟨X - 3 / 2, pd, fun k hk => ?_, fun h => by rw [ex h]; ring, β, b0, b1, ?_⟩
  · by_cases hki : k = i
    · rw [hki]; constructor <;> linarith [own.1, own.2]
    · obtain ⟨h1, h2⟩ := kd k (hk.resolve_right hki) hki; constructor <;> linarith
  rw [C.row1] at hz hs
  rcases hs with ⟨rfl, ⟨β', p, hp, -, ho, hne, -⟩, -⟩ | ⟨-, β', p, hp, -, ho, hcl⟩ | ⟨rfl, h | h⟩
  · left
    obtain ⟨h1, rfl⟩ := hx.leads.1 hp
    rw [← (hx.own_iff hi h1).1 ho]
    exact ⟨by rw [hz]; ring, fun h => hne (by rw [h]; ring)⟩
  · obtain ⟨k, hk, hki, hlt⟩ := hx.across hi hp.1 ho
    exact absurd (hcl k hki (inn hk.1) hk.2) (not_le.2 hlt)
  · obtain ⟨β', q, hq, hlt, -⟩ := h
    rw [lh hq] at hlt; exact absurd hlt (lt_irrefl _)
  · right
    refine ⟨by rw [hz]; ring, ?_⟩
    rw [h _ _ hcl (C.ld_col (C.chief_ld i)) fun k _ hkf hk => ?_]
    · ring
    · rw [C.bs_chief]
      exact hx.near hi nr ⟨hx.inner.1 (inner_of tm hkf), hk⟩

/-- All followers are on `A - 5/2`, and both leaders at the same height on their base columns. -/
def Level (C : Cast col) (A : ℝ) (x : Fin n → ℝ × ℝ) : Prop := (∀ f, C.Fo f → (x f).2 = A - 5 / 2) ∧ ∀ q, C.Ld q → x q = (C.bs q, A - 5 / 2)

theorem final_gap (hx : On C x) (hp : C.Ld p) (hI : InFinal n (palette col) (seenBy col x p a) X) :
    (∀ j, C.Pd j → (x j).2 = X - 3 / 2 ∨ (C.chief j = p ∧ ∀ v, C.Pd v → C.chief v = p → |(x j).1 - C.bs p| ≤ |(x v).1 - C.bs p|)) ∧
      (∀ k, C.Kd k → (x k).2 ≤ X - 5 / 2) ∧ ∀ f, C.Fo f → |gap col x X f| ≤ 1 / 4 := by
  have np : ∀ {f}, C.Fo f → f ≠ p := fun hf e => C.ld_not hp (e ▸ hf)
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun f hf => ?_⟩
  · by_contra hne
    obtain ⟨hne, hn⟩ := not_or.1 hne
    apply hn
    obtain ⟨β, q, hq, hc, hcl, hs⟩ := final_off hI (hx.inner.2 hj.1) (np hj.1) (by
      rw [← sub_ne_zero, lev_gap, C.gap0 hj.2]; intro h; apply hne; linarith)
    obtain ⟨hq', rfl⟩ := hx.leads.1 hq
    have hqp : q = p := by
      by_contra h
      rw [ite_eq_right h, C.ld_col hq', hj.2] at hc; exact C.ne hc.symm
    subst hqp
    have hh : C.chief j = q := by
      by_contra h
      obtain ⟨u, -, hu, -, -, hu', -⟩ := C.two hq'
      have h1 := hcl u (np hu.1) (hx.inner.2 hu.1) (hu.2.trans hj.2.symm)
      rw [hx.col hj.1, hx.col hu.1] at h1
      exact absurd h1 (not_le.2 (C.half_lt hu.1 hj.1 hq' hu' h))
    exact ⟨hh, fun v hv _ => hcl v (np hv.1) (hx.inner.2 hv.1) (hv.2.trans hj.2.symm)⟩
  · by_contra hlt
    have e : SevenSeenInside.lev col x k - X = (x k).2 + 5 / 2 - X := by rw [lev_gap, C.gap1 hk.2]
    obtain ⟨β, q, hq, -, hcl, hs⟩ := final_off hI (hx.inner.2 hk.1) (np hk.1) (by
      rw [← sub_ne_zero, e]; intro h; apply hlt; linarith)
    obtain ⟨g, hg, hgk, h⟩ := hx.across hk.1 hq.1 (hs.resolve_left fun h => by linarith [h.1]).2
    exact absurd (hcl g (np hg.1) (hx.inner.2 hg.1) (hg.2.trans hk.2.symm)) (not_le.2 h)
  · have := final_near hI (hx.inner.2 hf) (np hf)
    rwa [lev_gap] at this

/-- In a view of the final phase some follower of the other colour of each half is exactly on its row. -/
theorem final_far (hx : On C x) (hp : C.Ld p) (hI : InFinal n (palette col) (seenBy col x p a) X) (hq : C.Ld q) : ∃ u, C.Pd u ∧ C.chief u = q ∧ (x u).2 = X - 3 / 2 := by
  obtain ⟨h, -, -⟩ := final_gap hx hp hI
  obtain ⟨u, v, hu, hv, huv, cu, cv⟩ := C.two hq
  rcases h u hu with h1 | ⟨h1, h1'⟩
  · exact ⟨u, hu, cu, h1⟩
  rcases h v hv with h2 | ⟨h2, h2'⟩
  · exact ⟨v, hv, cv, h2⟩
  exfalso
  have h3 := le_antisymm (h1' v hv h2) (h2' u hu h1)
  rw [hx.col hu.1, hx.col hv.1, ← h1, C.bs_chief] at h3
  exact C.dist_ne hu.1 hv.1 huv (h1.trans h2.symm) h3

theorem final_step (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H) (ha : a ∈ palette col)
    (hI : InFinal n (palette col) (seenBy col x p a) X) : z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧
      ((x (C.third p)).2 = A - 5 / 2 → (∀ j, C.Pd j → (x j).2 ≤ A - 3 / 2) → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2) := by
  obtain ⟨-, hk, hg⟩ := final_gap hx hp hI
  obtain ⟨u, hu, -, h2⟩ := final_far hx hp hI hp
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x X f = 0 := ⟨u, (hx.inner.2 hu.1).foll, by rw [C.gap0 hu.2, h2]; ring⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm C.odd hl home hT hW ha hI hex
  have F3 := C.third_kd p
  refine ⟨z1, z2 fun β q hq => ⟨_, (hx.inner.2 F3.1).foll, F3.2.trans (C.ld_col (hx.leads.1 hq).1).symm⟩, fun hk3 xP xp => ?_⟩
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero C.n5 C.odd hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  have X0 : X = A := by
    have := hk _ F3
    have := xP u hu
    linarith
  subst X0
  obtain ⟨zt, β, b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm C.odd hl hT hH hW hin ha hI hex
  suffices h : X - 3 / 2 ≤ zt.2 by
    rw [SevenOver.part_snd]; nlinarith
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · show X - 3 / 2 ≤ X; linarith
  · have hf' := hx.inner.1 (inner_of tm hf)
    rcases C.fo_or hf' with h0 | hkf
    · rw [h]; unfold rowOf; rw [h0.2, C.row0]
    · exfalso
      have h1 := hk f hkf
      rcases hF with ⟨ho, hq⟩ | ⟨-, hq⟩
      · have e1 := (hx.own_iff hf' hp).1 ho
        rw [C.third_of hkf.1 hkf.2 (e1.symm.trans (C.chief_of hp).symm)] at hk3
        rw [C.gap1 hkf.2, hk3] at hq; linarith
      · rw [C.gap1 hkf.2] at hq; linarith
  · exact xp
  · rw [h]; linarith

theorem svc_all (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (hI : InService n (palette col) (seenBy col x p a) X) :
    (∀ f, C.Pd f → (x f).2 = X ∨ (x f).2 = X - 3 / 2) ∧ (∀ f, C.Kd f → (x f).2 = X ∨ (x f).2 = X - 5 / 2) ∧ ∀ q, C.Ld q → x q = (C.bs q, X) := by
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have key : ∀ f, C.Fo f → (x f).2 = X ∨ gap col x X f = 0 := fun f hf =>
    SevenLastMono.service_good tm hl hI (hx.inner.2 hf).foll fun β q hq _ => home β q hq
  refine ⟨fun f hf => (key f hf.1).imp_right fun h => ?_, fun f hf => (key f hf.1).imp_right fun h => ?_, fun q hq => ?_⟩
  · rw [C.gap0 hf.2] at h; linarith
  · rw [C.gap1 hf.2] at h; linarith
  · have h := hx.leads.2 ⟨hq, rfl⟩
    exact SevenLastMono.service_home tm hl hI h (home _ _ h)

/-- The heights before a follower of the other colour has gone on from `A - 5/2`. -/
def Band (C : Cast col) (A : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  (∀ j, C.Pd j → A - 5 / 2 ≤ (x j).2 ∧ (x j).2 ≤ A - 3 / 2) ∧ ∀ k, C.Kd k → A - 15 / 4 ≤ (x k).2 ∧ (x k).2 ≤ A - 5 / 2
/-- The heights after the follower `j₀` of the other colour has gone on. -/
def Bent (C : Cast col) (A : ℝ) (x : Fin n → ℝ × ℝ) (j₀ : Fin n) : Prop :=
  (∀ j, C.Pd j → j ≠ j₀ → A - 5 / 2 ≤ (x j).2 ∧ (x j).2 ≤ A - 3 / 2) ∧ (A - 13 / 4 ≤ (x j₀).2 ∧ (x j₀).2 ≤ A - 5 / 2) ∧ ∀ k, C.Kd k → A - 11 / 4 ≤ (x k).2 ∧ (x k).2 ≤ A - 5 / 2

/-- In the band a good view of a leader at home is `Level` or one of a final phase. -/
theorem good_final (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β)
    (hB : Band C A x) (hS : Snd col x p) : Level C A x ∨ ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  obtain ⟨B1, B2⟩ := hB
  have hS' := hS
  obtain ⟨a, ha, -, X, hI | hI⟩ := hS
  swap
  · exact .inr ⟨a, ha, X, hI⟩
  obtain ⟨s1, s2, s3⟩ := svc_all hx tm hp home hI
  by_cases hX : A - 3 / 2 < X
  · right
    have near : ∀ f, Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 := fun f hf => by
      rcases C.fo_or (hx.inner.1 (inner_of tm hf)) with h | h
      · rw [C.gap0 h.2, (s1 f h).resolve_left fun e => by linarith [(B1 f h).2]]; norm_num
      · rw [C.gap1 h.2, (s2 f h).resolve_left fun e => by linarith [(B2 f h).2]]; norm_num
    exact SevenHaltSix.final_of_good tm home near hl hS'
  · left
    have hX := not_lt.1 hX
    have p1 : ∀ f, C.Pd f → (x f).2 = X := fun f h => (s1 f h).resolve_right fun e => by linarith [(B1 f h).1]
    obtain ⟨u, -, hu, -⟩ := C.two hp
    have hX' := (B1 u hu).1
    rw [p1 u hu] at hX'
    have k1 : ∀ f, C.Kd f → (x f).2 = X := fun f h => (s2 f h).resolve_right fun e => by linarith [(B2 f h).1]
    have e : X = A - 5 / 2 := by have := (B2 _ (C.third_kd p)).2; rw [k1 _ (C.third_kd p)] at this; linarith
    subst e
    exact ⟨fun f hf => (C.fo_or hf).elim (p1 f) (k1 f), s3⟩

theorem good_band (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H)
    (hB : Band C A x) (hS : Snd col x p) :
    Level C A x ∨ (z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧ ((x (C.third p)).2 = A - 5 / 2 → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2)) :=
  (good_final hx tm hp home hB hS).imp_right fun ⟨_, ha, _, hI⟩ => by
    obtain ⟨h1, h2, h3⟩ := final_step (A := A) hx tm hp hT home hW ha hI
    exact ⟨h1, h2, fun h => h3 h fun j hj => (hB.1 j hj).2⟩

theorem good_bent (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β) (h0 : C.Pd j) (hB : Bent C A x j) (hS : Snd col x p) : Level C A x := by
  obtain ⟨B1, B0, B2⟩ := hB
  obtain ⟨g, hg, hgj, -⟩ := C.pd_other j
  have hk := C.third_kd p
  have k1 := B2 _ hk
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  swap
  · exfalso
    obtain ⟨-, -, h⟩ := final_gap hx hp hI
    have h1 := h j h0.1
    have h2 := h _ hk.1
    rw [C.gap0 h0.2] at h1
    rw [C.gap1 hk.2] at h2
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  obtain ⟨s1, s2, s3⟩ := svc_all hx tm hp home hI
  have hX : X = A - 5 / 2 := by
    have g1 := B1 g hg hgj
    rcases s1 g hg with h | h <;> rcases s1 j h0 with h' | h' <;> rcases s2 _ hk with h'' | h'' <;> linarith [g1.1, g1.2, B0.1, B0.2, k1.1, k1.2]
  subst hX
  refine ⟨fun f hf => (C.fo_or hf).elim (fun h => ?_) fun h => (s2 f h).resolve_right fun e => by linarith [(B2 f h).1], s3⟩
  refine (s1 f h).resolve_right fun e => ?_
  by_cases hfj : f = j
  · subst hfj; linarith [B0.1]
  · linarith [(B1 f h hfj).1]

/-! ## One half at rest on `A - 5/2` -/

theorem half_final (hx : On C x) (hp : C.Ld p) (hh : ∀ f, C.Fo f → C.chief f = p → (x f).2 = A - 5 / 2) (hq : C.Ld q) : ¬ InFinal n (palette col) (seenBy col x q a) X := fun hI => by
  obtain ⟨-, -, h⟩ := final_gap hx hq hI
  obtain ⟨u, hu, cu, h2⟩ := final_far hx hq hI hp
  have hk := C.third_kd p
  have := h _ hk.1
  rw [C.gap1 hk.2, hh _ hk.1 ((C.third_chief p).trans (C.chief_of hp))] at this
  rw [hh u hu.1 cu] at h2
  linarith [(abs_le.1 this).2]

theorem half_service (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hh : ∀ f, C.Fo f → C.chief f = p → (x f).2 = A - 5 / 2) (h0 : (x p).1 = C.bs p) (low : (x p).2 ≤ A - 5 / 2)
    (hq : C.Ld q) (hI : InService n (palette col) (seenBy col x q a) X) : X = A - 5 / 2 ∧ (x p).2 = A - 5 / 2 := by
  have hlq : Leads x (C.bs q) q := hx.leads.2 ⟨hq, rfl⟩
  have e := SevenLastMono.service_home tm hlq hI (hx.leads.2 ⟨hp, rfl⟩) h0
  have eX : (x p).2 = X := by rw [e]
  have hk := C.third_kd p
  have hck : C.chief (C.third p) = p := (C.third_chief p).trans (C.chief_of hp)
  have h3 := hh _ hk.1 hck
  have hX : (x (C.third p)).2 = X ∨ gap col x X (C.third p) = 0 := SevenLastMono.service_good tm hlq hI (hx.inner.2 hk.1).foll fun β r hr ho => by
    obtain ⟨h1, rfl⟩ := hx.leads.1 hr
    rw [(hx.own_iff hk.1 h1).1 ho, hck]; exact h0
  rcases hX with h | h
  · rw [h3] at h; exact ⟨h.symm, by rw [eX, ← h]⟩
  · rw [C.gap1 hk.2, h3] at h; linarith

/-- A follower of the half at rest stays, and one of the other half does not get under `A - 15/2`. -/
theorem half_foll (hx : On C x) (hc : Settle.Cells x e) (tm : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : C.Ld p) (hh : ∀ f, C.Fo f → C.chief f = p → (x f).2 = A - 5 / 2)
    (h0 : (x p).1 = C.bs p) (low : (x p).2 ≤ A - 5 / 2) (hi : C.Fo i) (hT : Turn col x i ρ z) : (C.chief i = p → z.2 = (x i).2) ∧ (A - 15 / 2 ≤ (x i).2 → A - 15 / 2 ≤ z.2) := by
  have hF : Foll n (x i).1 := (hx.inner.2 hi).foll
  have first : C.chief i = p → z.2 = (x i).2 := fun hip => by
    rcases SevenSeenService.foll_look tm hW hH hF hT with h | home | ⟨b, l, hl, ho, Ξ, k, k1, k2, e, -⟩
    · rw [h]
    · rcases foll_home hx tm hi hT home with h | ⟨Y, h1, h2, -⟩
      · exact h
      · exfalso
        have h3 := (h2 i (.inr rfl)).2
        rw [hh i hi hip] at h3
        obtain ⟨j, hj, hji, hjp⟩ := C.pd_other i
        have := h1 j hj hji
        rw [hh j hj.1 (hjp.trans hip)] at this; linarith
    · exfalso
      obtain ⟨h1, rfl⟩ := hx.leads.1 hl
      have := (hx.own_iff hi h1).1 ho
      rw [hip] at this; subst this
      exact SevenMixed.sig_off hl.1 (tm.onCol hF) ho hF k1 k2 ((congrArg Prod.fst e).symm.trans h0)
  refine ⟨first, fun hx' => ?_⟩
  by_cases hip : C.chief i = p
  · rw [first hip]; exact hx'
  have hκ : ((palette col).card : ℝ) = 2 := by rw [C.card]; norm_num
  rcases SevenMixed.rule_foll C.n5 hc (hx.inner.2 hi) hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · rw [h]; exact hx'
  · exact absurd ⟨h, h'⟩ hW
  · rw [h]; exact hx'
  have hz := h.2.1
  rw [hκ] at hz
  obtain ⟨u, -, hu, -, -, hup, -⟩ := C.two hp
  have hv := C.third_kd p
  have hvp : C.chief (C.third p) = p := (C.third_chief p).trans (C.chief_of hp)
  have huv := C.not_both hu hv
  have Fu := (hx.inner.2 hu.1).foll
  have Fv := (hx.inner.2 hv.1).foll
  rcases SevenLastBadInside.gate tm hW hH hF hT with h | ⟨c, -, hcol, X, hI | hI⟩
  · rw [h]; exact hx'
  · have W : SevenLastBadInside.Two x (A - 5 / 2) u (C.third p) := by
      refine ⟨huv, Fu, Fv, ?_, ?_, ?_⟩
      · exact ⟨C.bs p, C.bs_base p, (hx.own_iff hu.1 hp).2 hup.symm, (hx.own_iff hv.1 hp).2 hvp.symm⟩
      · exact hh u hu.1 hup
      · exact hh _ hv.1 hvp
    have hX := SevenLastBadInside.svc_level tm W (hcol u (fun e => hip (e ▸ hup)) Fu) (hcol _ (fun e => hip (e ▸ hvp)) Fv) (hx.leads.2 ⟨hp, rfl⟩) low hI
    have lf : (rk (palette col) (c i) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    rw [hκ] at lf
    have hl : X - (2 + 1 / 2) ≤ (x i).2 - (x i).2 := by
      rcases hI.2.1 _ (SevenLastBadInside.Shown.mem i) hF with (h1 | h1) | ⟨-, -, -, ⟨h1, -⟩, -⟩
      · have h1 : (x i).2 - (x i).2 = X := h1
        linarith
      · have h1 : (x i).2 - (x i).2 = X - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h1
        linarith
      · have h1 : X - ((rk (palette col) (c i) : ℝ) + 1 / 2) < (x i).2 - (x i).2 := h1
        linarith
    linarith
  · exfalso
    have a1 : |(x u).2 - (x i).2 - row X (rk (palette col) (c u))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem u) Fu).1
    have a2 : |(x (C.third p)).2 - (x i).2 - row X (rk (palette col) (c (C.third p)))| ≤ 1 / 4 := (hI.1 _ (SevenLastBadInside.Shown.mem _) Fv).1
    rw [hcol u (fun e => hip (e ▸ hup)) Fu, hu.2, C.row0, hh u hu.1 hup] at a1
    rw [hcol _ (fun e => hip (e ▸ hvp)) Fv, hv.2, C.row1, hh _ hv.1 hvp] at a2
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).2]

end static

/-! ## Runs -/

variable {δ H α c b b' A : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p q i j f k : Fin w.1.n} {C : Cast w.1.col} {s t u T N J : ℕ}

/-- The place of a leader outside its base. -/
def ox (C : Cast w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (p : Fin w.1.n) : ℝ := offs (C.bs p) (plc r α c t p).1
/-- The target of a leader outside its base. -/
def oy (C : Cast w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (p : Fin w.1.n) : ℝ := offs (C.bs p) (tgt r α c t p).1

/-- The run is open up to `T`, and `C` is its team. -/
structure Op (C : Cast w.1.col) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  on : ∀ t, On C (plc r α c t)

section one_event

variable (O : Op C r α c e b b' l l' T)
include O

theorem Op.lds (t : ℕ) (hp : C.Ld p) : Leads (plc r α c t) (C.bs p) p := (O.on t).leads.2 ⟨hp, rfl⟩

theorem Op.inn (t : ℕ) (hf : C.Fo f) : Inner w.1.n (plc r α c t f).1 := (O.on t).inner.2 hf

theorem Op.side (hp : C.Ld p) : (C.bs p = b ∧ p = l) ∨ (C.bs p = b' ∧ p = l') := O.opn.duo.third (O.lds 0 hp)

theorem Op.team_of (h : ∀ p, C.Ld p → ox C r α c t p ≤ 0) : Team (plc r α c t) w.1.col e :=
  SevenLoosePending.team_le O.opn.duo fun β p hp => by
    obtain ⟨h1, rfl⟩ := (O.on t).leads.1 hp; exact h p h1

/-- **One event of a leader**: it goes on, or it looks from its target; a look without a good view does not lead inwards from `2/5` or less, and not up. -/
theorem Op.lead_ev (t : ℕ) (hp : C.Ld p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox C r α c (t + 1) p = ox C r α c t p + β * (oy C r α c t p - ox C r α c t p) ∧ (plc r α c (t + 1) p).2 = (plc r α c t p).2 + β * ((tgt r α c t p).2 - (plc r α c t p).2) ∧
      oy C r α c (t + 1) p = oy C r α c t p ∧ (tgt r α c (t + 1) p).2 = (tgt r α c t p).2) ∨
    (tgt r α c t p = plc r α c t p ∧ oy C r α c t p = ox C r α c t p ∧ ox C r α c (t + 1) p = ox C r α c t p ∧ (plc r α c (t + 1) p).2 = (plc r α c t p).2 ∧
      Turn w.1.col (plc r α c t) p (δ / α) (tgt r α c (t + 1) p) ∧
      ((¬ ∃ H, HomeX (plc r α c t) H) → ¬ Snd w.1.col (plc r α c t) p → min (2 / 5) (ox C r α c t p) ≤ oy C r α c (t + 1) p ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2)) := by
  have D := O.opn.duo
  rcases D.one t p with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · left
    refine ⟨β, b0, b1, ?_, by rw [e1, SevenOver.part_snd], by unfold oy; rw [e2], by rw [e2]⟩
    unfold ox oy; rw [e1, SevenOver.part_fst, SevenReturns.offs_mix (C.bs_ne p)]
  · right
    refine ⟨e0, by unfold ox oy; rw [e0], by unfold ox; rw [e1], by rw [e1], hT, fun hH hS => ?_⟩
    unfold ox oy
    rcases O.side hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h]
    · exact D.symm.bad_mono hl ⟨hH, hS⟩
    · exact D.bad_mono hl ⟨hH, hS⟩

theorem Op.out_blind (hp : C.Ld p) (h : 0 < ox C r α c t p) (q : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) q := out_not_snd (O.lds t hp) h (C.bs_ne p) q

omit O in
theorem at_base (h : ox C r α c t p = 0) : (plc r α c t p).1 = C.bs p := SevenHaltSix.base_of_offs (C.bs_ne p) h

theorem Op.snd_team (h : Snd w.1.col (plc r α c t) q) : (∀ p, C.Ld p → ox C r α c t p ≤ 0) ∧ Team (plc r α c t) w.1.col e := by
  have h1 : ∀ p, C.Ld p → ox C r α c t p ≤ 0 := fun p hp => not_lt.1 fun h0 => O.out_blind hp h0 q h
  exact ⟨h1, O.team_of h1⟩

theorem Op.home_of (h : ∀ p, C.Ld p → ox C r α c t p = 0) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
  obtain ⟨h1, rfl⟩ := (O.on t).leads.1 hp; exact at_base (h p h1)

/-- **One event of a follower** while the leaders are at home or one of them is outside. -/
theorem Op.foll_ev (ht : t ≤ T) (hi : C.Fo i) (h0 : ∀ p, C.Ld p → 0 ≤ ox C r α c t p) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
    ((tgt r α c t i).2 = (plc r α c t i).2 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧
      ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (Reads C (plc r α c t) i (tgt r α c (t + 1) i).2 ∧ ∀ p, C.Ld p → ox C r α c t p = 0))) := by
  rcases O.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
  · refine .inr ⟨by rw [e0], by rw [e1], ?_⟩
    by_cases ho : ∃ p, C.Ld p ∧ 0 < ox C r α c t p
    · obtain ⟨p, hp, h⟩ := ho
      left; rw [SevenLastMono.out_stay O.opn ht (O.inn t hi) hT (O.lds t hp) h]
    · push Not at ho
      have e : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (ho p hp) (h0 p hp)
      rcases foll_home (O.on t) (O.team_of ho) hi hT (O.home_of e) with h | h
      · exact .inl h
      · exact .inr ⟨h, e⟩

end one_event

/-! ## A leader that leaves a level half -/

/-- **The leader `p` leaves**: the followers of its half rest on `A - 5/2`; its place is not above the home line to `A - 5/2`, and its target is strictly below this line. -/
structure Gone (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  half : ∀ f, C.Fo f → C.chief f = p → (plc r α c t f).2 = A - 5 / 2 ∧ (tgt r α c t f).2 = A - 5 / 2
  low : ∀ f, C.Fo f → A - 15 / 2 ≤ (plc r α c t f).2 ∧ A - 15 / 2 ≤ (tgt r α c t f).2
  out : 0 ≤ ox C r α c t p ∧ 0 ≤ oy C r α c t p
  ht : (plc r α c t p).2 ≤ A - 12 / 5 ∧ (tgt r α c t p).2 ≤ A - 12 / 5
  wx : (plc r α c t p).2 ≤ A - 5 / 2 + ox C r α c t p / 4
  wy : (tgt r α c t p).2 < A - 5 / 2 + oy C r α c t p / 4

theorem Cast.third_half (C : Cast w.1.col) (hp : C.Ld p) : C.Fo (C.third p) ∧ C.chief (C.third p) = p := ⟨(C.third_fo p).1, (C.third_chief p).trans (C.chief_of hp)⟩

/-- Strictly below the line there is no home line and no good view of the leader. -/
theorem Gone.dark (G : Gone C A r α c p t) (O : Op C r α c e b b' l l' T) (hp : C.Ld p) (h : (plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) p := by
  have hx := O.on t
  obtain ⟨k1, k2⟩ := C.third_half hp
  constructor
  · rintro ⟨H, h1, h2, -⟩
    have h3 := h1 _ (O.inn t k1)
    rw [(G.half _ k1 k2).1] at h3
    have h4 := (h2 _ _ (O.lds t hp)).2
    rw [← h3] at h4
    exact absurd h4 h.ne
  · intro hS
    obtain ⟨h1, tm⟩ := O.snd_team hS
    have h0 : ox C r α c t p = 0 := le_antisymm (h1 p hp) G.out.1
    rw [h0] at h
    obtain ⟨a, -, -, X, hI | hI⟩ := hS
    · have := half_service hx tm hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by linarith) hp hI
      linarith [this.2]
    · exact half_final hx hp (fun f hf hfp => (G.half f hf hfp).1) hp hI

theorem Gone.next (G : Gone C A r α c p t) (O : Op C r α c e b b' l l' T) (hp : C.Ld p) (ht : t ≤ T) :
    Gone C A r α c p (t + 1) ∧ ((plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4 → (plc r α c (t + 1) p).2 < A - 5 / 2 + ox C r α c (t + 1) p / 4) := by
  have n5 := O.opn.duo.n5
  have hW := O.opn.no_wait ht
  -- the followers
  have F : ∀ i, C.Fo i → (C.chief i = p → (plc r α c (t + 1) i).2 = A - 5 / 2 ∧ (tgt r α c (t + 1) i).2 = A - 5 / 2) ∧
      (A - 15 / 2 ≤ (plc r α c (t + 1) i).2 ∧ A - 15 / 2 ≤ (tgt r α c (t + 1) i).2) := fun i hi => by
    obtain ⟨l1, l2⟩ := G.low i hi
    rcases O.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨fun h => ?_, mix_up b0 b1 l1 l2, l2⟩
      obtain ⟨h1, h2⟩ := G.half i hi h
      rw [h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      have key : (C.chief i = p → (tgt r α c (t + 1) i).2 = (plc r α c t i).2) ∧ (A - 15 / 2 ≤ (plc r α c t i).2 → A - 15 / 2 ≤ (tgt r α c (t + 1) i).2) := by
        by_cases hH : ∃ H, HomeX (plc r α c t) H
        · obtain ⟨-, -, -, h⟩ := SevenGoodForever.turn_home n5 hT hH (b := 0)
          rw [h (O.inn t hi)]; exact ⟨fun _ => rfl, id⟩
        by_cases ho : ∃ q, C.Ld q ∧ 0 < ox C r α c t q
        · obtain ⟨q, hq, h⟩ := ho
          rw [SevenLastMono.out_stay O.opn ht (O.inn t hi) hT (O.lds t hq) h]; exact ⟨fun _ => rfl, id⟩
        · push Not at ho
          have h0 : ox C r α c t p = 0 := le_antisymm (ho p hp) G.out.1
          exact half_foll (O.on t) (O.opn.duo.cells t) (O.team_of ho) hW hH hp (fun f hf hfp => (G.half f hf hfp).1) (at_base h0) (by have := G.wx; rw [h0] at this; linarith) hi hT
      exact ⟨fun h => ⟨(G.half i hi h).1, (key.1 h).trans (G.half i hi h).1⟩, l1, key.2 l1⟩
  obtain ⟨g1, g2⟩ := G.out
  obtain ⟨t1, t2⟩ := G.ht
  have wx := G.wx
  have wy := G.wy
  rcases O.lead_ev t hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨e0, e0', e1, e2, hT, bad⟩
  · refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1, e3]; exact ⟨mix_up b0 b1 g1 g2, g2⟩
    · rw [e2, e4]; exact ⟨mix_dn b0 b1 t1 t2, t2⟩
    · rw [e1, e2]; nlinarith
    · rw [e3, e4]; exact wy
    · rw [e1, e2]
      have := mix_dn' b0 b1 (sub_neg.2 h) (sub_neg.2 wy)
      linarith
  · have st : (plc r α c t p).2 < A - 5 / 2 + ox C r α c t p / 4 := by rw [← e0', ← e0]; exact wy
    obtain ⟨hH, hS⟩ := G.dark O hp st
    obtain ⟨m1, m2⟩ := bad hH hS
    have y0 : 0 ≤ oy C r α c (t + 1) p := (le_min (by norm_num) g1).trans m1
    refine ⟨⟨fun f hf => (F f hf).1, fun f hf => (F f hf).2, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · rw [e1]; exact ⟨g1, y0⟩
    · rw [e2]; exact ⟨t1, m2.trans t1⟩
    · rw [e1, e2]; exact wx
    · rcases le_or_gt (ox C r α c t p) (2 / 5) with h | h
      · rw [min_eq_right h] at m1; linarith
      · obtain ⟨k1, k2⟩ := C.third_half hp
        rcases SevenLastDown.far_look n5 (O.lds t hp) (C.bs_ne p) hT hW hH (O.inn t k1) h with h' | h'
        · have h' : 2 / 5 < oy C r α c (t + 1) p := h'
          linarith
        · rw [(G.half _ k1 k2).1] at h'; linarith
    · rw [e1, e2]; exact h

theorem dark_ends {F y : ℝ} (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : C.Ld p) (hk : C.Fo k) (S : SevenLastAloneAfter.Dark r α c p F y k s u) (uT : u ≤ T)
    (top : (plc r α c s p).2 ≤ F + (H + 13) ∧ (tgt r α c s p).2 ≤ F + (H + 13)) (hE : r.EpochsBetween (SevenLastAloneAfter.darkEpochs J N) s u) : False := by
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [C.card]; norm_num
  have e : H + 4 * ((palette w.1.col).card : ℝ) + 5 = H + 13 := by rw [hκ]; ring
  rw [← e] at top
  have : ∃ v ≤ u, Over r α c v := by
    rcases O.side hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact SevenLastAloneAfter.dark_over O.opn.duo.symm O.opn.frame hH.symm hN hJ (O.inn 0 hk) S top hE
    · exact SevenLastAloneAfter.dark_over O.opn.duo O.opn.frame hH hN hJ (O.inn 0 hk) S top hE
  obtain ⟨v, h1, h2⟩ := this
  exact O.opn.opn v (h1.trans uT) h2

theorem Gone.ends (G : Gone C A r α c p s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hp : C.Ld p)
    (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ T → Gone C A r α c p τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O hp (by omega)).1
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.opn.duo E p
  have str : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ p).2 < A - 5 / 2 + ox C r α c τ p / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have h := (all v v1 (by omega)).wy
      unfold oy at h; unfold ox
      rw [v3]; rw [v4] at h; exact h
    | succ τ hτ ih => exact fun h => ((all τ (by omega) (by omega)).next O hp (by omega)).2 (ih (by omega))
  obtain ⟨k1, k2⟩ := C.third_half hp
  exact dark_ends (s := v) (u := T) (k := C.third p) (F := A - 15 / 2) (y := A - 5 / 2) O hH hN hJ hp k1
    ⟨fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).1, fun τ a b => ((all τ (by omega) b).dark O hp (str τ a b)).2,
      fun τ a b i hi => ((all τ (by omega) b).low i ((O.on τ).inner.1 hi)).1, fun τ a b => (all τ (by omega) b).half _ k1 k2⟩ le_rfl
    (by have := (all v v1 (by omega)).ht; have := hH.1; constructor <;> linarith) (epochs_earlier (by omega) hE)

/-- **What is known of a leader**: it is at home or outside, place and target; it is on the way outwards, or its target is `2/5` or more outside; it goes down, and it is not above `A`. -/
structure Lead (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 ≤ ox C r α c t p
  aim : min (2 / 5) (ox C r α c t p) ≤ oy C r α c t p
  down : (tgt r α c t p).2 ≤ (plc r α c t p).2
  top : (plc r α c t p).2 ≤ A

theorem Lead.out' (L : Lead C A r α c p t) : 0 ≤ oy C r α c t p := (le_min (by norm_num) L.out).trans L.aim

/-- **All followers at rest on `A - 5/2`, and a home line or a service: over in time.** -/
theorem flat_ends (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hf : ∀ f, C.Fo f → (plc r α c s f).2 = A - 5 / 2 ∧ (tgt r α c s f).2 = A - 5 / 2) (L : ∀ p, C.Ld p → Lead C A r α c p s)
    (h : (∃ H, HomeX (plc r α c s) H) ∨ (Level C A (plc r α c s) ∧ ∃ q, C.Ld q ∧ Snd w.1.col (plc r α c s) q)) (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  have D := O.opn.duo
  have hsT := epochs_le hE
  -- the leaders are on the home line
  have line : ∀ p, C.Ld p → ox C r α c s p ≤ 2 / 5 ∧ (plc r α c s p).2 = A - 5 / 2 + ox C r α c s p / 4 := fun p hp => by
    rcases h with ⟨X, h1, h2, -⟩ | ⟨h, -⟩
    · have hk := (C.third_fo p).1
      have h3 := h1 _ (O.inn s hk)
      rw [(hf _ hk).1] at h3
      obtain ⟨⟨-, h4⟩, h5⟩ := h2 _ _ (O.lds s hp)
      rw [← h3] at h5
      exact ⟨h4, h5⟩
    · have h3 := h.2 p hp
      have h4 : ox C r α c s p = 0 := by unfold ox; rw [h3]; exact offs_base (C.bs_ne p)
      rw [h4, h3]; norm_num
  by_cases hr : ∀ p, C.Ld p → tgt r α c s p = plc r α c s p
  · have all : tgt r α c s = plc r α c s := funext fun j => by
      by_cases hj : C.Fo j
      · exact by_contra fun h => SevenLastManyTrue.height_ne D (O.inn s hj) h ((hf j hj).2.trans (hf j hj).1.symm)
      · exact hr j (C.not_fo hj)
    rcases h with ⟨X, hX⟩ | ⟨-, q, hq, hS⟩
    · refine O.opn.opn s hsT (.inr (.inr ⟨X, ?_, fun f hf' => ?_, fun b l hl => ?_⟩))
      · exact (SevenOver.homeAt_iff (SevenSpan.image_iff (plc r α c s))).2 (by rw [add_zero]; exact hX)
      · show (tgt r α c s f).2 = X
        rw [all]; exact hX.1 f hf'
      · show (0 ≤ offs b (tgt r α c s l).1 ∧ offs b (tgt r α c s l).1 ≤ offs b (plc r α c s l).1) ∧ (tgt r α c s l).2 = X + offs b (tgt r α c s l).1 / 4
        rw [all]
        obtain ⟨⟨h1, -⟩, h2⟩ := hX.2.1 b l hl
        exact ⟨⟨h1, le_rfl⟩, h2⟩
    · rcases SevenLooseHalt.final_or_over D all (O.lds s hq) hS with h | ⟨a, -, X, hI⟩
      · exact O.opn.opn s hsT h
      · exact half_final (O.on s) hq (fun f h _ => (hf f h).1) hq hI
  · push Not at hr
    obtain ⟨p, hp, hne⟩ := hr
    have Lp := L p hp
    obtain ⟨l1, l2⟩ := line p hp
    have a1 := Lp.aim
    rw [min_eq_right l1] at a1
    have a2 := Lp.down
    refine Gone.ends (p := p) (s := s) (A := A) ⟨fun f h _ => hf f h, fun f h => by rw [(hf f h).1, (hf f h).2]; constructor <;> linarith, ⟨Lp.out, Lp.out'⟩, ⟨by linarith, by linarith⟩, l2.le, ?_⟩ O hH hN hJ hp hE
    by_contra hlt
    have hlt := not_lt.1 hlt
    have e1 : (tgt r α c s p).2 = (plc r α c s p).2 := by linarith
    have e2 : oy C r α c s p = ox C r α c s p := by linarith
    exact hne (Prod.ext (SevenReturns.offs_inj (C.bs_ne p) e2) e1)

/-! ## The invariant -/

/-- **The leader `p` is not on a home line to `A - 5/2`, and does not get there**: it is high, or it is lower than `A - 5/2`, or it is more than `2/5` outside, or both leaders are at least `2/5` outside. -/
def Far (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (A - 3 / 2 ≤ (plc r α c t p).2 ∧ A - 3 / 2 ≤ (tgt r α c t p).2) ∨ (plc r α c t p).2 < A - 5 / 2 ∨ (2 / 5 < ox C r α c t p ∧ 2 / 5 < oy C r α c t p) ∨
    ∀ q, C.Ld q → 2 / 5 ≤ ox C r α c t q ∧ 2 / 5 ≤ oy C r α c t q

/-- **The followers before one of the other colour has gone on**: these go down from at most `A - 3/2` to targets anywhere from `A - 5/2` up to below `A - 3/2`; the two others are in their band, and at most
`5/4` under each of them. -/
structure BandAt (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop where
  band : Band C A (plc r α c t)
  aim : ∀ j, C.Pd j → A - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < A - 3 / 2
  sink : ∀ j, C.Pd j → (tgt r α c t j).2 ≤ (plc r α c t j).2
  low : ∀ k j, C.Kd k → C.Pd j → (plc r α c t j).2 - 5 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t j).2 - 5 / 4 ≤ (tgt r α c t k).2

/-- **The followers after `j₀` of the other colour has gone on** from `A - 5/2`. -/
structure BentAt (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (j₀ : Fin w.1.n) : Prop where
  pd : C.Pd j₀
  bent : Bent C A (plc r α c t) j₀
  aim : ∀ j, C.Pd j → j ≠ j₀ → A - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ A - 3 / 2
  sink : ∀ j, C.Pd j → j ≠ j₀ → (tgt r α c t j).2 ≤ (plc r α c t j).2
  aim₀ : A - 13 / 4 ≤ (tgt r α c t j₀).2 ∧ (tgt r α c t j₀).2 ≤ A - 5 / 2
  low : ∀ k, C.Kd k → A - 11 / 4 ≤ (tgt r α c t k).2

/-- **The invariant**, places and targets.  `foll`: the followers.  `kk`: the band of the targets of the two with the colour of the leaders.  `lead`: the leaders.  `g`, `rr`, `tt`: where the leader of a half is
while a follower of this half is on `A - 5/2`, or goes there, or goes on from there. -/
structure Inv (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop where
  foll : BandAt C A r α c t ∨ ∃ j₀, BentAt C A r α c t j₀
  kk : ∀ k, C.Kd k → A - 15 / 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ A - 5 / 2
  lead : ∀ p, C.Ld p → Lead C A r α c p t
  g : ∀ k, C.Kd k → (plc r α c t k).2 = A - 5 / 2 → (plc r α c t (C.chief k)).2 ≤ A - 5 / 2 ∨ Far C A r α c (C.chief k) t
  rr : ∀ k, C.Kd k → (plc r α c t k).2 ≠ A - 5 / 2 → (tgt r α c t k).2 = A - 5 / 2 → (plc r α c t (C.chief k)).2 ≤ A - 5 / 2
  tt : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c t f).2 < A - 5 / 2 → Far C A r α c (C.chief f) t

theorem Inv.kd (I : Inv C A r α c t) (hk : C.Kd k) : A - 15 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ A - 5 / 2 := by
  rcases I.foll with B | ⟨j, B⟩
  · exact B.band.2 k hk
  · have := B.bent.2.2 k hk; exact ⟨by linarith [this.1], this.2⟩

/-- Beside any follower there is one of the other colour in the upper band. -/
theorem Inv.some (I : Inv C A r α c t) (hk : C.Kd k) : ∃ g, C.Pd g ∧ g ≠ k ∧ A - 5 / 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ A - 3 / 2 := by
  rcases I.foll with B | ⟨j, B⟩
  · obtain ⟨g, hg, h, -⟩ := C.pd_other k
    exact ⟨g, hg, h, B.band.1 g hg⟩
  · obtain ⟨g, hg, h, -⟩ := C.pd_other j
    exact ⟨g, hg, C.not_both hg hk, B.bent.1 g hg h⟩

theorem Inv.pd_top (I : Inv C A r α c t) (hj : C.Pd j) : (plc r α c t j).2 ≤ A - 3 / 2 := by
  rcases I.foll with B | ⟨j₀, B⟩
  · exact (B.band.1 j hj).2
  · by_cases h : j = j₀
    · rw [h]; linarith [B.bent.2.1.2]
    · exact (B.bent.1 j hj h).2

theorem Inv.low (I : Inv C A r α c t) (hf : C.Fo f) : A - 15 / 4 ≤ (plc r α c t f).2 := by
  rcases C.fo_or hf with h1 | h1
  · rcases I.foll with B | ⟨j, B⟩
    · linarith [(B.band.1 f h1).1]
    · by_cases hfj : f = j
      · rw [hfj]; linarith [B.bent.2.1.1]
      · linarith [(B.bent.1 f h1 hfj).1]
  · exact (I.kd h1).1

/-- No home line, and no service with all robots on `A - 5/2`. -/
def Calm (C : Cast w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ q, C.Ld q → Snd w.1.col (plc r α c t) q → ¬ Level C A (plc r α c t)

/-- **If the calm ends, the start is over in time.** -/
theorem Inv.stops (I : Inv C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : ¬ Calm C A r α c s)
    (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  have hsT := epochs_le hE
  have h' : (∃ H, HomeX (plc r α c s) H) ∨ (Level C A (plc r α c s) ∧ ∃ q, C.Ld q ∧ Snd w.1.col (plc r α c s) q) := by
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h ⟨h1, fun q hq hS hL => h2 ⟨hL, q, hq, hS⟩⟩
  -- all followers are on `A - 5/2`
  have pl : ∀ f, C.Fo f → (plc r α c s f).2 = A - 5 / 2 := by
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have lev : ∀ f, C.Fo f → (plc r α c s f).2 = X := fun f hf => hX.1 f (O.inn s hf)
      have hk := C.third_kd l
      have k3 := I.kd hk
      obtain ⟨g, hg, -, h1, -⟩ := I.some hk
      rw [lev _ hk.1] at k3
      rw [lev g hg.1] at h1
      intro f hf; rw [lev f hf]; linarith [k3.2]
    · exact hL.1
  have near : ∀ p, C.Ld p → ¬ Far C A r α c p s := fun p hp hZ => by
    have Lp := I.lead p hp
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have h1 : ∀ q, C.Ld q → ox C r α c s q ≤ 2 / 5 ∧ (plc r α c s q).2 = A - 5 / 2 + ox C r α c s q / 4 := fun q hq => by
        obtain ⟨⟨-, h1⟩, h2⟩ := hX.2.1 _ _ (O.lds s hq)
        have hk := (C.third_fo q).1
        have h3 := hX.1 _ (O.inn s hk)
        rw [pl _ hk] at h3
        rw [← h3] at h2; exact ⟨h1, h2⟩
      obtain ⟨a1, a2⟩ := h1 p hp
      have a3 := Lp.out
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · linarith
      · refine O.opn.no_wait hsT ⟨A - 12 / 5, fun b q hq => ?_, fun f hf => ?_⟩
        · obtain ⟨hq', rfl⟩ := (O.on s).leads.1 hq
          obtain ⟨b1, b2⟩ := h1 q hq'
          have e : ox C r α c s q = 2 / 5 := le_antisymm b1 (h q hq').1
          rw [e] at b2
          exact ⟨e, by rw [b2]; ring⟩
        · rw [pl f ((O.on s).inner.1 hf)]; linarith
    · have h1 := hL.2 p hp
      have h2 : ox C r α c s p = 0 := by unfold ox; rw [h1]; exact offs_base (C.bs_ne p)
      have h3 : (plc r α c s p).2 = A - 5 / 2 := by rw [h1]
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · rw [h2] at h; norm_num at h
      · have := (h p hp).1; rw [h2] at this; norm_num at this
  have ta : ∀ f, C.Fo f → (tgt r α c s f).2 = A - 5 / 2 := fun f hf => by
    have le : (tgt r α c s f).2 ≤ A - 5 / 2 := by
      rcases C.fo_or hf with h1 | h1
      · rcases I.foll with B | ⟨j, B⟩
        · rw [← pl f hf]; exact B.sink f h1
        · by_cases hfj : f = j
          · rw [hfj]; exact B.aim₀.2
          · rw [← pl f hf]; exact B.sink f h1 hfj
      · exact (I.kk f h1).2
    exact le_antisymm le (not_lt.1 fun h1 => near _ (C.chief_ld f) (I.tt f hf (pl f hf) h1))
  exact flat_ends O hH hN hJ (fun f hf => ⟨pl f hf, ta f hf⟩) I.lead h' hE

/-- One event of a leader in the calm. -/
theorem Inv.lead_next (I : Inv C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) (hp : C.Ld p) :
    Lead C A r α c p (t + 1) ∧ ((plc r α c t p).2 ≤ A - 5 / 2 → (plc r α c (t + 1) p).2 ≤ A - 5 / 2) ∧
      (((plc r α c t (C.third p)).2 = A - 5 / 2 ∨ ∃ j, BentAt C A r α c t j) → Far C A r α c p t → Far C A r α c p (t + 1)) := by
  have n5 := O.opn.duo.n5
  have hx := O.on t
  have hW := O.opn.no_wait ht
  obtain ⟨hH, hL⟩ := M
  -- what a look does to a leader
  have key : ∀ q, C.Ld q → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox C r α c (t + 1) q = ox C r α c t q + β * (oy C r α c t q - ox C r α c t q) ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) ∧
      oy C r α c (t + 1) q = oy C r α c t q ∧ (tgt r α c (t + 1) q).2 = (tgt r α c t q).2) ∨
      ((ox C r α c (t + 1) q = ox C r α c t q ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 ∧ min (2 / 5) (ox C r α c t q) ≤ oy C r α c (t + 1) q ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∧
        ((((∀ p, C.Ld p → ox C r α c t p = 0) ∧ (((plc r α c t (C.third q)).2 = A - 5 / 2 ∨ ∃ j, BentAt C A r α c t j) → A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2)) ∨
          ((A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2 ∨ (2 / 5 < ox C r α c t q ∧ 2 / 5 < oy C r α c (t + 1) q) ∨ ∀ p, C.Ld p → 2 / 5 ≤ ox C r α c t p) ∧
            (2 / 5 < ox C r α c t q → 2 / 5 < oy C r α c (t + 1) q ∨ (plc r α c t q).2 < A - 5 / 2))))) := fun q hq => by
    rcases O.lead_ev t hq with h | ⟨-, -, e1, e2, hT, bad⟩
    · exact .inl h
    right
    by_cases hS : Snd w.1.col (plc r α c t) q
    · obtain ⟨h1, tm⟩ := O.snd_team hS
      have h0 : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (h1 p hp) (I.lead p hp).out
      have nb : ¬ ∃ j, BentAt C A r α c t j := fun ⟨j, B⟩ => hL q hq hS (good_bent hx tm hq (O.home_of h0) B.pd B.bent hS)
      have B := I.foll.resolve_right nb
      rcases good_band hx tm hq hT (O.home_of h0) hW B.band hS with h | ⟨z1, z2, z3⟩
      · exact absurd h (hL q hq hS)
      · have y0 : oy C r α c (t + 1) q = 0 := by unfold oy; rw [z1]; exact offs_base (C.bs_ne q)
        refine ⟨⟨e1, e2, ?_, z2⟩, .inl ⟨h0, fun h => z3 (h.resolve_right nb)⟩⟩
        rw [y0, h0 q hq]; exact min_le_right _ _
    · obtain ⟨m1, m2⟩ := bad hH hS
      have hk := C.third_kd q
      have k3 := (I.kd hk).2
      refine ⟨⟨e1, e2, m1, m2⟩, .inr ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · rcases SevenLastDown.high_look (R := A) n5 (O.lds t hq) (C.bs_ne q) hT hW hH hS (O.inn t hk.1) k3 hi with h | h | ⟨h, β, j, hne, hj, h', -⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr fun p hp => ?_)
          by_cases hpq : p = q
          · subst hpq; exact h.ge
          · obtain ⟨hj1, rfl⟩ := hx.leads.1 hj
            have e : p = j := by
              rcases O.side hp with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases O.side hq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases O.side hj1 with ⟨-, h3⟩ | ⟨-, h3⟩
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
              · exact h1.trans h3.symm
              · exact absurd (by rw [h2, h3]) hne
              · exact absurd (by rw [h2, h3]) hne
              · exact h1.trans h3.symm
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
            subst e; exact h'.ge
      · rcases SevenLastDown.far_look n5 (O.lds t hq) (C.bs_ne q) hT hW hH (O.inn t hk.1) hi with h | h
        · exact .inl h
        · exact .inr (by linarith)
  have Lp := I.lead p hp
  have l1 := Lp.out
  have l2 := Lp.out'
  have l3 := Lp.aim
  have l4 := Lp.down
  have l5 := Lp.top
  refine ⟨?_, ?_, ?_⟩
  · rcases key p hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨⟨e1, e2, m1, m2⟩, -⟩
    · refine ⟨by rw [e1]; exact mix_up b0 b1 l1 l2, ?_, by rw [e2, e4]; nlinarith, by rw [e2]; exact mix_dn b0 b1 l5 (l4.trans l5)⟩
      rw [e1, e3]
      rcases min_le_iff.1 l3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
    · exact ⟨by rw [e1]; exact l1, by rw [e1]; exact m1, by rw [e2]; exact m2, by rw [e2]; exact l5⟩
  · intro h
    rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
    · rw [e2]; exact mix_dn b0 b1 h (l4.trans h)
    · rw [e2]; exact h
  · intro hcond hZ
    have two : (∀ q, C.Ld q → 2 / 5 ≤ ox C r α c t q) → ∀ q, C.Ld q → 2 / 5 ≤ ox C r α c (t + 1) q ∧ 2 / 5 ≤ oy C r α c (t + 1) q := fun h q hq => by
      have h1 := h q hq
      have h2 : 2 / 5 ≤ oy C r α c t q := by have := (I.lead q hq).aim; rwa [min_eq_left h1] at this
      rcases key q hq with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, -, m1, -⟩, -⟩
      · rw [e1, e3]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
      · rw [min_eq_left h1] at m1; rw [e1]; exact ⟨h1, m1⟩
    rcases hZ with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | z
    · rcases key p hp with ⟨β, b0, b1, -, e2, -, e4⟩ | ⟨⟨e1, e2, -⟩, ⟨-, h⟩ | ⟨h, -⟩⟩
      · left; rw [e2, e4]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
      · left; rw [e2]; exact ⟨z1, h hcond z1⟩
      · rcases h z1 with h | ⟨h, h'⟩ | h
        · left; rw [e2]; exact ⟨z1, h⟩
        · right; right; left; rw [e1]; exact ⟨h, h'⟩
        · right; right; right; exact two h
    · right; left
      rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
      · rw [e2]; exact mix_dn' b0 b1 z1 (l4.trans_lt z1)
      · rw [e2]; exact z1
    · rcases key p hp with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, e2, -⟩, ⟨h, -⟩ | ⟨-, h⟩⟩
      · right; right; left; rw [e1, e3]; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
      · rw [h p hp] at z1; norm_num at z1
      · rcases h z1 with h | h
        · right; right; left; rw [e1]; exact ⟨z1, h⟩
        · right; left; rw [e2]; exact h
    · right; right; right; exact two fun q hq => (z q hq).1

/-- **One event of the followers.**  In the band no follower of the other colour gets a new target, unless one of them, `j`, goes on; and this happens only while the others are still on `A - 3/2`.  After that only
`j` gets new targets. -/
theorem Inv.foll_next (I : Inv C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) :
    (BandAt C A r α c t → (BandAt C A r α c (t + 1) ∧ ∀ j, C.Pd j → (tgt r α c (t + 1) j).2 = (tgt r α c t j).2) ∨
      ((∃ g, C.Pd g ∧ (plc r α c t g).2 = A - 3 / 2) ∧ ∃ j, BentAt C A r α c (t + 1) j ∧ ∀ i, C.Pd i → i ≠ j → (tgt r α c (t + 1) i).2 = (tgt r α c t i).2)) ∧
    ∀ j, BentAt C A r α c t j → BentAt C A r α c (t + 1) j ∧ ∀ i, C.Pd i → i ≠ j → (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 := by
  have ev := fun i (hi : C.Fo i) => O.foll_ev ht hi fun p hp => (I.lead p hp).out
  have kx := fun k (hk : C.Kd k) => I.kd hk
  constructor
  · rintro ⟨⟨B1, B2⟩, hy, hs, hk⟩
    by_cases hR : ∃ j, C.Pd j ∧ (tgt r α c t j).2 = (plc r α c t j).2 ∧ (plc r α c (t + 1) j).2 = (plc r α c t j).2 ∧ Reads C (plc r α c t) j (tgt r α c (t + 1) j).2
    · -- `j` goes on from `A - 5/2`
      right
      obtain ⟨j, hj, e0, e1, Y, y1, y2, -, β, b0, b1, hv⟩ := hR
      have hjY := y2 j (.inr rfl)
      obtain ⟨g, hg, hgj, -⟩ := C.pd_other j
      have b1j := (B1 j hj).1
      have hY : Y = A - 3 / 2 := by have := (B1 g hg).2; rw [y1 g hg hgj] at this; linarith [hjY.2]
      subst hY
      have ej : (plc r α c t j).2 = A - 5 / 2 := by linarith [hjY.2]
      have oth : ∀ i, C.Pd i → i ≠ j → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2)) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 := fun i hi hij => by
        have h1 := y1 i hi hij
        have h2 := (hy i hi).2
        rcases ev i hi.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, -⟩
        · exact ⟨⟨β, b0, b1, e1⟩, e2⟩
        · rw [h1] at e; exact absurd e h2.ne
      refine ⟨⟨g, hg, y1 g hg hgj⟩, j, ⟨hj, ⟨fun i hi hij => ?_, by rw [e1, ej]; constructor <;> linarith, fun k hk' => ?_⟩, fun i hi hij => ?_, fun i hi hij => ?_, ?_, fun k hk' => ?_⟩, fun i hi hij => (oth i hi hij).2⟩
      · obtain ⟨⟨β, b0, b1, h⟩, -⟩ := oth i hi hij
        rw [h]; exact ⟨mix_up b0 b1 (B1 i hi).1 (hy i hi).1, mix_dn b0 b1 (B1 i hi).2 (hy i hi).2.le⟩
      · have h2 := hk k g hk' hg
        rw [y1 g hg hgj] at h2
        have h3 := (I.kk k hk').2
        have h1 := y2 k (.inl hk')
        rcases ev k hk'.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact ⟨mix_up b0 b1 (by linarith) (by linarith [h2.2]), mix_dn b0 b1 (kx k hk').2 h3⟩
        · rw [e1]; exact ⟨by linarith, (kx k hk').2⟩
      · rw [(oth i hi hij).2]; exact ⟨(hy i hi).1, (hy i hi).2.le⟩
      · obtain ⟨⟨β, b0, b1, h⟩, h'⟩ := oth i hi hij
        rw [h, h']; exact mix_up b0 b1 (hs i hi) le_rfl
      · rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv, ej]
        · exact ⟨mix_up b0 b1 (by linarith) (by linarith), mix_dn b0 b1 (by linarith) (by linarith)⟩
        · exact ⟨mix_up b0 b1 (by linarith) (by linarith), mix_dn b0 b1 (by linarith) (by linarith)⟩
      · have h1 := y2 k (.inl hk')
        have h2 := hk k g hk' hg
        rw [y1 g hg hgj] at h2
        rcases ev k hk'.1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y', z1, -⟩, -⟩⟩
        · rw [e2]; linarith [h2.2]
        · rw [e2]; linarith
        · exfalso
          have a1 := z1 j hj (C.not_both hj hk')
          have a2 := z1 g hg (C.not_both hg hk')
          rw [y1 g hg hgj] at a2
          rw [ej] at a1; linarith
    · left
      push Not at hR
      have P : ∀ j, C.Pd j → ((A - 5 / 2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2) ∧ (tgt r α c t j).2 ≤ (plc r α c (t + 1) j).2) ∧ (tgt r α c (t + 1) j).2 = (tgt r α c t j).2 := fun j hj => by
        have h1 := hy j hj
        have h2 := (B1 j hj).1
        have h3 := hs j hj
        rcases ev j hj.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
        · rw [e1, e2]; exact ⟨⟨⟨mix_up b0 b1 h2 h1.1, mix_dn b0 b1 le_rfl h3⟩, mix_up b0 b1 h3 le_rfl⟩, rfl⟩
        · rw [e1, e2, e]; exact ⟨⟨⟨h2, le_rfl⟩, le_rfl⟩, rfl⟩
        · exact absurd h (hR j hj e e1)
      have K : ∀ k, C.Kd k → (∀ j, C.Pd j → (plc r α c t j).2 - 5 / 4 ≤ (plc r α c (t + 1) k).2 ∧ (plc r α c t j).2 - 5 / 4 ≤ (tgt r α c (t + 1) k).2) ∧
          A - 15 / 4 ≤ (plc r α c (t + 1) k).2 ∧ (plc r α c (t + 1) k).2 ≤ A - 5 / 2 := fun k hk' => by
        obtain ⟨a1, a2⟩ := B2 k hk'
        obtain ⟨a3, a4⟩ := I.kk k hk'
        rcases ev k hk'.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2⟩
        · rw [e1, e2]
          exact ⟨fun j hj => ⟨mix_up b0 b1 (hk k j hk' hj).1 (hk k j hk' hj).2, (hk k j hk' hj).2⟩, mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 a4⟩
        · rw [e1]
          refine ⟨fun j hj => ⟨(hk k j hk' hj).1, ?_⟩, a1, a2⟩
          rcases e2 with e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩
          · rw [e2]; exact (hk k j hk' hj).1
          · rw [z1 j hj (C.not_both hj hk')]
            have z3 := z2 k (.inr rfl)
            rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> exact mix_up b0 b1 z3.1 (by linarith)
      refine ⟨⟨⟨fun j hj => ⟨(P j hj).1.1.1, (P j hj).1.1.2.trans (B1 j hj).2⟩, fun k hk' => (K k hk').2⟩, fun j hj => by rw [(P j hj).2]; exact hy j hj, fun j hj => by rw [(P j hj).2]; exact (P j hj).1.2,
        fun k j hk' hj => ?_⟩, fun j hj => (P j hj).2⟩
      have h1 := (P j hj).1.1.2
      have h2 := (K k hk').1 j hj
      constructor <;> linarith [h2.1, h2.2]
  · rintro j₀ ⟨h0, ⟨B1, B0, B2⟩, hy, hs, hy0, hk⟩
    obtain ⟨g, hg, hgj, -⟩ := C.pd_other j₀
    have P : ∀ j, C.Pd j → j ≠ j₀ → ((A - 5 / 2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ A - 3 / 2) ∧ (tgt r α c t j).2 ≤ (plc r α c (t + 1) j).2) ∧ (tgt r α c (t + 1) j).2 = (tgt r α c t j).2 := fun j hj hjj => by
      obtain ⟨b1', b2'⟩ := B1 j hj hjj
      rcases ev j hj.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨⟨Y, z1, z2, -⟩, -⟩⟩
      · rw [e1, e2]; exact ⟨⟨⟨mix_up b0 b1 b1' (hy j hj hjj).1, mix_dn b0 b1 b2' (hy j hj hjj).2⟩, mix_up b0 b1 (hs j hj hjj) le_rfl⟩, rfl⟩
      · rw [e1, e2, e]; exact ⟨⟨⟨b1', b2'⟩, le_rfl⟩, rfl⟩
      · exfalso
        have a1 := z1 j₀ h0 (Ne.symm hjj)
        have a2 := (z2 j (.inr rfl)).2
        linarith [B0.2]
    refine ⟨⟨h0, ⟨fun j hj hjj => (P j hj hjj).1.1, ?_, fun k hk' => ?_⟩, fun j hj hjj => by rw [(P j hj hjj).2]; exact hy j hj hjj, fun j hj hjj => by rw [(P j hj hjj).2]; exact (P j hj hjj).1.2, ?_, fun k hk' => ?_⟩,
      fun i hi hij => (P i hi hij).2⟩
    · rcases ev j₀ h0.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · rw [e1]; exact ⟨mix_up b0 b1 B0.1 hy0.1, mix_dn b0 b1 B0.2 hy0.2⟩
      · rw [e1]; exact B0
    · rcases ev k hk'.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · rw [e1]; exact ⟨mix_up b0 b1 (B2 k hk').1 (hk k hk'), mix_dn b0 b1 (B2 k hk').2 (I.kk k hk').2⟩
      · rw [e1]; exact B2 k hk'
    · rcases ev j₀ h0.1 with ⟨β, b0, b1, -, e2⟩ | ⟨e, -, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
      · rw [e2]; exact hy0
      · rw [e2]; exact B0
      · have a1 := z1 g hg hgj
        have a2 := B1 g hg hgj
        rw [a1] at a2
        have hk3 := C.third_kd j₀
        have a3 := z2 _ (.inl hk3)
        have a4 := (B2 _ hk3).1
        rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
        · exact ⟨mix_up b0 b1 B0.1 (by linarith), mix_dn b0 b1 B0.2 (by linarith)⟩
        · exact ⟨mix_up b0 b1 B0.1 (by linarith), mix_dn b0 b1 B0.2 (by linarith)⟩
    · rcases ev k hk'.1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y, z1, z2, -⟩, -⟩⟩
      · rw [e2]; exact hk k hk'
      · rw [e2]; exact (B2 k hk').1
      · exfalso
        have a1 := z1 j₀ h0 (C.not_both h0 hk')
        have a2 := (z2 k (.inr rfl)).2
        linarith [B0.2, (B2 k hk').1]

/-- **The invariant lasts as long as the calm.** -/
theorem Inv.next (I : Inv C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) : Inv C A r α c (t + 1) := by
  have L := fun p (hp : C.Ld p) => I.lead_next O ht M hp
  have ev := fun i (hi : C.Fo i) => O.foll_ev ht hi fun p hp => (I.lead p hp).out
  have kx := fun k (hk : C.Kd k) => I.kd hk
  have F : BandAt C A r α c (t + 1) ∨ ∃ j₀, BentAt C A r α c (t + 1) j₀ := by
    obtain ⟨F1, F2⟩ := I.foll_next O ht
    rcases I.foll with B | ⟨j, B⟩
    · exact (F1 B).imp And.left fun h => h.2.imp fun _ h => h.1
    · exact .inr ⟨j, (F2 j B).1⟩
  -- a follower that goes on from `A - 5/2`
  have on : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c (t + 1) f).2 < A - 5 / 2 → Reads C (plc r α c t) f (tgt r α c (t + 1) f).2 →
      Far C A r α c (C.chief f) t ∧ (plc r α c t (C.third f)).2 = A - 5 / 2 := fun f hf hx hlt ⟨Y, z1, z2, z3, β, b0, b1, hv⟩ => by
    have a1 := (z2 f (.inr rfl)).2
    rw [hx] at a1
    have hY : Y = A - 3 / 2 := by
      obtain ⟨g, hg, hgf, -⟩ := C.pd_other f
      have a2 := z1 g hg hgf
      have a3 := I.pd_top hg
      linarith
    subst hY
    have k3 : (plc r α c t (C.third f)).2 = A - 5 / 2 := by
      by_cases h : C.third f = f
      · rw [h]; exact hx
      · rw [z3 h]; ring
    refine ⟨?_, k3⟩
    have ne : (plc r α c t (C.chief f)).2 ≠ A - 5 / 2 := by
      rcases hv with ⟨-, h⟩ | ⟨hv, -⟩
      · intro h'; apply h; rw [h']; ring
      · exfalso
        have : (tgt r α c (t + 1) f).2 = A - 5 / 2 := by rw [hv, hx]; ring
        exact absurd this hlt.ne
    have := I.g _ (C.third_kd f) k3
    rw [C.third_chief] at this
    rcases this with h | h
    · exact .inr (.inl (lt_of_le_of_ne h ne))
    · exact h
  have c3 : ∀ {k}, C.Kd k → C.third (C.chief k) = k := fun hk => C.third_of hk.1 hk.2 (C.chief_of (C.chief_ld _)).symm
  refine ⟨F, fun k hk => ?_, fun p hp => (L p hp).1, fun k hk hx => ?_, fun k hk hx hy => ?_, fun f hf hx hy => ?_⟩
  · obtain ⟨a1, a2⟩ := I.kk k hk
    obtain ⟨a3, a4⟩ := kx k hk
    rcases ev k hk.1 with ⟨β, b0, b1, -, e2⟩ | ⟨-, -, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
    · rw [e2]; exact ⟨a1, a2⟩
    · rw [e2]; exact ⟨a3, a4⟩
    · obtain ⟨g, hg, hgk, h1, h2⟩ := I.some hk
      rw [z1 g hg hgk] at h1 h2
      rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
      · exact ⟨mix_up b0 b1 a3 (by linarith), mix_dn b0 b1 a4 (by linarith)⟩
      · exact ⟨mix_up b0 b1 a3 (by linarith), mix_dn b0 b1 a4 (by linarith)⟩
  · obtain ⟨-, l2, l3⟩ := L _ (C.chief_ld k)
    rw [c3 hk] at l3
    have a2 := (I.kk k hk).2
    have a4 := (kx k hk).2
    by_cases h : (plc r α c t k).2 = A - 5 / 2
    · exact (I.g k hk h).imp l2 (l3 (.inl h))
    · left
      apply l2
      refine I.rr k hk h ?_
      rcases ev k hk.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · by_contra h'
        have := mix_dn' b0 b1 (lt_of_le_of_ne a4 h) (lt_of_le_of_ne a2 h')
        rw [← e1, hx] at this; exact lt_irrefl _ this
      · rw [e1] at hx; exact absurd hx h
  · have l2 := (L _ (C.chief_ld k)).2.1
    apply l2
    have a4 := (kx k hk).2
    rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
    · rw [e2] at hy
      refine I.rr k hk (fun h => hx ?_) hy
      rw [e1, h, hy]; ring
    · rw [e1] at hx; rw [e2] at hy; exact absurd hy hx
    · rw [e1] at hx
      have lt := lt_of_le_of_ne a4 hx
      obtain ⟨g, hg, hgk, -, hY⟩ := I.some hk
      rw [z1 g hg hgk] at hY
      rcases hv with ⟨hv, -⟩ | ⟨hv, e⟩
      · rw [hv] at hy
        have := mix_dn' b0 b1 lt (show Y - 5 / 4 < A - 5 / 2 by linarith)
        rw [hy] at this; exact absurd this (lt_irrefl _)
      · rw [e]; linarith
  · have l3 := (L _ (C.chief_ld f)).2.2
    rw [C.third_eq (C.chief_of (C.chief_ld f))] at l3
    rcases ev f hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      have both : (plc r α c t f).2 ≤ A - 5 / 2 ∧ (C.Kd f ∨ ∃ j, BentAt C A r α c t j) := by
        rcases C.fo_or hf with h1 | h1
        · rcases I.foll with B | ⟨j, B⟩
          · exact absurd hy (not_lt.2 (B.aim f h1).1)
          · refine ⟨?_, .inr ⟨j, B⟩⟩
            by_cases hfj : f = j
            · rw [hfj]; exact B.bent.2.1.2
            · exact absurd hy (not_lt.2 (B.aim f h1 hfj).1)
        · exact ⟨(kx f h1).2, .inl h1⟩
      have hx' : (plc r α c t f).2 = A - 5 / 2 := by
        by_contra h
        have := mix_dn' b0 b1 (lt_of_le_of_ne both.1 h) hy
        rw [← e1, hx] at this; exact lt_irrefl _ this
      refine l3 (both.2.imp_left fun h1 => ?_) (I.tt f hf hx' hy)
      rw [C.third_kk h1]; exact hx'
    · rw [e1] at hx; rw [e2, hx] at hy; exact absurd hy (lt_irrefl _)
    · rw [e1] at hx
      obtain ⟨h1, h2⟩ := on f hf hx hy h
      exact l3 (.inl h2) h1

/-! ## The end -/

/-- In the band, two views of a final phase, one of each leader, show all followers of the other colour on one height, if these did not move in between. -/
theorem two_finals {x x' : Fin w.1.n → ℝ × ℝ} {a a' : Fin w.1.m} {X X' : ℝ} (hx : On C x) (hx' : On C x') (hp : C.Ld p) (hq : C.Ld q) (hpq : p ≠ q)
    (same : ∀ j, C.Pd j → (x j).2 = (x' j).2) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col x p a) X) (hI' : InFinal w.1.n (palette w.1.col) (seenBy w.1.col x' q a') X') :
    ∀ j, C.Pd j → (x j).2 = X - 3 / 2 := fun j hj => by
  obtain ⟨u, hu, cu, h1⟩ := final_far hx hp hI hp
  have own : ∀ i, C.Pd i → C.chief i = p → (x i).2 = X' - 3 / 2 := fun i hi hc => by
    rw [same i hi]
    exact ((final_gap hx' hq hI').1 i hi).resolve_right fun h => hpq (hc.symm.trans h.1)
  have e : X = X' := by have := own u hu cu; linarith
  rcases (final_gap hx hp hI).1 j hj with h | ⟨h, -⟩
  · exact h
  · rw [own j hj h, e]

/-- **From the invariant the start is over in time.** -/
theorem Inv.ends (I : Inv C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.opn.duo
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [C.card]; norm_num
  obtain ⟨u, ⟨u', E₁, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨m, ⟨m', E₂, hm⟩, hE⟩ := epochs_add 1 hE
  have hm : m' ≤ m := hm
  obtain ⟨T', E₃, E₄⟩ := epochs_add _ hE
  have hT := epochs_le E₄
  have hmT := epochs_le E₃
  have su : s ≤ u' := E₁.1
  have um : u ≤ m' := E₂.1
  have calm : ∀ {τ}, τ ≤ T' → Inv C A r α c τ → Calm C A r α c τ := fun hτ I => by
    by_contra h; exact I.stops O hH hN hJ h (epochs_earlier hτ E₄)
  have inv : ∀ τ, s ≤ τ → τ ≤ T' → Inv C A r α c τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (calm (by omega) (ih (by omega)))
  have cal : ∀ τ, s ≤ τ → τ ≤ T' → Calm C A r α c τ := fun τ h1 h2 => calm h2 (inv τ h1 h2)
  have h0H := hH.1
  -- a follower at rest and a leader without good views: over
  have dark : ∀ v q k, u ≤ v → v ≤ m → C.Ld q → C.Fo k → (∀ τ, v ≤ τ → τ ≤ T' → (plc r α c τ k).2 = (plc r α c v k).2 ∧ (tgt r α c τ k).2 = (plc r α c v k).2) →
      (∀ τ, v ≤ τ → τ ≤ T' → Snd w.1.col (plc r α c τ) q → Level C A (plc r α c τ)) → False := fun v q k uv vm hq hk hr hs => by
    have Lp := (inv v (by omega) (by omega)).lead q hq
    exact dark_ends (s := v) (u := T') (p := q) (k := k) (F := A - 15 / 4) (y := (plc r α c v k).2) O hH hN hJ hq hk
      ⟨fun τ a b => (cal τ (by omega) b).1, fun τ a b hS => (cal τ (by omega) b).2 q hq hS (hs τ a b hS),
        fun τ a b i hi => (inv τ (by omega) b).low ((O.on τ).inner.1 hi), hr⟩ hT
      (by have := Lp.top; have := Lp.down; constructor <;> linarith) (epochs_earlier vm (epochs_fewer E₃ (by omega)))
  have hom : ∀ τ, s ≤ τ → τ ≤ T' → ∀ {q}, Snd w.1.col (plc r α c τ) q → Team (plc r α c τ) w.1.col e ∧ ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β := fun τ a b q hS => by
    obtain ⟨h1, tm⟩ := O.snd_team hS
    exact ⟨tm, O.home_of fun p hp => le_antisymm (h1 p hp) ((inv τ a b).lead p hp).out⟩
  -- the first look of each follower, and what it does up to then
  choose v v1 v2 v3 v4 v5 using fun i => SevenLooseCut.next_look D E₁ i
  have track : ∀ τ i, s ≤ τ → (tgt r α c τ i).2 = (tgt r α c s i).2 → (v i ≤ τ → (plc r α c τ i).2 = (tgt r α c s i).2) → v i ≤ τ + 1 → (plc r α c (τ + 1) i).2 = (tgt r α c s i).2 := by
    intro τ i _ h1 h2 h3
    rcases h3.eq_or_lt with h | h
    · rw [← h, v4]
    · have h2 := h2 (by omega)
      rcases D.one τ i with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd, h1, h2]; ring
      · rw [e1, h2]
  have track₀ : ∀ i, v i ≤ s → (plc r α c s i).2 = (tgt r α c s i).2 := fun i h => by
    have e : v i = s := le_antisymm h (v1 i)
    have := v4 i; rw [e] at this; rw [this]
  let G : ℕ → Fin w.1.n → Prop := fun τ i => (tgt r α c τ i).2 = (tgt r α c s i).2 ∧ (v i ≤ τ → (plc r α c τ i).2 = (tgt r α c s i).2)
  have state : ∀ τ, s ≤ τ → τ ≤ T' → (BandAt C A r α c τ ∧ ∀ i, C.Pd i → G τ i) ∨ ∃ j, BentAt C A r α c τ j ∧ ∀ i, C.Pd i → i ≠ j → G τ i := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I.foll.imp (fun B => ⟨B, fun i _ => ⟨rfl, track₀ i⟩⟩) fun ⟨j, B⟩ => ⟨j, B, fun i _ _ => ⟨rfl, track₀ i⟩⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨F1, F2⟩ := (inv τ hτ (by omega)).foll_next O (by omega)
      rcases ih (by omega) with ⟨B, g⟩ | ⟨j, B, g⟩
      · rcases F1 B with ⟨B', g'⟩ | ⟨-, j, B', g'⟩
        · exact .inl ⟨B', fun i hi => ⟨(g' i hi).trans (g i hi).1, track τ i hτ (g i hi).1 (g i hi).2⟩⟩
        · exact .inr ⟨j, B', fun i hi hij => ⟨(g' i hi hij).trans (g i hi).1, track τ i hτ (g i hi).1 (g i hi).2⟩⟩
      · obtain ⟨B', g'⟩ := F2 j B
        exact .inr ⟨j, B', fun i hi hij => ⟨(g' i hi hij).trans (g i hi hij).1, track τ i hτ (g i hi hij).1 (g i hi hij).2⟩⟩
  have late : ∀ {τ i}, u ≤ τ → G τ i → (plc r α c τ i).2 = (tgt r α c s i).2 ∧ (tgt r α c τ i).2 = (tgt r α c s i).2 := fun h g => ⟨g.2 (by have := v2 ‹_›; omega), g.1⟩
  rcases state u (by omega) (by omega) with ⟨Bu, gu⟩ | ⟨j, Bu, gu⟩
  swap
  · -- one of the other colour has gone on
    have bent : ∀ τ, u ≤ τ → τ ≤ T' → BentAt C A r α c τ j ∧ ∀ i, C.Pd i → i ≠ j → G τ i := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨Bu, gu⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨B, g⟩ := ih (by omega)
        obtain ⟨B', g'⟩ := ((inv τ (by omega) (by omega)).foll_next O (by omega)).2 j B
        exact ⟨B', fun i hi hij => ⟨(g' i hi hij).trans (g i hi hij).1, track τ i (by omega) (g i hi hij).1 (g i hi hij).2⟩⟩
    obtain ⟨g, hg, hgj, -⟩ := C.pd_other j
    refine dark u (C.chief l) g le_rfl (by omega) (C.chief_ld l) hg.1 (fun τ a b => ?_) fun τ a b hS => ?_
    · have h1 := late a ((bent τ a b).2 g hg hgj)
      have h2 := late le_rfl (gu g hg hgj)
      rw [h2.1]; exact h1
    · obtain ⟨tm, ho⟩ := hom τ (by omega) b hS
      exact good_bent (O.on τ) tm (C.chief_ld l) ho Bu.pd (bent τ a b).1.bent hS
  -- from `u` on the followers of the other colour rest, all below `A - 3/2`
  have band : ∀ τ, u ≤ τ → τ ≤ T' → BandAt C A r α c τ ∧ ∀ i, C.Pd i → G τ i := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨Bu, gu⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨B, g⟩ := ih (by omega)
      rcases ((inv τ (by omega) (by omega)).foll_next O (by omega)).1 B with ⟨B', g'⟩ | ⟨⟨i, hi, h1⟩, -⟩
      · exact ⟨B', fun i hi => ⟨(g' i hi).trans (g i hi).1, track τ i (by omega) (g i hi).1 (g i hi).2⟩⟩
      · have h2 := late hτ (g i hi)
        have h3 := (B.aim i hi).2
        rw [h2.2, ← h2.1, h1] at h3; exact absurd h3 (lt_irrefl _)
  have fix : ∀ τ, u ≤ τ → τ ≤ T' → ∀ i, C.Pd i → (plc r α c τ i).2 = (tgt r α c s i).2 ∧ (tgt r α c τ i).2 = (tgt r α c s i).2 := fun τ a b i hi => late a ((band τ a b).2 i hi)
  have good : ∀ τ, u ≤ τ → τ ≤ T' → ∀ q, C.Ld q → Snd w.1.col (plc r α c τ) q → Level C A (plc r α c τ) ∨ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) q a) X :=
    fun τ a b q hq hS => by
      obtain ⟨tm, ho⟩ := hom τ (by omega) b hS
      exact good_final (O.on τ) tm hq ho (band τ a b).1.band hS
  by_cases hall : ∃ Ξ, ∀ i, C.Pd i → (tgt r α c s i).2 = Ξ - 3 / 2
  swap
  · -- they rest on different heights: one of the leaders never has a good view
    have blind : ∃ q, C.Ld q ∧ ∀ τ, u ≤ τ → τ ≤ T' → Snd w.1.col (plc r α c τ) q → Level C A (plc r α c τ) := by
      by_contra hno
      push Not at hno
      have hl : C.Ld l := ((O.on 0).leads.1 (D.lead 0)).1
      have hl' : C.Ld l' := ((O.on 0).leads.1 (D.lead' 0)).1
      have hne : l ≠ l' := fun h => by
        have h1 := ((O.on 0).leads.1 (D.lead 0)).2
        have h2 := ((O.on 0).leads.1 (D.lead' 0)).2
        rw [← h, ← h1] at h2; exact D.ne h2.symm
      obtain ⟨τ, a, b1, hS, hL⟩ := hno l hl
      obtain ⟨τ', a', b1', hS', hL'⟩ := hno l' hl'
      obtain ⟨_, -, X, hI⟩ := (good τ a b1 l hl hS).resolve_left hL
      obtain ⟨_, -, X', hI'⟩ := (good τ' a' b1' l' hl' hS').resolve_left hL'
      refine hall ⟨X, fun i hi => ?_⟩
      rw [← (fix τ a b1 i hi).1]
      exact two_finals (O.on τ) (O.on τ') hl hl' hne (fun j hj => by rw [(fix τ a b1 j hj).1, (fix τ' a' b1' j hj).1]) hI hI' i hi
    obtain ⟨q, hq, hb⟩ := blind
    obtain ⟨g, hg, -⟩ := C.pd_other l
    refine dark u q g le_rfl (by omega) hq hg.1 (fun τ a b => ?_) hb
    rw [(fix u le_rfl (by omega) g hg).1]; exact fix τ a b g hg
  -- they rest on one height `Ξ - 3/2`
  obtain ⟨Ξ, hΞ⟩ := hall
  have hP : ∀ τ, u ≤ τ → τ ≤ T' → ∀ i, C.Pd i → (plc r α c τ i).2 = Ξ - 3 / 2 := fun τ a b i hi => (fix τ a b i hi).1.trans (hΞ i hi)
  obtain ⟨g₀, hg₀, -⟩ := C.pd_other l
  have Ξb : A - 1 ≤ Ξ ∧ Ξ ≤ A := by
    have h1 := Bu.aim g₀ hg₀
    rw [(fix u le_rfl (by omega) g₀ hg₀).2, hΞ g₀ hg₀] at h1
    constructor <;> linarith [h1.1, h1.2]
  -- a look of a follower with the colour of the leaders
  have quiet : ∀ τ, u ≤ τ → τ ≤ T' → ∀ k, C.Kd k →
      (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (τ + 1) k).2 = (plc r α c τ k).2 + β * ((tgt r α c τ k).2 - (plc r α c τ k).2) ∧ (tgt r α c (τ + 1) k).2 = (tgt r α c τ k).2) ∨
      ((tgt r α c τ k).2 = (plc r α c τ k).2 ∧ (plc r α c (τ + 1) k).2 = (plc r α c τ k).2 ∧
        ((tgt r α c (τ + 1) k).2 = (plc r α c τ k).2 ∨ ((plc r α c τ k).2 ≤ Ξ - 5 / 2 ∧ (tgt r α c (τ + 1) k).2 ≤ Ξ - 5 / 2))) := fun τ a b k hk => by
    rcases O.foll_ev (b.trans hT) hk.1 fun p hp => ((inv τ (by omega) b).lead p hp).out with h | ⟨e, e1, h | ⟨⟨Y, z1, z2, -, β, b0, b1, hv⟩, -⟩⟩
    · exact .inl h
    · exact .inr ⟨e, e1, .inl h⟩
    · refine .inr ⟨e, e1, .inr ?_⟩
      have a1 := (z2 k (.inr rfl)).2
      rw [← z1 g₀ hg₀ (C.not_both hg₀ hk), hP τ a b g₀ hg₀] at a1 hv
      refine ⟨by linarith, ?_⟩
      rcases hv with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> exact mix_dn b0 b1 (by linarith) (by linarith)
  have restK : ∀ k, C.Kd k → (tgt r α c m k).2 = (plc r α c m k).2 ∨ ((plc r α c m k).2 ≤ Ξ - 5 / 2 ∧ (tgt r α c m k).2 ≤ Ξ - 5 / 2) := fun k hk => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₂ k
    have key : ∀ τ, v ≤ τ → τ ≤ T' → (tgt r α c τ k).2 = (plc r α c τ k).2 ∨ ((plc r α c τ k).2 ≤ Ξ - 5 / 2 ∧ (tgt r α c τ k).2 ≤ Ξ - 5 / 2) := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => .inl (by rw [v3, v4])
      | succ τ hτ ih =>
        intro h
        rcases quiet τ (by omega) (by omega) k hk with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨h2, h3⟩⟩
        · rw [e1, e2]
          rcases ih (by omega) with h | ⟨h1, h2⟩
          · left; rw [h]; ring
          · exact .inr ⟨mix_dn b0 b1 h1 h2, h2⟩
        · left; rw [e1, e2]
        · right; rw [e1]; exact ⟨h2, h3⟩
    exact key m (by omega) hmT
  by_cases hk : ∃ k, C.Kd k ∧ Ξ - 5 / 2 < (plc r α c m k).2
  · -- one with the colour of the leaders rests too high
    obtain ⟨k, hk, hlt⟩ := hk
    have R : ∀ τ, m ≤ τ → τ ≤ T' → (plc r α c τ k).2 = (plc r α c m k).2 ∧ (tgt r α c τ k).2 = (plc r α c m k).2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨rfl, (restK k hk).resolve_right fun h => by linarith [h.1]⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases quiet τ (by omega) (by omega) k hk with ⟨β, -, -, e1, e2⟩ | ⟨-, e1, e2 | ⟨h2, -⟩⟩
        · rw [e1, e2, i1, i2]; exact ⟨by ring, rfl⟩
        · rw [e1, e2, i1]; exact ⟨rfl, rfl⟩
        · rw [i1] at h2; exact absurd hlt (not_lt.2 h2)
    refine dark m (C.chief l) k (by omega) le_rfl (C.chief_ld l) hk.1 R fun τ a b hS => ?_
    refine (good τ (by omega) b _ (C.chief_ld l) hS).resolve_right fun ⟨_, _, X, hI⟩ => ?_
    obtain ⟨g, hg, -, h1⟩ := final_far (O.on τ) (C.chief_ld l) hI (C.chief_ld l)
    have h2 := (final_gap (O.on τ) (C.chief_ld l) hI).2.1 k hk
    rw [hP τ (by omega) b g hg] at h1
    rw [(R τ a b).1] at h2; linarith
  push Not at hk
  have Im := inv m (by omega) hmT
  by_cases ho : ∃ p, C.Ld p ∧ 0 < oy C r α c m p
  · -- a leader goes outside
    obtain ⟨p, hp, h⟩ := ho
    obtain ⟨m₁, ⟨m₂, E₅, h5⟩, E₆⟩ := epochs_add 1 (epochs_fewer E₃ (by omega : 1 + (N + 2) ≤ _))
    have h5 : m₂ ≤ m₁ := h5
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₅ p
    have E₇ := epochs_earlier (by omega : v ≤ m₁) E₆
    have fin : (∃ u ≤ T', Over r α c u) ∨ ∃ t, v ≤ t ∧ t ≤ T' ∧ ∃ H, HomeX (plc r α c t) H := by
      have a1 : 0 < offs (C.bs p) (plc r α c v p).1 ∧ 0 < offs (C.bs p) (tgt r α c v p).1 := by rw [v3, v4]; exact ⟨h, h⟩
      rcases O.side hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] at a1
      · exact SevenLooseBreak.over_or_home D.symm O.opn.frame hH.symm hN a1 E₇
      · exact SevenLooseBreak.over_or_home D O.opn.frame hH hN a1 E₇
    rcases fin with ⟨u, h1, h2⟩ | ⟨τ, h1, h2, h3⟩
    · exact O.opn.opn u (h1.trans hT) h2
    · exact (cal τ (by omega) h2).1 h3
  · -- both leaders are at home: the final phase under `Ξ`
    push Not at ho
    have hy0 : ∀ p, C.Ld p → oy C r α c m p = 0 := fun p hp => le_antisymm (ho p hp) (Im.lead p hp).out'
    have hx0 : ∀ p, C.Ld p → ox C r α c m p = 0 := fun p hp => by
      have h1 := (Im.lead p hp).aim
      rw [hy0 p hp] at h1
      exact le_antisymm ((min_le_iff.1 h1).resolve_left (by norm_num)) (Im.lead p hp).out
    have hx := O.on m
    have Bm := (band m (by omega) hmT).1
    have fitK : ∀ k, C.Kd k → ∀ v : ℝ, -(1 / 4) ≤ v → v ≤ 0 → SevenHaltSix.Fit w.1.col (plc r α c m) k v := fun k hk v h1 h2 => by
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ⟨C.bs (C.chief k), C.chief k, O.lds m (C.chief_ld k), ⟨(O.inn m hk.1).foll, hk.2.trans (C.ld_col (C.chief_ld k)).symm, fun g hg hgc => ?_⟩, ?_⟩⟩
      · have hg' : C.Fo g := hx.inner.1 (inner_of (O.team_of fun p hp => (hx0 p hp).le) hg)
        rw [C.bs_chief]
        exact hx.near hk.1 (fun h => absurd (C.third_kk hk) h) ⟨hg', hgc.trans (C.ld_col (C.chief_ld k))⟩
      · exact .inl ⟨lt_of_le_of_ne h2 h, (hx.own_iff hk.1 (C.chief_ld k)).2 rfl⟩
    have n8 : 6 ≤ w.1.n := by
      have h1 := D.n5
      have h2 := D.even
      rcases h1.eq_or_lt with h | h
      · exact absurd (by rw [← h]; decide) h2
      · exact h
    obtain ⟨u, h1, h2⟩ := SevenHaltSix.over_of_fit (t := m) (T := T') (Ξ := Ξ) (R := 1) (J := J) D n8 O.opn.frame hH hN
      (by rw [hκ] at hJ ⊢; linarith)
      (fun p hp => ⟨C.third p, O.inn 0 (C.third_fo p).1, (C.third_fo p).2.trans (C.ld_col (by
        rcases hp with rfl | rfl
        exacts [((O.on 0).leads.1 (D.lead 0)).1, ((O.on 0).leads.1 (D.lead' 0)).1])).symm⟩)
      (fun β p hp => by
        obtain ⟨hp', rfl⟩ := hx.leads.1 hp
        have Lp := Im.lead p hp'
        exact ⟨at_base (hx0 p hp'), SevenHaltSix.base_of_offs (C.bs_ne p) (hy0 p hp'), by linarith [Lp.down, Lp.top]⟩)
      (fun f hf => by
        have hf' := hx.inner.1 hf
        have e : (tgt r α c m f).2 - rowOf w.1.col Ξ f = gap w.1.col (tgt r α c m) Ξ f := rfl
        rw [e]
        rcases C.fo_or hf' with h1 | h1
        · rw [C.gap0 h1.2, C.gap0 h1.2, (fix m (by omega) hmT f h1).2, hΞ f h1, hP m (by omega) hmT f h1]
          have z : Ξ - 3 / 2 + 3 / 2 - Ξ = 0 := by ring
          rw [z]; exact ⟨SevenHaltSix.Fit.zero, SevenHaltSix.Fit.zero⟩
        · have a3 := hk f h1
          have a4 : (tgt r α c m f).2 ≤ Ξ - 5 / 2 := (restK f h1).elim (fun h => h ▸ a3) And.right
          have a5 := Bm.low f g₀ h1 hg₀
          rw [hP m (by omega) hmT g₀ hg₀] at a5
          rw [C.gap1 h1.2, C.gap1 h1.2]
          exact ⟨fitK f h1 _ (by linarith [a5.1]) (by linarith), fitK f h1 _ (by linarith [a5.2]) (by linarith)⟩)
      (epochs_fewer E₃ (by omega))
    exact O.opn.opn u (h1.trans hT) h2

/-! ## The team of a run -/

section team

variable {n m : ℕ} {col : Fin n → Fin m} {x x' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {β : ℝ} {f g j : Fin n} {mu la : Fin m}

open SevenRowGroups (colOf Fol half_pos fol_iff at_col dist_inj)

/-- The base of the half of `j`. -/
def side (e : Fin n ≃ Fin n) (j : Fin n) : ℝ := if 0 ≤ colOf e j then half n else -half n

theorem side_base (ho : ¬ Odd n) (j : Fin n) : Base n (side e j) := by
  unfold side; split_ifs
  · exact (base_even ho).2 (.inl rfl)
  · exact (base_even ho).2 (.inr rfl)

theorem col_ne (ho : ¬ Odd n) (j : Fin n) : colOf e j ≠ 0 := fun h => ho ⟨(e j : ℕ), by
  have h1 : ((e j : ℕ) : ℝ) - ((n : ℝ) - 1) / 2 = 0 := h
  have h2 : (n : ℝ) = 2 * ((e j : ℕ) : ℝ) + 1 := by linarith
  exact_mod_cast h2⟩

theorem col_range (j : Fin n) : -half n ≤ colOf e j ∧ colOf e j ≤ half n := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h1 : (0 : ℝ) ≤ ((e j : Fin n) : ℕ) := Nat.cast_nonneg _
  have h2 : (((e j : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e j).isLt
  unfold colOf
  constructor <;> linarith

/-- The two halves: right of the middle with the base `half n`, left of it with `-half n`. -/
theorem side_or (ho : ¬ Odd n) (j : Fin n) : (0 < colOf e j ∧ side e j = half n) ∨ (colOf e j < 0 ∧ side e j = -half n) := by
  unfold side
  rcases lt_or_gt_of_ne (col_ne (e := e) ho j) with h | h
  · exact .inr ⟨h, ite_eq_right (not_le.2 h)⟩
  · exact .inl ⟨h, ite_eq_left h.le⟩

theorem own_side (hn : 5 ≤ n) (ho : ¬ Odd n) (hβ : Base n β) (f : Fin n) : Own β (colOf e f) ↔ β = side e f := by
  have h0 := half_pos hn
  unfold Own
  rcases (base_even ho).1 hβ with rfl | rfl <;> rcases side_or (e := e) ho f with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · exact ⟨fun _ => rfl, fun _ => (mul_pos h1 h0).le⟩
  · exact ⟨fun h => absurd h (not_le.2 (mul_neg_of_neg_of_pos h1 h0)), fun h => by linarith⟩
  · exact ⟨fun h => absurd h (not_le.2 (by nlinarith)), fun h => by linarith⟩
  · exact ⟨fun _ => rfl, fun _ => by nlinarith⟩

theorem side_lead (hn : 5 ≤ n) (ho : ¬ Odd n) (h : Base n (colOf e j)) : side e j = colOf e j := by
  have h0 := half_pos hn
  rcases (base_even ho).1 h with h | h <;> rcases side_or (e := e) ho j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h] <;> rw [h] at h1 <;> linarith

theorem lead_side (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Settle.Cells x e) : Leads x β j ↔ Base n (colOf e j) ∧ β = side e j := by
  rw [Settle.lead_iff hn hc]
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : β = colOf e j := h2
    rw [h2] at h1
    exact ⟨h1, h2.trans (side_lead hn ho h1).symm⟩
  · rintro ⟨h1, h2⟩
    rw [side_lead hn ho h1] at h2
    exact ⟨h2 ▸ h1, h2⟩

/-- A follower of the other half is farther from the base. -/
theorem side_lt (ho : ¬ Odd n) (h : side e g ≠ side e f) : |colOf e f - side e f| < |colOf e g - side e f| := by
  obtain ⟨r1, r2⟩ := col_range (e := e) f
  obtain ⟨r3, r4⟩ := col_range (e := e) g
  rcases side_or (e := e) ho f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases side_or (e := e) ho g with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h4] at h ⊢ <;> rw [h6] at h
  · exact absurd rfl h
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · exact absurd rfl h

/-- **The team of an even number `n ≥ 8` of robots of two colours**: the leaders have the colour `la` of rank `2`, each half has a follower of this colour (`some`) and not two (`one`). -/
theorem cast_ex (n8 : 8 ≤ n) (ho : ¬ Odd n) (tm : Team x col e) (hc : Settle.Cells x e) (card : (palette col).card = 2) (rkm : rk (palette col) mu = 1) (rkl : rk (palette col) la = 2)
    (mem : ∀ a ∈ palette col, a = mu ∨ a = la) (ldc : ∀ j, Base n (colOf e j) → col j = la)
    (some : ∀ j, ∃ k, (Fol e k ∧ col k = la) ∧ side e k = side e j) (one : ∀ j k, Fol e j → Fol e k → col j = la → col k = la → side e j = side e k → j = k) :
    ∃ C : Cast col, C.mu = mu ∧ C.la = la ∧ ∀ x', Settle.Cells x' e → On C x' := by
  have hn : 5 ≤ n := by omega
  have h0 := half_pos hn
  have hch : ∀ j, ∃ q, colOf e q = side e j := fun j => by
    obtain ⟨k, hk, h⟩ := base_index (by omega) (side_base (e := e) ho j)
    exact ⟨e.symm ⟨k, hk⟩, by unfold colOf; rw [Equiv.apply_symm_apply]; exact h.symm⟩
  choose chief hch using hch
  choose third h3 h3' using some
  have cb : ∀ j, Base n (colOf e (chief j)) := fun j => by rw [hch]; exact side_base ho j
  have cs : ∀ j, side e (chief j) = side e j := fun j => (side_lead hn ho (cb j)).trans (hch j)
  have ce : ∀ {i j}, side e i = side e j → chief i = chief j := fun h => SevenRowGroups.col_inj (e := e) (by rw [hch, hch, h])
  have ce' : ∀ {i j}, chief i = chief j → side e i = side e j := fun h => by rw [← cs, h, cs]
  have cl : ∀ {j}, Base n (colOf e j) → chief j = j := fun h => SevenRowGroups.col_inj (e := e) (by rw [hch, side_lead hn ho h])
  refine ⟨⟨Fol e, fun j => Base n (colOf e j), chief, third, side e, colOf e, mu, la, hn, ho, card, rkm, rkl, mem, fun h => not_not.1 h, fun h h' => h' h, fun h => ldc _ h, cb, cl, h3, fun j => ce (h3' j),
    fun {j k} hk hkc h => one _ _ (h3 j).1 hk (h3 j).2 hkc ((h3' j).trans (ce' h).symm), fun {p} hp => ?_, side_base ho, cs, fun {β} hβ => ?_, fun {f p} hf hp => ?_, fun {f g q} hf hg hq h1 h2 => ?_,
    fun {f g} hf hg hne hh h => hne ?_⟩, rfl, rfl, fun x' hc' => ⟨fun hf => at_col hn hc' hf, (fol_iff hn hc').symm, lead_side hn ho hc'⟩⟩
  · obtain ⟨f, f', ne, h1, h2, ⟨h4, h5⟩, h6, h7⟩ := SevenLastBadInside.others_of tm ho n8 (side_base (e := e) ho p) (third p)
    have F : ∀ {f}, f ≠ third p → Foll n (x f).1 → Own (side e p) (x f).1 → (Fol e f ∧ col f = mu) ∧ chief f = p := fun {f} h1 h2 h3₁ => by
      have hf : Fol e f := (fol_iff hn hc).2 (inner_of tm h2)
      rw [at_col hn hc hf, own_side hn ho (side_base ho p)] at h3₁
      exact ⟨⟨hf, (mem _ (mem_palette _ _)).resolve_right fun h => h1 (one _ _ hf (h3 p).1 h (h3 p).2 (h3₁.symm.trans (h3' p).symm))⟩, (ce h3₁.symm).trans (cl hp)⟩
    exact ⟨f, f', (F h1 h4 h5).1, (F h2 h6 h7).1, ne, (F h1 h4 h5).2, (F h2 h6 h7).2⟩
  · obtain ⟨k, hk, h⟩ := base_index (by omega) hβ
    have h' : colOf e (e.symm ⟨k, hk⟩) = β := by unfold colOf; rw [Equiv.apply_symm_apply]; exact h.symm
    have hb : Base n (colOf e (e.symm ⟨k, hk⟩)) := h' ▸ hβ
    exact ⟨_, hb, by rw [side_lead hn ho hb, h']⟩
  · rw [own_side hn ho (side_base ho p)]
    exact ⟨fun h => by rw [← ce h, cl hp], fun h => by rw [h, cs]⟩
  · have a1 : side e f = side e q := by rw [← cs, h1]
    have a2 : side e g ≠ side e f := fun h => h2 ((ce (h.trans a1)).trans (cl hq))
    rw [← a1]; exact side_lt ho a2
  · exact dist_inj hn ho (side_base (e := e) ho f) h

end team

/-! ## The state at the last step -/

open SevenLastBadInside (Shown gate svc_foll fin_level)
open SevenLastTwoOld (offRows mem_off)
open SevenRowGroups (colOf Fol half_pos fol_iff at_col dist_inj)

/-- **Where the leaders are when a follower `g` moves** that reads the level `X` with the colour of the leaders: not above `X`; and strictly between `X - 5/2` and `X - 3/2` only if the follower of its half with its
colour is off its row.  The view may give the leaders wrong colours. -/
theorem lead_heights {n m : ℕ} {col : Fin n → Fin m} {C : Cast col} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {X Y : ℝ} {g p : Fin n} {c : Fin n → Fin m} (hx : On C x) (tm : Team x col e)
    (home : ∀ β p, Leads x β p → (x p).1 = β) (hc : ∀ j, c j ∈ palette col) (hcf : ∀ f, f ≠ g → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c (x g).2) Y ∨ InFinal n (palette col) (Shown x c (x g).2) Y) (hP : ∀ j, C.Pd j → j ≠ g → (x j).2 = X - 3 / 2)
    (hK : ∀ k, C.Kd k ∨ k = g → X - 11 / 4 ≤ (x k).2 ∧ (x k).2 ≤ X - 5 / 2) (hg : (x g).2 = X - 11 / 4 → (x (C.chief g)).2 ≤ X - 5 / 2) (hp : C.Ld p) :
    (x p).2 ≤ X ∧ ((x p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (x p).2 ∨ (x (C.third p)).2 ≠ X - 5 / 2) := by
  have inn : ∀ {j}, C.Fo j → Foll n (x j).1 := fun h => (hx.inner.2 h).foll
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hl0 := home _ _ hl
  obtain ⟨j₁, hj₁, jg, -⟩ := C.pd_other g
  have fin : (x p).2 = X ∨ (x p).2 = X - 3 / 2 → (x p).2 ≤ X ∧ ((x p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (x p).2 ∨ (x (C.third p)).2 ≠ X - 5 / 2) := by
    rintro (h | h) <;> rw [h]
    · exact ⟨le_rfl, .inr (.inl (by linarith))⟩
    · exact ⟨by linarith, .inr (.inl le_rfl)⟩
  rcases hS with hI | hF
  · apply fin
    have hY : Y + (x g).2 = X ∨ Y + (x g).2 = X - 3 / 2 := by
      rcases svc_foll (hcf j₁ jg (inn hj₁.1)) (inn hj₁.1) hI with h | h | ⟨β, q, hq, ho, h, -⟩
      · right; rw [← h, hP j₁ hj₁ jg]
      · left
        rw [hP j₁ hj₁ jg] at h
        unfold rowOf at h
        rw [hj₁.2, C.row0] at h; linarith
      · exact absurd ((congrArg Prod.fst h).symm.trans (home β q hq)) (SevenMixed.sig_off hq.1 (tm.onCol (inn hj₁.1)) ho (inn hj₁.1) (rk_pos (mem_palette col j₁)) (rk_le _ _))
    suffices h : (x p).2 - (x g).2 = Y by rcases hY with h' | h' <;> [left; right] <;> linarith
    rcases hI.2.2 _ hl.1 _ (Shown.mem p) hl.2 with h1 | ⟨z, hz, hzf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · exact congrArg Prod.snd h1
    obtain ⟨j, rfl⟩ := Shown.ex hz
    have h1 := SevenMixed.sig_off (Ξ := Y) hl.1 (tm.onCol hzf) ho hzf (rk_pos (hc j)) (rk_le (palette col) _)
    have e1 : (x p).1 - C.bs p = s * ((sigOf n (palette col) (C.bs p) Y (((x j).1, (x j).2 - (x g).2), c j)).1 - C.bs p) := e1
    have e2 : (x p).2 - (x g).2 - Y = s * ((sigOf n (palette col) (C.bs p) Y (((x j).1, (x j).2 - (x g).2), c j)).2 - Y) := e2
    rw [hl0, sub_self] at e1
    have s0 : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 h1)
    rw [s0, zero_mul] at e2
    linarith
  · -- the level is `X`
    have hq : ∃ q, C.Ld q ∧ q ≠ C.chief g := by
      by_contra h
      push Not at h
      have h0 := half_pos C.n5
      obtain ⟨q, hq, e1⟩ := C.base_or ((base_even C.odd).2 (.inl rfl))
      obtain ⟨q', hq', e2⟩ := C.base_or ((base_even C.odd).2 (.inr rfl))
      rw [h q hq] at e1
      rw [h q' hq', ← e1] at e2; linarith
    obtain ⟨q, hq, hqg⟩ := hq
    obtain ⟨u, v, hu, hv, huv, cu, cv⟩ := C.two hq
    have ng : ∀ {u}, C.chief u = q → u ≠ g := fun h h' => hqg (by rw [← h, h'])
    have hY : Y + (x g).2 = X := by
      have := fin_level tm C.odd (R := X - 3 / 2) ⟨huv, inn hu.1, inn hv.1, ⟨C.bs q, C.bs_base q, (hx.own_iff hu.1 hq).2 cu.symm, (hx.own_iff hv.1 hq).2 cv.symm⟩, hP u hu (ng cu), hP v hv (ng cv)⟩
        (hcf u (ng cu) (inn hu.1)) (hcf v (ng cv) (inn hv.1)) hu.2 hv.2 hF
      rw [this, C.rkm]; push_cast; ring
    have cc : c p = C.mu ∨ c p = C.la := C.mem _ (hc p)
    have row0 : row Y (rk (palette col) C.mu) = Y - 3 / 2 := C.row0
    have row1 : row Y (rk (palette col) C.la) = Y - 5 / 2 := C.row1
    rcases hF.2 _ hl.1 _ (Shown.mem p) hl.2 with ⟨-, -, h⟩ | h | ⟨-, h1, h2, z, hz, hzf, hzc, ⟨-, -, hzo⟩, h3⟩ | ⟨-, h | ⟨h, -⟩⟩
    · have h : (x p).2 - (x g).2 = row Y (rk (palette col) (c p)) := h
      rcases cc with e | e <;> rw [e] at h
      · rw [row0] at h; exact fin (.inr (by linarith))
      · rw [row1] at h
        exact ⟨by linarith, .inl (by linarith)⟩
    · have h : (x p).2 - (x g).2 = Y := congrArg Prod.snd h
      exact fin (.inl (by linarith))
    · have h1 : row Y (rk (palette col) (c p)) ≤ (x p).2 - (x g).2 := h1
      have h2 : (x p).2 - (x g).2 ≤ Y := h2
      refine ⟨by linarith, ?_⟩
      rcases cc with e | e <;> rw [e] at h1
      · rw [row0] at h1; exact .inr (.inl (by linarith))
      obtain ⟨j, rfl⟩ := Shown.ex hz
      have hzf : Foll n (x j).1 := hzf
      have hj : C.Fo j := hx.inner.1 (inner_of tm hzf)
      have hzc : c j = C.la := hzc.trans e
      have o : off (palette col) Y (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - (X - 5 / 2) := by
        unfold off; simp only; rw [hzc, row1]; linarith
      have hjk : C.Kd j ∨ j = g := by
        by_cases h : j = g
        · exact .inr h
        · exact .inl ⟨hj, (hcf j h hzf).symm.trans hzc⟩
      obtain ⟨k1, k2⟩ := hK j hjk
      rw [o] at hzo h3
      obtain ⟨-, ho⟩ := hzo.resolve_right fun h => by linarith [h.1]
      have hh : p = C.chief j := (hx.own_iff hj hp).1 ho
      rw [abs_of_nonpos (by linarith)] at h3
      by_cases h : j = g
      · subst h
        left; rw [hh]; exact hg (by linarith)
      · right; right
        have hk := hjk.resolve_right h
        rw [C.third_of hk.1 hk.2 (hh.symm.trans (C.chief_of hp).symm)]
        intro h'; rw [h'] at h3; norm_num at h3
    · rcases h with h | ⟨z, hz, hzf, ho, ⟨s, -, -, e1, e2⟩, -⟩
      · have h : (x p).2 - (x g).2 = Y := congrArg Prod.snd h
        exact fin (.inl (by linarith))
      obtain ⟨j, rfl⟩ := Shown.ex hz
      have h1 := SevenMixed.sig_off (Ξ := Y) hl.1 (tm.onCol hzf) ho hzf (rk_pos (hc j)) (rk_le (palette col) _)
      have e1 : (x p).1 - C.bs p = s * ((sigOf n (palette col) (C.bs p) Y (((x j).1, (x j).2 - (x g).2), c j)).1 - C.bs p) := e1
      have e2 : (x p).2 - (x g).2 - Y = s * ((sigOf n (palette col) (C.bs p) Y (((x j).1, (x j).2 - (x g).2), c j)).2 - Y) := e2
      rw [hl0, sub_self] at e1
      have s0 : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 h1)
      rw [s0, zero_mul] at e2
      exact fin (.inl (by linarith))
    · exfalso
      rcases cc with e | e
      · exact h _ (Shown.mem u) (inn hu.1) (by show c u = c p; rw [hcf u (ng cu) (inn hu.1), hu.2, e])
      · have k := C.third_kd q
        have kg : C.third q ≠ g := ng ((C.third_chief q).trans (C.chief_of hq))
        exact h _ (Shown.mem (C.third q)) (inn k.1) (by show c (C.third q) = c p; rw [hcf _ kg (inn k.1), k.2, e])

/-- **C1**: outside the set of the followers whose target is off its row there are no two followers, one of them at rest and not `First`.  This is the first alternative of case C in `SevenLastManyTrue.RootLeft` and
`SevenLastCrossOld.OldLeft`. -/
def C1 (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
    j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k

/-- **The state at a last step with C1**, for the level `X` that `g` reads; places and targets only at `t`.
`home`, `sink`, `call`, `view`, `two`, `c1` are parts of `RootLeft`; `pend` says that no pending follower has the colour of a leader, `some` that each half has a follower with the colour of its leader, `deep` that no
target of a pending follower is under the lowest row, and `keep` that no leader has a target above its place, or one under the upper row from a place that is not. -/
structure Last (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  sink : SevenLoosePending.AllSink r α c t
  call : SevenLooseCut.Called r α c t g
  view : ∃ a, Views w.1.col (plc r α c t) g a X
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t j ≠ plc r α c t j
  c1 : C1 r α c X t
  pend : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → ∀ β p, Leads (plc r α c t) β p → w.1.col i ≠ w.1.col p
  some : ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = w.1.col p
  deep : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → X - 5 / 2 ≤ (tgt r α c t i).2
  keep : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c t p).2)

/-- **The state at a last step with C1 has the invariant**, for a team `C`. -/
theorem Last.inv (S : Last r α c g A t) (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (hO : ∀ u ≤ T, ¬ Over r α c u) (tT : t ≤ T) : ∃ C : Cast w.1.col, Op C r α c e b b' l l' T ∧ Inv C A r α c t := by
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p h => (S.home β p h).1
  have tm : Team (plc r α c t) w.1.col e := SevenLoosePending.team_le D fun β p hp => by rw [home β p hp, offs_base (ne_zero hn ho hp.1)]
  have hgi := S.call.1
  have hgf := hgi.foll
  obtain ⟨eg, -, hT⟩ := D.look S.call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => S.call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at hn hcy (Settle.same_inner hn hc hcy hgi)).trans (Settle.inner_at hn hc hgi).symm) h)
  -- the two colours
  obtain ⟨i₀, -, -, ⟨hi₀, oi₀⟩, -⟩ := S.two
  set mu := w.1.col i₀ with hmu
  set la := w.1.col l with hla
  have ml : mu ≠ la := S.pend i₀ hi₀ oi₀ b l (D.lead t)
  have mem : ∀ a ∈ palette w.1.col, a = mu ∨ a = la := fun a ha => by
    have h1 : ({mu, la} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact mem_palette _ _
      · rw [Finset.mem_singleton.1 hd]; exact mem_palette _ _
    rw [← Finset.eq_of_subset_of_card_le h1 (by rw [card, Finset.card_pair ml])] at ha
    simpa using ha
  have lc : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = la := fun hp => (mem _ (mem_palette _ _)).resolve_left fun h => S.pend i₀ hi₀ oi₀ _ _ hp h.symm
  have pm : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → w.1.col i = mu := fun hi h => (mem _ (mem_palette _ _)).resolve_right fun h' => S.pend _ hi h b l (D.lead t) h'
  have nol : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p ≠ mu := fun hp h => ml (h.symm.trans (lc hp))
  -- a view puts the followers of the other colour on their row
  have onrow : ∀ {a X i}, Views w.1.col (plc r α c t) g a X → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = mu → gap w.1.col (plc r α c t) X i = 0 := fun V hig hi hm => by
    by_contra h
    obtain ⟨β, p, hp, hpc, -⟩ := (V.others _ hig hi.foll).2 h
    exact nol hp (hpc.trans hm)
  obtain ⟨j₁, j1g, hj₁, oj₁⟩ : ∃ j, j ≠ g ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t j ≠ plc r α c t j := by
    obtain ⟨i, j, -, ⟨h1, h2⟩, -⟩ := S.two
    exact ⟨i, fun h => h2 (h ▸ eg), h1, h2⟩
  -- `g` takes the colour of the leaders for its own
  have V : Views w.1.col (plc r α c t) g la A := by
    obtain ⟨a₀, V₀⟩ := S.view
    rcases SevenLastFalls.look_read tm ho hgf hT home with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
    · exact absurd (congrArg Prod.snd h) hne
    have eX : X = A := by
      have h1 := onrow V j1g hj₁ (pm hj₁ oj₁)
      have h2 := onrow V₀ j1g hj₁ (pm hj₁ oj₁)
      rw [gap_eq] at h1 h2; linarith
    subst eX
    rcases mem a V.mem with rfl | rfl
    · exfalso
      have s0 : s = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hpc, -⟩ := hs h
        exact nol hp hpc
      have o0 : (plc r α c t g).2 - row X (rk (palette w.1.col) mu) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h
        exact nol hp hpc
      apply hne
      rw [hz, s0]; linear_combination (-β) * o0
    · exact V
  -- the ranks
  obtain ⟨-, hr⟩ := SevenLastBadInside.ranks (g := i₀) ml (fun j => (mem _ (mem_palette _ _)).symm) (mem_palette w.1.col l)
  have low : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → (tgt r α c t i).2 < (plc r α c t i).2 := fun hi h => lt_of_le_of_ne (S.sink _ hi) (SevenLastManyTrue.height_ne D hi h)
  obtain ⟨rl, rm⟩ : rk (palette w.1.col) la = 2 ∧ rk (palette w.1.col) mu = 1 := by
    refine hr.resolve_left fun h => ?_
    have h1 := onrow V j1g hj₁ (pm hj₁ oj₁)
    rw [gap_eq, pm hj₁ oj₁, h.2] at h1
    push_cast at h1
    linarith [S.deep _ hj₁ oj₁, low hj₁ oj₁]
  -- the followers with the colour of the leaders are not in the set of C1
  have kk : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = la → tgt r α c t k = plc r α c t k ∧ k ∉ offRows r α c A t := fun k hk hkc => by
    have e1 : tgt r α c t k = plc r α c t k := by
      by_contra h
      exact ml ((pm hk h).symm.trans hkc)
    refine ⟨e1, fun h => absurd (mem_off.1 h).2 (not_lt.2 ?_)⟩
    rw [e1]
    by_cases hkg : k = g
    · subst hkg; unfold rowOf; rw [hkc]; exact V.own.1
    · exact (V.others k hkg hk.foll).1
  have sm : ∀ j, ∃ k, (Fol e k ∧ w.1.col k = la) ∧ side e k = side e j := fun j => by
    have hb := side_base (e := e) ho j
    obtain ⟨p, hp⟩ : ∃ p, Leads (plc r α c t) (side e j) p := tm.lead_ex hb
    obtain ⟨k, h1, h2, h3⟩ := S.some _ p hp
    have hk := (fol_iff hn hc).2 h1
    rw [at_col hn hc hk, own_side hn ho hb] at h2
    exact ⟨k, ⟨hk, h3.trans (lc hp)⟩, h2.symm⟩
  -- the other colour: all pending but `g`
  have pp : ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → w.1.col k = mu → tgt r α c t k ≠ plc r α c t k := fun k hkg hk hkc h => by
    obtain ⟨j, ⟨hj, hjc⟩, -⟩ := sm k
    have hj := (fol_iff hn hc).1 hj
    refine S.c1 ⟨k, j, fun h' => absurd (mem_off.1 h').2 (not_lt.2 ?_), hk, h, fun ⟨β, p, hp, hpc, _⟩ => nol hp (hpc.trans hkc), (kk j hj hjc).2, hj, fun h' => ml (by rw [← hkc, ← h', hjc])⟩
    rw [h]
    have : (plc r α c t k).2 - rowOf w.1.col A k = 0 := onrow V hkg hk hkc
    rw [this]; norm_num
  have one' : ∀ j k, Fol e j → Fol e k → w.1.col j = la → w.1.col k = la → side e j = side e k → ¬ |colOf e k - side e j| < |colOf e j - side e j| := fun j k hj hk hjc hkc hs hlt => by
    have ij := (fol_iff hn hc).1 hj
    have ik := (fol_iff hn hc).1 hk
    refine S.c1 ⟨j, k, (kk j ij hjc).2, ij, (kk j ij hjc).1, fun ⟨β, p, hp, hpc, h⟩ => ?_, (kk k ik hkc).2, ik, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt⟩
    by_cases hβ : β = side e j
    · subst hβ
      have := h k (kk k ik hkc).2 ik.foll (hkc.trans hjc.symm)
      rw [at_col hn hc hk, at_col hn hc hj] at this
      exact absurd hlt (not_lt.2 this)
    · obtain ⟨hp1, hp2⟩ := (lead_side hn ho hc).1 hp
      obtain ⟨u, ⟨hu, huc⟩, hus⟩ := sm p
      have iu := (fol_iff hn hc).1 hu
      have h1 := h u (kk u iu huc).2 iu.foll (huc.trans hjc.symm)
      rw [at_col hn hc hu, at_col hn hc hj, hp2, ← hus] at h1
      exact absurd (side_lt ho (e := e) (f := u) (g := j) fun h => hβ (by rw [hp2, ← hus, h])) (not_lt.2 h1)
  obtain ⟨C, cm, cla, hon⟩ := cast_ex n8 ho tm hc card rm rl mem (fun j hj => lc ((lead_side hn ho hc).2 ⟨hj, rfl⟩)) sm fun j k hj hk hjc hkc hs => by
    refine dist_inj hn ho (side_base (e := e) ho j) (le_antisymm (not_lt.1 (one' j k hj hk hjc hkc hs)) (not_lt.1 ?_))
    have := one' k j hk hj hkc hjc hs.symm
    rwa [← hs] at this
  have O : Op C r α c e b b' l l' T := ⟨⟨D, hF, hO⟩, fun t => hon _ (D.cells t)⟩
  refine ⟨C, O, ?_⟩
  have hx := O.on t
  have V : Views w.1.col (plc r α c t) g C.la A := cla ▸ V
  have fg : C.Fo g := hx.inner.1 hgi
  have x0 : ∀ p, C.Ld p → ox C r α c t p = 0 ∧ oy C r α c t p = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := S.home _ _ (O.lds t hp)
    unfold ox oy; rw [h1, h2]; exact ⟨offs_base (C.bs_ne p), offs_base (C.bs_ne p)⟩
  obtain ⟨vP, vK⟩ := hx.views V
  have vK := fun k hk hkg => vK k hk hkg fun _ => rfl
  have vg := hx.own_view fg V
  have hK : ∀ k, C.Kd k ∨ k = g → A - 11 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ A - 5 / 2 := fun k hk => by
    by_cases h : k = g
    · rw [h]; constructor <;> linarith [vg.1, vg.2]
    · have := vK k (hk.resolve_right h) h
      constructor <;> linarith [this.1, this.2]
  have hKt : ∀ k, C.Kd k → tgt r α c t k = plc r α c t k := fun k hk => (kk k (hx.inner.2 hk.1) (hk.2.trans cla)).1
  have hPt : ∀ j, C.Pd j → j ≠ g → A - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < A - 3 / 2 := fun j hj hjg => by
    have h1 := pp j hjg (hx.inner.2 hj.1) (hj.2.trans cm)
    have h2 := low (hx.inner.2 hj.1) h1
    rw [vP j hj hjg] at h2
    exact ⟨S.deep j (hx.inner.2 hj.1) h1, h2⟩
  -- what the call to `g` says about its leader
  have hgl : (plc r α c t g).2 = A - 11 / 4 → (plc r α c t (C.chief g)).2 ≤ A - 5 / 2 := fun h => by
    rcases O.foll_ev tT fg fun p hp => (x0 p hp).1.ge with ⟨-, -, -, -, h1⟩ | ⟨-, -, h1 | ⟨⟨Y, z1, -, -, β, -, -, hv⟩, -⟩⟩
    · exact absurd (h1.trans (by rw [eg])) hne
    · exact absurd h1 hne
    · obtain ⟨j, hj, hjg, -⟩ := C.pd_other g
      have hY := z1 j hj hjg
      rw [vP j hj hjg] at hY
      rcases hv with ⟨hv, -⟩ | ⟨-, hv⟩
      · exfalso; apply hne
        rw [hv, h, ← hY]; ring
      · rw [hv, ← hY]; linarith
  obtain ⟨c', hc', hcf, Y, hS⟩ := (gate tm (by
      rintro ⟨H, h, -⟩
      have := (h b l (D.lead t)).1
      rw [home b l (D.lead t), offs_base D.b0] at this; norm_num at this) (by
      rintro ⟨H, -, -, β, q, hq, h⟩; exact h (home β q hq)) hgf hT).resolve_left fun h => hne (congrArg Prod.snd h)
  have hL := fun p hp => lead_heights (p := p) hx tm home hc' hcf hS vP hK hgl hp
  refine ⟨?_, fun k hk => ?_, fun p hp => ?_, fun k hk h => ?_, fun k hk h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · by_cases hG : C.Pd g ∧ (plc r α c t g).2 < A - 5 / 2
    · obtain ⟨pg, hlt⟩ := hG
      refine .inr ⟨g, pg, ⟨fun j hj hjg => ?_, ?_, fun k hk => hK k (.inl hk)⟩, fun j hj hjg => ⟨(hPt j hj hjg).1, (hPt j hj hjg).2.le⟩, fun j hj _ => S.sink j (hx.inner.2 hj.1), ?_, fun k hk => ?_⟩
      · rw [vP j hj hjg]; constructor <;> linarith
      · constructor <;> linarith [vg.1]
      · rw [eg]; constructor <;> linarith [vg.1]
      · rw [hKt k hk]; exact (hK k (.inl hk)).1
    · have hgP : C.Pd g → (plc r α c t g).2 = A - 5 / 2 := fun h => le_antisymm (hK g (.inr rfl)).2 (not_lt.1 fun h' => hG ⟨h, h'⟩)
      have hPp : ∀ j, C.Pd j → A - 5 / 2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ A - 3 / 2 := fun j hj => by
        by_cases h : j = g
        · subst h; rw [hgP hj]; constructor <;> linarith
        · rw [vP j hj h]; constructor <;> linarith
      refine .inl ⟨⟨hPp, fun k hk => ?_⟩, fun j hj => ?_, fun j hj => S.sink j (hx.inner.2 hj.1), fun k j hk hj => ?_⟩
      · have := hK k (.inl hk); constructor <;> linarith [this.1, this.2]
      · by_cases h : j = g
        · subst h; rw [eg, hgP hj]; constructor <;> linarith
        · exact hPt j hj h
      · rw [hKt k hk]
        have := (hK k (.inl hk)).1
        constructor <;> linarith [(hPp j hj).2]
  · rw [hKt k hk]
    have := hK k (.inl hk); constructor <;> linarith [this.1, this.2]
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O.lds t hp)).1, (hL p hp).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · have hp := C.chief_ld k
    rcases (hL _ hp).2 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl ⟨h1, (S.keep _ _ (O.lds t hp)).2 h1⟩)
    · exact absurd (by rw [C.third_of hk.1 hk.2 (C.chief_of hp).symm]; exact h) h1
  · rw [hKt k hk] at h2; exact absurd h2 h1
  · exfalso
    rcases C.fo_or hf with h | h
    · by_cases hfg : f = g
      · subst hfg; rw [eg, h1] at h2; exact lt_irrefl _ h2
      · rw [vP f h hfg] at h1; linarith
    · rw [hKt f h, h1] at h2; exact lt_irrefl _ h2

/-- **C1 ends the start in time**: every even `n ≥ 8`, two colours, all places and targets of a state `Last`, every scheduler after `t`. -/
theorem over_of_places (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Last r α c g A t)
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  obtain ⟨C, O, I⟩ := S.inv D hF n8 card (fun u h1 h2 => hno ⟨u, h1, h2⟩) (epochs_le hE)
  exact I.ends O hH hN hJ hE

/-- **What is left of C1 without an old target in the colour of a leader**, every even `n ≥ 8`, two colours.  The hypotheses are those of case C1 of `SevenLastManyTrue.RootLeft` (`home`, `sink`, `call`, `view`, `two`, `c1`)
and `pend`.  The start is over in time, or at `t` one of three things holds: some half has no follower with the colour of its leader; some pending follower has a target under the lowest row; some leader has a target
above its place, or one under the upper row from a place that is not. -/
theorem over_or_open (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g)
    (view : ∃ a, Views w.1.col (plc r α c t) g a A)
    (two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t j ≠ plc r α c t j) (c1 : C1 r α c A t)
    (pend : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → ∀ β p, Leads (plc r α c t) β p → w.1.col i ≠ w.1.col p)
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (∃ β p, Leads (plc r α c t) β p ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k ≠ w.1.col p) ∨
      (∃ i, Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ (tgt r α c t i).2 < A - 5 / 2) ∨
      ∃ β p, Leads (plc r α c t) β p ∧ ((plc r α c t p).2 < (tgt r α c t p).2 ∨ (A - 3 / 2 ≤ (plc r α c t p).2 ∧ (tgt r α c t p).2 < A - 3 / 2)) := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨u, hu, hO⟩ := over_of_places D n8 hF hH hN hJ card ⟨home, sink, call, view, two, c1, pend, h1, h2, h3⟩ hE
  exact h0 u hu hO

/-! ## The state occurs -/

/-- **An admitted run from rest comes to a state `Last`** at its first last step, before the start is over: the run of `SevenLastManyRoot.root_reached`.  So the hypotheses of `over_of_places` on `t` can hold together. -/
theorem last_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) :
    ∃ (r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastManyRoot.first SevenLastManyRoot.first_cells) (t : ℕ),
      EAdmitted (axesAt δ) (SevenNotRich.team SevenLastHomeOld.five8 SevenLastManyRoot.hue SevenLastManyRoot.twice SevenLastManyRoot.first SevenLastManyRoot.first_cells).1 r ∧
        (∀ s ≤ t, ¬ Over r 1 0 s) ∧ SevenLooseInner.LastStep r 1 0 t ∧ Last r 1 0 (4 : Fin 8) 0 t := by
  obtain ⟨r, t, ⟨hr, -⟩, ⟨no, -, hl⟩, ⟨ex, ey, home⟩, ⟨call, -, V, -⟩, ⟨-, old⟩, ⟨-, c1⟩, -⟩ := SevenLastManyRoot.root_reached hδ hδ'
  have inn : ∀ {j : Fin 8}, Inner 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun {j} h => by rw [ex] at h; exact SevenLastManyRoot.late_inner.1 h
  have inn' : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Inner 8 (plc r 1 0 t j).1 := fun {j} h => by rw [ex]; exact SevenLastManyRoot.late_inner.2 h
  have lead : ∀ {β} {p : Fin 8}, Leads (plc r 1 0 t) β p → p = 0 ∨ p = 7 := fun {β p} hp => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact inn' ⟨h1, h2⟩ β hp.1 hp.2
  have low : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → (tgt r 1 0 t j).2 = -(5 / 2) := fun {j} h => by rw [ey]; exact SevenLastManyRoot.late_tgt h
  refine ⟨r, t, hr, no, hl, home, fun j hj => ?_, call, ⟨1, V⟩, ⟨1, 2, by decide, ⟨inn' (by decide), (old 1 (by decide)).1⟩, inn' (by decide), (old 2 (by decide)).1⟩, c1, fun i hi hne β p hp => ?_, fun β p hp => ?_,
    fun i hi _ => ?_, fun β p hp => ?_⟩
  · have hj := inn hj
    rw [low hj, ex]
    fin_cases j <;> first | exact absurd rfl hj.1 | exact absurd rfl hj.2 | (show -(5 / 2 : ℝ) ≤ -(3 / 2); norm_num) | exact le_refl (-(5 / 2 : ℝ))
  · have hi := inn hi
    rw [ex, ey] at hne
    have hi' : ¬ (i = 3 ∨ i = 4) := fun h => hne ((SevenLastManyRoot.late_rest hi).2 h)
    show SevenLastManyRoot.hue i ≠ SevenLastManyRoot.hue p
    have key : ∀ i p : Fin 8, i ≠ 0 ∧ i ≠ 7 → ¬ (i = 3 ∨ i = 4) → p = 0 ∨ p = 7 → SevenLastManyRoot.hue i ≠ SevenLastManyRoot.hue p := by decide
    exact key i p hi hi' (lead hp)
  · have h1 := lead hp
    have h3 : ∀ {k : Fin 8} {β : ℝ}, Own β (plc r 1 0 t k).1 ↔ 0 ≤ (plc r 1 0 t k).1 * β := Iff.rfl
    have hb := (home β p hp).1
    rcases h1 with rfl | rfl
    · refine ⟨(3 : Fin 8), inn' (by decide), ?_, rfl⟩
      rw [h3, ← hb, ex]
      show (0 : ℝ) ≤ (-(1 / 2)) * (-(7 / 2)); norm_num
    · refine ⟨(4 : Fin 8), inn' (by decide), ?_, rfl⟩
      rw [h3, ← hb, ex]
      show (0 : ℝ) ≤ (1 / 2) * (7 / 2); norm_num
  · rw [low (inn hi)]; norm_num
  · have h1 : plc r 1 0 t p = (β, 0) := by
      have h := hp; rw [ex] at h ⊢; exact (SevenLastManyRoot.late_home h).2
    have h2 : (tgt r 1 0 t p).2 = 0 := by
      rw [ey]; rcases lead hp with rfl | rfl <;> rfl
    rw [h1, h2]; norm_num

end SevenLastManyPlaces

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
