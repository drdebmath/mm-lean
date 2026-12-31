module

public import MobilityMatters.Survey.Separation.Async.SevenLastMono

@[expose] public section

/-!
# Even teams, `n ≥ 8`: a last step at rest, and a service in which one follower leaves the row with an old target

Hub task 7545, after 7506 (`SevenLastMono.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is work in progress: none of the
items 1 to 3 of the task is proved in full.**

`SevenLastMono.Held`, case B: all followers are on one row `R`, both leaders rest on the home line to `R`, and only `g`, whose colour is not the colour `a` of the others, has a
pending target.  The task asks to split on whether `g` moves before a leader looks.

## Results

1. **The first half of case B** (`begins_of_onRow`), all colourings, even `n ≥ 8`.  The state `OnRow` is kept by every event of an open run: the others rest at `R`; `g` stays within
   `1/4` of `R` with its target, also when it looks again (`row_read`, `band_look`); the leaders come home along the home line.  A leader that looks while `g` is off the row gets a
   target under the home line, and this ends the start (`under_ends`, from `SevenLastMono.over_of_sunk`).  The one exception, both leaders resting `2/5` outside, is a complete
   break.  So within three epochs a leader has a good view while `g` is on `R` and its target is not (`Begins`): then both leaders are exactly at `(β, R)`, and a service begins.
2. **From a last step at rest** (`over_or_begins`, `over_or_begins_of_restStep`): the start is over in time, or `Begins` holds at some time.  The state `Begins` is smaller than
   `Held`: no homecoming, no leader outside, the target of `g` within `1/4` of `R`.
3. **A leader outside** (`outside_ends`): with its target outside too, it ends the start if two followers rest at different heights.  This was meant for the second half; it is not used in this file.

4. **From `Begins` to the time when `g` leaves the row** (`left_of_begins`).  `g` is the closest follower to its base (`NextToBase`, from `stays_on_row`: only a caller gets a target off its
   row).  Without the target of `g` the service is in order (`order_look`), and this goes on while `g` is on `R`.  If `g` looks in this time, its old target is gone and the state is
   clean.  So `g` leaves the row within one epoch, and then the leader `l` of its half is on the ray to the signal point of `g`, not on the way back (`ray_of_order`, `OffRow`).
5. **What follows when the leader has left its base** (`left_ends`): the start is over in time if `g` is above the row, for all colours; and if `g` is below the row, the colour of `g` is
   after the colour `a` of the row and `l` is not sent to the signal point of `g` itself.  Two followers of the half are on `R`, `g` is off `R` by at most `1/4`, and `l` is at no signal
   point that fits: so no leader has a good view, no follower gets a new place (`Strewn`), and this is kept by every event (`adrift_next`); an open run cannot go on like this (`adrift_ends`).
6. **From a last step at rest** (`over_or_left_of_restStep`): over in time, or one of the cases that are left.

**What is open** in case B for `n ≥ 8`, at the time when `g` leaves the row (`OffRow`), is exactly this:

* (i) the place of the leader `l` is still `(b, R)`;
* (ii) `g` is below the row and `l` is sent to the signal point of `g`;
* (iii) `g` is below the row and the colour of `g` is before the colour `a` of the row.

No counterexample run was found or searched for by machine in these cases, and none of them is claimed to be over.

## Status

`K : Base8` holds what is fixed: an open run (`Opn`), `8 ≤ n`, the heights (`low`), the sizes (`hN`, `hJ`), followers with the colours of both leaders (`hP`), a team with these cells
(`tm`, `cells`), `g` a follower (`hg`), the colour `a` (`mem`, `ne` not the colour of `g`, `one` the colour of the others).

| Statement (with its hypotheses) | Status |
|---|---|
| `Base8.symm`, `Base8.pair` (`K`, `hβ` a base): two followers other than `g` in each half; `Base8.other` (`K`): a follower other than `g` | PROVED here, columns |
| `row_read` (`V : Views`, `h : Team`, `6 ≤ n`, even, `one` one colour beside `g`, `lev` one height `R`) | PROVED here, one view |
| `band_look` (`h`, `6 ≤ n`, even, `hg` a follower, `hT` its look, `home` leaders on their base columns, `ha`, `one`, `lev`, `near`) | PROVED here, one look |
| `under_ends` (`K`, `row` the others rest at `R`, `p1`, `p2` the other leader is not inside, `R₂ : Rim`, `low`, `und` the target under the home line, epochs): `False` | PROVED here, over time |
| `foll_next` (`K`, `t ≤ T`, `S : OnRow`) | PROVED here, one event |
| `lead_next`, `lead_event`, `onRow_next` (`K`, `S : OnRow`, `hno` no `Begins`, epochs; for `lead_next` also `hl` a look) | PROVED here, one event |
| `Off.no_home` (`K`, `S`, `A : Off`), `off_next` (the same, `hno`, epochs) | PROVED here, one event |
| `begins_of_onRow` (`K`, `S : OnRow`, `hgt` the target of `g` is off `R`, epochs): `Begins` at some time | PROVED here, over time |
| `over_or_begins` (hypotheses of `SevenLastMono.over_or_held` with `8 ≤ n`): over in time, or `Begins` at some time | PROVED here, over time |
| `over_or_begins_of_restStep` (hypotheses of `SevenLastFalls.over_of_restStep` with `8 ≤ n` and without `TwoBeside`; more epochs): over in time, or `Begins` at some time | PROVED here, over time |
| `outside_ends` (`O : Opn`, `hH`, `hN`, `h` place and target of the leader outside, `hf`, `hf'`, `rf`, `rf'` two followers at rest, `ne` at different heights, epochs): `False` | PROVED here, over time |
| `stays_on_row` (`O : Opn`, `6 ≤ n`, `hg`, `V : Views` at time `t`, `one`, `hR`, `h0` all at rest at `t`, `hC` not `NextToBase`, `rims` and `froz` up to `τ`) | PROVED here, over time |
| `order_look` (`h : Team`, `hC : InOrder`, `hT` a look, `hy` the old target is the place) | PROVED here, one look |
| `ray_of_order` (`h`, `hC`, `hl` a leader, `hg`, `og` a follower of its half, `gR` on the level, `near` closest in the half) | PROVED here, one state |
| `Strewn.ranks` (`S : Strewn`), `Strewn.levels` (`S`, `R` and `g` each on a level or on their rows under it): `False`, `Strewn.apart` (`S`, `R` and `g` both within `1/4` of their rows under a level): `False` | PROVED here, one view |
| `Strewn.nosig`, `Strewn.blind`, `Strewn.keeps`, `Strewn.still` (`S : Strewn`, `h : Team`; for `nosig` also `R` on the level or on the row of `a` under it, and `g` not above the level; for `keeps` even `n`; for the last two also no `WaitX`, no `HomeX`, a look; for `still` also `lt`, `k₁` is nearer to the base `b` than `k₀`, and a follower `u ≠ g` of colour `a` that is nearer to every other base than `g` and `k₀`) | PROVED here, one view |
| `sig_offs` (`hb`, `b0`, a follower column at distance 1 from `b`) | PROVED here, geometry |
| `nest_ex` (`K`, `og` the half of `g`, `C : NextToBase`): `Nest` | PROVED here, columns |
| `Adrift.views` (`I : Adrift`, `K`, `M : Nest`, `o < cos (π / n) / 3`): the places are `Strewn`, no `HomeX`, no good view of a leader | PROVED here, one state |
| `adrift_next` (`K`, `M : Nest`, `0 ≤ o < cos (π / n) / 3`, `t ≤ T`, `I : Adrift`) | PROVED here, one event |
| `adrift_ends` (`K`, `M`, `o` as before, `I`, epochs): `False` | PROVED here, over time |
| `left_of_begins` (`K`, `M`, `B : Begins`, one epoch): `OffRow` at some time | PROVED here, over time |
| `left_ends` (`K`, `M`, `L : OffRow`, `p0` the leader is not at `(b, R)`, `hc` `g` above `R`, or `a` before the colour of `g` and `l` not sent to its signal point; epochs): `False` | PROVED here, over time |
| `left_of_half` (`K`, `og`, `C`, `B`, epochs): `OffRow` and one of (i), (ii), (iii) | PROVED here, over time |
| `over_or_left_of_restStep` (hypotheses of `over_or_begins_of_restStep`): over in time, or `OffRow` and one of (i), (ii), (iii) | PROVED here, over time |
| Item 1, case B for `n ≥ 8`, after `OffRow` in the cases (i), (ii), (iii) | OPEN |
| Item 1, case B for `n = 6` | OPEN |
| Item 2, case C (`n = 6`) | OPEN, not worked on |
| Item 3, `over_of_foreign` and `over_of_restStep` without `TwoBeside` | OPEN |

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

namespace SevenLastHeld

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views look_read rk_close gap_eq)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (ne_zero offs_base)
open SevenHaltSix (Rim base_of_offs foll_ne)
open SevenOver (HomeX WaitX)
open SevenLoosePending (team_le)
open SevenLastMono (Pair pair_ex Under Below rest_or_under over_of_rowUnder home_look frozen_beside stay_or_home team_in home_in sunkEpochs falls_on lost_close views_row foreign_far
  over_of_quiet others_frozen drift_home service_of_good over_of_restGood)

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {X R ρ : ℝ} {g : Fin n} {a a' : Fin m} {z : ℝ × ℝ}

/-- **One row beside `g` is the row of its colour in every reading of `g`**, whatever colour `a'` the follower `g` takes for its own.  (`SevenLastMono.views_row` is the case `a' = a`.) -/
theorem row_read (V : Views col x g a' X) (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (one : ∀ j, j ≠ g → Foll n (x j).1 → col j = a)
    (lev : ∀ j, j ≠ g → Foll n (x j).1 → (x j).2 = R) : R = row X (rk (palette col) a) := by
  by_contra hne
  have call : ∀ j, j ≠ g → Foll n (x j).1 → ∃ β, Base n β ∧ ∀ k, k ≠ g → Foll n (x k).1 → |(x j).1 - β| ≤ |(x k).1 - β| := by
    intro j hj hj'
    have h0 : gap col x X j ≠ 0 := by
      rw [gap_eq, one j hj hj', lev j hj hj']
      intro h1; exact hne (by unfold row; linarith)
    obtain ⟨β, p, hp, -, -, h4, -⟩ := (V.others j hj hj').2 h0
    exact ⟨β, hp.1, fun k hk hk' => h4 k hk hk' ((one k hk hk').trans (one j hj hj').symm)⟩
  obtain ⟨i, -, hig, -, hi⟩ := foll_ne h hn ho g g g
  obtain ⟨j, hji, hjg, -, hj⟩ := foll_ne h hn ho i g g
  obtain ⟨k, hki, hkg, hkj, hk⟩ := foll_ne h hn ho i g j
  obtain ⟨β₁, b1, c1⟩ := call i hig hi
  obtain ⟨β₂, b2, c2⟩ := call j hjg hj
  obtain ⟨β₃, b3, c3⟩ := call k hkg hk
  by_cases h12 : β₁ = β₂
  · subst h12; exact hji (SevenHaltSix.only_one h ho b1 hj hi (c2 i hig hi) (c1 j hjg hj))
  by_cases h13 : β₁ = β₃
  · subst h13; exact hki (SevenHaltSix.only_one h ho b1 hk hi (c3 i hig hi) (c1 k hkg hk))
  have h23 : β₂ = β₃ := by
    rcases (base_even ho).1 b1 with q1 | q1 <;> rcases (base_even ho).1 b2 with q2 | q2 <;> rcases (base_even ho).1 b3 with q3 | q3 <;> first
      | exact q2.trans q3.symm
      | exact absurd (q1.trans q2.symm) h12
      | exact absurd (q1.trans q3.symm) h13
  subst h23
  exact hkj (SevenHaltSix.only_one h ho b2 hk hj (c3 j hjg hj) (c2 k hkg hk))

/-- **The follower `g` stays within `1/4` of the row of the others** in a look with all leaders at home. -/
theorem band_look (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hg : Foll n (x g).1) (hT : Turn col x g ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (ha : a ∈ palette col) (one : ∀ j, j ≠ g → Foll n (x j).1 → col j = a) (lev : ∀ j, j ≠ g → Foll n (x j).1 → (x j).2 = R)
    (near : |(x g).2 - R| ≤ 1 / 4) : |z.2 - R| ≤ 1 / 4 := by
  rcases look_read h ho hg hT home with rfl | ⟨a', X, V, β, s, b0, b1, hz, hs, -⟩
  · exact near
  have hR := row_read V h hn ho one lev
  have v := abs_le.1 V.own.1
  have n1 := abs_le.1 near
  obtain rfl : a' = a := by
    refine rk_close V.mem ha (abs_lt.2 ?_)
    unfold row at v hR
    constructor <;> linarith [v.1, v.2, n1.1, n1.2]
  have s1 := abs_le.1 hs
  rw [hz, ← hR]
  exact abs_le.2 ⟨by nlinarith [n1.1, s1.1], by nlinarith [n1.2, s1.2]⟩

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n}
  {s t T N J : ℕ} {H R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- **The row and the home lines.**  The followers other than `g` rest at the height `R`; `g` is within `1/4` of it with its target; each leader is on the home line to `R`, and its
target is on this line too and not further out. -/
structure OnRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  others : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i
  gp : |(plc r α c t g).2 - R| ≤ 1 / 4
  gt : |(tgt r α c t g).2 - R| ≤ 1 / 4
  p : SevenMixed.Line b R (plc r α c t l)
  y : SevenMixed.Line b R (tgt r α c t l)
  o : offs b (tgt r α c t l).1 ≤ offs b (plc r α c t l).1
  p' : SevenMixed.Line b' R (plc r α c t l')
  y' : SevenMixed.Line b' R (tgt r α c t l')
  o' : offs b' (tgt r α c t l').1 ≤ offs b' (plc r α c t l').1

theorem OnRow.symm (S : OnRow r α c b b' l l' g R t) : OnRow r α c b' b l' l g R t := ⟨S.others, S.gp, S.gt, S.p', S.y', S.o', S.p, S.y, S.o⟩

/-- **A service begins while `g` has an old target.**  All robots but `g` rest, the followers at `R` and each leader exactly at home at `(β, R)`; `g` is at `R` too, with a pending
target at most `1/4` away; and a leader looks and has a good view. -/
def Begins (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i) ∧
    ((plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4 ∧ tgt r α c t g ≠ plc r α c t g) ∧
    (∀ β p, Leads (plc r α c t) β p → plc r α c t p = (β, R) ∧ tgt r α c t p = plc r α c t p) ∧
    ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p

/-- What is fixed in the whole stretch: the colours beside `g`, and the sizes. -/
structure Base8 (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (H : ℝ) (N J : ℕ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (T : ℕ) : Prop where
  O : Opn r α c e b b' l l' T
  n8 : 8 ≤ w.1.n
  low : Low r α c H l l'
  hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)
  hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)
  hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
  tm : Team x₀ w.1.col e
  cells : Settle.Cells x₀ e
  hg : Inner w.1.n (plc r α c 0 g).1
  mem : a ∈ palette w.1.col
  ne : a ≠ w.1.col g
  one : ∀ i, i ≠ g → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a

theorem Base8.symm (K : Base8 r α c e b b' l l' g a H N J x₀ T) : Base8 r α c e b' b l' l g a H N J x₀ T :=
  ⟨K.O.symm, K.n8, K.low.symm, K.hN, K.hJ, fun p hp => K.hP p hp.symm, K.tm, K.cells, K.hg, K.mem, K.ne, K.one⟩

theorem Base8.pair (K : Base8 r α c e b b' l l' g a H N J x₀ T) {β : ℝ} (hβ : Base w.1.n β) (t : ℕ) : Pair (plc r α c t) g β := by
  have D := K.O.duo
  have hco : ∀ {f}, Inner w.1.n (x₀ f).1 → Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).1 = (x₀ f).1 := fun hf =>
    have h := Settle.same_inner D.n5 K.cells (D.cells t) hf
    ⟨h, (Settle.inner_at D.n5 (D.cells t) h).trans (Settle.inner_at D.n5 K.cells hf).symm⟩
  have := K.n8
  obtain ⟨i, j, i1, j1, i2, j2, i3, j3, h⟩ := pair_ex (g := g) K.tm K.cells D.even (by omega) hβ (.inr K.n8)
  exact ⟨i, j, i1, j1, (hco i2).1, (hco j2).1, by rw [(hco i2).2]; exact i3, by rw [(hco j2).2]; exact j3, by rw [(hco i2).2, (hco j2).2]; exact h⟩

/-- A follower other than `g`. -/
theorem Base8.other (K : Base8 r α c e b b' l l' g a H N J x₀ T) (t : ℕ) : ∃ k, k ≠ g ∧ Inner w.1.n (plc r α c t k).1 := by
  obtain ⟨i, -, i1, -, i2, -⟩ := K.pair (K.O.duo.lead t).1 t
  exact ⟨i, i1, i2⟩

/-- **The followers in one event**: the others rest at `R`, and `g` stays within `1/4` of `R`. -/
theorem foll_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (ht : t ≤ T) (S : OnRow r α c b b' l l' g R t) :
    (∀ i, i ≠ g → Inner w.1.n (plc r α c (t + 1) i).1 → (plc r α c (t + 1) i).2 = R ∧ tgt r α c (t + 1) i = plc r α c (t + 1) i) ∧
      |(plc r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 := by
  have D := K.O.duo
  have n8 := K.n8
  have look : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
    intro i hi hT
    rcases S.p.1.1.eq_or_lt with z1 | z1
    · rcases S.p'.1.1.eq_or_lt with z2 | z2
      · exact .inr ⟨z1.symm, z2.symm⟩
      · exact .inl (SevenLastMono.out_stay K.O ht hi hT (D.lead' t) z2)
    · exact .inl (SevenLastMono.out_stay K.O ht hi hT (D.lead t) z1)
  have one : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t j).1 → w.1.col j = a := fun j hj _ hj' => K.one j hj (D.inner 0 hj')
  refine ⟨fun i hig hi => ?_, ?_⟩
  · have hi' := D.inner t hi
    obtain ⟨i1, i2⟩ := S.others i hig hi'
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by
        rw [e1, i2]; refine Prod.ext ?_ ?_
        · show _ + β * (_ - _) = _; ring
        · show _ + β * (_ - _) = _; ring
      rw [e2, e3]; exact ⟨i1, i2⟩
    · rw [e2]
      refine ⟨i1, ?_⟩
      rcases look hi' hT with h | ⟨z1, z2⟩
      · exact h
      have tm := team_in D z1.le z2.le
      have hR : row (R + rk (palette w.1.col) a + 1 / 2) (rk (palette w.1.col) a) = R := by unfold row; ring
      have h0 : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j = 0 := fun j hj hj' => by
        rw [gap_eq, one j hj hj' (inner_of tm hj'), (S.others j hj (inner_of tm hj')).1]; ring
      exact frozen_beside (Ξ := R + rk (palette w.1.col) a + 1 / 2) tm (by omega) D.even hi'.foll hig (D.inner t K.hg).foll hT (home_in D z1 z2) K.mem K.ne.symm
        (by rw [hR]; exact S.gp) (fun j hj hj' => one j hj hj' (inner_of tm hj')) (fun j hj hj' => by rw [h0 j hj hj', abs_zero]; norm_num)
        fun j hj hj' h => absurd (h0 j hj hj') h
  · rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e1, e2]
      refine ⟨?_, S.gt⟩
      show |(plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) - R| ≤ 1 / 4
      have p := abs_le.1 S.gp
      have q := abs_le.1 S.gt
      exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩
    · rw [e2]
      refine ⟨S.gp, ?_⟩
      rcases look (D.inner t K.hg) hT with h | ⟨z1, z2⟩
      · rw [h]; exact S.gp
      have tm := team_in D z1.le z2.le
      exact band_look tm (by omega) D.even (D.inner t K.hg).foll hT (home_in D z1 z2) K.mem (fun j hj hj' => one j hj hj' (inner_of tm hj'))
        (fun j hj hj' => (S.others j hj (inner_of tm hj')).1) S.gp

/-- **A leader with its target under the home line ends the start**, whatever the other leader does on its side of its base column: `SevenLastMono.over_of_sunk` with the pair of
followers that each half has beside `g` for `n ≥ 8`. -/
theorem under_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (row : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ tgt r α c t i = plc r α c t i)
    (p1 : 0 ≤ offs b (plc r α c t l).1) (p2 : 0 ≤ offs b (tgt r α c t l).1) (R₂ : Rim r α c b' l' t) (low : Below b' R (plc r α c t l')) (und : Under b' R (tgt r α c t l'))
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := K.O.duo
  have n8 := K.n8
  obtain ⟨k₁, k₀, n1, n0, i1, i0, o1, o0, lt⟩ := K.pair (D.lead' t).1 t
  obtain ⟨u, -, un, -, iu, -, ou, -, -⟩ := K.pair (D.lead t).1 t
  have one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => K.one i h1 (D.inner 0 h2)
  have on : OnCol w.1.n (plc r α c t u).1 := ⟨e u, (e u).isLt, Settle.inner_at D.n5 (D.cells t) iu⟩
  have on₀ : OnCol w.1.n (plc r α c t k₀).1 := ⟨e k₀, (e k₀).isLt, Settle.inner_at D.n5 (D.cells t) i0⟩
  obtain ⟨p0, t0⟩ := row k₀ n0 i0
  obtain ⟨q1, t1⟩ := row k₁ n1 i1
  obtain ⟨u', h1, h2⟩ := SevenLastMono.over_of_sunk (R := R) D (by omega) K.O.frame K.low K.hN K.hJ K.hP (k₀ := k₀) (k₁ := k₁) (u := u)
    ⟨i0.foll, i1.foll, iu.foll, (one k₁ n1 i1).trans (one k₀ n0 i0).symm, (one u un iu).trans (one k₀ n0 i0).symm, lt,
      own_closer (D.lead t).1 on ou fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 on₀ h o0), o0, o1⟩ i0 i1 iu
    ⟨p0, by rw [t0]; exact p0, by rw [q1, sub_self, abs_zero]; norm_num, by rw [t1, q1, sub_self, abs_zero]; norm_num, R₂, low, und, fun h => by
      rcases h with h | h
      · exact absurd p1 (not_le.2 h)
      · exact absurd p2 (not_le.2 h)⟩ hE
  exact K.O.opn u' h1 h2

/-- **One look of a leader on the home line.**  It goes on along the line, and if this is no homecoming, it stays, `2/5` outside, and `g` is not below `R`.  In every other case the
start is over in time, or a service begins while `g` has an old target. -/
theorem lead_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hl : r.Looks t l') (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    SevenMixed.Line b' R (tgt r α c (t + 1) l') ∧ offs b' (tgt r α c (t + 1) l').1 ≤ offs b' (plc r α c t l').1 ∧
      ((¬ ∃ H, HomeX (plc r α c t) H) → tgt r α c (t + 1) l' = plc r α c t l' ∧ offs b' (plc r α c t l').1 = 2 / 5 ∧ R ≤ (plc r α c t g).2) := by
  have O := K.O
  have D := O.duo
  have n8 := K.n8
  have hT := epochs_le hE
  obtain ⟨e0, e1, hTu⟩ := D.look hl
  obtain ⟨k, hkg, hk⟩ := K.other t
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · refine ⟨?_, ?_, fun h => absurd hH h⟩ <;> obtain ⟨H₁, hH₁⟩ := hH <;> obtain ⟨H', hH', β, b0, b1, hz⟩ := home_look D.n5 (D.lead' t) hH₁ hTu <;>
      obtain rfl : H' = R := (hH'.1 k hk).symm.trans (S.others k hkg hk).1
    · rw [hz]; exact S.p'.mix D.b0' (SevenMixed.Line.base b' H') b0 b1
    · rw [hz]
      show offs b' (_ + β * (b' - _)) ≤ _
      rw [offs_mix D.b0', offs_base D.b0']
      nlinarith [S.p'.1.1]
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exfalso
    have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.p.1.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) S.p'.1.1
    have tm := team_in D z1.le z2.le
    have home := home_in D z1 z2
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos K.mem
    have r2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have gp := abs_le.1 S.gp
    have hR : row (R + rk (palette w.1.col) a + 1 / 2) (rk (palette w.1.col) a) = R := by unfold row; ring
    have calm : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 →
        SevenLastFalls.Calm w.1.col (plc r α c t) g j (gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j) := fun j hj hj' => by
      have hj' := inner_of tm hj'
      have : gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) j = 0 := by
        rw [gap_eq, K.one j hj (D.inner 0 hj'), (S.others j hj hj').1]; ring
      rw [this]; exact ⟨by rw [abs_zero]; norm_num, fun h => absurd rfl h⟩
    have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) (R + rk (palette w.1.col) a + 1 / 2) g| := by
      rw [gap_eq]
      rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with h | h | h
      · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · exact absurd (rk_eq_of_mem K.mem (mem_palette _ _) h.symm) K.ne
      · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hgf := (D.inner t K.hg).foll
    obtain ⟨-, -, -, h2, h3⟩ := SevenLastMono.service_of_good tm (by omega) D.even home calm hgf far (by linarith) (fun j hj hj' => K.one j hj (D.inner 0 (inner_of tm hj')))
      (D.lead' t) hS
    rw [hR] at h2 h3
    have gR : (plc r α c t g).2 = R := h2.resolve_right fun h => by rw [gap_eq] at h; linarith
    have rest : ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p := fun β p hp => by
      have key : ∀ {β p}, β ≠ 0 → SevenMixed.Line β R (plc r α c t p) → SevenMixed.Line β R (tgt r α c t p) → offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1 →
          offs β (plc r α c t p).1 = 0 → tgt r α c t p = plc r α c t p := fun hβ h1 h2 h3 h4 => by
        have h5 := le_antisymm (h3.trans h4.le) h2.1.1
        exact Prod.ext (SevenReturns.offs_inj hβ (h5.trans h4.symm)) (by rw [h1.2, h2.2, h4, h5])
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key D.b0 S.p S.y S.o z1
      · exact key D.b0' S.p' S.y' S.o' z2
    by_cases hgr : tgt r α c t g = plc r α c t g
    · refine O.opn t (by omega) (SevenLastMono.over_of_restGood D (by omega) (funext fun i => ?_) home calm hgf far (D.lead' t) hS)
      by_cases hi : Inner w.1.n (plc r α c t i).1
      · by_cases hig : i = g
        · rw [hig]; exact hgr
        · exact (S.others i hig hi).2
      · unfold Inner at hi
        push Not at hi
        obtain ⟨β, h4, h5⟩ := hi
        exact rest β i ⟨h4, h5⟩
    · exact hno ⟨S.others, ⟨gR, S.gt, hgr⟩, fun β p hp => ⟨h3 β p hp, rest β p hp⟩, b', l', D.lead' t, hl, hS⟩
  -- a bad look
  have same : tgt r α c (t + 1) l' = plc r α c t l' := by
    obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, hS⟩
    refine (rest_or_under D.b0' S.p'.1.2 S.p'.2 ⟨k2, k1⟩).resolve_right fun hU => ?_
    have hF := (foll_next K (by omega) S).1
    have hne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
    have e3 : tgt r α c (t + 1) l = tgt r α c t l := by
      rcases D.one t l with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same h hl) hne
    refine under_ends (R := R) K hF (by rw [e1]; exact S.p.1.1) (by rw [e3]; exact S.y.1.1) ⟨by rw [e1]; exact S.p'.1.1, ?_, fun h => ?_⟩ ?_ hU hE
    · exact (le_min (by norm_num) S.p'.1.1).trans k1
    · rw [e1] at h; exact (lt_min (by norm_num) h).trans_le k1
    · rw [e1]; unfold Below; rw [min_eq_left S.p'.1.2, S.p'.2]
  rw [same]
  refine ⟨S.p', le_rfl, fun _ => ⟨rfl, ?_⟩⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e3, e4, hd⟩ := O.bad_look (by omega) hl hH hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have w1 := hW k hk
  have w2 := hW g (D.inner t K.hg)
  rw [(S.others k hkg hk).1] at w1
  have hy := S.p'
  unfold SevenMixed.Line at hy
  rw [same] at e3 e4 hd
  have hβ : β = 1 := by
    refine hd.resolve_right fun h => ?_
    have := pow_pos D.step_pos 2
    rw [sub_self, sub_self] at h
    have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
    linarith
  subst hβ
  rcases hA with ⟨k1, -, -, k4⟩ | ⟨k1, -, k3, -⟩ | ⟨k1, -, -⟩ | ⟨-, k2, -, k4⟩
  · exact ⟨k1, by rw [k1] at hy; linarith [hy.2]⟩
  · linarith
  · linarith [hy.1.1, hy.2]
  · linarith

/-- One event of a leader on the home line. -/
theorem lead_event (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    SevenMixed.Line b' R (plc r α c (t + 1) l') ∧ SevenMixed.Line b' R (tgt r α c (t + 1) l') ∧ offs b' (tgt r α c (t + 1) l').1 ≤ offs b' (plc r α c (t + 1) l').1 ∧
      offs b' (plc r α c (t + 1) l').1 ≤ offs b' (plc r α c t l').1 := by
  have D := K.O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have := S.o'
    rw [e2, e3]
    exact ⟨by rw [e1]; exact S.p'.mix D.b0' S.y' b0 b1, S.y', by nlinarith, by nlinarith⟩
  · obtain ⟨h1, h2, -⟩ := lead_next K S hl hno hE
    rw [e2]; exact ⟨S.p', h1, h2, le_rfl⟩

/-- **One event keeps the state**, or a service begins. -/
theorem onRow_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : OnRow r α c b b' l l' g R (t + 1) := by
  have hT := epochs_le hE
  obtain ⟨h1, h2, h3⟩ := foll_next K (by omega) S
  obtain ⟨p1, p2, p3, -⟩ := lead_event K S hno hE
  obtain ⟨q1, q2, q3, -⟩ := lead_event K.symm S.symm hno hE
  exact ⟨h1, h2, h3, q1, q2, q3, p1, p2, p3⟩

/-- `g` rests off the row, or both leaders are on their base columns: then nobody is called home. -/
def Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((plc r α c t g).2 ≠ R ∧ tgt r α c t g = plc r α c t g) ∨ (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0)

theorem Off.no_home (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (A : Off r α c b b' l l' g R t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := K.O.duo
  rcases A with ⟨h1, -⟩ | ⟨z1, z2⟩
  · rintro ⟨H', hH⟩
    obtain ⟨k, hkg, hk⟩ := K.other t
    exact h1 ((hH.1 g (D.inner t K.hg)).trans ((hH.1 k hk).symm.trans (S.others k hkg hk).1))
  · exact SevenLastMono.no_home_in D z1.le z2.le

theorem off_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R t) (hno : ¬ Begins r α c g R t)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) (A : Off r α c b b' l l' g R t) : Off r α c b b' l l' g R (t + 1) := by
  have D := K.O.duo
  have hT := epochs_le hE
  have homes : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 → Off r α c b b' l l' g R (t + 1) := fun ⟨z1, z2⟩ => by
    obtain ⟨p1, -, -, p4⟩ := lead_event K S hno hE
    obtain ⟨q1, -, -, q4⟩ := lead_event K.symm S.symm hno hE
    exact .inr ⟨le_antisymm (q4.trans z1.le) q1.1.1, le_antisymm (p4.trans z2.le) p1.1.1⟩
  rcases A with ⟨h1, h2⟩ | A
  swap
  · exact homes A
  rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT'⟩
  · have e3 : plc r α c (t + 1) g = plc r α c t g := by
      rw [e1, h2]; refine Prod.ext ?_ ?_
      · show _ + β * (_ - _) = _; ring
      · show _ + β * (_ - _) = _; ring
    exact .inl ⟨by rw [e3]; exact h1, by rw [e2, e3]; exact h2⟩
  · by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact .inl ⟨by rw [e2]; exact h1, by rw [e2]; exact SevenLastMono.out_stay K.O (by omega) (D.inner t K.hg) hT' (D.lead t) z1⟩
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact .inl ⟨by rw [e2]; exact h1, by rw [e2]; exact SevenLastMono.out_stay K.O (by omega) (D.inner t K.hg) hT' (D.lead' t) z2⟩
    exact homes ⟨le_antisymm (not_lt.1 z1) S.p.1.1, le_antisymm (not_lt.1 z2) S.p'.1.1⟩

/-- **If `g` leaves the row before a leader has a good view, the start is over.**  From a time at which the others rest on the row `R`, `g` has a target off it, and the leaders are
on the home line: in an open run a service begins within three epochs, while `g` is on the row and its target is not. -/
theorem begins_of_onRow (K : Base8 r α c e b b' l l' g a H N J x₀ T) (S : OnRow r α c b b' l l' g R s) (hgt : (tgt r α c s g).2 ≠ R)
    (hE : r.EpochsBetween (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Begins r α c g R τ ∧ r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T := by
  by_contra hno'
  push Not at hno'
  have O := K.O
  have D := O.duo
  obtain ⟨u₃, ⟨u₁, E₁, u₂, E₂, u₃', E₃, h₃⟩, hE⟩ := epochs_add 3 hE
  have h₃ : u₃' ≤ u₃ := h₃
  have hu := epochs_le hE
  have hno : ∀ τ, s ≤ τ → τ ≤ u₃ → ¬ Begins r α c g R τ := fun τ h1 h2 h3 => hno' τ h1 (h2.trans hu) h3 (epochs_earlier h2 hE)
  have E' : ∀ {t}, t < u₃ → r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T := fun h => epochs_earlier h hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E₁ g
  obtain ⟨v', v1', v2', v3', -⟩ := SevenLooseCut.next_look D E₂ l'
  obtain ⟨v'', v1'', v2'', v3'', -⟩ := SevenLooseCut.next_look D E₃ l
  have rows : ∀ t, s ≤ t → t ≤ u₃ → OnRow r α c b b' l l' g R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => onRow_next K (ih (by omega)) (hno t ht (by omega)) (E' (by omega))
  have off : ∀ t, v ≤ t → t ≤ u₃ → Off r α c b b' l l' g R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨by rw [v4]; exact hgt, by rw [v5, v4]⟩
    | succ t ht ih => exact fun h => off_next K (rows t (by omega) (by omega)) (hno t (by omega) (by omega)) (E' (by omega)) (ih (by omega))
  -- the first look of `l'` leaves it `2/5` outside, and there it stays
  obtain ⟨m1, m2, -⟩ := (lead_next K (rows v' (by omega) (by omega)) v3' (hno v' (by omega) (by omega)) (E' (by omega))).2.2
    ((off v' (by omega) (by omega)).no_home K (rows v' (by omega) (by omega)))
  have stay : ∀ t, v' + 1 ≤ t → t ≤ u₃ → offs b' (plc r α c t l').1 = 2 / 5 ∧ tgt r α c t l' = plc r α c t l' := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := (D.look v3').2.1
      rw [this]; exact ⟨m2, m1⟩
    | succ t ht ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · have e3 : plc r α c (t + 1) l' = plc r α c t l' := by
          rw [e1, i2]; refine Prod.ext ?_ ?_
          · show _ + β * (_ - _) = _; ring
          · show _ + β * (_ - _) = _; ring
        rw [e2, e3]; exact ⟨i1, i2⟩
      · rw [e2]
        exact ⟨i1, ((lead_next K (rows t (by omega) (by omega)) hl (hno t (by omega) (by omega)) (E' (by omega))).2.2
          ((off t (by omega) (by omega)).no_home K (rows t (by omega) (by omega)))).1⟩
  have S₂ := rows v'' (by omega) (by omega)
  obtain ⟨-, k2, k3⟩ := (lead_next K.symm S₂.symm v3'' (hno v'' (by omega) (by omega)) (E' (by omega))).2.2 ((off v'' (by omega) (by omega)).no_home K S₂)
  have k4 := (stay v'' (by omega) (by omega)).1
  refine O.no_wait (t := v'') (by omega) ⟨R + 1 / 10, fun β p hp => ?_, fun f hf => ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k2, by rw [S₂.p.2, k2]; norm_num⟩
    · exact ⟨k4, by rw [S₂.p'.2, k4]; norm_num⟩
  · by_cases hfg : f = g
    · rw [hfg]; linarith
    · rw [(S₂.others f hfg hf).1]; linarith

/-- No other follower is closer to some base than `g`. -/
def NextToBase {n : ℕ} (x : Fin n → ℝ × ℝ) (g : Fin n) : Prop := ∃ β, Base n β ∧ ∀ k, k ≠ g → Inner n (x k).1 → |(x g).1 - β| ≤ |(x k).1 - β|

/-- **A follower that is not the closest one to a base never gets a target off the row** in the one-row start: only a caller goes `1/4` off its row. -/
theorem stays_on_row {X : ℝ} {τ : ℕ} (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hg : Inner w.1.n (plc r α c t g).1)
    (V : Views w.1.col (plc r α c t) g a X) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hR : row X (rk (palette w.1.col) a) = R)
    (h0 : tgt r α c t = plc r α c t) (hC : ¬ NextToBase (plc r α c t) g) (hτ : τ ≤ T)
    (rims : ∀ σ, t ≤ σ → σ ≤ τ → Rim r α c b l σ ∧ Rim r α c b' l' σ)
    (froz : ∀ σ, t ≤ σ → σ ≤ τ → ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c σ i).2 = R) :
    ∀ σ, t ≤ σ → σ ≤ τ → (plc r α c σ g).2 = R ∧ (tgt r α c σ g).2 = R := by
  have D := O.duo
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base =>
    intro _
    have h1 : (plc r α c t g).2 = R := by
      by_contra hne
      rw [← hR] at hne
      obtain ⟨β, p, hp, -, -, h4⟩ := V.own.2 (sub_ne_zero.2 hne)
      exact hC ⟨β, hp.1, fun k hk hk' => h4 k hk hk'.foll (one k hk hk')⟩
    exact ⟨h1, by rw [h0]; exact h1⟩
  | succ σ hσ ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one σ g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · refine ⟨?_, by rw [e2]; exact i2⟩
      rw [e1]
      show (plc r α c σ g).2 + β * ((tgt r α c σ g).2 - (plc r α c σ g).2) = R
      rw [i1, i2]; ring
    · refine ⟨by rw [e2]; exact i1, ?_⟩
      obtain ⟨R₁, R₂⟩ := rims σ hσ (by omega)
      have hi := D.inner σ hg
      rcases stay_or_home O (by omega) R₁ R₂ hi hT with h1 | ⟨z1, z2⟩
      · rw [h1]; exact i1
      have tm' := team_in D z1.le z2.le
      rcases look_read tm' D.even hi.foll hT (home_in D z1 z2) with h1 | ⟨a', X', V', β, s, -, -, hz, -, hs⟩
      · rw [h1]; exact i1
      have hR' := row_read V' tm' hn D.even (fun j hj hj' => one j hj (D.inner t (inner_of tm' hj')))
        (fun j hj hj' => froz σ hσ (by omega) j hj (D.inner t (inner_of tm' hj')))
      have v := abs_le.1 V'.own.1
      obtain rfl : a' = a := by
        refine rk_close V'.mem V.mem (abs_lt.2 ?_)
        unfold row at v hR'
        constructor <;> linarith [v.1, v.2]
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨β', p, hp, -, h4⟩ := hs hne
        refine hC ⟨β', hp.1, fun k hk hk' => ?_⟩
        have := h4 k hk (D.inner σ hk').foll (one k hk hk')
        rwa [D.column σ hg, D.column σ hk'] at this
      rw [hz, hs0, ← hR', i1]; ring

/-- **The one-row start for `n ≥ 8`: `g` leaves the row before a leader has a good view, or the start is over.**  All robots rest and the leaders are at home; `g` looks and takes the
foreign colour `a` for its own; the others have the colour `a` and one height.  Then the start is over in time, or at some time a service begins on the row of `a` while the target of
`g` is still off it.  The beginning of the proof is that of `SevenLastMono.over_or_held`, which keeps too little of the history for this conclusion. -/
theorem over_or_begins {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1))) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (Base8 r α c e b b' l l' g a H N J (plc r α c t) T ∧ NextToBase (plc r α c t) g ∧ ∃ τ, t ≤ τ ∧ τ ≤ T ∧
      Begins r α c g (row X (rk (palette w.1.col) a)) τ ∧ r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T) := by
  have hn : 6 ≤ w.1.n := by omega
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  obtain ⟨T₀, E₁, E₂⟩ := epochs_add _ hE
  have hT₀ := epochs_le E₂
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have row0 : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi hi' =>
    views_row V tm hn D.even (fun j hj hj' => one j hj (inner_of tm hj')) (fun j k hj hk hj' hk' => lev j k hj hk (inner_of tm hj') (inner_of tm hk')) hi hi'.foll
  generalize hRow : row X (rk (palette w.1.col) a) = R at row0 hB
  -- the followers have the colours of both leaders
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    have two : ∀ {i j k : Fin w.1.n}, (∃ β, Leads (plc r α c t) β i) → (∃ β, Leads (plc r α c t) β j) → (∃ β, Leads (plc r α c t) β k) → j ≠ i → k = i ∨ k = j := by
      rintro i j k ⟨β₁, h1⟩ ⟨β₂, h2⟩ ⟨β₃, h3⟩ hne
      rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
    intro p hp
    have hp' : ∃ β, Leads (plc r α c t) β p := by
      rcases hp with rfl | rfl
      · exact ⟨b, D.lead t⟩
      · exact ⟨b', D.lead' t⟩
    obtain ⟨j, j1, j2⟩ := tm.twice p
    rcases tm.foll_or j with hj | hj
    · exact ⟨j, D.inner 0 (inner_of tm hj), j2⟩
    obtain ⟨k, k1, k2⟩ := tm.twice g
    have hk : ∃ β, Leads (plc r α c t) β k := (tm.foll_or k).resolve_left fun h => ha ((one k k1 (inner_of tm h)).symm.trans k2)
    refine ⟨g, D.inner 0 hg, k2.symm.trans ?_⟩
    rcases two hp' hj hk j1 with rfl | rfl
    · rfl
    · exact j2
  have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| := foreign_far V ha
  have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have rk2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have rk3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have rk4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have c0 := abs_le.1 (lost_close V (.inl rfl))
  have hc0 := c0
  rw [gap_eq] at hc0
  refine hO ?_
  suffices h : ∃ u ≤ T₀, Over r α c u by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, h1.trans hT₀, h2⟩
  refine over_of_quiet (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hg
    (fun i hi hi' => ⟨V.calm hi hi'.foll, by rw [h0]; exact V.calm hi hi'.foll⟩) (D.look hl).1 far (abs_le.2 ⟨by linarith [c0.1], by linarith [c0.2]⟩) (by linarith [hc0.2])
    ?_ E₁
  intro O τ h1 h2 S Q
  by_contra hQ
  have Sτ := S τ h1 le_rfl
  have frozen := others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S τ h1 le_rfl
  have back : ∀ {k}, Inner w.1.n (plc r α c τ k).1 → Inner w.1.n (plc r α c t k).1 := fun h => D.inner t h
  have rowτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (plc r α c τ i).2 = R ∧ tgt r α c τ i = plc r α c τ i := fun i hi hi' => by
    obtain ⟨k1, k2⟩ := frozen i hi (back hi')
    rw [k2, k1]; exact ⟨row0 i hi (back hi'), rfl⟩
  have near := abs_le.1 (lost_close V Sτ.2)
  rw [gap_eq] at near
  -- the first time that is not quiet: all are on the home line
  have line : (plc r α c τ g).2 = R ∧ (∀ β p, Leads (plc r α c τ) β p →
      (0 ≤ offs β (plc r α c τ p).1 ∧ offs β (plc r α c τ p).1 ≤ 2 / 5) ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4) ∧
      (tgt r α c τ = plc r α c τ → Over r α c τ) := by
    by_cases hH' : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨H', hH'⟩ := hH'
      obtain ⟨k, -, kg, -, hk⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
      obtain rfl : R = H' := (rowτ k kg (D.inner τ (inner_of tm hk))).1.symm.trans (hH'.1 k (D.inner τ (inner_of tm hk)))
      refine ⟨hH'.1 g (D.inner τ hg), hH'.2.1, fun h => ?_⟩
      exact D.homing_over hH' (fun i hi => by rw [h]; exact hH'.1 i hi) ⟨by rw [h]; exact hH'.2.1 b l (D.lead τ), by rw [h]⟩ (by rw [h])
    · obtain ⟨p, ⟨β, hp⟩, hS⟩ : ∃ p, (∃ β, Leads (plc r α c τ) β p) ∧ Snd w.1.col (plc r α c τ) p := by
        by_contra hno
        push Not at hno
        exact hQ ⟨hH', hno l ⟨b, D.lead τ⟩, hno l' ⟨b', D.lead' τ⟩⟩
      have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 p hS) Sτ.1.rim.1
      have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' p hS) Sτ.1.rim'.1
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) Sτ.1 z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := service_of_good tm' hn D.even home hK hgf (Sτ.2.far far) Sτ.1.low.1 (fun j hj hj' => one j hj (back (inner_of tm' hj'))) hp hS
      rw [hRow] at k2 k3
      refine ⟨k2.resolve_right fun k => ?_, fun β p hp => ?_, fun h => over_of_restGood D hn h home hK hgf (Sτ.2.far far) hp hS⟩
      · rw [gap_eq, ← hRow] at k
        unfold row at k
        linarith [near.1]
      · rw [k3 β p hp]
        show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ R = R + offs β β / 4
        rw [offs_base (ne_zero D.n5 D.even hp.1)]; norm_num
  obtain ⟨gR, line, atRest⟩ := line
  have O' : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hO ⟨u, h1, h2⟩⟩
  have K : Base8 r α c e b b' l l' g a H N J (plc r α c t) T := ⟨O', n8, hH, hN, hJ, hP, tm, D.cells t, D.inner 0 hg, V.mem, ha,
    fun i hi hi' => one i hi (D.inner t hi')⟩
  have E₃ := epochs_earlier h2 E₂
  have E₄ := epochs_fewer E₃ (Nat.le_add_left _ _)
  have low : ∀ β p, Leads (plc r α c τ) β p → Below β R (plc r α c τ p) := fun β p hp => by
    unfold Below; rw [min_eq_left (line β p hp).1.2, (line β p hp).2]
  have k' := line b' l' (D.lead' τ)
  have k := line b l (D.lead τ)
  have u' := (rest_or_under D.b0' k'.1.2 k'.2 (falls_on D (by rw [h0]) τ h1 Q)).resolve_right fun h =>
    under_ends K rowτ Sτ.1.rim.1 Sτ.1.rim.2.1 Sτ.1.rim' (low _ _ (D.lead' τ)) h E₄
  have u := (rest_or_under D.b0 k.1.2 k.2 (falls_on D.symm (by rw [h0]) τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩)).resolve_right fun h =>
    under_ends K.symm rowτ Sτ.1.rim'.1 Sτ.1.rim'.2.1 Sτ.1.rim (low _ _ (D.lead τ)) h E₄
  have near' := abs_le.1 (lost_close V Sτ.1.lost)
  have hrow : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hRow.symm
  have gt : |(tgt r α c τ g).2 - R| ≤ 1 / 4 := abs_le.2 ⟨by linarith [near'.1], by linarith [near'.2]⟩
  have hgr : (tgt r α c τ g).2 ≠ R := fun h => hO ⟨τ, h2.trans hT₀, atRest (funext fun i => by
    by_cases hi : Inner w.1.n (plc r α c τ i).1
    · by_cases hig : i = g
      · rw [hig]
        have hc' : Settle.Cells (tgt r α c τ) e := fun j => ((D.stay τ).2 j).2
        refine Prod.ext ?_ (h.trans gR.symm)
        rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells τ) hc' (D.inner τ hg)), Settle.inner_at D.n5 (D.cells τ) (D.inner τ hg)]
      · exact (rowτ i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      rcases D.third ⟨h3, h4⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact u
      · exact u')⟩
  obtain ⟨τ', h3, h4, h5, h6⟩ := begins_of_onRow K (s := τ) (R := R) ⟨rowτ, by rw [gR, sub_self, abs_zero]; norm_num, gt, k, by rw [u]; exact k, by rw [u],
    k', by rw [u']; exact k', by rw [u']⟩ hgr E₃
  have close : NextToBase (plc r α c t) g := by
    by_contra hC
    refine hgr (stays_on_row O' hn hg V one hRow h0 hC (h2.trans hT₀) (fun σ h7 h8 => ⟨(S σ h7 h8).1.rim, (S σ h7 h8).1.rim'⟩)
      (fun σ h7 h8 i hi hi' => ?_) τ h1 le_rfl).2
    rw [(others_frozen O hn tm hg V ha one (fun i _ _ => by rw [h0]) h2 S σ h7 h8 i hi hi').1]; exact row0 i hi hi'
  exact hB K close τ' (h1.trans h3) h4 h5 h6

/-- **A last step at rest for `n ≥ 8`**, with no hypothesis on the colours or heights beside the follower that moves: the start is over in time, or at some time a service begins while
the follower that moved has an old target off the row. -/
theorem over_or_begins_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a R τ, Base8 r α c e b b' l l' g a H N J (plc r α c t) T ∧ NextToBase (plc r α c t) g ∧ t ≤ τ ∧ τ ≤ T ∧ Begins r α c g R τ ∧
      r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T := by
  have hn : 6 ≤ w.1.n := by omega
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine hO (SevenLastMono.over_of_restStep_of D hn hF hH hN hJ h0 hb (fun g a X hc V ha => ?_) h (epochs_fewer hE (by unfold sunkEpochs; omega)))
  by_cases hU : SevenLastMono.Uneven r α c t g
  · exact SevenLastMono.over_of_uneven D hn hF hH hN hJ h0 hb hc V ha hU (epochs_fewer hE (by omega))
  unfold SevenLastMono.Uneven at hU
  push Not at hU
  -- one row: the others have one colour, the one that `g` reads, or `SevenLastMono.over_of_foreign_open` applies
  by_cases one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  swap
  · push Not at one
    obtain ⟨i, h1, h2, h3⟩ := one
    exact SevenLastMono.over_of_foreign_open D hn hF hH hN hJ (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩) hc.1 hc.2.1 V ha
      (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) (.inl ⟨i, h1, h2, h3⟩) (epochs_fewer hE (by omega))
  exact (over_or_begins D n8 hF hH hN hJ h0 hb hc.1 hc.2.1 V ha one (fun i j h1 h2 h3 h4 => (hU.1 i j h1 h2 h3 h4).2) (epochs_fewer hE (by omega))).resolve_right
    fun ⟨K, C, τ, h1, h2, h3, h4⟩ => hB g a _ τ K C h1 h2 h3 h4

/-- **A leader outside ends the start if two followers rest at different heights.**  While a leader is outside, no follower gets a new target and no leader has a good view, so the two
heights stay different and nobody is called home. -/
theorem outside_ends {f f' : Fin w.1.n} (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hf : Inner w.1.n (plc r α c s f).1) (hf' : Inner w.1.n (plc r α c s f').1)
    (rf : tgt r α c s f = plc r α c s f) (rf' : tgt r α c s f' = plc r α c s f') (ne : (plc r α c s f).2 ≠ (plc r α c s f').2)
    (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have rest : ∀ {i t}, t ≤ T → Inner w.1.n (plc r α c t i).1 → 0 < offs b' (plc r α c t l').1 → tgt r α c t i = plc r α c t i →
      plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c t i := by
    intro i t ht hi h1 h2
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · refine ⟨?_, by rw [e2, h2]⟩
      rw [e1, h2]; refine Prod.ext ?_ ?_
      · show _ + β * (_ - _) = _; ring
      · show _ + β * (_ - _) = _; ring
    · exact ⟨by rw [e2], SevenLastMono.out_stay O ht hi hT (D.lead' t) h1⟩
  have key : ∀ t, s ≤ t → t ≤ T → (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧
      (plc r α c t f = plc r α c s f ∧ tgt r α c t f = plc r α c t f) ∧ plc r α c t f' = plc r α c s f' ∧ tgt r α c t f' = plc r α c t f' := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, ⟨rfl, rf⟩, rfl, rf'⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨i1, i2⟩, ⟨i3, i4⟩, i5, i6⟩ := ih (by omega)
      obtain ⟨j1, j2⟩ := rest (by omega) (D.inner t hf) i1 i4
      obtain ⟨j3, j4⟩ := rest (by omega) (D.inner t hf') i1 i6
      refine ⟨?_, ⟨j1.trans i3, j2.trans j1.symm⟩, j3.trans i5, j4.trans j3.symm⟩
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        rw [e2, e3]
        refine ⟨?_, i2⟩
        rcases b1.eq_or_lt with rfl | b1
        · linarith
        · nlinarith [mul_nonneg b0 i2.le, mul_pos (sub_pos.2 b1) i1]
      · rw [e2]
        have hH' : ¬ ∃ H, HomeX (plc r α c t) H := by
          rintro ⟨H', hH'⟩
          refine ne ?_
          rw [← i3, ← i5]
          exact (hH'.1 f (D.inner t hf)).trans (hH'.1 f' (D.inner t hf')).symm
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hH', SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine O.outside_end hB hR (N := N) h (fun t h1 h2 => ?_) (by linarith) hE
  rintro ⟨H', hH'⟩
  obtain ⟨-, ⟨i3, -⟩, i5, -⟩ := key t h1 h2
  refine ne ?_
  rw [← i3, ← i5]
  exact (hH'.1 f (D.inner t hf)).trans (hH'.1 f' (D.inner t hf')).symm

/-! ## After the service has begun -/

section left

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R X ρ v : ℝ} {g i j l k₀ k₁ : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **One *Look* in an orderly state** keeps the order, whatever the other targets are. -/
theorem order_look (h : Team x col e) (hC : Service.InOrder col x y X) (hT : Turn col x i ρ z) (hy : y i = x i) :
    Service.InOrder col x (Function.update y i z) X := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hTl := Service.team_shift h (x i).2
  have hv0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hs := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hlook := Service.inOrder_look (y' := lower (x i).2 (Function.update y i z)) (β := β) hTl
    (Service.inOrder_shift _ hC) hQ hv0 hs (by unfold lower; rw [hy]) b0 b1 (by
      unfold lower partWay
      rw [Function.update_self, hz]
      unfold partWay
      refine Prod.ext rfl ?_
      simp only; ring) (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
  have := Service.inOrder_shift (-(x i).2) hlook
  rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this

/-- **While the closest follower `g` of a half waits on the level**, its leader is on the ray of `g`, not on the way back, and the others of the half rest. -/
theorem ray_of_order (h : Team x col e) (hC : Service.InOrder col x y R) (hl : Leads x b l) (hg : Foll n (x g).1) (og : Own b (x g).1) (gR : (x g).2 = R)
    (near : ∀ k, k ≠ g → Foll n (x k).1 → Own b (x k).1 → |(x g).1 - b| < |(x k).1 - b|) :
    (∃ s s' : ℝ, 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1 ∧ x l = onWay b R (signalFor col x b R g) s ∧ y l = onWay b R (signalFor col x b R g) s') ∧
      ∀ k, k ≠ g → Foll n (x k).1 → Own b (x k).1 → y k = x k := by
  have off : (x g).2 ≠ rowOf col R g := by
    have := rowOf_le col R g
    rw [gR]; intro h; linarith
  rcases hC.1 with ⟨S, O⟩ | F
  swap
  · exfalso
    have h1 := (abs_le.1 (F.foll g hg).2.1).2
    have := rowOf_le col R g
    unfold gap at h1
    rw [gR] at h1; linarith
  obtain ⟨O1, O2⟩ := O b l hl
  refine ⟨?_, fun k hk hf ho => ?_⟩
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, -, c2⟩ := S.lead b l hl
    by_cases hfg : f = g
    · subst hfg
      exact ⟨s, s', s0, not_lt.1 fun hh => off (c2 hh), s1', e1, e2⟩
    have z0 : s = 0 := by
      by_contra hne
      exact off (O1 f hf ho s (lt_of_le_of_ne s0 (Ne.symm hne)) s1 e1 g hg og (near f hfg hf ho))
    have z0' : s' = 0 := by
      by_contra hne
      exact off (O2 f hf ho s' (lt_of_le_of_ne s0' (Ne.symm hne)) s1' e2 g hg og (near f hfg hf ho))
    refine ⟨0, 0, le_rfl, le_rfl, zero_le_one, ?_, ?_⟩
    · rw [e1, z0, onWay_zero, onWay_zero]
    · rw [e2, z0', onWay_zero, onWay_zero]
  · rcases (S.foll k hf).2 with ⟨h1, -⟩ | ⟨-, -, -, b₁, l₁, hl₁, ho₁, h1, -⟩
    · exact h1
    · exfalso
      obtain rfl := own_unique hl.1 hl₁.1 (h.onCol hf) ho ho₁
      obtain rfl := h.lead_one hl hl₁
      exact off (O1 k hf ho 1 one_pos le_rfl (by rw [h1, onWay_one]) g hg og (near k hk hf ho))

/-- **The places after `g` has left the row**: two followers `k₀`, `k₁` of the half of the leader `l` are on `R`, `g` is off it by at most `1/4`, `l` is below `R`, and if `g`
is below `R`, then `l` is at no signal point for `g`. -/
structure Strewn (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b R : ℝ) (g k₀ k₁ l : Fin n) (a : Fin m) : Prop where
  lead : Leads x b l
  fg : Inner n (x g).1
  f0 : Inner n (x k₀).1
  f1 : Inner n (x k₁).1
  og : Own b (x g).1
  o0 : Own b (x k₀).1
  o1 : Own b (x k₁).1
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  n01 : k₁ ≠ k₀
  c0 : col k₀ = a
  c1 : col k₁ = a
  cg : col g ≠ a
  p0 : (x k₀).2 = R
  p1 : (x k₁).2 = R
  sep : (x g).2 ≠ R
  near : |(x g).2 - R| ≤ 1 / 4
  low : (x l).2 < R
  far : (x g).2 < R → ∀ k, 1 ≤ k → k ≤ (palette col).card → x l ≠ sig n (palette col).card b R (x g).1 k

theorem Strewn.swap (S : Strewn col x b R g k₀ k₁ l a) : Strewn col x b R g k₁ k₀ l a :=
  ⟨S.lead, S.fg, S.f1, S.f0, S.og, S.o1, S.o0, S.n1, S.n0, S.n01.symm, S.c1, S.c0, S.cg, S.p1, S.p0, S.sep, S.near, S.low, S.far⟩

theorem Strewn.ranks (S : Strewn col x b R g k₀ k₁ l a) : (1 : ℝ) ≤ rk (palette col) a ∧ (1 : ℝ) ≤ rk (palette col) (col g) ∧
    1 ≤ |(rk (palette col) a : ℝ) - rk (palette col) (col g)| := by
  have ha : a ∈ palette col := S.c0 ▸ mem_palette col k₀
  refine ⟨by exact_mod_cast rk_pos ha, by exact_mod_cast rk_pos (mem_palette col g), ?_⟩
  by_contra h
  exact S.cg (rk_close ha (mem_palette col g) (not_le.1 h)).symm

/-- **`l` is at no signal point for `g`** under a level that fits `R`, with `g` not above this level. -/
theorem Strewn.nosig (S : Strewn col x b R g k₀ k₁ l a) (h : Team x col e) (hX : R = X ∨ R = row X (rk (palette col) a)) (hg : (x g).2 ≤ X) {k : ℕ} (k1 : 1 ≤ k)
    (k2 : k ≤ (palette col).card) : x l ≠ sig n (palette col).card b X (x g).1 k := by
  intro he
  obtain ⟨s, a', d, -, ha, hd, hsq, -, e1⟩ := sig_form S.lead.1 (h.onCol S.fg.foll) S.og S.fg.foll k1 k2
  have e2 : (x l).2 = X - d := by rw [he, e1]
  have hd1 : d < 1 := by nlinarith
  rcases hX with rfl | hX
  · exact S.far (lt_of_le_of_ne hg S.sep) k k1 k2 he
  · have := S.ranks.1
    have := S.low
    unfold row at hX
    linarith

/-- `R` and `g` are not both on a level or on their rows under it. -/
theorem Strewn.levels (S : Strewn col x b R g k₀ k₁ l a) (h0 : R = X ∨ R = row X (rk (palette col) a)) (hg : (x g).2 = X ∨ (x g).2 = rowOf col X g) : False := by
  obtain ⟨r1, r2, r3⟩ := S.ranks
  have n := abs_le.1 S.near
  unfold rowOf at hg
  unfold row at h0 hg
  rcases h0 with h0 | h0 <;> rcases hg with hg | hg
  · exact S.sep (hg.trans h0.symm)
  · linarith [n.1]
  · linarith [n.2]
  · rcases le_abs.1 r3 with r | r <;> linarith [n.1, n.2]

/-- `R` and `g` are not both within `1/4` of their rows under a level. -/
theorem Strewn.apart (S : Strewn col x b R g k₀ k₁ l a) (h0 : |R - row X (rk (palette col) a)| ≤ 1 / 4) (hg : |(x g).2 - rowOf col X g| ≤ 1 / 4) : False := by
  obtain ⟨-, -, r3⟩ := S.ranks
  have n := abs_le.1 S.near
  have n0 := abs_le.1 h0
  have n1 := abs_le.1 hg
  unfold rowOf at n1
  unfold row at n0 n1
  rcases le_abs.1 r3 with r | r <;> linarith [n.1, n.2, n0.1, n0.2, n1.1, n1.2]

/-- **No leader has a good view then.** -/
theorem Strewn.blind (S : Strewn col x b R g k₀ k₁ l a) (h : Team x col e) (hj : Leads x β j) : ¬ Snd col x j := by
  rintro ⟨c, -, -, X, hI⟩
  have mem : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ Finset.univ.image fun i => (x i, if i = j then c else col i) := fun {f} hf =>
    Finset.mem_image.2 ⟨f, Finset.mem_univ _, by rw [ite_eq_right (SevenLooseHalt.ne_of h hf hj)]⟩
  rcases hI with hI | hI
  · obtain ⟨-, I2, -⟩ := hI
    have one : ∀ {f}, Foll n (x f).1 → Own b (x f).1 → (x f).2 = X ∨ (x f).2 = rowOf col X f ∨ (x l = signalFor col x b X f ∧ (x f).2 < X) := fun {f} hf ho => by
      rcases I2 _ (mem hf) hf with (h1 | h1) | ⟨b₁, hb₁, ho₁, ⟨-, h4⟩, q, hq, hw, h3⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · obtain rfl := own_unique S.lead.1 hb₁ (h.onCol hf) ho ho₁
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
        obtain rfl := h.lead_one S.lead ⟨hb₁, hw⟩
        exact .inr (.inr ⟨h3, h4⟩)
    have hg : R = X ∨ R = row X (rk (palette col) a) → False := fun hR => by
      rcases one S.fg.foll S.og with h1 | h1 | ⟨h1, h2⟩
      · exact S.levels hR (.inl h1)
      · exact S.levels hR (.inr h1)
      · exact S.nosig h hR h2.le (rk_pos (mem_palette col g)) (rk_le _ _) h1
    rcases one S.f0.foll S.o0 with h1 | h1 | ⟨h1, -⟩
    · exact hg (.inl (S.p0.symm.trans h1))
    · exact hg (.inr (by rw [← S.p0, h1, ← S.c0]; rfl))
    rcases one S.f1.foll S.o1 with h2 | h2 | ⟨h2, -⟩
    · exact hg (.inl (S.p1.symm.trans h2))
    · exact hg (.inr (by rw [← S.p1, h2, ← S.c1]; rfl))
    exact S.n01 (h.signal_inj (Ξ := X) (s := 1) S.lead.1 S.f1.foll S.o1 S.f0.foll S.o0 zero_le_one le_rfl (by rw [onWay_one, ← h1, ← h2])).2
  · refine S.apart (X := X) ?_ (hI.1 _ (mem S.fg.foll) S.fg.foll).1
    have := (hI.1 _ (mem S.f0.foll) S.f0.foll).1
    rw [← S.p0, ← S.c0]; exact this

/-- **The follower `k₀` keeps its place then.** -/
theorem Strewn.keeps (S : Strewn col x b R g k₀ k₁ l a) (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (hT : Turn col x k₀ ρ z) : z = x k₀ := by
  rcases SevenSeenService.foll_look h hW hH S.f0.foll hT with h1 | home | ⟨b₁, l₁, hl₁, ho₁, X, k, -, -, -, h2, -⟩
  · exact h1
  · rcases look_read h ho S.f0.foll hT home with h1 | ⟨c, X, V, -⟩
    · exact h1
    · refine (S.apart (X := X) ?_ (V.others g S.n0.symm S.fg.foll).1).elim
      have := (V.others k₁ S.n01 S.f1.foll).1
      rw [← S.p1, ← S.c1]; exact this
  · obtain rfl := own_unique S.lead.1 hl₁.1 (h.onCol S.f0.foll) S.o0 ho₁
    refine (S.levels (X := X) ?_ (h2 g S.fg.foll S.og S.n0.symm)).elim
    rw [← S.p1, ← S.c1]; exact h2 k₁ S.f1.foll S.o1 S.n01

/-- **The follower `g` keeps its place then too**, in a look: with the leaders on their base columns the places are sound for no colour that `g` may have. -/
theorem Strewn.still {u : Fin n} (S : Strewn col x b R g k₀ k₁ l a) (h : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (lt : |(x k₁).1 - b| < |(x k₀).1 - b|) (fu : Inner n (x u).1) (nu : u ≠ g) (cu : col u = a)
    (hu : ∀ β, Base n β → β ≠ b → |(x u).1 - β| < |(x g).1 - β| ∧ |(x u).1 - β| < |(x k₀).1 - β|) (hT : Turn col x g ρ z) : z = x g := by
  rcases SevenSeenService.foll_look h hW hH S.fg.foll hT with h1 | home | ⟨b₁, l₁, hl₁, ho₁, X, k, k1, k2, h1, h2, h3, -⟩
  · exact h1
  swap
  · obtain rfl := own_unique S.lead.1 hl₁.1 (h.onCol S.fg.foll) S.og ho₁
    obtain rfl := h.lead_one S.lead hl₁
    refine absurd h1 (S.nosig h ?_ h3 k1 k2)
    rw [← S.p0, ← S.c0]
    exact h2 k₀ S.f0.foll S.o0 S.n0
  have low := S.low
  have hc0 := S.c0
  have hc1 := S.c1
  have near := abs_le.1 S.near
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x g).1, 0) → z = x g := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x g) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd S.fg hu'
  rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
  swap
  · exact stay ht
  exfalso
  obtain ⟨c, hc, F, hF, -, X, hX⟩ := hG
  obtain ⟨P, hP⟩ : ∃ P, P = Paint n F (insert (((x g).1, (0 : ℝ)), c) Q) := ⟨_, rfl⟩
  rw [← hP] at hX
  have mem : ∀ {f}, f ≠ g → Inner n (x f).1 → (lower (x g).2 x f, col f) ∈ P := fun {f} hf hi => by
    rw [hP]
    exact Finset.mem_image.2 ⟨(lower (x g).2 x f, col f), Finset.mem_insert_of_mem (hQ.mem hf), Prod.ext rfl (ite_eq_left hi)⟩
  have own : (((x g).1, (0 : ℝ)), c) ∈ P := by
    rw [hP]
    exact Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext rfl (ite_eq_left S.fg)⟩
  have hlg : l ≠ g := fun h' => S.fg b S.lead.1 (h' ▸ S.lead.2)
  have lmem : (lower (x g).2 x l, F (lower (x g).2 x l)) ∈ P := by
    rw [hP]
    exact Finset.mem_image.2 ⟨(lower (x g).2 x l, col l), Finset.mem_insert_of_mem (hQ.mem hlg), Prod.ext rfl (ite_eq_right fun hi => hi b S.lead.1 S.lead.2)⟩
  -- who is in the picture
  have who : ∀ q ∈ P, q.2 ∈ palette col ∧ ∃ i, q.1 = lower (x g).2 x i := by
    intro q hq
    rw [hP] at hq
    obtain ⟨q₀, h1, rfl⟩ := Finset.mem_image.1 hq
    have h2 : q₀.2 ∈ palette col ∧ ∃ i, q₀.1 = lower (x g).2 x i := by
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact ⟨hc, g, Prod.ext rfl (sub_self _).symm⟩
      · obtain ⟨i, -, rfl⟩ := (hQ q₀).1 h1
        exact ⟨mem_palette col i, i, rfl⟩
    refine ⟨?_, h2.2⟩
    show (if Inner n q₀.1.1 then q₀.2 else F q₀.1) ∈ _
    split_ifs
    · exact h2.1
    · exact hF _
  have k0R : (lower (x g).2 x k₀).2 = R - (x g).2 := by
    show (x k₀).2 - (x g).2 = _
    rw [S.p0]
  have lR : (lower (x g).2 x l).2 < R - (x g).2 := by
    show (x l).2 - (x g).2 < _
    linarith
  have ha : a ∈ palette col := hc0 ▸ mem_palette col k₀
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ha
  rcases hX with hX | hX
  · -- a service: its level is the height of `l`, below `R`
    have y0 : (lower (x g).2 x l).2 = X := by
      rcases hX.2.2 b S.lead.1 _ lmem S.lead.2 with h1 | ⟨q, hq, hf, ho', ⟨s, -, -, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h1
      · obtain ⟨q1, i, q2⟩ := who q hq
        have hf' : Foll n (x i).1 := by rw [q2] at hf; exact hf
        have ho'' : Own b (x i).1 := by rw [q2] at ho'; exact ho'
        have e1 : (x l).1 - b = s * ((sigOf n (palette col) b X q).1 - b) := e1
        have e2 : (lower (x g).2 x l).2 - X = s * ((sigOf n (palette col) b X q).2 - X) := e2
        have hs0 : s = 0 := by
          rw [home b l S.lead, sub_self] at e1
          rcases mul_eq_zero.1 e1.symm with h1 | h1
          · exact h1
          · refine absurd (sub_eq_zero.1 h1) ?_
            unfold sigOf
            rw [q2]
            exact SevenMixed.sig_off S.lead.1 (h.onCol hf') ho'' hf' (rk_pos q1) (rk_le _ _)
        rw [hs0, zero_mul] at e2
        linarith
    rcases hX.2.1 _ (mem S.n0 S.f0) S.f0.foll with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
    · have h1 : (lower (x g).2 x k₀).2 = X := h1
      linarith
    · have h1 : (lower (x g).2 x k₀).2 = X - ((rk (palette col) (col k₀) : ℝ) + 1 / 2) := h1
      rw [hc0] at h1
      linarith
    · have h1 : (lower (x g).2 x k₀).2 < X := h1
      linarith
  · -- a final phase: `k₀` calls nobody, so it is on its row; `g` can only call `l`, and `l` is too low
    have e0 : R - (x g).2 = row X (rk (palette col) a) := by
      by_contra hne
      have hne' : off (palette col) X (lower (x g).2 x k₀, col k₀) ≠ 0 := by
        unfold off
        rw [hc0]
        show (lower (x g).2 x k₀).2 - _ ≠ 0
        rw [k0R]; exact sub_ne_zero.2 hne
      obtain ⟨-, ⟨b₁, l₁, -, -, -, hb₁, hcl, -⟩, -⟩ := (hX.1 _ (mem S.n0 S.f0) S.f0.foll).2 hne'
      by_cases hbb : b₁ = b
      · subst hbb
        exact absurd (hcl _ (mem S.n1 S.f1) S.f1.foll (hc1.trans hc0.symm)) (not_le.2 lt)
      · exact absurd (hcl _ (mem nu fu) fu.foll (cu.trans hc0.symm)) (not_le.2 (hu b₁ hb₁ hbb).2)
    have g1 : |0 - row X (rk (palette col) c)| ≤ 1 / 4 := (hX.1 _ own S.fg.foll).1
    have g2 := abs_le.1 g1
    obtain rfl : c = a := by
      refine rk_close hc ha (abs_lt.2 ?_)
      unfold row at e0 g2
      constructor <;> linarith [g2.1, g2.2, near.1, near.2]
    have hne : off (palette col) X (((x g).1, (0 : ℝ)), c) ≠ 0 := by
      show 0 - row X (rk (palette col) c) ≠ 0
      rw [← e0]
      intro h1
      exact S.sep (by linarith)
    obtain ⟨-, ⟨b₁, l₁, hl₁, hw₁, hc₁, hb₁, hcl, -⟩, -⟩ := (hX.1 _ own S.fg.foll).2 hne
    by_cases hbb : b₁ = b
    swap
    · exact absurd (hcl _ (mem nu fu) fu.foll cu) (not_le.2 (hu b₁ hb₁ hbb).1)
    subst hbb
    obtain ⟨-, i, hi⟩ := who l₁ hl₁
    obtain rfl := h.lead_one S.lead ⟨hb₁, by rw [hi] at hw₁; exact hw₁⟩
    rw [← hi] at lR
    rcases hX.2 b₁ hb₁ l₁ hl₁ hw₁ with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -⟩ | ⟨h1, -⟩
    · have h1 : l₁.1.2 = row X (rk (palette col) l₁.2) := h1
      rw [hc₁] at h1
      linarith
    · rw [h1] at lR
      unfold row at e0
      linarith
    · rw [hc₁] at h1
      linarith
    · exact hne (sub_eq_zero.2 (h1 _ own S.fg.foll))

/-- **The abscissae of the signal points for a follower next to the base**: all are at least `cos (π / n) / 3` inside, and the one of the last rank exactly. -/
theorem sig_offs {κ k : ℕ} (hb : Base n b) (b0 : b ≠ 0) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (h1 : |v - b| = 1) (k1 : 1 ≤ k) (k2 : k ≤ κ) (X : ℝ) :
    offs b (sig n κ b X v k).1 ≤ -(Real.cos (Real.pi / n) / 3) ∧ (k = κ → offs b (sig n κ b X v k).1 = -(Real.cos (Real.pi / n) / 3)) := by
  obtain ⟨s₁, a, d, hs₁, ha, -, -, hsg, e1⟩ := sig_form hb hv ho hf k1 k2
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hv ho hf
  obtain rfl : i = 1 := by
    have : |b + s * (i : ℝ) - b| = i := by
      rw [add_sub_cancel_left, abs_mul, Nat.abs_cast]
      rcases hs with rfl | rfl <;> norm_num
    rw [this] at h1
    exact_mod_cast h1
  have e2 := sig_eval n κ b X k hi hs
  obtain ⟨p, q⟩ := theta_mem hi hin k1 k2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], q⟩
  have e3 : s₁ * a = s * (Real.cos (theta n κ 1 k) / 3) := by
    have := congrArg Prod.fst ((e1 X).symm.trans e2)
    simp only at this
    linarith
  have hss : s₁ = s := by
    rcases hs₁ with rfl | rfl <;> rcases hs with rfl | rfl <;> first
      | rfl
      | (exfalso; linarith)
  subst hss
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hth : theta n κ 1 k = (k : ℝ) / κ * (Real.pi / n) := by
    unfold theta; push_cast; field_simp; ring
  have eo : offs b (sig n κ b X (b + s₁ * ((1 : ℕ) : ℝ)) k).1 = -(Real.cos (theta n κ 1 k) / 3) := by
    rw [e2, SevenReturns.offs_end b0, hsg b0]
    simp only
    rcases hs₁ with rfl | rfl <;> ring
  rw [eo]
  have hpn : 0 < Real.pi / n := div_pos Real.pi_pos hn0
  have hkk : (k : ℝ) / κ ≤ 1 := (div_le_one hκ0).2 (by exact_mod_cast k2)
  refine ⟨?_, fun hk => ?_⟩
  · have : Real.cos (Real.pi / n) ≤ Real.cos (theta n κ 1 k) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi p.le ?_ ?_
      · exact div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))
      · rw [hth]; nlinarith
    linarith
  · subst hk
    rw [hth, div_self hκ0.ne', one_mul]

end left

/-- **The half of `g`**, columns only: `g` is next to its base `b` and closer than all others; `k₁` and `k₀` are two others of the half; `u` is in the other half. -/
structure Nest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g k₀ k₁ u : Fin w.1.n) : Prop where
  fg : ∀ t, Inner w.1.n (plc r α c t g).1
  f0 : ∀ t, Inner w.1.n (plc r α c t k₀).1
  f1 : ∀ t, Inner w.1.n (plc r α c t k₁).1
  fu : ∀ t, Inner w.1.n (plc r α c t u).1
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  nu : u ≠ g
  og : ∀ t, Own b (plc r α c t g).1
  o0 : ∀ t, Own b (plc r α c t k₀).1
  o1 : ∀ t, Own b (plc r α c t k₁).1
  lt : ∀ t, |(plc r α c t k₁).1 - b| < |(plc r α c t k₀).1 - b|
  one : ∀ t, |(plc r α c t g).1 - b| = 1
  close : ∀ t k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → |(plc r α c t g).1 - b| < |(plc r α c t k).1 - b|
  away : ∀ t β, Base w.1.n β → β ≠ b → |(plc r α c t u).1 - β| < |(plc r α c t g).1 - β| ∧ |(plc r α c t u).1 - β| < |(plc r α c t k₀).1 - β|

/-- For `n ≥ 8` there is such a half around a follower that is the closest one to a base. -/
theorem nest_ex (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) : ∃ k₀ k₁ u, Nest r α c b g k₀ k₁ u := by
  have D := K.O.duo
  have n8 := K.n8
  have hb := (D.lead 0).1
  have hb' := (D.lead' 0).1
  have back : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Inner w.1.n (x₀ f).1 := fun hf => Settle.same_inner D.n5 (D.cells 0) K.cells hf
  have hco : ∀ {f}, Inner w.1.n (x₀ f).1 → ∀ t, Inner w.1.n (plc r α c t f).1 ∧ (plc r α c t f).1 = (x₀ f).1 := fun hf t =>
    have h := Settle.same_inner D.n5 K.cells (D.cells t) hf
    ⟨h, (Settle.inner_at D.n5 (D.cells t) h).trans (Settle.inner_at D.n5 K.cells hf).symm⟩
  have on : ∀ {f}, Inner w.1.n (x₀ f).1 → OnCol w.1.n (x₀ f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 K.cells hf⟩
  have hg := back K.hg
  obtain ⟨k₁, k₀, n1, n0, i1, i0, o1, o0, lt⟩ := pair_ex (g := g) K.tm K.cells D.even (by omega) hb (.inr n8)
  obtain ⟨u, -, nu, -, iu, -, ou, -, -⟩ := pair_ex (g := g) K.tm K.cells D.even (by omega) hb' (.inr n8)
  have alien : ∀ {f}, Inner w.1.n (x₀ f).1 → Own b (x₀ f).1 → |(x₀ u).1 - b'| < |(x₀ f).1 - b'| := fun hf ho =>
    own_closer hb' (on iu) ou fun h => D.ne (own_unique hb hb' (on hf) ho h)
  have bases : ∀ {β}, Base w.1.n β → β = b ∨ β = b' := fun h => SevenLastMono.two_bases D h
  have ge : ∀ {f}, Inner w.1.n (x₀ f).1 → Own b (x₀ f).1 → 1 ≤ |(x₀ f).1 - b| := fun {f} hf ho => by
    obtain ⟨i, s, hi, -, hs, h1⟩ := col_offset hb (on hf) ho hf.foll
    rw [h1, add_sub_cancel_left, abs_mul, Nat.abs_cast]
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rcases hs with rfl | rfl <;> norm_num <;> exact_mod_cast hi
  have one : |(x₀ g).1 - b| = 1 := by
    refine le_antisymm ?_ (ge hg og)
    obtain ⟨f, f1, -, f3⟩ := SevenLastMono.half_at (i := 1) K.tm K.cells D.even hb le_rfl (by omega)
    obtain ⟨β, hβ, hC⟩ := C
    rcases bases hβ with rfl | rfl
    · by_cases hfg : f = g
      · rw [← hfg, f3]; norm_num
      · have := hC f hfg f1
        rw [f3] at this; exact_mod_cast this
    · exact absurd (hC u nu iu) (not_le.2 (alien hg og))
  refine ⟨k₀, k₁, u, fun t => (hco hg t).1, fun t => (hco i0 t).1, fun t => (hco i1 t).1, fun t => (hco iu t).1, n0, n1, nu, fun t => by rw [(hco hg t).2]; exact og,
    fun t => by rw [(hco i0 t).2]; exact o0, fun t => by rw [(hco i1 t).2]; exact o1, fun t => by rw [(hco i0 t).2, (hco i1 t).2]; exact lt,
    fun t => by rw [(hco hg t).2]; exact one, fun t k hk hi ho => ?_, fun t β hβ hne => ?_⟩
  · have hi' := back (D.inner 0 hi)
    rw [(hco hi' t).2] at ho ⊢
    rw [(hco hg t).2]
    refine lt_of_le_of_ne (one.le.trans (ge hi' ho)) fun h => hk ?_
    exact K.tm.foll_inj hi'.foll hg.foll (dist_one D.even hb (on hg) (on hi') h).symm
  · obtain rfl := (bases hβ).resolve_left hne
    rw [(hco hg t).2, (hco i0 t).2, (hco iu t).2]
    exact ⟨alien hg og, alien i0 o0⟩

/-- **After `g` has left the row**, while its leader is short of the signal points for `g`: `k₀` and `k₁` rest at `R`; `g` and its target are off `R` on one side, by at most `1/4`; the
leader `l` is below `R` with its target; and if `g` is below `R`, then `l` is at most `o` inside, with its target. -/
structure Adrift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l g k₀ k₁ : Fin w.1.n) (R o : ℝ) (t : ℕ) : Prop where
  r0 : (plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀
  r1 : (plc r α c t k₁).2 = R ∧ tgt r α c t k₁ = plc r α c t k₁
  gp : |(plc r α c t g).2 - R| ≤ 1 / 4
  gt : |(tgt r α c t g).2 - R| ≤ 1 / 4
  side : 0 < ((plc r α c t g).2 - R) * ((tgt r α c t g).2 - R)
  pp : (plc r α c t g).2 < R → -o ≤ offs b (plc r α c t l).1 ∧ -o ≤ offs b (tgt r α c t l).1
  low : (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R

variable {o : ℝ} {k₀ k₁ u : Fin w.1.n}

/-- Then the places are `Strewn`, nobody is called home, and no leader has a good view. -/
theorem Adrift.views (I : Adrift r α c b l g k₀ k₁ R o t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (ho : o < Real.cos (Real.pi / w.1.n) / 3) : Strewn w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧
      ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have D := K.O.duo
  have on : OnCol w.1.n (plc r α c t g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩
  have S : Strewn w.1.col (plc r α c t) b R g k₀ k₁ l a := by
    refine ⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_, K.one _ M.n0 (M.f0 0), K.one _ M.n1 (M.f1 0), K.ne.symm, I.r0.1, I.r1.1,
      fun h => ?_, I.gp, I.low.1, fun hlt k k1 k2 h => ?_⟩
    · have := M.lt t
      rw [h] at this; exact lt_irrefl _ this
    · have := I.side
      rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
    · have h1 := (sig_offs (D.lead t).1 D.b0 on (M.og t) (M.fg t).foll (M.one t) k1 k2 R).1
      rw [← h] at h1
      linarith [(I.pp hlt).1]
  refine ⟨S, fun ⟨H', hH'⟩ => ?_, fun β p hp => ?_⟩
  · have h1 := hH'.1 k₀ (M.f0 t)
    obtain ⟨⟨h2, -⟩, h3⟩ := hH'.2.1 b l (D.lead t)
    linarith [I.low.1, I.r0.1]
  · by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact SevenMixed.out_not_snd (D.lead t) z1 D.b0 p
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact SevenMixed.out_not_snd (D.lead' t) z2 D.b0' p
    exact S.blind (team_in D (not_lt.1 z1) (not_lt.1 z2)) hp

/-- **The state is kept by every event of an open run**, whatever the other half does. -/
theorem adrift_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (o0 : 0 ≤ o) (ho : o < Real.cos (Real.pi / w.1.n) / 3)
    (ht : t ≤ T) (I : Adrift r α c b l g k₀ k₁ R o t) : Adrift r α c b l g k₀ k₁ R o (t + 1) := by
  have O := K.O
  have D := O.duo
  obtain ⟨S, hH, hS⟩ := I.views K M ho
  have hW := O.no_wait ht
  have stay : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      (Team (plc r α c t) w.1.col e → tgt r α c (t + 1) i = plc r α c t i) → tgt r α c (t + 1) i = plc r α c t i := by
    intro i hi hT h
    by_cases z1 : 0 < offs b (plc r α c t l).1
    · exact SevenLastMono.out_stay O ht hi hT (D.lead t) z1
    by_cases z2 : 0 < offs b' (plc r α c t l').1
    · exact SevenLastMono.out_stay O ht hi hT (D.lead' t) z2
    exact h (team_in D (not_lt.1 z1) (not_lt.1 z2))
  have rest : ∀ {i}, tgt r α c t i = plc r α c t i → (Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) → tgt r α c (t + 1) i = plc r α c t i) →
      plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c (t + 1) i := by
    intro i h1 h2
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by rw [e1, h1, mix_self]
      exact ⟨e3, by rw [e2, h1, e3]⟩
    · exact ⟨by rw [e2], by rw [h2 hT, e2]⟩
  obtain ⟨a1, a2⟩ := rest I.r0.2 fun hT => stay (M.f0 t) hT fun h => S.keeps h D.even hW hH hT
  obtain ⟨a3, a4⟩ := rest I.r1.2 fun hT => stay (M.f1 t) hT fun h => S.swap.keeps h D.even hW hH hT
  have hg : |(plc r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧
      0 < ((plc r α c (t + 1) g).2 - R) * ((tgt r α c (t + 1) g).2 - R) := by
    have p := abs_le.1 I.gp
    have q := abs_le.1 I.gt
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      rw [e2, e3]
      refine ⟨abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩, I.gt, ?_⟩
      have s1 := I.side
      have s2 : 0 < ((tgt r α c t g).2 - R) * ((tgt r α c t g).2 - R) := by
        refine mul_self_pos.2 fun h => ?_
        rw [h, mul_zero] at s1; exact lt_irrefl _ s1
      have s3 : ((plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) - R) * ((tgt r α c t g).2 - R) =
          (1 - β) * (((plc r α c t g).2 - R) * ((tgt r α c t g).2 - R)) + β * (((tgt r α c t g).2 - R) * ((tgt r α c t g).2 - R)) := by ring
      rw [s3]
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · have := mul_pos (sub_pos.2 b1) s1
        have := mul_nonneg b0 s2.le
        linarith
    · have e3 := stay (M.fg t) hT fun h => S.still h hW hH (M.lt t) (M.fu t) M.nu (K.one _ M.nu (M.fu 0)) (M.away t) hT
      rw [e3, e2]
      exact ⟨I.gp, I.gp, mul_self_pos.2 (sub_ne_zero.2 S.sep)⟩
  have hb : (plc r α c (t + 1) g).2 < R → (plc r α c t g).2 < R := fun h => by
    rcases D.one t g with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      by_contra hne
      have h1 : 0 < (plc r α c t g).2 - R := sub_pos.2 (lt_of_le_of_ne (not_lt.1 hne) (Ne.symm S.sep))
      have h2 : 0 < (tgt r α c t g).2 - R := (mul_pos_iff_of_pos_left h1).1 I.side
      rw [e3] at h
      nlinarith [mul_nonneg (sub_nonneg.2 b1) h1.le, mul_nonneg b0 h2.le]
    · rwa [e2] at h
  have hp : ((plc r α c t g).2 < R → -o ≤ offs b (plc r α c (t + 1) l).1 ∧ -o ≤ offs b (tgt r α c (t + 1) l).1) ∧ (plc r α c (t + 1) l).2 < R ∧ (tgt r α c (t + 1) l).2 < R := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      have e4 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      rw [e2, e3, e4]
      refine ⟨fun h => ⟨by nlinarith [(I.pp h).1, (I.pp h).2], (I.pp h).2⟩, ?_, I.low.2⟩
      rcases b1.eq_or_lt with rfl | b1
      · linarith [I.low.2]
      · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 I.low.1), mul_nonneg b0 (sub_pos.2 I.low.2).le]
    · obtain ⟨h1, h2⟩ := D.symm.bad_mono hl ⟨hH, hS b l (D.lead t)⟩
      rw [e2]
      exact ⟨fun h => ⟨(I.pp h).1, (le_min (by linarith) (I.pp h).1).trans h1⟩, I.low.1, h2.trans_lt I.low.1⟩
  exact ⟨⟨by rw [a1]; exact I.r0.1, a2⟩, ⟨by rw [a3]; exact I.r1.1, a4⟩, hg.1, hg.2.1, hg.2.2, fun h => hp.1 (hb h), hp.2⟩

/-- **Such a state ends the start**: nobody has a good view any more. -/
theorem adrift_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (o0 : 0 ≤ o) (ho : o < Real.cos (Real.pi / w.1.n) / 3)
    (I : Adrift r α c b l g k₀ k₁ R o s) (hE : r.EpochsBetween (J + (N + 2) + 1) s T) : False := by
  have O := K.O
  have D := O.duo
  obtain ⟨u₁, E₁, hE⟩ := hE
  obtain ⟨v, E₂, E₃⟩ := epochs_add J hE
  have h1 : s ≤ u₁ := E₁.1
  have h2 := epochs_le E₂
  have h3 := epochs_le E₃
  have all : ∀ t, s ≤ t → t ≤ T → Adrift r α c b l g k₀ k₁ R o t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => I
    | succ t ht ih => exact fun h => adrift_next K M o0 ho (by omega) (ih (by omega))
  have home : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 => ((all t t1 t2).views K M ho).2.1
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨hB, hR⟩ := O.rels K.low
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN := K.hN
  have hJ := K.hJ
  have low := SevenCalledBack.Duo.bad_out D.symm (s := s) (T := T) (V := R) (g := k₀)
    (fun t t1 t2 _ => ⟨home t t1 t2.le, ((all t t1 t2.le).views K M ho).2.2 b l (D.lead t)⟩) (fun t ht => O.no_wait ht) (M.f0 s)
    (fun t t1 t2 => (all t t1 t2).r0.1) q1 q3 q2 E₂ h3 (by
      have := ((hR u₁ (by omega)).1 k₀ (M.f0 u₁)).1.1
      rw [(all u₁ h1 (by omega)).r0.1] at this
      linarith)
  refine O.symm.still hB (fun t ht => (hR t ht).symm) (M.f0 0) (s := v) (fun t t1 t2 => ?_) (fun t t1 t2 => home t (by omega) t2) (by linarith) E₃
  rw [(all t (by omega) t2).r0.1]
  exact low t t1 t2

/-- **`g` has just left the row** during the service of its leader `l`: `l` is on the ray of `g`, place and target, not on the way back; the others of the half rest at `R`; `g` and its
old target are off `R` on one side, by at most `1/4`. -/
structure OffRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  ray : ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1 ∧ plc r α c t l = onWay b R (signalFor w.1.col (plc r α c t) b R g) s ∧
    tgt r α c t l = onWay b R (signalFor w.1.col (plc r α c t) b R g) s'
  half : ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k
  gp : |(plc r α c t g).2 - R| ≤ 1 / 4
  gt : |(tgt r α c t g).2 - R| ≤ 1 / 4
  side : 0 < ((plc r α c t g).2 - R) * ((tgt r α c t g).2 - R)

/-- **From `Begins` the follower `g` leaves the row within one epoch, and until then the service is in order.**  If `g` looks before it moves, its old target is gone and the state is
clean. -/
theorem left_of_begins (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (B : Begins r α c g R s) {v : ℕ} (E : r.Epoch s v) (hv : v ≤ T) :
    ∃ τ, s < τ ∧ τ ≤ v ∧ OffRow r α c b l g R τ := by
  have O := K.O
  have D := O.duo
  by_contra hno
  push Not at hno
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  -- a look of `g` in this service: no old target is left, and the state is clean
  have done : ∀ t, t ≤ T → (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) →
      r.Looks t g → False := by
    rintro t ht ⟨h1, h2⟩ hl
    rw [← (D.look hl).1, Function.update_eq_self] at h2
    exact O.3 t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => h1.lead_near hp, R, h2⟩))
  -- the service without the target of `g`
  let P : ℕ → Prop := fun t => (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
    ((plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4) ∧ ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R
  have half : ∀ {t}, P t → ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → tgt r α c t k = plc r α c t k := by
    rintro t ⟨⟨h1, h2⟩, ⟨h3, -⟩, -⟩ k hk hi ho
    have := (ray_of_order h1 h2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of h1 hf) ho).2 k hk hi.foll ho
    rwa [Function.update_of_ne hk] at this
  have all : ∀ t, s ≤ t → t ≤ v → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h1, ⟨h2, h3, -⟩, h4, -⟩ := B
      have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
        rw [(h4 b l (D.lead s)).1, (h4 b' l' (D.lead' s)).1]
        exact ⟨offs_base D.b0, offs_base D.b0'⟩
      have tm := team_in D z.1.le z.2.le
      have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
        funext i
        by_cases hi : i = g
        · rw [hi, Function.update_self]
        rw [Function.update_of_ne hi]
        rcases tm.foll_or i with hf | ⟨β, hf⟩
        · exact (h1 i hi (inner_of tm hf)).2
        · exact (h4 β i hf).2
      refine ⟨⟨tm, ?_⟩, ⟨h2, h3⟩, fun k hk hi _ => (h1 k hk hi).1⟩
      rw [hy]
      have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
        ⟨k₀, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
      refine ⟨.inl ⟨⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl ?_⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
      · by_cases hfg : f = g
        · rw [hfg]; exact h2
        · exact (h1 f hfg (inner_of tm hf)).1
      · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
        exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (h4 β p hp).1, by rw [onWay_zero]; exact (h4 β p hp).1,
          fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
      · rw [(h4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
      · rw [(h4 β p hp).1]; unfold row
        have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        show R - _ ≤ R
        linarith
    | succ t ht ih =>
      intro htv
      have Pt := ih (by omega)
      have hh := half Pt
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := Pt
      by_cases hL : ∃ i, r.Looks t i
      · obtain ⟨i, hi⟩ := hL
        obtain ⟨q1, q2, q3⟩ := D.look hi
        by_cases hig : i = g
        · rw [hig] at hi
          exact (done t (by omega) ⟨h1, h2⟩ hi).elim
        have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
          rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
          · exact h
          · exact absurd (SevenNoSink.looks_same hj' hi) hj
        have hk := order_look h1 h2 q3 (by rw [Function.update_of_ne hig]; exact q1)
        have ey : Function.update (tgt r α c (t + 1)) g (plc r α c t g) = Function.update (Function.update (tgt r α c t) g (plc r α c t g)) i (tgt r α c (t + 1) i) := by
          funext j
          by_cases hj : j = g
          · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
          rw [Function.update_of_ne hj]
          by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
        refine ⟨⟨by rw [q2]; exact h1, ?_⟩, ⟨by rw [q2]; exact h3, by rw [oth g (Ne.symm hig)]; exact h4⟩, by rw [q2]; exact h5⟩
        rw [q2, ey]
        exact hk
      have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
        fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
      choose β b0 b1 e1 e2 using mv
      have kk : ∀ k, k ≠ g → Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 →
          (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
        intro k hk hi ho
        have hi' := D.inner t hi
        rw [D.column (t + 1) hi'] at ho
        have h6 := hh k hk hi' ho
        have h7 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, h6, mix_self]
        exact ⟨by rw [h7]; exact h5 k hk hi' ho, by rw [e2, h6, h7]⟩
      by_cases gR : (plc r α c (t + 1) g).2 = R
      · have eg : plc r α c (t + 1) g = plc r α c t g := Prod.ext (D.column (t + 1) (M.fg t)) (gR.trans h3.symm)
        have hk := Service.inOrder_stop h1 h2 (s := fun i => if i = g then 0 else β i) (fun i => by
          by_cases hi : i = g
          · simp [hi]
          · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
        have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) ((fun i => if i = g then (0 : ℝ) else β i) j)) =
            plc r α c (t + 1) := by
          funext j
          by_cases hj : j = g
          · rw [hj, Function.update_self, mix_self, eg]
          · simp only [ite_eq_right hj]; rw [Function.update_of_ne hj, e1]
        have ey : Function.update (tgt r α c (t + 1)) g (plc r α c (t + 1) g) = Function.update (tgt r α c t) g (plc r α c t g) := by rw [eg, funext e2]
        rw [ex] at hk
        exact ⟨⟨hk.1, by rw [ey]; exact hk.2⟩, ⟨gR, by rw [e2]; exact h4⟩, fun k h6 h7 h8 => (kk k h6 h7 h8).1⟩
      · exfalso
        obtain ⟨s₁, s₂, z0, z1, z2, f1, f2⟩ := (ray_of_order h1 h2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of h1 hf) ho).1
        rw [Function.update_of_ne lg] at f2
        have sg : signalFor w.1.col (plc r α c (t + 1)) b R g = signalFor w.1.col (plc r α c t) b R g := by
          unfold signalFor; rw [D.column (t + 1) (M.fg t)]
        have eh : (plc r α c (t + 1) g).2 - R = β g * ((tgt r α c t g).2 - R) := by
          rw [e1]
          show (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) - R = _
          rw [h3]; ring
        have hne : β g * ((tgt r α c t g).2 - R) ≠ 0 := by rw [← eh]; exact sub_ne_zero.2 gR
        obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hne
        refine hno (t + 1) (by omega) htv ⟨⟨s₁ + β l * (s₂ - s₁), s₂, ?_, ?_, z2, by rw [e1, f1, f2, sg, mix_onWay], by rw [e2, f2, sg]⟩, kk, ?_, by rw [e2]; exact h4, ?_⟩
        · have := mul_nonneg (b0 l) (sub_nonneg.2 z1); linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 (b1 l)) (sub_nonneg.2 z1)]
        · rw [eh, abs_mul, abs_of_nonneg (b0 g)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (b1 g)).trans h4
        · rw [e2, eh, mul_assoc]
          exact mul_pos (lt_of_le_of_ne (b0 g) (Ne.symm n1)) (mul_self_pos.2 n2)
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E g
  exact done q (by omega) (all q q1 q2.le).1 q3

/-- **The leader on the ray is lost** when it has left its base and `g` is above the row; and also when `g` is below the row, if the colour `a` of the row is before the colour of `g` and
the leader is not sent to the signal point of `g`.  Then `g` keeps a place off the row, no signal and no final phase fits the places, and the start is over in time. -/
theorem left_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (L : OffRow r α c b l g R t) (p0 : plc r α c t l ≠ (b, R))
    (hc : R < (plc r α c t g).2 ∨ (a < w.1.col g ∧ tgt r α c t l ≠ signalFor w.1.col (plc r α c t) b R g)) (hE : r.EpochsBetween (J + (N + 2) + 1) t T) : False := by
  have D := K.O.duo
  have n8 := K.n8
  obtain ⟨s, s', s0, ss, s1, f1, f2⟩ := L.ray
  have hs0 : 0 < s := lt_of_le_of_ne s0 fun h => p0 (by rw [f1, ← h, onWay_zero])
  have on : OnCol w.1.n (plc r α c t g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩
  have k1 := rk_pos (mem_palette w.1.col g)
  have k2 := rk_le (palette w.1.col) (w.1.col g)
  obtain ⟨s₂, a₂, d, -, -, hd, -, -, e1⟩ := sig_form (D.lead t).1 on (M.og t) (M.fg t).foll k1 k2
  have hS2 : (signalFor w.1.col (plc r α c t) b R g).2 = R - d := congrArg Prod.snd (e1 R)
  have hC : 0 < Real.cos (Real.pi / w.1.n) := by
    have hn : (8 : ℝ) ≤ w.1.n := by exact_mod_cast n8
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := div_pos Real.pi_pos (by linarith : (0 : ℝ) < w.1.n); linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have low : ∀ q : ℝ, 0 < q → (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).2 < R := fun q hq => by
    show R + q * ((signalFor w.1.col (plc r α c t) b R g).2 - R) < R
    rw [hS2]; nlinarith [mul_pos hq hd]
  have l1 : (plc r α c t l).2 < R := by rw [f1]; exact low s hs0
  have l2 : (tgt r α c t l).2 < R := by rw [f2]; exact low s' (hs0.trans_le ss)
  rcases hc with hc | ⟨hc, p1⟩
  · exact adrift_ends K M (o := 0) le_rfl (by positivity)
      ⟨L.half k₀ M.n0 (M.f0 t) (M.o0 t), L.half k₁ M.n1 (M.f1 t) (M.o1 t), L.gp, L.gt, L.side, fun h => absurd h (not_lt.2 hc.le), ⟨l1, l2⟩⟩ hE
  have hs1 : s' < 1 := lt_of_le_of_ne s1 fun h => p1 (by rw [f2, h, onWay_one])
  have le : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≤ w.1.col g := fun f hf => by
    by_cases hfg : f = g
    · rw [hfg]
    · rw [K.one f hfg hf]; exact hc.le
  have hk : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := by
    unfold rk
    congr 1
    refine Finset.filter_true_of_mem fun c' hc' => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
    by_cases hi : Inner w.1.n (plc r α c 0 i).1
    · exact le i hi
    unfold Inner at hi
    push Not at hi
    obtain ⟨β, h3, h4⟩ := hi
    obtain ⟨f, h5, h6⟩ := K.hP i (by rcases D.third ⟨h3, h4⟩ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
    rw [← h6]; exact le f h5
  have hS1 : offs b (signalFor w.1.col (plc r α c t) b R g).1 = -(Real.cos (Real.pi / w.1.n) / 3) :=
    (sig_offs (D.lead t).1 D.b0 on (M.og t) (M.fg t).foll (M.one t) k1 k2 R).2 hk
  have way : ∀ q : ℝ, offs b (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).1 = -(q * (Real.cos (Real.pi / w.1.n) / 3)) := fun q => by
    have : offs b (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).1 = q * offs b (signalFor w.1.col (plc r α c t) b R g).1 := by
      rw [SevenReturns.offs_end D.b0, SevenReturns.offs_end D.b0]
      show Real.sign b * (b + q * (_ - b) - b) = _
      ring
    rw [this, hS1]; ring
  refine adrift_ends K M (o := s' * (Real.cos (Real.pi / w.1.n) / 3)) (by have := s0.trans ss; positivity) (by nlinarith)
    ⟨L.half k₀ M.n0 (M.f0 t) (M.o0 t), L.half k₁ M.n1 (M.f1 t) (M.o1 t), L.gp, L.gt, L.side, fun _ => ⟨?_, ?_⟩, l1, l2⟩ hE
  · rw [f1, way]; nlinarith
  · rw [f2, way]

/-- **From `Begins`, for the half of `g`**: in time `g` leaves the row, and then the leader `l` of the half is still on its base, or `g` is below the row and either `l` is sent to the
signal point of `g` or the colour of `g` is before the colour `a` of the row. -/
theorem left_of_half (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s < τ ∧ τ ≤ T ∧ Own b (plc r α c τ g).1 ∧ OffRow r α c b l g R τ ∧
      (plc r α c τ l = (b, R) ∨ (plc r α c τ g).2 < R ∧ (tgt r α c τ l = signalFor w.1.col (plc r α c τ) b R g ∨ w.1.col g < a)) := by
  obtain ⟨k₀, k₁, u, M⟩ := nest_ex K og C
  obtain ⟨v, E₁, E₂⟩ := epochs_fewer (a' := J + (N + 2) + 1 + 1) hE (by unfold sunkEpochs; omega)
  have hv := epochs_le E₂
  obtain ⟨τ, h1, h2, L⟩ := left_of_begins K M B E₁ hv
  refine ⟨τ, h1, h2.trans hv, M.og τ, L, ?_⟩
  by_contra hno
  rw [not_or] at hno
  refine left_ends K M L hno.1 ?_ (epochs_earlier h2 E₂)
  have sep : (plc r α c τ g).2 ≠ R := fun h => by
    have := L.side
    rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  rcases lt_or_gt_of_ne sep with h | h
  · exact .inr ⟨lt_of_le_of_ne (not_lt.1 fun q => hno.2 ⟨h, .inr q⟩) K.ne, fun q => hno.2 ⟨h, .inl q⟩⟩
  · exact .inl h

/-- **A last step at rest for `n ≥ 8`, after the service has begun.**  The start is over in time, or at some time the follower `g` has left the row with its old target during the service
of the leader `p` of its half (`OffRow`), and one of these holds: the place of `p` is still `(β, R)`; or `g` is below the row, and the target of `p` is the signal point of `g` or the
colour of `g` is before the colour `a` of all other followers. -/
theorem over_or_left_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a β p R τ, t < τ ∧ τ ≤ T ∧ a ≠ w.1.col g ∧ (∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a) ∧
      Leads (plc r α c τ) β p ∧ Own β (plc r α c τ g).1 ∧ OffRow r α c β p g R τ ∧
      (plc r α c τ p = (β, R) ∨ (plc r α c τ g).2 < R ∧ (tgt r α c τ p = signalFor w.1.col (plc r α c τ) β R g ∨ w.1.col g < a)) := by
  rcases over_or_begins_of_restStep D n8 hF hH hN hJ h0 hb h hE with h | ⟨g, a, R, s, K, C, h1, -, B, E⟩
  · exact .inl h
  have hg := (D.inner t K.hg).foll
  have one : ∀ τ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a := fun τ i hi hi' => K.one i hi (D.inner 0 hi')
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    have hh : b' = -b := by
      rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
        | exact absurd (h2.trans h1.symm) D.ne
        | exact absurd (h1.trans h2.symm) D.ne
        | linarith
    unfold Own
    rw [hh]
    rcases le_total 0 ((plc r α c t g).1 * b) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rcases ho with ho | ho
  · obtain ⟨τ, h3, h4, h5, h6, h7⟩ := left_of_half K ho C B E
    exact .inr ⟨g, a, _, l, R, τ, h1.trans_lt h3, h4, K.ne, one τ, D.lead τ, h5, h6, h7⟩
  · obtain ⟨τ, h3, h4, h5, h6, h7⟩ := left_of_half K.symm ho C B E
    exact .inr ⟨g, a, _, l', R, τ, h1.trans_lt h3, h4, K.ne, one τ, D.lead' τ, h5, h6, h7⟩

end SevenLastHeld
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
