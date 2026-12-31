module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeFar

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, joined: over in time, or a defined state

Hub task 7810, after 7784 and 7806 (`SevenLastHomeStrip.lean`) and 7801 (`SevenLastHomeFar.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: items (1), (2) and (3) of the task are answered, but
the state `HomeLeft` of item (2) is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them is off its base column.  `X` is the height that the robot reads which looks at `t`
(`Reads`).  A follower is *free* (`Free`) if it is the closest one of the colour of no leader.

## Results

1. **Item (1)** (`strip_of_first`, `over_of_first`): the target of `l'` on its base column or strictly inside.  The start is over in time by `SevenLastHomeStrip.over_of_strip`.
   * *Derived from the run*, fields of `Strip`: `gg`, `free` and `small` (two free followers on their rows, not all targets exactly `1/4` below); `near` for places, and for targets from above; `roof` (`M` is the lowest row); `way`, from the two
     heights of `l'` below; the height of the target of `l'` if it is strictly inside (`down_of_aim`: it is lower than `l'`); `aim`, if `l` is below `X - 1/4` (`high_of_aim`).
   * *Not derived, so asked*: no foreign colour is read (`own`); no far old targets (`far`: none more than `1/4` below its row, and at most `n - 7` exactly `1/4` below); `hue`; `mix`; `floor` with `l'` not above `F` (`low`); its target under `F`
     if it is on the base column (`low'`); `aim` if `l` is at `X - 1/4` or higher.
2. **Item (2)** (`over_or_homeLeft`), any colours, even `n ≥ 8`: over in time, or `HomeLeft` at `t` for one of the two leaders.  The four reasons in `Blocked` are: a foreign colour is read; far old targets; the half of `l` has one colour; **no
   follower has the colour of `l`** (its own task, 7809).  Beside them these states are left:
   * the target of `l` strictly inside, with `l` at `X - 1/4` or higher (`HighAim`);
   * the target of `l'` outside (`OutLeft`): `l'` between `X - 5/6` and `X - 3/4`, and not lower than `X - 7/12 - ε`, with `ε` the less deep of the old targets of any two free followers on their rows;
   * the target of `l'` strictly inside (`InLeft`): `l'` at `X - 1/4` or higher with exactly one follower of its half above its row under the height of `l'`; or the whole half of `l'` rests at the height of `l'` and has one colour, **not** that of `l'`.
     With the colour of `l'` the strip ends the start: `half_not_above` shows that `l'` is then not above its row.
3. **Item (3)** (`strip_run`, `strip_ends`), every even `n ≥ 8`, every `δ > 0`: an admitted run from a rest whose first last step is in case B and satisfies `Strip`; `over_of_strip` ends it.  The left leader looks from strictly inside and goes out;
   while it is inside no view is sound (`dive_blind`), so the right leader, at home on the lowest row, looks and gets a target `6` below it.  Then the left leader passes its base column and calls the closest follower of its colour.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a
robot) and `hN`, and *Bounds'* also `hF : IsFrame` and `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on
their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Asked* is `own`, `far`, `hue`, `mix`, `floor`, `low`, `low'`, `aim` of item (1).  *Long* is `hE`: `homeEpochs J N size` epochs from `t` to `T`; *Short* is
`SevenLooseReturn.outEpochs N` epochs.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLeft`** (item 2) | Duo, `8 ≤ n`, Bounds', Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeLeft` |
| **`over_of_first`** (item 1) | Duo, `8 ≤ n`, Bounds', Rooted, Home, Long, `strip` (the target of `l'` not outside), Read, Asked | PROVED, over time |
| **`strip_of_first`** (item 1) | Open, `8 ≤ n`, Bounds, Rooted, Home, Short, `strip`, Read, Asked | PROVED: `Strip` at `t` |
| **`strip_run`**, **`strip_ends`** (item 3) | `8 ≤ n`, `¬ Odd n`, `0 < δ`; colours `alt`, start `dive0` | PROVED: a run is given; no bound on the time is stated in `strip_ends` |
| `over_or_out` | Duo, `8 ≤ n`, Bounds', Rooted, Home, Long, Read, `out` (the target of `l'` outside) | PROVED: over in time, or `OutLeft` |
| `over_or_in` | the same with `inw` (the target of `l'` strictly inside), `aim` (the one of `l` not outside) | PROVED: over in time, or `InLeft` |
| `half_or_high` | Open, `8 ≤ n`, Bounds, Rooted, Home, Short, `inw`, `near` (places within `1/4` of the rows under `X`) | PROVED, one state |
| `high_of_aim` | the same for `l`, and `mix` | PROVED, one state |
| `half_not_above` | Duo, `8 ≤ n`, Home, Read, `one` (one colour in the half of `l'`), `up` (all of it above the rows): impossible | PROVED, one state |
| `at_step` | Open, `6 ≤ n`, Bounds, Rooted, `N + 3` epochs from `t` to `T` | PROVED, one state |
| `down_of_aim` | Duo, `6 ≤ n`, `h0` (`l'` rests at `s ≤ t`), `L` (`Loose` from `s` to `t`), `hx` (`l'` at home), `hz` (its target strictly inside) | PROVED, one state |
| `near_all` | Duo, Home, Read, `own`, `far`, `sink` (no target of a follower above its place) | PROVED, one state |
| `many_on`, `two_on` | Duo, Home, Read; for `two_on` also `far` | PROVED, one state |
| `one_hue` | two followers within `1/4` of their rows at one height | PROVED |
| `look_dive` | a leader in a bad view, not outside, at most `3/4` above the lowest follower; see the statement | PROVED, one look |
| `open_of` | places and targets at `t`; no leader outside; a mixture that is not sound; see the statement | PROVED, one state |
| `dive_blind`, `dive_near`, `dive_looks`, `dive_call`, `dive0_cells`, `dive_wide`, `dive_ends` | `8 ≤ n`, `¬ Odd n`; the places `dive0`, `dive1` | PROVED |
| `OnRow`, `Foreign`, `FarAims`, `Blocked`, `HighAim`, `OutLeft`, `InLeft`, `HomeLeft`, `homeEpochs`, `dive0`, `dive1`, `diveL`, `diveT`, `callL`, `Dive` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **What follows `HomeLeft`**, in each of its cases, and which of them occur at a first last step.  The cases are not shown to be disjoint, and `Blocked` is kept as a reason also where another criterion may end the start.
* **The strip where no follower has the colour of `l`**: task 7809.
* If the targets of both leaders are outside, `HomeLeft` is stated for `l'` only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), but for `over_of_first`, which does not ask for case B.
* **`n = 6`**, odd teams, case A2.1.
* In `strip_run` the start is also in reach of `SevenLastHomeFar.over_of_out`, as the target of the left leader is outside and this leader is at the height `X`; the run shows that `Strip` is reached, not that it is needed there.  No run with
  `d > 0` in `Strip` is given.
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

namespace SevenLastHomeJoin

section time

open SevenSpan (plc tgt)
open SevenMixed (Turn Snd Duo)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half sigD)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base ne_zero)
open SevenReturns (offs_mix offs_end offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeWide (Mixed Floor Gone height same)
open SevenLastHomeStrip (Free Reads Strip Under stripEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i : Fin w.1.n} {s t T N J : ℕ} {H X F : ℝ}

/-! ## 1. What the run gives at the first last step -/

/-- The follower `j` is free and exactly on its row under `X`. -/
def OnRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop :=
  Free (plc r α c t) w.1.col b b' l l' j ∧ gap w.1.col (plc r α c t) X j = 0

/-- A follower looks and takes a foreign colour for its own; it is more than `1/2` from its row under `X`. -/
def Foreign (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ 1 / 2 < |gap w.1.col (plc r α c t) X i|

/-- Far old targets: some follower has its target more than `1/4` below its row under `X`, or at least `n - 6` followers have it exactly `1/4` below. -/
def FarAims (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  (∃ i, Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i < -(1 / 4)) ∨
    w.1.n ≤ (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i = -(1 / 4)).card + 6

/-- With both leaders home at least `n - 5` followers are free and on their rows. -/
theorem many_on (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) :
    w.1.n ≤ (Finset.univ.filter (OnRow r α c b b' l l' X t)).card + 5 := by
  obtain ⟨E, hc, hr⟩ := SevenLastHomeStrip.rows_of_reads D home home' R
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have c0 : (Finset.univ : Finset (Fin w.1.n)) ⊆ (Finset.univ.filter (OnRow r α c b b' l l' X t)) ∪ E ∪ {l, l'} := fun j _ => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases tm.foll_or j with h | ⟨β, hp⟩
    · by_cases hj : j ∈ E
      · exact .inl (.inr hj)
      · exact .inl (.inl (hr j hj (inner_of tm h)).symm)
    · rcases D.third hp with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have c1 := Finset.card_le_card c0
  have c2 := Finset.card_union_le ((Finset.univ.filter (OnRow r α c b b' l l' X t)) ∪ E) {l, l'}
  have c3 := Finset.card_union_le (Finset.univ.filter (OnRow r α c b b' l l' X t)) E
  have c4 := Finset.card_le_two (a := l) (b := l')
  rw [Finset.card_univ, Fintype.card_fin] at c1
  omega

/-- Without far targets two of them have targets less than `1/4` below their rows. -/
theorem two_on (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (far : ¬ FarAims r α c X t) :
    ∃ g g', g ≠ g' ∧ (OnRow r α c b b' l l' X t g ∧ OnRow r α c b b' l l' X t g') ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X g' ∧ gap w.1.col (tgt r α c t) X g' ≤ gap w.1.col (tgt r α c t) X g := by
  have h0 := many_on D home home' R
  obtain ⟨f1, f2⟩ := not_or.1 far
  have f1 : ∀ i, Inner w.1.n (plc r α c t i).1 → -(1 / 4) ≤ gap w.1.col (tgt r α c t) X i := fun i hi => not_lt.1 fun h => f1 ⟨i, hi, h⟩
  have h1 := Finset.le_card_sdiff (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i = -(1 / 4)) (Finset.univ.filter (OnRow r α c b b' l l' X t))
  obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < ((Finset.univ.filter (OnRow r α c b b' l l' X t)) \
    (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i = -(1 / 4))).card)
  have key : ∀ {i}, i ∈ (Finset.univ.filter (OnRow r α c b b' l l' X t)) \ (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i = -(1 / 4)) →
      OnRow r α c b b' l l' X t i ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X i := fun {i} hi => by
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hi
    have a1 := (Finset.mem_filter.1 a1).2
    exact ⟨a1, lt_of_le_of_ne (f1 i a1.1.1) fun h => a2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1.1.1, h.symm⟩)⟩
  rcases le_total (gap w.1.col (tgt r α c t) X g') (gap w.1.col (tgt r α c t) X g) with h | h
  · exact ⟨g, g', gg, ⟨(key hg).1, (key hg').1⟩, (key hg').2, h⟩
  · exact ⟨g', g, gg.symm, ⟨(key hg').1, (key hg).1⟩, (key hg).2, h⟩

/-- **A leader at home with its target strictly inside goes down**, if it rested at some `s ≤ t` and `Loose` held from `s` to `t`. -/
theorem down_of_aim (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (st : s ≤ t) (h0 : tgt r α c s l' = plc r α c s l') (L : ∀ v, s ≤ v → v ≤ t → SevenLooseReturn.Loose r α c b b' l l' v)
    (hx : (plc r α c t l').1 = b') (hz : offs b' (tgt r α c t l').1 < 0) : (tgt r α c t l').2 < (plc r α c t l').2 := by
  have zt : offs b' (plc r α c t l').1 = 0 := by rw [hx]; exact offs_base D.b0'
  rcases SevenLastOutsideOld.leg_or_rest D h0 t st with h | ⟨u, su, ut, hl, e1, way⟩
  · rw [h, zt] at hz; exact absurd hz (lt_irrefl _)
  rw [e1] at hz ⊢
  obtain ⟨γ, g0, g1, ep⟩ := way t ut.le le_rfl
  have eo : offs b' (plc r α c u l').1 + γ * (offs b' (tgt r α c (u + 1) l').1 - offs b' (plc r α c u l').1) = 0 := by
    rw [← offs_mix D.b0', ← zt, ep]; rfl
  have hS : Snd w.1.col (plc r α c u) l' := by
    by_contra hS
    have h1 := (D.bad_mono hl ⟨(L u su ut.le).no_home D, hS⟩).1
    rcases min_le_iff.1 h1 with h1 | h1
    · linarith
    · nlinarith
  have hin := SevenLooseHalt.inside_of D hS
  have hp := hin b' l' (D.lead' u)
  have hg : γ = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos g0 hz.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 g1) hp
    exact (mul_eq_zero.1 (le_antisymm h1 (by linarith))).resolve_right hz.ne
  have e2 : plc r α c t l' = plc r α c u l' := by rw [ep, hg]; exact SevenRowGroups.part_zero
  rw [e2]
  have hx' : (plc r α c u l').1 = b' := e2 ▸ hx
  have tm := SevenLoosePending.team_le D hin
  have zb : (tgt r α c (u + 1) l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at hz; exact lt_irrefl _ hz
  obtain ⟨q, hq, σ, s0, s1, ⟨a1, a2⟩, -⟩ := SevenLooseInner.out_of tm (D.cells u) n6 D.even (D.lead' u) D.b0' D.step_pos (D.look hl).2.2 hS hin hx' (fun h => zb (by rw [h]; exact hx')) zb
  have d0 := (SevenLooseCut.sig_num tm D.even (D.lead' u).1 D.b0' hq).1.2.1
  have s2 : 0 < σ := lt_of_le_of_ne s0 fun h => by rw [← h, zero_mul] at a1; linarith
  rw [a2]
  linarith [mul_pos s2 d0]

/-- What is derived at the first last step after a rest: targets of followers are not above their places; and a leader at home with its target strictly inside has it lower, and no follower is above this leader. -/
theorem at_step (O : Opn r α c e b b' l l' T) (n6 : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    (∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) ∧
      ((plc r α c t l').1 = b' → offs b' (tgt r α c t l').1 < 0 → (tgt r α c t l').2 < (plc r α c t l').2 ∧ ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ (plc r α c t l').2) := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have L := SevenLooseReturn.loose_on (N := N) O hB hR (by linarith) hE h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  exact ⟨(L t h1 le_rfl).sink, fun h5 h6 => ⟨down_of_aim D n6 h1 (congrFun h3 _) L h5 h6, fun j hj => SevenLastHomeWide.top_of_aim D n6 h1 (congrFun h3 _) L h5 h6 hj⟩⟩

/-- **A leader at home with its target strictly inside**: all followers of its half rest at its height, or it is at `X - 1/4` or higher and exactly one follower of its half is above its row under the height of the leader. -/
theorem half_or_high (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) :
    (∀ g ∈ halfOf (plc r α c t) b', (plc r α c t g).2 = (plc r α c t l').2 ∧ (tgt r α c t g).2 = (plc r α c t l').2) ∨
      (X - 1 / 4 ≤ (plc r α c t l').2 ∧ ∃ j ∈ halfOf (plc r α c t) b', 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧ ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  rcases SevenLastHomeInside.home_inwards O n8 hH hN K st first hE home' inw (fun g hg => near g (inner_of tm (mem_half.1 hg).1)) with h | ⟨j, hj, h1, h2⟩
  · exact .inl h
  · refine .inr ⟨?_, j, hj, h1, h2⟩
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    obtain ⟨f, hf, fj⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b').card) j
    have h4 := h2 f hf fj
    have h5 := (abs_le.1 (near f (inner_of tm (mem_half.1 hf).1))).1
    unfold gap rowOf row at h4 h5
    linarith

/-- Followers near their rows at one height have one colour. -/
theorem one_hue {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {f f' : Fin n} (h : |gap col x X f| ≤ 1 / 4) (h' : |gap col x X f'| ≤ 1 / 4) (hh : (x f).2 = (x f').2) : col f = col f' := by
  have a1 := height col x X f
  have a2 := height col x X f'
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  exact SevenLastFalls.rk_close (mem_palette col f) (mem_palette col f') (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **A strictly inside target of `l` needs a high `l`**, if the half of `l` has two colours. -/
theorem high_of_aim (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (mix : Mixed (plc r α c t) w.1.col b) (inw : offs b (tgt r α c t l).1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) : X - 1 / 4 ≤ (plc r α c t l).2 := by
  rcases half_or_high O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE home' home inw near with h | h
  · obtain ⟨u, u', hu, hu', hc⟩ := mix
    exact absurd (one_hue (near u hu.1) (near u' hu'.1) ((h u (mem_half.2 ⟨hu.1.foll, hu.2⟩)).1.trans (h u' (mem_half.2 ⟨hu'.1.foll, hu'.2⟩)).1.symm)) hc
  · exact h.1

/-- **A whole half of one colour at one height is not above its row** under the reading: each follower above its row would be the closest one to the leader of the other half. -/
theorem half_not_above (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X)
    (one : ∀ f ∈ halfOf (plc r α c t) b', ∀ f' ∈ halfOf (plc r α c t) b', w.1.col f = w.1.col f') (up : ∀ f ∈ halfOf (plc r α c t) b', 0 < gap w.1.col (plc r α c t) X f) : False := by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have base : ∀ {β p f}, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) b' → ¬ Own β (plc r α c t f).1 → β = b := fun {β p f} hp hf ho => by
    rcases D.third hp with ⟨h, -⟩ | ⟨rfl, -⟩
    exacts [h, absurd (mem_half.1 hf).2 ho]
  have clash : ∀ f ∈ halfOf (plc r α c t) b', ∀ f' ∈ halfOf (plc r α c t) b', f ≠ f' → |(plc r α c t f).1 - b| ≤ |(plc r α c t f').1 - b| → |(plc r α c t f').1 - b| ≤ |(plc r α c t f).1 - b| → False :=
    fun f hf f' hf' ff h h' => ff (tm.foll_inj (mem_half.1 hf).1 (mem_half.1 hf').1 (dist_one D.even (D.lead t).1 (tm.onCol (mem_half.1 hf).1) (tm.onCol (mem_half.1 hf').1) (le_antisymm h h')))
  rcases R with ⟨i, a, -, V⟩ | ⟨β, p, a, hp, -, -, hI⟩
  · have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := i)
    obtain ⟨f, hf, f', hf', ff⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b').erase i).card)
    obtain ⟨fi, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨fi', hf'⟩ := Finset.mem_erase.1 hf'
    have key : ∀ g ∈ halfOf (plc r α c t) b', g ≠ i → ∀ k ∈ halfOf (plc r α c t) b', k ≠ i → |(plc r α c t g).1 - b| ≤ |(plc r α c t k).1 - b| := fun g hg gi k hk ki => by
      obtain ⟨β, p, hp, -, tw, cl, -⟩ := (V.others g gi (mem_half.1 hg).1).2 (up g hg).ne'
      have ho : ¬ Own β (plc r α c t g).1 := by
        rcases tw with h | h
        · exact absurd h.1 (not_lt.2 (up g hg).le)
        · exact h.2
      obtain rfl := base hp hg ho
      exact cl k ki (mem_half.1 hk).1 (one k hk g hg)
    exact clash f hf f' hf' ff (key f hf fi f' hf' fi') (key f' hf' fi' f hf fi)
  · obtain ⟨f, hf, f', hf', ff⟩ := Finset.one_lt_card.1 (by omega : 1 < (halfOf (plc r α c t) b').card)
    have key : ∀ g ∈ halfOf (plc r α c t) b', ∀ k ∈ halfOf (plc r α c t) b', |(plc r α c t g).1 - b| ≤ |(plc r α c t k).1 - b| := fun g hg k hk => by
      have hl := lev_gap (col := w.1.col) (x := plc r α c t) (i := g) (Ξ := X)
      have h5 := up g hg
      obtain ⟨β', q, hq, -, cl, tw⟩ := SevenSeenInside.final_off hI (inner_of tm (mem_half.1 hg).1) (ne_of tm (mem_half.1 hg).1 hp) (fun h => by linarith)
      have ho : ¬ Own β' (plc r α c t g).1 := by
        rcases tw with h | h
        · linarith [h.1]
        · exact h.2
      obtain rfl := base hq hg ho
      exact cl k (ne_of tm (mem_half.1 hk).1 hp) (inner_of tm (mem_half.1 hk).1) (one k hk g hg)
    exact clash f hf f' hf' ff (key f hf f' hf') (key f' hf' f hf)

/-! ## 2. The strip at the first last step -/

/-- The epochs of this file: those of the strip, those of a target outside, and `2 (N + 3)`. -/
def homeEpochs (J N S : ℕ) : ℕ := stripEpochs J N S + (SevenLastHomeFar.outEpochs J N + SevenLooseReturn.outEpochs N)

/-- Places and targets of followers within `1/4` of their rows, from the reading and the run. -/
theorem near_all (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t)
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X j| ≤ 1 / 4 := fun j hj => by
  have h1 := (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right (fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩) j hj
  have h2 : -(1 / 4) ≤ gap w.1.col (tgt r α c t) X j := not_lt.1 fun h => far (.inl ⟨j, hj, h⟩)
  have h3 : gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j := by unfold gap; linarith [sink j hj]
  exact ⟨h1, abs_le.2 ⟨h2, h3.trans (abs_le.1 h1).2⟩⟩

/-- **Item (1): the fields of `Strip` from the run.**  At the first last step `t` after a rest, both leaders home, the target of `l'` on its base column or strictly inside, `X` the height that is read.  Not derived, so asked:
the robot that looks does not take a foreign colour (`own`), no far old targets (`far`), a follower of the colour of `l` (`hue`), two colours in the half of `l` (`mix`), `l'` not above `F` (`floor`, `low`), its target under `F` if it is on the
base column (`low'`), and `l` with its target not strictly inside, or below `X - 1/4` (`aim`). -/
theorem strip_of_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (strip : offs b' (tgt r α c t l').1 ≤ 0) (R : Reads r α c t X)
    (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t) (hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) (mix : Mixed (plc r α c t) w.1.col b)
    (floor : Floor (plc r α c t) w.1.col X F l' l) (low : (plc r α c t l').2 ≤ F) (low' : offs b' (tgt r α c t l').1 = 0 → (tgt r α c t l').2 < F)
    (aim : 0 ≤ offs b (tgt r α c t l).1 ∨ (plc r α c t l).2 < X - 1 / 4) :
    ∃ g g' d, Strip r α c b b' l l' g g' X d F (row X (palette w.1.col).card) t := by
  have D := O.duo
  obtain ⟨sink, down⟩ := at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have near := near_all D home home' R own far sink
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := two_on D home home' R far
  have aims : ∀ {i}, OnRow r α c b b' l l' X t i → gap w.1.col (tgt r α c t) X i ≤ 0 := fun {i} hi => by
    have := sink i hi.1.1
    have h := hi.2
    unfold gap at h ⊢; linarith
  have aimT : (tgt r α c t l').2 < F := by
    rcases strip.lt_or_eq with h | h
    · linarith [(down home' h).1]
    · exact low' h
  refine ⟨g, g', -gap w.1.col (tgt r α c t) X g', ⟨by linarith, near, gg, fun i hi => ?_, hue, mix, floor, fun i _ => ?_, home, home', aim.elim id fun h => not_lt.1 fun h' => ?_, strip, fun β b0 b1 => .inr (.inl ?_)⟩⟩
  · rcases hi with rfl | rfl
    · exact ⟨hg.1, hg.2, by linarith, aims hg⟩
    · exact ⟨hg'.1, hg'.2, by linarith, aims hg'⟩
  · have : row X (palette w.1.col).card ≤ rowOf w.1.col X i := SevenLastHomeWide.row_le _
    linarith
  · exact absurd (high_of_aim O n8 hH hN K st first hE home home' mix h' fun j hj => (near j hj).1) (not_le.2 h)
  · show _ + β * (_ - _) < F
    nlinarith [mul_pos b0 (sub_pos.2 aimT), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 low)]

/-- **Item (1): the strip at the first last step is over in time**, with the hypotheses of `strip_of_first`. -/
theorem over_of_first (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (homeEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (strip : offs b' (tgt r α c t l').1 ≤ 0) (R : Reads r α c t X)
    (own : ¬ Foreign r α c X t) (far : ¬ FarAims r α c X t) (hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l) (mix : Mixed (plc r α c t) w.1.col b)
    (floor : Floor (plc r α c t) w.1.col X F l' l) (low : (plc r α c t l').2 ≤ F) (low' : offs b' (tgt r α c t l').1 = 0 → (tgt r α c t l').2 < F)
    (aim : 0 ≤ offs b (tgt r α c t l).1 ∨ (plc r α c t l).2 < X - 1 / 4) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨g, g', d, S⟩ := strip_of_first O n8 hH hN K st first (epochs_fewer hE (by unfold homeEpochs; omega)) home home' strip R own far hue mix floor low low' aim
  exact hO (SevenLastHomeStrip.over_of_strip D n8 hF hH hN hJ S (epochs_fewer hE (by unfold homeEpochs; omega)))

/-! ## 3. Case B with both leaders home: over, or a named state -/

/-- **What keeps the criteria from applying whatever `l'` does**: a foreign colour is read; far old targets; the half of `l` has one colour; no follower has the colour of `l` (the strip of its own task). -/
def Blocked (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Foreign r α c X t ∨ FarAims r α c X t ∨ ¬ Mixed (plc r α c t) w.1.col b ∨ ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l

/-- The leader `l` has its target strictly inside, and is at `X - 1/4` or higher. -/
def HighAim (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  offs b (tgt r α c t l).1 < 0 ∧ X - 1 / 4 ≤ (plc r α c t l).2

/-- **What is left with the target of `l'` outside.**  The target is on the height of `l'`, which is at `X - 3/4` or lower, and more than `3/4` above some follower; at most one free follower on its row has this row lowest of all or more
than `3/4` under `l'`; and `Blocked`, or `HighAim` for `l`, or `l'` is in the band above `X - 5/6`, at `X - 7/12 - ε` or higher for the less deep target `ε` of any two free followers on their rows with targets less than `1/4` below. -/
structure OutLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  out : 0 < offs b' (tgt r α c t l').1
  level : (tgt r α c t l').2 = (plc r α c t l').2
  low : (plc r α c t l').2 ≤ X - 3 / 4
  deep : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2
  few : ¬ ∃ k k', k ≠ k' ∧ ∀ j, j = k ∨ j = k' → OnRow r α c b b' l l' X t j ∧
    ((∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X j ≤ (plc r α c t f).2) ∨ rowOf w.1.col X j + 3 / 4 < (plc r α c t l').2)
  why : Blocked r α c b l X t ∨ HighAim r α c b l X t ∨ (X - 5 / 6 < (plc r α c t l').2 ∧ ∀ g g', g ≠ g' → OnRow r α c b b' l l' X t g → OnRow r α c b b' l l' X t g' →
    -(1 / 4) < gap w.1.col (tgt r α c t) X g' → gap w.1.col (tgt r α c t) X g' ≤ gap w.1.col (tgt r α c t) X g → X - 7 / 12 + gap w.1.col (tgt r α c t) X g ≤ (plc r α c t l').2)

/-- **What is left with the target of `l'` strictly inside** and the one of `l` not outside.  The target of `l'` is lower than `l'`, and no follower is above `l'`; and `Blocked`, or `HighAim` for `l`, or `l'` is at `X - 1/4` or
higher with exactly one follower of its half above its row under the height of `l'`, or the whole half of `l'` rests at the height of `l'` and has one colour, which is not the colour of `l'`. -/
structure InLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  inw : offs b' (tgt r α c t l').1 < 0
  aim : offs b (tgt r α c t l).1 ≤ 0
  down : (tgt r α c t l').2 < (plc r α c t l').2
  top : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ (plc r α c t l').2
  why : Blocked r α c b l X t ∨ HighAim r α c b l X t ∨
    (X - 1 / 4 ≤ (plc r α c t l').2 ∧ ∃ j ∈ halfOf (plc r α c t) b', 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧ ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) ∨
    ∃ a, a ≠ w.1.col l' ∧ ∀ g ∈ halfOf (plc r α c t) b', w.1.col g = a ∧ (plc r α c t g).2 = (plc r α c t l').2 ∧ (tgt r α c t g).2 = (plc r α c t l').2

/-- **What is left of case B with both leaders home**, for the leader `l'` whose target is off its base column: under a height `X` that is read at `t`, `OutLeft` or `InLeft`. -/
def HomeLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLeft r α c b b' l l' X t ∨ InLeft r α c b b' l l' X t)

/-- The target of `l'` outside: over in time or `OutLeft`. -/
theorem over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (homeEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (out : 0 < offs b' (tgt r α c t l').1) : (∃ u ≤ T, Over r α c u) ∨ OutLeft r α c b b' l l' X t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ?_
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have E1 : r.EpochsBetween (SevenLastHomeFar.outEpochs J N) t T := epochs_fewer hE (by unfold homeEpochs; omega)
  have E2 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold homeEpochs; omega)
  obtain ⟨sink, h⟩ := SevenLastHomeFar.at_first D hF hH O.opn hN K st first (epochs_fewer E2 (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨level, deep⟩ := h (by rw [home', offs_base D.b0']) out
  have c5 := many_on D home home' R
  have few : ¬ ∃ k k', k ≠ k' ∧ ∀ j, j = k ∨ j = k' → OnRow r α c b b' l l' X t j ∧
      ((∀ f, Inner w.1.n (plc r α c t f).1 → rowOf w.1.col X j ≤ (plc r α c t f).2) ∨ rowOf w.1.col X j + 3 / 4 < (plc r α c t l').2) := fun ⟨k, k', kk, h⟩ => by
    obtain ⟨h1, h2⟩ := h k (.inl rfl)
    obtain ⟨h1', h2'⟩ := h k' (.inr rfl)
    exact hO (SevenLastHomeFar.over_of_set D hF hH hN hJ K st first home home' out E1 (W := Finset.univ.filter (OnRow r α c b b' l l' X t)) (X := X) (by omega)
      (fun i hi => ⟨(Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2.le⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩) kk h2 h2')
  have low : (plc r α c t l').2 ≤ X - 3 / 4 := not_lt.1 fun h => by
    obtain ⟨k, hk, k', hk', kk⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ.filter (OnRow r α c b b' l l' X t)).card)
    refine few ⟨k, k', kk, fun j hj => ⟨?_, .inr (by linarith [rowOf_le w.1.col X j])⟩⟩
    rcases hj with rfl | rfl
    exacts [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hk').2]
  refine ⟨out, level, low, deep, few, or_iff_not_imp_left.2 fun hB => or_iff_not_imp_left.2 fun hA => ?_⟩
  simp only [Blocked, not_or, not_not] at hB
  obtain ⟨own, far, mix, hue⟩ := hB
  push Not at hue
  have near := near_all D home home' R own far sink
  have aim : 0 ≤ offs b (tgt r α c t l).1 := not_lt.1 fun h => hA ⟨h, high_of_aim O n8 hH hN K st first E2 home home' mix h fun j hj => (near j hj).1⟩
  have band : ∀ g g', g ≠ g' → OnRow r α c b b' l l' X t g → OnRow r α c b b' l l' X t g' →
      -(1 / 4) < gap w.1.col (tgt r α c t) X g' → gap w.1.col (tgt r α c t) X g' ≤ gap w.1.col (tgt r α c t) X g → X - 7 / 12 + gap w.1.col (tgt r α c t) X g ≤ (plc r α c t l').2 := fun g g' gg hg hg' h1 h2 => by
    by_contra h
    have h := not_le.1 h
    have h3 : gap w.1.col (tgt r α c t) X g ≤ 0 := by
      have := sink g hg.1.1
      have h := hg.2
      unfold gap at h ⊢; linarith
    exact hO (SevenLastHomeStrip.over_of_under D n8 hF hH hN hJ (g := g) (g' := g') (X := X) (d := -gap w.1.col (tgt r α c t) X g') (ε := -gap w.1.col (tgt r α c t) X g)
      ⟨by linarith, near, hg.1, hg'.1, gg, by rw [hg.2]; exact ⟨by linarith, le_rfl⟩, by rw [hg'.2]; exact ⟨by linarith, le_rfl⟩, by ring, ⟨by linarith, by linarith⟩, hue, mix, home, aim,
        ⟨by linarith, by rw [level]; linarith⟩, fun _ => out⟩ (epochs_fewer hE (by unfold homeEpochs; omega)))
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := two_on D home home' R far
  exact ⟨by linarith [band g g' gg hg hg' h1 h2], band⟩

/-- The target of `l'` strictly inside, the one of `l` not outside: over in time or `InLeft`. -/
theorem over_or_in (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (homeEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (inw : offs b' (tgt r α c t l').1 < 0) (aim : offs b (tgt r α c t l).1 ≤ 0) :
    (∃ u ≤ T, Over r α c u) ∨ InLeft r α c b b' l l' X t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ?_
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have E2 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold homeEpochs; omega)
  obtain ⟨sink, h⟩ := at_step O (by omega) hH hN K st first (epochs_fewer E2 (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨down, top⟩ := h home' inw
  refine ⟨inw, aim, down, top, or_iff_not_imp_left.2 fun hB => or_iff_not_imp_left.2 fun hA => ?_⟩
  have hB' := hB
  simp only [Blocked, not_or, not_not] at hB'
  obtain ⟨own, far, mix, hue⟩ := hB'
  push Not at hue
  have near := near_all D home home' R own far sink
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have aim' : 0 ≤ offs b (tgt r α c t l).1 := not_lt.1 fun h => hA ⟨h, high_of_aim O n8 hH hN K st first E2 home home' mix h fun j hj => (near j hj).1⟩
  rcases half_or_high O n8 hH hN K st first E2 home home' inw (fun j hj => (near j hj).1) with h | h
  swap
  · exact .inl h
  have inn : ∀ {f}, f ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t f).1 := fun hf => inner_of tm (mem_half.1 hf).1
  have one : ∀ f ∈ halfOf (plc r α c t) b', ∀ f' ∈ halfOf (plc r α c t) b', w.1.col f = w.1.col f' := fun f hf f' hf' =>
    one_hue (near f (inn hf)).1 (near f' (inn hf')).1 ((h f hf).1.trans (h f' hf').1.symm)
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 (D.lead' t).1))
  refine .inr ⟨w.1.col g, fun hc => ?_, fun f hf => ⟨one f hf g hg, h f hf⟩⟩
  -- the half has the colour of `l'`: then `l'` is on its row or lower, and the strip ends the start
  have eg : ∀ f ∈ halfOf (plc r α c t) b', gap w.1.col (plc r α c t) X f = (plc r α c t l').2 - rowOf w.1.col X l' := fun f hf => by
    unfold gap rowOf; rw [(h f hf).1, one f hf g hg, hc]
  have low : (plc r α c t l').2 ≤ rowOf w.1.col X l' := not_lt.1 fun h' => half_not_above D n8 home home' R one fun f hf => by rw [eg f hf]; linarith
  exact hO (over_of_first D n8 hF hH hN hJ K st first hE home home' inw.le R own far hue mix (.inr ⟨rfl, ⟨g, inn hg, hc⟩, hue⟩) low (fun h' => absurd h' inw.ne) (.inl aim'))

/-- **Item (2): case B with both leaders home, joined.**  Even `n ≥ 8`, any colours: at the first last step `t` after a rest both leaders are exactly on their base columns and the target of one of them is not.  Then the start is over in
time, or `HomeLeft` holds at `t`, for one of the two leaders. -/
theorem over_or_homeLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ HomeLeft r α c b b' l l' t ∨ HomeLeft r α c b' b l' l t := by
  obtain ⟨X, R⟩ := SevenLastHomeStrip.reads_of_step D (by omega) St home home'
  have K' := SevenLastHomeInside.rooted_symm K
  have zero : ∀ {β u : ℝ}, β ≠ 0 → u ≠ β → offs β u ≠ 0 := fun {β u} h0 h h' => h (offs_inj h0 (h'.trans (offs_base h0).symm))
  rcases lt_or_ge 0 (offs b' (tgt r α c t l').1) with h' | h'
  · exact (over_or_out D n8 hF hH hN hJ K st first hE home home' R h').imp id fun h => .inl ⟨X, R, .inl h⟩
  rcases lt_or_ge 0 (offs b (tgt r α c t l).1) with h | h
  · exact (over_or_out D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inl h⟩
  rcases off with ho | ho
  · exact (over_or_in D.symm n8 hF hH.symm hN hJ K' st first hE home' home R (lt_of_le_of_ne h (zero D.b0 ho)) h').imp id fun h => .inr ⟨X, R, .inr h⟩
  · exact (over_or_in D n8 hF hH hN hJ K st first hE home home' R (lt_of_le_of_ne h' (zero D.b0' ho)) h).imp id fun h => .inl ⟨X, R, .inr h⟩

end time

/-! ## 4. A run that reaches the strip -/

section run

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenMixed (Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col shows_lead sig_point)
open SevenRowsNear (foll_of shown)
open SevenPoor (in_left view_half)
open SevenNotRich (framed_points team)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run vis init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeStrip (Reads Strip)
open SevenLastHomeLeast

/-- **A leader in a bad view goes straight down**: some leader is strictly inside, the lowest follower is at `W`, and the leader is at most `3/4` above it. -/
theorem look_dive {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {b W : ℝ} {l : Fin n} (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l)
    (near : ∀ β p, Leads x β p → Near (x p).1 β) (h0 : offs b (x l).1 ≤ 0) (ins : ∃ β p, Leads x β p ∧ offs β (x p).1 < 0) (ex : ∃ j, Fol (Equiv.refl _) j ∧ (x j).2 = W)
    (all : ∀ j, Fol (Equiv.refl _) j → W ≤ (x j).2) (h1 : W < (x l).2 + 2 * (palette col).card + 2) (h2 : (x l).2 ≤ W + 3 / 4)
    (blind : ∀ (v : ℝ) (W : GridView m), Shows col x l v W → ¬ Sound n (palette col) W) : Goto col x l ((x l).1, W - 2 * (palette col).card - 2) := fun Q s hQ hs => by
  have hv := view_pts hQ
  have hb := ne_zero hn hodd hl.1
  obtain ⟨j, hj, hjW⟩ := ex
  have jl : j ≠ l := fun e => (fol_iff hn hc).1 hj b hl.1 (e ▸ hl.2)
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · obtain ⟨β, p, hp, hneg⟩ := ins
    have := (((homeAt_iff hv).1 h).2.1 _ _ hp).1.1
    linarith
  · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
    linarith
  · exact absurd hl.2 (h' _ hl.1)
  obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  · exact absurd hS (blind _ _ (shows_lead hQ k))
  have hT : tidy n Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  rw [hT] at hw hq
  have w1 : w ≤ (x j).2 - (x l).2 := hw _ (hQ.mem jl) (foll_of hn hc hj)
  have w2 : W - (x l).2 ≤ w := by
    obtain ⟨k, -, rfl⟩ := (hQ q).1 hq
    have := all k fun hbk => hqf _ hbk (near _ k ((Settle.lead_iff hn hc).2 ⟨hbk, rfl⟩))
    rw [← hqw]
    show _ ≤ (x k).2 - (x l).2
    linarith
  have ew : w = W - (x l).2 := by linarith
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h3, -⟩ | ⟨-, ⟨⟨-, h3⟩, -⟩ | ⟨-, rfl⟩⟩⟩
  · linarith
  · linarith
  · linarith
  · rw [ew]; exact Prod.ext rfl (by simp only; ring)

/-- An open state: no leader is outside, one is strictly inside or all are on their base columns, and at some mixture of places and targets the places are not sound (`SevenLastHomeLeast.Stage.open`, which also asks that no leader at home
has a target straight below). -/
theorem open_of {n m : ℕ} {col : Fin n → Fin m} {hn : 5 ≤ n} {ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {x₀ x y : Fin n → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {δ : ℝ} {r : Run hn ht δ x₀ h₀} {t : ℕ}
    (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (hl : ∃ β p, Leads x β p) (inn : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0)
    (some : (∃ β p, Leads x β p ∧ offs β (x p).1 < 0) ∨ ∀ β p, Leads x β p → (x p).1 = β)
    (foul : ∃ (s : Fin n → ℝ) (j : Fin n), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ S : GridView m, Shows col (fun i => partWay (x i) (y i) (s i)) j 0 S → ¬ Sound n (palette col) S) : ¬ Over r 1 0 t := by
  subst ex ey
  rintro (hC | hS | hH)
  · obtain ⟨s, j, hs, hB⟩ := foul
    refine hB _ ?_ (hC.2 s hs)
    have e : ∀ j : Fin n, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
        ((partWay (plc r 1 0 t j) (tgt r 1 0 t j) (s j)).1, (partWay (plc r 1 0 t j) (tgt r 1 0 t j) (s j)).2 - 0) := fun j => by rw [sub_zero]; rfl
    refine ⟨fun q hq => ?_, fun j => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, e j, fun _ _ => rfl⟩
    · exact ⟨col j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩
  · obtain ⟨β, p, hp⟩ := hl
    have h : offs β (plc r 1 0 t p).1 = 2 / 5 := (hS _ p hp).1.1
    linarith [inn β p hp]
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases some with ⟨β, p, hp, h⟩ | h
    · exact absurd (hA.2.1 _ _ hp).1.1 (not_le.2 h)
    · obtain ⟨b, l, hl, hne⟩ := hA.2.2
      exact hne (h b l hl)

variable {n : ℕ} (n8 : 8 ≤ n) (hodd : ¬ Odd n)

/-- The start: colours `0 1 0 1 …`, all followers on their rows under `0`; the left leader is a quarter inside, at the height `0`; the right leader is at home on its row, the lowest one. -/
def dive0 (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n + 1 / 4, 0) (half n, -(5 / 2))
/-- The places at the last step: the left leader is on its base column. -/
def dive1 (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n, 0) (half n, -(5 / 2))
/-- The targets after the look of the left leader: half a unit outside. -/
def diveL (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n - 1 / 2, 0) (half n, -(5 / 2))
/-- The targets of the last step: that of the right leader is `6` below it. -/
def diveT (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n - 1 / 2, 0) (half n, -(17 / 2))

/-- The caller of the left leader: the closest follower of its colour. -/
def callL : Fin n := ⟨2, by omega⟩

/-- The four states before the last look. -/
def Dive (q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop := q = (dive0 n, dive0 n) ∨ q = (dive0 n, diveL n) ∨ q = (dive0 n, diveT n) ∨ q = (dive1 n, diveT n)

include n8

theorem dive_wide {u y y' : ℝ} (h1 : -(1 / 2) ≤ u) (h2 : u < 1 / 3) : Ends2 n (-half n + u, y) (half n, y') :=
  ⟨SevenLastHomeLeast.wide_l n8 h1 h2, by have := SevenLastHomeLeast.wide_r n8 (u := 0) (by norm_num) (by norm_num); rwa [add_zero] at this⟩

theorem dive_ends : Ends2 n (-half n + 1 / 4, 0) (half n, -(5 / 2)) ∧ Ends2 n (-half n, 0) (half n, -(5 / 2)) ∧ Ends2 n (-half n - 1 / 2, 0) (half n, -(5 / 2)) ∧
    Ends2 n (-half n - 1 / 2, 0) (half n, -(17 / 2)) := by
  refine ⟨dive_wide n8 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · have := dive_wide n8 (u := 0) (y := 0) (y' := -(5 / 2)) (by norm_num) (by norm_num); rwa [add_zero] at this
  · have := dive_wide n8 (u := -(1 / 2)) (y := 0) (y' := -(5 / 2)) (by norm_num) (by norm_num); rwa [← sub_eq_add_neg] at this
  · have := dive_wide n8 (u := -(1 / 2)) (y := 0) (y' := -(17 / 2)) (by norm_num) (by norm_num); rwa [← sub_eq_add_neg] at this

include hodd

theorem dive0_cells : Cells (dive0 n) (Equiv.refl _) := cells2 n8 hodd (dive_ends n8).1

/-- **No view of the start is sound**, for the true colours of the followers. -/
theorem dive_blind {j : Fin n} (hj : j = endl n8 ∨ j = endr n8) {v : ℝ} {W : GridView 2} (hV : Shows alt (dive0 n) j v W) : ¬ Sound n (palette (alt : Fin n → Fin 2)) W := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  have hb : -half n ≠ 0 := by linarith
  have hc := dive0_cells n8 hodd
  have L0 := leads2 n8 hodd hc
  have eL : dive0 n (endl n8) = (-half n + 1 / 4, 0) := (onRows_ends n8).1
  have eR : dive0 n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have neg : offs (-half n) (dive0 n (endl n8)).1 < 0 := by rw [eL, (offs2 n8 _).1]; norm_num
  have f1 : Fol (Equiv.refl _) (⟨1, by omega⟩ : Fin n) := (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩
  have n1 : (⟨1, by omega⟩ : Fin n) ≠ j := fun e => by
    have := (fol_alt hodd).1 f1
    rcases hj with rfl | rfl
    · exact this.1 (by rw [e]; rfl)
    · exact this.2 (by rw [e]; show n - 1 + 1 = n; omega)
  rintro ⟨-, Y, hX⟩
  have h1 := (abs_le.1 (view_half hb L0.1 neg hV hX).1).1
  have h1' := (abs_le.1 (view_half hb L0.1 neg hV hX).1).2
  rw [eL] at h1 h1'
  simp only at h1 h1'
  obtain ⟨cL, hL, -⟩ := hV.all (endl n8)
  obtain ⟨cR, hR, -⟩ := hV.all (endr n8)
  have nb : (dive0 n (endl n8)).1 ≠ -half n := by rw [eL]; intro h; linarith
  rcases hX with hX | hX
  · rcases hX.2.2 _ L0.2.1 _ hR L0.2.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
    · have h : (dive0 n (endr n8)).2 - v = Y := congrArg Prod.snd h
      rw [eR] at h; simp only at h; linarith
    · have e2 : (dive0 n (endr n8)).2 - v - Y = s * ((sigOf n (palette (alt : Fin n → Fin 2)) (half n) Y q).2 - Y) := e2
      have e3 : (sigOf n (palette (alt : Fin n → Fin 2)) (half n) Y q).2 - Y = -(Real.sin (ang n (palette (alt : Fin n → Fin 2)).card (half n) q.1.1 (rk (palette (alt : Fin n → Fin 2)) q.2)) / 3) := by
        unfold sigOf sig; ring
      have h2 := Real.sin_le_one (ang n (palette (alt : Fin n → Fin 2)).card (half n) q.1.1 (rk (palette (alt : Fin n → Fin 2)) q.2))
      rw [eR] at e2; simp only at e2
      rw [e3] at e2
      nlinarith
  · rcases hX.2 _ L0.1.1 _ hL L0.1.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hr, h | ⟨-, h, -⟩⟩
    · exact nb h
    · exact nb (congrArg Prod.fst h)
    · exact nb h
    · rcases h with h | ⟨q, hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
      · exact nb (congrArg Prod.fst h)
      have hr1 : (dive0 n ⟨1, by omega⟩).2 - v = row Y (rk (palette (alt : Fin n → Fin 2)) (alt (⟨1, by omega⟩ : Fin n))) := hr _ (shown hn hc hV f1 n1) (foll_of hn hc f1)
      have r1 : (dive0 n ⟨1, by omega⟩).2 = -(5 / 2) := (onRows_rows hodd _ _ _ f1).trans ((alt_row n8).2 (by simp))
      rw [r1, alt_one (by simp), alt_rk1 n8] at hr1
      have hv : 0 - v - Y = 0 := by unfold row at hr1; norm_num at hr1; linarith
      obtain ⟨k, hk, hkc⟩ := hV.back q hq
      have hq1 : q.1.1 = (dive0 n k).1 := by rw [hk]
      have hf' : Foll n (dive0 n k).1 := hq1 ▸ hf
      have hkf : Fol (Equiv.refl _) k := fun hbk => hf' _ hbk (by
        have hp := (Settle.lead_iff hn hc).2 ⟨hbk, rfl⟩
        rcases lead2 n8 hodd hc hp with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, h', eL]; unfold Near; simp only; rw [add_sub_cancel_left, abs_of_pos (by norm_num)]; norm_num
        · rw [h, h', eR]; unfold Near; simp only; rw [sub_self, abs_zero]; norm_num)
      have kj : k ≠ j := fun e => by
        have := (fol_alt hodd).1 hkf
        rcases hj with rfl | rfl
        · exact this.1 (by rw [e]; rfl)
        · exact this.2 (by rw [e]; show n - 1 + 1 = n; omega)
      have hq2 : q.2 = alt k := hkc ((fol_iff hn hc).1 hkf) kj
      have oc : OnCol n q.1.1 := by rw [hq1, at_col hn hc hkf]; exact SevenRowGroups.on_col k
      obtain ⟨-, p2, -⟩ := sig_point (Ξ := Y) hn hodd L0.1.1 oc ho hf (k := rk (palette (alt : Fin n → Fin 2)) q.2) (κ := (palette (alt : Fin n → Fin 2)).card)
        (by rw [hq2]; exact rk_pos (mem_palette _ _)) (rk_le _ _)
      have e2 : (dive0 n (endl n8)).2 - v - Y = s * ((sigOf n (palette (alt : Fin n → Fin 2)) (-half n) Y q).2 - Y) := e2
      have e1 : (dive0 n (endl n8)).1 - -half n = s * ((sigOf n (palette (alt : Fin n → Fin 2)) (-half n) Y q).1 - -half n) := e1
      have p2 : (sigOf n (palette (alt : Fin n → Fin 2)) (-half n) Y q).2 < Y := p2
      rw [eL] at e1 e2
      simp only at e1 e2
      rw [hv] at e2
      have s2 : s = 0 := (mul_eq_zero.1 e2.symm).resolve_right (by linarith)
      rw [s2, zero_mul] at e1
      linarith
    · exact nb h

theorem dive_near : ∀ β p, Leads (dive0 n) β p → Near (dive0 n p).1 β := fun β p hp => by
  unfold Near
  rcases lead2 n8 hodd (dive0_cells n8 hodd) hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show dive0 n (endl n8) = (-half n + 1 / 4, 0) from (onRows_ends n8).1]; simp only; rw [add_sub_cancel_left, abs_of_pos (by norm_num)]; norm_num
  · rw [show dive0 n (endr n8) = (half n, -(5 / 2)) from (onRows_ends n8).2, sub_self, abs_zero]; norm_num

/-- The two looks of the start: the left leader goes out, the right one straight down. -/
theorem dive_looks : Goto alt (dive0 n) (endl n8) (-half n - 1 / 2, 0) ∧ Goto alt (dive0 n) (endr n8) (half n, -(17 / 2)) := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  have hc := dive0_cells n8 hodd
  have L0 := leads2 n8 hodd hc
  have eL : dive0 n (endl n8) = (-half n + 1 / 4, 0) := (onRows_ends n8).1
  have eR : dive0 n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have neg : offs (-half n) (dive0 n (endl n8)).1 < 0 := by rw [eL, (offs2 n8 _).1]; norm_num
  have f1 : Fol (Equiv.refl _) (⟨1, by omega⟩ : Fin n) := (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩
  have r1 : (dive0 n ⟨1, by omega⟩).2 = -(5 / 2) := (onRows_rows hodd _ _ _ f1).trans ((alt_row n8).2 (by simp))
  constructor
  · have h := look_out (col := alt) hn hodd hc L0.1 (dive_near n8 hodd) neg.le ⟨_, _, L0.1, neg⟩ ⟨_, f1, by rw [r1, eL]; norm_num⟩ fun v W hV => dive_blind n8 hodd (.inl rfl) hV
    have e : (-half n + Real.sign (-half n) / 2, (dive0 n (endl n8)).2) = (-half n - 1 / 2, 0) := by
      rw [eL, Real.sign_of_neg (by linarith)]; exact Prod.ext (by simp only; ring) rfl
    rwa [e] at h
  · have h := look_dive (col := alt) (W := -(5 / 2)) hn hodd hc L0.2 (dive_near n8 hodd) (by rw [eR, offs_base (by linarith)]) ⟨_, _, L0.1, neg⟩ ⟨_, f1, r1⟩ (fun j hj => ?_)
      (by rw [eR, alt_card n8]; norm_num) (by rw [eR]; norm_num) fun v W hV => dive_blind n8 hodd (.inr rfl) hV
    · have e : ((dive0 n (endr n8)).1, -(5 / 2) - 2 * ((palette (alt : Fin n → Fin 2)).card : ℝ) - 2) = (half n, -(17 / 2)) := by
        rw [eR, alt_card n8]; exact Prod.ext rfl (by norm_num)
      rwa [e] at h
    · rw [show (dive0 n j).2 = _ from onRows_rows hodd _ _ j hj]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · rw [(alt_row n8).1 h]; norm_num
      · rw [(alt_row n8).2 h]

/-- The left leader at `(-half n, 0)` calls the closest follower of its colour. -/
theorem dive_call : Goto alt (dive1 n) (callL n8) ((dive1 n (callL n8)).1, (dive1 n (callL n8)).2 - 1 / 4) := by
  have E1 := (dive_ends n8).2.1
  have h0 := half_big n8
  have c1 : Cells (dive1 n) (Equiv.refl _) := cells2 n8 hodd E1
  have L1 := leads2 n8 hodd c1
  have eL1 : dive1 n (endl n8) = (-half n, 0) := (onRows_ends n8).1
  have eR1 : dive1 n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  have hg : Fol (Equiv.refl _) (callL n8 : Fin n) := (fol_alt hodd).2 ⟨by show 2 ≠ 0; omega, by show 2 + 1 ≠ n; omega⟩
  have cg : alt (callL n8 : Fin n) = 0 := alt_zero (by show 2 % 2 = 0; rfl)
  have cl : alt (endl n8 : Fin n) = 0 := alt_zero (by rfl)
  have cr : alt (endr n8 : Fin n) = 1 := alt_one (by show (n - 1) % 2 = 1; omega)
  have rr : rowOf alt 0 (endr n8 : Fin n) = -(5 / 2) := (alt_row n8).2 (by show (n - 1) % 2 = 1; omega)
  have tm : Team (dive1 n) alt (Equiv.refl _) := team2 n8 hodd E1 (by unfold Near; simp only; rw [sub_self, abs_zero]; norm_num) (by unfold Near; simp only; rw [sub_self, abs_zero]; norm_num)
  have rows := onRows_rows (n := n) hodd (-half n, 0) (half n, -(5 / 2))
  have colg : ∀ f, Fol (Equiv.refl _) f → (dive1 n f).1 = ((f : ℕ) : ℝ) - half n := fun f hf => at_col (by omega) c1 hf
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have cn : (((callL n8 : Fin n) : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  refine call_last tm hodd c1 rows (fun β p hp => ?_) (fun β p hp h => ?_) hg L1.1 eL1 (cl.trans cg.symm) ?_ (fun f hf hc => ?_) fun Q hQ => gate_rows n8 hodd c1 hg rows (fun β p hp => ?_) hQ
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl eL1
    · exact .inr (by rw [eR1, rr])
  · rw [cg] at h; exact absurd h (Nat.not_lt_zero _)
  · have h : SevenPoor.In (Equiv.refl _) (-half n) (callL n8) := (in_left (by omega) hodd).2 ⟨by show 1 ≤ 2; omega, by show 2 * 2 < n; omega⟩
    rw [at_col (by omega) c1 hg]; exact h.2
  · have hf' := (fol_alt hodd).1 hf
    have two : 2 ≤ (f : ℕ) := by
      by_contra h
      rw [alt_one (by omega), cg] at hc; exact absurd hc (by decide)
    have two : (2 : ℝ) ≤ ((f : ℕ) : ℝ) := by exact_mod_cast two
    rw [colg _ hg, colg _ hf, cn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl eL1
    · refine .inr ⟨by rw [eR1, rr], ⟨1, by omega⟩, (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩, ?_⟩
      rw [cr]; exact alt_one (by rfl)

/-- **Item (3): the strip is reached by an admitted run**, for every even team of eight or more robots (colours `0 1 0 1 …`) and every least move, in case B.  The run starts at rest in a frame and has its first last step at `t`, before which
the start is not over.  Both leaders are at home; the target of the left one is outside, the one of the right one is on its base column, `6` lower.  `Strip` holds with the right leader for `l'`, for `X = 0` (the height that is read) and `d = 0`. -/
theorem strip_run {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (dive0 n) (dive0_cells n8 hodd)) (t : ℕ),
    (EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (dive0 n) (dive0_cells n8 hodd)).1 r ∧ Duo r 1 0 (Equiv.refl _) (-half n) (half n) (endl n8) (endr n8) ∧
      SevenLastOutsideOld.RestRooted r 1 0 (-half n) (half n) (endl n8) (endr n8) 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ Reads r 1 0 t 0) ∧
    0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧ ∃ g g', Strip r 1 0 (-half n) (half n) (endl n8) (endr n8) g g' 0 0 (row 0 2) (-2) t := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  have hb : -half n ≠ 0 := by linarith
  have hb' : half n ≠ 0 := by linarith
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  obtain ⟨-, E1, EL, ET⟩ := dive_ends n8
  have c0 := dive0_cells n8 hodd
  have c1 : Cells (dive1 n) (Equiv.refl _) := cells2 n8 hodd E1
  have cL : Cells (diveL n) (Equiv.refl _) := cells2 n8 hodd EL
  have cT : Cells (diveT n) (Equiv.refl _) := cells2 n8 hodd ET
  have L0 := leads2 n8 hodd c0
  have L1 := leads2 n8 hodd c1
  have eL0 : dive0 n (endl n8) = (-half n + 1 / 4, 0) := (onRows_ends n8).1
  have eR0 : dive0 n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have eL1 : dive1 n (endl n8) = (-half n, 0) := (onRows_ends n8).1
  have eR1 : dive1 n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have eLL : diveL n (endl n8) = (-half n - 1 / 2, 0) := (onRows_ends n8).1
  have eRL : diveL n (endr n8) = (half n, -(5 / 2)) := (onRows_ends n8).2
  have eLT : diveT n (endl n8) = (-half n - 1 / 2, 0) := (onRows_ends n8).1
  have eRT : diveT n (endr n8) = (half n, -(17 / 2)) := (onRows_ends n8).2
  have fT : ∀ f, Fol (Equiv.refl _) f → diveT n f = dive1 n f := fun f hf => by
    have hf := (fol_alt hodd).1 hf
    exact (row2_f hf).trans (row2_f hf).symm
  have neg : offs (-half n) (dive0 n (endl n8)).1 < 0 := by rw [eL0, (offs2 n8 _).1]; norm_num
  have outT : 0 < offs (-half n) (diveT n (endl n8)).1 := by rw [eLT, sub_eq_add_neg, (offs2 n8 _).1]; norm_num
  have outL : 0 < offs (-half n) (diveL n (endl n8)).1 := by rw [eLL, sub_eq_add_neg, (offs2 n8 _).1]; norm_num
  have in0 : ∀ β p, Leads (dive0 n) β p → offs β (dive0 n p).1 ≤ 0 := fun β p hp => by
    rcases lead2 n8 hodd c0 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact neg.le
    · rw [eR0, offs_base hb']
  have home : ∀ β p, Leads (dive1 n) β p → (dive1 n p).1 = β := fun β p hp => by
    rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg Prod.fst eL1, congrArg Prod.fst eR1]
  -- the run up to the look of the caller
  obtain ⟨k1, k2⟩ := dive_looks n8 hodd
  obtain ⟨r₀, g₀, m₀⟩ := init hn (alt_twice n8) δ (dive0 n) c0
  have o0 : Dive (dive0 n, dive0 n) := .inl rfl
  have o1 : Dive (dive0 n, diveL n) := .inr (.inl rfl)
  have o2 : Dive (dive0 n, diveT n) := .inr (.inr (.inl rfl))
  have o3 : Dive (dive1 n, diveT n) := .inr (.inr (.inr rfl))
  obtain ⟨r₁, N₁, g₁, X₁, m₁, -⟩ := look_ext (O := Dive) hodd (alt_two n8) g₀ m₀ (i := endl n8) rfl k1 (by have := cL (endl n8); rwa [eLL] at this) zero_le_one le_rfl (part_one _ _).symm (.inl rfl)
    (up_l n8 : _ = diveL n) cL o0 o1
  obtain ⟨r₂, N₂, g₂, X₂, m₂, -⟩ := look_ext (O := Dive) hodd (alt_two n8) g₁ m₁ (i := endr n8) (eRL.trans eR0.symm) k2 (by have := cT (endr n8); rwa [eRT] at this) zero_le_one le_rfl (part_one _ _).symm
    (.inl rfl) (up_r n8 : _ = diveT n) cT o1 o2
  have m₂ : SevenLooseRun.Norm alt (r₂.state N₂) (dive0 n) (diveT n) := m₂
  obtain ⟨r₃, N₃, g₃, X₃, m₃⟩ := move_ext (O := Dive) hodd g₂ m₂ (i := endl n8) (β := 1 / 3) (by norm_num) (by norm_num) o2 (x' := dive1 n)
    (by rw [eL0, eLT, show partWay ((-half n + 1 / 4, 0) : ℝ × ℝ) (-half n - 1 / 2, 0) (1 / 3) = (-half n, 0) from by unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)]; exact up_l n8) c1 o3
  have ok : ∀ k ≤ N₃, Dive (vis (r₃.state k)) := fun k hk => ((X₁.trans X₂).trans X₃).ok k (Nat.zero_le k) hk
  have hg : Fol (Equiv.refl _) (callL n8 : Fin n) := (fol_alt hodd).2 ⟨by show 2 ≠ 0; omega, by show 2 + 1 ≠ n; omega⟩
  have cg : FCol n ((callL n8 : Fin n) : ℕ) (dive1 n (callL n8)).1 := c1 _
  have cy : Cells (Function.update (diveT n) (callL n8) ((dive1 n (callL n8)).1, (dive1 n (callL n8)).2 - 1 / 4)) (Equiv.refl _) := fun j => by
    by_cases hj : j = callL n8
    · subst hj; rw [Function.update_self]; exact cg
    · rw [Function.update_of_ne hj]; exact cT j
  obtain ⟨r₄, N, g₄, X₄, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) hodd (alt_two n8) g₃ m₃ (i := callL n8) (fT _ hg) (dive_call n8 hodd) cg zero_le_one le_rfl (part_one _ _).symm (.inl rfl) rfl cy trivial trivial
  have S : ∀ s ≤ t, Dive (vis (r₄.state s)) := fun s hs => by
    rcases le_total s N₃ with h | h
    · rw [X₄.old s h]; exact ok s h
    · rw [hall s h hs]; exact o3
  obtain ⟨r, hr, hs, he⟩ := fair_run g₄ N
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₄.state s) := fun s h => by rw [← hs s h]; rfl
  have St : ∀ s ≤ t, Dive (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact S s h
  have L : r.Looks t (callL n8) := ⟨(he _ t2).trans hl.1, by rw [hs _ t2.le]; exact hl.2⟩
  have xt : plc r 1 0 t = dive1 n := (congrArg Prod.fst (V t t2.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = diveT n := (congrArg Prod.snd (V t t2.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) (callL n8) = ((dive1 n (callL n8)).1, (dive1 n (callL n8)).2 - 1 / 4) :=
    (congrArg (fun q => q.2 (callL n8)) (V (t + 1) t2)).trans ((congrArg (fun q => q.2 (callL n8)) vt').trans (by dsimp only; rw [Function.update_self]))
  -- what holds along the run
  have D : Duo r 1 0 (Equiv.refl _) (-half n) (half n) (endl n8) (endr n8) := duo_at hodd (alt_two n8) hδ hr xt L1.1 L1.2 (by linarith)
  have hF := (framed_points hn c0).isFrame
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => by
    rcases St s h with h | h | h | h
    · exact open_of (congrArg Prod.fst h) (congrArg Prod.snd h) ⟨_, _, L0.1⟩ in0 (.inl ⟨_, _, L0.1, neg⟩) (foul_place fun W hV => dive_blind n8 hodd (.inl rfl) hV)
    · exact open_of (congrArg Prod.fst h) (congrArg Prod.snd h) ⟨_, _, L0.1⟩ in0 (.inl ⟨_, _, L0.1, neg⟩) (foul_out hn hodd (leads2 n8 hodd cL).1 outL)
    · exact open_of (congrArg Prod.fst h) (congrArg Prod.snd h) ⟨_, _, L0.1⟩ in0 (.inl ⟨_, _, L0.1, neg⟩) (foul_out hn hodd (leads2 n8 hodd cT).1 outT)
    · exact open_of (congrArg Prod.fst h) (congrArg Prod.snd h) ⟨_, _, L1.1⟩ (fun β p hp => by rw [home β p hp, offs_base (ne_zero hn hodd hp.1)]) (.inr home) (foul_out hn hodd (leads2 n8 hodd cT).1 outT)
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-half n) (half n) (endl n8) (endr n8) 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = plc r 1 0 0 := O.idle
  have C : SevenLooseCut.Called r 1 0 t (callL n8) := ⟨by rw [xt]; exact (fol_iff hn c1).1 hg, L, fun h => by
    rw [zt, xt] at h
    have := congrArg Prod.snd h; simp only at this; linarith⟩
  have two : ∀ {q}, Dive q → q.1 = dive0 n ∨ q = (dive1 n, diveT n) := fun {q} h => by
    rcases h with h | h | h | h
    exacts [.inl (by rw [h]), .inl (by rw [h]), .inl (by rw [h]), .inr h]
  have x01 : dive0 n ≠ dive1 n := fun h => by
    have := congrArg Prod.fst (congrFun h (endl n8)); rw [eL0, eL1] at this; simp only at this; linarith
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => by
    rintro (⟨g, ⟨ig, lg, ng⟩, hall⟩ | ⟨β, p, hp, hx, lp, sp, -⟩)
    · rcases two (St s h.le) with e | e
      · simp only at e
        have := hall _ _ (by rw [e]; exact L0.1)
        rw [e, eL0] at this; simp only at this; linarith
      · have e1 : plc r 1 0 s = dive1 n := congrArg Prod.fst e
        have e' := (two (St (s + 1) h)).resolve_left fun e' => x01 (by
          simp only at e'; rw [← e', (D.look lg).2.1, e1])
        have e2 : tgt r 1 0 (s + 1) = diveT n := congrArg Prod.snd e'
        rw [e1] at ig
        exact ng (by rw [e2, e1]; exact fT g ((fol_iff hn c1).2 ig))
    · rcases two (St s h.le) with e | e
      · simp only at e
        rw [e] at hp sp
        have hj : p = endl n8 ∨ p = endr n8 := (lead2 n8 hodd c0 hp).imp And.right And.right
        obtain ⟨a, -, hS⟩ := sp
        refine dive_blind n8 hodd (v := 0) hj ⟨fun q hq => ?_, fun j => ?_⟩ hS
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
          exact ⟨j, by rw [sub_zero], fun _ hjp => ite_eq_right hjp⟩
        · exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, by rw [sub_zero]⟩, fun _ hjp => ite_eq_right hjp⟩
      · have e1 : plc r 1 0 s = dive1 n := congrArg Prod.fst e
        have e2 : tgt r 1 0 s = diveT n := congrArg Prod.snd e
        have rest := (D.look lp).1
        rw [e1] at hp
        rw [e1, e2] at rest
        rcases lead2 n8 hodd c1 hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · have := congrArg Prod.fst rest; rw [eLT, eL1] at this; simp only at this; linarith
        · have := congrArg Prod.snd rest; rw [eRT, eR1] at this; norm_num at this
  -- the strip
  have rows : ∀ f, Inner n (dive1 n f).1 → (dive1 n f).2 = rowOf alt 0 f := fun f hf => onRows_rows hodd _ _ f ((fol_iff hn c1).2 hf)
  have g1 : ∀ i, Inner n (dive1 n i).1 → gap alt (dive1 n) 0 i = 0 := fun i hi => by unfold gap; rw [rows i hi, sub_self]
  have gT : ∀ i, Inner n (dive1 n i).1 → gap alt (diveT n) 0 i = 0 := fun i hi => by
    have := g1 i hi
    unfold gap at this ⊢; rw [fT i ((fol_iff hn c1).2 hi)]; exact this
  have R : Reads r 1 0 t 0 := .inl ⟨_, _, C, by rw [xt]; exact views_rows hn c1 rows (foll_inner hn c1 home) hg⟩
  have ho : (plc r 1 0 t (endl n8)).1 = -half n := by rw [xt, eL1]
  have ho' : (plc r 1 0 t (endr n8)).1 = half n := by rw [xt, eR1]
  obtain ⟨g, g', gg, hfree⟩ := SevenLastHomeStrip.pair_of_reads (d := 0) (U := ∅) D ho ho' R (by simpa using (by omega : 7 ≤ n)) (fun j _ hj => by
    rw [xt] at hj
    rw [yt]; show -0 ≤ gap alt (diveT n) 0 j ∧ gap alt (diveT n) 0 j ≤ 0; rw [gT j hj]; norm_num)
  have memL : ∀ f : Fin n, 1 ≤ (f : ℕ) ∧ 2 * (f : ℕ) < n → SevenLastHomeWide.Mem (dive1 n) (-half n) f := fun f hf => by
    have := (in_left (e := Equiv.refl _) hn hodd).2 hf
    exact ⟨(fol_iff hn c1).1 this.1, by rw [at_col hn c1 this.1]; exact this.2⟩
  refine ⟨r, t, ⟨hr, D, SevenLastOutsideOld.restRooted_rest D (show 6 ≤ n by omega) f0 ?_⟩, ⟨nl, .inl ⟨_, C, by rw [xt]; exact home⟩, no, R⟩, by rw [yt]; exact outT, g, g',
    ⟨by norm_num, fun i hi => ?_, gg, hfree, ⟨callL n8, ?_, ?_⟩, ?_, .inl ?_, fun i _ => ?_, ho, ho', by rw [yt]; exact outT.le, by rw [yt, eRT, offs_base hb'], fun β b0 _ => .inr (.inl ?_)⟩⟩
  · have x0 : plc r 1 0 0 = dive0 n := by
      have := V 0 (Nat.zero_le N)
      rw [X₄.old 0 (Nat.zero_le _), X₃.old 0 (Nat.zero_le _), X₂.old 0 (Nat.zero_le _), X₁.old 0 le_rfl, m₀.vis hn] at this
      exact congrArg Prod.fst this
    rw [x0]; exact ⟨in0 _ _ L0.1, in0 _ _ L0.2⟩
  · rw [xt] at hi ⊢; rw [yt]
    show |gap alt (dive1 n) 0 i| ≤ _ ∧ |gap alt (diveT n) 0 i| ≤ _
    rw [g1 i hi, gT i hi, abs_zero]; norm_num
  · rw [xt]; exact (fol_iff hn c1).1 hg
  · show alt (callL n8) = alt (endl n8)
    rw [alt_zero (by show 2 % 2 = 0; rfl), alt_zero (by rfl)]
  · rw [xt]
    refine ⟨callL n8, (⟨1, by omega⟩ : Fin n), memL (callL n8) ⟨by show 1 ≤ 2; omega, by show 2 * 2 < n; omega⟩, memL (⟨1, by omega⟩ : Fin n) (by simp only; omega), ?_⟩
    show alt (callL n8) ≠ alt (⟨1, by omega⟩ : Fin n)
    rw [alt_zero (by show 2 % 2 = 0; rfl), alt_one (by rfl)]; decide
  · show _ = row 0 (palette alt).card
    rw [alt_card n8]
  · show _ ≤ rowOf alt 0 i + 1 / 2
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [(alt_row n8).1 h]; norm_num
    · rw [(alt_row n8).2 h]; norm_num
  · rw [xt, yt, eR1, eRT]
    unfold partWay row; simp only; norm_num; linarith

/-- **`over_of_strip` ends that start**: its hypotheses are not empty. -/
theorem strip_ends {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (dive0 n) (dive0_cells n8 hodd)) (t u : ℕ),
    EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (dive0 n) (dive0_cells n8 hodd)).1 r ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, ⟨hr, D, -⟩, ⟨nl, hL, no, -⟩, -, g, g', S⟩ := strip_run n8 hodd hδ
  have hF := (framed_points (by omega : 5 ≤ n) (dive0_cells n8 hodd)).isFrame
  obtain ⟨H, hH⟩ : ∃ H : ℝ, SevenLooseBreak.Low r 1 0 H (endl n8) (endr n8) := low_ex
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 6 * (palette (alt : Fin n → Fin 2)).card + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 8 * (palette (alt : Fin n → Fin 2)).card + 10) / (δ / 1))
  have hδ1 : 0 < δ / 1 := by rwa [div_one]
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 _ t
  obtain ⟨u, -, hu⟩ := SevenLastHomeStrip.over_of_strip D n8 hF hH ((div_le_iff₀ hδ1).1 hN) ((div_le_iff₀ hδ1).1 hJ) S hE
  exact ⟨r, t, u, hr, nl, hL, no, not_le.1 fun h => no u h hu, hu⟩

end run

end SevenLastHomeJoin
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
