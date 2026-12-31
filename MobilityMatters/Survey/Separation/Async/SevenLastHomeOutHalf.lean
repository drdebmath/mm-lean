module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutServed

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Dip`, and leaders that are `Apart`

Hub task 7890, after 7876 (`SevenLastHomeOutServed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task, `Dip`, and item (3), leaders that are `Apart`, are reduced to one condition on one state, `Reunion`, as long as no leader is
inside.  Item (1), `HalfServed`, is not reduced: no progress.

The words of `SevenLastHomeOutServed.lean` are used: *homecoming* (`HomeX`), *home line*, *end*, `Beneath`, `Below`, *good view* (`Snd`), `HalfHolds` (a half holds `H`, with any colours), `Dip` (a leader with a half of one colour looks strictly below `H` and has a good view).  The
leaders are **`Apart`** if they share a colour that no follower has.  A *final view* (`SeesFinal`) is a good view that reads a final phase; the other good views read a service.  *Inside* is the side of a base column towards the other base.

## Results

1. **`low_apart`**, for `Dip`: a leader is `Beneath` its home line with its target `Below`, and its half holds `H`.  Then the start is over in time, or the leaders are `Apart`.  Nothing is asked of the other leader, which may be inside or above `H`, nor of the heights and the
   old targets of the other followers.  So a `Dip` that comes from such a state matters only if the leaders are `Apart` (`dip_apart`).  The clause of `sunk_of` of 7876 on `Apart` asked for a `Level` state; this is not needed (the number of epochs is another one).
2. **`apart_ends`** and **`apart_reunion`**, for `Apart`: no leader is inside, neither with its place nor with its target (`Free`).  Then the start is over in time, or a **`Reunion`** comes, with no leader inside: a homecoming on some height `X`; or a leader looks and reads a service on `X`, both
   leaders are exactly at their ends `(b, X)`, `(b', X)`, each follower is on `X` or on its own row under `X`, and *some robot has a target that is not its place*.  Nothing is asked of the state at the start: not `Level`, no height, no follower at rest, and no `Dip`.
3. **`sunk_reunion`** puts 1 and 2 together: in the state of 1, with the other leader not inside, over in time or a `Reunion`.
4. **The residual** (`over_or_homeHalf`, for case B with both leaders home): `HomeHalf` is `HomeServed` of 7876 with 1 and 2 added for both leaders at every state.  `HomeServed` is a field of it (`HomeHalf.served`), so it is not larger.

## Why

* **Each colour occurs among the followers, or the leaders are `Apart`** (`all_or_apart`, 7864).  In the first case the middle one of three followers of one colour is exactly on its row in every final view, which fixes the height that is read.  A leader that is inside goes, in a final view, to a point on
  a ray from a base to a signal point; the slopes of these rays are bounded by a number `steep n κ` (`tan_le_steep`).  So the height of a target less `steep` times its distance outside is a potential that no good look raises (`Sinks1.look`) and each bad look lowers by a least move
  (`potS_drop`); it is bounded below, and the epochs are counted (`Sinks1.count`).
* **`Apart`, and no homecoming nor service read by a leader** (`Dark`).  A follower that looks stays at its height, or it takes the colour of the leaders for its own (`look_apart`); then all other followers were exactly on their rows, and after such a mistake no other follower makes one (`After.only`).
  So after some epochs all followers rest (`apart_ends`).  A final view of a leader then has all followers on their rows but for one at most (`off_one`); if one is off, the other leader has no good view and ends the start (`still_ends`).  If all are on their rows under
  one height `Z`, the target of each leader comes down to `Z` or lower (`cap_comes`), and then the two leaders meet a final phase that fits their places, or one goes below all rows or outside (`Lost`) and ends the start (`rows_ends`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader
is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base
columns at `t`).  *Sinking* is `S : HalfHolds` for the half of `l`, `hp : Beneath` (place of `l`), `hz : Below` (target of `l`), all at `s`.  *Apart* is `A : Apart`, *Free* is `F : Free` at `s`, *Dark* is `K : Dark` from `s` to `T`.  `hE` gives the number of epochs in the last
column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeHalf`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeHalf` for one of the two leaders; `allEpochs`, then `halfEpochs` |
| `sunkHalf_of` | Open, Eight, Low, `hE` | PROVED: `SunkHalf`; `halfEpochs` |
| **`sunk_reunion`** | Open, Eight, Low, Sinking, `hp'`, `hz'` (place and target of `l'` not inside), `hE` | PROVED: a `Reunion`; `halfEpochs` |
| **`low_apart`** | Open, Eight, Low, Sinking, `hE` | PROVED: `Apart`; `goneEpochs + lowEpochs` |
| `dip_apart` | Open, Eight, Low, Sinking, `hE` | PROVED: `Apart`, and a `Dip` comes; `goneEpochs + lowEpochs` |
| **`apart_ends`** | Open, Eight, Low, Apart, Free, Dark, `hE` | PROVED: contradiction; `apartEpochs` |
| **`apart_reunion`** | Open, Eight, Low, Apart, Free, `hE` | PROVED: a `Reunion`; `apartEpochs` |
| `still_ends` | Open, Eight, Low, Apart, Free, Dark, `R` (each follower rests at one height from `s` to `T`), `hE` | PROVED: contradiction; `stillEpochs` |
| `rows_ends` | Open, Eight, Low, Apart, Free, Dark, `R : Rows` (all followers rest on their rows under `Z`), `hE` | PROVED: contradiction; `rowsEpochs` |
| `wrong_ends` | Open, Eight, Low, Apart, Free, Dark, `hi` (`i` is a follower), `oth` (all other followers rest on their rows under `X`), `own` (`i` is within `1/4` of the row of the leaders, place and target), `hE` | PROVED: contradiction; `blindEpochs` |
| `lost_ends` | Open, Eight, Low, Apart, Dark, `R : Rows`, `h : Lost` (target of `l'`), `hE` | PROVED: contradiction; `1 + blindEpochs` |
| `look_apart` | Open, `ht : t ≤ T`, Apart, `N : Free` at `t`, `hi` (`i` is a follower), `hl : Looks` | PROVED: the height of the target is the height of the place, or `Errs` |
| `reunion_of` | Open, `ht : t ≤ T`, Apart, Free at `t`, `hp : Leads`, `hl : Looks`, `hS : Snd`, `hF` (not `SeesFinal`) | PROVED: a `Reunion` at `t` |
| `Sinks1.count` | Eight, Open, `C : Trio`, `Mg : Middle`, `hP` (each colour occurs among the followers), `hB0 : 0 ≤ B`, `hR` (the bound `Rel` for both leaders), `hN`, `eM : M = steep`, `Sinks1` at `s`, a leader `l'` outside has its target outside, the sum of the potentials, the epochs | PROVED: contradiction |
| the other theorems | as in their statements | PROVED: helpers |
| `Reunion`, `SunkHalf`, `HomeHalf`, `Free`, `Dark`, `Rows`, `Lost`, `Errs`, `After`, `Sinks1`, `potS`, `steep`, `steepMoves`, `leadRow`, `floor`, `lowEpochs`, `blindEpochs`, `rowsEpochs`, `stillEpochs`, `apartEpochs`, `halfEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  The count in `Sinks1.count` follows `SevenLastHomeOutHalfway.Kept.count`; the accepted file is not changed.

**Not covered here.**

* **`HalfServed`**, item (1), with `l` anywhere: no progress, taken over as it is.
* **`Reunion`**, what is left of items (2) and (3) with no leader inside: nothing is proved from there on, and it is not shown that it occurs.
* **Leaders that are `Apart` with one of them inside**, with its place or its target: nothing is proved; so a `Dip` with the other leader inside is closed only if the leaders are not `Apart`.
* **Whether a `Dip` occurs at all** is not settled: neither a run that reaches it is given, nor a proof that there is none.  A `Dip` that does not come from a state as in 1 is not treated by itself.
* **`GoodOld`** and **`Swing`**: taken over; 1 and 2 apply at such a state only if their hypotheses hold there.
* **`Meets` with too few followers at rest on `H`**: two colours or more, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour without a `Pair`.
* **`Meets` with the leader `l` inside, or above `H`, or with a target above `H`**, but for what `pair_ends` closes.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeHalf` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* Whether `HomeHalf` occurs, and whether it is strictly smaller than `HomeServed`, is not proved.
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

namespace SevenLastHomeOutHalf

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_end)
open SevenLastFalls (Views)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeStrip (Reads pot pot_drop pot_end)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (goneEpochs look_out)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (InHalf Middle Apart final_descend out_mix all_or_apart)
open SevenLastHomeOutServed

section numbers

variable {n κ k : ℕ} {β u Ξ : ℝ}

/-- **A bound for the slope of all rays** from a base to the signal points, for `n` robots and `κ` colours: one more than the sum of `|tan|` over all signal angles. -/
def steep (n κ : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (κ + 1), (|Real.tan (ang n κ (half n) ((i : ℝ) - half n) k)| + |Real.tan (ang n κ (-half n) ((i : ℝ) - half n) k)|)

theorem one_le_steep (n κ : ℕ) : 1 ≤ steep n κ := by
  unfold steep
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem tan_le_steep (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (hk : k ≤ κ) : |Real.tan (ang n κ β u k)| ≤ steep n κ := by
  obtain ⟨j, hj, rfl⟩ := hu
  have h1 : |Real.tan (ang n κ β ((j : ℝ) - half n) k)| ≤ |Real.tan (ang n κ (half n) ((j : ℝ) - half n) k)| + |Real.tan (ang n κ (-half n) ((j : ℝ) - half n) k)| := by
    rcases (base_even ho).1 hb with rfl | rfl
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have h2 := Finset.single_le_sum (f := fun k => |Real.tan (ang n κ (half n) ((j : ℝ) - half n) k)| + |Real.tan (ang n κ (-half n) ((j : ℝ) - half n) k)|)
    (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.2 (by omega : k < κ + 1))
  have h3 := Finset.single_le_sum (f := fun i : ℕ => ∑ k ∈ Finset.range (κ + 1), (|Real.tan (ang n κ (half n) ((i : ℝ) - half n) k)| + |Real.tan (ang n κ (-half n) ((i : ℝ) - half n) k)|))
    (fun i _ => Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.2 hj)
  unfold steep
  linarith

/-- **A signal point is at most `steep` times as deep under the level as it is inside.** -/
theorem sig_steep (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : OnCol n u) (own : Own β u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ κ) :
    Ξ - (sig n κ β Ξ u k).2 ≤ steep n κ * -offs β (sig n κ β Ξ u k).1 := by
  have hs := (SevenRowGroups.sig_point (Ξ := Ξ) hn ho hb hu own hf k1 k2).1
  have b0 := SevenRowGroups.ne_zero hn ho hb
  have ht := tan_le_steep (κ := κ) ho hb hu k2
  generalize ha : ang n κ β u k = a at ht
  have e1 : offs β (sig n κ β Ξ u k).1 = Real.sign β * (Real.sign (u - β) * (Real.cos a / 3)) := by unfold offs sig; rw [ite_eq_right b0, ha]; ring
  have e2 : Ξ - (sig n κ β Ξ u k).2 = Real.sin a / 3 := by unfold sig; rw [ha]; ring
  rw [e1] at hs
  have hc : Real.cos a ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have e3 : -(Real.sign β * (Real.sign (u - β) * (Real.cos a / 3))) = |Real.cos a| / 3 := by
    rw [← abs_of_neg hs, abs_mul, abs_mul, abs_div]
    have s1 : |Real.sign β| = 1 := by rcases sign_cases b0 with h | h <;> rw [h] <;> norm_num
    have s2 : |Real.sign (u - β)| = 1 := by
      have : u - β ≠ 0 := fun h => by rw [h, Real.sign_zero] at hs; norm_num at hs
      rcases sign_cases this with h | h <;> rw [h] <;> norm_num
    rw [s1, s2]; norm_num
  rw [e1, e2, e3]
  have h1 : Real.sin a ≤ |Real.tan a| * |Real.cos a| := by rw [← abs_mul, Real.tan_mul_cos hc]; exact le_abs_self _
  nlinarith [abs_nonneg (Real.cos a), mul_le_mul_of_nonneg_right ht (abs_nonneg (Real.cos a))]

end numbers

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β M : ℝ} {a : Fin w.1.m}

/-! ## 1. A leader below its home line, beside a half of one colour -/

/-- **`l` is `Below` its home line, place and target, and its half holds `H`**; if `l` is outside, so is its target. -/
structure Sinks1 (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (g k q : Fin w.1.n) (t : ℕ) : Prop where
  holds : Holds r α c H g k q t
  place : Below b H (plc r α c t l)
  aim : Below b H (tgt r α c t l)
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1

theorem middle_of (C : Trio r α c b g k q) (eq : w.1.col q = w.1.col g) : Middle r α c b g := by
  obtain ⟨⟨ck, cq⟩, d1, d2⟩ := C.kind.resolve_left fun h => h.1 eq
  exact ⟨k, q, ⟨⟨C.foll.2.1, C.own.2.1⟩, ck⟩, ⟨⟨C.foll.2.2, C.own.2.2⟩, cq⟩, d1, d2⟩

/-- `g` is exactly on its row in every final view. -/
theorem middle_final (D : Duo r α c e b b' l l') (hg : InHalf r α c b g) (M : Middle r α c b g) (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : gap w.1.col (plc r α c t) Z g = 0 := by
  by_contra hne
  obtain ⟨β', q, hq, -, hcl, -⟩ := SevenSeenInside.final_off hF (D.inner t hg.1) (ne_of tm (D.inner t hg.1).foll hp) fun h => hne (by rw [← lev_gap, h, sub_self])
  obtain ⟨h, m, hc, d⟩ := M.closer D tm hg hq
  exact absurd (hcl h (ne_of tm (D.inner t m.1).foll hp) (D.inner t m.1) hc) (not_le.2 d)

/-- **Every good view is a final view**, whoever looks: a service has `l` exactly on its level, and that is not under `g`.  And `l` is on its base column. -/
theorem Sinks1.view (S : Sinks1 r α c b l H g k q t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    SeesFinal r α c t p ∧ (plc r α c t l).1 = b ∧ (plc r α c t l).2 < H := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z S.place.1
  have home : (plc r α c t l).1 = b := offs_inj D.b0 (o.trans (offs_base D.b0).symm)
  have low := S.place.lt o
  obtain ⟨a, ha, -, Ξ, hI | hF⟩ := hS
  · exfalso
    have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have gH := S.holds.1.1
    have hrow := rowOf_le w.1.col Ξ g
    have le : H ≤ Ξ := by rcases (Sv.foll g (D.inner t hg).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
    linarith
  · exact ⟨⟨a, ha, Ξ, hF⟩, home, low⟩

/-- **A final view of a leader off its base column**: it goes towards `(β, Z)`, and it stood on a ray to a signal point. -/
theorem inside_look (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hW : ¬ ∃ H, WaitX (plc r α c t) H) (inn : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1) (ha : a ∈ palette w.1.col)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) (h0 : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Z f = 0) (hx : (plc r α c t p).1 ≠ β) :
    (∃ s, 0 ≤ s ∧ s ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) (β, Z) s) ∧ Z - (plc r α c t p).2 ≤ steep w.1.n (palette w.1.col).card * -offs β (plc r α c t p).1 := by
  have b0 := SevenRowGroups.ne_zero D.n5 D.even hp.1
  refine ⟨?_, ?_⟩
  · obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even hp (D.look hl).2.2 hH hW inn ha hF h0
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨s, s0, s1, by rw [ez, h]⟩
    · exact absurd h hx
  · rcases hF.2 β hp.1 (plc r α c t p, if p = p then a else w.1.col p) (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact absurd h hx
    · exact absurd (congrArg Prod.fst h) hx
    · exact absurd h hx
    · rcases h with h | ⟨v, hv, hf, own, ⟨s, s0, s1, e1, e2⟩, -⟩
      · exact absurd (congrArg Prod.fst h) hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have hf : Foll w.1.n (plc r α c t j).1 := hf
      have own : Own β (plc r α c t j).1 := own
      have hc : (if j = p then a else w.1.col j) ∈ palette w.1.col := by split_ifs; exacts [ha, mem_palette w.1.col j]
      have key := sig_steep (Ξ := Z) D.n5 D.even hp.1 (tm.onCol hf) own hf (rk_pos hc) (rk_le (palette w.1.col) (if j = p then a else w.1.col j))
      have e1 : (plc r α c t p).1 - β = s * ((sig w.1.n (palette w.1.col).card β Z (plc r α c t j).1 (rk (palette w.1.col) (if j = p then a else w.1.col j))).1 - β) := e1
      have e2 : (plc r α c t p).2 - Z = s * ((sig w.1.n (palette w.1.col).card β Z (plc r α c t j).1 (rk (palette w.1.col) (if j = p then a else w.1.col j))).2 - Z) := e2
      generalize sig w.1.n (palette w.1.col).card β Z (plc r α c t j).1 (rk (palette w.1.col) (if j = p then a else w.1.col j)) = m at key e1 e2
      have e3 : offs β (plc r α c t p).1 = s * offs β m.1 := by unfold offs; rw [ite_eq_right b0, ite_eq_right b0, e1]; ring
      rw [e3]
      nlinarith [mul_le_mul_of_nonneg_left key s0]
    · exact absurd h hx

/-- **The potential of a leader with the slope `M`**: the height of its target, less `M` times how far this is outside. -/
def potS (r : SepERun (axesAt δ) program w.1 w.junk) (α c M β : ℝ) (p : Fin w.1.n) (t : ℕ) : ℝ := (tgt r α c t p).2 - M * offs β (tgt r α c t p).1

/-- **A good look of a leader does not raise its potential**, if each colour occurs among the followers; its target is not outside, and from its base column it goes down or stays. -/
theorem Sinks1.look (S : Sinks1 r α c b l H g k q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : InHalf r α c b g) (Mg : Middle r α c b g)
    (hP : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) :
    offs β (tgt r α c (t + 1) p).1 ≤ 0 ∧ potS r α c (steep w.1.n (palette w.1.col).card) β p (t + 1) ≤ potS r α c (steep w.1.n (palette w.1.col).card) β p t ∧
      ((plc r α c t p).1 = β → (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2) := by
  have D := O.duo
  have b0 := SevenRowGroups.ne_zero D.n5 D.even hp.1
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨⟨a, ha, Z, hF⟩, -⟩ := S.view D hg.1 hp hS
  have g0 := middle_final D hg Mg tm hp hF
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := S.place.no_home D.symm hg.1 S.holds.1.1
  have zp : offs β (plc r α c t p).1 ≤ 0 := by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have inn : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  have h0 : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Z f = 0 := ⟨g, (D.inner t hg.1).foll, g0⟩
  have e0 := (D.look hl).1
  unfold potS
  rw [e0]
  by_cases hx : (plc r α c t p).1 = β
  · obtain ⟨h1, h2⟩ := final_descend tm D.even (fun a ha => (hP a ha).imp fun f h => ⟨D.inner t h.1, h.2⟩) hp (D.look hl).2.2 hH (O.no_wait ht) inn ha hF h0 hx
    rw [h1, hx, offs_base b0]
    exact ⟨le_rfl, by linarith, fun _ => ⟨rfl, h2⟩⟩
  · obtain ⟨⟨s, s0, s1, es⟩, h2⟩ := inside_look tm D hp hl hH (O.no_wait ht) inn ha hF h0 hx
    have o1 : offs β (tgt r α c (t + 1) p).1 = offs β (plc r α c t p).1 + s * (offs β β - offs β (plc r α c t p).1) := by rw [es]; exact offs_mix b0 _ _ _
    have o2 : (tgt r α c (t + 1) p).2 = (plc r α c t p).2 + s * (Z - (plc r α c t p).2) := by rw [es]; rfl
    rw [offs_base b0] at o1
    rw [o1, o2]
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 zp)], ?_, fun h => absurd h hx⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 s0]

/-- **`Sinks1` lasts**, if each colour occurs among the followers. -/
theorem Sinks1.next (S : Sinks1 r α c b l H g k q t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Trio r α c b g k q) (Mg : Middle r α c b g)
    (hP : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a) : Sinks1 r α c b l H g k q (t + 1) := by
  have D := O.duo
  have hh := S.holds.next C O.symm ht S.place.1
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have k1 : (plc r α c (t + 1) l).1 = (plc r α c t l).1 + β * ((tgt r α c t l).1 - (plc r α c t l).1) := by rw [e1]; rfl
    refine ⟨hh, by rw [e1]; exact S.place.mix D.b0 S.aim b0 b1, by rw [e2]; exact S.aim, ?_⟩
    rw [e2, k1]; exact out_mix D.b0 b0 b1 S.out
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨-, home, low⟩ := S.view D C.foll.1 (D.lead t) hS
    obtain ⟨h1, h2⟩ := (S.look O ht ⟨C.foll.1, C.own.1⟩ Mg hP (D.lead t) hl hS).2.2 home
    have o := offs_base D.b0
    refine ⟨hh, by rw [e1]; exact S.place, ⟨by rw [h1, o], .inl ?_⟩, fun h => ?_⟩
    · rw [h1, o, min_eq_right (by norm_num)]; linarith
    · rw [e1, home, o] at h; exact absurd h (lt_irrefl _)
  · have hH := S.place.no_home D.symm C.foll.1 S.holds.1.1
    obtain ⟨m1, -⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
    refine ⟨hh, by rw [e1]; exact S.place, ?_, fun h => by rw [e1] at h; exact (lt_min (by norm_num) h).trans_le m1⟩
    rcases look_out O.symm ht hl hH hS C.foll.1 S.holds.1.1 S.place.1 S.place.beneath.2 with k | ⟨k1, k2, k3⟩
    · exact .of_past k
    · rcases S.place.1.eq_or_lt with z | z
      · have := S.place.lt z.symm
        refine ⟨by rw [k1]; exact S.place.1, .inl ?_⟩
        rw [k1, ← z, min_eq_right (by norm_num)]; linarith
      · rw [k3 z]; exact e0 ▸ S.aim

/-- One event of the other leader: if it is outside, its target is and stays outside. -/
theorem Sinks1.other (S : Sinks1 r α c b l H g k q t) (O : Opn r α c e b b' l l' T) (hg : Fo r α c g)
    (h : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1) : 0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
    rw [e2, k1]; exact out_mix D.b0' b0 b1 h
  · rw [e1]
    intro o
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · exact absurd o (not_lt.2 (in_of_snd D hS).2)
    · exact (lt_min (by norm_num) o).trans_le (D.bad_mono hl ⟨S.place.no_home D.symm hg S.holds.1.1, hS⟩).1

/-! ## 2. The count of the bad looks -/

/-- A bad look lowers the potential with the slope `M ≥ 1` as it does with the slope `1`. -/
theorem potS_drop (D : Duo r α c e b b' l l') (hM : 1 ≤ M) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (h : offs b' (tgt r α c t l').1 ≤ 0) (hd : pot r α c b' l' (t + 1) ≤ pot r α c b' l' t - δ / α) : potS r α c M b' l' (t + 1) ≤ potS r α c M b' l' t - δ / α := by
  obtain ⟨m1, -⟩ := D.bad_mono hl ⟨hH, hS⟩
  have e0 := (D.look hl).1
  unfold pot at hd
  unfold potS
  rw [e0] at h hd ⊢
  rw [min_eq_right (h.trans (by norm_num))] at m1
  nlinarith [mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 m1)]

theorem pot_le (hM : 1 ≤ M) (h : offs β (tgt r α c t p).1 ≤ 0) : pot r α c β p t ≤ potS r α c M β p t := by
  unfold pot potS
  nlinarith [mul_nonneg (sub_nonneg.2 hM) (neg_nonneg.2 h)]

/-- **From `Sinks1` an open run has fewer than `43 k · size + N + 4` epochs**, if the potentials of the two leaders are together at most `k` least moves above twice the height `κ + 1` below `H`.  Nothing is asked of the heights of the followers nor of the
other leader, which may be inside.  (The count is that of `SevenLastHomeOutHalfway.Kept.count`.) -/
theorem Sinks1.count (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (C : Trio r α c b g k q) (Mg : Middle r α c b g) (hP : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a)
    (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (eM : M = steep w.1.n (palette w.1.col).card) : ∀ (m s : ℕ), Sinks1 r α c b l H g k q s → (0 < offs b' (plc r α c s l').1 → 0 < offs b' (tgt r α c s l').1) →
    potS r α c M b l s + potS r α c M b' l' s ≤ 2 * (H - (palette w.1.col).card - 1) + m * (δ / α) →
    r.EpochsBetween (m * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) s T → False := by
  have D := O.duo
  have hg := C.foll.1
  have hg' : InHalf r α c b g := ⟨C.foll.1, C.own.1⟩
  have hM : 1 ≤ M := eM ▸ one_le_steep _ _
  have hR' : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l' t ∧ SevenLooseBreak.Rel r α c B l t := fun t ht => (hR t ht).symm
  have und : ∀ {s}, Sinks1 r α c b l H g k q s → (0 < offs b' (plc r α c s l').1 → 0 < offs b' (tgt r α c s l').1) → ∀ t, s ≤ t → t ≤ T →
      Sinks1 r α c b l H g k q t ∧ (0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1) := by
    intro s S o t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, o⟩
    | succ t ht ih =>
      intro h
      obtain ⟨S', o'⟩ := ih (by omega)
      exact ⟨S'.next O (by omega) C Mg hP, S'.other O hg o'⟩
  have calm0 : ∀ {t}, Sinks1 r α c b l H g k q t → ¬ ∃ H, HomeX (plc r α c t) H := fun S => S.place.no_home D.symm hg S.holds.1.1
  have stop : ∀ {s}, Sinks1 r α c b l H g k q s → (0 < offs b' (plc r α c s l').1 → 0 < offs b' (tgt r α c s l').1) → r.EpochsBetween (N + 2 + 1) s T →
      ((0 < offs b (tgt r α c s l).1 ∨ pot r α c b l s ≤ H - (palette w.1.col).card - 1) ∨ (0 < offs b' (tgt r α c s l').1 ∨ pot r α c b' l' s ≤ H - (palette w.1.col).card - 1)) → False :=
    fun {s} S o E h => by
      have c1 : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ m1 m2 => calm0 (und S o τ m1 m2).1
      have c2 : ∀ τ, s ≤ τ → τ ≤ T → H ≤ (plc r α c τ g).2 ∧ H ≤ (tgt r α c τ g).2 := fun τ m1 m2 => by
        obtain ⟨h1, h2⟩ := (und S o τ m1 m2).1.holds.1
        exact ⟨h1.ge, h2.ge⟩
      rcases h with h | h
      · exact pot_end O.symm hB0 hR' hN hg c1 c2 h E
      · exact pot_end O hB0 hR hN hg c1 c2 h E
  intro m
  induction m with
  | zero =>
    intro s S o h E
    refine stop S o (epochs_fewer E (by omega)) ?_
    by_contra hn
    simp only [not_or, not_lt, not_le] at hn
    have h1 := pot_le (r := r) (α := α) (c := c) hM hn.1.1
    have h2 := pot_le (r := r) (α := α) (c := c) hM hn.2.1
    push_cast at h
    linarith [hn.1.2, hn.2.2]
  | succ m ih =>
    intro s S o h E
    by_cases h1 : 0 < offs b (tgt r α c s l).1
    · exact stop S o (epochs_fewer E (by omega)) (.inl (.inl h1))
    by_cases h1' : 0 < offs b' (tgt r α c s l').1
    · exact stop S o (epochs_fewer E (by omega)) (.inr (.inl h1'))
    rw [show (m + 1) * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1) = 43 * SevenStartEnds.size δ w.1 + (m * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) by ring] at E
    obtain ⟨u, E1, E2⟩ := epochs_add _ E
    have hsu := epochs_le E1
    have huT := epochs_le E2
    -- one event in which the leader `p` has no bad look
    have keep : ∀ {t β p}, t ≤ T → Sinks1 r α c b l H g k q t → Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0 → (r.Looks t p → Snd w.1.col (plc r α c t) p) →
        offs β (tgt r α c (t + 1) p).1 ≤ 0 ∧ potS r α c M β p (t + 1) ≤ potS r α c M β p t := by
      intro t β p ht S hp h good
      rcases D.one t p with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
      · unfold potS; rw [e2]; exact ⟨h, le_rfl⟩
      · obtain ⟨a1, a2, -⟩ := S.look O ht hg' Mg hP hp hl (good hl)
        exact ⟨a1, eM ▸ a2⟩
    have calm : ∀ v, s ≤ v → v ≤ u → (∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p) →
        (offs b (tgt r α c v l).1 ≤ 0 ∧ potS r α c M b l v ≤ potS r α c M b l s) ∧ (offs b' (tgt r α c v l').1 ≤ 0 ∧ potS r α c M b' l' v ≤ potS r α c M b' l' s) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ _ => ⟨⟨not_lt.1 h1, le_rfl⟩, not_lt.1 h1', le_rfl⟩
      | succ v hv iv =>
        intro h2 G
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := iv (by omega) fun τ m1 m2 => G τ m1 (by omega)
        obtain ⟨Sv, -⟩ := und S o v hv (by omega)
        obtain ⟨c1, c2⟩ := keep (by omega) Sv (D.lead v) a1 (G v hv (by omega) b l (D.lead v))
        obtain ⟨c3, c4⟩ := keep (by omega) Sv (D.lead' v) a3 (G v hv (by omega) b' l' (D.lead' v))
        exact ⟨⟨c1, c2.trans a2⟩, c3, c4.trans a4⟩
    by_cases bad : ∃ v, s ≤ v ∧ v < u ∧ ∃ β p, Leads (plc r α c v) β p ∧ r.Looks v p ∧ ¬ Snd w.1.col (plc r α c v) p
    · obtain ⟨v1, v2, β, p, hp, hl, hS⟩ := Nat.find_spec bad
      have mn := fun τ (h : τ < Nat.find bad) => Nat.find_min bad h
      generalize Nat.find bad = v at v1 v2 hp hl hS mn
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := calm v v1 v2.le fun τ m1 m2 β p hp hl => by_contra fun h => mn τ m2 ⟨m1, by omega, β, p, hp, hl, h⟩
      obtain ⟨Sv, -⟩ := und S o v v1 (by omega)
      obtain ⟨S1, o1⟩ := und S o (v + 1) (by omega) (by omega)
      have hy : (plc r α c v g).2 ≤ H + 1 := by linarith [Sv.holds.1.1]
      have E3 := epochs_earlier (by omega : v + 1 ≤ u) E2
      have E4 : r.EpochsBetween (N + 2 + 1) (v + 1) T := epochs_fewer E3 (by omega)
      have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead v).1 (D.lead' v).1 (D.lead v).2 (h ▸ (D.lead' v).2))
      have other : ∀ q, q ≠ p → tgt r α c (v + 1) q = tgt r α c v q := fun q hq => by
        rcases D.one v q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
        · exact e2
        · exact absurd (SevenNoSink.looks_same hl' hl) hq
      push_cast at h
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pot_drop (g := g) O.symm hB0 hR' hN hl (calm0 Sv) hS (D.inner v hg) hy a1 E4 with h2 | h2
        · refine ih (v + 1) S1 o1 ?_ E3
          have h3 := potS_drop D.symm hM hl (calm0 Sv) hS a1 h2
          have : potS r α c M b' l' (v + 1) = potS r α c M b' l' v := by unfold potS; rw [other l' ll.symm]
          linarith
        · exact stop S1 o1 E4 (.inl (.inr h2))
      · rcases pot_drop (g := g) O hB0 hR hN hl (calm0 Sv) hS (D.inner v hg) hy a3 E4 with h2 | h2
        · refine ih (v + 1) S1 o1 ?_ E3
          have h3 := potS_drop D hM hl (calm0 Sv) hS a3 h2
          have : potS r α c M b l (v + 1) = potS r α c M b l v := by unfold potS; rw [other l ll]
          linarith
        · exact stop S1 o1 E4 (.inr (.inr h2))
    · -- a long stretch with good looks only
      have G : ∀ τ, s ≤ τ → τ < u → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := fun τ m1 m2 β p hp hl => by_contra fun h => bad ⟨τ, m1, m2, β, p, hp, hl, h⟩
      have ins : ∀ τ, s ≤ τ → τ ≤ u → (offs b (tgt r α c τ l).1 ≤ 0 ∧ offs b' (tgt r α c τ l').1 ≤ 0) ∧ offs b (plc r α c τ l).1 ≤ 0 ∧ offs b' (plc r α c τ l').1 ≤ 0 := fun τ m1 m2 => by
        obtain ⟨⟨a1, -⟩, a3, -⟩ := calm τ m1 m2 fun σ k1 k2 => G σ k1 (by omega)
        obtain ⟨Sτ, oτ⟩ := und S o τ m1 (by omega)
        exact ⟨⟨a1, a3⟩, not_lt.1 fun h => absurd (Sτ.out h) (not_lt.2 a1), not_lt.1 fun h => absurd (oτ h) (not_lt.2 a3)⟩
      obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E1
        (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact G τ m1 m2 β q hp hl)))
        (fun τ m1 m2 β p hp => by
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ins τ m1 m2
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨not_out D.b0 a3, not_out D.b0 a1⟩, ⟨not_out D.b0' a4, not_out D.b0' a2⟩])
        (fun τ m1 m2 β p hp hl => ((und S o τ m1 (by omega)).1.view D hg hp (G τ m1 m2 β p hp hl)).1)
      exact O.opn x (by omega) hO

/-- The least moves that the slope of the rays costs. -/
def steepMoves (n κ : ℕ) (ρ : ℝ) : ℕ := ⌈steep n κ / 3 / ρ⌉₊

/-- The epochs of `low_apart`; `S` is `SevenStartEnds.size`, `m` is `steepMoves`. -/
@[irreducible] def lowEpochs (J N S m : ℕ) : ℕ := 1 + (1 + ((J + m) * (43 * S) + (N + 2 + 1 + 1)))

/-- **A leader with its target below its home line, beside a half of its own that holds `H`**, with one colour or more: over in time, or the leaders are `Apart`.  Nothing is asked of the other leader, which may be inside or above `H`, nor of the
heights and the old targets of the other followers. -/
theorem low_apart (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b H s) (hp : Beneath b H (plc r α c s l)) (hz : Below b H (tgt r α c s l))
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) : Apart r α c l l' := by
  have D := O.duo
  obtain ⟨g, k, q, C, F⟩ := S
  by_cases eq : w.1.col q = w.1.col g
  swap
  · exact (low_ends O.symm hB.symm hN hJ ⟨g, k, q, C, F, eq⟩ hp hz (epochs_fewer hE (Nat.le_add_right _ _))).elim
  refine (all_or_apart D).resolve_left fun hP => ?_
  have hE := epochs_fewer hE (Nat.le_add_left _ _)
  unfold lowEpochs at hE
  have Mg := middle_of C eq
  have hg := C.foll.1
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨u₁, ⟨u₁', E₁, hu₁⟩, hE₁⟩ := epochs_add 1 hE
  have hu₁ : u₁' ≤ u₁ := hu₁
  have T₁ := epochs_le hE₁
  have T₀ := epochs_le hE
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  -- up to the first look of `l`
  obtain ⟨v, v1, v2, v0, v3, v4⟩ := SevenLooseCut.next_look D E l
  have hx : ∃ v, s ≤ v ∧ r.Looks v l := ⟨v, v1, v0⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨m1, m2⟩ : s ≤ m ∧ r.Looks m l := hm ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < m → ¬ r.Looks x l := fun x a1 a2 a3 => Nat.find_min hx (hm ▸ a2) ⟨a1, a3⟩
  have mv : m ≤ v := hm ▸ Nat.find_min' hx ⟨v1, v0⟩
  have first : ∀ τ, s ≤ τ → τ ≤ m → (Beneath b H (plc r α c τ l) ∧ tgt r α c τ l = tgt r α c s l) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, rfl⟩, F⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O.symm (by omega) i1.1⟩
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0 (i2 ▸ hz.beneath) b0 b1, i2⟩
      · exact absurd hl (before τ hτ (by omega))
  obtain ⟨⟨-, m3⟩, m4⟩ := first m m1 le_rfl
  have m5 := (D.look m2).1
  have Sm : Sinks1 r α c b l H g k q m := ⟨m4, by rw [← m5, m3]; exact hz, by rw [m3]; exact hz, fun h => by rw [m5]; exact h⟩
  have run : ∀ τ, m ≤ τ → τ ≤ T → Sinks1 r α c b l H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => Sm
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) C Mg hP
  -- the next look of `l'`
  obtain ⟨y, y1, y2, y0, -⟩ := SevenLooseCut.next_look D E₁ l'
  have Sy := run y (by omega) (by omega)
  have y5 := (D.look y0).1
  have ρ := D.step_pos
  refine Sinks1.count n8 O C Mg hP hB0 hR (by linarith) rfl (J + steepMoves w.1.n (palette w.1.col).card (δ / α)) y Sy (fun h => by rw [y5]; exact h) ?_
    (epochs_earlier (by omega) hE₁)
  have st := one_le_steep w.1.n (palette w.1.col).card
  have k1 : steep w.1.n (palette w.1.col).card / 3 ≤ (steepMoves w.1.n (palette w.1.col).card (δ / α) : ℝ) * (δ / α) := by
    rw [← div_le_iff₀ ρ]; exact Nat.le_ceil _
  have k2 : -(1 / 3) ≤ offs b' (tgt r α c y l').1 := by
    by_contra h
    have h := not_le.1 h
    have hp : Leads (tgt r α c y) b' l' := Settle.same_lead D.n5 (D.cells y) (fun j => ((D.stay y).2 j).2) (D.lead' y)
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (not_out D.b0' (by linarith)))
    rw [offs_end D.b0'] at h
    rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith
  have k3 := (((hR y (by omega)).2 g (D.inner y hg)).2).1
  rw [Sy.holds.1.1] at k3
  have k4 := Sy.aim.beneath
  have k5 := min_le_left (2 / 5) (offs b (tgt r α c y l).1)
  unfold potS
  push_cast
  nlinarith [mul_nonneg (by linarith : 0 ≤ steep w.1.n (palette w.1.col).card) (by linarith : 0 ≤ offs b' (tgt r α c y l').1 + 1 / 3), mul_nonneg (by linarith : 0 ≤ steep w.1.n (palette w.1.col).card) k4.1, k4.2]

/-- **Item (2)**: a leader with its target below its home line, beside a half of its own that holds `H`: over in time, or a `Dip` comes *and* the leaders are `Apart`. -/
theorem dip_apart (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b H s) (hp : Beneath b H (plc r α c s l)) (hz : Below b H (tgt r α c s l))
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) :
    Apart r α c l l' ∧ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Dip r α c b l H τ :=
  ⟨low_apart O n8 hB hN hJ S hp hz hE, dip_of O.symm hB.symm hN hJ S hp hz (epochs_fewer hE (Nat.le_add_right _ _))⟩

/-! ## 3. Leaders that are `Apart`: what a robot can read -/

/-- The row under `X` of the colour that the two leaders share. -/
def leadRow (w : SepWorld) (l : Fin w.1.n) (X : ℝ) : ℝ := row X (rk (palette w.1.col) (w.1.col l))

/-- **From `s` to `T` there is no homecoming, and every good view of a leader is a final view**, so no leader reads a service only. -/
structure Dark (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop where
  home : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H
  view : ∀ τ, s ≤ τ → τ ≤ T → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p → SeesFinal r α c τ p

theorem Dark.mono (h : Dark r α c s T) (a : s ≤ u) (b : T₁ ≤ T) : Dark r α c u T₁ :=
  ⟨fun τ h1 h2 => h.home τ (a.trans h1) (h2.trans b), fun τ h1 h2 => h.view τ (a.trans h1) (h2.trans b)⟩

/-- No leader is inside, neither with its place nor with its target. -/
def Free (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∧ (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1)

theorem Free.symm (h : Free r α c b b' l l' t) : Free r α c b' b l' l t := ⟨h.2, h.1⟩

theorem apart_symm (A : Apart r α c l l') : Apart r α c l' l := ⟨A.1.symm, fun f hf => A.1 ▸ A.2 f hf⟩

theorem lead_col (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) : w.1.col p = w.1.col l := by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [rfl, A.1.symm]

/-- The ranks of two colours differ by one at least. -/
theorem rk_far {a a' : Fin w.1.m} (h : a ∈ palette w.1.col) (h' : a' ∈ palette w.1.col) (ne : a ≠ a') : 1 ≤ |(rk (palette w.1.col) a : ℝ) - rk (palette w.1.col) a'| := by
  by_contra k
  exact ne (SevenLastFalls.rk_close h h' (not_le.1 k))

theorem leadRow_far (A : Apart r α c l l') (hf : Fo r α c f) (X : ℝ) : 1 ≤ |rowOf w.1.col X f - leadRow w l X| := by
  have h := rk_far (mem_palette w.1.col l) (mem_palette w.1.col f) (A.2 f hf).symm
  unfold rowOf leadRow row
  rwa [show X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) - (X - ((rk (palette w.1.col) (w.1.col l) : ℝ) + 1 / 2)) =
    (rk (palette w.1.col) (w.1.col l) : ℝ) - rk (palette w.1.col) (w.1.col f) by ring]

theorem rowOf_sub (X X' : ℝ) (f : Fin w.1.n) : rowOf w.1.col X f - rowOf w.1.col X' f = X - X' := by unfold rowOf row; ring

theorem leadRow_sub (X X' : ℝ) : leadRow w l X - leadRow w l X' = X - X' := by unfold leadRow row; ring

/-- Three different followers of one half, `n ≥ 8`; so there is one that is neither `i` nor `j`, and there are two that are not `j`. -/
theorem third_foll (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (i j : Fin w.1.n) : ∃ f, Fo r α c f ∧ f ≠ i ∧ f ≠ j := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨h1, h2, h3⟩ := C.ne
  by_contra no
  push Not at no
  by_cases gi : g = i
  · have a := no k C.foll.2.1 fun h => h1 (gi.trans h.symm)
    have b := no q C.foll.2.2 fun h => h2 (h.trans gi.symm)
    exact h3 (b.trans a.symm)
  · have a := no g C.foll.1 gi
    by_cases ki : k = i
    · exact h2 ((no q C.foll.2.2 fun h => h3 (h.trans ki.symm)).trans a.symm)
    · exact h1 (a.trans (no k C.foll.2.1 ki).symm)

/-- **A follower that reads a height while the leaders are `Apart` has all other followers exactly on their rows.** -/
theorem view_exact (D : Duo r α c e b b' l l') (A : Apart r α c l l') (V : Views w.1.col (plc r α c t) i a X) (hf : Fo r α c f) (fi : f ≠ i) :
    (plc r α c t f).2 = rowOf w.1.col X f := by
  by_contra h
  obtain ⟨β, p, hp, hc, -⟩ := (V.others f fi (D.inner t hf).foll).2 (sub_ne_zero.2 h)
  exact A.2 f hf (hc.symm.trans (lead_col D A hp))

/-- **A follower mistakes its colour**: it looks, and takes the colour of the leaders for its own. -/
def Errs (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l i : Fin w.1.n) (t : ℕ) (X : ℝ) : Prop :=
  Fo r α c i ∧ r.Looks t i ∧ Views w.1.col (plc r α c t) i (w.1.col l) X

/-- **One look of a follower**, no leader inside and the leaders `Apart`: it stays at its height, or it takes the colour of the leaders for its own and stays within `1/4` of their row. -/
theorem look_apart (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (N : Free r α c b b' l l' t) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ X, Errs r α c l i t X ∧ |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact offs_inj D.b0 ((le_antisymm z N.1.1).trans (offs_base D.b0).symm)
    · exact offs_inj D.b0' ((le_antisymm z' N.2.1).trans (offs_base D.b0').symm)
  rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
  · exact .inl (by rw [h])
  by_cases ha : a = w.1.col l
  · subst ha
    refine .inr ⟨X, ⟨hi, hl, V⟩, V.own.1, ?_⟩
    have h1 := V.own.1
    unfold leadRow
    generalize row X (rk (palette w.1.col) (w.1.col l)) = R at h1 ez ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 hs
    rw [ez, show (plc r α c t i).2 + γ * (R + s - (plc r α c t i).2) - R = ((plc r α c t i).2 - R) + γ * (s - ((plc r α c t i).2 - R)) by ring]
    exact abs_le.2 (SevenLastHomeFew.hull a1 a2 a3 a4 g0 g1)
  · left
    have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
    have h0 : s = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := hs0 h
      exact no β p hp hc
    have h1 : (plc r α c t i).2 - row X (rk (palette w.1.col) a) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
      exact no β p hp hc
    rw [ez, h0]
    linear_combination -γ * h1

/-- **Who is off its row in a final view of the leader `p`** has the colour that `p` takes for its own, is the closest one of this colour to the base of `p`, and is below its row in the half of `p`, above it in the other half. -/
theorem off_lead (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hf : Fo r α c f) (h : (plc r α c t f).2 ≠ rowOf w.1.col X f) :
    w.1.col f = a ∧ (∀ k, Fo r α c k → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β|) ∧
      (((plc r α c t f).2 < rowOf w.1.col X f ∧ Own β (plc r α c t f).1) ∨ (rowOf w.1.col X f < (plc r α c t f).2 ∧ ¬ Own β (plc r α c t f).1)) := by
  have ff := (D.inner t hf).foll
  have hl := lev_gap (col := w.1.col) (x := plc r α c t) (i := f) (Ξ := X)
  unfold gap at hl
  obtain ⟨β', q, hq, hc, hcl, hd⟩ := SevenSeenInside.final_off hF (D.inner t hf) (ne_of tm ff hp) fun h' => h (by rw [h', sub_self] at hl; linarith)
  by_cases qp : q = p
  · subst qp
    rw [ite_eq_left rfl] at hc
    obtain rfl := wide_unique D.n5 hq.1 hp.1 hq.2 hp.2
    exact ⟨hc.symm, fun k hk e => hcl k (ne_of tm (D.inner t hk).foll hp) (D.inner t hk) e, hd.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩⟩
  · rw [ite_eq_right qp, lead_col D A hq] at hc
    exact absurd hc.symm (A.2 f hf)

/-- At most one follower is off its row in a final view of a leader. -/
theorem off_one (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hf : Fo r α c f) (h : (plc r α c t f).2 ≠ rowOf w.1.col X f)
    (hj : Fo r α c j) (h' : (plc r α c t j).2 ≠ rowOf w.1.col X j) : f = j := by
  obtain ⟨c1, d1, -⟩ := off_lead D A tm hp hF hf h
  obtain ⟨c2, d2, -⟩ := off_lead D A tm hp hF hj h'
  exact tm.foll_inj (D.inner t hf).foll (D.inner t hj).foll
    (dist_one D.even hp.1 (tm.onCol (D.inner t hf).foll) (tm.onCol (D.inner t hj).foll) (le_antisymm (d1 j hj (c2.trans c1.symm)) (d2 f hf (c1.trans c2.symm))))

/-- All followers are within `1/4` of their rows in a final view of a leader. -/
theorem near_final (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hf : Fo r α c f) :
    |(plc r α c t f).2 - rowOf w.1.col X f| ≤ 1 / 4 := SevenLastHomeOutFalse.gap_final D hp hF hf

/-! ## 4. Runs without a service: what lasts -/

/-- One event: no leader gets inside. -/
theorem Free.next (N : Free r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (K : Dark r α c t t) :
    Free r α c b b' l l' (t + 1) := by
  have key : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Opn r α c e b b' l l' T → Apart r α c l l' → Free r α c b b' l l' t → 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    intro b b' l l' O A N
    have D := O.duo
    obtain ⟨-, p1, p2⟩ := N
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, p2⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1))
      rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 p2, mul_nonneg (sub_nonneg.2 b1) p1]
    rw [e1]
    refine ⟨p1, ?_⟩
    have hH := K.home t le_rfl le_rfl
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨z, z'⟩ := in_of_snd D hS
      have tm := SevenLastMono.team_in D z z'
      obtain ⟨a, ha, X, hF⟩ := K.view t le_rfl le_rfl b' l' (D.lead' t) hl hS
      have home : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' p1).trans (offs_base D.b0').symm)
      have h0 : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := by
        obtain ⟨f, hf, fl, -⟩ := third_foll D n8 l l
        by_cases h : (plc r α c t f).2 = rowOf w.1.col X f
        · exact ⟨f, (D.inner t hf).foll, sub_eq_zero.2 h⟩
        obtain ⟨j, hj, jf, -⟩ := third_foll D n8 f f
        refine ⟨j, (D.inner t hj).foll, sub_eq_zero.2 ?_⟩
        by_contra h'
        exact jf (off_one D A tm (D.lead' t) hF hj h' hf h)
      obtain ⟨zt, s, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 hH (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [not_out D.b0 z, not_out D.b0' z']) ha hF h0
      have h1 : zt.1 = b' := by rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> [rw [h]; exact h]
      have h2 : (tgt r α c (t + 1) l').1 = b' := by
        rw [ez]; show (plc r α c t l').1 + s * (zt.1 - (plc r α c t l').1) = b'
        rw [h1, home]; ring
      rw [h2, offs_base D.b0']
    · exact (le_min (by norm_num) p1).trans (D.bad_mono hl ⟨hH, hS⟩).1
  exact ⟨key O.symm (apart_symm A) N.symm, key O A N⟩

theorem Free.lasts (N : Free r α c b b' l l' s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (K : Dark r α c s T) :
    ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => N
  | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) n8 A (K.mono ht (by omega))

/-- The epochs in which leaders without a good view end the start. -/
def blindEpochs (J N : ℕ) : ℕ := J + (N + 2 + 1) + 1

/-- **A leader without a good view ends the start**, if some follower rests. -/
theorem blind_any (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : Dark r α c s T) (hg : Fo r α c g) {y : ℝ} (rest : ∀ τ, s ≤ τ → τ ≤ T → At r α c y τ g) (hp : Leads (plc r α c s) β p)
    (bl : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p) (hE : r.EpochsBetween (blindEpochs J N) s T) : False := by
  rcases O.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenLastHomeAlone.blind_over O.symm hB.symm hN hJ hg K.home bl rest hE
  · exact SevenLastHomeAlone.blind_over O hB hN hJ hg K.home bl rest hE

/-- One event of a robot at rest that is not moved by a look. -/
theorem rest_next (D : Duo r α c e b b' l l') {y : ℝ} (h : At r α c y t f) (st : r.Looks t f → (tgt r α c (t + 1) f).2 = (plc r α c t f).2) : At r α c y (t + 1) f := by
  obtain ⟨h1, h2⟩ := h
  rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · unfold At
    rw [e1, e2]
    exact ⟨by show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = y; rw [h1, h2]; ring, h2⟩
  · unfold At
    rw [st hl, e1]; exact ⟨h1, h1⟩

/-- **A follower that no look moves rests after one epoch**, and stays where it is. -/
theorem rest_after (D : Duo r α c e b b' l l') (E : r.EpochsBetween 1 s u) (st : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ f → (tgt r α c (τ + 1) f).2 = (plc r α c τ f).2) :
    ∃ y, ∀ τ, u ≤ τ → τ ≤ T → At r α c y τ f := by
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E f
  refine ⟨(plc r α c v f).2, ?_⟩
  have all : ∀ τ, v + 1 ≤ τ → τ ≤ T → At r α c (plc r α c v f).2 τ f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => ⟨by rw [(D.look v3).2.1], st v v1 (by omega) v3⟩
    | succ τ hτ ih => exact fun h => rest_next D (ih (by omega)) (st τ (by omega) (by omega))
  exact fun τ a1 a2 => all τ (by omega) a2

/-! ## 5. A follower that has mistaken its colour -/

/-- **All followers but `i` are at rest exactly on their rows under `X`, and `i` stays by the row of the leaders**: no leader has a final view, so the start is over in time. -/
theorem wrong_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Dark r α c s T) (hi : Fo r α c i)
    (oth : ∀ j, Fo r α c j → j ≠ i → At r α c (rowOf w.1.col X j) s j) (own : |(plc r α c s i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c s i).2 - leadRow w l X| ≤ 1 / 4)
    (hE : r.EpochsBetween (blindEpochs J N) s T) : False := by
  have D := O.duo
  have FF := F.lasts O n8 A K
  have far := leadRow_far A hi X
  have run : ∀ t, s ≤ t → t ≤ T → (∀ j, Fo r α c j → j ≠ i → At r α c (rowOf w.1.col X j) t j) ∧ |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - leadRow w l X| ≤ 1 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨oth, own⟩
    | succ t ht ih =>
      intro h
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have LA := fun {j} (hj : Fo r α c j) hl => look_apart O (by omega : t ≤ T) A (FF t ht (by omega)) hj hl
      refine ⟨fun j hj ji => rest_next D (h1 j hj ji) fun hl => (LA hj hl).resolve_right ?_, ?_⟩
      · rintro ⟨X', ⟨-, -, V⟩, -⟩
        obtain ⟨f, hf, fi, fj⟩ := third_foll D n8 i j
        have e1 := view_exact D A V hf fj
        rw [(h1 f hf fi).1] at e1
        have e2 := rowOf_sub (w := w) X X' f
        obtain rfl : X = X' := by linarith
        have e3 := view_exact D A V hi (Ne.symm ji)
        rw [e3] at h2
        linarith
      · rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1]
          refine ⟨?_, h3⟩
          obtain ⟨a1, a2⟩ := abs_le.1 h2
          obtain ⟨a3, a4⟩ := abs_le.1 h3
          have := SevenLastHomeFew.hull a1 a2 a3 a4 b0 b1
          show |(plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - _| ≤ 1 / 4
          rw [show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - leadRow w l X =
            ((plc r α c t i).2 - leadRow w l X) + β * (((tgt r α c t i).2 - leadRow w l X) - ((plc r α c t i).2 - leadRow w l X)) by ring]
          exact abs_le.2 this
        · rw [e1]
          refine ⟨h2, ?_⟩
          rcases LA hi hl with h | ⟨X', ⟨-, -, V⟩, -, h⟩
          · rw [h]; exact h2
          · obtain ⟨f, hf, fi, -⟩ := third_foll D n8 i i
            have e1 := view_exact D A V hf fi
            rw [(h1 f hf fi).1] at e1
            have e2 := rowOf_sub (w := w) X X' f
            obtain rfl : X = X' := by linarith
            exact h
  obtain ⟨g, hg, gi, -⟩ := third_foll D n8 i i
  refine blind_any O hB hN hJ K hg (fun τ a1 a2 => (run τ a1 a2).1 g hg gi) (D.lead' s) (fun τ a1 a2 hl hS => ?_) hE
  obtain ⟨h1, h2, -⟩ := run τ a1 a2
  obtain ⟨a, -, X', hF⟩ := K.view τ a1 a2 b' l' (D.lead' τ) hl hS
  have n1 := near_final D (D.lead' τ) hF hg
  have n2 := near_final D (D.lead' τ) hF hi
  rw [(h1 g hg gi).1] at n1
  have e1 := rowOf_sub (w := w) X X' g
  have e2 := rowOf_sub (w := w) X X' i
  rw [e1] at n1
  obtain ⟨c1, c2⟩ := abs_le.1 n1
  obtain ⟨c3, c4⟩ := abs_le.1 n2
  obtain ⟨c5, c6⟩ := abs_le.1 h2
  exact absurd far (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

/-! ## 6. All followers at rest on their rows -/

/-- The least height of a row under `Z`. -/
def floor (w : SepWorld) (Z : ℝ) : ℝ := row Z (palette w.1.col).card

theorem floor_le (Z : ℝ) (f : Fin w.1.n) : floor w Z ≤ rowOf w.1.col Z f := Service.row_card_le_rowOf _ _ _

/-- **A place that is outside, or on the base column under all rows.** -/
def Lost (β R : ℝ) (z : ℝ × ℝ) : Prop := 0 ≤ offs β z.1 ∧ (z.2 < R ∨ 0 < offs β z.1)

theorem Lost.mix {R : ℝ} {z z' : ℝ × ℝ} (hb : β ≠ 0) (h : Lost β R z) (h' : Lost β R z') (b0 : 0 ≤ M) (b1 : M ≤ 1) : Lost β R (partWay z z' M) := by
  have e1 : offs β (partWay z z' M).1 = offs β z.1 + M * (offs β z'.1 - offs β z.1) := offs_mix hb _ _ _
  have e2 : (partWay z z' M).2 = z.2 + M * (z'.2 - z.2) := rfl
  obtain ⟨p, h⟩ := h
  obtain ⟨p', h'⟩ := h'
  have o : 0 ≤ offs β (partWay z z' M).1 := by rw [e1]; nlinarith [mul_nonneg b0 p', mul_nonneg (sub_nonneg.2 b1) p]
  refine ⟨o, ?_⟩
  rcases b0.eq_or_lt with rfl | c0
  · rw [SevenRowGroups.part_zero]; exact h
  rcases b1.eq_or_lt with rfl | c1
  · have : partWay z z' 1 = z' := by unfold partWay; exact Prod.ext (by simp) (by simp)
    rw [this]; exact h'
  have c1 := sub_pos.2 c1
  rw [e1, e2]
  rcases h with h | h
  · rcases h' with h' | h'
    · exact .inl (by nlinarith [mul_pos c0 (sub_pos.2 h'), mul_pos c1 (sub_pos.2 h)])
    · exact .inr (by nlinarith [mul_pos c0 h', mul_nonneg c1.le p])
  · exact .inr (by nlinarith [mul_pos c1 h, mul_nonneg c0.le p'])

/-- **All followers rest exactly on their rows under `Z`** from `s` to `T`. -/
def Rows (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (s T : ℕ) : Prop := ∀ τ, s ≤ τ → τ ≤ T → ∀ f, Fo r α c f → At r α c (rowOf w.1.col Z f) τ f

/-- The height that a final view of a leader reads is `Z`. -/
theorem rows_height (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (rows : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) : X = Z := by
  obtain ⟨f, hf, -⟩ := third_foll D n8 l l
  obtain ⟨j, hj, jf, -⟩ := third_foll D n8 f f
  by_contra ne
  have off : ∀ {f}, Fo r α c f → (plc r α c t f).2 ≠ rowOf w.1.col X f := fun {f} hf h => ne (by
    have := rowOf_sub (w := w) Z X f
    rw [rows f hf] at h; linarith)
  exact jf (off_one D A tm hp hF hj (off hj) hf (off hf))

/-- A final view of a leader reads the height `Z`, and its viewer is on its base column, between the lowest row and `Z`. -/
theorem rows_view (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (rows : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (hF : SeesFinal r α c t p) (o : 0 ≤ offs β (plc r α c t p).1) :
    (plc r α c t p).1 = β ∧ floor w Z ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, X, hF⟩ := hF
  obtain rfl : Z = X := (rows_height D n8 A tm rows hp hF).symm
  have b0 := SevenRowGroups.ne_zero D.n5 D.even hp.1
  have zp : offs β (plc r α c t p).1 ≤ 0 := by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have home : (plc r α c t p).1 = β := offs_inj b0 ((le_antisymm zp o).trans (offs_base b0).symm)
  have low : ∀ c ∈ palette w.1.col, floor w Z ≤ row Z (rk (palette w.1.col) c) ∧ row Z (rk (palette w.1.col) c) ≤ Z := fun c _ => by
    have h : (rk (palette w.1.col) c : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    exact ⟨by unfold floor row; linarith, Service.row_card_le _ _⟩
  have pl := SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hF hp home
  simp only [↓reduceIte] at pl
  obtain ⟨m1, m2⟩ := low a ha
  refine ⟨home, ?_⟩
  rcases pl with ⟨h, -⟩ | h | ⟨h, h', -⟩ | ⟨-, h, h'⟩
  · rw [h]; exact ⟨m1, m2⟩
  · rw [h]; exact ⟨m1.trans m2, le_rfl⟩
  · exact ⟨m1.trans h, h'⟩
  · exact ⟨h, h'⟩

/-- **Both leaders between the lowest row and `Z` on their base columns, and all followers on their rows**: each leader has a final view. -/
theorem rows_good (D : Duo r α c e b b' l l') (A : Apart r α c l l') (rows : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f)
    (leg : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ floor w Z ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z) (p : Fin w.1.n) :
    Snd w.1.col (plc r α c t) p ∧ SeesFinal r α c t p := by
  have tm := SevenLastMono.team_in D (t := t) (by rw [(leg b l (D.lead t)).1, offs_base D.b0]) (by rw [(leg b' l' (D.lead' t)).1, offs_base D.b0'])
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  have same : ∀ j, (if j = p then w.1.col p else w.1.col j) = w.1.col j := fun j => by split_ifs with h; exacts [by rw [h], rfl]
  have right : ∀ v ∈ seenBy w.1.col (plc r α c t) p (w.1.col p), Foll w.1.n v.1.1 → Right (palette w.1.col) Z v := fun v hv hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    show (plc r α c t j).2 = row Z (rk (palette w.1.col) (if j = p then w.1.col p else w.1.col j))
    rw [same]; exact rows j (fo hf)
  have fin : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col p)) Z := by
    refine ⟨fun v hv hf => ?_, fun β hβ v hv hw => ?_⟩
    · have h0 : off (palette w.1.col) Z v = 0 := sub_eq_zero.2 (right v hv hf)
      exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
      have hq : Leads (plc r α c t) β q := ⟨hβ, hw⟩
      refine .inr (.inr (.inr ⟨right, .inr ⟨fun v' hv' hf' => ?_, leg β q hq⟩⟩))
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
      show (if j = p then w.1.col p else w.1.col j) ≠ (if q = p then w.1.col p else w.1.col q)
      rw [same, same, lead_col D A hq]
      exact A.2 j (fo hf')
  refine ⟨⟨w.1.col p, mem_palette w.1.col p, fun β hβ v hv hw => ?_, Z, .inr fin⟩, w.1.col p, mem_palette w.1.col p, Z, fin⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
  have hq : Leads (plc r α c t) β q := ⟨hβ, hw⟩
  refine ⟨tm.lead_near hq, ?_⟩
  have b0 := SevenRowGroups.ne_zero D.n5 D.even hβ
  exact not_out b0 (by show offs β (plc r α c t q).1 ≤ 0; rw [(leg β q hq).1, offs_base b0])

/-- **A leader whose target is `Lost` ends the start.** -/
theorem lost_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (K : Dark r α c s T) (R : Rows r α c Z s T)
    (h : Lost b' (floor w Z) (tgt r α c s l')) (hE : r.EpochsBetween (1 + blindEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have blind : ∀ τ, s ≤ τ → τ ≤ T → Lost b' (floor w Z) (plc r α c τ l') → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun τ a1 a2 L hl hS => by
    obtain ⟨h1, h2, -⟩ := rows_view D n8 A (fun f hf => (R τ a1 a2 f hf).1) (D.lead' τ) hS (K.view τ a1 a2 b' l' (D.lead' τ) hl hS) L.1
    rcases L.2 with h | h
    · linarith
    · rw [h1, offs_base D.b0'] at h; exact lt_irrefl _ h
  have run : ∀ τ, v ≤ τ → τ ≤ T → Lost b' (floor w Z) (plc r α c τ l') ∧ Lost b' (floor w Z) (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩
    | succ τ hτ ih =>
      intro hh
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2 b0 b1, i2⟩
      · rw [e1]
        obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨K.home τ (by omega) (by omega), blind τ (by omega) (by omega) i1 hl⟩
        refine ⟨i1, (le_min (by norm_num) i1.1).trans m1, i1.2.imp (fun h => m2.trans_lt h) fun h => (lt_min (by norm_num) h).trans_le m1⟩
  obtain ⟨g, hg, -⟩ := third_foll D n8 l l
  exact blind_any O hB hN hJ (K.mono v1 le_rfl) hg (fun τ a1 a2 => R τ (by omega) a2 g hg) (D.lead' v) (fun τ a1 a2 hl => blind τ (by omega) a2 (run τ a1 a2).1 hl)
    (epochs_earlier (by omega) hE)

/-- **The target of a leader does not stay above `Z`.** -/
theorem cap_comes (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Dark r α c s T) (R : Rows r α c Z s T)
    (hE : r.EpochsBetween (blindEpochs J N) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (tgt r α c τ l').2 ≤ Z := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨g, hg, -⟩ := third_foll D n8 l l
  refine blind_any O hB hN hJ K hg (fun τ a1 a2 => R τ a1 a2 g hg) (D.lead' s) (fun τ a1 a2 hl hS => ?_) hE
  have h1 := (rows_view D n8 A (fun f hf => (R τ a1 a2 f hf).1) (D.lead' τ) hS (K.view τ a1 a2 b' l' (D.lead' τ) hl hS) (F.lasts O n8 A K τ a1 a2).2.1).2.2
  have h2 := no τ a1 a2
  rw [(D.look hl).1] at h2
  linarith

/-- Once it is not above `Z`, it stays so. -/
theorem cap_lasts (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (K : Dark r α c s T) (R : Rows r α c Z s T)
    (h : (tgt r α c s l').2 ≤ Z) : ∀ t, s ≤ t → t ≤ T → (tgt r α c t l').2 ≤ Z := by
  have D := O.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hh
    have i1 := ih (by omega)
    have tT : t ≤ T := by omega
    rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
    · rw [e2]; exact i1
    rw [e0] at i1
    have hH := K.home t ht tT
    by_cases hS : Snd w.1.col (plc r α c t) l'
    swap
    · exact (D.bad_mono hl ⟨hH, hS⟩).2.trans i1
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    obtain ⟨a, ha, X, hF⟩ := K.view t ht tT b' l' (D.lead' t) hl hS
    obtain rfl : Z = X := (rows_height D n8 A tm (fun f hf => (R t ht tT f hf).1) (D.lead' t) hF).symm
    obtain ⟨g, hg, -⟩ := third_foll D n8 l l
    obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 hH (O.no_wait tT) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [not_out D.b0 z, not_out D.b0' z']) ha hF ⟨g, (D.inner t hg).foll, sub_eq_zero.2 (R t ht tT g hg).1⟩
    have h1 : zt.2 ≤ Z := by
      rcases h with ⟨-, h⟩ | ⟨-, -, ⟨f, -, -, h⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
      · rw [h]
      · rw [h]; linarith [rowOf_le w.1.col Z f]
      · rw [h]; exact i1
      · exact h.le
    rw [ez]
    show (plc r α c t l').2 + s * (zt.2 - (plc r α c t l').2) ≤ Z
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 i1)]

/-- The epochs of `rows_ends`; `S` is `SevenStartEnds.size`. -/
def rowsEpochs (J N S : ℕ) : ℕ := blindEpochs J N + (blindEpochs J N + (1 + (43 * S + (1 + blindEpochs J N))))

/-- **All followers rest exactly on their rows under one height, the leaders are `Apart`, no leader is inside**: over in time, if no leader reads a service only and there is no homecoming.  Nothing is asked of the heights of the leaders. -/
theorem rows_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Dark r α c s T) (R : Rows r α c Z s T)
    (hE : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold rowsEpochs at hE
  obtain ⟨T₁, E₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, E₂, hE⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, hE⟩ := epochs_add 1 hE
  obtain ⟨T₄, E₄, E₅⟩ := epochs_add _ hE
  have l1 := epochs_le E₁
  have l2 := epochs_le E₂
  have l3 := epochs_le E₃
  have l4 := epochs_le E₄
  have l5 := epochs_le E₅
  have FF := F.lasts O n8 A K
  have Rm : ∀ {u v}, s ≤ u → v ≤ T → Rows r α c Z u v := fun a b τ h1 h2 => R τ (a.trans h1) (h2.trans b)
  obtain ⟨τ₁, a1, a2, a3⟩ := cap_comes (O.mono (by omega : T₁ ≤ T)) n8 hB hN hJ A F (K.mono le_rfl (by omega)) (Rm le_rfl (by omega)) E₁
  obtain ⟨τ₂, b1, b2, b3⟩ := cap_comes (O.mono (by omega : T₂ ≤ T)).symm n8 hB.symm hN hJ (apart_symm A) (FF T₁ l1 (by omega)).symm (K.mono l1 (by omega)) (Rm l1 (by omega)) E₂
  have cap' := cap_lasts O n8 A (K.mono a1 le_rfl) (Rm a1 le_rfl) a3
  have cap := cap_lasts O.symm n8 (apart_symm A) (K.mono (l1.trans b1) le_rfl) (Rm (l1.trans b1) le_rfl) b3
  -- the targets of the leaders are between the lowest row and `Z`
  have low' : ∀ t, s ≤ t → t ≤ T₄ → ¬ Lost b' (floor w Z) (tgt r α c t l') := fun t h1 h2 h =>
    lost_ends O n8 hB hN hJ A (K.mono h1 le_rfl) (Rm h1 le_rfl) h (epochs_earlier h2 E₅)
  have low : ∀ t, s ≤ t → t ≤ T₄ → ¬ Lost b (floor w Z) (tgt r α c t l) := fun t h1 h2 h =>
    lost_ends O.symm n8 hB.symm hN hJ (apart_symm A) (K.mono h1 le_rfl) (Rm h1 le_rfl) h (epochs_earlier h2 E₅)
  have leg_of : ∀ {β : ℝ} {z : ℝ × ℝ}, β ≠ 0 → 0 ≤ offs β z.1 → ¬ Lost β (floor w Z) z → z.2 ≤ Z → z.1 = β ∧ floor w Z ≤ z.2 ∧ z.2 ≤ Z := fun {β z} hb o h1 h2 => by
    unfold Lost at h1
    push Not at h1
    obtain ⟨h3, h4⟩ := h1 o
    exact ⟨offs_inj hb ((le_antisymm h4 o).trans (offs_base hb).symm), h3, h2⟩
  have aim : ∀ t, T₂ ≤ t → t ≤ T₄ → ((tgt r α c t l).1 = b ∧ floor w Z ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ Z) ∧
      ((tgt r α c t l').1 = b' ∧ floor w Z ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ Z) := fun t h1 h2 =>
    ⟨leg_of D.b0 (FF t (by omega) (by omega)).1.2 (low t (by omega) h2) (cap t (by omega) (by omega)),
      leg_of D.b0' (FF t (by omega) (by omega)).2.2 (low' t (by omega) h2) (cap' t (by omega) (by omega))⟩
  -- after one more epoch so are their places
  have place : ∀ {β : ℝ} {p : Fin w.1.n}, (∀ t, T₂ ≤ t → t ≤ T₄ → (tgt r α c t p).1 = β ∧ floor w Z ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Z) →
      ∀ t, T₃ ≤ t → t ≤ T₄ → (plc r α c t p).1 = β ∧ floor w Z ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z := by
    intro β p h
    obtain ⟨u', E, hu⟩ := E₃
    have hu : u' ≤ T₃ := hu
    obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E p
    have all : ∀ t, v ≤ t → t ≤ T₄ → (plc r α c t p).1 = β ∧ floor w Z ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Z := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => by rw [v3]; exact h T₂ le_rfl (by omega)
      | succ t ht ih =>
        intro hh
        obtain ⟨i1, i2, i3⟩ := ih (by omega)
        obtain ⟨j1, j2, j3⟩ := h t (by omega) (by omega)
        rcases D.one t p with ⟨γ, c0, c1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]
          refine ⟨?_, ?_, ?_⟩
          · show (plc r α c t p).1 + γ * ((tgt r α c t p).1 - (plc r α c t p).1) = β
            rw [i1, j1]; ring
          · show _ ≤ (plc r α c t p).2 + γ * ((tgt r α c t p).2 - (plc r α c t p).2)
            nlinarith [mul_nonneg c0 (sub_nonneg.2 j2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 i2)]
          · show (plc r α c t p).2 + γ * ((tgt r α c t p).2 - (plc r α c t p).2) ≤ _
            nlinarith [mul_nonneg c0 (sub_nonneg.2 j3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 i3)]
        · rw [e1]; exact ⟨i1, i2, i3⟩
    exact fun t h1 h2 => all t (by omega) h2
  have pl := place fun t h1 h2 => (aim t h1 h2).1
  have pl' := place fun t h1 h2 => (aim t h1 h2).2
  have good : ∀ t, T₃ ≤ t → t ≤ T₄ → ∀ p, Snd w.1.col (plc r α c t) p ∧ SeesFinal r α c t p := fun t h1 h2 =>
    rows_good D A (fun f hf => (R t (by omega) (by omega) f hf).1) fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [pl t h1 h2, pl' t h1 h2]
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E₄
    (fun q τ m1 m2 _ => SevenMixed.Duo.sees_iff.2 (.inr (good τ m1 m2.le q).1))
    (fun τ m1 m2 β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨not_out D.b0 (by rw [(pl τ m1 m2).1, offs_base D.b0]), not_out D.b0 (by rw [(aim τ (by omega) m2).1.1, offs_base D.b0])⟩
      · exact ⟨not_out D.b0' (by rw [(pl' τ m1 m2).1, offs_base D.b0']), not_out D.b0' (by rw [(aim τ (by omega) m2).2.1, offs_base D.b0'])⟩)
    (fun τ m1 m2 β p _ _ => (good τ m1 m2.le p).2)
  exact O.opn x (by omega) hO

/-! ## 7. All followers at rest -/

/-- The epochs of `still_ends`. -/
def stillEpochs (J N S : ℕ) : ℕ := blindEpochs J N + rowsEpochs J N S

/-- **All followers rest, at any heights**: over in time.  A final view of `l'` has all followers on their rows, but for one, `j`, that calls `l'`; and then `l` never has a final view. -/
theorem still_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Dark r α c s T)
    (R : ∀ f, Fo r α c f → ∃ y, ∀ τ, s ≤ τ → τ ≤ T → At r α c y τ f)
    (hE : r.EpochsBetween (stillEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold stillEpochs at hE
  have hE₀ := epochs_fewer hE (Nat.le_add_right _ _)
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have l1 := epochs_le E₁
  have l2 := epochs_le E₂
  obtain ⟨g, hg, -⟩ := third_foll D n8 l l
  obtain ⟨y, hy⟩ := R g hg
  have same : ∀ {f τ τ'}, Fo r α c f → s ≤ τ → τ ≤ T → s ≤ τ' → τ' ≤ T → (plc r α c τ' f).2 = (plc r α c τ f).2 := fun {f τ τ'} hf a1 a2 a3 a4 => by
    obtain ⟨y, hy⟩ := R f hf
    rw [(hy τ a1 a2).1, (hy τ' a3 a4).1]
  by_cases h : ∃ τ, s ≤ τ ∧ τ ≤ T₁ ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l'
  swap
  · exact blind_any (O.mono l2) hB hN hJ (K.mono le_rfl l2) hg (fun τ a1 a2 => hy τ a1 (a2.trans l2)) (D.lead' s) (fun τ a1 a2 hl hS => h ⟨τ, a1, a2, hl, hS⟩) E₁
  obtain ⟨τ, a1, a2, hl, hS⟩ := h
  have τT : τ ≤ T := a2.trans l2
  obtain ⟨a, -, X, hF⟩ := K.view τ a1 τT b' l' (D.lead' τ) hl hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  by_cases all : ∀ f, Fo r α c f → (plc r α c τ f).2 = rowOf w.1.col X f
  · refine rows_ends O n8 hB hN hJ A (F.lasts O n8 A K τ a1 τT) (K.mono a1 le_rfl) (Z := X) (fun t h1 h2 f hf => ?_) (epochs_earlier a2 E₂)
    obtain ⟨y, hy⟩ := R f hf
    have h3 := hy t (by omega) h2
    rwa [← all f hf, (hy τ a1 τT).1]
  push Not at all
  obtain ⟨j, hj, off⟩ := all
  obtain ⟨-, -, dj⟩ := off_lead D A tm (D.lead' τ) hF hj off
  have rest : ∀ f, Fo r α c f → f ≠ j → (plc r α c τ f).2 = rowOf w.1.col X f := fun f hf fj => by
    by_contra h
    exact fj (off_one D A tm (D.lead' τ) hF hf h hj off)
  refine blind_any O hB hN hJ K hg hy (D.lead s) (fun v b1 b2 hv hSv => ?_) hE₀
  obtain ⟨a', -, X', hF'⟩ := K.view v b1 b2 b l (D.lead v) hv hSv
  obtain ⟨y1, y2⟩ := in_of_snd D hSv
  have tm' := SevenLastMono.team_in D y1 y2
  obtain ⟨f₁, h1, f1, -⟩ := third_foll D n8 j j
  obtain ⟨f₂, h2, f2, f3⟩ := third_foll D n8 j f₁
  obtain rfl : X = X' := by
    by_contra ne
    have o : ∀ {f}, Fo r α c f → f ≠ j → (plc r α c v f).2 ≠ rowOf w.1.col X' f := fun {f} hf fj h => ne (by
      have e1 := rowOf_sub (w := w) X X' f
      rw [same hf a1 τT b1 b2, rest f hf fj] at h; linarith)
    exact f3 (off_one D A tm' (D.lead v) hF' h2 (o h2 f2) h1 (o h1 f1))
  have hc : (plc r α c v j).2 = (plc r α c τ j).2 := same hj a1 τT b1 b2
  obtain ⟨-, -, dj'⟩ := off_lead D A tm' (D.lead v) hF' hj (by rw [hc]; exact off)
  rw [hc, D.column v hj] at dj'
  rw [D.column τ hj] at dj
  rcases dj with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases dj' with ⟨k3, k4⟩ | ⟨k3, k4⟩
  · exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩ k4 k2)
  · linarith
  · linarith
  · exact (SevenLastCaseOne.half_own D (plc r α c 0 j).1).elim k4 k2

/-! ## 8. Leaders that are `Apart`, no service: the start is over -/

/-- The epochs of `apart_ends`. -/
def apartEpochs (J N S : ℕ) : ℕ := 1 + (1 + (stillEpochs J N S + (1 + (1 + (1 + (stillEpochs J N S + blindEpochs J N))))))

/-- **A state after a mistake of `i` at the height `X`**: `i` stays by the row of the leaders; every other follower is within `1/2` of its row, place and target, and at most `1/2` from its target. -/
def After (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l i : Fin w.1.n) (t : ℕ) (X : ℝ) : Prop :=
  (|(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - leadRow w l X| ≤ 1 / 4) ∧
    ∀ j, Fo r α c j → j ≠ i → |(plc r α c t j).2 - rowOf w.1.col X j| ≤ 1 / 2 ∧ |(tgt r α c t j).2 - rowOf w.1.col X j| ≤ 1 / 2 ∧ |(tgt r α c t j).2 - (plc r α c t j).2| ≤ 1 / 2

theorem abs_mix {u v d : ℝ} (hu : |u| ≤ d) (hv : |v| ≤ d) (b0 : 0 ≤ β) (b1 : β ≤ 1) : |u + β * (v - u)| ≤ d := by
  obtain ⟨a1, a2⟩ := abs_le.1 hu
  obtain ⟨a3, a4⟩ := abs_le.1 hv
  exact abs_le.2 ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)],
    by nlinarith [mul_nonneg b0 (sub_nonneg.2 a4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2)]⟩

/-- **After a mistake of `i` no other follower makes one.** -/
theorem After.only (S : After r α c l i t X) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hi : Fo r α c i) {X' : ℝ} (h : Errs r α c l j t X') : j = i := by
  by_contra ji
  obtain ⟨f, hf, fi, fj⟩ := third_foll D n8 i j
  have e1 := view_exact D A h.2.2 hf fj
  have e2 := view_exact D A h.2.2 hi (Ne.symm ji)
  have h1 := (S.2 f hf fi).1
  have h2 := S.1.1
  have h3 := leadRow_far A hi X
  have h4 := rowOf_sub (w := w) X' X f
  have h5 := rowOf_sub (w := w) X' X i
  rw [e1, h4] at h1
  rw [e2] at h2
  obtain ⟨c1, c2⟩ := abs_le.1 h1
  obtain ⟨c3, c4⟩ := abs_le.1 h2
  exact absurd h3 (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- One event after a mistake of `i`. -/
theorem After.next (S : After r α c l i t X) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : Free r α c b b' l l' t)
    (hi : Fo r α c i) : ∃ X, After r α c l i (t + 1) X := by
  have D := O.duo
  have mv : ∀ {j β} (R : ℝ), plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β →
      (plc r α c (t + 1) j).2 - R = ((plc r α c t j).2 - R) + β * (((tgt r α c t j).2 - R) - ((plc r α c t j).2 - R)) := fun {j β} R h => by
    rw [h]; show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - R = _; ring
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have other : ∀ (Y : ℝ) j, (r.Looks t j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2) →
      |(plc r α c t j).2 - rowOf w.1.col Y j| ≤ 1 / 2 ∧ |(tgt r α c t j).2 - rowOf w.1.col Y j| ≤ 1 / 2 ∧ |(tgt r α c t j).2 - (plc r α c t j).2| ≤ 1 / 2 →
      |(plc r α c (t + 1) j).2 - rowOf w.1.col Y j| ≤ 1 / 2 ∧ |(tgt r α c (t + 1) j).2 - rowOf w.1.col Y j| ≤ 1 / 2 ∧ |(tgt r α c (t + 1) j).2 - (plc r α c (t + 1) j).2| ≤ 1 / 2 := by
    intro Y j st ⟨h1, h2, h3⟩
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨by rw [mv _ e1]; exact abs_mix h1 h2 b0 b1, by rw [e2]; exact h2, ?_⟩
      have e3 := mv (tgt r α c t j).2 e1
      rw [sub_self] at e3
      rw [e2, abs_sub_comm, e3]
      exact abs_mix (by rw [abs_sub_comm]; exact h3) (by rw [abs_zero]; exact half) b0 b1
    · rw [e1, st hl]
      exact ⟨h1, h1, by rw [sub_self, abs_zero]; exact half⟩
  have stay : ∀ j, Fo r α c j → j ≠ i → r.Looks t j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2 := fun j hj ji hl =>
    (look_apart O ht A N hj hl).resolve_right fun ⟨X', h, _⟩ => ji (S.only D n8 A hi h)
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · exact ⟨X, ⟨by rw [mv _ e1]; exact abs_mix S.1.1 S.1.2 b0 b1, by rw [e2]; exact S.1.2⟩, fun j hj ji => other X j (stay j hj ji) (S.2 j hj ji)⟩
  rcases look_apart O ht A N hi hl with h | ⟨X', h, h1, h2⟩
  · exact ⟨X, ⟨by rw [e1]; exact S.1.1, by rw [h]; exact S.1.1⟩, fun j hj ji => other X j (stay j hj ji) (S.2 j hj ji)⟩
  · refine ⟨X', ⟨by rw [e1]; exact h1, h2⟩, fun j hj ji => other X' j (stay j hj ji) ?_⟩
    have e3 := view_exact D A h.2.2 hj ji
    have h3 := (S.2 j hj ji).2.2
    rw [e3] at h3 ⊢
    exact ⟨by rw [sub_self, abs_zero]; exact half, h3, h3⟩

/-- **Leaders that are `Apart`, neither inside: over in time**, if up to then no leader reads a service only and there is no homecoming.  Nothing is asked of the heights, nor of the old targets of the followers. -/
theorem apart_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Dark r α c s T)
    (hE : r.EpochsBetween (apartEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold apartEpochs at hE
  obtain ⟨T₀, E₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, E₁, hE⟩ := epochs_add 1 hE
  obtain ⟨T₂, E₂, hE⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, hE⟩ := epochs_add 1 hE
  obtain ⟨T₄, E₄, hE⟩ := epochs_add 1 hE
  obtain ⟨T₆, E₇, hE⟩ := epochs_add 1 hE
  obtain ⟨T₅, E₅, E₆⟩ := epochs_add _ hE
  have l0 := epochs_le E₀
  have l1 := epochs_le E₁
  have l2 := epochs_le E₂
  have l3 := epochs_le E₃
  have l4 := epochs_le E₄
  have l7 := epochs_le E₇
  have l5 := epochs_le E₅
  have l6 := epochs_le E₆
  have FF := F.lasts O n8 A K
  have LA := fun {t j} (h1 : s ≤ t) (h2 : t ≤ T) (hj : Fo r α c j) hl => look_apart O h2 A (FF t h1 h2) hj hl
  -- a stretch without a mistake
  have quiet : ∀ {u v m}, s ≤ u → m ≤ T → r.EpochsBetween 1 u v → r.EpochsBetween (stillEpochs J N (SevenStartEnds.size δ w.1)) v m →
      ∃ t i X, u ≤ t ∧ t ≤ m ∧ Errs r α c l i t X := by
    intro u v m h1 h2 E E'
    by_contra no
    push Not at no
    have uv := epochs_le E
    have vm := epochs_le E'
    refine still_ends (O.mono h2) n8 hB hN hJ A (FF v (by omega) (by omega)) (K.mono (by omega) h2) (fun f hf => ?_) E'
    exact rest_after D E fun τ a1 a2 hl => (LA (by omega) (by omega) hf hl).resolve_right fun ⟨X, h, _⟩ => no τ f X a1 a2 h
  -- after one epoch no follower is far from its target
  have near : ∀ t, T₀ ≤ t → t ≤ T → ∀ j, Fo r α c j → |(tgt r α c t j).2 - (plc r α c t j).2| ≤ 1 / 2 := by
    intro t ht tT j hj
    obtain ⟨u', E, hu⟩ := E₀
    have hu : u' ≤ T₀ := hu
    obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E j
    have look : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ j → |(tgt r α c (τ + 1) j).2 - (plc r α c (τ + 1) j).2| ≤ 1 / 2 := fun τ a1 a2 hl => by
      rw [(D.look hl).2.1]
      rcases LA a1 a2 hj hl with h | ⟨X, -, h1, h2⟩
      · rw [h, sub_self, abs_zero]; norm_num
      · obtain ⟨c1, c2⟩ := abs_le.1 h1
        obtain ⟨c3, c4⟩ := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have all : ∀ τ, v + 1 ≤ τ → τ ≤ T → |(tgt r α c τ j).2 - (plc r α c τ j).2| ≤ 1 / 2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => look v v1 (by omega) v3
      | succ τ hτ ih =>
        intro h
        have i1 := ih (by omega)
        rcases D.one τ j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
        · have e3 : (tgt r α c τ j).2 - (plc r α c (τ + 1) j).2 = ((tgt r α c τ j).2 - (plc r α c τ j).2) + β * (0 - ((tgt r α c τ j).2 - (plc r α c τ j).2)) := by
            rw [e1]; show _ - ((plc r α c τ j).2 + β * ((tgt r α c τ j).2 - (plc r α c τ j).2)) = _; ring
          rw [e2, e3]
          exact abs_mix i1 (by rw [abs_zero]; norm_num) b0 b1
        · exact look τ (by omega) (by omega) hl
    exact all t (by omega) tT
  -- the first mistake
  obtain ⟨t₁, i, X₁, a1, a2, h1⟩ := quiet l0 (by omega : T₂ ≤ T) E₁ E₂
  have t1T : t₁ ≤ T := by omega
  have hi := h1.1
  have own := h1.2.2.own.1
  have S₁ : ∃ X, After r α c l i (t₁ + 1) X := by
    have hl := h1.2.1
    have pi : (plc r α c (t₁ + 1) i) = plc r α c t₁ i := by rw [(D.look hl).2.1]
    refine ⟨X₁, ⟨by rw [pi]; exact own, ?_⟩, fun j hj ji => ?_⟩
    · rcases LA (by omega) t1T hi hl with h | ⟨X, h, -, h3⟩
      · rw [h]; exact own
      · obtain ⟨f, hf, fi, -⟩ := third_foll D n8 i i
        have e1 := view_exact D A h1.2.2 hf fi
        have e2 := view_exact D A h.2.2 hf fi
        have e3 := rowOf_sub (w := w) X₁ X f
        obtain rfl : X₁ = X := by linarith
        exact h3
    · have e1 := view_exact D A h1.2.2 hj ji
      have e4 := near t₁ a1 t1T j hj
      have ne : ¬ r.Looks t₁ j := fun h => ji (SevenNoSink.looks_same h hl)
      obtain ⟨β, b0, b1, e2, e3⟩ := (D.one t₁ j).resolve_right fun h => ne h.1
      have p1 : (plc r α c (t₁ + 1) j).2 = (plc r α c t₁ j).2 + β * ((tgt r α c t₁ j).2 - (plc r α c t₁ j).2) := by rw [e2]; rfl
      have q0 : |(0 : ℝ)| ≤ 1 / 2 := by rw [abs_zero]; norm_num
      rw [e1] at e4 p1
      refine ⟨?_, by rw [e3]; exact e4, ?_⟩
      · have := abs_mix (β := β) q0 e4 b0 b1
        rw [p1]; convert this using 2; ring
      · have := abs_mix (β := β) e4 q0 b0 b1
        rw [e3, p1]; convert this using 2; ring
  have after : ∀ t, t₁ + 1 ≤ t → t ≤ T → ∃ X, After r α c l i t X := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S₁
    | succ t ht ih =>
      intro h
      obtain ⟨X, S⟩ := ih (by omega)
      exact S.next O (by omega) n8 A (FF t (by omega) (by omega)) hi
  have t12 : t₁ < T₃ := by
    obtain ⟨u', E, hu⟩ := E₃
    have hu : u' ≤ T₃ := hu
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l
    omega
  have only : ∀ t, t₁ + 1 ≤ t → t ≤ T → ∀ j X, Errs r α c l j t X → j = i := fun t h2 h3 j X h => by
    obtain ⟨Y, S⟩ := after t h2 h3
    exact S.only D n8 A hi h
  -- one more mistake, of the same follower, after all others have come to rest
  have rest : ∀ j, Fo r α c j → j ≠ i → ∃ y, ∀ τ, T₄ ≤ τ → τ ≤ T → At r α c y τ j := fun j hj ji =>
    rest_after D E₄ fun τ b1 b2 hl => (LA (by omega) b2 hj hl).resolve_right fun ⟨X, h, _⟩ => ji (only τ (by omega) b2 j X h)
  obtain ⟨t₂, i', X₂, c1, c2, h2⟩ := quiet (by omega : s ≤ T₄) (by omega : T₅ ≤ T) E₇ E₅
  obtain rfl := only t₂ (by omega) (by omega) i' X₂ h2
  have hl := h2.2.1
  refine wrong_ends O n8 hB hN hJ A (FF t₂ (by omega) (by omega)) (K.mono (by omega) le_rfl) hi (X := X₂) (fun j hj ji => ?_) ⟨h2.2.2.own.1, ?_⟩ (epochs_earlier c2 E₆)
  · obtain ⟨y, hy⟩ := rest j hj ji
    have h3 := hy t₂ c1 (by omega)
    rwa [← view_exact D A h2.2.2 hj ji, h3.1]
  · rw [(D.look hl).1]; exact h2.2.2.own.1

/-! ## 9. What is left for leaders that are `Apart` -/

/-- **A leader reads a service on `X`, or there is a homecoming on `X`, and the leaders are `Apart`**, a condition on one state: no leader is inside.  In the first case both leaders are exactly at their ends `(b, X)`, `(b', X)`, every follower is exactly on `X` or on its own row
under `X`, the view is not a final one, and not all robots are at rest there. -/
structure Reunion (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  apart : Apart r α c l l'
  free : Free r α c b b' l l' t
  view : HomeX (plc r α c t) X ∨ ((plc r α c t l = (b, X) ∧ plc r α c t l' = (b', X)) ∧ (∀ f, Fo r α c f → (plc r α c t f).2 = X ∨ (plc r α c t f).2 = rowOf w.1.col X f) ∧
    (∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ ¬ SeesFinal r α c t p) ∧ ∃ i, tgt r α c t i ≠ plc r α c t i)

/-- A good view that is not final, no leader inside: a service with both leaders at their ends. -/
theorem reunion_of (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (F : Free r α c b b' l l' t) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) (hF : ¬ SeesFinal r α c t p) : ∃ X, Reunion r α c b b' l l' X t := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z F.1.1).trans (offs_base D.b0).symm)
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' F.2.1).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, X, hI | hF'⟩ := id hS
  swap
  · exact absurd ⟨a, ha, X, hF'⟩ hF
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  have top' := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  refine ⟨X, A, F, .inr ⟨⟨Prod.ext home top, Prod.ext home' top'⟩, fun f hf => ?_, ⟨β, p, hp, hl, hS, hF⟩, ?_⟩⟩
  · refine (SevenLastMono.service_good tm hp hI (D.inner t hf).foll fun γ q hq _ => ?_).imp id fun h => by unfold gap at h; linarith
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [home, home']
  · by_contra h
    push Not at h
    have hs := SevenSeenService.serve_of tm hp hI
    refine O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, X, ?_⟩))
    show Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X
    rw [funext h]
    exact ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `Reunion`. -/
theorem apart_reunion (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (apartEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ X t, s ≤ t ∧ t ≤ T ∧ Reunion r α c b b' l l' X t := by
  have D := O.duo
  by_contra no
  push Not at no
  -- the first time with a homecoming or a view of a service only
  let bad : ℕ → Prop := fun t => s ≤ t ∧ t ≤ T ∧ ((∃ H, HomeX (plc r α c t) H) ∨ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ ¬ SeesFinal r α c t p)
  by_cases h : ∃ t, bad t
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    have mn := fun τ (k : τ < Nat.find h) => Nat.find_min h k
    generalize Nat.find h = t at h1 h2 h3 mn
    have K : ∀ τ, s ≤ τ → τ < t → Dark r α c τ τ := fun τ a1 a2 => by
      refine ⟨fun σ b1 b2 hH => ?_, fun σ b1 b2 β p hp hl hS => ?_⟩
      · obtain rfl := le_antisymm b2 b1
        exact mn σ a2 ⟨a1, by omega, .inl hH⟩
      · obtain rfl := le_antisymm b2 b1
        by_contra k
        exact mn σ a2 ⟨a1, by omega, .inr ⟨β, p, hp, hl, hS, k⟩⟩
    have Ft : ∀ τ, s ≤ τ → τ ≤ t → Free r α c b b' l l' τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => F
      | succ τ hτ ih => exact fun k => (ih (by omega)).next O (by omega) n8 A (K τ hτ (by omega))
    have Ft := Ft t h1 le_rfl
    rcases h3 with ⟨X, hX⟩ | ⟨β, p, hp, hl, hS, hF⟩
    · exact no X t h1 h2 ⟨A, Ft, .inl hX⟩
    · obtain ⟨X, hX⟩ := reunion_of O h2 A Ft hp hl hS hF
      exact no X t h1 h2 hX
  · refine apart_ends O n8 hB hN hJ A F ⟨fun τ a1 a2 hH => h ⟨τ, a1, a2, .inl hH⟩, fun τ a1 a2 β p hp hl hS => ?_⟩ hE
    by_contra k
    exact h ⟨τ, a1, a2, .inr ⟨β, p, hp, hl, hS, k⟩⟩


/-! ## The residual -/

/-- The epochs of `sunkHalf_of`. -/
def halfEpochs (J N S m : ℕ) : ℕ := (goneEpochs J N + lowEpochs J N S m) + apartEpochs J N S

/-- **What is left at the state `s`**, for the leader `l`.  If its target is `Below` its home line, its place `Beneath` and its half holds `H`, then the leaders are `Apart` and a `Dip` comes; and if the leaders are `Apart` and neither is inside, a `Reunion` comes. -/
structure SunkHalf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  sunk : ∀ H, Beneath b H (plc r α c s l) → Below b H (tgt r α c s l) → HalfHolds r α c b H s → Apart r α c l l' ∧ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Dip r α c b l H τ
  apart : Apart r α c l l' → Free r α c b b' l l' s → ∃ X t, s ≤ t ∧ t ≤ T ∧ Reunion r α c b b' l l' X t

/-- **`SunkHalf` holds at every state of an open run** with enough epochs left. -/
theorem sunkHalf_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) : SunkHalf r α c b b' l l' s T :=
  ⟨fun _ p z S => dip_apart O n8 hB hN hJ S p z (epochs_fewer hE (Nat.le_add_right _ _)),
    fun A F => apart_reunion O n8 hB hN hJ A F (epochs_fewer hE (Nat.le_add_left _ _))⟩

/-- **A leader with its target `Below` its home line beside a half that holds `H`, the other leader not inside**: over in time, or a `Reunion`. -/
theorem sunk_reunion (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b H s) (hp : Beneath b H (plc r α c s l)) (hz : Below b H (tgt r α c s l))
    (hp' : 0 ≤ offs b' (plc r α c s l').1) (hz' : 0 ≤ offs b' (tgt r α c s l').1)
    (hE : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) :
    ∃ X t, s ≤ t ∧ t ≤ T ∧ Reunion r α c b b' l l' X t := by
  have h := sunkHalf_of O n8 hB hN hJ hE
  exact h.apart (h.sunk H hp hz S).1 ⟨⟨hp.1, hz.1⟩, hp', hz'⟩

/-- **The residual of case B with both leaders home**: `HomeServed` up to `T₁`, and `SunkHalf` for both leaders at every state up to `T₁`. -/
structure HomeHalf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  served : HomeServed r α c b b' l l' t T₁
  half : ∀ s ≤ T₁, SunkHalf r α c b b' l l' s T ∧ SunkHalf r α c b' b l' l s T

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeHalf` for one of the leaders. -/
theorem over_or_homeHalf (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeHalf r α c b b' l l' t T₁ T ∨ HomeHalf r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have h1 : ∀ s ≤ T₁, SunkHalf r α c b b' l l' s T := fun s hs => sunkHalf_of O n8 hB hN hJ (epochs_earlier hs hE₂)
  have h2 : ∀ s ≤ T₁, SunkHalf r α c b' b l' l s T := fun s hs => sunkHalf_of O.symm n8 hB.symm hN hJ (epochs_earlier hs hE₂)
  rcases over_or_homeServed D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | h | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨h1 s hs, h2 s hs⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨h2 s hs, h1 s hs⟩⟩)


end time

end SevenLastHomeOutHalf

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
