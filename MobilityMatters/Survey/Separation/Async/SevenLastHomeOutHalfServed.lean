module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalf
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSoon

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `HalfServed`

Hub task 7906, after 7890 (`SevenLastHomeOutHalf.lean`) and 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: `HalfServed` is reduced to a part of itself, `HalfAway`, and to a part of the residual `StuckOld` of 7904, `HalfStuck`.  Neither of the two is closed.

The words of `SevenLastHomeOutSoon.lean` are used: *homecoming* (`HomeX`), *home line*, *end*, `Beneath`, `Below`, *good view* (`Snd`), *old target*, `Firm`, `Split` (a half holds `H` with two colours), `HalfHolds` (with any colours), *rift*.  The leaders are `Apart` if they share a
colour that no follower has.  A leader is **`LeadAway`** if it is strictly inside, or exactly at its end with its target strictly inside or straight above.

## The state, and which looks come next

`HalfServed`: `l'` looks at `σ` from its end `(b', H)`, where its target is too.  Its half still holds `H` with two colours; this is not a field of `HalfServed`, but it is true where `HalfServed` comes from (`serves_split`).  `l'` reads one of two things.

* *A homecoming on `H`.*  All followers are on `H`, and `l` is strictly outside on its home line.  So `l` goes in along the line, or its target is `Past` it; both leaders are `Beneath` their lines, place and target.
* *A service on `H`.*  Then `l` is not outside.  If it is on its base column, it is exactly at `(b, H)`, and its target is `Beneath` the line, or `l` is `LeadAway`.  If it is strictly inside, it is `LeadAway`: it calls its half, or has an old target there.

In all cases but `LeadAway` no leader is inside, and 7889 and 7904 apply from `σ` on.

## Results

1. **`served_on`**: from `HalfServed` beside `Split` the start is over in time, or the state is `HalfAway`, or `HalfStuck` comes later.  Any number of colours.
   * **`HalfAway`** is a condition on the state at `σ` (and that `l'` looks): `l'` rests at its end and has a good view, `Split` holds, the places are those of a service on `H`, `l` is `LeadAway`, and a robot other than `l'` has an old target.  It is contained in `HalfServed` (`HalfAway.halfServed`).
   * **`HalfStuck`** is a condition on the state at one time: `StuckOld`, `Split` still holds, and `l'` rests at its end.  It comes with `SoonOld` from `σ` on.  It need not be a `HalfServed`, since `l` may be the one that looks.  If the target of `l` is `Below` and its half holds `H`, the leaders are `Apart`.
2. **`served_two`**, two colours: in `HalfStuck` either `l` rests at its end, and a follower has an old target; or the target of `l` is `Below`, its half does not hold `H`, and the followers of this half that rest are all on `H` or all on their own rows.
3. **`served_home_open`**: at `HalfServed` with a homecoming, while a follower has its target off `H`, the start is not over.  So the homecomings that are taken out of `HalfServed` are not all states that are over already.  Whether a run reaches one is not shown.
4. **`over_or_homeHalfServed`**: the residual of case B with both leaders home is `HomeHalfServed`: `HomeStuck` of 7904, with `SunkHalf` of 7890 and **`HalfStep`**, which is 1, for both leaders at every state.  `HomeStuck` is a field of it, so it is not larger.

## Why the argument stops at `HalfAway`

`low_apart` and `apart_reunion` of 7890 need a target `Below`, or both leaders not inside.  At `HalfAway` the leader `l` is or goes inside, or it goes up, and `l'` may go inside too at this very look, to call.  From then on the followers of both halves can get signals while old targets are pending, and there is no
follower of which we know that it stays on `H`; `Holds.next`, `blind_over` and the invariants of 7889 all need one.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on
their base columns at `t`).  *Served* is `h : HalfServed` from `s` to `σ` and `S : Split` at `σ`.  `hE` gives the number of epochs in the last column.  As the run is open, each result means: over in time, or what is stated.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeHalfServed`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeHalfServed` for one of the two leaders; `fullEpochs`, then `halfEpochs + servedStepEpochs` |
| `halfStep_of` | Open, Eight, Low, `hE` | PROVED: `HalfStep` at `s`; `servedStepEpochs` |
| **`served_on`** | Open, Eight, Low, Served, `hE` from `σ` on | PROVED: `HalfAway` at `σ`, or `SoonOld` from `σ` and `HalfStuck` at some `ρ`; `servedOnEpochs` |
| **`served_two`** | Open, Eight, Low, `h2` (exactly two colours in the team), Served, `hE` from `σ` on | PROVED: `HalfAway`, or `HalfStuck` with one of the two cases of result 2; `servedOnEpochs` |
| `serves_split` | Open, Low, `S : Split` at `s`, `h : AtEnd` for `l'` at `s`, `hE` | PROVED: `HalfServed` and `Split` at some `σ`; `1 + goneEpochs` |
| `service_away` | Open, `ht`, `hl : Looks`, `h : AtEnd`, `S : Split`, `hS : Snd` (all for `l'` at `t`) | PROVED: `l` is at its end with its target `Beneath`, or `HalfAway` |
| `HalfAway.halfServed` | `h : HalfAway` at `σ`, Duo | PROVED: `HalfServed` from `σ` to `σ` |
| **`served_home_open`** | Duo, `h : HalfServed`, `hH : HomeX` at `σ`, `hf` (`f` is a follower), `ne` (its target is off `H`) | PROVED: the start is not over at `σ` |
| `split_lasts` | Open, `B0 : Both` (both leaders `Beneath`, place and target) and `S : Split` at `s`, `dk : Dark` (no leader has a good view from `s` on before `v`), `hv : v ≤ T`, `sv : s ≤ v` | PROVED: `Split` at `v` |
| `HalfStuck.low` | `h : HalfStuck`, Duo, Eight, `nA` (the leaders are not `Apart`), `hz : Below` (target of `l`) | PROVED: a follower of the half of `l` does not rest on `H`, and its resting followers are all on `H` or all on their rows |
| `HalfStuck.foll` | `h : HalfStuck`, Duo, `hz` (the target of `l` is its end) | PROVED: a follower has an old target |
| `two_not_apart`; `split_hues` | `h2` (exactly two colours), `hu : Hues` (two followers of different colours); `S : Split` | PROVED: not `Apart`; `Hues` |
| `end_aim_beneath`; `beneath_or_away` | Open, `ht`, `hp` (`l'` is exactly at its end), and for the first `h0` (its target is outside) | PROVED: the target is `Beneath`; or `l'` is `LeadAway` |
| `home_beneath` | Open, `ht`, `hH : HomeX`, `h` (`l'` is strictly outside, or its target is its end) | PROVED: place and target of `l'` are `Beneath` |
| `LeadAway`, `HalfAway`, `HalfStuck`, `HalfStep`, `HomeHalfServed`, `servedOnEpochs`, `servedStepEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  `serves_split` has the proof of `SevenLastHomeOutMeets.half_serves`, which does not give `Split` at `σ`; the accepted file is not changed.

**Not covered here.**

* **`HalfAway`**, with two colours or more: nothing is proved from there on.  `l` is strictly inside, with any target; or it is at its end on its way inside or straight up.  Neither a run that reaches it is given, nor a proof that there is none.
* **`HalfStuck`**, with two colours or more, a part of `StuckOld`: old targets of followers while both leaders rest at their ends; and a leader `l` with its target `Below` whose half does not hold `H`, or, with three colours or more, holds it while the leaders are `Apart`.  Nothing is proved from there on, and it is not
  shown that it occurs.
* **That the new residual is strictly smaller**, that is, that a run reaches a state that was taken out, is not proved.
* **The rest of `StuckOld` and `SoonOld`** (no `Split` for the half of `l'`): taken over.
* **`Reunion`**; leaders that are **`Apart`** with one of them inside; whether a **`Dip`** occurs, and a `Dip` that does not come from a half that holds `H` with its leader `Beneath` and the target `Below`.
* **`Meets` with too few followers at rest on `H`**: two colours or more, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour without a `Pair`.
* **`Meets` with the leader `l` inside, or above `H`, or with a target above `H`**: if the half of `l'` is `Split`, only `HalfAway` or `HalfStuck` is reached; if not, nothing is proved, but for what `pair_ends` closes.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H` and has no rift, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeHalfServed` is stated for one only.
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

namespace SevenLastHomeOutHalfServed

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (goneEpochs came kinds_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutServed (beneath_step)
open SevenLastHomeOutSwing (Both Dark SoonOld look_first)
open SevenLastHomeOutSoon (StuckOld AimLeft Rift firm_stuck no_rift stuckEpochs HomeStuck fullEpochs over_or_homeStuck)
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves halfEpochs SunkHalf sunkHalf_of)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v σ τ T T₁ N J : ℕ} {H B X β : ℝ}

/-! ## 1. The target of a leader that is exactly at the end of its home line -/

/-- **A target outside of a leader at its end** `(b', H)` is `Beneath` the home line, whenever the leader looked last. -/
theorem end_aim_beneath (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', H)) (h0 : 0 < offs b' (tgt r α c t l').1) : Beneath b' H (tgt r α c t l') := by
  have D := O.duo
  obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := came O t ht
  have o1 : offs b' x.1 + γ * (offs b' (tgt r α c t l').1 - offs b' x.1) = 0 := by
    rw [← offs_mix D.b0', ← offs_base D.b0']
    exact congrArg (offs b') ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst hp))
  have o2 : x.2 + γ * ((tgt r α c t l').2 - x.2) = H := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd hp)
  have c1 := sub_nonneg.2 g1
  rcases h2 with ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨H', -, -, h4⟩
  · have h5 : (tgt r α c t l').2 ≤ H := by nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]
    have h6 : 0 ≤ min (2 / 5) (offs b' (tgt r α c t l').1) := le_min (by norm_num) h0.le
    exact ⟨h0.le, by linarith⟩
  · linarith
  · nlinarith [mul_nonneg c1 (sub_nonneg.2 h4)]

/-- **A leader is `LeadAway`**: it is strictly inside; or it is exactly at the end of its home line on its way inside or straight up. -/
def LeadAway (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 < 0 ∨ (plc r α c t l = (b, H) ∧ (offs b (tgt r α c t l).1 < 0 ∨ ((tgt r α c t l).1 = b ∧ H < (tgt r α c t l).2)))

/-- A leader exactly at its end has its target `Beneath` the home line, or it is `LeadAway`. -/
theorem beneath_or_away (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', H)) : Beneath b' H (tgt r α c t l') ∨ LeadAway r α c b' l' H t := by
  have D := O.duo
  rcases lt_trichotomy (offs b' (tgt r α c t l').1) 0 with h | h | h
  · exact .inr (.inr ⟨hp, .inl h⟩)
  · by_cases h2 : (tgt r α c t l').2 ≤ H
    · exact .inl ⟨h.ge, by rw [h, min_eq_right (by norm_num)]; linarith⟩
    · exact .inr (.inr ⟨hp, .inr ⟨offs_inj D.b0' (h.trans (offs_base D.b0').symm), not_le.1 h2⟩⟩)
  · exact .inl (end_aim_beneath O ht hp h)

/-- **At a homecoming a leader that is not `LeadAway` is `Beneath` its home line**, place and target. -/
theorem home_beneath (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : HomeX (plc r α c t) H) (h : 0 < offs b' (plc r α c t l').1 ∨ tgt r α c t l' = (b', H)) :
    Beneath b' H (plc r α c t l') ∧ Beneath b' H (tgt r α c t l') := by
  have D := O.duo
  refine ⟨.of_line (hH.2.1 b' l' (D.lead' t)), ?_⟩
  rcases h with h | h
  · rcases kinds_home O ht hH with k | ⟨-, k⟩ | ⟨k, -⟩
    · exact .of_line k.1
    · exact .of_past k
    · rw [k] at h; exact absurd h (by rw [offs_base D.b0']; exact lt_irrefl _)
  · rw [h]; exact beneath_end b' H D.b0'

/-! ## 2. The first look of `l'` -/

/-- **`HalfServed`, and the half of `l'` still holds `H` with two colours** at `σ`.  (The proof is that of `SevenLastHomeOutMeets.half_serves`, which does not keep `Split`.) -/
theorem serves_split (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Split r α c b' H s) (h : AtEnd r α c b' l' H s) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) :
    ∃ σ ≤ T, HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ := by
  have D := O.duo
  obtain ⟨g, k, q, C, F, ne⟩ := S
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  have hx : ∃ v, s ≤ v ∧ r.Looks v l' := ⟨v, v1, v3⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ : s ≤ σ ∧ r.Looks σ l' := hσ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < σ → ¬ r.Looks x l' := fun x a1 a2 a3 => Nat.find_min hx (hσ ▸ a2) ⟨a1, a3⟩
  have σv : σ ≤ v := hσ ▸ Nat.find_min' hx ⟨v1, v3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ σ → AtEnd r α c b' l' H τ ∧ Holds r α c H g k q τ ∧
      ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → OnWay r α c s τ f ∨ (f = g ∨ f = k ∨ f = q) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h, F, fun f _ _ => .inl (way_zero r α c s f)⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      have o : 0 ≤ offs b' (plc r α c τ l').1 := by rw [i1]; exact (offs_base D.b0').ge
      refine ⟨?_, i3.next C O (by omega) o, fun f hf ho => ?_⟩
      · rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · unfold AtEnd
          rw [e1, e2, i1, i2]
          exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl (before τ hτ (by omega))
      · by_cases hm : f = g ∨ f = k ∨ f = q
        · exact .inr hm
        push Not at hm
        refine .inl (way_next D ((i4 f hf ho).resolve_right fun h => h.elim hm.1 fun h => h.elim hm.2.1 hm.2.2) fun hl => ?_)
        exact (look_half O (by omega) o hf ho hl).resolve_right fun ⟨a, X, V, _⟩ => (mark_of C i3 ne).no_views D hm.2.2.symm hm.1.symm V
  obtain ⟨r1, r2, r3⟩ := run σ s1 le_rfl
  have M := mark_of C r2 ne
  have ben : Beneath b' H (plc r α c σ l') := by rw [r1.1]; exact beneath_end b' H D.b0'
  have way : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → OnWay r α c s σ f ∨ (By r α c H s f ∧ By r α c H σ f) := fun f hf ho => (r3 f hf ho).imp id fun h => by
    rcases h with rfl | rfl | rfl
    exacts [⟨F.1.by, r2.1.by⟩, ⟨F.2.1, r2.2.1⟩, ⟨F.2.2.1, r2.2.2.1⟩]
  have soon : s ≤ σ ∧ ¬ r.EpochsBetween 1 s σ := ⟨s1, fun ⟨x, E', hx⟩ => by
    have hx : x ≤ σ := hx
    obtain ⟨y, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E' l'
    exact before y y1 (by omega) y3⟩
  refine ⟨σ, by omega, ?_, g, k, q, C, r2, ne⟩
  by_cases hH : ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨H', hh⟩ := hH
    obtain rfl : H = H' := r2.1.1.symm.trans (hh.1 g (D.inner σ C.foll.1))
    exact ⟨soon, s2, r1, .inl ⟨H, hh⟩, fun f hf _ => .inl (hh.1 f (D.inner σ hf)), way⟩
  by_cases hS : Snd w.1.col (plc r α c σ) l'
  · exact ⟨soon, s2, r1, .inr hS, (M.level D (D.lead' σ) hS C.foll.1 r2.1.1 ben).2, way⟩
  exact (low_ends (s := σ + 1) O hB hN hJ ⟨g, k, q, C, r2.next C O (by omega) ben.1, ne⟩ (by rw [(D.look s2).2.1]; exact ben)
    (look_end O (by omega) s2 hH hS C.foll.1 r2.1.1 r1.1) (epochs_earlier (by omega) hE)).elim

/-! ## 3. The residual with `l` away -/

/-- **`l'` looks from its end and reads a service on `H` while `l` is `LeadAway`**, a condition on one state (and that `l'` looks): the target of `l'` is its end too, its half holds `H` with two colours, all places are those of a service on `H`, and some other robot has an old
target. -/
structure HalfAway (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  look : r.Looks t l'
  home : AtEnd r α c b' l' H t
  split : Split r α c b' H t
  view : Snd w.1.col (plc r α c t) l'
  serve : Serve w.1.col (plc r α c t) (plc r α c t) H
  away : LeadAway r α c b l H t
  old : ∃ j, j ≠ l' ∧ tgt r α c t j ≠ plc r α c t j

/-- **`HalfAway` at `σ` is `HalfServed` with `s = σ`.** -/
theorem HalfAway.halfServed (h : HalfAway r α c b b' l l' H σ) (D : Duo r α c e b b' l l') : HalfServed r α c b' l' H σ σ := by
  obtain ⟨g, k, q, C, F, ne⟩ := h.split
  refine ⟨⟨le_rfl, fun ⟨x, E, hx⟩ => ?_⟩, h.look, h.home, .inr h.view, ?_, fun f _ _ => .inl (way_zero r α c σ f)⟩
  · have hx : x ≤ σ := hx
    obtain ⟨y, y1, y2, -⟩ := SevenLooseCut.next_look D E l'
    omega
  · exact ((mark_of C F ne).level D (D.lead' σ) h.view C.foll.1 F.1.1 (by rw [h.home.1]; exact beneath_end b' H D.b0')).2

/-- **A good view of `l'` from its end beside `Split`**: `l` is exactly at its end with its target `Beneath` the home line, or the state is `HalfAway`. -/
theorem service_away (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (h : AtEnd r α c b' l' H t) (S : Split r α c b' H t) (hS : Snd w.1.col (plc r α c t) l') :
    (plc r α c t l = (b, H) ∧ Beneath b H (tgt r α c t l)) ∨ HalfAway r α c b b' l l' H t := by
  have D := O.duo
  obtain ⟨g, k, q, C, F, ne⟩ := id S
  have M := mark_of C F ne
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have old : ∃ j, j ≠ l' ∧ tgt r α c t j ≠ plc r α c t j := by
    by_contra st
    push Not at st
    refine SevenLastHomeOutServed.rest_over O ht M (D.lead' t) hS (funext fun j => ?_)
    by_cases hj : j = l'
    · rw [hj]; exact h.2.trans h.1.symm
    · exact st j hj
  obtain ⟨a, ha, -, Z, hI | hF⟩ := id hS
  swap
  · exact absurd (one_hue (SevenLastHomeOutFalse.gap_final D (D.lead' t) hF M.1) (SevenLastHomeOutFalse.gap_final D (D.lead' t) hF M.2.1) M.2.2.2) M.2.2.1
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [h.1])).1
  rw [h.1] at top
  obtain rfl : H = Z := top
  have away : LeadAway r α c b l H t → HalfAway r α c b b' l l' H t := fun A => ⟨hl, h, S, hS, (SevenSeenService.serve_of tm (D.lead' t) hI).1, A, old⟩
  rcases z.lt_or_eq with z | z
  · exact .inr (away (.inl z))
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
  have en : plc r α c t l = (b, H) := Prod.ext hb (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead t) hb).1
  exact (beneath_or_away O.symm ht en).imp (fun k => ⟨en, k⟩) away

/-! ## 4. The residual with no leader inside -/

/-- **While no leader has a good view and both are `Beneath` their home lines, a half goes on holding `H` with two colours.** -/
theorem split_lasts (O : Opn r α c e b b' l l' T) (B0 : Both r α c b b' l l' H s) (S : Split r α c b' H s) (dk : Dark r α c s v) (hv : v ≤ T) (sv : s ≤ v) : Split r α c b' H v := by
  have D := O.duo
  obtain ⟨g, k, q, C, F, ne⟩ := S
  have run : ∀ τ, s ≤ τ → τ ≤ v → Both r α c b b' l l' H τ ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨B0, F⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h1 := beneath_step O.symm (by omega) i1.p i1.z (dk τ hτ (by omega) b l (D.lead τ)) C.foll.1 i2.1.1
      have h2 := beneath_step O (by omega) i1.p' i1.z' (dk τ hτ (by omega) b' l' (D.lead' τ)) C.foll.1 i2.1.1
      exact ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, i2.next C O (by omega) i1.p'.1⟩
  exact ⟨g, k, q, C, (run v sv le_rfl).2, ne⟩

/-- **`StuckOld` beside `Split` for the half of `l'`**, a condition on one state: `l'` rests at its end; and if the target of `l` is `Below` its home line and the half of `l` holds `H`, the leaders are `Apart`. -/
structure HalfStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  split : Split r α c b' H t
  home : AtEnd r α c b' l' H t
  hold : Below b H (tgt r α c t l) → HalfHolds r α c b H t → Apart r α c l l'

/-- **With two colours in the team, and followers of both, the leaders are not `Apart`.** -/
theorem two_not_apart (h2 : (palette w.1.col).card = 2) (hu : Hues r α c) : ¬ Apart r α c l l' := fun A => by
  obtain ⟨f, f', hf, hf', ne⟩ := hu
  have h3 : ({w.1.col f, w.1.col f', w.1.col l} : Finset _).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, ne, A.2 f hf, A.2 f' hf', rfl⟩
  have h4 : ({w.1.col f, w.1.col f', w.1.col l} : Finset _) ⊆ palette w.1.col := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact mem_palette w.1.col _
  have := Finset.card_le_card h4
  omega

theorem split_hues (S : Split r α c b' H t) : Hues r α c := by
  obtain ⟨g, k, q, C, -, ne⟩ := S
  exact ⟨q, g, C.foll.2.2, C.foll.1, ne⟩

/-- **`HalfStuck` with leaders that are not `Apart`, the target of `l` `Below` its home line**: some follower of the half of `l` does not rest on `H`; and those of this half that rest are all on `H`, or all on their own rows under `H`. -/
theorem HalfStuck.low (h : HalfStuck r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (nA : ¬ Apart r α c l l') (hz : Below b H (tgt r α c t l)) :
    (∃ f, (Fo r α c f ∧ Own b (plc r α c 0 f).1) ∧ ¬ At r α c H t f) ∧
      ((∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f → At r α c H t f) ∨
        ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f → At r α c (rowOf w.1.col H f) t f) := by
  constructor
  · by_contra hn
    push Not at hn
    exact nA (h.hold hz (halfHolds_of D.symm n8 fun f hf ho => hn f ⟨hf, ho⟩))
  · refine no_rift ?_ h.stuck.rows
    rcases h.stuck.lead with k | k
    · rw [k] at hz; exact absurd hz (SevenLastHomeOutSwing.end_not_below D.b0)
    · exact k.2.1

/-- **`HalfStuck` with `l` at rest at its end too**: the old target is one of a follower. -/
theorem HalfStuck.foll (h : HalfStuck r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hz : tgt r α c t l = (b, H)) : ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f := by
  obtain ⟨i, hi⟩ := h.stuck.old
  refine ⟨i, (SevenLastLeft.foll_or_lead D 0 i).resolve_right fun k => ?_, hi⟩
  rcases k with rfl | rfl
  · exact hi (hz.trans h.stuck.home.1.symm)
  · exact hi (h.home.2.trans h.home.1.symm)

/-! ## 5. From `HalfServed` on -/

/-- The epochs from `σ` on. -/
def servedOnEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := stuckEpochs n κ ρ B J N S + (goneEpochs J N + lowEpochs J N S (steepMoves n κ ρ))

/-- **`HalfServed` beside `Split`**: over in time, or `HalfAway` at once, or `HalfStuck` later.  So the homecoming, and a leader `l` that rests at its end or goes down or outside from it, lead to `HalfStuck`. -/
theorem served_on (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : HalfServed r α c b' l' H s σ) (S : Split r α c b' H σ)
    (hE : r.EpochsBetween (servedOnEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) :
    HalfAway r α c b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ := by
  have D := O.duo
  have σT := epochs_le hE
  have go : Beneath b H (plc r α c σ l) ∧ Beneath b H (tgt r α c σ l) → ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ := fun ⟨p, z⟩ => by
    have en := beneath_end b' H D.b0'
    have p' : Beneath b' H (plc r α c σ l') := by rw [h.home.1]; exact en
    have z' : Beneath b' H (tgt r α c σ l') := by rw [h.home.2]; exact en
    unfold servedOnEpochs at hE
    obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
    have TT := epochs_le hE₂
    obtain ⟨ρ, h1, h2, h3⟩ := firm_stuck (O.mono TT) n8 hB hN hJ (.inl (.inr S)) p z p' z' hE₁
    have S' := split_lasts O ⟨p, z, p', z'⟩ S h2.first (h1.trans TT) h2.good.under.late
    have aim := h3.lead'.resolve_right fun k => k.1.2 S'
    exact ⟨ρ, h1.trans TT, h2, h3, S', ⟨h3.home.2, aim⟩, fun k1 k2 => low_apart O n8 hB hN hJ k2 h2.good.under.place.1 k1 (epochs_earlier h1 hE₂)⟩
  rcases h.view with ⟨H', hH⟩ | hS
  · right
    obtain ⟨g, k, q, C, F, -⟩ := id S
    obtain rfl : H = H' := F.1.1.symm.trans (hH.1 g (D.inner σ C.foll.1))
    refine go (home_beneath O.symm σT hH (.inl ?_))
    have hL := (hH.2.1 b l (D.lead σ)).1.1
    refine hL.lt_of_ne fun z => ?_
    obtain ⟨β, p, hp, off⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact off (offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm))
    · exact off (congrArg Prod.fst h.home.1)
  · rcases service_away O σT h.look h.home S hS with ⟨k1, k2⟩ | k
    · exact .inr (go ⟨by rw [k1]; exact beneath_end b H D.b0, k2⟩)
    · exact .inl k

/-- **`HalfServed` beside `Split`, two colours in the team**: over in time, or `HalfAway` at once; or `HalfStuck` later, and there either `l` rests at its end and a follower has an old target, or the target of `l` is `Below` its home line, some follower of the
half of `l` does not rest on `H`, and those of this half that rest are all on `H` or all on their own rows. -/
theorem served_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h2 : (palette w.1.col).card = 2) (h : HalfServed r α c b' l' H s σ) (S : Split r α c b' H σ)
    (hE : r.EpochsBetween (servedOnEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) :
    HalfAway r α c b b' l l' H σ ∨ ∃ ρ ≤ T, HalfStuck r α c b b' l l' H ρ ∧
      ((tgt r α c ρ l = (b, H) ∧ ∃ f, Fo r α c f ∧ tgt r α c ρ f ≠ plc r α c ρ f) ∨
        (Below b H (tgt r α c ρ l) ∧ (∃ f, (Fo r α c f ∧ Own b (plc r α c 0 f).1) ∧ ¬ At r α c H ρ f) ∧
          ((∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → tgt r α c ρ f = plc r α c ρ f → At r α c H ρ f) ∨
            ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → tgt r α c ρ f = plc r α c ρ f → At r α c (rowOf w.1.col H f) ρ f))) := by
  refine (served_on O n8 hB hN hJ h S hE).imp id fun ⟨ρ, h1, _, h3⟩ => ⟨ρ, h1, h3, ?_⟩
  exact h3.stuck.lead.imp (fun k => ⟨k, h3.foll O.duo k⟩) fun k => ⟨k.1.1, h3.low O.duo n8 (two_not_apart h2 (split_hues S)) k.1.1⟩

/-- **What is taken out at a homecoming is not over yet**: at `HalfServed` with a homecoming, while a follower has its target off `H`, the start is not over. -/
theorem served_home_open (D : Duo r α c e b b' l l') (h : HalfServed r α c b' l' H s σ) (hH : HomeX (plc r α c σ) H) (hf : Fo r α c f) (ne : (tgt r α c σ f).2 ≠ H) : ¬ Over r α c σ := by
  have o' : offs b' (plc r α c σ l').1 = 0 := by rw [h.home.1]; exact offs_base D.b0'
  have o : 0 < offs b (plc r α c σ l).1 := by
    refine (hH.2.1 b l (D.lead σ)).1.1.lt_of_ne fun z => ?_
    obtain ⟨β, p, hp, off⟩ := hH.2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact off (offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm))
    · exact off (congrArg Prod.fst h.home.1)
  rintro (k | k | ⟨Z, k1, k2, -⟩)
  · have h2 := k.2 (fun _ => 0) fun _ => by norm_num
    have h4 := (h2.1 b (D.lead σ).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) (by simpa using (D.lead σ).2)).2
    simp only [zero_mul, add_zero] at h4
    refine h4 ?_
    unfold offs at o; rw [ite_eq_right D.b0] at o
    unfold Outside; rw [ite_eq_right D.b0]; exact o
  · have h1 : offs b' (plc r α c σ l').1 = 2 / 5 := (k b' l' (D.lead' σ)).1.1
    rw [o'] at h1; norm_num at h1
  · have e1 : (plc r α c σ f).2 = Z := k1.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) (D.inner σ hf)
    exact ne ((k2 f (D.inner σ hf)).trans (e1.symm.trans (hH.1 f (D.inner σ hf))))

/-- **What is left of the field `half` of `EndLeft` at a state `s`**, for the leader `l'`, on every height `H`: `HalfServed` within one epoch, with `Split` still there, and `HalfAway` at the same time or `HalfStuck` later. -/
def HalfStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (HalfAway r α c b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

/-- The epochs of `halfStep_of`. -/
def servedStepEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (1 + goneEpochs J N) + servedOnEpochs n κ ρ B J N S

/-- **`HalfStep` holds at every state of an open run** with enough epochs left. -/
theorem halfStep_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    HalfStep r α c b b' l l' s T := by
  intro H S h
  unfold servedStepEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have TT := epochs_le hE₂
  obtain ⟨σ, h1, h2, h3⟩ := serves_split (O.mono TT) hB hN hJ S h hE₁
  exact ⟨σ, h1.trans TT, ⟨h2, h3⟩, served_on O n8 hB hN hJ h2 h3 (epochs_earlier h1 hE₂)⟩

/-! ## 6. Case B with both leaders home -/

/-- **The residual of case B with both leaders home**: `HomeStuck` up to `T₁`, and at every state up to `T₁`, for both leaders, `SunkHalf` and `HalfStep`. -/
structure HomeHalfServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  stuck : HomeStuck r α c b b' l l' t T₁
  sunk : ∀ s ≤ T₁, SunkHalf r α c b b' l l' s T ∧ SunkHalf r α c b' b l' l s T
  half : ∀ s ≤ T₁, HalfStep r α c b b' l l' s T ∧ HalfStep r α c b' b l' l s T

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeHalfServed` for one of the leaders. -/
theorem over_or_homeHalfServed (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeHalfServed r α c b b' l l' t T₁ T ∨ HomeHalfServed r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E₁ := epochs_fewer hE₂ (Nat.le_add_right _ _)
  have E₂ := epochs_fewer hE₂ (Nat.le_add_left _ _)
  have h1 : ∀ s ≤ T₁, SunkHalf r α c b b' l l' s T := fun s hs => sunkHalf_of O n8 hB hN hJ (epochs_earlier hs E₁)
  have h2 : ∀ s ≤ T₁, SunkHalf r α c b' b l' l s T := fun s hs => sunkHalf_of O.symm n8 hB.symm hN hJ (epochs_earlier hs E₁)
  have h3 : ∀ s ≤ T₁, HalfStep r α c b b' l l' s T := fun s hs => halfStep_of O n8 hB hN hJ (epochs_earlier hs E₂)
  have h4 : ∀ s ≤ T₁, HalfStep r α c b' b l' l s T := fun s hs => halfStep_of O.symm n8 hB.symm hN hJ (epochs_earlier hs E₂)
  rcases over_or_homeStuck D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | h | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨h1 s hs, h2 s hs⟩, fun s hs => ⟨h3 s hs, h4 s hs⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨h2 s hs, h1 s hs⟩, fun s hs => ⟨h4 s hs, h3 s hs⟩⟩)

end time

end SevenLastHomeOutHalfServed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
