module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfway

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: what follows `Lift`, leaders of a colour that no follower has

Hub task 7877, after 7864 (`SevenLastHomeOutHalfway.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: after `Lift` the start is over in time, or a later state is of one kind, `Regained`: the leader `l` rests exactly at `(b, H)`,
looks, and sees a service on `H`.  `Regained` is not shown to end, nor shown to be impossible.

## Results

1. **`lift_rises`, `final_rises`**, item (1) in full: the final view at a `Lift` sends the leader that looks straight up on its base column towards `(β, Z)`, `Z > H`; it gets there, or it rises by at least the least move.
2. **`halfway_or_regained`**, item (2) up to `Regained`: from `Halfway`, any colours, the start is over in time, or there is a `Lift` and after it (or at the same time) a `Regained`, on the same height.
3. **`over_or_outRegained`, `over_or_homeRegained`**, item (3) up to `Regained`: the residual of case B with both leaders home, where a `Lift` counts only if a `Regained` follows it.  `OutRegained.outLift`: the new residual implies the old one, `OutLift`.

## Why

* **The history** (`Past`).  Up to the first `Lift` a follower does not go up, but for two kinds: one that takes the colour of the leaders for its own, near the row of this colour; and one whose colour no other follower has, near `H`.  At a `Lift` every
  follower is exactly on its row under `Z`, so it is of neither kind, and its target is not above its row (`aloft_of`).
* **No follower gives a last signal in its true colour** (`apart_read`, `apart_look`), since no leader has a follower's colour.  A follower that looks stays, or takes the colour of the leaders and stays near the row of that colour, or obeys a signal
  downwards.  So a follower that is once below its row under `Z` stays below it (`Aloft.next`).
* **A follower `j` below its row** (`Aloft.lost_ends`).  It is in the half of `l'`, since the followers of the half of `l` rest on `H`.  A final view of `l` would need a leader of the colour of `j` in this half; there is none.  So `l` is blind from then
  on, and a blind leader beside a resting follower ends the start (`SevenLastHomeAlone.blind_over`).
* **All followers on their rows** (`Aloft.ends`).  If `l'` stays inside, `l` is blind.  So `l'` comes to its base column or outside, and from then on it sees no service (`Aloft.other_final`).  If it has no good view, it is blind.  If it has one, both leaders are on
  their base columns between the lowest row and `Z`.  Then the target of `l` is there too, all views are final, and the start ends (`Aloft.calm_ends`); or it is not, and `l` is blind after its next look (`Aloft.low_ends`).
* **What is left.**  A good view that is not final is a service on `H` with `l` at `(b, H)` (`Aloft.service`).  If `l'` has it, all of the above holds.  If `l` has it, `l` is at rest there: this is `Regained`.

By hand, not proved: at a `Lift` the target of `l` is below `H`, so for `Regained` the scheduler must stop `l` exactly on `H` on a later way up to `Z`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` to `t`).  *Home* is `home`, `home'` (both leaders on their base columns), *Read* is `R : Reads` at `t`.  *Apart* is `A : Apart` (the leaders share a colour that no follower
has).  *Pair* is `hg`, `hh`, `gh`, `hc`, `gH`, `hH` (two followers `g`, `h` of one colour, `g` on `H`, `h` within `1/4` of `H`).  *Stand* is `K : Stand`, *Aloft* is `S : Aloft` at `s` or `t`, *Inner* is `z`, `z'` (no leader outside), *Team* is
`tm : Team`.  *None* is `no` (no state is `Regained`: at `t`, or from `s` to `T`).  `hE` is the number of epochs, given in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRegained`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeRegained` for one of the two leaders; `regainEpochs` |
| **`over_or_outRegained`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutRegained`; `regainEpochs` |
| `OutRegained.outLift` | `h : OutRegained` | PROVED: `OutLift` |
| `regained_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutRegained`; `fallEpochs` |
| `falsely_or_regained` | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` from `σ` | PROVED: the half of `l` is not `Mixed`, and a `FalseStart`, `Halfway`, `Lift`, `Regained` in this order; `fallEpochs` |
| **`halfway_or_regained`** (item 2) | `S : Halfway` at `s`, Open (no `ht`), Eight, Colours, Low, `hE` | PROVED: a `Lift` and then a `Regained`; `gainEpochs` |
| **`lift_rises`** (item 1) | `L : Lift` at `t`, Open | PROVED, one look |
| `final_rises` (item 1) | Team, `ho` (even), `hp`, `hT`, `hH`, `hW` (no homecoming, no complete break), `hin` (no leader outside), `ha`, `hI` (a final view of `p`), `hex` (a follower on its row), `hq`, `hne`, `hab` (no follower has the colour of the other leader) | PROVED, one look |
| `aloft_of` | `L : Lift`, `S : Kept`, `P : Past`, `K : Crew`, all at `t`; Duo, Eight, Colours | PROVED: `Stand` and `Aloft`, one state |
| **`Aloft.ends`** | Aloft, Open (no `ht`), Eight, Stand, Low, `hE` | PROVED: a `Regained`; `aloftEpochs` |
| `Aloft.lost_ends` | Aloft, Open (no `ht`), Stand, None, Low, `hj`, `lo` (the follower `j` is below its row), `hE` | PROVED: contradiction; `J + N + 4` |
| `Aloft.calm_ends` | Aloft, Open (no `ht`), Eight, Stand, None, `F` (all followers on their rows from `s` to `T`), `R`, `R'` (places and targets of both leaders in `Range`), `hE` | PROVED: contradiction; `43 · size` |
| `Aloft.low_ends` | Aloft, Open (no `ht`), Stand, None, Low, `out` (the target of `l` is not in `Range`), `hE` | PROVED: contradiction; `J + N + 5` |
| `Aloft.run`, `Aloft.next` | Aloft, Open (`run`: no `ht`), Stand, None | PROVED: `Aloft` lasts |
| `Aloft.other_final` | Aloft, Open (no `ht`), Stand, `F : Firm`, `i0` (`l'` is not inside), `hl`, `hS` (`l'` looks and has a good view) | PROVED: the view is final |
| `Aloft.good` | Aloft, Open (no `ht`), Stand, None, `hl`, `hS` (`l` looks and has a good view) | PROVED: the view is final |
| `Aloft.service` | Aloft, Open (no `ht`), Stand, `hp`, `hl`, `hS`, `nf` (a good view of a leader that is not final) | PROVED: a service on `H`, `l` at `(b, H)` |
| `Aloft.final_look` | Aloft, Open, Stand, Inner, `hp`, `hl`, `hF` (a final view of a leader) | PROVED, one look |
| `Aloft.final` | Aloft, Duo, Stand, Team, Inner, `hp`, `hF` | PROVED, one state |
| `Aloft.no_home` | Aloft, Duo, Stand | PROVED: no homecoming |
| `Firm.sees` | `F : Firm`, Duo, Apart, `R`, `R'` (the places of both leaders in `Range`), `hp` | PROVED: the view is final |
| `Stand.level`, `Stand.below` | Stand; `below`: `hj`, `hc` (a follower of another colour than `g`) | PROVED |
| `Past.next` | `P : Past`, `S : Kept`, Open, `K : Crew`, Apart, `hh`, `gh`, `hc` (`h` in the half of `l`, of the colour of `g`) | PROVED, one event |
| `past_of` | `S : Served`, Duo | PROVED |
| `apart_look` | Open, Apart, Pair, `hX` (no homecoming), `p0` (`l` is not inside), `hi`, `hl` (a follower looks) | PROVED, one look |
| `apart_read` | Duo, Apart, Pair, `V : Views` (a final reading by a robot) | PROVED, one state |
| `final_of_rows`, `final_range` | as stated | PROVED, one view |
| `rank_ne`, `lead_col`, `near_mix`, `leadRow_far`, `Range.mix` | as stated | PROVED |
| `leadRow`, `Past`, `Stand`, `Aloft`, `Regained`, `Range`, `Firm`, `OutRegained`, `HomeRegained`, `aloftEpochs`, `gainEpochs`, `fallEpochs`, `regainEpochs` | | DEFINED |

All of this is proof, except the remark marked "by hand"; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Regained`**: what follows it, and whether it occurs.  Neither a state nor a run with it is given, nor a proof that there is none.  Item (2) is open there, and item (3) with it.  It needs `Apart`, so at least three colours (`Apart.three`).
* Whether `Lift` or `Halfway` occurs in a run is not settled.  `Past` records only that a follower does not go up, not which signal called it.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* That `OutRegained` is strictly smaller than `OutLift` is not proved, only that it implies `OutLift`.  Whether it occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeRegained` is stated for one only.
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

namespace SevenLastHomeOutLift

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two FalseStart)
open SevenLastHomeOutBack (OutCalled)
open SevenLastHomeOutFalse (Served Halfway Mixed Sent)
open SevenLastHomeOutHalfway

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β ρ Z : ℝ} {p q : Fin n} {z : ℝ × ℝ} {a : Fin m}

/-- **What a final view does to a leader if no follower has the colour of the other leader**: it goes straight to `(β, Z)`, all the way or a part of it, and this part is at least the least move `ρ`. -/
theorem final_rises (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hT : Turn col x p ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p a) Z) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Z f = 0) {β' : ℝ} (hq : Leads x β' q) (hne : β' ≠ β)
    (hab : ∀ f, Foll n (x f).1 → col f ≠ col q) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ z = partWay (x p) (β, Z) s ∧ (s = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x p) z) := by
  obtain ⟨Q, σ, s, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x p).1 := fun hu => hu β hp.1 hp.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hp.1 hw' hp.2
  have hN : ∀ q ∈ seenBy col x p a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Z, .inr hI⟩
  have h' : Team (lower (x p).2 x) col e := Service.team_shift h _
  have hI' := SevenSeenOver.final_down (x p).2 hI
  rw [SevenSeenOver.seenBy_down] at hI'
  have hC := SevenSeenOver.lead_call (i := p) (b := b') (x := lower (x p).2 x) h' ho hQ (sub_self _) hp hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [SevenSeenOver.gap_lower]; exact hg⟩) ht
  have hqp : q ≠ p := fun e' => hne (wide_unique h.n5 hq.1 hp.1 hq.2 (e' ▸ hp.2))
  rcases hC with ⟨-, rfl⟩ | ⟨hnc, -⟩
  · refine ⟨s, b0, b1, ?_, hd⟩
    rw [hz]; exact congrArg (fun y => partWay (x p) y s) (Prod.ext rfl (sub_add_cancel _ _))
  · refine absurd (.inr ⟨β', hq.1, hne, (lower (x p).2 x q, col q), hQ.mem hqp, h.lead_near hq, fun v hv hf => ?_⟩) hnc
    obtain ⟨f, -, rfl⟩ := (hQ v).1 hv
    exact hab f hf

/-- In a final view for `Z` a leader on its base column is between the lowest row and `Z`. -/
theorem final_range (h : Team x col e) (hp : Leads x β p) (hF : InFinal n (palette col) (seenBy col x p a) Z) {β' : ℝ} (hq : Leads x β' q) (hx : (x q).1 = β') :
    row Z (palette col).card ≤ (x q).2 ∧ (x q).2 ≤ Z := by
  have low : ∀ d, row Z (palette col).card ≤ row Z (rk (palette col) d) ∧ row Z (rk (palette col) d) ≤ Z := fun d => by
    have h1 : (rk (palette col) d : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have h2 : (0 : ℝ) ≤ rk (palette col) d := Nat.cast_nonneg _
    unfold row; constructor <;> linarith
  have h0 : row Z (palette col).card ≤ Z := (low a).1.trans (low a).2
  rcases SevenSeenOver.home_place h (fun f hf => ne_of h hf hp) hF hq hx with ⟨h1, -⟩ | h1 | ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
  · rw [h1]; exact low _
  · rw [h1]; exact ⟨h0, le_rfl⟩
  · exact ⟨(low _).1.trans h1, h2⟩
  · exact ⟨h1, h2⟩

/-- **Places of a final phase**: every follower is on its row under `Z`, and each leader is on a way of the service or it is on its base column between the lowest row and `Z`, with a colour that no follower has. -/
theorem final_of_rows (h : Team x col e) (hp : Leads x β p) (rows : ∀ f, Foll n (x f).1 → gap col x Z f = 0)
    (lead : ∀ β' q, Leads x β' q → Reach n (palette col) (seenBy col x p a) β' Z (x q) ∨
      ((∀ f, Foll n (x f).1 → col f ≠ if q = p then a else col q) ∧ (x q).1 = β' ∧ row Z (palette col).card ≤ (x q).2 ∧ (x q).2 ≤ Z)) :
    InFinal n (palette col) (seenBy col x p a) Z := by
  have get : ∀ v ∈ seenBy col x p a, Foll n v.1.1 → ∃ f, v = (x f, col f) ∧ Foll n (x f).1 := fun v hv hf => by
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨f, by rw [ite_eq_right (ne_of h hf hp)], hf⟩
  have off0 : ∀ v ∈ seenBy col x p a, Foll n v.1.1 → off (palette col) Z v = 0 := fun v hv hf => by
    obtain ⟨f, rfl, hf⟩ := get v hv hf
    exact rows f hf
  refine ⟨fun v hv hf => ?_, fun β' hβ v hv hw => ?_⟩
  · have h0 := off0 v hv hf
    exact ⟨by rw [h0, abs_zero]; norm_num, fun hn => absurd h0 hn⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
    refine .inr (.inr (.inr ⟨fun v hv hf => sub_eq_zero.1 (off0 v hv hf), ?_⟩))
    rcases lead β' q ⟨hβ, hw⟩ with h1 | ⟨h1, h2, h3, h4⟩
    · exact .inl h1
    · refine .inr ⟨fun v hv hf => ?_, h2, h3, h4⟩
      obtain ⟨f, rfl, hf⟩ := get v hv hf
      exact h1 f hf

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' h i j p : Fin w.1.n}
  {s t σ τ u v T T₁ N J : ℕ} {H B X Z β : ℝ} {a : Fin w.1.m}

/-! ## 2. A look of a follower while the leaders are `Apart` -/

/-- The row of the colour of the leaders, if the row of the colour of `g` is `H`. -/
def leadRow (w : SepWorld) (H : ℝ) (g l : Fin w.1.n) : ℝ := H + rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col l)

/-- Two robots of different colours have ranks that differ by at least one. -/
theorem rank_ne (h : w.1.col i ≠ w.1.col j) : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col j) ∨ (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by
  rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col i)) (rk (palette w.1.col) (w.1.col j)) with h1 | h1 | h1
  · exact .inl (by exact_mod_cast h1)
  · exact absurd (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h1) h
  · exact .inr (by exact_mod_cast h1)

/-- The colour of a leader is that of `l`. -/
theorem lead_col (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) : w.1.col p = w.1.col l := by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [rfl, A.1.symm]

/-- **What a follower reads while the leaders are `Apart`**: `g` rests on `H` and `h` has its colour and is near it.  Then the row of this colour is `H`; and the robot takes the colour of the leaders for its own, or it is exactly on the row
of the colour that it takes. -/
theorem apart_read (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hg : Fo r α c g) (hh : Fo r α c h) (gh : g ≠ h) (hc : w.1.col h = w.1.col g) (gH : (plc r α c t g).2 = H)
    (hH : |(plc r α c t h).2 - H| ≤ 1 / 4) (V : Views w.1.col (plc r α c t) i a X) :
    rowOf w.1.col X g = H ∧ (a = w.1.col l ∨ (plc r α c t i).2 = row X (rk (palette w.1.col) a)) := by
  have ex : ∀ {f}, f ≠ i → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f := fun {f} fi hf => by
    by_contra hn
    obtain ⟨β, p, hp, hpc, -⟩ := (V.others f fi (D.inner t hf).foll).2 (sub_ne_zero.2 hn)
    exact A.2 f hf (hpc.symm.trans (lead_col D A hp))
  have ow : a = w.1.col l ∨ (plc r α c t i).2 = row X (rk (palette w.1.col) a) := by
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 (sub_ne_zero.2 h2)
    exact h1 (hpc.symm.trans (lead_col D A hp))
  refine ⟨?_, ow⟩
  by_cases gi : g = i
  · subst gi
    have h1 := ex (Ne.symm gh) hh
    have h2 : rowOf w.1.col X h = rowOf w.1.col X g := by unfold rowOf; rw [hc]
    rw [h1, h2] at hH
    have ho := V.own.1
    rw [gH] at ho
    obtain ⟨a1, a2⟩ := abs_le.1 hH
    obtain ⟨a3, a4⟩ := abs_le.1 ho
    unfold rowOf row at a1 a2
    unfold row at a3 a4
    have ag : a = w.1.col g := rk_close V.mem (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rcases ow with k | k
    · exact absurd (ag.symm.trans k) (A.2 g hg)
    · rw [ag, gH] at k; exact k.symm
  · rw [← ex gi hg, gH]

/-- **One look of a follower while the leaders are `Apart`** and `l` is not inside: it stays; or it takes the colour of the leaders for its own and stays within `1/4` of the row of this colour; or it is in the half of `l'`, and obeys a signal. -/
theorem apart_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hg : Fo r α c g) (hh : Fo r α c h) (gh : g ≠ h) (hc : w.1.col h = w.1.col g) (gH : (plc r α c t g).2 = H)
    (hH : |(plc r α c t h).2 - H| ≤ 1 / 4) (hX : ¬ ∃ H, HomeX (plc r α c t) H) (p0 : 0 ≤ offs b (plc r α c t l).1) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (|(plc r α c t i).2 - leadRow w H g l| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - leadRow w H g l| ≤ 1 / 4) ∨
      (¬ InHalf r α c b i ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hX hi'.foll hT with k | k | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact .inl (by rw [k])
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT k with k | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl (by rw [k])
    obtain ⟨hr, ha⟩ := apart_read D A hg hh gh hc gH hH V
    by_cases al : a = w.1.col l
    · right; left
      have er : row X (rk (palette w.1.col) a) = leadRow w H g l := by
        unfold leadRow; rw [al, ← hr]; unfold rowOf row; ring
      have ow := V.own.1
      rw [er] at ow ez
      refine ⟨ow, ?_⟩
      obtain ⟨a1, a2⟩ := abs_le.1 ow
      obtain ⟨a3, a4⟩ := abs_le.1 hs
      have := hull a1 a2 a3 a4 g0 g1
      rw [ez, show (plc r α c t i).2 + γ * (leadRow w H g l + s - (plc r α c t i).2) - leadRow w H g l =
        ((plc r α c t i).2 - leadRow w H g l) + γ * (s - ((plc r α c t i).2 - leadRow w H g l)) by ring]
      exact abs_le.2 this
    · left
      have e0 := ha.resolve_left al
      have s0 : s = 0 := by
        by_contra hn
        obtain ⟨β, p, hp, hpc, -⟩ := hs0 hn
        exact al (hpc.symm.trans (lead_col D A hp))
      rw [ez, s0, ← e0]; ring
  · right; right
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd p0 (not_le.2 sg)
    exact ⟨fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) (by rw [D.column t hi]; exact h.2) own), low⟩

/-! ## 3. The history up to the first `Lift` -/

/-- **What is kept of the calls**, up to the first `Lift`: in the half of `l` who has others of two colours beside it rests on `H`; and each follower does not go up, or it is near the row of the colour of the leaders, or it is the one whose
colour no other follower has, near `H`. -/
structure Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (g l : Fin w.1.n) (t : ℕ) : Prop where
  two : ∀ j, InHalf r α c b j → Two r α c j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  foll : ∀ j, Fo r α c j → (tgt r α c t j).2 ≤ (plc r α c t j).2 ∨ (|(plc r α c t j).2 - leadRow w H g l| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - leadRow w H g l| ≤ 1 / 4) ∨
    (¬ Two r α c j ∧ |(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4)

/-- `Served` gives `Past`. -/
theorem past_of (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') : Past r α c b H g l t := by
  refine ⟨fun j hj tj => ?_, fun j hj => ?_⟩
  · refine ((S.foll j hj.1).resolve_right fun k => ?_).2 (.inl tj)
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.1)
  · rcases S.foll j hj with ⟨h1, h2⟩ | h1
    · by_cases tj : Two r α c j
      · obtain ⟨h3, h4⟩ := h2 (.inl tj)
        exact .inl (h4.trans h3.symm).le
      · exact .inr (.inr ⟨tj, h1⟩)
    · exact .inl h1.2.1

/-- A way between two places within `1/4` of `y` is within `1/4` of `y`. -/
theorem near_mix {y u v : ℝ} (h1 : |u - y| ≤ 1 / 4) (h2 : |v - y| ≤ 1 / 4) (b0 : 0 ≤ β) (b1 : β ≤ 1) : |u + β * (v - u) - y| ≤ 1 / 4 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have := hull a1 a2 a3 a4 b0 b1
  rw [show u + β * (v - u) - y = (u - y) + β * ((v - y) - (u - y)) by ring]
  exact abs_le.2 this

/-- The row of the colour of the leaders is not near `H`. -/
theorem leadRow_far (A : Apart r α c l l') (hg : Fo r α c g) : ¬ |H - leadRow w H g l| ≤ 1 / 4 := fun h => by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold leadRow at h1 h2
  rcases rank_ne (A.2 g hg) with k | k <;> linarith

/-- **`Past` lasts** while the state is `Kept`. -/
theorem Past.next (P : Past r α c b H g l t) (S : Kept r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Crew r α c b g g') (A : Apart r α c l l') (hh : InHalf r α c b h) (gh : g ≠ h)
    (hc : w.1.col h = w.1.col g) : Past r α c b H g l (t + 1) := by
  have D := O.duo
  have mv : ∀ {j β}, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := fun h => by rw [h]; rfl
  have look : ∀ {i}, Fo r α c i → r.Looks t i → _ := fun {i} hi hl =>
    apart_look O ht A K.mg.1 hh.1 gh hc (S.rest g (.inl rfl)).1 (S.half h hh).1 (S.no_home D K) S.place.1 hi hl
  refine ⟨fun j hj tj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := P.two j hj tj
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases look hj.1 hl with k | ⟨k, -⟩ | ⟨k, -⟩
      · exact k.trans h1
      · rw [h1] at k; exact absurd k (leadRow_far A K.mg.1)
      · exact absurd hj k
  · rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      rcases P.foll j hj with k | ⟨k1, k2⟩ | ⟨k, k1, k2⟩
      · left; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)]
      · exact .inr (.inl ⟨near_mix k1 k2 b0 b1, k2⟩)
      · exact .inr (.inr ⟨k, near_mix k1 k2 b0 b1, k2⟩)
    · rw [e1]
      rcases look hj hl with k | k | ⟨-, k⟩
      exacts [.inl k.le, .inr (.inl k), .inl k]

/-! ## 4. The state after `Lift` -/

/-- **What is fixed after a `Lift`**: the leaders are `Apart`; `g` is a follower of the half of `l` with one of its colour on each side; its row under `Z` is `H`; no follower has a higher row than `H`; all followers of the half of `l` have
the colour of `g`, and some follower has another one. -/
structure Stand (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' g : Fin w.1.n) (H Z : ℝ) : Prop where
  apart : Apart r α c l l'
  mg : InHalf r α c b g
  mid : Middle r α c b g
  lev : rowOf w.1.col Z g = H
  rows : ∀ j, Fo r α c j → rowOf w.1.col Z j ≤ H
  half : ∀ j, InHalf r α c b j → w.1.col j = w.1.col g
  low : ∃ m, Fo r α c m ∧ w.1.col m ≠ w.1.col g

/-- **The state after a `Lift`**, places and targets: the followers of the half of `l` rest on `H`; no follower is above its row under `Z`, and who is below it has its target below it; `l` is not inside; `l'` is not above `H`, or it is not
inside; no leader is above `Z`. -/
structure Aloft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H Z : ℝ) (t : ℕ) : Prop where
  rest : ∀ j, InHalf r α c b j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  down : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ rowOf w.1.col Z j ∧ (tgt r α c t j).2 ≤ rowOf w.1.col Z j ∧ ((plc r α c t j).2 < rowOf w.1.col Z j → (tgt r α c t j).2 < rowOf w.1.col Z j)
  lead : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  high : (plc r α c t l).2 ≤ Z ∧ (tgt r α c t l).2 ≤ Z
  other : ((plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H) ∨ (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1)
  high' : (plc r α c t l').2 ≤ Z ∧ (tgt r α c t l').2 ≤ Z

/-- **The residual, a condition on one state**: the state is `Aloft`; the leader `l` rests exactly at `(b, H)`, looks, and sees a service on `H`. -/
structure Regained (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  state : ∃ g Z, Stand r α c b l l' g H Z ∧ Aloft r α c b b' l l' H Z t
  looks : r.Looks t l
  place : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)
  view : ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) H

/-- `y` is on the base column `β`, between the lowest row and `Z`. -/
def Range (w : SepWorld) (β Z : ℝ) (y : ℝ × ℝ) : Prop := y.1 = β ∧ row Z (palette w.1.col).card ≤ y.2 ∧ y.2 ≤ Z

theorem Range.mix {y y' : ℝ × ℝ} {s : ℝ} (h : Range w β Z y) (h' : Range w β Z y') (s0 : 0 ≤ s) (s1 : s ≤ 1) : Range w β Z (partWay y y' s) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  obtain ⟨m1, m2⟩ := hull h2 h3 k2 k3 s0 s1
  exact ⟨by show y.1 + s * (y'.1 - y.1) = β; rw [h1, k1]; ring, m1, m2⟩

theorem Stand.level (K : Stand r α c b l l' g H Z) : Z = H + rk (palette w.1.col) (w.1.col g) + 1 / 2 ∧ H + 3 / 2 ≤ Z := by
  have h1 := K.lev
  have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  unfold rowOf row at h1
  constructor <;> linarith

/-- The row of a follower with another colour is at least `1` below `H`. -/
theorem Stand.below (K : Stand r α c b l l' g H Z) (hj : Fo r α c j) (hc : w.1.col j ≠ w.1.col g) : rowOf w.1.col Z j ≤ H - 1 := by
  have h1 := K.rows j hj
  have h2 := K.level.1
  unfold rowOf row at h1 ⊢
  rcases rank_ne hc with k | k <;> linarith

theorem Aloft.no_home (S : Aloft r α c b b' l l' H Z t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain ⟨m, hm, hc⟩ := K.low
  have h1 := hH.1 g (D.inner t K.mg.1)
  have h2 := hH.1 m (D.inner t hm)
  have h3 := (S.rest g K.mg).1
  have h4 := (S.down m hm).1
  have h5 := K.below hm hc
  linarith

/-- **In a final view the level is `Z`, and both leaders are on their base columns**, between the lowest row and `Z`. -/
theorem Aloft.final (S : Aloft r α c b b' l l' H Z t) (D : Duo r α c e b b' l l') (K : Stand r α c b l l' g H Z) (tm : Team (plc r α c t) w.1.col e) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) :
    X = Z ∧ gap w.1.col (plc r α c t) Z g = 0 ∧ Range w b Z (plc r α c t l) ∧ Range w b' Z (plc r α c t l') := by
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have g0 : gap w.1.col (plc r α c t) X g = 0 := by
    by_contra hne
    obtain ⟨β', q, hq, -, hcl, -⟩ := SevenSeenInside.final_off hF (D.inner t K.mg.1) (ne_of tm (fo K.mg.1) hp) fun h => hne (by rw [← lev_gap, h, sub_self])
    obtain ⟨h, m, hc, d⟩ := K.mid.closer D tm K.mg hq
    exact absurd (hcl h (ne_of tm (fo m.1) hp) (D.inner t m.1) hc) (not_le.2 d)
  obtain rfl : X = Z := by
    have h1 := K.level.1
    have h2 := (S.rest g K.mg).1
    unfold gap rowOf row at g0; linarith
  have hx : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.lead.1).trans (offs_base D.b0).symm)
  have hx' : (plc r α c t l').1 = b' := by
    have two : ∀ k : 0 ≤ offs b' (plc r α c t l').1, (plc r α c t l').1 = b' := fun k => offs_inj D.b0' ((le_antisymm z' k).trans (offs_base D.b0').symm)
    rcases S.other with ⟨k, -⟩ | ⟨k, -⟩
    swap
    · exact two k
    rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = p then a else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact h
    · exact congrArg Prod.fst h
    · exact h
    · have h1 : X - 1 / 3 ≤ (plc r α c t l').2 := SevenLastMono.service_high h
      linarith [K.level.2]
    · exact h
  exact ⟨rfl, g0, ⟨hx, final_range tm hp hF (D.lead t) hx⟩, hx', final_range tm hp hF (D.lead' t) hx'⟩

/-- **The new target of a leader with a final view** is in the same range. -/
theorem Aloft.final_look (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hF : SeesFinal r α c t p) :
    (Range w b Z (plc r α c t l) ∧ Range w b' Z (plc r α c t l')) ∧ Range w β Z (tgt r α c (t + 1) p) := by
  have D := O.duo
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, X, hF⟩ := hF
  obtain ⟨rfl, g0, R, R'⟩ := S.final D K tm z z' hp hF
  refine ⟨⟨R, R'⟩, ?_⟩
  have Rp : Range w β X (plc r α c t p) := by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [R, R']
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even hp (D.look hl).2.2 (S.no_home D K) (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']) ha hF ⟨g, (D.inner t K.mg.1).foll, g0⟩
  rw [ez]
  refine Rp.mix ?_ s0 s1
  have top : row X (palette w.1.col).card ≤ X := Rp.2.1.trans Rp.2.2
  rcases h with ⟨-, h⟩ | ⟨-, h1, ⟨f, -, -, h⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
  · rw [h]; exact ⟨rfl, top, le_rfl⟩
  · have h2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    exact ⟨h1, by rw [h]; unfold rowOf row; linarith, by rw [h]; linarith [rowOf_le w.1.col X f]⟩
  · rw [h]; exact Rp
  · exact ⟨h1, by rw [h]; exact top, h.le⟩

/-- **A good view of a leader that is not final** is a service on `H`, and `l` is exactly at `(b, H)`. -/
theorem Aloft.service (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) (nf : ¬ SeesFinal r α c t p) :
    (∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H) ∧ plc r α c t l = (b, H) ∧ (plc r α c t p).2 ≤ H ∧ (tgt r α c (t + 1) p).2 ≤ H := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  swap
  · exact absurd ⟨a, ha, X, hF⟩ nf
  have hx : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.lead.1).trans (offs_base D.b0).symm)
  obtain ⟨t1, t2⟩ := SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) hx
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have gH := (S.rest g K.mg).1
  have hK := K.level
  have hXH : X = H := by
    have hf := (D.inner t K.mg.1).foll
    rcases (Sv.foll g hf).2 with ⟨-, h | h⟩ | ⟨-, -, -, b₁, l₁, h1, h2, h3, -⟩
    · linarith
    · -- the level would be `Z`, and all followers on their rows
      exfalso
      obtain rfl : X = Z := by unfold rowOf row at h; linarith
      refine nf ⟨a, ha, X, final_of_rows tm hp (fun f hf => ?_) fun β' q hq => .inl (hI.2.2 β' hq.1 _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩) hq.2)⟩
      have hj : Fo r α c f := D.inner 0 (inner_of tm hf)
      have d1 := (S.down f hj).1
      have d2 := K.rows f hj
      unfold gap
      rcases (Sv.foll f hf).2 with ⟨-, h | h⟩ | ⟨h, -⟩ <;> linarith
    · exfalso
      have hb : b₁ = b := own_unique h1.1 (D.lead t).1 (tm.onCol hf) h2 (by rw [D.column t K.mg.1]; exact K.mg.2)
      subst hb
      obtain rfl := tm.lead_one h1 (D.lead t)
      exact SevenMixed.sig_off h1.1 (tm.onCol hf) h2 hf (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst h3).symm.trans hx)
  subst hXH
  exact ⟨⟨a, ha, hI⟩, Prod.ext hx t1, t2, (SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI nf).2⟩

/-- `l` has no other good view than a final one, if the state is not `Regained`. -/
theorem Aloft.good (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (no : ¬ Regained r α c b b' l l' H t) (hl : r.Looks t l) (hS : Snd w.1.col (plc r α c t) l) :
    SeesFinal r α c t l := by
  by_contra nf
  obtain ⟨h1, h2, -⟩ := S.service O K (O.duo.lead t) hl hS nf
  exact no ⟨⟨g, Z, K, S⟩, hl, ⟨h2, (O.duo.look hl).1.trans h2⟩, h1⟩

/-- **`Aloft` lasts**, while the start is open, unless the state is `Regained`. -/
theorem Aloft.next (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Stand r α c b l l' g H Z) (no : ¬ Regained r α c b b' l l' H t) : Aloft r α c b b' l l' H Z (t + 1) := by
  have D := O.duo
  have hH := S.no_home D K
  have lev := K.level
  have mv : ∀ {j β}, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := fun h => by rw [h]; rfl
  have mo : ∀ {j β d}, d ≠ 0 → plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → offs d (plc r α c (t + 1) j).1 = offs d (plc r α c t j).1 + β * (offs d (tgt r α c t j).1 - offs d (plc r α c t j).1) :=
    fun hd h => by rw [h]; exact offs_mix hd _ _ _
  obtain ⟨h, -, ⟨mh, hc⟩, -, d, -⟩ := id K.mid
  have gh : g ≠ h := fun h' => by rw [h'] at d; exact lt_irrefl _ d
  have look : ∀ {i}, Fo r α c i → r.Looks t i → _ := fun {i} hi hl =>
    apart_look O ht K.apart K.mg.1 mh.1 gh hc (S.rest g K.mg).1 (by rw [(S.rest h mh).1, sub_self, abs_zero]; norm_num) hH S.lead.1 hi hl
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := S.rest j hj
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases look hj.1 hl with k | ⟨k, -⟩ | ⟨k, -⟩
      · exact k.trans h1
      · rw [h1] at k; exact absurd k (leadRow_far K.apart K.mg.1)
      · exact absurd hj k
  · obtain ⟨h1, h2, h3⟩ := S.down j hj
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      refine ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2, fun k => ?_⟩
      rcases h1.lt_or_eq with k1 | k1
      · exact h3 k1
      · refine lt_of_le_of_ne h2 fun k2 => ?_
        rw [k1, k2] at k; simp at k
    · rw [e1]
      rcases look hj hl with k | ⟨k1, k2⟩ | ⟨-, k⟩
      · rw [k]; exact ⟨h1, h1, id⟩
      · obtain ⟨a1, a2⟩ := abs_le.1 k1
        obtain ⟨a3, a4⟩ := abs_le.1 k2
        have : (tgt r α c (t + 1) j).2 < rowOf w.1.col Z j := by
          unfold leadRow at a1 a2 a3 a4
          unfold rowOf row at h1 ⊢
          rcases rank_ne (K.apart.2 j hj) with k | k <;> linarith
        exact ⟨h1, this.le, fun _ => this⟩
      · exact ⟨h1, k.trans h1, k.trans_lt⟩
  · obtain ⟨h1, h2⟩ := S.lead
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mo D.b0 e1]
      exact ⟨by nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1], h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        rw [(S.final_look O ht K z z' (D.lead t) hl (S.good O K no hl hS)).2.1, offs_base D.b0]
      · exact (le_min (by norm_num) h1).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1
  · obtain ⟨h1, h2⟩ := S.high
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        exact (S.final_look O ht K z z' (D.lead t) hl (S.good O K no hl hS)).2.2.2
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans h1
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1, mo D.b0' e1]
      rcases S.other with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩
      · exact .inr ⟨by nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1], h2⟩
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · by_cases hF : SeesFinal r α c t l'
        · obtain ⟨z, z'⟩ := in_of_snd D hS
          obtain ⟨⟨-, h1⟩, h2⟩ := S.final_look O ht K z z' (D.lead' t) hl hF
          exact .inr (by rw [h1.1, h2.1, offs_base D.b0']; exact ⟨le_rfl, le_rfl⟩)
        · exact .inl (S.service O K (D.lead' t) hl hS hF).2.2
      · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
        exact S.other.imp (fun h => ⟨h.1, m2.trans h.1⟩) fun h => ⟨h.1, (le_min (by norm_num) h.1).trans m1⟩
  · obtain ⟨h1, h2⟩ := S.high'
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · by_cases hF : SeesFinal r α c t l'
        · obtain ⟨z, z'⟩ := in_of_snd D hS
          exact (S.final_look O ht K z z' (D.lead' t) hl hF).2.2.2
        · have := (S.service O K (D.lead' t) hl hS hF).2.2.2
          linarith [lev.2]
      · exact (D.bad_mono hl ⟨hH, hS⟩).2.trans h1

theorem Aloft.run (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (no : ∀ t, s ≤ t → t ≤ T → ¬ Regained r α c b b' l l' H t) :
    ∀ t, s ≤ t → t ≤ T → Aloft r α c b b' l l' H Z t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) K (no t ht (by omega))

/-! ## 5. The end after a `Lift` -/

/-- **A follower below its row ends the start**: `l` never has a good view again. -/
theorem Aloft.lost_ends (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (no : ∀ t, s ≤ t → t ≤ T → ¬ Regained r α c b b' l l' H t) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hj : Fo r α c j) (lo : (plc r α c s j).2 < rowOf w.1.col Z j)
    (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run := S.run O K no
  have low : ∀ t, s ≤ t → t ≤ T → (plc r α c t j).2 < rowOf w.1.col Z j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => lo
    | succ t ht ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := ((run t ht (by omega)).down j hj).2.2 h1
      rcases D.one t j with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact SevenLastBadInside.mix_lt b0 b1 h1 h2
      · rw [e1]; exact h1
  refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := s) O.symm hB.symm hN hJ K.mg.1 (fun τ a1 a2 => (run τ a1 a2).no_home D K) (fun τ a1 a2 hl hS => ?_)
    (fun τ a1 a2 => (run τ a1 a2).rest g K.mg) hE
  have Sτ := run τ a1 a2
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, X, hF⟩ := Sτ.good O K (no τ a1 a2) hl hS
  obtain ⟨rfl, -⟩ := Sτ.final D K tm z z' (D.lead τ) hF
  have g1 : gap w.1.col (plc r α c τ) X j < 0 := sub_neg.2 (low τ a1 a2)
  have hf := (D.inner τ hj).foll
  obtain ⟨β, q, hq, hc, -, ⟨-, ho⟩ | ⟨h1, -⟩⟩ := SevenSeenInside.final_off hF (D.inner τ hj) (ne_of tm hf (D.lead τ)) fun h => g1.ne (by rw [← lev_gap, h, sub_self])
  · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have mj : InHalf r α c β j := ⟨hj, by rw [← D.column τ hj]; exact ho⟩
      have h1 := (Sτ.rest j mj).1
      have h2 : rowOf w.1.col X j = H := by rw [← K.lev]; unfold rowOf; rw [K.half j mj]
      linarith [low τ a1 a2]
    · rw [ite_eq_right (fun h => D.ne (wide_unique D.n5 (D.lead τ).1 (D.lead' τ).1 (D.lead τ).2 (by rw [← h]; exact (D.lead' τ).2)))] at hc
      exact K.apart.2 j hj (hc.symm.trans K.apart.1.symm)
  · linarith [lev_gap (col := w.1.col) (x := plc r α c τ) (i := j) (Ξ := X)]

/-- All followers are on their rows. -/
def Firm (r : SepERun (axesAt δ) program w.1 w.junk) (α c Z : ℝ) (t : ℕ) : Prop := ∀ j, Fo r α c j → gap w.1.col (plc r α c t) Z j = 0

/-- **With all followers on their rows and both leaders in range the view of each leader is final.** -/
theorem Firm.sees (F : Firm r α c Z t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Range w b Z (plc r α c t l)) (R' : Range w b' Z (plc r α c t l')) (hp : Leads (plc r α c t) β p) :
    SeesFinal r α c t p ∧ Snd w.1.col (plc r α c t) p := by
  have z : offs b (plc r α c t l).1 ≤ 0 := by rw [R.1, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [R'.1, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col l)) Z := by
    refine final_of_rows tm hp (fun f hf => F f (D.inner 0 (inner_of tm hf))) fun β' q hq => .inr ⟨fun f hf => ?_, ?_⟩
    · have h1 := A.2 f (D.inner 0 (inner_of tm hf))
      have h2 : (if q = p then w.1.col l else w.1.col q) = w.1.col l := by
        split_ifs
        exacts [rfl, lead_col D A hq]
      rwa [h2]
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [R, R']
  refine ⟨⟨_, mem_palette _ _, Z, hF⟩, _, mem_palette _ l, ⟨fun β' hβ v hv hw => ?_, Z, .inr hF⟩⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
  refine ⟨tm.lead_near ⟨hβ, hw⟩, ?_⟩
  rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z, not_out D.b0' z']

/-- **All followers on their rows and both leaders in range, places and targets: the start is over in time.** -/
theorem Aloft.calm_ends (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (no : ∀ t, s ≤ t → t ≤ T → ¬ Regained r α c b b' l l' H t)
    (F : ∀ t, s ≤ t → t ≤ T → Firm r α c Z t) (R : Range w b Z (plc r α c s l) ∧ Range w b Z (tgt r α c s l)) (R' : Range w b' Z (plc r α c s l') ∧ Range w b' Z (tgt r α c s l'))
    (hE : r.EpochsBetween (43 * SevenStartEnds.size δ w.1) s T) : False := by
  have D := O.duo
  have run := S.run O K no
  have all : ∀ t, s ≤ t → t ≤ T → (Range w b Z (plc r α c t l) ∧ Range w b Z (tgt r α c t l)) ∧ Range w b' Z (plc r α c t l') ∧ Range w b' Z (tgt r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨R, R'⟩
    | succ t ht ih =>
      intro h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (by omega)
      have z : offs b (plc r α c t l).1 ≤ 0 := by rw [h1.1, offs_base D.b0]
      have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [h3.1, offs_base D.b0']
      constructor
      · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact ⟨h1.mix h2 b0 b1, h2⟩
        · rw [e1]; exact ⟨h1, ((run t ht (by omega)).final_look O (by omega) K z z' (D.lead t) hl ((F t ht (by omega)).sees D K.apart h1 h3 (D.lead t)).1).2⟩
      · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]; exact ⟨h3.mix h4 b0 b1, h4⟩
        · rw [e1]; exact ⟨h3, ((run t ht (by omega)).final_look O (by omega) K z z' (D.lead' t) hl ((F t ht (by omega)).sees D K.apart h1 h3 (D.lead' t)).1).2⟩
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame hE
    (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by
      obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL
      obtain ⟨⟨h1, -⟩, h3, -⟩ := all τ m1 m2.le
      exact ((F τ m1 m2.le).sees D K.apart h1 h3 hp).2)))
    (fun τ m1 m2 β p hp => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := all τ m1 m2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨not_out D.b0 (by rw [h1.1, offs_base D.b0]), not_out D.b0 (by rw [h2.1, offs_base D.b0])⟩
      · exact ⟨not_out D.b0' (by rw [h3.1, offs_base D.b0']), not_out D.b0' (by rw [h4.1, offs_base D.b0'])⟩)
    (fun τ m1 m2 β p hp hl => by
      obtain ⟨⟨h1, -⟩, h3, -⟩ := all τ m1 m2.le
      exact ((F τ m1 m2.le).sees D K.apart h1 h3 hp).1)
  exact O.opn x hx hO

/-- **The target of `l` out of range**, from `Aloft`: the start is over in time or some state is `Regained`, since `l` never has a good view again. -/
theorem Aloft.low_ends (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (no : ∀ t, s ≤ t → t ≤ T → ¬ Regained r α c b b' l l' H t) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (out : ¬ Range w b Z (tgt r α c s l))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  have run := S.run O K no
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l
  have key : ∀ t, v ≤ t → t ≤ T → (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) ∨
      ((plc r α c t l).2 < row Z (palette w.1.col).card ∧ (tgt r α c t l).2 < row Z (palette w.1.col).card) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [v3, v4]
      by_contra h
      simp only [and_self, not_or, not_lt] at h
      exact out ⟨offs_inj D.b0 ((le_antisymm h.1 S.lead.2).trans (offs_base D.b0).symm), h.2, S.high.2⟩
    | succ t ht ih =>
      intro h
      have h1 := ih (by omega)
      have St := run t (by omega) (by omega)
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine h1.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩
        show 0 < offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]; exact SevenGoodForever.lt_mix b0 b1 h.1 h.2
      · rw [e1]
        have hS : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
          obtain ⟨z, z'⟩ := in_of_snd D hS
          obtain ⟨⟨R, -⟩, -⟩ := St.final_look O (by omega) K z z' (D.lead t) hl (St.good O K (no t (by omega) (by omega)) hl hS)
          rcases h1 with h | h
          · exact absurd h.1 (not_lt.2 z)
          · exact absurd h.1 (not_lt.2 R.2.1)
        obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨St.no_home D K, hS⟩
        exact h1.imp (fun h => ⟨h.1, (lt_min (by norm_num) h.1).trans_le m1⟩) fun h => ⟨h.1, m2.trans_lt h.1⟩
  refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O.symm hB.symm hN hJ K.mg.1 (fun τ a1 a2 => (run τ (by omega) a2).no_home D K) (fun τ a1 a2 hl hS => ?_)
    (fun τ a1 a2 => (run τ (by omega) a2).rest g K.mg) (epochs_earlier (by omega) hE)
  have Sτ := run τ (by omega) a2
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain ⟨⟨R, -⟩, -⟩ := Sτ.final_look O a2 K z z' (D.lead τ) hl (Sτ.good O K (no τ (by omega) a2) hl hS)
  rcases key τ a1 a2 with h | h
  · exact absurd h.1 (not_lt.2 z)
  · exact absurd h.1 (not_lt.2 R.2.1)

/-- **`l'` not inside sees no service while all followers are on their rows**: a follower of another colour than `g` would have to be under a signal. -/
theorem Aloft.other_final (S : Aloft r α c b b' l l' H Z t) (O : Opn r α c e b b' l l' T) (K : Stand r α c b l l' g H Z) (F : Firm r α c Z t) (i0 : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t l')
    (hS : Snd w.1.col (plc r α c t) l') : SeesFinal r α c t l' := by
  have D := O.duo
  by_contra nf
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨⟨a, -, hI⟩, -⟩ := S.service O K (D.lead' t) hl hS nf
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
  obtain ⟨m, hm, hc⟩ := K.low
  have hf := (D.inner t hm).foll
  have m0 := F m hm
  have m1 := K.below hm hc
  have hx' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' i0).trans (offs_base D.b0').symm)
  have hx : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.lead.1).trans (offs_base D.b0).symm)
  have lev := K.level.1
  rcases (Sv.foll m hf).2 with ⟨-, h | h⟩ | ⟨-, -, -, b₁, l₁, h1, h2, h3, -⟩
  · unfold gap at m0; linarith
  · unfold gap rowOf row at m0
    unfold rowOf row at h
    have : (2 * rk (palette w.1.col) (w.1.col g) + 1 : ℝ) = 0 := by linarith
    have h2 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    linarith
  · refine SevenMixed.sig_off h1.1 (tm.onCol hf) h2 hf (rk_pos (mem_palette w.1.col m)) (rk_le _ _) ((congrArg Prod.fst h3).symm.trans ?_)
    rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hx, hx']

/-- The epochs of `Aloft.ends`; `S` is `SevenStartEnds.size`. -/
@[irreducible] def aloftEpochs (J N S : ℕ) : ℕ :=
  (1 + (J + (N + 2 + 1) + 1)) + ((J + (N + 2 + 1) + 1) + ((1 + (J + (N + 2 + 1) + 1)) + 43 * S)) + (J + (N + 2 + 1) + 1)

/-- **From `Aloft` the start is over in time, or some state is `Regained`.** -/
theorem Aloft.ends (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (aloftEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ Regained r α c b b' l l' H v := by
  have D := O.duo
  by_contra no
  push Not at no
  have run := S.run O K no
  unfold aloftEpochs at hE
  obtain ⟨T₂, hE, E₄⟩ := epochs_add _ hE
  have T₂T := epochs_le E₄
  -- up to `T₂` all followers are on their rows
  have F : ∀ t, s ≤ t → t ≤ T₂ → Firm r α c Z t := fun t h1 h2 j hj => by
    by_contra hn
    have St := run t h1 (h2.trans T₂T)
    exact St.lost_ends O K (fun τ a1 a2 => no τ (h1.trans a1) a2) hB hN hJ hj (lt_of_le_of_ne (St.down j hj).1 (sub_ne_zero.1 hn)) (epochs_earlier h2 E₄)
  obtain ⟨T₀, E₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₁, E₂, E₃⟩ := epochs_add _ hE
  have T₀₁ := epochs_le E₂
  have T₁₂ := epochs_le E₃
  -- some time `l'` is not inside
  obtain ⟨v, v1, v2, i1, i2⟩ : ∃ v, s ≤ v ∧ v ≤ T₀ ∧ 0 ≤ offs b' (plc r α c v l').1 ∧ 0 ≤ offs b' (tgt r α c v l').1 := by
    by_contra hn
    push Not at hn
    obtain ⟨u, ⟨u', E, hu⟩, E'⟩ := epochs_add 1 E₁
    have hu : u' ≤ u := hu
    have huT := epochs_le E'
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
    have ins : ∀ t, v ≤ t → t ≤ T₀ → offs b' (plc r α c t l').1 < 0 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro h
        by_contra h1
        have h1 := not_lt.1 h1
        have := hn v v1 h h1
        rw [v4, ← v3] at this
        exact absurd h1 (not_le.2 this)
      | succ t ht ih =>
        intro h
        have h1 := ih (by omega)
        rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · by_contra h2
          have h2 := not_lt.1 h2
          have h3 := hn (t + 1) (by omega) h h2
          rw [e2] at h3
          refine absurd h2 (not_le.2 ?_)
          rw [e1]
          show offs b' (_ + β * (_ - _)) < 0
          rw [offs_mix D.b0']; exact SevenLastBadInside.mix_lt b0 b1 h1 h3
        · rw [e1]; exact h1
    refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (O.mono (by omega : T₀ ≤ T)).symm hB.symm hN hJ K.mg.1 (fun τ a1 a2 => (run τ (by omega) (by omega)).no_home D K) (fun τ a1 a2 hl hS => ?_)
      (fun τ a1 a2 => (run τ (by omega) (by omega)).rest g K.mg) (epochs_earlier (by omega) E')
    have Sτ := run τ (by omega) (by omega)
    obtain ⟨z, z'⟩ := in_of_snd D hS
    obtain ⟨⟨-, R⟩, -⟩ := Sτ.final_look O (by omega) K z z' (D.lead τ) hl (Sτ.good O K (no τ (by omega) (by omega)) hl hS)
    have := ins τ a1 a2
    rw [R.1, offs_base D.b0'] at this
    exact lt_irrefl _ this
  -- from then on it is not inside
  have i : ∀ t, v ≤ t → t ≤ T₂ → 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨i1, i2⟩
    | succ t ht ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      have St := run t (by omega) (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine ⟨?_, h2⟩
        show 0 ≤ offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
      · rw [e1]
        refine ⟨h1, ?_⟩
        by_cases hS : Snd w.1.col (plc r α c t) l'
        · obtain ⟨z, z'⟩ := in_of_snd D hS
          rw [(St.final_look O (by omega) K z z' (D.lead' t) hl (St.other_final O K (F t (by omega) (by omega)) h1 hl hS)).2.1, offs_base D.b0']
        · exact (le_min (by norm_num) h1).trans (D.bad_mono hl ⟨St.no_home D K, hS⟩).1
  -- some time `l'` has a good view
  obtain ⟨x, x1, x2, hl, hS⟩ : ∃ x, v ≤ x ∧ x ≤ T₁ ∧ r.Looks x l' ∧ Snd w.1.col (plc r α c x) l' := by
    by_contra hn
    push Not at hn
    exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (O.mono (by omega : T₁ ≤ T)) hB hN hJ K.mg.1 (fun τ a1 a2 => (run τ (by omega) (by omega)).no_home D K) hn
      (fun τ a1 a2 => (run τ (by omega) (by omega)).rest g K.mg) (epochs_earlier v2 E₂)
  have Sx := run x (by omega) (by omega)
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain ⟨⟨R, R'⟩, -⟩ := Sx.final_look O (by omega) K z z' (D.lead' x) hl (Sx.other_final O K (F x (by omega) (by omega)) (i x x1 (by omega)).1 hl hS)
  have E₃ := epochs_earlier x2 E₃
  by_cases Rt : Range w b Z (tgt r α c x l)
  · exact Sx.calm_ends (O.mono T₂T) n8 K (fun τ a1 a2 => no τ (by omega) (by omega)) (fun τ a1 a2 => F τ (by omega) a2) ⟨R, Rt⟩ ⟨R', by rw [(D.look hl).1]; exact R'⟩ (epochs_fewer E₃ (by omega))
  · exact Sx.low_ends (O.mono T₂T) K (fun τ a1 a2 => no τ (by omega) (by omega)) hB hN hJ Rt (epochs_fewer E₃ (by omega))

/-! ## 6. From `Halfway` to `Regained` -/

/-- **At a `Lift` the state is `Aloft`**, if the history `Past` is known: no follower has a target above its row. -/
theorem aloft_of (L : Lift r α c b b' l l' H t) (S : Kept r α c b b' l l' g g' H t) (P : Past r α c b H g l t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (K : Crew r α c b g g') :
    ∃ g₁ Z, Stand r α c b l l' g₁ H Z ∧ Aloft r α c b b' l l' H Z t := by
  have A := L.apart
  obtain ⟨β, p, a, Z, ⟨hp, -⟩, ⟨-, hF⟩, hZ, rows⟩ := L.view
  have tm := SevenLastMono.team_in D (t := t) (by rw [L.home, offs_base D.b0]) (by rw [L.home', offs_base D.b0'])
  have ex : ∀ {j}, Fo r α c j → (plc r α c t j).2 = rowOf w.1.col Z j := fun hj => sub_eq_zero.1 (rows _ hj)
  have gH := (S.rest g (.inl rfl)).1
  have lev : rowOf w.1.col Z g = H := by rw [← ex K.mg.1, gH]
  -- a follower within `1/4` of `H` has the colour of `g`
  have same : ∀ {j}, Fo r α c j → |(plc r α c t j).2 - H| ≤ 1 / 4 → w.1.col j = w.1.col g := fun {j} hj h => by
    by_contra hc
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [ex hj, ← lev] at h1 h2
    unfold rowOf row at h1 h2
    rcases rank_ne hc with k | k <;> linarith
  have half : ∀ j, InHalf r α c b j → w.1.col j = w.1.col g := fun j hj => same hj.1 (S.half j hj).1
  obtain ⟨g₁, g₁', K₁⟩ := crew_of D n8 tm ⟨l, fun f f' _ _ h1 h2 h3 h4 => (half f ⟨h1, h3⟩).trans (half f' ⟨h2, h4⟩).symm⟩
  have M : Middle r α c b g₁ := by
    rcases K₁.kind with ⟨-, M⟩ | ⟨-, -, i, hi, hc⟩
    · exact M
    · exact absurd ((half i hi).trans (half g₁ K₁.mg).symm) hc
  have cg := half g₁ K₁.mg
  obtain ⟨m, hm, hc⟩ : ∃ m, Fo r α c m ∧ w.1.col m ≠ w.1.col g := by
    obtain ⟨f, f', h1, h2, h3⟩ := hu
    by_cases h : w.1.col f = w.1.col g
    · exact ⟨f', h2, fun h' => h3 (h.trans h'.symm)⟩
    · exact ⟨f, h1, h⟩
  -- each follower of the colour of `g` has others of two colours beside it
  have two : ∀ {j}, w.1.col j = w.1.col g → Two r α c j := fun {j} hj => by
    obtain ⟨k, hk, kj, kc⟩ : ∃ k, Fo r α c k ∧ k ≠ j ∧ w.1.col k = w.1.col g := by
      obtain ⟨h, h', ⟨m1, -⟩, ⟨m2, -⟩, d1, d2⟩ := M
      by_cases e' : h = j
      · exact ⟨h', m2.1, fun h'' => by rw [h'', ← e'] at d2; exact lt_asymm d1 d2, half h' m2⟩
      · exact ⟨h, m1.1, e', half h m1⟩
    exact ⟨m, k, fun h' => hc (by rw [h', hj]), kj, hm, hk, fun h' => hc (h'.trans kc)⟩
  have tl : ∀ {j}, Fo r α c j → (tgt r α c t j).2 ≤ rowOf w.1.col Z j := fun {j} hj => by
    rcases P.foll j hj with h | ⟨h, -⟩ | ⟨h, h1, -⟩
    · rw [← ex hj]; exact h
    · exfalso
      obtain ⟨h1, h2⟩ := abs_le.1 h
      rw [ex hj] at h1 h2
      unfold leadRow at h1 h2
      unfold rowOf row at h1 h2 lev
      rcases rank_ne (A.2 j hj) with k | k <;> linarith
    · exact absurd (two (same hj h1)) h
  have R := final_range tm hp hF (D.lead t) L.home
  have R' := final_range tm hp hF (D.lead' t) L.home'
  refine ⟨g₁, Z, ⟨A, K₁.mg, M, ?_, fun j hj => ?_, fun j hj => (half j hj).trans cg.symm, m, hm, by rw [cg]; exact hc⟩, ?_⟩
  · rw [← lev]; unfold rowOf; rw [cg]
  · have h1 := (S.low j hj).1
    rw [ex hj] at h1
    by_cases k : w.1.col j = w.1.col g
    · rw [← lev]; unfold rowOf; rw [k]
    · unfold rowOf row at h1 lev ⊢
      rcases rank_ne k with k | k <;> linarith
  · exact ⟨fun j hj => P.two j hj (two (half j hj)), fun j hj => ⟨(ex hj).le, tl hj, fun h => absurd (ex hj) h.ne⟩, ⟨S.place.1, S.aim.1⟩, ⟨R.2, by linarith [S.aim.2]⟩, .inl S.other, R'.2, by linarith [S.other.2]⟩

/-- The epochs of `halfway_or_regained`. -/
@[irreducible] def gainEpochs (J N S : ℕ) : ℕ := keptEpochs J N S + aloftEpochs J N S

/-- **Item (2) up to `Regained`: `Halfway` is over in time, or there is a `Lift` after it and a `Regained` after that**, on the same height. -/
theorem halfway_or_regained (S : Halfway r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (gainEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u v, (s ≤ u ∧ u ≤ v ∧ v ≤ T) ∧ Lift r α c b b' l l' H u ∧ Regained r α c b b' l l' H v := by
  have D := O.duo
  unfold gainEpochs at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have T₁T := epochs_le E₂
  have ex : ∃ u, s ≤ u ∧ Lift r α c b b' l l' H u := by
    obtain ⟨u, h1, -, h2⟩ := halfway_or_lift S (O.mono T₁T) n8 hu hB hN hJ E₁
    exact ⟨u, h1, h2⟩
  have uT : Nat.find ex ≤ T₁ := by
    obtain ⟨u, h1, h2, h3⟩ := halfway_or_lift S (O.mono T₁T) n8 hu hB hN hJ E₁
    exact (Nat.find_min' ex ⟨h1, h3⟩).trans h2
  obtain ⟨u1, L⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Lift r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at uT u1 L mn
  have tm := SevenLastMono.team_in D (t := s) (by rw [S.home, offs_base D.b0]) (by rw [S.home', offs_base D.b0'])
  obtain ⟨g, g', K⟩ := crew_of D n8 tm (S.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases K.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', K.mg', h1, h2⟩
  have all : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of S.serv D hu S.home S.home' K, past_of S.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) K (mn t ht (by omega))).1, h2.next h1 O (by omega) K L.apart mh gh hc⟩
  obtain ⟨S₁, P⟩ := all u u1 le_rfl
  obtain ⟨g₁, Z, K₁, Q⟩ := aloft_of L S₁ P D n8 hu K
  obtain ⟨v, v1, v2, R⟩ := Q.ends O n8 K₁ hB hN hJ (epochs_earlier uT E₂)
  exact ⟨u, v, ⟨u1, v1, v2⟩, L, R⟩

/-- **Item (1): what the final view at a `Lift` does to the leader** `p` that looks: it goes straight up on its base column towards `(β, Z)`, above `H`; it gets there, or it rises by at least the least move `δ / α`. -/
theorem lift_rises (L : Lift r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    ∃ β p Z, Leads (plc r α c t) β p ∧ r.Looks t p ∧ H < Z ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ Z ∧
      ((tgt r α c (t + 1) p).2 = Z ∨ (plc r α c t p).2 + δ / α ≤ (tgt r α c (t + 1) p).2) := by
  have D := O.duo
  obtain ⟨β, p, a, Z, ⟨hp, hl⟩, ⟨ha, hF⟩, hZ, rows⟩ := L.view
  obtain ⟨g, g', K, S⟩ := L.kept
  have z : offs b (plc r α c t l).1 ≤ 0 := by rw [L.home, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [L.home', offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fo r α c f := fun hf => D.inner 0 (inner_of tm hf)
  have hx : (plc r α c t p).1 = β ∧ (plc r α c t p).2 ≤ H := by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨L.home, S.place.2⟩, ⟨L.home', S.other.1⟩]
  obtain ⟨β', q, hq, hne⟩ : ∃ β' q, Leads (plc r α c t) β' q ∧ β' ≠ β := by
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨b', l', D.lead' t, D.ne.symm⟩, ⟨b, l, D.lead t, D.ne⟩]
  obtain ⟨s, s0, s1, ez, hd⟩ := final_rises tm D.even hp (D.look hl).2.2 (S.no_home D K) (O.no_wait ht) (fun γ k hk => by
    rcases D.third hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']) ha hF ⟨g, (D.inner t K.mg.1).foll, rows g K.mg.1⟩ hq hne (fun f hf => by rw [lead_col D L.apart hq]; exact L.apart.2 f (fo hf))
  have e1 : (tgt r α c (t + 1) p).1 = β := by rw [ez]; show (plc r α c t p).1 + s * (β - (plc r α c t p).1) = β; rw [hx.1]; ring
  have e2 : (tgt r α c (t + 1) p).2 = (plc r α c t p).2 + s * (Z - (plc r α c t p).2) := by rw [ez]; rfl
  have up : 0 ≤ Z - (plc r α c t p).2 := by linarith [hx.2]
  refine ⟨β, p, Z, hp, hl, hZ, e1, by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 s1) up], ?_⟩
  rcases hd with rfl | hd
  · left; rw [e2]; ring
  · right
    unfold Service.sqDist at hd
    rw [e1, hx.1, sub_self, zero_pow two_ne_zero, zero_add] at hd
    have h0 : 0 ≤ (tgt r α c (t + 1) p).2 - (plc r α c t p).2 := by rw [e2]; nlinarith [mul_nonneg s0 up]
    have := (pow_le_pow_iff_left₀ D.step_pos.le h0 two_ne_zero).1 hd
    linarith

/-! ## 7. The residual -/

/-- The epochs of `falsely_or_regained`. -/
@[irreducible] def fallEpochs (J N S : ℕ) : ℕ := SevenLastHomeOutFalse.falseEpochs J N + gainEpochs J N S

/-- **`Falsely` up to `T₁`: over in time, or a false start at `τ`, `Halfway` at `x`, `Lift` at `u` and `Regained` at `v`**, in this order and on one height; and the half of `l` is not mixed. -/
theorem falsely_or_regained (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : SevenLastHomeOutBack.Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) σ T) :
    ¬ Mixed r α c b ∧ ∃ H τ x u v, (σ ≤ τ ∧ τ ≤ x ∧ x ≤ u ∧ u ≤ v ∧ v ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H u ∧
      Regained r α c b b' l l' H v := by
  obtain ⟨H, h1, hu, -⟩ := h
  unfold fallEpochs at hE
  refine ⟨fun hM => SevenLastHomeOutFalse.mixed_ends O n8 hM hB hN hJ h1 (epochs_fewer hE (by omega)), ?_⟩
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨τ, x, ⟨a1, a2, a3⟩, F, S⟩ := SevenLastHomeOutFalse.drop_or_halfway (O.mono (epochs_le E₂)) n8 hu hB hN hJ h1 E₁
  obtain ⟨u, v, ⟨b1, b2, b3⟩, L, R⟩ := halfway_or_regained S O n8 hu hB hN hJ (epochs_earlier a3 E₂)
  exact ⟨H, τ, x, u, v, ⟨a1, a2, b1, b2, b3⟩, F, S, L, R⟩

/-- **What is left of `OutCalled`**: `OutCalled` itself; a last signal lifts a follower at some `u`; and after it `l'` is `Called` at `σ`, its first look at a homecoming since `t`; or there is a false start at
`τ`, `Halfway` at `x`, `Lift` at `v` and `Regained` at `σ`, on one height `H`, and the half of `l` is not mixed. -/
structure OutRegained (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H τ x v, (u < τ ∧ τ ≤ x ∧ x ≤ v ∧ v ≤ σ) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H v ∧ Regained r α c b b' l l' H σ)

/-- `OutCalled` up to `T₁`, and some more epochs: over in time or `OutRegained`. -/
theorem regained_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutRegained r α c b b' l l' X t T := by
  have TT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · obtain ⟨hM, H, τ, x, v, y, ⟨v1, v2, v3, v4, v5⟩, F, S, L, R⟩ := falsely_or_regained O n8 hB hN hJ h4 (epochs_earlier h3 hE)
    obtain ⟨H₀, a1, a2, τ₀, a3, a4, a5⟩ := h4
    exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ₀, a3, a4.trans TT, a5⟩⟩, u, y, ⟨h1, by omega, v5⟩, hu, .inr ⟨hM, H, τ, x, v, ⟨by omega, v2, v3, v4⟩, F, S, L, R⟩⟩

/-- `OutRegained` implies `OutLift`, the residual of `SevenLastHomeOutHalfway.lean`. -/
theorem OutRegained.outLift (h : OutRegained r α c b b' l l' X t T) : OutLift r α c b b' l l' X t T := by
  obtain ⟨h0, u, σ, ⟨h1, h2, h3⟩, hu, h4 | ⟨hM, H, τ, x, v, ⟨v1, v2, v3, v4⟩, F, S, L, -⟩⟩ := h
  · exact ⟨h0, u, σ, ⟨h1, h2, h3⟩, hu, .inl h4⟩
  · exact ⟨h0, u, v, ⟨h1, by omega, by omega⟩, hu, .inr ⟨hM, H, τ, x, ⟨v1, v2, v3⟩, F, S, L⟩⟩

/-- The epochs of `over_or_outRegained`. -/
@[irreducible] def regainEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + fallEpochs J N S

/-- **Item (3) up to `Regained`: `OutLeft` at the first last step is over in time or `OutRegained`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outRegained (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (regainEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutRegained r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold regainEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (regained_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutRegained`, or `InLess` as it is. -/
def HomeRegained (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRegained r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRegained` for one of the leaders. -/
theorem over_or_homeRegained (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (regainEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRegained r α c b b' l l' t T ∨ HomeRegained r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold regainEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (regained_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (regained_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutLift
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
