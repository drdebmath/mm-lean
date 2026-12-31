module

public import MobilityMatters.Survey.Separation.Async.SevenLastPairLost
public import MobilityMatters.Survey.Separation.Async.SevenLevels

@[expose] public section

/-!
# Even teams, `n ≥ 8`: from the state `Sent` with `l'` strictly inside to the end of the start

Hub task 7647, after 7641 (`SevenLastPairLost.lean`) and 7635 (`SevenLastBadInside.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no
survey row is booked.

`SevenLastPairLost` brings the run from `SevenLastLeft.Sent`, with `l'` strictly inside its base, to a time at which all followers are on their rows or lower and the leaders are high, or one
leader is outside.  Here it is followed to the end.

## Results

1. **A leader outside** (`outside_over`): with the invariants `Late` and `Holds`, `g` on its row or lower, and a leader outside with its place and target, the start is over in `N + 2` epochs.
2. **The whole stretch** (`over_of_sent`): from `Sent` with `l'` strictly inside, even `n ≥ 8`, the start is over within `sentEpochs` epochs.  This number depends on `n`, the number of colours,
   `δ / α`, the height `H`, the number `SevenStartEnds.size δ w.1` of the team, and on `N` and `J`, which are any numbers above two bounds in the same parameters.  Nothing is assumed of the stretch after `Sent`.
3. **The same from one time** (`entry_ends`, added by hub task 7657): from `SevenLastPairLost.Entry`, with `Few` and `Starts` at that time, in place of `Sent`.  There `g` may be on `R` or on its
   way up to it.  `SevenLastStart` uses it for (B) and `Climbing` of `SevenLastCaseOne`.

## Why

* **To the dead phase** (`to_down`).  At the first time when a leader is outside or no follower is above its row: a leader outside ends the run by 1, so both are not outside, all followers are on
  their rows or lower, not under `R - 5/2`, no target goes up, and both leaders are in `[R - 1/3, R]`, place and target (`Down`).
* **The dead phase** (`Dead`) has a reading of level `R` only (`Flat.level`), since the anchor `u`, a follower of the half of `b'` that is not the nearest one, rests exactly on its row.  A leader
  that starts from its base column goes inside only for a follower above its row (`Starts`, `Few`).  So the phase lasts until a last step (`Dead.next`), and this comes in bounded epochs
  (`Dead.last`, with `SevenLooseInner` and `SevenLooseReturn`).
* **At the last step both leaders are on their base columns** (`Dead.home`).  From then on (`Closing`) no leader goes inside, and each follower has an old target between `R - 5/2` and its row, or
  allowed heights (`SevenHaltSix.Fit`), or it is lost: of rank `1`, below its row.  After one epoch no old target is left (`Closing.settle`).  Then a leader outside is blind for ever; a lost
  follower blinds the leader of the other half; and without both `SevenHaltSix.over_of_fit` ends the start (`Closing.ends`).
* **One exception** (`Split`): if the row of the colour `a` is `R - 5/2`, all followers can be on this height, `g` by an old target, with both leaders on the home line to it.  There a homecoming or a
  service could begin anew.  The run before it is followed by `Rows`: a leader comes down from `R - 3/2` only when the closest follower of its half rests `1/4` below the row; this follower goes back
  only when its leader is on the row; and `g`, on its row when the leader was sent, only comes down.  So if the exception occurs, all robots rest (`Rows.over`), and the start is over at that moment
  (`SevenLastMono.over_of_restGood`).  A leader with its target under the home line ends the start as well (`Closing.afloat`, with `SevenLastMono.over_of_sunk`).

## The search

Before the proof, with a program outside the library (evidence, no proof): random walks from states of this kind, `n = 8`, about 15 minutes; no run was found that goes on for ever.

## Status

`Cast`, `Within`, `Twin`, `Led`, `Late`, `Holds`, `Up`, `Inv` are those of `SevenLastBadInside` and `SevenLastPairLost`.  `O : Opn`: the start is not over up to `T`.  *Low* is `hH`: each leader is
at most `H` above each follower.  *Sizes* are `hN` and `hJ`, lower bounds for `N` and `J`.  *Colours* is `hP`: a follower has the colour of each leader.  *Epochs* is `hE` (and `hE'`, `hE₁`, `hE₂`):
that many epochs follow.  `tT : t ≤ T`.  `hi : Nearest`: `i` is the closest follower of the half of `b'`.  *Home*: all leaders are on their base columns.  *Free look*: `hW` no complete break and `hH`
no homecoming in the view.  `r2`: the rank of `a` is `2`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_sent`** | `D : Duo` (an admitted run, `n` even, its two leaders), `hF : IsFrame`, `n8 : 8 ≤ n`, *Low*, *Sizes*, *Colours*, `tm`, `cells` (a team with these columns), `hg` (`g` a follower), `mem`, `ne`, `one` (all followers but `g` have the colour `a`), `I : Sent`, `M : Nest`, `hZ` (`Z` is the signal point of `g`), `h0` (`l'` strictly inside), *Epochs* (`sentEpochs`) | PROVED here, over time |
| `sent_ends` (the same for a run that stays open: `False`) | `I : Sent`, `K : Base8`, `M : Nest`, `hZ`, `h0`, *Epochs* | PROVED here, over time |
| **`entry_ends`** | `E : Entry`, `B₀` (`Few` at `s` if the rank of `a` is `1`), `G₀ : Starts`, `K : Base8`, *Epochs* (`sentEpochs`) | PROVED here, over time; **no hypothesis on the stretch** |
| **`outside_over`** (item 1) | `C : Cast`, `Q : Twin`, `O`, *Low*, `hN`, `L : Late`, `A : Holds` for both leaders, `tm : Team`, `gd` (`g` on its row or lower), `h` (a leader outside, place and target), *Epochs* (`N + 2`) | PROVED here, over time |
| `out_ends`, `out_inv`, `foll_out` | `O`, *Low* and `hN` (not `foll_out`), a leader outside, and what the statement names of `g`, `k₀`, `k₁` and of the property that is kept | PROVED here, over time |
| `Safe.sub`, `Safe.here`, `part_part` | the way named | PROVED here, geometry |
| `safe_look`, `high_look`, `far_look` | `5 ≤ n`, a leader, `β ≠ 0`, its look `hT`, *Free look*, a follower that is lower as stated; the first two no good view; `safe_look` heights of all leaders | PROVED here, one view |
| `polar`, `tilt_sig`, `tilt_ray`, `tilt_level`, `tilt_mix`, `sig_row`, `sig_low` | `5 ≤ n` even, a base, followers of its half, ranks from `1` to `κ`; for `tilt_mix` `β ≠ 0` and a share from `0` to `1` | PROVED here, geometry |
| `Starts.next`, `sg_low`, `sg_ray`, `starts_of_sent` | `Cast`, and as named: `Late`, `Facts`, `Within`; `I : Sent` and `hZ` for the last | PROVED here, one event |
| `way_low`, `Low.next`, `Kept.next`, `Past.next`, `Drop.next`, `Gone.next`, `Sinks.next`, `Free.next`, `Few.next`, and the lemmas between them | `Late`, `Cast`, `O`, `Within`, `tT`, `ra` (the followers of the half have rank `1` and are not `g`), and the state named; from `below_next` on as named `E1` (when `i` can rise) and `E2` (`g` does not go up, or a follower is on its row, or `g` is at most `3/4` below `R`) | PROVED here, one event |
| `few_of_sent`, `trace`, `nearest_ex`, `half_ranks` | `Sent`, `Base8`, `Nest`, `hZ`, `h0`, `hi`; for `trace` also *Epochs* and that up to `t` no leader was outside and some follower above its row; for the last two `Cast` | PROVED here, over time |
| `trace_of`, `to_down_of` | as `trace` and `to_down`, with `Entry`, `Few` (if the rank of `a` is `1`) and `Starts` at `s` in place of `Sent`, `Nest`, `hZ`, `h0` | PROVED here, over time |
| `to_down` | `Sent`, `Base8`, `Nest`, `hZ`, `h0`, `hN : 20 + 2 δ/α ≤ N' δ/α`, *Epochs* twice, `hi` | PROVED here, over time |
| `Flat.level`, `Flat.lead`, `Flat.foll`, `Flat.home` | `Site`, `Flat`, a look of the robot named, *Free look*; `Flat.home` a move on the base column in a good view | PROVED here, one view |
| `Dead.same`, `Dead.anchor`, `Dead.flat`, `Dead.site`, `Dead.facts`, `Dead.next`, `Dead.loose`, `Dead.under`, `tgt_col` | `Dead`, `Cast`, `Twin`, `hi`; `Dead.facts`, `Dead.next`, `Dead.under` also `O`, `tT`, `hL` (no last step at `t`); `Dead.next` also `W'` (no leader outside after it) | PROVED here, one event |
| `Dead.till`, `Dead.last` | `Dead`, `Cast`, `Twin`, `hi`, `O`, *Low*, *Sizes*, *Epochs* | PROVED here, over time |
| `Dead.home`, `Dead.closing` | `Dead`, `Cast`, `Twin`, `hi`, `O`, `tT`, `h : LastStep` | PROVED here, one state |
| `Seat.*`, `gap_level`, `reads_of_views` | `S : Seat` (both leaders on their base columns, the anchor on its row), the look named, *Home*; `Seat.sent` *Free look*, `r2`, the leader not under `R - 3/2`, no follower of the colour `a` above its row; `Seat.why` also `r2` and a robot that is not the anchor | PROVED here, one view |
| `look_why` | `h : Team`, `n` even, a follower, its look, *Home* | PROVED here, one view |
| `Crew.*`, `crew_team`, `Closing.bounds`, `seat`, `foll`, `lost`, `near`, `near_le`, `step`, `Lost.not_fit` | `K : Crew`, `I : Closing`, `h₀ : Team`; for an event `O` and `tT`; `near`, `near_le`, `step` also `r2` | PROVED here, one event |
| `Closing.no_home`, `good`, `next`, `run`, `settle`, `blind`, `ends`, `lead_down` | the same and `Y : Split` (at the time, or on the stretch); `blind` and `ends` *Low*, *Sizes*, *Epochs*, `ends` also *Colours* | PROVED here; `Split` is proved in `Closing.split` |
| `Fst.*`, `fst_ex`, `Seated.placed`, `Afloat.rest`, `Rows.caller`, `Rows.keeps`, `Rows.high`, `Hi.next`, `Sunken.next`, `Rows.next` | `Crew`, `Closing`, `h₀`, `O`, `tT`, `r2`, `Rows`, and as named `Split`, `Afloat`, `¬ Sunken` | PROVED here, one event |
| `Closing.afloat` | `Crew`, `O`, *Low*, *Sizes*, *Colours*, `tm`, `Closing`, `r2`, *Epochs* (`sunkEpochs`) | PROVED here, over time |
| `Rows.over` | `Crew`, `Closing`, `h₀`, `r2`, `Afloat`, `Rows`, `hf` (all followers on `R - 5/2`), `hl` (the leaders on the home line to it) | PROVED here, one state |
| `Closing.split` | `Crew`, `O`, *Low*, *Sizes*, *Colours*, `tm`, `Closing` and, if the rank of `a` is `2`, `Rows` at `s`, *Epochs* | PROVED here, over time |

**Not covered here:** `Sent` with `l'` on its base column, `Climbing` and the case (B) of `SevenLastCaseOne` (all three in `SevenLastStart`); entries to the start that do not lead to `Sent`; `n = 6` (hub task 7645) and
odd teams; teams with more than one follower that has not the colour `a`; a bound for the whole start from an entry; and the headline row itself.  These are OPEN or treated elsewhere.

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

namespace SevenLastDown

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenOver (HomeX WaitX)
open SevenLooseBreak (Opn)
open SevenLastMono (team_in no_home_in)
open SevenRowGroups (Fol sg fol_iff)
open SevenGoodViews (Half away)
open SevenLastInside (nearest mix_le GoodAt BadAt half_of of_half sg_eq)
open SevenLastBadInside (Cast Within Inv Pair ray_offs ray_snd foll_of mix_lt mix_ge)
open SevenLastPairLost (Led Twin Late Holds Up third sig_col up_step down_step twin_of Site Reads Entry entry_of_sent)
open SevenSeenService (serve_of foll_look)
open SevenLooseHalt (inner_of)
open SevenRowGroups (at_col)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β R H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k k' k₀ k₁ f g i j p u : Fin w.1.n} {s t t' T T' N N' J : ℕ}
  {a : Fin w.1.m} {q T₁ : ℕ} {Z : ℝ × ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-! ## (1) A leader outside, place and target -/

/-- **What excludes a homecoming ends the run**: `l'` is outside, place and target, and `P` lasts and excludes a homecoming. -/
theorem out_inv (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) {P : ℕ → Prop} (h0 : P s) (nh : ∀ t, t ≤ T → P t → ¬ ∃ H, HomeX (plc r α c t) H)
    (step : ∀ t, t < T → 0 < offs b' (plc r α c t l').1 → P t → P (t + 1)) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  obtain ⟨hB, hR⟩ := O.rels hH
  have key : ∀ t, s ≤ t → t ≤ T → (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨h, h0⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨i1, i2⟩, hP⟩ := ih (by omega)
      refine ⟨?_, step t (by omega) i1 hP⟩
      rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
        have := mix_lt b0 b1 (neg_neg_of_pos i1) (neg_neg_of_pos i2)
        exact ⟨by linarith, i2⟩
      · rw [e2]
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨nh t (by omega) hP, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩).1⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact O.outside_end hB hR (N := N) h (fun t h1 h2 => nh t h2 (key t h1 h2).2) (by linarith) hE

/-- While a leader is outside, what holds of place and target of a follower lasts, if it holds on whole stretches. -/
theorem foll_out {β' : ℝ} {p' : Fin w.1.n} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : Leads (plc r α c t) β' p') (ho : 0 < offs β' (plc r α c t p').1) (hf : Fol e f) {A : ℝ → Prop}
    (hA : ∀ x y γ : ℝ, 0 ≤ γ → γ ≤ 1 → A x → A y → A (x + γ * (y - x))) (h : A (plc r α c t f).2 ∧ A (tgt r α c t f).2) :
    A (plc r α c (t + 1) f).2 ∧ A (tgt r α c (t + 1) f).2 := by
  have D := O.duo
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · rw [e1, e2, SevenOver.part_snd]; exact ⟨hA _ _ _ b0 b1 h.1 h.2, h.2⟩
  · rw [SevenLastMono.out_stay O ht ((fol_iff D.n5 (D.cells t)).1 hf) hT hp ho, e2]; exact ⟨h.1, h.1⟩

/-- The way from `x` to `z` for a base `β`: each point of it is more than `2/5` outside, or at most `3/4` below `R`. -/
def Safe (β R : ℝ) (x z : ℝ × ℝ) : Prop := ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → 2 / 5 < offs β (partWay x z γ).1 ∨ R - 3 / 4 < (partWay x z γ).2

theorem part_part (x z : ℝ × ℝ) (β γ : ℝ) : partWay (partWay x z β) z γ = partWay x z (β + γ * (1 - β)) ∧ partWay x (partWay x z β) γ = partWay x z (γ * β) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [partWay] <;> ring

theorem Safe.sub {x z : ℝ × ℝ} (h : Safe β R x z) {γ : ℝ} (b0 : 0 ≤ γ) (b1 : γ ≤ 1) : Safe β R (partWay x z γ) z := fun u u0 u1 => by
  rw [(part_part x z γ u).1]
  exact h _ (by nlinarith) (by nlinarith)

theorem Safe.here {x z : ℝ × ℝ} (h : Safe β R x z) : 2 / 5 < offs β x.1 ∨ R - 3 / 4 < x.2 := by
  simpa [partWay] using h 0 le_rfl zero_le_one

/-- **One look of a leader on its way out**, when some follower is `3/2` or more below `R`: the new way is safe, or the leader is far below all followers and stays on its height. -/
theorem safe_look {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {ρ : ℝ} {z : ℝ × ℝ} (hn : 5 ≤ n) (hl : Leads x β i) (h0 : β ≠ 0) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ h, WaitX x h) (hH : ¬ ∃ H, HomeX x H) (hS : ¬ Snd col x i) (hf : Inner n (x f).1) (lf : (x f).2 ≤ R - 3 / 2)
    (all : ∀ β p, Leads x β p → 2 / 5 < offs β (x p).1 ∨ R - 3 / 4 < (x p).2) : Safe β R (x i) z ∨ ((x i).2 < R - 5 / 2 ∧ z.2 < R - 5 / 2) := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases lt_or_ge (offs β (x i).1) (2 / 5) with lt | ge
  · have hi := (all β i hl).resolve_left (not_lt.2 lt.le)
    obtain ⟨W, ⟨-, hm⟩, h | ⟨h1, -, -⟩ | ⟨-, -, h2⟩⟩ := SevenLooseHalves.break_in hn hl h0 hT lt hH hW hS
    · linarith [hm f hf]
    · left; intro γ _ _
      right; rw [SevenOver.part_snd, h1]; linarith
    · linarith [hm f hf]
  obtain ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  obtain ⟨t, u, u0, u1, rfl, hc⟩ := SevenLevels.out_look hn hl h0 (by linarith) ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz⟩ hW hH
  have here := all β i hl
  suffices h : Safe β R (x i) t ∨ ((x i).2 < R - 5 / 2 ∧ t.2 < R - 5 / 2) by
    rcases h with h | h
    · left; intro γ g0 g1
      rw [(part_part (x i) t u γ).2]
      exact h _ (mul_nonneg g0 u0) (by nlinarith)
    · right; exact ⟨h.1, by rw [SevenOver.part_snd]; exact mix_lt u0 u1 h.1 h.2⟩
  rcases hc with ⟨h1, b₁, j, -, hj, h2, -, rfl⟩ | rfl | ⟨h1, h2⟩ | ⟨-, h2, h3⟩ | ⟨h1, h2, -, -⟩
  · left; intro γ g0 g1; right
    have a1 := here.resolve_left (by rw [h1]; exact lt_irrefl _)
    have a2 := (all b₁ j hj).resolve_left (by rw [h2]; exact lt_irrefl _)
    rw [SevenOver.part_snd]
    have := mix_lt g0 g1 (neg_lt_neg a1) (neg_lt_neg a2)
    simp only at this ⊢; linarith
  · left; intro γ _ _
    have : partWay (x i) (x i) γ = x i := by refine Prod.ext ?_ ?_ <;> simp [partWay]
    rw [this]; exact here
  · left; intro γ g0 g1
    rw [SevenOver.part_snd, h2, SevenOver.part_fst, SevenReturns.offs_mix h0, h1]
    rcases here with h | h
    · left; have := mix_lt g0 g1 (neg_lt_neg h) (show -(1 / 2 : ℝ) < -(2 / 5) by norm_num); linarith
    · right; linarith
  · right; rw [h2]; have := h3 f hf; constructor <;> linarith
  · left; intro γ _ _; left
    rw [SevenOver.part_fst, h2]
    have : 2 / 5 < offs β (x i).1 := lt_of_le_of_ne ge (Ne.symm h1)
    simpa using this

/-- **A leader outside, all followers but some already down**: the run is over in `N + 2` epochs.  `l'` is outside, place and target; `g` is on its row or lower.  Either some follower is above its
row, place and target; or both leaders are at most `1/3` below `R`, place and target. -/
theorem out_ends (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (h : 0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1) (hg : Fol e g) (h0 : Fol e k₀) (h1 : Fol e k₁) (n1 : k₁ ≠ g) (one : ∀ f, Fol e f → f ≠ g → w.1.col f = a)
    (gd : (plc r α c s g).2 ≤ rowOf w.1.col R g ∧ (tgt r α c s g).2 ≤ rowOf w.1.col R g)
    (kk : ((plc r α c s k₀).2 = R ∧ (tgt r α c s k₀).2 = R) ∨ ((plc r α c s k₁).2 ≤ rowOf w.1.col R k₁ ∧ (tgt r α c s k₁).2 ≤ rowOf w.1.col R k₁))
    (hi : (∃ f, Fol e f ∧ Up r α c R f s) ∨ ((∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c s f).2 ∧ R - 5 / 2 ≤ (tgt r α c s f).2) ∧
      ∀ β p, Leads (plc r α c s) β p → R - 1 / 3 ≤ (plc r α c s p).2 ∧ R - 1 / 3 ≤ (tgt r α c s p).2))
    (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := O.duo
  have inn : ∀ {f} t, Fol e f → Inner w.1.n (plc r α c t f).1 := fun {f} t hf => (fol_iff D.n5 (D.cells t)).1 hf
  have le : ∀ C x y γ : ℝ, 0 ≤ γ → γ ≤ 1 → x ≤ C → y ≤ C → x + γ * (y - x) ≤ C := fun C x y γ b0 b1 h1 h2 => mix_le b0 b1 h1 h2
  have ge : ∀ C x y γ : ℝ, 0 ≤ γ → γ ≤ 1 → C ≤ x → C ≤ y → C ≤ x + γ * (y - x) := fun C x y γ b0 b1 h1 h2 => mix_ge b0 b1 h1 h2
  have gt : ∀ C x y γ : ℝ, 0 ≤ γ → γ ≤ 1 → C < x → C < y → C < x + γ * (y - x) := fun C x y γ b0 b1 h1 h2 => by
    have := mix_lt b0 b1 (neg_lt_neg h1) (neg_lt_neg h2); linarith
  rcases hi with ⟨f, hf, hu⟩ | ⟨lo, hi⟩
  · refine out_inv O hH hN h (P := fun t => Up r α c R f t ∧ ((plc r α c t g).2 ≤ rowOf w.1.col R g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col R g) ∧
      (((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∨ ((plc r α c t k₁).2 ≤ rowOf w.1.col R k₁ ∧ (tgt r α c t k₁).2 ≤ rowOf w.1.col R k₁))) ⟨hu, gd, kk⟩ ?_ ?_ hE
    · rintro t - ⟨hu, gd, kk⟩ ⟨X, hX⟩
      have hh : ∀ f, Fol e f → (plc r α c t f).2 = X := fun f hf => hX.1 f (inn t hf)
      have g1 := gd.1
      have g2 := hu.1
      rw [hh g hg] at g1
      rw [hh f hf] at g2
      have k1 : X ≤ rowOf w.1.col R k₁ := by
        rcases kk with ⟨h2, -⟩ | ⟨h2, -⟩
        · rw [hh k₀ h0] at h2; linarith [rowOf_le w.1.col R g]
        · rwa [hh k₁ h1] at h2
      by_cases fg : f = g
      · rw [fg] at g2; linarith
      · unfold rowOf at k1 g2; rw [one f hf fg] at g2; rw [one k₁ h1 n1] at k1; linarith
    · rintro t ht ho ⟨hu, gd, kk⟩
      have hl := D.lead' t
      refine ⟨foll_out O ht.le hl ho hf (gt _) hu, foll_out O ht.le hl ho hg (le _) gd, ?_⟩
      rcases kk with kk | kk
      · exact .inl (foll_out O ht.le hl ho h0 (A := fun x => x = R) (fun x y γ _ _ h1 h2 => by rw [h1, h2]; ring) kk)
      · exact .inr (foll_out O ht.le hl ho h1 (le _) kk)
  · refine out_inv O hH hN h (P := fun t => ((plc r α c t g).2 ≤ rowOf w.1.col R g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col R g) ∧
      (∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2) ∧
      ((∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).2 < R - 5 / 2 ∧ (tgt r α c t p).2 < R - 5 / 2) ∨ ∀ β p, Leads (plc r α c t) β p → Safe β R (plc r α c t p) (tgt r α c t p)))
      ⟨gd, lo, .inr fun β p hp γ g0 g1 => .inr ?_⟩ ?_ ?_ hE
    · rw [SevenOver.part_snd]; linarith [ge _ _ _ γ g0 g1 (hi β p hp).1 (hi β p hp).2]
    · rintro t - ⟨gd, lo, h⟩ ⟨X, hX⟩
      have g1 := gd.1
      have g2 := (lo g hg).1
      rw [hX.1 g (inn t hg)] at g1 g2
      have g3 := rowOf_le w.1.col R g
      rcases h with ⟨β, p, hp, h, -⟩ | h
      · obtain ⟨⟨a1, a2⟩, a3⟩ := hX.2.1 β p hp
        linarith
      · obtain ⟨⟨a1, a2⟩, a3⟩ := hX.2.1 b l (D.lead t)
        rcases (h b l (D.lead t)).here with h | h <;> linarith
    · rintro t ht ho ⟨gd, lo, h⟩
      have hl := D.lead' t
      have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
        rintro ⟨X, hX⟩
        have g1 := gd.1
        have g2 := (lo g hg).1
        rw [hX.1 g (inn t hg)] at g1 g2
        have g3 := rowOf_le w.1.col R g
        rcases h with ⟨β, p, hp, h, -⟩ | h
        · obtain ⟨⟨a1, a2⟩, a3⟩ := hX.2.1 β p hp
          linarith
        · obtain ⟨⟨a1, a2⟩, a3⟩ := hX.2.1 b l (D.lead t)
          rcases (h b l (D.lead t)).here with h | h <;> linarith
      refine ⟨foll_out O ht.le hl ho hg (le _) gd, fun f hf => foll_out O ht.le hl ho hf (ge _) (lo f hf), ?_⟩
      have same : ∀ {β p}, Leads (plc r α c t) β p → Leads (plc r α c (t + 1)) β p := fun {β p} hp => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [D.lead _, D.lead' _]
      have back : ∀ {β p}, Leads (plc r α c (t + 1)) β p → Leads (plc r α c t) β p := fun {β p} hp => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [D.lead _, D.lead' _]
      rcases h with ⟨β, p, hp, h1, h2⟩ | h
      · left; refine ⟨β, p, same hp, ?_⟩
        rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hk, -, e2, -⟩
        · rw [e2, e1, SevenOver.part_snd]; exact ⟨mix_lt b0 b1 h1 h2, h2⟩
        · rw [e2]; refine ⟨h1, lt_of_le_of_lt ?_ h1⟩
          have no := SevenMixed.out_not_snd (col := w.1.col) hl ho D.b0' p
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [(D.symm.bad_mono hk ⟨nh, no⟩).2, (D.bad_mono hk ⟨nh, no⟩).2]
      · by_contra hn
        rw [not_or] at hn
        obtain ⟨n1, n2⟩ := hn
        refine n2 fun β p hp => ?_
        have hp' := back hp
        rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
        · rw [e2, e1]; exact (h β p hp').sub b0 b1
        · refine (safe_look D.n5 hp' (SevenRowGroups.ne_zero D.n5 D.even hp.1) hT (O.no_wait ht.le) nh (SevenMixed.out_not_snd hl ho D.b0' p) (inn t hg)
            (gd.1.trans (rowOf_le w.1.col R g)) fun β p hp => (h β p hp).here).elim (fun h => by rw [e2]; exact h) fun h => ?_
          exact absurd ⟨β, p, hp, by rw [e2]; exact h⟩ n1

/-! ## Signal points of two followers of one half -/

section signals

variable {n κ : ℕ} {e : Fin n ≃ Fin n} {β R u : ℝ} {z z' : ℝ × ℝ} {i f k : Fin n} {q q' : ℕ}

/-- How far `z` is from `(β, R)` in the direction of the signal point of rank `q` for the column `u`. -/
def tilt (n κ : ℕ) (β R u : ℝ) (q : ℕ) (z : ℝ × ℝ) : ℝ := -offs β z.1 * Real.cos (ang n κ β u q) + (R - z.2) * Real.sin (ang n κ β u q)

/-- The signal points of a follower of the half of `β`, by an angle that is positive and less than a right one. -/
theorem polar (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) : ∃ j : ℕ, away e β i = j ∧ 1 ≤ j ∧ ∀ q, 1 ≤ q → q ≤ κ → ang n κ β (SevenRowGroups.colOf e i) q = theta n κ j q ∧
    (0 < theta n κ j q ∧ theta n κ j q < Real.pi / 2) ∧
    ∀ X, offs β (sig n κ β X (SevenRowGroups.colOf e i) q).1 = -(Real.cos (theta n κ j q) / 3) ∧ X - (sig n κ β X (SevenRowGroups.colOf e i) q).2 = Real.sin (theta n κ j q) / 3 := by
  obtain ⟨j, j1, j2, j3, h⟩ := SevenLastPairLost.sig_polar hn ho hb (SevenRowGroups.on_col i) hi.2 (SevenRowGroups.foll_far hi.1 hb) κ
  exact ⟨j, j3, j1, fun q q1 q2 => ⟨(h q).1, theta_mem j1 j2 q1 q2, fun X => (h q).2 q1 q2 X⟩⟩

theorem tilt_sig (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (q1 : 1 ≤ q) (q2 : q ≤ κ) :
    tilt n κ β R (SevenRowGroups.colOf e i) q (sig n κ β R (SevenRowGroups.colOf e i) q) = 1 / 3 := by
  obtain ⟨j, -, -, h⟩ := polar (κ := κ) hn ho hb hi
  obtain ⟨h1, -, h2⟩ := h q q1 q2
  unfold tilt
  rw [h1, (h2 R).1, (h2 R).2]
  linear_combination (1 / 3) * Real.sin_sq_add_cos_sq (theta n κ j q)

/-- On the ray to another signal point it is less than `1/3`. -/
theorem tilt_ray (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (hf : Half e β f) (q1 : 1 ≤ q) (q2 : q ≤ κ) (q1' : 1 ≤ q') (q2' : q' ≤ κ) (ne : i = f → q ≠ q') {s : ℝ} (s1 : s ≤ 1)
    (hz : z = partWay (β, R) (sig n κ β R (SevenRowGroups.colOf e f) q') s) : tilt n κ β R (SevenRowGroups.colOf e i) q z < 1 / 3 := by
  obtain ⟨j, j0, j1, h⟩ := polar (κ := κ) hn ho hb hi
  obtain ⟨j', j0', j1', h'⟩ := polar (κ := κ) hn ho hb hf
  obtain ⟨h1, ⟨h3, h4⟩, -⟩ := h q q1 q2
  obtain ⟨-, ⟨h3', h4'⟩, h2⟩ := h' q' q1' q2'
  have hb0 := SevenRowGroups.ne_zero hn ho hb
  have a1 : offs β z.1 = -(s * (Real.cos (theta n κ j' q') / 3)) := by rw [hz, ray_offs hb0, (h2 R).1]; ring
  have a2 : R - z.2 = s * (Real.sin (theta n κ j' q') / 3) := by rw [hz, ray_snd]; linear_combination s * (h2 R).2
  have nt : theta n κ j q - theta n κ j' q' ≠ 0 := fun h => by
    obtain ⟨h5, h6⟩ := theta_inj j1 j1' (by omega) q1 q2 q1' q2' (sub_eq_zero.1 h)
    exact ne (SevenRowGroups.dist_inj hn ho hb (show away e β i = away e β f by rw [j0, j0', h5])) h6
  have c1 : Real.cos (theta n κ j q - theta n κ j' q') < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => nt ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h
  have c0 : 0 < Real.cos (theta n κ j q - theta n κ j' q') := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold tilt
  rw [h1, a1, a2]
  have : -(-(s * (Real.cos (theta n κ j' q') / 3))) * Real.cos (theta n κ j q) + s * (Real.sin (theta n κ j' q') / 3) * Real.sin (theta n κ j q) =
      s * Real.cos (theta n κ j q - theta n κ j' q') / 3 := by rw [Real.cos_sub]; ring
  rw [this]
  nlinarith

/-- It does not grow on a level way outwards. -/
theorem tilt_level (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (q1 : 1 ≤ q) (q2 : q ≤ κ) (h1 : offs β z.1 ≤ offs β z'.1) (h2 : z'.2 = z.2) :
    tilt n κ β R (SevenRowGroups.colOf e i) q z' ≤ tilt n κ β R (SevenRowGroups.colOf e i) q z := by
  obtain ⟨j, -, j1, h⟩ := polar (κ := κ) hn ho hb hi
  obtain ⟨h3, ⟨h4, h5⟩, -⟩ := h q q1 q2
  unfold tilt
  rw [h3, h2]
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5⟩
  nlinarith

theorem tilt_mix (hb : β ≠ 0) {s C : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h1 : tilt n κ β R u q z < C) (h2 : tilt n κ β R u q z' < C) : tilt n κ β R u q (partWay z z' s) < C := by
  have : tilt n κ β R u q (partWay z z' s) = tilt n κ β R u q z + s * (tilt n κ β R u q z' - tilt n κ β R u q z) := by
    unfold tilt; rw [SevenOver.part_fst, SevenOver.part_snd, SevenReturns.offs_mix hb]; ring
  rw [this]; exact mix_lt s0 s1 h1 h2

/-- **Signal points of one rank for two followers of one half have two heights.** -/
theorem sig_row (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (hf : Half e β f) (q1 : 1 ≤ q) (q2 : q ≤ κ)
    (h : (sig n κ β R (SevenRowGroups.colOf e i) q).2 = (sig n κ β R (SevenRowGroups.colOf e f) q).2) : i = f := by
  obtain ⟨j, j0, j1, h1⟩ := polar (κ := κ) hn ho hb hi
  obtain ⟨j', j0', j1', h1'⟩ := polar (κ := κ) hn ho hb hf
  obtain ⟨-, ⟨h3, h4⟩, h2⟩ := h1 q q1 q2
  obtain ⟨-, ⟨h3', h4'⟩, h2'⟩ := h1' q q1 q2
  have h5 : Real.sin (theta n κ j q) = Real.sin (theta n κ j' q) := by linarith [(h2 R).2, (h2' R).2]
  have h6 := Real.injOn_sin ⟨by linarith, h4.le⟩ ⟨by linarith, h4'.le⟩ h5
  have h7 := (theta_inj j1 j1' (by omega) q1 q2 q1 q2 h6).1
  exact SevenRowGroups.dist_inj hn ho hb (show away e β i = away e β f by rw [j0, j0', h7])

/-- The signal points of one follower are lower for the greater rank, and all are below `R` by at most `1/3`. -/
theorem sig_low (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hi : Half e β i) (q1 : 1 ≤ q) (qq : q ≤ q') (q2 : q' ≤ κ) :
    (sig n κ β R (SevenRowGroups.colOf e i) q').2 ≤ (sig n κ β R (SevenRowGroups.colOf e i) q).2 ∧ (sig n κ β R (SevenRowGroups.colOf e i) q).2 < R ∧
      R - 1 / 3 ≤ (sig n κ β R (SevenRowGroups.colOf e i) q').2 ∧ offs β (sig n κ β R (SevenRowGroups.colOf e i) q).1 < 0 := by
  obtain ⟨j, j0, j1, h1⟩ := polar (κ := κ) hn ho hb hi
  obtain ⟨-, ⟨h3, h4⟩, h2⟩ := h1 q q1 (qq.trans q2)
  obtain ⟨-, ⟨h3', h4'⟩, h2'⟩ := h1 q' (q1.trans qq) q2
  have hθ : theta n κ j q ≤ theta n κ j q' := by
    have : (q : ℝ) ≤ q' := by exact_mod_cast qq
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h4'.le hθ
  have h6 := Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [Real.pi_pos])
  have h7 := Real.sin_le_one (theta n κ j q')
  have h8 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4⟩
  have a1 := (h2 R).2
  have a2 := (h2' R).2
  have a3 := (h2 R).1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end signals

/-! ## A leader that starts from its base has a follower above its row -/

/-- **A leader on its base column with a target inside** goes to a follower of its half that is above its row, place and target; and while `g` is above its row, `g` is not called, or `l` is
strictly below `R`, place and target. -/
def Starts (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (rowOf w.1.col R g < (plc r α c t g).2 → Up r α c R g t ∨ ((plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R)) ∧
    ∀ β p, Led b b' l l' β p → 0 ≤ offs β (plc r α c t p).1 → offs β (tgt r α c t p).1 < 0 → ∃ f, Half e β f ∧ Up r α c R f t

/-- The true signal point of a follower of the half of `β`. -/
theorem sg_low (C : Cast r α c e b b' l l' g a) (hb : Base w.1.n β) (hf : Half e β f) :
    (sg e w.1.col β R f).2 < R ∧ R - 1 / 3 ≤ (sg e w.1.col β R f).2 ∧ offs β (sg e w.1.col β R f).1 < 0 := by
  have D := C.D
  obtain ⟨-, h1, h2, h3⟩ := sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hb hf (rk_pos (mem_palette w.1.col f)) le_rfl (rk_le (palette w.1.col) (w.1.col f))
  exact ⟨h1, h2, h3⟩

/-- A point of a ray: its height, and on the base column it is the base. -/
theorem sg_ray (C : Cast r α c e b b' l l' g a) (hp : Led b b' l l' β p) (hf : Half e β f) {v : ℝ} {z : ℝ × ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (hz : z = partWay (β, R) (sg e w.1.col β R f) v) :
    (R - 1 / 3 ≤ z.2 ∧ z.2 ≤ R) ∧ (z.2 = R → v = 0) ∧ (0 ≤ offs β z.1 → v = 0) ∧ (v = 0 → z = (β, R)) := by
  have D := C.D
  obtain ⟨h1, h2, h3⟩ := sg_low (R := R) C (hp.lead D 0).1 hf
  have a1 : z.2 = R + v * ((sg e w.1.col β R f).2 - R) := by rw [hz]; rfl
  have a2 : offs β z.1 = v * offs β (sg e w.1.col β R f).1 := by rw [hz, ray_offs (hp.b0 D)]
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases v0.lt_or_eq with h4 | h4
    · nlinarith
    · exact h4.symm
  · rcases v0.lt_or_eq with h4 | h4
    · rw [a2] at h; nlinarith
    · exact h4.symm
  · rw [hz, h]; simp [partWay]

theorem Starts.next (L : Late r α c e b b' l l' g k₀ k₁ R t) (F : SevenLastPairLost.Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t)
    (h : Starts r α c e b b' l l' g R t) : Starts r α c e b b' l l' g R (t + 1) := by
  have D := C.D
  obtain ⟨hg, hs⟩ := h
  have hll : Led b b' l l' b l := .inl ⟨rfl, rfl⟩
  have hb := (D.lead 0).1
  constructor
  · intro up
    have up0 : rowOf w.1.col R g < (plc r α c t g).2 := by
      by_contra h; exact absurd (down_step L F C C.hg.1 (not_lt.1 h)).1 (not_le.2 up)
    -- the leader stays strictly below `R` as long as `g` is above its row
    have keep : (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R → (plc r α c (t + 1) l).2 < R ∧ (tgt r α c (t + 1) l).2 < R := fun ⟨y1, y2⟩ => by
      rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e1, e2, SevenOver.part_snd]; exact ⟨mix_lt b0 b1 y1 y2, y2⟩
      rw [e2]; refine ⟨y1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨-, f, hf, v, v', v0, v1, v0', v1', p1, p2, -, hn, hq⟩ := F.good b l hll ⟨hl, hS⟩
        obtain ⟨-, -, -, z0⟩ := sg_ray C hll hf v0 v1 p1
        have v0'' : 0 < v := lt_of_le_of_ne v0 fun h => by rw [z0 h.symm] at y1; exact lt_irrefl _ y1
        obtain rfl : f = g := by
          by_contra fg
          exact up0.ne' (hn (.inl v0'') g C.hg (C.first f hf fg))
        have : v ≤ v' := not_lt.1 fun h => up0.ne' (hq h)
        obtain ⟨q1, q2, -, -⟩ := sg_ray C hll hf v0' v1' p2
        exact lt_of_le_of_ne q1.2 fun h => by have := q2 h; linarith
      · exact (F.bad b l hll ⟨hl, hS⟩).1.trans_lt y1
    rcases hg up0 with hu | hy
    swap
    · exact .inr (keep hy)
    rcases up_step F C hll C.hg hu with h | ⟨⟨q, q1, q2, h1⟩, -⟩
    · exact .inl h
    right
    obtain ⟨-, s1, -, -⟩ := sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hb C.hg q1 le_rfl q2
    have y1 : (plc r α c t l).2 < R := by rw [h1]; exact s1
    refine keep ⟨y1, lt_of_le_of_ne (L.y b l hll).1.2.2 fun h2 => ?_⟩
    rcases (L.y b l hll).2 with ⟨h3, -⟩ | ⟨f, hf, v, v', v0, v1, v0', v1', p1, p2, hq⟩
    · linarith
    obtain ⟨-, q3, -, -⟩ := sg_ray C hll hf v0' v1' p2
    obtain ⟨-, -, -, z0⟩ := sg_ray C hll hf v0 v1 p1
    have e0 := q3 h2
    have vp : 0 < v := lt_of_le_of_ne v0 fun h => by rw [z0 h.symm] at y1; exact lt_irrefl _ y1
    have lowf := hq (by rw [e0]; exact vp)
    have fg : f ≠ g := fun h => by rw [h] at lowf; exact absurd lowf (not_le.2 up0)
    have h4 := tilt_ray (R := R) (z := plc r α c t l) D.n5 D.even hb C.hg hf q1 q2 (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f)) (fun h => absurd h.symm fg) v1 p1
    rw [h1] at h4
    exact absurd (tilt_sig (R := R) D.n5 D.even hb C.hg q1 q2) h4.ne
  · intro β p hp o1 o2
    have hb0 := hp.b0 D
    have hbp := (hp.lead D t).1
    have wp : offs β (plc r α c t p).1 ≤ 0 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [W.1, W.2]
    -- a follower above its row stays so, as the leader is on its base column
    have stay : ∀ {f}, 0 ≤ offs β (plc r α c t p).1 → Half e β f → Up r α c R f t → Up r α c R f (t + 1) := fun {f} h hf hu =>
      (up_step F C hp hf hu).resolve_right fun ⟨⟨q, q1, q2, h1⟩, _⟩ => by
        obtain ⟨-, -, -, h2⟩ := sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hbp hf q1 le_rfl q2
        rw [h1] at h; exact absurd h2 (not_lt.2 h)
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2] at o2
      rw [e1, SevenOver.part_fst, SevenReturns.offs_mix hb0] at o1
      have o3 : 0 ≤ offs β (plc r α c t p).1 := not_lt.1 fun h => absurd o1 (not_le.2 (mix_lt b0 b1 h o2))
      obtain ⟨f, hf, hu⟩ := hs β p hp o3 o2
      exact ⟨f, hf, stay o3 hf hu⟩
    rw [e2] at o1
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨rl, f, hf, v, v', v0, v1, v0', v1', p1, p2, m, -, -⟩ := F.good β p hp ⟨hl, hS⟩
      obtain ⟨-, -, z1, z2⟩ := sg_ray C hp hf v0 v1 p1
      have e0 := z1 o1
      have vp : v < v' := by
        rw [e0]
        refine lt_of_le_of_ne v0' fun h => ?_
        rw [p2, ← h, ray_offs hb0, zero_mul] at o2
        exact lt_irrefl _ o2
      have uf : rowOf w.1.col R f < (plc r α c t f).2 := lt_of_le_of_ne (rl f hf.1) (Ne.symm (m vp))
      have hR : (plc r α c t p).2 = R := by rw [z2 e0]
      refine ⟨f, hf, stay o1 hf ?_⟩
      by_cases fg : f = g
      · subst fg
        have hβ : β = b := own_unique hbp hb (SevenRowGroups.on_col f) hf.2 C.hg.2
        subst hβ
        obtain rfl := hp.one hll D
        exact (hg uf).resolve_right fun h => h.1.ne hR
      · refine ⟨uf, not_le.1 fun h => ?_⟩
        refine absurd hR ((L.out β p hp f hf fg fun h1 => ?_).2.2 uf).1.ne
        rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
        · rw [h1] at h; linarith [rowOf_le w.1.col R f]
        · exact uf.ne' h1
    · exact absurd o2 (not_lt.2 (o1.trans (F.bad β p hp ⟨hl, hS⟩).2.1))

/-! ## At most one follower of a half that is not the nearest is called for the wrong rank -/

/-- Some follower is on its row or lower. -/
def Low (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (R : ℝ) (t : ℕ) : Prop := ∃ f, Fol e f ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f

/-- Place and target of `f` are not below its row: nobody has called it for a greater rank. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop := rowOf w.1.col R f ≤ (plc r α c t f).2 ∧ rowOf w.1.col R f ≤ (tgt r α c t f).2

/-- `g` or `i` is more than `3/4` below the leader `p`, place and target. -/
def Below (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p g i : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f, (f = g ∨ f = i) ∧ (plc r α c t f).2 < (plc r α c t p).2 - 3 / 4 ∧ (tgt r α c t f).2 < (plc r α c t p).2 - 3 / 4

/-- The signal point of rank `q` for the follower `f`. -/
def pt (e : Fin w.1.n ≃ Fin w.1.n) (β R : ℝ) (f : Fin w.1.n) (q : ℕ) : ℝ × ℝ := sig w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e f) q

/-- **The leader `p` calls nobody any more**: too low, place and target; or it is not inside and its target is outside. -/
def Gone (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((plc r α c t p).2 < R - 1 / 3 ∧ (tgt r α c t p).2 < R - 1 / 3) ∨ (0 ≤ offs β (plc r α c t p).1 ∧ 0 < offs β (tgt r α c t p).1)

/-- Straight down. -/
def Vert (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := (tgt r α c t p).1 = (plc r α c t p).1 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2

/-- Level and not inwards, at most `1/3` below `R`. -/
def Lev (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (tgt r α c t p).2 = (plc r α c t p).2 ∧ R - 1 / 3 ≤ (plc r α c t p).2 ∧ offs β (plc r α c t p).1 ≤ offs β (tgt r α c t p).1

/-- Along the ray of a follower `f`, inwards only if `f` is on its row or lower. -/
def Ray (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ plc r α c t p = partWay (β, R) (pt e β R f 1) u ∧ tgt r α c t p = partWay (β, R) (pt e β R f 1) u' ∧
    (u' < u → (plc r α c t f).2 ≤ rowOf w.1.col R f)

/-- The nearest follower `i` was not called to its row yet. -/
def Free (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p g i : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  Up r α c R i t ∧ ((tgt r α c t i).2 ≤ (plc r α c t i).2 ∨ Low r α c e R t ∨ ((0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1) ∧ (plc r α c t p).2 < R ∧ (tgt r α c t p).2 < R)) ∧
    (Vert r α c p t ∨ Ray r α c e β p R t ∨ (Lev r α c β p R t ∧ (Low r α c e R t ∨ Below r α c p g i t ∨ (0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1))))

/-- The nearest follower `i` is on its way to its row or lower, and still above the row. -/
def Sinks (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p g i : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ((rowOf w.1.col R i < (plc r α c t i).2 ∧ (tgt r α c t i).2 ≤ rowOf w.1.col R i) ∧ (plc r α c t p).2 ≤ (pt e β R i 1).2) ∧
    ((Vert r α c p t ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ (plc r α c t p).1 = (pt e β R i q).1) ∨ (Lev r α c β p R t ∧ (Low r α c e R t ∨ Below r α c p g i t)))

/-- The nearest follower `i` is on its row or lower, and the leader is on a column of a signal point for `i`. -/
def Drop (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p i : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (plc r α c t i).2 ≤ rowOf w.1.col R i ∧ (∀ k, Half e β k → k ≠ i → Kept r α c R k t) ∧ Vert r α c p t ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ (plc r α c t p).1 = (pt e β R i q).1

/-- The leader does not reach the signal point of rank `2` for `k`. -/
def Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p : Fin w.1.n) (R : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  (tilt w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e k) 2 (plc r α c t p) < 1 / 3 ∧ tilt w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e k) 2 (tgt r α c t p) < 1 / 3) ∨
    ((tgt r α c t p).2 = (plc r α c t p).2 ∧ (plc r α c t p).2 ≠ (pt e β R k 2).2)

/-- Some follower is on its row, the leader stays high, and all followers of the half but the nearest one and one more keep their rows. -/
def Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p i : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  Low r α c e R t ∧ (R - 1 / 3 ≤ (plc r α c t p).2 ∧ R - 1 / 3 ≤ (tgt r α c t p).2) ∧ ∃ j, ∀ k, Half e β k → k ≠ i → k ≠ j → Kept r α c R k t ∧ Off r α c e β p R k t

/-- **At most one follower of the half of `β` that is not the nearest is ever called for the wrong rank**, with what keeps it so. -/
def Few (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (p g i : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (Gone r α c β p R t ∧ ∃ j, ∀ k, Half e β k → k ≠ i → k ≠ j → Kept r α c R k t) ∨
    ((∀ k, Half e β k → k ≠ i → Up r α c R k t) ∧ (Free r α c e β p g i R t ∨ Sinks r α c e β p g i R t)) ∨ Drop r α c e β p i R t ∨ Past r α c e β p i R t

theorem kept_up (h : Up r α c R f t) : Kept r α c R f t := ⟨h.1.le, h.2.le⟩

theorem partWay_self (x : ℝ × ℝ) (γ : ℝ) : partWay x x γ = x := by refine Prod.ext ?_ ?_ <;> simp [partWay]

/-- **A bad look of a leader that is not outside**, as `SevenLastPairLost.bad_way`, with the lower follower of a level break. -/
theorem way_low (L : Late r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
    (hp : Led b b' l l' β p) (hB : BadAt r α c p t) : (plc r α c t p).2 ≤ R - 6 ∨ ((tgt r α c (t + 1) p).2 = (plc r α c t p).2 ∧ ∃ f, Fol e f ∧ (plc r α c t f).2 < (plc r α c t p).2 - 3 / 4) ∨
      ((tgt r α c (t + 1) p).1 = (plc r α c t p).1 ∧ ∀ f, Fol e f → (plc r α c t p).2 - 3 / 4 ≤ (plc r α c t f).2) := by
  have D := C.D
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (SevenLastBadInside.ranks C.cg C.two C.mem).1
  have wp : offs β (plc r α c t p).1 ≤ 0 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [W.1, W.2]
  obtain ⟨V, ⟨⟨g₀, i0, e0⟩, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (hp.lead D t) (hp.b0 D) (D.look hB.1).2.2 (by linarith) (no_home_in D W.1 W.2) (O.no_wait tT) hB.2
  have f0 := (fol_iff D.n5 (D.cells t)).2 i0
  rcases h with h | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
  · left; rw [hκ] at h
    linarith [(L.lo g₀ f0).1.2]
  · exact .inr (.inl ⟨h1, g₀, f0, by linarith⟩)
  · exact .inr (.inr ⟨h1, fun f hf => h2.trans (hm f (foll_of C hf t))⟩)

section few

variable (L : Late r α c e b b' l l' g k₀ k₁ R t) (F : SevenLastPairLost.Facts r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (O : Opn r α c e b b' l l' T) (W : Within r α c b b' l l' t) (tT : t ≤ T)
  (hp : Led b b' l l' β p) (ra : ∀ k, Half e β k → k ≠ g ∧ rk (palette w.1.col) (w.1.col k) = 1) (hi : Half e β i) (near : ∀ k, Half e β k → k ≠ i → away e β i < away e β k)

include C in
theorem card_two : (palette w.1.col).card = 2 := (SevenLastBadInside.ranks C.cg C.two C.mem).1

omit hi near in
include ra in
theorem row_one (hk : Half e β k) : rowOf w.1.col R k = R - 3 / 2 := by unfold rowOf row; rw [(ra k hk).2]; push_cast; ring

include ra in
theorem sg_pt (hk : Half e β k) : sg e w.1.col β R k = pt e β R k 1 := by unfold sg pt; rw [(ra k hk).2]

include L F C in
theorem Low.next (h : Low r α c e R t) : Low r α c e R (t + 1) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, (down_step L F C hf h).1⟩

include F C hp ra in
/-- A follower keeps its row in one event, unless its leader is at its signal point of rank `2`. -/
theorem Kept.next (hk : Half e β k) (h : Kept r α c R k t) (no : plc r α c t p ≠ pt e β R k 2) : Kept r α c R k (t + 1) := by
  have D := C.D
  unfold Kept at h ⊢
  rcases D.one t k with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2]; exact ⟨mix_ge b0 b1 h.1 h.2, h.2⟩
  rw [e2]; refine ⟨h.1, ?_⟩
  rcases F.foll k hk.1 hl with h1 | ⟨β', p', hp', hh, q, q1, q2, e3, -, h1, -⟩ | ⟨-, -, h1, -⟩
  · rw [h1]; exact h.1
  · obtain rfl := own_unique (hp'.lead D t).1 (hp.lead D t).1 (SevenRowGroups.on_col k) hh.2 hk.2
    obtain rfl := hp'.one hp D
    rw [card_two C] at q2
    interval_cases q
    · refine le_trans (le_of_eq ?_) h1
      unfold rowOf; rw [(ra k hk).2]
    · exact absurd e3 no
  · exact h1.le

include C hp in
/-- The points of a ray, for the heights and for `tilt`. -/
theorem ray_facts (hf : Half e β f) {v : ℝ} {z : ℝ × ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (hz : z = partWay (β, R) (pt e β R f 1) v) :
    (R - 1 / 3 ≤ z.2 ∧ z.2 ≤ R) ∧ offs β z.1 = v * offs β (pt e β R f 1).1 ∧ R - z.2 = v * (R - (pt e β R f 1).2) ∧
      ∀ k, Half e β k → tilt w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e k) 2 z < 1 / 3 := by
  have D := C.D
  have hb := (hp.lead D 0).1
  obtain ⟨-, a1, a2, a3⟩ := sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hb hf le_rfl le_rfl (by rw [card_two C]; norm_num)
  have h2 : R - z.2 = v * (R - (pt e β R f 1).2) := by rw [hz, ray_snd]; ring
  have a1 : (pt e β R f 1).2 < R := a1
  have a2 : R - 1 / 3 ≤ (pt e β R f 1).2 := a2
  refine ⟨⟨by nlinarith, by nlinarith⟩, by rw [hz, ray_offs (hp.b0 D)], h2, fun k hk => ?_⟩
  exact tilt_ray D.n5 D.even hb hk hf (by norm_num) (by rw [card_two C]) le_rfl (by rw [card_two C]; norm_num) (fun _ => by norm_num) v1 hz

omit C in
include F hp ra in
/-- A good look, in the words of this section. -/
theorem good_ray (hG : GoodAt r α c p t) : ∃ f, Half e β f ∧ ∃ u u' : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ u' ∧ u' ≤ 1 ∧ plc r α c t p = partWay (β, R) (pt e β R f 1) u ∧
    tgt r α c (t + 1) p = partWay (β, R) (pt e β R f 1) u' ∧ (u' < u → (plc r α c t f).2 = rowOf w.1.col R f) ∧
    (0 < u ∨ 0 < u' → ∀ j, Half e β j → away e β j < away e β f → (plc r α c t j).2 = rowOf w.1.col R j) := by
  obtain ⟨-, f, hf, u, u', u0, u1, u0', u1', e1, e2, -, h1, h2⟩ := F.good β p hp hG
  rw [sg_pt ra hf] at e1 e2
  exact ⟨f, hf, u, u', u0, u1, u0', u1', e1, e2, h2, h1⟩

include L F C O W tT hp ra in
/-- **`Past` lasts.** -/
theorem Past.next (h : Past r α c e β p i R t) : Past r α c e β p i R (t + 1) := by
  have D := C.D
  have hb := (hp.lead D t).1
  have hκ := card_two C
  obtain ⟨lw, ⟨y1, y2⟩, j, hj⟩ := h
  have no : ∀ k, Half e β k → Off r α c e β p R k t → plc r α c t p ≠ pt e β R k 2 := fun k hk h h1 => by
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h1] at h
      exact absurd (tilt_sig (R := R) D.n5 D.even hb hk (by norm_num) hκ.ge) h.ne
    · exact h (by rw [h1])
  have hK : ∀ k, Half e β k → k ≠ i → k ≠ j → Kept r α c R k (t + 1) := fun k hk k1 k2 => (hj k hk k1 k2).1.next F C hp ra hk (no k hk (hj k hk k1 k2).2)
  refine ⟨lw.next L F C, ?_⟩
  unfold Off at hj ⊢
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
  · refine ⟨⟨by rw [e1]; exact mix_ge b0 b1 y1 y2, by rw [e2]; exact y2⟩, j, fun k hk k1 k2 => ⟨hK k hk k1 k2, ?_⟩⟩
    rw [e2, e1]
    rcases (hj k hk k1 k2).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨tilt_mix (hp.b0 D) b0 b1 h1 h2, h2⟩
    · have : (partWay (plc r α c t p) (tgt r α c t p) γ).2 = (plc r α c t p).2 := by rw [SevenOver.part_snd, h1]; ring
      exact .inr ⟨by rw [this, h1], by rw [this]; exact h2⟩
  rw [e2]
  by_cases hS : Snd w.1.col (plc r α c t) p
  · obtain ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, -⟩ := good_ray F hp ra ⟨hl, hS⟩
    obtain ⟨-, -, -, h3⟩ := ray_facts C hp hf u0 u1 h1
    obtain ⟨h5, -, -, h4⟩ := ray_facts C hp hf u0' u1' h2
    exact ⟨⟨y1, h5.1⟩, j, fun k hk k1 k2 => ⟨hK k hk k1 k2, .inl ⟨h3 k hk, h4 k hk⟩⟩⟩
  have hB : BadAt r α c p t := ⟨hl, hS⟩
  rcases way_low L C O W tT hp hB with h | ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · refine ⟨⟨y1, by rw [h]; exact y1⟩, j, fun k hk k1 k2 => ⟨hK k hk k1 k2, ?_⟩⟩
    rcases (hj k hk k1 k2).2 with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact .inl ⟨h1, (tilt_level D.n5 D.even hb hk (by norm_num) hκ.ge (F.bad β p hp hB).2.1 h).trans_lt h1⟩
    · exact .inr ⟨h, h2⟩
  · obtain ⟨f, hf, h1⟩ := lw
    linarith [h f hf, rowOf_le w.1.col R f]

include C hp in
/-- One of the followers that are not the nearest is at a given height, or none: this one is left out. -/
theorem one_out (h : ℝ) : ∃ j, ∀ k, Half e β k → k ≠ j → h ≠ (pt e β R k 2).2 := by
  have D := C.D
  by_cases hj : ∃ j, Half e β j ∧ h = (pt e β R j 2).2
  · obtain ⟨j, hj, h1⟩ := hj
    exact ⟨j, fun k hk kj h2 => kj (sig_row (R := R) D.n5 D.even (hp.lead D 0).1 hk hj (by norm_num) (card_two C).ge (h2.symm.trans h1))⟩
  · exact ⟨g, fun k hk _ h1 => hj ⟨k, hk, h1⟩⟩

include L F C O W tT hp ra hi in
/-- **After `Drop`**: the same, or the leader is too low, or `Past`. -/
theorem Drop.next (h : Drop r α c e β p i R t) : Few r α c e β p g i R (t + 1) := by
  have D := C.D
  have hb := (hp.lead D t).1
  have hκ := card_two C
  obtain ⟨di, hK, ⟨v1, v2⟩, q, q1, q2, hq⟩ := h
  have hK' : ∀ k, Half e β k → k ≠ i → Kept r α c R k (t + 1) := fun k hk ki => (hK k hk ki).next F C hp ra hk fun h => by
    exact ki (sig_col (R := R) D.n5 D.even hb hk hi (by norm_num) hκ.ge q1 q2 (by have := congrArg Prod.fst h; exact this.symm.trans hq))
  have di' := (down_step L F C hi.1 di).1
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
  · have x1 : (plc r α c (t + 1) p).1 = (plc r α c t p).1 := by rw [e1, SevenOver.part_fst, v1]; ring
    refine .inr (.inr (.inl ⟨di', hK', ⟨by rw [x1, e2]; exact v1, ?_⟩, q, q1, q2, by rw [x1]; exact hq⟩))
    rw [e2, e1]; exact mix_ge b0 b1 v2 le_rfl
  have lw : Low r α c e R (t + 1) := ⟨i, hi.1, di'⟩
  by_cases hS : Snd w.1.col (plc r α c t) p
  · obtain ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, -⟩ := good_ray F hp ra ⟨hl, hS⟩
    obtain ⟨h6, -, -, h3⟩ := ray_facts C hp hf u0 u1 h1
    obtain ⟨h5, -, -, h4⟩ := ray_facts C hp hf u0' u1' h2
    exact .inr (.inr (.inr ⟨lw, by rw [e2]; exact ⟨h6.1, h5.1⟩, i, fun k hk ki _ => ⟨hK' k hk ki, .inl (by rw [e2]; exact ⟨h3 k hk, h4 k hk⟩)⟩⟩))
  have hB : BadAt r α c p t := ⟨hl, hS⟩
  obtain ⟨m1, m2, -, -⟩ := F.bad β p hp hB
  rcases lt_or_ge (plc r α c t p).2 (R - 1 / 3) with lt | y
  · exact .inl ⟨.inl (by rw [e2]; exact ⟨lt, m1.trans_lt lt⟩), i, fun k hk ki _ => hK' k hk ki⟩
  rcases way_low L C O W tT hp hB with h | ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · obtain ⟨j, hj⟩ := one_out (R := R) C hp (plc r α c t p).2
    exact .inr (.inr (.inr ⟨lw, by rw [e2]; exact ⟨y, by rw [h]; exact y⟩, j, fun k hk ki kj => ⟨hK' k hk ki, .inr (by rw [e2]; exact ⟨h, hj k hk kj⟩)⟩⟩))
  · linarith [h i hi.1, rowOf_le w.1.col R i]

include F C W hp ra in
/-- **`Gone` lasts**, or the leader is outside. -/
theorem Gone.next (h : Gone r α c β p R t) : Gone r α c β p R (t + 1) := by
  have D := C.D
  have hb0 := hp.b0 D
  have wp : offs β (plc r α c t p).1 ≤ 0 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [W.1, W.2]
  unfold Gone at h ⊢
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
  · rw [e2, e1]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by rw [SevenOver.part_snd]; exact mix_lt b0 b1 h1 h2, h2⟩
    · exact .inr ⟨by rw [SevenOver.part_fst, SevenReturns.offs_mix hb0]; exact mix_ge b0 b1 h1 h2.le, h2⟩
  rw [e2]
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  swap
  · rw [e0] at h2; exact absurd wp (not_le.2 h2)
  by_cases hS : Snd w.1.col (plc r α c t) p
  · obtain ⟨f, hf, u, u', u0, u1, -, -, h2, -⟩ := good_ray F hp ra ⟨hl, hS⟩
    exact absurd h1 (not_lt.2 (ray_facts C hp hf u0 u1 h2).1.1)
  · exact .inl ⟨h1, (F.bad β p hp ⟨hl, hS⟩).1.trans_lt h1⟩

include C hp in
theorem pt_low (hk : Half e β k) (q1 : 1 ≤ q) (q2 : q ≤ (palette w.1.col).card) :
    (pt e β R k q).2 ≤ (pt e β R k 1).2 ∧ (pt e β R k 1).2 < R ∧ R - 1 / 3 ≤ (pt e β R k q).2 ∧ offs β (pt e β R k q).1 < 0 := by
  have D := C.D
  have hb := (hp.lead D 0).1
  obtain ⟨h1, h2, h3, -⟩ := sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hb hk le_rfl q1 q2
  exact ⟨h1, h2, h3, (sig_low (R := R) (κ := (palette w.1.col).card) D.n5 D.even hb hk q1 le_rfl q2).2.2.2⟩

include C hp in
theorem Gone.no (h : Gone r α c β p R t) (hk : Half e β k) (q1 : 1 ≤ q) (q2 : q ≤ (palette w.1.col).card) : plc r α c t p ≠ pt e β R k q := fun h1 => by
  obtain ⟨-, -, h3, h4⟩ := pt_low (R := R) C hp hk q1 q2
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h1] at h <;> linarith

include L C hp ra hi near in
/-- **Who is low**: some follower is on its row, or every follower lower than `R - 3/4` is `g` or `i`. -/
theorem who_low (hf : Fol e f) (h : (plc r α c t f).2 < R - 3 / 4) : Low r α c e R t ∨ f = g ∨ f = i := by
  have D := C.D
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨nl, fg, fi⟩ := hn
  have uf : rowOf w.1.col R f < (plc r α c t f).2 := not_le.1 fun h => nl ⟨f, hf, h⟩
  have nr : ¬ SevenLastPairLost.Rests r α c R f t := fun h1 => by
    rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at h; linarith
    · exact uf.ne' h1
  rcases SevenLevels.own_or (D.lead t).1 D.b0 (D.lead' t).1 D.ne.symm (SevenRowGroups.colOf e f) with ho | ho
  · exact nl ⟨g, C.hg.1, (L.out b l (.inl ⟨rfl, rfl⟩) f ⟨hf, ho⟩ fg nr).1 g C.hg (C.first f ⟨hf, ho⟩ fg)⟩
  · have hβ : β = b' := by
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl (ra g C.hg).1
      · rfl
    subst hβ
    exact nl ⟨i, hi.1, (L.out β l' (.inr ⟨rfl, rfl⟩) f ⟨hf, ho⟩ fg nr).1 i hi (near f ⟨hf, ho⟩ fi)⟩

include F C hp hi near in
/-- A follower that is not the nearest stays above its row while the nearest one is above its own. -/
theorem up_next (up : rowOf w.1.col R i < (plc r α c t i).2) (hk : Half e β k) (ki : k ≠ i) (h : Up r α c R k t) : Up r α c R k (t + 1) :=
  (up_step F C hp hk h).resolve_right fun ⟨_, cl⟩ => up.ne' (cl i hi (near k hk ki))

variable (E1 : r.Looks t i → (plc r α c t i).2 < (tgt r α c (t + 1) i).2 → Low r α c e R t ∨ 0 ≤ offs β (plc r α c t p).1) (E2 : (tgt r α c t g).2 ≤ (plc r α c t g).2 ∨ Low r α c e R t ∨ R - 3 / 4 ≤ (plc r α c t g).2)

include F C hi E1 in
/-- `g` and `i` stay below a height, or a follower is on its row, or the leader is not inside. -/
theorem below_next {h : ℝ} (hf : f = g ∨ f = i) (h1 : (plc r α c t f).2 < h) (h2 : (tgt r α c t f).2 < h) :
    ((plc r α c (t + 1) f).2 < h ∧ (tgt r α c (t + 1) f).2 < h) ∨ Low r α c e R t ∨ (r.Looks t i ∧ 0 ≤ offs β (plc r α c t p).1) := by
  have D := C.D
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · left; rw [e1, e2]; exact ⟨mix_lt b0 b1 h1 h2, h2⟩
  rcases le_or_gt (tgt r α c (t + 1) f).2 (plc r α c t f).2 with le | gt
  · left; rw [e2]; exact ⟨h1, le.trans_lt h1⟩
  have fF : Fol e f := by rcases hf with rfl | rfl; exacts [C.hg.1, hi.1]
  rcases F.foll f fF hl with h3 | ⟨-, -, -, -, -, -, -, -, -, -, h3⟩ | ⟨fg, -⟩
  · linarith
  · linarith
  · obtain rfl := hf.resolve_left fg
    exact .inr ((E1 hl gt).imp id fun h => ⟨hl, h⟩)

include L F C O W tT hp ra hi near E1 E2 in
/-- **After `Sinks`.** -/
theorem Sinks.next (hU : ∀ k, Half e β k → k ≠ i → Up r α c R k t) (h : Sinks r α c e β p g i R t) : Few r α c e β p g i R (t + 1) := by
  have D := C.D
  have hb := (hp.lead D t).1
  have hκ := card_two C
  have ri := row_one (R := R) ra hi
  obtain ⟨⟨⟨up, ti⟩, hS1⟩, hleg⟩ := h
  have nol : ¬ r.Looks t i := fun hl => by have := (D.look hl).1; rw [this] at ti; exact absurd ti (not_le.2 up)
  have hU' : ∀ k, Half e β k → k ≠ i → Up r α c R k (t + 1) := fun k hk ki => up_next F C hp hi near up hk ki (hU k hk ki)
  have ti' : (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col R i := by
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -⟩
    · rw [e2]; exact ti
    · exact absurd hl nol
  -- the leg after the event
  have leg : Gone r α c β p R (t + 1) ∨ ((plc r α c (t + 1) p).2 ≤ (pt e β R i 1).2 ∧
      ((Vert r α c p (t + 1) ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette w.1.col).card ∧ (plc r α c (t + 1) p).1 = (pt e β R i q).1) ∨
        (Lev r α c β p R (t + 1) ∧ (Low r α c e R (t + 1) ∨ Below r α c p g i (t + 1))))) := by
    have keep : ∀ {h f}, (f = g ∨ f = i) → (plc r α c t f).2 < h → (tgt r α c t f).2 < h → Low r α c e R (t + 1) ∨ ((plc r α c (t + 1) f).2 < h ∧ (tgt r α c (t + 1) f).2 < h) :=
      fun {h f} hf h1 h2 => by
        rcases below_next F C hi E1 hf h1 h2 with h | h | ⟨h, -⟩
        · exact .inr h
        · exact .inl (h.next L F C)
        · exact absurd h nol
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · right
      rcases hleg with ⟨⟨v1, v2⟩, q, q1, q2, hq⟩ | ⟨⟨v1, v2, v3⟩, hlow⟩
      · have x1 : (plc r α c (t + 1) p).1 = (plc r α c t p).1 := by rw [e1, SevenOver.part_fst, v1]; ring
        refine ⟨by rw [e1]; exact mix_le b0 b1 hS1 (v2.trans hS1), .inl ⟨⟨by rw [x1, e2]; exact v1, ?_⟩, q, q1, q2, by rw [x1]; exact hq⟩⟩
        rw [e2, e1]; exact mix_ge b0 b1 v2 le_rfl
      · have y1 : (plc r α c (t + 1) p).2 = (plc r α c t p).2 := by rw [e1, SevenOver.part_snd, v1]; ring
        refine ⟨by rw [y1]; exact hS1, .inr ⟨⟨by rw [y1, e2]; exact v1, by rw [y1]; exact v2, ?_⟩, ?_⟩⟩
        · rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix (hp.b0 D)]; nlinarith
        · rcases hlow with h | ⟨f, hf, h1, h2⟩
          · exact .inl (h.next L F C)
          · exact (keep hf h1 h2).imp id fun h => ⟨f, hf, by rw [y1]; exact h⟩
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, h3, h4⟩ := good_ray F hp ra ⟨hl, hS⟩
      obtain ⟨-, -, h6, -⟩ := ray_facts C hp hf u0 u1 h1
      obtain ⟨-, p2, -⟩ := pt_low (R := R) C hp hi le_rfl (by rw [hκ]; norm_num)
      have u0'' : 0 < u := by
        rcases u0.lt_or_eq with h | h
        · exact h
        · rw [← h] at h6; linarith
      obtain rfl : f = i := by
        by_contra fi
        exact up.ne' (h4 (.inl u0'') i hi (near f hf fi))
      have e3 : u = 1 := by nlinarith
      have e4 : u' = 1 := by
        by_contra h
        exact up.ne' (h3 (by rw [e3]; exact lt_of_le_of_ne u1' h))
      right
      have e5 : tgt r α c (t + 1) p = plc r α c t p := by rw [h2, h1, e3, e4]
      refine ⟨by rw [e2]; exact hS1, .inl ⟨by unfold Vert; rw [e2, e5]; exact ⟨rfl, le_rfl⟩, 1, le_rfl, by rw [hκ]; norm_num, ?_⟩⟩
      rw [e2, h1, e3]; simp [partWay]
    have hB : BadAt r α c p t := ⟨hl, hS⟩
    obtain ⟨m1, m2, -, -⟩ := F.bad β p hp hB
    rcases lt_or_ge (plc r α c t p).2 (R - 1 / 3) with lt | y
    · exact .inl (.inl (by rw [e2]; exact ⟨lt, m1.trans_lt lt⟩))
    rcases way_low L C O W tT hp hB with h | ⟨h, f, hf, h1⟩ | ⟨h, h1⟩
    · linarith
    · right
      refine ⟨by rw [e2]; exact hS1, .inr ⟨by unfold Lev; rw [e2]; exact ⟨h, y, m2⟩, ?_⟩⟩
      have hR := (L.y β p hp).1.1.2
      rcases who_low L C hp ra hi near hf (by linarith) with h2 | h2 | h2
      · exact .inl (h2.next L F C)
      · subst h2
        rcases E2 with h3 | h3 | h3
        · exact (keep (.inl rfl) h1 (h3.trans_lt h1)).imp id fun h => ⟨f, .inl rfl, by rw [show plc r α c (t + 1) p = plc r α c t p by rw [e2]]; exact h⟩
        · exact .inl (h3.next L F C)
        · linarith
      · subst h2
        exact (keep (.inr rfl) h1 (by linarith)).imp id fun h => ⟨f, .inr rfl, by rw [show plc r α c (t + 1) p = plc r α c t p by rw [e2]]; exact h⟩
    · rcases hleg with ⟨-, q, q1, q2, hq⟩ | ⟨-, h2 | ⟨f, hf, h2, -⟩⟩
      · right
        exact ⟨by rw [e2]; exact hS1, .inl ⟨by unfold Vert; rw [e2]; exact ⟨h, m1⟩, q, q1, q2, by rw [e2]; exact hq⟩⟩
      · obtain ⟨f, hf, h2⟩ := h2
        linarith [h1 f hf, rowOf_le w.1.col R f]
      · have fF : Fol e f := by rcases hf with rfl | rfl; exacts [C.hg.1, hi.1]
        linarith [h1 f fF]
  rcases leg with h | ⟨h1, h2⟩
  · exact .inl ⟨h, i, fun k hk ki _ => kept_up (hU' k hk ki)⟩
  rcases le_or_gt (plc r α c (t + 1) i).2 (rowOf w.1.col R i) with di | di
  · rcases h2 with ⟨h2, h3⟩ | ⟨⟨h2, h3, -⟩, -⟩
    · exact .inr (.inr (.inl ⟨di, fun k hk ki => kept_up (hU' k hk ki), h2, h3⟩))
    · obtain ⟨j, hj⟩ := one_out (R := R) C hp (plc r α c (t + 1) p).2
      exact .inr (.inr (.inr ⟨⟨i, hi.1, di⟩, ⟨h3, by rw [h2]; exact h3⟩, j, fun k hk ki kj => ⟨kept_up (hU' k hk ki), .inr ⟨h2, hj k hk kj⟩⟩⟩))
  · exact .inr (.inl ⟨hU', .inr ⟨⟨⟨di, ti'⟩, h1⟩, h2⟩⟩)

include L F C O W tT hp ra hi near E1 E2 in
/-- **After `Free`.** -/
theorem Free.next (L' : Late r α c e b b' l l' g k₀ k₁ R (t + 1)) (hU : ∀ k, Half e β k → k ≠ i → Up r α c R k t) (h : Free r α c e β p g i R t) : Few r α c e β p g i R (t + 1) := by
  have D := C.D
  have hb := (hp.lead D t).1
  have hb0 := hp.b0 D
  have hκ := card_two C
  have ig := (ra i hi).1
  obtain ⟨hu, hr, hleg⟩ := h
  have hU' : ∀ k, Half e β k → k ≠ i → Up r α c R k (t + 1) := fun k hk ki => up_next F C hp hi near hu.1 hk ki (hU k hk ki)
  have wp : offs β (plc r α c t p).1 ≤ 0 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [W.1, W.2]
  have hz : ∀ {x y γ : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ x → 0 ≤ y → 0 ≤ x + γ * (y - x) := fun b0 b1 h1 h2 => mix_ge b0 b1 h1 h2
  -- the leg after the event
  have leg : Gone r α c β p R (t + 1) ∨ Vert r α c p (t + 1) ∨ Ray r α c e β p R (t + 1) ∨
      (Lev r α c β p R (t + 1) ∧ (Low r α c e R (t + 1) ∨ Below r α c p g i (t + 1) ∨ (0 ≤ offs β (plc r α c (t + 1) p).1 ∧ 0 ≤ offs β (tgt r α c (t + 1) p).1))) := by
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · right
      rcases hleg with ⟨v1, v2⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, h3⟩ | ⟨⟨v1, v2, v3⟩, hlow⟩
      · left
        have x1 : (plc r α c (t + 1) p).1 = (plc r α c t p).1 := by rw [e1, SevenOver.part_fst, v1]; ring
        refine ⟨by rw [x1, e2]; exact v1, ?_⟩
        rw [e2, e1]; exact mix_ge b0 b1 v2 le_rfl
      · right; left
        refine ⟨f, hf, u + γ * (u' - u), u', mix_ge b0 b1 u0 u0', mix_le b0 b1 u1 u1', u0', u1', ?_, by rw [e2, h2], fun h => (down_step L F C hf.1 (h3 ?_)).1⟩
        · rw [e1, h1, h2]; refine Prod.ext ?_ ?_ <;> simp only [partWay] <;> ring
        · by_contra h4
          rw [not_lt] at h4
          nlinarith
      · right; right
        have y1 : (plc r α c (t + 1) p).2 = (plc r α c t p).2 := by rw [e1, SevenOver.part_snd, v1]; ring
        refine ⟨⟨by rw [y1, e2]; exact v1, by rw [y1]; exact v2, ?_⟩, ?_⟩
        · rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix hb0]; nlinarith
        have out : 0 ≤ offs β (plc r α c t p).1 → (0 ≤ offs β (plc r α c (t + 1) p).1 ∧ 0 ≤ offs β (tgt r α c (t + 1) p).1) := fun h => by
          rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix hb0]; exact ⟨hz b0 b1 h (h.trans v3), h.trans v3⟩
        rcases hlow with h | ⟨f, hf, h1, h2⟩ | ⟨h, -⟩
        · exact .inl (h.next L F C)
        · rcases below_next F C hi E1 hf h1 h2 with h | h | ⟨-, h⟩
          · exact .inr (.inl ⟨f, hf, by rw [y1]; exact h⟩)
          · exact .inl (h.next L F C)
          · exact .inr (.inr (out h))
        · exact .inr (.inr (out h))
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, h3, -⟩ := good_ray F hp ra ⟨hl, hS⟩
      exact .inr (.inr (.inl ⟨f, hf, u, u', u0, u1, u0', u1', by rw [e2]; exact h1, h2, fun h => by rw [e2]; exact (h3 h).le⟩))
    have hB : BadAt r α c p t := ⟨hl, hS⟩
    obtain ⟨m1, m2, m3, -⟩ := F.bad β p hp hB
    rcases lt_or_ge (plc r α c t p).2 (R - 1 / 3) with lt | y
    · exact .inl (.inl (by rw [e2]; exact ⟨lt, m1.trans_lt lt⟩))
    rcases way_low L C O W tT hp hB with h | ⟨h, f, hf, h1⟩ | ⟨h, h1⟩
    · linarith
    · rcases wp.lt_or_eq with neg | z0
      swap
      · -- on the base column: out
        refine .inl (.inr ?_)
        rw [e2]
        refine ⟨z0.ge, lt_of_le_of_ne (z0.ge.trans m2) fun h2 => m3 (Prod.ext (SevenReturns.offs_inj hb0 (h2.symm.trans z0.symm)) h)⟩
      right; right; right
      refine ⟨by unfold Lev; rw [e2]; exact ⟨h, y, m2⟩, ?_⟩
      have ep : plc r α c (t + 1) p = plc r α c t p := by rw [e2]
      have hR := (L.y β p hp).1.1.2
      have fin : ∀ {f}, (f = g ∨ f = i) → (plc r α c t f).2 < (plc r α c t p).2 - 3 / 4 → (tgt r α c t f).2 ≤ (plc r α c t f).2 → Low r α c e R (t + 1) ∨ Below r α c p g i (t + 1) := fun {f} hf h1 h2 => by
        rcases below_next F C hi E1 hf h1 (h2.trans_lt h1) with h | h | ⟨-, h⟩
        · exact .inr ⟨f, hf, by rw [ep]; exact h⟩
        · exact .inl (h.next L F C)
        · exact absurd neg (not_lt.2 h)
      suffices h : Low r α c e R (t + 1) ∨ Below r α c p g i (t + 1) from h.elim .inl fun h => .inr (.inl h)
      rcases who_low L C hp ra hi near hf (by linarith) with h2 | h2 | h2
      · exact .inl (h2.next L F C)
      · subst h2
        rcases E2 with h3 | h3 | h3
        · exact fin (.inl rfl) h1 h3
        · exact .inl (h3.next L F C)
        · linarith
      · subst h2
        rcases hr with h3 | h3 | ⟨⟨h3, -⟩, -⟩
        · exact fin (.inr rfl) h1 h3
        · exact .inl (h3.next L F C)
        · exact absurd neg (not_lt.2 h3)
    · exact .inr (.inl (by unfold Vert; rw [e2]; exact ⟨h, m1⟩))
  rcases leg with h | leg
  · exact .inl ⟨h, i, fun k hk ki _ => kept_up (hU' k hk ki)⟩
  refine .inr (.inl ⟨hU', ?_⟩)
  -- the nearest follower
  by_cases hu' : Up r α c R i (t + 1)
  · refine .inl ⟨hu', ?_, leg⟩
    -- if it rises, the leader is on its base column, below `R`
    have rise : (r.Looks t i ∧ 0 ≤ offs β (plc r α c t p).1) → (plc r α c (t + 1) i).2 < R → (0 ≤ offs β (plc r α c (t + 1) p).1 ∧ 0 ≤ offs β (tgt r α c (t + 1) p).1) ∧
        (plc r α c (t + 1) p).2 < R ∧ (tgt r α c (t + 1) p).2 < R := fun ⟨hl, h1⟩ h2 => by
      have ep := (D.look hl).2.1
      have nr : ¬ SevenLastPairLost.Rests r α c R i (t + 1) := fun h => by
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · exact h2.ne h
        · exact hu'.1.ne' h
      obtain ⟨y1, y2⟩ := (L'.out β p hp i hi ig nr).2.2 hu'.1
      have h1' : 0 ≤ offs β (plc r α c (t + 1) p).1 := by rw [ep]; exact h1
      refine ⟨⟨h1', ?_⟩, y1, y2⟩
      rcases leg with ⟨h3, -⟩ | ⟨f, hf, u, u', u0, u1, u0', u1', h3, h4, -⟩ | ⟨⟨-, -, h3⟩, -⟩
      · rw [h3]; exact h1'
      · obtain ⟨-, x1, x2, -⟩ := ray_facts C hp hf u0 u1 h3
        obtain ⟨-, -, -, p4⟩ := pt_low (R := R) C hp hf le_rfl (by rw [hκ]; norm_num)
        have : u = 0 := by
          rcases u0.lt_or_eq with h | h
          · rw [x1] at h1'; nlinarith
          · exact h.symm
        rw [this, zero_mul] at x2
        linarith
      · exact h1'.trans h3
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · rcases hr with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
      · left; rw [e2, e1]; exact mix_ge b0 b1 h le_rfl
      · exact .inr (.inl (h.next L F C))
      · -- the leader keeps its half-plane
        refine .inr (.inr ?_)
        rcases D.one t p with ⟨γ', b0', b1', e1', e2'⟩ | ⟨hl', e0', e2', -⟩
        · rw [e2', e1', SevenOver.part_fst, SevenReturns.offs_mix hb0, SevenOver.part_snd]
          exact ⟨⟨hz b0' b1' h1 h2, h2⟩, mix_lt b0' b1' h3 h4, h4⟩
        rw [e2']
        by_cases hS : Snd w.1.col (plc r α c t) p
        · obtain ⟨f, hf, u, u', u0, u1, u0', u1', q1, -, -, -⟩ := good_ray F hp ra ⟨hl', hS⟩
          obtain ⟨-, x1, x2, -⟩ := ray_facts C hp hf u0 u1 q1
          obtain ⟨-, -, -, p4⟩ := pt_low (R := R) C hp hf le_rfl (by rw [hκ]; norm_num)
          have : u = 0 := by
            rcases u0.lt_or_eq with h | h
            · rw [x1] at h1; nlinarith
            · exact h.symm
          rw [this, zero_mul] at x2
          linarith
        · obtain ⟨m1, m2, -, -⟩ := F.bad β p hp ⟨hl', hS⟩
          exact ⟨⟨h1, h1.trans m2⟩, h3, m1.trans_lt h3⟩
    · rcases le_or_gt (tgt r α c (t + 1) i).2 (plc r α c t i).2 with h | h
      · left; rw [e2]; exact h
      · rcases E1 hl h with h1 | h1
        · exact .inr (.inl (h1.next L F C))
        · refine .inr (.inr (rise ⟨hl, h1⟩ ?_))
          rcases F.foll i hi.1 hl with h2 | ⟨-, -, -, -, -, -, -, -, -, -, h2⟩ | ⟨-, ⟨-, h2⟩, -⟩
          · linarith
          · linarith
          · rw [e2]; exact h2
  -- it is called now
  right
  obtain ⟨⟨q, q1, q2, hq⟩, -⟩ := (up_step F C hp hi hu).resolve_left hu'
  have hq : plc r α c t p = pt e β R i q := hq
  obtain ⟨hl, ep⟩ : r.Looks t i ∧ plc r α c (t + 1) = plc r α c t := by
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · refine absurd ?_ hu'
      unfold Up
      rw [e1, e2, SevenOver.part_snd]
      have := mix_lt b0 b1 (neg_lt_neg hu.1) (neg_lt_neg hu.2)
      exact ⟨by linarith, hu.2⟩
    · exact ⟨hl, e2⟩
  have hi1 : rowOf w.1.col R i < (plc r α c (t + 1) i).2 := by rw [ep]; exact hu.1
  have hi2 : (tgt r α c (t + 1) i).2 ≤ rowOf w.1.col R i := not_lt.1 fun h => hu' ⟨hi1, h⟩
  have hq' : plc r α c (t + 1) p = pt e β R i q := by rw [ep]; exact hq
  obtain ⟨p1, p2, p3, p4⟩ := pt_low (R := R) C hp hi q1 q2
  refine ⟨⟨⟨hi1, hi2⟩, by rw [hq']; exact p1⟩, ?_⟩
  rcases leg with h | ⟨f, hf, u, u', u0, u1, u0', u1', h1, h2, h3⟩ | ⟨h, h1 | h1 | ⟨h1, -⟩⟩
  · exact .inl ⟨h, q, q1, q2, by rw [hq']⟩
  · -- on a ray: it is the end of the ray of `i`, and the leader stays there
    left
    have key : f = i ∧ q = 1 := by
      by_contra hn
      have h4 := tilt_ray (R := R) (z := plc r α c (t + 1) p) D.n5 D.even hb hi hf q1 q2 le_rfl (by rw [hκ]; norm_num) (fun h h' => hn ⟨h.symm, h'⟩) u1 h1
      rw [hq'] at h4
      exact absurd (tilt_sig (R := R) D.n5 D.even hb hi q1 q2) h4.ne
    obtain ⟨rfl, rfl⟩ := key
    obtain ⟨-, -, x2, -⟩ := ray_facts C hp hf u0 u1 h1
    rw [hq'] at x2
    have e3 : u = 1 := by nlinarith
    have e4 : u' = 1 := by
      by_contra h
      exact absurd (h3 (by rw [e3]; exact lt_of_le_of_ne u1' h)) (not_le.2 hi1)
    refine ⟨?_, 1, le_rfl, q2, by rw [hq']⟩
    unfold Vert; rw [h2, h1, e3, e4]; exact ⟨rfl, le_rfl⟩
  · exact .inr ⟨h, .inl h1⟩
  · exact .inr ⟨h, .inr h1⟩
  · rw [hq'] at h1; exact absurd p4 (not_lt.2 h1)

include L F C O W tT hp ra hi near E1 E2 in
/-- **One event keeps `Few`.** -/
theorem Few.next (L' : Late r α c e b b' l l' g k₀ k₁ R (t + 1)) (h : Few r α c e β p g i R t) : Few r α c e β p g i R (t + 1) := by
  rcases h with ⟨h, j, hj⟩ | ⟨hU, h | h⟩ | h | h
  · exact .inl ⟨h.next F C W hp ra, j, fun k hk ki kj => (hj k hk ki kj).next F C hp ra hk (h.no C hp hk (by norm_num) (card_two C).ge)⟩
  · exact h.next L F C O W tT hp ra hi near E1 E2 L' hU
  · exact h.next L F C O W tT hp ra hi near E1 E2 hU
  · exact h.next L F C O W tT hp ra hi
  · exact .inr (.inr (.inr (h.next L F C O W tT hp ra)))

end few

/-- **`Few` at the time of `Sent`**, for the leader `l'`. -/
theorem few_of_sent (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (r1 : rk (palette w.1.col) a = 1) (hi : Half e b' i) (near : ∀ k, Half e b' k → k ≠ i → away e b' i < away e b' k) : Few r α c e b' l' g i R s := by
  obtain ⟨W, C, V, P⟩ := SevenLastBadInside.inv_of_sent I K M hZ h0
  have L := SevenLastPairLost.late_of_sent I K M hZ h0
  have D := C.D
  have ll := SevenLastSent.leaders_ne D
  have hB' := (D.lead' s).1
  have tm := team_in D W.1 W.2
  have hp : Led b b' l l' b' l' := .inr ⟨rfl, rfl⟩
  have ra : ∀ k, Half e b' k → k ≠ g ∧ rk (palette w.1.col) (w.1.col k) = 1 := fun k hk => by
    have kg : k ≠ g := fun h => D.ne (own_unique (D.lead s).1 hB' (SevenRowGroups.on_col k) (by rw [h]; exact C.hg.2) hk.2)
    exact ⟨kg, by rw [C.one k hk.1 kg]; exact r1⟩
  obtain ⟨tm2, h2⟩ := I.ord
  have S : Serve w.1.col (Function.update (plc r α c s) l Z) (Function.update (tgt r α c s) l Z) R := by
    rcases h2.1 with h | F
    · exact h.1
    exfalso
    have k0 := (SevenLastSent.foll_ne_lead D (M.f0 s)).1
    have h3 := (abs_le.1 (F.foll k₀ (by rw [Function.update_of_ne k0]; exact (M.f0 s).foll)).2.1).2
    unfold gap at h3
    rw [Function.update_of_ne k0, I.r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have nl : ∀ {f}, Fol e f → f ≠ l := fun hf => (SevenLastSent.foll_ne_lead D ((fol_iff D.n5 (D.cells s)).1 hf)).1
  have sf : ∀ {f}, Half e b' f → signalFor w.1.col (Function.update (plc r α c s) l Z) b' R f = pt e b' R f 1 := fun {f} hf => by
    rw [← sg_pt ra hf]
    unfold signalFor; rw [Function.update_of_ne (nl hf.1), SevenRowGroups.at_col D.n5 (D.cells s) hf.1]; rfl
  have hl' : Leads (Function.update (plc r α c s) l Z) b' l' := ⟨hB', by rw [Function.update_of_ne ll]; exact (D.lead' s).2⟩
  -- the followers of the half
  have foll : ∀ k, Half e b' k → (tgt r α c s k = plc r α c s k ∧ ((plc r α c s k).2 = R ∨ (plc r α c s k).2 = rowOf w.1.col R k)) ∨
      ((rowOf w.1.col R k ≤ (tgt r α c s k).2 ∧ (tgt r α c s k).2 ≤ (plc r α c s k).2) ∧ plc r α c s l' = pt e b' R k 1 ∧ tgt r α c s l' = plc r α c s l') := fun k hk => by
    have h3 := (S.foll k (by rw [Function.update_of_ne (nl hk.1)]; exact ((fol_iff D.n5 (D.cells s)).1 hk.1).foll)).2
    rw [Function.update_of_ne (nl hk.1), Function.update_of_ne (nl hk.1)] at h3
    rcases h3 with h3 | ⟨h3, h4, -, β₁, p₁, hp₁, o, h6, h7⟩
    · exact .inl h3
    right
    rw [SevenRowGroups.at_col D.n5 (D.cells s) hk.1] at o
    obtain rfl := own_unique hp₁.1 hB' (SevenRowGroups.on_col k) o hk.2
    have e1 : p₁ = l' := tm2.lead_one hp₁ hl'
    subst e1
    rw [sf hk] at h6
    rw [Function.update_of_ne ll] at h6 h7
    rw [Function.update_of_ne ll] at h7
    exact ⟨⟨h3, h4⟩, h6, h7⟩
  have kp : ∀ k, Half e b' k → Kept r α c R k s := fun k hk => by
    unfold Kept
    rcases foll k hk with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩
    · rw [h1]
      have := rowOf_le w.1.col R k
      rcases h2 with h2 | h2 <;> constructor <;> linarith
    · exact ⟨h1.trans h2, h1⟩
  have dn : ∀ k, Half e b' k → (tgt r α c s k).2 ≤ (plc r α c s k).2 := fun k hk => by
    rcases foll k hk with ⟨h1, -⟩ | ⟨⟨-, h1⟩, -⟩
    · rw [h1]
    · exact h1
  -- the leader
  obtain ⟨f, hf, ho, u, u', u0, u1, u0', u1', e1, e2, -, hq⟩ := S.lead b' l' hl'
  rw [Function.update_of_ne ll] at e1 e2
  have fF : Fol e f := by
    by_cases fl : f = l
    · subst fl
      rw [Function.update_self] at hf
      have hc : Settle.Cells (tgt r α c s) e := fun j => ((D.stay s).2 j).2
      have h8 := (Settle.same_lead D.n5 (D.cells s) hc (D.lead s)).2
      rw [I.aim] at h8
      exact absurd hf (fun h => tm2.not_foll (j := f) (b := b) ⟨(D.lead s).1, by rw [Function.update_self]; exact h8⟩ (by rw [Function.update_self]; exact h))
    · rw [Function.update_of_ne fl] at hf
      exact (fol_iff D.n5 (D.cells s)).2 (SevenLooseHalt.inner_of tm hf)
  rw [Function.update_of_ne (nl fF), SevenRowGroups.at_col D.n5 (D.cells s) fF] at ho
  have hf' : Half e b' f := ⟨fF, ho⟩
  rw [sf hf'] at e1 e2
  rw [Function.update_of_ne (nl hf'.1)] at hq
  have e1 : plc r α c s l' = partWay (b', R) (pt e b' R f 1) u := e1
  have e2 : tgt r α c s l' = partWay (b', R) (pt e b' R f 1) u' := e2
  obtain ⟨y1, -, -, z1⟩ := ray_facts C hp hf' u0 u1 e1
  obtain ⟨y2, -, -, z2⟩ := ray_facts C hp hf' u0' u1' e2
  by_cases lw : Low r α c e R s
  · exact .inr (.inr (.inr ⟨lw, ⟨y1.1, y2.1⟩, i, fun k hk _ _ => ⟨kp k hk, .inl ⟨z1 k hk, z2 k hk⟩⟩⟩))
  have ab : ∀ k, Fol e k → rowOf w.1.col R k < (plc r α c s k).2 := fun k hk => not_le.1 fun h => lw ⟨k, hk, h⟩
  refine .inr (.inl ⟨fun k hk ki => ⟨ab k hk.1, not_le.1 fun h => ?_⟩, ?_⟩)
  · refine lw ⟨i, hi.1, (L.out b' l' hp k hk (ra k hk).1 fun h1 => ?_).1 i hi (near k hk ki)⟩
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [h1] at h; linarith [rowOf_le w.1.col R k]
    · exact (ab k hk.1).ne' h1
  by_cases hu : Up r α c R i s
  · exact .inl ⟨hu, .inl (dn i hi), .inr (.inl ⟨f, hf', u, u', u0, u1, u0', u1', e1, e2, fun h => (hq h).le⟩)⟩
  · have ti : (tgt r α c s i).2 ≤ rowOf w.1.col R i := not_lt.1 fun h => hu ⟨ab i hi.1, h⟩
    rcases foll i hi with ⟨h1, -⟩ | ⟨-, h1, h2⟩
    · rw [h1] at ti; exact absurd (ab i hi.1) (not_lt.2 ti)
    · refine .inr ⟨⟨⟨ab i hi.1, ti⟩, by rw [h1]⟩, .inl ⟨by unfold Vert; rw [h2]; exact ⟨rfl, le_rfl⟩, 1, le_rfl, by rw [card_two C]; norm_num, by rw [h1]⟩⟩

/-- The nearest follower of the half of `b'`. -/
def Nearest (e : Fin w.1.n ≃ Fin w.1.n) (β : ℝ) (i : Fin w.1.n) : Prop := Half e β i ∧ ∀ k, Half e β k → k ≠ i → away e β i < away e β k

theorem nearest_ex (C : Cast r α c e b b' l l' g a) (W : Within r α c b b' l l' t) (hb : Base w.1.n β) : ∃ i, Nearest e β i := by
  have D := C.D
  obtain ⟨i, hi, hm⟩ := nearest (by have := C.n8; omega) D.even (D.cells t) (team_in D W.1 W.2) hb
  exact ⟨i, hi, fun k hk ki => lt_of_le_of_ne (not_lt.1 (hm k hk)) fun h => ki (SevenRowGroups.dist_inj D.n5 D.even hb h).symm⟩

/-- In the half of `b'` all followers have the rank `1`, if `a` has it. -/
theorem half_ranks (C : Cast r α c e b b' l l' g a) (r1 : rk (palette w.1.col) a = 1) : ∀ k, Half e b' k → k ≠ g ∧ rk (palette w.1.col) (w.1.col k) = 1 := fun k hk => by
  have D := C.D
  have kg : k ≠ g := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (SevenRowGroups.on_col k) (by rw [h]; exact C.hg.2) hk.2)
  exact ⟨kg, by rw [C.one k hk.1 kg]; exact r1⟩

/-- At `Sent` both leaders are strictly inside, and `g` is high. -/
theorem starts_of_sent (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s) (C : Cast r α c e b b' l l' g a) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) : Starts r α c e b b' l l' g R s := by
  have hr := rowOf_le w.1.col R g
  refine ⟨fun _ => .inl ⟨by linarith [I.gp.1], by linarith [I.gp.2]⟩, fun β p hp h1 h2 => ?_⟩
  exfalso
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v, v0, -, hv⟩ := I.ray
    have hb0 := C.D.b0
    have e1 : offs β (plc r α c s p).1 = v * offs β Z.1 := by rw [hv]; exact ray_offs hb0 Z v
    rw [I.aim] at h2
    rw [e1] at h1; nlinarith
  · exact absurd h0 (not_lt.2 h1)

/-- **From `Entry` on, with `Few` and `Starts` at that time, up to the first time at which a leader is outside or all followers are down**: `Late`, `Holds` and `Few` last, and as long as `g` is above its row no leader is outside. -/
theorem trace_of (E : Entry r α c e b b' l l' g k₀ k₁ a R s) (B₀ : rk (palette w.1.col) a = 1 → Few r α c e b' l' g i R s) (G₀ : Starts r α c e b b' l l' g R s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (hE : r.EpochsBetween (N + 2) T' T) (hi : Nearest e b' i) (h1 : s ≤ t) (h2 : t ≤ T')
    (hw : ∀ q, s ≤ q → q < t → Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2) :
    (Late r α c e b b' l l' g k₀ k₁ R t ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t) ∧ ((rk (palette w.1.col) a = 1 → Few r α c e b' l' g i R t) ∧ Starts r α c e b b' l l' g R t) ∧
      ((plc r α c t g).2 ≤ rowOf w.1.col R g ∨
        ((Inv r α c e b b' l l' g a R t ∧ Within r α c b b' l l' t) ∧ ((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∧ (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R)) := by
  obtain ⟨C, Q, W₀, V, L0, A0, q0, q1⟩ := E
  have D := C.D
  have ne : k₁ ≠ k₀ := fun h => by have := Q.lt; rw [h] at this; exact lt_irrefl _ this
  have TT := epochs_le hE
  induction t, h1 using Nat.le_induction with
  | base => exact ⟨⟨L0, A0⟩, ⟨B₀, G₀⟩, .inr ⟨⟨V, W₀⟩, q0, q1⟩⟩
  | succ q hq ih =>
    obtain ⟨⟨L, A⟩, ⟨B, G⟩, h⟩ := ih (by omega) fun v v1 v2 => hw v v1 (by omega)
    obtain ⟨W, live⟩ := hw q hq (by omega)
    have qT : q ≤ T := by omega
    by_cases gd : (plc r α c q g).2 ≤ rowOf w.1.col R g
    · have F := L.facts C K.O W qT Q gd live
      have L' := SevenLastPairLost.late_next L F C W Q
      refine ⟨⟨L', fun β p hp => SevenLastPairLost.holds_next L F C K.O W qT hp (A β p hp)⟩, ⟨fun r1 => ?_, G.next L F C W⟩, .inl (down_step L F C C.hg.1 gd).1⟩
      have lw : Low r α c e R q := ⟨g, C.hg.1, gd⟩
      exact (B r1).next L F C K.O W qT (.inr ⟨rfl, rfl⟩) (half_ranks C r1) hi.1 hi.2 (fun _ _ => .inl lw) (.inr (.inl lw)) L'
    obtain ⟨⟨V, -⟩, r0, r1⟩ := h.resolve_left gd
    have r0' := SevenLastPairLost.stay_top V C K.O W qT L (not_le.1 gd) Q.h0 Q.n0 Q.h1 Q.n1 ne r0 r1.1
    have r1' := SevenLastPairLost.stay_top V C K.O W qT L (not_le.1 gd) Q.h1 Q.n1 Q.h0 Q.n0 ne.symm r1 r0.1
    have P : Pair r α c e R q := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0, r1⟩
    have P' : Pair r α c e R (q + 1) := ⟨b, k₀, k₁, (D.lead 0).1, ⟨ne.symm, Q.same C⟩, Q.h0, Q.h1, r0', r1'⟩
    have F := SevenLastPairLost.facts_inv V C K.O W qT P P'
    have V' := SevenLastBadInside.inv_next V C K.O W qT P P'
    have L' := SevenLastPairLost.late_next L F C W Q
    refine ⟨⟨L', fun β p hp => SevenLastPairLost.holds_next L F C K.O W qT hp (A β p hp)⟩, ⟨fun r1 => ?_, G.next L F C W⟩, .inr ⟨⟨V', SevenLastBadInside.win_next C K.O K.low K.hN W V' P' (epochs_earlier h2 hE)⟩, r0', r1'⟩⟩
    refine (B r1).next L F C K.O W qT (.inr ⟨rfl, rfl⟩) (half_ranks C r1) hi.1 hi.2 (fun hl h3 => ?_) ?_ L'
    · rcases V.foll C K.O W qT P' hi.1.1 hl with h4 | ⟨-, -, -, -, -, -, -, -, -, -, h4⟩ | ⟨h4, -⟩
      · linarith
      · linarith
      · right; rw [h4 b' l' (D.lead' q)]; exact (SevenRowGroups.offs_base D.b0').ge
    · rcases V.fall g C.hg.1 with h4 | h4 | ⟨-, h4, -⟩
      · exact .inl h4
      · exact absurd rfl (half_ranks C r1 g h4.1).1
      · exact .inr (.inr (by linarith))

/-- **From `Sent` on, up to the first time at which a leader is outside or all followers are down**: `Late`, `Holds` and `Few` last, and as long as `g` is above its row no leader is outside. -/
theorem trace (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hE : r.EpochsBetween (N + 2) T' T) (hi : Nearest e b' i) (h1 : s ≤ t) (h2 : t ≤ T')
    (hw : ∀ q, s ≤ q → q < t → Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2) :
    (Late r α c e b b' l l' g k₀ k₁ R t ∧ ∀ β p, Led b b' l l' β p → Holds r α c e β p R t) ∧ ((rk (palette w.1.col) a = 1 → Few r α c e b' l' g i R t) ∧ Starts r α c e b b' l l' g R t) ∧
      ((plc r α c t g).2 ≤ rowOf w.1.col R g ∨
        ((Inv r α c e b b' l l' g a R t ∧ Within r α c b b' l l' t) ∧ ((plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R) ∧ (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R)) := trace_of (entry_of_sent I K M hZ h0) (fun r1 => few_of_sent I K M hZ h0 r1 hi.1 hi.2) (starts_of_sent I (entry_of_sent I K M hZ h0).cast hZ h0) K hE hi h1 h2 hw

/-- **(1) A leader outside ends the run.**  `Late` and `Holds` at `s`, `g` on its row or lower, and a leader outside, place and target: the start is over in `N + 2` epochs. -/
theorem outside_over (C : Cast r α c e b b' l l' g a) (Q : Twin e b g k₀ k₁) (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (L : Late r α c e b b' l l' g k₀ k₁ R s) (A : ∀ β p, Led b b' l l' β p → Holds r α c e β p R s)
    (tm : Team (plc r α c t) w.1.col e) (gd : (plc r α c s g).2 ≤ rowOf w.1.col R g)
    (h : (0 < offs b (plc r α c s l).1 ∧ 0 < offs b (tgt r α c s l).1) ∨ (0 < offs b' (plc r α c s l').1 ∧ 0 < offs b' (tgt r α c s l').1))
    (hE : r.EpochsBetween (N + 2) s T) : False := by
  have D := C.D
  have gd' : (tgt r α c s g).2 ≤ rowOf w.1.col R g := by
    rcases L.fall g C.hg.1 with h1 | ⟨⟨h1, -⟩, -⟩ | ⟨-, h1, -⟩
    · exact h1.trans gd
    · exact absurd gd (not_le.2 h1)
    · linarith [rowOf_le w.1.col R g]
  have hi : (∃ f, Fol e f ∧ Up r α c R f s) ∨ ((∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c s f).2 ∧ R - 5 / 2 ≤ (tgt r α c s f).2) ∧
      ∀ β p, Leads (plc r α c s) β p → R - 1 / 3 ≤ (plc r α c s p).2 ∧ R - 1 / 3 ≤ (tgt r α c s p).2) := by
    by_cases hu : ∃ f, Fol e f ∧ Up r α c R f s
    · exact .inl hu
    refine .inr ⟨fun f hf => ⟨(L.lo f hf).1.1, (L.lo f hf).2.1⟩, fun β p hp => ?_⟩
    rcases (A β p (D.third hp)).1 with h | ⟨i, -, hv⟩ | ⟨i, f, -, -, -, -, -, hv⟩ | ⟨-, f, hf, hv⟩
    · exact h
    · obtain ⟨j, hj, ji, -⟩ := third C tm hp.1 i i
      exact absurd ⟨j, hj.1, (hv j hj ji).2⟩ hu
    · obtain ⟨j, hj, ji, jf⟩ := third C tm hp.1 i f
      exact absurd ⟨j, hj.1, hv j hj ji jf⟩ hu
    · exact absurd ⟨f, hf.1, hv⟩ hu
  rcases h with h | h
  · exact out_ends O.symm hH.symm hN h C.hg.1 Q.h0.1 Q.h1.1 Q.n1 C.one ⟨gd, gd'⟩ L.kk hi hE
  · exact out_ends O hH hN h C.hg.1 Q.h0.1 Q.h1.1 Q.n1 C.one ⟨gd, gd'⟩ L.kk hi hE

/-- **All followers down, both leaders high**: no leader outside, every follower on its row or lower and at most `5/2` below `R`, both leaders at most `1/3` below `R`; places and targets. -/
structure Down (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  win : Within r α c b b' l l' t
  foll : ∀ f, Fol e f → ((plc r α c t f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (plc r α c t f).2 ∧ R - 5 / 2 ≤ (tgt r α c t f).2
  fall : ∀ f, Fol e f → (tgt r α c t f).2 ≤ (plc r α c t f).2
  high : ∀ β p, Led b b' l l' β p → (R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R

/-- **The dead phase**: `Down`, the invariants of the stretch before it, and no leader goes inside from its base column. -/
structure Dead (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ i : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop where
  dn : Down r α c e b b' l l' R t
  late : Late r α c e b b' l l' g k₀ k₁ R t
  few : rk (palette w.1.col) a = 1 → Few r α c e b' l' g i R t
  in0 : ∀ β p, Led b b' l l' β p → 0 ≤ offs β (plc r α c t p).1 → 0 ≤ offs β (tgt r α c t p).1

/-- **After `Entry`, with `Few` and `Starts` at that time, a run that is still open gets to `Down`**: in `2 n (2 N' + 29)` epochs, if `N + 2` more are left.  The first alternative of
`SevenLastPairLost.down_high_of` only, and no hypothesis on the stretch. -/
theorem to_down_of (E : Entry r α c e b b' l l' g k₀ k₁ a R s) (B₀ : rk (palette w.1.col) a = 1 → Few r α c e b' l' g i R s) (G₀ : Starts r α c e b b' l l' g R s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1)) + w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T)
    (hi : Nearest e b' i) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ Dead r α c e b b' l l' g k₀ k₁ i a R t ∧
      ∀ q, s ≤ q → q < t → Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2 := by
  have C := E.cast
  have Q := E.twin
  have W₀ := E.win
  have D := C.D
  have tm := team_in D W₀.1 W₀.2
  have TT := epochs_le hE'
  let X : ℕ → Prop := fun q => Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2
  have ex : ∃ t, (s ≤ t ∧ t ≤ T') ∧ ¬ X t := by
    obtain ⟨t, t1, t2, ⟨-, h, -⟩ | ⟨h, -⟩⟩ := SevenLastPairLost.down_high_of E K hN hE hE'
    · exact ⟨t, ⟨t1, t2⟩, fun ⟨_, f, hf, h1⟩ => absurd (h f hf).1.1 (not_le.2 h1)⟩
    · exact ⟨t, ⟨t1, t2⟩, fun ⟨h1, _⟩ => h.elim (fun h => absurd h1.1 (not_le.2 h.1)) fun h => absurd h1.2 (not_le.2 h.1)⟩
  obtain ⟨⟨t1, t2⟩, hX⟩ := Nat.find_spec ex
  have hm : ∀ q, s ≤ q → q < Nat.find ex → X q := fun q q1 q2 => by
    by_contra h
    exact Nat.find_min ex q2 ⟨⟨q1, by omega⟩, h⟩
  generalize Nat.find ex = t at *
  obtain ⟨⟨L, A⟩, ⟨B, G⟩, hg⟩ := trace_of E B₀ G₀ K hE' hi t1 t2 hm
  have W : Within r α c b b' l l' t := by
    by_contra hn
    have gd := hg.resolve_right fun h => hn h.1.2
    have st : s < t := lt_of_le_of_ne t1 fun h => hn (h ▸ W₀)
    obtain ⟨q, rfl⟩ : ∃ q, t = q + 1 := ⟨t - 1, by omega⟩
    have Wq := (hm q (by omega) (Nat.lt_succ_self q)).1
    have out : ∀ {β p}, Led b b' l l' β p → offs β (plc r α c q p).1 ≤ 0 → ¬ offs β (plc r α c (q + 1) p).1 ≤ 0 →
        0 < offs β (plc r α c (q + 1) p).1 ∧ 0 < offs β (tgt r α c (q + 1) p).1 := fun {β p} hp h1 h2 => by
      obtain ⟨v, v1, v2, v3⟩ := SevenLastInside.first_outside (s := q) D (hp.b0 D) h1 (Nat.le_succ q) (not_le.1 h2)
      obtain rfl : v = q + 1 := by
        rcases Nat.lt_or_ge v (q + 1) with h | h
        · obtain rfl : v = q := by omega
          exact absurd v3.1 (not_lt.2 h1)
        · omega
      exact v3
    refine outside_over C Q K.O K.low K.hN L A tm gd ?_ (epochs_earlier t2 hE')
    by_cases h : offs b (plc r α c (q + 1) l).1 ≤ 0
    · exact .inr (out (.inr ⟨rfl, rfl⟩) Wq.2 fun h' => hn ⟨h, h'⟩)
    · exact .inl (out (.inl ⟨rfl, rfl⟩) Wq.1 h)
  have dn : ∀ f, Fol e f → (plc r α c t f).2 ≤ rowOf w.1.col R f := fun f hf => not_lt.1 fun h' => hX ⟨W, f, hf, h'⟩
  have fl : ∀ f, Fol e f → (tgt r α c t f).2 ≤ (plc r α c t f).2 := fun f hf => by
    rcases L.fall f hf with h | h | ⟨-, h, -⟩
    · exact h
    · exact absurd (dn f hf) (not_le.2 h.1.1)
    · linarith [dn f hf, rowOf_le w.1.col R f]
  refine ⟨t, t1, t2, ⟨⟨W, fun f hf => ⟨⟨dn f hf, (fl f hf).trans (dn f hf)⟩, (L.lo f hf).1.1, (L.lo f hf).2.1⟩, fl, fun β p hp => ?_⟩, L, B, fun β p hp h1 => not_lt.1 fun h2 => ?_⟩, hm⟩
  swap
  · obtain ⟨f, hf, hu⟩ := G.2 β p hp h1 h2
    exact absurd (dn f hf.1) (not_le.2 hu.1)
  obtain ⟨h1, h2⟩ := (A β p hp).high C W (hp.lead D t).1 dn
  have y := (L.y β p hp).1
  exact ⟨⟨h1, y.1.2⟩, h2, y.2.2⟩

/-- **After `Sent` with `l'` strictly inside, a run that is still open gets to `Down`**: in `2 n (2 N' + 29)` epochs, if `N + 2` more are left.  The first alternative of
`SevenLastPairLost.down_high` only, and no hypothesis on the stretch. -/
theorem to_down (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s)
    (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hN : 20 + 2 * (δ / α) ≤ N' * (δ / α))
    (hE : r.EpochsBetween (w.1.n * ((N' + (N' + 2) + 1) + (25 + 1)) + w.1.n * ((N' + (N' + 2) + 1) + (25 + 1))) s T') (hE' : r.EpochsBetween (N + 2) T' T)
    (hi : Nearest e b' i) :
    ∃ t, s ≤ t ∧ t ≤ T' ∧ Dead r α c e b b' l l' g k₀ k₁ i a R t ∧
      ∀ q, s ≤ q → q < t → Within r α c b b' l l' q ∧ ∃ f, Fol e f ∧ rowOf w.1.col R f < (plc r α c q f).2 := to_down_of (entry_of_sent I K M hZ h0) (fun r1 => few_of_sent I K M hZ h0 r1 hi.1 hi.2) (starts_of_sent I (entry_of_sent I K M hZ h0).cast hZ h0) K hN hE hE' hi

/-! ## The looks when all followers are on their rows or lower -/

section dead

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X v ρ : ℝ} {p k₀ k₁ i j f g l l' k u : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **All followers on their rows or lower, both leaders at most `1/3` below `R`**, places only; the follower `u` of the half of `b'` is exactly on its row, and `k` is a nearer one. -/
structure Flat (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b' : ℝ) (g u k : Fin n) (R : ℝ) : Prop where
  dn : ∀ f, Foll n (x f).1 → (x f).2 ≤ rowOf col R f
  hi : ∀ β p, Leads x β p → R - 1 / 3 ≤ (x p).2
  fu : Foll n (x u).1
  ou : Own b' (x u).1
  eu : (x u).2 = rowOf col R u
  fk : Foll n (x k).1
  ok : Own b' (x k).1
  lt : |(x k).1 - b'| < |(x u).1 - b'|

variable (S : Site x col e b b' l l' g k₀ k₁ a R) (P : Flat x col b' g u k R)

include S P

/-- A final phase that a leader sees has the level `R`. -/
theorem Flat.level {c : Fin n → Fin m} (hp : Leads x β p) (H : Reads x col c p X) : X = R := by
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have h := S.reads_eq H (ne P.fu) P.fu (S.not_g P.ou) S.ld'.1 P.ou (ne P.fk) P.fk (S.not_g P.ok) P.lt
  unfold gap at h
  have := P.eu
  unfold rowOf row at h this
  linarith

/-- **One look of a leader in a good view**: it stays; or it is on its base column and stays there; or it goes along a ray under `R`, not outwards, and all followers are exactly on their rows. -/
theorem Flat.lead (hc : Settle.Cells x e) (hW : ¬ ∃ H, WaitX x H) (hp : Leads x β p) (hG : Snd col x p) (hT : Turn col x p ρ z) :
    z = x p ∨ ((x p).1 = β ∧ z.1 = β) ∨ ((∀ f, Foll n (x f).1 → rowOf col R f ≤ (x f).2) ∧ ∃ f, Half e β f ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ x p = partWay (β, R) (sg e col β R f) s ∧ z = partWay (β, R) (sg e col β R f) s' ∧
        (s < s' → (x f).2 ≠ rowOf col R f) ∧ (0 < s ∨ 0 < s' → ∀ g, Half e β g → away e β g < away e β f → (x g).2 = rowOf col R g) ∧ (s' < s → (x f).2 = rowOf col R f)) := by
  have hn := S.tm.n5
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = SevenLastBadInside.Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold SevenLastBadInside.Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hcc : ∀ d f, f ≠ p → Foll n (x f).1 → (if f = p then d else col f) = col f := fun d f hf _ => ite_eq_right hf
  have nrow : ∀ {q β}, Leads x β q → ∀ c, (x q).2 ≠ row R (rk (palette col) c) ∨ c ∉ palette col := fun {q β} hq c => by
    by_cases h : c ∈ palette col
    · left; intro h1
      have h2 := P.hi β q hq
      have h3 : (1 : ℝ) ≤ rk (palette col) c := by exact_mod_cast rk_pos h
      rw [h1] at h2; unfold row at h2; linarith
    · exact .inr h
  -- the reading is a service under `R`, or the leader stays on its base column
  have key : ((x p).1 = β ∧ z.1 = β) ∨ ∃ d, InService n (palette col) (SevenSeenInside.seenBy col x p d) R := by
    obtain ⟨d, hd, -, X, hI | hF⟩ := hG
    · have h1 : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
      have h2 := h1
      rw [eS] at h2
      rcases S.svc (hcc d) (fun j => by split_ifs; exacts [hd, mem_palette col j]) h2 with h | ⟨h3, -, h4⟩
      · rw [add_zero] at h; subst h; exact .inr ⟨d, h1⟩
      · exfalso
        have h5 := P.hi β p hp
        have h6 := h4 β p hp
        have : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos S.mem
        linarith
    have hF : InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X := hF
    obtain rfl : X = R := by
      have h2 := hF
      rw [eS] at h2
      have := P.level S hp (SevenLastPairLost.reads_final (hcc d) h2)
      linarith
    by_cases home : ∀ β q, Leads x β q → (x q).1 = β
    · left
      refine ⟨home β p hp, (SevenHaltSix.final_look S.tm S.even hp home hT hW hd hF ⟨u, P.fu, ?_⟩).1⟩
      unfold gap; rw [P.eu, sub_self]
    push Not at home
    obtain ⟨β', q, hq, hne⟩ := home
    have pl : ∀ {β q}, Leads x β q → LeadPlace n (palette col) (SevenSeenInside.seenBy col x p d) β X (x q, if q = p then d else col q) := fun {β q} hq =>
      hF.2 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2
    have cp : ∀ q, (if q = p then d else col q) ∈ palette col := fun q => by split_ifs; exacts [hd, mem_palette col q]
    have np : ∀ {β q}, Leads x β q → ¬ Placed n (palette col) (SevenSeenInside.seenBy col x p d) β X (x q, if q = p then d else col q) := fun {β q} hq h =>
      (nrow hq _).elim (fun h1 => h1 h.2.2) fun h1 => h1 (cp q)
    have right : ∀ q ∈ SevenSeenInside.seenBy col x p d, Foll n q.1.1 → Right (palette col) X q := by
      rcases pl hq with h | h | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (np hq)
      · exact absurd (congrArg Prod.fst h) hne
      · exact absurd h hne
      · exact h
    have mem : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ SevenSeenInside.seenBy col x p d := fun hf => SevenSeenInside.mem_seenBy (ne hf)
    right
    refine ⟨d, ⟨_, mem S.fg, _, mem S.f0, S.fg, S.f0, ?_⟩, fun q hq hf => .inl (.inr (right q hq hf)), fun β₁ hb q₁ hq₁ hw => ?_⟩
    · show col g ≠ col k₀
      rw [S.one k₀ S.f0 S.n0]; exact S.cg
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
    have hj : Leads x β₁ j := ⟨hb, hw⟩
    rcases pl hj with h | h | ⟨-, -, -, q₂, hq₂, f₂, -, -, h⟩ | ⟨-, h | ⟨h, -⟩⟩
    · exact absurd h (np hj)
    · exact .inl h
    · have h1 : q₂.1.2 = row X (rk (palette col) q₂.2) := right q₂ hq₂ f₂
      unfold off at h
      rw [h1, sub_self, abs_zero] at h
      norm_num at h
    · exact h
    · exfalso
      rcases S.mem_two (cp j) with h1 | h1
      · exact h _ (mem S.f0) S.f0 ((S.one k₀ S.f0 S.n0).trans h1.symm)
      · exact h _ (mem S.fg) S.fg h1.symm
  rcases key with h | ⟨d, hI⟩
  · exact .inr (.inl h)
  obtain ⟨h1, h2⟩ := serve_of S.tm hp hI
  have lo : ∀ f, Foll n (x f).1 → rowOf col R f ≤ (x f).2 := fun f hf => by
    rcases (h1.foll f hf).2 with ⟨-, h3 | h3⟩ | ⟨h3, -⟩
    · rw [h3]; exact (rowOf_le col R f).trans (by linarith)
    · exact h3.ge
    · exact h3
  have ex : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col R f := fun f hf => le_antisymm (P.dn f hf) (lo f hf)
  have h3 := SevenLastHeld.order_look S.tm (⟨.inl ⟨h1, h2⟩, SevenSeenService.serve_notLow S.tm h1⟩ : Service.InOrder col x x R) hT rfl
  rcases h3.1 with ⟨S', -⟩ | F
  · right; right
    obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, h2, h3⟩ := S'.lead β p hp
    rw [Function.update_self] at e2
    have hH := half_of hn hc S.tm hf ho
    have es := sg_eq (col := col) (b := β) (R := R) hn hc hH.1
    exact ⟨lo, f, hH, s, s', s0, s1, s0', s1', by rw [e1, es]; rfl, by rw [e2, es]; rfl, h2, fun _ g hg _ => ex g ((fol_iff hn hc).1 hg.1).foll, h3⟩
  rcases F.lead β p hp with ⟨-, h4, -⟩ | ⟨-, h4⟩ | ⟨h4, h5, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0', ss, s1, e1, e2⟩ | ⟨-, h4, h5, -⟩⟩
  · exact absurd (congrArg Prod.snd h4) ((nrow hp (col p)).resolve_right (not_not.2 (mem_palette col p)))
  · rw [Function.update_self] at h4; exact .inl h4
  · rw [Function.update_self] at h5; exact .inr (.inl ⟨h4, h5⟩)
  · right; right
    rw [Function.update_self] at e2
    have hH := half_of hn hc S.tm hf ho
    have es := sg_eq (col := col) (b := β) (R := R) hn hc hH.1
    exact ⟨lo, f, hH, s, s', s0'.trans ss, s1, s0', ss.trans s1, by rw [e1, es]; rfl, by rw [e2, es]; rfl, fun h => absurd ss (not_le.2 h), fun _ g hg _ => ex g ((fol_iff hn hc).1 hg.1).foll,
      fun _ => ex f hf⟩
  · rw [Function.update_self] at h5; exact .inr (.inl ⟨h4, h5⟩)

/-- **One look of a follower**: it stays; or all leaders are on their base columns; or it is called under `R`, and the nearer followers of its half are on their rows. -/
theorem Flat.foll (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨ (∀ b l, Leads x b l → (x l).1 = b) ∨
    (∃ β p, Leads x β p ∧ Own β (x i).1 ∧ ∃ q, 1 ≤ q ∧ q ≤ (palette col).card ∧ x p = sig n (palette col).card β R (x i).1 q ∧
      (∀ f, Foll n (x f).1 → Own β (x f).1 → |(x f).1 - β| < |(x i).1 - β| → (x f).2 = rowOf col R f) ∧ row R q ≤ z.2 ∧ z.2 ≤ (x i).2) := by
  have hR := S.rk2.2
  rcases SevenLastBadInside.gate S.tm hW hH hi hT with h | ⟨c, hm, hc, X, hX⟩
  · exact .inl h
  rcases foll_look S.tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, e1, hr, h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl home)
  right; right
  obtain ⟨-, s1, s2, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) S.tm.n5 S.even hp.1 (S.tm.onCol hi) o hi q1 q2
  rw [← e1] at s1 s2
  have hy := P.hi β p hp
  rcases hX with hI | hF
  · rcases S.svc hc hm hI with eX | ⟨h4, -, h6⟩
    · obtain ⟨rfl, cl⟩ := S.called hc eX hI hi hp o q1 q2 e1 hr
      exact ⟨β, p, hp, o, q, q1, q2, e1, cl, h2, h3⟩
    · exfalso
      have h7 := h6 β p hp
      have : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos S.mem
      linarith
  have off := SevenMixed.sig_off (Ξ := Ξ) hp.1 (S.tm.onCol hi) o hi q1 q2
  rw [← e1] at off
  have right : ∀ q ∈ SevenLastBadInside.Shown x c (x i).2, Foll n q.1.1 → Right (palette col) X q := by
    rcases hF.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h off
    · exact absurd (congrArg Prod.fst h) off
    · exact absurd h off
    · exact h
  have rows : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = X + (x i).2 - rk (palette col) (col f) - 1 / 2 := fun f fi hf => by
    have h5 : (x f).2 - (x i).2 = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := right _ (SevenLastBadInside.Shown.mem f) hf
    rw [hc f fi hf] at h5
    linarith
  obtain ⟨f, f', -, fi, -, ⟨hf, of⟩, -⟩ := S.others hp.1 i
  have eX : Ξ = X + (x i).2 := by
    have r3 := SevenLastBadInside.rank_ge col f
    have h5 := rows f fi hf
    rcases hr f hf of fi with h | h
    · -- `Ξ` would be the height of the followers of the half
      exfalso
      have h6 := P.dn f hf
      have := rowOf_le col R f
      linarith
    · rw [h5] at h; unfold rowOf row at h; linarith
  have eR : Ξ = R := by
    obtain ⟨f₁, f₁', ne₁, n1, n1', ⟨h1f, o1f⟩, ⟨h1f', o1f'⟩⟩ := S.others S.ld'.1 i
    have a1 := rows f₁ n1 h1f
    have a2 := P.dn f₁ h1f
    have a3 := (S.lo f₁ h1f).1
    rw [S.row_a h1f (S.not_g o1f)] at a2
    rw [S.one f₁ h1f (S.not_g o1f)] at a1
    refine le_antisymm (by linarith) ?_
    rcases hR with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · by_cases ig : i = g
      · have b1 := rows u (fun h => S.not_g P.ou (h.trans ig)) P.fu
        have b2 := P.eu
        rw [S.one u P.fu (S.not_g P.ou)] at b1
        rw [S.row_a P.fu (S.not_g P.ou)] at b2
        linarith
      · have b1 := rows g (Ne.symm ig) S.fg
        have b2 := (S.lo g S.fg).1
        rw [r2] at b1
        linarith
    · rw [r1] at a1; linarith
  subst eR
  exact ⟨β, p, hp, o, q, q1, q2, e1, fun f hf of lt => by
    rw [rows f (fun h => by rw [h] at lt; exact lt_irrefl _ lt) hf, ← eX]; unfold rowOf row; ring, h2, h3⟩

end dead

/-! ## The dead phase goes on until a leader goes outside, a last step or a halt -/

section dead_run

variable {D₁ : ℕ}

/-- The dead phase depends on places and targets only. -/
theorem Dead.same (P : Dead r α c e b b' l l' g k₀ k₁ i a R t) (h1 : plc r α c t' = plc r α c t) (h2 : tgt r α c t' = tgt r α c t) : Dead r α c e b b' l l' g k₀ k₁ i a R t' := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5⟩, c1, d1⟩ := P
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Within at a1 ⊢; rw [h1]; exact a1
  · rw [h1, h2]; exact a2
  · rw [h1, h2]; exact a3
  · rw [h1, h2]; exact a4
  · rw [h1, h2]; exact b1
  · unfold SevenLastBadInside.TopNear at b2 ⊢; rw [h1, h2]; exact b2
  · unfold SevenLastBadInside.Aims SevenLastBadInside.Rays at b3 ⊢; rw [h1, h2]; exact b3
  · rw [h1, h2]; exact b4
  · unfold SevenLastPairLost.Rests at b5 ⊢; rw [h1, h2]; exact b5
  · unfold Few Gone Free Sinks Drop Past Vert Ray Lev Low Below Kept Up Off at c1 ⊢; rw [h1, h2]; exact c1
  · rw [h1, h2]; exact d1

variable (P : Dead r α c e b b' l l' g k₀ k₁ i a R t) (C : Cast r α c e b b' l l' g a) (Q : Twin e b g k₀ k₁) (hi : Nearest e b' i)

include P C hi in
/-- **The anchor**: a follower of the half of `b'` that is not the nearest one is exactly on its row, place and target. -/
theorem Dead.anchor : ∃ u k, (Half e b' u ∧ Half e b' k ∧ away e b' k < away e b' u) ∧ (plc r α c t u).2 = rowOf w.1.col R u ∧ (tgt r α c t u).2 = rowOf w.1.col R u := by
  have D := C.D
  have tm := team_in D P.dn.win.1 P.dn.win.2
  have hb' := (D.lead' 0).1
  have fin : ∀ j, (∀ k, Half e b' k → k ≠ i → k ≠ j → Kept r α c R k t) → ∃ u k, (Half e b' u ∧ Half e b' k ∧ away e b' k < away e b' u) ∧ (plc r α c t u).2 = rowOf w.1.col R u ∧ (tgt r α c t u).2 = rowOf w.1.col R u := fun j h => by
    obtain ⟨u, hu, ui, uj⟩ := third C tm hb' i j
    have h1 := h u hu ui uj
    have h2 := (P.dn.foll u hu.1).1
    exact ⟨u, i, ⟨hu, hi.1, hi.2 u hu ui⟩, le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩
  obtain ⟨κ2, hr⟩ := SevenLastBadInside.ranks C.cg C.two C.mem
  rcases hr with ⟨r1, -⟩ | ⟨r1, -⟩
  · rcases P.few r1 with ⟨-, j, hj⟩ | ⟨hU, -⟩ | h | ⟨-, -, j, hj⟩
    · exact fin j hj
    · obtain ⟨u, hu, ui, -⟩ := third C tm hb' i i
      exact absurd (P.dn.foll u hu.1).1.1 (not_le.2 (hU u hu ui).1)
    · exact fin i fun k hk ki _ => h.2.1 k hk ki
    · exact fin j fun k hk ki kj => (hj k hk ki kj).1
  · refine fin i fun k hk _ _ => ?_
    have kg : k ≠ g := fun h => D.ne (own_unique hb' (D.lead 0).1 (SevenRowGroups.on_col k) hk.2 (h ▸ C.hg.2)).symm
    have h1 : rowOf w.1.col R k = R - 5 / 2 := by unfold rowOf row; rw [C.one k hk.1 kg, r1]; push_cast; ring
    exact ⟨h1 ▸ (P.dn.foll k hk.1).2.1, h1 ▸ (P.dn.foll k hk.1).2.2⟩

include P C hi in
theorem Dead.flat : ∃ u k, Flat (plc r α c t) w.1.col b' g u k R := by
  have D := C.D
  obtain ⟨u, k, ⟨hu, hk, lt⟩, eu, -⟩ := P.anchor C hi
  obtain ⟨u1, u2, u3⟩ := of_half D.n5 (D.cells t) hu
  obtain ⟨v1, v2, v3⟩ := of_half D.n5 (D.cells t) hk
  exact ⟨u, k, fun f hf => (P.dn.foll f ((fol_iff D.n5 (D.cells t)).2 (inner_of (team_in D P.dn.win.1 P.dn.win.2) hf))).1.1, fun β p hp => (P.dn.high β p (D.third hp)).1.1, u1.foll, u2, eu, v1.foll, v2, by rw [u3, v3]; exact lt⟩

include P C Q in
theorem Dead.site : Site (plc r α c t) w.1.col e b b' l l' g k₀ k₁ a R := P.late.site C P.dn.win Q (P.dn.foll g C.hg.1).1.1

include P C Q hi in
/-- **The looks of the dead phase** without a last step, if no leader stays in a good view. -/
theorem Dead.facts (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (hL : ¬ SevenLooseInner.LastStep r α c t) (st : ∀ p, GoodAt r α c p t → tgt r α c (t + 1) p ≠ plc r α c t p) :
    SevenLastPairLost.Facts r α c e b b' l l' g R t := by
  have D := C.D
  have W := P.dn.win
  have S := P.site C Q
  have L := P.late
  obtain ⟨u, k, F⟩ := P.flat C hi
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (SevenLastBadInside.ranks C.cg C.two C.mem).1
  refine ⟨fun i hi hl => ?_, fun β p hp hG => ?_, fun β p hp hB => ?_⟩
  · have ii := foll_of C hi t
    rcases F.foll S (O.no_wait tT) (no_home_in D W.1 W.2) ii.foll (D.look hl).2.2 with h | h | ⟨β, p, hp, o, q, q1, q2, e1, h1, h2, h3⟩
    · exact .inl (by rw [h])
    · by_cases hz : tgt r α c (t + 1) i = plc r α c t i
      · exact .inl (by rw [hz])
      · exact absurd (.inl ⟨i, ⟨ii, hl, hz⟩, h⟩) hL
    · have hh := half_of D.n5 (D.cells t) S.tm ii.foll o
      refine .inr (.inl ⟨β, p, D.third hp, hh, q, q1, q2, by rw [← at_col D.n5 (D.cells t) hi]; exact e1, fun f hf lt => ?_, h2, h3⟩)
      obtain ⟨j1, j2, j3⟩ := of_half D.n5 (D.cells t) hf
      refine h1 f j1.foll j2 ?_
      rw [j3, (of_half D.n5 (D.cells t) hh).2.2]; exact lt
  · rcases F.lead S (D.cells t) (O.no_wait tT) (hp.lead D t) hG.2 (D.look hG.1).2.2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h (st p hG)
    · exact absurd (.inr ⟨β, p, hp.lead D t, h1, hG.1, hG.2, st p hG, h2⟩) hL
    · exact ⟨fun f hf => h1 f (foll_of C hf t).foll, h2⟩
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastBadInside.low_bad O.symm hκ (fun f hf => (L.lo f hf).1) W.2 W.1 tT hB (L.y _ _ (.inl ⟨rfl, rfl⟩)).1.1.1
    · exact SevenLastBadInside.low_bad O hκ (fun f hf => (L.lo f hf).1) W.1 W.2 tT hB (L.y _ _ (.inr ⟨rfl, rfl⟩)).1.1.1

include P C Q hi in
/-- **One event of the dead phase.** -/
theorem Dead.next (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (hL : ¬ SevenLooseInner.LastStep r α c t) (W' : Within r α c b b' l l' (t + 1)) :
    Dead r α c e b b' l l' g k₀ k₁ i a R (t + 1) := by
  have D := C.D
  have W := P.dn.win
  by_cases st : ∃ p, GoodAt r α c p t ∧ tgt r α c (t + 1) p = plc r α c t p
  · obtain ⟨p, hG, hz⟩ := st
    have hl := D.look hG.1
    refine P.same hl.2.1 (funext fun j => ?_)
    rcases D.one t j with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
    · exact h
    · obtain rfl := SevenNoSink.looks_same hG.1 h
      rw [hz, hl.1]
  push Not at st
  have F := P.facts C Q hi O tT hL st
  have L := P.late
  have L' := SevenLastPairLost.late_next L F C W Q
  have lw : Low r α c e R t := ⟨g, C.hg.1, (P.dn.foll g C.hg.1).1.1⟩
  have dn' : ∀ f, Fol e f → (plc r α c (t + 1) f).2 ≤ rowOf w.1.col R f ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col R f := fun f hf => down_step L F C hf (P.dn.foll f hf).1.1
  refine ⟨⟨W', fun f hf => ⟨dn' f hf, (L'.lo f hf).1.1, (L'.lo f hf).2.1⟩, fun f hf => (L'.fall f hf).elim id fun h => h.elim (fun h => absurd (dn' f hf).1 (not_le.2 h.1.1)) fun h => by linarith [h.2.1, (dn' f hf).1, rowOf_le w.1.col R f], fun β p hp => ?_⟩, L',
    fun r1 => (P.few r1).next L F C O W tT (.inr ⟨rfl, rfl⟩) (half_ranks C r1) hi.1 hi.2 (fun _ _ => .inl lw) (.inr (.inl lw)) L', fun β p hp h1 => ?_⟩
  · have h := P.dn.high β p hp
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd]
      exact ⟨⟨mix_ge b0 b1 h.1.1 h.2.1, mix_le b0 b1 h.1.2 h.2.2⟩, h.2⟩
    rw [e1]
    refine ⟨h.1, ?_⟩
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨-, f, hf, v, v', -, -, v0', v1', -, p2, -⟩ := F.good β p hp ⟨hl, hS⟩
      exact (sg_ray C hp hf v0' v1' p2).1
    · rcases way_low L C O W tT hp ⟨hl, hS⟩ with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
      · linarith [h.1.1]
      · rw [h1]; exact h.1
      · have := h1 g C.hg.1
        have := (P.dn.foll g C.hg.1).1.1
        have := rowOf_le w.1.col R g
        linarith [h.1.1]
  · have hb0 := hp.b0 D
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2]
      rw [e1, SevenOver.part_fst, SevenReturns.offs_mix hb0] at h1
      by_contra h2
      rw [not_le] at h2
      exact absurd h1 (not_le.2 (mix_lt b0 b1 (not_le.1 fun h => absurd (P.in0 β p hp h) (not_le.2 h2)) h2))
    rw [e1] at h1
    by_cases hS : Snd w.1.col (plc r α c t) p
    · obtain ⟨rl, f, hf, v, v', v0, v1, v0', v1', p1, p2, m, -, -⟩ := F.good β p hp ⟨hl, hS⟩
      have e0 := (sg_ray C hp hf v0 v1 p1).2.2.1 h1
      have : v' = 0 := le_antisymm (e0 ▸ not_lt.1 fun h => m h (le_antisymm (P.dn.foll f hf.1).1.1 (rl f hf.1))) v0'
      rw [(sg_ray C hp hf v0' v1' p2).2.2.2 this, SevenRowGroups.offs_base hb0]
    · exact h1.trans (F.bad β p hp ⟨hl, hS⟩).2.1

end dead_run

/-! ## The dead phase ends in a last step, in bounded epochs -/

section dead_ends

variable (P : Dead r α c e b b' l l' g k₀ k₁ i a R t) (C : Cast r α c e b b' l l' g a) (Q : Twin e b g k₀ k₁) (hi : Nearest e b' i)

include P C in
theorem Dead.loose : SevenLooseReturn.Loose r α c b b' l l' t := by
  have D := C.D
  have iff : ∀ f, Fol e f ↔ Inner w.1.n (plc r α c t f).1 := fun f => fol_iff D.n5 (D.cells t)
  have st : ∀ β p, Led b b' l l' β p → offs β (plc r α c t p).1 ≤ 0 → SevenLooseReturn.Stray r α c β p t := fun β p hp h => by
    have h1 := (P.dn.foll g C.hg.1).1.1
    have h2 := rowOf_le w.1.col R g
    have h3 := P.dn.high β p hp
    exact .inl ⟨h, fun _ => ⟨g, (iff g).1 C.hg.1, by linarith [h3.1.1], by linarith [h3.2.1]⟩⟩
  exact ⟨fun f hf => P.dn.fall f ((iff f).2 hf), st b l (.inl ⟨rfl, rfl⟩) P.dn.win.1, st b' l' (.inr ⟨rfl, rfl⟩) P.dn.win.2⟩

/-- The number of epochs after which `outEpochs` or a halt has ended the start. -/
def tailEpochs (J N S : ℕ) : ℕ := SevenLooseReturn.outEpochs N + SevenHaltSix.haltEpochs J N S

include C Q hi in
/-- **The dead phase lasts as long as there is no last step.** -/
theorem Dead.till (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (P : Dead r α c e b b' l l' g k₀ k₁ i a R s) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) T' T) (ht : s ≤ t) (tT : t ≤ T')
    (hL : ∀ v, s ≤ v → v < t → ¬ SevenLooseInner.LastStep r α c v) : Dead r α c e b b' l l' g k₀ k₁ i a R t := by
  have TT := epochs_le hE
  induction t, ht using Nat.le_induction with
  | base => exact P
  | succ t ht ih =>
    have P' := ih (by omega) fun v h1 h2 => hL v h1 (by omega)
    refine P'.next C Q hi O (by omega) (hL t ht (Nat.lt_succ_self t)) ?_
    by_contra hW
    have LL : SevenLooseReturn.Loose r α c b b' l l' (t + 1) := by
      obtain ⟨hB0, hR⟩ := O.rels hH
      obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
      have := epochs_le E₁
      exact SevenLooseReturn.loose_on O hB0 hR (by linarith) (epochs_earlier (s' := t + 1) (by omega) E₂) (P'.loose C) (fun v h1 h2 h => hL v (by omega) (by omega) (SevenLooseInner.LastRise.last h)) (t + 1) (Nat.le_succ t) le_rfl
    have h0 : 0 < offs b (plc r α c (t + 1) l).1 ∨ 0 < offs b' (plc r α c (t + 1) l').1 := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      exact hW h
    obtain ⟨u, hu, h⟩ := SevenLooseReturn.over_of_place_out C.D O.frame hH hN LL h0 (epochs_earlier tT hE)
    exact O.opn u hu h

include C in
/-- The target of a follower is on its column. -/
theorem tgt_col (hf : Fol e f) (t t' : ℕ) : (tgt r α c t f).1 = (plc r α c t' f).1 := by
  have D := C.D
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  rw [at_col D.n5 hc hf, at_col D.n5 (D.cells t') hf]

include P C Q hi in
/-- A follower that gets a new target in the dead phase, without a last step, gets one strictly below its row. -/
theorem Dead.under (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (hL : ¬ SevenLooseInner.LastStep r α c t) (hf : SevenLooseCut.Called r α c t f) :
    (tgt r α c (t + 1) f).2 < rowOf w.1.col R f := by
  have D := C.D
  have W := P.dn.win
  obtain ⟨ii, hl, hz⟩ := hf
  have f0 := (fol_iff D.n5 (D.cells t)).2 ii
  obtain ⟨u, k, F⟩ := P.flat C hi
  rcases F.foll (P.site C Q) (O.no_wait tT) (no_home_in D W.1 W.2) ii.foll (D.look hl).2.2 with h | h | ⟨β, p, hp, o, q, q1, q2, e1, h1, h2, h3⟩
  · exact absurd h hz
  · exact absurd (.inl ⟨f, ⟨ii, hl, hz⟩, h⟩) hL
  · exact (lt_of_le_of_ne h3 fun h => hz (Prod.ext (tgt_col C f0 (t + 1) t) h)).trans_le (P.dn.foll f f0).1.1

include C Q hi in
/-- **Within `blockIn + outEpochs` epochs of the dead phase there is a last step.** -/
theorem Dead.last (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α)) (P : Dead r α c e b b' l l' g k₀ k₁ i a R s)
    (hE : r.EpochsBetween (SevenLooseInner.blockIn w.1.n (palette w.1.col).card (δ / α) H N) s T₁) (hE₁ : r.EpochsBetween (SevenLooseReturn.outEpochs N) T₁ T')
    (hE₂ : r.EpochsBetween (tailEpochs J N (SevenStartEnds.size δ w.1)) T' T) :
    ∃ t, s ≤ t ∧ t < T' ∧ Dead r α c e b b' l l' g k₀ k₁ i a R t ∧ SevenLooseInner.LastStep r α c t := by
  have D := C.D
  have t1 := epochs_le hE
  have t2 := epochs_le hE₁
  have t3 := epochs_le hE₂
  obtain ⟨T₂, F₁, F₂⟩ := epochs_add _ hE₂
  have t4 := epochs_le F₂
  have t5 := epochs_le F₁
  have F₁ : r.EpochsBetween (SevenLooseReturn.outEpochs N) T' T := epochs_later F₁ t4
  by_cases hx : ∃ t, s ≤ t ∧ t < T' ∧ SevenLooseInner.LastStep r α c t
  · have hm := fun v => Nat.find_min hx (m := v)
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hx
    generalize Nat.find hx = t at *
    exact ⟨t, h1, h2, Dead.till C Q hi O hH hN P F₁ h1 h2.le fun v v1 v2 h => hm v v2 ⟨v1, by omega, h⟩, h3⟩
  exfalso
  push Not at hx
  have key : ∀ t, s ≤ t → t ≤ T' → Dead r α c e b b' l l' g k₀ k₁ i a R t := fun t h1 h2 => Dead.till C Q hi O hH hN P F₁ h1 h2 fun v v1 v2 => hx v v1 (by omega)
  have aim : ∀ t, s ≤ t → t ≤ T₁ → offs b (tgt r α c t l).1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0 := fun t h1 h2 => by
    by_contra h
    have h0 : 0 < offs b (tgt r α c t l).1 ∨ 0 < offs b' (tgt r α c t l').1 := by
      by_contra h'
      rw [not_or, not_lt, not_lt] at h'
      exact h h'
    rcases SevenLooseReturn.over_of_target_out D O.frame hH hN ((key t h1 (by omega)).loose C) le_rfl h0 (epochs_earlier h2 hE₁) with ⟨u, hu, h⟩ | ⟨u, u1, u2, h⟩
    · exact O.opn u (by omega) h
    · exact hx u (by omega) u2 (SevenLooseInner.LastRise.last h)
  have serving : SevenLooseInner.Serving r α c b b' l l' s T₁ := fun t h1 h2 => by
    have W := (key t h1 (by omega)).dn.win
    rcases Nat.lt_or_ge t T' with h3 | h3
    · refine ⟨⟨⟨W.1, (aim t h1 h2).1⟩, W.2, (aim t h1 h2).2⟩, hx t h1 h3, fun hh => ?_⟩
      obtain ⟨u, hu, h⟩ := SevenHaltSix.over_after_halt D (by have := C.n8; omega) O.frame hH hN hJ hh (epochs_earlier (by omega) F₂)
      exact O.opn u hu h
    · -- `T₁ = T'` is not possible, as there are epochs between them
      exfalso
      have : T₁ < T' := by
        have hE₁ : r.EpochsBetween ((N + 2 + 1) + (N + 2) + 1) T₁ T' := hE₁
        obtain ⟨u, ⟨-, h3⟩, h⟩ := hE₁
        have := epochs_le h
        obtain ⟨x, y, x1, x2, x3, -⟩ := h3 l
        omega
      omega
  -- a follower that got a new target is strictly below its row
  have sunk : ∀ f, Fol e f → ∀ t, s ≤ t → t < T₁ → SevenLooseCut.Called r α c t f → ∀ v, t + 1 ≤ v → v ≤ T₁ → (tgt r α c v f).2 < rowOf w.1.col R f := fun f hf t h1 h2 hc v hv => by
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => (key t h1 (by omega)).under C Q hi O (by omega) (hx t h1 (by omega)) hc
    | succ v hv ih =>
      intro h3
      have h4 := ih (by omega)
      rcases D.one v f with ⟨-, -, -, -, h⟩ | ⟨-, h5, h6, -⟩
      · rw [h]; exact h4
      · have h7 := (key (v + 1) (by omega) (by omega)).dn.fall f hf
        rw [h6, ← h5] at h7
        exact h7.trans_lt h4
  have iff : ∀ f, Fol e f ↔ Inner w.1.n (plc r α c s f).1 := fun f => fol_iff D.n5 (D.cells s)
  have no : ∀ β, (∃ f, Half e β f ∧ (tgt r α c T₁ f).2 = rowOf w.1.col R f) → ¬ ∀ g, Inner w.1.n (plc r α c s g).1 → Own β (plc r α c s g).1 → ∃ t, s ≤ t ∧ t < T₁ ∧ SevenLooseCut.Called r α c t g :=
    fun β ⟨f, hf, h1⟩ h => by
      obtain ⟨i1, o1, -⟩ := of_half D.n5 (D.cells s) hf
      obtain ⟨t, h2, h3, h4⟩ := h f i1 o1
      exact (sunk f hf.1 t h2 h3 h4 T₁ (by omega) le_rfl).ne h1
  have P₁ := key T₁ t1 t2
  obtain ⟨β, rfl | rfl, h⟩ := SevenLooseInner.all_called (⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ : Opn r α c e b b' l l' T₁) (by have := C.n8; omega) hH hN serving hE
  · refine no _ ?_ h
    have low : ∀ f, Half e β f → rk (palette w.1.col) (w.1.col f) = 2 → (tgt r α c T₁ f).2 = rowOf w.1.col R f := fun f hf r2 => by
      have h1 : rowOf w.1.col R f = R - 5 / 2 := by unfold rowOf row; rw [r2]; push_cast; ring
      have h2 := P₁.dn.foll f hf.1
      exact le_antisymm h2.1.2 (h1 ▸ h2.2.2)
    rcases (SevenLastBadInside.ranks C.cg C.two C.mem).2 with ⟨-, r2⟩ | ⟨r2, -⟩
    · exact ⟨g, C.hg, low g C.hg r2⟩
    · exact ⟨k₀, Q.h0, low k₀ Q.h0 (by rw [C.one k₀ Q.h0.1 Q.n0]; exact r2)⟩
  · refine no _ ?_ h
    obtain ⟨u, k, hu, -, h1⟩ := P₁.anchor C hi
    exact ⟨u, hu.1, h1⟩

end dead_ends

/-! ## The looks when both leaders are on their base columns -/

section seat

open SevenHaltSix (Fit Rim)
open SevenLastFalls (Views)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col d : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X ρ : ℝ} {p k₀ k₁ i f g k u : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The places after the last step**: `u`, not the nearest of the half of `b'`, is exactly on its row, and `k₀` is not above its own (for the lower rank: on it). -/
structure Seat (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (g k₀ k₁ u k : Fin n) (a : Fin m) (R : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  hb : Base n b
  hb' : Base n b'
  ne : b ≠ b'
  cg : col g ≠ a
  fg : Foll n (x g).1
  og : Own b (x g).1
  one : ∀ f, Foll n (x f).1 → f ≠ g → col f = a
  two : ∀ j, col j = a ∨ col j = col g
  mem : a ∈ palette col
  f0 : Foll n (x k₀).1
  o0 : Own b (x k₀).1
  n0 : k₀ ≠ g
  f1 : Foll n (x k₁).1
  o1 : Own b (x k₁).1
  n1 : k₁ ≠ g
  lt1 : |(x k₁).1 - b| < |(x k₀).1 - b|
  fu : Foll n (x u).1
  ou : Own b' (x u).1
  fk : Foll n (x k).1
  ok : Own b' (x k).1
  ltk : |(x k).1 - b'| < |(x u).1 - b'|
  eu : gap col x R u = 0
  low : gap col x R k₀ ≤ 0
  ex : rk (palette col) a = 2 → gap col x R k₀ = 0

theorem gap_level (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (R X : ℝ) (f : Fin n) : gap col x X f = gap col x R f + (R - X) := by unfold gap rowOf row; ring

variable (S : Seat x col e b b' g k₀ k₁ u k a R)

include S

theorem Seat.not_g (hf : Foll n (x f).1) (ho : Own b' (x f).1) : f ≠ g := fun h => S.ne (own_unique S.hb S.hb' (S.tm.onCol hf) (h ▸ S.og) ho)
theorem Seat.cu : col u = a := S.one u S.fu (S.not_g S.fu S.ou)
theorem Seat.ck : col k = a := S.one k S.fk (S.not_g S.fk S.ok)
theorem Seat.c0 : col k₀ = a := S.one k₀ S.f0 S.n0
theorem Seat.c1 : col k₁ = a := S.one k₁ S.f1 S.n1
theorem Seat.ku : k ≠ u := fun h => lt_irrefl _ (h ▸ S.ltk)
theorem Seat.k01 : k₁ ≠ k₀ := fun h => lt_irrefl _ (h ▸ S.lt1)
theorem Seat.halves (hf : Foll n (x f).1) (_ : Foll n (x i).1) (ho : Own b (x f).1) (hi' : Own b' (x i).1) : f ≠ i := fun h => S.ne (own_unique S.hb S.hb' (S.tm.onCol hf) ho (h ▸ hi'))

/-- The base of a leader is `b` or `b'`. -/
theorem Seat.base (h : Base n β) : β = b ∨ β = b' := by
  have h1 := (base_even S.even).1 h
  have h2 := (base_even S.even).1 S.hb
  have h3 := (base_even S.even).1 S.hb'
  have := S.ne
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
    | exact .inl (h1.trans h2.symm)
    | exact .inr (h1.trans h3.symm)
    | exact absurd (h2.trans h3.symm) this

/-- **`u` calls nobody.** -/
theorem Seat.free (hp : Leads x β p) : ¬ Caller col x β p u := fun h => by
  have cp : col p = a := h.2.1.symm.trans S.cu
  rcases S.base hp.1 with rfl | rfl
  · exact absurd (h.2.2 k₀ S.f0 (S.c0.trans cp.symm)) (not_le.2 (own_closer S.hb (S.tm.onCol S.f0) S.o0 fun ho => S.halves S.fu S.fu ho S.ou rfl))
  · exact absurd (h.2.2 k S.fk (S.ck.trans cp.symm)) (not_le.2 S.ltk)

/-- **The level of a reading** of every robot but `u` is `R`. -/
theorem Seat.level (H : SevenLastPairLost.Reads x col d i X) (iu : i ≠ u) : X = R := by
  have far0 : |(x k₀).1 - b| < |(x u).1 - b| := own_closer S.hb (S.tm.onCol S.f0) S.o0 fun ho => S.halves S.fu S.fu ho S.ou rfl
  have faru : |(x u).1 - b'| < |(x k₀).1 - b'| := own_closer S.hb' (S.tm.onCol S.fu) S.ou fun ho => S.halves S.f0 S.f0 S.o0 ho rfl
  by_contra hX
  have gu : gap col x X u = R - X := by rw [gap_level x col R X, S.eu, zero_add]
  obtain ⟨β, p, hp, -, ht, cl⟩ := (H u iu.symm S.fu).2 (by rw [gu]; exact fun h => hX (by linarith))
  rw [gu] at ht
  rcases S.base hp.1 with rfl | rfl
  · -- the base of the other half
    by_cases i1 : k₁ = i
    · exact absurd (cl k₀ (i1 ▸ S.k01.symm) S.f0 (S.c0.trans S.cu.symm)) (not_le.2 far0)
    · exact absurd (cl k₁ i1 S.f1 (S.c1.trans S.cu.symm)) (not_le.2 (S.lt1.trans far0))
  · by_cases ik : k = i
    · have neg : R - X < 0 := by
        rcases ht with h | h
        · exact h.1
        · exact absurd S.ou h.2
      have g0 : gap col x X k₀ < 0 := by rw [gap_level x col R X]; linarith [S.low]
      have i0 : k₀ ≠ i := ik ▸ S.halves S.f0 S.fk S.o0 S.ok
      have i1 : k₁ ≠ i := ik ▸ S.halves S.f1 S.fk S.o1 S.ok
      obtain ⟨β', q, hq, -, ht', cl'⟩ := (H k₀ i0 S.f0).2 g0.ne
      rcases ht' with ⟨-, h⟩ | ⟨h, -⟩
      · obtain rfl := own_unique hq.1 S.hb (S.tm.onCol S.f0) h S.o0
        exact absurd (cl' k₁ i1 S.f1 (S.c1.trans S.c0.symm)) (not_le.2 S.lt1)
      · exact absurd h (not_lt.2 g0.le)
    · exact absurd (cl k ik S.fk (S.ck.trans S.cu.symm)) (not_le.2 S.ltk)

theorem Seat.ranks : (palette col).card = 2 ∧ ((rk (palette col) a = 1 ∧ rk (palette col) (col g) = 2) ∨ (rk (palette col) a = 2 ∧ rk (palette col) (col g) = 1)) :=
  SevenLastBadInside.ranks S.cg S.two S.mem

omit S in
theorem reads_of_views (V : Views col x i a X) : SevenLastPairLost.Reads x col col i X := fun f fi hf => by
  obtain ⟨h1, h2⟩ := V.others f fi hf
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨β, p, hp, hc, ht, cl, -⟩ := h2 h0
  exact ⟨β, p, hp, hc, ht, cl⟩

/-- A colour of the palette is `a` or the colour of `g`. -/
theorem Seat.colour {c : Fin m} (hc : c ∈ palette col) : c = a ∨ c = col g := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  exact S.two j

/-- **One look of a follower**: it stays; or its height above its row is allowed before and after; or it is of rank `1` and about `1` too low, before and after. -/
theorem Seat.foll (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (up : gap col x R i ≤ 1 / 4) :
    z = x i ∨ (Fit col x i (gap col x R i) ∧ Fit col x i (z.2 - rowOf col R i) ∧ (i = u → z.2 = (x i).2)) ∨
      ((rk (palette col) (col i) = 1 ∧ i ≠ u) ∧ (-(5 / 4) ≤ gap col x R i ∧ gap col x R i ≤ -(3 / 4)) ∧ -(5 / 4) ≤ z.2 - rowOf col R i ∧ z.2 - rowOf col R i ≤ -(3 / 4)) := by
  rcases SevenLastFalls.look_read S.tm S.even hi hT home with h | ⟨c, X, V, γ, s, b0, b1, hz, hs, cs⟩
  · exact .inl h
  obtain ⟨-, hr⟩ := S.ranks
  obtain ⟨own1, own2⟩ := V.own
  obtain ⟨o1, o2⟩ := abs_le.1 own1
  by_cases iu : i = u
  · subst iu
    have eu : (x i).2 = row R (rk (palette col) a) := by have := S.eu; unfold gap rowOf at this; rw [S.cu] at this; linarith
    have no : ∀ {β p}, Leads x β p → ¬ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := fun {β p} hp h => by
      rcases S.base hp.1 with rfl | rfl
      · exact absurd (h k₀ (S.halves S.f0 S.fu S.o0 S.ou) S.f0 S.c0) (not_le.2 (own_closer S.hb (S.tm.onCol S.f0) S.o0 fun ho => S.halves S.fu S.fu ho S.ou rfl))
      · exact absurd (h k S.ku S.fk S.ck) (not_le.2 S.ltk)
    rcases S.colour V.mem with rfl | rfl
    · right; left
      have e1 : (x i).2 - row X (rk (palette col) c) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, -, -, cl⟩ := own2 h
        exact no hp cl
      have e2 : s = 0 := by
        by_contra h
        obtain ⟨β, p, hp, -, cl⟩ := cs h
        exact no hp cl
      have e3 : z.2 = (x i).2 := by rw [hz, e2]; linear_combination (-γ) * e1
      have e4 : z.2 - rowOf col R i = 0 := by rw [e3]; exact S.eu
      exact ⟨by rw [S.eu]; exact .zero, by rw [e4]; exact .zero, fun _ => e3⟩
    · exfalso
      have h0 := (V.others k₀ (S.halves S.f0 S.fu S.o0 S.ou) S.f0).1
      obtain ⟨h1, h2⟩ := abs_le.1 h0
      rw [gap_level x col R X] at h1 h2
      have := S.low
      rw [eu] at o1 o2
      unfold row at o1 o2
      rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at o1 o2 <;> push_cast at o1 o2
      · linarith
      · rw [S.ex r1] at h2; linarith
  obtain rfl := S.level (reads_of_views V) iu
  by_cases hc : c = col i
  · subst hc
    right; left
    have F : Fit col x i (gap col x X i) := ⟨own1, fun h => by
      obtain ⟨β, p, hp, c1, ht, cl⟩ := own2 h
      refine ⟨β, p, hp, ⟨hi, c1.symm, fun f' hf' c2 => ?_⟩, ht⟩
      by_cases fi : f' = i
      · rw [fi]
      · exact cl f' fi hf' (c2.trans c1)⟩
    exact ⟨F, SevenHaltSix.fit_look S.tm S.even hi hT home F ⟨u, Ne.symm iu, S.fu, S.eu, fun β p hp => S.free hp⟩, fun h => absurd h iu⟩
  · have key : rk (palette col) (col i) = 1 ∧ rk (palette col) c = 2 ∨ rk (palette col) (col i) = 2 ∧ rk (palette col) c = 1 := by
      rcases S.two i with h1 | h1 <;> rcases S.colour V.mem with h2 | h2
      · exact absurd (h2.trans h1.symm) hc
      · rw [h1, h2]; exact hr
      · rw [h1, h2]; exact hr.symm.imp And.symm And.symm
      · exact absurd (h2.trans h1.symm) hc
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    unfold gap rowOf at up ⊢
    rcases key with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · right; right
      rw [r1]; rw [r2] at o1 o2 hz
      unfold row at *
      push_cast at *
      have m1 := mix_ge (q := X - 2 - 1 / 2 - 1 / 4) b0 b1 (show _ ≤ (x i).2 by linarith) (show _ ≤ X - (2 : ℝ) - 1 / 2 + s by linarith)
      have m2 := mix_le (q := X - 2 - 1 / 2 + 1 / 4) b0 b1 (show (x i).2 ≤ _ by linarith) (show X - (2 : ℝ) - 1 / 2 + s ≤ _ by linarith)
      have hz' : z.2 = (x i).2 + γ * (X - 2 - 1 / 2 + s - (x i).2) := by rw [hz]; ring
      rw [← hz'] at m1 m2
      exact ⟨⟨trivial, iu⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exfalso
      rw [r1] at up; rw [r2] at o1 o2
      unfold row at *
      push_cast at *
      linarith

end seat

section seat_lead

open SevenHaltSix (Fit)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β β' R X ρ : ℝ} {p k₀ k₁ i f g k u : Fin n} {a d : Fin m} {z : ℝ × ℝ}
  (S : Seat x col e b b' g k₀ k₁ u k a R)

include S

/-- A final phase that a leader sees has the level `R`. -/
theorem Seat.final (hp : Leads x β p) (H : InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X) : X = R := by
  have eS : SevenSeenInside.seenBy col x p d = SevenLastBadInside.Shown x (fun j => if j = p then d else col j) 0 := by
    unfold SevenLastBadInside.Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  rw [eS] at H
  have := S.level (SevenLastPairLost.reads_final (fun f hf _ => ite_eq_right hf) H) (fun h => S.tm.not_foll hp (h ▸ S.fu))
  linarith

/-- **A good view of a leader**, all leaders on their base columns: a final phase under `R`; or all robots are on the height `R - 5/2`, and this is the row of `a`. -/
theorem Seat.good (hp : Leads x β p) (G : Snd col x p) (home : ∀ b l, Leads x b l → (x l).1 = b) (bd : ∀ f, Foll n (x f).1 → R - 11 / 4 ≤ (x f).2 ∧ gap col x R f ≤ 1 / 4)
    (gn : rk (palette col) a = 1 → |gap col x R g| ≤ 1 / 4) :
    (∃ d ∈ palette col, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) R) ∨
      (rk (palette col) a = 2 ∧ (∀ f, Foll n (x f).1 → (x f).2 = R - 5 / 2) ∧ ∀ β q, Leads x β q → x q = (β, R - 5 / 2)) := by
  obtain ⟨d, hd, -, X, hI | hF⟩ := G
  swap
  · have hF : InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X := hF
    obtain rfl := S.final hp hF
    exact .inl ⟨d, hd, hF⟩
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
  have fo : ∀ f, Foll n (x f).1 → (x f).2 = X ∨ gap col x X f = 0 := fun f hf => SevenLastMono.service_good S.tm hp hI hf fun β q hq _ => home β q hq
  have ld : ∀ β q, Leads x β q → x q = (β, X) := fun β q hq => SevenLastMono.service_home S.tm hp hI hq (home β q hq)
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  obtain ⟨-, hr⟩ := S.ranks
  by_cases hX : X = R
  · subst hX
    left
    have row0 : ∀ f, Foll n (x f).1 → gap col x X f = 0 := fun f hf => (fo f hf).resolve_left fun h => by
      have h1 := (bd f hf).2
      have h2 := rowOf_le col X f
      unfold gap at h1; linarith
    refine ⟨d, hd, fun q hq hf => ?_, fun β hb q hq hw => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have h0 : off (palette col) X (x j, if j = p then d else col j) = 0 := by
        rw [ite_eq_right (ne hf)]; have := row0 j hf; unfold gap rowOf at this; unfold off; exact this
      exact ⟨by rw [h0, abs_zero]; norm_num, fun h => absurd h0 h⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact .inr (.inl (ld β j ⟨hb, hw⟩))
  right
  have cu := S.cu
  have eu : (x u).2 = row R (rk (palette col) a) := by have := S.eu; unfold gap rowOf at this; rw [cu] at this; linarith
  have hu : X = row R (rk (palette col) a) := by
    rcases fo u S.fu with h | h
    · rw [← h]; exact eu
    · rw [gap_level x col R X, S.eu] at h; exact absurd (by linarith) hX
  have g1 := fo g S.fg
  have g2 := bd g S.fg
  rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · exfalso
    obtain ⟨h1, h2⟩ := abs_le.1 (gn r1)
    rw [r1] at hu
    unfold gap rowOf at *
    rw [r2] at h1 h2 g1
    unfold row at *
    push_cast at *
    rcases g1 with h | h <;> linarith
  · rw [r1] at hu
    have hu : X = R - 5 / 2 := by rw [hu]; unfold row; push_cast; ring
    refine ⟨r1, fun f hf => ?_, fun β q hq => by rw [ld β q hq, hu]⟩
    rcases fo f hf with h | h
    · rw [h, hu]
    · exfalso
      have h1 := (bd f hf).1
      have h2 := rowOf_le col X f
      unfold gap at h; linarith

/-- **The look of a leader in a final phase**, all leaders on their base columns: it stays on the column and does not go up. -/
theorem Seat.lead (hp : Leads x β p) (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H) (hd : d ∈ palette col)
    (hF : InFinal n (palette col) (SevenSeenInside.seenBy col x p d) R) : z.1 = β ∧ z.2 ≤ (x p).2 := by
  obtain ⟨h1, h2⟩ := SevenHaltSix.final_look S.tm S.even hp home hT hW hd hF ⟨u, S.fu, S.eu⟩
  refine ⟨h1, h2 fun β q hq => ?_⟩
  rcases S.two q with h | h
  · exact ⟨u, S.fu, S.cu.trans h.symm⟩
  · exact ⟨g, S.fg, h.symm⟩

/-- **A follower that is too low blinds the leader of the other half** for the final phase. -/
theorem Seat.blind (hf : Foll n (x f).1) (hb : Base n β) (ho : Own β (x f).1) (h0 : gap col x R f < 0) (hn : ¬ Fit col x f (gap col x R f)) (hp : Leads x β' p) (hne : β' ≠ β) :
    ¬ InFinal n (palette col) (SevenSeenInside.seenBy col x p d) R := fun hF => by
  have eS : SevenSeenInside.seenBy col x p d = SevenLastBadInside.Shown x (fun j => if j = p then d else col j) 0 := by
    unfold SevenLastBadInside.Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  rw [eS] at hF
  have H := SevenLastPairLost.reads_final (fun f hf _ => ite_eq_right hf) hF
  rw [add_zero] at H
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  obtain ⟨h1, h2⟩ := H f (ne hf) hf
  obtain ⟨β₂, q, hq, hc, ht, cl⟩ := h2 h0.ne
  refine hn ⟨h1, fun _ => ⟨β₂, q, hq, ⟨hf, ?_, fun f' hf' hc' => ?_⟩, ht⟩⟩
  all_goals
    have e1 : β₂ = β := by
      rcases ht with ⟨-, h⟩ | ⟨h, -⟩
      · exact own_unique hq.1 hb (S.tm.onCol hf) h ho
      · exact absurd h (not_lt.2 h0.le)
    subst e1
    have qp : q ≠ p := fun h => hne (wide_unique S.tm.n5 hp.1 hq.1 hp.2 (h ▸ hq.2))
    have hc : (if q = p then d else col q) = col f := hc
    rw [ite_eq_right qp] at hc
  · exact hc.symm
  · exact cl f' (ne hf') hf' (hc'.trans hc)

end seat_lead

/-! ## The run after the last step -/

section closing

open SevenHaltSix (Fit Rim)

/-- Place and target of `f` have heights allowed by `Fit`; `x₀` only names the callers. -/
def Set2 (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  Fit w.1.col x₀ f ((plc r α c t f).2 - rowOf w.1.col R f) ∧ Fit w.1.col x₀ f ((tgt r α c t f).2 - rowOf w.1.col R f)

/-- **Lost**: a follower of rank `1` below its row that rests at a height that is not allowed, or is about `1` too low, place and target. -/
def Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  rk (palette w.1.col) (w.1.col f) = 1 ∧
    ((tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 < rowOf w.1.col R f ∧ R - 5 / 2 ≤ (plc r α c t f).2) ∧ ¬ Fit w.1.col x₀ f ((plc r α c t f).2 - rowOf w.1.col R f)) ∨
      ((-(5 / 4) ≤ (plc r α c t f).2 - rowOf w.1.col R f ∧ (plc r α c t f).2 - rowOf w.1.col R f ≤ -(3 / 4)) ∧
        -(5 / 4) ≤ (tgt r α c t f).2 - rowOf w.1.col R f ∧ (tgt r α c t f).2 - rowOf w.1.col R f ≤ -(3 / 4)))

/-- An old target of the service: place and target between `R - 5/2` and the row. -/
def Old (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  (R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f) ∧ R - 5 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col R f

/-- The robots of the end: the anchor `u` and a nearer follower `k` of its half. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ u k : Fin w.1.n) (a : Fin w.1.m) : Prop where
  C : Cast r α c e b b' l l' g a
  Q : Twin e b g k₀ k₁
  hu : Half e b' u
  hk : Half e b' k
  lt : away e b' k < away e b' u

/-- **What holds after the last step.** -/
structure Closing (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' u : Fin w.1.n) (x₀ : Fin w.1.n → ℝ × ℝ) (R : ℝ) (t : ℕ) : Prop where
  rim : ∀ β p, Led b b' l l' β p → Rim r α c β p t
  top : ∀ β p, Led b b' l l' β p → (plc r α c t p).2 ≤ R ∧ (tgt r α c t p).2 ≤ R
  au : (plc r α c t u).2 = rowOf w.1.col R u ∧ (tgt r α c t u).2 = rowOf w.1.col R u
  cls : ∀ f, Fol e f → Old r α c R f t ∨ Set2 r α c x₀ R f t ∨ Lost r α c x₀ R f t

variable {k : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

include K in
theorem Crew.rank (f : Fin w.1.n) : (rk (palette w.1.col) (w.1.col f) = 1 ∧ rowOf w.1.col R f = R - 3 / 2) ∨ (rk (palette w.1.col) (w.1.col f) = 2 ∧ rowOf w.1.col R f = R - 5 / 2) := by
  have h : rk (palette w.1.col) (w.1.col f) = 1 ∨ rk (palette w.1.col) (w.1.col f) = 2 := by
    have := (SevenLastBadInside.ranks K.C.cg K.C.two K.C.mem).2
    rcases K.C.two f with h | h <;> rw [h] <;> omega
  unfold rowOf row
  rcases h with h | h <;> rw [h] <;> push_cast
  · exact .inl ⟨trivial, by ring⟩
  · exact .inr ⟨trivial, by ring⟩

include K in
/-- Bounds of all followers, places. -/
theorem Closing.bounds (I : Closing r α c e b b' l l' u x₀ R t) (hf : Fol e f) :
    (R - 11 / 4 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 - rowOf w.1.col R f ≤ 1 / 4) ∧ (rk (palette w.1.col) (w.1.col f) = 2 → |(plc r α c t f).2 - rowOf w.1.col R f| ≤ 1 / 4) := by
  have hr := K.rank (R := R) f
  rcases I.cls f hf with ⟨⟨h1, h2⟩, -⟩ | ⟨h, -⟩ | ⟨r1, h⟩
  · refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
    rcases hr with ⟨h3, -⟩ | ⟨-, h3⟩
    · omega
    · rw [abs_le]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 h.1
    refine ⟨⟨?_, h2⟩, fun _ => h.1⟩
    rcases hr with ⟨-, h3⟩ | ⟨-, h3⟩ <;> linarith
  · refine ⟨?_, fun h => by omega⟩
    rcases hr with ⟨-, h3⟩ | ⟨h3, -⟩
    · rcases h with ⟨-, ⟨h4, h5⟩, -⟩ | ⟨⟨h4, h5⟩, -⟩ <;> constructor <;> linarith
    · omega

theorem crew_team (D : Duo r α c e b b' l l') (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  refine ⟨team_in D h1.le h2.le, fun β p hp => ?_⟩
  have h0 : offs β (plc r α c t p).1 = 0 := by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h1, h2]
  have hb0 : β ≠ 0 := SevenLastPairLost.Led.b0 (D.third hp) D
  exact SevenReturns.offs_inj hb0 (h0.trans (SevenRowGroups.offs_base hb0).symm)

include K in
/-- The places are a `Seat` while both leaders are on their base columns. -/
theorem Closing.seat (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Seat (plc r α c t) w.1.col e b b' g k₀ k₁ u k a R := by
  have D := K.C.D
  obtain ⟨tm, home⟩ := crew_team D h1 h2
  obtain ⟨g1, g2, -⟩ := of_half D.n5 (D.cells t) K.C.hg
  obtain ⟨a1, a2, a3⟩ := of_half D.n5 (D.cells t) K.Q.h0
  obtain ⟨b1, b2, b3⟩ := of_half D.n5 (D.cells t) K.Q.h1
  obtain ⟨u1, u2, u3⟩ := of_half D.n5 (D.cells t) K.hu
  obtain ⟨v1, v2, v3⟩ := of_half D.n5 (D.cells t) K.hk
  have ff : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)
  -- `k₀` calls nobody
  have fr : ∀ {v : ℝ}, Fit w.1.col x₀ k₀ v → v = 0 := fun {v} hv => by
    refine (hv.same h₀ tm).free fun β p hp h => ?_
    have cp : w.1.col p = a := h.2.1.symm.trans (K.C.one k₀ K.Q.h0.1 K.Q.n0)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (h.2.2 k₁ b1.foll ((K.C.one k₁ K.Q.h1.1 K.Q.n1).trans cp.symm)) (not_le.2 (by rw [a3, b3]; exact K.Q.lt))
    · have ug : u ≠ g := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (SevenRowGroups.on_col u) (h ▸ K.C.hg.2) K.hu.2)
      exact absurd (h.2.2 u u1.foll ((K.C.one u K.hu.1 ug).trans cp.symm)) (not_le.2 (own_closer (D.lead' 0).1 (tm.onCol u1.foll) u2 fun ho =>
        D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (tm.onCol a1.foll) a2 ho)))
  have lo : gap w.1.col (plc r α c t) R k₀ ≤ 0 := by
    unfold gap
    rcases I.cls k₀ K.Q.h0.1 with ⟨⟨-, h⟩, -⟩ | ⟨h, -⟩ | ⟨-, ⟨-, ⟨h, -⟩, -⟩ | ⟨⟨-, h⟩, -⟩⟩
    · linarith
    · exact (fr h).le
    · linarith
    · linarith
  refine ⟨tm, D.even, (D.lead 0).1, (D.lead' 0).1, D.ne, K.C.cg, g1.foll, g2, fun f hf => K.C.one f (ff hf), K.C.two, K.C.mem, a1.foll, a2, K.Q.n0, b1.foll, b2, K.Q.n1,
    by rw [a3, b3]; exact K.Q.lt, u1.foll, u2, v1.foll, v2, by rw [u3, v3]; exact K.lt, by unfold gap; rw [I.au.1, sub_self], lo, fun r2 => ?_⟩
  have hc := K.C.one k₀ K.Q.h0.1 K.Q.n0
  unfold gap at lo ⊢
  rcases I.cls k₀ K.Q.h0.1 with ⟨⟨h3, h4⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rcases K.rank (R := R) k₀ with ⟨h5, -⟩ | ⟨-, h5⟩
    · rw [hc] at h5; omega
    · linarith
  · exact fr h
  · rw [hc] at h; omega

include K in
/-- **No follower is lost or gained by one event**, and a follower that looks is `Set2` or `Lost` afterwards. -/
theorem Closing.foll (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (hf : Fol e f) :
    (Old r α c R f (t + 1) ∧ ¬ r.Looks t f ∨ Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) ∧ (Set2 r α c x₀ R f t ∨ Lost r α c x₀ R f t → Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) ∧
      (f = u → (plc r α c (t + 1) u).2 = rowOf w.1.col R u ∧ (tgt r α c (t + 1) u).2 = rowOf w.1.col R u) := by
  have D := K.C.D
  have hr := K.rank (R := R) f
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, hT⟩
  · -- a move
    have nl : r.Looks t f → tgt r α c t f = plc r α c t f := fun hl => (D.look hl).1
    have S2 : Set2 r α c x₀ R f t → Set2 r α c x₀ R f (t + 1) := fun ⟨h1, h2⟩ => by
      unfold Set2; rw [e2, e1, SevenOver.part_snd]
      refine ⟨?_, h2⟩
      have := h1.mix h2 b0 b1
      convert this using 1; ring
    have L2 : Lost r α c x₀ R f t → Lost r α c x₀ R f (t + 1) := fun ⟨r1, h⟩ => by
      refine ⟨r1, ?_⟩
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1, h1, partWay_self]
        exact .inl ⟨by rw [e2, e3]; exact h1, by rw [e3]; exact h2, by rw [e3]; exact h3⟩
      · refine .inr ⟨?_, by rw [e2]; exact h2⟩
        rw [e1, SevenOver.part_snd]
        have m1 := mix_ge b0 b1 h1.1 h2.1
        have m2 := mix_le b0 b1 h1.2 h2.2
        exact ⟨m1.trans (le_of_eq (by ring)), (le_of_eq (by ring)).trans m2⟩
    refine ⟨?_, fun h => h.imp S2 L2, fun h => ?_⟩
    · rcases I.cls f hf with ⟨h1, h2⟩ | h | h
      · by_cases hl : r.Looks t f
        · -- a look is a rest
          have e0 := nl hl
          have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1, e0, partWay_self]
          have e4 : tgt r α c (t + 1) f = plc r α c t f := by rw [e2, e0]
          by_cases hF : Fit w.1.col x₀ f ((plc r α c t f).2 - rowOf w.1.col R f)
          · exact .inr (.inl ⟨by rw [e3]; exact hF, by rw [e4]; exact hF⟩)
          · have lt : (plc r α c t f).2 < rowOf w.1.col R f := lt_of_le_of_ne h1.2 fun h => hF (by rw [h, sub_self]; exact .zero)
            refine .inr (.inr ⟨?_, .inl ⟨by rw [e4, e3], by rw [e3]; exact ⟨lt, h1.1⟩, by rw [e3]; exact hF⟩⟩)
            rcases hr with h | ⟨-, h⟩
            · exact h.1
            · linarith [h1.1]
        · refine .inl ⟨⟨?_, by rw [e2]; exact h2⟩, hl⟩
          rw [e1, SevenOver.part_snd]
          exact ⟨mix_ge b0 b1 h1.1 h2.1, mix_le b0 b1 h1.2 h2.2⟩
      · exact .inr (.inl (S2 h))
      · exact .inr (.inr (L2 h))
    · subst h
      obtain ⟨h1, h2⟩ := I.au
      rw [e2, e1, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
  -- a look
  have hB := I.bounds K hf
  have rest : tgt r α c (t + 1) f = plc r α c t f → (Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) := fun hz => by
    have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e2]
    have e4 : tgt r α c (t + 1) f = tgt r α c t f := by rw [hz, e0]
    unfold Set2 Lost
    rw [e3, e4]
    rcases I.cls f hf with ⟨h1, h2⟩ | h | h
    · by_cases hF : Fit w.1.col x₀ f ((plc r α c t f).2 - rowOf w.1.col R f)
      · exact .inl ⟨hF, by rw [e0]; exact hF⟩
      · have lt : (plc r α c t f).2 < rowOf w.1.col R f := lt_of_le_of_ne h1.2 fun h => hF (by rw [h, sub_self]; exact .zero)
        refine .inr ⟨?_, .inl ⟨e0, ⟨lt, h1.1⟩, hF⟩⟩
        rcases hr with h | ⟨-, h⟩
        · exact h.1
        · linarith [h1.1]
    · exact .inl h
    · exact .inr h
  have fin : ((Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) ∧ (f = u → (tgt r α c (t + 1) f).2 = (plc r α c t f).2)) →
      (Old r α c R f (t + 1) ∧ ¬ r.Looks t f ∨ Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) ∧ (Set2 r α c x₀ R f t ∨ Lost r α c x₀ R f t → Set2 r α c x₀ R f (t + 1) ∨ Lost r α c x₀ R f (t + 1)) ∧
      (f = u → (plc r α c (t + 1) u).2 = rowOf w.1.col R u ∧ (tgt r α c (t + 1) u).2 = rowOf w.1.col R u) := fun ⟨h, h'⟩ => by
    refine ⟨.inr h, fun _ => h, fun fu => ?_⟩
    have := h' fu
    subst fu
    rw [e2, this]; exact ⟨I.au.1, I.au.1⟩
  have ii := foll_of K.C hf t
  -- a leader outside: nobody moves
  by_cases hout : ∃ β p, Led b b' l l' β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, ho⟩ := hout
    have hz := SevenLastMono.out_stay O tT ii hT (hp.lead D t) ho
    exact fin ⟨rest hz, fun _ => by rw [hz]⟩
  push Not at hout
  have z1 := le_antisymm (hout b l (.inl ⟨rfl, rfl⟩)) (I.rim b l (.inl ⟨rfl, rfl⟩)).1
  have z2 := le_antisymm (hout b' l' (.inr ⟨rfl, rfl⟩)) (I.rim b' l' (.inr ⟨rfl, rfl⟩)).1
  obtain ⟨tm, home⟩ := crew_team D z1 z2
  have S := I.seat K h₀ z1 z2
  rcases S.foll ii.foll hT home (by unfold gap; exact hB.1.2) with h | ⟨h1, h2, h3⟩ | ⟨⟨r1, nu⟩, h1, h2⟩
  · exact fin ⟨rest h, fun _ => by rw [h]⟩
  · exact fin ⟨.inl ⟨by rw [e2]; exact h1.same tm h₀, h2.same tm h₀⟩, h3⟩
  · exact fin ⟨.inr ⟨r1, .inr ⟨by rw [e2]; exact h1, h2⟩⟩, fun h => absurd h nu⟩

end closing

section closing_run

open SevenHaltSix (Fit Rim)

variable {k : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

/-- If `R - 5/2` is the row of `a`: not all followers are on it with both leaders on the home line to it. -/
def Split (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop :=
  rk (palette w.1.col) a = 2 → ¬ ((∀ f, Fol e f → (plc r α c t f).2 = R - 5 / 2) ∧
    ∀ β p, Leads (plc r α c t) β p → (0 ≤ offs β (plc r α c t p).1 ∧ offs β (plc r α c t p).1 ≤ 2 / 5) ∧ (plc r α c t p).2 = R - 5 / 2 + offs β (plc r α c t p).1 / 4)

include K in
theorem Crew.ug : u ≠ g := fun h => K.C.D.ne (own_unique (K.C.D.lead 0).1 (K.C.D.lead' 0).1 (SevenRowGroups.on_col u) (h ▸ K.C.hg.2) K.hu.2)

include K in
/-- **No homecoming.** -/
theorem Closing.no_home (I : Closing r α c e b b' l l' u x₀ R t) (Y : Split r α c e a R t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, hL, -⟩
  have D := K.C.D
  have eu := (hH u (foll_of K.C K.hu.1 t)).symm.trans I.au.1
  rcases (SevenLastBadInside.ranks K.C.cg K.C.two K.C.mem).2 with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · have h1 := (I.bounds K K.C.hg.1).2 r2
    rw [hH g (foll_of K.C K.C.hg.1 t), eu] at h1
    have h2 : rowOf w.1.col R u = R - 3 / 2 := by unfold rowOf row; rw [K.C.one u K.hu.1 K.ug, r1]; push_cast; ring
    have h3 : rowOf w.1.col R g = R - 5 / 2 := by unfold rowOf row; rw [r2]; push_cast; ring
    rw [h2, h3] at h1
    have := (abs_le.1 h1).2
    linarith
  · have e1 : H = R - 5 / 2 := eu.trans (by unfold rowOf row; rw [K.C.one u K.hu.1 K.ug, r1]; push_cast; ring)
    exact Y r1 ⟨fun f hf => (hH f (foll_of K.C hf t)).trans e1, fun β p hp => by rw [← e1]; exact hL β p hp⟩

include K in
/-- **A good view** is a final phase under `R`, and both leaders are on their base columns. -/
theorem Closing.good (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (Y : Split r α c e a R t) (hp : Led b b' l l' β p)
    (G : Snd w.1.col (plc r α c t) p) : (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧ ∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p d) R := by
  have D := K.C.D
  have out : ∀ β q, Led b b' l l' β q → offs β (plc r α c t q).1 = 0 := fun β q hq => by
    refine le_antisymm (not_lt.1 fun h => ?_) (I.rim β q hq).1
    exact SevenMixed.out_not_snd (hq.lead D t) h (hq.b0 D) p G
  have z1 := out b l (.inl ⟨rfl, rfl⟩)
  have z2 := out b' l' (.inr ⟨rfl, rfl⟩)
  refine ⟨⟨z1, z2⟩, ?_⟩
  obtain ⟨tm, home⟩ := crew_team D z1 z2
  have S := I.seat K h₀ z1 z2
  have ff : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)
  refine (S.good (hp.lead D t) G home (fun f hf => (I.bounds K (ff hf)).1) fun r1 => ?_).resolve_right fun ⟨r2, h, h'⟩ =>
    Y r2 ⟨fun f hf => h f (foll_of K.C hf t).foll, fun β q hq => ?_⟩
  · refine (I.bounds K K.C.hg.1).2 ?_
    rcases (SevenLastBadInside.ranks K.C.cg K.C.two K.C.mem).2 with h | h
    · exact h.2
    · omega
  · have h0 : offs β (plc r α c t q).1 = 0 := by rw [home β q hq]; exact SevenRowGroups.offs_base (SevenRowGroups.ne_zero D.n5 D.even hq.1)
    rw [h0, h' β q hq]; norm_num

include K in
/-- **One event after the last step.** -/
theorem Closing.next (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (Y : Split r α c e a R t) :
    Closing r α c e b b' l l' u x₀ R (t + 1) := by
  have D := K.C.D
  have nh := I.no_home K Y
  -- a look of a leader
  have look : ∀ β p, Led b b' l l' β p → r.Looks t p → Snd w.1.col (plc r α c t) p → (plc r α c t p).1 = β ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := fun β p hp hl G => by
    obtain ⟨⟨z1, z2⟩, d, hd, hF⟩ := I.good K h₀ Y hp G
    obtain ⟨tm, home⟩ := crew_team D z1 z2
    exact ⟨home β p (hp.lead D t), (I.seat K h₀ z1 z2).lead (hp.lead D t) home (D.look hl).2.2 (O.no_wait tT) hd hF⟩
  refine ⟨fun β p hp => ?_, fun β p hp => ?_, (I.foll K O tT h₀ K.hu.1).2.2 rfl, fun f hf => (I.foll K O tT h₀ hf).1.imp And.left id⟩
  · by_cases G : r.Looks t p ∧ Snd w.1.col (plc r α c t) p
    · obtain ⟨h1, h2, -⟩ := look β p hp G.1 G.2
      exact SevenHaltSix.rim_base (hp.b0 D) (by rw [(D.look G.1).2.1]; exact h1) h2
    by_cases hl : r.Looks t p
    · have hS : ¬ Snd w.1.col (plc r α c t) p := fun h => G ⟨hl, h⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenLastMono.rim_quiet D.symm (I.rim _ _ (.inl ⟨rfl, rfl⟩)) ⟨nh, hS⟩
      · exact SevenLastMono.rim_quiet D (I.rim _ _ (.inr ⟨rfl, rfl⟩)) ⟨nh, hS⟩
    · rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨h, -⟩
      · obtain ⟨R1, R2, R3⟩ := I.rim β p hp
        unfold Rim
        rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix (hp.b0 D)]
        refine ⟨mix_ge b0 b1 R1 R2, R2, fun h => R2.lt_of_ne fun h2 => ?_⟩
        have h1 : offs β (plc r α c t p).1 = 0 := le_antisymm (not_lt.1 fun h1 => (R3 h1).ne h2) R1
        rw [h1, ← h2] at h; norm_num at h
      · exact absurd h hl
  · obtain ⟨t1, t2⟩ := I.top β p hp
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2, e1, SevenOver.part_snd]; exact ⟨mix_le b0 b1 t1 t2, t2⟩
    · rw [e2]
      refine ⟨t1, le_trans ?_ t1⟩
      by_cases G : Snd w.1.col (plc r α c t) p
      · exact (look β p hp hl G).2.2
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (D.symm.bad_mono hl ⟨nh, G⟩).2
        · exact (D.bad_mono hl ⟨nh, G⟩).2

include K in
theorem Closing.run (O : Opn r α c e b b' l l' T) (I : Closing r α c e b b' l l' u x₀ R s) (h₀ : Team x₀ w.1.col e) (Y : ∀ v, s ≤ v → v ≤ T → Split r α c e a R v) (h1 : s ≤ t) (h2 : t ≤ T) :
    Closing r α c e b b' l l' u x₀ R t := by
  induction t, h1 using Nat.le_induction with
  | base => exact I
  | succ t ht ih => exact (ih (by omega)).next K O (by omega) h₀ (Y t ht (by omega))

include K in
/-- **After one epoch no old target is left.** -/
theorem Closing.settle (O : Opn r α c e b b' l l' T) (I : Closing r α c e b b' l l' u x₀ R s) (h₀ : Team x₀ w.1.col e) (Y : ∀ v, s ≤ v → v ≤ T → Split r α c e a R v)
    (hE : r.Epoch s t) (tT : t ≤ T) (hf : Fol e f) : Set2 r α c x₀ R f t ∨ Lost r α c x₀ R f t := by
  obtain ⟨-, h⟩ := hE
  obtain ⟨x, y, x1, x2, x3, hl, -⟩ := h f
  have key : ∀ v, x + 1 ≤ v → v ≤ t → Set2 r α c x₀ R f v ∨ Lost r α c x₀ R f v := fun v hv => by
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ((I.run K O h₀ Y x1 (by omega)).foll K O (by omega) h₀ hf).1.resolve_left fun h => h.2 hl
    | succ v hv ih => exact fun h => ((I.run K O h₀ Y (by omega) (by omega)).foll K O (by omega) h₀ hf).2.1 (ih (by omega))
  exact key t (by omega) le_rfl

end closing_run

section closing_ends

open SevenHaltSix (Fit Rim)

variable {k : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

theorem Lost.not_fit (h : Lost r α c x₀ R f t) : (plc r α c t f).2 - rowOf w.1.col R f < 0 ∧ ¬ Fit w.1.col x₀ f ((plc r α c t f).2 - rowOf w.1.col R f) := by
  rcases h with ⟨-, ⟨-, ⟨h, -⟩, h2⟩ | ⟨⟨-, h⟩, -⟩⟩
  · exact ⟨by linarith, h2⟩
  · exact ⟨by linarith, fun h1 => by have := (abs_le.1 h1.1).1; linarith⟩

include K in
theorem Closing.lost (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (hf : Fol e f) (h : Lost r α c x₀ R f t) :
    Lost r α c x₀ R f (t + 1) := by
  have D := K.C.D
  rcases (I.foll K O tT h₀ hf).2.1 (.inr h) with h1 | h1
  swap
  · exact h1
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, -, e2, -⟩
  · obtain ⟨r1, h⟩ := h
    refine ⟨r1, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1, h1, partWay_self]
      exact .inl ⟨by rw [e2, e3]; exact h1, by rw [e3]; exact h2, by rw [e3]; exact h3⟩
    · refine .inr ⟨?_, by rw [e2]; exact h2⟩
      rw [e1, SevenOver.part_snd]
      have m1 := mix_ge b0 b1 h1.1 h2.1
      have m2 := mix_le b0 b1 h1.2 h2.2
      exact ⟨m1.trans (le_of_eq (by ring)), (le_of_eq (by ring)).trans m2⟩
  · have := h1.1
    rw [e2] at this
    exact absurd this h.not_fit.2

include K in
/-- **A leader that has no good view any more ends the start.** -/
theorem Closing.blind (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (I : Closing r α c e b b' l l' u x₀ R s) (h₀ : Team x₀ w.1.col e) (Y : ∀ v, s ≤ v → v ≤ T → Split r α c e a R v)
    (hp : Led b b' l l' β p) (nS : ∀ v, s ≤ v → v ≤ T → ¬ Snd w.1.col (plc r α c v) p) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := K.C.D
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (SevenLastBadInside.ranks K.C.cg K.C.two K.C.mem).1
  have h0 := hH.1
  have run := fun v (h1 : s ≤ v) (h2 : v ≤ T) => I.run K O h₀ Y h1 h2
  have q1 : ∀ v, s ≤ v → v ≤ T → (¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ Snd w.1.col (plc r α c v) p := fun v h1 h2 => ⟨(run v h1 h2).no_home K (Y v h1 h2), nS v h1 h2⟩
  have q2 : ∀ v, s ≤ v → v ≤ T → ∀ i, Inner w.1.n (plc r α c v i).1 → R - 11 / 4 ≤ (plc r α c v i).2 := fun v h1 h2 i hi => ((run v h1 h2).bounds K ((fol_iff D.n5 (D.cells v)).2 hi)).1.1
  have q3 : ∀ v, s ≤ v → v ≤ T → |(plc r α c v u).2 - rowOf w.1.col R u| ≤ 1 / 4 ∧ |(tgt r α c v u).2 - rowOf w.1.col R u| ≤ 1 / 4 := fun v h1 h2 => by
    rw [(run v h1 h2).au.1, (run v h1 h2).au.2, sub_self, abs_zero]; norm_num
  have q4 : (tgt r α c s p).2 ≤ R - 11 / 4 - 2 * (palette w.1.col).card - 2 + J * (δ / α) := (I.top β p hp).2.trans (by rw [hκ] at hJ ⊢; linarith)
  have iu := foll_of K.C K.hu.1 0
  have rim := I.rim β p hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenLastMono.blind_end O.symm hB (fun t ht => (hR t ht).symm) (by linarith) iu J s rim q1 q2 q3 q4 hE
  · exact SevenLastMono.blind_end O hB hR (by linarith) iu J s rim q1 q2 q3 q4 hE

/-- The number of epochs from the last step to the end. -/
def closeEpochs (J N S : ℕ) : ℕ := 1 + (1 + ((J + (N + 2 + 1) + 1) + SevenHaltSix.haltEpochs J N S))

include K in
/-- **After the last step the start is over in `closeEpochs` epochs**, if the followers are never all on `R - 5/2` where this is the row of `a`. -/
theorem Closing.ends (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p)
    (I : Closing r α c e b b' l l' u x₀ R s) (h₀ : Team x₀ w.1.col e) (Y : ∀ v, s ≤ v → v ≤ T → Split r α c e a R v)
    (hE : r.EpochsBetween (closeEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := K.C.D
  have hE : r.EpochsBetween (1 + (1 + ((J + (N + 2 + 1) + 1) + SevenHaltSix.haltEpochs J N (SevenStartEnds.size δ w.1)))) s T := hE
  obtain ⟨s₁, ⟨m₁, E₁, n₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨s₂, ⟨m₂, E₂, n₂⟩, hE⟩ := epochs_add 1 hE
  have n₁ : m₁ ≤ s₁ := n₁
  have n₂ : m₂ ≤ s₂ := n₂
  have a1 := E₁.1
  have a2 := E₂.1
  have a3 := epochs_le hE
  have run := fun v (h1 : s ≤ v) (h2 : v ≤ T) => I.run K O h₀ Y h1 h2
  have I₁ := run s₁ (by omega) (by omega)
  obtain ⟨T₁, F₁, F₂⟩ := epochs_add _ hE
  have t1 := epochs_le F₁
  have F₁ := epochs_later F₁ (epochs_le F₂)
  have F₂ := epochs_earlier (s' := s₁) (by omega) F₂
  -- a leader with its target outside is outside for ever after one epoch
  by_cases ho : ∃ β p, Led b b' l l' β p ∧ 0 < offs β (tgt r α c s₁ p).1
  · obtain ⟨β, p, hp, h0⟩ := ho
    have hb0 := hp.b0 D
    have bad : ∀ v, s ≤ v → v ≤ T → r.Looks v p → 0 < offs β (plc r α c v p).1 → 0 < offs β (tgt r α c (v + 1) p).1 := fun v h1 h2 hl h3 => by
      have h4 : ¬ Snd w.1.col (plc r α c v) p := SevenMixed.out_not_snd (hp.lead D v) h3 hb0 p
      have h5 := (run v h1 h2).no_home K (Y v h1 h2)
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (lt_min (by norm_num) h3).trans_le (D.symm.bad_mono hl ⟨h5, h4⟩).1
      · exact (lt_min (by norm_num) h3).trans_le (D.bad_mono hl ⟨h5, h4⟩).1
    have tg : ∀ v, s₁ ≤ v → v ≤ T → 0 < offs β (tgt r α c v p).1 := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => h0
      | succ v hv ih =>
        intro h1
        have h2 := ih (by omega)
        rcases D.one v p with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
        · rw [e2]; exact h2
        · exact bad v (by omega) (by omega) hl (by rw [← e0]; exact h2)
    obtain ⟨-, hc⟩ := E₂
    obtain ⟨x, y, x1, x2, x3, hl, -⟩ := hc p
    have pl : ∀ v, x ≤ v → v ≤ T → 0 < offs β (plc r α c v p).1 := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact fun h1 => by rw [← (D.look hl).1]; exact tg x x1 h1
      | succ v hv ih =>
        intro h1
        have h2 := ih (by omega)
        have h3 := tg v (by omega) (by omega)
        rcases D.one v p with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
        · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix hb0]
          have := mix_lt b0 b1 (neg_neg_of_pos h2) (neg_neg_of_pos h3)
          linarith
        · rw [e2]; exact h2
    exact (run s₂ (by omega) (by omega)).blind K O hH hN hJ h₀ (fun v h1 h2 => Y v (by omega) h2) hp
      (fun v h1 h2 => SevenMixed.out_not_snd (hp.lead D v) (pl v (by omega) h2) hb0 p) F₁
  push Not at ho
  -- both leaders are on their base columns, with their targets
  have at0 : ∀ β p, Led b b' l l' β p → offs β (plc r α c s₁ p).1 = 0 ∧ offs β (tgt r α c s₁ p).1 = 0 := fun β p hp => by
    obtain ⟨R1, R2, R3⟩ := I₁.rim β p hp
    have h1 := ho β p hp
    exact ⟨le_antisymm (not_lt.1 fun h => absurd (R3 h) (not_lt.2 h1)) R1, le_antisymm h1 R2⟩
  obtain ⟨tm, home⟩ := crew_team D (at0 b l (.inl ⟨rfl, rfl⟩)).1 (at0 b' l' (.inr ⟨rfl, rfl⟩)).1
  have iff : ∀ f, Fol e f ↔ Inner w.1.n (plc r α c s₁ f).1 := fun f => fol_iff D.n5 (D.cells s₁)
  have O₁ : ∀ {x}, x ≤ T → Opn r α c e b b' l l' x := fun hx => ⟨O.duo, O.frame, fun v hv => O.opn v (hv.trans hx)⟩
  have set : ∀ f, Fol e f → Set2 r α c x₀ R f s₁ ∨ Lost r α c x₀ R f s₁ := fun f hf => by
    have h1 := I.settle K (O₁ (by omega : m₁ ≤ T)) h₀ (fun v h1 h2 => Y v h1 (by omega)) E₁ le_rfl hf
    have key : ∀ v, m₁ ≤ v → v ≤ T → Set2 r α c x₀ R f v ∨ Lost r α c x₀ R f v := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => h1
      | succ v hv ih => exact fun h => ((run v (by omega) (by omega)).foll K O (by omega) h₀ hf).2.1 (ih (by omega))
    exact key s₁ n₁ (by omega)
  by_cases hx : ∃ f, Fol e f ∧ Lost r α c x₀ R f s₁
  · -- the leader of the other half is blind
    obtain ⟨f, hf, h1⟩ := hx
    have lost : ∀ v, s₁ ≤ v → v ≤ T → Lost r α c x₀ R f v := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => h1
      | succ v hv ih => exact fun h => (run v (by omega) (by omega)).lost K O (by omega) h₀ hf (ih (by omega))
    have fin : ∀ {β β' p}, Base w.1.n β → Own β (SevenRowGroups.colOf e f) → Led b b' l l' β' p → β' ≠ β → False := fun {β β' p} hb ho hp hne => by
      refine I₁.blind K O hH hN hJ h₀ (fun v h1 h2 => Y v (by omega) h2) hp (fun v h1 h2 G => ?_) (epochs_earlier (by omega) F₁)
      have Iv := run v (by omega) h2
      obtain ⟨⟨z1, z2⟩, d, -, hF⟩ := Iv.good K h₀ (Y v (by omega) h2) hp G
      obtain ⟨tv, -⟩ := crew_team D z1 z2
      obtain ⟨n1, n2⟩ := (lost v h1 h2).not_fit
      exact (Iv.seat K h₀ z1 z2).blind (foll_of K.C hf v).foll hb (by rw [at_col D.n5 (D.cells v) hf]; exact ho) n1 (fun h => n2 (h.same tv h₀)) (hp.lead D v) hne hF
    rcases SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (SevenRowGroups.colOf e f) with h | h
    · exact fin (D.lead 0).1 h (.inr ⟨rfl, rfl⟩) D.ne.symm
    · exact fin (D.lead' 0).1 h (.inl ⟨rfl, rfl⟩) D.ne
  -- nobody is lost
  have all : ∀ f, Fol e f → Set2 r α c x₀ R f s₁ := fun f hf => (set f hf).resolve_right fun h => hx ⟨f, hf, h⟩
  have h0 := hH.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨v, hv, h⟩ := SevenHaltSix.over_of_fit (Ξ := R) (R := 0) D (by have := K.C.n8; omega) O.frame hH hN (by linarith) hP (fun β p hp => by
      have hp' : Led b b' l l' β p := D.third hp
      have hb0 := hp'.b0 D
      obtain ⟨h1, h2⟩ := at0 β p hp'
      exact ⟨home β p hp, SevenReturns.offs_inj hb0 (h2.trans (SevenRowGroups.offs_base hb0).symm), by rw [add_zero]; exact (I₁.top β p hp').2⟩)
    (fun f hf => by
      obtain ⟨h1, h2⟩ := all f ((iff f).2 hf)
      exact ⟨h1.same h₀ tm, h2.same h₀ tm⟩) F₂
  exact O.opn v hv h

end closing_ends

/-! ## At the last step both leaders are on their base columns -/

section flat_home

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R X ρ : ℝ} {p k₀ k₁ i j f g l l' k u : Fin n} {a : Fin m} {z : ℝ × ℝ}
  (S : Site x col e b b' l l' g k₀ k₁ a R) (P : Flat x col b' g u k R)

include S P

/-- **A leader moves on its base column only while all leaders are on theirs.** -/
theorem Flat.home (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hp : Leads x β p) (hG : Snd col x p) (hT : Turn col x p ρ z) (h1 : (x p).1 = β) (h2 : z.1 = β) (hz : z ≠ x p) :
    ∀ β q, Leads x β q → (x q).1 = β := by
  have hn := S.tm.n5
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = SevenLastBadInside.Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold SevenLastBadInside.Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  by_contra home
  push Not at home
  obtain ⟨β', q, hq, hne⟩ := home
  have pres : ∀ j, ∃ f, Foll n (x f).1 ∧ col f = col j := fun j => by
    rcases S.two j with h | h
    · exact ⟨k₀, S.f0, (S.one k₀ S.f0 S.n0).trans h.symm⟩
    · exact ⟨g, S.fg, h.symm⟩
  by_cases hF : ∃ d ∈ palette col, ∃ X, InFinal n (palette col) (SevenSeenInside.seenBy col x p d) X
  · obtain ⟨d, hd, X, hF⟩ := hF
    obtain rfl : X = R := by
      have h2 := hF
      rw [eS] at h2
      have := P.level S hp (SevenLastPairLost.reads_final (fun f hf _ => ite_eq_right hf) h2)
      linarith
    have right : ∀ q ∈ SevenSeenInside.seenBy col x p d, Foll n q.1.1 → Right (palette col) X q := by
      rcases hF.2 β' hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hne
      · exact absurd (congrArg Prod.fst h) hne
      · exact absurd h hne
      · exact h
    have g0 : ∀ f, Foll n (x f).1 → gap col x X f = 0 := fun f hf => by
      have : (x f).2 = row X (rk (palette col) (col f)) := right _ (SevenSeenInside.mem_seenBy (ne hf)) hf
      unfold gap rowOf; rw [this, sub_self]
    have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun b₁ l₁ h => by
      obtain ⟨_, _, hin, _⟩ := hG
      exact (hin b₁ h.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l₁)) h.2).2
    obtain ⟨zt, γ, b0, b1, e1, -, hc⟩ := SevenSeenOver.lead_go S.tm S.even hp hT hH hW hin hd hF ⟨u, P.fu, g0 u P.fu⟩
    have stay : zt ≠ x p := fun h => hz (by rw [e1, h]; exact partWay_self _ _)
    rcases hc with ⟨h | ⟨b₁, l₁, -, -, h⟩, -⟩ | ⟨-, h3, ⟨f, hf, hF', -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, no⟩⟩⟩
    · exact h h1
    · obtain ⟨f, hf, h4⟩ := pres l₁
      exact h f hf h4
    · rcases hF' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0 f hf] at h <;> norm_num at h
    · exact stay h
    · refine stay (Prod.ext (h3.trans h1.symm) (h.trans ?_))
      have hpl := SevenSeenOver.home_place S.tm (fun f hf => ne hf) hF hp h1
      simp only [ite_true] at hpl
      rcases hpl with ⟨h4, -⟩ | h4 | ⟨-, -, f, hf, -, -, h4⟩ | ⟨h4, -⟩
      · exact absurd h4 (no _ (rk_pos hd) (rk_le _ _))
      · exact h4.symm
      · exfalso
        rw [ite_eq_right (ne hf)] at h4
        have h5 : |gap col x X f| = 1 / 4 := h4
        rw [g0 f hf] at h5; norm_num at h5
      · obtain ⟨j, -, h5⟩ := Finset.mem_image.1 hd
        obtain ⟨f, hf, h6⟩ := pres j
        exact absurd (by rw [ite_eq_right (ne hf)]; exact h6.trans h5) (h4 f hf)
  · obtain ⟨d, hd, -, X, hI | hF'⟩ := id hG
    swap
    · exact hF ⟨d, hd, X, hF'⟩
    have hI : InService n (palette col) (SevenSeenInside.seenBy col x p d) X := hI
    obtain ⟨f, hf, ho, s, s', -, -, -, -, e1, e2, -⟩ := (SevenSeenService.lead_look S.tm hp hT hI hF).1.lead β p hp
    rw [Function.update_self] at e2
    have off := SevenMixed.sig_off (Ξ := X) hp.1 (S.tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
    have zero : ∀ {y : ℝ × ℝ} {s : ℝ}, y = onWay β X (signalFor col x β X f) s → y.1 = β → y = (β, X) := fun {y s} h h' => by
      have h3 : β + s * ((signalFor col x β X f).1 - β) = β := by rw [h] at h'; exact h'
      have h4 : s = 0 := by
        rcases mul_eq_zero.1 (add_eq_left.1 h3) with h | h
        · exact h
        · exact absurd (sub_eq_zero.1 h) off
      rw [h, h4]; simp [onWay]
    exact hz ((zero e2 h2).trans (zero e1 h1).symm)

end flat_home

section last_step

open SevenHaltSix (Rim)

variable {k : Fin w.1.n}

/-- **At a last step in the dead phase both leaders are on their base columns.** -/
theorem Dead.home (P : Dead r α c e b b' l l' g k₀ k₁ i a R t) (C : Cast r α c e b b' l l' g a) (Q : Twin e b g k₀ k₁) (hi : Nearest e b' i) (O : Opn r α c e b b' l l' T) (tT : t ≤ T)
    (h : SevenLooseInner.LastStep r α c t) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  have D := C.D
  rcases h with ⟨-, -, h⟩ | ⟨β, p, hp, h1, hl, hG, hz, h2⟩
  · exact h
  · obtain ⟨u, k, F⟩ := P.flat C hi
    exact F.home (P.site C Q) (O.no_wait tT) (no_home_in D P.dn.win.1 P.dn.win.2) hp hG (D.look hl).2.2 h1 h2 hz

/-- **After a last step of the dead phase the state is `Closing`.** -/
theorem Dead.closing (P : Dead r α c e b b' l l' g k₀ k₁ i a R t) (C : Cast r α c e b b' l l' g a) (Q : Twin e b g k₀ k₁) (hi : Nearest e b' i) (O : Opn r α c e b b' l l' T) (tT : t ≤ T)
    (h : SevenLooseInner.LastStep r α c t) : ∃ u k, Crew r α c e b b' l l' g k₀ k₁ u k a ∧ Closing r α c e b b' l l' u (plc r α c t) R t := by
  have D := C.D
  have home := P.home C Q hi O tT h
  obtain ⟨u, k, ⟨hu, hk, lt⟩, au⟩ := P.anchor C hi
  refine ⟨u, k, ⟨C, Q, hu, hk, lt⟩, fun β p hp => ?_, fun β p hp => ⟨(P.dn.high β p hp).1.2, (P.dn.high β p hp).2.2⟩, au, fun f hf => .inl ?_⟩
  · have h0 : offs β (plc r α c t p).1 = 0 := by rw [home β p (hp.lead D t)]; exact SevenRowGroups.offs_base (hp.b0 D)
    exact ⟨h0.ge, P.in0 β p hp h0.ge, fun h => absurd h0 h.ne'⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := P.dn.foll f hf
    exact ⟨⟨h3, h1⟩, h4, h2⟩

end last_step

/-! ## The case of one row: what a look does -/

section one_row

open SevenLastFalls (Views)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- `i` is as near to `β` as each other follower of the colour `a`. -/
def Closest (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (i : Fin n) (β : ℝ) : Prop := ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|

/-- **One look of a follower, with its reason** (`SevenLastFalls.look_read` says only where it goes): `1/4` below the row if it calls the leader of its half and all leaders of
earlier colours are on their rows; `1/4` above if it calls only across; the row if there is nobody to call or a leader of an earlier colour is off its row. -/
theorem look_why (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ Closest x col a i β) ∧
          ∀ β q, Leads x β q → col q < a → (x q).2 = row X (rk (palette col) (col q))) ∨
        (s = 1 / 4 ∧ ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ Closest x col a i β) ∨
        (s = 0 ∧ ((∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row X (rk (palette col) (col q))) ∨
          ∀ β p, Leads x β p → col p = a → Closest x col a i β → (x p).2 = row X (rk (palette col) a)))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      exact ⟨p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun h => q3 (by rw [h]; unfold row; ring),
        fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  have back : ∀ β p, Leads x β p → col p = a → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) →
      Needs n (palette col) W X (x i).1 a β := fun β p hp hc hne hk => by
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q hq hf hqc => ?_, _, mem hpi, home β p hp, hc, fun h => hne ?_⟩
    · rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        by_cases ji : j = i
        · subst ji; exact le_rfl
        · exact hk j ji hf hqc
    · have h : (x p).2 - (x i).2 = row X (rk (palette col) a) := h
      unfold row at h ⊢; linarith
  have low : LowerOff n (palette col) W X a ↔ ∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row (X + (x i).2) (rk (palette col) (col q)) := by
    constructor
    · rintro ⟨β, hβ, q, hq, q1, q2, q3⟩
      rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd q1 (hi β hβ)
      · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
        have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) (col p)) := q3
        exact ⟨β, p, ⟨hβ, wide_of_near q1⟩, q2, fun h => q3 (by rw [h]; unfold row; ring)⟩
    · rintro ⟨β, p, hp, q2, q3⟩
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      refine ⟨β, hp.1, _, mem hpi, h.lead_near hp, q2, fun h => q3 ?_⟩
      have h : (x p).2 - (x i).2 = row X (rk (palette col) (col p)) := h
      unfold row at h ⊢; linarith
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, nL⟩, ⟨-, ⟨⟨β'', hN', hO⟩, ht⟩ | ⟨nO, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨nN, ht⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β'' hN'
    exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β'', p, h1, h2, hO, h3, h4⟩, fun β q hq hc => by_contra fun h => nL (low.2 ⟨β, q, hq, hc, h⟩)⟩⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β' hN
    exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨rfl, β', p, h1, h2, fun h => nO ⟨β', hN, h⟩, h4⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inl (low.1 hL)
    · exact .inr fun β p hp hc hk => by_contra fun h => nN ⟨⟨β, back β p hp hc h hk⟩, hL⟩

end one_row

section one_row_seat

open SevenLastFalls (Views)
open SevenHaltSix (Fit)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β R ρ : ℝ} {p k₀ k₁ i j f g k u : Fin n} {a d : Fin m} {z : ℝ × ℝ}
  (S : Seat x col e b b' g k₀ k₁ u k a R)

include S

/-- Each half has a follower of the colour `a` other than `i`. -/
theorem Seat.half_other (hb : Base n β) (i : Fin n) : ∃ j, j ≠ i ∧ j ≠ g ∧ Foll n (x j).1 ∧ col j = a ∧ Own β (x j).1 := by
  rcases S.base hb with rfl | rfl
  · by_cases h : k₀ = i
    · exact ⟨k₁, h ▸ S.k01, S.n1, S.f1, S.c1, S.o1⟩
    · exact ⟨k₀, h, S.n0, S.f0, S.c0, S.o0⟩
  · by_cases h : u = i
    · exact ⟨k, h ▸ S.ku, S.not_g S.fk S.ok, S.fk, S.ck, S.ok⟩
    · exact ⟨u, h, S.not_g S.fu S.ou, S.fu, S.cu, S.ou⟩

/-- Who is the closest one to a base stands in its half. -/
theorem Seat.own_closest (hb : Base n β) (_ : Foll n (x f).1) (i : Fin n) (h : ∀ j, j ≠ i → Foll n (x j).1 → col j = a → |(x f).1 - β| ≤ |(x j).1 - β|) : Own β (x f).1 := by
  by_contra ho
  obtain ⟨j, h1, -, h2, h3, h4⟩ := S.half_other hb i
  exact absurd (h j h1 h2 h3) (not_le.2 (own_closer hb (S.tm.onCol h2) h4 ho))

theorem Seat.r1 (r2 : rk (palette col) a = 2) : rk (palette col) (col g) = 1 := by
  rcases S.ranks.2 with h | h
  · omega
  · exact h.2

theorem Seat.gap_a (r2 : rk (palette col) a = 2) (hf : Foll n (x f).1) (fg : f ≠ g) : gap col x R f = (x f).2 - (R - 5 / 2) := by
  unfold gap rowOf row; rw [S.one f hf fg, r2]; push_cast; ring

theorem Seat.gap_g (r2 : rk (palette col) a = 2) : gap col x R g = (x g).2 - (R - 3 / 2) := by
  unfold gap rowOf row; rw [S.r1 r2]; push_cast; ring

/-- The leaders whose colour is not `a` are on the row `R - 3/2`. -/
def Placed (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (R : ℝ) : Prop := ∀ β q, Leads x β q → col q ≠ a → (x q).2 = R - 3 / 2

/-- **One look of a follower where the row of `a` is `R - 5/2`**, with its reason: it stays; or it is near `R - 3/2`; or it goes `1/4` below the row of `a`, or on this row. -/
theorem Seat.why (r2 : rk (palette col) a = 2) (hi : Foll n (x i).1) (iu : i ≠ u) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ |(x i).2 - (R - 3 / 2)| ≤ 1 / 4 ∨ (|(x i).2 - (R - 5 / 2)| ≤ 1 / 4 ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ z.2 = (x i).2 + γ * (R - 5 / 2 + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ R - 5 / 2 ∧ Closest x col a i β ∧
          ∀ F, F ≠ i → Foll n (x F).1 → col F = a → Own β (x F).1 → gap col x R F = 0) ∧ Placed x col a R) ∨
        (s = 0 ∧ (¬ Placed x col a R ∨ ∀ β p, Leads x β p → col p = a → Closest x col a i β → (x p).2 = R - 5 / 2)))) := by
  have e2 : row R (rk (palette col) a) = R - 5 / 2 := by unfold row; rw [r2]; push_cast; ring
  have e1 : row R (rk (palette col) (col g)) = R - 3 / 2 := by unfold row; rw [S.r1 r2]; push_cast; ring
  have two : ∀ j, col j = a ∨ row R (rk (palette col) (col j)) = R - 3 / 2 := fun j => (S.two j).imp id fun h => by rw [h, e1]
  rcases look_why S.tm S.even hi hT home with h | ⟨a', X, V, γ, s, b0, b1, hz, H⟩
  · exact .inl h
  obtain rfl := S.level (reads_of_views V) iu
  rcases S.colour V.mem with rfl | rfl
  swap
  · refine .inr (.inl ?_)
    have := V.own.1; rwa [e1] at this
  right; right
  rw [e2] at hz H
  refine ⟨by have := V.own.1; rwa [e2] at this, γ, s, b0, b1, hz, ?_⟩
  have lt : ∀ q, col q < a' ↔ col q ≠ a' := fun q => by
    refine ⟨ne_of_lt, fun h => ?_⟩
    have hq := (S.two q).resolve_left h
    refine lt_of_not_ge fun hle => ?_
    have := rk_lt (mem_palette col q) (lt_of_le_of_ne hle (Ne.symm h))
    rw [r2, hq, S.r1 r2] at this; omega
  rcases H with ⟨h1, ⟨β, p, hp, h2, h3, h4, h5⟩, h6⟩ | ⟨-, β, p, hp, -, h3, h5⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h1, ⟨β, p, hp, h2, h3, h4, h5, fun F Fi hF cF oF => ?_⟩, fun β q hq hc => ?_⟩
    · by_contra h0
      obtain ⟨β', q, hq, -, -, cl, cl'⟩ := (V.others F Fi hF).2 h0
      rw [cF] at cl cl'
      obtain rfl := own_unique hp.1 hq.1 (S.tm.onCol hF) oF (S.own_closest hq.1 hF i cl)
      exact Fi (SevenHaltSix.only_one S.tm S.even hp.1 hF hi (cl' rfl) (h5 F Fi hF cF))
    · exact (h6 β q hq ((lt q).2 hc)).trans ((two q).resolve_left hc)
  · exact absurd (S.own_closest hp.1 hi i h5) h3
  · refine .inr ⟨h1, h2.imp ?_ id⟩
    rintro ⟨β, q, hq, h3, h4⟩ h
    exact h4 ((h β q hq (ne_of_lt h3)).trans ((two q).resolve_left (ne_of_lt h3)).symm)

/-- **The look of a leader in a final phase**, not lower than `R - 3/2`: it stays so high, or a follower of the colour `a` in its half gives the last signal and `g` is on its row. -/
theorem Seat.sent (r2 : rk (palette col) a = 2) (hp : Leads x β p) (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (hd : d ∈ palette col) (hF : InFinal n (palette col) (SevenSeenInside.seenBy col x p d) R) (hi : R - 3 / 2 ≤ (x p).2) (neg : ∀ f, Foll n (x f).1 → f ≠ g → gap col x R f ≤ 0) :
    R - 3 / 2 ≤ z.2 ∨ ∃ F, Foll n (x F).1 ∧ F ≠ g ∧ Own β (x F).1 ∧ gap col x R F = -(1 / 4) ∧ gap col x R g = 0 := by
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun b₁ l₁ h ho => by
    have h0 := SevenRowGroups.ne_zero S.tm.n5 S.even h.1
    unfold Outside at ho
    rw [ite_eq_right h0, home b₁ l₁ h, sub_self, mul_zero] at ho
    exact lt_irrefl _ ho
  obtain ⟨zt, γ, b0, b1, e1, -, hc⟩ := SevenSeenOver.lead_go S.tm S.even hp hT hH hW hin hd hF ⟨u, S.fu, S.eu⟩
  have up : R - 3 / 2 ≤ zt.2 → R - 3 / 2 ≤ z.2 := fun h => by rw [e1, SevenOver.part_snd]; exact mix_ge b0 b1 hi h
  rcases hc with ⟨h | ⟨b₁, l₁, -, -, h⟩, -⟩ | ⟨-, -, ⟨f, hf, hF', h⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
  · exact absurd (home β p hp) h
  · rcases S.two l₁ with h1 | h1
    · exact absurd (S.cu.trans h1.symm) (h u S.fu)
    · exact absurd h1.symm (h g S.fg)
  · by_cases fg : f = g
    · left; apply up; rw [h, fg]; unfold rowOf row; rw [S.r1 r2]; push_cast; linarith
    · rcases hF' with ⟨h1, h2⟩ | ⟨-, h2⟩
      · refine .inr ⟨f, hf, fg, h1, h2, ?_⟩
        by_contra h0
        have ne : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => S.tm.not_foll hp (h ▸ hf)
        have eo : ∀ j, off (palette col) R (x j, col j) = gap col x R j := fun j => by unfold off gap rowOf; rfl
        have := ((hF.1 _ (SevenSeenInside.mem_seenBy (ne hf)) hf).2 (by rw [eo, h2]; norm_num)).1 _ (SevenSeenInside.mem_seenBy (ne S.fg)) S.fg (by rw [eo]; exact h0)
        exact S.cg (this.trans (S.one f hf fg))
      · have := neg f hf fg; rw [h2] at this; norm_num at this
  · left; apply up; rw [h]; exact hi
  · left; apply up; rw [h]; linarith

/-- A follower of the colour `a` that `Fit` allows off its row is below it, in the half of a leader of the colour `a`, and the closest one there. -/
theorem Seat.fit_a (hf : Foll n (x f).1) (fg : f ≠ g) {v : ℝ} (F : Fit col x f v) (h0 : v ≠ 0) : v < 0 ∧ ∃ β p, Leads x β p ∧ col p = a ∧ Own β (x f).1 ∧ Closest x col a f β := by
  obtain ⟨β, p, hp, ⟨-, c1, cl⟩, ht⟩ := F.2 h0
  have c := S.one f hf fg
  have cl' : Closest x col a f β := fun k _ hk hc => cl k hk (hc.trans (c.symm.trans c1))
  have ho := S.own_closest hp.1 hf f cl'
  exact ⟨(ht.resolve_right fun h => h.2 ho).1, β, p, hp, c1.symm.trans c, ho, cl'⟩

end one_row_seat

/-- **One look of a leader that is not lower than `R - 3/2`, in a view that is not good**, above a follower on `R - 5/2`: it stays so high; or it is and goes farther than `2/5` outside;
or both are at `2/5` and it goes down to the other leader. -/
theorem high_look {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {ρ β R : ℝ} {z : ℝ × ℝ} (hn : 5 ≤ n) (hl : Leads x β i) (h0 : β ≠ 0) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ h, WaitX x h) (hH : ¬ ∃ H, HomeX x H) (hS : ¬ Snd col x i) (hf : Inner n (x f).1) (lf : (x f).2 ≤ R - 5 / 2) (hi : R - 3 / 2 ≤ (x i).2) :
    R - 3 / 2 ≤ z.2 ∨ (2 / 5 < offs β (x i).1 ∧ 2 / 5 < offs β z.1) ∨
      (offs β (x i).1 = 2 / 5 ∧ ∃ β' j, β' ≠ β ∧ Leads x β' j ∧ offs β' (x j).1 = 2 / 5 ∧ (x j).2 < R - 3 / 2) := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases lt_or_ge (offs β (x i).1) (2 / 5) with lt | ge
  · obtain ⟨W, ⟨-, hm⟩, h | ⟨h1, -, -⟩ | ⟨-, -, h2⟩⟩ := SevenLooseHalves.break_in hn hl h0 hT lt hH hW hS
    · linarith [hm f hf]
    · left; rw [h1]; exact hi
    · linarith [hm f hf]
  obtain ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  obtain ⟨t, γ, u0, u1, rfl, hc⟩ := SevenLevels.out_look hn hl h0 (by linarith) ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz⟩ hW hH
  rw [SevenOver.part_snd, SevenOver.part_fst]
  rcases hc with ⟨h1, b₁, j, hb, hj, h2, -, rfl⟩ | rfl | ⟨-, h2⟩ | ⟨-, h2, h3⟩ | ⟨h1, h2, -, -⟩
  · rcases lt_or_ge (x j).2 (R - 3 / 2) with h | h
    · exact .inr (.inr ⟨h1, b₁, j, hb, hj, h2, h⟩)
    · exact .inl (mix_ge u0 u1 hi h)
  · left; exact mix_ge u0 u1 hi hi
  · left; rw [h2]; exact mix_ge u0 u1 hi hi
  · left; rw [h2]; exact mix_ge u0 u1 hi hi
  · right; left
    have h3 := lt_of_le_of_ne ge (Ne.symm h1)
    refine ⟨h3, ?_⟩
    rw [h2, sub_self, mul_zero, add_zero]; exact h3

/-- **One look of a leader farther than `2/5` outside**: it stays there, or it is lower than all followers. -/
theorem far_look {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {ρ β : ℝ} {z : ℝ × ℝ} (hn : 5 ≤ n) (hl : Leads x β i) (h0 : β ≠ 0) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ h, WaitX x h) (hH : ¬ ∃ H, HomeX x H) (hf : Inner n (x f).1) (hi : 2 / 5 < offs β (x i).1) : 2 / 5 < offs β z.1 ∨ (x i).2 < (x f).2 := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  obtain ⟨t, γ, u0, u1, rfl, hc⟩ := SevenLevels.out_look hn hl h0 (by linarith) ⟨Q, σ, β', s, hσ, hQ, hs, b0, b1, hz⟩ hW hH
  have go : 2 / 5 < offs β t.1 → 2 / 5 < offs β (partWay (x i) t γ).1 := fun h => by
    rw [SevenOver.part_fst, SevenReturns.offs_mix h0]
    have := mix_lt u0 u1 (neg_lt_neg hi) (neg_lt_neg h); linarith
  rcases hc with ⟨h1, -⟩ | rfl | ⟨h2, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, h2, -, -⟩
  · exact absurd h1 hi.ne'
  · exact .inl (go hi)
  · left; apply go; rw [h2]; norm_num
  · right; have := h3 f hf; linarith
  · left; apply go; rw [h2]; exact hi

/-! ## The case of one row: the run -/

section row_run

open SevenHaltSix (Fit Rim)

variable {k f F j : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

/-- `F` is the closest follower of the half of `β` that is not `g`. -/
def Fst (e : Fin w.1.n ≃ Fin w.1.n) (g : Fin w.1.n) (β : ℝ) (F : Fin w.1.n) : Prop := Half e β F ∧ F ≠ g ∧ ∀ k, Half e β k → k ≠ g → away e β F ≤ away e β k

theorem fst_ex (h : ∃ k, Half e β k ∧ k ≠ g) : ∃ F, Fst e g β F := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨F, hF, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun k => Half e β k ∧ k ≠ g) (away e β) ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF hm
  exact ⟨F, hF.1, hF.2, fun k h1 h2 => hm k ⟨h1, h2⟩⟩

/-- Place and target of the leader `p` are not lower than `R - 3/2`, or farther than `2/5` outside. -/
def Hi (r : SepERun (axesAt δ) program w.1 w.junk) (α c R β : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (R - 3 / 2 ≤ (plc r α c t p).2 ∧ R - 3 / 2 ≤ (tgt r α c t p).2) ∨ (2 / 5 < offs β (plc r α c t p).1 ∧ 2 / 5 < offs β (tgt r α c t p).1)

/-- `F` rests `1/4` below the row `R - 5/2`. -/
def Dip (r : SepERun (axesAt δ) program w.1 w.junk) (α c R : ℝ) (F : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t F).2 = R - 5 / 2 - 1 / 4 ∧ (tgt r α c t F).2 = R - 5 / 2 - 1 / 4

/-- A leader is outside, and it is lower than `R - 5/2` with its target, or a follower is at rest `1/4` below the row.  This lasts. -/
def Sunken (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∃ β p, Led b b' l l' β p ∧ 0 < offs β (plc r α c t p).1 ∧ (((plc r α c t p).2 < R - 5 / 2 ∧ (tgt r α c t p).2 < R - 5 / 2) ∨ ∃ F, Fol e F ∧ Dip r α c R F t)

/-- What is asked of `g` while the leader of its half has been sent down. -/
def Abides (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (R : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  Set2 r α c x₀ R g t ∨ (R - 5 / 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2) ∨ ((plc r α c t g).2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ R - 5 / 2)

/-- **The stage of a leader `p`** with base `β`: it is high; or it is sent to the row `R - 5/2` by its caller, which rests at its signal; or it is not above the row, and the
caller goes back to the row. -/
def Stage (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (g : Fin w.1.n) (a : Fin w.1.m) (R β : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (Hi r α c R β p t ∧ ∀ F, Fst e g β F → w.1.col p = a → (tgt r α c t F).2 ≤ (plc r α c t F).2) ∨ (w.1.col p = a ∧ ∀ F, Fst e g β F → Dip r α c R F t) ∨
    (w.1.col p = a ∧ (plc r α c t p).2 ≤ R - 5 / 2 ∧ ∀ F, Fst e g β F → (plc r α c t F).2 ≤ (tgt r α c t F).2 ∧ (tgt r α c t F).2 ≤ R - 5 / 2)

/-- Each leader whose colour is not `a` rests on the row `R - 3/2`, or is outside. -/
def Seated (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop :=
  ∀ β q, Led b b' l l' β q → w.1.col q ≠ a → ((plc r α c t q).2 = R - 3 / 2 ∧ (tgt r α c t q).2 = R - 3 / 2) ∨ 0 < offs β (plc r α c t q).1

/-- **What holds after the last step where the row of `a` is `R - 5/2`.** -/
structure Rows (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (x₀ : Fin w.1.n → ℝ × ℝ)
    (R : ℝ) (t : ℕ) : Prop where
  fall : ∀ β p, Led b b' l l' β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∨ (R - 1 / 3 ≤ (plc r α c t p).2 ∧ R - 1 / 3 ≤ (tgt r α c t p).2)
  stage : ∀ β p, Led b b' l l' β p → Stage r α c e g a R β p t
  seated : (∃ f, Fol e f ∧ f ≠ g ∧ ((plc r α c t f).2 < R - 5 / 2 ∨ (tgt r α c t f).2 < R - 5 / 2)) → Seated r α c b b' l l' a R t
  kept : Hi r α c R b l t ∨ Abides r α c x₀ R g t

/-- No leader is on the home line to `R - 5/2` or lower with its target lower. -/
def Afloat (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∀ β p, Led b b' l l' β p → SevenLastMono.Below β (R - 5 / 2) (plc r α c t p) → ¬ SevenLastMono.Under β (R - 5 / 2) (tgt r α c t p)

include K in
theorem Crew.row_a (r2 : rk (palette w.1.col) a = 2) (hf : Fol e f) (fg : f ≠ g) : rowOf w.1.col R f = R - 5 / 2 := by
  unfold rowOf row; rw [K.C.one f hf fg, r2]; push_cast; ring

include K in
theorem Crew.row_g (r2 : rk (palette w.1.col) a = 2) : rowOf w.1.col R g = R - 3 / 2 ∧ rk (palette w.1.col) (w.1.col g) = 1 := by
  have h : rk (palette w.1.col) (w.1.col g) = 1 := by
    rcases (SevenLastBadInside.ranks K.C.cg K.C.two K.C.mem).2 with h | h
    · omega
    · exact h.2
  refine ⟨?_, h⟩
  unfold rowOf row; rw [h]; push_cast; ring

include K in
/-- Heights of a follower of the colour `a`, place and target. -/
theorem Closing.near (I : Closing r α c e b b' l l' u x₀ R t) (r2 : rk (palette w.1.col) a = 2) (hf : Fol e f) (fg : f ≠ g) :
    ((plc r α c t f).2 = R - 5 / 2 ∧ (tgt r α c t f).2 = R - 5 / 2) ∨ (Fit w.1.col x₀ f ((plc r α c t f).2 - (R - 5 / 2)) ∧ Fit w.1.col x₀ f ((tgt r α c t f).2 - (R - 5 / 2))) := by
  have e1 := K.row_a (R := R) r2 hf fg
  rcases I.cls f hf with ⟨⟨h1, h2⟩, h3, h4⟩ | h | ⟨r1, -⟩
  · rw [e1] at h2 h4
    exact .inl ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩
  · unfold Set2 at h; rw [e1] at h; exact .inr h
  · rw [K.C.one f hf fg] at r1; omega

include K in
theorem Closing.near_le (I : Closing r α c e b b' l l' u x₀ R t) (r2 : rk (palette w.1.col) a = 2) (hf : Fol e f) (fg : f ≠ g) :
    |(plc r α c t f).2 - (R - 5 / 2)| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - (R - 5 / 2)| ≤ 1 / 4 := by
  rcases I.near K r2 hf fg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, sub_self, abs_zero]; norm_num
  · exact ⟨h1.1, h2.1⟩

include K in
/-- **One event of a follower** other than `u`. -/
theorem Closing.step (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (r2 : rk (palette w.1.col) a = 2) (hf : Fol e f)
    (fu : f ≠ u) : (∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) ∧ tgt r α c (t + 1) f = tgt r α c t f) ∨
      ((plc r α c (t + 1) f = plc r α c t f ∧ tgt r α c t f = plc r α c t f) ∧ (tgt r α c (t + 1) f = plc r α c t f ∨
        ((offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧ ((|(plc r α c t f).2 - (R - 3 / 2)| ≤ 1 / 4 ∧ (f = g → Set2 r α c x₀ R g (t + 1))) ∨
          (|(plc r α c t f).2 - (R - 5 / 2)| ≤ 1 / 4 ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (tgt r α c (t + 1) f).2 = (plc r α c t f).2 + γ * (R - 5 / 2 + s - (plc r α c t f).2) ∧
            ((s = -(1 / 4) ∧ (∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ Own β (plc r α c t f).1 ∧ (plc r α c t p).2 ≠ R - 5 / 2 ∧ Closest (plc r α c t) w.1.col a f β ∧
                ∀ F, F ≠ f → Foll w.1.n (plc r α c t F).1 → w.1.col F = a → Own β (plc r α c t F).1 → gap w.1.col (plc r α c t) R F = 0) ∧ Placed (plc r α c t) w.1.col a R) ∨
              (s = 0 ∧ (¬ Placed (plc r α c t) w.1.col a R ∨
                ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → Closest (plc r α c t) w.1.col a f β → (plc r α c t p).2 = R - 5 / 2)))))))) := by
  have D := K.C.D
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, hT⟩
  · exact .inl ⟨γ, b0, b1, by rw [e1, SevenOver.part_snd], e2⟩
  refine .inr ⟨⟨by rw [e2], e0⟩, ?_⟩
  have ii := foll_of K.C hf t
  by_cases hout : ∃ β p, Led b b' l l' β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, ho⟩ := hout
    exact .inl (SevenLastMono.out_stay O tT ii hT (hp.lead D t) ho)
  push Not at hout
  have z1 := le_antisymm (hout b l (.inl ⟨rfl, rfl⟩)) (I.rim b l (.inl ⟨rfl, rfl⟩)).1
  have z2 := le_antisymm (hout b' l' (.inr ⟨rfl, rfl⟩)) (I.rim b' l' (.inr ⟨rfl, rfl⟩)).1
  obtain ⟨tm, home⟩ := crew_team D z1 z2
  have S := I.seat K h₀ z1 z2
  rcases S.why r2 ii.foll fu hT home with h | h | h
  · exact .inl h
  · by_cases fg : f = g
    · subst fg
      rcases S.foll ii.foll hT home (by unfold gap; exact (I.bounds K hf).1.2) with h1 | ⟨h1, h2, -⟩ | ⟨-, ⟨-, h1⟩, -⟩
      · exact .inl h1
      · exact .inr ⟨⟨z1, z2⟩, .inl ⟨h, fun _ => ⟨by rw [e2]; exact h1.same tm h₀, h2.same tm h₀⟩⟩⟩
      · rw [S.gap_g r2] at h1
        have := (abs_le.1 h).1; linarith
    · exact .inr ⟨⟨z1, z2⟩, .inl ⟨h, fun h => absurd h fg⟩⟩
  · exact .inr ⟨⟨z1, z2⟩, .inr h⟩

include K in
/-- The closest follower of a half, in the places. -/
theorem Fst.at (hF : Fst e g β F) (hp : Led b b' l l' β p) (S : Seat (plc r α c t) w.1.col e b b' g k₀ k₁ u k a R) :
    Foll w.1.n (plc r α c t F).1 ∧ Own β (plc r α c t F).1 ∧ Closest (plc r α c t) w.1.col a F β := by
  have D := K.C.D
  have hb := (hp.lead D t).1
  obtain ⟨h1, h2, h3⟩ := of_half D.n5 (D.cells t) hF.1
  refine ⟨h1.foll, h2, fun j _ hj cj => ?_⟩
  by_cases ho : Own β (plc r α c t j).1
  · have hj' : Half e β j := half_of D.n5 (D.cells t) S.tm hj ho
    obtain ⟨-, -, h4⟩ := of_half D.n5 (D.cells t) hj'
    rw [h3, h4]
    exact hF.2.2 j hj' fun h => K.C.cg (h ▸ cj)
  · exact (own_closer hb (S.tm.onCol h1.foll) h2 ho).le

include K in
/-- Who else is closest is `F`. -/
theorem Fst.eq (hF : Fst e g β F) (hp : Led b b' l l' β p) (S : Seat (plc r α c t) w.1.col e b b' g k₀ k₁ u k a R) (hf : Foll w.1.n (plc r α c t f).1) (fg : f ≠ g)
    (cl : Closest (plc r α c t) w.1.col a f β) : f = F := by
  by_contra h
  obtain ⟨h1, h2, h3⟩ := hF.at K hp S
  exact h (SevenHaltSix.only_one S.tm S.even (hp.lead K.C.D t).1 hf h1 (cl F (Ne.symm h) h1 (S.one F h1 hF.2.1)) (h3 f h hf (S.one f hf fg)))

include K in
/-- The leader of the colour `a` that a follower of its half calls. -/
theorem Fst.lead (hF : Fst e g β F) (hp : Led b b' l l' β p) (S : Seat (plc r α c t) w.1.col e b b' g k₀ k₁ u k a R) (hq : Leads (plc r α c t) β' j)
    (ho : Own β' (plc r α c t F).1) : β' = β ∧ j = p := by
  obtain ⟨h1, h2, -⟩ := hF.at K hp S
  have h := hp.lead K.C.D t
  obtain rfl := own_unique hq.1 h.1 (S.tm.onCol h1) ho h2
  exact ⟨rfl, S.tm.lead_one hq h⟩

end row_run

section row_step

open SevenHaltSix (Fit Rim)

variable {k f F j : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

include K in
theorem Fst.ne_u (hF : Fst e g β F) (hp : Led b b' l l' β p) : F ≠ u := by
  rintro rfl
  have D := K.C.D
  have two : ∀ {f}, Half e b f → Half e b' f → False := fun {f} h h' => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (SevenRowGroups.on_col f) h.2 h'.2)
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact two hF.1 K.hu
  · exact absurd (hF.2.2 k K.hk fun h => two (h ▸ K.C.hg) K.hk) (not_le.2 K.lt)

theorem Seated.placed (H : Seated r α c b b' l l' a R t) (D : Duo r α c e b b' l l') (z1 : offs b (plc r α c t l).1 = 0) (z2 : offs b' (plc r α c t l').1 = 0) :
    Placed (plc r α c t) w.1.col a R := fun β q hq hc => by
  rcases H β q (D.third hq) hc with h | h
  · exact h.1
  · exfalso
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.ne' z1
    · exact h.ne' z2

include K in
/-- **One event of the closest follower of a half**, whose leader `p` has the colour `a`. -/
theorem Rows.caller (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (r2 : rk (palette w.1.col) a = 2)
    (W : Rows r α c e b b' l l' g a x₀ R t) (hp : Led b b' l l' β p) (hF : Fst e g β F) (cp : w.1.col p = a) :
    ((tgt r α c t F).2 ≤ (plc r α c t F).2 → (offs β (plc r α c t p).1 = 0 → (plc r α c t p).2 ≠ R - 5 / 2) → (tgt r α c (t + 1) F).2 ≤ (plc r α c (t + 1) F).2) ∧
    (Dip r α c R F t → Dip r α c R F (t + 1) ∨ ((plc r α c t p).2 = R - 5 / 2 ∧ (plc r α c (t + 1) F).2 ≤ (tgt r α c (t + 1) F).2 ∧ (tgt r α c (t + 1) F).2 ≤ R - 5 / 2)) ∧
    ((plc r α c t F).2 ≤ (tgt r α c t F).2 ∧ (tgt r α c t F).2 ≤ R - 5 / 2 → (plc r α c t p).2 = R - 5 / 2 →
      (plc r α c (t + 1) F).2 ≤ (tgt r α c (t + 1) F).2 ∧ (tgt r α c (t + 1) F).2 ≤ R - 5 / 2) := by
  have D := K.C.D
  have hf : Fol e F := hF.1.1
  obtain ⟨n1, n2⟩ := I.near_le K r2 hf hF.2.1
  rcases I.step K O tT h₀ r2 hf (hF.ne_u K hp) with ⟨γ, b0, b1, e1, e2⟩ | ⟨⟨e1, e0⟩, h | ⟨⟨z1, z2⟩, ⟨h, -⟩ | ⟨-, γ, s, b0, b1, hz, hs⟩⟩⟩
  · rw [e2, e1]
    refine ⟨fun h _ => mix_ge b0 b1 h le_rfl, fun ⟨h1, h2⟩ => .inl ⟨by rw [e1, h1, h2]; ring, by rw [e2]; exact h2⟩, fun ⟨h1, h2⟩ _ => ⟨mix_le b0 b1 h1 le_rfl, h2⟩⟩
  · rw [h, e1]
    refine ⟨fun _ _ => le_rfl, fun ⟨h1, _⟩ => .inl ⟨by rw [e1]; exact h1, by rw [h]; exact h1⟩, fun ⟨h1, h2⟩ _ => ⟨le_rfl, h1.trans h2⟩⟩
  · exfalso
    have h1 := (abs_le.1 h).1
    have h2 := (abs_le.1 n1).2
    linarith
  obtain ⟨tm, home⟩ := crew_team D z1 z2
  have S := I.seat K h₀ z1 z2
  obtain ⟨f1, f2, f3⟩ := hF.at K hp S
  have hl := hp.lead D t
  have pl : ((plc r α c t F).2 < R - 5 / 2 ∨ (tgt r α c t F).2 < R - 5 / 2) → Placed (plc r α c t) w.1.col a R := fun h => (W.seated ⟨F, hf, hF.2.1, h⟩).placed D z1 z2
  have n3 := (abs_le.1 n1).1
  rw [e1, hz, e0]
  rcases hs with ⟨rfl, ⟨β', q, hq, -, h2, h3, -⟩, -⟩ | ⟨rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := hF.lead K hp S hq h2
    refine ⟨fun _ _ => ?_, fun ⟨h1, _⟩ => .inl ⟨by rw [e1]; exact h1, ?_⟩, fun _ h => absurd h h3⟩
    · have := mul_nonneg b0 (show 0 ≤ (plc r α c t F).2 - (R - 5 / 2 + -(1 / 4)) by linarith)
      linarith
    · rw [hz, h1]; ring
  · have at' : (plc r α c t F).2 < R - 5 / 2 → (plc r α c t p).2 = R - 5 / 2 := fun h1 => h.resolve_left (fun h => h (pl (.inl h1))) β p hl cp f3
    have go : (plc r α c t F).2 ≤ R - 5 / 2 → (plc r α c t F).2 ≤ (plc r α c t F).2 + γ * (R - 5 / 2 + 0 - (plc r α c t F).2) ∧
        (plc r α c t F).2 + γ * (R - 5 / 2 + 0 - (plc r α c t F).2) ≤ R - 5 / 2 := fun h1 =>
      ⟨mix_ge b0 b1 le_rfl (by linarith), mix_le b0 b1 h1 (by linarith)⟩
    refine ⟨fun _ h3 => ?_, fun ⟨h1, _⟩ => .inr ?_, fun ⟨_, h2⟩ _ => ?_⟩
    · exact mix_le b0 b1 le_rfl (by have := not_lt.1 fun h1 => h3 (by rw [home β p hl]; exact SevenRowGroups.offs_base (hp.b0 D)) (at' h1); linarith)
    · exact ⟨at' (by rw [h1]; linarith), go (by rw [h1]; linarith)⟩
    · exact go h2

include K in
/-- **One event of `g`** while its old target is as `Abides` says, and its leader is placed or called by another. -/
theorem Rows.keeps (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (r2 : rk (palette w.1.col) a = 2)
    (A : Abides r α c x₀ R g t) (hB : (plc r α c t l).2 = R - 5 / 2 ∨ ∃ F, Fst e g b F ∧ (plc r α c t F).2 ≠ R - 5 / 2) : Abides r α c x₀ R g (t + 1) := by
  have D := K.C.D
  obtain ⟨rg, -⟩ := K.row_g (R := R) r2
  rcases I.step K O tT h₀ r2 K.C.hg.1 (Ne.symm K.ug) with ⟨γ, b0, b1, e1, e2⟩ | ⟨⟨e1, e0⟩, h | ⟨⟨z1, z2⟩, ⟨-, h⟩ | ⟨hn, γ, s, b0, b1, hz, hs⟩⟩⟩
  · unfold Abides Set2 at *
    rw [e2, e1]
    rcases A with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨?_, h2⟩
      have := h1.mix h2 b0 b1
      convert this using 1; ring
    · exact .inr (.inl ⟨h1, mix_ge b0 b1 h2 le_rfl⟩)
    · exact .inr (.inr ⟨mix_le b0 b1 h1 le_rfl, h2⟩)
  · unfold Abides Set2 at *
    rw [e0] at A
    rw [e1, h]; exact A
  · exact .inl (h rfl)
  obtain ⟨tm, home⟩ := crew_team D z1 z2
  have S := I.seat K h₀ z1 z2
  rcases hs with ⟨-, ⟨β, p, hp, cp, h2, h3, -, h4⟩, -⟩ | ⟨rfl, -⟩
  · exfalso
    obtain rfl := own_unique hp.1 S.hb (S.tm.onCol S.fg) h2 S.og
    obtain rfl := tm.lead_one hp (D.lead t)
    rcases hB with h | ⟨F, hF, h⟩
    · exact h3 h
    · obtain ⟨f1, f2, -⟩ := hF.at K (.inl ⟨rfl, rfl⟩) S
      have := h4 F hF.2.1 f1 (S.one F f1 hF.2.1) f2
      rw [S.gap_a r2 f1 hF.2.1] at this
      exact h (by linarith)
  · unfold Abides at A ⊢
    rw [e1, hz]
    rw [e0] at A
    rcases A with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · exfalso
      have h1 := (abs_le.1 h1.1).1
      have h2 := (abs_le.1 hn).2
      rw [rg] at h1; linarith
    · exact .inr (.inl ⟨mix_ge b0 b1 h1 (by linarith), mix_le b0 b1 le_rfl (by linarith)⟩)
    · exact .inr (.inr ⟨mix_ge b0 b1 le_rfl (by linarith), mix_le b0 b1 h1 (by linarith)⟩)

/-- A leader with its target not under the home line that is not above the row rests on the row. -/
theorem Afloat.rest (Y : Afloat r α c b b' l l' R t) (I : Closing r α c e b b' l l' u x₀ R t) (W : Rows r α c e b b' l l' g a x₀ R t) (hp : Led b b' l l' β p)
    (h : (plc r α c t p).2 ≤ R - 5 / 2) : (offs β (plc r α c t p).1 = 0 ∧ offs β (tgt r α c t p).1 = 0) ∧ (plc r α c t p).2 = R - 5 / 2 ∧ (tgt r α c t p).2 = R - 5 / 2 := by
  obtain ⟨R1, R2, R3⟩ := I.rim β p hp
  have h1 : (tgt r α c t p).2 ≤ (plc r α c t p).2 := (W.fall β p hp).resolve_right fun h1 => by linarith [h1.1]
  have h2 := Y β p hp (by unfold SevenLastMono.Below; have := le_min R1 (show (0 : ℝ) ≤ 2 / 5 by norm_num); linarith)
  have h3 : ¬ (tgt r α c t p).2 < R - 5 / 2 + min (offs β (tgt r α c t p).1) (2 / 5) / 4 := fun h => h2 (.inl h)
  have h4 : offs β (tgt r α c t p).1 = 0 := by
    refine le_antisymm (not_lt.1 fun h5 => h3 ?_) R2
    have := lt_min h5 (show (0 : ℝ) < 2 / 5 by norm_num); linarith
  rw [h4, min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5)] at h3
  exact ⟨⟨le_antisymm (not_lt.1 fun h5 => (R3 h5).ne' h4) R1, h4⟩, by linarith, by linarith⟩

include K in
/-- A look of a leader does not go up. -/
theorem Closing.lead_down (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (Y : Split r α c e a R t) (hp : Led b b' l l' β p)
    (hl : r.Looks t p) : (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := by
  have D := K.C.D
  have nh := I.no_home K Y
  by_cases G : Snd w.1.col (plc r α c t) p
  · obtain ⟨⟨z1, z2⟩, d, hd, hF⟩ := I.good K h₀ Y hp G
    obtain ⟨tm, home⟩ := crew_team D z1 z2
    exact ((I.seat K h₀ z1 z2).lead (hp.lead D t) home (D.look hl).2.2 (O.no_wait tT) hd hF).2
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (D.symm.bad_mono hl ⟨nh, G⟩).2
    · exact (D.bad_mono hl ⟨nh, G⟩).2

include K in
/-- **A look of a leader that is not lower than `R - 3/2`.** -/
theorem Rows.high (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (Y : Split r α c e a R t)
    (r2 : rk (palette w.1.col) a = 2) (hp : Led b b' l l' β p) (hl : r.Looks t p) (hi : R - 3 / 2 ≤ (plc r α c t p).2) :
    R - 3 / 2 ≤ (tgt r α c (t + 1) p).2 ∨ (2 / 5 < offs β (plc r α c t p).1 ∧ 2 / 5 < offs β (tgt r α c (t + 1) p).1) ∨
      (w.1.col p = a ∧ (plc r α c t g).2 = R - 3 / 2 ∧ ∀ F, Fst e g β F → (plc r α c t F).2 = R - 5 / 2 - 1 / 4) ∨
      (offs β (plc r α c t p).1 = 2 / 5 ∧ ∃ β' j, Led b b' l l' β' j ∧ offs β' (plc r α c t j).1 = 2 / 5 ∧ (plc r α c t j).2 < R - 3 / 2) := by
  have D := K.C.D
  have nh := I.no_home K Y
  have hT := (D.look hl).2.2
  by_cases G : Snd w.1.col (plc r α c t) p
  · obtain ⟨⟨z1, z2⟩, d, hd, hF⟩ := I.good K h₀ Y hp G
    obtain ⟨tm, home⟩ := crew_team D z1 z2
    have S := I.seat K h₀ z1 z2
    have nr : ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ g → gap w.1.col (plc r α c t) R f = 0 ∨ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) R f) := fun f hf fg => by
      rw [S.gap_a r2 hf fg]
      rcases I.near K r2 ((fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)) fg with ⟨h, -⟩ | ⟨h, -⟩
      · left; rw [h, sub_self]
      · exact .inr (h.same h₀ tm)
    rcases S.sent r2 (hp.lead D t) home hT (O.no_wait tT) nh hd hF hi (fun f hf fg => by
        rcases nr f hf fg with h | h
        · exact h.le
        · by_contra h0
          exact h0 (S.fit_a hf fg h fun h => h0 h.le).1.le) with h | ⟨F, f1, fg, f2, f3, f4⟩
    · exact .inl h
    · obtain ⟨-, β', q, hq, cq, oq, cl⟩ := S.fit_a f1 fg ((nr F f1 fg).resolve_left (by rw [f3]; norm_num)) (by rw [f3]; norm_num)
      have hp' := hp.lead D t
      obtain rfl := own_unique hq.1 hp'.1 (tm.onCol f1) oq f2
      obtain rfl := tm.lead_one hq hp'
      rw [S.gap_g r2] at f4
      rw [S.gap_a r2 f1 fg] at f3
      refine .inr (.inr (.inl ⟨cq, by linarith, fun F' hF' => ?_⟩))
      rw [← hF'.eq K hp S f1 fg cl]; linarith
  · have uY : (plc r α c t u).2 ≤ R - 5 / 2 := by rw [I.au.1, K.row_a r2 K.hu.1 K.ug]
    rcases high_look D.n5 (hp.lead D t) (hp.b0 D) hT (O.no_wait tT) nh G (foll_of K.C K.hu.1 t) uY hi with h | h | ⟨h, β', j, -, hj, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨h, β', j, D.third hj, h1, h2⟩))

end row_step

section row_next

open SevenHaltSix (Fit Rim)

variable {k f F j : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

include K in
theorem Crew.fst (hp : Led b b' l l' β p) : ∃ F, Fst e g β F := by
  have two : ∀ {f}, Half e b f → Half e b' f → False := fun {f} h h' =>
    K.C.D.ne (own_unique (K.C.D.lead 0).1 (K.C.D.lead' 0).1 (SevenRowGroups.on_col f) h.2 h'.2)
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fst_ex ⟨k₀, K.Q.h0, K.Q.n0⟩
  · exact fst_ex ⟨u, K.hu, fun h => two K.C.hg (h ▸ K.hu)⟩

include K in
theorem Sunken.next (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e)
    (Y : Split r α c e a R t) (G : Sunken r α c e b b' l l' R t) : Sunken r α c e b b' l l' R (t + 1) := by
  have D := K.C.D
  obtain ⟨β, p, hp, ho, h⟩ := G
  have R3 := (I.rim β p hp).2.2 ho
  have low : ∀ {A x y γ : ℝ}, 0 ≤ γ → γ ≤ 1 → x < A → y < A → x + γ * (y - x) < A := fun b0 b1 h1 h2 => mix_lt b0 b1 h1 h2
  refine ⟨β, p, hp, ?_, h.imp ?_ ?_⟩
  · rcases D.one t p with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix (hp.b0 D)]
      have := low b0 b1 (neg_neg_of_pos ho) (neg_neg_of_pos R3); linarith
    · rw [e2]; exact ho
  · rintro ⟨h1, h2⟩
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2, e1, SevenOver.part_snd]; exact ⟨low b0 b1 h1 h2, h2⟩
    · rw [e2]; exact ⟨h1, (I.lead_down K O tT h₀ Y hp hl).trans_lt h1⟩
  · rintro ⟨F, hF, h1, h2⟩
    refine ⟨F, hF, ?_⟩
    unfold Dip
    rcases D.one t F with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
    · rw [e2, e1, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e2, SevenLastMono.out_stay O tT (foll_of K.C hF t) hT (hp.lead D t) ho]; exact ⟨h1, h1⟩

include K in
/-- One event of a high leader. -/
theorem Hi.next (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (Y : Split r α c e a R t)
    (r2 : rk (palette w.1.col) a = 2) (A : Afloat r α c b b' l l' R t) (W : Rows r α c e b b' l l' g a x₀ R t) (nG : ¬ Sunken r α c e b b' l l' R t)
    (nG' : ¬ Sunken r α c e b b' l l' R (t + 1)) (hp : Led b b' l l' β p) (H : Hi r α c R β p t) :
    Hi r α c R β p (t + 1) ∨ (w.1.col p = a ∧ R - 3 / 2 ≤ (plc r α c t p).2 ∧ (plc r α c t g).2 = R - 3 / 2 ∧ ∀ F, Fst e g β F → (plc r α c t F).2 = R - 5 / 2 - 1 / 4) := by
  have D := K.C.D
  have b0' := hp.b0 D
  unfold Hi at H ⊢
  rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, hT⟩
  · left
    rw [e2, e1, SevenOver.part_snd, SevenOver.part_fst, SevenReturns.offs_mix b0']
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨mix_ge b0 b1 h1 h2, h2⟩
    · refine .inr ⟨?_, h2⟩
      have := mix_lt b0 b1 (neg_lt_neg h1) (neg_lt_neg h2); linarith
  rw [e2]
  rcases H with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases Rows.high K O tT I h₀ Y r2 hp hl h1 with h | h | h | ⟨-, β', j, hj, h2, h3⟩
    · exact .inl (.inl ⟨h1, h⟩)
    · exact .inl (.inr h)
    · exact .inr ⟨h.1, h1, h.2⟩
    · exfalso
      rcases W.stage β' j hj with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact absurd h (not_le.2 h3)
      · exact h.ne' h2
      · obtain ⟨F, hF⟩ := K.fst hj
        exact nG ⟨β', j, hj, by rw [h2]; norm_num, .inr ⟨F, hF.1.1, h F hF⟩⟩
      · have := (A.rest I W hj h).1.1
        rw [h2] at this; norm_num at this
  · rcases far_look D.n5 (hp.lead D t) b0' hT (O.no_wait tT) (I.no_home K Y) (foll_of K.C K.hu.1 t) h1 with h | h
    · exact .inl (.inr ⟨h1, h⟩)
    · exfalso
      rw [I.au.1, K.row_a r2 K.hu.1 K.ug] at h
      refine nG' ⟨β, p, hp, by rw [e2]; linarith, .inl ⟨by rw [e2]; exact h, (I.lead_down K O tT h₀ Y hp hl).trans_lt h⟩⟩

include K in
/-- **One event after the last step where the row of `a` is `R - 5/2`.** -/
theorem Rows.next (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (I : Closing r α c e b b' l l' u x₀ R t) (I' : Closing r α c e b b' l l' u x₀ R (t + 1)) (h₀ : Team x₀ w.1.col e)
    (Y : Split r α c e a R t) (r2 : rk (palette w.1.col) a = 2) (A : Afloat r α c b b' l l' R t) (W : Rows r α c e b b' l l' g a x₀ R t) (nG : ¬ Sunken r α c e b b' l l' R t)
    (nG' : ¬ Sunken r α c e b b' l l' R (t + 1)) : Rows r α c e b b' l l' g a x₀ R (t + 1) := by
  have D := K.C.D
  have hi := fun {β p} (hp : Led b b' l l' β p) (H : Hi r α c R β p t) => H.next K O tT I h₀ Y r2 A W nG nG' hp
  have keep : ∀ {β p}, Led b b' l l' β p → (plc r α c t p).2 ≤ R - 5 / 2 → (plc r α c (t + 1) p).2 ≤ R - 5 / 2 := fun {β p} hp h => by
    obtain ⟨-, h1, h2⟩ := A.rest I W hp h
    rcases D.one t p with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · rw [e1, SevenOver.part_snd, h1, h2]; linarith
    · rw [e2]; exact h
  refine ⟨fun β p hp => ?_, fun β p hp => ?_, fun hx => ?_, ?_⟩
  · -- `fall`
    rcases D.one t p with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2, e1, SevenOver.part_snd]
      rcases W.fall β p hp with h | ⟨h1, h2⟩
      · exact .inl (mix_ge b0 b1 h le_rfl)
      · exact .inr ⟨mix_ge b0 b1 h1 h2, h2⟩
    · rw [e2]; exact .inl (I.lead_down K O tT h₀ Y hp hl)
  · -- `stage`
    rcases W.stage β p hp with ⟨H, h⟩ | ⟨cp, h⟩ | ⟨cp, h1, h⟩
    · have ne : offs β (plc r α c t p).1 = 0 → (plc r α c t p).2 ≠ R - 5 / 2 := fun h0 h1 => by
        rcases H with ⟨h2, -⟩ | ⟨h2, -⟩
        · linarith
        · rw [h0] at h2; norm_num at h2
      rcases hi hp H with H' | ⟨cp, h1, -, h3⟩
      · exact .inl ⟨H', fun F hF cp => (W.caller K O tT I h₀ r2 hp hF cp).1 (h F hF cp) ne⟩
      · refine .inr (.inl ⟨cp, fun F hF => ((W.caller K O tT I h₀ r2 hp hF cp).2.1 ⟨h3 F hF, ?_⟩).resolve_right fun h => by linarith [h.1]⟩)
        have h4 := h F hF cp
        rw [h3 F hF] at h4
        have := (abs_le.1 (I.near_le K r2 hF.1.1 hF.2.1).2).1
        exact le_antisymm h4 (by linarith)
    · by_cases h1 : (plc r α c t p).2 = R - 5 / 2
      · refine .inr (.inr ⟨cp, keep hp h1.le, fun F hF => ?_⟩)
        rcases (W.caller K O tT I h₀ r2 hp hF cp).2.1 (h F hF) with ⟨h2, h3⟩ | h2
        · rw [h2, h3]; exact ⟨le_rfl, by linarith⟩
        · exact h2.2
      · exact .inr (.inl ⟨cp, fun F hF => ((W.caller K O tT I h₀ r2 hp hF cp).2.1 (h F hF)).resolve_right fun h => h1 h.1⟩)
    · exact .inr (.inr ⟨cp, keep hp h1, fun F hF => (W.caller K O tT I h₀ r2 hp hF cp).2.2 (h F hF) (A.rest I W hp h1).2.1⟩)
  · -- `seated`
    have H : Seated r α c b b' l l' a R t := by
      by_cases h : ∃ f, Fol e f ∧ f ≠ g ∧ ((plc r α c t f).2 < R - 5 / 2 ∨ (tgt r α c t f).2 < R - 5 / 2)
      · exact W.seated h
      push Not at h
      obtain ⟨f, hf, fg, hx⟩ := hx
      obtain ⟨h1, h2⟩ := h f hf fg
      by_cases fu : f = u
      · exfalso
        have h3 := I'.au
        rw [K.row_a r2 K.hu.1 K.ug] at h3
        rw [fu, h3.1, h3.2] at hx
        exact hx.elim (lt_irrefl _) (lt_irrefl _)
      rcases I.step K O tT h₀ r2 hf fu with ⟨γ, b0, b1, e1, e2⟩ | ⟨⟨e1, e0⟩, h | ⟨⟨z1, z2⟩, ⟨h, -⟩ | ⟨-, γ, s, b0, b1, hz, hs⟩⟩⟩
      · exfalso
        rw [e2, e1] at hx
        exact hx.elim (not_lt.2 (mix_ge b0 b1 h1 h2)) (not_lt.2 h2)
      · exfalso
        rw [h, e1] at hx
        exact hx.elim (not_lt.2 h1) (not_lt.2 h1)
      · exfalso
        have h3 := (abs_le.1 h).1
        have h4 := (abs_le.1 (I.near_le K r2 hf fg).1).2
        linarith
      · rcases hs with ⟨-, -, pl⟩ | ⟨rfl, -⟩
        · intro β q hq cq
          have h3 := pl β q (hq.lead D t) cq
          refine .inl ⟨h3, ?_⟩
          have h4 : offs β (plc r α c t q).1 = 0 := by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [z1, z2]
          have h5 : (tgt r α c t q).2 ≤ (plc r α c t q).2 := (W.fall β q hq).resolve_right fun h => by linarith [h.1]
          rcases W.stage β q hq with ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact le_antisymm (h5.trans h3.le) h
          · rw [h4] at h; norm_num at h
          · exact absurd h cq
          · exact absurd h cq
        · exfalso
          rw [hz, e1] at hx
          exact hx.elim (not_lt.2 h1) (not_lt.2 (mix_ge b0 b1 h1 (by linarith)))
    intro β q hq cq
    by_cases ho : 0 < offs β (plc r α c t q).1
    · right
      have R3 := (I.rim β q hq).2.2 ho
      rcases D.one t q with ⟨γ, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix (hq.b0 D)]
        have := mix_lt b0 b1 (neg_neg_of_pos ho) (neg_neg_of_pos R3); linarith
      · rw [e2]; exact ho
    left
    obtain ⟨h1, h2⟩ := (H β q hq cq).resolve_right ho
    rcases D.one t q with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e2, e1, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
    · have h3 := I.lead_down K O tT h₀ Y hq hl
      rw [e2]
      refine ⟨h1, le_antisymm (h3.trans h1.le) ?_⟩
      rcases Rows.high K O tT I h₀ Y r2 hq hl h1.ge with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (lt_trans (by norm_num) h) ho
      · exact absurd h cq
      · exact absurd (by rw [h]; norm_num) ho
  · -- `kept`
    have hl : Led b b' l l' b l := .inl ⟨rfl, rfl⟩
    obtain ⟨F, hF⟩ := K.fst hl
    by_cases H : Hi r α c R b l t
    · rcases hi hl H with h | ⟨-, -, h1, h2⟩
      · exact .inl h
      · refine .inr (Rows.keeps K O tT I h₀ r2 ?_ (.inr ⟨F, hF, by rw [h2 F hF]; linarith⟩))
        obtain ⟨rg, -⟩ := K.row_g (R := R) r2
        rcases I.cls g K.C.hg.1 with ⟨-, h3, h4⟩ | h | h
        · rw [rg, ← h1] at h4; exact .inr (.inl ⟨h3, h4⟩)
        · exact .inl h
        · exfalso
          have := h.not_fit.1
          rw [rg, h1] at this; linarith
    · refine .inr (Rows.keeps K O tT I h₀ r2 (W.kept.resolve_left H) ?_)
      rcases W.stage b l hl with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · exact absurd h H
      · exact .inr ⟨F, hF, by rw [(h F hF).1]; linarith⟩
      · exact .inl (A.rest I W hl h).2.1

end row_next

section row_end

open SevenHaltSix (Fit Rim)

variable {k f F j : Fin w.1.n} (K : Crew r α c e b b' l l' g k₀ k₁ u k a)

include K in
/-- `k₀` calls nobody. -/
theorem Crew.quiet (tm : Team (plc r α c s) w.1.col e) {v : ℝ} (hv : Fit w.1.col (plc r α c s) k₀ v) : v = 0 := by
  have D := K.C.D
  obtain ⟨a1, a2, a3⟩ := of_half D.n5 (D.cells s) K.Q.h0
  obtain ⟨b1, b2, b3⟩ := of_half D.n5 (D.cells s) K.Q.h1
  obtain ⟨u1, u2, -⟩ := of_half D.n5 (D.cells s) K.hu
  refine hv.free fun β p hp h => ?_
  have cp : w.1.col p = a := h.2.1.symm.trans (K.C.one k₀ K.Q.h0.1 K.Q.n0)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (h.2.2 k₁ b1.foll ((K.C.one k₁ K.Q.h1.1 K.Q.n1).trans cp.symm)) (not_le.2 (by rw [a3, b3]; exact K.Q.lt))
  · exact absurd (h.2.2 u u1.foll ((K.C.one u K.hu.1 K.ug).trans cp.symm)) (not_le.2 (own_closer (D.lead' 0).1 (tm.onCol u1.foll) u2 fun ho =>
      D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (tm.onCol a1.foll) a2 ho)))

include K in
/-- **A leader with its target under the home line to `R - 5/2` ends the start** (`SevenLastMono.over_of_sunk`). -/
theorem Closing.afloat (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p)
    (tm : Team (plc r α c s) w.1.col e) (I : Closing r α c e b b' l l' u (plc r α c s) R t) (r2 : rk (palette w.1.col) a = 2)
    (hE : r.EpochsBetween (SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : Afloat r α c b b' l l' R t := by
  intro β p hp low und
  have D := K.C.D
  have n6 : 6 ≤ w.1.n := by have := K.C.n8; omega
  obtain ⟨a1, a2, a3⟩ := of_half D.n5 (D.cells t) K.Q.h0
  obtain ⟨b1, b2, b3⟩ := of_half D.n5 (D.cells t) K.Q.h1
  obtain ⟨u1, u2, u3⟩ := of_half D.n5 (D.cells t) K.hu
  obtain ⟨v1, v2, v3⟩ := of_half D.n5 (D.cells t) K.hk
  have kg : k ≠ g := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (SevenRowGroups.on_col k) (h ▸ K.C.hg.2) K.hk.2)
  have cu := K.C.one u K.hu.1 K.ug
  have ck := K.C.one k K.hk.1 kg
  have c0 := K.C.one k₀ K.Q.h0.1 K.Q.n0
  have c1 := K.C.one k₁ K.Q.h1.1 K.Q.n1
  have on : ∀ f, Fol e f → OnCol w.1.n (plc r α c t f).1 := fun f hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells t) ((fol_iff D.n5 (D.cells t)).1 hf)⟩
  have R1 := I.rim b l (.inl ⟨rfl, rfl⟩)
  have R2 := I.rim b' l' (.inr ⟨rfl, rfl⟩)
  have au := I.au
  rw [K.row_a r2 K.hu.1 K.ug] at au
  have q0 : (plc r α c t k₀).2 = R - 5 / 2 ∧ (tgt r α c t k₀).2 = R - 5 / 2 := by
    rcases I.near K r2 K.Q.h0.1 K.Q.n0 with h | ⟨h1, h2⟩
    · exact h
    · exact ⟨by linarith [K.quiet tm h1], by linarith [K.quiet tm h2]⟩
  have n1 := I.near_le K r2 K.Q.h1.1 K.Q.n1
  have n2 := I.near_le K r2 K.hk.1 kg
  suffices h : ∃ v ≤ T, Over r α c v by
    obtain ⟨v, hv, h⟩ := h
    exact O.opn v hv h
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenLastMono.over_of_sunk D.symm n6 O.frame hH.symm hN hJ (fun p hp => hP p hp.symm) (k₀ := k₀) (k₁ := k₁) (u := u)
      ⟨a1.foll, b1.foll, u1.foll, c1.trans c0.symm, cu.trans c0.symm, by rw [a3, b3]; exact K.Q.lt,
        own_closer (D.lead' 0).1 (on u K.hu.1) u2 fun ho => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (on k₀ K.Q.h0.1) a2 ho), a2, b2⟩ a1 b1 u1
      ⟨q0.1, q0.2, n1.1, n1.2, R1, low, und, fun h => h.elim (fun h => absurd R2.1 (not_le.2 h)) fun h => absurd R2.2.1 (not_le.2 h)⟩ hE
  · exact SevenLastMono.over_of_sunk D n6 O.frame hH hN hJ hP (k₀ := u) (k₁ := k) (u := k₁)
      ⟨u1.foll, v1.foll, b1.foll, ck.trans cu.symm, c1.trans cu.symm, by rw [u3, v3]; exact K.lt,
        own_closer (D.lead 0).1 (on k₁ K.Q.h1.1) b2 fun ho => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (on u K.hu.1) ho u2), u2, v2⟩ u1 v1 b1
      ⟨au.1, au.2, n2.1, n2.2, R2, low, und, fun h => h.elim (fun h => absurd R1.1 (not_le.2 h)) fun h => absurd R1.2.1 (not_le.2 h)⟩ hE

include K in
/-- **All followers on the row of `a` and the leaders on the home line to it: the start is over at this moment.** -/
theorem Rows.over (I : Closing r α c e b b' l l' u x₀ R t) (h₀ : Team x₀ w.1.col e) (r2 : rk (palette w.1.col) a = 2) (A : Afloat r α c b b' l l' R t)
    (W : Rows r α c e b b' l l' g a x₀ R t) (hf : ∀ f, Fol e f → (plc r α c t f).2 = R - 5 / 2)
    (hl : ∀ β p, Leads (plc r α c t) β p → (0 ≤ offs β (plc r α c t p).1 ∧ offs β (plc r α c t p).1 ≤ 2 / 5) ∧ (plc r α c t p).2 = R - 5 / 2 + offs β (plc r α c t p).1 / 4) :
    Over r α c t := by
  have D := K.C.D
  have low : ∀ {β p}, Led b b' l l' β p → ¬ Hi r α c R β p t := fun {β p} hp h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl β p (hp.lead D t)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have st : ∀ {β p}, Led b b' l l' β p → w.1.col p = a ∧ (plc r α c t p).2 ≤ R - 5 / 2 ∧ ∀ F, Fst e g β F → (plc r α c t F).2 ≤ (tgt r α c t F).2 ∧ (tgt r α c t F).2 ≤ R - 5 / 2 :=
    fun {β p} hp => by
      rcases W.stage β p hp with ⟨h, -⟩ | ⟨-, h⟩ | h
      · exact absurd h (low hp)
      · exfalso
        obtain ⟨F, hF⟩ := K.fst hp
        have := (h F hF).1
        rw [hf F hF.1.1] at this; linarith
      · exact h
  have rest := fun {β p} (hp : Led b b' l l' β p) => A.rest I W hp (st hp).2.1
  obtain ⟨tm, home⟩ := crew_team D (rest (.inl ⟨rfl, rfl⟩)).1.1 (rest (.inr ⟨rfl, rfl⟩)).1.1
  have S := I.seat K h₀ (rest (.inl ⟨rfl, rfl⟩)).1.1 (rest (.inr ⟨rfl, rfl⟩)).1.1
  have at' : ∀ β p, Leads (plc r α c t) β p → plc r α c t p = (β, R - 5 / 2) := fun β p hp => Prod.ext (home β p hp) (rest (D.third hp)).2.1
  have Fo : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun h => (fol_iff D.n5 (D.cells t)).2 (inner_of tm h)
  have q : ∀ f, Fol e f → (tgt r α c t f).2 = R - 5 / 2 := fun f h => by
    have h1 := hf f h
    by_cases fg : f = g
    · subst fg
      rcases W.kept.resolve_left (low (.inl ⟨rfl, rfl⟩)) with ⟨h2, -⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exfalso
        have := (abs_le.1 h2.1).1
        rw [(K.row_g r2).1, h1] at this; linarith
      · exact le_antisymm (h3.trans h1.le) h2
      · exact le_antisymm h3 (h1.ge.trans h2)
    · rcases I.near K r2 h fg with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2
      · by_contra h3
        have hf' := (foll_of K.C h t).foll
        obtain ⟨h4, β, p, hp, -, ho, cl⟩ := S.fit_a hf' fg (h2.same h₀ tm) fun h => h3 (by linarith)
        have hp' := D.third hp
        obtain ⟨F, hF⟩ := K.fst hp'
        obtain rfl := hF.eq K hp' S hf' fg cl
        have := ((st hp').2.2 f hF).1
        rw [h1] at this; linarith
  have ga : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) R j = 0 := fun j jg hj => by rw [S.gap_a r2 hj jg, hf j (Fo hj), sub_self]
  refine SevenLastMono.over_of_restGood D (f := g) (Ξ := R) (by have := K.C.n8; omega) (funext fun j => ?_) home (fun j jg hj => by rw [ga j jg hj]; exact .zero) S.fg
    (by rw [S.gap_g r2, hf g K.C.hg.1]; norm_num [abs_of_neg]) (D.lead t) ⟨a, K.C.mem, fun β hb y hy hw => ?_, R - 5 / 2, .inl ⟨?_, fun y hy _ => ?_, fun β hb y hy hw => ?_⟩⟩
  · rcases tm.foll_or j with hj | ⟨β, hb, hj⟩
    · exact Prod.ext (tgt_col K.C (Fo hj) t t) ((q j (Fo hj)).trans (hf j (Fo hj)).symm)
    · have hp : Leads (plc r α c t) β j := ⟨hb, hj⟩
      have hp' : Led b b' l l' β j := D.third hp
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := rest hp'
      exact Prod.ext (SevenReturns.offs_inj (hp'.b0 D) (h2.trans h1.symm)) (h4.trans h3.symm)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hj : Leads (plc r α c t) β j := ⟨hb, hw⟩
    refine ⟨tm.lead_near hj, fun ho => ?_⟩
    unfold Outside at ho
    rw [ite_eq_right (hj.1 |> SevenRowGroups.ne_zero D.n5 D.even), home β j hj, sub_self, mul_zero] at ho
    exact lt_irrefl _ ho
  · have ne : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ l := fun hf h => tm.not_foll (D.lead t) (h ▸ hf)
    refine ⟨_, SevenSeenInside.mem_seenBy (a := a) (ne S.fg), _, SevenSeenInside.mem_seenBy (a := a) (ne S.fu), S.fg, S.fu, ?_⟩
    show w.1.col g ≠ w.1.col u
    rw [S.cu]; exact S.cg
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    rename_i hj
    exact .inl (.inl (hf j (Fo hj)))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact .inl (at' β j ⟨hb, hw⟩)

end row_end

/-! ## From the last step to the end, and the whole stretch -/

section whole

variable {k : Fin w.1.n}

/-- **Where the row of `a` is `R - 5/2`, the followers never come to it all together with both leaders on the home line**, in a run that stays open. -/
theorem Closing.split (K : Crew r α c e b b' l l' g k₀ k₁ u k a) (O : Opn r α c e b b' l l' T) (hH : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (tm : Team (plc r α c s) w.1.col e)
    (I : Closing r α c e b b' l l' u (plc r α c s) R s) (W : rk (palette w.1.col) a = 2 → Rows r α c e b b' l l' g a (plc r α c s) R s)
    (hE : r.EpochsBetween (SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) (t : ℕ) (h1 : s ≤ t) (h2 : t ≤ T₁) :
    Split r α c e a R t := by
  intro r2
  have TT := epochs_le hE
  have af : ∀ {v}, v ≤ T₁ → Closing r α c e b b' l l' u (plc r α c s) R v → Afloat r α c b b' l l' R v := fun hv I => I.afloat K O hH hN hJ hP tm r2 (epochs_earlier hv hE)
  have sp : ∀ {v}, v ≤ T₁ → Closing r α c e b b' l l' u (plc r α c s) R v → Rows r α c e b b' l l' g a (plc r α c s) R v → Split r α c e a R v :=
    fun {v} hv I W _ ⟨h3, h4⟩ => O.opn v (hv.trans TT) (W.over K I tm r2 (af hv I) h3 h4)
  -- a sunken state never gives the forbidden places
  have sg : ∀ {v}, Sunken r α c e b b' l l' R v → Split r α c e a R v := fun {v} ⟨β, p, hp, ho, h⟩ _ ⟨h3, h4⟩ => by
    rcases h with ⟨h, -⟩ | ⟨F, hF, h, -⟩
    · have := (h4 β p (hp.lead K.C.D v)).2; linarith
    · rw [h3 F hF] at h; linarith
  have key : Closing r α c e b b' l l' u (plc r α c s) R t ∧ (Sunken r α c e b b' l l' R t ∨ Rows r α c e b b' l l' g a (plc r α c s) R t) := by
    induction t, h1 using Nat.le_induction with
    | base => exact ⟨I, .inr (W r2)⟩
    | succ v hv ih =>
      obtain ⟨Iv, h⟩ := ih (by omega)
      have Y : Split r α c e a R v := h.elim sg (sp (by omega) Iv)
      have I' := Iv.next K O (by omega) tm Y
      refine ⟨I', ?_⟩
      by_cases G : Sunken r α c e b b' l l' R v
      · exact .inl (G.next K O (by omega) Iv tm Y)
      by_cases G' : Sunken r α c e b b' l l' R (v + 1)
      · exact .inl G'
      · exact .inr ((h.resolve_left G).next K O (by omega) Iv I' tm Y r2 (af (by omega) Iv) G G')
  exact key.2.elim sg (sp h2 key.1) r2

/-- The number of epochs from `Sent` to the end of the start. -/
def sentEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  (n * ((N + (N + 2) + 1) + (25 + 1)) + n * ((N + (N + 2) + 1) + (25 + 1))) + (SevenLooseInner.blockIn n κ ρ H N + (SevenLooseReturn.outEpochs N +
    (tailEpochs J N S + (closeEpochs J N S + SevenLastMono.sunkEpochs J N S))))

/-- **From `Entry`, with `Few` and `Starts` at that time, no run stays open for `sentEpochs` epochs.** -/
theorem entry_ends (E : Entry r α c e b b' l l' g k₀ k₁ a R s) (B₀ : rk (palette w.1.col) a = 1 → ∀ i, Nearest e b' i → Few r α c e b' l' g i R s)
    (G₀ : Starts r α c e b b' l l' g R s) (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T)
    (hE : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have C := E.cast
  have Q := E.twin
  have W₀ := E.win
  have D := C.D
  obtain ⟨i, hi⟩ := nearest_ex C W₀ (D.lead' 0).1
  have hH0 := K.low.1
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (SevenLastBadInside.ranks C.cg C.two C.mem).1
  have hN := K.hN
  have hJ := K.hJ
  obtain ⟨T₁, E₁, F₁⟩ := epochs_add _ hE
  obtain ⟨T₂, E₂, F₂⟩ := epochs_add _ F₁
  obtain ⟨T₃, E₃, F₃⟩ := epochs_add _ F₂
  obtain ⟨T₄, E₄, F₄⟩ := epochs_add _ F₃
  obtain ⟨T₅, E₅, E₆⟩ := epochs_add _ F₄
  have l1 := epochs_le E₂
  have l2 := epochs_le E₃
  have l3 := epochs_le E₄
  have l4 := epochs_le E₅
  have l5 := epochs_le E₆
  obtain ⟨t₀, -, t2, P₀, -⟩ := to_down_of E (fun r1 => B₀ r1 i hi) G₀ K (N' := N) (by rw [hκ] at hN; linarith) E₁ (epochs_fewer F₁ (by unfold tailEpochs SevenLooseReturn.outEpochs; omega)) hi
  obtain ⟨t, t3, t4, P₁, L⟩ := P₀.last C Q hi K.O K.low hN (by rw [hκ] at hJ ⊢; linarith) (epochs_earlier t2 E₂) E₃ (epochs_later E₄ (l4.trans l5))
  obtain ⟨u', k, Kr, Cl⟩ := P₁.closing C Q hi K.O (by omega) L
  have home := P₁.home C Q hi K.O (by omega) L
  have tt : Team (plc r α c t) w.1.col e := team_in D P₁.dn.win.1 P₁.dn.win.2
  have hiL : ∀ β p, Led b b' l l' β p → Hi r α c R β p t := fun β p hp => by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := P₁.dn.high β p hp
    exact .inl ⟨by linarith, by linarith⟩
  have O₅ : Opn r α c e b b' l l' T₅ := ⟨D, K.O.frame, fun v hv => K.O.opn v (hv.trans l5)⟩
  have Y := Cl.split Kr K.O K.low hN hJ K.hP tt (fun _ => ⟨fun β p hp => ?_, fun β p hp => .inl ⟨hiL β p hp, fun F hF _ => P₁.dn.fall F hF.1.1⟩, fun ⟨f, hf, _, h⟩ => ?_, .inl (hiL b l (.inl ⟨rfl, rfl⟩))⟩) E₆
  · exact Cl.ends Kr O₅ K.low hN hJ K.hP tt Y (epochs_earlier (by omega) E₅)
  · obtain ⟨⟨h1, -⟩, h2, -⟩ := P₁.dn.high β p hp
    exact .inr ⟨h1, h2⟩
  · obtain ⟨-, h1, h2⟩ := P₁.dn.foll f hf
    exact absurd h (by push Not; exact ⟨h1, h2⟩)

/-- **From `Sent` with `l'` strictly inside no run stays open for `sentEpochs` epochs.** -/
theorem sent_ends (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s) (K : SevenLastHeld.Base8 r α c e b b' l l' g a H N J x₀ T) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u)
    (hZ : Z = signalFor w.1.col (plc r α c s) b R g) (h0 : offs b' (plc r α c s l').1 < 0)
    (hE : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := entry_ends (entry_of_sent I K M hZ h0) (fun r1 _ hi => few_of_sent I K M hZ h0 r1 hi.1 hi.2) (starts_of_sent I (entry_of_sent I K M hZ h0).cast hZ h0) K hE

/-- **From `Sent` with `l'` strictly inside the start is over within `sentEpochs` epochs**, a number that depends only on the parameters.  `N` and `J` are any numbers that satisfy
`hN` and `hJ`; no hypothesis is made on the stretch after `s`. -/
theorem over_of_sent (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (n8 : 8 ≤ w.1.n) (low : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (tm : Team x₀ w.1.col e) (cells : Settle.Cells x₀ e)
    (hg : Inner w.1.n (plc r α c 0 g).1) (mem : a ∈ palette w.1.col) (ne : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a)
    (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s) (M : SevenLastHeld.Nest r α c b g k₀ k₁ u) (hZ : Z = signalFor w.1.col (plc r α c s) b R g)
    (h0 : offs b' (plc r α c s l').1 < 0) (hE : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ v ≤ T, Over r α c v := by
  by_contra h
  exact sent_ends I ⟨⟨D, hF, fun v hv h' => h ⟨v, hv, h'⟩⟩, n8, low, hN, hJ, hP, tm, cells, hg, mem, ne, one⟩ M hZ h0 hE

end whole

end SevenLastDown

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
