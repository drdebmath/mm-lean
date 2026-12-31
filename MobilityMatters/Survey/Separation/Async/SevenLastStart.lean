module

public import MobilityMatters.Survey.Separation.Async.SevenLastDown
public import MobilityMatters.Survey.Separation.Async.SevenLastCaseOne

@[expose] public section

/-!
# Even teams, `n ≥ 8`: from the first step of `g` off the level the start is over in time

Hub task 7657, after 7624 (`SevenLastCaseOne.lean`) and 7647 (`SevenLastDown.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no
survey row is booked.

The follower `g` next to a base leaves the level `R` at `SevenLastHeld.Begins`.  `l` is the leader of its half, with base `b`; `l'` is the other one, with base `b'`.  Three states were left
in case (i), `l` still at `(b, R)` when `g` goes below `R`: (A) `Sent`, closed in `SevenLastDown` for `l'` strictly inside; (B) `WaitsAt`; and `Climbing`.  Here (B) and `Climbing` are closed,
and all is joined.

## Results

1. **From (B)** (`waits_ends`): `WaitsAt` and `l'` strictly inside its base; `l` is at `(b, R)` or anywhere on the ray of `g`.  The start is over within `sentEpochs` epochs.
2. **From `Climbing`, both kinds** (`climbing_ends`): within `2 + sentEpochs` epochs.
3. **The join** (`begins_ends`): from `Begins`, with `g` next to its base, within `startEpochs` epochs, a number that depends only on the parameters of `sentEpochs`.  With
   `SevenLastHeld.over_or_begins_of_restStep`: `over_of_restStep`, from a state at rest with both leaders on their base columns and a last step.
4. **From `Sent`, wherever `l'` is** (`sent_all_ends`): within `1 + sentEpochs` epochs.  `l'` is not outside in `Sent`.

Nothing is assumed of the stretch after the first time in any of them.

## Why

* **One state for (B) and `Climbing`** (`Ready`): place and target of `g` are at most `1/4` below `R`, and with another target for `g` the state is `Waits`.  Only two clauses of the invariant of
  `SevenLastBadInside` were false there: `g` below `R`, and no target of a follower above its place.  They are weaker now, for `g` alone.  With `l'` strictly inside, `Ready` gives all that
  `SevenLastDown.entry_ends` needs of one time (`Reads.entry`, `Reads.few`, `Reads.starts`).
* **`l'` still at `(b', R)`** (`Home`; the second kind of `Climbing`).  The invariant is false as long as `l'` is there.  But `l` is strictly inside and below `R`, so no look reads a final phase
  (`Home.spot`), and all followers but `g` stay on `R` (`Home.rest_next`).  The bad look of `l` sends it beyond the ray of `g`, and it stays beyond; so after its next look no view of a leader is good
  (`Home.no_sound`).  When `l'` looks next, at home and with a bad view, the start is over in time (`home_look_ends`).  This takes two epochs, if none of these comes before: `l'` leaves its base,
  or `g` is on its row, and then the invariant is true (`exit_of_rest`); or `l` is back on its base column or outside, below `R`, and then the start is over in time (`back_ends`).
* **The join**: `SevenLastCaseOne.case_one_inside` leads from `Begins` to (A), (B) or `Climbing` in three epochs, or the start is over.

## Status

`K : Base8`, `M : Nest`, `B : Begins`, `C : NextToBase` are the hypotheses of `SevenLastHeld`.  `K` says that the run is admitted, `n ≥ 8` even, that `g` is the only follower that has not the
colour `a`, gives the bounds for `N` and `J`, and says that the start is not over up to `T`; so `False` means: over up to `T`.  `Cast`, `Twin`, `Within`, `Late`, `Holds`, `Entry` are those of
`SevenLastBadInside` and `SevenLastPairLost`, `Few`, `Starts`, `Nearest` those of `SevenLastDown`.  *Epochs*: that many epochs follow.

| Statement | Hypotheses | Status |
|---|---|---|
| **`waits_ends`** (item 1) | `W : WaitsAt`, `K`, `M`, `h0` (`l'` strictly inside), *Epochs* (`sentEpochs`): `False` | PROVED here, over time |
| **`climbing_ends`** (item 2) | `I : Climbing`, `K`, `M`, `s ≤ T`, *Epochs* (`2 + sentEpochs` after `s + 1`): `False` | PROVED here, over time |
| **`begins_ends`** (item 3), `begins_half_ends` | `K`, `C`, `B`, *Epochs* (`startEpochs`); the second one also `og` (`g` in the half of `l`): `False` | PROVED here, over time |
| **`over_of_restStep`** (item 3) | `D : Duo` (an admitted run, `n` even, its two leaders), `n8 : 8 ≤ n`, `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (the sizes), at `t`: `h0` (all at rest), `hb` (both leaders on their base columns), `h : LastStep`; *Epochs* (`J + N + 8 + sunkEpochs + startEpochs`): `Over` at some time up to `T` | PROVED here, over time |
| `sent_all_ends` | `I : Sent`, `K`, `M`, `hZ` (`Z` is the signal point of `g` at all times), *Epochs* (`1 + sentEpochs`): `False` | PROVED here, over time |
| `ready_ends` | `I : Ready`, `K`, `M`, `h0`, *Epochs* (`sentEpochs`): `False` | PROVED here, over time |
| `ready_of_waits`, `ready_of_lift` | `WaitsAt`; `AfterLift` | PROVED here, one state |
| `reads_of_ready` | `I : Ready`, `K`, `M` | PROVED here, one state |
| `other_ne`, `Reads.row_low` | `Cast`; the first also a follower of the half of `b'` | PROVED here |
| `Reads.lo`, `Reads.high`, `Reads.holds`, `Reads.starts` | `Reads`, `Cast`; a follower, or `Led` | PROVED here, one state |
| `Reads.late`, `Reads.entry` | `Reads`, `Cast`, `Twin`; the second also `Within` and `l'` strictly inside | PROVED here, one state |
| `Reads.few` | `Reads`, `Cast`, `Late`, the rank of `a` is `1`, `Nearest` | PROVED here, one state |
| `exit_of_rest` | `Cast`, `Twin`, `Within`, `Late`, `Holds` for both leaders, `Starts`; all followers but `g` at rest on `R`; `g` does not go up or is at most `1/4` below `R`; `l'` on a ray, not inwards; `g` on its row or lower, or `l'` strictly inside | PROVED here, one state |
| `twin_ne` | `Twin` | PROVED here |
| `Home.spot`, `Home.two_rest`, `Home.sound` | `Home`, `Cast`; for the second a base and two followers of its half that are not `g`; for the third `Twin` and a good view of a leader | PROVED here, one view |
| `Home.facts`, `Home.rest_next`, `Home.g_next`, `Home.l_low` | `Home`, `Cast`, `Twin`, `Opn`, `t ≤ T` | PROVED here, one event |
| `Home.no_sound` | `Home`, `Cast`, `Twin`, `l` strictly beyond the ray of `g`, a leader | PROVED here, one view |
| `home_next` | `Home`, `Cast`, `K`, `M`, `Twin`, `t + 1 ≤ T`, *Epochs* (`sunkEpochs`): `Home` or `Exit` | PROVED here, one event |
| `back_ends` | `K`, `M`, `k₀` and `k₁` at rest on `R`, `l` not inside (`SevenHaltSix.Rim`) and strictly below `R`, `l'` not above `R`, *Epochs* (`sunkEpochs`): `False` | PROVED here, over time |
| `home_look_ends` | `Home`, `K`, a look of `l'` with a bad view, `t ≤ T`, *Epochs* (`sunkEpochs`): `False` | PROVED here, over time |
| `home_ends` | `Ready`, `RestOnRow`, `K`, `M`, `l` not at the signal point of `g`, a look of `l` from strictly inside, `l'` not strictly inside, `s ≤ T`, *Epochs* (`2 + sentEpochs`): `False` | PROVED here, over time |

No simulation and no search was run for this file.

**Not covered here:** that a run comes to the state at rest of `over_of_restStep`, or to `Begins`, from every entry to the start, so a bound for the whole start; `n = 6` (the files
`SevenLastSix` and `SevenLastSixLeft`) and smaller even teams; odd teams; what follows after the start is over; the correctness of the whole program and the headline row for Theorem 2.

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

namespace SevenLastStart

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo)
open SevenOver (HomeX)
open SevenLooseHalt (inner_of)
open SevenLooseBreak (Opn)
open SevenLastMono (team_in no_home_in sunkEpochs)
open SevenRowGroups (Fol sg fol_iff at_col)
open SevenGoodViews (Half away cross cross_self cross_mix cross_ray cross_down_lt)
open SevenLastInside (sg_eq half_of of_half mix_le GoodAt BadAt)
open SevenLastBadInside (Cast Within Inv Two Spot TopNear ranks ray_offs ray_snd foll_of mix_lt mix_ge cast_of)
open SevenLastPairLost (Led Twin Late Holds Up twin_of Entry late_next holds_next ray_zone)
open SevenLastDown (Few Starts Nearest Low half_ranks sg_low sg_pt pt card_two sentEpochs entry_ends partWay_self)
open SevenLastHeld (Base8 Nest Begins NextToBase)
open SevenLastCaseOne (WaitsAt AfterLift RestOnRow Climbing levelled levelled_ne levelled_fst)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β R H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k k₀ k₁ f g i j p u : Fin w.1.n} {s t T N J Q : ℕ}
  {a : Fin w.1.m} {x₀ : Fin w.1.n → ℝ × ℝ}

/-! ## The state that (B) and `Climbing` have in common, and what it says of one time -/

/-- **`g` near `R`, the rest in order**: place and target of `g` are on its column and at most `1/4` below `R`; for some target of `g` that is not above its place the state is
`SevenLastCaseOne.Waits`.  In (B) this is the target that `g` has, after a lift it is the place of `g`. -/
def Ready (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (R - 1 / 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ R) ∧ ∃ z, SevenLastCaseOne.Waits w.1.col (plc r α c t) (Function.update (tgt r α c t) g z) e b R g l

theorem ready_of_waits (W : WaitsAt r α c b e l g R t) : Ready r α c b e l g R t :=
  ⟨⟨W.gp, W.gt.trans W.gl.le⟩, tgt r α c t g, by rw [Function.update_eq_self]; exact W⟩

theorem ready_of_lift (I : AfterLift r α c b e l g R t) : Ready r α c b e l g R t := ⟨I.up, _, I.wait⟩

/-- **What `Ready` says**, robot by robot, in the terms of `SevenLastPairLost`. -/
structure Reads (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  half : ∀ k, Half e b k → k ≠ g → (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k
  top : (R - 1 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 < R) ∧ R - 1 / 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ R
  ray : ∃ v v' : ℝ, 0 ≤ v ∧ v ≤ v' ∧ v' ≤ 1 ∧ plc r α c t l = partWay (b, R) (sg e w.1.col b R g) v ∧ tgt r α c t l = partWay (b, R) (sg e w.1.col b R g) v'
  other : ∀ k, Half e b' k → (tgt r α c t k = plc r α c t k ∧ ((plc r α c t k).2 = R ∨ (plc r α c t k).2 = rowOf w.1.col R k)) ∨
    ((rowOf w.1.col R k ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ R) ∧ plc r α c t l' = sg e w.1.col b' R k ∧ tgt r α c t l' = plc r α c t l')
  ray' : ∃ f, Half e b' f ∧ ∃ v v' : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ v' ∧ v' ≤ 1 ∧ plc r α c t l' = partWay (b', R) (sg e w.1.col b' R f) v ∧
    tgt r α c t l' = partWay (b', R) (sg e w.1.col b' R f) v' ∧ (v < v' → (plc r α c t f).2 ≠ rowOf w.1.col R f) ∧ (v' < v → (plc r α c t f).2 = rowOf w.1.col R f)
  near : ∀ i j, Half e b' i → Half e b' j → away e b' j < away e b' i → plc r α c t l' = sg e w.1.col b' R i → (plc r α c t j).2 = rowOf w.1.col R j

/-- `g` is not one of the followers of the half of `b'`. -/
theorem other_ne (C : Cast r α c e b b' l l' g a) (hk : Half e b' k) : k ≠ g := fun h =>
  C.D.ne (own_unique (C.D.lead 0).1 (C.D.lead' 0).1 (SevenRowGroups.on_col k) (h ▸ C.hg.2) hk.2)

theorem reads_of_ready (I : Ready r α c b e l g R t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) :
    Within r α c b b' l l' t ∧ Cast r α c e b b' l l' g a ∧ Reads r α c e b b' l l' g R t := by
  have D := K.O.duo
  obtain ⟨gt, z, W⟩ := I
  have hB' := (D.lead' t).1
  have gg := SevenLastSent.foll_ne_lead D (M.fg t)
  obtain ⟨S, o1, -, -, -⟩ := SevenLastCaseOne.other_half K M W
  obtain ⟨v, v', v0, vv, v1, e1, e2⟩ := W.ray
  rw [Function.update_of_ne gg.1.symm] at e2
  have fg : Fol e g := (fol_iff D.n5 (D.cells t)).2 (M.fg t)
  have Hg : Half e b g := ⟨fg, by rw [← at_col D.n5 (D.cells t) fg]; exact M.og t⟩
  have eZ : signalFor w.1.col (plc r α c t) b R g = sg e w.1.col b R g := sg_eq D.n5 (D.cells t) fg
  rw [eZ] at e1 e2
  have e1 : plc r α c t l = partWay (b, R) (sg e w.1.col b R g) v := e1
  have e2 : tgt r α c t l = partWay (b, R) (sg e w.1.col b R g) v' := e2
  obtain ⟨z1, -, -, -⟩ := SevenRowGroups.sg_point (col := w.1.col) (Ξ := R) D.n5 D.even (D.lead t).1 Hg.1 Hg.2
  have Wi : Within r α c b b' l l' t := ⟨by rw [e1, ray_offs D.b0]; nlinarith, o1⟩
  have tm := team_in D Wi.1 Wi.2
  have C := cast_of K M tm
  have hl' : Leads (levelled (plc r α c t) g R) b' l' := ⟨hB', by rw [levelled_fst]; exact (D.lead' t).2⟩
  have ff : ∀ {f}, Fol e f → Foll w.1.n (levelled (plc r α c t) g R f).1 := fun hf => by rw [levelled_fst]; exact ((fol_iff D.n5 (D.cells t)).1 hf).foll
  have fc : ∀ {f}, Fol e f → (levelled (plc r α c t) g R f).1 = SevenRowGroups.colOf e f := fun hf => by rw [levelled_fst, at_col D.n5 (D.cells t) hf]
  have sf : ∀ {β f}, Fol e f → signalFor w.1.col (levelled (plc r α c t) g R) β R f = sg e w.1.col β R f := fun {β f} hf => by
    unfold signalFor; rw [levelled_fst, at_col D.n5 (D.cells t) hf]; rfl
  have ty : ∀ {f}, f ≠ g → levelled (Function.update (tgt r α c t) g z) g R f = tgt r α c t f := fun h => by rw [levelled_ne h, Function.update_of_ne h]
  have Od : Ord w.1.col (levelled (plc r α c t) g R) (levelled (Function.update (tgt r α c t) g z) g R) R := by
    rcases W.ord.1 with h | F
    · exact h.2
    exfalso
    have h3 := (abs_le.1 (F.foll k₀ (by rw [levelled_fst]; exact (M.f0 t).foll)).2.1).2
    unfold gap at h3
    rw [levelled_ne M.n0, (W.half k₀ M.n0 (M.f0 t) (M.o0 t)).1] at h3
    linarith [rowOf_le w.1.col R k₀]
  refine ⟨Wi, C, ⟨fun k hk kg => ?_, ⟨⟨W.gp.trans W.gt, W.gl⟩, gt⟩, ⟨v, v', v0, vv, v1, e1, e2⟩, fun k hk => ?_, ?_, fun i j hi hj lt h => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := of_half D.n5 (D.cells t) hk
    have h3 := W.half k kg h1 h2
    rw [Function.update_of_ne kg] at h3
    exact h3
  · have kg := other_ne C hk
    have h3 := (S.foll k (ff hk.1)).2
    rw [ty kg, levelled_ne kg] at h3
    rcases h3 with h3 | ⟨h3, h4, h5, β₁, p₁, hp₁, o, h6, h7⟩
    · exact .inl h3
    rw [at_col D.n5 (D.cells t) hk.1] at o
    obtain rfl := own_unique hp₁.1 hB' (SevenRowGroups.on_col k) o hk.2
    obtain rfl : p₁ = l' := W.tm.lead_one hp₁ hl'
    rw [sf hk.1, levelled_ne gg.2.symm] at h6
    rw [ty gg.2.symm, levelled_ne gg.2.symm] at h7
    exact .inr ⟨⟨h3, h4, h5⟩, h6, h7⟩
  · obtain ⟨f, hf, ho, q, q', q0, q1, q0', q1', h1, h2, h3, h4⟩ := S.lead b' l' hl'
    rw [levelled_fst] at hf ho
    have hh := half_of D.n5 (D.cells t) tm hf ho
    have fg := other_ne C hh
    rw [levelled_ne gg.2.symm, sf hh.1] at h1
    rw [ty gg.2.symm, sf hh.1] at h2
    rw [levelled_ne fg] at h3 h4
    exact ⟨f, hh, q, q', q0, q1, q0', q1', h1, h2, h3, h4⟩
  · have cl := (Od b' l' hl').1 i (ff hi.1) (by rw [fc hi.1]; exact hi.2) 1 one_pos le_rfl (by rw [onWay_one, sf hi.1, levelled_ne gg.2.symm]; exact h)
      j (ff hj.1) (by rw [fc hj.1]; exact hj.2) (by rw [fc hj.1, fc hi.1]; exact lt)
    rwa [levelled_ne (other_ne C hj)] at cl

namespace Reads

variable (P : Reads r α c e b b' l l' g R t) (C : Cast r α c e b b' l l' g a) (Tw : Twin e b g k₀ k₁)
include P C

omit P in
/-- No row is more than `5/2` below `R`: there are two ranks. -/
theorem row_low (f : Fin w.1.n) : R - 5 / 2 ≤ rowOf w.1.col R f := by
  have h1 := (ranks C.cg C.two C.mem).1
  have h2 : rk (palette w.1.col) (w.1.col f) ≤ 2 := h1 ▸ rk_le _ _
  have h2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ 2 := by exact_mod_cast h2
  unfold rowOf row; linarith

/-- The bands of the followers. -/
theorem lo (f : Fin w.1.n) (hf : Fol e f) :
    ((R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R) ∧ R - 5 / 2 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ R) ∧ (f = g ∨ (tgt r α c t f).2 ≤ (plc r α c t f).2) := by
  have h1 := row_low (R := R) C f
  have h2 := rowOf_le w.1.col R f
  by_cases fg : f = g
  · subst fg
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := P.top
    exact ⟨⟨⟨by linarith, a2.le⟩, by linarith, a4⟩, .inl rfl⟩
  rcases SevenLastCaseOne.half_own C.D (SevenRowGroups.colOf e f) with ho | ho
  · obtain ⟨a1, a2⟩ := P.half f ⟨hf, ho⟩ fg
    rw [a2, a1]; exact ⟨⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩, .inr le_rfl⟩
  · rcases P.other f ⟨hf, ho⟩ with ⟨a1, a2 | a2⟩ | ⟨⟨a1, a2, a3⟩, -⟩
    · rw [a1, a2]; exact ⟨⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩, .inr le_rfl⟩
    · rw [a1, a2]; exact ⟨⟨⟨h1, by linarith⟩, h1, by linarith⟩, .inr le_rfl⟩
    · exact ⟨⟨⟨h1.trans (a1.trans a2), a3⟩, h1.trans a1, a2.trans a3⟩, .inr a2⟩

/-- Both leaders are on rays, so at most `1/3` below `R`. -/
theorem high (hp : Led b b' l l' β p) : ((R - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ R) ∧ R - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ R) ∧
    SevenLastBadInside.Rays r α c e β p R t := by
  have D := C.D
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v, v', v0, vv, v1, e1, e2⟩ := P.ray
    obtain ⟨a1, a2, -⟩ := sg_low (R := R) C (D.lead 0).1 C.hg
    refine ⟨?_, g, C.hg, v, v', v0, vv.trans v1, v0.trans vv, v1, e1, e2, fun h => absurd vv (not_le.2 h)⟩
    rw [e1, e2, ray_snd, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · obtain ⟨f, hf, v, v', v0, v1, v0', v1', e1, e2, -, h⟩ := P.ray'
    obtain ⟨a1, a2, -⟩ := sg_low (R := R) C (D.lead' 0).1 hf
    refine ⟨?_, f, hf, v, v', v0, v1, v0', v1', e1, e2, fun h' => (h h').le⟩
    rw [e1, e2, ray_snd, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

theorem holds (hp : Led b b' l l' β p) : Holds r α c e β p R t := by
  obtain ⟨⟨⟨h1, -⟩, h2, -⟩, -⟩ := P.high C hp
  exact ⟨.inl ⟨h1, h2⟩, .inl h2⟩

include Tw in
theorem late : Late r α c e b b' l l' g k₀ k₁ R t := by
  have D := C.D
  have h0 := P.half k₀ Tw.h0 Tw.n0
  refine ⟨fun f hf => (P.lo C f hf).1, fun f hf => ?_, fun β p hp => ?_, .inl ⟨h0.1, by rw [h0.2]; exact h0.1⟩, fun β p hp i hi ig nr => ?_⟩
  · rcases (P.lo C f hf).2 with rfl | h
    · exact .inr (.inr ⟨rfl, P.top.1.1, P.top.2.1⟩)
    · exact .inl h
  · obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, h⟩ := P.high C hp
    exact ⟨⟨⟨by linarith, a2⟩, by linarith, a4⟩, .inr h⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a1, a2⟩ := P.half i hi ig
    exact absurd (.inl ⟨a1, by rw [a2]; exact a1⟩) nr
  rcases P.other i hi with ⟨a1, a2⟩ | ⟨-, a1, a2⟩
  · refine absurd ?_ nr
    unfold SevenLastPairLost.Rests; rw [a1]
    exact a2.imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩
  have z : SevenLastPairLost.Zone w.1.n (palette w.1.col).card β R (SevenRowGroups.colOf e i) (sg e w.1.col β R i) :=
    ray_zone C (D.lead' 0).1 hi hi le_rfl zero_le_one le_rfl (by unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring))
  have d2 := (sg_low (R := R) C (D.lead' 0).1 hi).1
  rw [a2, a1]
  exact ⟨fun j hj lt => (P.near i j hi hj lt a1).le, ⟨z, z⟩, fun _ => ⟨d2, d2⟩⟩

theorem starts : Starts r α c e b b' l l' g R t := by
  have D := C.D
  have hr := rowOf_le w.1.col R g
  have ug : Up r α c R g t := ⟨by linarith [P.top.1.1], by linarith [P.top.2.1]⟩
  refine ⟨fun _ => .inl ug, fun β p hp h1 h2 => ?_⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g, C.hg, ug⟩
  obtain ⟨f, hf, v, v', v0, v1, v0', v1', e1, e2, m, -⟩ := P.ray'
  have a3 := (sg_low (R := R) C (D.lead' 0).1 hf).2.2
  rw [e1, ray_offs D.b0'] at h1
  rw [e2, ray_offs D.b0'] at h2
  have z0 : v = 0 := by nlinarith
  have z1 : 0 < v' := by nlinarith
  refine ⟨f, hf, ?_⟩
  have hf0 := m (z0 ▸ z1)
  rcases P.other f hf with ⟨a1, a2 | a2⟩ | ⟨-, a1, -⟩
  · have := rowOf_le w.1.col R f
    unfold Up; rw [a1, a2]; exact ⟨by linarith, by linarith⟩
  · exact absurd a2 hf0
  · have : offs β (plc r α c t p).1 < 0 := by rw [a1]; exact a3
    rw [e1, ray_offs D.b0', z0, zero_mul] at this
    exact absurd this (lt_irrefl _)

/-- `Few` for the leader `l'`. -/
theorem few (L : Late r α c e b b' l l' g k₀ k₁ R t) (r1 : rk (palette w.1.col) a = 1) (hi : Nearest e b' i) : Few r α c e b' l' g i R t := by
  have D := C.D
  have hp : Led b b' l l' b' l' := .inr ⟨rfl, rfl⟩
  have ra := half_ranks C r1
  obtain ⟨hi, near⟩ := hi
  have kp : ∀ k, Half e b' k → SevenLastDown.Kept r α c R k t := fun k hk => by
    unfold SevenLastDown.Kept
    rcases P.other k hk with ⟨h1, h2⟩ | ⟨⟨h1, h2, -⟩, -⟩
    · rw [h1]
      have := rowOf_le w.1.col R k
      rcases h2 with h2 | h2 <;> constructor <;> linarith
    · exact ⟨h1.trans h2, h1⟩
  have dn : ∀ k, Half e b' k → (tgt r α c t k).2 ≤ (plc r α c t k).2 := fun k hk => (P.lo C k hk.1).2.resolve_left (other_ne C hk)
  obtain ⟨f, hf', v, v', u0, u1, u0', u1', e1, e2, -, hq⟩ := P.ray'
  rw [sg_pt ra hf'] at e1 e2
  obtain ⟨y1, -, -, z1⟩ := SevenLastDown.ray_facts C hp hf' u0 u1 e1
  obtain ⟨y2, -, -, z2⟩ := SevenLastDown.ray_facts C hp hf' u0' u1' e2
  by_cases lw : Low r α c e R t
  · exact .inr (.inr (.inr ⟨lw, ⟨y1.1, y2.1⟩, i, fun k hk _ _ => ⟨kp k hk, .inl ⟨z1 k hk, z2 k hk⟩⟩⟩))
  have ab : ∀ k, Fol e k → rowOf w.1.col R k < (plc r α c t k).2 := fun k hk => not_le.1 fun h => lw ⟨k, hk, h⟩
  refine .inr (.inl ⟨fun k hk ki => ⟨ab k hk.1, not_le.1 fun h => ?_⟩, ?_⟩)
  · refine lw ⟨i, hi.1, (L.out b' l' hp k hk (ra k hk).1 fun h1 => ?_).1 i hi (near k hk ki)⟩
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [h1] at h; linarith [rowOf_le w.1.col R k]
    · exact (ab k hk.1).ne' h1
  by_cases hu : Up r α c R i t
  · exact .inl ⟨hu, .inl (dn i hi), .inr (.inl ⟨f, hf', v, v', u0, u1, u0', u1', e1, e2, fun h => (hq h).le⟩)⟩
  · have ti : (tgt r α c t i).2 ≤ rowOf w.1.col R i := not_lt.1 fun h => hu ⟨ab i hi.1, h⟩
    rcases P.other i hi with ⟨h1, -⟩ | ⟨-, h1, h2⟩
    · rw [h1] at ti; exact absurd (ab i hi.1) (not_lt.2 ti)
    · rw [sg_pt ra hi] at h1
      refine .inr ⟨⟨⟨ab i hi.1, ti⟩, by rw [h1]⟩, .inl ⟨by unfold SevenLastDown.Vert; rw [h2]; exact ⟨rfl, le_rfl⟩, 1, le_rfl, by rw [card_two C]; norm_num, by rw [h1]⟩⟩

include Tw in
/-- **With `l'` strictly inside, the state is an `Entry`.** -/
theorem entry (Wi : Within r α c b b' l l' t) (h0 : offs b' (plc r α c t l').1 < 0) : Entry r α c e b b' l l' g k₀ k₁ a R t := by
  have D := C.D
  have L := P.late C Tw
  have r0 := P.half k₀ Tw.h0 Tw.n0
  have r1 := P.half k₁ Tw.h1 Tw.n1
  refine ⟨C, Tw, Wi, ⟨L.lo, fun f hf => ?_, (L.y b l (.inl ⟨rfl, rfl⟩)).1, (L.y b' l' (.inr ⟨rfl, rfl⟩)).1, (L.y b l (.inl ⟨rfl, rfl⟩)).2, (L.y b' l' (.inr ⟨rfl, rfl⟩)).2, ?_, fun _ i hi up hd => ?_⟩,
    L, fun β p hp => P.holds C hp, ⟨r0.1, by rw [r0.2]; exact r0.1⟩, r1.1, by rw [r1.2]; exact r1.1⟩
  · rcases (P.lo C f hf).2 with rfl | h
    · exact .inr (.inr ⟨rfl, P.top.1.1, P.top.2.1⟩)
    · exact .inl h
  · by_cases nd : ∃ f, Fol e f ∧ (plc r α c t f).2 ≤ rowOf w.1.col R f
    · exact .inl nd
    refine .inr ⟨fun f hf fg => ?_, .inl ?_⟩
    · obtain ⟨a1, a2⟩ := P.half f hf fg
      exact ⟨a1, by rw [a2]; exact a1⟩
    obtain ⟨f, hf, v, v', v0, v1, v0', v1', e1, e2, -, hq⟩ := P.ray'
    obtain ⟨a2, -, a1⟩ := sg_low (R := R) C (D.lead' 0).1 hf
    rw [e1, ray_offs D.b0'] at h0
    have vp : 0 < v := by
      rcases v0.eq_or_lt with h | h
      · rw [← h, zero_mul] at h0; exact absurd h0 (lt_irrefl _)
      · exact h
    have vp' : 0 < v' := by
      rcases v0'.eq_or_lt with h | h
      · exact absurd ⟨f, hf.1, (hq (by rw [← h]; exact vp)).le⟩ nd
      · exact h
    rw [e1, e2, ray_offs D.b0', ray_offs D.b0', ray_snd, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · have ig := other_ne C hi
    have nr : ¬ SevenLastPairLost.Rests r α c R i t := by
      rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · rw [h1, h2] at hd; rcases hd with hd | hd <;> exact absurd hd (lt_irrefl _)
      · exact up.ne' h1
    rcases P.other i hi with ⟨h, h3 | h3⟩ | ⟨-, h3, h4⟩
    · exact absurd (.inl ⟨h3, by rw [h]; exact h3⟩) nr
    · exact absurd h3 up.ne'
    have d2 := (sg_low (R := R) C (D.lead' 0).1 hi).1
    rw [h4, h3]
    refine ⟨⟨hi, by rw [h4, h3]; exact ⟨d2.le, d2.le⟩, by rw [h4, h3, cross_self]; exact ⟨le_rfl, le_rfl⟩, fun j hj lt => ?_⟩, d2, d2⟩
    have cl := P.near i j hi hj lt h3
    exact ⟨cl.le, ((P.lo C j hj.1).2.resolve_left (other_ne C hj)).trans cl.le⟩

end Reads

/-- **`l'` strictly inside, `g` near `R` and the rest in order: no run stays open for `sentEpochs` epochs.**  No hypothesis is made on the stretch after `s`. -/
theorem ready_ends (I : Ready r α c b e l g R s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (h0 : offs b' (plc r α c s l').1 < 0)
    (hE : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := by
  obtain ⟨Wi, C, P⟩ := reads_of_ready I K M
  have Tw := twin_of C M (team_in C.D Wi.1 Wi.2)
  exact entry_ends (P.entry C Tw Wi h0) (fun r1 i hi => P.few C (P.late C Tw) r1 hi) (P.starts C) K hE

/-- **(1) From (B)**: `WaitsAt`, and `l'` strictly inside its base; `l` is at `(b, R)` or anywhere on the ray of `g`. -/
theorem waits_ends (W : WaitsAt r α c b e l g R s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (h0 : offs b' (plc r α c s l').1 < 0)
    (hE : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False :=
  ready_ends (ready_of_waits W) K M h0 hE

/-! ## `l'` at `(b', R)` while `g` is on its way up

At a look of `l` from strictly inside, `l'` can still be at `(b', R)`.  Then `Entry` is false: `l'` is on its base column at the height `R`.  The next lemmas follow the run up to the
first time at which `l'` has left, or `g` is on its row, or `l` is back on its base column or outside. -/

/-- **`l'` at home**: every follower but `g` rests on `R`, `g` is above its row, `l'` is at `(b', R)` with a target on a ray, and `l` is strictly inside and strictly below `R`. -/
structure Home (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  win : Within r α c b b' l l' t
  late : Late r α c e b b' l l' g k₀ k₁ R t
  holds : ∀ β p, Led b b' l l' β p → Holds r α c e β p R t
  starts : Starts r α c e b b' l l' g R t
  rest : ∀ f, Fol e f → f ≠ g → (plc r α c t f).2 = R ∧ (tgt r α c t f).2 = R
  gf : (tgt r α c t g).2 ≤ (plc r α c t g).2 ∨ TopNear r α c R g t
  gup : rowOf w.1.col R g < (plc r α c t g).2
  home : plc r α c t l' = (b', R)
  ray : ∃ f, Half e b' f ∧ ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ tgt r α c t l' = partWay (b', R) (sg e w.1.col b' R f) v
  inl : offs b (plc r α c t l).1 < 0 ∧ (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R

/-- All that `SevenLastDown.entry_ends` needs of one time. -/
def Exit (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' g k₀ k₁ : Fin w.1.n) (a : Fin w.1.m) (R : ℝ) (t : ℕ) : Prop :=
  Entry r α c e b b' l l' g k₀ k₁ a R t ∧ (rk (palette w.1.col) a = 1 → ∀ i, Nearest e b' i → Few r α c e b' l' g i R t) ∧ Starts r α c e b b' l l' g R t

/-- **An `Entry` with all followers but `g` on `R`**: `g` is on its row or lower, or `l'` is strictly inside and strictly below `R`, place and target. -/
theorem exit_of_rest (C : Cast r α c e b b' l l' g a) (Tw : Twin e b g k₀ k₁) (Wi : Within r α c b b' l l' t) (L : Late r α c e b b' l l' g k₀ k₁ R t)
    (A : ∀ β p, Led b b' l l' β p → Holds r α c e β p R t) (G : Starts r α c e b b' l l' g R t) (rest : ∀ f, Fol e f → f ≠ g → (plc r α c t f).2 = R ∧ (tgt r α c t f).2 = R)
    (gf : (tgt r α c t g).2 ≤ (plc r α c t g).2 ∨ TopNear r α c R g t)
    (ray : ∃ f, Half e b' f ∧ ∃ v v' : ℝ, 0 ≤ v ∧ v ≤ v' ∧ v' ≤ 1 ∧ plc r α c t l' = partWay (b', R) (sg e w.1.col b' R f) v ∧ tgt r α c t l' = partWay (b', R) (sg e w.1.col b' R f) v')
    (h : (plc r α c t g).2 ≤ rowOf w.1.col R g ∨ offs b' (plc r α c t l').1 < 0) : Exit r α c e b b' l l' g k₀ k₁ a R t := by
  have D := C.D
  obtain ⟨f₀, hf₀, v, v', v0, vv, v1, e1, e2⟩ := ray
  refine ⟨⟨C, Tw, Wi, ⟨L.lo, fun f hf => ?_, (L.y b l (.inl ⟨rfl, rfl⟩)).1, (L.y b' l' (.inr ⟨rfl, rfl⟩)).1, (L.y b l (.inl ⟨rfl, rfl⟩)).2, (L.y b' l' (.inr ⟨rfl, rfl⟩)).2, ?_, fun _ i hi _ hd => ?_⟩,
    L, A, rest k₀ Tw.h0.1 Tw.n0, rest k₁ Tw.h1.1 Tw.n1⟩, fun r1 i hi => ?_, G⟩
  · by_cases fg : f = g
    · subst fg; exact gf.imp id fun h => .inr ⟨rfl, h⟩
    · obtain ⟨h1, h2⟩ := rest f hf fg; exact .inl (by rw [h1, h2])
  · rcases h with h | h
    · exact .inl ⟨g, C.hg.1, h⟩
    refine .inr ⟨fun f hf fg => rest f hf.1 fg, .inl ?_⟩
    obtain ⟨a2, -, a1⟩ := sg_low (R := R) C (D.lead' 0).1 hf₀
    rw [e1, ray_offs D.b0'] at h
    have vp : 0 < v := by
      rcases v0.eq_or_lt with h' | h'
      · rw [← h', zero_mul] at h; exact absurd h (lt_irrefl _)
      · exact h'
    rw [e1, e2, ray_offs D.b0', ray_offs D.b0', ray_snd, ray_snd]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · obtain ⟨h1, h2⟩ := rest i hi.1 (other_ne C hi)
    rw [h1, h2] at hd; rcases hd with hd | hd <;> exact absurd hd (lt_irrefl _)
  · have ra := half_ranks C r1
    have up : ∀ k, Half e b' k → Up r α c R k t := fun k hk => by
      obtain ⟨h1, h2⟩ := rest k hk.1 (other_ne C hk)
      have := rowOf_le w.1.col R k
      unfold Up; rw [h1, h2]; exact ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := rest i hi.1.1 (other_ne C hi.1)
    rw [sg_pt ra hf₀] at e1 e2
    exact .inr (.inl ⟨fun k hk _ => up k hk, .inl ⟨up i hi.1, .inl (by rw [h1, h2]), .inr (.inl ⟨f₀, hf₀, v, v', v0, vv.trans v1, v0.trans vv, v1, e1, e2, fun h => absurd vv (not_le.2 h)⟩)⟩⟩)

theorem twin_ne (Tw : Twin e b g k₀ k₁) : k₀ ≠ k₁ := fun h => by have := Tw.lt; rw [h] at this; exact lt_irrefl _ this

namespace Home

variable (P : Home r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (Tw : Twin e b g k₀ k₁) (O : Opn r α c e b b' l l' T) (tT : t ≤ T)
include P C

/-- The places are a `SevenLastBadInside.Spot`, by the last alternative of its `Stage`. -/
theorem spot : Spot (plc r α c t) w.1.col e b b' l l' g a R := by
  have D := C.D
  have tm := team_in D P.win.1 P.win.2
  have ff : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Fol e f := fun hf => (fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)
  obtain ⟨g1, g2, -⟩ := of_half D.n5 (D.cells t) C.hg
  exact ⟨tm, D.even, C.n8, D.lead t, D.lead' t, D.ne, C.cg, g1.foll, g2, fun f hf => C.one f (ff hf), C.two, C.mem, fun f hf => (P.late.lo f (ff hf)).1.2,
    (P.late.y b l (.inl ⟨rfl, rfl⟩)).1.1.2, (P.late.y b' l' (.inr ⟨rfl, rfl⟩)).1.1.2,
    .inr ⟨fun f hf _ hg => (P.rest f (ff hf) hg).1, .inr (.inr (.inr (.inr ⟨P.inl.1, P.inl.2.1⟩)))⟩⟩

/-- Two followers of one half on `R`, both different from a given follower. -/
theorem two_rest (hb : Base w.1.n β) (hk : Half e β k) (hk' : Half e β f) (ne : k ≠ f) (n0 : k ≠ g) (n1 : f ≠ g) : Two (plc r α c t) R k f ∧ w.1.col k = a ∧ w.1.col f = a := by
  have D := C.D
  obtain ⟨a1, a2, -⟩ := of_half D.n5 (D.cells t) hk
  obtain ⟨b1, b2, -⟩ := of_half D.n5 (D.cells t) hk'
  exact ⟨⟨ne, a1.foll, b1.foll, ⟨β, hb, a2, b2⟩, (P.rest k hk.1 n0).1, (P.rest f hk'.1 n1).1⟩, C.one k hk.1 n0, C.one f hk'.1 n1⟩

include Tw in
/-- A good view of a leader is a service in order under `R`. -/
theorem sound (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : Service.InOrder w.1.col (plc r α c t) (plc r α c t) R := by
  obtain ⟨W2, ca⟩ := P.two_rest C (C.D.lead t).1 Tw.h0 Tw.h1 (twin_ne Tw) Tw.n0 Tw.n1
  exact (((P.spot C).lead W2 ca hp).2 hS).2.2

include Tw O tT in
/-- **What the looks read**, as in `SevenLastPairLost.Facts`. -/
theorem facts : SevenLastPairLost.Facts r α c e b b' l l' g R t := by
  have D := C.D
  have S := P.spot C
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast (ranks C.cg C.two C.mem).1
  obtain ⟨W2, ca⟩ := P.two_rest C (D.lead t).1 Tw.h0 Tw.h1 (twin_ne Tw) Tw.n0 Tw.n1
  refine ⟨fun i hi hl => ?_, fun β p hp hG => ⟨fun f hf => ?_, ?_⟩, fun β p hp hB => ?_⟩
  · have ii := foll_of C hi t
    obtain ⟨k, k', W3, ca', ki, ki'⟩ : ∃ k k', Two (plc r α c t) R k k' ∧ (w.1.col k = a ∧ w.1.col k' = a) ∧ k ≠ i ∧ k' ≠ i := by
      rcases SevenLastCaseOne.half_own D (SevenRowGroups.colOf e i) with ho | ho
      · obtain ⟨f, f', ff', fi, fi', ⟨f1, f2⟩, f3, f4⟩ := S.others (D.lead' t).1 i
        have h1 := half_of D.n5 (D.cells t) S.tm f1 f2
        have h2 := half_of D.n5 (D.cells t) S.tm f3 f4
        obtain ⟨h3, h4⟩ := P.two_rest C (D.lead' t).1 h1 h2 ff' (other_ne C h1) (other_ne C h2)
        exact ⟨f, f', h3, h4, fi, fi'⟩
      · have nk : ∀ {k}, Half e b k → k ≠ i := fun {k} hk h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (SevenRowGroups.on_col k) hk.2 (h ▸ ho))
        exact ⟨k₀, k₁, W2, ca, nk Tw.h0, nk Tw.h1⟩
    rcases S.foll W3 ca' ki ki' (O.no_wait tT) (no_home_in D P.win.1 P.win.2) ii.foll (D.look hl).2.2 with h | ⟨β, p, hp, o, q, q1, q2, e1, h1, h2, h3⟩ | ⟨h1, -⟩
    · exact .inl (by rw [h])
    · have hh := half_of D.n5 (D.cells t) S.tm ii.foll o
      refine .inr (.inl ⟨β, p, D.third hp, hh, q, q1, q2, by rw [← at_col D.n5 (D.cells t) hi]; exact e1, fun f hf lt => ?_, h2, h3⟩)
      obtain ⟨j1, j2, j3⟩ := of_half D.n5 (D.cells t) hf
      refine h1 f j1.foll j2 ?_
      rw [j3, (of_half D.n5 (D.cells t) hh).2.2]; exact lt
    · have h2 := P.inl.1
      rw [h1 b l (D.lead t), SevenRowGroups.offs_base D.b0] at h2
      exact absurd h2 (lt_irrefl _)
  · by_cases fg : f = g
    · rw [fg]; exact P.gup.le
    · rw [(P.rest f hf fg).1]; linarith [rowOf_le w.1.col R f]
  · have hL := hp.lead D t
    obtain ⟨f, hf, v, v', v0, v0', e1, e2, -, v1, v1', m, n, q⟩ := SevenLastInside.good_ray D.n5 (D.cells t) S.tm hL (P.sound C Tw hL hG.2) W2.fk W2.rk (D.look hG.1).2.2
    exact ⟨f, hf, v, v', v0, v1, v0', v1', e1, e2, m, n, q⟩
  · have lo : ∀ f, Fol e f → R - 5 / 2 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ R := fun f hf => (P.late.lo f hf).1
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastBadInside.low_bad O.symm hκ lo P.win.2 P.win.1 tT hB (P.late.y β p (.inl ⟨rfl, rfl⟩)).1.1.1
    · exact SevenLastBadInside.low_bad O hκ lo P.win.1 P.win.2 tT hB (P.late.y β p (.inr ⟨rfl, rfl⟩)).1.1.1

include Tw O tT in
/-- One event keeps the followers but `g` on `R`: `l'` is not on a signal point, and a call from `l` needs `g` on its row. -/
theorem rest_next (hf : Fol e f) (fg : f ≠ g) : (plc r α c (t + 1) f).2 = R ∧ (tgt r α c (t + 1) f).2 = R := by
  have D := C.D
  obtain ⟨h1, h2⟩ := P.rest f hf fg
  rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
  rw [e2]; refine ⟨h1, ?_⟩
  rcases (P.facts C Tw O tT).foll f hf hl with h | ⟨β, p, hp, hh, q, q1, q2, e1, cl, -⟩ | ⟨-, ⟨-, h⟩, -⟩
  · exact h.trans h1
  · exfalso
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P.gup.ne' (cl g C.hg (C.first f hh fg))
    · obtain ⟨a1, -⟩ := SevenRowGroups.sig_point (Ξ := R) D.n5 D.even (D.lead' t).1 (SevenRowGroups.on_col f) hh.2 (SevenRowGroups.foll_far hh.1 (D.lead' t).1) q1 q2
      rw [← e1, P.home, SevenRowGroups.offs_base D.b0'] at a1
      exact lt_irrefl _ a1
  · exact absurd h1 h.ne

include Tw O tT in
/-- `g` goes down, or stays at most `1/4` below `R`. -/
theorem g_next : (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 ∨ TopNear r α c R g (t + 1) := by
  have D := C.D
  rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rcases P.gf with h | ⟨h1, h2⟩
    · left; rw [e2, e1, SevenOver.part_snd]; exact mix_ge b0 b1 h le_rfl
    · right; unfold TopNear; rw [e2, e1, SevenOver.part_snd]; exact ⟨mix_ge b0 b1 h1 h2, h2⟩
  · left; rw [e2]
    rcases (P.facts C Tw O tT).foll g C.hg.1 hl with h | ⟨-, -, -, -, -, -, -, -, -, -, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h
    · exact absurd rfl h

/-- Beyond the ray of `g`, no view of a leader is good: a good view has `l` on the ray of `g`. -/
theorem no_sound (Tw : Twin e b g k₀ k₁) (hc : 0 < cross e w.1.col b R g (plc r α c t l)) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  have D := C.D
  have hI := P.sound C Tw hp hS
  have tm := team_in D P.win.1 P.win.2
  obtain ⟨Se, Od⟩ : Serve w.1.col (plc r α c t) (plc r α c t) R ∧ Ord w.1.col (plc r α c t) (plc r α c t) R := by
    rcases hI.1 with h | F
    · exact h
    exfalso
    have h3 := (abs_le.1 (F.foll k₀ (foll_of C Tw.h0.1 t).foll).2.1).2
    unfold gap at h3
    rw [(P.rest k₀ Tw.h0.1 Tw.n0).1] at h3
    linarith [rowOf_le w.1.col R k₀]
  obtain ⟨f, hf, ho, v, -, v0, v1, -, -, e1, -⟩ := Se.lead b l (D.lead t)
  have hh := half_of D.n5 (D.cells t) tm hf ho
  have e1' : plc r α c t l = partWay (b, R) (sg e w.1.col b R f) v := by rw [e1, sg_eq D.n5 (D.cells t) hh.1]; rfl
  by_cases fg : f = g
  · subst fg
    rw [e1', cross_ray D.b0, cross_self, mul_zero] at hc
    exact lt_irrefl _ hc
  have vp : 0 < v := lt_of_le_of_ne v0 fun h => by
    have := P.inl.1
    rw [e1', ray_offs D.b0, ← h, zero_mul] at this
    exact lt_irrefl _ this
  obtain ⟨g1, g2, g3⟩ := of_half D.n5 (D.cells t) C.hg
  refine P.gup.ne' ((Od b l (D.lead t)).1 f hf ho v vp v1 e1 g g1.foll g2 ?_)
  rw [g3, (of_half D.n5 (D.cells t) hh).2.2]; exact C.first f hh fg

include Tw O tT in
/-- `l` stays strictly below `R`. -/
theorem l_low : (plc r α c (t + 1) l).2 < R ∧ (tgt r α c (t + 1) l).2 < R := by
  have D := C.D
  obtain ⟨o, y1, y2⟩ := P.inl
  have F := P.facts C Tw O tT
  rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · rw [e1, e2, SevenOver.part_snd]; exact ⟨mix_lt b0 b1 y1 y2, y2⟩
  rw [e2]; refine ⟨y1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨-, f, hf, v, v', v0, v1, v0', v1', p1, p2, -, hn, hq⟩ := F.good b l (.inl ⟨rfl, rfl⟩) ⟨hl, hS⟩
    have vp : 0 < v := lt_of_le_of_ne v0 fun h => by
      rw [p1, ray_offs D.b0, ← h, zero_mul] at o
      exact lt_irrefl _ o
    obtain rfl : f = g := by
      by_contra fg
      exact P.gup.ne' (hn (.inl vp) g C.hg (C.first f hf fg))
    have : v ≤ v' := not_lt.1 fun h => P.gup.ne' (hq h)
    have a2 := (sg_low (R := R) C (D.lead 0).1 hf).1
    rw [p2, ray_snd]; nlinarith
  · exact (F.bad b l (.inl ⟨rfl, rfl⟩) ⟨hl, hS⟩).1.trans_lt y1

end Home

/-- **`l` back on its base column, or outside, below `R`, ends the run**: `SevenLastMono.over_of_sunk` with the two leaders in the other order.  Nothing is asked of `g`. -/
theorem back_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (r0 : (plc r α c t k₀).2 = R ∧ (tgt r α c t k₀).2 = R)
    (r1 : (plc r α c t k₁).2 = R ∧ (tgt r α c t k₁).2 = R) (rim : SevenHaltSix.Rim r α c b l t) (y : (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R)
    (y' : (plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := K.O.duo
  have one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => K.one i h1 (D.inner 0 h2)
  have near : |R - R| ≤ 1 / 4 := by rw [sub_self, abs_zero]; norm_num
  have pos : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ min z (2 / 5) := fun h => le_min h (by norm_num)
  obtain ⟨v, h1, h2⟩ := SevenLastMono.over_of_sunk (R := R) D.symm (by have := K.n8; omega) K.O.frame K.low.symm K.hN K.hJ (fun p hp => K.hP p hp.symm) (k₀ := k₀) (k₁ := k₁) (u := u)
    ⟨(M.f0 t).foll, (M.f1 t).foll, (M.fu t).foll, (one k₁ M.n1 (M.f1 t)).trans (one k₀ M.n0 (M.f0 t)).symm, (one u M.nu (M.fu t)).trans (one k₀ M.n0 (M.f0 t)).symm, M.lt t,
      (M.away t b' (D.lead' t).1 D.ne.symm).2, M.o0 t, M.o1 t⟩ (M.f0 t) (M.f1 t) (M.fu t)
    ⟨r0.1, r0.2, by rw [r1.1]; exact near, by rw [r1.2]; exact near, rim, by unfold SevenLastMono.Below; linarith [pos rim.1], .inl (by linarith [pos rim.2.1]), fun _ => y'⟩ hE
  exact K.O.opn v h1 h2

/-- **A bad look of `l'` from home ends the run**: `SevenLastLeft.base_look_ends`, which asks nothing of `g`. -/
theorem home_look_ends (P : Home r α c e b b' l l' g k₀ k₁ R t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') (tT : t ≤ T)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  have D := K.O.duo
  obtain ⟨i, j, ig, jg, i1, j1, i2, j2, lt⟩ := K.pair (D.lead' t).1 t
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  have rr : ∀ {f}, f ≠ g → Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = R ∧ tgt r α c t f = plc r α c t f := fun {f} fg hf => by
    have ff := (fol_iff D.n5 (D.cells t)).2 hf
    obtain ⟨h1, h2⟩ := P.rest f ff fg
    exact ⟨h1, Prod.ext (by rw [at_col D.n5 hc ff, at_col D.n5 (D.cells t) ff]) (h2.trans h1.symm)⟩
  exact SevenLastLeft.base_look_ends K jg ig j1 i1 j2 i2 lt (rr jg j1) (rr ig i1) hl P.home (no_home_in D P.win.1 P.win.2) hS (fun _ => ⟨P.inl.2.1.le, P.inl.2.2.le⟩) tT hE

/-- **One event while `l'` is at home**: `Home` stays, or `Exit` holds.  `l` goes on beyond the ray of `g`. -/
theorem home_next (P : Home r α c e b b' l l' g k₀ k₁ R t) (C : Cast r α c e b b' l l' g a) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (Tw : Twin e b g k₀ k₁) (tT : t + 1 ≤ T) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    Home r α c e b b' l l' g k₀ k₁ R (t + 1) ∨ Exit r α c e b b' l l' g k₀ k₁ a R (t + 1) := by
  have D := C.D
  have O := K.O
  have F := P.facts C Tw O (by omega)
  have L' := late_next P.late F C P.win Tw
  have A' := fun β p hp => holds_next P.late F C O P.win (by omega) hp (P.holds β p hp)
  have G' := P.starts.next P.late F C P.win
  have rest' := fun f hf fg => P.rest_next C Tw O (by omega) (f := f) hf fg
  have gf' := P.g_next C Tw O (by omega)
  have y := P.l_low C Tw O (by omega)
  have y1' := (L'.y b' l' (.inr ⟨rfl, rfl⟩)).1
  -- `l` stays inside
  have lin : offs b (plc r α c (t + 1) l).1 < 0 := by
    by_contra h
    rw [not_lt] at h
    refine back_ends K M (rest' k₀ Tw.h0.1 Tw.n0) (rest' k₁ Tw.h1.1 Tw.n1) ?_ y ⟨y1'.1.2, y1'.2.2⟩ hE
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0] at h
      have o := P.inl.1
      unfold SevenHaltSix.Rim
      rw [e2, e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0]
      have key : ∀ {z : ℝ}, z ≤ 0 → offs b (plc r α c t l).1 + γ * (z - offs b (plc r α c t l).1) ≤ 0 := fun h1 => mix_le b0 b1 o.le h1
      exact ⟨h, not_lt.1 fun h' => absurd (mix_lt b0 b1 o h') (not_lt.2 h), fun h' => not_le.1 fun h1 => absurd (key h1) (not_le.2 h')⟩
    · rw [e2] at h; exact absurd P.inl.1 (not_lt.2 h)
  -- the leader `l'`
  obtain ⟨f, hf, v, v', v0, vv, v1, p1, p2, ho⟩ : ∃ f, Half e b' f ∧ ∃ v v' : ℝ, 0 ≤ v ∧ v ≤ v' ∧ v' ≤ 1 ∧ plc r α c (t + 1) l' = partWay (b', R) (sg e w.1.col b' R f) v ∧
      tgt r α c (t + 1) l' = partWay (b', R) (sg e w.1.col b' R f) v' ∧ (offs b' (plc r α c (t + 1) l').1 < 0 ∨ plc r α c (t + 1) l' = (b', R)) := by
    have z0 : ∀ S : ℝ × ℝ, partWay (b', R) S 0 = (b', R) := fun S => by unfold partWay; exact Prod.ext (by simp) (by simp)
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · obtain ⟨f, hf, v, v0, v1, h⟩ := P.ray
      have a1 := (sg_low (R := R) C (D.lead' 0).1 hf).2.2
      have e1' : plc r α c (t + 1) l' = partWay (b', R) (sg e w.1.col b' R f) (γ * v) := by
        rw [e1, h, P.home]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
      refine ⟨f, hf, γ * v, v, mul_nonneg b0 v0, by nlinarith, v1, e1', by rw [e2, h], ?_⟩
      rcases (mul_nonneg b0 v0).eq_or_lt with h' | h'
      · right; rw [e1', ← h', z0]
      · left; rw [e1', ray_offs D.b0']; nlinarith
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨-, f, hf, v, v', v0, v1, v0', v1', q1, q2, -⟩ := F.good b' l' (.inr ⟨rfl, rfl⟩) ⟨hl, hS⟩
      exact ⟨f, hf, 0, v', le_rfl, v0', v1', by rw [z0]; exact P.home, q2, .inr P.home⟩
    exact (home_look_ends P K hl hS (by omega) hE).elim
  have W' : Within r α c b b' l l' (t + 1) := ⟨lin.le, by
    have a1 := (sg_low (R := R) C (D.lead' 0).1 hf).2.2
    rw [p1, ray_offs D.b0']; nlinarith⟩
  rcases le_or_gt (plc r α c (t + 1) g).2 (rowOf w.1.col R g) with gd | gu
  · exact .inr (exit_of_rest C Tw W' L' A' G' rest' gf' ⟨f, hf, v, v', v0, vv, v1, p1, p2⟩ (.inl gd))
  rcases ho with ho | ho
  · exact .inr (exit_of_rest C Tw W' L' A' G' rest' gf' ⟨f, hf, v, v', v0, vv, v1, p1, p2⟩ (.inr ho))
  · exact .inl ⟨W', L', A', G', rest', gf', gu, ho, ⟨f, hf, v', v0.trans vv, v1, p2⟩, lin, y⟩

/-- **`l'` at home: over in time.**  `g` near `R` and the rest in order (`Ready`), all other followers at rest on `R`, `l` not at the signal point of `g`; `l` looks from strictly inside
while `l'` is on its base column.  Within two epochs `Exit` holds, or `l` is back at its base below `R`, or `l'` has a bad view at home. -/
theorem home_ends (I : Ready r α c b e l g R s) (F₀ : RestOnRow r α c g R s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hz : plc r α c s l ≠ signalFor w.1.col (plc r α c s) b R g) (hl : r.Looks s l) (h1 : offs b (plc r α c s l).1 < 0) (h0 : ¬ offs b' (plc r α c s l').1 < 0) (sT : s ≤ T)
    (hE : r.EpochsBetween (2 + sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) (s + 1) T) : False := by
  obtain ⟨Wi, C, P⟩ := reads_of_ready I K M
  have D := C.D
  have Tw := twin_of C M (team_in D Wi.1 Wi.2)
  have L := P.late C Tw
  have hb := (D.lead 0).1
  -- the state at `s`
  have H₀ : Home r α c e b b' l l' g k₀ k₁ R s := by
    obtain ⟨f, hf, v, v', v0, v1, v0', v1', e1, e2, -⟩ := P.ray'
    obtain ⟨u, u', u0, uu, u1, p1, p2⟩ := P.ray
    have a1 := (sg_low (R := R) C (D.lead' 0).1 hf).2.2
    obtain ⟨a2, -, a3⟩ := sg_low (R := R) C hb C.hg
    have z : v = 0 := by
      rcases v0.eq_or_lt with h | h
      · exact h.symm
      · refine absurd ?_ h0
        rw [e1, ray_offs D.b0']; nlinarith
    have up : 0 < u := lt_of_le_of_ne u0 fun h => by
      rw [p1, ray_offs D.b0, ← h, zero_mul] at h1
      exact lt_irrefl _ h1
    refine ⟨Wi, L, fun β p hp => P.holds C hp, P.starts C, fun f hf fg => ?_, .inr ⟨P.top.1.1, P.top.2.1⟩, by linarith [P.top.1.1, rowOf_le w.1.col R g], ?_, ⟨f, hf, v', v0', v1', e2⟩, h1, ?_⟩
    · obtain ⟨h2, h3⟩ := F₀ f fg (foll_of C hf s)
      exact ⟨h2, by rw [h3]; exact h2⟩
    · rw [e1, z]; unfold partWay; exact Prod.ext (by simp) (by simp)
    · rw [p1, p2, ray_snd, ray_snd]; exact ⟨by nlinarith, by nlinarith⟩
  -- one event moves `l` on beyond the ray of `g`
  have cb : ∀ {t}, t ≤ T → Home r α c e b b' l l' g k₀ k₁ R t → 0 ≤ cross e w.1.col b R g (plc r α c t l) → BadAt r α c l t → 0 < cross e w.1.col b R g (tgt r α c (t + 1) l) :=
    fun {t} tT P h hB => by
      obtain ⟨m1, m2, m3, -⟩ := (P.facts C Tw K.O tT).bad b l (.inl ⟨rfl, rfl⟩) hB
      exact cross_down_lt D.n5 D.even hb C.hg P.inl.2.1.le h ((min_le_right _ _).trans m2) m1 fun _ => m3
  obtain ⟨T₂, E, E'⟩ := epochs_add 2 hE
  have hT := epochs_le E'
  have hS : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) T₂ T := epochs_fewer E' (by unfold SevenLastDown.sentEpochs SevenLastDown.closeEpochs; omega)
  have hx : ∀ {v}, v ≤ T₂ → ¬ Exit r α c e b b' l l' g k₀ k₁ a R v := fun hv ⟨h1, h2, h3⟩ => entry_ends h1 h2 h3 K (epochs_earlier hv E')
  have key : ∀ t, s + 1 ≤ t → t ≤ T₂ → Home r α c e b b' l l' g k₀ k₁ R t ∧ (0 ≤ cross e w.1.col b R g (plc r α c t l) ∧ 0 < cross e w.1.col b R g (tgt r α c t l)) ∧
      ((∃ q, s + 1 ≤ q ∧ q < t ∧ r.Looks q l) → 0 < cross e w.1.col b R g (plc r α c t l)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro h2
      have c0 : cross e w.1.col b R g (plc r α c s l) = 0 := by
        obtain ⟨u, -, -, -, -, p1, -⟩ := P.ray
        rw [p1, cross_ray D.b0, cross_self, mul_zero]
      obtain ⟨_, z, W⟩ := I
      have hB : BadAt r α c l s := ⟨hl, (SevenLastCaseOne.rises_looks K M W hz sT).2.1 b l (D.lead s)⟩
      refine ⟨(home_next H₀ C K M Tw (h2.trans hT) (epochs_earlier h2 hS)).resolve_right (hx h2), ⟨?_, cb sT H₀ c0.ge hB⟩, fun ⟨q, q1, q2, _⟩ => by omega⟩
      rw [(D.look hl).2.1, c0]
    | succ t ht ih =>
      intro h2
      obtain ⟨P, ⟨c1, c2⟩, c3⟩ := ih (by omega)
      refine ⟨(home_next P C K M Tw (h2.trans hT) (epochs_earlier h2 hS)).resolve_right (hx h2), ?_⟩
      rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl', -, -, -⟩
      · rw [e2, e1, cross_mix D.b0]
        refine ⟨⟨mix_ge b0 b1 c1 c2.le, c2⟩, fun ⟨q, q1, q2, q3⟩ => ?_⟩
        have c4 : 0 < cross e w.1.col b R g (plc r α c t l) := by
          rcases Nat.lt_or_ge q t with h | h
          · exact c3 ⟨q, q1, h, q3⟩
          · obtain rfl : q = t := by omega
            rw [← (D.look q3).1]; exact c2
        have := mix_lt b0 b1 (neg_neg_of_pos c4) (neg_neg_of_pos c2)
        linarith
      · have h3 : 0 < cross e w.1.col b R g (plc r α c t l) := by rw [← (D.look hl').1]; exact c2
        have h4 := cb (by omega) P h3.le ⟨hl', P.no_sound C Tw h3 (D.lead t)⟩
        rw [(D.look hl').2.1]
        exact ⟨⟨h3.le, h4⟩, fun _ => h3⟩
  obtain ⟨u₁, ⟨u₁', G₁, x₁⟩, G₂⟩ := epochs_add (b := 1) 1 E
  obtain ⟨u₂', G₂, x₂⟩ := G₂
  have x₁ : u₁' ≤ u₁ := x₁
  have x₂ : u₂' ≤ T₂ := x₂
  obtain ⟨q₁, q1, q2, q3, -⟩ := SevenLooseCut.next_look D G₁ l
  obtain ⟨q₂, q4, q5, q6, -⟩ := SevenLooseCut.next_look D G₂ l'
  have ne : q₁ ≠ q₂ := fun h => SevenLastSent.leaders_ne D (SevenNoSink.looks_same q6 (h ▸ q3))
  obtain ⟨P, -, c3⟩ := key q₂ (by omega) (by omega)
  exact home_look_ends P K q6 (P.no_sound C Tw (c3 ⟨q₁, q1, by omega, q3⟩) (D.lead' q₂)) (by omega) (epochs_earlier (by omega) hS)

/-- **(2) From `Climbing`, both kinds**: a leader looks from strictly inside its base while `g` is still on its way up.  No hypothesis is made on the stretch after `s`. -/
theorem climbing_ends (I : Climbing r α c b b' e l l' g R s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (sT : s ≤ T)
    (hE : r.EpochsBetween (2 + sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) (s + 1) T) : False := by
  obtain ⟨I, F, -, h⟩ := I
  by_cases h0 : offs b' (plc r α c s l').1 < 0
  · exact ready_ends (ready_of_lift I) K M h0 (epochs_earlier (Nat.le_succ s) (epochs_fewer hE (by omega)))
  rcases h with ⟨-, h⟩ | ⟨hl, h1, -⟩
  · exact h0 h
  by_cases hz : plc r α c s l = signalFor w.1.col (plc r α c s) b R g
  · exact SevenLastCaseOne.arrived_ends K M I hz (epochs_earlier (Nat.le_succ s) (epochs_fewer hE (by omega)))
  · exact home_ends (ready_of_lift I) F K M hz hl h1 h0 sT hE

/-- **From `Sent` the start is over in time, wherever `l'` is.**  Within one epoch `l'` looks: from its base column (`SevenLastSent.sent_base_ends`) or from strictly inside
(`SevenLastDown.sent_ends`); it is not outside in `Sent`. -/
theorem sent_all_ends {Z : ℝ × ℝ} (I : SevenLastLeft.Sent r α c b e l g k₀ k₁ R Z s) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z)
    (hE : r.EpochsBetween (1 + sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := K.O.duo
  obtain ⟨u₁, ⟨u₁', G₁, x₁⟩, G₂⟩ := epochs_add 1 hE
  have x₁ : u₁' ≤ u₁ := x₁
  have hT := epochs_le G₂
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D G₁ l'
  obtain ⟨t, t1, t2, hl, I'⟩ := SevenLastLeft.sent_look I K M hZ v1 (by omega) v3
  have G₃ : r.EpochsBetween (sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) (t + 1) T := epochs_earlier (by omega) G₂
  rcases (I'.views K M hZ (by omega)).2.2.2.lt_or_eq with h | h
  · exact SevenLastDown.sent_ends I' K M (hZ t).symm h (epochs_earlier (Nat.le_succ t) G₃)
  · exact SevenLastSent.sent_base_ends I' K M hZ (by omega) hl (SevenHaltSix.base_of_offs D.b0' h) (epochs_fewer G₃ (by unfold SevenLastDown.sentEpochs SevenLastDown.closeEpochs; omega))

/-- The number of epochs from `SevenLastHeld.Begins` to the end of the start.  It depends on the parameters only. -/
def startEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := 3 + (2 + sentEpochs n κ ρ H J N S)

/-- **(3) From `Begins`, `g` next to its base and in the half of `l`: over in time.** -/
theorem begins_half_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := by
  obtain ⟨k₀, k₁, u, t, M, -, tT, E, h⟩ := SevenLastCaseOne.case_one_inside K og C B
    (Q := 2 + sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) (by unfold SevenLastDown.sentEpochs SevenLastDown.closeEpochs; omega)
    (epochs_fewer hE (by unfold startEpochs; omega))
  have E₁ := epochs_earlier (Nat.le_succ t) (epochs_fewer E (by omega : sentEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) ≤ _))
  rcases h with ⟨-, h0, I⟩ | ⟨W, -, -, h0⟩ | I
  · exact SevenLastDown.sent_ends I K M rfl h0 E₁
  · exact waits_ends W K M h0 E₁
  · exact climbing_ends I K M tT E

/-- **(3) From `Begins`, `g` next to its base, in either half: over in time.** -/
theorem begins_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : False := by
  rcases SevenLastCaseOne.half_own K.O.duo (x₀ g).1 with h | h
  · exact begins_half_ends K h C B hE
  · exact begins_half_ends K.symm h C B hE

/-- **Even teams, `n ≥ 8`: from a state at rest with both leaders on their base columns, whose next step is a last step (`SevenLooseInner.LastStep`), the start is over in time.** -/
theorem over_of_restStep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : SevenLooseBreak.Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1) + startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastHeld.over_or_begins_of_restStep D n8 hF hH hN hJ h0 hb h E₁ with ⟨u, h1, h2⟩ | ⟨g, a, R, s, K₁, C, -, h2, B, -⟩
  · exact hO u (h1.trans hT) h2
  · exact begins_ends { K₁ with O := ⟨D, hF, hO⟩ } C B (epochs_earlier h2 E₂)

end SevenLastStart

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
