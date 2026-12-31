module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStaleStart

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Dropped` and the history of case B

Hub task 8012, after 7989 (`SevenLastHomeOutDroppedThree.lean`), 7941 (`SevenLastHomeOutDropped.lean`) and 7990 (`SevenLastHomeOutStaleStart.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation],
pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is settled, with the answer no;
item (1) is settled for all false starts but those that are a `FarStart`.

An *old target* is one from a look before the present state.  A run is *open* up to `T` if the start is not over at any time up to `T`.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders are at their ends `(b, H)`, `(b', H)`, and `l'` looks
and has a good view, but `l` still has an old target straight below.  A follower is **`Near`** `H` if its place and its target are within `1/4` of `H`, and on `H` unless no other follower has its colour (and there are two colours).  **`FarStart`** (7990), a condition on
one state: a false start with a follower that is not `Near`.  **`Drop`**: a homecoming with all followers at rest and `l` at its end with an old target straight below.  **`Dropped`** (7924), **`HomeDropped`** (7924) and **`HomeMet`** (7941, `HomeDropped` without its case
`Dropped`) are the accepted definitions.

## Results

1. **After a false start with all followers `Near` there is no `Lift`** (`near_no_lift`), however long the run goes on.  So the history false start, `Halfway`, `Lift`, `Dropped` excludes itself, unless the false start is a `FarStart` (`far_of_lift`, `dropped_history`).
   Before, such a start was known to be over in time (`SevenLastHomeOutStaleStart.near_ends`), which does not say that `Lift` and `Dropped` do not occur in it.
2. **`Drop` and `Dropped` exclude each other in an open run** (`drop_or_dropped`), in either order and on any heights.  The reduction of 7924 comes to `Dropped` only from a `Drop` (`Falsely`, `falsely_or_dropped`).  So on this way `Dropped` never occurs in an open run.
3. **`HomeMet` is not strictly smaller than `HomeDropped`**: in a run that is open up to `T` they are the same, on the same times (`homeDropped_iff`).  Where `HomeDropped` holds and `HomeMet` does not, the start is over by `T` (`over_of_strict`).  No number of epochs
   is asked for.  So `Dropped` can be left out of the residual with no loss, and `HomeMet` is the residual without it.

## Why

* **Each colour is on two robots.**  At a `Lift` the leaders share a colour that no follower has, so each follower has the colour of another follower (`case_twin`), and all followers are exactly on their rows under one height `Z`.
* **All followers at rest at the false start**: up to the first `Lift` at most one follower is called (`Tracked` of 7924), so all others are still on `H`.  A follower of another colour than theirs is on a lower row, and so is its twin.  These are two followers off `H`.
* **One follower with an old target near `H`**: by `Near` no other follower has its colour, against `case_twin`.
* **After a `Drop`** the target of `l` stays below `H` up to the first `Lift` (`Falls`, `Served`, `Kept`), and there is none.  At `Dropped` the target of `l` is `(b, H')`, and followers that rest on `H` rest on `H'`.  So `Dropped` does not follow.
* **After a `Dropped`** the follower `f` has its target below its own row, and it never rests again at one height with all the others (`Aged`, `Slack`, `Bides` of 7941).  So `Drop` does not follow.

## Status

PROVED: proved here in full, from the accepted files.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers
have different colours).  *Times* are the inequalities between the times, all up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`homeDropped_iff`** (item 2) | Open, Eight | PROVED: `HomeDropped` if and only if `HomeMet`, on the same times |
| **`over_of_strict`** (item 2) | Duo, Eight, `hF : IsFrame` (a frame at the start), `h : HomeDropped`, `no : ¬ HomeMet` | PROVED: over at some time up to `T` |
| `outMet_of_outDropped` | Open, Eight, `h : OutDropped` | PROVED: `OutMet` |
| **`dropped_history`** (item 1) | Open, Eight, `F : FalseStart` at `τ`, `S : Halfway` at `x`, `L : Lift` at `v`, `R : Dropped` at `σ`, all on `H`, Times (`τ ≤ x ≤ v ≤ σ ≤ T`) | PROVED: `FarStart` at `τ`, and no `Drop` of `l` up to `T` |
| **`near_no_lift`** (item 1) | Open, Eight, Colours, `F : FalseStart` at `s`, `near` (all followers are `Near` `H` at `s`), `X : Halfway` at `x`, `L : Lift` at `v`, Times (`s ≤ x ≤ v ≤ T`) | PROVED: a contradiction |
| `far_of_lift` | as `near_no_lift`, without `near` | PROVED: `FarStart` at `s` |
| **`drop_or_dropped`** | Open, Eight, `h : Drop` at `σ`, `h' : Dropped` at `v`, Times (`σ ≤ T`, `v ≤ T`) | PROVED: a contradiction |
| `drop_no_stale` | Open, Eight, Colours, `h : Drop` at `σ`, `R : Stale` at `v`, Times (`σ ≤ v ≤ T`) | PROVED: a contradiction |
| `dropped_no_drop` | Open, `h : Dropped` at `s`, Times (`s ≤ t ≤ T`) | PROVED: no `Drop` at `t` |
| `hues_of_dropped` | `h : Dropped` | PROVED: Colours, one state |
| `case_twin` | Duo, `A : Apart` (the leaders share a colour that no follower has), `hf` (`f` is a follower) | PROVED: another follower has the colour of `f`; the same as `SevenLastHomeOutAjar.twin`, proved again since that import would make the closure 247 files (limit 245) |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.

**Not covered here**, neither proved nor refuted:

* **A `FarStart` in the history of case B.**  Neither an admitted run is given that goes from a first last step with the target of `l'` outside through `LastRise`, a `FarStart`, `Halfway` and `Lift` to `Dropped`, nor a proof that there is none.  So item (1) is not
  settled in full for `OutDropped` as it is written, since its false start may be a `FarStart`.  By `homeDropped_iff` this does not matter for the residual.
* **Whether a `FarStart` occurs in an admitted run at all**, and whether it is over in time: open since 7990.
* **`HomeMet` itself**: `Called` at the first look of `l'` at a homecoming, and `InLess`.  Taken over as they are; whether they occur is not shown.  Smaller residuals than `HomeMet` are in `SevenLastHomeOutStaleStart.lean`.
* `drop_or_dropped` is about a `Drop` of the same leader `l` as in `Dropped`; nothing is said about a `Drop` of `l'`.
* Runs that are over before `T`: there `HomeDropped` may hold without `HomeMet`; no such run is given.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutDroppedCase

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Opn)
open SevenRowGroups (offs_base)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two FalseStart Falls Drop)
open SevenLastHomeOutBack (OutCalled Falsely)
open SevenLastHomeOutFalse (Halfway Served half_two)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained (Stale)
open SevenLastHomeOutStale (foll_of Above Under)
open SevenLastHomeOutSkewed (Dropped OutDropped HomeDropped Sunk tracked_run wait_of)
open SevenLastHomeOutDropped (Aged Bides Slack OutMet HomeMet aged_of_dropped above_good)
open SevenLastHomeOutStaleStart (FarStart)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f : Fin w.1.n}
  {s t τ x v σ T : ℕ} {H H' X : ℝ}

/-! ## 1. No `Lift` after a false start with followers near `H` -/

/-- **While the leaders are `Apart`, each follower has the colour of another follower**: each colour is on two robots, and no leader has this one.  (Also `SevenLastHomeOutAjar.twin`, which is not imported here because of the limit on the imports.) -/
theorem case_twin (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hf : Fo r α c f) : ∃ k, k ≠ f ∧ Fo r α c k ∧ w.1.col k = w.1.col f := by
  obtain ⟨k, k1, k2⟩ := w.2.2.2 f
  refine ⟨k, k1, foll_of D (fun h => A.2 f hf ?_) (fun h => A.2 f hf ?_), k2⟩
  · rw [← h, k2]
  · rw [A.1, ← h, k2]

/-- **After a false start at which all followers are `Near` `H` there is no `Lift` on `H`**, however long the run goes on. -/
theorem near_no_lift (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (F : FalseStart r α c b b' l l' H s) (near : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H s j)
    (sx : s ≤ x) (X : Halfway r α c b b' l l' H x) (xv : x ≤ v) (vT : v ≤ T) (L : Lift r α c b b' l l' H v) : False := by
  have D := O.duo
  by_cases rest : ∀ j, Fo r α c j → (tgt r α c s j).2 = H
  swap
  · -- one follower has an old target off `H`, so its colour is its own among the followers
    push Not at rest
    obtain ⟨f, hf, ne⟩ := rest
    have ntwo : ¬ Two r α c f := fun h => ne ((near f hf).2 (.inl h)).2
    obtain ⟨k, kf, hk, kc⟩ := case_twin D L.apart hf
    have all : ∀ i, Fo r α c i → w.1.col i = w.1.col f := fun i hi => by
      by_cases h : i = f
      · rw [h]
      · by_contra hc
        exact ntwo ⟨i, k, h, kf, hi, hk, fun h' => hc (h'.trans kc)⟩
    obtain ⟨i, i', hi, hi', hc⟩ := hu
    exact hc ((all i hi).trans (all i' hi').symm)
  -- all followers rest on `H`
  obtain ⟨⟨hl, hS⟩, pH, p1, p2, p3, p4⟩ := id F
  have flat : ∀ j, Fo r α c j → (plc r α c s j).2 = H ∧ (tgt r α c s j).2 = H := fun j hj => ⟨pH j (D.inner s hj), rest j hj⟩
  have al : tgt r α c s l' = (b', H) := (D.look hl).1.trans p2
  have S₀ : Falls r α c b b' l l' H s := by
    refine ⟨near, by rw [p1]; exact (offs_base D.b0).ge, by rw [p1, offs_base D.b0]; norm_num, ⟨by rw [p3]; exact (offs_base D.b0).ge, by rw [p3, offs_base D.b0]; norm_num; exact p4⟩, ?_, .inl hu⟩
    rw [p2, al]; exact ⟨(offs_base D.b0').ge, (offs_base D.b0').ge⟩
  obtain ⟨-, -, t4⟩ := SevenLastHomeOutFalse.served_of S₀ D n8 (by rw [p1, p3]) hl hS
  have tm := SevenLastMono.team_in D (t := s) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  obtain ⟨g₀, -, hg, og, tg⟩ := half_two D n8 hu tm l
  -- the first `Halfway` at `y`
  have ex : ∃ y, s ≤ y ∧ Halfway r α c b b' l l' H y := ⟨x, sx, X⟩
  have yx : Nat.find ex ≤ x := Nat.find_min' ex ⟨sx, X⟩
  obtain ⟨y1, Y⟩ := Nat.find_spec ex
  have mx : ∀ t, s ≤ t → t < Nat.find ex → ¬ Halfway r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = y at yx y1 Y mx
  have sv : ∀ t, s ≤ t → t ≤ y → Served r α c b b' l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => t4
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) n8 hu (mx t ht (by omega)) hg og tg).1
  -- the first `Lift` at `u`
  have ev : ∃ u, y ≤ u ∧ Lift r α c b b' l l' H u := ⟨v, by omega, L⟩
  have uv : Nat.find ev ≤ v := Nat.find_min' ev ⟨by omega, L⟩
  obtain ⟨u1, L⟩ := Nat.find_spec ev
  have mv : ∀ t, y ≤ t → t < Nat.find ev → ¬ Lift r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ev h2 ⟨h1, h3⟩
  generalize Nat.find ev = u at uv u1 L mv
  have ty := SevenLastMono.team_in D (t := y) (by rw [Y.home, offs_base D.b0]) (by rw [Y.home', offs_base D.b0'])
  obtain ⟨g, g', Cr⟩ := crew_of D n8 ty (Y.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases Cr.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', Cr.mg', h1, h2⟩
  have kp : ∀ t, y ≤ t → t ≤ u → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of Y.serv D hu Y.home Y.home' Cr, past_of Y.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) Cr (mv t ht (by omega))).1, h2.next h1 O (by omega) Cr L.apart mh gh hc⟩
  obtain ⟨Kv, Pv⟩ := kp u u1 le_rfl
  obtain ⟨g₁, Z, K, A⟩ := aloft_of L Kv Pv D n8 hu Cr
  -- at the `Lift` all followers are on their rows under `Z`
  have rows : ∀ j, Fo r α c j → (plc r α c u j).2 = rowOf w.1.col Z j := by
    obtain ⟨β, p, a, Z', -, -, -, hr⟩ := L.view
    have h1 := hr g₁ K.mg.1
    have h2 := (A.rest g₁ K.mg).1
    have h3 := K.lev
    intro j hj
    have h4 := hr j hj
    unfold gap rowOf row at h1 h4
    unfold rowOf row at h3 ⊢
    linarith
  -- at most one follower has been called
  have Tr := tracked_run O n8 K (wait_of F al flat D n8 hu) p4 (y1.trans u1) (by omega) (fun j hj => flat j hj.1)
    (fun t h1 h2 => by
      rcases le_total t y with h | h
      · have S := sv t h1 h
        exact ⟨S.place.1, S.other.1, S.no_home D hg (S.rest D hg og tg).1⟩
      · have S := (kp t h h2).1
        exact ⟨S.place.1, S.other.1, S.no_home D Cr⟩)
    (fun t h1 h2 z hl hS => by
      rcases lt_or_ge t y with h | h
      · exact z.ne ((sv t h1 h.le).good D n8 hu (mx t h1 h) (D.lead' t) hl hS).1
      · have S := (kp t h h2.le).1
        obtain ⟨z₁, z'⟩ := SevenLastHomeOld.in_of_snd D hS
        have tt := SevenLastMono.team_in D z₁ z'
        rcases S.good O (by omega) Cr (mv t h h2) (D.lead' t) hl hS with ⟨k, -⟩ | ⟨⟨a, ha, Z', hF⟩, -⟩
        · exact z.ne k
        · exact mv t h h2 (S.lift D Cr L.apart z₁ tt (D.lead' t) hl ha hF))
    (fun t h1 h2 z => by
      rcases lt_or_ge t y with h | h
      · exact ((sv t h1 h.le).next O (by omega) n8 hu (mx t h1 h) hg og tg).2 z
      · exact ((kp t h h2.le).1.next O (by omega) Cr (mv t h h2)).2 z) rows
  -- but a follower off `H` has a twin, which is off `H` too
  obtain ⟨m, hm, cm⟩ := K.low
  have m1 : (plc r α c u m).2 < H := by rw [rows m hm]; linarith [K.below hm cm]
  obtain ⟨k, km, hk, kc⟩ := case_twin D L.apart hm
  have k1 : (plc r α c u k).2 < H := by
    have : rowOf w.1.col Z k = rowOf w.1.col Z m := by unfold rowOf; rw [kc]
    rw [rows k hk, this, ← rows m hm]; exact m1
  obtain ⟨f, -, others, -⟩ := Tr.resolve_left fun q => m1.ne (q.1 m hm).1
  by_cases mf : m = f
  · exact k1.ne (others k hk fun h => km (h.trans mf.symm)).1
  · exact m1.ne (others m hm mf).1

/-- **A false start with `Halfway` and `Lift` after it is a `FarStart`**, a condition on this one state: some follower has an old target off `H`, more than `1/4` off or beside other followers of two colours. -/
theorem far_of_lift (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (F : FalseStart r α c b b' l l' H s) (sx : s ≤ x) (X : Halfway r α c b b' l l' H x) (xv : x ≤ v) (vT : v ≤ T)
    (L : Lift r α c b b' l l' H v) : FarStart r α c b b' l l' H s := by
  refine ⟨F, ?_⟩
  by_contra no
  push Not at no
  refine near_no_lift O n8 hu F (fun j hj => ?_) sx X xv vT L
  have pj : (plc r α c s j).2 = H := F.2.1 j (O.duo.inner s hj)
  by_cases h : (tgt r α c s j).2 = H
  · exact ⟨by rw [pj, h, sub_self, abs_zero]; norm_num, fun _ => ⟨pj, h⟩⟩
  · obtain ⟨h1, h2, h3⟩ := no j hj h
    exact ⟨⟨by rw [pj, sub_self, abs_zero]; norm_num, h1⟩, fun k => (k.elim (absurd · h2) fun k => k h3).elim⟩

/-! ## 2. `Drop` and `Dropped` do not occur in one open run -/

/-- At `Dropped` two followers have different colours. -/
theorem hues_of_dropped (h : Dropped r α c b b' l l' H t) : Hues r α c := by
  obtain ⟨g, Z, K, -⟩ := h.skewed.stale.again.state
  obtain ⟨m, hm, cm⟩ := K.low
  exact ⟨m, g, hm, K.mg.1, cm⟩

/-- **After `Drop` there is no `Stale`, so no `Dropped`**: `l` keeps its target below `H` until a `Lift`, and there is none. -/
theorem drop_no_stale (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h : Drop r α c b l H σ) (sv : σ ≤ v) (vT : v ≤ T) (R : Stale r α c b b' l l' H' v) : False := by
  have D := O.duo
  obtain ⟨⟨g₂, Z, K, A⟩, -, ⟨q1, q2⟩, -⟩ := R.again
  have tv := SevenLastMono.team_in D (t := v) (by rw [q1, offs_base D.b0]) R.lead
  obtain ⟨g₀, -, hg, og, tg⟩ := half_two D n8 hu tv l
  have a0 := (A.rest g₀ ⟨hg, og⟩).1
  -- the state at `σ`
  obtain ⟨hH, rest, hl, h2, h3⟩ := h
  have o : 0 ≤ offs b' (tgt r α c σ l').1 := by
    rcases SevenLastHomeOutBack.kinds_home O (sv.trans vT) hH with k | ⟨k1, k2⟩ | ⟨k, -⟩
    · exact k.1.1.1
    · exact k2.1.le
    · obtain ⟨β, p, hp, hne⟩ := hH.2.2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by rw [hl]) hne
      · exact absurd (by rw [k]) hne
  have F₀ : Falls r α c b b' l l' H σ := SevenLastHomeOutLess.falls_of D hH (fun j hj => rest j (D.inner σ hj)) (by rw [hl, h2]) (by rw [hl]; exact h3) o (.inl hu)
  -- `Falls` up to the first good look of `l'`
  have run : ∀ τ, σ ≤ τ → τ ≤ v → (∀ t, σ ≤ t → t < τ → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') →
      Falls r α c b b' l l' H τ ∧ (SevenLastHomeOutLess.Under b H (plc r α c τ l) ∨ ((plc r α c τ l).1 = (plc r α c σ l).1 ∧ (tgt r α c τ l).1 = (plc r α c σ l).1)) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨F₀, .inr ⟨rfl, by rw [hl, h2]⟩⟩
    | succ t ht ih =>
      intro h no
      obtain ⟨S', h'⟩ := ih (by omega) fun u h1 h2 => no u h1 (by omega)
      obtain ⟨S₂, U⟩ := S'.next O (by omega) n8 fun hl hS => no t ht (by omega) hl hS
      refine ⟨S₂, ?_⟩
      rcases h' with h' | ⟨h3, h4⟩
      · exact .inl (U h')
      rcases D.one t l with ⟨β, -, -, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inr ⟨?_, by rw [e2, h4]⟩
        rw [e1]; show (plc r α c t l).1 + β * ((tgt r α c t l).1 - (plc r α c t l).1) = _
        rw [h3, h4]; ring
      · exact .inl (U (e0 ▸ S'.aim))
  by_cases ex : ∃ τ, σ ≤ τ ∧ τ < v ∧ r.Looks τ l' ∧ Snd w.1.col (plc r α c τ) l'
  swap
  · -- no good look of `l'` before `v`
    have S := (run v sv le_rfl fun t h1 h2 h3 h4 => ex ⟨t, h1, h2, h3, h4⟩).1
    have h4 := S.aim.2
    rw [q2, offs_base D.b0] at h4
    norm_num at h4
    exact h4.ne (a0.symm.trans ((S.foll g₀ hg).2 (.inl tg)).1)
  have min := fun t (h : t < Nat.find ex) => Nat.find_min ex h
  obtain ⟨b1, b2, b3, b4⟩ := Nat.find_spec ex
  generalize Nat.find ex = τ at min b1 b2 b3 b4
  obtain ⟨S', h'⟩ := run τ b1 b2.le fun t h1 h2 h3 h4 => min t h2 ⟨h1, h2.trans b2, h3, h4⟩
  rcases h' with h' | ⟨h3, h4⟩
  · exact (S'.quiet D n8 h').2.2 b4
  obtain ⟨F, -, S₀⟩ := SevenLastHomeOutFalse.served_of S' D n8 (h3.trans h4.symm) b3 b4
  -- `Served` up to the first `Halfway`
  have svd : ∀ y, τ ≤ y → y ≤ v → (∀ t, τ ≤ t → t < y → ¬ Halfway r α c b b' l l' H t) → Served r α c b b' l l' H y := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => exact fun _ _ => S₀
    | succ t ht ih => exact fun h no => ((ih (by omega) fun u h1 h2 => no u h1 (by omega)).next O (by omega) n8 hu (no t ht (by omega)) hg og tg).1
  by_cases ey : ∃ y, τ ≤ y ∧ y ≤ v ∧ Halfway r α c b b' l l' H y
  swap
  · have S := svd v b2.le le_rfl fun t h1 h2 h3 => ey ⟨t, h1, h2.le, h3⟩
    have h5 := S.aim.2
    rw [q2] at h5
    exact (show H' < H from h5).ne (a0.symm.trans (S.rest D hg og tg).1)
  obtain ⟨y, y1, y2, Y⟩ := ey
  have ty := SevenLastMono.team_in D (t := y) (by rw [Y.home, offs_base D.b0]) (by rw [Y.home', offs_base D.b0'])
  obtain ⟨g, g', Cr⟩ := crew_of D n8 ty (Y.one D n8)
  -- `Kept` from there on, as there is no `Lift`
  have kp : ∀ t, y ≤ t → t ≤ v → Kept r α c b b' l l' g g' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => kept_of Y.serv D hu Y.home Y.home' Cr
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) Cr fun L => near_no_lift O n8 hu F S'.foll y1 Y ht (by omega) L).1
  have S := kp v y2 le_rfl
  have h5 := S.aim.2
  rw [q2] at h5
  exact (show H' < H from h5).ne ((A.rest g Cr.mg).1.symm.trans (S.rest g (.inl rfl)).1)

/-- **After `Dropped` there is no `Drop`**: the follower `f` never rests at one height with all the others again. -/
theorem dropped_no_drop (O : Opn r α c e b b' l l' T) (h : Dropped r α c b b' l l' H s) (st : s ≤ t) (tT : t ≤ T) : ¬ Drop r α c b l H' t := by
  have D := O.duo
  obtain ⟨g, Z, f, K, hf, S⟩ := aged_of_dropped h D
  have run : ∀ t, s ≤ t → t ≤ T → Aged r α c b' e l l' f H t ∨ ∃ f₁, (Slack r α c b l f₁ f H t ∧ Sunk r α c H f t) ∨ (Bides r α c b b' l l' f₁ f H t ∧ (Above r α c b' H l' t ∨ Under r α c H l' t)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with S | ⟨f₁, ⟨S, k⟩ | ⟨S, A⟩⟩
      · exact S.next O (by omega) K hf
      · exact .inr ⟨f₁, .inl (S.sunk_next O (by omega) K hf k)⟩
      · obtain ⟨S₁, S₂ | S₂⟩ := S.next O (by omega) K hf fun p _ hS => A.elim (fun A => .inl (above_good A D hS)) Under.good
        · exact .inr ⟨f₁, .inr ⟨S₂, S.other_next O (by omega) K hf S₂ A⟩⟩
        · exact .inr ⟨f₁, .inl ⟨S₁, S₂⟩⟩
  rintro ⟨hH, rest, -⟩
  have no : ¬ ((plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 < rowOf w.1.col H f) := fun ⟨h1, h2⟩ => by
    rw [rest f (D.inner t hf.1), ← h1, hH.1 f (D.inner t hf.1)] at h2; exact lt_irrefl _ h2
  rcases run t st tT with S | ⟨f₁, ⟨S, k⟩ | ⟨S, -⟩⟩
  · exact no S.mine
  · exact S.sunk_no_home D K hf.1 k ⟨_, hH⟩
  · exact no S.mine

/-- **`Drop` and `Dropped` exclude each other in an open run**, in either order and on any heights. -/
theorem drop_or_dropped (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h : Drop r α c b l H σ) (σT : σ ≤ T) (h' : Dropped r α c b b' l l' H' v) (vT : v ≤ T) : False := by
  rcases le_total σ v with k | k
  · exact drop_no_stale O n8 (hues_of_dropped h') h k vT h'.skewed.stale
  · exact dropped_no_drop O h' k σT h

/-! ## 3. The history of case B -/

/-- **What `Dropped` asks of its history** in an open run: the false start is a `FarStart`, and there is no `Drop` at any time up to `T`. -/
theorem dropped_history (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (F : FalseStart r α c b b' l l' H τ) (τx : τ ≤ x) (S : Halfway r α c b b' l l' H x) (xv : x ≤ v) (L : Lift r α c b b' l l' H v)
    (vs : v ≤ σ) (σT : σ ≤ T) (R : Dropped r α c b b' l l' H σ) : FarStart r α c b b' l l' H τ ∧ ∀ s ≤ T, ∀ H', ¬ Drop r α c b l H' s :=
  ⟨far_of_lift O n8 (hues_of_dropped R) F τx S xv (vs.trans σT) L, fun _ h _ k => drop_or_dropped O n8 k h R σT⟩

/-- **In an open run `OutDropped` is `OutMet`**: its case `Dropped` adds nothing. -/
theorem outMet_of_outDropped (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h : OutDropped r α c b b' l l' X t T) : OutMet r α c b b' l l' X t T := by
  obtain ⟨⟨old, u, σ, hh, hu, k | k⟩, u', σ', hh', hu', k' | ⟨-, H, -, -, -, -, -, -, -, R⟩⟩ := h
  · exact ⟨old, u, σ, hh, hu, k⟩
  · exact ⟨old, u, σ, hh, hu, k⟩
  · exact ⟨old, u', σ', hh', hu', k'⟩
  · obtain ⟨H', hD, -⟩ := k
    exact (drop_or_dropped O n8 hD hh.2.2 R hh'.2.2).elim

/-- **`HomeMet` is not strictly smaller than `HomeDropped` in an open run**: they are the same, on the same times. -/
theorem homeDropped_iff (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) : HomeDropped r α c b b' l l' t T ↔ HomeMet r α c b b' l l' t T :=
  ⟨fun ⟨X, R, h⟩ => ⟨X, R, h.imp_left (outMet_of_outDropped O n8)⟩, HomeMet.homeDropped⟩

/-- **Where `HomeDropped` holds and `HomeMet` does not, the start is over by `T`.** -/
theorem over_of_strict (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h : HomeDropped r α c b b' l l' t T) (no : ¬ HomeMet r α c b b' l l' t T) :
    ∃ v ≤ T, Over r α c v := by
  by_contra hO
  exact no ((homeDropped_iff ⟨D, hF, fun v hv k => hO ⟨v, hv, k⟩⟩ n8).1 h)

end SevenLastHomeOutDroppedCase
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
