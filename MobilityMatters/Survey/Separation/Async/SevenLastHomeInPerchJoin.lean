module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInCrestEight

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns: the two chains of reductions joined

Hub task 7968, after 7856 (`SevenLastHomeInPerch.lean`), 7857 (`SevenLastHomeInKept.lean`), 7867 (`SevenLastHomeInPerchThree.lean`), 7868 (`SevenLastHomeInForeign.lean`) and 7880 (`SevenLastHomeInCrestEight.lean`).
Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **A join of accepted reductions**: no case of the residual is closed here.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of a leader is off its base column.  `X` is the level that the robot reads which looks at `t` (`Reads`).

## Results

1. **One residual** (`InPerchJoin`), for the target of `l'` strictly inside: `InPerch`, eight robots, and one of
   * *a misread colour* (`Foreign`), with `Kept`, `Crest` and `Stray`;
   * *no misread colour*, at least three colours, the colours of `Early`, and one follower `j` with `Perch` and `PerchLeft`.
2. **The joint reduction** (`over_or_inPerchJoin`): from `InPerch`, over within `crestEpochs J N` epochs, or `InPerchJoin` at the same `X`, the same `t` and for the same leader.
3. **Nothing is lost**: `InPerchJoin` is exactly `InPerchThree` together with `InCrestEight` at the same `X` (`inPerchJoin_iff`).  So it is part of `InPerchMany`, `InPerchThree`, `InKept`, `InEight` and `InCrestEight`, and likewise for the `Home` statements.
4. **Both orders of the leaders** (`over_or_homePerchJoin`, `over_or_joined`): from the hypotheses of case B, over in time, or `Joined`: one level `X` with `OutRest` or `InPerchJoin` for one of the two leaders.
5. **What holds together**: `InPerchJoin` for `l'` excludes `OutRest` for either leader, at any level (`InPerchJoin.no_out`, `InPerchJoin.no_out'`); and if it holds for both leaders, both have the misread colour (`InPerchJoin.both`).
6. **Special cases**: for even `n ≥ 10` only `OutRest` is left (`Joined.out`); with two colours, `OutRest` or the misread colour (`Joined.two`).

## Why

* The accepted theorem `SevenLastHomeInTop.over_or_homePerch` gives one level `X` and one leader.  Each later reduction of `InPerch` keeps both.  So both chains are run from this one `X`, and no two witnesses have to be compared.
* Both chains split on `Foreign` at `X`, so their parts fit together case by case.
* `SevenLastHomeInPerchThree.over_or_three` is stated for `HomePerchMany`, which hides `X`.  Its one step, `over_or_perchLeft`, is also used by `over_or_inCrestEight`, at the given `X`; so `PerchLeft` is taken from there.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Long* is `hE` with `crestEpochs J N` epochs from `t` to `T`.
*Step* is `St : LastStep` at `t` and `off` (the target of a leader is off its base column).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_inPerchJoin`** | Duo, `8 ≤ n`, Frame, Bounds, Rooted, Long, Home, `R : Reads`, `h : InPerch` | PROVED: over in time, or `InPerchJoin` at the same `X` |
| **`over_or_homePerchJoin`** | Duo, `8 ≤ n`, Frame, Bounds, Rooted, Step, Home, Long | PROVED: over in time, or `HomePerchJoin` for one of the two leaders |
| **`over_or_joined`** | the same | PROVED: over in time, or `Joined` |
| `over_or_outRest_or_foreign` | the same, and `two` (two colours) | PROVED: over in time, or one level with `OutRest`, or `InPerchJoin` and a misread colour, for one of the two leaders |
| **`inPerchJoin_iff`** | none | PROVED: `InPerchJoin` if and only if `InPerchThree` and `InCrestEight`, at one `X` |
| `InPerchJoin.many`, `.three`, `.kept`, `.inEight`, `.crestEight` | `h : InPerchJoin` | PROVED: the old residuals at the same `X` |
| `HomePerchJoin.three`, `.many`, `.crestEight`, `.inEight`, `.kept`, `.perch` | `h : HomePerchJoin` | PROVED: the old `Home` residuals |
| `InPerchJoin.no_out`, `InPerchJoin.no_out'` | `h : InPerchJoin` | PROVED: no `OutRest` for `l'`, none for `l`, at any level |
| `InPerchJoin.both` | `InPerchJoin` for `l'` at `X` and for `l` at `X'` | PROVED: a misread colour at `X` and at `X'` |
| `InPerchJoin.foreign_of_two` | `h : InPerchJoin`, `two` (two colours) | PROVED: a misread colour, `Kept`, `Crest`, `Stray` |
| `joined_iff`, `Joined.symm` | none; `h : Joined` | PROVED |
| `Joined.out` | `h : Joined`, `10 ≤ n` | PROVED: `OutRest` for one of the two leaders |
| `Joined.two` | `h : Joined`, `two` (two colours) | PROVED |
| `InPerchJoin`, `HomePerchJoin`, `Joined` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InPerchJoin`**, and whether its cases occur at a first last step of a run.  Both cases are open here, with `n = 8`:
  * *a misread colour* with `Kept`, `Crest` and one of the three cases of `Stray`.  A colour that is misread in the half of `l'` (`ForeignIn`) is **not** excluded for `n = 8`: there it only gives `Crest`, and it is part of this case;
  * *no misread colour*, `Perch` with at least three colours, `Early` and one of the three cases of `PerchLeft`.  These have their own tasks.
* **The target of a leader outside** (`OutRest`): not treated, and kept as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInPerchJoin

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (InPerch HomePerch)
open SevenLastHomeInPerch (InPerchMany HomePerchMany)
open SevenLastHomeInPerchThree (InPerchThree HomePerchThree)
open SevenLastHomeInKept (InKept HomeKept)
open SevenLastHomeInForeign (InEight HomeEight)
open SevenLastHomeInCrestEight (InCrestEight HomeCrestEight)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t T N J : ℕ} {H X X' : ℝ}

/-! ## 1. The joint residual at one level -/

/-- **What both chains leave with the target of `l'` strictly inside**, at one level `X`: eight robots, and a misread colour with `Kept`, `Crest` and `Stray`; or no misread colour, at least three colours, `Early`, and one follower `j` with `Perch` and `PerchLeft`. -/
structure InPerchJoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerch r α c b b' l l' X t
  eight : w.1.n = 8
  why : (Foreign r α c X t ∧ SevenLastHomeInRest.Kept r α c b b' l l' X t ∧ Crest r α c b' l' X t ∧ SevenLastHomeInCrestEight.Stray r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ SevenLastHomeInPerch.Early r α c b b' t ∧
      ∃ j, SevenLastHomeInTop.Perch r α c b b' l l' j X t ∧ SevenLastHomeInPerchThree.PerchLeft r α c b b' l l' j X t)

/-- It is part of `InPerchMany`. -/
theorem InPerchJoin.many (h : InPerchJoin r α c b b' l l' X t) : InPerchMany r α c b b' l l' X t :=
  ⟨h.old, h.why.imp And.left fun ⟨own, h3, E, j, hP, _⟩ => ⟨own, h.eight, h3, E, j, hP⟩⟩

/-- It is part of `InPerchThree`. -/
theorem InPerchJoin.three (h : InPerchJoin r α c b b' l l' X t) : InPerchThree r α c b b' l l' X t :=
  ⟨h.many, h.why.imp And.left fun ⟨own, h3, E, hP⟩ => ⟨own, h.eight, h3, E, hP⟩⟩

/-- It is part of `InKept`. -/
theorem InPerchJoin.kept (h : InPerchJoin r α c b b' l l' X t) : InKept r α c b b' l l' X t :=
  ⟨h.old, h.why.imp (fun ⟨hf, hk, hC, _⟩ => ⟨hf, hk, .inl ⟨h.eight, hC⟩⟩) fun ⟨own, _, _, j, hP, _⟩ => ⟨own, h.eight, j, hP⟩⟩

/-- It is part of `InEight`. -/
theorem InPerchJoin.inEight (h : InPerchJoin r α c b b' l l' X t) : InEight r α c b b' l l' X t :=
  ⟨h.kept, h.eight, h.why.imp (fun ⟨hf, hk, hC, _⟩ => ⟨hf, hk, hC⟩) fun ⟨own, _, _, j, hP, _⟩ => ⟨own, j, hP⟩⟩

/-- It is part of `InCrestEight`. -/
theorem InPerchJoin.crestEight (h : InPerchJoin r α c b b' l l' X t) : InCrestEight r α c b b' l l' X t :=
  ⟨h.inEight, h.why.imp (fun ⟨hf, _, hC, hS⟩ => ⟨hf, hC, hS⟩) fun ⟨own, h3, _, hP⟩ => ⟨own, h3, hP⟩⟩

/-- **The residuals of the two chains fit together at one level**: `InPerchMany` and `InCrestEight` give the joint one. -/
theorem join_of (h : InPerchMany r α c b b' l l' X t) (h' : InCrestEight r α c b b' l l' X t) : InPerchJoin r α c b b' l l' X t := by
  refine ⟨h.old, h'.old.eight, ?_⟩
  rcases h'.why with ⟨hf, hC, hS⟩ | ⟨own, h3, hP⟩
  · rcases h'.old.why with ⟨-, hk, -⟩ | ⟨own, -⟩
    · exact .inl ⟨hf, hk, hC, hS⟩
    · exact absurd hf own
  · rcases h.why with hf | ⟨-, -, -, E, -⟩
    · exact absurd hf own
    · exact .inr ⟨own, h3, E, hP⟩

/-- **The joint residual is exactly what the two files leave together**, at the same level. -/
theorem inPerchJoin_iff : InPerchJoin r α c b b' l l' X t ↔ InPerchThree r α c b b' l l' X t ∧ InCrestEight r α c b b' l l' X t :=
  ⟨fun h => ⟨h.three, h.crestEight⟩, fun h => join_of h.1.old h.2⟩

/-- The target of `l'` is strictly inside, and the one of `l` is not outside. -/
theorem InPerchJoin.aims (h : InPerchJoin r α c b b' l l' X t) : offs b' (tgt r α c t l').1 < 0 ∧ offs b (tgt r α c t l).1 ≤ 0 :=
  have k := h.old.old.old.old.old.old.old.old.old
  ⟨k.inw, k.aim⟩

/-- So `OutRest` does not hold for `l'`, at any level. -/
theorem InPerchJoin.no_out (h : InPerchJoin r α c b b' l l' X t) : ¬ OutRest r α c b b' l l' X' t := fun k => by
  have h1 := h.aims.1
  have h2 := k.old.out
  linarith

/-- Nor for the other leader `l`. -/
theorem InPerchJoin.no_out' (h : InPerchJoin r α c b b' l l' X t) : ¬ OutRest r α c b' b l' l X' t := fun k => by
  have h1 := h.aims.2
  have h2 := k.old.out
  linarith

/-- **If the residual holds for both leaders, a colour is misread in both.**  In `Perch` the target of the other leader is not strictly inside. -/
theorem InPerchJoin.both (h : InPerchJoin r α c b b' l l' X t) (h' : InPerchJoin r α c b' b l' l X' t) : Foreign r α c X t ∧ Foreign r α c X' t := by
  constructor
  · rcases h.why with k | ⟨-, -, -, j, hP, -⟩
    · exact k.1
    · exact absurd h'.aims.1 (not_lt.2 hP.aim)
  · rcases h'.why with k | ⟨-, -, -, j, hP, -⟩
    · exact k.1
    · exact absurd h.aims.1 (not_lt.2 hP.aim)

/-- **With two colours only the misread colour is left.** -/
theorem InPerchJoin.foreign_of_two (h : InPerchJoin r α c b b' l l' X t) (two : (palette w.1.col).card = 2) :
    Foreign r α c X t ∧ SevenLastHomeInRest.Kept r α c b b' l l' X t ∧ Crest r α c b' l' X t ∧ SevenLastHomeInCrestEight.Stray r α c b b' l l' X t :=
  h.why.resolve_right fun k => by
    have := k.2.1
    omega

/-- **The joint reduction at one level**: `InPerch` at the first last step leads in time to the end of the start, or it is `InPerchJoin`, with the same `X`, `t` and leader. -/
theorem over_or_inPerchJoin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InPerch r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InPerchJoin r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInPerch.over_or_inPerchMany D n8 hF hH hN K st first E1 home home' R h with h1 | h1
  · exact .inl h1
  rcases SevenLastHomeInKept.over_or_inKept D n8 hF hH hN hJ K st first hE home home' h with h2 | h2
  · exact .inl h2
  rcases SevenLastHomeInForeign.over_or_inEight D n8 hF hH hN K st first E1 home home' h2 with h3 | h3
  · exact .inl h3
  exact (SevenLastHomeInCrestEight.over_or_inCrestEight D n8 hF hH hN hJ K st first hE home home' R h3).imp id fun h4 => join_of h1 h4

/-! ## 2. Case B with both leaders home -/

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchJoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchJoin r α c b b' l l' X t)

/-- It is part of `HomePerchThree`. -/
theorem HomePerchJoin.three (h : HomePerchJoin r α c b b' l l' t) : HomePerchThree r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.three⟩

/-- It is part of `HomePerchMany`. -/
theorem HomePerchJoin.many (h : HomePerchJoin r α c b b' l l' t) : HomePerchMany r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.many⟩

/-- It is part of `HomeCrestEight`. -/
theorem HomePerchJoin.crestEight (h : HomePerchJoin r α c b b' l l' t) : HomeCrestEight r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.crestEight⟩

/-- It is part of `HomeEight`. -/
theorem HomePerchJoin.inEight (h : HomePerchJoin r α c b b' l l' t) : HomeEight r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.inEight⟩

/-- It is part of `HomeKept`. -/
theorem HomePerchJoin.kept (h : HomePerchJoin r α c b b' l l' t) : HomeKept r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.kept⟩

/-- It is part of `HomePerch`, where both chains start. -/
theorem HomePerchJoin.perch (h : HomePerchJoin r α c b b' l l' t) : HomePerch r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders home, even `n ≥ 8`: over in time, or `HomePerchJoin` for one order of the two leaders.** -/
theorem over_or_homePerchJoin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchJoin r α c b b' l l' t ∨ HomePerchJoin r α c b' b l' l t := by
  rcases SevenLastHomeInTop.over_or_homePerch D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inPerchJoin D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inPerchJoin D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

/-! ## 3. Both orders of the leaders in one statement -/

/-- **The single residual of case B with both leaders home**: one level `X` that is read at `t`, and `OutRest` or `InPerchJoin` for one of the two leaders. -/
def Joined (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ ((OutRest r α c b b' l l' X t ∨ OutRest r α c b' b l' l X t) ∨ InPerchJoin r α c b b' l l' X t ∨ InPerchJoin r α c b' b l' l X t)

/-- It is the residual of one order or of the other. -/
theorem joined_iff : Joined r α c b b' l l' t ↔ HomePerchJoin r α c b b' l l' t ∨ HomePerchJoin r α c b' b l' l t := by
  constructor
  · rintro ⟨X, R, (h | h) | h | h⟩
    exacts [.inl ⟨X, R, .inl h⟩, .inr ⟨X, R, .inl h⟩, .inl ⟨X, R, .inr h⟩, .inr ⟨X, R, .inr h⟩]
  · rintro (⟨X, R, h | h⟩ | ⟨X, R, h | h⟩)
    exacts [⟨X, R, .inl (.inl h)⟩, ⟨X, R, .inr (.inl h)⟩, ⟨X, R, .inl (.inr h)⟩, ⟨X, R, .inr (.inr h)⟩]

/-- The order of the leaders does not matter. -/
theorem Joined.symm (h : Joined r α c b b' l l' t) : Joined r α c b' b l' l t := joined_iff.2 (joined_iff.1 h).symm

/-- **For even `n ≥ 10` only `OutRest` is left.** -/
theorem Joined.out (h : Joined r α c b b' l l' t) (n10 : 10 ≤ w.1.n) : ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ OutRest r α c b' b l' l X t) := by
  obtain ⟨X, R, h | h | h⟩ := h
  · exact ⟨X, R, h⟩
  · have := h.eight
    omega
  · have := h.eight
    omega

/-- **With two colours** `OutRest` or a misread colour is left. -/
theorem Joined.two (h : Joined r α c b b' l l' t) (two : (palette w.1.col).card = 2) :
    ∃ X, Reads r α c t X ∧ ((OutRest r α c b b' l l' X t ∨ OutRest r α c b' b l' l X t) ∨ (Foreign r α c X t ∧ (InPerchJoin r α c b b' l l' X t ∨ InPerchJoin r α c b' b l' l X t))) := by
  obtain ⟨X, R, h | h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨(h.foreign_of_two two).1, .inl h⟩⟩, ⟨X, R, .inr ⟨(h.foreign_of_two two).1, .inr h⟩⟩]

/-- **Case B with both leaders home, even `n ≥ 8`: over within `crestEpochs J N` epochs, or `Joined`.** -/
theorem over_or_joined (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ Joined r α c b b' l l' t :=
  (over_or_homePerchJoin D n8 hF hH hN hJ K st first St home home' off hE).imp id joined_iff.2

/-- **The same with two colours**: over in time, or `OutRest`, or a misread colour with `InPerchJoin`. -/
theorem over_or_outRest_or_foreign (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (two : (palette w.1.col).card = 2) : (∃ v ≤ T, Over r α c v) ∨
      ∃ X, Reads r α c t X ∧ ((OutRest r α c b b' l l' X t ∨ OutRest r α c b' b l' l X t) ∨ (Foreign r α c X t ∧ (InPerchJoin r α c b b' l l' X t ∨ InPerchJoin r α c b' b l' l X t))) :=
  (over_or_joined D n8 hF hH hN hJ K st first St home home' off hE).imp id fun h => h.two two

end time

end SevenLastHomeInPerchJoin

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
