module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCorner

@[expose] public section

/-!
# Eight robots, case B with both leaders home, the target of `l'` outside: case (c) of `OldFoll` does not follow a low misreading

Hub task 7927, after 7911 (`SevenLastHomeOutCorner.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for every even `n ≥ 8` and any colours, case (c) does not follow a low misreading of the nearest follower (item 1 of the task, in full).
So what is left of case (c) is `n = 8` with `OldNear`; for it only a condition on the colours and columns is added (item 2 stays open).

The first last step is at `t`: both leaders are exactly on their base columns, and `l'` has its target outside, on its height `h'`.  At `σ` there is a homecoming, and `l'` looked at none between `t` and `σ`.  **Case (c)** (`CaseC`): at `σ` no follower has
its target on the height `H` of this homecoming.  `ν` is the follower of the half of `l'` that is nearest to `b'`.  *Plain* followers are all but `ν` and the two closest ones `c₁`, `c₂` of the colours of the leaders (`SevenLastHomeOutLowReads.Plain`).

## Results

1. **`outCrowd_no_low`**: for `n ≥ 8` a low misreading of `ν` at `t` is not followed by case (c), with `Crowd` or without.  **`outCrowd_case`**: so case (c) needs `OldNear`: `n = 8`, `ν` has an old target below its place at `t`, and the other two followers of its half rest.
2. **`outCrowd_top`**: from `t` on `ν` and the plain followers read no height above the one that `ν` reads at `t`, if beside any *one* robot there are two plain followers.  Eight robots have them (`outCrowd_few`); `Crew.mono` needs two beside any *two* robots.
3. **`outCrowd_shade`**: in case (c), of any two followers of the half of `l'` that rest at `t`, one has the colour of a leader, and the other one is closer to the base of this leader (`OutCrowdShade`).  With `OldNear` this is a condition on the other two followers of the half.
4. **The residual** (`over_or_outCrowd`, and `over_or_homeCrowd` for case B with both leaders home): over in time, or `OutCrowd`: as `OutCorner`, but case (c) asks for `OldNear` and the condition of 3 (`OutCrowdOld`).  `OutCrowd` is contained in `OutCorner`
   (`OutCrowd.outCorner`), and `HomeCrowd` in `HomeCorner`.

## Why

* **The heights that are read** (`outCrowd_top`).  Take the first reading, at `j`, of a height `X` above the one of `t`.  Two plain followers `g`, `g'` do not read at `j`; both are exactly on their rows at `t` and at `j`, so both are higher at `j`.  Each had a last signal from below
  its place at `j` to there or higher, and was never lower since (`outCrowd_climb`); say `g` at `k`, `g'` at `k' > k`.  At `k'` a height `X' < X` is read, and `g` is on its row under `X'`.  One last signal lifts a follower by at most `1/2`, so `X - X' ≤ 1/2`.  But `g'` read a colour at `k'`
  that it does not have, near its place at `j`; this needs `|X - X'| ≥ 3/4`.  No comparison of two readings one after the other is used, and so one robot less is needed.
* **The lift of `ν`** (`outCrowd_no_lift`).  By `SevenLastHomeOutNone.risen` `ν` has to come from below `h' - 3/4` to `h' - 3/4` or higher.  To `1/4` below a row: `ν` would be there before.  To `1/4` above a row: `ν` is then the closest follower of the colour of `l` to `b`; but by
  `Crowd` another follower has this colour, and `ν` is the farthest one from `b`.  To the row from below: the numbers do not fit, because the height is not above the one at `t`.
* **Two followers at `H`** (`outCrowd_hue`).  In case (c) two followers that rest at `t` are both on the way to the target of a last signal at `σ`, read at `u < v`.  The first one is near the row that it read at `u`, and near its own row at `v`; both followers are at `H` at `σ`.  Then the
  colour read at `v` is the one of the first follower.  It is the colour of a leader, and the one that reads it is the closest to the base of this leader.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Level* is `level` (the target of `l'` is on its height at `t`).
*Case* is `C : CaseC` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.  *Misread* is `near : NearOne` for `ν`, `low` (`ν` is at most `1/3` above its row under `h'`), `ne₀`, `C₀ : Took` (`ν` reads a foreign colour at `t` and gets this target).
*Caps* is `H₁`, `H₂` (`Cap` for `c₁` and `c₂`).  *Sink* is `sink` (at `t` the target of a follower is not above it) and `drop` (from `t` on before `σ` a look gives a target that is not higher, or is a last signal).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCrowd`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCrowd` for one of the two leaders; `noneEpochs` |
| **`over_or_outCrowd`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutCrowd`; `noneEpochs` |
| `outCrowd_of` | Open, Eight, Low, Rooted, `hE`, Home, `h : OutCorner` | PROVED: `OutCrowd`; `outEpochs N` |
| `OutCrowd.outCorner`; `HomeCrowd.homeCorner`; `OutCrowdOld.eightLeft` | `h : OutCrowd`; `h : HomeCrowd`; `h : OutCrowdOld` | PROVED: `OutCorner`; `HomeCorner`; `EightLeft` |
| `outCrowdOld_of` | Case, Open, Eight, Low, Rooted, `hE`, `home`, Level, `M : EightLeft` | PROVED: `OutCrowdOld`; `outEpochs N` |
| **`outCrowd_case`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, `low` (`l'` is at `X - 3/4` or lower), Level | PROVED: `OldNear`, which contains `n = 8`; `outEpochs N` |
| **`outCrowd_no_low`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Level, Misread | PROVED: contradiction; `outEpochs N` |
| **`outCrowd_shade`** | Case, Open, `hg`, `hg'`, `o`, `o'`, `ne` (two followers of the half of `l'`), `rest`, `rest'` (both rest at `t`, heights) | PROVED: `OutCrowdShade` in one order |
| **`outCrowd_hue`** | Duo, `hg`, `hg'`, `o`, `o'`, `ne` (as before), `F`, `G : Since` (both are on the way to the target of a last signal up to `σ`), `uv` (the order), `at₁`, `at₂` (both are at `H` at `σ`) | PROVED |
| **`outCrowd_no_lift`** | Caps, `hg` (a plain follower), Duo, `hν`, `near`, `own`, `low` (`ν` as in Misread), `hf`, `fν`, `fc` (another follower of the colour of `l`), `C₀` (a call of `ν` at `t`), `C` (a call of `ν` at `v`), `le` (it reads no more than the one at `t`), `hl'` (`l'` is at `h'` at `v`), `lo`, `hi` (from below `h' - 3/4` to `h' - 3/4` or higher) | PROVED: contradiction |
| **`outCrowd_top`** | Caps, Duo, Sink for all followers, `few` (two plain followers beside any one robot), `C₀` (a call of `ν` at `t`) | PROVED, over time |
| `outCrowd_climb` | Duo, Sink for one follower, `lo` (it is below `ρ` at `t`) | PROVED, over time |
| `outCrowd_few` | Duo, Eight | PROVED |
| `outCrowd_on`; `outCrowd_foreign` | Caps, Duo, `hg` (a plain follower); `V : Views` of `i`, `hi` (`i` is `ν` or plain), `gi` (another one); for the second one `C : Took` of `g` | PROVED, one look |
| `OutCrowdShade`, `OutCrowdOld`, `OutCrowd`, `HomeCrowd` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `outCrowd_on` and `outCrowd_foreign` have the proofs of `Crew.on` and `Crew.foreign`, and `outCrowd_no_lift` follows `Crew.lift`: `Crew` contains the two plain followers beside any two robots, which eight robots
need not have, so those lemmas cannot be used as they stand.  The accepted files are not changed.

**Not covered here.**

* **Case (c) with `OldNear`**, `n = 8` only (item 2 of the task): neither excluded nor is a run with it given.  Only `OutCrowdShade` is new.  So the reduction without case (c) (item 3) is not reached for `n = 8`; for `n ≥ 10` it is `SevenLastHomeOutCorner.no_case_ten`.
* **The height of the leader that is back**: for `n = 8` in case (c), and in cases (a) and (b) for all `n`, nothing is proved.
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `OutCrowd` is contained in `OutCorner`; that it is strictly smaller is not proved: the low misreading that was taken out is empty in open runs, and whether `OldNear` without `OutCrowdShade` occurs is not known.  Whether `OutCrowd` occurs at a first last step is not known.
* A low misreading is excluded before a homecoming of case (c) only; nothing is said about what follows it otherwise.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeCrowd` is stated for one only.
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

namespace SevenLastHomeOutCrowd

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenLastSixBelow (way_ge way_lt)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (apart)
open SevenLastHomeOutNone (Close still_or_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (Took Since Only Sided same_hue room_own room_other views_one rest_or_since kept_or_took CaseC NearOne NoneLeft OldNear)
open SevenLastHomeOutLowReads (Plain Cap cap_ex took_near took_hue near_most drop_or_took look_why_all)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i g g' f ν c₁ c₂ : Fin w.1.n}
  {s t u v σ T N J : ℕ} {H B X X₀ X₁ X₂ ρ : ℝ} {a a₀ a₁ a₂ : Fin w.1.m}

/-! ## 1. The heights that are read stay below the first one -/

/-- **In a view of `ν` or of a plain follower every other plain follower is exactly on its row**: `Crew.on` with the two `Cap` alone. -/
theorem outCrowd_on (H₁ : Cap r α c b l ν c₁) (H₂ : Cap r α c b' l' ν c₂) (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X)
    (hi : i = ν ∨ Plain r α c ν c₁ c₂ i) (hg : Plain r α c ν c₁ c₂ g) (gi : g ≠ i) : (plc r α c v g).2 = rowOf w.1.col X g := by
  by_contra h
  obtain ⟨β, p, hp, hc, -, h3, -⟩ := (V.others g gi (D.inner v hg.1).foll).2 (sub_ne_zero.2 h)
  have key : ∀ {c₀}, Cap r α c β p ν c₀ → g ≠ c₀ → (i ≠ ν → i ≠ c₀) → False := fun {c₀} C gc ic => by
    obtain ⟨h4, h5⟩ := C.2 g hg.1 hg.2.1 gc hc.symm
    obtain ⟨h6, -, h7⟩ := C.1.resolve_left h4
    have ne : c₀ ≠ i := fun h => by
      by_cases hν : i = ν
      · exact h4 (h.trans hν)
      · exact ic hν h.symm
    have := h3 c₀ ne (D.inner v h6).foll (h7.trans hc)
    rw [D.column v hg.1, D.column v h6] at this
    linarith
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key H₁ hg.2.2.1 fun h => (hi.resolve_left h).2.2.1
  · exact key H₂ hg.2.2.2 fun h => (hi.resolve_left h).2.2.2

/-- **A plain follower is called only by a foreign reading**: `Crew.foreign` with the two `Cap` alone. -/
theorem outCrowd_foreign (H₁ : Cap r α c b l ν c₁) (H₂ : Cap r α c b' l' ν c₂) (D : Duo r α c e b b' l l') (hg : Plain r α c ν c₁ c₂ g) (C : Took r α c g v a X) : a ≠ w.1.col g := by
  rintro rfl
  have key : ∀ {β p c₀}, Cap r α c β p ν c₀ → g ≠ c₀ → w.1.col p = w.1.col g → Close r α c (w.1.col g) β g → False := fun {β p c₀} C gc hc hcl => by
    obtain ⟨h4, h5⟩ := C.2 g hg.1 hg.2.1 gc hc.symm
    obtain ⟨h6, -, h7⟩ := C.1.resolve_left h4
    exact absurd (hcl c₀ gc.symm h6 (h7.trans hc)) (not_le.2 h5)
  rcases C.close D hg.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key H₁ hg.2.2.1 h1 h2
  · exact key H₂ hg.2.2.2 h1 h2

/-- **A follower that starts below `ρ`**: at `τ` its place and target are below `ρ`, or it had a last signal at some `k` from below `ρ` to `ρ` or higher, and since `k` it was never lower than at `k`. -/
theorem outCrowd_climb (D : Duo r α c e b b' l l') (sink : (tgt r α c t g).2 ≤ (plc r α c t g).2)
    (drop : ∀ v, t ≤ v → v < σ → r.Looks v g → (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∨ ∃ a X, Took r α c g v a X) (lo : (plc r α c t g).2 < ρ) : ∀ τ, t ≤ τ → τ ≤ σ →
    ((plc r α c τ g).2 < ρ ∧ (tgt r α c τ g).2 < ρ) ∨ ∃ k a X, t ≤ k ∧ k < τ ∧ Took r α c g k a X ∧ (plc r α c k g).2 < ρ ∧ ρ ≤ (tgt r α c (k + 1) g).2 ∧
      (∀ x, k ≤ x → x ≤ τ → (plc r α c k g).2 ≤ (plc r α c x g).2) ∧ (ρ ≤ (plc r α c τ g).2 ∨ ρ ≤ (tgt r α c τ g).2) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl ⟨lo, sink.trans_lt lo⟩
  | succ τ hτ ih =>
    intro hx
    rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) g).2 = (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) := by rw [e1]; rfl
      rw [e2]
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨k, a, X, k1, k2, K, k3, k4, k5, k6⟩
      · exact .inl ⟨by rw [p]; exact way_lt h1 h2 b0 b1, h2⟩
      have next : (plc r α c k g).2 ≤ (plc r α c (τ + 1) g).2 → ∀ x, k ≤ x → x ≤ τ + 1 → (plc r α c k g).2 ≤ (plc r α c x g).2 := fun h x x1 x2 => by
        rcases Nat.lt_or_ge τ x with h' | h'
        · obtain rfl : x = τ + 1 := by omega
          exact h
        · exact k5 x x1 h'
      rcases le_or_gt ρ (plc r α c (τ + 1) g).2 with h | h
      · exact .inr ⟨k, a, X, k1, by omega, K, k3, k4, next (k3.le.trans h), .inl h⟩
      rcases le_or_gt ρ (tgt r α c τ g).2 with h' | h'
      · refine .inr ⟨k, a, X, k1, by omega, K, k3, k4, next ?_, .inr h'⟩
        have h1 := k5 τ k2.le le_rfl
        rw [p]
        exact way_ge h1 (k3.le.trans h') b0 b1
      · exact .inl ⟨h, h'⟩
    · rw [e1]
      rcases lt_or_ge (plc r α c τ g).2 ρ with h | h
      · rcases lt_or_ge (tgt r α c (τ + 1) g).2 ρ with h' | h'
        · exact .inl ⟨h, h'⟩
        rcases drop τ hτ (by omega) hl with h1 | ⟨a, X, C⟩
        · linarith
        · refine .inr ⟨τ, a, X, hτ, by omega, C, h, h', fun x x1 x2 => ?_, .inr h'⟩
          obtain rfl | rfl : x = τ ∨ x = τ + 1 := by omega
          · exact le_rfl
          · rw [e1]
      · rcases ih (by omega) with ⟨h1, -⟩ | ⟨k, a, X, k1, k2, K, k3, k4, k5, -⟩
        · linarith
        · refine .inr ⟨k, a, X, k1, by omega, K, k3, k4, fun x x1 x2 => ?_, .inl h⟩
          rcases Nat.lt_or_ge τ x with h' | h'
          · obtain rfl : x = τ + 1 := by omega
            rw [e1]; exact k5 τ k2.le le_rfl
          · exact k5 x x1 h'

/-- **From `t` on `ν` and the plain followers read no height above the one that `ν` reads at `t`**, if beside any *one* robot there are two plain followers. -/
theorem outCrowd_top (H₁ : Cap r α c b l ν c₁) (H₂ : Cap r α c b' l' ν c₂) (D : Duo r α c e b b' l l') (sink : ∀ g, Fo r α c g → (tgt r α c t g).2 ≤ (plc r α c t g).2)
    (drop : ∀ g, Fo r α c g → ∀ v, t ≤ v → v < σ → r.Looks v g → (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∨ ∃ a X, Took r α c g v a X)
    (few : ∀ i, ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i) (C₀ : Took r α c ν t a₀ X₀) :
    ∀ j, t ≤ j → j < σ → ∀ q a X, (q = ν ∨ Plain r α c ν c₁ c₂ q) → Took r α c q j a X → X ≤ X₀ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro tj jσ q a X hq C
  by_contra hX
  push Not at hX
  -- a plain follower that does not read at `j` was called before, and is on its way up since
  have key : ∀ g, Plain r α c ν c₁ c₂ g → g ≠ q → ∃ k a X₁, t ≤ k ∧ k < j ∧ Took r α c g k a X₁ ∧ (plc r α c k g).2 < rowOf w.1.col X g ∧ rowOf w.1.col X g ≤ (tgt r α c (k + 1) g).2 ∧
      ∀ x, k ≤ x → x ≤ j → (plc r α c k g).2 ≤ (plc r α c x g).2 := fun g hg gq => by
    have h1 := outCrowd_on H₁ H₂ D C₀.views (.inl rfl) hg hg.2.1
    have h2 := outCrowd_on H₁ H₂ D C.views hq hg gq
    rcases outCrowd_climb D (sink g hg.1) (drop g hg.1) (ρ := rowOf w.1.col X g) (by rw [h1]; unfold rowOf row; linarith) j tj jσ.le with ⟨h, -⟩ | ⟨k, a, X₁, k1, k2, K, k3, k4, k5, -⟩
    · exact absurd h2 h.ne
    · exact ⟨k, a, X₁, k1, k2, K, k3, k4, k5⟩
  -- two of them, one called after the other
  have two : ∀ g g', Plain r α c ν c₁ c₂ g → Plain r α c ν c₁ c₂ g' → g ≠ g' → ∀ {k k' a₁ a₂ X₁ X₂}, k < k' → t ≤ k' → k' < j → Took r α c g k a₁ X₁ → Took r α c g' k' a₂ X₂ →
      rowOf w.1.col X g ≤ (tgt r α c (k + 1) g).2 → (∀ x, k ≤ x → x ≤ j → (plc r α c k g).2 ≤ (plc r α c x g).2) → (plc r α c k' g').2 < rowOf w.1.col X g' →
      rowOf w.1.col X g' ≤ (tgt r α c (k' + 1) g').2 → False := by
    intro g g' hg hg' ne k k' a₁ a₂ X₁ X₂ kk tk kj K K' h1 h2 h3 h4
    have e1 := outCrowd_on H₁ H₂ D K'.views (.inr hg') hg ne
    have h5 := ih k' kj tk (by omega) g' a₂ X₂ (.inr hg') K'
    have h6 := h2 k' kk.le kj.le
    rw [e1] at h6
    obtain ⟨⟨m1, -⟩, -, m4⟩ := took_near K D hg.1
    obtain ⟨⟨n1, -⟩, -, n4⟩ := took_near K' D hg'.1
    refine outCrowd_foreign H₁ H₂ D hg' K' (rk_close K'.views.mem (mem_palette w.1.col g') ?_)
    unfold rowOf row at *
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨g, g', ne, ⟨hg, g1⟩, hg', g1'⟩ := few q
  obtain ⟨k, a₁, X₁, k1, k2, K, k3, k4, k5⟩ := key g hg g1
  obtain ⟨k', a₂, X₂, k1', k2', K', k3', k4', k5'⟩ := key g' hg' g1'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact two g g' hg hg' ne h k1' k2' K K' k4 k5 k3' k4'
  · subst h; exact ne (SevenNoSink.looks_same K.look K'.look)
  · exact two g' g hg' hg ne.symm h k1 k2 K' K k4' k5' k3 k4

/-- **Eight robots have two plain followers beside any one robot**, whatever `ν`, `c₁`, `c₂` are. -/
theorem outCrowd_few (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (ν c₁ c₂ i : Fin w.1.n) :
    ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i := by
  have h1 : 1 < (Finset.univ \ {l, l', ν, c₁, c₂, i} : Finset (Fin w.1.n)).card := by
    have h2 := Finset.le_card_sdiff ({l, l', ν, c₁, c₂, i} : Finset (Fin w.1.n)) Finset.univ
    have h3 : ({l, l', ν, c₁, c₂, i} : Finset (Fin w.1.n)).card ≤ 6 := Finset.card_le_six
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨g, hg, g', hg', ne⟩ := Finset.one_lt_card.1 h1
  have key : ∀ {g}, g ∈ (Finset.univ \ {l, l', ν, c₁, c₂, i} : Finset (Fin w.1.n)) → Plain r α c ν c₁ c₂ g ∧ g ≠ i := fun {g} hg => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    refine ⟨⟨?_, g3, g4, g5⟩, g6⟩
    rcases Settle.inner_or D.n5 (D.cells 0) g with h | ⟨β, h⟩
    · exact h
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h g1, absurd h g2]
  exact ⟨g, g', ne, key hg, key hg'⟩

/-! ## 2. A low misreading of the nearest follower -/

/-- **No call takes `ν` from below `h' - 3/4` to `h' - 3/4` or higher**, if another follower `f` has the colour of `l`, `ν` was low at `t`, and it reads no height above the one that it read at `t`.  (`Crew.lift` in the presence of `f`.) -/
theorem outCrowd_no_lift (H₁ : Cap r α c b l ν c₁) (H₂ : Cap r α c b' l' ν c₂) (hg : Plain r α c ν c₁ c₂ g) (D : Duo r α c e b b' l l') (hν : Fo r α c ν) (near : NearOne r α c b' ν t) (own : Own b' (plc r α c 0 ν).1)
    (low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (hf : Fo r α c f) (fν : f ≠ ν) (fc : w.1.col f = w.1.col l)
    (C₀ : Took r α c ν t a₀ X₀) (C : Took r α c ν v a X) (le : X ≤ X₀) (hl' : (plc r α c v l').2 = (plc r α c t l').2)
    (lo : (plc r α c v ν).2 < (plc r α c t l').2 - 3 / 4) (hi : (plc r α c t l').2 - 3 / 4 ≤ (tgt r α c (v + 1) ν).2) : False := by
  obtain ⟨h', eh⟩ : ∃ h', h' = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← eh] at hl' lo hi low
  have S : Sided r α c b b' l l' ν (w.1.col l') (w.1.col l) := .inl ⟨own, rfl, rfl⟩
  have m : ∀ i, w.1.col i ∈ palette w.1.col := mem_palette w.1.col
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (m ν)
  have tm : Team (plc r α c v) w.1.col e := by
    refine SevenLastMono.team_in D ?_ ?_
    · rw [C.home b l (D.lead v), offs_base D.b0]
    · rw [C.home b' l' (D.lead' v), offs_base D.b0']
  obtain ⟨a₂, X₂, V, β, s, b0, b1, hz, hs⟩ := (look_why_all tm D.even (D.inner v hν).foll (D.look C.look).2.2 C.home).resolve_left fun h => C.new (by rw [h])
  obtain rfl := views_one D hν hf fν V C.views
  obtain rfl : X₂ = X := by
    have h1 := outCrowd_on H₁ H₂ D V (.inl rfl) hg hg.2.1
    have h2 := outCrowd_on H₁ H₂ D C.views (.inl rfl) hg hg.2.1
    unfold rowOf row at h1 h2; linarith
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := room_own D V hν S
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := room_own D C₀.views hν S
  obtain ⟨R, eR⟩ : ∃ R, R = row X₂ (rk (palette w.1.col) a₂) := ⟨_, rfl⟩
  rw [← eR] at o1 o2 o3 o4 hz hs
  have big : h' - 3 / 4 ≤ R + s := by
    by_contra h
    have := way_lt lo (not_le.1 h) b0 b1
    rw [← hz] at this
    linarith
  rcases hs with ⟨⟨rfl, -⟩, -⟩ | ⟨⟨⟨rfl, β', p, hp, hc, hO, hcl⟩, -⟩, -⟩ | ⟨rfl, hs⟩
  · linarith
  · -- `1/4` above the row: `f` is closer to `b`
    obtain ⟨rfl, rfl⟩ : β' = b ∧ p = l := (D.third hp).resolve_right fun h => hO (by rw [h.1, D.column v hν]; exact own)
    have := hcl f fν (D.inner v hf).foll (fc.trans hc)
    rw [D.column v hν, D.column v hf] at this
    exact absurd (near_most D near hν own hf fν).2 (not_lt.2 this)
  · -- to the row, from below: the numbers do not fit
    obtain rfl := o3 (by linarith)
    have eX : X₂ = R + rk (palette w.1.col) (w.1.col l') + 1 / 2 := by rw [eR]; unfold row; ring
    by_cases ha : a₀ = w.1.col l'
    · rw [ha] at u1
      unfold row at u1
      unfold rowOf row at low
      linarith
    · have ha' := (took_hue C₀ D).resolve_right ha
      have h1 := not_lt.1 fun h1 => ha (u3 h1)
      rw [ha'] at h1
      unfold row at h1
      unfold rowOf row at low
      rcases hs with ⟨β', q, hq, h2, -⟩ | hs
      · rcases D.third hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · have h3 : (rk (palette w.1.col) (w.1.col q) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast rk_lt (m l') h2
          linarith
        · exact lt_irrefl _ h2
      · have := hs b' l' (D.lead' v) rfl fun k hk hkf _ => by
          have hk' := D.inner 0 (SevenLooseHalt.inner_of tm hkf)
          rw [D.column v hν, D.column v hk']
          exact (near_most D near hν own hk' hk).1.le
        rw [hl'] at this
        linarith

/-- **A low misreading of the nearest follower at the first last step is not followed by case (c)**: eight robots or more, any colours. -/
theorem outCrowd_no_low (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (level : (tgt r α c t l').2 = (plc r α c t l').2)
    (near : NearOne r α c b' ν t) (low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (ne₀ : a ≠ w.1.col ν) (C₀ : Took r α c ν t a X) : False := by
  have D := O.duo
  obtain ⟨f, -, -, ⟨hf, fν, fc⟩, -⟩ := SevenLastHomeOutCorner.crowd_of_low C O hT n8 hB hN K st first hE home level near low ne₀ C₀
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have hi := SevenLooseHalt.inner_of tm (mem_half.1 near.1).1
  have hν : Fo r α c ν := D.inner 0 hi
  have own : Own b' (plc r α c 0 ν).1 := by rw [D.column 0 hi]; exact (mem_half.1 near.1).2
  obtain ⟨c₁, H₁⟩ := cap_ex D (.inl rfl) l ν
  obtain ⟨c₂, H₂⟩ := cap_ex D (.inr rfl) l' ν
  have sink : ∀ g, Fo r α c g → (tgt r α c t g).2 ≤ (plc r α c t g).2 := fun g hg =>
    (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 g (D.inner t hg)
  have drop : ∀ g, Fo r α c g → ∀ v, t ≤ v → v < σ → r.Looks v g → (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∨ ∃ a X, Took r α c g v a X :=
    fun g hg v h1 h2 hl => drop_or_took O (by omega) (C.place D h1 h2.le) hg hl
  obtain ⟨x, tx, xσ, up, -⟩ := SevenLastHomeOutNone.risen O hT C.le home C.home C.out level C.back hν own (D.look C₀.look).1
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (mem_palette w.1.col ν)
  rcases outCrowd_climb D (sink ν hν) (drop ν hν) (ρ := (plc r α c t l').2 - 3 / 4) (by unfold rowOf row at low; linarith) x tx xσ with
    ⟨h, -⟩ | ⟨k, a', X', tk, kx, K', lo, hi', -, -⟩
  · exact absurd (up ν hν) (not_le.2 h)
  have le := outCrowd_top H₁ H₂ D sink drop (outCrowd_few D n8 ν c₁ c₂) C₀ k tk (by omega) ν a' X' (.inl rfl) K'
  have hl' : (plc r α c k l').2 = (plc r α c t l').2 := by
    rcases still_or_out D C.home C.out C.calm k tk (by omega) with h | h
    · rw [h]
    · rw [K'.home b' l' (D.lead' k), offs_base D.b0'] at h
      exact absurd h (lt_irrefl _)
  obtain ⟨g, -, -, ⟨hg, -⟩, -⟩ := outCrowd_few D n8 ν c₁ c₂ ν
  exact outCrowd_no_lift H₁ H₂ hg D hν near own low hf fν fc C₀ K' le hl' lo hi'

/-! ## 3. Two followers that rest at `t`, in case (c) -/

/-- **A condition on the colours and columns of two followers `g`, `g'`**: `g` has the colour of a leader, and `g'` is closer than `g` to the base of this leader. -/
def OutCrowdShade (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) : Prop :=
  (w.1.col g = w.1.col l ∧ |(plc r α c 0 g').1 - b| < |(plc r α c 0 g).1 - b|) ∨ (w.1.col g = w.1.col l' ∧ |(plc r α c 0 g').1 - b'| < |(plc r α c 0 g).1 - b'|)

/-- **Two followers of the half of `l'` at one height at `σ`**, each on the way to the target of its last call, `g` called before `g'`: the colour that `g'` read is the one that `g` has. -/
theorem outCrowd_hue (D : Duo r α c e b b' l l') (hg : Fo r α c g) (hg' : Fo r α c g') (o : Own b' (plc r α c 0 g).1) (o' : Own b' (plc r α c 0 g').1) (ne : g ≠ g')
    (F : Since r α c g u σ a₁ X₁) (G : Since r α c g' v σ a₂ X₂) (uv : u < v) (at₁ : (plc r α c σ g).2 = H) (at₂ : (plc r α c σ g').2 = H) : w.1.col g = a₂ := by
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨o, rfl, rfl⟩
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨o', rfl, rfl⟩
  have h1 := F.room D hg S uv.le G.lt.le
  have h2 := F.room D hg S F.lt.le le_rfl
  have h3 := room_other D G.took.views hg ne S
  have h4 := G.room D hg' S' G.lt.le le_rfl
  rw [at₁] at h2
  rw [at₂] at h4
  refine same_hue (a := a₁) (y := row X₂ (rk (palette w.1.col) a₁) + ((plc r α c v g).2 - row X₁ (rk (palette w.1.col) a₁))) (z := (plc r α c v g).2) (X := X₂) (X' := X₂ + (plc r α c v g).2 - H)
    (mem_palette w.1.col g) G.took.views.mem (.inl ⟨rfl, rfl⟩) ?_ ?_ h3 ?_
  · convert h1 using 1; ring
  · convert h2 using 1; unfold row; ring
  · convert h4 using 1; unfold row; ring

/-- **In case (c) two followers of the half of `l'` that rest at the first last step are in `OutCrowdShade`**, in one order. -/
theorem outCrowd_shade (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hg : Fo r α c g) (hg' : Fo r α c g') (o : Own b' (plc r α c 0 g).1)
    (o' : Own b' (plc r α c 0 g').1) (ne : g ≠ g') (rest : (tgt r α c t g).2 = (plc r α c t g).2) (rest' : (tgt r α c t g').2 = (plc r α c t g').2) :
    OutCrowdShade r α c b b' l l' g g' ∨ OutCrowdShade r α c b b' l l' g' g := by
  have D := O.duo
  have last : ∀ {i}, Fo r α c i → Own b' (plc r α c 0 i).1 → (tgt r α c t i).2 = (plc r α c t i).2 → ∃ v a X, t ≤ v ∧ Since r α c i v σ a X := fun {i} hi o rest => by
    rcases rest_or_since D rest (fun v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hi (.inl o) hl) σ C.le le_rfl with ⟨h1, h2, -⟩ | ⟨v, a, X, tv, S, -⟩
    · exact absurd ((h2.trans (h1 σ C.le le_rfl).symm).trans (C.back.1 i (D.inner σ hi))) (C.none i hi)
    · exact ⟨v, a, X, tv, S⟩
  have key : ∀ {g g' : Fin w.1.n} {u v a₁ a₂ X₁ X₂}, Fo r α c g → Fo r α c g' → Own b' (plc r α c 0 g).1 → Own b' (plc r α c 0 g').1 → g ≠ g' → Since r α c g u σ a₁ X₁ → Since r α c g' v σ a₂ X₂ →
      u < v → OutCrowdShade r α c b b' l l' g g' := by
    intro g g' u v a₁ a₂ X₁ X₂ hg hg' o o' ne F G uv
    have hc := outCrowd_hue D hg hg' o o' ne F G uv (C.back.1 g (D.inner σ hg)) (C.back.1 g' (D.inner σ hg'))
    obtain ⟨β, p, hp, pc, hcl⟩ := G.took.leader
    have h1 := hcl g ne (D.inner v hg).foll hc
    rw [D.column v hg, D.column v hg'] at h1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hc.trans pc.symm, lt_of_le_of_ne h1 (apart D hg' hg ne.symm (.inl rfl))⟩
    · exact .inr ⟨hc.trans pc.symm, lt_of_le_of_ne h1 (apart D hg' hg ne.symm (.inr rfl))⟩
  obtain ⟨u, a₁, X₁, -, F⟩ := last hg o rest
  obtain ⟨v, a₂, X₂, -, G⟩ := last hg' o' rest'
  rcases Nat.lt_trichotomy u v with h | h | h
  · exact .inl (key hg hg' o o' ne F G h)
  · subst h; exact absurd (SevenNoSink.looks_same F.took.look G.took.look) ne
  · exact .inr (key hg' hg o' o ne.symm G F h)

/-! ## 4. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (noneEpochs)
open SevenLastHomeOutCorner (EightLeft OutCorner HomeCorner over_or_outCorner over_or_homeCorner)

/-- **What is left of case (c)**: eight robots, `NoneLeft`, and `OldNear`: at `t` the nearest follower of the half of `l'` has an old target below its place, and the other two of this half rest; and any two followers of this half that rest at `t` are in
`OutCrowdShade`, in one order. -/
structure OutCrowdOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t σ : ℕ) : Prop where
  old : NoneLeft r α c b b' l l' t σ
  near : OldNear r α c b' t
  shade : ∀ g g', g ≠ g' → (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (tgt r α c t g).2 = (plc r α c t g).2) → (Fo r α c g' ∧ Own b' (plc r α c 0 g').1 ∧ (tgt r α c t g').2 = (plc r α c t g').2) →
    OutCrowdShade r α c b b' l l' g g' ∨ OutCrowdShade r α c b b' l l' g' g

/-- **`OutCrowdOld` is contained in `EightLeft`.** -/
theorem OutCrowdOld.eightLeft (h : OutCrowdOld r α c b b' l l' t σ) : EightLeft r α c b b' l l' t σ := ⟨h.old, h.near.1, .inr h.near⟩

/-- **`EightLeft` in case (c) is `OutCrowdOld`**: the low misreading is excluded. -/
theorem outCrowdOld_of (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (level : (tgt r α c t l').2 = (plc r α c t l').2) (M : EightLeft r α c b b' l l' t σ) :
    OutCrowdOld r α c b b' l l' t σ :=
  ⟨M.old, M.near.resolve_left fun ⟨_, _, _, n1, n2, n3, n4, _⟩ => outCrowd_no_low C O hT n8 hB hN K st first hE home level n1 n2 n3 n4,
    fun _ _ ne ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => outCrowd_shade C O hT h1 k1 h2 k2 ne h3 k3⟩

/-- **Case (c) of `OldFoll`, any even `n ≥ 8`**: `n = 8`, and the nearest follower of the half of `l'` has an old target at the first last step (`OldNear`). -/
theorem outCrowd_case (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) : OldNear r α c b' t :=
  (C.near O hT n8 hB hN K st first hE home R low).resolve_left fun ⟨_, _, _, n1, n2, n3, n4⟩ => outCrowd_no_low C O hT n8 hB hN K st first hE home level n1 n2 n3 n4

/-- **What is left of `OutCorner`**: as `OutCorner`, but with `OutCrowdOld` if no follower has its target on `H` at the homecoming at `σ`. -/
structure OutCrowd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → OutCrowdOld r α c b b' l l' t σ)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutCrowd` is contained in `OutCorner`.** -/
theorem OutCrowd.outCorner (h : OutCrowd r α c b b' l l' X t T) : OutCorner r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, h5⟩ => ⟨F, fun none => (h5 none).eightLeft⟩) id⟩, h4⟩) id⟩

/-- `OutCorner` in an open run is `OutCrowd`. -/
theorem outCrowd_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : OutCorner r α c b b' l l' X t T) : OutCrowd r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, M⟩ => ⟨F, fun none => ?_⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  exact outCrowdOld_of ⟨by omega, home', L.out, calm, F.old.1.home, none⟩ O h3 n8 hB hN K st first hE home L.level (M none)

/-- **`OutLeft` at the first last step: over in time or `OutCrowd`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outCrowd (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutCrowd r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outCorner D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (outCrowd_of O n8 hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home')

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCrowd`, or `InLess` as it is. -/
def HomeCrowd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCrowd r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeCrowd` is contained in `HomeCorner`.** -/
theorem HomeCrowd.homeCorner (h : HomeCrowd r α c b b' l l' t T) : HomeCorner r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCrowd.outCorner id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCrowd` for one of the leaders. -/
theorem over_or_homeCrowd (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCrowd r α c b b' l l' t T ∨ HomeCrowd r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  rcases over_or_homeCorner D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outCrowd_of O n8 hB hN K st first hE' home home') id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outCrowd_of O.symm n8 hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE' home' home) id⟩)

end SevenLastHomeOutCrowd
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
