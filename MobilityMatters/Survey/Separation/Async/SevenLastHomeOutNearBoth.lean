module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutOldNear

@[expose] public section

/-!
# Case B with both leaders home, the target of `l'` outside: case (c) does not occur, for every even `n ≥ 8`

Hub task 7980, after 7944 (`SevenLastHomeOutOldNear.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

The first last step is at `t`: both leaders are exactly on their base columns, a height `X` is read, and `l'` has its target outside, on its height `h' ≤ X - 3/4`.  At `σ` there is a homecoming, `l'` looked at none between `t` and `σ`, and no follower has its target on
the height `H` of this homecoming: **case (c)** (`CaseC`).  For `n = 8` it was left with old targets in both halves (`OutOldNear`), while two followers of the half of `l'` rest at `t`.

## Results

1. **`nearBoth_no_case`**, even `n ≥ 8`, any colours: if two followers of the half of `l'` rest at the first last step `t`, and `l'` leaves as in `OutLeft`, then case (c) does not occur.  Nothing is asked of the old targets of the other followers.  So `OldNear`, and with it
   `OutOldNear` with both alternatives of its field `kept`, does not occur in case (c) (items 1 and 2 of the task).
2. **`nearBoth_never`**: with `CaseC.near` and `outCrowd_no_low` of the files before, case (c) does not occur at the first last step, for every even `n ≥ 8` and any colours.
3. **The residual without case (c)** (`nearBoth_over_or_out`, and `nearBoth_over_or_home` for case B with both leaders home): over in time, or `NearBothOut`: as `OutNear`, but in the case of `FollLeft` some follower has its target on `H` at the homecoming.
   `NearBothOut` is contained in `OutNear` (`NearBothOut.outNear`), and `NearBothHome` in `HomeNear`.

## Why

Let `g`, `g'` be two followers of the half of `l'` that rest at `t`.  From `t` to `σ` only last signals give them new heights.  At `σ` both are on `H` and neither has its target there, so both were called, and neither arrives after its last call.

* **Leaders of one colour** (`nearBoth_one`).  Then `g`, `g'` both have this colour; one of them, say `g`, is the closest one to `b'`, the other the closest one to `b`.  A call of `g` goes to the row when `l'` is on it; otherwise `l'` is `1` or more off the row and `g` goes down, to
  `1/4` below the row at most (`nearBoth_one_call`).  If `l'` is above the row at the first call, `g` never comes to `h' - 3/4`, against `SevenLastHomeOutNone.risen`.  If not, `g` never sinks under `h' - 1/2`; then the follower that is more than `3/4` below `l'` at `t`
  (`OutLeft.deep`) is never called upwards, and does not come to the height of `g`.
* **Two colours: the height that `g`, `g'` read does not rise** (`nearBoth_mono`).  Two more followers are never the closest ones of the colour of a leader (`nearBoth_crew_ex`; here `n ≥ 8` is used).  They are exactly on their rows in each view of `g` and `g'`, and never read their own colour.  If they
  came higher, the later one of their two calls would read `3/4` or more above the new height, but a follower of the pair that rests shows that this is too high.
* **True first readings** (`nearBoth_no_true`): then all readings of `g`, `g'` are true.  The numbers leave one extreme case, two steps of exactly `1/4`, and there `l'` would be on a row under two heights that differ by `1/4`.  But the last one of the pair that is called reads the colour of the other one (`outCrowd_hue`).
* **Foreign first readings** (`nearBoth_swap`): `g` takes the colour of `g'` once and for all at `u`, then `g'` takes the one of `g`.  After `u` no true reading fits both, so no other follower gets a last signal (`NearBothSwap.quiet`), and the colour of `g'` is the last one
  (`NearBothSwap.max`).  So `g'` is beside the lowest row at `t`, and `l'` is more than `1/4` above it (`NearBothSwap.high`).
  If `g'` reads the colour of `l'`, then `l'` is on that row, or `1` or more above it and `g'` never comes to `h' - 3/4` (`NearBothSwap.false_own`).
  If it reads the colour of `l`, then `H` is under the lowest row, and no follower of the half of `l` gets a new target after `t`; but an old target of this half is not under the lowest row (`nearBoth_old`), so `H` is not reached (`NearBothSwap.false_other`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`, *Six* is `n6` or `hn : 6 ≤ n`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Left* is `L : OutLeft`.
*Case* is `C : CaseC` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.  *Pair* is `P : NearBothPair` (`g`, `g'` as above, with what is used of case (c)).  *Two* is `two` (the leaders have two colours), *One* is `one` (they have one).
*Crew* is `Q : NearBothCrew` (the two more followers).  *First* is `F : NearBothFirst` (the first calls: `g'` rests up to `x`, `g` was called last at `u < x`).  *Swap* is `W : NearBothSwap`.  *Of the pair* is `hi` (`i` is `g` or `g'`), and `hf`, `hj` in the same way.
*When* is a pair of bounds for the time of a call (`tv : t ≤ v`, `vσ : v < σ`, or with other names).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearBoth_over_or_home`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `NearBothHome` for one of the two leaders; `noneEpochs` |
| **`nearBoth_over_or_out`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `NearBothOut`; `noneEpochs` |
| `nearBoth_out_of` | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutNear` | PROVED: `NearBothOut`; `outEpochs N` |
| `NearBothOut.outNear`; `NearBothHome.homeNear` | `h : NearBothOut`; `h : NearBothHome` | PROVED: `OutNear`; `HomeNear` |
| **`nearBoth_never`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, Left | PROVED: contradiction; `outEpochs N` |
| **`nearBoth_no_case`** | Case, Open, Eight, Low, Rooted, `hE`, `home`, Read, Left, `hg`, `hg'`, `ne` (`g`, `g'` are two followers of the half of `l'`), `rest`, `rest'` (they rest at `t`) | PROVED: contradiction; `outEpochs N` |
| `NearBothSwap.false_other` | Swap, Pair, Open, `hT`, Six, Two, `high` (`l'` is more than `1/4` above `g'` at `t`), `cg`, `cg'` (`g` has the colour of `l`, `g'` the one of `l'`), `hm`, `om`, `hf`, `of` (`m`, `f` are followers of the half of `l`), `old` (what `nearBoth_old` says of them) | PROVED: contradiction |
| `NearBothSwap.false_own` | Swap, Pair, Crew, Duo, Two, `high`, `cg`, `cg'` (`g` has the colour of `l'`, `g'` the one of `l`) | PROVED: contradiction |
| `nearBoth_halves` | Duo, `hf`, `of`, `hg`, `og` (`f` is a follower of the half of `l`, `g` one of the half of `l'`) | PROVED |
| **`nearBoth_old`** | Open, Six, Low, Rooted, `hE`, `hm`, `om`, `hf`, `of` (`m`, `f` are followers of the half of `l`), `near` (`f` is nearer to `b`) | PROVED: about the target of `m` at `t`; `outEpochs N` |
| `nearBoth_service` | `tm : Team`, `hc : Cells`, `ho` (`n` even), `n6`, `hl` (the leader and its base), `hW`, `hH` (no waiting state, no homecoming), `hi`, `oi`, `hf`, `of` (`i`, `f` are followers of the half of `b`), `hT : Turn` (one look of `i`), `hz` (its height changes), `away` (not all leaders are home), `near` | PROVED, one look |
| `NearBothSwap.high` | Swap, Pair, Duo, Two, `home`, Read | PROVED: `l'` is more than `1/4` above `g'` at `t` |
| `NearBothSwap.max` | Swap, Pair, Duo, Two | PROVED: the colour of `g'` has the last rank |
| `NearBothSwap.quiet` | Swap, Pair, Duo, Two, `og`, `og'` (`o` is not `g` and not `g'`), `uv`, `vσ` (`u < v < σ`), `K : Took` of `o` at `v` | PROVED: contradiction |
| **`nearBoth_swap`** | Pair, Crew, Duo, Two, First, `h₁` (the reading of `g` is foreign) | PROVED: `NearBothSwap` |
| **`nearBoth_no_true`** | Pair, Crew, Duo, Two, First, `h₁` (the reading of `g` is true) | PROVED: contradiction |
| `nearBoth_true_step` | Pair, Crew, Duo, Two, of the pair, `fi` (`f` is not `i`), `tv`, `tz`, `xσ` (`t ≤ v`, `t ≤ z`, `x < σ`), `I`, `F : NearBothLast` (true last calls before `x`), `C : NearBothCall` (`i` reads the colour of `f` at `x`) | PROVED: `i` and `f` have one colour |
| `nearBoth_settled_own`; `nearBoth_settled_up` | Pair, Duo, When, `C : NearBothCall`; for the first one Two, `hi`, `oi` (`i` is a follower of the half of `l'`) and `lt` (the rank of the colour of `l` is greater), for the second one `h₁`, `h₂` (`i` is not above the row, its target is) | PROVED: where `l'` is |
| `nearBoth_num` | `pq`, `AB` (the colours differ), `mA`, `mB` (they are present), `h₁`, `h₂` (the heights do not rise), `r1` to `r6 : Room` | PROVED, numbers |
| `nearBoth_clash` | `h`, `h'` (`z` is at `X₁` or on a row under it, and the same for `X₂`), `e` (`X₁ = X₂ + 1/4`) | PROVED: contradiction |
| `nearBoth_call_new`; `nearBoth_last_ex`; `nearBoth_one_hue` | Pair, Duo, of the pair; for the first two When and `h : NearBothNew`; for the last one `C`, `C' : NearBothCall` at one time | PROVED |
| **`nearBoth_mono`**; `nearBoth_mono_step` | Pair, Crew, Duo, Two, of the pair, `C₀`, `C : NearBothCall` (at `j₀ < j₁`), `tj` (`t ≤ j₀`), `jj`, `jσ` (`j₀ < j₁ < σ`); for the step `no` (no call of the pair between) | PROVED: the second height is not greater |
| `nearBoth_still` | Pair, Duo, Two, of the pair, `tj`, `jσ`, `no` (no call of `i` from `j₀` on before `j₁`), `h1` to `h4` (`x`, `y` are between `j₀` and `j₁`) | PROVED |
| `nearBoth_rise` | Pair, Crew, Duo, `tj`, `jj`, `jσ`, `lt` (`X₀ < X`), `at₀`, `at₁` (the two are on their rows under `X₀` at `j₀`, under `X` at `j₁`) | PROVED |
| `NearBothCrew.on`; `NearBothCrew.foreign` | Crew, Duo, `hk` (`k` is one of the two); for the first one `V : Views` of `i`, `hi` (`i` is one of the four), `ki` (`k` is not `i`), for the second one `C : Took` of `k` | PROVED |
| `nearBoth_crew_ex`; `NearBothCrew.symm` | Duo, Eight; Crew | PROVED: `NearBothCrew` |
| **`nearBoth_one`** | Pair, Duo, One | PROVED: contradiction |
| `nearBoth_one_core`; `nearBoth_one_call` | Pair, Duo, One, `cg`, `cg'` (`g`, `g'` have the colour of the leaders), `cl`, `cl'` (`g'` is the closest one to `b`, `g` to `b'`); for the second one When and `K : Took` of `g` | PROVED: contradiction; where `g`, its target and `l'` are |
| `nearBoth_up` | Duo, `hi`, `oi` (`i` is a follower of the half of `l'`), `hf : Leads`, `ht : Towards`, `hd` (`0 < d`) | PROVED |
| `nearBoth_first_hue` | First, Pair, Duo | PROVED: both first readings are true, or none |
| `nearBoth_first`; `NearBothPair.symm` | Pair, and Duo for the first one | PROVED: `NearBothFirst` in one order; `NearBothPair` |
| `nearBoth_lead` | `C : CaseC`, Duo, When, `K : Took` | PROVED: `l'` has its height of `t` |
| `nearBoth_climb` | Duo, `sink` (at `t` the target of `g` is not above it), `drop` (a look gives a target that is not higher, or is a last signal), `ti`, `ij`, `jσ` (`t ≤ i₀ ≤ j₀ ≤ σ`), `lo`, `hi` (`g` is below `ρ` at `i₀`, not at `j₀`) | PROVED |
| `nearBoth_rest_or_last` | Duo, `hi` (a follower), `rest` (it rests at `t`), `only : Only`, `t ≤ τ`, `τσ` (`τ ≤ σ`) | PROVED |
| `nearBoth_last_of`; `nearBoth_way` | Duo, `no` (no new height in between); for the first one `C : NearBothCall` and `vτ` (`v < τ`) | PROVED |
| `nearBoth_call`; `NearBothCall.new` | Duo, `hi` (a follower), `C : Took`; `C : NearBothCall` | PROVED: `NearBothCall`; `NearBothNew` |
| `nearBoth_mix`; `nearBoth_greatest` | `hε`, `h1`, `h2` (`x` is between `p` and `z`); `h` (there is a time with `P`) | PROVED |
| `NearBothNew`, `NearBothCall`, `NearBothLast`, `NearBothPair`, `NearBothFirst`, `NearBothCrew`, `NearBothSwap`, `NearBothOut`, `NearBothHome` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The accepted files are not changed.

**Not covered here.**

* **Cases (a) and (b)**: some follower has its target on `H` at the homecoming.  There `FollLeft` is taken over as it is: `Meets`, with a follower that rests on `H`, is its own task, and **the height of the leader that is back** is not bounded, for any `n`.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `NearBothOut` is contained in `OutNear`; that it is strictly smaller is not proved: the states that were taken out do not occur in open runs (`nearBoth_out_of`).  Whether `NearBothOut` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `NearBothHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`** (the two more followers need `n ≥ 8`), odd teams, case A2.1.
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

namespace SevenLastHomeOutNearBoth

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half far below)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutNone (still_or_out Close close_one)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread
open SevenLastHomeOutLowReads (drop_or_took took_hue took_near look_why_all)
open SevenLastHomeOutCalled (apart ends_of between)
open SevenLastHomeOutCrowd (outCrowd_climb outCrowd_hue)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j k g g' f m o k₁ k₂ : Fin w.1.n}
  {s t u v x y z y₀ σ T N J τ : ℕ} {H B X X' X₀ X₁ X₂ Y ρ : ℝ} {a a' a₀ a₁ a₂ p q p' q' : Fin w.1.m}

/-! ## 1. Calls, and the way after the last call -/

/-- **The follower `i` looks at `v` and gets a target at a new height.** -/
def NearBothNew (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v : ℕ) : Prop := r.Looks v i ∧ (tgt r α c (v + 1) i).2 ≠ (plc r α c v i).2

/-- **A last signal that is obeyed (`Took`), with the reason for its target** (`SevenLastHomeOutLowReads.look_why_all`). -/
structure NearBothCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v : ℕ) (a : Fin w.1.m) (X : ℝ) : Prop where
  took : Took r α c i v a X
  why : ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (v + 1) i).2 = (plc r α c v i).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c v i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ Own β (plc r α c v i).1 ∧ (plc r α c v p).2 ≠ row X (rk (palette w.1.col) a) ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β) ∧
          ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c v p).2 = row X k) ∨
        (((s = 1 / 4 ∧ ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c v i).1 ∧ SevenLastDown.Closest (plc r α c v) w.1.col a i β) ∧
          ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c v p).2 = row X k) ∧
          ∀ β p, Leads (plc r α c v) β p → w.1.col p = a → Own β (plc r α c v i).1 → SevenLastDown.Closest (plc r α c v) w.1.col a i β → (plc r α c v p).2 = row X (rk (palette w.1.col) a)) ∨
        (s = 0 ∧ ((∃ β q, Leads (plc r α c v) β q ∧ w.1.col q < a ∧ (plc r α c v q).2 ≠ row X (rk (palette w.1.col) (w.1.col q))) ∨
          ∀ β p, Leads (plc r α c v) β p → w.1.col p = a → SevenLastDown.Closest (plc r α c v) w.1.col a i β → (plc r α c v p).2 = row X (rk (palette w.1.col) a))))

theorem NearBothCall.new (C : NearBothCall r α c i v a X) : NearBothNew r α c i v := ⟨C.took.look, C.took.new⟩

/-- Every `Took` is a `NearBothCall`, under a reading of its own. -/
theorem nearBoth_call (D : Duo r α c e b b' l l') (hi : Fo r α c i) (C : Took r α c i v a X) : ∃ a X, NearBothCall r α c i v a X := by
  have tm : Team (plc r α c v) w.1.col e := by
    refine SevenLastMono.team_in D ?_ ?_
    · rw [C.home b l (D.lead v), offs_base D.b0]
    · rw [C.home b' l' (D.lead' v), offs_base D.b0']
  obtain ⟨a, X, V, W⟩ := (look_why_all tm D.even (D.inner v hi).foll (D.look C.look).2.2 C.home).resolve_left fun h => C.new (by rw [h])
  refine ⟨a, X, ⟨C.look, C.new, C.home, V, ?_⟩, W⟩
  obtain ⟨β, s, b0, b1, hz, h⟩ := W
  refine ⟨β, s, b0, b1, hz, ?_⟩
  rcases h with ⟨h, ⟨β', f, hf, hc, ho, -, hcl⟩, -⟩ | ⟨⟨⟨h, h3⟩, -⟩, -⟩ | ⟨h, -⟩
  exacts [.inl ⟨h, β', f, hf, hc, ho, hcl⟩, .inr (.inl ⟨h, h3⟩), .inr (.inr h)]

theorem nearBoth_mix {p x z : ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : ε * p ≤ ε * x) (h2 : ε * x ≤ ε * z) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ x = p + β * (z - p) := by
  by_cases h : z = p
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    subst h
    rcases hε with rfl | rfl <;> linarith
  · have hne : z - p ≠ 0 := sub_ne_zero.2 h
    refine ⟨(x - p) / (z - p), ?_, ?_, by field_simp; ring⟩
    · rcases hε with rfl | rfl
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases hε with rfl | rfl
      · exact (div_le_one (lt_of_le_of_ne (by linarith) hne.symm)).2 (by linarith)
      · rw [div_le_one_of_neg (lt_of_le_of_ne (by linarith) hne)]; linarith

/-- **Without a new target a follower goes one way, towards the target that it has**, up (`ε = 1`) or down (`ε = -1`), or stops. -/
theorem nearBoth_way (D : Duo r α c e b b' l l') (no : ∀ y, y₀ ≤ y → y < τ → ¬ NearBothNew r α c i y) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ x y, y₀ ≤ x → x ≤ y → y ≤ τ → ε * (plc r α c x i).2 ≤ ε * (plc r α c y i).2) ∧
      ∀ y, y₀ ≤ y → y ≤ τ → ε * (plc r α c y i).2 ≤ ε * (tgt r α c y i).2 ∧ ε * (tgt r α c y i).2 ≤ ε * (tgt r α c y₀ i).2 := by
  obtain ⟨ε, hε, h0⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * (plc r α c y₀ i).2 ≤ ε * (tgt r α c y₀ i).2 := by
    rcases le_total (plc r α c y₀ i).2 (tgt r α c y₀ i).2 with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have main : ∀ y, y₀ ≤ y → y ≤ τ → ε * (plc r α c y i).2 ≤ ε * (tgt r α c y i).2 ∧ ε * (tgt r α c y i).2 ≤ ε * (tgt r α c y₀ i).2 := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => exact fun _ => ⟨h0, le_rfl⟩
    | succ y hy ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one y i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have p : (plc r α c (y + 1) i).2 = (plc r α c y i).2 + β * ((tgt r α c y i).2 - (plc r α c y i).2) := by rw [e1]; rfl
        rw [e2]
        refine ⟨?_, h2⟩
        rw [p]
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
      · have : (tgt r α c (y + 1) i).2 = (plc r α c y i).2 := by_contra fun h' => no y hy (by omega) ⟨hl, h'⟩
        rw [e1, this]
        exact ⟨le_rfl, h1.trans h2⟩
  refine ⟨ε, hε, fun x y hx hxy => ?_, main⟩
  induction y, hxy using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ y hy ih =>
    intro h
    refine (ih (by omega)).trans ?_
    have h1 := (main y (by omega) (by omega)).1
    rcases D.one y i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (y + 1) i).2 = (plc r α c y i).2 + β * ((tgt r α c y i).2 - (plc r α c y i).2) := by rw [e1]; rfl
      rw [p]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h1)]
    · rw [e1]

/-- **The last call of `i` before `τ` is at `v`**, with its reading; the way since then goes in one direction. -/
structure NearBothLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v τ : ℕ) (a : Fin w.1.m) (X : ℝ) : Prop where
  call : NearBothCall r α c i v a X
  since : Since r α c i v τ a X
  no : ∀ y, v < y → y < τ → ¬ NearBothNew r α c i y
  way : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ x y, v ≤ x → x ≤ y → y ≤ τ → ε * (plc r α c x i).2 ≤ ε * (plc r α c y i).2) ∧
      ∀ y, v < y → y ≤ τ → ε * (plc r α c y i).2 ≤ ε * (tgt r α c y i).2 ∧ ε * (tgt r α c y i).2 ≤ ε * (tgt r α c (v + 1) i).2

theorem nearBoth_last_of (D : Duo r α c e b b' l l') (C : NearBothCall r α c i v a X) (vτ : v < τ) (no : ∀ y, v < y → y < τ → ¬ NearBothNew r α c i y) : NearBothLast r α c i v τ a X := by
  obtain ⟨ε, hε, h1, h2⟩ := nearBoth_way (y₀ := v + 1) D (i := i) (τ := τ) fun y a1 a2 => no y a1 a2
  have e1 : plc r α c (v + 1) = plc r α c v := (D.look C.took.look).2.1
  have mono : ∀ x y, v ≤ x → x ≤ y → y ≤ τ → ε * (plc r α c x i).2 ≤ ε * (plc r α c y i).2 := fun x y a1 a2 a3 => by
    rcases a1.eq_or_lt with rfl | a1
    · rcases a2.eq_or_lt with rfl | a2
      · exact le_rfl
      · have := h1 (v + 1) y le_rfl a2 a3
        rwa [e1] at this
    · exact h1 x y a1 a2 a3
  have pend : ∀ y, v < y → y ≤ τ → ε * (plc r α c y i).2 ≤ ε * (tgt r α c y i).2 ∧ ε * (tgt r α c y i).2 ≤ ε * (tgt r α c (v + 1) i).2 := fun y a1 a2 => h2 y a1 a2
  refine ⟨C, ⟨vτ, C.took, fun x a1 a2 => ?_⟩, no, ε, hε, mono, pend⟩
  refine nearBoth_mix hε (mono v x le_rfl a1 a2) ?_
  rcases a1.eq_or_lt with rfl | a1
  · have := pend (v + 1) (by omega) (by omega)
    rw [e1] at this
    exact this.1.trans this.2
  · have := pend x a1 a2
    exact this.1.trans this.2

theorem nearBoth_greatest {P : ℕ → Prop} (h : ∃ y, t ≤ y ∧ y < τ ∧ P y) : ∃ v, t ≤ v ∧ v < τ ∧ P v ∧ ∀ y, v < y → y < τ → ¬ P y := by
  induction τ with
  | zero => obtain ⟨y, -, h, -⟩ := h; omega
  | succ τ ih =>
    by_cases hτ : t ≤ τ ∧ P τ
    · exact ⟨τ, hτ.1, by omega, hτ.2, fun y h1 h2 => by omega⟩
    · obtain ⟨y, y1, y2, y3⟩ := h
      have : y ≠ τ := fun h => hτ (h ▸ ⟨y1, y3⟩)
      obtain ⟨v, v1, v2, v3, v4⟩ := ih ⟨y, y1, by omega, y3⟩
      refine ⟨v, v1, by omega, v3, fun z z1 z2 h => ?_⟩
      by_cases hz : z = τ
      · subst hz; exact hτ ⟨by omega, h⟩
      · exact v4 z z1 (by omega) h

/-- A follower that rests at `t` and is called by last signals only: it rests up to `τ`, or there is a last call. -/
theorem nearBoth_rest_or_last (D : Duo r α c e b b' l l') (hi : Fo r α c i) (rest : (tgt r α c t i).2 = (plc r α c t i).2) (only : Only r α c i t σ) (_ : t ≤ τ) (τσ : τ ≤ σ) :
    ((∀ y, t ≤ y → y < τ → ¬ NearBothNew r α c i y) ∧ ∀ y, t ≤ y → y ≤ τ → (plc r α c y i).2 = (plc r α c t i).2 ∧ (tgt r α c y i).2 = (plc r α c t i).2) ∨
      ∃ v a X, t ≤ v ∧ v < τ ∧ NearBothLast r α c i v τ a X := by
  by_cases h : ∃ y, t ≤ y ∧ y < τ ∧ NearBothNew r α c i y
  · obtain ⟨v, v1, v2, v3, v4⟩ := nearBoth_greatest h
    obtain ⟨a, X, C⟩ := (only v v1 (by omega) v3.1).resolve_left v3.2
    obtain ⟨a, X, C⟩ := nearBoth_call D hi C
    exact .inr ⟨v, a, X, v1, v2, nearBoth_last_of D C v2 v4⟩
  · left
    have no : ∀ y, t ≤ y → y < τ → ¬ NearBothNew r α c i y := fun y h1 h2 h3 => h ⟨y, h1, h2, h3⟩
    refine ⟨no, fun y h1 h2 => ?_⟩
    obtain ⟨ε, hε, m1, m2⟩ := nearBoth_way D no
    have a1 := m1 t y le_rfl h1 h2
    have a2 := m2 y h1 h2
    rw [rest] at a2
    rcases hε with rfl | rfl <;> constructor <;> linarith

/-- **From below `ρ` at `i₀` to `ρ` or higher at `j₀`**: there was a last signal to `g` from below `ρ` to `ρ` or higher, at some `k`; since `k` it was never lower than at `k`, and between `k` and `i₀` it was below `ρ`. -/
theorem nearBoth_climb (D : Duo r α c e b b' l l') (sink : (tgt r α c t g).2 ≤ (plc r α c t g).2)
    (drop : ∀ v, t ≤ v → v < σ → r.Looks v g → (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∨ ∃ a X, Took r α c g v a X) {i₀ j₀ : ℕ} (ti : t ≤ i₀) (ij : i₀ ≤ j₀) (jσ : j₀ ≤ σ)
    (lo : (plc r α c i₀ g).2 < ρ) (hi : ρ ≤ (plc r α c j₀ g).2) :
    ∃ k a X, t ≤ k ∧ k < j₀ ∧ Took r α c g k a X ∧ (plc r α c k g).2 < ρ ∧ ρ ≤ (tgt r α c (k + 1) g).2 ∧ (∀ x, k ≤ x → x ≤ j₀ → (plc r α c k g).2 ≤ (plc r α c x g).2) ∧
      ∀ x, k ≤ x → x ≤ i₀ → (plc r α c x g).2 < ρ := by
  -- the start of the time below `ρ`
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, t ≤ y ∧ y ≤ i₀ ∧ (∀ x, y ≤ x → x ≤ i₀ → (plc r α c x g).2 < ρ) ∧ (tgt r α c y g).2 ≤ (plc r α c y g).2 := by
    by_cases h : ∃ z, t ≤ z ∧ z < i₀ ∧ ρ ≤ (plc r α c z g).2
    · obtain ⟨v, v1, v2, v3, v4⟩ := nearBoth_greatest h
      have hv : (plc r α c (v + 1) g).2 < ρ := by
        rcases Nat.lt_or_ge (v + 1) i₀ with h | h
        · exact not_le.1 (v4 _ (by omega) h)
        · obtain rfl : v + 1 = i₀ := by omega
          exact lo
      refine ⟨v + 1, by omega, by omega, fun x x1 x2 => ?_, ?_⟩
      · rcases x2.eq_or_lt with rfl | x2
        · exact lo
        · exact not_le.1 (v4 x (by omega) x2)
      · rcases D.one v g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · have p : (plc r α c (v + 1) g).2 = (plc r α c v g).2 + β * ((tgt r α c v g).2 - (plc r α c v g).2) := by rw [e1]; rfl
          rw [e2]
          have h1 : (tgt r α c v g).2 ≤ (plc r α c v g).2 := by
            by_contra h
            have := mul_nonneg b0 (sub_nonneg.2 (not_le.1 h).le)
            linarith
          rw [p]
          nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
        · rw [e1] at hv; linarith
    · exact ⟨t, le_rfl, ti, fun x x1 x2 => by
        rcases x2.eq_or_lt with rfl | x2
        · exact lo
        · exact not_le.1 fun h' => h ⟨x, x1, x2, h'⟩, sink⟩
  rcases outCrowd_climb D y4 (fun v h1 h2 => drop v (by omega) h2) (y3 y le_rfl y2) j₀ (by omega) jσ with ⟨h, -⟩ | ⟨k, a, X, k1, k2, K, k3, k4, k5, -⟩
  · linarith
  · exact ⟨k, a, X, by omega, k2, K, k3, k4, k5, fun x x1 x2 => y3 x (by omega) x2⟩

/-! ## 2. Two followers of the half of `l'` that rest at `t`, in case (c) -/

/-- **What is used of case (c)**: `g`, `g'` are two followers of the half of `l'` that rest at `t`; no follower has its target above it at `t`, and one is more than `3/4` below `l'`; a look of a follower gives a target that is not higher, or is a last signal, and `g`, `g'`
get new heights by last signals only; at some `x ≤ σ` no follower is more than `3/4` below the height that `l'` has at `t`. -/
structure NearBothPair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (H : ℝ) (t σ : ℕ) : Prop where
  case : CaseC r α c b' l' H t σ
  deep : ∃ k, Fo r α c k ∧ (plc r α c t k).2 + 3 / 4 < (plc r α c t l').2
  sink : ∀ f, Fo r α c f → (tgt r α c t f).2 ≤ (plc r α c t f).2
  drop : ∀ f, Fo r α c f → ∀ v, t ≤ v → v < σ → r.Looks v f → (tgt r α c (v + 1) f).2 ≤ (plc r α c v f).2 ∨ ∃ a X, Took r α c f v a X
  risen : ∃ x, t ≤ x ∧ x ≤ σ ∧ ∀ f, Fo r α c f → (plc r α c t l').2 - 3 / 4 ≤ (plc r α c x f).2
  foll : Fo r α c g ∧ Fo r α c g'
  own : Own b' (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 g').1
  ne : g ≠ g'
  rest : (tgt r α c t g).2 = (plc r α c t g).2 ∧ (tgt r α c t g').2 = (plc r α c t g').2
  only : Only r α c g t σ ∧ Only r α c g' t σ

theorem NearBothPair.symm (P : NearBothPair r α c b b' l l' g g' H t σ) : NearBothPair r α c b b' l l' g' g H t σ :=
  ⟨P.case, P.deep, P.sink, P.drop, P.risen, P.foll.symm, P.own.symm, P.ne.symm, P.rest.symm, P.only.symm⟩

/-- At a last signal `l'` still has the height that it has at `t`. -/
theorem nearBoth_lead (C : CaseC r α c b' l' H t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vσ : v < σ) (K : Took r α c i v a X) : (plc r α c v l').2 = (plc r α c t l').2 := by
  rcases still_or_out D C.home C.out C.calm v tv vσ.le with h | h
  · rw [h]
  · rw [K.home b' l' (D.lead' v), offs_base D.b0'] at h
    exact absurd h (lt_irrefl _)

/-- **The first calls of the two**: `g'` rests up to its first call at `x`, and `g` was called before, for the last time before `x` at `u`. -/
structure NearBothFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g g' : Fin w.1.n) (t σ u x : ℕ) (a₁ : Fin w.1.m) (X₁ : ℝ) (a₂ : Fin w.1.m) (X₂ : ℝ) : Prop where
  tu : t ≤ u
  ux : u < x
  xσ : x < σ
  last : NearBothLast r α c g u x a₁ X₁
  call : NearBothCall r α c g' x a₂ X₂
  no : ∀ y, t ≤ y → y < x → ¬ NearBothNew r α c g' y
  keep : ∀ y, t ≤ y → y ≤ x → (plc r α c y g').2 = (plc r α c t g').2

theorem nearBoth_first (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') :
    (∃ u x a₁ X₁ a₂ X₂, NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂) ∨ ∃ u x a₁ X₁ a₂ X₂, NearBothFirst r α c g' g t σ u x a₁ X₁ a₂ X₂ := by
  have key : ∀ {g g'}, NearBothPair r α c b b' l l' g g' H t σ → ∀ {x x'}, (t ≤ x ∧ x < σ ∧ NearBothNew r α c g x) → (t ≤ x' ∧ x' < σ ∧ NearBothNew r α c g' x') → (∀ y, t ≤ y → y < x' → ¬ NearBothNew r α c g' y) → x < x' →
      ∃ u x a₁ X₁ a₂ X₂, NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂ := by
    intro g g' P x x' ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ no lt
    obtain ⟨a, X, C⟩ := (P.only.2 x' k1 k2 k3.1).resolve_left k3.2
    obtain ⟨a₂, X₂, C⟩ := nearBoth_call D P.foll.2 C
    rcases nearBoth_rest_or_last D P.foll.2 P.rest.2 P.only.2 k1 k2.le with ⟨-, h⟩ | ⟨v, _, _, v1, v2, L⟩
    swap
    · exact absurd L.call.new (no v v1 v2)
    rcases nearBoth_rest_or_last D P.foll.1 P.rest.1 P.only.1 k1 k2.le with ⟨h', -⟩ | ⟨v, a₁, X₁, v1, v2, L⟩
    · exact absurd h3 (h' x h1 lt)
    exact ⟨v, x', a₁, X₁, a₂, X₂, v1, v2, k2, L, C, no, fun y y1 y2 => (h y y1 y2).1⟩
  have ex : ∀ {i}, Fo r α c i → (tgt r α c t i).2 = (plc r α c t i).2 → Only r α c i t σ → ∃ x, (t ≤ x ∧ x < σ ∧ NearBothNew r α c i x) ∧ ∀ y, t ≤ y → y < x → ¬ NearBothNew r α c i y := fun {i} hi hr ho => by
    obtain ⟨v, v1, v2, v3⟩ := P.case.called D hi hr ho
    have h : ∃ v, t ≤ v ∧ v < σ ∧ NearBothNew r α c i v := ⟨v, v1, v2, v3⟩
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    exact ⟨Nat.find h, ⟨h1, h2, h3⟩, fun y y1 y2 y3 => Nat.find_min h y2 ⟨y1, by omega, y3⟩⟩
  obtain ⟨x, hx, mx⟩ := ex P.foll.1 P.rest.1 P.only.1
  obtain ⟨x', hx', mx'⟩ := ex P.foll.2 P.rest.2 P.only.2
  rcases Nat.lt_trichotomy x x' with h | h | h
  · exact .inl (key P hx hx' mx' h)
  · subst h; exact absurd (SevenNoSink.looks_same hx.2.2.1 hx'.2.2.1) P.ne
  · exact .inr (key P.symm hx' hx mx h)

/-- **The readings of the two first calls fit together**: `g` read its own colour if and only if `g'` does. -/
theorem nearBoth_first_hue (F : NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') : (a₁ = w.1.col g → a₂ = w.1.col g') ∧ (a₂ = w.1.col g' → a₁ = w.1.col g) := by
  obtain ⟨hg, hg'⟩ := P.foll
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨P.own.1, rfl, rfl⟩
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨P.own.2, rfl, rfl⟩
  have m := mem_palette w.1.col
  have h1 := F.last.since.room D hg S F.ux.le le_rfl
  have h2 := room_other D F.call.took.views hg P.ne S
  have h3 := room_other D F.last.call.took.views hg' P.ne.symm S'
  have h4 := room_own D F.call.took.views hg' S'
  rw [F.keep u F.tu F.ux.le] at h3
  rw [F.keep x (F.tu.trans F.ux.le) le_rfl] at h4
  constructor
  · rintro rfl
    exact (same_hue (m g') F.call.took.views.mem (.inl ⟨rfl, rfl⟩) h1 h2 h3 h4).symm
  · rintro rfl
    exact same_hue F.last.call.took.views.mem (m g) (.inl ⟨rfl, rfl⟩) h3 h4 h1 h2

/-! ## 3. Leaders of one colour -/

/-- A follower that is off its row upwards calls the leader of the other half. -/
theorem nearBoth_up (D : Duo r α c e b b' l l') (hi : Fo r α c i) (oi : Own b' (plc r α c 0 i).1) {β d : ℝ} {f : Fin w.1.n} (hf : Leads (plc r α c v) β f) (ht : Towards (plc r α c v) β i d) (hd : 0 < d) : β = b := by
  rcases ht with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · rcases D.third hf with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · rw [D.column v hi, h1] at h; exact absurd oi h

/-- **A call of the follower `g` that is closest to `b'`**, while `g'` is the one closest to `b` and all have the colour of both leaders: it is at most `1/4` below the row and not above; `l'` is on this row and the target is not lower; or `l'` is `1` or more off this row, and
the target is not higher and at most `1/4` below the row. -/
theorem nearBoth_one_call (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (one : w.1.col l = w.1.col l') (cg : w.1.col g = w.1.col l) (cg' : w.1.col g' = w.1.col l)
    (cl : Close r α c (w.1.col l) b g') (cl' : Close r α c (w.1.col l) b' g) (tv : t ≤ v) (vσ : v < σ) (K : Took r α c g v a₀ X₀) :
    ∃ R, (R - 1 / 4 ≤ (plc r α c v g).2 ∧ (plc r α c v g).2 ≤ R) ∧
      (((plc r α c t l').2 = R ∧ (plc r α c v g).2 ≤ (tgt r α c (v + 1) g).2) ∨
        ((R + 1 ≤ (plc r α c t l').2 ∨ (plc r α c t l').2 ≤ R - 1) ∧ (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∧ R - 1 / 4 ≤ (tgt r α c (v + 1) g).2)) := by
  obtain ⟨hg, hg'⟩ := P.foll
  obtain ⟨a, X, C⟩ := nearBoth_call D hg K
  have lead := nearBoth_lead P.case D tv vσ K
  obtain rfl : a = w.1.col l := (took_hue C.took D).elim id fun h => h.trans one.symm
  have notb : ¬ SevenLastDown.Closest (plc r α c v) w.1.col (w.1.col l) g b := fun h => by
    have h1 := h g' P.ne.symm (D.inner v hg').foll cg'
    rw [D.column v hg, D.column v hg'] at h1
    exact apart D hg hg' P.ne (.inl rfl) (le_antisymm h1 (cl g P.ne hg cg))
  obtain ⟨R, eR⟩ : ∃ R, R = row X (rk (palette w.1.col) (w.1.col l)) := ⟨_, rfl⟩
  obtain ⟨o1, o2⟩ := C.took.views.own
  rw [← eR] at o1 o2
  have up : (plc r α c v g).2 ≤ R := by
    by_contra h
    obtain ⟨β, p, hp, hc, ht, h3⟩ := o2 (sub_ne_zero.2 (not_le.1 h).ne')
    have := nearBoth_up D hg P.own.1 hp ht (sub_pos.2 (not_le.1 h))
    subst this
    exact notb h3
  have lo := (abs_le.1 o1).1
  obtain ⟨β, s, b0, b1, hz, hs⟩ := C.why
  rw [← eR] at hz
  refine ⟨R, ⟨by linarith, up⟩, ?_⟩
  rcases hs with ⟨rfl, ⟨β', p, hp, hc, ho, hne, hcl⟩, hset⟩ | ⟨⟨⟨rfl, β', p, hp, hc, ho, hcl⟩, -⟩, -⟩ | ⟨rfl, hs⟩
  · right
    rw [← eR] at hne
    obtain ⟨rfl, rfl⟩ : β' = b' ∧ p = l' := (D.third hp).resolve_left fun h => notb (h.1 ▸ hcl)
    rw [lead] at hne
    refine ⟨?_, by rw [hz]; nlinarith, by rw [hz]; nlinarith⟩
    have h := hset β' p hp
    rw [lead] at h
    rcases h with h | ⟨k, k1, k2, h⟩
    · left; rw [h, eR]; unfold row
      have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast rk_pos (mem_palette w.1.col l)
      linarith
    · rw [h] at hne ⊢
      rw [eR] at hne ⊢
      rcases Nat.lt_trichotomy k (rk (palette w.1.col) (w.1.col l)) with h1 | h1 | h1
      · left
        have : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h1
        unfold row; linarith
      · exact absurd (by rw [h1]) hne
      · right
        have : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ k := by exact_mod_cast h1
        unfold row; linarith
  · exact absurd (D.third hp) fun h => h.elim (fun h => notb (h.1 ▸ hcl)) fun h => ho (by rw [h.1, D.column v hg]; exact P.own.1)
  · left
    refine ⟨?_, by rw [hz]; nlinarith⟩
    rcases hs with ⟨β', q, hq, h2, -⟩ | hs
    · exfalso
      rcases D.third hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact lt_irrefl _ h2
      · rw [one] at h2; exact lt_irrefl _ h2
    · have := hs b' l' (D.lead' v) one.symm fun k hk hkf hc => by
        have hk' := D.inner 0 (SevenLooseHalt.inner_of (SevenLastMono.team_in D (by rw [C.took.home b l (D.lead v), offs_base D.b0]) (by rw [C.took.home b' l' (D.lead' v), offs_base D.b0'])) hkf)
        rw [D.column v hg, D.column v hk']
        exact cl' k hk hk' hc
      rw [lead, ← eR] at this
      exact this

/-- **Leaders of one colour**: `g` is the follower of their colour closest to `b'`, and `g'` the one closest to `b`.  Then case (c) does not occur. -/
theorem nearBoth_one_core (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (one : w.1.col l = w.1.col l') (cg : w.1.col g = w.1.col l) (cg' : w.1.col g' = w.1.col l)
    (cl : Close r α c (w.1.col l) b g') (cl' : Close r α c (w.1.col l) b' g) : False := by
  obtain ⟨hg, hg'⟩ := P.foll
  obtain ⟨h', eh⟩ : ∃ h', h' = (plc r α c t l').2 := ⟨_, rfl⟩
  have call : ∀ {v a X}, t ≤ v → v < σ → Took r α c g v a X → _ := fun h1 h2 K => nearBoth_one_call P D one cg cg' cl cl' h1 h2 K
  rw [← eh] at call
  obtain ⟨x, xt, xσ, rise⟩ := P.risen
  rw [← eh] at rise
  -- the first call of `g`
  obtain ⟨v₀, a₀, X₀, v1, v2, C₀, keep⟩ := first_call D P.rest.1 P.only.1 (P.case.called D hg P.rest.1 P.only.1)
  obtain ⟨R, ⟨r1, r2⟩, hR⟩ := call v1 v2 C₀
  rw [keep v₀ v1 le_rfl] at r1 r2
  by_cases hβ : R + 1 ≤ h'
  · -- `g` never comes up
    obtain ⟨k, a, X, k1, k2, K, k3, k4, -⟩ := nearBoth_climb (i₀ := t) (j₀ := x) (ρ := h' - 3 / 4) D (P.sink g hg) (P.drop g hg) le_rfl xt xσ (by linarith) (rise g hg)
    obtain ⟨R', ⟨q1, q2⟩, ⟨h1, h2⟩ | ⟨-, h2, h3⟩⟩ := call k1 (by omega) K
    · linarith
    · linarith
  have h0 : h' - 1 / 4 ≤ (plc r α c t g).2 := by
    rcases hR with ⟨h1, -⟩ | ⟨h1 | h1, -⟩
    · linarith
    · exact absurd h1 hβ
    · linarith
  -- `g` never goes down
  have low : ∀ y, t ≤ y → y ≤ σ → h' - 1 / 2 ≤ (plc r α c y g).2 ∧ h' - 1 / 2 ≤ (tgt r α c y g).2 := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => exact fun _ => ⟨by linarith, by rw [P.rest.1]; linarith⟩
    | succ y hy ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one y g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1]; exact SevenLastSixBelow.way_ge h1 h2 b0 b1, by rw [e2]; exact h2⟩
      · refine ⟨by rw [e1]; exact h1, ?_⟩
        rcases P.only.1 y hy (by omega) hl with h3 | ⟨a, X, K⟩
        · rw [h3]; exact h1
        · obtain ⟨R', ⟨q1, q2⟩, ⟨h3, h4⟩ | ⟨h3 | h3, h4, h5⟩⟩ := call hy (by omega) K <;> linarith
  -- the deep follower does not come up to it
  obtain ⟨k, hk, dk⟩ := P.deep
  rw [← eh] at dk
  have kg : k ≠ g := by rintro rfl; linarith
  have end_ : ∀ {f}, Fo r α c f → (plc r α c σ f).2 = H := fun hf => P.case.back.1 _ (D.inner σ hf)
  have := (low σ P.case.le le_rfl).1
  obtain ⟨z, a, X, z1, z2, K, z3, z4, -⟩ := nearBoth_climb (i₀ := t) (j₀ := σ) (ρ := h' - 3 / 4) D (P.sink k hk) (P.drop k hk) le_rfl P.case.le le_rfl (by linarith) (by rw [end_ hk, ← end_ hg]; linarith)
  obtain rfl : a = w.1.col l := (took_hue K D).elim id fun h => h.trans one.symm
  have h1 := (took_near K D hk).1.1
  have h2 := (low z z1 z2.le).1
  obtain ⟨-, h3⟩ := K.views.others g kg.symm (D.inner z hg).foll
  have h4 : gap w.1.col (plc r α c z) X g ≤ 0 := by
    by_contra h
    obtain ⟨β, p, hp, hc, ht, h5, h6⟩ := h3 (not_le.1 h).ne'
    have := nearBoth_up D hg P.own.1 hp ht (not_le.1 h)
    subst this
    refine apart D hg hg' P.ne (.inl rfl) (le_antisymm ?_ (cl g P.ne hg cg))
    by_cases hk' : g' = k
    · have := h6 cg.symm
      rwa [← hk', D.column z hg, D.column z hg'] at this
    · have := h5 g' hk' (D.inner z hg').foll (cg'.trans cg.symm)
      rwa [D.column z hg, D.column z hg'] at this
  unfold gap rowOf at h4
  rw [cg] at h4
  linarith

/-- **Leaders of one colour: two followers of the half of `l'` do not both rest at `t`.** -/
theorem nearBoth_one (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (one : w.1.col l = w.1.col l') : False := by
  have key : ∀ {g g' u x a₁ X₁ a₂ X₂}, NearBothPair r α c b b' l l' g g' H t σ → NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂ → (w.1.col g = w.1.col l ∨ w.1.col g' = w.1.col l) → False := by
    intro g g' u x a₁ X₁ a₂ X₂ P F hc
    obtain ⟨hg, hg'⟩ := P.foll
    have h1 : a₁ = w.1.col l := (took_hue F.last.call.took D).elim id fun h => h.trans one.symm
    have h2 : a₂ = w.1.col l := (took_hue F.call.took D).elim id fun h => h.trans one.symm
    obtain ⟨k1, k2⟩ := nearBoth_first_hue F P D
    have cg : w.1.col g = w.1.col l := hc.elim id fun h => (k2 (h2.trans h.symm)).symm.trans h1
    have cg' : w.1.col g' = w.1.col l := (k1 (h1.trans cg.symm)).symm.trans h2
    have c1 := F.last.call.took
    rw [h1, ← cg] at c1
    have c2 := F.call.took
    rw [h2, ← cg'] at c2
    have d1 := c1.close D hg
    have d2 := c2.close D hg'
    rw [cg] at d1
    rw [cg'] at d2
    rcases d1 with ⟨-, d1⟩ | ⟨-, d1⟩ <;> rcases d2 with ⟨-, d2⟩ | ⟨-, d2⟩
    · exact P.ne (close_one D hg hg' cg cg' (.inl rfl) d1 d2)
    · exact nearBoth_one_core P.symm D one cg' cg d1 d2
    · exact nearBoth_one_core P D one cg cg' d2 d1
    · exact P.ne (close_one D hg hg' cg cg' (.inr rfl) d1 d2)
  -- the one that is called last reads the colour of the other
  have hc : w.1.col g = w.1.col l ∨ w.1.col g' = w.1.col l := by
    have last : ∀ {i}, Fo r α c i → (tgt r α c t i).2 = (plc r α c t i).2 → Only r α c i t σ → ∃ v a X, Since r α c i v σ a X := fun {i} hi rest only => by
      rcases rest_or_since D rest only σ P.case.le le_rfl with ⟨h1, h2, -⟩ | ⟨v, a, X, -, S, -⟩
      · exact absurd ((h2.trans (h1 σ P.case.le le_rfl).symm).trans (P.case.back.1 i (D.inner σ hi))) (P.case.none i hi)
      · exact ⟨v, a, X, S⟩
    obtain ⟨u, a₁, X₁, F⟩ := last P.foll.1 P.rest.1 P.only.1
    obtain ⟨v, a₂, X₂, G⟩ := last P.foll.2 P.rest.2 P.only.2
    have e1 := P.case.back.1 g (D.inner σ P.foll.1)
    have e2 := P.case.back.1 g' (D.inner σ P.foll.2)
    rcases Nat.lt_trichotomy u v with h | h | h
    · left
      rw [outCrowd_hue D P.foll.1 P.foll.2 P.own.1 P.own.2 P.ne F G h e1 e2]
      exact (took_hue G.took D).elim id fun h => h.trans one.symm
    · subst h; exact absurd (SevenNoSink.looks_same F.took.look G.took.look) P.ne
    · right
      rw [outCrowd_hue D P.foll.2 P.foll.1 P.own.2 P.own.1 P.ne.symm G F h e2 e1]
      exact (took_hue F.took D).elim id fun h => h.trans one.symm
  rcases nearBoth_first P D with ⟨u, x, a₁, X₁, a₂, X₂, F⟩ | ⟨u, x, a₁, X₁, a₂, X₂, F⟩
  · exact key P F hc
  · exact key P.symm F hc.symm

/-! ## 4. Leaders of two colours: the height that `g`, `g'` read does not rise -/

/-- **Two followers `k₁`, `k₂` beside `g`, `g'` that are never the closest ones of the colour of a leader**: another follower of their colour, not one of the four, is closer. -/
structure NearBothCrew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' k₁ k₂ : Fin w.1.n) : Prop where
  foll : Fo r α c k₁ ∧ Fo r α c k₂
  ne : k₁ ≠ k₂
  off : (k₁ ≠ g ∧ k₁ ≠ g') ∧ k₂ ≠ g ∧ k₂ ≠ g'
  hid : ∀ k, k = k₁ ∨ k = k₂ → ∀ β p, (β = b ∧ p = l) ∨ (β = b' ∧ p = l') → w.1.col p = w.1.col k →
    ∃ c₀, Fo r α c c₀ ∧ (c₀ ≠ g ∧ c₀ ≠ g' ∧ c₀ ≠ k₁ ∧ c₀ ≠ k₂) ∧ w.1.col c₀ = w.1.col k ∧ |(plc r α c 0 c₀).1 - β| < |(plc r α c 0 k).1 - β|

theorem NearBothCrew.symm (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) : NearBothCrew r α c b b' l l' g g' k₂ k₁ :=
  ⟨Q.foll.symm, Q.ne.symm, Q.off.symm, fun k hk β p hp hc => by
    obtain ⟨c₀, h1, ⟨h2, h3, h4, h5⟩, h6⟩ := Q.hid k hk.symm β p hp hc
    exact ⟨c₀, h1, ⟨h2, h3, h5, h4⟩, h6⟩⟩

/-- Eight robots or more have such two followers. -/
theorem nearBoth_crew_ex (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (g g' : Fin w.1.n) : ∃ k₁ k₂, NearBothCrew r α c b b' l l' g g' k₁ k₂ := by
  have cap : ∀ (β : ℝ) (p : Fin w.1.n), β = b ∨ β = b' → ∃ c₀, ∀ f, Fo r α c f → f ≠ g → f ≠ g' → f ≠ c₀ → w.1.col p = w.1.col f →
      Fo r α c c₀ ∧ c₀ ≠ g ∧ c₀ ≠ g' ∧ w.1.col c₀ = w.1.col f ∧ |(plc r α c 0 c₀).1 - β| < |(plc r α c 0 f).1 - β| := fun β p hβ => by
    by_cases h : ∃ f, Fo r α c f ∧ f ≠ g ∧ f ≠ g' ∧ w.1.col p = w.1.col f
    · obtain ⟨f, hf⟩ := h
      obtain ⟨c₀, hc, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fo r α c f ∧ f ≠ g ∧ f ≠ g' ∧ w.1.col p = w.1.col f) (fun f => |(plc r α c 0 f).1 - β|)
        ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
      obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hc).2
      exact ⟨c₀, fun f f1 f2 f3 f4 f5 => ⟨h1, h2, h3, h4.symm.trans f5, lt_of_le_of_ne (hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1, f2, f3, f5⟩)) (apart D h1 f1 f4.symm hβ)⟩⟩
    · exact ⟨g, fun f f1 f2 f3 _ f5 => absurd ⟨f, f1, f2, f3, f5⟩ h⟩
  obtain ⟨c₁, H₁⟩ := cap b l (.inl rfl)
  obtain ⟨c₂, H₂⟩ := cap b' l' (.inr rfl)
  have h1 : 1 < (Finset.univ \ {l, l', g, g', c₁, c₂} : Finset (Fin w.1.n)).card := by
    have h2 := Finset.le_card_sdiff ({l, l', g, g', c₁, c₂} : Finset (Fin w.1.n)) Finset.univ
    have h3 : ({l, l', g, g', c₁, c₂} : Finset (Fin w.1.n)).card ≤ 6 := Finset.card_le_six
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k₁, hk₁, k₂, hk₂, ne⟩ := Finset.one_lt_card.1 h1
  have key : ∀ {k}, k ∈ (Finset.univ \ {l, l', g, g', c₁, c₂} : Finset (Fin w.1.n)) → Fo r α c k ∧ k ≠ g ∧ k ≠ g' ∧ k ≠ c₁ ∧ k ≠ c₂ := fun {k} hk => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hk
    refine ⟨?_, g3, g4, g5, g6⟩
    rcases Settle.inner_or D.n5 (D.cells 0) k with h | ⟨β, h⟩
    · exact h
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h g1, absurd h g2]
  have a1 := key hk₁
  have a2 := key hk₂
  refine ⟨k₁, k₂, ⟨a1.1, a2.1⟩, ne, ⟨⟨a1.2.1, a1.2.2.1⟩, a2.2.1, a2.2.2.1⟩, fun k hk β p hp hc => ?_⟩
  have ak : Fo r α c k ∧ k ≠ g ∧ k ≠ g' ∧ k ≠ c₁ ∧ k ≠ c₂ := by rcases hk with rfl | rfl; exacts [a1, a2]
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := H₁ k ak.1 ak.2.1 ak.2.2.1 ak.2.2.2.1 hc
    exact ⟨c₁, h1, ⟨h2, h3, a1.2.2.2.1.symm, a2.2.2.2.1.symm⟩, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := H₂ k ak.1 ak.2.1 ak.2.2.1 ak.2.2.2.2 hc
    exact ⟨c₂, h1, ⟨h2, h3, a1.2.2.2.2.symm, a2.2.2.2.2.symm⟩, h4, h5⟩

/-- **In a view of one of the four, `k₁` and `k₂` are exactly on their rows.** -/
theorem NearBothCrew.on (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hi : i = g ∨ i = g' ∨ i = k₁ ∨ i = k₂)
    (hk : k = k₁ ∨ k = k₂) (ki : k ≠ i) : (plc r α c v k).2 = rowOf w.1.col X k := by
  have hk' : Fo r α c k := by rcases hk with rfl | rfl; exacts [Q.foll.1, Q.foll.2]
  by_contra h
  obtain ⟨β, p, hp, hc, -, h3, -⟩ := (V.others k ki (D.inner v hk').foll).2 (sub_ne_zero.2 h)
  obtain ⟨c₀, h1, ⟨h2, h4, h5, h6⟩, h7, h8⟩ := Q.hid k hk β p (D.third hp) hc
  have := h3 c₀ (by rcases hi with rfl | rfl | rfl | rfl <;> assumption) (D.inner v h1).foll h7
  rw [D.column v hk', D.column v h1] at this
  linarith

/-- `k₁` and `k₂` are called only by a foreign reading. -/
theorem NearBothCrew.foreign (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (hk : k = k₁ ∨ k = k₂) (C : Took r α c k v a X) : a ≠ w.1.col k := by
  rintro rfl
  have hk' : Fo r α c k := by rcases hk with rfl | rfl; exacts [Q.foll.1, Q.foll.2]
  have key : ∀ {β p}, (β = b ∧ p = l) ∨ (β = b' ∧ p = l') → w.1.col p = w.1.col k → Close r α c (w.1.col k) β k → False := fun {β p} hp hc hcl => by
    obtain ⟨c₀, h1, ⟨h2, h4, h5, h6⟩, h7, h8⟩ := Q.hid k hk β p hp hc
    exact absurd (hcl c₀ (by rcases hk with rfl | rfl <;> assumption) h1 h7) (not_le.2 h8)
  rcases C.close D hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key (.inl ⟨rfl, rfl⟩) h1 h2
  · exact key (.inr ⟨rfl, rfl⟩) h1 h2

/-- **If `k₁`, `k₂` are on their rows under `X₀` at `j₀` and under a greater `X` at `j`, one of them read a height of `X + 3/4` or more between.** -/
theorem nearBoth_rise (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') {j₀ j₁ : ℕ} (tj : t ≤ j₀) (jj : j₀ < j₁) (jσ : j₁ ≤ σ) (lt : X₀ < X)
    (at₀ : ∀ k, k = k₁ ∨ k = k₂ → (plc r α c j₀ k).2 = rowOf w.1.col X₀ k) (at₁ : ∀ k, k = k₁ ∨ k = k₂ → (plc r α c j₁ k).2 = rowOf w.1.col X k) :
    ∃ k z a Y, (k = k₁ ∨ k = k₂) ∧ j₀ ≤ z ∧ z < j₁ ∧ Took r α c k z a Y ∧ X + 3 / 4 ≤ Y := by
  have fo : ∀ {k}, k = k₁ ∨ k = k₂ → Fo r α c k := fun {k} hk => by rcases hk with rfl | rfl; exacts [Q.foll.1, Q.foll.2]
  have cr : ∀ {k}, k = k₁ ∨ k = k₂ → _ := fun {k} hk => nearBoth_climb (i₀ := j₀) (j₀ := j₁) (ρ := rowOf w.1.col X k) D (P.sink k (fo hk)) (P.drop k (fo hk)) tj jj.le jσ (by rw [at₀ k hk]; unfold rowOf row; linarith) (at₁ k hk).ge
  have two : ∀ {k k' : Fin w.1.n}, k = k₁ ∨ k = k₂ → k' = k₁ ∨ k' = k₂ → k ≠ k' → ∀ {z z' a a' Y Y'}, z < z' → z' < j₁ → Took r α c k z a Y → Took r α c k' z' a' Y' → rowOf w.1.col X k ≤ (tgt r α c (z + 1) k).2 →
      (∀ x, z ≤ x → x ≤ j₁ → (plc r α c z k).2 ≤ (plc r α c x k).2) → (∀ x, z ≤ x → x ≤ j₀ → (plc r α c x k).2 < rowOf w.1.col X k) → (plc r α c z' k').2 < rowOf w.1.col X k' → rowOf w.1.col X k' ≤ (tgt r α c (z' + 1) k').2 →
      j₀ ≤ z' ∧ X + 3 / 4 ≤ Y' := by
    intro k k' hk hk' ne z z' a a' Y Y' zz zj K K' h1 h2 h3 h4 h5
    have e1 := Q.on D K'.views (hk'.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))) hk ne
    have h6 := h2 z' zz.le zj.le
    rw [e1] at h6
    obtain ⟨⟨m1, -⟩, -, m4⟩ := took_near K D (fo hk)
    obtain ⟨⟨n1, -⟩, -, n4⟩ := took_near K' D (fo hk')
    have ne' : ¬ |(rk (palette w.1.col) a' : ℝ) - rk (palette w.1.col) (w.1.col k')| < 1 := fun h => Q.foreign D hk' K' (rk_close K'.views.mem (mem_palette w.1.col k') h)
    have big : X + 3 / 4 ≤ Y' := by
      by_contra h
      refine ne' ?_
      unfold rowOf row at *
      have h7 : (rk (palette w.1.col) (w.1.col k') : ℝ) - rk (palette w.1.col) a' < 1 := by linarith
      have h8 : (rk (palette w.1.col) a' : ℝ) - rk (palette w.1.col) (w.1.col k') < 1 := by linarith
      rw [abs_lt]; constructor <;> linarith
    refine ⟨?_, big⟩
    by_contra h
    have := h3 z' zz.le (by omega)
    rw [e1] at this
    unfold rowOf row at this
    linarith
  obtain ⟨z, a, Y, -, z2, K, z3, z4, z5, z6⟩ := cr (.inl rfl)
  obtain ⟨z', a', Y', -, y2, K', y3, y4, y5, y6⟩ := cr (.inr rfl)
  rcases Nat.lt_trichotomy z z' with h | h | h
  · obtain ⟨h1, h2⟩ := two (.inl rfl) (.inr rfl) Q.ne h y2 K K' z4 z5 z6 y3 y4
    exact ⟨_, z', a', Y', .inr rfl, h1, y2, K', h2⟩
  · subst h; exact absurd (SevenNoSink.looks_same K.look K'.look) Q.ne
  · obtain ⟨h1, h2⟩ := two (.inr rfl) (.inl rfl) Q.ne.symm h z2 K' K y4 y5 y6 z3 z4
    exact ⟨_, z, a, Y, .inl rfl, h1, z2, K, h2⟩

/-- The places of a follower of the pair, while it is not called, are at most `1/4` apart, if the leaders have two colours. -/
theorem nearBoth_still (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') {j₀ j₁ : ℕ} (hi : i = g ∨ i = g') (tj : t ≤ j₀) (jσ : j₁ ≤ σ)
    (no : ∀ y, j₀ ≤ y → y < j₁ → ¬ NearBothNew r α c i y) (h1 : j₀ ≤ x) (h2 : x ≤ j₁) (h3 : j₀ ≤ y) (h4 : y ≤ j₁) : |(plc r α c x i).2 - (plc r α c y i).2| ≤ 1 / 4 := by
  have hf : Fo r α c i := by rcases hi with rfl | rfl; exacts [P.foll.1, P.foll.2]
  have ho : Own b' (plc r α c 0 i).1 := by rcases hi with rfl | rfl; exacts [P.own.1, P.own.2]
  have hr : (tgt r α c t i).2 = (plc r α c t i).2 := by rcases hi with rfl | rfl; exacts [P.rest.1, P.rest.2]
  have hO : Only r α c i t σ := by rcases hi with rfl | rfl; exacts [P.only.1, P.only.2]
  rcases nearBoth_rest_or_last D hf hr hO (tj.trans (h1.trans h2)) jσ with ⟨-, h⟩ | ⟨v, a, X, v1, v2, L⟩
  · rw [(h x (by omega) h2).1, (h y (by omega) h4).1, sub_self, abs_zero]; norm_num
  · have vj : v < j₀ := by
      by_contra h
      exact no v (by omega) v2 L.call.new
    have S : Sided r α c b b' l l' i (w.1.col l') (w.1.col l) := .inl ⟨ho, rfl, rfl⟩
    have := (L.since.room D hf S (x := x) (by omega) h2).near (L.since.room D hf S (x := y) (by omega) h4) two.symm
    convert this using 2
    ring

/-- **The height that `g` and `g'` read does not rise**: one call and the next one. -/
theorem nearBoth_mono_step (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') {j₀ j₁ : ℕ} (hi : i = g ∨ i = g') (hj : j = g ∨ j = g')
    (tj : t ≤ j₀) (jj : j₀ < j₁) (jσ : j₁ < σ) (C₀ : NearBothCall r α c i j₀ a₀ X₀) (C : NearBothCall r α c j j₁ a X) (no : ∀ y, j₀ < y → y < j₁ → ¬ NearBothNew r α c g y ∧ ¬ NearBothNew r α c g' y) : X ≤ X₀ := by
  by_contra lt
  push Not at lt
  have off : ∀ {i k}, i = g ∨ i = g' → k = k₁ ∨ k = k₂ → k ≠ i := fun hi hk => by
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    exacts [Q.off.1.1, Q.off.2.1, Q.off.1.2, Q.off.2.2]
  have in4 : ∀ {i}, i = g ∨ i = g' → i = g ∨ i = g' ∨ i = k₁ ∨ i = k₂ := fun hi => hi.imp id .inl
  obtain ⟨k, z, a', Y, hk, z1, z2, K, hY⟩ := nearBoth_rise P Q D tj jj jσ.le lt (fun k hk => Q.on D C₀.took.views (in4 hi) hk (off hi hk)) fun k hk => Q.on D C.took.views (in4 hj) hk (off hj hk)
  -- the other one of the pair
  obtain ⟨f, hf, fi, ho⟩ : ∃ f, (f = g ∨ f = g') ∧ f ≠ i ∧ Own b' (plc r α c 0 f).1 := by
    rcases hi with rfl | rfl
    exacts [⟨g', .inr rfl, P.ne.symm, P.own.2⟩, ⟨g, .inl rfl, P.ne, P.own.1⟩]
  have hf' : Fo r α c f := by rcases hf with rfl | rfl; exacts [P.foll.1, P.foll.2]
  have S : Sided r α c b b' l l' f (w.1.col l') (w.1.col l) := .inl ⟨ho, rfl, rfl⟩
  have m := nearBoth_still P D two hf tj jσ.le (fun y y1 y2 h => by
    rcases y1.eq_or_lt with rfl | y1
    · exact fi (SevenNoSink.looks_same h.1 C₀.took.look)
    · rcases hf with rfl | rfl
      exacts [(no y y1 y2).1 h, (no y y1 y2).2 h]) z1 z2.le le_rfl jj.le
  have h1 := (room_other D K.views hf' (off hf hk).symm S).near (room_other D C₀.took.views hf' fi S) two.symm
  have m := abs_le.1 m
  have h1 := abs_le.1 h1
  unfold row at h1
  linarith [m.1, m.2, h1.1, h1.2]

/-- **The height that `g` and `g'` read does not rise.** -/
theorem nearBoth_mono (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') {j₀ : ℕ} (hi : i = g ∨ i = g') (tj : t ≤ j₀) (C₀ : NearBothCall r α c i j₀ a₀ X₀) :
    ∀ j₁, j₀ < j₁ → j₁ < σ → ∀ j a X, (j = g ∨ j = g') → NearBothCall r α c j j₁ a X → X ≤ X₀ := by
  intro j₁
  induction j₁ using Nat.strong_induction_on with
  | _ j₁ ih =>
  intro jj jσ j a X hj C
  by_cases h : ∃ y, j₀ + 1 ≤ y ∧ y < j₁ ∧ (NearBothNew r α c g y ∨ NearBothNew r α c g' y)
  · obtain ⟨v, v1, v2, v3, v4⟩ := nearBoth_greatest h
    obtain ⟨f, a', X', hf, C'⟩ : ∃ f a' X', (f = g ∨ f = g') ∧ NearBothCall r α c f v a' X' := by
      rcases v3 with h | h
      · obtain ⟨a, X, K⟩ := (P.only.1 v (by omega) (by omega) h.1).resolve_left h.2
        obtain ⟨a, X, K⟩ := nearBoth_call D P.foll.1 K
        exact ⟨g, a, X, .inl rfl, K⟩
      · obtain ⟨a, X, K⟩ := (P.only.2 v (by omega) (by omega) h.1).resolve_left h.2
        obtain ⟨a, X, K⟩ := nearBoth_call D P.foll.2 K
        exact ⟨g', a, X, .inr rfl, K⟩
    exact (nearBoth_mono_step P Q D two hf hj (by omega) v2 jσ C' C fun y y1 y2 => not_or.1 (v4 y y1 y2)).trans (ih v v2 (by omega) (by omega) f a' X' hf C')
  · exact nearBoth_mono_step P Q D two hi hj tj jj jσ C₀ C fun y y1 y2 => not_or.1 fun h' => h ⟨y, by omega, y2, h'⟩

/-! ## 5. Leaders of two colours: true readings -/

theorem nearBoth_clash {z : ℝ} (h : z = X₁ ∨ ∃ k : ℕ, z = row X₁ k) (h' : z = X₂ ∨ ∃ k : ℕ, z = row X₂ k) (e : X₁ = X₂ + 1 / 4) : False := by
  have key : ∀ k k' : ℕ, (4 : ℝ) * k ≠ 4 * k' + 1 := fun k k' h => by
    have : 4 * k = 4 * k' + 1 := by exact_mod_cast h
    omega
  have key' : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  unfold row at h h'
  rcases h with h | ⟨k, h⟩ <;> rcases h' with h' | ⟨k', h'⟩
  · linarith
  · linarith [key' k']
  · have : (4 : ℝ) * k = 4 * (0 : ℕ) - 1 := by push_cast; linarith
    push_cast at this; linarith [key' k]
  · exact key k k' (by linarith)

/-- A last signal to one of the pair gives a call. -/
theorem nearBoth_call_new (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (hi : i = g ∨ i = g') (tv : t ≤ v) (vσ : v < σ) (h : NearBothNew r α c i v) : ∃ a X, NearBothCall r α c i v a X := by
  rcases hi with rfl | rfl
  · obtain ⟨a, X, K⟩ := (P.only.1 v tv vσ h.1).resolve_left h.2
    exact nearBoth_call D P.foll.1 K
  · obtain ⟨a, X, K⟩ := (P.only.2 v tv vσ h.1).resolve_left h.2
    exact nearBoth_call D P.foll.2 K

/-- If one of the pair was called before `τ`, there is a last call. -/
theorem nearBoth_last_ex (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (hi : i = g ∨ i = g') (tv : t ≤ v) (vτ : v < τ) (τσ : τ ≤ σ) (h : NearBothNew r α c i v) :
    ∃ y a X, v ≤ y ∧ y < τ ∧ NearBothLast r α c i y τ a X := by
  obtain ⟨y, y1, y2, y3, y4⟩ := nearBoth_greatest ⟨v, le_rfl, vτ, h⟩
  obtain ⟨a, X, C⟩ := nearBoth_call_new P D hi (by omega) (by omega) y3
  exact ⟨y, a, X, y1, y2, nearBoth_last_of D C y2 y4⟩

/-- The colour that is read in one look is unique. -/
theorem nearBoth_one_hue (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (hi : i = g ∨ i = g') (C : NearBothCall r α c i v a X) (C' : NearBothCall r α c i v a' X') : a = a' := by
  rcases hi with rfl | rfl
  · exact views_one D P.foll.1 P.foll.2 P.ne.symm C.took.views C'.took.views
  · exact views_one D P.foll.2 P.foll.1 P.ne C.took.views C'.took.views

/-- **The numbers of the one step**: `P₀`, `P₁` are places of the reader (colour `A`), `F` one of the other follower (colour `B`), and `x₃ ≤ x₂ ≤ x₁` the heights that are read.  Only the extreme values fit. -/
theorem nearBoth_num {n m : ℕ} {col : Fin n → Fin m} {p q A B : Fin m} (pq : p ≠ q) (mA : A ∈ palette col) (mB : B ∈ palette col) (AB : A ≠ B) {x₁ x₂ x₃ P₀ P₁ F : ℝ} (h₁ : x₂ ≤ x₁) (h₂ : x₃ ≤ x₂)
    (r1 : Room p q A (P₁ - row x₁ (rk (palette col) A))) (r2 : Room p q B (P₁ - row x₃ (rk (palette col) B))) (r3 : Room p q B (F - row x₂ (rk (palette col) B))) (r4 : Room p q B (F - row x₃ (rk (palette col) B)))
    (r5 : Room p q A (P₀ - row x₂ (rk (palette col) A))) (r6 : Room p q A (P₀ - row x₁ (rk (palette col) A))) :
    x₁ = x₂ + 1 / 4 ∧ (A = q ∧ B = p) ∧ (P₀ = row x₁ (rk (palette col) A) ∧ P₁ = row x₁ (rk (palette col) A) + 1 / 4 ∧ F = row x₂ (rk (palette col) B) - 1 / 4) ∧ rk (palette col) B < rk (palette col) A := by
  obtain ⟨n1, n1'⟩ := abs_le.1 (r3.near r4 pq)
  obtain ⟨n2, n2'⟩ := abs_le.1 (r5.near r6 pq)
  have far : ¬ |(rk (palette col) A : ℝ) - rk (palette col) B| < 1 := fun h => AB (rk_close mA mB h)
  obtain ⟨⟨a1, a2⟩, -, a4⟩ := r1
  obtain ⟨⟨b1, b2⟩, b3, -⟩ := r2
  obtain ⟨⟨c1, c2⟩, -, c4⟩ := r3
  obtain ⟨⟨d1, d2⟩, -, d4⟩ := r4
  obtain ⟨⟨e1, e2⟩, e3, -⟩ := r5
  obtain ⟨⟨f1, f2⟩, f3, -⟩ := r6
  unfold row at *
  have g1 : (1 : ℝ) ≤ (rk (palette col) A : ℝ) - rk (palette col) B := by
    by_contra h
    exact far (abs_lt.2 ⟨by linarith, not_le.1 h⟩)
  have cA : A = q := a4 (by linarith)
  have cB : B = p := b3 (by linarith)
  have c4 := not_lt.1 fun h => pq (cB.symm.trans (c4 h))
  have d4 := not_lt.1 fun h => pq (cB.symm.trans (d4 h))
  have e3 := not_lt.1 fun h => pq ((e3 h).symm.trans cA)
  have f3 := not_lt.1 fun h => pq ((f3 h).symm.trans cA)
  refine ⟨by linarith, ⟨cA, cB⟩, ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  have : (rk (palette col) B : ℝ) < rk (palette col) A := by linarith
  exact_mod_cast this

/-- A last signal that takes `i` to more than its row: `l'` is at the height that is read, or on a row under it. -/
theorem nearBoth_settled_up (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vσ : v < σ) (C : NearBothCall r α c i v a X)
    (h₁ : (plc r α c v i).2 ≤ row X (rk (palette w.1.col) a)) (h₂ : row X (rk (palette w.1.col) a) < (tgt r α c (v + 1) i).2) : (plc r α c t l').2 = X ∨ ∃ k : ℕ, (plc r α c t l').2 = row X k := by
  obtain ⟨β, s', β0, β1, hz, hs⟩ := C.why
  have lead := nearBoth_lead P.case D tv vσ C.took
  rcases hs with ⟨rfl, -, -⟩ | ⟨⟨-, hset⟩, -⟩ | ⟨rfl, -⟩
  · exfalso
    have := SevenLastTwoOld.way_le h₁ (show row X (rk (palette w.1.col) a) + -(1 / 4) ≤ row X (rk (palette w.1.col) a) by linarith) β0 β1
    linarith
  · have h := hset b' l' (D.lead' v)
    rw [lead] at h
    exact h.imp id fun ⟨k, _, _, h⟩ => ⟨k, h⟩
  · exfalso
    have := SevenLastTwoOld.way_le h₁ (show row X (rk (palette w.1.col) a) + 0 ≤ row X (rk (palette w.1.col) a) by linarith) β0 β1
    linarith

/-- **A follower of the half of `l'` reads the colour of `l'`, and the one of `l` has a greater rank**: `l'` is at the height that is read, or on a row under it. -/
theorem nearBoth_settled_own (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (hi : Fo r α c i) (oi : Own b' (plc r α c 0 i).1) (tv : t ≤ v) (vσ : v < σ)
    (C : NearBothCall r α c i v (w.1.col l') X) (lt : rk (palette w.1.col) (w.1.col l') < rk (palette w.1.col) (w.1.col l)) :
    ((plc r α c t l').2 = row X (rk (palette w.1.col) (w.1.col l')) ∧ (plc r α c v i).2 ≤ (tgt r α c (v + 1) i).2) ∨ ((plc r α c t l').2 ≠ row X (rk (palette w.1.col) (w.1.col l')) ∧
      ((plc r α c t l').2 = X ∨ ∃ k : ℕ, (plc r α c t l').2 = row X k)) := by
  have lead := nearBoth_lead P.case D tv vσ C.took
  have on := (room_own D C.took.views hi (.inl ⟨oi, rfl, rfl⟩)).2.2
  obtain ⟨β, s', β0, β1, hz, hs⟩ := C.why
  rcases hs with ⟨-, ⟨β', p, hp, hc, -, hne, -⟩, hset⟩ | ⟨⟨⟨-, β', p, hp, hc, ho, -⟩, -⟩, -⟩ | ⟨rfl, hs⟩
  · right
    have h := hset b' l' (D.lead' v)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hc two
    rw [lead] at h hne
    exact ⟨hne, h.imp id fun ⟨k, _, _, h⟩ => ⟨k, h⟩⟩
  · exfalso
    rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact two hc
    · exact ho (by rw [D.column v hi]; exact oi)
  · left
    rcases hs with ⟨β', q, hq, h2, -⟩ | hs
    · exfalso
      have h3 := rk_lt (mem_palette w.1.col l') h2
      rcases D.third hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · omega
      · exact lt_irrefl _ h2
    · obtain ⟨β', p, hp, hc, hcl⟩ := C.took.leader
      obtain ⟨rfl, rfl⟩ : β' = b' ∧ p = l' := (D.third hp).resolve_left fun h => two (by rw [← h.2, hc])
      have h := hs β' p hp hc hcl
      rw [lead] at h
      refine ⟨h, ?_⟩
      have := not_lt.1 fun h => two.symm (on h)
      rw [hz]
      nlinarith

/-- **The one step**: `i` and `f` had true last calls, at `v` and `z`, before `i` is called at `x`; then this reading is true too. -/
theorem nearBoth_true_step (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (hi : i = g ∨ i = g') (hf : f = g ∨ f = g') (fi : f ≠ i)
    (tv : t ≤ v) (tz : t ≤ z) (xσ : x < σ) (I : NearBothLast r α c i v x (w.1.col i) X₁) (F : NearBothLast r α c f z x (w.1.col f) X₂) (C : NearBothCall r α c i x (w.1.col f) X) : w.1.col i = w.1.col f := by
  have hi' : Fo r α c i := by rcases hi with rfl | rfl; exacts [P.foll.1, P.foll.2]
  have hf' : Fo r α c f := by rcases hf with rfl | rfl; exacts [P.foll.1, P.foll.2]
  have oi : Own b' (plc r α c 0 i).1 := by rcases hi with rfl | rfl; exacts [P.own.1, P.own.2]
  have of : Own b' (plc r α c 0 f).1 := by rcases hf with rfl | rfl; exacts [P.own.1, P.own.2]
  have S : Sided r α c b b' l l' i (w.1.col l') (w.1.col l) := .inl ⟨oi, rfl, rfl⟩
  have S' : Sided r α c b b' l l' f (w.1.col l') (w.1.col l) := .inl ⟨of, rfl, rfl⟩
  have vx := I.since.lt
  have zx := F.since.lt
  have m1 := nearBoth_mono P Q D two hi tv I.call x vx xσ i _ X hi C
  have m2 := nearBoth_mono P Q D two hf tz F.call x zx xσ i _ X hi C
  have r1 := I.since.room D hi' S vx.le le_rfl
  have r2 := room_own D C.took.views hi' S
  have r3 := F.since.room D hf' S' zx.le le_rfl
  have r4 := room_other D C.took.views hf' fi S'
  by_contra ne
  rcases Nat.lt_trichotomy v z with vz | vz | vz
  · have m3 := nearBoth_mono P Q D two hi tv I.call z vz (by omega) f _ X₂ hf F.call
    have r5 := room_other D F.call.took.views hi' fi.symm S
    have r6 := I.since.room D hi' S vz.le zx.le
    obtain ⟨x1, ⟨ci, cf⟩, ⟨q1, q2, q3⟩, lt⟩ := nearBoth_num two.symm (mem_palette _ _) (mem_palette _ _) ne m3 m2 r1 r2 r3 r4 r5 r6
    have s1 : (plc r α c t l').2 = X₁ ∨ ∃ k : ℕ, (plc r α c t l').2 = row X₁ k := by
      obtain ⟨ε, hε, w1, w2⟩ := I.way
      have w3 := w1 z x vz.le zx.le le_rfl
      have w4 := w1 v z le_rfl vz.le zx.le
      have w5 := w2 x vx le_rfl
      have up : ε = 1 := hε.resolve_right fun h => by subst h; linarith
      subst up
      exact nearBoth_settled_up P D tv (by omega) I.call (by linarith) (by linarith)
    have Fc := F.call
    rw [cf] at Fc
    rw [ci, cf] at lt
    have s2 : (plc r α c t l').2 = X₂ ∨ ∃ k : ℕ, (plc r α c t l').2 = row X₂ k := by
      rcases nearBoth_settled_own P D two hf' of tz (by omega) Fc lt with ⟨h, -⟩ | ⟨-, h⟩
      exacts [.inr ⟨_, h⟩, h]
    exact nearBoth_clash s1 s2 x1
  · subst vz; exact fi (SevenNoSink.looks_same F.call.took.look I.call.took.look)
  · have m3 := nearBoth_mono P Q D two hf tz F.call v vz (by omega) i _ X₁ hi I.call
    obtain ⟨n1, n1'⟩ := abs_le.1 (r3.near r4 two.symm)
    obtain ⟨a1, a2⟩ := r1.1
    obtain ⟨b1, b2⟩ := r2.1
    refine ne (rk_close (mem_palette _ _) (mem_palette _ _) (abs_lt.2 ⟨?_, ?_⟩)) <;> unfold row at * <;> linarith

/-- **True first readings**: with leaders of two colours, if `g` reads its own colour in its last call before the first one of `g'`, case (c) does not occur. -/
theorem nearBoth_no_true (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (F : NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂)
    (h₁ : a₁ = w.1.col g) : False := by
  obtain ⟨hg, hg'⟩ := P.foll
  have h₂ := (nearBoth_first_hue F P D).1 h₁
  subst h₁
  subst h₂
  -- the two colours
  have ne : w.1.col g ≠ w.1.col g' := fun h => by
    rcases F.last.call.took.close D hg with ⟨e1, d1⟩ | ⟨e1, d1⟩ <;> rcases F.call.took.close D hg' with ⟨e2, d2⟩ | ⟨e2, d2⟩
    · exact P.ne (close_one D hg hg' rfl h.symm (.inl rfl) d1 (by rw [h]; exact d2))
    · exact two (e1.trans (h.trans e2.symm))
    · exact two (e2.trans (h.symm.trans e1.symm))
    · exact P.ne (close_one D hg hg' rfl h.symm (.inr rfl) d1 (by rw [h]; exact d2))
  have hue : ∀ {i f}, (i = g ∨ i = g') → (f = g ∨ f = g') → f ≠ i → ∀ {a}, (a = w.1.col l ∨ a = w.1.col l') → a ≠ w.1.col i → a = w.1.col f := by
    have e1 := took_hue F.last.call.took D
    have e2 := took_hue F.call.took D
    intro i f hi hf fi a ha hne
    rcases hi with rfl | rfl <;> rcases hf with rfl | rfl <;> first
      | exact absurd rfl fi
      | (rcases ha with ha | ha <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> first
          | exact ha.trans e1.symm
          | exact ha.trans e2.symm
          | exact absurd (e1.trans e2.symm) ne
          | exact absurd (ha.trans e1.symm) hne
          | exact absurd (ha.trans e2.symm) hne)
  have all : ∀ j, u ≤ j → j < σ → ∀ i a X, (i = g ∨ i = g') → NearBothCall r α c i j a X → a = w.1.col i := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro uj jσ i a X hi C
    rcases uj.eq_or_lt with rfl | uj
    · obtain rfl := SevenNoSink.looks_same C.took.look F.last.call.took.look
      exact nearBoth_one_hue P D (.inl rfl) C F.last.call
    rcases Nat.lt_trichotomy j x with jx | rfl | jx
    · rcases hi with rfl | rfl
      · exact absurd C.new (F.last.no j uj jx)
      · exact absurd C.new (F.no j (F.tu.trans uj.le) jx)
    · obtain rfl := SevenNoSink.looks_same C.took.look F.call.took.look
      exact nearBoth_one_hue P D (.inr rfl) C F.call
    by_contra hne
    have tu := F.tu
    have ux := F.ux
    have last : ∀ {f}, (f = g ∨ f = g') → ∃ v X, u ≤ v ∧ NearBothLast r α c f v j (w.1.col f) X := fun {f} hf => by
      obtain ⟨v, a, X, v1, v2, L⟩ : ∃ v a X, u ≤ v ∧ v < j ∧ NearBothLast r α c f v j a X := by
        rcases hf with rfl | rfl
        · exact nearBoth_last_ex P D (.inl rfl) tu (by omega) jσ.le F.last.call.new
        · obtain ⟨v, a, X, v1, h⟩ := nearBoth_last_ex P D (.inr rfl) (tu.trans ux.le) jx jσ.le F.call.new
          exact ⟨v, a, X, by omega, h⟩
      obtain rfl := ih v v2 v1 (by omega) f a X hf L.call
      exact ⟨v, X, v1, L⟩
    obtain ⟨f, hf, fi⟩ : ∃ f, (f = g ∨ f = g') ∧ f ≠ i := by
      rcases hi with rfl | rfl
      exacts [⟨g', .inr rfl, P.ne.symm⟩, ⟨g, .inl rfl, P.ne⟩]
    obtain rfl := hue hi hf fi (took_hue C.took D) hne
    obtain ⟨v, Y, v1, I⟩ := last hi
    obtain ⟨z, Z, z1, F'⟩ := last hf
    exact hne (nearBoth_true_step P Q D two hi hf fi (by omega) (by omega) jσ I F' C).symm
  -- the last calls
  have tu := F.tu
  have ux := F.ux
  have xσ := F.xσ
  obtain ⟨v, a, X, v1, v2, L⟩ := nearBoth_last_ex P D (.inl rfl) tu (by omega) le_rfl F.last.call.new
  obtain ⟨v', a', X', v1', v2', L'⟩ := nearBoth_last_ex P D (.inr rfl) (tu.trans ux.le) xσ le_rfl F.call.new
  have e1 := P.case.back.1 g (D.inner σ hg)
  have e2 := P.case.back.1 g' (D.inner σ hg')
  have t1 := all v v1 v2 g a X (.inl rfl) L.call
  have t2 := all v' (by omega) v2' g' a' X' (.inr rfl) L'.call
  rcases Nat.lt_trichotomy v v' with h | h | h
  · exact ne ((outCrowd_hue D hg hg' P.own.1 P.own.2 P.ne L.since L'.since h e1 e2).trans t2)
  · subst h; exact P.ne (SevenNoSink.looks_same L.call.took.look L'.call.took.look)
  · exact ne.symm ((outCrowd_hue D hg' hg P.own.2 P.own.1 P.ne.symm L'.since L.since h e2 e1).trans t1)

/-! ## 6. Leaders of two colours: foreign readings -/

/-- **What foreign first readings lead to**: `g` is called for the last time at `u`, before `g'` is called at all, and takes the colour of `g'`; every call of `g'`, the first one at `x`, takes the colour of `g`; this colour has the smaller rank; and `g` moves less than `1/4` from `u` on. -/
structure NearBothSwap (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' g g' : Fin w.1.n) (t σ u x : ℕ) (X₁ X₂ : ℝ) : Prop where
  tu : t ≤ u
  ux : u < x
  xσ : x < σ
  last : NearBothLast r α c g u σ (w.1.col g') X₁
  call : NearBothCall r α c g' x (w.1.col g) X₂
  no : ∀ y, t ≤ y → y < x → ¬ NearBothNew r α c g' y
  keep : ∀ y, t ≤ y → y ≤ x → (plc r α c y g').2 = (plc r α c t g').2
  hue : ∀ j a X, x ≤ j → j < σ → NearBothCall r α c g' j a X → a = w.1.col g
  strict : ∀ y z, u ≤ y → y ≤ σ → u ≤ z → z ≤ σ → |(plc r α c y g).2 - (plc r α c z g).2| < 1 / 4
  lt : rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) (w.1.col g')
  leads : (w.1.col g = w.1.col l' ∧ w.1.col g' = w.1.col l) ∨ (w.1.col g = w.1.col l ∧ w.1.col g' = w.1.col l')

theorem nearBoth_swap (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (F : NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂)
    (h₁ : a₁ ≠ w.1.col g) : NearBothSwap r α c l l' g g' t σ u x X₁ X₂ := by
  obtain ⟨hg, hg'⟩ := P.foll
  have h₂ : a₂ ≠ w.1.col g' := fun h => h₁ ((nearBoth_first_hue F P D).2 h)
  obtain ⟨tu, ux, xσ, last, call, no, keep⟩ := F
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨P.own.1, rfl, rfl⟩
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨P.own.2, rfl, rfl⟩
  have m := mem_palette w.1.col
  have ma₁ := last.call.took.views.mem
  have ma₂ := call.took.views.mem
  have X12 : X₂ ≤ X₁ := nearBoth_mono P Q D two (.inl rfl) tu last.call x ux xσ g' _ X₂ (.inr rfl) call
  have r1 := last.since.room D hg S ux.le le_rfl
  have r2 := room_other D call.took.views hg P.ne S
  have r3 := room_other D last.call.took.views hg' P.ne.symm S'
  have r4 := room_own D call.took.views hg' S'
  rw [keep u tu ux.le] at r3
  rw [keep x (by omega) le_rfl] at r4
  -- the ranks
  have int : ∀ {A B : Fin w.1.m}, A ≠ B → A ∈ palette w.1.col → B ∈ palette w.1.col → -1 < (rk (palette w.1.col) A : ℝ) - rk (palette w.1.col) B → rk (palette w.1.col) B < rk (palette w.1.col) A := fun {A B} ne mA mB h => by
    by_contra h'
    have h' : (rk (palette w.1.col) A : ℝ) ≤ rk (palette w.1.col) B := by exact_mod_cast not_lt.1 h'
    exact ne (rk_close mA mB (abs_lt.2 ⟨h, by linarith⟩))
  have lt₁ : rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) a₁ := int h₁ ma₁ (m g) (by
    have := r1.1; have := r2.1; unfold row at *; linarith [r1.1.1, r1.1.2, r2.1.1, r2.1.2])
  have lt₁' : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a₁ := by exact_mod_cast lt₁
  have lt₂ : rk (palette w.1.col) a₂ < rk (palette w.1.col) (w.1.col g') := int (Ne.symm h₂) (m g') ma₂ (by
    unfold row at *; linarith [r1.1.1, r1.1.2, r2.1.1, r2.1.2, r3.1.1, r3.1.2, r4.1.1, r4.1.2])
  -- from `x` on only `g'` is called
  have only : ∀ j, x ≤ j → j < σ → ∀ i a X, (i = g ∨ i = g') → NearBothCall r α c i j a X → i = g' ∧ rk (palette w.1.col) a ≤ rk (palette w.1.col) a₂ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro xj jσ i a X hi C
    rcases xj.eq_or_lt with rfl | xj
    · obtain rfl := SevenNoSink.looks_same C.took.look call.took.look
      exact ⟨rfl, by rw [nearBoth_one_hue P D (.inr rfl) C call]⟩
    obtain ⟨z, a', Z, z1, z2, L⟩ := nearBoth_last_ex P D (.inr rfl) (by omega) xj jσ.le call.new
    obtain ⟨-, h3⟩ := ih z z2 z1 (by omega) g' a' Z (.inr rfl) L.call
    have h4 := nearBoth_mono P Q D two (.inr rfl) (by omega) L.call j z2 jσ i a X hi C
    have h5 := (L.since.room D hg' S' z2.le le_rfl).1
    rcases hi with rfl | rfl
    · exfalso
      have h6 := (room_other D C.took.views hg' P.ne.symm S').1
      have h7 : (rk (palette w.1.col) a' : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g') := by exact_mod_cast lt_of_le_of_lt h3 lt₂
      unfold row at *
      linarith [h5.1, h5.2, h6.1, h6.2]
    · refine ⟨rfl, le_trans (not_lt.1 fun h => ?_) h3⟩
      have h6 := (room_own D C.took.views hg' S').1
      have h7 : (rk (palette w.1.col) a' : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
      unfold row at *
      linarith [h5.1, h5.2, h6.1, h6.2]
  have L : NearBothLast r α c g u σ a₁ X₁ := nearBoth_last_of D last.call (by omega) fun y y1 y2 h => by
    rcases Nat.lt_trichotomy y x with yx | rfl | yx
    · exact last.no y y1 yx h
    · exact P.ne (SevenNoSink.looks_same h.1 call.took.look)
    · obtain ⟨a, X, C⟩ := nearBoth_call_new P D (.inl rfl) (by omega) y2 h
      exact P.ne (only y yx.le y2 g a X (.inl rfl) C).1
  have e1 := P.case.back.1 g (D.inner σ hg)
  have e2 := P.case.back.1 g' (D.inner σ hg')
  -- `g` does not arrive
  have strict : ∀ y z, u ≤ y → y ≤ σ → u ≤ z → z ≤ σ → |(plc r α c y g).2 - (plc r α c z g).2| < 1 / 4 := by
    obtain ⟨ε, hε, w1, w2⟩ := L.way
    have n1 := abs_le.1 ((room_own D L.call.took.views hg S).near (L.call.took.goal D hg S) two.symm)
    have h1 := w2 σ (by omega) le_rfl
    have h2 := P.case.none g hg
    have key : ∀ y, u ≤ y → y ≤ σ → ε * (plc r α c u g).2 ≤ ε * (plc r α c y g).2 ∧ ε * (plc r α c y g).2 < ε * (tgt r α c (u + 1) g).2 := fun y y1 y2 => by
      refine ⟨w1 u y le_rfl y1 y2, lt_of_le_of_lt (w1 y σ y1 y2 le_rfl) (lt_of_lt_of_le (lt_of_le_of_ne h1.1 fun h => h2 ?_) h1.2)⟩
      rw [← e1]
      rcases hε with rfl | rfl <;> linarith
    intro y z y1 y2 z1 z2
    have a1 := key y y1 y2
    have a2 := key z z1 z2
    rw [abs_lt]
    rcases hε with rfl | rfl <;> constructor <;> linarith [n1.1, n1.2]
  -- all calls of `g'` read one colour
  have hue : ∀ j, x ≤ j → j < σ → ∀ a X, NearBothCall r α c g' j a X → a = a₂ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro xj jσ a X C
    rcases xj.eq_or_lt with rfl | xj
    · exact nearBoth_one_hue P D (.inr rfl) C call
    obtain ⟨z, a', Z, z1, z2, K⟩ := nearBoth_last_ex P D (.inr rfl) (by omega) xj jσ.le call.new
    obtain rfl := ih z z2 z1 (by omega) a' Z K.call
    have h1 := (K.since.room D hg' S' z2.le le_rfl).1
    have h2 := (room_own D C.took.views hg' S').1
    have h3 := room_other D K.call.took.views hg P.ne S
    have h4 := room_other D C.took.views hg P.ne S
    have h5 := abs_le.1 (h3.near h4 two.symm)
    have h6 := abs_lt.1 (strict z j (by omega) (by omega) (by omega) (by omega))
    refine rk_close C.took.views.mem K.call.took.views.mem (abs_lt.2 ?_)
    unfold row at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2, h6.1, h6.2]
  obtain ⟨v, a, X, v1, v2, K⟩ := nearBoth_last_ex P D (.inr rfl) (by omega) xσ le_rfl call.new
  have c₂ : w.1.col g = a₂ := (outCrowd_hue D hg hg' P.own.1 P.own.2 P.ne L.since K.since (by omega) e1 e2).trans (hue v v1 v2 a X K.call)
  subst c₂
  have c₁ : a₁ = w.1.col g' := by
    have n1 := abs_le.1 (r2.near r4 two.symm)
    refine rk_close ma₁ (m g') (abs_lt.2 ?_)
    unfold row at *
    constructor <;> linarith [r1.1.1, r1.1.2, r3.1.1, r3.1.2, n1.1, n1.2]
  subst c₁
  refine ⟨tu, ux, xσ, L, call, no, keep, fun j a X h1 h2 h3 => hue j h1 h2 a X h3, strict, lt₁, ?_⟩
  rcases took_hue last.call.took D with h3 | h3 <;> rcases took_hue call.took D with h4 | h4
  · exact absurd (h3.trans h4.symm) h₁
  · exact .inl ⟨h4, h3⟩
  · exact .inr ⟨h4, h3⟩
  · exact absurd (h3.trans h4.symm) h₁

/-- **After the last call of `g` no other follower is called by a last signal**: beside `g` and `g'` no true reading is possible any more. -/
theorem NearBothSwap.quiet (W : NearBothSwap r α c l l' g g' t σ u x X₁ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (og : o ≠ g) (og' : o ≠ g') (uv : u < v) (vσ : v < σ)
    (K : Took r α c o v a X) : False := by
  obtain ⟨hg, hg'⟩ := P.foll
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨P.own.1, rfl, rfl⟩
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨P.own.2, rfl, rfl⟩
  have tu := W.tu
  have ux := W.ux
  have xσ := W.xσ
  obtain ⟨z, Y, z1, z2, h1, h2⟩ : ∃ z Y, u ≤ z ∧ z ≤ σ ∧ Room (w.1.col l') (w.1.col l) (w.1.col g) ((plc r α c z g).2 - row Y (rk (palette w.1.col) (w.1.col g))) ∧
      Room (w.1.col l') (w.1.col l) (w.1.col g) ((plc r α c v g').2 - row Y (rk (palette w.1.col) (w.1.col g))) := by
    rcases Nat.lt_or_ge x v with xv | xv
    · obtain ⟨z, a', Z, z1, z2, L⟩ := nearBoth_last_ex P D (.inr rfl) (by omega) xv vσ.le W.call.new
      obtain rfl := W.hue z a' Z z1 (by omega) L.call
      exact ⟨z, Z, by omega, by omega, room_other D L.call.took.views hg P.ne S, L.since.room D hg' S' z2.le le_rfl⟩
    · refine ⟨x, X₂, ux.le, xσ.le, room_other D W.call.took.views hg P.ne S, ?_⟩
      have := room_own D W.call.took.views hg' S'
      rwa [W.keep x (by omega) le_rfl, ← W.keep v (by omega) xv] at this
  have n1 := abs_le.1 (h1.near h2 two.symm)
  have n2 := abs_lt.1 (W.strict z v z1 z2 uv.le vσ.le)
  have h3 := (room_other D K.views hg og.symm S).1
  have h4 := (room_other D K.views hg' og'.symm S').1
  have h5 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g') := by exact_mod_cast W.lt
  unfold row at *
  linarith [n1.1, n1.2, n2.1, n2.2, h3.1, h3.2, h4.1, h4.2]

/-- **The colour of `g'` is the last one.** -/
theorem NearBothSwap.max (W : NearBothSwap r α c l l' g g' t σ u x X₁ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') :
    (∀ a ∈ palette w.1.col, rk (palette w.1.col) a ≤ rk (palette w.1.col) (w.1.col g')) ∧ rk (palette w.1.col) (w.1.col g') = (palette w.1.col).card := by
  obtain ⟨hg, hg'⟩ := P.foll
  have tu := W.tu
  have ux := W.ux
  have xσ := W.xσ
  have lt := W.lt
  have key : ∀ o, rk (palette w.1.col) (w.1.col o) ≤ rk (palette w.1.col) (w.1.col g') := by
    intro o
    by_contra h
    push Not at h
    have ol : w.1.col o ≠ w.1.col l ∧ w.1.col o ≠ w.1.col l' := by
      constructor <;> intro h' <;> rw [h'] at h <;> rcases W.leads with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at lt <;> rw [h2] at h <;> omega
    have ho : Fo r α c o := by
      rcases Settle.inner_or D.n5 (D.cells 0) o with h' | ⟨β, h'⟩
      · exact h'
      · rcases D.third h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [absurd rfl ol.1, absurd rfl ol.2]
    have og : o ≠ g := by rintro rfl; omega
    have og' : o ≠ g' := by rintro rfl; omega
    obtain ⟨p, q, S⟩ := sided_ex D o
    have at_u := room_other D W.last.call.took.views ho og S
    have at_u := at_u.zero (by rcases S with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩; exacts [ol.2, ol.1]) (by rcases S with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩; exacts [ol.1, ol.2])
    have h1 := (W.last.since.room D hg (.inl ⟨P.own.1, rfl, rfl⟩) (x := σ) (by omega) le_rfl).1
    rw [P.case.back.1 g (D.inner σ hg)] at h1
    have h2 : (rk (palette w.1.col) (w.1.col g') : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col o) := by exact_mod_cast h
    obtain ⟨k, a, X, k1, k2, K, k3, k4, k5, -⟩ := nearBoth_climb (i₀ := u) (j₀ := σ) (ρ := H) D (P.sink o ho) (P.drop o ho) tu (by omega) le_rfl (by unfold row at *; linarith [h1.1]) (P.case.back.1 o (D.inner σ ho)).ge
    rcases Nat.lt_trichotomy k u with ku | rfl | ku
    · have h3 := k5 u ku.le (by omega)
      have h4 := took_near K D ho
      unfold row at *
      linarith [h1.1, h4.1.1, h4.2.2]
    · exact og (SevenNoSink.looks_same K.look W.last.call.took.look)
    · exact W.quiet P D two og og' ku k2 K
  have key' : ∀ a ∈ palette w.1.col, rk (palette w.1.col) a ≤ rk (palette w.1.col) (w.1.col g') := fun a ha => by
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ha
    exact key o
  refine ⟨key', ?_⟩
  unfold rk
  congr 1
  refine Finset.filter_true_of_mem fun a ha => not_lt.1 fun h => ?_
  exact absurd (rk_lt ha h) (not_lt.2 (key' a ha))

/-- **`l'` is more than `1/4` above `g'` at `t`.** -/
theorem NearBothSwap.high (W : NearBothSwap r α c l l' g g' t σ u x X₁ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l') (home : (plc r α c t l).1 = b) (R : Reads r α c t X) :
    (plc r α c t g').2 + 1 / 4 < (plc r α c t l').2 := by
  obtain ⟨hg, hg'⟩ := P.foll
  have max := (W.max P D two).1
  have tu := W.tu
  have ux := W.ux
  obtain ⟨k, hk, dk⟩ := P.deep
  have rank : ∀ a ∈ palette w.1.col, (rk (palette w.1.col) a : ℝ) ≤ rk (palette w.1.col) (w.1.col g') := fun a ha => by exact_mod_cast max a ha
  have low : |gap w.1.col (plc r α c t) X g'| ≤ 1 / 4 ∧ ∃ a ∈ palette w.1.col, |(plc r α c t k).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 := by
    rcases SevenLastHomeStrip.near_of_reads D home P.case.home R with h | ⟨i, a, hc, V, -, -, h⟩
    · exact ⟨h g' (D.inner t hg'), _, mem_palette _ k, h k (D.inner t hk)⟩
    · have ig : g' ≠ i := fun h' => W.no t le_rfl (by omega) (by
        subst h'
        exact ⟨hc.2.1, fun h2 => hc.2.2 (Prod.ext (tgt_col D hg' _ _) h2)⟩)
      refine ⟨h g' ig (D.inner t hg'), ?_⟩
      by_cases hki : k = i
      · subst hki; exact ⟨a, V.mem, V.own.1⟩
      · exact ⟨_, mem_palette _ k, h k hki (D.inner t hk)⟩
  obtain ⟨h1, a, ha, h2⟩ := low
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have h3 := rank a ha
  unfold gap rowOf at h1
  unfold row at *
  linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## 7. The half of `l`, and old targets -/

/-- **A call of the service in one state**: the target is not under the last row, and a follower of this half that is nearer to `b` is on its row. -/
theorem nearBoth_service {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {l i f : Fin n} {z : ℝ × ℝ} (tm : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hl : Leads x b l)
    (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (oi : Own b (x i).1) (hT : Turn col x i ρ z) (hz : z.2 ≠ (x i).2) (away : ¬ ∀ β p, Leads x β p → (x p).1 = β)
    (hf : Foll n (x f).1) (of : Own b (x f).1) (near : |(x f).1 - b| < |(x i).1 - b|) : ∃ Ξ, row Ξ (palette col).card ≤ z.2 ∧ (x f).2 ≤ rowOf col Ξ f := by
  have n5 := tm.n5
  obtain ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, rest, h1, h2, h3⟩ := ((SevenSeenService.foll_look tm hW hH hi hT).resolve_left fun h => hz (by rw [h])).resolve_left away
  obtain rfl : β = b := own_unique hp.1 hl.1 (tm.onCol hi) hoβ oi
  have fol : ∀ {j}, Foll n (x j).1 → SevenRowGroups.Fol e j := fun hj => (SevenRowGroups.fol_iff n5 hc).2 (SevenLooseHalt.inner_of tm hj)
  have at' : ∀ {j}, Foll n (x j).1 → (x j).1 = SevenRowGroups.colOf e j := fun hj => SevenRowGroups.at_col n5 hc (fol hj)
  have foll : ∀ {j}, SevenRowGroups.Fol e j → Foll n (x j).1 := fun hj => ((SevenRowGroups.fol_iff n5 hc).1 hj).foll
  have K : SevenPoor.Called e col x β i Ξ k := ⟨hp.1, ⟨fol hi, by rw [← at' hi]; exact oi⟩, k1, k2, ⟨p, hp, by rw [← at' hi]; exact hs⟩, fun g gi hg => rest g (foll hg.1) (by rw [at' (foll hg.1)]; exact hg.2) gi⟩
  have hr := SevenLooseHalves.rows_of_call tm n6 ho hc K hT (fun h => hz (by rw [h])) ⟨fol hf, by rw [← at' hf]; exact of⟩ (by rwa [← at' hf, ← at' hi])
  refine ⟨Ξ, le_trans ?_ h2, hr.le⟩
  have : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  unfold row; linarith

/-- **Old targets at the first last step after a rest**: a follower `m` of the half of `l` has its target on its height, or not under the last row under a height `Ξ`, and a follower `f` of this half that is nearer to `b` is not above its row under `Ξ`. -/
theorem nearBoth_old (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hm : Fo r α c m) (om : Own b (plc r α c 0 m).1) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1)
    (near : |(plc r α c 0 f).1 - b| < |(plc r α c 0 m).1 - b|) : (tgt r α c t m).2 = (plc r α c t m).2 ∨ ∃ Ξ, row Ξ (palette w.1.col).card ≤ (tgt r α c t m).2 ∧ (plc r α c t f).2 ≤ rowOf w.1.col Ξ f := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have tT : t ≤ T := by have := epochs_le hE; omega
  have hN' : B + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE' h2.loose (fun v a1 a2 h => h4 v a1 a2 (SevenLooseInner.LastRise.last h))
  have P : ∀ v, s₀ ≤ v → v ≤ t → offs b (plc r α c v l).1 ≤ 0 ∧ offs b' (plc r α c v l').1 ≤ 0 := fun v a1 a2 => by
    have h : ¬ (0 < offs b (plc r α c v l).1 ∨ 0 < offs b' (plc r α c v l').1) := fun h => by
      obtain ⟨y, hy, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hB hN (L v a1 a2) h (epochs_earlier a2 hE)
      exact O.opn y hy h
    exact ⟨not_lt.1 fun k => h (.inl k), not_lt.1 fun k => h (.inr k)⟩
  have key : ∀ v, s₀ ≤ v → v ≤ t → (tgt r α c v m).2 = (plc r α c v m).2 ∨ ∃ Ξ, row Ξ (palette w.1.col).card ≤ (tgt r α c v m).2 ∧ (plc r α c v f).2 ≤ rowOf w.1.col Ξ f := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => .inl (by rw [h3])
    | succ v hv ih =>
      intro hvt
      have ih := ih (by omega)
      have fall : (plc r α c (v + 1) f).2 ≤ (plc r α c v f).2 := ((L v hv (by omega)).sink.fall D (D.inner v hf)).1
      rcases D.one v m with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
      · have p : (plc r α c (v + 1) m).2 = (plc r α c v m).2 + β * ((tgt r α c v m).2 - (plc r α c v m).2) := by rw [e1]; rfl
        rw [e2]
        rcases ih with h | ⟨Ξ, h5, h6⟩
        · left; rw [p, h]; ring
        · exact .inr ⟨Ξ, h5, fall.trans h6⟩
      · rw [e1]
        by_cases hz : (tgt r α c (v + 1) m).2 = (plc r α c v m).2
        · exact .inl hz
        right
        obtain ⟨p1, p2⟩ := P v hv (by omega)
        have tm := SevenLastMono.team_in D p1 p2
        have hin : ∀ β p, Leads (plc r α c v) β p → offs β (plc r α c v p).1 ≤ 0 := fun β p hp => by
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [p1, p2]
        refine nearBoth_service tm (D.cells v) D.even hn (D.lead v) (O.no_wait (by omega)) (SevenLooseOver.no_home hin D.even D.n5) (D.inner v hm).foll (by rw [D.column v hm]; exact om) hT hz (fun h => ?_)
          (D.inner v hf).foll (by rw [D.column v hf]; exact of) (by rw [D.column v hf, D.column v hm]; exact near)
        exact h4 v hv (by omega) (.inl ⟨m, ⟨D.inner v hm, hl, fun h' => hz (by rw [h'])⟩, h⟩)
  exact key t h1 le_rfl

/-- A follower of the half of `b` is nearer to `b` and farther from `b'` than one of the half of `b'`. -/
theorem nearBoth_halves (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hg : Fo r α c g) (of : Own b (plc r α c 0 f).1) (og : Own b' (plc r α c 0 g).1) :
    |(plc r α c 0 f).1 - b| < |(plc r α c 0 g).1 - b| ∧ |(plc r α c 0 g).1 - b'| < |(plc r α c 0 f).1 - b'| := by
  have ne : f ≠ g := by
    rintro rfl
    have on : OnCol w.1.n (plc r α c 0 f).1 := ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells 0) hf⟩
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 on of og)
  have a1 := apart D hf hg ne (.inl rfl)
  have a2 := apart D hg hf ne.symm (.inr rfl)
  obtain ⟨f1, f2⟩ := between D hf
  obtain ⟨g1, g2⟩ := between D hg
  have hh := SevenRowGroups.half_pos D.n5
  unfold Own at of og
  refine ⟨lt_of_le_of_ne ?_ a1, lt_of_le_of_ne ?_ a2⟩ <;> rcases ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at of <;> rw [h2] at og <;> first | rw [h1] | rw [h2]
  · have : 0 ≤ (plc r α c 0 f).1 := by nlinarith
    have : (plc r α c 0 g).1 ≤ 0 := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have : (plc r α c 0 f).1 ≤ 0 := by nlinarith
    have : 0 ≤ (plc r α c 0 g).1 := by nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have : 0 ≤ (plc r α c 0 f).1 := by nlinarith
    have : (plc r α c 0 g).1 ≤ 0 := by nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have : (plc r α c 0 f).1 ≤ 0 := by nlinarith
    have : 0 ≤ (plc r α c 0 g).1 := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-! ## 8. The end of the swap -/

/-- **The swap with the colour of `l'` read by `g'`**: case (c) does not occur. -/
theorem NearBothSwap.false_own (W : NearBothSwap r α c l l' g g' t σ u x X₁ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (Q : NearBothCrew r α c b b' l l' g g' k₁ k₂) (D : Duo r α c e b b' l l') (two : w.1.col l ≠ w.1.col l')
    (high : (plc r α c t g').2 + 1 / 4 < (plc r α c t l').2) (cg : w.1.col g = w.1.col l') (cg' : w.1.col g' = w.1.col l) : False := by
  obtain ⟨hg, hg'⟩ := P.foll
  have tu := W.tu
  have ux := W.ux
  have xσ := W.xσ
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨P.own.2, rfl, rfl⟩
  have lt := W.lt
  rw [cg, cg'] at lt
  have C := W.call
  rw [cg] at C
  have o1 := room_own D C.took.views hg' S'
  rw [W.keep x (by omega) le_rfl] at o1
  have o2 := not_lt.1 fun h => two (o1.2.2 h).symm
  have o3 := o1.1.1
  rcases nearBoth_settled_own P D two hg' P.own.2 (by omega) xσ C lt with ⟨h, -⟩ | ⟨h, hset⟩
  · linarith
  -- `l'` is `1` or more above the row
  have far : row X₂ (rk (palette w.1.col) (w.1.col l')) + 1 ≤ (plc r α c t l').2 := by
    rcases hset with h' | ⟨k, h'⟩
    · rw [h']
      have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast rk_pos (mem_palette w.1.col l')
      unfold row; linarith
    · rw [h'] at h ⊢
      have hk : k < rk (palette w.1.col) (w.1.col l') := by
        by_contra hk
        rcases (not_lt.1 hk).eq_or_lt with hk | hk
        · exact h (by rw [hk])
        · have : (rk (palette w.1.col) (w.1.col l') : ℝ) + 1 ≤ k := by exact_mod_cast hk
          rw [h'] at high
          unfold row at *; linarith
      have : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast hk
      unfold row; linarith
  obtain ⟨y, y1, y2, rise⟩ := P.risen
  have rise := rise g' hg'
  rcases Nat.lt_or_ge x y with xy | xy
  · obtain ⟨z, a, Z, z1, z2, L⟩ := nearBoth_last_ex P D (.inr rfl) (by omega) xy y2 C.new
    obtain rfl := W.hue z a Z z1 (by omega) L.call
    have le : Z ≤ X₂ := by
      rcases z1.eq_or_lt with rfl | z1
      · have V := Q.on D C.took.views (.inr (.inl rfl)) (.inl rfl) Q.off.1.2
        have V' := Q.on D L.call.took.views (.inr (.inl rfl)) (.inl rfl) Q.off.1.2
        unfold rowOf row at V V'; linarith
      · exact nearBoth_mono P Q D two (.inr rfl) (by omega) C z z1 (by omega) g' _ Z (.inr rfl) L.call
    have h1 := L.since.room D hg' S' z2.le le_rfl
    rw [cg] at h1
    have h2 := not_lt.1 fun h => two (h1.2.2 h).symm
    unfold row at *; linarith
  · rw [W.keep y y1 xy] at rise
    linarith

/-- **The swap with the colour of `l` read by `g'`**: case (c) does not occur. -/
theorem NearBothSwap.false_other (W : NearBothSwap r α c l l' g g' t σ u x X₁ X₂) (P : NearBothPair r α c b b' l l' g g' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n6 : 6 ≤ w.1.n) (two : w.1.col l ≠ w.1.col l')
    (high : (plc r α c t g').2 + 1 / 4 < (plc r α c t l').2) (cg : w.1.col g = w.1.col l) (cg' : w.1.col g' = w.1.col l') (hm : Fo r α c m) (om : Own b (plc r α c 0 m).1) (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1)
    (old : (tgt r α c t m).2 = (plc r α c t m).2 ∨ ∃ Ξ, row Ξ (palette w.1.col).card ≤ (tgt r α c t m).2 ∧ (plc r α c t f).2 ≤ rowOf w.1.col Ξ f) : False := by
  have D := O.duo
  obtain ⟨hg, hg'⟩ := P.foll
  have tu := W.tu
  have ux := W.ux
  have xσ := W.xσ
  have S : Sided r α c b b' l l' g (w.1.col l') (w.1.col l) := .inl ⟨P.own.1, rfl, rfl⟩
  have S' : Sided r α c b b' l l' g' (w.1.col l') (w.1.col l) := .inl ⟨P.own.2, rfl, rfl⟩
  have max := (W.max P D two).2
  obtain ⟨ρ, eρ⟩ : ∃ ρ, ρ = row X₁ (rk (palette w.1.col) (w.1.col l')) := ⟨_, rfl⟩
  -- both are beside the last row
  have at_g : ∀ y, u ≤ y → y ≤ σ → ρ - 1 / 4 ≤ (plc r α c y g).2 ∧ (plc r α c y g).2 ≤ ρ := fun y y1 y2 => by
    have h := W.last.since.room D hg S y1 y2
    rw [cg', ← eρ] at h
    exact ⟨by linarith [h.1.1], by linarith [not_lt.1 fun h' => two (h.2.2 h').symm]⟩
  have at_g' : ρ - 1 / 4 ≤ (plc r α c t g').2 ∧ (plc r α c t g').2 ≤ ρ := by
    have h := room_other D W.last.call.took.views hg' P.ne.symm S'
    rw [cg', ← eρ, W.keep u tu ux.le] at h
    exact ⟨by linarith [h.1.1], by linarith [not_lt.1 fun h' => two (h.2.2 h').symm]⟩
  -- `l'` is at most `3/4` above the last row
  have top : (plc r α c t l').2 ≤ ρ + 3 / 4 := by
    obtain ⟨y, y1, y2, rise⟩ := P.risen
    rcases Nat.lt_or_ge y u with yu | yu
    · have := rise g' hg'
      rw [W.keep y y1 (by omega)] at this
      linarith
    · linarith [rise g hg, (at_g y yu y2).2]
  -- so `g` goes to the last row, from below, and does not arrive
  have Hρ : H < ρ := by
    obtain ⟨β, s', β0, β1, hz, hs⟩ := W.last.call.why
    have lead := nearBoth_lead P.case D tu (by omega) W.last.call.took
    rw [cg', ← eρ] at hz hs
    have hs0 : s' = 0 := by
      rcases hs with ⟨-, ⟨β', p, hp, hc, -, hne, -⟩, hset⟩ | ⟨⟨⟨-, β', p, hp, hc, ho, -⟩, -⟩, -⟩ | ⟨h, -⟩
      · exfalso
        have h := hset b' l' (D.lead' u)
        rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact two hc
        rw [lead] at h hne
        rcases h with h | ⟨k, k1, k2, h⟩
        · have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col p) := by exact_mod_cast rk_pos (mem_palette w.1.col p)
          rw [eρ] at top; unfold row at top; linarith
        · rw [cg'] at max
          rcases k2.eq_or_lt with k2 | k2
          · exact hne (by rw [h, eρ, max, k2])
          · rw [← max] at k2
            have : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col p) := by exact_mod_cast k2
            rw [eρ] at top; unfold row at *; linarith
      · exfalso
        rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact two hc
        · exact ho (by rw [D.column u hg]; exact P.own.1)
      · exact h
    subst hs0
    have h1 := (at_g u le_rfl (by omega)).2
    have h2 : (plc r α c u g).2 ≤ (tgt r α c (u + 1) g).2 := by rw [hz]; nlinarith
    have h2 := lt_of_le_of_ne h2 W.last.call.took.new.symm
    have h3 : (tgt r α c (u + 1) g).2 ≤ ρ := by rw [hz]; nlinarith
    obtain ⟨ε, hε, w1, w2⟩ := W.last.way
    have h4 := w2 σ (by omega) le_rfl
    have h5 := w1 u σ le_rfl (by omega) le_rfl
    have h6 := P.case.back.1 g (D.inner σ hg)
    have h7 := P.case.none g hg
    rw [h6] at h4 h5
    rcases hε with rfl | rfl
    · have := lt_of_le_of_ne (show H ≤ (tgt r α c σ g).2 by linarith) h7.symm
      linarith
    · linarith
  have cards : ρ = row X₁ (palette w.1.col).card := by rw [eρ, ← cg', max]
  -- the colour of `l` does not occur in the half of `l`, and no one of this half is called
  have clb : ∀ {f}, Fo r α c f → Own b (plc r α c 0 f).1 → w.1.col f ≠ w.1.col l := fun {f} hf of h => by
    obtain ⟨β, p, hp, hc, hcl⟩ := W.call.took.leader
    obtain ⟨rfl, rfl⟩ : β = b ∧ p = l := (D.third hp).resolve_right fun h => two (by rw [← h.2, hc, cg])
    have h1 := nearBoth_halves D hf hg' of P.own.2
    have h2 := hcl f (by rintro rfl; exact lt_irrefl _ h1.1) (D.inner x hf).foll (h.trans cg.symm)
    rw [D.column x hf, D.column x hg'] at h2
    linarith [h1.1]
  have still : ∀ {f}, Fo r α c f → Own b (plc r α c 0 f).1 → ∀ y, t ≤ y → y < σ → ¬ NearBothNew r α c f y := by
    intro f hf of
    have fg : f ≠ g := by rintro rfl; exact lt_irrefl _ (nearBoth_halves D hf hg of P.own.1).1
    have fg' : f ≠ g' := by rintro rfl; exact lt_irrefl _ (nearBoth_halves D hf hg' of P.own.2).1
    -- no service
    have took : ∀ y, t ≤ y → y < σ → NearBothNew r α c f y → ∃ a X, Took r α c f y a X := fun y y1 y2 h => by
      by_contra no
      have K := SevenLastHomeOutOldNear.oldNear_call O P.case hT n6 y1 y2 hf of h.1 h.2 no
      have one : ∀ i : Fin w.1.n, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
      rcases Nat.lt_or_ge y u with yu | yu
      · have h1 := K.others g' hg' fg'.symm
        have h2 := one g'
        rw [W.keep y y1 (by omega)] at h1
        unfold rowOf row at h1
        rcases h1 with h1 | h1 <;> linarith [at_g'.1, at_g'.2]
      · have h1 := K.others g hg fg.symm
        have h2 := one g
        have h3 := at_g y yu y2.le
        unfold rowOf row at h1
        rcases h1 with h1 | h1 <;> linarith [h3.1, h3.2, at_g'.1]
    intro y y1 y2 h
    rcases Nat.lt_trichotomy y u with yu | rfl | yu
    · obtain ⟨z, z1, z2, z3, z4⟩ := nearBoth_greatest ⟨y, y1, yu, h⟩
      obtain ⟨a, X, K⟩ := took z z1 (by omega) z3
      obtain ⟨a, X, K⟩ := nearBoth_call D hf K
      have L := nearBoth_last_of D K z2 z4
      obtain ⟨p, q, Sf⟩ := sided_ex D f
      have h1 := L.since.room D hf Sf z2.le le_rfl
      have h2 := room_other D W.last.call.took.views hf fg Sf
      have h3 := room_other D K.took.views hg' fg'.symm S'
      have h4 := room_other D W.last.call.took.views hg' P.ne.symm S'
      rw [W.keep z z1 (by omega)] at h3
      rw [W.keep u tu ux.le] at h4
      obtain rfl := same_hue K.took.views.mem (mem_palette w.1.col f) (S'.pair Sf) h3 h4 h1 h2
      rcases K.took.close D hf with ⟨e1, -⟩ | ⟨e1, cl⟩
      · exact clb hf of e1.symm
      · have h5 := cl g' fg'.symm hg' (cg'.trans e1)
        linarith [(nearBoth_halves D hf hg' of P.own.2).2]
    · exact fg (SevenNoSink.looks_same h.1 W.last.call.took.look)
    · obtain ⟨a, X, K⟩ := took y y1 y2 h
      exact W.quiet P D two fg fg' yu y2 K
  -- `m` goes to its old target, which is under `H`
  have low : (tgt r α c t m).2 < H := by
    obtain ⟨ε, hε, w1, w2⟩ := nearBoth_way D (i := m) (still hm om)
    have h1 := w1 t σ le_rfl P.case.le le_rfl
    have h2 := w2 σ P.case.le le_rfl
    have h3 := P.case.none m hm
    have h4 := P.sink m hm
    rw [P.case.back.1 m (D.inner σ hm)] at h1 h2
    rcases hε with rfl | rfl
    · exact absurd (show (tgt r α c σ m).2 = H by linarith) h3
    · have := lt_of_le_of_ne (show (tgt r α c σ m).2 ≤ H by linarith) h3
      linarith
  rcases old with h | ⟨Ξ, h1, h2⟩
  · obtain ⟨ε, hε, w1, w2⟩ := nearBoth_way D (i := m) (still hm om)
    have h1 := w1 t σ le_rfl P.case.le le_rfl
    have h2 := w2 σ P.case.le le_rfl
    rw [P.case.back.1 m (D.inner σ hm)] at h1 h2
    rcases hε with rfl | rfl <;> linarith
  -- `f` did not rise, so the height at `u` is at most `Ξ`
  have h3 : (plc r α c u f).2 ≤ (plc r α c t f).2 := by
    obtain ⟨ε, hε, w1, w2⟩ := nearBoth_way D (i := f) (still hf of)
    have h3 := w1 t u le_rfl tu (by omega)
    have h4 := w2 u tu (by omega)
    have h5 := P.sink f hf
    rcases hε with rfl | rfl <;> linarith
  have fg : f ≠ g := by rintro rfl; exact lt_irrefl _ (nearBoth_halves D hf hg of P.own.1).1
  have h4 := room_other D W.last.call.took.views hf fg (.inr ⟨of, rfl, rfl⟩)
  have h5 := not_lt.1 fun h => clb hf of (h4.2.1 h)
  rw [cards] at Hρ
  unfold rowOf at h2
  unfold row at *
  linarith

/-! ## 9. Case (c) -/

/-- **Two followers of the half of `l'` that rest at `t` exclude case (c)**: for every even `n ≥ 8` and any colours. -/
theorem nearBoth_no_case (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t)
    (hg : g ∈ halfOf (plc r α c t) b') (hg' : g' ∈ halfOf (plc r α c t) b') (ne : g ≠ g') (rest : tgt r α c t g = plc r α c t g) (rest' : tgt r α c t g' = plc r α c t g') : False := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have fo : ∀ {β g}, g ∈ halfOf (plc r α c t) β → Fo r α c g ∧ Own β (plc r α c 0 g).1 := fun {β g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  have only : ∀ {g}, Fo r α c g → Own b' (plc r α c 0 g).1 → Only r α c g t σ := fun hg og v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hg (.inl og) hl
  have P : NearBothPair r α c b b' l l' g g' H t σ := by
    refine ⟨C, ?_, ?_, ?_, ?_, ⟨(fo hg).1, (fo hg').1⟩, ⟨(fo hg).2, (fo hg').2⟩, ne, ⟨by rw [rest], by rw [rest']⟩, only (fo hg).1 (fo hg).2, only (fo hg').1 (fo hg').2⟩
    · obtain ⟨k, hk, dk⟩ := L.deep
      exact ⟨k, D.inner 0 hk, dk⟩
    · exact fun f hf => (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 f (D.inner t hf)
    · exact fun f hf v h1 h2 hl => drop_or_took O (by omega) (C.place D h1 h2.le) hf hl
    · obtain ⟨x, h1, h2, h3, -⟩ := SevenLastHomeOutNone.risen O hT C.le home C.home C.out L.level C.back (fo hg).1 (fo hg).2 rest
      exact ⟨x, h1, h2, h3⟩
  by_cases two : w.1.col l = w.1.col l'
  · exact nearBoth_one P D two
  obtain ⟨k₁, k₂, Q⟩ := nearBoth_crew_ex D n8 g g'
  -- two followers of the half of `l`
  obtain ⟨f, m, hf, hm, near⟩ : ∃ f m, f ∈ halfOf (plc r α c t) b ∧ m ∈ halfOf (plc r α c t) b ∧ |(plc r α c 0 f).1 - b| < |(plc r α c 0 m).1 - b| := by
    obtain ⟨f, m, hf, hm, fm⟩ := Finset.one_lt_card_iff.1 (show 1 < (halfOf (plc r α c t) b).card by
      have := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
      omega)
    rcases lt_or_gt_of_ne (apart D (fo hf).1 (fo hm).1 fm (.inl rfl)) with h | h
    exacts [⟨f, m, hf, hm, h⟩, ⟨m, f, hm, hf, h⟩]
  have old := nearBoth_old O (by omega) hB hN K st first hE (fo hm).1 (fo hm).2 (fo hf).1 (fo hf).2 near
  have key : ∀ {g g' u x a₁ X₁ a₂ X₂}, NearBothPair r α c b b' l l' g g' H t σ → NearBothCrew r α c b b' l l' g g' k₁ k₂ → NearBothFirst r α c g g' t σ u x a₁ X₁ a₂ X₂ → False := by
    intro g g' u x a₁ X₁ a₂ X₂ P Q F
    by_cases h₁ : a₁ = w.1.col g
    · exact nearBoth_no_true P Q D two F h₁
    have W := nearBoth_swap P Q D two F h₁
    have high := W.high P D two home R
    rcases W.leads with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact W.false_own P Q D two high h1 h2
    · exact W.false_other P O hT (by omega) two high h1 h2 (fo hm).1 (fo hm).2 (fo hf).1 (fo hf).2 old
  rcases nearBoth_first P D with ⟨u, x, a₁, X₁, a₂, X₂, F⟩ | ⟨u, x, a₁, X₁, a₂, X₂, F⟩
  · exact key P Q F
  · exact key P.symm ⟨Q.foll, Q.ne, ⟨Q.off.1.symm, Q.off.2.symm⟩, fun k hk β p hp hc => by
      obtain ⟨c₀, h1, ⟨h2, h3, h4⟩, h5⟩ := Q.hid k hk β p hp hc
      exact ⟨c₀, h1, ⟨h3, h2, h4⟩, h5⟩⟩ F

/-- **Case (c) does not occur at the first last step**: every even `n ≥ 8`, any colours. -/
theorem nearBoth_never (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) : False := by
  have D := O.duo
  rcases C.near O hT n8 hB hN K st first hE home R L.low with ⟨ν, a, X, n1, n2, n3, n4⟩ | ⟨-, ν, ⟨hν, -⟩, -, rest⟩
  · exact SevenLastHomeOutCrowd.outCrowd_no_low C O hT n8 hB hN K st first hE home L.level n1 n2 n3 n4
  · have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
    obtain ⟨g, g', hg, hg', gg⟩ := Finset.one_lt_card_iff.1 (show 1 < ((halfOf (plc r α c t) b').erase ν).card by
      have := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
      rw [Finset.card_erase_of_mem hν]; omega)
    obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hg
    obtain ⟨g3, g4⟩ := Finset.mem_erase.1 hg'
    exact nearBoth_no_case C O hT n8 hB hN K st first hE home R L g2 g4 gg (rest g g2 g1) (rest g' g4 g3)

/-! ## 10. The residual without case (c) -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (noneEpochs)
open SevenLastHomeOutOldNear (OutNear HomeNear over_or_outNear over_or_homeNear)

/-- **What is left of `OutNear`**: as `OutNear`, but in the case of `FollLeft` some follower has its target on `H` at the homecoming at `σ`. -/
structure NearBothOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ∃ f, Fo r α c f ∧ (tgt r α c σ f).2 = H) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`NearBothOut` is contained in `OutNear`.** -/
theorem NearBothOut.outNear (h : NearBothOut r α c b b' l l' X t T) : OutNear r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, f, hf, h5⟩ => ⟨F, fun none => absurd h5 (none f hf)⟩) id⟩, h4⟩) id⟩

/-- `OutNear` in an open run is `NearBothOut`. -/
theorem nearBoth_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutNear r α c b b' l l' X t T) : NearBothOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, _⟩ => ⟨F, ?_⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  by_contra none
  exact nearBoth_never ⟨by omega, home', L.out, calm, F.old.1.home, fun f hf h => none ⟨f, hf, h⟩⟩ O h3 n8 hB hN K st first hE home R L

/-- **`OutLeft` at the first last step: over in time or `NearBothOut`**, any even `n ≥ 8`, any colours. -/
theorem nearBoth_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearBothOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outNear D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (nearBoth_out_of O n8 hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearBothOut`, or `InLess` as it is. -/
def NearBothHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearBothOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearBothHome` is contained in `HomeNear`.** -/
theorem NearBothHome.homeNear (h : NearBothHome r α c b b' l l' t T) : HomeNear r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearBothOut.outNear id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearBothHome` for one of the leaders. -/
theorem nearBoth_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearBothHome r α c b b' l l' t T ∨ NearBothHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  rcases over_or_homeNear D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (nearBoth_out_of O n8 hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (nearBoth_out_of O.symm n8 hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE' home' home R) id⟩)

end time

end SevenLastHomeOutNearBoth
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
