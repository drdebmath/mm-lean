module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMisread

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: case (c) of `OldFoll` with `LowReads`, ten robots or more

Hub task 7895, after 7881 (`SevenLastHomeOutMisread.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for `n ≥ 10` case (c) with `LowReads` leaves one condition on the state at the first last step, `Corner`, and this needs three colours;
so for two colours and `n ≥ 10` case (c) does not occur.  `n = 8` is as before.

The first last step is at `t`: both leaders are exactly on their base columns, and `l'` has its target outside, on its height `h'`.  At `σ` there is a homecoming, and `l'` looked at none between `t` and `σ`.  **Case (c)** (`CaseC`): at `σ` no follower has
its target on the height of this homecoming.  **`LowReads`**: the follower `ν` of the half of `l'` that is nearest to `b'` takes at `t` a colour that it does not have, and is at most `1/3` above its row under the height `h'`.

## Results

1. **`Crew.mono`**, ten robots or more: from `t` on the heights that `ν` and the *plain* followers read at their last signals never increase.  Plain are all followers but `ν` and two more, `c₁` and `c₂`: the closest one to `b` of the colour of `l`, and the
   closest one to `b'` of the colour of `l'`, if `ν` is left out.
2. **`corner_of_low`**: for `n ≥ 10` `LowReads` before such a homecoming gives **`Corner`** at `t`: `ν` reads the colour of `l'`; the rank of `l` is less than the one of `l'`; no other follower has the colour of `l`; `h' + rk l ≤ X + 1/2` for the height `X`
   that `ν` reads; and all other followers but at most two are exactly on their rows under `X` and have ranks less than the one of `l`.  This does not use where the followers have their targets at `σ`.  **`corner_of_case`**: so in case (c).
3. **`no_case_two`**: for `n ≥ 10` and two colours case (c) does not occur.  (`Corner.three`: `Corner` needs three colours.)  `Corner` also excludes two leaders of one colour.
4. **The residual** (`over_or_outLow`, and `over_or_homeLow` for case B with both leaders home): over in time, or `OutLow`: as `OutMisread`, but with `Corner` at `t` in case (c) for `n ≥ 10` (`LowLeft`).  `OutLow` is contained in `OutMisread`.

## Why

* **`ν` has to rise.**  It looks at `t`, so it rests there, and `SevenLastHomeOutNone.risen` holds with `ν` for the resting follower: at some time up to `σ` no follower is more than `3/4` below `h'`.  By `LowReads` `ν` is at `h' - 7/6` or lower at `t`.
* **Plain followers** are exactly on their rows in every reading of `ν` or of another plain one, because only the closest followers may be off (`Crew.on`), and they are called only by foreign readings (`Crew.foreign`).
* **The heights that are read** (`Crew.mono`).  Let `m < j` be two readings, one after the other, the later one higher.  Two plain followers `g`, `g'` read at neither of them, and both are higher at `j` than at `m`.  Nobody of them is called in between, so both are on
  their way up at `m`, from calls at `k < k' < m`.  `g` did not sink from `k'` to `m`, and it is on its row at both times; so the readings at `k'` and `m` are one height.  But `g'` was called at `k'` by a foreign reading, so it is not on its row at `m`.
* **The call of `ν` to `h' - 3/4`** (`Crew.lift`), at `v`, reads a height that is not above the one at `t`.  To the row from below: the numbers do not fit, with either colour at `t`.  To `1/4` below the row: `ν` would be at `h' - 3/4` before.  To `1/4` above
  the row: this needs `l'` on its level or on a row, so the row is exactly at `h' - 1`; it is the row of the colour of `l`, and `ν`, the farthest follower from `b`, is the closest one of this colour, so the only one.
* **The ranks** (`Crew.one_deep`).  A plain follower of a rank above the one of `l` is at `h' - 2` or lower at `v`, and has to come to `h' - 3/4`.  Its last call to there reads the same height as `ν` at `v`.  For two such followers all readings between these two
  calls are of one height `X`, and no call under `X` lifts the second one from its row to `h' - 5/4`, where its last call starts.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`, *Ten* is `n10 : 10 ≤ n`.  *Rooted* is `K : RestRooted` at `s`,
`st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Level* is `level` (the target of `l'` is on its height at `t`).  *Case* is `C : CaseC`
with `hT : σ ≤ T`; it contains that `l'` is home at `t`.  *Crew* is `W : Crew` from `t` to `σ` and Duo; `Crew` contains that beside any two robots there are two plain followers, which is proved for `n ≥ 10` only (`many_of`).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLow`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeLow` for one of the two leaders; `noneEpochs` |
| **`over_or_outLow`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutLow`; `noneEpochs` |
| `outLow_of` | Open, Low, Rooted, `hE`, Home, Read, `h : OutMisread` | PROVED: `OutLow`; `outEpochs N` |
| `OutLow.outMisread` | `h : OutLow` | PROVED: `OutMisread` |
| **`no_case_two`** | Case, Open, Ten, `two` (at most two colours), Low, Rooted, `hE`, `home`, Read, `low` (`l'` is at `X - 3/4` or lower), Level | PROVED: contradiction; `outEpochs N` |
| **`corner_of_case`** | Case, Open, Ten, Low, Rooted, `hE`, `home`, Read, `low`, Level | PROVED: `Corner` at `t`; `outEpochs N` |
| **`corner_of_low`** | Open, `tσ`, `hT` (`t ≤ σ ≤ T`), Ten, Low, Rooted, `hE`, Home, `out` (the target of `l'` is outside at `t`), Level, `calm` (`l'` looks at no homecoming before `σ`), `back` (a homecoming at `σ`), `h : LowReads` | PROVED: `Corner` at `t`; `outEpochs N` |
| `Corner.three` | `h : Corner`, Duo, Ten | PROVED: three colours or more, one state |
| `Crew.corner` | Crew, `near : NearOne`, `own` (`ν` is in the half of `l'`), `low` (`ν` is low), `ne₀`, `C₀` (`ν` reads a foreign colour at `t`), `stay` (`l'` keeps its height while it is home), `tx`, `xσ`, `up` (at `x` no follower is more than `3/4` below `h'`) | PROVED, over time |
| **`Crew.lift`** | Crew, `near`, `own`, `low`, `C₀` (a call of `ν` at `t`), `tv`, `vσ`, `C` (a call of `ν` at `v`), `hl'` (`l'` is at `h'` at `v`), `lo`, `hi` (the call goes from below `h' - 3/4` to `h' - 3/4` or higher) | PROVED |
| **`Crew.one_deep`** | Crew, `tv`, `vx`, `xσ`, `C` (a call of `ν` at `v`), `eX` (its height), `order` (the ranks of the leaders), `up` (at `x`), `hg`, `hg'`, `ne` (two plain followers), `dg`, `dg'` (their ranks are above the one of `l`) | PROVED: contradiction |
| **`Crew.mono`** | Crew, `j < σ`, `t ≤ i ≤ j`, two readers that are `ν` or plain, `Took` at `i` and at `j` | PROVED, over time |
| `Crew.cross`; `Crew.risen` | Crew, `hg`, `ti`, `ij`, `jσ` (the times); `lo`, `hi` (below `ρ` at `i`, not at `j`); for the second one `no` (no last signal from `i` on before `j`), `up` (higher at `j`) | PROVED, over time |
| `Crew.pending` | Crew, `hg` (a follower) | PROVED, over time |
| `drop_or_took` | Open, `h0` (`l'` is not inside), `hi`, `hl` (a follower looks) | PROVED, one look |
| `Crew.on`; `Crew.foreign` | Crew, `hg` (a plain follower); `V : Views` of `i`, `hi` (`i` is `ν` or plain), `gi` (another one); for the second one `C : Took` of `g` | PROVED, one look |
| `many_of` | Duo, Ten | PROVED |
| `cap_ex` | Duo, `hβ` (a base) | PROVED |
| `near_most` | Duo, `hν : NearOne`, `hi`, `own`, `hf`, `ne` (another follower) | PROVED |
| `took_near`; `took_hue` | `C : Took`, Duo; for the first one `hi` (a follower) | PROVED, one look |
| `look_why_all` | `h : Team`, `ho` (`n` even), `hi`, `hT` (a look of a follower), `home` (all leaders on their base columns) | PROVED, one look |
| `Cap`, `Plain`, `Crew`, `Corner`, `LowLeft`, `OutLow`, `HomeLow` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `look_why_all` has the proof of `SevenLastHomeOutNone.look_why_set` and says one thing more; `drop_or_took` follows `SevenLastHomeOutMisread.kept_or_took`.  Those accepted files are not changed.

**Not covered here.**

* **Case (c) with `LowReads` and `Corner`**, `n ≥ 10`, three colours or more: it is neither excluded nor is a run with it given; whether a run reaches `Corner` at a first last step is not known.
* **Case (c) with `LowReads` for `n = 8`**: nothing new.  `Crew.mono` needs two plain followers beside any two robots, and with eight robots there may be three plain ones only.
* **Case (c) with `OldNear`**, `n = 8` only: neither excluded nor is a run with it given.
* **The height of the leader that is back** (item 3 of the task): from the `Back` of case (c) on nothing is proved, as in `SevenLastHomeOutFoll.lean`; the height need not be `H`, nothing is said about the other leader but that it is not outside, and nothing is shown to be over in time.
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `OutLow` is contained in `OutMisread`; that it is strictly smaller is not proved.  Whether `OutLow` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeLow` is stated for one only.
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

namespace SevenLastHomeOutLowReads

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (apart ends_of between)
open SevenLastHomeOutNone (Close Calm still_or_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (Took took_of views_one Sided sided_ex room_own CaseC NearOne LowReads)

/-! ## 1. One look of a follower -/

section views

open SevenLooseHalt (inner_of)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower, with its reason**: `SevenLastHomeOutNone.look_why_set`, with the same proof, and one thing more: a call `1/4` above the row says that the leader of the own half is not off this row, if it has the colour that is read and the follower is the closest one. -/
theorem look_why_all (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β p, Leads x β p → (x p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row X k) ∨
        (((s = 1 / 4 ∧ ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β p, Leads x β p → (x p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row X k) ∧
          ∀ β p, Leads x β p → col p = a → Own β (x i).1 → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)) ∨
        (s = 0 ∧ ((∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row X (rk (palette col) (col q))) ∨
          ∀ β p, Leads x β p → col p = a → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)))) := by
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
  have settled : Three.Settled n (palette col) W X a → ∀ {β p}, Leads x β p → (x p).2 = X + (x i).2 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row (X + (x i).2) k := by
    intro hSt β p hp
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    rcases (hSt.1 β hp.1 _ (mem hpi) (h.lead_near hp)).2 with h | ⟨k, k1, k2, h⟩
    · have h : (x p).2 - (x i).2 = X := h
      exact .inl (by linarith)
    · have h : (x p).2 - (x i).2 = row X k := h
      exact .inr ⟨k, k1, k2, by unfold row at h ⊢; linarith⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, nL⟩, ⟨hSt, ⟨⟨β'', hN', hO⟩, ht⟩ | ⟨nO, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨nN, ht⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β'' hN'
    exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β'', p, h1, h2, hO, h3, h4⟩, fun β q hq => settled hSt hq⟩⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β' hN
    exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨⟨⟨rfl, β', p, h1, h2, fun h => nO ⟨β', hN, h⟩, h4⟩, fun β q hq => settled hSt hq⟩,
      fun β q hq hc hO hk => by_contra fun h => nO ⟨β, back β q hq hc h hk, hO⟩⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inl (low.1 hL)
    · exact .inr fun β p hp hc hk => by_contra fun h => nN ⟨⟨β, back β p hp hc h hk⟩, hL⟩

end views

/-! ## 2. The followers of a half, and those that are never beside their rows -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j k p q f g g' h ν c₁ c₂ : Fin w.1.n}
  {s t u v x σ T N J τ : ℕ} {H B X X' ρ : ℝ} {a a' : Fin w.1.m}

/-- Place and target of a last signal are within `1/4` of the row that is read. -/
theorem took_near (C : Took r α c i v a X) (D : Duo r α c e b b' l l') (hi : Fo r α c i) :
    (row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c v i).2 ∧ (plc r α c v i).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4) ∧
      row X (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c (v + 1) i).2 ∧ (tgt r α c (v + 1) i).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4 := by
  obtain ⟨p, q, S⟩ := sided_ex D i
  obtain ⟨h1, h2⟩ := (room_own D C.views hi S).1
  obtain ⟨h3, h4⟩ := (C.goal D hi S).1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The colour that is read is the one of `l` or the one of `l'`. -/
theorem took_hue (C : Took r α c i v a X) (D : Duo r α c e b b' l l') : a = w.1.col l ∨ a = w.1.col l' := by
  obtain ⟨β, p, hp, hc, -⟩ := C.leader
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [.inl hc.symm, .inr hc.symm]

/-- **The nearest follower of the half of `b'` is nearer to `b'` than every other follower, and farther from `b`.** -/
theorem near_most (D : Duo r α c e b b' l l') (hν : NearOne r α c b' ν t) (hi : Fo r α c ν) (own : Own b' (plc r α c 0 ν).1) (hf : Fo r α c f) (ne : f ≠ ν) :
    |(plc r α c 0 ν).1 - b'| < |(plc r α c 0 f).1 - b'| ∧ |(plc r α c 0 f).1 - b| < |(plc r α c 0 ν).1 - b| := by
  obtain ⟨f1, f2⟩ := between D hf
  obtain ⟨g1, g2⟩ := between D hi
  have hh := SevenRowGroups.half_pos D.n5
  have h1 : |(plc r α c 0 ν).1 - b'| ≤ |(plc r α c 0 f).1 - b'| := by
    by_cases ho : Own b' (plc r α c 0 f).1
    · have hf' : f ∈ halfOf (plc r α c t) b' := mem_half.2 ⟨(D.inner t hf).foll, by rw [D.column t hf]; exact ho⟩
      have := hν.2 f hf' ne
      unfold SevenSeenService.far at this
      rw [D.column t hi, D.column t hf] at this
      exact this.le
    · unfold Own at ho own
      rcases ends_of D with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] at ho own ⊢
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        have : (plc r α c 0 ν).1 ≤ 0 := by nlinarith
        have : 0 < (plc r α c 0 f).1 := by nlinarith
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        have : 0 ≤ (plc r α c 0 ν).1 := by nlinarith
        have : (plc r α c 0 f).1 < 0 := by nlinarith
        linarith
  have h2 := lt_of_le_of_ne h1 (apart D hi hf ne.symm (.inr rfl))
  refine ⟨h2, ?_⟩
  rcases ends_of D with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] at h2 <;> rw [h3]
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- **`c₁` is the follower closest to `β` of the colour of `p`, if `ν` is left out**; `c₁` is `ν` if there is none. -/
def Cap (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p ν c₁ : Fin w.1.n) : Prop :=
  (c₁ = ν ∨ (Fo r α c c₁ ∧ c₁ ≠ ν ∧ w.1.col c₁ = w.1.col p)) ∧
    ∀ f, Fo r α c f → f ≠ ν → f ≠ c₁ → w.1.col f = w.1.col p → c₁ ≠ ν ∧ |(plc r α c 0 c₁).1 - β| < |(plc r α c 0 f).1 - β|

theorem cap_ex (D : Duo r α c e b b' l l') {β : ℝ} (hβ : β = b ∨ β = b') (p ν : Fin w.1.n) : ∃ c₁, Cap r α c β p ν c₁ := by
  by_cases h : ∃ f, Fo r α c f ∧ f ≠ ν ∧ w.1.col f = w.1.col p
  · obtain ⟨f, hf⟩ := h
    obtain ⟨c₁, hc, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fo r α c f ∧ f ≠ ν ∧ w.1.col f = w.1.col p) (fun f => |(plc r α c 0 f).1 - β|)
      ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
    have hc := (Finset.mem_filter.1 hc).2
    exact ⟨c₁, .inr hc, fun f h1 h2 h3 h4 => ⟨hc.2.1, lt_of_le_of_ne (hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h4⟩)) (apart D hc.1 h1 h3.symm hβ)⟩⟩
  · exact ⟨ν, .inl rfl, fun f h1 h2 _ h4 => absurd ⟨f, h1, h2, h4⟩ h⟩

/-- **A plain follower**: not `ν`, and not one of the two followers `c₁`, `c₂` (`Cap`). -/
def Plain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (ν c₁ c₂ g : Fin w.1.n) : Prop := Fo r α c g ∧ g ≠ ν ∧ g ≠ c₁ ∧ g ≠ c₂

/-- **What the argument needs from `t` on before `σ`**: the two followers `c₁`, `c₂`; no follower has its target above it at `t`; every look gives a target that is not higher, or is a last signal; and beside any two robots there are two plain followers. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' ν c₁ c₂ : Fin w.1.n) (t σ : ℕ) : Prop where
  one : Cap r α c b l ν c₁
  two : Cap r α c b' l' ν c₂
  foll : Fo r α c ν
  sink : ∀ g, Fo r α c g → (tgt r α c t g).2 ≤ (plc r α c t g).2
  drop : ∀ g, Fo r α c g → ∀ v, t ≤ v → v < σ → r.Looks v g → (tgt r α c (v + 1) g).2 ≤ (plc r α c v g).2 ∨ ∃ a X, Took r α c g v a X
  many : ∀ i j, ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i ∧ g' ≠ j

/-- **In a view of `ν` or of a plain follower every other plain follower is exactly on its row.** -/
theorem Crew.on (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c v) i a X) (hi : i = ν ∨ Plain r α c ν c₁ c₂ i)
    (hg : Plain r α c ν c₁ c₂ g) (gi : g ≠ i) : (plc r α c v g).2 = rowOf w.1.col X g := by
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
  · exact key W.one hg.2.2.1 fun h => (hi.resolve_left h).2.2.1
  · exact key W.two hg.2.2.2 fun h => (hi.resolve_left h).2.2.2

/-- **A plain follower is called only by a foreign reading.** -/
theorem Crew.foreign (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (hg : Plain r α c ν c₁ c₂ g) (C : Took r α c g v a X) : a ≠ w.1.col g := by
  rintro rfl
  have key : ∀ {β p c₀}, Cap r α c β p ν c₀ → g ≠ c₀ → w.1.col p = w.1.col g → Close r α c (w.1.col g) β g → False := fun {β p c₀} C gc hc hcl => by
    obtain ⟨h4, h5⟩ := C.2 g hg.1 hg.2.1 gc hc.symm
    obtain ⟨h6, -, h7⟩ := C.1.resolve_left h4
    exact absurd (hcl c₀ gc.symm h6 (h7.trans hc)) (not_le.2 h5)
  rcases C.close D hg.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key W.one hg.2.2.1 h1 h2
  · exact key W.two hg.2.2.2 h1 h2

/-! ## 3. How a follower comes higher -/

/-- **One look of a follower while `l'` is not inside**: its target is not higher than its place, or it obeys a last signal.  (`SevenLastHomeOutMisread.kept_or_took` for the followers of both halves.) -/
theorem drop_or_took (O : Opn r α c e b b' l l' T) (ht : v ≤ T) (h0 : 0 ≤ offs b' (plc r α c v l').1) (hi : Fo r α c i) (hl : r.Looks v i) :
    (tgt r α c (v + 1) i).2 ≤ (plc r α c v i).2 ∨ ∃ a X, Took r α c i v a X := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner v hi
  rcases lt_or_ge 0 (offs b (plc r α c v l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead v) z])
  rcases lt_or_ge 0 (offs b' (plc r α c v l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' v) z'])
  by_cases h2 : (tgt r α c (v + 1) i).2 = (plc r α c v i).2
  · exact .inl h2.le
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c v l').1 = b' := SevenReturns.offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c v) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (SevenReturns.offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -, -, -, h3⟩
  · exact .inl (by rw [h])
  · exact .inr (took_of D hi home hl h2)
  · exact .inl h3

/-- **The target of `g` is not above it, or it is the one of a last signal at some `i` from `t` on**, and from `i` on `g` did not sink. -/
theorem Crew.pending (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (hg : Fo r α c g) : ∀ τ, t ≤ τ → τ ≤ σ → (tgt r α c τ g).2 ≤ (plc r α c τ g).2 ∨
    ∃ i a X, t ≤ i ∧ i < τ ∧ Took r α c g i a X ∧ (∀ x, i ≤ x → x ≤ τ → (plc r α c x g).2 ≤ (plc r α c τ g).2) ∧ (plc r α c τ g).2 ≤ (tgt r α c τ g).2 ∧ (tgt r α c τ g).2 = (tgt r α c (i + 1) g).2 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl (W.sink g hg)
  | succ τ hτ ih =>
    intro hx
    rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) g).2 = (plc r α c τ g).2 + β * ((tgt r α c τ g).2 - (plc r α c τ g).2) := by rw [e1]; rfl
      rcases ih (by omega) with h | ⟨i, a, X, h1, h2, h3, h4, h5, h6⟩
      · exact .inl (by rw [e2, p]; exact SevenLastSixBelow.way_ge h le_rfl b0 b1)
      · have up : (plc r α c τ g).2 ≤ (plc r α c (τ + 1) g).2 := by rw [p]; nlinarith
        refine .inr ⟨i, a, X, h1, by omega, h3, fun x x1 x2 => ?_, by rw [e2, p]; exact SevenLastTwoOld.way_le h5 le_rfl b0 b1, by rw [e2]; exact h6⟩
        rcases Nat.lt_or_ge τ x with h | h
        · obtain rfl : x = τ + 1 := by omega
          exact le_rfl
        · exact (h4 x x1 h).trans up
    · rcases W.drop g hg τ hτ (by omega) hl with h | ⟨a, X, C⟩
      · exact .inl (by rw [e1]; exact h)
      · by_cases h : (tgt r α c (τ + 1) g).2 ≤ (plc r α c (τ + 1) g).2
        · exact .inl h
        refine .inr ⟨τ, a, X, hτ, by omega, C, fun x x1 x2 => ?_, (not_le.1 h).le, rfl⟩
        obtain rfl | rfl : x = τ ∨ x = τ + 1 := by omega
        · rw [e1]
        · exact le_rfl

/-- **Without a last signal from `i` on before `j` a follower that is higher at `j` than at `i` was already on its way up at `i`.** -/
theorem Crew.risen (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (hg : Fo r α c g) {i j : ℕ} (ti : t ≤ i) (ij : i ≤ j) (jσ : j ≤ σ)
    (no : ∀ v, i ≤ v → v < j → ∀ a X, ¬ Took r α c g v a X) (up : (plc r α c i g).2 < (plc r α c j g).2) :
    ∃ k a X, t ≤ k ∧ k < i ∧ Took r α c g k a X ∧ (∀ x, k ≤ x → x ≤ i → (plc r α c x g).2 ≤ (plc r α c i g).2) ∧ (plc r α c i g).2 ≤ (tgt r α c (k + 1) g).2 := by
  rcases W.pending D hg i ti (ij.trans jσ) with h | ⟨k, a, X, h1, h2, h3, h4, h5, h6⟩
  · exfalso
    have : ∀ τ, i ≤ τ → τ ≤ j → (plc r α c τ g).2 ≤ (plc r α c i g).2 ∧ (tgt r α c τ g).2 ≤ (plc r α c i g).2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨le_rfl, h⟩
      | succ τ hτ ih =>
        intro hx
        obtain ⟨p1, p2⟩ := ih (by omega)
        rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · exact ⟨by rw [e1]; exact SevenLastTwoOld.way_le p1 p2 b0 b1, by rw [e2]; exact p2⟩
        · refine ⟨by rw [e1]; exact p1, ?_⟩
          rcases W.drop g hg τ (by omega) (by omega) hl with h | ⟨a, X, C⟩
          · exact h.trans p1
          · exact absurd C (no τ hτ (by omega) a X)
    exact absurd up (not_lt.2 (this j ij le_rfl).1)
  · exact ⟨k, a, X, h1, h2, h3, h4, by rw [← h6]; exact h5⟩

/-- **A follower that is below `ρ` at `i` and not below `ρ` at `j`** had a last signal from below `ρ` to `ρ` or higher; if this was before `i`, it was not higher then than at `i`. -/
theorem Crew.cross (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (hg : Fo r α c g) {i j : ℕ} (ti : t ≤ i) (ij : i ≤ j) (jσ : j ≤ σ)
    (lo : (plc r α c i g).2 < ρ) (hi : ρ ≤ (plc r α c j g).2) :
    ∃ k a X, t ≤ k ∧ k < j ∧ Took r α c g k a X ∧ (plc r α c k g).2 < ρ ∧ ρ ≤ (tgt r α c (k + 1) g).2 ∧ (i ≤ k ∨ (plc r α c k g).2 ≤ (plc r α c i g).2) := by
  by_contra no
  have base : (tgt r α c i g).2 < ρ := by
    by_contra h
    push Not at h
    rcases W.pending D hg i ti (ij.trans jσ) with h1 | ⟨k, a, X, h1, h2, h3, h4, h5, h6⟩
    · linarith
    · have := h4 k le_rfl h2.le
      exact no ⟨k, a, X, h1, by omega, h3, by linarith, by rw [← h6]; exact h, .inr this⟩
  have : ∀ τ, i ≤ τ → τ ≤ j → (plc r α c τ g).2 < ρ ∧ (tgt r α c τ g).2 < ρ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨lo, base⟩
    | succ τ hτ ih =>
      intro hx
      obtain ⟨p1, p2⟩ := ih (by omega)
      rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1]; exact SevenLastSixBelow.way_lt p1 p2 b0 b1, by rw [e2]; exact p2⟩
      · refine ⟨by rw [e1]; exact p1, ?_⟩
        rcases W.drop g hg τ (by omega) (by omega) hl with h | ⟨a, X, C⟩
        · exact h.trans_lt p1
        · by_contra h
          exact no ⟨τ, a, X, by omega, by omega, C, p1, not_lt.1 h, .inl hτ⟩
  exact absurd hi (not_le.2 (this j ij le_rfl).1)

/-! ## 4. The heights that are read never increase -/

/-- **From `t` on the heights that `ν` and the plain followers read at their last signals never increase.** -/
theorem Crew.mono (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') : ∀ j, j < σ → ∀ i, t ≤ i → i ≤ j → ∀ p q a a' X X', (p = ν ∨ Plain r α c ν c₁ c₂ p) →
    (q = ν ∨ Plain r α c ν c₁ c₂ q) → Took r α c p i a X → Took r α c q j a' X' → X' ≤ X := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro jσ i ti ij p q a a' X X' hp hq C C'
  rcases ij.eq_or_lt with rfl | ij
  · obtain rfl := SevenNoSink.looks_same C.look C'.look
    obtain ⟨g, -, -, ⟨hg, gp, -⟩, -⟩ := W.many p p
    have h1 := W.on D C.views hp hg gp
    have h2 := W.on D C'.views hp hg gp
    unfold rowOf row at h1 h2; linarith
  -- the last reading before `j`
  obtain ⟨m, hm, last⟩ := Finset.exists_max_image ((Finset.range j).filter fun m => t ≤ m ∧ ∃ p a X, (p = ν ∨ Plain r α c ν c₁ c₂ p) ∧ Took r α c p m a X) id
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 ij, ti, p, a, X, hp, C⟩⟩
  obtain ⟨mj, tm, p₀, a₀, X₀, hp₀, C₀⟩ := Finset.mem_filter.1 hm
  have mj := Finset.mem_range.1 mj
  have im : i ≤ m := last i (Finset.mem_filter.2 ⟨Finset.mem_range.2 ij, ti, p, a, X, hp, C⟩)
  have h0 : X₀ ≤ X := ih m mj (by omega) i ti im p p₀ a a₀ X X₀ hp hp₀ C C₀
  refine le_trans ?_ h0
  by_contra hX
  push Not at hX
  -- a plain follower that reads neither at `m` nor at `j` is on its way up at `m`
  have key : ∀ g, Plain r α c ν c₁ c₂ g → g ≠ p₀ → g ≠ q → ∃ k a X, t ≤ k ∧ k < m ∧ Took r α c g k a X ∧
      (∀ x, k ≤ x → x ≤ m → (plc r α c x g).2 ≤ (plc r α c m g).2) ∧ (plc r α c m g).2 ≤ (tgt r α c (k + 1) g).2 := fun g hg g1 g2 => by
    have h1 := W.on D C₀.views hp₀ hg g1
    have h2 := W.on D C'.views hq hg g2
    refine W.risen D hg.1 tm mj.le jσ.le (fun v v1 v2 a X K => ?_) (by rw [h1, h2]; unfold rowOf row; linarith)
    have h3 : v ≤ m := last v (Finset.mem_filter.2 ⟨Finset.mem_range.2 v2, by omega, g, a, X, .inr hg, K⟩)
    obtain rfl : v = m := by omega
    exact g1 (SevenNoSink.looks_same K.look C₀.look)
  -- two of them, one called after the other
  have two : ∀ g g', Plain r α c ν c₁ c₂ g → Plain r α c ν c₁ c₂ g' → g ≠ g' → g ≠ p₀ → g' ≠ p₀ → ∀ {k k' a X}, k < k' → t ≤ k' → k' < m → Took r α c g' k' a X →
      (∀ x, k ≤ x → x ≤ m → (plc r α c x g).2 ≤ (plc r α c m g).2) → (plc r α c k' g').2 ≤ (plc r α c m g').2 → (plc r α c m g').2 ≤ (tgt r α c (k' + 1) g').2 → False := by
    intro g g' hg hg' ne g1 g1' k k' a X kk tk km K h1 h2 h3
    have e1 := W.on D C₀.views hp₀ hg g1
    have e2 := W.on D C₀.views hp₀ hg' g1'
    have e3 := W.on D K.views (.inr hg') hg ne
    have h4 := h1 k' kk.le km.le
    have h5 := ih m mj (by omega) k' tk km.le g' p₀ a a₀ X X₀ (.inr hg') hp₀ K C₀
    rw [e1, e3] at h4
    rw [e2] at h2 h3
    obtain ⟨⟨n1, -⟩, -, n4⟩ := took_near K D hg'.1
    refine W.foreign D hg' K (rk_close K.views.mem (mem_palette w.1.col g') ?_)
    unfold rowOf row at *
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨g, g', ne, ⟨hg, g1, g2⟩, hg', g1', g2'⟩ := W.many p₀ q
  obtain ⟨k, a, X, k1, k2, K, k3, k4⟩ := key g hg g1 g2
  obtain ⟨k', a', X', k1', k2', K', k3', k4'⟩ := key g' hg' g1' g2'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact two g g' hg hg' ne g1 g1' h k1' k2' K' k3 (k3' k' le_rfl k2'.le) k4'
  · subst h; exact ne (SevenNoSink.looks_same K.look K'.look)
  · exact two g' g hg' hg ne.symm g1' g1 h k1 k2 K k3' (k3 k le_rfl k2.le) k4

/-! ## 5. The call that lifts the nearest follower to `h' - 3/4` -/

/-- The follower is not `l` and not `l'`: ten robots have three plain followers beside any two robots. -/
theorem many_of (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (ν c₁ c₂ i j : Fin w.1.n) :
    ∃ g g', g ≠ g' ∧ (Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j) ∧ Plain r α c ν c₁ c₂ g' ∧ g' ≠ i ∧ g' ≠ j := by
  have h1 : 1 < (Finset.univ \ {l, l', ν, c₁, c₂, i, j} : Finset (Fin w.1.n)).card := by
    have h2 := Finset.le_card_sdiff ({l, l', ν, c₁, c₂, i, j} : Finset (Fin w.1.n)) Finset.univ
    have h3 : ({l, l', ν, c₁, c₂, i, j} : Finset (Fin w.1.n)).card ≤ 7 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨g, hg, g', hg', ne⟩ := Finset.one_lt_card.1 h1
  have key : ∀ {g}, g ∈ (Finset.univ \ {l, l', ν, c₁, c₂, i, j} : Finset (Fin w.1.n)) → Plain r α c ν c₁ c₂ g ∧ g ≠ i ∧ g ≠ j := fun {g} hg => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
    refine ⟨⟨?_, g3, g4, g5⟩, g6, g7⟩
    rcases Settle.inner_or D.n5 (D.cells 0) g with h | ⟨β, h⟩
    · exact h
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h g1, absurd h g2]
  exact ⟨g, g', ne, key hg, key hg'⟩

/-- **What is left of `LowReads` for `n ≥ 10`, a condition on the state at `t`**, for the nearest follower `ν` of the half of `l'` and the height `X` that it reads at `t`.
* `low`, `foreign`, `reads`: `ν` is low, and it reads the colour of `l'`, which it does not have, and gets the target of this reading;
* `order`: the rank of `l` is less than the one of `l'`;
* `sole`: no other follower has the colour of `l`;
* `level`: `l'` is not more than `X + 1/2 - rk l`;
* `ranks`: all other followers but at most two are exactly on their rows under `X`, and have ranks less than the one of `l`. -/
structure Corner (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' ν : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  near : NearOne r α c b' ν t
  low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3
  foreign : w.1.col l' ≠ w.1.col ν
  reads : Took r α c ν t (w.1.col l') X
  order : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col l')
  sole : ∀ f, Fo r α c f → f ≠ ν → w.1.col f ≠ w.1.col l
  level : (plc r α c t l').2 + rk (palette w.1.col) (w.1.col l) ≤ X + 1 / 2
  ranks : ∃ g h, ∀ f, Fo r α c f → f ≠ ν → f ≠ g → f ≠ h → rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) ∧ (plc r α c t f).2 = rowOf w.1.col X f

/-- **The call of `ν` from below `h' - 3/4` to `h' - 3/4` or higher**: `ν` reads the colour of `l` under a height `X` with the row of this colour exactly at `h' - 1`; the ranks of the leaders are in order, no other follower has the colour of `l`, and at `t` `ν` read the colour of `l'`. -/
theorem Crew.lift (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (near : NearOne r α c b' ν t) (own : Own b' (plc r α c 0 ν).1)
    (low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (C₀ : Took r α c ν t a X) (tv : t ≤ v) (vσ : v < σ) (C : Took r α c ν v a' X')
    (hl' : (plc r α c v l').2 = (plc r α c t l').2) (lo : (plc r α c v ν).2 < (plc r α c t l').2 - 3 / 4) (hi : (plc r α c t l').2 - 3 / 4 ≤ (tgt r α c (v + 1) ν).2) :
    a = w.1.col l' ∧ rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col l') ∧ (∀ f, Fo r α c f → f ≠ ν → w.1.col f ≠ w.1.col l) ∧
      X' = (plc r α c t l').2 - 1 / 2 + rk (palette w.1.col) (w.1.col l) ∧ X' ≤ X := by
  have mono := W.mono D v vσ t le_rfl tv ν ν a a' X X' (.inl rfl) (.inl rfl) C₀ C
  obtain ⟨h', eh⟩ : ∃ h', h' = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← eh] at hl' lo hi low ⊢
  have hν := W.foll
  have S : Sided r α c b b' l l' ν (w.1.col l') (w.1.col l) := .inl ⟨own, rfl, rfl⟩
  have m : ∀ i, w.1.col i ∈ palette w.1.col := mem_palette w.1.col
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (m ν)
  -- the reading at `v`, with its reason
  have tm : Team (plc r α c v) w.1.col e := by
    refine SevenLastMono.team_in D ?_ ?_
    · rw [C.home b l (D.lead v), offs_base D.b0]
    · rw [C.home b' l' (D.lead' v), offs_base D.b0']
  obtain ⟨a₂, X₂, V, β, s, b0, b1, hz, hs⟩ := (look_why_all tm D.even (D.inner v hν).foll (D.look C.look).2.2 C.home).resolve_left fun h => C.new (by rw [h])
  obtain ⟨g, -, -, ⟨hg, gν, -⟩, -⟩ := W.many ν ν
  obtain rfl := views_one D hν hg.1 gν V C.views
  obtain rfl : X₂ = X' := by
    have h1 := W.on D V (.inl rfl) hg gν
    have h2 := W.on D C.views (.inl rfl) hg gν
    unfold rowOf row at h1 h2; linarith
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := room_own D V hν S
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := room_own D C₀.views hν S
  obtain ⟨R, eR⟩ : ∃ R, R = row X₂ (rk (palette w.1.col) a₂) := ⟨_, rfl⟩
  rw [← eR] at o1 o2 o3 o4 hz hs
  have big : h' - 3 / 4 ≤ R + s := by
    by_contra h
    have := SevenLastSixBelow.way_lt lo (not_le.1 h) b0 b1
    rw [← hz] at this
    linarith
  -- the numbers of the reading at `t`
  have T₁ : a = w.1.col l' → X ≤ h' - rk (palette w.1.col) (w.1.col ν) + rk (palette w.1.col) (w.1.col l') + 7 / 12 := fun h => by
    rw [h] at u1
    unfold row at u1
    unfold rowOf row at low
    linarith
  have T₂ : w.1.col l ≠ w.1.col l' → a = w.1.col l → X ≤ h' - rk (palette w.1.col) (w.1.col ν) + rk (palette w.1.col) (w.1.col l) + 1 / 3 := fun ne h => by
    have := not_lt.1 fun h1 => ne (h.symm.trans (u3 h1))
    rw [h] at this
    unfold row at this
    unfold rowOf row at low
    linarith
  have hue := took_hue C₀ D
  rcases hs with ⟨⟨rfl, -⟩, -⟩ | ⟨⟨⟨rfl, β', f, hf, hc, hO, hcl⟩, hS⟩, nO⟩ | ⟨rfl, hs⟩
  · exfalso; linarith
  · -- `1/4` above the row
    obtain ⟨rfl, rfl⟩ : β' = b ∧ f = l := (D.third hf).resolve_right fun h => hO (by rw [h.1, D.column v hν]; exact own)
    subst hc
    have hR : R = h' - 1 := by
      have k2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (m f)
      rcases hS b' l' (D.lead' v) with h | ⟨k, -, -, h⟩
      · exfalso
        rw [hl'] at h
        unfold row at eR; linarith
      · rw [hl'] at h
        unfold row at eR h
        rcases Nat.lt_trichotomy (k + 1) (rk (palette w.1.col) (w.1.col f)) with h1 | h1 | h1
        · have h1 : (k : ℝ) + 1 + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h1
          linarith
        · have h1 : (k : ℝ) + 1 = rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h1
          linarith
        · have h1 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 h1
          linarith
    have ne : w.1.col f ≠ w.1.col l' := fun h => by
      have := nO b' l' (D.lead' v) h.symm (by rw [D.column v hν]; exact own) fun k hk hkf _ => by
        have hk' := D.inner 0 (SevenLooseHalt.inner_of tm hkf)
        rw [D.column v hν, D.column v hk']
        exact (near_most D near hν own hk' hk).1.le
      rw [hl'] at this
      linarith
    have eX : X₂ = h' - 1 / 2 + rk (palette w.1.col) (w.1.col f) := by unfold row at eR; linarith
    have ha : a = w.1.col l' := hue.resolve_left fun h => by have := T₂ ne h; linarith
    refine ⟨ha, ?_, fun k hk kν hc => ?_, eX, mono⟩
    · have h1 := T₁ ha
      by_contra h
      have h : rk (palette w.1.col) (w.1.col l') + 1 ≤ rk (palette w.1.col) (w.1.col f) := by
        have : rk (palette w.1.col) (w.1.col l') ≠ rk (palette w.1.col) (w.1.col f) := fun h => ne (rk_eq_of_mem (m _) (m _) h.symm)
        omega
      have h : (rk (palette w.1.col) (w.1.col l') : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
      linarith
    · have := hcl k kν (D.inner v hk).foll hc
      rw [D.column v hν, D.column v hk] at this
      exact absurd (near_most D near hν own hk kν).2 (not_lt.2 this)
  · -- to the row, from below
    exfalso
    obtain rfl := o3 (by linarith)
    have eX : X₂ = R + rk (palette w.1.col) (w.1.col l') + 1 / 2 := by rw [eR]; unfold row; ring
    by_cases ha : a = w.1.col l'
    · have := T₁ ha; linarith
    · have ha' := hue.resolve_right ha
      have ne : w.1.col l ≠ w.1.col l' := fun h => ha (ha'.trans h)
      have h1 := T₂ ne ha'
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

/-- **After such a call two plain followers of ranks above the one of `l` do not both come to `h' - 3/4`.** -/
theorem Crew.one_deep (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (tv : t ≤ v) (vx : v ≤ x) (xσ : x ≤ σ) (C : Took r α c ν v a X)
    (eX : X = h' - 1 / 2 + rk (palette w.1.col) (w.1.col l)) (order : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col l'))
    (up : ∀ f, Fo r α c f → h' - 3 / 4 ≤ (plc r α c x f).2) (hg : Plain r α c ν c₁ c₂ g) (hg' : Plain r α c ν c₁ c₂ g') (ne : g ≠ g')
    (dg : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g)) (dg' : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g')) : False := by
  have order : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast order
  -- a plain follower of such a rank is at `h' - 2` or lower when it is on its row under `X`
  have deep : ∀ {g}, rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g) → rowOf w.1.col X g ≤ h' - 2 := fun {g} dg => by
    have dg : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast dg
    unfold rowOf row; linarith
  -- its call to `h' - 3/4` is under `X`
  have call : ∀ {g}, Plain r α c ν c₁ c₂ g → rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g) →
      ∃ k a, v ≤ k ∧ k < x ∧ Took r α c g k a X ∧ h' - 5 / 4 ≤ (plc r α c k g).2 := fun {g} hg dg => by
    have h1 := W.on D C.views (.inl rfl) hg hg.2.1
    have h2 := deep dg
    obtain ⟨k, a₁, X₁, k1, k2, K, k3, k4, k5⟩ := W.cross D hg.1 (ρ := h' - 3 / 4) tv vx xσ (by rw [h1]; linarith) (up g hg.1)
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := took_near K D hg.1
    have vk : v ≤ k := k5.resolve_right fun h => by rw [h1] at h; linarith
    have h3 := W.mono D k (by omega) v tv vk ν g a a₁ X X₁ (.inl rfl) (.inr hg) C K
    have h4 : X₁ = X := by
      refine le_antisymm h3 ?_
      rcases took_hue K D with rfl | rfl <;> unfold row at n4 <;> linarith
    subst h4
    exact ⟨k, a₁, vk, k2, K, by linarith⟩
  have two : ∀ {g g' k k' a a'}, Plain r α c ν c₁ c₂ g → Plain r α c ν c₁ c₂ g' → g ≠ g' → rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g') → v ≤ k → k < k' → k' < x →
      Took r α c g k a X → Took r α c g' k' a' X → h' - 5 / 4 ≤ (plc r α c k' g').2 → False := fun {g g' k k' a a'} hg hg' ne dg' vk kk kx K K' hi => by
    have h1 := W.on D K.views (.inr hg) hg' ne.symm
    have h2 := deep dg'
    obtain ⟨k₃, a₃, X₃, -, q2, K₃, q3, q4, q5⟩ := W.cross D hg'.1 (ρ := h' - 5 / 4) (tv.trans vk) kk.le (by omega) (by rw [h1]; linarith) hi
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := took_near K₃ D hg'.1
    have kk₃ : k ≤ k₃ := q5.resolve_right fun h => by rw [h1] at h; linarith
    have h3 := W.mono D k₃ (by omega) k (tv.trans vk) kk₃ g g' a a₃ X X₃ (.inr hg) (.inr hg') K K₃
    have h4 := W.mono D k' (by omega) k₃ (by omega) q2.le g' g' a₃ a' X₃ X (.inr hg') (.inr hg') K₃ K'
    obtain rfl : X₃ = X := le_antisymm h3 h4
    rcases took_hue K₃ D with rfl | rfl <;> unfold row at n1 n4 <;> linarith
  obtain ⟨k, a₁, k1, k2, K, k3⟩ := call hg dg
  obtain ⟨k', a₁', k1', k2', K', k3'⟩ := call hg' dg'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact two hg hg' ne dg' k1 h k2' K K' k3'
  · subst h; exact ne (SevenNoSink.looks_same K.look K'.look)
  · exact two hg' hg ne.symm dg k1' h k2 K' K k3

/-- **`LowReads` for ten robots or more, if at some time `x` from `t` on no follower is more than `3/4` below the height of `l'`**: `Corner` at `t`. -/
theorem Crew.corner (W : Crew r α c b b' l l' ν c₁ c₂ t σ) (D : Duo r α c e b b' l l') (near : NearOne r α c b' ν t) (own : Own b' (plc r α c 0 ν).1)
    (low : (plc r α c t ν).2 ≤ rowOf w.1.col (plc r α c t l').2 ν + 1 / 3) (ne₀ : a ≠ w.1.col ν) (C₀ : Took r α c ν t a X)
    (stay : ∀ v, t ≤ v → v < σ → (plc r α c v l').1 = b' → (plc r α c v l').2 = (plc r α c t l').2) (tx : t ≤ x) (xσ : x ≤ σ)
    (up : ∀ f, Fo r α c f → (plc r α c t l').2 - 3 / 4 ≤ (plc r α c x f).2) : Corner r α c b' l l' ν X t := by
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast rk_pos (mem_palette w.1.col ν)
  obtain ⟨v, a', X', tv, vx, C, lo, hi, -⟩ := W.cross D W.foll (ρ := (plc r α c t l').2 - 3 / 4) le_rfl tx xσ (by unfold rowOf row at low; linarith) (up ν W.foll)
  obtain ⟨rfl, order, sole, eX, le⟩ := W.lift D near own low C₀ tv (by omega) C (stay v tv (by omega) (C.home b' l' (D.lead' v))) lo hi
  -- a follower that is not `c₂` is plain
  have plain : ∀ f, Fo r α c f → f ≠ ν → f ≠ c₂ → Plain r α c ν c₁ c₂ f := fun f hf h1 h2 => ⟨hf, h1, fun h => by
    subst h
    exact sole f hf h1 (W.one.1.resolve_left h1).2.2, h2⟩
  have less : ∀ f, Fo r α c f → f ≠ ν → ¬ rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col f) → rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) := fun f hf h1 h => by
    have : rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col l) := fun h => sole f hf h1 (rk_eq_of_mem (mem_palette w.1.col f) (mem_palette w.1.col l) h)
    omega
  refine ⟨near, low, ne₀, C₀, order, sole, by linarith, c₂, ?_⟩
  by_cases h : ∃ g, Plain r α c ν c₁ c₂ g ∧ rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col g)
  · obtain ⟨g, hg, dg⟩ := h
    refine ⟨g, fun f hf h1 h2 h3 => ?_⟩
    have P := plain f hf h1 h2
    exact ⟨less f hf h1 fun d => W.one_deep D tv vx.le xσ C eX order up P hg h3 d dg, W.on D C₀.views (.inl rfl) P h1⟩
  · refine ⟨c₂, fun f hf h1 h2 _ => ?_⟩
    have P := plain f hf h1 h2
    exact ⟨less f hf h1 fun d => h ⟨f, P, d⟩, W.on D C₀.views (.inl rfl) P h1⟩

/-- **`Corner` needs three colours**: `l`, `l'` and all followers but at most three. -/
theorem Corner.three (h : Corner r α c b' l l' ν X t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) : 3 ≤ (palette w.1.col).card := by
  obtain ⟨g, g', hr⟩ := h.ranks
  obtain ⟨f, -, -, ⟨⟨hf, f1, f2, f3⟩, -⟩, -⟩ := many_of (r := r) (α := α) (c := c) D n10 ν g g' ν ν
  have h1 := (hr f hf f1 f2 f3).1
  have h2 := h.order
  have h3 := rk_pos (mem_palette w.1.col f)
  have h4 := rk_le (palette w.1.col) (w.1.col l')
  omega

/-! ## 6. Case (c) of `OldFoll` -/

/-- **From a homecoming that `l'` did not see before, back to the first last step**: `n ≥ 10`, and `LowReads` at `t`; whatever targets the followers have at the homecoming, `Corner` holds at `t`. -/
theorem corner_of_low (O : Opn r α c e b b' l l' T) (tσ : t ≤ σ) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) (calm : Calm r α c l' t σ) (back : HomeX (plc r α c σ) H) (h : LowReads r α c b' l' t) : ∃ ν X, Corner r α c b' l l' ν X t := by
  have D := O.duo
  obtain ⟨ν, a, X, near, low, ne₀, C₀⟩ := h
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hi := SevenLooseHalt.inner_of tm (mem_half.1 near.1).1
  have hν : Fo r α c ν := D.inner 0 hi
  have own : Own b' (plc r α c 0 ν).1 := by rw [D.column 0 hi]; exact (mem_half.1 near.1).2
  have place := fun v h1 h2 => still_or_out D home' out calm v h1 h2
  obtain ⟨c₁, H₁⟩ := cap_ex D (.inl rfl) l ν
  obtain ⟨c₂, H₂⟩ := cap_ex D (.inr rfl) l' ν
  have W : Crew r α c b b' l l' ν c₁ c₂ t σ := ⟨H₁, H₂, hν,
    fun g hg => (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 g (D.inner t hg),
    fun g hg v h1 h2 hl => drop_or_took O (by omega) (by
      rcases place v h1 h2.le with h | h
      · rw [h, home', offs_base D.b0']
      · exact h.le) hg hl,
    fun i j => many_of D n10 ν c₁ c₂ i j⟩
  obtain ⟨x, tx, xσ, up, -⟩ := SevenLastHomeOutNone.risen O hT tσ home home' out level back hν own (D.look C₀.look).1
  refine ⟨ν, X, W.corner D near own low ne₀ C₀ (fun v h1 h2 h3 => ?_) tx xσ up⟩
  rcases place v h1 h2.le with h | h
  · rw [h]
  · rw [h3, offs_base D.b0'] at h
    exact absurd h (lt_irrefl _)

/-- **Case (c) of `OldFoll`, ten robots or more**: `Corner` at `t`. -/
theorem corner_of_case (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) : ∃ ν X, Corner r α c b' l l' ν X t := by
  rcases C.near O hT (by omega) hB hN K st first hE home R low with h | h
  · exact corner_of_low O C.le hT n10 hB hN K st first hE home C.home C.out level C.calm C.back h
  · have := h.1
    omega

/-- **Ten robots or more of two colours: case (c) of `OldFoll` does not occur**, whatever is read. -/
theorem no_case_two (C : CaseC r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (two : (palette w.1.col).card ≤ 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) : False := by
  obtain ⟨ν, X, h⟩ := corner_of_case C O hT n10 hB hN K st first hE home R low level
  have := h.three O.duo n10
  omega

/-! ## 7. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (FollLeft)
open SevenLastHomeOutNone (noneEpochs)
open SevenLastHomeOutMisread (NoneLeft OutMisread HomeMisread over_or_outMisread over_or_homeMisread)

/-- **What is left of case (c)**: `NoneLeft`, and for ten robots or more `Corner` at `t`. -/
structure LowLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t σ : ℕ) : Prop where
  old : NoneLeft r α c b b' l l' t σ
  ten : 10 ≤ w.1.n → ∃ ν X, Corner r α c b' l l' ν X t

/-- **What is left of `OutMisread`**: as `OutMisread`, but with `LowLeft` if no follower has its target on `H` at the homecoming at `σ`. -/
structure OutLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → LowLeft r α c b b' l l' t σ)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutLow` is contained in `OutMisread`.** -/
theorem OutLow.outMisread (h : OutLow r α c b b' l l' X t T) : OutMisread r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun ⟨F, h5⟩ => ⟨F, fun none => (h5 none).old⟩) id⟩, h4⟩) id⟩

/-- `OutMisread` in an open run is `OutLow`. -/
theorem outLow_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutMisread r α c b b' l l' X t T) : OutLow r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun ⟨F, M⟩ => ⟨F, fun none => ⟨M none, fun n10 => ?_⟩⟩) id⟩, calm, h6⟩) id⟩
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  have C : CaseC r α c b' l' H t σ := ⟨by omega, home', L.out, calm, F.old.1.home, none⟩
  exact corner_of_case C O h3 n10 hB hN K st first hE home R L.low L.level

/-- **`OutLeft` at the first last step: over in time or `OutLow`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outLow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutLow r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_outMisread D n8 hF hB hN hJ K st first hE home home' R h).imp id
    (outLow_of O hB hN K st first (epochs_fewer hE (by unfold noneEpochs; omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutLow`, or `InLess` as it is. -/
def HomeLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLow r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeLow` for one of the leaders. -/
theorem over_or_homeLow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeLow r α c b b' l l' t T ∨ HomeLow r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  have K' : RestRooted r α c b' b l' l s := by
    obtain ⟨s₀, h1, h2, h3⟩ := K
    exact ⟨s₀, h1, h2.symm, h3⟩
  rcases over_or_homeMisread D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outLow_of O hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outLow_of O.symm hB.symm hN K' st first hE' home' home R) id⟩)

end time
end SevenLastHomeOutLowReads
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
