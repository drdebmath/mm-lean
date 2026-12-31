module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInCrestEight

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `Stray`

Hub task 7894, after 7880 (`SevenLastHomeInCrestEight.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: of the three cases of `Stray`, case (3) is over in time, case (2) is over in time unless the target of `l` is strictly inside too, and case (1) stays open.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is strictly inside.  `X` is the level read at `t`, and `Y` the height of `l'` at `t`.  A follower `i` is called at `t` for a colour that is not its own (it is *the misreader*), `Y ≥ X - 1/4`, and `j` is the one follower of the half of `l'` above its row for `Y`.
`Stray` has three cases: (1) `i = j`, `3/4` or more above its own row for `X`, and `X ≤ Y`; (2) `i` in the half of `l`, `3/4` or more above its own row, and `X ≤ Y`; (3) `i` in the half of `l'`, not `j`, `3/4` or more under its own row, `Y < X`, and `l'` aims at `X - 1/2` or lower.

## Results

1. **Case (3) ends the start** (`stray_low_ends`), every even `n ≥ 8`, any number of colours.  Neither `Y < X` nor the bound on the target of `l'` is used.  The band `X - 1/4 ≤ Y ≤ X - 1/6` that the review of 7880 suggested for this case is correct (`stray_band`), but it is not needed.
2. **Case (2) ends the start if the target of `l` is not strictly inside** (`stray_high_ends`), every even `n ≥ 8`.  `Shallow` and `Fallen` are not used.
3. **A smaller residual** (`over_or_drift`, `over_or_inStray`, `over_or_homeStray`): `Drift` in place of `Stray`.  `Drift` is case (1), or case (2) with the target of `l` strictly inside; then both leaders are at one height.

## Why

* **Only the misreader ever sees a level** (`Alone`, `alone_of`).  Then all others keep their targets, no home line forms, and `l'` never gets a good view.  So `l'` stays at one height or leaves outwards at one height, and `SevenLastAloneAfter.dark_over` or `SevenLastManyEightRest.Off.ends` ends the start (`alone_ends`).  The misreader itself may move for ever.
* **Case (3): two pins** (`Pinned`).  A *pin* is a follower with place and target more than `rowX - 1/4` high.  The misreader `i` is `3/4` or more under its row for `X`.  For a third robot each level is `X - 1/2` or lower because of `i`, and higher than that because of a pin (`blank_low`).  Two pins do this for every robot but `i`.
  One pin is `j`: its target is above its row for `Y` (`top_aim`).  The other one is in the half of `l`: two followers of this half are not under their rows for `X`, and in the last phase one of them rests or is held up (`half_pin`, `held_up`).  If not, then `l` itself is at `X - 1/3` or higher with its target, and this is the state `Lost` of 7880 with the leaders exchanged.
* **Case (2): the misreader stays high** (`Raised`).  While `l` is not inside, a view in which `i` is `3/4` or more above its row cannot be a level for another robot (`blank_high`).  When `i` looks, it rests, or reads a level at which it is again `3/4` or more above its row (`look_high`).
* A target of a leader outside is level (`out_level`); so the numbers of `SevenLastHomeInside.Raw` may be cut off at the base column (`clamp`), and the lemmas for targets not outside apply to `l` too.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Dark* is `lostEpochs J N` epochs from `t` to `T`; *Long* is `crestEpochs` of them.
*Phase* is `P : Past … s₀ t` (the last phase before `t`).  *Up* is `U : Up … V l' t` (`l'` and its target at `V - 1/3` or higher, `l'` not outside, its target not outside or level); *Rim* is `rim` (if `l` is `2/5` or more outside, so is its target).  *In time* is `ht : t ≤ T`.  *Team* is `tm` and `ho` (a team of even size on its columns).  *Raw* is `R : Raw …`, *Flow* is `F : Flow …` (one half in numbers).

| Statement | Hypotheses | Status |
|---|---|---|
| **`stray_low_ends`** (item 1 of the task) | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Inside, `V : Views` of `i` at the level `X`, `hi` (`i` in the half of `l'`), `low` (`i` is `3/4` or more under its row for `X`), `top` (`X - 1/4 ≤ Y`), `hj` (`j` in the half of `l'`), `ij` (`i ≠ j`), `up` (`j` above its row for `Y`), `oth` (no other follower of the half is) | PROVED: contradiction, so the start is over by `T` |
| **`stray_high_ends`** (item 3, in part) | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Inside, `out` (the target of `l` is not strictly inside), `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X`, `hi` (`i` in the half of `l`), `high` (`i` is `3/4` or more above its row for `X`), `XY` (`X ≤ Y`) | PROVED: contradiction |
| `stray_band` | Open, Eight, `hH`, `hN`, Rooted, Exit, `home'`, Inside, `aim` (the target of `l'` is at `X - 1/2` or lower) | PROVED: `Y ≤ X - 1/6` |
| **`over_or_drift`** | Duo, Eight, Frame, Bounds, Rooted, Exit, Dark, Home, Inside, `hC : Crest`, `h : Stray` | PROVED: over in time, or `Drift` |
| **`over_or_inStray`** | Duo, Eight, Frame, Bounds, Rooted, Long, Home, `h : InCrestEight` | PROVED: over in time, or `InStray` |
| **`over_or_homeStray`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeStray` for one of the two leaders |
| `Drift.stray`; `HomeStray.crest` | `h : Drift`; `h : HomeStray` | PROVED: `Stray`; `HomeCrestEight` |
| `top_aim` | Phase, Open, Eight, `hH`, `hN`, Exit, `home'`, Inside, `hj`, `up`, `oth` (as above), `near` (`j` within `1/4` of its row for `X`), `top` | PROVED: the target of `j` is above its row for `Y` |
| `half_pin` | Phase, Open, Eight, `hH`, `hN`, Exit, `hf`, `hg`, `fg` (two followers of the half of `l'`), `lf`, `lg` (not under their rows for `L`) | PROVED: one of the half has place and target not under its row for `L`, or `l'` is high |
| `Pinned.ends` | `S : Pinned`, Open, Eight, Bounds, `hβ` (`β` is one of the two bases), Up for `X - 1/4`, Rim, Dark | PROVED: contradiction |
| `Raised.ends` | `S : Raised`, Open, Eight, Bounds, Up for `Y`, Rim, Dark | PROVED: contradiction |
| `Pinned.next`; `Raised.next` | `S`, Open, Eight, In time, `A : Alone`; for `Pinned` also `hβ` | PROVED: the same state after one event |
| `Pinned.below`; `Raised.other` | `S : Pinned`; `S : Raised`, Duo, `hp` (`p` in the half of `l'`) | PROVED |
| `alone_ends` | Open, Bounds, `hi`, `hk`, `ik` (two followers), `deep`, `blank`, `next` (a property `G` of times: up to `T` it gives `Below`, it gives with Up that only `i` sees a level, and it passes to the next time if `Alone` holds), `g₀` (`G t`), `U₀` (Up at `t`), `rim₀` (Rim at `t`), Dark | PROVED: contradiction |
| `alone_of` | Open, In time, Up, `B : Below`, `blank` (only `i` sees a level) | PROVED: `Alone` |
| `Alone.level`; `Alone.up` | `A : Alone`, Open, In time, `il` (`i ≠ l'`), Up, `B : Below`; for `level` also `hl` (`l'` looks) | PROVED |
| `look_cases` | Open, Eight, In time, `A : Alone`, `hi` (`i` a follower), `hl` (`i` looks) | PROVED |
| `le_next`, `ge_next`, `gt_next`; `mem_next` | Duo, `h1`, `h2` (a bound for place and target); Duo, `h` (a follower of a half) | PROVED: the same after one event |
| `blank_low` | Team, `hq`, `high` (a leader at `X - 7/12` or higher), `hi`, `low` (a follower `i` `3/4` or more under its row for `X`), `io` (`i ≠ o`), `hk`, `pin`, `ko` (a follower `k ≠ o` above `rowX - 1/4`) | PROVED: `Blank` for `o`, one view |
| `blank_high` | Team, `hq`, `high` (a leader at `Y - 1/3` or higher), `ceil` (`i` at `Y - 1` or lower), `hi`, `hl`, `held` (the leader of the half of `i` is not inside), `raise` (`i` is `3/4` or more above its row for `Z`), `io` (`i ≠ o`), `hp`, `hk`, `pk`, `lp`, `lk` (two followers not above their rows for `Z`) | PROVED: `Blank` for `o`, one view |
| `look_low` | Team, `home` (each leader on its base column), `hi`, `hT` (a follower `i` and its look), `hk`, `ki`, `pin` (another follower above `rowX - 1/4`), `hb`, `hb'`, `ne` (the two bases), `hp`, `hq`, `pq`, `pi`, `qi`, `lp`, `lq` (two others of one half, not above their rows for `X`), `low` (`i` as in `blank_low`) | PROVED, one look |
| `look_high` | Team, `n8`, `home`, `hT` (the look of `i`), `hb`, `hb'`, `ne`, `hi` (`i` in one half), `hp`, `hq`, `pq`, `lp`, `lq` (two of the other half, not above their rows for `Z`), `raise` | PROVED, one look |
| `Blank.not_snd` | `B : Blank` | PROVED |
| `out_level`; `clamp` | Raw, `inn` (the leader is not outside from `s₀` to `t`), and `h0` (`s₀ ≤ w`), `w ≤ t`, a target outside at `w`; for `clamp` instead `st : s₀ ≤ t` | PROVED |
| `held_up` | Flow, `three` (at least three in the half), `nn` (no target of the leader outside), `st`, `hf`, `hg`, `fg`, `fν`, `gν` (two of the half, not the nearest one), `lf`, `lg` (not under their rows for `L`) | PROVED |
| `two_of` | `h` (at least three elements), `nb` (of two different ones one has `Q`) | PROVED |
| `Drift`, `InStray`, `HomeStray`, `Pinned`, `Raised`, `Alone`, `Below`, `Blank` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The proof of `top_aim` follows that of `SevenLastHomeInTop.crest_past`, which asks that all followers of the half are near their rows for `X`; in case (3) the misreader is not.

**Not covered here.**

* **What follows `InStray`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InCrestEight`:
  * *case (1)*, a misread colour, `Crest`, and the misreader is `j` itself, `3/4` or more above its own row, `X ≤ Y`, and no follower is more than `7/12` under its row for `Y`.  Item (2) of the task; nothing new here.  The argument above does not apply: `l'` may later call `i` rightly;
  * *case (2) with the target of `l` strictly inside*, a misread colour, `Crest`, the misreader in the half of `l`, `3/4` or more above its own row, `X ≤ Y`, both leaders at one height, no follower of this half more than `7/12` under its row for `Y`, and `j` is `Shallow` for `Y`, or the run passes through `Fallen` for `Y` within one epoch; the second is a condition on a later state;
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeStray` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInStray

/-! ## 1. One half in numbers, from a rest on -/

section numbers

open SevenLooseHalves (Fit Kept Leg)
open SevenLastHomeInside (Signs Flow Raw Cal move_of)
open SevenLastManyStates (wrong_one)
open SevenLastManyHuesSmall (no_nearer)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g : Fin N} {ε L : ℝ} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **A target outside is level**, while the leader is not outside. -/
theorem out_level (R : Raw H I A d ρ κ rnk M C S ε y z P v P' v' s₀ t) (inn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) {w : ℕ} (h0 : s₀ ≤ w) : w ≤ t → P' w < 0 → v' w = v w := by
  induction w, h0 using Nat.le_induction with
  | base => intro h1 _; exact R.root.1.2
  | succ w h0 ih =>
    intro h1 h2
    have p0 := inn w h0 (by omega)
    rcases R.lead w h0 h1 with ⟨⟨a1, a2⟩, β, -, -, -, a4⟩ | ⟨⟨-, a2⟩, -, h⟩
    · rw [a1] at h2
      have h3 := ih (by omega) h2
      rw [a2, a4, h3]; ring
    · rw [a2]
      rcases move_of R.fan R.eps h with ⟨m1, -⟩ | ⟨X, q, hq, s, s', -, -, s0', -, -, ⟨m3, -⟩, -⟩ | ⟨m1, -⟩ | ⟨m1, -⟩
      · linarith
      · have := mul_nonneg s0' (R.fan.pos q hq).1.le
        linarith
      · exact m1
      · linarith

/-- **A target outside may be read as one on the base column**, while the leader is not outside: the numbers of the half keep their rules. -/
theorem clamp (R : Raw H I A d ρ κ rnk M C S ε y z P v P' v' s₀ t) (st : s₀ ≤ t) (inn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) : Raw H I A d ρ κ rnk M C S ε y z P v (fun w => max (P' w) 0) v' s₀ t where
  fan := R.fan
  sg := R.sg
  sub := R.sub
  eps := R.eps
  sink := R.sink
  fall := R.fall
  root := by
    refine ⟨⟨?_, R.root.1.2⟩, R.root.2⟩
    show max (P' s₀) 0 = P s₀
    rw [R.root.1.1, max_eq_left (inn s₀ le_rfl st)]
  foll := R.foll
  lead w h0 h1 := by
    have p0 := inn w h0 h1.le
    have p1 := inn (w + 1) (by omega) h1
    rcases R.lead w h0 h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, h⟩
    · refine .inl ⟨⟨by simp only [a1], a2⟩, ?_⟩
      rcases le_or_gt 0 (P' w) with h | h
      · exact ⟨β, b0, b1, by simp only [max_eq_left h]; exact a3, a4⟩
      have lv := out_level R inn h0 h1.le h
      simp only [max_eq_right h.le]
      rcases p0.eq_or_lt with h3 | h3
      · refine ⟨0, le_rfl, zero_le_one, ?_, by rw [a4, lv]; ring⟩
        rw [← h3] at a3 ⊢
        nlinarith
      · have dn : P (w + 1) ≤ P w := by rw [a3]; nlinarith
        refine ⟨(P w - P (w + 1)) / P w, div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith), ?_, by rw [a4, lv]; ring⟩
        field_simp; ring
    · refine .inr ⟨⟨a1, a2⟩, ⟨by simp only [a3, max_eq_left p0], a4⟩, ?_⟩
      rcases le_or_gt 0 (P' (w + 1)) with h' | h'
      · simp only [max_eq_left h']; exact h
      simp only [max_eq_right h'.le]
      rcases move_of R.fan R.eps h with ⟨m1, -⟩ | ⟨X, q, hq, s, s', -, -, s0', -, -, ⟨m3, -⟩, -⟩ | ⟨m1, -, m3⟩ | ⟨m1, -⟩
      · linarith
      · have := mul_nonneg s0' (R.fan.pos q hq).1.le
        linarith
      · exact .inl (.inr (.inr (.inl ⟨m1, p0, m3⟩)))
      · linarith

/-- **Of two followers of a half, not the nearest one, both `L` or higher over their rows, one has its target as high over its row.**  The farther one was called while the nearer one was on its row, so the reading was `L` or higher; and at most one of the two was called
for a wrong rank (`wrong_one`), the nearer one before the farther one (`no_nearer`). -/
theorem held_up (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (st : s₀ ≤ t)
    (hf : f ∈ H) (hg : g ∈ H) (fg : f ≠ g) (fν : f ≠ ν) (gν : g ≠ ν) (lf : L ≤ y t f + ρ f) (lg : L ≤ y t g + ρ g) : ∃ k, (k = f ∨ k = g) ∧ L ≤ z t k + ρ k := by
  obtain ⟨q₀, W⟩ := wrong_one F three nn
  have key : ∀ {f g}, f ∈ H → g ∈ H → f ≠ ν → g ≠ ν → L ≤ y t f + ρ f → L ≤ y t g + ρ g → κ f < κ g → L ≤ z t f + ρ f ∨ L ≤ z t g + ρ g := by
    intro f g hf hg fν gν lf lg hκ
    rcases (F.sink t st le_rfl g hg).eq_or_lt with h | pg
    · exact .inr (by rw [h]; exact lg)
    obtain ⟨x, x0, x1, hC, zc⟩ := F.last hg st le_rfl pg
    obtain ⟨X, -, -, -, -, -, -, near, -, -⟩ := id hC
    have yf := near f hf hκ
    have yν := near ν F.mem (F.min g hg gν)
    have LX : L ≤ X := by linarith [F.anti hf x0 x1.le le_rfl]
    have e := zc (x + 1) (by omega) (by omega)
    by_cases hq : g = q₀
    swap
    · have := W g hg gν hq x x0 x1 (by rw [e]; exact hC)
      rw [e] at this
      exact .inr (by linarith)
    rcases (F.sink t st le_rfl f hf).eq_or_lt with h | pf
    · exact .inl (by rw [h]; exact lf)
    obtain ⟨x', x0', x1', hC', zc'⟩ := F.last hf st le_rfl pf
    have lt : x' < x := not_le.1 fun h => no_nearer F hg hf hκ x0 hC h x1'.le hC'
    have e' := zc' (x' + 1) (by omega) (by omega)
    have := W f hf fν (fun h => hκ.ne (by rw [h, hq])) x' x0' x1' (by rw [e']; exact hC')
    rw [e'] at this
    exact .inl (by linarith [F.anti F.mem x0' lt.le x1.le])
  rcases lt_trichotomy (κ f) (κ g) with h | h | h
  · exact (key hf hg fν gν lf lg h).elim (fun h => ⟨f, .inl rfl, h⟩) fun h => ⟨g, .inr rfl, h⟩
  · exact absurd (F.fan.key f hf g hg h) fg
  · exact (key hg hf gν fν lg lf h).elim (fun h => ⟨g, .inr rfl, h⟩) fun h => ⟨f, .inl rfl, h⟩

/-- Of three things, two of which never fail together, two hold. -/
theorem two_of {ι : Type*} {s : Finset ι} {Q : ι → Prop} (h : 3 ≤ s.card) (nb : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Q u ∨ Q v) : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ Q p ∧ Q q := by
  obtain ⟨p, hp, q, hq, k, hk, pq, pk, qk⟩ := Finset.two_lt_card.1 (by omega : 2 < s.card)
  rcases nb p hp q hq pq with h | h
  · rcases nb q hq k hk qk with h' | h'
    · exact ⟨p, hp, q, hq, pq, h, h'⟩
    · exact ⟨p, hp, k, hk, pk, h, h'⟩
  · rcases nb p hp k hk pk with h' | h'
    · exact ⟨p, hp, q, hq, pq, h', h⟩
    · exact ⟨q, hq, k, hk, qk, h, h'⟩

end numbers

/-! ## 2. One view -/

section view

open SevenMixed (Turn Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le foll_ge)
open SevenLastHomeInCrestEight (level_le not_both)
open SevenSeenService (halfOf mem_half)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {i k l o p q : Fin n} {b b' β h X Y Z Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- No level fits what the robot `o` sees, whatever it takes for its own colour. -/
def Blank (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (o : Fin n) : Prop :=
  ∀ (c : Fin n → Fin m) (h Ξ : ℝ), (∀ j, c j ∈ palette col) → (∀ f, f ≠ o → Foll n (x f).1 → c f = col f) → ¬ (InService n (palette col) (Shown x c h) Ξ ∨ InFinal n (palette col) (Shown x c h) Ξ)

/-- So its view is not good. -/
theorem Blank.not_snd (B : Blank x col o) : ¬ Snd col x o := by
  rintro ⟨a, ha, -, Ξ, h1⟩
  have e1 : Shown x (fun k => if k = o then a else col k) 0 = Finset.univ.image fun k => (x k, if k = o then a else col k) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h1
  refine B _ 0 Ξ (fun k => ?_) (fun f hf _ => ite_eq_right hf) h1
  show (if k = o then a else col k) ∈ _
  split_ifs
  · exact ha
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- **A follower `i` that is `3/4` or more under its row for `X`, a leader at `X - 7/12` or higher, and a *pin* `k`, less than `1/4` under its row: a third robot sees no level.** -/
theorem blank_low (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (high : X - 7 / 12 ≤ (x q).2) (hi : Foll n (x i).1) (low : (x i).2 ≤ rowOf col X i - 3 / 4) (io : i ≠ o) (hk : Foll n (x k).1)
    (pin : rowOf col X k - 1 / 4 < (x k).2) (ko : k ≠ o) : Blank x col o := fun c h Ξ hc cf hS => by
  have h1 := lead_le tm ho hq hc hS
  have k0 : (0 : ℝ) ≤ rk (palette col) (col i) := Nat.cast_nonneg _
  unfold rowOf row at low pin
  rcases hS with hS | hS
  · have key : Ξ - ((rk (palette col) (col i) : ℝ) + 1 / 2) ≤ (x i).2 - h := by
      rcases hS.2.1 _ (Shown.mem i) hi with (h2 | h2) | ⟨-, -, -, ⟨h2, -⟩, -⟩
      · have h2 : (x i).2 - h = Ξ := h2
        linarith
      · have h2 : (x i).2 - h = Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h2
        rw [cf i io hi] at h2; linarith
      · have h2 : Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2) < (x i).2 - h := h2
        rw [cf i io hi] at h2; linarith
    linarith
  · have h2 := foll_ge hi (.inr hS)
    have h3 : |(x k).2 - h - (Ξ - ((rk (palette col) (c k) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem k) hk).1
    rw [cf i io hi] at h2
    rw [cf k ko hk] at h3
    linarith [(abs_le.1 h3).2]

/-- **A follower `i` of the half of `l` that is `3/4` or more above its row for `Z`, while `l` is not strictly inside, two followers not above their rows, and a leader more than `2/3` above `i`: another robot sees no level.** -/
theorem blank_high (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (high : Y - 1 / 3 ≤ (x q).2) (ceil : (x i).2 ≤ Y - 1) (hi : Mem x b i) (hl : Leads x b l) (held : 0 ≤ offs b (x l).1)
    (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) (io : i ≠ o) (hp : Foll n (x p).1) (hk : Foll n (x k).1) (pk : p ≠ k) (lp : (x p).2 ≤ rowOf col Z p) (lk : (x k).2 ≤ rowOf col Z k) : Blank x col o := fun c h Ξ hc cf hS => by
  have h1 := lead_le tm ho hq hc hS
  have fi := hi.1.foll
  obtain ⟨u, uo, hu, lu⟩ : ∃ u, u ≠ o ∧ Foll n (x u).1 ∧ (x u).2 ≤ rowOf col Z u := by
    by_cases h : p = o
    · exact ⟨k, fun h' => pk (h.trans h'.symm), hk, lk⟩
    · exact ⟨p, h, hp, lp⟩
  have h2 := foll_ge hu hS
  rw [cf u uo hu] at h2
  unfold rowOf row at raise lu
  rcases hS with hS | hS
  · rcases hS.2.1 _ (Shown.mem i) fi with (h3 | h3) | ⟨β₀, hβ, hown, -, l₀, hl₀, hw, hpt⟩
    · have h3 : (x i).2 - h = Ξ := h3
      linarith
    · have h3 : (x i).2 - h = Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h3
      rw [cf i io fi] at h3; linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hl₀
      obtain rfl : β₀ = b := own_unique hβ hl.1 (tm.onCol fi) hown hi.2
      obtain rfl := tm.lead_one ⟨hβ, hw⟩ hl
      have h4 : offs β₀ (sigOf n (palette col) β₀ Ξ (((x i).1, (x i).2 - h), c i)).1 < 0 := (SevenRowGroups.sig_point tm.n5 ho hβ (tm.onCol fi) hown fi (rk_pos (hc i)) (rk_le _ _)).1
      have h5 : ((x j).1, (x j).2 - h) = sigOf n (palette col) β₀ Ξ (((x i).1, (x i).2 - h), c i) := hpt
      have h5 : (x j).1 = (sigOf n (palette col) β₀ Ξ (((x i).1, (x i).2 - h), c i)).1 := by rw [← h5]
      rw [← h5] at h4
      linarith
  · have h3 : |(x i).2 - h - (Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem i) fi).1
    rw [cf i io fi] at h3
    linarith [(abs_le.1 h3).2]

/-- **One look of the low follower `i`**, both leaders on their base columns, a pin `k`, two others of one half not above their rows for `X`: its new target is again `3/4` or more under its row for `X`. -/
theorem look_low (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (hk : Foll n (x k).1) (ki : k ≠ i) (pin : rowOf col X k - 1 / 4 < (x k).2)
    (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hp : Mem x b p) (hq : Mem x b q) (pq : p ≠ q) (pi : p ≠ i) (qi : q ≠ i) (lp : (x p).2 ≤ rowOf col X p) (lq : (x q).2 ≤ rowOf col X q)
    (low : (x i).2 ≤ rowOf col X i - 3 / 4) : z.2 ≤ rowOf col X i - 3 / 4 := by
  rcases SevenLastDown.look_why tm ho hi hT home with rfl | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact low
  have h1 := level_le tm ho hb hb' ne hp hq pq pi qi V lp lq
  have h2 := (abs_le.1 (V.others k ki hk).1).2
  have own := (abs_le.1 V.own.1).1
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  unfold gap at h2
  unfold rowOf row at h2 pin low
  unfold row at own
  have rr : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by
    have : rk (palette col) (col i) < rk (palette col) a := by
      by_contra hcon
      have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast not_lt.1 hcon
      linarith
    exact_mod_cast this
  rw [ez]
  unfold rowOf row
  exact SevenLastInside.mix_le g0 g1 low (by linarith)

/-- **One look of the raised follower `i`** of the half of `b`, both leaders on their base columns: it stays, or it reads a level `Ξ ≤ Z`, and it and its new target are `3/4` or more above its row for `Ξ` too, while two followers of the other half are not above theirs. -/
theorem look_high (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x i ρ z) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hi : Mem x b i)
    (hp : Mem x b' p) (hq : Mem x b' q) (pq : p ≠ q) (lp : (x p).2 ≤ rowOf col Z p) (lq : (x q).2 ≤ rowOf col Z q) (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) :
    z = x i ∨ ∃ Ξ ≤ Z, (rowOf col Ξ i + 3 / 4 ≤ (x i).2 ∧ rowOf col Ξ i + 3 / 4 ≤ z.2) ∧ (z.2 ≤ (x i).2 ∨ z.2 ≤ Z - 1) ∧ ∃ p q, p ≠ q ∧ (Mem x b' p ∧ Mem x b' q) ∧ (x p).2 ≤ rowOf col Ξ p ∧ (x q).2 ≤ rowOf col Ξ q := by
  have apart : ∀ {k}, Mem x b' k → k ≠ i := fun hk h => by
    subst h; exact ne (own_unique hb hb' (tm.onCol hk.1.foll) hi.2 hk.2)
  rcases SevenLastDown.look_why tm ho hi.1.foll hT home with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact .inl h
  have h1 := level_le tm ho hb' hb ne.symm hp hq pq (apart hp) (apart hq) V lp lq
  have own := abs_le.1 V.own.1
  have s4 : -(1 / 4) ≤ s ∧ s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> constructor <;> linarith
  have a1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  unfold rowOf row at raise
  unfold row at own
  have rr : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col i) := by
    have : rk (palette col) a < rk (palette col) (col i) := by
      by_contra hcon
      have : (rk (palette col) (col i) : ℝ) ≤ rk (palette col) a := by exact_mod_cast not_lt.1 hcon
      linarith [own.2]
    exact_mod_cast this
  obtain ⟨u, hu, v, hv, uv, gu, gv⟩ := two_of (Q := fun k => gap col x Ξ k ≤ 0) (SevenLateSignals.half_three tm ho n8 hb') fun u hu v hv uv => by
    by_contra h
    push Not at h
    have mem : ∀ {k}, k ∈ halfOf x b' → Mem x b' k := fun hk => ⟨SevenLooseHalt.inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
    exact (not_both tm ho hb' hb ne.symm (mem hu) (mem hv) uv (apart (mem hu)) (apart (mem hv)) V).2 h
  have mem : ∀ {k}, k ∈ halfOf x b' → Mem x b' k := fun hk => ⟨SevenLooseHalt.inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have up : rowOf col Ξ i + 3 / 4 ≤ (x i).2 := by unfold rowOf row; linarith
  refine .inr ⟨Ξ, h1, ⟨up, ?_⟩, ?_, u, v, uv, ⟨mem hu, mem hv⟩, by unfold gap at gu; linarith, by unfold gap at gv; linarith⟩
  · rw [ez]
    have h2 : rowOf col Ξ i + 3 / 4 ≤ row Ξ (rk (palette col) a) + s := by unfold rowOf row; linarith
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 up)]
  · rw [ez]
    have h2 : row Ξ (rk (palette col) a) + s ≤ Z - 5 / 4 := by unfold row; linarith
    rcases le_total (row Ξ (rk (palette col) a) + s) (x i).2 with h | h
    · left; nlinarith
    · right; nlinarith

end view

/-! ## 3. Only one robot ever sees a level -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off rim_next)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up Held row_deep)
open SevenLastAloneAfter (dark_over darkEpochs)
open SevenLastHomeInCrestEight (lostEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H V X Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d i j k p q : Fin w.1.n} {t u T N J : ℕ}

/-- Heights only sink if the targets are not higher. -/
theorem le_next (D : Duo r α c e b b' l l') {y : ℝ} (h1 : (plc r α c t k).2 ≤ y) (h2 : (tgt r α c t k).2 ≤ y) : (plc r α c (t + 1) k).2 ≤ y := by
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_snd]; exact SevenLastInside.mix_le g0 g1 h1 h2
  · rw [e1]; exact h1

/-- And they do not go under a height that place and target keep. -/
theorem ge_next (D : Duo r α c e b b' l l') {y : ℝ} (h1 : y ≤ (plc r α c t k).2) (h2 : y ≤ (tgt r α c t k).2) : y ≤ (plc r α c (t + 1) k).2 := by
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  · rw [e1]; exact h1

theorem gt_next (D : Duo r α c e b b' l l') {y : ℝ} (h1 : y < (plc r α c t k).2) (h2 : y < (tgt r α c t k).2) : y < (plc r α c (t + 1) k).2 := by
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_snd]; exact SevenLooseHalves.lt_mix g0 g1 h1 h2
  · rw [e1]; exact h1

/-- A follower stays in its half. -/
theorem mem_next (D : Duo r α c e b b' l l') {β : ℝ} (h : Mem (plc r α c t) β k) : Mem (plc r α c (t + 1)) β k := ⟨D.inner _ h.1, by rw [D.column (t + 1) h.1]; exact h.2⟩

/-- Some follower, with its target, is far under the leader. -/
def Below (r : SepERun (axesAt δ) program w.1 w.junk) (α c V : ℝ) (t : ℕ) : Prop := ∃ d, Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 < V - 13 / 12 ∧ (tgt r α c t d).2 < V - 13 / 12

/-- **What one event needs**: no home line, only `i` can have a good view, and every other follower keeps its target. -/
structure Alone (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop where
  no_home : ¬ ∃ H, HomeX (plc r α c t) H
  not_snd : ∀ p, i ≠ p → ¬ Snd w.1.col (plc r α c t) p
  stay : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → tgt r α c (t + 1) k = tgt r α c t k

theorem alone_of (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (U : Up r α c b' V l' t) (B : Below r α c V t) (blank : Team (plc r α c t) w.1.col e → ∀ o, i ≠ o → Blank (plc r α c t) w.1.col o) : Alone r α c i t := by
  have D := O.duo
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, h, h', -⟩
    obtain ⟨d, hd, h1, -⟩ := B
    have h2 := h d hd
    obtain ⟨⟨h3, -⟩, h4⟩ := h' b' l' (D.lead' t)
    linarith [U.high.1, U.inn]
  refine ⟨nh, fun p ip => ?_, fun k ik hk => ?_⟩
  · by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, q, hq, h⟩ := out
      exact SevenMixed.out_not_snd hq h (SevenRowGroups.ne_zero D.n5 D.even hq.1) p
    · exact (blank (team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩) p ip).not_snd
  · rcases D.one t k with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
    · exact e2
    rw [e0]
    by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := out
      exact SevenLastInsideOld.out_still O ht hk hT hp h
    have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
    refine (SevenLastBadInside.gate tm (O.no_wait ht) nh hk.foll hT).resolve_right ?_
    rintro ⟨c, hc, cf, Ξ, hS⟩
    exact blank tm k ik c _ Ξ hc cf hS

/-- A look of `l'` is level then. -/
theorem Alone.level (A : Alone r α c i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (il : i ≠ l') (U : Up r α c b' V l' t) (B : Below r α c V t) (hl : r.Looks t l') : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith [U.inn]) A.no_home (O.no_wait ht) (A.not_snd l' il)
  obtain ⟨d, hd, h2, -⟩ := B
  have h3 := hm d hd
  have h5 := U.high.1
  rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
  · linarith
  · exact h1
  · linarith

/-- **One event of `l'`**: it stays up, or it has left its base outwards on one height. -/
theorem Alone.up (A : Alone r α c i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (il : i ≠ l') (U : Up r α c b' V l' t) (B : Below r α c V t) :
    Up r α c b' V l' (t + 1) ∨ (0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1) ∧ V - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by
  have D := O.duo
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := id U
  have h1 := ge_next D u1 u2
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have x1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']
    have x2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    rcases le_or_gt (offs b' (tgt r α c t l').1) 0 with h | h
    · refine .inl ⟨⟨h1, by rw [e2]; exact u2⟩, ?_, .inl (by rw [e2]; exact h)⟩
      rw [x1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 u3), mul_nonneg g0 (neg_nonneg.2 h)]
    · have h2 := u4.resolve_left (not_le.2 h)
      have h3 : (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by rw [e2, x2, h2]; ring
      rcases le_or_gt (offs b' (plc r α c (t + 1) l').1) 0 with h4 | h4
      · exact .inl ⟨⟨h1, by rw [e2]; exact u2⟩, h4, .inr h3⟩
      · exact .inr ⟨⟨h4, by rw [e2]; exact h⟩, h1, h3⟩
  · have h2 := A.level O ht il U B hl
    exact .inl ⟨⟨h1, by rw [h2]; exact u1⟩, by rw [e1]; exact u3, .inr (by rw [h2, e1])⟩

/-- **While only the follower `i` sees a level, the start ends in time.**  `G` is a state of the followers; in it another robot than `i` sees no level (`blank`), some follower is far under `l'` (`deep`), and it lasts for one event (`next`).  `l'` stays on one height from its next look on, or it leaves its base
outwards on one height. -/
theorem alone_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (G : ℕ → Prop) (hi : Inner w.1.n (plc r α c t i).1) (hk : Inner w.1.n (plc r α c t k).1) (ik : i ≠ k) (deep : ∀ τ ≤ T, G τ → Below r α c V τ)
    (blank : ∀ τ ≤ T, G τ → Up r α c b' V l' τ → Team (plc r α c τ) w.1.col e → ∀ o, i ≠ o → Blank (plc r α c τ) w.1.col o)
    (next : ∀ τ ≤ T, G τ → Alone r α c i τ → G (τ + 1)) (g₀ : G t) (U₀ : Up r α c b' V l' t) (rim₀ : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have il : i ≠ l := fun h => hi b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => hi b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  unfold lostEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have t1 := epochs_le E₁
  have t2 := epochs_le E₂
  have alone : ∀ {τ}, τ ≤ T → G τ → Up r α c b' V l' τ → Alone r α c i τ := fun h g U => alone_of O h U (deep _ h g) (blank _ h g U)
  -- up to `T₁` the state goes on
  have main : ∀ τ, t ≤ τ → τ ≤ T₁ → G τ ∧ Up r α c b' V l' τ ∧ (2 / 5 ≤ offs b (plc r α c τ l).1 → 2 / 5 ≤ offs b (tgt r α c τ l).1) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨g₀, U₀, rim₀⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨g, U, rim⟩ := ih (by omega)
      have A := alone (by omega) g U
      have rim' := rim_next D.symm A.no_home (A.not_snd l il) rim
      have g' := next τ (by omega) g A
      rcases A.up O (by omega) il' U (deep _ (by omega) g) with U' | ⟨out, h1, h2⟩
      · exact ⟨g', U', rim'⟩
      · obtain ⟨d, hd, d1, d2⟩ := deep _ (by omega) g'
        exact (Off.ends O hH hN (f := d) (X := (plc r α c (τ + 1) l').2) ⟨out, rim', hd, ⟨by linarith, by linarith⟩, .inl ⟨rfl, h2⟩⟩ (epochs_earlier h E₂)).elim
  have al : ∀ τ, t ≤ τ → τ ≤ T₁ → Alone r α c i τ := fun τ h1 h2 => alone (by omega) (main τ h1 h2).1 (main τ h1 h2).2.1
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E k
  have flat : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ l').2 = (plc r α c v l').2 ∧ (tgt r α c τ l').2 = (plc r α c v l').2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [v4, v5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨g, U, -⟩ := main τ (by omega) (by omega)
      rcases D.one τ l' with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1, SevenOver.part_snd, i1, i2]; ring, by rw [e2]; exact i2⟩
      · exact ⟨by rw [e1]; exact i1, by rw [(al τ (by omega) (by omega)).level O (by omega) il' U (deep _ (by omega) g) hl]; exact i1⟩
  have rest : ∀ τ, q ≤ τ → τ ≤ T₁ → plc r α c τ k = plc r α c q k ∧ tgt r α c τ k = plc r α c q k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨?_, by rw [(al τ (by omega) (by omega)).stay k ik (D.inner τ hk), i2]⟩
      rcases D.one τ k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, i1, i2]; exact mix_self _ _
      · rw [e1]; exact i1
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨f1, f2⟩ := flat u (by omega) (by omega)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := (plc r α c q k).2) (F := (plc r α c v l').2 - (H + 4 * (palette w.1.col).card + 5)) (s := u) (T := T₁) D O.frame hH hN hJ (D.inner 0 hk)
    ⟨fun τ h1 h2 => (al τ (by omega) h2).no_home, fun τ h1 h2 => (al τ (by omega) h2).not_snd l' il',
      fun τ h1 h2 k hk => by
        have h3 := ((hrel τ (by omega)).2 k hk).1.1
        rw [(flat τ (by omega) h2).1] at h3
        linarith,
      fun τ h1 h2 => ⟨congrArg Prod.snd (rest τ (by omega) h2).1, congrArg Prod.snd (rest τ (by omega) h2).2⟩⟩
    ⟨by rw [f1]; linarith, by rw [f2]; linarith⟩ E₁
  exact O.opn u₀ (by omega) h2

/-- What a look of the follower `i` needs besides `Opn`: it is no move, or no leader is outside, and then both are on their base columns or a leader strictly inside calls `i`. -/
theorem look_cases (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ Team (plc r α c t) w.1.col e ∧ ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
      (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t i).1 ∧ offs β (plc r α c t p).1 < 0) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastInsideOld.out_still O ht hi hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl hz
  refine .inr ⟨tm, ?_⟩
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · exact .inl home
  push Not at home
  obtain ⟨β, p, Ξ, κ, R, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) A.no_home hi.foll hT hz home
  refine .inr ⟨h, β, p, R.lead, R.own, ?_⟩
  rw [R.point]
  exact (SevenRowGroups.sig_point D.n5 D.even R.lead.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2).1

/-! ### The low misreader -/

/-- **The state with a low follower `i` and two pins `j`, `k`**: `i` is `3/4` or more under its row for `X` with its target (`low`); `j` and `k` are less than `1/4` under theirs, or higher, with their targets (`pins`); two followers of one half, not `i`, are not above theirs (`marks`). -/
structure Pinned (r : SepERun (axesAt δ) program w.1 w.junk) (α c β X : ℝ) (i j k p q : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t i).1
  low : (plc r α c t i).2 ≤ rowOf w.1.col X i - 3 / 4 ∧ (tgt r α c t i).2 ≤ rowOf w.1.col X i - 3 / 4
  ne : j ≠ k ∧ i ≠ j ∧ i ≠ k
  pins : ∀ o, o = j ∨ o = k → Inner w.1.n (plc r α c t o).1 ∧ rowOf w.1.col X o - 1 / 4 < (plc r α c t o).2 ∧ rowOf w.1.col X o - 1 / 4 < (tgt r α c t o).2
  two : p ≠ q ∧ i ≠ p ∧ i ≠ q
  marks : ∀ o, o = p ∨ o = q → Mem (plc r α c t) β o ∧ (plc r α c t o).2 ≤ rowOf w.1.col X o ∧ (tgt r α c t o).2 ≤ rowOf w.1.col X o

theorem Pinned.below {β : ℝ} (S : Pinned r α c β X i j k p q t) : Below r α c (X - 1 / 4) t := by
  have := row_deep (w := w) X i
  exact ⟨i, S.inn, by linarith [S.low.1], by linarith [S.low.2]⟩

theorem Pinned.next {β : ℝ} (S : Pinned r α c β X i j k p q t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hβ : β = b ∨ β = b') (A : Alone r α c i t) : Pinned r α c β X i j k p q (t + 1) := by
  have D := O.duo
  have pins : ∀ o, o = j ∨ o = k → i ≠ o := by rintro o (rfl | rfl); exacts [S.ne.2.1, S.ne.2.2]
  have two : ∀ o, o = p ∨ o = q → i ≠ o := by rintro o (rfl | rfl); exacts [S.two.2.1, S.two.2.2]
  refine ⟨D.inner _ S.inn, ⟨le_next D S.low.1 S.low.2, ?_⟩, S.ne, fun o ho => ?_, S.two, fun o ho => ?_⟩
  · rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, hT⟩
    · rw [e2]; exact S.low.2
    rcases look_cases O n8 ht A S.inn hl with h | ⟨tm, home | ⟨h, -⟩⟩
    · rw [h]; exact S.low.1
    · obtain ⟨β', hb, hb', ne⟩ : ∃ β', Base w.1.n β ∧ Base w.1.n β' ∧ β ≠ β' := by
        rcases hβ with h | h
        · exact ⟨b', by rw [h]; exact (D.lead t).1, (D.lead' t).1, by rw [h]; exact D.ne⟩
        · exact ⟨b, by rw [h]; exact (D.lead' t).1, (D.lead t).1, by rw [h]; exact D.ne.symm⟩
      obtain ⟨m1, p1, -⟩ := S.marks p (.inl rfl)
      obtain ⟨m2, p2, -⟩ := S.marks q (.inr rfl)
      obtain ⟨n1, n2, -⟩ := S.pins j (.inl rfl)
      exact look_low tm D.even home S.inn.foll hT n1.foll S.ne.2.1.symm n2 hb hb' ne m1 m2 S.two.1 S.two.2.1.symm S.two.2.2.symm p1 p2 S.low.1
    · exact h.trans S.low.1
  · obtain ⟨h1, h2, h3⟩ := S.pins o ho
    exact ⟨D.inner _ h1, gt_next D h2 h3, by rw [A.stay o (pins o ho) h1]; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ := S.marks o ho
    exact ⟨mem_next D h1, le_next D h2 h3, by rw [A.stay o (two o ho) h1.1]; exact h3⟩

/-- **The start ends from this state**, if `l'` is up. -/
theorem Pinned.ends {β : ℝ} (S : Pinned r α c β X i j k p q t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hβ : β = b ∨ β = b') (U : Up r α c b' (X - 1 / 4) l' t) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  refine alone_ends O hH hN hJ (Pinned r α c β X i j k p q) S.inn (S.pins j (.inl rfl)).1 S.ne.2.1 (fun τ _ S => S.below) (fun τ _ S U tm o io => ?_) (fun τ h S A => S.next O n8 h hβ A) S U rim hE
  obtain ⟨u, uo, hu, pin⟩ : ∃ u, u ≠ o ∧ Inner w.1.n (plc r α c τ u).1 ∧ rowOf w.1.col X u - 1 / 4 < (plc r α c τ u).2 := by
    obtain ⟨h1, h2, -⟩ := S.pins j (.inl rfl)
    obtain ⟨h3, h4, -⟩ := S.pins k (.inr rfl)
    by_cases h : j = o
    · exact ⟨k, fun h' => S.ne.1 (h.trans h'.symm), h3, h4⟩
    · exact ⟨j, h, h1, h2⟩
  exact blank_low tm O.duo.even (O.duo.lead' τ) (by linarith [U.high.1]) S.inn.foll S.low.1 io hu.foll pin uo

/-! ### The high misreader in the half of `l` -/

/-- **The state with a raised follower `i` of the half of `l`**, `l` and its target not strictly inside: for some level `Z ≤ Y`, `i` is `3/4` or more above its row with its target (`raise`), and two followers of the half of `l'` are not above theirs (`marks`); `i` is at `Y - 1` or lower (`ceil`); no other
follower has its target above its place (`sink`). -/
structure Raised (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Y : ℝ) (l i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b i
  held : Held r α c b l t
  ceil : (plc r α c t i).2 ≤ Y - 1 ∧ (tgt r α c t i).2 ≤ Y - 1
  sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (tgt r α c t k).2 ≤ (plc r α c t k).2
  lev : ∃ Z ≤ Y, (rowOf w.1.col Z i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col Z i + 3 / 4 ≤ (tgt r α c t i).2) ∧
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b' p ∧ Mem (plc r α c t) b' q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col Z p ∧ (plc r α c t q).2 ≤ rowOf w.1.col Z q

theorem Raised.other (S : Raised r α c b b' Y l i t) (D : Duo r α c e b b' l l') (hp : Mem (plc r α c t) b' p) : i ≠ p := fun h => by
  subst h
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells t) hp.1⟩ S.mem.2 hp.2)

theorem Raised.next (S : Raised r α c b b' Y l i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) : Raised r α c b b' Y l i (t + 1) := by
  have D := O.duo
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (tgt r α c (t + 1) k).2 ≤ (plc r α c (t + 1) k).2 := fun k ik hk => by
    have hk := D.inner t hk
    rw [A.stay k ik hk]
    exact ge_next D (S.sink k ik hk) le_rfl
  have held : Held r α c b l (t + 1) := by
    obtain ⟨h1, h2⟩ := S.held
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact h2⟩
      rw [e1, SevenOver.part_fst, offs_mix D.b0]
      nlinarith [mul_nonneg g0 h2, mul_nonneg (sub_nonneg.2 g1) h1]
    · exact ⟨by rw [e1]; exact h1, (le_min (by norm_num) h1).trans (D.symm.bad_mono hl ⟨A.no_home, A.not_snd l il⟩).1⟩
  obtain ⟨Z, ZY, ⟨r1, r2⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have fall : ∀ {k y}, Mem (plc r α c t) b' k → (plc r α c t k).2 ≤ y → (plc r α c (t + 1) k).2 ≤ y := fun hk h => le_next D h ((S.sink _ (S.other D hk) hk.1).trans h)
  have same : tgt r α c (t + 1) i = tgt r α c t i ∨ tgt r α c (t + 1) i = plc r α c t i → Raised r α c b b' Y l i (t + 1) := fun h =>
    ⟨mem_next D S.mem, held, ⟨le_next D S.ceil.1 S.ceil.2, by rcases h with h | h <;> rw [h]; exacts [S.ceil.2, S.ceil.1]⟩, sink,
      Z, ZY, ⟨ge_next D r1 r2, by rcases h with h | h <;> rw [h]; exacts [r2, r1]⟩, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, fall mp lp, fall mq lq⟩
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, hT⟩
  · exact same (.inl e2)
  rcases look_cases O n8 ht A S.mem.1 hl with h | ⟨tm, home | ⟨-, β, o, ho, own, h⟩⟩
  · exact same (.inr h)
  · rcases look_high tm D.even n8 home hT (D.lead t).1 (D.lead' t).1 D.ne S.mem mp mq pq lp lq r1 with h | ⟨Ξ, h1, ⟨h2, h3⟩, h4, p', q', pq', ⟨mp', mq'⟩, lp', lq'⟩
    · exact same (.inr h)
    refine ⟨mem_next D S.mem, held, ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, sink, Ξ, h1.trans ZY, ⟨by rw [e1]; exact h2, h3⟩, p', q', pq', ⟨mem_next D mp', mem_next D mq'⟩, fall mp' lp', fall mq' lq'⟩
    rcases h4 with h4 | h4
    · exact h4.trans S.ceil.1
    · linarith
  · exfalso
    obtain rfl : β = b := own_unique ho.1 (D.lead t).1 (tm.onCol S.mem.1.foll) own S.mem.2
    obtain rfl := tm.lead_one ho (D.lead t)
    exact absurd h (not_lt.2 S.held.1)

/-- **The start ends from this state**, if `l'` is up. -/
theorem Raised.ends (S : Raised r α c b b' Y l i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (U : Up r α c b' Y l' t) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨-, -, -, p, -, -, ⟨mp, -⟩, -⟩ := id S.lev
  refine alone_ends O hH hN hJ (Raised r α c b b' Y l i) S.mem.1 mp.1 (S.other D mp) (fun τ _ S => ?_) (fun τ _ S U tm o io => ?_) (fun τ h S A => S.next O n8 h A) S U rim hE
  · obtain ⟨Z, ZY, -, p, -, -, ⟨mp, -⟩, lp, -⟩ := S.lev
    have h1 := row_deep (w := w) Z p
    have h2 := S.sink p (S.other D mp) mp.1
    exact ⟨p, mp.1, by linarith, by linarith⟩
  · obtain ⟨Z, -, ⟨h, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
    exact blank_high tm D.even (D.lead' τ) U.high.1 S.ceil.1 S.mem (D.lead τ) S.held.1 h io mp.1.foll mq.1.foll pq lp lq

end event

/-! ## 4. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half far below)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeWide (Mem)
open SevenLastHomeInRest (Past)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Up Shallow Fallen PerchLeft row_deep aim_high)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInCrestEight (Lost lostEpochs Stray not_both over_or_stray InCrestEight HomeCrestEight over_or_homeCrestEight)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H L X : ℝ}

/-- **The follower `j` that is still high has its target above its row for the height of `l'`.**  This is the second part of `SevenLastHomeInTop.crest_past`, which asks that all followers of the half are near their rows for `X`; here only `j` is. -/
theorem top_aim (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hj : j ∈ halfOf (plc r α c t) b')
    (near : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (top : X - 1 / 4 ≤ (plc r α c t l').2) (up : 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j)
    (oth : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) : 0 < gap w.1.col (tgt r α c t) (plc r α c t l').2 j := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨u, u1, u2, u3, Sv⟩ := P.look D n6 home' inw
  have tmu := P.team D u1 u2.le
  have h4 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
  rw [hh] at hj oth
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at top up oth Sv ⊢
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - below w.1.col g) := fun Z g => rfl
  simp only [gp] at up oth near
  have vu : (plc r α c u l').2 = Y := by rw [u3 u le_rfl u2.le, ← hY]
  have P0 : ∀ x, u ≤ x → x ≤ t → -offs b' (plc r α c x l').1 = 0 := fun x h h' => by rw [u3 x h h', home', offs_base D.b0', neg_zero]
  have low : ∀ g ∈ halfOf (plc r α c s₀) b', 3 / 2 ≤ below w.1.col g := fun g hg => (F.sg.nums hg).2.2.2
  -- at the last look of `l'` each follower of its half was at `Y` or on its row
  have at_u : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - below w.1.col g := fun g hg => by
    obtain ⟨m1, m2⟩ := (SevenSeenService.same_half tm₀ tmu).1 hg
    rcases (Sv.foll g m1).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, ho, h, -⟩
    · exact h
    · exfalso
      obtain rfl : β = b' := own_unique hp.1 (D.lead' u).1 (tmu.onCol m1) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead' u)
      exact SevenMixed.sig_off hp.1 (tmu.onCol m1) ho m1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (by rw [u3 u le_rfl u2.le]; exact home'))
  -- from then on nobody of the half is called
  have no : ∀ g ∈ halfOf (plc r α c s₀) b', ∀ x, u ≤ x → x < t → ∀ z', ¬ SevenLastHomeInside.Cal (halfOf (plc r α c s₀) b') (below w.1.col) (far (plc r α c s₀) b') (palette w.1.col).card
      (SevenLastHomeInside.ptC (plc r α c s₀) w.1.col b') (SevenLastHomeInside.ptS (plc r α c s₀) w.1.col b') g (fun g => (plc r α c x g).2) (-offs b' (plc r α c x l').1) (plc r α c x l').2 z' :=
    fun g hg x h2 h3 z' ⟨_, k, q1, q2, q3, _⟩ => by
      have h5 := (F.sg.pos g hg k q1 q2).1
      have h6 := P0 x h2 h3.le
      linarith
  have rest : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 = (plc r α c u g).2 → (plc r α c t g).2 = (plc r α c u g).2 := fun g hg h =>
    (F.still hg u1 u2.le h le_rfl fun x h2 h3 => (F.foll x (by omega) h3 g hg).resolve_right (no g hg x h2 h3 _)).1
  have sink : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 ≤ (plc r α c u g).2 := fun g hg => F.sink u u1 u2.le g hg
  have yj : (plc r α c u j).2 = Y := (at_u j hj).resolve_right fun h => by
    have : (plc r α c t j).2 ≤ (plc r α c u j).2 := F.anti hj u1 u2.le le_rfl
    linarith
  have pend : (tgt r α c u j).2 < (plc r α c u j).2 := lt_of_le_of_ne (sink j hj) fun h => by
    have h2 := rest j hj h
    linarith [(abs_le.1 near).2, low j hj]
  have rows : ∀ f ∈ halfOf (plc r α c s₀) b', f ≠ j → (plc r α c u f).2 = (plc r α c u l').2 - below w.1.col f := fun f hf fj => by
    rw [vu]
    refine (at_u f hf).resolve_left fun h => ?_
    rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' j) with h2 | h2 | h2
    · have h3 : (plc r α c u f).2 < (plc r α c u l').2 := F.nearer hj u1 u2.le pend hf h2
      linarith
    · exact fj (F.fan.key f hf j hj h2)
    · have pf : (tgt r α c u f).2 < (plc r α c u f).2 := lt_of_le_of_ne (sink f hf) fun h' => by
        have h3 := rest f hf h'
        linarith [oth f hf fj, low f hf]
      have h3 : (plc r α c u j).2 < (plc r α c u l').2 := F.nearer hf u1 u2.le pf hj h2
      linarith
  have zj : (tgt r α c t j).2 = (tgt r α c u j).2 := F.same hj u1 u2.le le_rfl fun x h2 h3 => no j hj x h2 h3 _
  -- `j` is not the nearest one: it would land `1` or more above its row
  have jν : j ≠ ν := fun h => by
    subst h
    have h2 : (plc r α c u l').2 - below w.1.col j + 1 ≤ (tgt r α c u j).2 := F.near_lands u1 u2.le (P0 u le_rfl u2.le) (yj.trans vu.symm) pend hq.1 hq.2 (rows q hq.1 hq.2)
    have h4 : (tgt r α c t j).2 ≤ (plc r α c t j).2 := F.sink t P.le le_rfl j hj
    linarith [(abs_le.1 near).2]
  have h5 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
  have h6 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
  have h7 : (plc r α c u l').2 - below w.1.col j < (tgt r α c u j).2 := F.far_lands hj jν hf fν fj u1 u2.le (yj.trans vu.symm) pend rows
  show 0 < (tgt r α c t j).2 - (Y - below w.1.col j)
  linarith

/-- **Two followers of the half of `l'` that are not under their rows for `L`**, at the first last step after a rest: some follower of this half has its place and its target there, or `l'`, place and target, is at `L - 1/3` or higher, and a target of it outside is level. -/
theorem half_pin (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (fg : f ≠ g) (lf : rowOf w.1.col L f ≤ (plc r α c t f).2)
    (lg : rowOf w.1.col L g ≤ (plc r α c t g).2) : (∃ k ∈ halfOf (plc r α c t) b', rowOf w.1.col L k ≤ (plc r α c t k).2 ∧ rowOf w.1.col L k ≤ (tgt r α c t k).2) ∨
      ((L - 1 / 3 ≤ (plc r α c t l').2 ∧ L - 1 / 3 ≤ (tgt r α c t l').2) ∧ (offs b' (tgt r α c t l').1 ≤ 0 ∨ (tgt r α c t l').2 = (plc r α c t l').2)) := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have inn : ∀ v, s₀ ≤ v → v ≤ t → 0 ≤ -offs b' (plc r α c v l').1 := fun v h1 h2 => neg_nonneg.2 (P.inn v h1 h2).2
  have tm₀ := P.team D le_rfl P.le
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ (P.team D P.le le_rfl), mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  rw [hh] at hf hg ⊢
  have ro : ∀ k, rowOf w.1.col L k = L - below w.1.col k := fun _ => rfl
  rw [ro] at lf lg
  have F := (clamp R P.le inn).flow V.mem V.min hq
  rcases R.half V.mem V.min hq P.le le_rfl with ⟨-, rest⟩ | ⟨K1, K2, -, -⟩
  · -- all but the nearest one rest
    left
    by_cases h : f = ν
    · have h1 : (tgt r α c t g).2 = (plc r α c t g).2 := rest g hg fun h' => fg (h.trans h'.symm)
      exact ⟨g, hg, by rw [ro]; exact lg, by rw [ro, h1]; exact lg⟩
    · have h1 : (tgt r α c t f).2 = (plc r α c t f).2 := rest f hf h
      exact ⟨f, hf, by rw [ro]; exact lf, by rw [ro, h1]; exact lf⟩
  by_cases hν : f = ν ∨ g = ν
  · right
    have h1 : L ≤ (plc r α c t ν).2 + below w.1.col ν := by rcases hν with rfl | rfl <;> linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_or_gt (offs b' (tgt r α c t l').1) 0 with h | h
    · exact .inl h
    · exact .inr (out_level R inn P.le le_rfl (neg_lt_zero.2 h))
  · push Not at hν
    have card := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
    obtain ⟨k, hk, h⟩ := held_up (L := L) F (fun j _ _ => by
      have h5 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
      have h6 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
      obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
      obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
      exact ⟨f, hf, fν, fj⟩) (fun _ _ _ => le_max_right _ _) P.le hf hg fg hν.1 hν.2 (by linarith) (by linarith)
    have h : L ≤ (tgt r α c t k).2 + below w.1.col k := h
    refine .inl ⟨k, ?_, ?_, by rw [ro]; linarith⟩
    · rcases hk with rfl | rfl; exacts [hf, hg]
    · rw [ro]; rcases hk with rfl | rfl; exacts [lf, lg]

/-- **The band of case (3)**: if `l'` aims at `X - 1/2` or lower, then `Y ≤ X - 1/6`.  Not used below. -/
theorem stray_band (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (aim : (tgt r α c t l').2 ≤ X - 1 / 2) : (plc r α c t l').2 ≤ X - 1 / 6 := by
  linarith [aim_high O n8 hH hN K st first hE home' inw]

/-- **Case (3) of `Stray`: a misreader in the half of `l'`, not `j`, that is `3/4` or more under its own row, ends the start in time**, whatever `l'` aims at.  Every even `n ≥ 8`. -/
theorem stray_low_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b') (low : gap w.1.col (plc r α c t) X i ≤ -(3 / 4))
    (top : X - 1 / 4 ≤ (plc r α c t l').2) (hj : j ∈ halfOf (plc r α c t) b') (ij : i ≠ j) (up : 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j)
    (oth : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) : False := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have apart : ∀ {k k'}, k ∈ halfOf (plc r α c t) b → k' ∈ halfOf (plc r α c t) b' → k ≠ k' := fun h1 h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
  have gp : ∀ Z k, gap w.1.col (plc r α c t) Z k = (plc r α c t k).2 - rowOf w.1.col Z k := fun _ _ => rfl
  have aim := aim_high O n8 hH hN K st first hE home' inw
  have hi₀ := (mem hi).1
  have li : (plc r α c t i).2 ≤ rowOf w.1.col X i - 3 / 4 := by rw [gp] at low; linarith
  have three := SevenLateSignals.half_three tm D.even n8 hb.1
  -- two followers of the half of `l` are not above their rows, and two are not under them
  obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := two_of (Q := fun k => gap w.1.col (plc r α c t) X k ≤ 0) three fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu hi) (apart hv hi) V).2 h
  obtain ⟨f, hf, g, hg, fg, gapf, gapg⟩ := two_of (Q := fun k => 0 ≤ gap w.1.col (plc r α c t) X k) three fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu hi) (apart hv hi) V).1 h
  rw [gp] at gapp gapq gapf gapg
  have marks : ∀ o, o = p ∨ o = q → Mem (plc r α c t) b o ∧ (plc r α c t o).2 ≤ rowOf w.1.col X o ∧ (tgt r α c t o).2 ≤ rowOf w.1.col X o := by
    rintro o (rfl | rfl)
    · exact ⟨mem hp, by linarith, (sink _ (mem hp).1).trans (by linarith)⟩
    · exact ⟨mem hq, by linarith, (sink _ (mem hq).1).trans (by linarith)⟩
  rcases half_pin (L := X) P.symm O.symm n8 hH.symm hN hE hf hg fg (by linarith) (by linarith) with ⟨k, hk, k1, k2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · -- a pin in the half of `l`
    have h1 := top_aim P O n8 hH hN hE home' inw hj (V.others j (Ne.symm ij) (mem_half.1 hj).1).1 top up oth
    have h1 : 0 < (tgt r α c t j).2 - rowOf w.1.col (plc r α c t l').2 j := h1
    rw [gp] at up
    have h2 : rowOf w.1.col X j - 1 / 4 ≤ rowOf w.1.col (plc r α c t l').2 j := by unfold rowOf row; linarith
    have S : Pinned r α c b X i j k p q t := by
      refine ⟨hi₀, ⟨li, (sink i hi₀).trans li⟩, ⟨(apart hk hj).symm, ij, (apart hk hi).symm⟩, ?_, ⟨pq, (apart hp hi).symm, (apart hq hi).symm⟩, marks⟩
      rintro o (rfl | rfl)
      · exact ⟨(mem hj).1, by linarith, by linarith⟩
      · exact ⟨(mem hk).1, by linarith, by linarith⟩
    exact S.ends O n8 hH hN hJ (.inl rfl) ⟨⟨by linarith, by linarith⟩, o'.le, .inl inw.le⟩ (fun h => by linarith) hE₂
  · -- `l` is high
    have own := (abs_le.1 V.own.1).2
    have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    unfold row at own
    have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
      by_cases ki : k = i
      · rw [ki]; linarith
      · have h1 := (abs_le.1 (V.others k ki hk.foll).1).2
        have h2 := row_deep (w := w) X k
        rw [gp] at h1; linarith
    exact Lost.ends (β := b) (Y := X) (U := X) (l := l') (l' := l) (i := i) (g := p) (g' := q) ⟨hi₀, ⟨by linarith, by linarith [sink i hi₀]⟩, .inr rfl, ⟨pq, apart hp hi, apart hq hi⟩, ⟨mem hp, mem hq⟩, fun o ho => (marks o ho).2,
      fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, ⟨le_rfl, by linarith⟩, ⟨⟨h1, h2⟩, o.le, h3⟩, fun h => by linarith⟩ O.symm n8 hH.symm hN hJ hE₂

/-- **A misreader in the half of `l`, `3/4` or more above its own row, ends the start in time if the target of `l` is not strictly inside.**  Every even `n ≥ 8`.  Nothing is asked of the targets of the companions of `j`. -/
theorem stray_high_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (out : 0 ≤ offs b (tgt r α c t l).1) (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X)
    (hi : i ∈ halfOf (plc r α c t) b) (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (XY : X ≤ (plc r α c t l').2) : False := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have apart : ∀ {k}, k ∈ halfOf (plc r α c t) b' → k ≠ i := fun h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 hi).2 (mem_half.1 h2).2)
  have aim := aim_high O n8 hH hN K st first hE home' inw
  have gp : ∀ Z k, gap w.1.col (plc r α c t) Z k = (plc r α c t k).2 - rowOf w.1.col Z k := fun _ _ => rfl
  obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := two_of (Q := fun k => gap w.1.col (plc r α c t) X k ≤ 0) (SevenLateSignals.half_three tm D.even n8 hb'.1) fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb'.1 hb.1 D.ne.symm (mem hu) (mem hv) uv (apart hu) (apart hv) V).2 h
  rw [gp] at gapp gapq high
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  have rest : tgt r α c t i = plc r α c t i := (D.look hc).1
  have S : Raised r α c b b' (plc r α c t l').2 l i t :=
    ⟨mem hi, ⟨o.ge, out⟩, ⟨by linarith, by rw [rest]; linarith⟩, fun k _ hk => sink k hk, X, XY, ⟨by linarith, by rw [rest]; linarith⟩, p, q, pq, ⟨mem hp, mem hq⟩, by linarith, by linarith⟩
  exact S.ends O n8 hH hN hJ ⟨⟨by linarith, aim⟩, o'.le, .inl inw.le⟩ (fun h => by linarith) hE₂

/-- **What is left of `Stray`.**  `Y` is the height of `l'`, `j` the one follower of its half above its row for `Y`, and `i` a follower that is called for a colour `a`, not its own, in a view of the level `X ≤ Y`, `3/4` or more above its own row; and
* `i = j`, and no follower is more than `7/12` under its row for `Y`; or
* `i` is in the half of `l`, **the target of `l` is strictly inside too**, both leaders are at the height `Y`, no follower of this half is more than `7/12` under its row for `Y`, and the state of `j` is `Shallow`, or passes through `Fallen` within one epoch. -/
def Drift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ X ≤ (plc r α c t l').2 ∧
    ((i = j ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∨
      (i ∈ halfOf (plc r α c t) b ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧ (∀ k ∈ halfOf (plc r α c t) b, rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `Stray`. -/
theorem Drift.stray (h : Drift r α c b b' l l' X t) : Stray r α c b b' l l' X t := by
  obtain ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, ⟨h, h'⟩ | ⟨h, -, -, h', h''⟩⟩ := h
  · exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, .inl ⟨h, h7, h8, h'⟩⟩
  · exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, .inr (.inl ⟨h, h7, h8, h', h''⟩)⟩

/-- **`Stray` leads in time to the end of the start, or it is `Drift`**: case (3) is gone, and case (2) if the target of `l` is not strictly inside. -/
theorem over_or_drift (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (hE₂ : r.EpochsBetween (lostEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hC : Crest r α c b' l' X t) (h : Stray r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ Drift r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, ⟨ij, h7, h8, h'⟩ | ⟨hi, h7, h8, h', h''⟩ | ⟨hi, ij, low, -, -⟩⟩ := h
  · exact ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, .inl ⟨ij, h'⟩⟩
  · rcases lt_or_ge (offs b (tgt r α c t l).1) 0 with h | h
    · obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
      exact ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, .inr ⟨hi, h, P.level D (by omega) home home' h inw, h', h''⟩⟩
    · exact (stray_high_ends O n8 hH hN hJ K st first hE hE₂ home home' inw h h1.2.1 V hi h7 h8).elim
  · exact (stray_low_ends O n8 hH hN hJ K st first hE hE₂ home home' inw V hi low hC.1 hj ij up oth).elim

/-! ## 5. The joined statements -/

/-- `InCrestEight` with `Drift` in place of `Stray`. -/
structure InStray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InCrestEight r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ Drift r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InCrestEight` leads in time to the end of the start, or it is `InStray`.** -/
theorem over_or_inStray (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InCrestEight r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InStray r α c b b' l l' X t := by
  have inw := h.old.old.old.old.old.old.old.old.old.old.old.inw
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_drift D n8 hF hH hN hJ K st first E1 E3 home home' inw hC hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeCrestEight` with its second part cut down to `InStray`; `OutRest` is untouched. -/
def HomeStray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InStray r α c b b' l l' X t)

/-- It is a part of `HomeCrestEight`. -/
theorem HomeStray.crest (h : HomeStray r α c b b' l l' t) : HomeCrestEight r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeStray` for one order of the two leaders.** -/
theorem over_or_homeStray (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeStray r α c b b' l l' t ∨ HomeStray r α c b' b l' l t := by
  rcases over_or_homeCrestEight D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inStray D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inStray D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInStray

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
