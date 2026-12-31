module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFit

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `FitLoose`

Hub task 8007, after 7984 (`SevenLastHomeInFit.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: of the residual `FitLoose` in case (1) of `FitNoose` it closes the case of one follower colour in full, and a part of the case that the other leader `l` is elsewhere.  A follower under way or above its row is not treated.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.
`l'` is at `(b', X)` and its target is exactly the signal point of `i` under `X` (`Primed`).  `l` is the other leader.  `FitLoose` says that `l` is not at `(b, X)`, or has a target other than its place and the points outside on the height `X`, or a follower beside `i` does not rest on its row for `X`, or all followers have one colour.

## Results

1. **All followers of one colour cannot occur** (`fitLoose_hues`; item 2 of the task, in full), every even `n ≥ 6`, every scheduler, in both cases of `FitNoose`.
2. **`l` above `X` with its target ends the start** (`fitLoose_high_ends`; a part of item 3), within `lostEpochs J N` epochs, every even `n ≥ 8`, any number of colours, every scheduler.  Nothing is asked of the followers beside `i`: they may be above their rows or have old targets.
3. **`l` on its base column at another height than `X`, with its target strictly inside or outside, cannot occur**, and place and target both under `X` is excluded by `CanFit` (used in `fitLoose_left`).
4. **What is left is `FitLooseLeft`** (`fitLoose_left`), a condition on the state at `t`: two follower colours, and (a) `l` is on its base column on the way to the height `X` or through it, or (b) `l` is at `(b, X)` and its target is another point, strictly inside or on the base column, or (c) a follower beside `i` does not rest on its row for `X`.
5. **The residual** (`over_or_fitLooseNoose`, `over_or_inFitLoose`, `over_or_homeFitLoose`): `FitLooseNoose` in place of `FitNoose`.  `FitLooseLeft.loose`, `FitLooseNoose.noose` and `HomeFitLoose.fit` give the containment in the old ones.

`SevenLastHomeInFit.fitTight_not_over` asks nothing of `l` beyond its base column, so it applies to the state of result 2 as well: that state is not already over at `t`.

## Why

* **One colour.**  The target of `l'` is strictly inside, so it comes from a look after the rest that saw a service with the true colours of the followers, and a service has two colours among them.  Colours do not change, and a follower stays one.
* **`l` above `X`** (`FitLooseHigh`).  Two followers of the half of `l` are on their rows for `X` or lower.  A level that any robot sees is not under a leader, so it is above `X`; but for such a level those two would be above their places.  So no service is seen, and with a leader off its base column no final phase either.
  Until `l'` is outside, only the misreader `i` can see a level at all; its look, when both leaders are at home, is that of `SevenLastHomeInStray.look_high`.  A look of `l` without a good view is level or goes outside, so `l` stays above `X` until it goes outside.
* **`l` outside**: then no level fits at all (`fitLoose_blank`).  So nobody is called, and `SevenLastHomeInStray.alone_ends` ends the start.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Short* is `hE` with `outEpochs N` epochs from `t` to `T`; *Lost* is `lostEpochs J N` of them; *Long* is `crestEpochs` of them.
*In time* is `ht : t ≤ T`.  *Alone* is `A : Alone` (only `i` sees a level at `t`).  *Misread* is `hc` (`i` is called at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Primed` for `l'` and `i`.
*View* is `tm` (the team on its columns), `ho` (its even size), `hq` (`q` is a leader), and, except for `fitLoose_blank`, `up` (`q` is above `Y`), `hp`, `po`, `lp` (a follower `p`, not the observer `o`, not above its row for `Y`), `hc`, `cf` (the colours that `o` sees: of the palette, and true for the other followers).

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLoose_hues`** | `P : Past` (the rest at `s₀`, no last step since), Duo, `n6 : 6 ≤ n`, `home'`, `inw` (the target of `l'` strictly inside) | PROVED: two followers have different colours |
| **`fitLoose_high_ends`** | Open, Eight, Bounds, Rooted, Short, Lost, Home, Misread, `up` (`l` and its target above `X`), `way` (the target of `l` is not outside, or it is level with `l`) | PROVED: contradiction, so the start is over by `T` |
| **`fitLoose_left`** | `home`, `aim` (the target of `l` not outside), `level` (if it is strictly inside, `l` is at the height `X`), `hue` (two follower colours), `C : CanFit`, `nh` (not both `l` and its target above `X`), `h : FitLoose` | PROVED: `FitLooseLeft` |
| **`over_or_fitLooseNoose`** | Duo, Eight, Frame, Bounds, Rooted, Short, Lost, Home, `inw`, `aim`, `h : FitNoose` | PROVED: over in time, or `FitLooseNoose` |
| **`over_or_inFitLoose`** | Duo, Eight, Frame, Bounds, Rooted, Long, Home, `h : InFit` | PROVED: over in time, or `InFitLoose` |
| **`over_or_homeFitLoose`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFitLoose` for one of the two leaders |
| `FitLooseLeft.loose`; `FitLooseNoose.noose`; `HomeFitLoose.fit` | `h : FitLooseLeft`; `h : FitLooseNoose`; `h : HomeFitLoose` | PROVED: `FitLoose`; `FitNoose`; `HomeFit` |
| `fitLoose_less` | `h : InFit` | PROVED: `InLess` |
| `FitLooseHigh.ends` | `S : FitLooseHigh` at `t`, Open, Eight, Bounds, `rim` (if `l` is `2/5` or more outside, so is its target), Lost | PROVED: contradiction |
| `FitLooseHigh.next` | `S`, Open, Eight, In time, Alone | PROVED: after one event `FitLooseHigh`, or one of the leaders outside with its target |
| `FitLooseHigh.other`; `FitLooseHigh.sunk` | `S`, Duo; for `other` also `hp` (`p` a follower of the half of `l`) | PROVED: `p` is not `i`; a follower beside `i` is far below `Y` |
| `FitLooseHigh.row_le` | `ZY : Z ≤ Y`, `h` (`p` not above its row for `Z`) | PROVED: nor above that for `Y` |
| `fitLoose_no_service` | View, `hS` (`o` sees a service) | PROVED: contradiction, one view |
| `fitLoose_no_level` | View, `hl`, `off` (a leader `l` off its base column), `hS` (`o` sees a service or a final phase) | PROVED: contradiction, one view |
| `fitLoose_blank` | `tm`, `ho`, `hq`, `out` (`q` outside) | PROVED: no level fits for `o`, one view |
| `FitLooseHigh`, `FitLooseHues`, `FitLooseLeft`, `FitLooseNoose`, `InFitLoose`, `HomeFitLoose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLoose`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFit`:
  * *case (1), `Ready`, `CanFit` and `FitLooseLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, **and** one of these:
    (a) `l` is on its base column under `X` and its target is there at `X` or higher, or `l` is there above `X` and its target is there at `X` or lower;
    (b) `l` is at `(b, X)` and its target is strictly inside, or on the base column at another height;
    (c) a follower beside `j` has an old target or is off its row for `X` (item 1 of the task).
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`.  New here is only that two followers have different colours.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  Nor is a run given in which the state of result 2 occurs.
* **A follower under way or above its row (item 1)**: nothing is proved, except that result 2 allows it.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLoose` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLoose

/-! ## 1. A leader above the level, or outside: one view -/

section view

open SevenReturns (offs_end)
open SevenRowGroups (ne_zero offs_base sig_point)
open SevenLastBadInside (Shown)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInStray (Blank)
open SevenLastHomeInDrift (serve_ge)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {l o p q : Fin n} {b β h Y Ξ : ℝ}

/-- **No service is seen while a leader `q` is above `Y`** and a follower `p` is not above its row for `Y`: the level is not under `q`, so `p` would be under its row. -/
theorem fitLoose_no_service (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (up : Y < (x q).2) (hp : Foll n (x p).1) (po : p ≠ o) (lp : (x p).2 ≤ rowOf col Y p)
    (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f) (hS : InService n (palette col) (Shown x c h) Ξ) : False := by
  have h1 := lead_le tm ho hq hc (.inl hS)
  have h2 := serve_ge hp hS
  rw [cf p po hp] at h2
  unfold rowOf row at lp
  linarith

/-- **Nor is a level seen at all, if moreover a leader `l` is off its base column**: in a final phase all followers are then on their rows. -/
theorem fitLoose_no_level (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (up : Y < (x q).2) (hp : Foll n (x p).1) (po : p ≠ o) (lp : (x p).2 ≤ rowOf col Y p)
    (hl : Leads x b l) (off : (x l).1 ≠ b) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c h) Ξ ∨ InFinal n (palette col) (Shown x c h) Ξ) : False := by
  have h1 := lead_le tm ho hq hc hS
  rcases hS with hS | hS
  · exact fitLoose_no_service tm ho hq up hp po lp hc cf hS
  rcases hS.2 b hl.1 _ (Shown.mem l) hl.2 with ⟨-, h2, -⟩ | h2 | ⟨h2, -⟩ | ⟨hR, -⟩
  · exact off h2
  · exact off (congrArg Prod.fst h2)
  · exact off h2
  · have h2 : (x p).2 - h = Ξ - ((rk (palette col) (c p) : ℝ) + 1 / 2) := hR _ (Shown.mem p) hp
    rw [cf p po hp] at h2
    unfold rowOf row at lp
    linarith

/-- **No level fits while a leader is outside.** -/
theorem fitLoose_blank (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (out : 0 < offs β (x q).1) : Blank x col o := fun c h Ξ hc _ hS => by
  have b0 := ne_zero tm.n5 ho hq.1
  have hne : (x q).1 ≠ β := fun h => by rw [h, offs_base b0] at out; exact lt_irrefl _ out
  have ray : ¬ Reach n (palette col) (Shown x c h) β Ξ ((x q).1, (x q).2 - h) := by
    rintro (R | ⟨q', hq', hf, hown, ⟨s, s0, -, h1, -⟩, -⟩)
    · exact hne (congrArg Prod.fst R)
    · obtain ⟨j, rfl⟩ := Shown.ex hq'
      have g1 : offs β (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 < 0 := (sig_point (Ξ := Ξ) tm.n5 ho hq.1 (tm.onCol hf) hown hf (rk_pos (hc j)) (rk_le (palette col) (c j))).1
      have h1 : (x q).1 - β = s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 - β) := h1
      have o : offs β (x q).1 = s * offs β (sig n (palette col).card β Ξ (x j).1 (rk (palette col) (c j))).1 := by
        rw [offs_end b0, offs_end b0, h1]; ring
      have := mul_nonpos_of_nonneg_of_nonpos s0 g1.le
      linarith
  rcases hS with hS | hS
  · exact ray (hS.2.2 β hq.1 _ (Shown.mem q) hq.2)
  rcases hS.2 β hq.1 _ (Shown.mem q) hq.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, h1 | ⟨-, h1, -⟩⟩
  · exact hne h1
  · exact hne (congrArg Prod.fst h1)
  · exact hne h1
  · exact ray h1
  · exact hne h1

end view

/-! ## 2. The state with the other leader above the level, and its end -/

section event

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInStray (Alone le_next ge_next gt_next mem_next look_high alone_ends)
open SevenLastHomeInDrift (LeftBase SunkMate look_kinds)
open SevenLastHomeInLure (Within3 one_level)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i p : Fin w.1.n} {t T N J : ℕ}

/-- **The state**: the misreader `i` is a raised follower in the half of `l'`, which is up and not beyond the signal points under `Y`, as in `SevenLastHomeInSnare.Muted`; the other leader `l` is above `Y` with its target, and not outside (`above`). -/
structure FitLooseHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Y : ℝ) (l l' i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  up : Up r α c b' Y l' t
  near : Within3 b' Y (plc r α c t l') ∧ Within3 b' Y (tgt r α c t l')
  ceil : (plc r α c t i).2 ≤ Y - 1 ∧ (tgt r α c t i).2 ≤ Y - 1
  sink : ∀ j, i ≠ j → Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2
  lev : ∃ Z ≤ Y, (rowOf w.1.col Z i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col Z i + 3 / 4 ≤ (tgt r α c t i).2) ∧
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col Z p ∧ (plc r α c t q).2 ≤ rowOf w.1.col Z q
  above : Up r α c b Y l t ∧ Y < (plc r α c t l).2 ∧ Y < (tgt r α c t l).2

namespace FitLooseHigh

theorem other (S : FitLooseHigh r α c b b' Y l l' i t) (D : Duo r α c e b b' l l') (hp : Mem (plc r α c t) b p) : i ≠ p := fun h => by
  subst h
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells t) hp.1⟩ hp.2 S.mem.2)

theorem sunk (S : FitLooseHigh r α c b b' Y l l' i t) (D : Duo r α c e b b' l l') : SunkMate r α c Y i t := by
  obtain ⟨Z, ZY, -, p, -, -, ⟨mp, -⟩, lp, -⟩ := S.lev
  have h1 := row_deep (w := w) Z p
  exact ⟨p, S.other D mp, mp.1, by linarith, by linarith [S.sink p (S.other D mp) mp.1]⟩

/-- Rows for a lower level are lower. -/
theorem row_le {Z : ℝ} (ZY : Z ≤ Y) (h : (plc r α c t p).2 ≤ rowOf w.1.col Z p) : (plc r α c t p).2 ≤ rowOf w.1.col Y p := by
  unfold rowOf row at h ⊢; linarith

/-- **One event**, while only `i` can see a level: the state goes on, or one of the two leaves its base outwards. -/
theorem next (S : FitLooseHigh r α c b b' Y l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) :
    FitLooseHigh r α c b b' Y l l' i (t + 1) ∨ LeftBase r α c b' l' (t + 1) ∨ LeftBase r α c b l (t + 1) := by
  have D := O.duo
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have B := (S.sunk D).below
  rcases A.up O ht il' S.up B with U | ⟨h, -, -⟩
  swap
  · exact .inr (.inl h)
  obtain ⟨V, v1, v2⟩ := S.above
  rcases A.up O.symm ht il V B with V' | ⟨h, -, -⟩
  swap
  · exact .inr (.inr h)
  left
  have near : Within3 b' Y (plc r α c (t + 1) l') ∧ Within3 b' Y (tgt r α c (t + 1) l') := by
    obtain ⟨h1, h2⟩ := S.near
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1]; exact h1.mix D.b0' h2 g0 g1, by rw [e2]; exact h2⟩
    · exact ⟨by rw [e1]; exact h1, h1.out (D.bad_mono hl ⟨A.no_home, A.not_snd l' il'⟩).1 (A.level O ht il' S.up B hl)⟩
  have above : Up r α c b Y l (t + 1) ∧ Y < (plc r α c (t + 1) l).2 ∧ Y < (tgt r α c (t + 1) l).2 := by
    refine ⟨V', gt_next D v1 v2, ?_⟩
    rcases D.one t l with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e2]; exact v2
    · rw [A.level O.symm ht il V B hl]; exact v1
  have sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (tgt r α c (t + 1) k).2 ≤ (plc r α c (t + 1) k).2 := fun k ik hk => by
    have hk := D.inner t hk
    rw [A.stay k ik hk]
    exact ge_next D (S.sink k ik hk) le_rfl
  have fall : ∀ {k y}, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ y → (plc r α c (t + 1) k).2 ≤ y := fun ik hk h => le_next D h ((S.sink _ ik hk).trans h)
  obtain ⟨Z, ZY, ⟨r1, r2⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have same : (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 ∨ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → FitLooseHigh r α c b b' Y l l' i (t + 1) := fun h =>
    ⟨mem_next D S.mem, U, near, ⟨le_next D S.ceil.1 S.ceil.2, by rcases h with h | h <;> rw [h]; exacts [S.ceil.2, S.ceil.1]⟩, sink,
      ⟨Z, ZY, ⟨ge_next D r1 r2, by rcases h with h | h <;> rw [h]; exacts [r2, r1]⟩, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, fall (S.other D mp) mp.1 lp, fall (S.other D mq) mq.1 lq⟩, above⟩
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, hT⟩
  · exact same (.inl (congrArg Prod.snd e2))
  rcases look_kinds O n8 ht A.no_home S.mem.1 hl with h | ⟨tm, -⟩
  · exact same (.inr (congrArg Prod.snd h))
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · -- a leader off its base column: `i` sees no level
    push Not at home
    obtain ⟨β, o, ho, off⟩ := home
    rcases SevenLastBadInside.gate tm (O.no_wait ht) A.no_home S.mem.1.foll hT with h | ⟨c', hc, cf, Ξ, hS⟩
    · exact same (.inr (congrArg Prod.snd h))
    · exact (fitLoose_no_level tm D.even (D.lead t) v1 mp.1.foll (S.other D mp).symm (row_le ZY lp) ho off hc cf hS).elim
  rcases look_high tm D.even n8 home hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq lp lq r1 with h | ⟨Ξ, h1, ⟨h2, h3⟩, h4, p', q', pq', ⟨mp', mq'⟩, lp', lq'⟩
  · exact same (.inr (congrArg Prod.snd h))
  refine ⟨mem_next D S.mem, U, near, ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, sink, ⟨Ξ, h1.trans ZY, ⟨by rw [e1]; exact h2, h3⟩, p', q', pq', ⟨mem_next D mp', mem_next D mq'⟩, fall (S.other D mp') mp'.1 lp', fall (S.other D mq') mq'.1 lq'⟩, above⟩
  rcases h4 with h4 | h4
  · exact h4.trans S.ceil.1
  · linarith

/-- **The start ends from this state.** -/
theorem ends (S : FitLooseHigh r α c b b' Y l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  obtain ⟨k, ik, hk, -, -⟩ := S.sunk D
  refine alone_ends (V := Y) O hH hN hJ (fun τ => SunkMate r α c Y i τ ∧ (FitLooseHigh r α c b b' Y l l' i τ ∨ LeftBase r α c b' l' τ ∨ LeftBase r α c b l τ)) S.mem.1 hk ik
    (fun τ _ G => G.1.below) (fun τ _ G U tm o io => ?_) (fun τ h G A => ⟨G.1.next D A, ?_⟩) ⟨S.sunk D, .inl S⟩ S.up rim hE
  · rcases G.2 with S | G | G
    · obtain ⟨Z, ZY, ⟨h, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
      intro c' h' Ξ hc cf hS
      obtain ⟨hS, -, -⟩ := one_level tm D.even (D.lead' τ) U.high.1 S.ceil.1 S.mem S.near.1 h io mp.1.foll mq.1.foll pq lp lq ZY hc cf hS
      by_cases po : p = o
      · exact fitLoose_no_service tm D.even (D.lead τ) S.above.2.1 mq.1.foll (fun h => pq (po.trans h.symm)) (row_le ZY lq) hc cf hS
      · exact fitLoose_no_service tm D.even (D.lead τ) S.above.2.1 mp.1.foll po (row_le ZY lp) hc cf hS
    · exact absurd U.inn (not_le.2 G.1)
    · exact fitLoose_blank tm D.even (D.lead τ) G.1
  · rcases G.2 with S | G | G
    · exact S.next O n8 h A
    · exact .inr (.inl (G.next D il' A))
    · exact .inr (.inr (G.next D.symm il A))

end FitLooseHigh

end event

/-! ## 3. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInRest (Past InLess)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInDrift (Primed)
open SevenLastHomeInLure (two_low)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFit (FitLoose FitNoose InFit HomeFit over_or_homeFit)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- Two followers have different colours. -/
def FitLooseHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f'

/-- **All followers of one colour: it cannot occur.**  If a leader is on its base column at `t` with its target strictly inside, and there was no last step since the rest at `s₀`, then its last look saw a service, and a service has two colours among the followers. -/
theorem fitLoose_hues (P : Past r α c b b' l l' s₀ t) (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) : FitLooseHues r α c t := by
  obtain ⟨u, u1, u2, -, S⟩ := P.look D n6 home' inw
  obtain ⟨f, f', hf, hf', hc⟩ := S.two
  have tm := P.team D u1 u2.le
  exact ⟨f, f', D.inner t (inner_of tm hf), D.inner t (inner_of tm hf'), hc⟩

/-- **From `Primed` the start ends in time, if the other leader `l` is above `X` with its target**, and its target is not outside or level.  Every even `n ≥ 8`; nothing is asked of the followers beside `i`, nor of their old targets. -/
theorem fitLoose_high_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : Primed r α c b' l' i X t) (up : X < (plc r α c t l).2 ∧ X < (tgt r α c t l).2)
    (way : offs b (tgt r α c t l).1 ≤ 0 ∨ (tgt r α c t l).2 = (plc r α c t l).2) : False := by
  have D := O.duo
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨p, q, pq, hpq, lp, lq⟩ := two_low tm D n8 V hi
  have rest : tgt r α c t i = plc r α c t i := (D.look hc).1
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  unfold gap at high
  obtain ⟨top, aim, -⟩ := Q
  obtain ⟨c1, c2, c3, c4⟩ := SevenRowGroups.sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) (mem_half.1 hi).2 (mem_half.1 hi).1 (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 < 0 at c1
  change (signalFor w.1.col (plc r α c t) b' X i).2 < X at c2
  change X - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' X i).2 at c3
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 ^ 2 + (X - (signalFor w.1.col (plc r α c t) b' X i).2) ^ 2 = 1 / 9 at c4
  rw [← aim] at c1 c2 c3 c4
  have S : FitLooseHigh r α c b b' X l l' i t :=
    ⟨⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩, ⟨⟨by linarith, c3⟩, o'.le, .inl c1.le⟩,
      ⟨⟨0, 0, le_rfl, le_rfl, by rw [o', neg_zero], by linarith, by norm_num⟩, ⟨_, _, by linarith, by linarith, le_rfl, le_rfl, by rw [neg_sq]; exact c4.le⟩⟩,
      ⟨by linarith, by rw [rest]; linarith⟩, fun j _ hj => sink j hj, ⟨X, le_rfl, ⟨by linarith, by rw [rest]; linarith⟩, p, q, pq, hpq, lp, lq⟩,
      ⟨⟨by linarith [up.1], by linarith [up.2]⟩, o.le, way⟩, up⟩
  exact S.ends O n8 hH hN hJ (fun h => by linarith) hE₂

/-- **What is left of `FitLoose`**, a condition on the state at `t`.  Two followers have different colours, and one of three things holds.
(a) `l` is on its base column, not at the height `X`, its target is on the base column too, and its way goes to the height `X` or through it.
(b) `l` is at `(b, X)` with another target, which is strictly inside or on the base column.
(c) Some follower beside `i` does not rest on its row for `X`. -/
def FitLooseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
    ((offs b (tgt r α c t l).1 = 0 ∧ (((plc r α c t l).2 < X ∧ X ≤ (tgt r α c t l).2) ∨ ((tgt r α c t l).2 ≤ X ∧ X < (plc r α c t l).2))) ∨
      (plc r α c t l = (b, X) ∧ tgt r α c t l ≠ plc r α c t l ∧ offs b (tgt r α c t l).1 ≤ 0) ∨
      ∃ k, i ≠ k ∧ Inner w.1.n (plc r α c t k).1 ∧ (tgt r α c t k ≠ plc r α c t k ∨ (plc r α c t k).2 ≠ rowOf w.1.col X k))

/-- It is a part of `FitLoose`. -/
theorem FitLooseLeft.loose (h : FitLooseLeft r α c b l i X t) : FitLoose r α c b l i X t := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, h1, h2⟩ | h⟩ := h
  · refine .inl fun h' => ?_
    have h' : (plc r α c t l).2 = X := congrArg Prod.snd h'
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith
  · exact .inr (.inl ⟨h1, .inl h2⟩)
  · exact .inr (.inr (.inl h))

/-- **`FitLoose` without the cases closed here is `FitLooseLeft`**: `aim`, `level` are what the first last step gives for `l`. -/
theorem fitLoose_left (home : (plc r α c t l).1 = b) (aim : offs b (tgt r α c t l).1 ≤ 0) (level : offs b (tgt r α c t l).1 < 0 → (plc r α c t l).2 = X)
    (hue : FitLooseHues r α c t) (C : CanFit r α c b l X t) (nh : ¬ (X < (plc r α c t l).2 ∧ X < (tgt r α c t l).2)) (h : FitLoose r α c b l i X t) : FitLooseLeft r α c b l i X t := by
  refine ⟨hue, ?_⟩
  by_cases at_ : plc r α c t l = (b, X)
  · rcases h with h | ⟨h, -⟩ | h | h
    · exact absurd at_ h
    · exact .inr (.inl ⟨at_, h, aim⟩)
    · exact .inr (.inr h)
    · obtain ⟨f, f', hf, hf', hc⟩ := hue
      exact absurd (h f f' hf hf') hc
  have hX : (plc r α c t l).2 ≠ X := fun h => at_ (Prod.ext home h)
  have h0 : offs b (tgt r α c t l).1 = 0 := le_antisymm aim (not_lt.1 fun h => hX (level h))
  refine .inl ⟨h0, ?_⟩
  rcases C with ⟨h1, -⟩ | ⟨-, h1⟩
  · linarith
  rcases lt_or_gt_of_ne hX with h2 | h2
  · exact .inl ⟨h2, h1.resolve_left (not_le.2 h2)⟩
  · exact .inr ⟨not_lt.1 fun h3 => nh ⟨h2, h3⟩, h2⟩

/-- **What is left of `FitNoose`**: `FitLooseLeft` in place of `FitLoose` in case (1), and in both cases two followers have different colours. -/
def FitLooseNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseLeft r α c b l i X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitNoose`. -/
theorem FitLooseNoose.noose (h : FitLooseNoose r α c b b' l l' X t) : FitNoose r α c b b' l l' X t := by
  obtain ⟨-, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.loose⟩) id⟩

/-- **`FitNoose` leads in time to the end of the start, or it is `FitLooseNoose`.** -/
theorem over_or_fitLooseNoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (aim : offs b (tgt r α c t l).1 ≤ 0) (h : FitNoose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ FitLooseNoose r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have hue := fitLoose_hues P D (by omega) home' inw
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  refine .inr ⟨hue, i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C, F⟩ => ⟨ij, Q, C, ?_⟩) id⟩
  exact fitLoose_left home aim (fun h => (P.level D (by omega) home home' h inw).trans h8) hue C
    (fun h => fitLoose_high_ends O n8 hH hN hJ K st first hE hE₂ home home' h1.2.1 V (by rw [ij]; exact hj) h7 Q.1 h (.inl aim)) F

/-! ## 4. The joined statements -/

/-- `InFit` with `FitLooseNoose` in place of `FitNoose`. -/
structure InFitLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InFit r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseNoose r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- `InFit` is a part of `SevenLastHomeInRest.InLess`. -/
theorem fitLoose_less (h : InFit r α c b b' l l' X t) : InLess r α c b b' l l' X t := h.old.old.old.old.old.old.old.old.old.old.old.old.old.old

/-- **`InFit` leads in time to the end of the start, or it is `InFitLoose`.** -/
theorem over_or_inFitLoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InFit r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFitLoose r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  have L := (fitLoose_less h).old.old
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_fitLooseNoose D n8 hF hH hN hJ K st first E1 E3 home home' L.inw L.aim hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeFit` with its second part cut down to `InFitLoose`; `OutRest` is untouched. -/
def HomeFitLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLoose r α c b b' l l' X t)

/-- It is a part of `HomeFit`. -/
theorem HomeFitLoose.fit (h : HomeFitLoose r α c b b' l l' t) : HomeFit r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLoose` for one order of the two leaders.** -/
theorem over_or_homeFitLoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFitLoose r α c b b' l l' t ∨ HomeFitLoose r α c b' b l' l t := by
  rcases over_or_homeFit D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLoose D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFitLoose D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFitLoose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
