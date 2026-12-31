module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallOwnRow

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `CallOwnRowLeft`, `l'` and followers with old targets, a high and a low follower in the half of `l'`

Hub task 8154, after 8131 (`SevenLastHomeOutCallOwnRow.lean`), 8116 (`SevenLastHomeOutCallStraight.lean`) and 8098 (`SevenLastHomeOutCallBelow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of item (1) of the task (followers pending, the target of `l'` straight below) and a part of item (2) (the target of `l'` outside) are settled, the answer there is "over in time";
no item is closed in full, and items (3) and (4) are not touched.

The words of 8131 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target, else it *rests*.
The *own row* of a robot is the row of its colour under `H`; it is at least `3/2` below `H`.

## Results

1. **`CallOwnPendTrio.ends`: over within `J + N + 6` epochs** if `l'` is at its end `(b', H)`, its old target is `Below` its home line (straight below the end, or outside), and three followers `q`, `g`, `k` of the half of `l'` are a `CallOwnPendTrio`.  This is a condition on the state at one time.
   In a `StuckOld` it holds in particular if `q` is on `H` and `g` on its own row, and
   * (A) `k` is on its row, `g` rests, `q` aims above `H - 1`, and `k` aims less than `1` above its row (less `1 - d`, if `q` aims `d > 0` below `H`); or
   * (A') `k` is on its row, `q` aims at `H` or higher, and `g` and `k` aim less than `1` above their rows; or
   * (B) `k` is on `H`, and all three rest.

   **Every other robot may be pending, with any target**: `l`, all followers of its half, and the other followers of the half of `l'`.  The colours are arbitrary, and the leaders may be `Apart`.
2. **`callOwnPendLeft_of`: a smaller residual.**  `CallOwnPendLeft` is `CallOwnRowLeft` of 8131 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `CallOwnPendShut.ends`.  It is a condition on one state.  **`over_or_homeCallOwnPend`** is the reduction of case B to it.
3. **`CallOwnPendLeft.three`: the residual with `l'` pending, spelt out** for any three followers of the half of `l'`, one on `H` and one on its row.
4. **`CallOwnPendLeft.single`, `CallOwnPendLeft.sinks`: exactly one pending follower `p`.**  Then one of these holds:
   * the other followers of the half of `l'` are all on `H`, or all on their rows; if they are all on their rows and `p` is of this half and on `H`, then `p` aims at `H - 1` or lower;
   * this half is `p`, a follower on `H` and one on its row (so `n = 8`, a count by hand; the theorem says that there is no fourth follower), and `p` is on `H` or aims `1` or more above its row.

## Why

* **The half of `l'` gets no signal**, since `l'` is never inside.  So a follower of this half that looks stays, or it reads a final phase (`callOwnPend_look`, from `callBelow_foll` of 8098).
* **No final phase fits `q` and a low follower** (`callOwnPend_clash`).  Who is within `1/4` of a row under `X` is `5/4` or more below `X`; so `q` gives `X ≥ H + 5/4 - θ`.  A follower within `1/4` of its own row under `X` is at `X - H`, up to `1/4`, above its row under `H`; so it is `1 - θ` or more above it, and `g` and `k` are not.
  `q` and `k` see `g`, and `g` sees `q` and `k`.
* **In (B) `g` has only high followers to look at** (`callOwnPend_between`).  `q` and `k` have one height, so one colour; off their row both would be the closest one of this colour to the same leader.  So they are on their row under `X`, which is `H`, and `X - H` is an integer and `1/2`.  Then every row under `X` is an integer below or above `H`, and `g` is not within `1/4` of one.
* **So `q`, `g` and `k` stay whenever they look** (`CallOwnPendTrio.next`), whatever the others do.
* **After `l'` has left it has no good view** (`CallOwnPendTrio.blind`).  It is outside; or it is on its base column at a height `m < H`.  There a service has the level `m`, and `q` is above `m`, or `q` is near `H` and `g` is neither on `m` nor on its row under `m`; and no final phase fits.  A bad look keeps `l'` where it is or takes it further out or down.
* **It is never a homecoming**, since `q` stays above `g`.  So `blind_over` of `SevenLastHomeAlone.lean` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Trio* is `S : CallOwnPendTrio` at `t`; *Gone* is `G : CallOwnPendGone` at `t`; *Side* is `z` (`l'` is not inside at `t`); *Left* is `h : CallOwnPendLeft` at `t`; *Old target* is `hz` (the target of `l'` is not its end); *Only* is `only` (no follower but `p` is pending).
`hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callOwnPend_top` | `ha` (`a` is a colour of the team), `h` (`x` is within `1/4` of its row under `X`) | PROVED: `x + 5/4 ≤ X` |
| `callOwnPend_clash` | `ha`, `h` (the same), `hx` (`x` is at `H - θ` or higher), `hf` (`f` is within `1/4` of its row under `X`), `lo` (`f` is less than `1 - θ` over its row under `H`) | PROVED: contradiction |
| `CallOwnPendTrio.no_home` | Trio, Duo | PROVED: no homecoming |
| `callOwnPend_look` | Open, Now, `hi` (`i` is a follower of the half of `l'`), Side, `hl` (it looks) | PROVED: it stays, or it reads a final phase |
| `callOwnPend_between` | Duo, `hq`, `hk` (`q`, `k` are of the half of `l'`), `kq`, `qg`, `kg` (three robots), `qH`, `kH` (they are on `H`), `gR` (`g` is on its row), `V` (`g` reads a final phase) | PROVED: contradiction |
| `CallOwnPendTrio.still` | Trio, Open, Now, Side, `hi` (`i` is one of the three), `hl` (it looks) | PROVED: it stays |
| `callOwnPend_keep` | Duo, `cv` (`P` holds between two heights if it holds at both), `h` (place and target), `st` (the robot stays when it looks) | PROVED: the same at `t + 1` |
| **`CallOwnPendTrio.next`** | Trio, Open, Now, Side | PROVED: Trio at `t + 1` |
| `CallOwnPendGone.side` | Gone | PROVED: Side |
| **`CallOwnPendTrio.blind`** | Trio, Duo, Gone | PROVED: `l'` has no good view |
| `CallOwnPendTrio.gone` | Trio, Duo, Gone | PROVED: Gone at `t + 1` |
| `CallOwnPendTrio.gone_ends` | Trio and Gone at `s`, Open, Low, `hE` (`1 + (J + (N + 2 + 1) + 1)`) | PROVED: contradiction |
| **`CallOwnPendTrio.ends`** | Trio at `s`, `en` (`l'` is at its end), `z` (its target is `Below`), Open, Low, `hE` (`1 + (1 + (J + (N + 2 + 1) + 1))`) | PROVED: contradiction |
| **`CallOwnPendShut.ends`** | `S : CallOwnPendShut` at `t`, `en`, Open, Low, `hE` (the same) | PROVED: contradiction |
| `CallOwnPendLeft.symm` | Left | PROVED: the same with the two leaders exchanged |
| `CallOwnPendLeft.stuck` | Left | PROVED: `StuckOld` |
| **`callOwnPendLeft_of`** | Open, Eight, Low, `h : StuckOld` at `t`, `hE` (`callOwnPendEpochs`) | PROVED: Left at `t` |
| `CallOwnPendLeft.aim` | Left, Old target | PROVED: the target of `l'` is `Below` its home line |
| **`CallOwnPendLeft.three`** | Left, Old target, `hq`, `hg`, `hk` (followers of the half of `l'`), `kq`, `kg` (`k` is another one), `qH` (`q` is on `H`), `gR` (`g` is on its row) | PROVED: result 3 |
| **`CallOwnPendLeft.single`** | Left, Open, Eight, Old target, Only, `hq`, `hg`, `qp`, `gp` (`q`, `g` are of this half and not `p`), `qH`, `gR` | PROVED: `p` is of this half, there is no fourth one, and `p` is on `H` or aims `1` or more above its row |
| **`CallOwnPendLeft.sinks`** | Left, Open, Eight, Old target, Only, `hp` (`p` is of the half of `l'`), `pH` (it is on `H`), `rows` (the others of this half are on their rows) | PROVED: `p` aims at `H - 1` or lower |
| **`over_or_homeCallOwnPend`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callOwnPendEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallOwnPend` up to `T₁` for one of the two leaders |
| `CallOwnPendHigh`, `CallOwnPendLow`, `CallOwnPendOver`, `CallOwnPendTrio`, `CallOwnPendGone`, `CallOwnPendShut`, `callOwnPendEpochs`, `CallOwnPendLeft`, `HomeCallOwnPend` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **Item (1), `CallReady` with a pending follower, the target of `l'` straight below its end**, open if
  * all followers of the half of `l'` are on their rows, or all are on `H` (with the leaders `Apart`, or a follower that aims above `H + 1/4`, or a pending follower in this half, as in 8079); or
  * some are on `H` and some on their rows, but no three of them are a `CallOwnPendTrio`; `CallOwnPendLeft.three` gives what follows for any three of them.  For instance every follower of this half on `H` aims at `H - 1` or lower, or every one on its row aims `1` or more above it.

  **With exactly one pending follower `p`** these are: `p` is of the half of `l` and the half of `l'` is wholly on `H` or wholly on its rows; `p` is of the half of `l'` and the others of this half are wholly on `H`; the others are wholly on their rows, and `p` is on its row or aims at `H - 1` or lower;
  and `n = 8`, the half of `l'` is `p`, one follower on `H` and one on its row, and `p` is on `H` or aims `1` or more above its row.
* **Item (2), the same with the target of `l'` outside** (`CallBelowLeft.outside` of 8098): the states of result 1 are taken out here too; the rest is open: no follower of the half of `l'` is high, or one is, but no follower of the half of `l` has the colour of `l` and no two of the half of `l'` are in the band from `H` to `H + 1/4`; in both cases if there is no `CallOwnPendTrio`.
* **Item (3), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallOwnPendLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (4)**: no admitted run is shown to reach `CallOwnPendLeft` or `CallOwnRowLeft`, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8079; so it is not shown that `HomeCallOwnPend` is strictly smaller than `HomeCallOwnRow`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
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


namespace SevenLastHomeOutCallOwnPend

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (At apart)
open SevenLastHomeOutHalfway (InHalf)
open SevenLastHomeOutSkewed (foll_ne)
open SevenLastHomeOutHalf (rowOf_sub)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutSwing (own_not look_first rest_from const_from)
open SevenLastHomeOutSoon (StuckOld fullEpochs)
open SevenLastHomeOutStale (half_or)
open SevenLastHomeOutAjar (third_in climbMoves)
open SevenLastHomeOutCallOpen (callOpen_ge callOpen_gt callOpen_lt)
open SevenLastHomeOutCallBelow (callBelow_foll callBelow_side)
open SevenLastHomeOutCallStraight (callStraight_hue)
open SevenLastHomeOutCallOwnRow

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X x θ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i k p q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ} {a : Fin w.1.m}

/-! ## 1. Three followers of the half of `l'` -/

/-- Place and target of `f` are at `H - θ` or higher. -/
def CallOwnPendHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c H θ : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := H - θ ≤ (plc r α c t f).2 ∧ H - θ ≤ (tgt r α c t f).2

/-- Place and target of `f` are less than `1 - θ` above its own row under `H`. -/
def CallOwnPendLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c H θ : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  (plc r α c t f).2 < rowOf w.1.col H f + 1 - θ ∧ (tgt r α c t f).2 < rowOf w.1.col H f + 1 - θ

/-- Place and target of `f` are not below its own row under `H`. -/
def CallOwnPendOver (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := rowOf w.1.col H f ≤ (plc r α c t f).2 ∧ rowOf w.1.col H f ≤ (tgt r α c t f).2

/-- **Three followers of the half of `l'` that no final phase fits**: `q` is high and `g` is low; and `k` is low too, or `q` and `k` rest on `H` and `g` rests on its row.  If `θ > 0`, that is if `q` may be below `H`, then `g` is not below its row.
Nothing is asked of the other robots. -/
structure CallOwnPendTrio (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H θ : ℝ) (q g k : Fin w.1.n) (t : ℕ) : Prop where
  half : InHalf r α c b' q ∧ InHalf r α c b' g ∧ InHalf r α c b' k
  ne : k ≠ q ∧ k ≠ g
  high : CallOwnPendHigh r α c H θ t q
  low : CallOwnPendLow r α c H θ t g
  firm : θ ≤ 0 ∨ CallOwnPendOver r α c H t g
  third : CallOwnPendLow r α c H θ t k ∨ (At r α c H t q ∧ At r α c H t k ∧ At r α c (rowOf w.1.col H g) t g)

/-- A place within `1/4` of a row is at least `5/4` below the level of this row. -/
theorem callOwnPend_top (ha : a ∈ palette w.1.col) (h : |x - row X (rk (palette w.1.col) a)| ≤ 1 / 4) : x + 5 / 4 ≤ X := by
  have h1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
  have h2 := (abs_le.1 h).2
  unfold row at h2
  linarith

/-- **No level fits**: `x` near a row under `X` and not below `H - θ`, and `f` near its own row under `X` and less than `1 - θ` over its row under `H`. -/
theorem callOwnPend_clash (ha : a ∈ palette w.1.col) (h : |x - row X (rk (palette w.1.col) a)| ≤ 1 / 4) (hx : H - θ ≤ x) (hf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4)
    (lo : (plc r α c t f).2 < rowOf w.1.col H f + 1 - θ) : False := by
  have h1 := callOwnPend_top ha h
  have h2 := (abs_le.1 hf).1
  have h3 := rowOf_sub (w := w) X H f
  unfold gap at h2
  linarith

/-- `q` stays above `g`, so it is no homecoming. -/
theorem CallOwnPendTrio.no_home (S : CallOwnPendTrio r α c b' H θ q g k t) (D : Duo r α c e b b' l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hf, -⟩
  have h1 := hf q (D.inner t S.half.1.1)
  have h2 := hf g (D.inner t S.half.2.1.1)
  have h3 := S.high.1
  have h4 := S.low.1
  have h5 := rowOf_le w.1.col H g
  linarith

/-- **A look of a follower of the half of `l'` while `l'` is not inside**: it stays, or it reads a final phase. -/
theorem callOwnPend_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : InHalf r α c b' i) (z : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a X, Views w.1.col (plc r α c t) i a X := by
  have D := O.duo
  rcases z.eq_or_lt with z | z
  · have en : plc r α c t l' = (b', (plc r α c t l').2) := Prod.ext (offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm)) rfl
    exact (callBelow_foll O ht en hi.1 hi.2 hl).imp id fun ⟨a, X, V, _⟩ => ⟨a, X, V⟩
  · exact .inl (SevenLastInsideOld.out_still O ht (D.inner t hi.1) (D.look hl).2.2 (D.lead' t) z)

/-- **`g` between two followers that rest on `H` reads no final phase**: they have one colour, are on their row, and then every row is `1/2` or more away from `g`. -/
theorem callOwnPend_between (D : Duo r α c e b b' l l') (hq : InHalf r α c b' q) (hk : InHalf r α c b' k) (kq : k ≠ q) (qg : q ≠ g) (kg : k ≠ g)
    (qH : (plc r α c t q).2 = H) (kH : (plc r α c t k).2 = H) (gR : (plc r α c t g).2 = rowOf w.1.col H g) (V : Views w.1.col (plc r α c t) g a X) : False := by
  obtain ⟨q1, q2⟩ := V.others q qg (D.inner t hq.1).foll
  obtain ⟨k1, k2⟩ := V.others k kg (D.inner t hk.1).foll
  have eq : w.1.col q = w.1.col k := by
    refine callStraight_hue (X := X) (mem_palette _ q) (mem_palette _ k) ?_
    have a1 := abs_le.1 q1
    have a2 := abs_le.1 k1
    unfold gap rowOf at a1 a2
    rw [qH] at a1; rw [kH] at a2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have same : gap w.1.col (plc r α c t) X k = gap w.1.col (plc r α c t) X q := by unfold gap rowOf; rw [qH, kH, eq]
  have z : gap w.1.col (plc r α c t) X q = 0 := by
    by_contra ne
    obtain ⟨β, p, hp, -, h1, cl, -⟩ := q2 ne
    obtain ⟨β', p', hp', -, h1', cl', -⟩ := k2 (by rw [same]; exact ne)
    rw [same] at h1'
    have c1 := cl k kg (D.inner t hk.1).foll eq.symm
    have c2 := cl' q qg (D.inner t hq.1).foll eq
    rw [D.column t hq.1, D.column t hk.1] at c1 c2
    have hβ : β = β' := by
      rcases callBelow_side D hq.1 hq.2 hp h1 with ⟨v, h, -⟩ | ⟨v, h, -⟩ <;> rcases callBelow_side D hk.1 hk.2 hp' h1' with ⟨v', h', -⟩ | ⟨v', h', -⟩
      · exact h.trans h'.symm
      · linarith
      · linarith
      · exact h.trans h'.symm
    subst hβ
    exact apart D hq.1 hk.1 kq.symm ((D.third hp).imp And.left And.left) (le_antisymm c1 c2)
  have own := abs_le.1 V.own.1
  unfold gap rowOf row at z
  rw [qH] at z
  rw [gR] at own
  unfold rowOf row at own
  obtain ⟨o1, o2⟩ := own
  generalize rk (palette w.1.col) (w.1.col q) = n₁ at z
  generalize rk (palette w.1.col) (w.1.col g) = n₂ at o1 o2
  generalize rk (palette w.1.col) a = n₃ at o1 o2
  have h1 : (n₃ : ℝ) < n₁ + n₂ + 1 := by linarith
  have h2 : (n₁ + n₂ : ℝ) < n₃ := by linarith
  have h1 : n₃ < n₁ + n₂ + 1 := by exact_mod_cast h1
  have h2 : n₁ + n₂ < n₃ := by exact_mod_cast h2
  omega

/-- **Each of the three stays when it looks**, while `l'` is not inside. -/
theorem CallOwnPendTrio.still (S : CallOwnPendTrio r α c b' H θ q g k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (z : 0 ≤ offs b' (plc r α c t l').1) (hi : i = q ∨ i = g ∨ i = k)
    (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨hq, hg, hk⟩ := S.half
  have qg : q ≠ g := by
    rintro rfl
    linarith [S.high.1, S.low.1, rowOf_le w.1.col H q]
  have ff : ∀ {f}, InHalf r α c b' f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf.1).foll
  rcases hi with rfl | rfl | rfl
  · refine (callOwnPend_look O ht hq z hl).resolve_right fun ⟨a, X, V⟩ => ?_
    exact callOwnPend_clash V.mem V.own.1 S.high.1 (V.others g qg.symm (ff hg)).1 S.low.1
  · refine (callOwnPend_look O ht hg z hl).resolve_right fun ⟨a, X, V⟩ => ?_
    rcases S.third with h | ⟨h1, h2, h3⟩
    · exact callOwnPend_clash (mem_palette _ q) (V.others q qg (ff hq)).1 S.high.1 (V.others k S.ne.2 (ff hk)).1 h.1
    · exact callOwnPend_between D hq hk S.ne.1 qg S.ne.2 h1.1 h2.1 h3.1 V
  · refine (callOwnPend_look O ht hk z hl).resolve_right fun ⟨a, X, V⟩ => ?_
    exact callOwnPend_clash (mem_palette _ q) (V.others q S.ne.1.symm (ff hq)).1 S.high.1 (V.others g S.ne.2.symm (ff hg)).1 S.low.1

/-- What place and target of a robot share lasts, if the robot stays when it looks and the condition lasts on the way between two heights. -/
theorem callOwnPend_keep (D : Duo r α c e b b' l l') {P : ℝ → Prop} (cv : ∀ x y β : ℝ, P x → P y → 0 ≤ β → β ≤ 1 → P (x + β * (y - x))) (h : P (plc r α c t i).2 ∧ P (tgt r α c t i).2)
    (st : r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) : P (plc r α c (t + 1) i).2 ∧ P (tgt r α c (t + 1) i).2 := by
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨cv _ _ β h.1 h.2 b0 b1, h.2⟩
  · rw [e1, st hl]; exact ⟨h.1, h.1⟩

/-- **One event keeps the three**, while `l'` is not inside, whatever the other robots do. -/
theorem CallOwnPendTrio.next (S : CallOwnPendTrio r α c b' H θ q g k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (z : 0 ≤ offs b' (plc r α c t l').1) :
    CallOwnPendTrio r α c b' H θ q g k (t + 1) := by
  have D := O.duo
  have sq := S.still O ht z (i := q) (.inl rfl)
  have sg := S.still O ht z (i := g) (.inr (.inl rfl))
  have sk := S.still O ht z (i := k) (.inr (.inr rfl))
  have ge : ∀ m : ℝ, ∀ x y β : ℝ, m ≤ x → m ≤ y → 0 ≤ β → β ≤ 1 → m ≤ x + β * (y - x) := fun m x y β h1 h2 b0 b1 => callOpen_ge h1 h2 b0 b1
  have lt : ∀ m : ℝ, ∀ x y β : ℝ, x < m → y < m → 0 ≤ β → β ≤ 1 → x + β * (y - x) < m := fun m x y β h1 h2 b0 b1 => callOpen_lt h1 h2 b0 b1
  have eq : ∀ m : ℝ, ∀ x y β : ℝ, x = m → y = m → 0 ≤ β → β ≤ 1 → x + β * (y - x) = m := fun m x y β h1 h2 _ _ => by rw [h1, h2]; ring
  exact ⟨S.half, S.ne, callOwnPend_keep D (P := fun y => H - θ ≤ y) (ge _) S.high sq, callOwnPend_keep D (P := fun y => y < rowOf w.1.col H g + 1 - θ) (lt _) S.low sg,
    S.firm.imp id fun h => callOwnPend_keep D (P := fun y => rowOf w.1.col H g ≤ y) (ge _) h sg,
    S.third.imp (fun h => callOwnPend_keep D (P := fun y => y < rowOf w.1.col H k + 1 - θ) (lt _) h sk) fun h =>
      ⟨callOwnPend_keep D (P := fun y => y = H) (eq _) h.1 sq, callOwnPend_keep D (P := fun y => y = H) (eq _) h.2.1 sk, callOwnPend_keep D (P := fun y => y = rowOf w.1.col H g) (eq _) h.2.2 sg⟩⟩

/-! ## 2. After `l'` has left -/

/-- **`l'` has left its end `(b', H)`**: it is outside, place and target; or it is not inside and below `H`, place and target. -/
def CallOwnPendGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∨
    ((0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∧ (plc r α c t l').2 < H ∧ (tgt r α c t l').2 < H)

theorem CallOwnPendGone.side (h : CallOwnPendGone r α c b' H l' t) : 0 ≤ offs b' (plc r α c t l').1 := h.elim (fun h => h.1.le) fun h => h.1.1

/-- **Then `l'` has no good view.** -/
theorem CallOwnPendTrio.blind (S : CallOwnPendTrio r α c b' H θ q g k t) (D : Duo r α c e b b' l l') (G : CallOwnPendGone r α c b' H l' t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  rcases G with G | ⟨G, m, -⟩
  · exact absurd G.1 (not_lt.2 z')
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' G.1).trans (offs_base D.b0').symm)
  obtain ⟨hq, hg, -⟩ := S.half
  have hi := S.high.1
  have lo := S.low.1
  have rg := rowOf_le w.1.col H g
  obtain ⟨a, -, -, X, hI | hI⟩ := hS
  · obtain ⟨top, -⟩ := SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) home'
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
    have two : ∀ f, InHalf r α c b' f → (plc r α c t f).2 = X ∨ (plc r α c t f).2 = rowOf w.1.col X f := fun f hf => by
      rcases (Sv.foll f (D.inner t hf.1).foll).2 with h | ⟨-, -, -, γ, p, hp, op, hs, -⟩
      · exact h.2
      exfalso
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [D.column t hf.1] at op
        exact own_not D hf.1 op hf.2
      · exact SevenMixed.sig_off hp.1 (tm.onCol (D.inner t hf.1).foll) op (D.inner t hf.1).foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _) ((congrArg Prod.fst hs).symm.trans home')
    have qX : (plc r α c t q).2 ≤ X := by
      rcases two q hq with h | h
      · exact h.le
      · linarith [rowOf_le w.1.col X q]
    rcases S.firm with th | ov
    · linarith
    rcases two g hg with h | h
    · linarith
    · linarith [rowOf_sub (w := w) X H g, ov.1]
  · have near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun f hf => by
      have := SevenSeenInside.final_near hI (D.inner t hf) (foll_ne D hf).2
      rwa [SevenSeenOver.lev_gap] at this
    exact callOwnPend_clash (mem_palette _ q) (near q hq.1) hi (near g hg.1) lo

/-- **One event keeps `l'` where it has gone.** -/
theorem CallOwnPendTrio.gone (S : CallOwnPendTrio r α c b' H θ q g k t) (D : Duo r α c e b b' l l') (G : CallOwnPendGone r α c b' H l' t) : CallOwnPendGone r α c b' H l' (t + 1) := by
  unfold CallOwnPendGone
  rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have o2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rw [e2, o, o2]
    exact G.imp (fun h => ⟨callOpen_gt h.1 h.2 c0 c1, h.2⟩) fun h => ⟨⟨callOpen_ge h.1.1 h.1.2 c0 c1, h.1.2⟩, callOpen_lt h.2.1 h.2.2 c0 c1, h.2.2⟩
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.no_home D, S.blind D G⟩
    rw [e1]
    exact G.imp (fun h => ⟨h.1, (lt_min (by norm_num) h.1).trans_le m1⟩) fun h => ⟨⟨h.1.1, (le_min (by norm_num) h.1.1).trans m1⟩, h.2.1, m2.trans_lt h.2.1⟩

/-- **From such a state the start is over in time**: `l'` is blind for ever, beside a follower that comes to rest. -/
theorem CallOwnPendTrio.gone_ends (S : CallOwnPendTrio r α c b' H θ q g k s) (G : CallOwnPendGone r α c b' H l' s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have s1 := E.1
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallOwnPendTrio r α c b' H θ q g k τ ∧ CallOwnPendGone r α c b' H l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, G⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      exact ⟨i1.next O (by omega) i2.side, i1.gone D i2⟩
  have rest := rest_from D E (i := q) (v := T) fun τ a1 a2 hl => (run τ a1 a2.le).1.still O a2.le (run τ a1 a2.le).2.side (.inl rfl) hl
  have con := const_from D (u := u) (v := T) fun τ a1 a2 => rest τ (hu.trans a1) a2
  exact SevenLastHomeAlone.blind_over (g := q) (y := (plc r α c u q).2) O hB hN hJ S.half.1.1 (fun τ a1 a2 => (run τ (by omega) a2).1.no_home D)
    (fun τ a1 a2 _ => (run τ (by omega) a2).1.blind D (run τ (by omega) a2).2) (fun τ a1 a2 => by rw [rest τ (hu.trans a1) a2, con τ a1 a2]; exact ⟨rfl, rfl⟩) hE

/-! ## 3. From the end of `l'` -/

/-- **`l'` at its end `(b', H)` with an old target `Below` its home line, straight below or outside, and three followers of its half as above: over in time**, whatever the other robots do. -/
theorem CallOwnPendTrio.ends (S : CallOwnPendTrio r α c b' H θ q g k s) (en : plc r α c s l' = (b', H)) (z : Below b' H (tgt r α c s l')) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := look_first D E l'
  have ne : tgt r α c s l' ≠ (b', H) := fun h => by
    have := z.lt (by rw [h]; exact offs_base D.b0')
    rw [h] at this
    exact lt_irrefl _ this
  have o0 : offs b' (b', H).1 = 0 := offs_base D.b0'
  have run : ∀ τ, s ≤ τ → τ ≤ v → CallOwnPendTrio r α c b' H θ q g k τ ∧ ((plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = tgt r α c s l') ∨ CallOwnPendGone r α c b' H l' τ) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, .inl ⟨en, rfl⟩⟩
    | succ τ hτ ih =>
      intro hv
      have tT : τ ≤ T := by omega
      obtain ⟨i, ⟨i1, i2⟩ | i1⟩ := ih (by omega)
      swap
      · exact ⟨i.next O tT i1.side, .inr (i.gone D i1)⟩
      refine ⟨i.next O tT (by rw [i1, o0]), ?_⟩
      rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨-, e0, -, -⟩
      swap
      · rw [i1, i2] at e0
        exact absurd e0 ne
      rcases c0.eq_or_lt with rfl | c0
      · exact .inl ⟨by rw [e1, SevenRowGroups.part_zero, i1], e2.trans i2⟩
      right
      have o : offs b' (plc r α c (τ + 1) l').1 = γ * offs b' (tgt r α c s l').1 := by
        rw [e1]; refine (offs_mix D.b0' _ _ _).trans ?_
        rw [i1, i2, o0]; ring
      have o2 : (plc r α c (τ + 1) l').2 = H + γ * ((tgt r α c s l').2 - H) := by rw [e1, i1, i2]; rfl
      unfold CallOwnPendGone
      rw [e2, i2, o, o2]
      rcases z.1.eq_or_lt with z0 | z0
      · have lt := z.lt z0.symm
        exact .inr ⟨⟨mul_nonneg c0.le z.1, z.1⟩, by nlinarith, lt⟩
      · exact .inl ⟨mul_pos c0 z0, z0⟩
  obtain ⟨i, ⟨h, -⟩ | h⟩ := run v v1 le_rfl
  · exact ne (v3.symm.trans h)
  · exact i.gone_ends h O hB hN hJ (epochs_earlier (by omega) hE)

/-! ## 4. The states that are taken out, and the residual -/

/-- **What is taken out of `CallOwnRowLeft`, for a leader `l'`**: its target is `Below` its home line, and there are three followers of its half as in `CallOwnPendTrio`.  Every other robot may be pending, with any target. -/
structure CallOwnPendShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  aim : Below b' H (tgt r α c t l')
  trio : ∃ θ q g k, CallOwnPendTrio r α c b' H θ q g k t

/-- **From these states the start is over in time.** -/
theorem CallOwnPendShut.ends (S : CallOwnPendShut r α c b' l' H t) (en : plc r α c t l' = (b', H)) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T) : False := by
  obtain ⟨θ, q, g, k, h⟩ := S.trio
  exact h.ends en S.aim O hB hN hJ hE

/-- The epochs that suffice. -/
def callOwnPendEpochs (J N S m : ℕ) : ℕ := callOwnRowEpochs J N S m + (1 + (1 + (J + (N + 2 + 1) + 1)))

/-- **What is left of `CallOwnRowLeft`**: neither leader is `CallOwnPendShut`. -/
structure CallOwnPendLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallOwnRowLeft r α c b b' l l' H t
  not_right : ¬ CallOwnPendShut r α c b' l' H t
  not_left : ¬ CallOwnPendShut r α c b l H t

theorem CallOwnPendLeft.symm (h : CallOwnPendLeft r α c b b' l l' H t) : CallOwnPendLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

theorem CallOwnPendLeft.stuck (h : CallOwnPendLeft r α c b b' l l' H t) : StuckOld r α c b b' l l' H t := h.left.left.left.left.left.stuck

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallOwnPendLeft`.** -/
theorem callOwnPendLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callOwnPendEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallOwnPendLeft r α c b b' l l' H t := by
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨callOwnRowLeft_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _)), fun S => S.ends h.home.2 O hB hN hJ hE', fun S => S.ends h.home.1 O.symm hB.symm hN hJ hE'⟩

/-- An old target of a leader in `StuckOld` is `Below` its home line. -/
theorem CallOwnPendLeft.aim (h : CallOwnPendLeft r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) : Below b' H (tgt r α c t l') := (h.stuck.lead'.resolve_left hz).1.1

/-- **What is left with `l'` pending, for three followers `q`, `g`, `k` of its half**, `q` on `H` and `g` on its row:
* if `k` is on its row, and `g` rests: `q` aims at `H - 1` or lower, or `k` aims `1` or more above its row (less the way that `q` aims below `H`);
* if `k` is on its row, and `q` aims at `H` or higher: `g` or `k` aims `1` or more above its row;
* if `k` is on `H`, one of the three is pending. -/
theorem CallOwnPendLeft.three (h : CallOwnPendLeft r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) (hq : InHalf r α c b' q) (hg : InHalf r α c b' g) (hk : InHalf r α c b' k)
    (kq : k ≠ q) (kg : k ≠ g) (qH : (plc r α c t q).2 = H) (gR : (plc r α c t g).2 = rowOf w.1.col H g) :
    ((plc r α c t k).2 = rowOf w.1.col H k → tgt r α c t g = plc r α c t g → (tgt r α c t q).2 ≤ H - 1 ∨ rowOf w.1.col H k + 1 + min 0 ((tgt r α c t q).2 - H) ≤ (tgt r α c t k).2) ∧
      ((plc r α c t k).2 = rowOf w.1.col H k → H ≤ (tgt r α c t q).2 → rowOf w.1.col H g + 1 ≤ (tgt r α c t g).2 ∨ rowOf w.1.col H k + 1 ≤ (tgt r α c t k).2) ∧
        ((plc r α c t k).2 = H → tgt r α c t q ≠ plc r α c t q ∨ tgt r α c t g ≠ plc r α c t g ∨ tgt r α c t k ≠ plc r α c t k) := by
  have no : ∀ θ, ¬ CallOwnPendTrio r α c b' H θ q g k t := fun θ S => h.not_right ⟨h.aim hz, θ, q, g, k, S⟩
  refine ⟨fun kR rest => ?_, fun kR up => ?_, fun kH => ?_⟩
  · by_contra k'
    push Not at k'
    obtain ⟨h1, h2⟩ := k'
    have m0 := min_le_left (0 : ℝ) ((tgt r α c t q).2 - H)
    have m1 := min_le_right (0 : ℝ) ((tgt r α c t q).2 - H)
    have m2 : -1 < min (0 : ℝ) ((tgt r α c t q).2 - H) := lt_min (by norm_num) (by linarith)
    exact no (-min 0 ((tgt r α c t q).2 - H)) ⟨⟨hq, hg, hk⟩, ⟨kq, kg⟩, ⟨by rw [qH]; linarith, by linarith⟩, ⟨by rw [gR]; linarith, by rw [rest, gR]; linarith⟩, .inr ⟨gR.ge, by rw [rest]; exact gR.ge⟩,
      .inl ⟨by rw [kR]; linarith, by linarith⟩⟩
  · by_contra k'
    push Not at k'
    obtain ⟨h1, h2⟩ := k'
    exact no 0 ⟨⟨hq, hg, hk⟩, ⟨kq, kg⟩, ⟨by rw [qH]; linarith, by linarith⟩, ⟨by rw [gR]; linarith, by linarith⟩, .inl le_rfl, .inl ⟨by rw [kR]; linarith, by linarith⟩⟩
  · by_contra k'
    push Not at k'
    obtain ⟨h1, h2, h3⟩ := k'
    exact no 0 ⟨⟨hq, hg, hk⟩, ⟨kq, kg⟩, ⟨by rw [qH]; linarith, by rw [h1, qH]; linarith⟩, ⟨by rw [gR]; linarith, by rw [h2, gR]; linarith⟩, .inl le_rfl,
      .inr ⟨⟨qH, by rw [h1]; exact qH⟩, ⟨kH, by rw [h3]; exact kH⟩, ⟨gR, by rw [h2]; exact gR⟩⟩⟩

/-- **Exactly one pending follower `p`, `l'` pending**: if two other followers `q`, `g` of the half of `l'` are on `H` and on the own row, then `p` is the third and last follower of this half, so `n = 8`; and `p` is on `H`, or it aims `1` or more above its row. -/
theorem CallOwnPendLeft.single (h : CallOwnPendLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (only : ∀ f, Fo r α c f → f ≠ p → tgt r α c t f = plc r α c t f)
    (hq : InHalf r α c b' q) (hg : InHalf r α c b' g) (qp : q ≠ p) (gp : g ≠ p) (qH : (plc r α c t q).2 = H) (gR : (plc r α c t g).2 = rowOf w.1.col H g) :
    InHalf r α c b' p ∧ (∀ k, InHalf r α c b' k → k = q ∨ k = g ∨ k = p) ∧ ((plc r α c t p).2 = H ∨ rowOf w.1.col H p + 1 ≤ (tgt r α c t p).2) := by
  have rq := only q hq.1 qp
  have rg := only g hg.1 gp
  have last : ∀ k, InHalf r α c b' k → k ≠ q → k ≠ g → k = p := fun k hk kq kg => by
    by_contra kp
    have rk := only k hk.1 kp
    obtain ⟨h1, -, h3⟩ := h.three hz hq hg hk kq kg qH gR
    rcases h.stuck.rows k hk.1 with kH | kR
    · rcases h3 kH with h | h | h
      exacts [h rq, h rg, h rk]
    · rcases h1 kR rg with h | h
      · rw [rq, qH] at h; linarith
      · rw [rq, qH, rk, kR, sub_self, min_self] at h; linarith
  obtain ⟨k, hk, kq, kg⟩ := third_in O.duo.symm n8 q g
  obtain rfl := last k hk kq kg
  refine ⟨hk, fun j hj => ?_, ?_⟩
  · by_cases j1 : j = q
    · exact .inl j1
    by_cases j2 : j = g
    · exact .inr (.inl j2)
    exact .inr (.inr (last j hj j1 j2))
  · refine (h.stuck.rows k hk.1).imp id fun kR => ?_
    rcases (h.three hz hq hg hk kq kg qH gR).1 kR rg with h | h
    · rw [rq, qH] at h; linarith
    · rwa [rq, qH, sub_self, min_self, add_zero] at h

/-- **The same with `p` on `H` and all other followers of the half of `l'` on their rows**: `p` aims at `H - 1` or lower. -/
theorem CallOwnPendLeft.sinks (h : CallOwnPendLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hz : tgt r α c t l' ≠ (b', H)) (only : ∀ f, Fo r α c f → f ≠ p → tgt r α c t f = plc r α c t f)
    (hp : InHalf r α c b' p) (pH : (plc r α c t p).2 = H) (rows : ∀ f, InHalf r α c b' f → f ≠ p → (plc r α c t f).2 = rowOf w.1.col H f) : (tgt r α c t p).2 ≤ H - 1 := by
  obtain ⟨g, hg, gp, -⟩ := third_in O.duo.symm n8 p p
  obtain ⟨k, hk, kp, kg⟩ := third_in O.duo.symm n8 p g
  rcases (h.three hz hp hg hk kp kg pH (rows g hg gp)).1 (rows k hk kp) (only g hg.1 gp) with h | h
  · exact h
  · rw [only k hk.1 kp, rows k hk kp] at h
    have := (min_le_iff.1 (by linarith : min (0 : ℝ) ((tgt r α c t p).2 - H) ≤ -1)).resolve_left (by norm_num)
    linarith

/-- **The residual for case B**: `HomeCallOwnRow` of 8131, and every `StuckOld` up to `T₁` is `CallOwnPendLeft`. -/
structure HomeCallOwnPend (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallOwnRow r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallOwnPendLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallOwnPend`** for one of the two leaders. -/
theorem over_or_homeCallOwnPend (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callOwnPendEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallOwnPend r α c b b' l l' t T₁ ∨ HomeCallOwnPend r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallOwnRow D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callOwnPendLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callOwnPendLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallOwnPend

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
