module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightOld

/-!
# Even teams, C1 with three or more colours: `OldMove` made smaller, over a girt half

Hub task 7854, after 7847 (`SevenLastManyEightOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: neither alternative of `OldMove` is closed in full.  Both are made smaller, to `OldLoose`;
so the join (item 3 of the task) keeps an alternative.**

## The result, inside `Cast`

`l` is the leader that calls at the common height `Ξ`, `l'` the other one, on top at `(b', Ξ)`; `H ≤ Ξ ≤ H + 1/4`.  The half of `l'` is **girt at `θ`** (`Girt`) if beside every robot two of its followers have place and target at `θ` or
higher (they may be the same), the first of the last colour `a`, or the two of different colours.  **They need not rest**: a follower on its old way to `H` counts for `θ ≤ H` (`near_of_old`).  In task 7847 they had to rest at `Ξ`
(`Guarded`); a guarded half is girt at `Ξ` (`girt_of_guarded`).

* **`girt_ends`**: if the half of `l'` is girt at `θ`, all followers are less than `1/2` above `θ` (`Wall`), and the target of `l'` is under the home line to `θ`, the start is over in `restEpochs` epochs.  This holds at any time of the run,
  whatever old targets there are and whatever the other half does.
* **`girt_second`**: if the target of `l'` is only under the home line to `Ξ ≤ θ + 1`, the start is over in the same time, or a **second level** comes (`MoveSecond`): at some time `l'` is on its home line to a level `X` with `θ ≤ X < Ξ`,
  and **every** follower of its half is at `X` or on its row for `X`.  One follower of this half that rests at `Ξ` excludes it (`MoveSecond.no_rest`).
* **`loose_of_slack`**: what is left of the two alternatives, if the half of `l'` is girt at some `θ > H - 1/4`:
  * (a) `l'` rests on top.  At its first look, within one epoch, its view is good and all followers of its half still stand at `Ξ` (**both leaders call, one after the other**); or the view is bad, `θ < Ξ`, and a second level comes.
  * (b) `l'` heads under its line.  Its target is not under the line to `θ`, and a second level comes.
* **`over_or_loose`**, **`over_or_never_loose`**: `over_or_move` and `over_or_never_moves` with `OldLoose` in place of `OldMove`.  `MoveLeft.slack` says that nothing new is left.

For `n = 8` a half has three followers.  By hand: it is girt at `θ` exactly if two of them have the colour `a` and are at `θ` or higher with place and target (`Girt.of_kin`), or all three are, and have three colours (`Girt.of_three`).

## The proof

* **No final phase fits**, of no level and for no robot that looks (`no_rows_near`): rows of two colours are at least `1` apart, a final phase allows `1/4` for each follower, and the guards are less than `1/2` apart; and beside a guard of the
  last colour a follower of another colour would have to be `1/2` or more higher.
* So only a service fits, and then `l'` is on top of its base column at the level (`only_level`).  A leader that is not inside gives no signal; hence **the followers of its half keep their targets**, old or not (`Wall.mate`), while the other
  half may be served at any level.
* When `l'` has arrived under the line to `θ`, no service, no final phase and no homecoming fits its view (`Wall.blind`), this lasts, and `SevenLastAloneAfter.dark_over` ends the start.  Under the line to `Ξ` only, a good view is a second level
  (`Wall.second`).
* **Alternative (a).**  Until `l'` looks nothing changes in its half but the old moves (`Wall.waits`).  In `Sinks` every old target is strictly above the own row for `Ξ` (`above_row`), so a follower that has left `Ξ` spoils the view of `l'`
  on top.  A bad look on top sends `l'` under its line (`break_under`).

**By hand, with no theorem, what the rest needs.**  If both leaders call, a follower with an old target that leaves `Ξ` spoils the service unless its leader holds the signal for it.  A leader that breaks from its ray goes down or out and can
stop on the steeper ray of the next follower, and then the places can be a service again.  A half that is not girt can fit a final phase of another level, with a colour that the looking robot takes for its own.  No run was searched for this
file, and no run that reaches `OldMove` or `OldLoose` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `O : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a
step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and
`hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`, *Tops* is `top`.  *Team* is `tm : Team` with `ho : ¬ Odd n`.  *Wall* is `M : Wall`.  *Colours* are `last` and `hues`: `a` has the highest rank, and followers of two other
colours exist.  *Girt places* are `gd : GirtX`, `ceil` (no follower above `ζ`), `hζ : ζ < θ + 1/2`, Colours.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`girt_ends`** | Open, Low, Sizes, Cast, Wall at `s`, `hu` (the target of `l'` is `UnderLine` to `θ`), `restEpochs` epochs | PROVED here, over time: `False` |
| **`girt_second`** | Open, Low, Sizes, Cast, Wall at `s`, `hΞ : Ξ ≤ θ + 1`, `hu` (the target of `l'` is `UnderLine` to `Ξ`), `restEpochs` epochs | PROVED here, over time: `MoveSecond` |
| **`loose_of_slack`** | Open, Low, Sizes, Cast, Sides, Sinks, Tops, `h : Slack` at `t`, one epoch from `t` to `u`, `restEpochs` epochs from `u` | PROVED here, over time: `MoveLeft` |
| **`over_or_loose`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `OldLoose` before `v` |
| **`over_or_never_loose`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `OldLoose` are OPEN |
| `MoveLeft.slack` | `hΞ : H ≤ Ξ`, `h : MoveLeft` | PROVED here: the new residual is a part of the old one |
| `MoveSecond.no_rest` | `h : MoveSecond`, `hk` (a follower of the half), `h1`, `h2` (its place and target at `s` are not under `Ξ`) | PROVED here: `False` |
| `Wall.foll`, `Wall.mate` | Open, `t ≤ T`, Cast, Wall; `hi` (a follower), or `h : Mate` | PROVED here, one event |
| `Wall.next` | Open, `t ≤ T`, Cast, Wall, `hs`, `ha` (`l'` and its target are not inside after the event) | PROVED here, one event |
| `Wall.under` | Open, `t ≤ T`, Cast, Wall, `hu` (the target of `l'` is `UnderLine` to `θ`) | PROVED here, one event |
| `MoveKeeps.next` | Open, `t ≤ T`, Cast, `K : MoveKeeps`, Wall | PROVED here, one event |
| `Wall.waits` | Open, Cast, Wall at `t`, `tq`, `hq` (`t ≤ q ≤ T`), `nl` (`l'` does not look from `t` to before `q`) | PROVED here, over time |
| `Wall.blind` | Duo, Cast, Wall, `hu` (`l'` is `UnderLine` to `θ`) | PROVED here, one state |
| `Wall.second` | Duo, Cast, Wall, `hu` (`l'` is `UnderLine` to `Ξ`), `K : MoveKeeps`, `st`, `tT` (`s ≤ t ≤ T`), `h` (a homecoming or a good view of `l'`) | PROVED here, one state |
| `break_under` | Duo, `hW` (no complete break), `hx` (`l'` is at `(b', Ξ)`), `hl` (it looks), `hB` (no homecoming, no good view), `hg` (a follower less than `2` above `Ξ`) | PROVED here, one look |
| `wall_of_sinks` | Duo, Cast, Sides, Sinks, Tops, `hθ : H - 1/4 < θ`, `G : Girt` | PROVED here, one state |
| `above_row` | Cast, Sinks, `flat` (all followers at `Ξ`), `hg` (a follower) | PROVED here, one state |
| `ceil_of_sinks` | Sinks, `hg` (a follower) | PROVED here, one state |
| `Girt.of_kin` | two followers `k ≠ k'` of the colour `a` with `MoveGuard` | PROVED here |
| `Girt.of_three` | three followers of three colours with `MoveGuard` | PROVED here |
| `near_of_old` | Duo, Tops, `H ≤ Ξ`, `θ ≤ H`, `hk : Mate`, `h` (its target is at the height `H`) | PROVED here |
| `girt_of_guarded` | `G : Guarded` | PROVED here |
| `Girt.at`, `plc_ge` | Duo; `G : Girt`, or `h1`, `h2` (place and target not under `A`) | PROVED here, one state; one event |
| `cast_last`, `cast_hues` | Duo, Cast; for the first also `tm`, `hf`, `h` (a follower of another colour than `a`) | PROVED here, one state |
| `no_rows_near` | Girt places, `h` (all followers but `i` within `1/4` of their rows) | PROVED here, one state: `False` |
| `only_level` | Team, `hl` (`l'` leads `b'`), `h0` (it is not inside), Girt places, `hc`, `cf` (the colours of the view), `hS` (a level fits) | PROVED here, one state |
| `rows_of_good` | Team, `hl`, `h0`, Girt places, `hS` (a good view of `l'`) | PROVED here, one state |
| `foll_girt` | Team, `hl`, `h0`, Girt places, `hW`, `hH` (no complete break, no homecoming), `hi`, `hT` (a follower looks) | PROVED here, one look |
| `shown_eq` | none | PROVED here |
| `GirtX`, `MoveGuard`, `Girt`, `Wall`, `MoveKeeps`, `MoveSecond`, `SlackLow`, `SlackTop`, `MoveLeft`, `OldLoose` | | DEFINED |
| No state after `Sinks` is an `OldLoose`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OldMove` or `OldLoose` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`OldLoose`** (the rest of items 1 and 2 of the task): the first call since `s`, within two epochs, while a follower has an old target, and for the leader `l'` that does not look one of
  1. **its half is girt at no `θ > H - 1/4`**, whether `l'` rests on top or heads under its line;
  2. **both leaders call**: `l'` rests on top, its first look finds a good view, and all followers of its half still stand at `Ξ`;
  3. **a second level**: the half is girt at some `θ > H - 1/4`, but `l'` stops not under the line to `θ`, and later it is on its home line to a level `X`, `θ ≤ X < Ξ`, with its whole half at `X` or on the rows for `X`.
* So `over_or_loose` and `over_or_never_loose` keep an alternative (item 3 of the task).
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `over_or_never_loose` says nothing about it.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.
-/
@[expose] public section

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

namespace SevenLastManyEightMove

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero)
open SevenLastBadInside (Shown)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks lag mix_ge mix_le)
open SevenLastManyEightAligned (Tops lateEpochs)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink UnderLine.weak not_underLine_top callEpochs)
open SevenLastManyEightOld (no_line band_of_sinks Guarded Slack OldMove over_or_move)

/-! ## 1. Views over a girt half -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b' θ ζ Ξ ρ v X : ℝ} {l' i : Fin n} {a : Fin m} {c : Fin n → Fin m} {z : ℝ × ℝ}

/-- Beside every robot two followers are at `θ` or higher (they may be the same), the first of the last colour `a`, or the two of different colours. -/
def GirtX (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (θ : ℝ) : Prop :=
  ∀ i, ∃ k k', ((Foll n (x k).1 ∧ θ ≤ (x k).2) ∧ Foll n (x k').1 ∧ θ ≤ (x k').2) ∧ (k ≠ i ∧ k' ≠ i) ∧ (col k = a ∨ col k ≠ col k')

/-- **No rows fit** within `1/4` to all followers but one, if no follower is `1/2` or more above `θ`. -/
theorem no_rows_near (gd : GirtX x col a θ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ ζ) (hζ : ζ < θ + 1 / 2)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') {Y : ℝ}
    (h : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  obtain ⟨k, k', ⟨⟨hk, kθ⟩, hk', kθ'⟩, ⟨ki, ki'⟩, hc⟩ := gd i
  have h1 := abs_le.1 (h k ki hk)
  have h2 := abs_le.1 (h k' ki' hk')
  have c1 := ceil k hk
  have c2 := ceil k' hk'
  rcases hc with ka | ne
  · obtain ⟨f₁, f₂, ⟨⟨g1, n1⟩, g2, n2⟩, ne⟩ := hues
    obtain ⟨f, fi, hf, fa⟩ : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ col f ≠ a := by
      by_cases h : f₁ = i
      · exact ⟨f₂, fun h' => ne (by rw [h, h']), g2, n2⟩
      · exact ⟨f₁, h, g1, n1⟩
    have h3 := abs_le.1 (h f fi hf)
    have h4 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last f hf fa
    rw [ka] at h1
    linarith [ceil f hf, h3.1, h1.2]
  · exact ne (SevenLastFalls.rk_close (mem_palette col k) (mem_palette col k') (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))

/-- **What fits over a girt half** whose leader is not inside: only a service, of a level not under `θ`, with this leader on top. -/
theorem only_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (h0 : 0 ≤ offs b' (x l').1)
    (gd : GirtX x col a θ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ ζ) (hζ : ζ < θ + 1 / 2)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c v) X ∨ InFinal n (palette col) (Shown x c v) X) :
    (InService n (palette col) (Shown x c v) X ∧ θ ≤ X + v) ∧ x l' = (b', X + v) := by
  rcases hS with hS | hS
  swap
  · refine (no_rows_near (i := i) (Y := X + v) gd ceil hζ last hues fun f hf h => ?_).elim
    have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (x f).2 - (X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = (x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2)) by ring]
  obtain ⟨k, -, ⟨⟨hk, kθ⟩, -⟩, -⟩ := gd i
  have h2 := foll_le hk (.inl hS)
  exact ⟨⟨hS, by linarith⟩, lead_in_service tm ho hl h0 hc hS⟩

/-- **One look of a follower over a girt half**: it stays; or it is of the other half and goes down, not lower than `κ + 2` under `θ`. -/
theorem foll_girt (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (h0 : 0 ≤ offs b' (x l').1)
    (gd : GirtX x col a θ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ ζ) (hζ : ζ < θ + 1 / 2)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨ (¬ Own b' (x i).1 ∧ θ - (palette col).card - 2 ≤ z.2 ∧ z.2 ≤ (x i).2) := by
  rcases SevenLastBadInside.gate tm hW hH hi hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact .inl h
  obtain ⟨⟨hS, eX⟩, -⟩ := only_level tm ho hl h0 gd ceil hζ last hues hc cf hS
  rcases SevenSeenService.foll_look tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ', k, k1, k2, e1, -, -, z1, z2⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm ho hi hT home with h | ⟨a', X', V, -⟩
    · exact .inl h
    · exact (no_rows_near (i := i) (Y := X') gd ceil hζ last hues fun f hf h => (V.others f hf h).1).elim
  obtain ⟨s1, s2, -, -⟩ := sig_point (Ξ := Ξ') tm.n5 ho hp.1 (tm.onCol hi) o hi k1 k2
  rw [← e1] at s1 s2
  refine .inr ⟨fun o' => ?_, ?_, z2⟩
  · obtain rfl := own_unique hp.1 hl.1 (tm.onCol hi) o o'
    obtain rfl := tm.lead_one hp hl
    linarith
  have h1 : θ - 1 / 3 ≤ (x p).2 := by
    rcases hS.2.2 β hp.1 _ (Shown.mem p) hp.2 with h | ⟨q, hq, hf, hw, ⟨s, s0, s1, -, h2⟩, -⟩
    · have h2 : (x p).2 - (x i).2 = X := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have h3 : X - 1 / 3 ≤ (sigOf n (palette col) β X (((x j).1, (x j).2 - (x i).2), cc j)).2 :=
        (sig_point tm.n5 ho hp.1 (tm.onCol hf) hw hf (rk_pos (hc j)) (rk_le _ _)).2.2.1
      have h2 : (x p).2 - (x i).2 - X = s * ((sigOf n (palette col) β X (((x j).1, (x j).2 - (x i).2), cc j)).2 - X) := h2
      nlinarith
  have h2 : row Ξ' k = Ξ' - ((k : ℝ) + 1 / 2) := rfl
  have h3 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  linarith

/-- The view of robot `p` with the colour `d` for itself, as `Shown`. -/
theorem shown_eq (p : Fin n) (d : Fin m) :
    Shown x (fun j => if j = p then d else col j) 0 = Finset.univ.image fun j => (x j, if j = p then d else col j) := by
  unfold Shown; simp only [sub_zero]

/-- **A good view of the leader of a girt half**, not inside: it is on top of its base column at a level `X ≥ θ`, and every follower of its half is at `X` or on its row for `X`. -/
theorem rows_of_good (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (h0 : 0 ≤ offs b' (x l').1)
    (gd : GirtX x col a θ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ ζ) (hζ : ζ < θ + 1 / 2)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hS : Snd col x l') : ∃ X, (θ ≤ X ∧ x l' = (b', X)) ∧ ∀ f, Foll n (x f).1 → Own b' (x f).1 → (x f).2 = X ∨ (x f).2 = rowOf col X f := by
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  obtain ⟨⟨hS, h1⟩, top⟩ := only_level (i := l') tm ho hl h0 gd ceil hζ last hues (fun j => by split_ifs; exacts [hd, mem_palette _ _])
    (fun f hf _ => ite_eq_right hf) h
  rw [add_zero] at h1 top
  refine ⟨X, ⟨h1, top⟩, fun f hf o => ?_⟩
  have fl : f ≠ l' := SevenLooseHalt.ne_of tm hf hl
  rcases hS.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨β, hβ, o', -, q, hq, hw, h1⟩
  · have h1 : (x f).2 - 0 = X := h1
    exact .inl (by linarith)
  · have h1 : (x f).2 - 0 = row X (rk (palette col) (if f = l' then d else col f)) := h1
    rw [ite_eq_right fl, sub_zero] at h1
    exact .inr h1
  · exfalso
    obtain ⟨j, rfl⟩ := Shown.ex hq
    obtain rfl := own_unique hβ hl.1 (tm.onCol hf) o' o
    obtain rfl := tm.lead_one ⟨hβ, hw⟩ hl
    have h2 := (sig_point (Ξ := X) tm.n5 ho hβ (tm.onCol hf) o hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))).1
    have h1 : ((x j).1, (x j).2 - 0) = sig n (palette col).card β X (x f).1 (rk (palette col) (if f = j then d else col f)) := h1
    rw [ite_eq_right fl] at h1
    rw [← h1] at h2
    exact absurd h2 (not_lt.2 h0)

end places

/-! ## 2. Runs over a girt half -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ θ ζ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v q : ℕ}

/-- The follower `k` of the half of `b'` is at `θ` or higher, and so is its target. -/
def MoveGuard (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' θ : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  Mate r α c b' k ∧ θ ≤ (plc r α c t k).2 ∧ θ ≤ (tgt r α c t k).2

/-- **The half of `b'` is girt** at `θ`: beside every robot two of its followers are at `θ` or higher with place and target (they may be the same), the first of the colour `a`, or the two of different colours.  They need not rest. -/
def Girt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' θ : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop :=
  ∀ i, ∃ k k', (MoveGuard r α c b' θ k t ∧ MoveGuard r α c b' θ k' t) ∧ (k ≠ i ∧ k' ≠ i) ∧ (w.1.col k = a ∨ w.1.col k ≠ w.1.col k')

/-- The leader `l'` and its target are not inside; its half is girt at `θ`; all followers are, with their targets, between `κ + 2` under `θ` and `ζ`, less than `1/2` above `θ`. -/
structure Wall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' θ ζ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t : ℕ) : Prop where
  spot : 0 ≤ offs b' (plc r α c t l').1
  aim : 0 ≤ offs b' (tgt r α c t l').1
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (θ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ ζ) ∧
    θ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ ζ
  thin : ζ < θ + 1 / 2
  guard : Girt r α c b' θ a t

theorem Girt.at (D : Duo r α c e b b' l l') (G : Girt r α c b' θ a t) : GirtX (plc r α c t) w.1.col a θ := fun i => by
  obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := G i
  exact ⟨k, k', ⟨⟨(h1.1.at D t).1.foll, h1.2.1⟩, (h2.1.at D t).1.foll, h2.2.1⟩, h3, h4⟩

theorem cast_last (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (C : Cast r α c l l' a) (f : Fin w.1.n) (hf : Foll w.1.n (plc r α c t f).1)
    (h : w.1.col f ≠ a) : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a := C.last f ⟨D.inner 0 (inner_of tm hf), h⟩

theorem cast_hues (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (t : ℕ) :
    ∃ f f', ((Foll w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ a) ∧ Foll w.1.n (plc r α c t f').1 ∧ w.1.col f' ≠ a) ∧ w.1.col f ≠ w.1.col f' := by
  obtain ⟨f, g, ⟨h1, h2⟩, ne⟩ := C.hues
  exact ⟨f, g, ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩

/-- **Once `l'` is strictly under its line to `θ`** there is no homecoming, and it has no good view. -/
theorem Wall.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (hu : UnderLine b' θ (plc r α c t l')) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
    have h6 := h1 k (hk.1.at D t).1
    obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
    have h5 := hu.2
    rw [h4, min_eq_left h3] at h5
    linarith [hk.2.1]
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  obtain ⟨⟨-, h1⟩, top⟩ := only_level (i := l') tm D.even (D.lead' t) M.spot (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin
    (cast_last D tm C) (cast_hues D C t) (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h
  have h5 := hu.2
  rw [top] at h5
  have h5 : X + 0 < θ + min (offs b' b') (2 / 5) / 4 := h5
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h5
  linarith

/-- One event for the followers: the target is kept, or the follower is of the other half and goes down. -/
theorem Wall.foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i ∨ (¬ Mate r α c b' i ∧ θ - (palette w.1.col).card - 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact .inl e2
  rw [e0]
  by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := h
    exact .inl (SevenLastMono.out_stay O ht hi' hT hp h)
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩
  have tm := team_le D ins
  rcases foll_girt (a := a) tm D.even (D.lead' t) M.spot (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin
    (cast_last D tm C) (cast_hues D C t) (O.no_wait ht) (no_line D.n5 D.even (D.lead' t) ins).1 hi'.foll hT with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨fun hm => h1 (hm.at D t).2, h2⟩

/-- **A follower of the girt half keeps its target**, old or not. -/
theorem Wall.mate (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (h : Mate r α c b' k) :
    tgt r α c (t + 1) k = tgt r α c t k := (M.foll O ht C h.1).resolve_right fun h' => h'.1 h

/-- A bound for place and target from below lasts for the place, if the target is kept. -/
theorem plc_ge (D : Duo r α c e b b' l l') {A : ℝ} (h1 : A ≤ (plc r α c t k).2) (h2 : A ≤ (tgt r α c t k).2) : A ≤ (plc r α c (t + 1) k).2 := by
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]; exact mix_ge g0 g1 h1 h2
  · rw [e1]; exact h1

/-- **One event**: the wall stays, if the leader stays not inside. -/
theorem Wall.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (hs : 0 ≤ offs b' (plc r α c (t + 1) l').1)
    (ha : 0 ≤ offs b' (tgt r α c (t + 1) l').1) : Wall r α c b' θ ζ a l' (t + 1) := by
  have D := O.duo
  have near : ∀ {k}, MoveGuard r α c b' θ k t → MoveGuard r α c b' θ k (t + 1) := fun h =>
    ⟨h.1, plc_ge D h.2.1 h.2.2, by rw [M.mate O ht C h.1]; exact h.2.2⟩
  refine ⟨hs, ha, fun g hg => ?_, M.thin, fun i => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    refine ⟨⟨plc_ge D h1 h3, ?_⟩, ?_⟩
    · rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact mix_le g0 g1 h2 h4
      · rw [e1]; exact h2
    · rcases M.foll O ht C hg with h | ⟨-, h5, h6⟩
      · rw [h]; exact ⟨h3, h4⟩
      · exact ⟨h5, h6.trans h2⟩
  · obtain ⟨k, k', ⟨h1, h2⟩, h3⟩ := M.guard i
    exact ⟨k, k', ⟨near h1, near h2⟩, h3⟩

/-- **One event while the target of `l'` is under the line to `θ`**: so it stays; and once `l'` is under the line it stays there. -/
theorem Wall.under (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (hu : UnderLine b' θ (tgt r α c t l')) :
    (Wall r α c b' θ ζ a l' (t + 1) ∧ UnderLine b' θ (tgt r α c (t + 1) l')) ∧ (UnderLine b' θ (plc r α c t l') → UnderLine b' θ (plc r α c (t + 1) l')) := by
  have D := O.duo
  have lead : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ UnderLine b' θ (tgt r α c (t + 1) l') ∧ (UnderLine b' θ (plc r α c t l') → UnderLine b' θ (plc r α c (t + 1) l')) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      refine ⟨by rw [o]; exact mix_ge g0 g1 M.spot M.aim, by rw [e2]; exact hu, fun h => ?_⟩
      rcases g0.eq_or_lt with rfl | g0
      · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]
        exact h
      · rw [e1]; exact .mix D.b0' h.weak hu g0 g1
    · have hu' := hu
      rw [e0] at hu'
      have h := D.bad_mono hl (M.blind D C hu')
      rw [e1]
      exact ⟨M.spot, hu'.sink h.1 h.2, id⟩
  exact ⟨⟨M.next O ht C lead.1 lead.2.1.1, lead.2.1⟩, lead.2.2⟩

/-- **A leader that heads under the line to `θ` over a girt half ends the start**, whatever old targets there are, at any time of the run. -/
theorem girt_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' s) (hu : UnderLine b' θ (tgt r α c s l'))
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
  have run : ∀ t, s ≤ t → t ≤ T → (Wall r α c b' θ ζ a l' t ∧ UnderLine b' θ (tgt r α c t l')) ∧ tgt r α c t k = tgt r α c s k := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨M, hu⟩, rfl⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
      exact ⟨(h1.under O (by omega) C h2).1, (h1.mate O (by omega) C hk.1).trans h3⟩
  obtain ⟨u₁, ⟨u₂, E, hu₂⟩, hE⟩ := epochs_add 1 hE
  have hu₂ : u₂ ≤ u₁ := hu₂
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨v', v1', v2', -, v4', -⟩ := SevenLooseCut.next_look D E k
  have under : ∀ t, v ≤ t → t ≤ T → UnderLine b' θ (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rw [v4]; exact hu
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨h1, h2⟩, -⟩ := run t (by omega) (by omega)
      exact (h1.under O (by omega) C h2).2 (ih (by omega))
  have rest : ∀ t, v' ≤ t → t ≤ T → (plc r α c t k).2 = (tgt r α c s k).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rw [v4']
    | succ t ht ih =>
      intro hT
      have h1 := ih (by omega)
      have h2 := (run t (by omega) (by omega)).2
      rcases D.one t k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c t k).2 + γ * ((tgt r α c t k).2 - (plc r α c t k).2) = _
        rw [h1, h2]; ring
      · rw [e1]; exact h1
  have A := (run u₁ (by omega) uT).1.2
  have B := under u₁ (by omega) uT
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  have dark : ∀ τ, u₁ ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 => (run τ (by omega) h2).1.1.blind D C (under τ (by omega) h2)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := (tgt r α c s k).2) (F := θ - (palette w.1.col).card - 2) D O.frame hH hN hJ hk.1.1
    ⟨fun τ h1 h2 => (dark τ h1 h2).1, fun τ h1 h2 => (dark τ h1 h2).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).1.1.band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => ⟨rest τ (by omega) h2, by rw [(run τ (by omega) h2).2]⟩⟩
    ⟨by linarith [B.2, hH.1], by linarith [A.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-! ## 3. The first look of a leader, and the second level -/

/-- From `s` to `t` the followers of the half of `b'` keep their targets, and none comes under the lower of its place and its target at `s`. -/
def MoveKeeps (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (s t : ℕ) : Prop :=
  ∀ f, Mate r α c b' f → tgt r α c t f = tgt r α c s f ∧ min (plc r α c s f).2 (tgt r α c s f).2 ≤ (plc r α c t f).2

theorem MoveKeeps.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (K : MoveKeeps r α c b' s t) (M : Wall r α c b' θ ζ a l' t) : MoveKeeps r α c b' s (t + 1) :=
  fun f hf => ⟨(M.mate O ht C hf).trans (K f hf).1, plc_ge O.duo (K f hf).2 (by rw [(K f hf).1]; exact min_le_right _ _)⟩

/-- **Until `l'` looks** its target and the wall stay, and the followers of its half keep their targets; if it rests, it stays where it is. -/
theorem Wall.waits (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (tq : t ≤ q)
    (nl : ∀ τ, t ≤ τ → τ < q → ¬ r.Looks τ l') (hq : q ≤ T) :
    (Wall r α c b' θ ζ a l' q ∧ tgt r α c q l' = tgt r α c t l' ∧ (tgt r α c t l' = plc r α c t l' → plc r α c q l' = plc r α c t l')) ∧ MoveKeeps r α c b' t q := by
  have D := O.duo
  induction q, tq using Nat.le_induction with
  | base => exact ⟨⟨M, rfl, fun _ => rfl⟩, fun f _ => ⟨rfl, min_le_left _ _⟩⟩
  | succ q tq ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih (fun τ h5 h6 => nl τ h5 (by omega)) (by omega)
    obtain ⟨γ, g0, g1, e1, e2⟩ := (D.one q l').resolve_right fun h => nl q tq (by omega) h.1
    have o : offs b' (plc r α c (q + 1) l').1 = offs b' (plc r α c q l').1 + γ * (offs b' (tgt r α c q l').1 - offs b' (plc r α c q l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    refine ⟨⟨h1.next O (by omega) C (by rw [o]; exact mix_ge g0 g1 h1.spot h1.aim) (by rw [e2]; exact h1.aim), e2.trans h2, fun h => ?_⟩, h4.next O (by omega) C h1⟩
    rw [e1, h2, h3 h, h]; unfold partWay; simp

/-- **A bad look on top** sends the leader under its home line. -/
theorem break_under (D : Duo r α c e b b' l l') (hW : ¬ ∃ h, WaitX (plc r α c q) h) (hx : plc r α c q l' = (b', Ξ)) (hl : r.Looks q l')
    (hB : (¬ ∃ H, HomeX (plc r α c q) H) ∧ ¬ Snd w.1.col (plc r α c q) l') (hg : ∃ g, Inner w.1.n (plc r α c q g).1 ∧ (plc r α c q g).2 < Ξ + 2) :
    UnderLine b' Ξ (tgt r α c (q + 1) l') := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨-, -, hT⟩ := D.look hl
  have hρ := D.step_pos
  rcases SevenMixed.rule_lead D.n5 (D.cells q) (D.lead' q) D.b0' hT with ⟨H', h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, w', -, low, t', γ, g0, g1, hz, hd, hG⟩
  · exact absurd ⟨H', h⟩ hB.1
  · exact absurd h hW
  · exact absurd h hB.2
  have γ0 : 0 < γ := by
    rcases hd with rfl | hd
    · exact one_pos
    refine g0.lt_of_ne fun h => ?_
    subst h
    rw [hz] at hd
    have h1 : Service.sqDist (plc r α c q l') (partWay (plc r α c q l') t' 0) = 0 := by unfold Service.sqDist partWay; simp
    rw [h1] at hd
    nlinarith
  have o : offs b' (tgt r α c (q + 1) l').1 = γ * offs b' t'.1 := by
    have h1 := offs_mix D.b0' (plc r α c q l').1 t'.1 γ
    have h2 : (plc r α c q l').1 = b' := by rw [hx]
    rw [hz]
    show offs b' ((plc r α c q l').1 + γ * (t'.1 - (plc r α c q l').1)) = _
    rw [h2, SevenOver.offs_self] at h1
    rw [h2]
    exact h1.trans (by ring)
  have y : (tgt r α c (q + 1) l').2 = Ξ + γ * (t'.2 - Ξ) := by
    rw [hz]
    show (plc r α c q l').2 + γ * (t'.2 - (plc r α c q l').2) = _
    rw [hx]
  have side : ∀ d : ℝ, 0 < d → offs b' t'.1 = d → t'.2 = Ξ → UnderLine b' Ξ (tgt r α c (q + 1) l') := by
    intro d d0 h1 h2
    have h3 : 0 < offs b' (tgt r α c (q + 1) l').1 := by rw [o, h1]; exact mul_pos γ0 d0
    have h4 : 0 < min (offs b' (tgt r α c (q + 1) l').1) (2 / 5) := lt_min h3 (by norm_num)
    exact ⟨h3.le, by rw [y, h2]; linarith⟩
  have x1 : (plc r α c q l').1 = b' := by rw [hx]
  have x2 : (plc r α c q l').2 = Ξ := by rw [hx]
  rcases hG with ⟨h, -⟩ | ⟨-, ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2, -⟩⟩
  · rw [x1, SevenOver.offs_self] at h; norm_num at h
  · exact side _ (by norm_num) h1 (h2.trans x2)
  · exact side _ (by norm_num) h1 (h2.trans x2)
  · obtain ⟨g, hg, hgΞ⟩ := hg
    have h3 := low g hg
    have h4 : offs b' (tgt r α c (q + 1) l').1 = 0 := by rw [o, h1, x1, SevenOver.offs_self, mul_zero]
    refine ⟨h4.ge, ?_⟩
    rw [h4, y, min_eq_left (by norm_num)]
    have h5 : t'.2 - Ξ < 0 := by rw [h2]; linarith
    nlinarith [mul_neg_of_pos_of_neg γ0 h5]

/-- **The second level**: at some time from `s` to `T` the leader `l'` is on its home line to a level `X`, `θ ≤ X < Ξ`, every follower of its half is at `X` or on its row for `X`, and these followers have kept their targets since `s`. -/
def MoveSecond (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' θ Ξ : ℝ) (l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ τ X, ((s ≤ τ ∧ τ ≤ T) ∧ θ ≤ X ∧ X < Ξ) ∧ ((0 ≤ offs b' (plc r α c τ l').1 ∧ offs b' (plc r α c τ l').1 ≤ 2 / 5) ∧ (plc r α c τ l').2 = X + offs b' (plc r α c τ l').1 / 4) ∧
    (∀ f, Mate r α c b' f → (plc r α c τ f).2 = X ∨ (plc r α c τ f).2 = rowOf w.1.col X f) ∧ MoveKeeps r α c b' s τ

/-- **With one follower of the half at rest at `Ξ`, or with a target above it, there is no second level.** -/
theorem MoveSecond.no_rest (h : MoveSecond r α c b' θ Ξ l' s T) (hk : Mate r α c b' k) (h1 : Ξ ≤ (plc r α c s k).2) (h2 : Ξ ≤ (tgt r α c s k).2) : False := by
  obtain ⟨τ, X, ⟨-, -, hX⟩, -, hf, K⟩ := h
  have h3 := (le_min h1 h2).trans (K k hk).2
  rcases hf k hk with h | h
  · linarith
  · linarith [rowOf_le w.1.col X k]

/-- **A good view of `l'` under its home line to `Ξ`** is a second level. -/
theorem Wall.second (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' t) (hu : UnderLine b' Ξ (plc r α c t l')) (K : MoveKeeps r α c b' s t)
    (st : s ≤ t) (tT : t ≤ T) (h : (∃ Y, HomeX (plc r α c t) Y) ∨ Snd w.1.col (plc r α c t) l') : MoveSecond r α c b' θ Ξ l' s T := by
  have h5 := hu.2
  rcases h with ⟨Y, h1, h2, -⟩ | hS
  · obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
    have h6 := h1 k (hk.1.at D t).1
    obtain ⟨h3, h4⟩ := h2 b' l' (D.lead' t)
    rw [h4, min_eq_left h3.2] at h5
    exact ⟨t, Y, ⟨⟨st, tT⟩, by linarith [hk.2.1], by linarith⟩, ⟨h3, h4⟩, fun f hf => .inl (h1 f (hf.at D t).1), K⟩
  · have tm := team_le D (SevenLooseHalt.inside_of D hS)
    obtain ⟨X, ⟨h1, top⟩, h2⟩ := rows_of_good tm D.even (D.lead' t) M.spot (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C t) hS
    have o0 : offs b' (plc r α c t l').1 = 0 := by rw [top]; exact SevenOver.offs_self b'
    have y0 : (plc r α c t l').2 = X := by rw [top]
    rw [o0, y0, min_eq_left (by norm_num)] at h5
    exact ⟨t, X, ⟨⟨st, tT⟩, h1, by linarith⟩, ⟨⟨o0.ge, by rw [o0]; norm_num⟩, by rw [y0, o0]; ring⟩, fun f hf => h2 f (hf.at D t).1.foll (hf.at D t).2, K⟩

/-- **A leader that heads under its home line to `Ξ` over a girt half** ends the start, or a second level comes. -/
theorem girt_second (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : Wall r α c b' θ ζ a l' s) (hΞ : Ξ ≤ θ + 1) (hu : UnderLine b' Ξ (tgt r α c s l'))
    (hE : r.EpochsBetween (restEpochs J N) s T) : MoveSecond r α c b' θ Ξ l' s T := by
  by_contra no
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
  obtain ⟨u₁, ⟨u₂, E, hu₂⟩, hE⟩ := epochs_add 1 hE
  have hu₂ : u₂ ≤ u₁ := hu₂
  have uT := epochs_le hE
  obtain ⟨v₀, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨v', v1', v2', -, v4', -⟩ := SevenLooseCut.next_look D E k
  have hex : ∃ q, s ≤ q ∧ r.Looks q l' := ⟨v₀, v1, v3⟩
  obtain ⟨q1, q2⟩ := Nat.find_spec hex
  have qv : Nat.find hex ≤ v₀ := Nat.find_min' hex ⟨v1, v3⟩
  have nl : ∀ τ, s ≤ τ → τ < Nat.find hex → ¬ r.Looks τ l' := fun τ h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = v at q1 q2 qv nl
  have run : ∀ t, v ≤ t → t ≤ T → (Wall r α c b' θ ζ a l' t ∧ MoveKeeps r α c b' s t) ∧ UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hT
      obtain ⟨⟨h1, h2, -⟩, h3⟩ := M.waits O C q1 nl hT
      have h4 : UnderLine b' Ξ (tgt r α c v l') := by rw [h2]; exact hu
      exact ⟨⟨h1, h3⟩, by rw [← (D.look q2).1]; exact h4, h4⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih (by omega)
      have lead : UnderLine b' Ξ (plc r α c (t + 1) l') ∧ UnderLine b' Ξ (tgt r α c (t + 1) l') := by
        rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · refine ⟨?_, by rw [e2]; exact h4⟩
          rcases g0.eq_or_lt with rfl | g0
          · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]
            exact h3
          · rw [e1]; exact .mix D.b0' h3.weak h4 g0 g1
        · have h := D.bad_mono hl (not_or.1 fun h => no (h1.second D C h3 h2 (by omega) (by omega) h))
          rw [e1]
          exact ⟨h3, h3.sink h.1 h.2⟩
      exact ⟨⟨h1.next O (by omega) C lead.1.1 lead.2.1, h2.next O (by omega) C h1⟩, lead⟩
  have keep : ∀ t, s ≤ t → t ≤ T → tgt r α c t k = tgt r α c s k := fun t h1 h2 => by
    rcases le_total v t with h | h
    · exact ((run t h h2).1.2 k hk.1).1
    · exact ((M.waits O C h1 (fun τ h3 h4 => nl τ h3 (by omega)) h2).2 k hk.1).1
  have rest : ∀ t, v' ≤ t → t ≤ T → (plc r α c t k).2 = (tgt r α c s k).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rw [v4']
    | succ t ht ih =>
      intro hT
      have h1 := ih (by omega)
      have h2 := keep t (by omega) (by omega)
      rcases D.one t k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c t k).2 + γ * ((tgt r α c t k).2 - (plc r α c t k).2) = _
        rw [h1, h2]; ring
      · rw [e1]; exact h1
  obtain ⟨-, B, A⟩ := run u₁ (by omega) uT
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  have dark : ∀ τ, u₁ ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 => by
    obtain ⟨⟨h3, h4⟩, h5, -⟩ := run τ (by omega) h2
    exact not_or.1 fun h => no (h3.second D C h5 h4 (by omega) h2 h)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := (tgt r α c s k).2) (F := θ - (palette w.1.col).card - 2) D O.frame hH hN hJ hk.1.1
    ⟨fun τ h1 h2 => (dark τ h1 h2).1, fun τ h1 h2 => (dark τ h1 h2).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).1.1.band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => ⟨rest τ (by omega) h2, by rw [keep τ (by omega) h2]⟩⟩
    ⟨by linarith [B.2, hH.1], by linarith [A.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-! ## 4. The state `Sinks` at a common height -/

/-- In `Sinks` no target is more than `1/4` above `H`. -/
theorem ceil_of_sinks (F : Sinks r α c H a t) (hg : Inner w.1.n (plc r α c 0 k).1) : (tgt r α c t k).2 ≤ H + 1 / 4 := by
  by_cases ga : w.1.col k = a
  · rcases F with F | ⟨u, σ, F⟩
    · exact (F.kin k ⟨hg, ga⟩).1.2
    · exact (F.kin k ⟨hg, ga⟩).2.2
  · rcases F with F | ⟨u, σ, F⟩
    · rw [(F.foe k ⟨hg, ga⟩).2]; linarith
    · by_cases ku : k = u
      · rw [ku]; linarith [F.off.2.2, F.sunk.1]
      · rw [(F.foe k ⟨hg, ga⟩ ku).2]; linarith

/-- **In `Sinks` at the common height `Ξ` every target is strictly above the own row for `Ξ`**, however old it is. -/
theorem above_row (C : Cast r α c l l' a) (F : Sinks r α c H a t) (flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ)
    (hg : Inner w.1.n (plc r α c 0 k).1) : rowOf w.1.col Ξ k < (tgt r α c t k).2 := by
  have hΞ := (band_of_sinks C F flat).1
  have e1 : rowOf w.1.col Ξ k = Ξ - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := rfl
  have h1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
  rw [e1]
  by_cases ga : w.1.col k = a
  · rcases F with F | ⟨u, σ, F⟩
    · obtain ⟨f, -, ⟨hf, -⟩, -⟩ := C.hues
      have h2 := ((F.kin k ⟨hg, ga⟩).2 f hf).2
      have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
      rw [flat f hf.1] at h2
      unfold lag at h2
      rw [ga]; linarith
    · linarith [(F.kin k ⟨hg, ga⟩).2.1, F.sunk.2, hΞ.2]
  · rcases F with F | ⟨u, σ, F⟩
    · rw [(F.foe k ⟨hg, ga⟩).2]; linarith [hΞ.2]
    · by_cases ku : k = u
      · subst ku; linarith [F.off.2.1, hΞ.2]
      · rw [(F.foe k ⟨hg, ga⟩ ku).2]; linarith [hΞ.2]

/-- The wall at a common height. -/
theorem wall_of_sinks (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t)
    (hθ : H - 1 / 4 < θ) (G : Girt r α c b' θ a t) : Wall r α c b' θ (H + 1 / 4) a l' t := by
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  have B := band_of_sinks C F flat
  obtain ⟨k, -, ⟨hk, -⟩, -⟩ := G l
  have h1 := hk.2.1
  rw [flat k hk.1.1] at h1
  refine ⟨S.2.1, S.2.2, fun g hg => ?_, by linarith, G⟩
  obtain ⟨⟨h2, -⟩, h3, -⟩ := B.2 g hg
  exact ⟨⟨by linarith, by rw [flat g hg]; exact B.1.2⟩, by linarith, ceil_of_sinks F hg⟩

/-! ## 5. Which halves are girt -/

/-- Two followers of the last colour `a` at `θ` or higher. -/
theorem Girt.of_kin {k k' : Fin w.1.n} (h : MoveGuard r α c b' θ k t) (h' : MoveGuard r α c b' θ k' t) (ne : k ≠ k') (hk : w.1.col k = a) (hk' : w.1.col k' = a) : Girt r α c b' θ a t := fun i => by
  by_cases hi : k = i
  · exact ⟨k', k', ⟨h', h'⟩, ⟨fun h => ne (hi.trans h.symm), fun h => ne (hi.trans h.symm)⟩, .inl hk'⟩
  · exact ⟨k, k, ⟨h, h⟩, ⟨hi, hi⟩, .inl hk⟩

/-- Three followers of three colours at `θ` or higher; the colour `a` may be one of them. -/
theorem Girt.of_three {f g k : Fin w.1.n} (hf : MoveGuard r α c b' θ f t) (hg : MoveGuard r α c b' θ g t) (hk : MoveGuard r α c b' θ k t) (fg : w.1.col f ≠ w.1.col g)
    (fk : w.1.col f ≠ w.1.col k) (gk : w.1.col g ≠ w.1.col k) : Girt r α c b' θ a t := fun i => by
  by_cases h1 : f = i
  · subst h1
    exact ⟨g, k, ⟨hg, hk⟩, ⟨fun h => fg (by rw [h]), fun h => fk (by rw [h])⟩, .inr gk⟩
  by_cases h2 : g = i
  · subst h2
    exact ⟨f, k, ⟨hf, hk⟩, ⟨h1, fun h => gk (by rw [h])⟩, .inr fk⟩
  · exact ⟨f, g, ⟨hf, hg⟩, ⟨h1, h2⟩, .inr fg⟩

/-- **A follower on its old way to `H` is a guard** at every `θ ≤ H`. -/
theorem near_of_old (D : Duo r α c e b b' l l') (top : Tops r α c b b' Ξ l l' t) (hΞ : H ≤ Ξ) (hθ : θ ≤ H) (hk : Mate r α c b' k) (h : (tgt r α c t k).2 = H) : MoveGuard r α c b' θ k t :=
  ⟨hk, by rw [top.1 k (D.inner t hk.1)]; linarith, by rw [h]; exact hθ⟩

/-- A guarded half (task 7847) is girt at `Ξ`. -/
theorem girt_of_guarded (G : Guarded r α c b' Ξ a t) : Girt r α c b' Ξ a t := fun i => by
  obtain ⟨k, k', ⟨h1, h2⟩, h3⟩ := G i
  exact ⟨k, k', ⟨⟨h1.1, h1.2.1.ge, h1.2.2.ge⟩, h2.1, h2.2.1.ge, h2.2.2.ge⟩, h3⟩

/-! ## 6. The residual that is left, and the join -/

/-- **(b), what is left**: `l'` heads under its home line.  If its half is girt at `t` for some `θ > H - 1/4`, then the target of `l'` is not under the line to `θ`, and a second level comes. -/
def SlackLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t T : ℕ) : Prop :=
  UnderLine b' Ξ (tgt r α c t l') ∧ ∀ θ, H - 1 / 4 < θ → Girt r α c b' θ a t → ¬ UnderLine b' θ (tgt r α c t l') ∧ MoveSecond r α c b' θ Ξ l' t T

/-- **(a), what is left**: `l'` rests on top until its first look, at `q`.  If its half is girt at `t` for some `θ > H - 1/4`, then either its view at `q` is good and all followers of its half still stand at `Ξ`; or `θ < Ξ`, the view is
bad, `l'` gets a target that is not under the line to `θ`, and a second level comes. -/
def SlackTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t T : ℕ) : Prop :=
  tgt r α c t l' = plc r α c t l' ∧ ∃ q, ((t ≤ q ∧ ∀ τ, t ≤ τ → τ < q → ¬ r.Looks τ l') ∧ r.Looks q l') ∧ ∀ θ, H - 1 / 4 < θ → Girt r α c b' θ a t →
    plc r α c q l' = (b', Ξ) ∧
      ((((∃ Y, HomeX (plc r α c q) Y) ∨ Snd w.1.col (plc r α c q) l') ∧ ∀ f, Mate r α c b' f → (plc r α c q f).2 = Ξ) ∨
        ((θ < Ξ ∧ (¬ ∃ Y, HomeX (plc r α c q) Y) ∧ ¬ Snd w.1.col (plc r α c q) l') ∧ ¬ UnderLine b' θ (tgt r α c (q + 1) l') ∧ MoveSecond r α c b' θ Ξ l' (q + 1) T))

/-- What is left of `Slack` (task 7847). -/
def MoveLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t T : ℕ) : Prop :=
  SlackTop r α c b' H Ξ a l' t T ∨ SlackLow r α c b' H Ξ a l' t T

/-- The new residual is a part of the old one. -/
theorem MoveLeft.slack (hΞ : H ≤ Ξ) (h : MoveLeft r α c b' H Ξ a l' t T) : Slack r α c b' Ξ a l' t :=
  h.imp (fun h => h.1) fun h => ⟨h.1, fun G => (h.2 Ξ (by linarith) (girt_of_guarded G)).1 h.1⟩

/-- **`OldMove` made smaller**: as in task 7847, with `MoveLeft` for the leader that does not look. -/
structure OldLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (s t T : ℕ) : Prop where
  move : OldMove r α c b b' Ξ a l l' s t
  loose : (r.Looks t l ∧ MoveLeft r α c b' H Ξ a l' t T) ∨ (r.Looks t l' ∧ MoveLeft r α c b H Ξ a l t T)

/-- **The leader that does not look**, at a common height: what does not end the start is `MoveLeft`. -/
theorem loose_of_slack (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t)
    (h : Slack r α c b' Ξ a l' t) {u : ℕ} (hu : r.EpochsBetween 1 t u) (hE : r.EpochsBetween (restEpochs J N) u T) : MoveLeft r α c b' H Ξ a l' t T := by
  have D := O.duo
  have uT := epochs_le hE
  have hΞ := (band_of_sinks C F fun f hf => top.1 f (D.inner t hf)).1
  rcases h with still | ⟨low, -⟩
  swap
  · have hE := epochs_earlier (epochs_le hu) hE
    exact .inr ⟨low, fun θ hθ G => ⟨fun h => girt_ends O hH hN hJ C (wall_of_sinks D C S F top hθ G) h hE,
      girt_second O hH hN hJ C (wall_of_sinks D C S F top hθ G) (by linarith [hΞ.2]) low hE⟩⟩
  left
  refine ⟨still, ?_⟩
  obtain ⟨u', E, hu'⟩ := hu
  have hu' : u' ≤ u := hu'
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  have hex : ∃ q, t ≤ q ∧ r.Looks q l' := ⟨v, v1, v3⟩
  obtain ⟨q1, q2⟩ := Nat.find_spec hex
  have qv : Nat.find hex ≤ v := Nat.find_min' hex ⟨v1, v3⟩
  have nl : ∀ τ, t ≤ τ → τ < Nat.find hex → ¬ r.Looks τ l' := fun τ h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = q at q1 q2 qv nl
  refine ⟨q, ⟨⟨q1, nl⟩, q2⟩, fun θ hθ G => ?_⟩
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  obtain ⟨⟨M, -, x1⟩, keep⟩ := (wall_of_sinks D C S F top hθ G).waits O C q1 nl (by omega)
  have hx := (x1 still).trans top.2.2
  refine ⟨hx, ?_⟩
  obtain ⟨k, -, ⟨hk, -⟩, -⟩ := G l
  have kΞ := hk.2.1
  rw [flat k hk.1.1] at kΞ
  by_cases hB : (∃ Y, HomeX (plc r α c q) Y) ∨ Snd w.1.col (plc r α c q) l'
  · refine .inl ⟨hB, fun f hf => ?_⟩
    rcases hB with ⟨Y, h1, h2, -⟩ | hS
    · have h3 := (h2 b' l' (D.lead' q)).2
      rw [hx] at h3
      have h3 : Ξ = Y + offs b' b' / 4 := h3
      rw [SevenOver.offs_self] at h3
      rw [h1 f (hf.at D q).1]; linarith
    · have tm := team_le D (SevenLooseHalt.inside_of D hS)
      obtain ⟨X, ⟨-, h1⟩, h2⟩ := rows_of_good tm D.even (D.lead' q) M.spot (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C q) hS
      have eX : Ξ = X := congrArg Prod.snd (hx.symm.trans h1)
      subst eX
      refine (h2 f (hf.at D q).1.foll (hf.at D q).2).resolve_right fun h3 => ?_
      have h4 : rowOf w.1.col Ξ f < (plc r α c q f).2 := lt_of_lt_of_le (lt_min ?_ (above_row C F flat hf.1)) (keep f hf).2
      · exact absurd h3 h4.ne'
      rw [flat f hf.1]
      have h5 : rowOf w.1.col Ξ f = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := rfl
      have h6 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := Nat.cast_nonneg _
      linarith
  have hB : (¬ ∃ Y, HomeX (plc r α c q) Y) ∧ ¬ Snd w.1.col (plc r α c q) l' := not_or.1 hB
  have e1 := (D.look q2).2.1
  have hu' : UnderLine b' Ξ (tgt r α c (q + 1) l') := by
    refine break_under D (O.no_wait (by omega)) hx q2 hB ⟨k, (hk.1.at D q).1, ?_⟩
    have h1 := (M.band k hk.1.1).1.2
    have h2 := M.thin
    linarith
  have M' := M.next O (by omega) C (by rw [e1]; exact M.spot) hu'.1
  have hE' : r.EpochsBetween (restEpochs J N) (q + 1) T := epochs_earlier (by omega) hE
  have key : ¬ UnderLine b' θ (tgt r α c (q + 1) l') := fun h => girt_ends O hH hN hJ C M' h hE'
  exact .inr ⟨⟨kΞ.lt_of_ne fun h => key (by rw [h]; exact hu'), hB⟩, key, girt_second O hH hN hJ C M' (by linarith [hΞ.2]) hu' hE'⟩

/-- **`OldMove` made smaller.**  From `Cast`, `Sides` and `Sinks` the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls as `OldLoose` says. -/
theorem over_or_loose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldLoose r α c b b' H Ξ a l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_move D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  have top := V.call.early.top
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  have hu := epochs_earlier h2.le hE₀
  have hR := epochs_earlier (epochs_le hE₁) hE₂
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V, ?_⟩
  rcases V.slack with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨h, loose_of_slack O hH hN hJ C S' F' top h' hu hR⟩
  · exact .inr ⟨h, loose_of_slack O.symm hH.symm hN hJ C.symm ⟨S'.2, S'.1⟩ F' top.symm h' hu hR⟩

/-- **The join, from a rest**, `n ≥ 8`: as `SevenLastManyEightOld.over_or_never_moves`, with `OldLoose` in place of `OldMove`. -/
theorem over_or_never_loose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldLoose r α c b b' H Ξ a l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (SevenLastManyEightOld.over_or_never_moves D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (over_or_loose D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightMove

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
