module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightAligned

/-!
# Even teams, C1 with three or more colours: calls at a common height, `OneHue` closed and `EarlyCall` made smaller

Hub task 7840, after 7834 (`SevenLastManyEightAligned.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: of the two calls of `Left` (task 7834) the later one, `OneHue`, is closed in full (item 1 of the
task).  The early one, `EarlyCall`, is made smaller, not closed (item 2): `OldCall` is neither excluded nor shown to lead to the end of the start.  Items 3 and 4 are NOT treated.**

## The result, every even `n ≥ 8`

* **`oneHue_ends`**: from `OneHue`, in `Cast`, the start is over in `restEpochs` epochs.
* **`call_ends`**, more general: all followers rest at one height `Ξ`, both leaders are on top, `(b, Ξ)` and `(b', Ξ)`, one leader rests, and the other one heads for any point under its home line (`UnderLine`: straight down, or outside and
  not higher than `Ξ`).  Then the start is over in `restEpochs` epochs.  Nothing is asked of the colours of the halves, so neither `Crew` nor `Hues` is used.
* **`over_or_old`**: from `Cast`, `Sides`, `Sinks` at `s` the start is over within `2 + callEpochs` epochs, or the first call since `s` comes within **two** epochs (three in task 7834) and is an `OldCall`: an `EarlyCall`, and
  1. a follower has an old target; or
  2. one leader looks, and the other one heads for a point on or above its home line, and has not looked since `s`.

## The proof

* **Before `l'` moves** (`TopServed`).  Put the target of `l'` back to `(b', Ξ)`.  Then places and targets are a service in order: at the call by `order_top`, and after every look and move of the others (`SevenLastHeld.order_look`,
  `Six.Service.inOrder_stop`).  In a service with `l'` on top the half of `l'` rests (`serve_mate`), and **at most one follower does not rest at `Ξ` or on its row** (`serve_one_off`), since its leader `l` stands on its signal point.
* **After `l'` has left the top** (`Dim`) no view is good, of no robot `i`, with any colour for `i` itself (`shut_under`).
  A service has its level at the height of `l'`, under `Ξ`; but beside every robot a follower rests at `Ξ`.
  In a final phase let `k ≠ i` be a follower at `Ξ`.  If `k` has the last colour `a`, a follower of another colour would have to stand above `Ξ`.  If not, every follower of the colour `a` but `i` is strictly between `Ξ` and its row; so
  the two followers of the colour `a` are `i` and the one follower that does not rest; all others rest, fit only at `Ξ`, and have the colour of `k`.  But `Cast` has two other colours.
* So followers keep their targets, `l'` stays under its line (`Dim.next`), and `SevenLastAloneAfter.dark_over` ends the start (`TopServed.ends`).
* **The early call.**  A leader that looks without calling gets no target above its place (`look_not_up`: homecoming, break, or a final phase in which each leader has a follower of its colour), and this lasts (`looked_low`).  After two epochs
  without a call all followers rest (`SevenLastManyEightAligned.rests`) and both leaders have looked; then `rest_call_ends` applies.

**By hand, with no theorem, why `OldCall` stays open.**  A follower with an old target that moves off `Ξ` spoils the service, but not for ever.  If it stands between `Ξ` and its row when its leader comes to its signal point, the places are a
service again.  If `Ξ > H`, the other followers go to `H`, and a leader that breaks can stop at `(b, H)`, or pass the signal point for the level `H` of a follower that it has called before; then the places can be a service of the level `H`.
So the argument "after the first wrong move no view is good" fails, and an invariant over the two levels `Ξ` and `H` is missing.  No run was searched for this file, and no run that reaches `OldCall` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction, and
`False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.
*Cast* is `C`, *Sides* is `S`, *Sinks* is `F`, *three* says that beside every robot there is a follower of the half of `l'`, *no call* is `nc : ¬ Calling` (at `t`, or at all times from `s` to before `v`, with `hv : v ≤ T`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`oneHue_ends`** | Open, `8 ≤ n`, Low, Sizes, Cast, `call : Calling`, `V : OneHue` at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| **`call_ends`** | Open, `8 ≤ n`, Low, Sizes, Cast, `top : Tops`, `still` (all followers rest), `hl` (`l` rests), `hl'` (the target of `l'` is `UnderLine`) at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| **`rest_call_ends`** | Open, `8 ≤ n`, Low, Sizes, Cast, Sides, `top : Tops`, `look` (a leader looks), `still`, `n1`, `n2` (the leader that does not look does not climb), `restEpochs` epochs | PROVED here, over time: `False` |
| **`over_or_old`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `OldCall` before `v` |
| **`over_or_never_called`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `over_or_never_common`; `LeaderLeft`, `EightLeft` and `OldCall` are OPEN |
| `TopServed.ends` | Open, Low, Sizes, Cast, three, `L : TopServed` at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| `TopServed.next` | Duo, three, `L : TopServed` | PROVED here, one event |
| `Dim.next` | Open, `t ≤ T`, Cast, three, `M : Dim` | PROVED here, one event |
| `Dim.blind` | Duo, Cast, three, `M : Dim` | PROVED here, one state |
| `look_not_up` | Open, `t ≤ T`, Cast, Sides, Sinks, no call, `hl` (`l'` looks) | PROVED here, one look |
| `looked_low` | Open, Cast, Sides, Sinks at `s`, no call, `h1`, `h2`, `hl` (`l'` looks at `q`, from `s` to before `v`) | PROVED here, over time |
| `ClimbsOff.high` | `hb : b ≠ 0`, `V : ClimbsOff`, `hx` (`l` is at the height `Ξ`) | PROVED here, one state |
| `target_on_column` | Duo, `hf` (a follower) | PROVED here, one state |
| `shut_under` | `tm : Team`, `n` even, `hl`, `hu` (`l'` leads `b'` and is `UnderLine`), `at_` (beside every robot a follower at `Ξ`), `top` (no follower above `Ξ`), `one` (all followers but one at `Ξ` or on their rows), `last`, `kin`, `hues` (the colours, as in `Cast`) | PROVED here, one state |
| `order_top` | `tm : Team`, `hue` (followers of two colours), `flat` (all followers at `Ξ`), `home` (leaders on top) | PROVED here, one state |
| `serve_of_order` | `hC : InOrder`, `hk`, `kΞ` (a follower at `Ξ`) | PROVED here, one state |
| `serve_mate`, `serve_one_off`, `top_no_signal` | `tm : Team`, `hl`, `hx` (`l'` leads `b'` and is on top); `S : Serve` for the first two; `hf`, `o` (a follower of the half of `l'`) for the first and the third; `two` (there are only the two leaders) for `serve_one_off` | PROVED here, one state |
| `serve_band` | `S : Serve`, `hf` (a follower) | PROVED here, one state |
| `UnderLine.mix`, `UnderLine.sink`, `UnderLine.weak`, `not_underLine_top` | `hb : b ≠ 0`, `h` (on or under the line), `h' : UnderLine`, `g0`, `g1` for `mix`; `h : UnderLine`, `h1`, `h2` (not further inside than `2/5` or before, not higher) for `sink`; `h : UnderLine` for `weak`; none for the last | PROVED here |
| `UnderLine`, `TopServed`, `Dim`, `ClimbsOff`, `OldCall`, `callEpochs` | | DEFINED |
| No state after `Sinks` is an `OldCall`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OneHue` or `OldCall` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`OldCall`, both kinds** (the rest of item 2 of the task): the first call since `s`, within two epochs, while a follower has an old target; or while the leader that does not look climbs with a target older than `s`.
* So `over_or_old` and `over_or_never_called` keep an alternative (item 3 of the task).
* **Colours outside `Cast`** (item 4): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `over_or_never_called` says nothing about it.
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

namespace SevenLastManyEightCalls

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown)
open SevenLastManyEightRest (restEpochs Shut Blind foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks)
open SevenLastManyEightAligned (Tops Calling Homeward OnLine OneHue EarlyCall Left lateEpochs over_of_homeward over_or_left)

/-! ## 1. Places: no level fits under a leader that has left the top -/

section places

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β γ Ξ : ℝ} {l l' k f g : Fin n} {a : Fin m} {p q : ℝ × ℝ}

/-- The point `p` is not strictly inside the base `b` and strictly under the home line to `Ξ`, which is taken level from `2/5` on. -/
def UnderLine (b Ξ : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ offs b p.1 ∧ p.2 < Ξ + min (offs b p.1) (2 / 5) / 4

/-- A move towards a point under the line, from the line or from under it, comes under the line. -/
theorem UnderLine.mix (hb : b ≠ 0) (h : 0 ≤ offs b p.1 ∧ p.2 ≤ Ξ + min (offs b p.1) (2 / 5) / 4) (h' : UnderLine b Ξ q) (g0 : 0 < γ) (g1 : γ ≤ 1) :
    UnderLine b Ξ (partWay p q γ) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have o : offs b (partWay p q γ).1 = offs b p.1 + γ * (offs b q.1 - offs b p.1) := offs_mix hb _ _ _
  have y : (partWay p q γ).2 = p.2 + γ * (q.2 - p.2) := rfl
  have c : min (offs b p.1) (2 / 5) + γ * (min (offs b q.1) (2 / 5) - min (offs b p.1) (2 / 5)) ≤ min (offs b p.1 + γ * (offs b q.1 - offs b p.1)) (2 / 5) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (min_le_left (offs b p.1) (2 / 5))), mul_nonneg g0.le (sub_nonneg.2 (min_le_left (offs b q.1) (2 / 5)))]
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (min_le_right (offs b p.1) (2 / 5))), mul_nonneg g0.le (sub_nonneg.2 (min_le_right (offs b q.1) (2 / 5)))]
  unfold UnderLine
  rw [o, y]
  refine ⟨by nlinarith [mul_nonneg g0.le h3, mul_nonneg (sub_nonneg.2 g1) h1], ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h2), mul_pos g0 (sub_pos.2 h4)]

theorem UnderLine.weak (h : UnderLine b Ξ p) : 0 ≤ offs b p.1 ∧ p.2 ≤ Ξ + min (offs b p.1) (2 / 5) / 4 := ⟨h.1, h.2.le⟩

/-- A blind look keeps a leader under the line. -/
theorem UnderLine.sink (h : UnderLine b Ξ p) (h1 : min (2 / 5) (offs b p.1) ≤ offs b q.1) (h2 : q.2 ≤ p.2) : UnderLine b Ξ q := by
  have h3 : min (offs b p.1) (2 / 5) ≤ min (offs b q.1) (2 / 5) := le_min ((min_comm _ _).trans_le h1) (min_le_right _ _)
  exact ⟨(le_min (by norm_num) h.1).trans h1, by linarith [h.2]⟩

/-- The top is not under the line. -/
theorem not_underLine_top : ¬ UnderLine b Ξ (b, Ξ) := by
  rintro ⟨-, h⟩
  have h : Ξ < Ξ + min (offs b b) (2 / 5) / 4 := h
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h
  linarith

/-- **No level fits**, for any robot that looks and any colour that it takes for its own.  The leader `l'` is under its line to `Ξ`; beside every robot some follower is at `Ξ`; no follower is above `Ξ`; all followers but at most one are at
`Ξ` or on their rows; two followers have the last colour `a`, and the others have two colours. -/
theorem shut_under (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hu : UnderLine b' Ξ (x l')) (at_ : ∀ i, ∃ k, k ≠ i ∧ Foll n (x k).1 ∧ (x k).2 = Ξ)
    (top : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ) (one : ∃ g, ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') : Shut x col := by
  intro i c v X hc cf hS
  obtain ⟨k, ki, hk, kΞ⟩ := at_ i
  rcases hS with hS | hS
  · have h1 := lead_in_service tm ho hl hu.1 hc hS
    have h2 := foll_le hk (.inl hS)
    have h3 := hu.2
    rw [h1] at h3
    have h3 : X + v < Ξ + min (offs b' b') (2 / 5) / 4 := h3
    rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h3
    linarith
  -- a final phase: the height of every follower but `i`
  have ht : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun f hf h => by
    have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem f) h).1
    rwa [cf f hf h] at h1
  have rel : ∀ f, f ≠ i → Foll n (x f).1 → Ξ + rk (palette col) (col k) - rk (palette col) (col f) - 1 / 2 ≤ (x f).2 ∧
      (x f).2 ≤ Ξ + rk (palette col) (col k) - rk (palette col) (col f) + 1 / 2 := fun f hf h => by
    have h1 := abs_le.1 (ht f hf h)
    have h2 := abs_le.1 (ht k ki hk)
    rw [kΞ] at h2
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have k1 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
  have low : ∀ f, Foll n (x f).1 → col f ≠ a → (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := fun f hf h => by exact_mod_cast last f hf h
  obtain ⟨f₁, f₂, ⟨⟨h1, n1⟩, h2, n2⟩, ne⟩ := hues
  by_cases ka : col k = a
  · obtain ⟨f, fi, hf, fa⟩ : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ col f ≠ a := by
      by_cases h : f₁ = i
      · exact ⟨f₂, fun h' => ne (by rw [h, h']), h2, n2⟩
      · exact ⟨f₁, h, h1, n1⟩
    have := (rel f fi hf).1
    rw [ka] at this
    linarith [low f hf fa, top f hf]
  obtain ⟨g, hg⟩ := one
  -- a follower off `i` and `g` is at `Ξ` and has the colour of `k`
  have off : ∀ f, f ≠ i → f ≠ g → Foll n (x f).1 → col f = col k := fun f fi fg hf => by
    have h3 := rel f fi hf
    rcases hg f hf fg with h4 | h4
    · refine SevenLastFalls.rk_close (mem_palette col f) (mem_palette col k) (abs_lt.2 ⟨by linarith [h3.2], by linarith [h3.1]⟩)
    · have h5 : rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl
      linarith [h3.1]
  obtain ⟨h, h', ⟨⟨kh, ah⟩, kh', ah'⟩, hh⟩ := kin
  have mem : ∀ j, Foll n (x j).1 → col j = a → j = i ∨ j = g := fun j hj ja => by
    by_contra hn
    push Not at hn
    exact ka ((off j hn.1 hn.2 hj).symm.trans ja)
  have both : ∀ f, col f ≠ a → f ≠ i ∧ f ≠ g := fun f fa => by
    rcases mem h kh ah with rfl | rfl <;> rcases mem h' kh' ah' with h3 | h3
    · exact absurd h3.symm hh
    · exact ⟨fun q => fa (by rw [q]; exact ah), fun q => fa (by rw [q, ← h3]; exact ah')⟩
    · exact ⟨fun q => fa (by rw [q, ← h3]; exact ah'), fun q => fa (by rw [q]; exact ah)⟩
    · exact absurd h3.symm hh
  exact ne ((off f₁ (both f₁ n1).1 (both f₁ n1).2 h1).trans (off f₂ (both f₂ n2).1 (both f₂ n2).2 h2).symm)

/-- **Everybody at one height, both leaders on top**: with all robots at rest this is a service in order. -/
theorem order_top (tm : Team x col e) (hue : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f') (flat : ∀ f, Foll n (x f).1 → (x f).2 = Ξ)
    (home : ∀ β p, Leads x β p → x p = (β, Ξ)) : Service.InOrder col x x Ξ := by
  refine ⟨.inl ⟨⟨hue, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (flat f hf)⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
  · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
    exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact home β p hp, by rw [onWay_zero]; exact home β p hp,
      fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
  · rw [home β p hp]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
  · rw [home β p hp]; unfold row
    have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    show Ξ - _ ≤ Ξ
    linarith

/-- A leader on top holds no signal. -/
theorem top_no_signal (tm : Team x col e) (hl : Leads x b' l') (hx : x l' = (b', Ξ)) (hf : Foll n (x f).1) (o : Own b' (x f).1) : x l' ≠ signalFor col x b' Ξ f := by
  intro h
  have := (tm.way_facts (col := col) (Ξ := Ξ) hl.1 hf o zero_le_one le_rfl).2.2.2.2.2.1
  rw [onWay_one, ← h, hx] at this
  exact one_ne_zero (this rfl)

/-- With a follower at `Ξ` an orderly state is a service. -/
theorem serve_of_order (hC : Service.InOrder col x y Ξ) (hk : Foll n (x k).1) (kΞ : (x k).2 = Ξ) : Serve col x y Ξ := by
  rcases hC.1 with ⟨S, -⟩ | F
  · exact S
  exfalso
  have h1 := (abs_le.1 (F.foll k hk).2.1).2
  unfold gap at h1
  linarith [rowOf_le col Ξ k]

/-- In a service the followers of a leader on top rest. -/
theorem serve_mate (tm : Team x col e) (S : Serve col x y Ξ) (hl : Leads x b' l') (hx : x l' = (b', Ξ)) (hf : Foll n (x f).1) (o : Own b' (x f).1) : y f = x f := by
  rcases (S.foll f hf).2 with ⟨h, -⟩ | ⟨-, -, -, β, q, hq, oq, h1, -⟩
  · exact h
  exfalso
  obtain rfl := own_unique hl.1 hq.1 (tm.onCol hf) o oq
  obtain rfl := tm.lead_one hl hq
  exact top_no_signal tm hl hx hf o h1

/-- **In a service with one leader on top at most one follower does not rest at the level or on its row.** -/
theorem serve_one_off (tm : Team x col e) (S : Serve col x y Ξ) (hl : Leads x b' l') (hx : x l' = (b', Ξ)) (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) :
    ∃ g, ∀ f, Foll n (x f).1 → f ≠ g → y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) := by
  by_cases h : ∃ g, Foll n (x g).1 ∧ ¬ (y g = x g ∧ ((x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g))
  swap
  · push Not at h
    exact ⟨l', fun f hf _ => h f hf⟩
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, fun f hf fg => ?_⟩
  by_contra h'
  have key : ∀ j, Foll n (x j).1 → ¬ (y j = x j ∧ ((x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j)) → Base n b ∧ Own b (x j).1 ∧ x l = signalFor col x b Ξ j := by
    intro j hj h
    obtain ⟨-, -, -, β, q, hq, oq, h1, -⟩ := (S.foll j hj).2.resolve_left h
    rcases two β q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hq.1, oq, h1⟩
    · exact absurd h1 (top_no_signal tm hl hx hj oq)
  obtain ⟨hb, o1, s1⟩ := key f hf h'
  obtain ⟨-, o2, s2⟩ := key g hg h
  exact fg (ray_one (col := col) (Ξ := Ξ) tm hb hf o1 hg o2 one_pos le_rfl zero_le_one le_rfl (by rw [onWay_one, onWay_one, ← s1, ← s2])).2

/-- In a service every follower and its target are between the level and the row of the follower. -/
theorem serve_band (S : Serve col x y Ξ) (hf : Foll n (x f).1) : (rowOf col Ξ f ≤ (x f).2 ∧ (x f).2 ≤ Ξ) ∧ rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ Ξ := by
  have h := rowOf_le col Ξ f
  rcases (S.foll f hf).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, -⟩
  · rw [h1, h2]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
  · rw [h1, h2]; exact ⟨⟨le_rfl, by linarith⟩, le_rfl, by linarith⟩
  · exact ⟨⟨h1.trans h2, h3⟩, h1, h2.trans h3⟩

end places

/-! ## 2. The run after a call while the other leader leaves the top -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p k : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v τ : ℕ}

/-- The target of a follower is on its column. -/
theorem target_on_column (D : Duo r α c e b b' l l') {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) (t : ℕ) : (tgt r α c t f).1 = (plc r α c t f).1 := by
  have hi := D.inner t hf
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  exact (Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi)).trans (Settle.inner_at D.n5 (D.cells t) hi).symm

/-- **`l'` is still on top, `(b', Ξ)`, and would the target of `l'` be there too, the state would be a service in order**; the followers of the half of `l'` are at `Ξ`. -/
structure TopServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (t : ℕ) : Prop where
  top : plc r α c t l' = (b', Ξ)
  aim : UnderLine b' Ξ (tgt r α c t l')
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', Ξ)) Ξ
  mate : ∀ g, Mate r α c b' g → (plc r α c t g).2 = Ξ

/-- **`l'` has left the top**: it is under its line and goes to a point under it; the followers of its half rest at `Ξ`; every follower is, with its target, between `Ξ` and its row, and all but at most one rest at `Ξ` or on their rows. -/
structure Dim (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop where
  under : UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l')
  mate : ∀ g, Mate r α c b' g → (plc r α c t g).2 = Ξ ∧ (tgt r α c t g).2 = Ξ
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (rowOf w.1.col Ξ g ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Ξ) ∧ rowOf w.1.col Ξ g ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ Ξ
  one : ∃ g, ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → (tgt r α c t f).2 = (plc r α c t f).2 ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)

/-- **After `l'` has left the top** there is no home line, and no view is good, of no robot. -/
theorem Dim.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (M : Dim r α c b' Ξ l' t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    obtain ⟨k, hk, -⟩ := three l
    obtain rfl : H' = Ξ := (h1 k (hk.at D t).1).symm.trans (M.mate k hk).1
    obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
    have h5 := M.under.1.2
    rw [h4, min_eq_left h3] at h5
    exact lt_irrefl _ h5
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · exact .inl out
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  refine .inr (shut_under (a := a) tm D.even (D.lead' t) M.under.1 (fun i => ?_) (fun f hf => (M.band f (inn hf)).1.2) ?_ (fun f hf h => C.last f ⟨inn hf, h⟩) ?_ ?_)
  · obtain ⟨k, hk, ki⟩ := three i
    exact ⟨k, ki, (hk.at D t).1.foll, (M.mate k hk).1⟩
  · obtain ⟨g, hg⟩ := M.one
    exact ⟨g, fun f hf fg => (hg f (inn hf) fg).2⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.kin
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩

/-- One event. -/
theorem Dim.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (M : Dim r α c b' Ξ l' t) :
    Dim r α c b' Ξ l' (t + 1) := by
  have D := O.duo
  obtain ⟨hH, hB⟩ := M.blind D C three
  have keep : ∀ g, Inner w.1.n (plc r α c 0 g).1 → tgt r α c (t + 1) g = tgt r α c t g := fun g hg => hB.stay O ht hH (D.inner t hg)
  have go : ∀ g, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := fun g => by
    rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · exact ⟨γ, g0, g1, by rw [e1]; rfl⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [e1]; ring⟩
  refine ⟨?_, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨u1, u2⟩ := M.under
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, u2⟩
      rcases g0.eq_or_lt with rfl | g0
      · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]; exact u1
      · exact .mix D.b0' u1.weak u2 g0 g1
    · have h := D.bad_mono hl ⟨hH, hB.not_snd D l'⟩
      rw [e1]
      exact ⟨u1, u1.sink h.1 h.2⟩
  · obtain ⟨h1, h2⟩ := M.mate g hg
    obtain ⟨γ, -, -, h3⟩ := go g
    rw [h3, keep g hg.1, h1, h2]; exact ⟨by ring, rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    obtain ⟨γ, g0, g1, h5⟩ := go g
    rw [h5, keep g hg]
    exact ⟨⟨SevenLastManyEightLook.mix_ge g0 g1 h1 h3, SevenLastManyEightLook.mix_le g0 g1 h2 h4⟩, h3, h4⟩
  · obtain ⟨g, hg⟩ := M.one
    refine ⟨g, fun f hf fg => ?_⟩
    obtain ⟨h1, h2⟩ := hg f hf fg
    obtain ⟨γ, -, -, h3⟩ := go f
    rw [h3, keep f hf, h1, sub_self, mul_zero, add_zero]; exact ⟨rfl, h2⟩

/-- **One event while `l'` is on top with a target under its line**: the service goes on, or `l'` has left the top. -/
theorem TopServed.next (D : Duo r α c e b b' l l') (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (L : TopServed r α c b' Ξ e l' t) :
    TopServed r α c b' Ξ e l' (t + 1) ∨ Dim r α c b' Ξ l' (t + 1) := by
  obtain ⟨hp, ha, tm, hC, mate⟩ := L
  obtain ⟨k, hk, -⟩ := three l
  have hk' := hk.at D t
  have S := serve_of_order hC hk'.1.foll (mate k hk)
  have fl : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → f ≠ l' := fun h h' => D.inner t h b' (D.lead' t).1 (h' ▸ (D.lead' t).2)
  have rest : ∀ g, Mate r α c b' g → tgt r α c t g = plc r α c t g := fun g hg => by
    have := serve_mate tm S (D.lead' t) hp (hg.at D t).1.foll (hg.at D t).2
    rwa [Function.update_of_ne (fl hg.1)] at this
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have il' : i ≠ l' := fun h => by
      rw [← h, q1, h, hp] at ha
      exact not_underLine_top ha
    have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    have hk := SevenLastHeld.order_look tm hC q3 (by rw [Function.update_of_ne il']; exact q1)
    have ex : Function.update (Function.update (tgt r α c t) l' (b', Ξ)) i (tgt r α c (t + 1) i) = Function.update (tgt r α c (t + 1)) l' (b', Ξ) := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_of_ne il']
      rw [Function.update_of_ne hj]
      by_cases hj' : j = l'
      · rw [hj', Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj', Function.update_of_ne hj', oth j hj]
    rw [ex] at hk
    exact .inl ⟨by rw [q2]; exact hp, by rw [oth l' il'.symm]; exact ha, by rw [q2]; exact tm, by rw [q2]; exact hk, fun g hg => by rw [q2]; exact mate g hg⟩
  -- a move
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have mate' : ∀ g, Mate r α c b' g → (plc r α c (t + 1) g).2 = Ξ := fun g hg => by rw [e1, rest g hg, mix_self]; exact mate g hg
  have hs := Service.inOrder_stop tm hC (s := fun i => if i = l' then 0 else β i) (fun i => by
    by_cases hi : i = l'
    · simp [hi]
    · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
  have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) l' (b', Ξ) j) ((fun i => if i = l' then (0 : ℝ) else β i) j)) =
      Function.update (plc r α c (t + 1)) l' (b', Ξ) := by
    funext j
    by_cases hj : j = l'
    · rw [hj, Function.update_self, Function.update_self, hp, mix_self]
    · simp only [ite_eq_right hj]
      rw [Function.update_of_ne hj, Function.update_of_ne hj, e1]
  rw [ex, ← funext e2] at hs
  rcases (b0 l').eq_or_lt with hz | hz
  · have hp' : plc r α c (t + 1) l' = (b', Ξ) := by
      rw [e1, ← hz, ← hp]; unfold partWay; simp
    have e3 : Function.update (plc r α c (t + 1)) l' (b', Ξ) = plc r α c (t + 1) := by rw [← hp']; exact Function.update_eq_self _ _
    rw [e3] at hs
    exact .inl ⟨hp', by rw [e2]; exact ha, hs.1, hs.2, mate'⟩
  -- `l'` has left the top
  obtain ⟨tm', hC'⟩ := hs
  have pf : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Function.update (plc r α c (t + 1)) l' (b', Ξ) f = plc r α c (t + 1) f ∧
      Function.update (tgt r α c (t + 1)) l' (b', Ξ) f = tgt r α c (t + 1) f := fun h => ⟨Function.update_of_ne (fl h) _ _, Function.update_of_ne (fl h) _ _⟩
  have ff : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Foll w.1.n (Function.update (plc r α c (t + 1)) l' (b', Ξ) f).1 := fun h => by
    rw [(pf h).1]; exact (D.inner (t + 1) h).foll
  have S' := serve_of_order hC' (ff hk.1) (by rw [(pf hk.1).1]; exact mate' k hk)
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have hw : Wide b' b' := by
    have := (D.lead' t).2
    rwa [hp] at this
  have two : ∀ β p, Leads (Function.update (plc r α c (t + 1)) l' (b', Ξ)) β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
    rintro β p ⟨h1, h2⟩
    by_cases h : p = l'
    · rw [h, Function.update_self] at h2
      exact .inr ⟨wide_unique D.n5 h1 (D.lead' 0).1 h2 hw, h⟩
    · rw [Function.update_of_ne h] at h2
      exact D.third ⟨h1, h2⟩
  obtain ⟨g, hg⟩ := serve_one_off tm' S' (b' := b') (l' := l') ⟨(D.lead' 0).1, by rw [Function.update_self]; exact hw⟩ (Function.update_self _ _ _) two
  refine .inr ⟨⟨?_, by rw [e2]; exact ha⟩, fun g hg => ⟨mate' g hg, by rw [e2, rest g hg]; exact mate g hg⟩, fun g hg => ?_, g, fun f hf fg => ?_⟩
  · rw [e1]
    refine .mix D.b0' ?_ ha hz (b1 l')
    rw [hp]
    show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
    rw [SevenOver.offs_self]; norm_num
  · have h := serve_band S' (ff hg)
    rwa [(pf hg).1, (pf hg).2] at h
  · have h := hg f (ff hf) fg
    rw [(pf hf).1, (pf hf).2] at h
    exact ⟨congrArg Prod.snd h.1, h.2⟩

/-- **From the moment of a call with `l'` about to leave the top the start is over in time.** -/
theorem TopServed.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (three : ∀ i, ∃ k, Mate r α c b' k ∧ k ≠ i) (L : TopServed r α c b' Ξ e l' s)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → TopServed r α c b' Ξ e l' t ∨ Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl L
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next D three
      · exact .inr (h.next O (by omega) C three)
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have dim : ∀ t, v ≤ t → t ≤ T → Dim r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      refine (run v v1 (by omega)).resolve_left fun h => ?_
      have := L.aim
      rw [← v4, h.top] at this
      exact not_underLine_top this
    | succ t ht ih => exact fun hT => (ih (by omega)).next O (by omega) C three
  obtain ⟨k, hk, -⟩ := three l
  have B := (dim u₁ (by omega) uT).under
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 1 / 2) D O.frame hH hN hJ hk.1
    ⟨fun τ h1 h2 => ((dim τ (by omega) h2).blind D C three).1, fun τ h1 h2 => ((dim τ (by omega) h2).blind D C three).2.not_snd D l',
      fun τ h1 h2 i hi => by
        have h3 := ((dim τ (by omega) h2).band i (D.inner 0 hi)).1.1
        have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
        have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        linarith,
      fun τ h1 h2 => (dim τ (by omega) h2).mate k hk⟩
    ⟨by linarith [B.1.2, hH.1], by linarith [B.2.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-- **A call at a common height while the other leader leaves the top ends the start.**  All followers rest at `Ξ`, both leaders are on top, `l` rests, and `l'` goes to any point under its home line.  Nothing is asked of the colours of the halves. -/
theorem call_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (top : Tops r α c b b' Ξ l l' s)
    (still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → tgt r α c s f = plc r α c s f) (hl : tgt r α c s l = plc r α c s l) (hl' : UnderLine b' Ξ (tgt r α c s l'))
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have home : ∀ β p, Leads (plc r α c s) β p → plc r α c s p = (β, Ξ) := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact top.2.1
    · exact top.2.2
  have tm : Team (plc r α c s) w.1.col e := team_le D fun β p hp => by rw [home β p hp]; exact (SevenOver.offs_self β).le
  have hy : Function.update (tgt r α c s) l' (b', Ξ) = plc r α c s := by
    funext i
    by_cases hi : i = l'
    · rw [hi, Function.update_self, top.2.2]
    rw [Function.update_of_ne hi]
    rcases tm.foll_or i with hf | ⟨β, hf⟩
    · exact still i (D.inner 0 (SevenLooseHalt.inner_of tm hf))
    · rcases D.third hf with ⟨-, rfl⟩ | ⟨-, h⟩
      · exact hl
      · exact absurd h hi
  obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
  refine TopServed.ends O hH hN hJ C (fun i => ?_) ⟨top.2.2, hl', tm, ?_, fun g hg => top.1 g (hg.at D s).1⟩ hE
  · obtain ⟨f, -, -, fi, -, ⟨hf, of⟩, -⟩ := SevenLastBadInside.others_of tm D.even n8 (D.lead' s).1 i
    exact ⟨f, Mate.of D ⟨SevenLooseHalt.inner_of tm hf, of⟩, fi⟩
  · rw [hy]
    exact order_top tm ⟨f, g, (D.inner s hf.1).foll, (D.inner s hg.1).foll, ne⟩ (fun f hf => top.1 f (SevenLooseHalt.inner_of tm hf)) home

/-- **`OneHue` does not occur while enough epochs are left before the end of an open start.** -/
theorem oneHue_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (call : Calling r α c b b' l l' s) (V : OneHue r α c b' Ξ l' s)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨⟨Ξ', top⟩, look⟩ := call
  obtain ⟨still, dive, -⟩ := V
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells s)
  obtain rfl : Ξ' = Ξ := (top.1 g hg).symm.trans (still g (D.inner 0 hg)).1
  have hu : UnderLine b' Ξ' (tgt r α c s l') := ⟨dive.1.2, by
    have : 0 ≤ min (offs b' (tgt r α c s l').1) (2 / 5) := le_min dive.1.2 (by norm_num)
    linarith [dive.2.1]⟩
  refine call_ends O n8 hH hN hJ C top (fun f hf => ?_) ?_ hu hE
  · obtain ⟨h1, h2⟩ := still f hf
    exact Prod.ext (target_on_column D hf s) (h2.trans h1.symm)
  · rcases look with h | h
    · exact (D.look h).1
    · rw [(D.look h).1, top.2.2] at hu
      exact absurd hu not_underLine_top

/-! ## 3. The early call, made smaller, and the result -/

/-- The target of a leader is not strictly inside, on or above the home line to `Ξ`, and not the top itself. -/
def ClimbsOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  0 ≤ offs b (tgt r α c t l).1 ∧ Ξ + min (offs b (tgt r α c t l).1) (2 / 5) / 4 ≤ (tgt r α c t l).2 ∧ tgt r α c t l ≠ (b, Ξ)

/-- A leader on top whose target is not above its place does not climb. -/
theorem ClimbsOff.high (hb : b ≠ 0) (V : ClimbsOff r α c b Ξ l t) (hx : (plc r α c t l).2 = Ξ) : ¬ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
  obtain ⟨h1, h2, h3⟩ := V
  intro h
  rw [hx] at h
  have h4 : 0 ≤ min (offs b (tgt r α c t l).1) (2 / 5) := le_min h1 (by norm_num)
  have h5 : offs b (tgt r α c t l).1 = 0 := by
    rcases min_choice (offs b (tgt r α c t l).1) (2 / 5) with h6 | h6 <;> rw [h6] at h2 h4
    · linarith
    · linarith
  exact h3 (Prod.ext (SevenHaltSix.base_of_offs hb h5) (by show (tgt r α c t l).2 = Ξ; linarith))

/-- **One look of a leader that does not call** gives no target above its place. -/
theorem look_not_up (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (nc : ¬ Calling r α c b b' l l' t)
    (hl : r.Looks t l') : (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rcases SevenLastManyEightAligned.good_view O C S F (D.lead' t) hS with ⟨a', ha, X, hF⟩ | h
    swap
    · exact absurd ⟨h, .inr hl⟩ nc
    have hin := SevenLooseHalt.inside_of D hS
    have tm := team_le D hin
    have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
      intro β p hp
      have h4 := hin β p hp
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
      · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
    have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := by
      obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
      have hf := (D.inner t hf.1).foll
      have hg := (D.inner t hg.1).foll
      by_contra h
      push Not at h
      exact ne (SevenLooseHalt.one_colour tm (D.lead' t) hF hg hf (fun h' => h g hg (by rw [← SevenSeenOver.lev_gap, h', sub_self])) (fun h' => h f hf (by rw [← SevenSeenOver.lev_gap, h', sub_self])))
    refine (SevenHaltSix.final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hF hex).2 fun β p hp => ?_
    obtain ⟨h, -, ⟨hh, -⟩, -⟩ := C.kin
    exact ⟨h, (D.inner t hh.1).foll, hh.2.trans (C.leads D β p hp).symm⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  swap
  · exact (D.bad_mono hl ⟨hH, hS⟩).2
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', h, β, g0, g1, hz⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, w', -, -, t', β, g0, g1, hz, -, hG⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := h.2.1 b' l' (D.lead' t)
    rw [hz]
    show (plc r α c t l').2 + β * (H' - (plc r α c t l').2) ≤ _
    nlinarith
  · rw [h]
  · exact absurd h hS
  · rw [hz]; exact (SevenMixed.goes_mono D.b0' hG g0 g1).2

/-- **A leader that has looked since `s` does not aim above its place**, as long as nobody calls. -/
theorem looked_low (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) {q : ℕ} (h1 : s ≤ q) (h2 : q < v) (hl : r.Looks q l') : (tgt r α c v l').2 ≤ (plc r α c v l').2 := by
  have D := O.duo
  have low : ∀ t, s ≤ t → t < v → r.Looks t l' → (tgt r α c (t + 1) l').2 ≤ (plc r α c (t + 1) l').2 := fun t h1 h2 hl => by
    obtain ⟨S', F'⟩ := (SevenLastManyEightAligned.lasts O C S F hv nc t h1 h2.le).1
    rw [(D.look hl).2.1]
    exact look_not_up O (by omega) C S' F' (nc t h1 h2) hl
  have : ∀ t, q + 1 ≤ t → t ≤ v → (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => low q h1 h2 hl
    | succ t ht ih =>
      intro hT
      by_cases h : r.Looks t l'
      · exact low t (by omega) (by omega) h
      rcases D.one t l' with ⟨γ, -, g1, e1, e2⟩ | ⟨h', -⟩
      · have ih := ih (by omega)
        rw [e2, e1]
        show _ ≤ (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2)
        nlinarith
      · exact absurd h' h
  exact this v h2 le_rfl

/-- **A call while all followers rest and no leader climbs ends the start.** -/
theorem rest_call_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (top : Tops r α c b b' Ξ l l' s)
    (look : r.Looks s l ∨ r.Looks s l') (still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → tgt r α c s f = plc r α c s f)
    (n1 : r.Looks s l → ¬ ClimbsOff r α c b' Ξ l' s) (n2 : r.Looks s l' → ¬ ClimbsOff r α c b Ξ l s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have rest : tgt r α c s l = plc r α c s l → tgt r α c s l' = plc r α c s l' → False := fun h h' => by
    have o := SevenOver.offs_self b
    have o' := SevenOver.offs_self b'
    refine O.opn s (epochs_le hE) (over_of_homeward D top.1 (fun f hf => by rw [still f (D.inner 0 hf)]; exact top.1 f hf) ?_ ?_ ?_ ?_) <;> first
      | (unfold OnLine; rw [top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ 2 / 5) ∧ Ξ = Ξ + offs b b / 4; rw [o]; norm_num)
      | (unfold OnLine; rw [top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ 2 / 5) ∧ Ξ = Ξ + offs b' b' / 4; rw [o']; norm_num)
      | (unfold Homeward; rw [h, top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ offs b b) ∧ Ξ = Ξ + offs b b / 4; rw [o]; norm_num)
      | (unfold Homeward; rw [h', top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ offs b' b') ∧ Ξ = Ξ + offs b' b' / 4; rw [o']; norm_num)
  have way : ∀ {β q}, 0 ≤ offs β (tgt r α c s q).1 → ¬ ClimbsOff r α c β Ξ q s → tgt r α c s q = (β, Ξ) ∨ UnderLine β Ξ (tgt r α c s q) := fun {β q} h0 h => by
    by_cases h1 : tgt r α c s q = (β, Ξ)
    · exact .inl h1
    · exact .inr ⟨h0, not_le.1 fun h2 => h ⟨h0, h2, h1⟩⟩
  rcases look with h | h
  · have hl := (D.look h).1
    rcases way S.2.2 (n1 h) with h' | h'
    · exact rest hl (h'.trans top.2.2.symm)
    · exact call_ends O n8 hH hN hJ C top still hl h' hE
  · have hl := (D.look h).1
    rcases way S.1.2 (n2 h) with h' | h'
    · exact rest (h'.trans top.2.1.symm) hl
    · exact call_ends O.symm n8 hH.symm hN hJ C.symm top.symm still hl h' hE

/-- **The early call that is left**, seen from the time `s`: the first call since `s`, an early call in the sense of task 7834, and a follower has an old target, or one leader looks and the other one climbs and has not looked since `s`. -/
structure OldCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (s t : ℕ) : Prop where
  early : EarlyCall r α c b b' Ξ l l' t
  first : ∀ q, s ≤ q → q < t → ¬ Calling r α c b b' l l' q
  left : (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) ∨
    (r.Looks t l ∧ ClimbsOff r α c b' Ξ l' t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l') ∨ (r.Looks t l' ∧ ClimbsOff r α c b Ξ l t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l)

/-- The epochs of `over_or_old` after the first two. -/
def callEpochs (J N : ℕ) : ℕ := 1 + (lateEpochs J N + restEpochs J N)

/-- **The residual `Left` of task 7834 without `OneHue`, and with a smaller early call.**  From `Cast`, `Sides` and `Sinks` the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls at a common height as `OldCall` says. -/
theorem over_or_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, (s ≤ t ∧ t < v) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldCall r α c b b' Ξ l l' s t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨k, hE₀, hE⟩ := epochs_add 1 hE
  have hk₃ : r.EpochsBetween 3 s k := SevenLastLeft.epochs_joined 2 hk hE₀
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  have t1 := epochs_le hE₂
  -- some call with enough epochs left
  have hc : ∃ t, s ≤ t ∧ t ≤ T' ∧ Calling r α c b b' l l' t := by
    rcases over_or_left D n8 hF hH hN hJ C S F hk₃ hE₁ with ⟨u, h2, h3⟩ | ⟨t, Ξ, ⟨h2, h3⟩, -, ⟨-, h5⟩ | ⟨-, -, call, -⟩⟩
    · exact absurd h3 (hO u (by omega))
    · exact ⟨t, h2, h3, ⟨Ξ, h5.top⟩, h5.look⟩
    · exact ⟨t, h2, h3, call⟩
  -- the first one
  obtain ⟨g1, g2, g3⟩ := Nat.find_spec hc
  have first : ∀ t, s ≤ t → t < Nat.find hc → ¬ Calling r α c b b' l l' t := fun t h1 h2 h3 => Nat.find_min hc h2 ⟨h1, by omega, h3⟩
  generalize Nat.find hc = t at *
  have tT : t ≤ T := by omega
  obtain ⟨S', F'⟩ := (SevenLastManyEightAligned.lasts O C S F tT first t g1 le_rfl).1
  obtain ⟨⟨Ξ, top⟩, look⟩ := g3
  have hR : r.EpochsBetween (restEpochs J N) t T := epochs_earlier g2 hE₂
  -- a leader that has looked does not climb
  have n1 : ∀ q, s ≤ q → q < t → r.Looks q l' → ¬ ClimbsOff r α c b' Ξ l' t := fun q h1 h2 hl V =>
    V.high D.b0' (congrArg Prod.snd top.2.2) (looked_low O C S F tT first h1 h2 hl)
  have n2 : ∀ q, s ≤ q → q < t → r.Looks q l → ¬ ClimbsOff r α c b Ξ l t := fun q h1 h2 hl V =>
    V.high D.b0 (congrArg Prod.snd top.2.1) (looked_low O.symm C.symm S.symm F tT (fun t h1 h2 h => first t h1 h2 h.symm) h1 h2 hl)
  rcases Nat.lt_or_ge t v with tv | tv
  · refine .inr ⟨t, Ξ, ⟨g1, tv⟩, ⟨S', F'⟩, ?_⟩
    have left : (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) ∨
        (r.Looks t l ∧ ClimbsOff r α c b' Ξ l' t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l') ∨ (r.Looks t l' ∧ ClimbsOff r α c b Ξ l t ∧ ∀ q, s ≤ q → q < t → ¬ r.Looks q l) := by
      by_contra hno
      push Not at hno
      obtain ⟨still, h1, h2⟩ := hno
      refine rest_call_ends O n8 hH hN hJ C S' top look still (fun h V => ?_) (fun h V => ?_) hR
      · obtain ⟨q, q1, q2, q3⟩ := h1 h V
        exact n1 q q1 q2 q3 V
      · obtain ⟨q, q1, q2, q3⟩ := h2 h V
        exact n2 q q1 q2 q3 V
    refine ⟨⟨top, look, fun h => ?_, fun u h => h.2.ends O.symm hH.symm hN hJ h.1 hR, fun u h => h.2.ends O hH hN hJ h.1 hR⟩, first, left⟩
    rcases left with ⟨f, -, h'⟩ | ⟨-, V, -⟩ | ⟨-, V, -⟩
    · exact h' (congrFun h f)
    · exact V.2.2 (by rw [h]; exact top.2.2)
    · exact V.2.2 (by rw [h]; exact top.2.1)
  -- after two epochs all followers rest and both leaders have looked
  exfalso
  obtain ⟨y, run⟩ := SevenLastManyEightAligned.rests O C S F hk tv tT first
  obtain ⟨m, ⟨m', E, h1⟩, hm⟩ := epochs_add 1 (b := 1) hk
  have h1 : m' ≤ m := h1
  have h2 := epochs_le hm
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q', q1', q2', q3', -⟩ := SevenLooseCut.next_look D E l
  refine rest_call_ends O n8 hH hN hJ C S' top look (fun f hf => ?_) (fun _ => n1 q q1 (by omega) q3) (fun _ => n2 q' q1' (by omega) q3') hR
  obtain ⟨h3, h4⟩ := (run t tv le_rfl).2 f hf
  exact Prod.ext (target_on_column D hf t) (h4.trans h3.symm)

/-- **The join, from a rest**, `n ≥ 8`: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then none of the states of tasks 7812 and 7819 occurs while `1 + restEpochs` epochs are left, and after every state `Cast`,
`Sides`, `Sinks` with `2 + callEpochs` epochs left a leader calls within two epochs as `OldCall` says. -/
theorem over_or_never_called (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, (τ ≤ t ∧ t < v) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldCall r α c b b' Ξ l l' τ t) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  rcases SevenLastManyEightCommon.over_or_never_common D n8 hF hH hN hJ K hE with h | ⟨h1, h2⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (over_or_old D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
