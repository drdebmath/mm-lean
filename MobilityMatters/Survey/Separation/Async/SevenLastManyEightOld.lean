module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCalls

/-!
# Even teams, C1 with three or more colours: `OldCall`, kind 2 closed and kind 1 made smaller

Hub task 7847, after 7840 (`SevenLastManyEightCalls.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: kind 2 of `OldCall` (a leader climbs with an old target) does not occur (item 1 of the
task).  Kind 1 (a follower has an old target) is made smaller, not closed (item 2): `OldMove` is neither excluded nor shown to lead to the end of the start.  So the join (item 3) keeps an alternative.**

## The result, inside `Cast`

* **`never_climbs`**: at no time of a run that starts at rest in a frame has a leader that stands on top, at `(b', Ξ)`, a target on or above its home line, other than the top itself.  So **kind 2 of `OldCall` does not occur**, and in every
  `OldCall` a follower has an old target (`old_follower`).  Nothing is asked of the time `s`, of `Sides` or of `Sinks`.
* **`guarded_ends`**: a leader calls at the common height `Ξ`, the other leader `l'` heads for a point under its home line, and the half of `l'` is **guarded** (`Guarded`): beside every robot two of its followers rest at `Ξ` (they may be the
  same), the first of the last colour `a`, or the two of different colours.  Then the start is over in `restEpochs` epochs, whatever old targets the other followers have inside `Sinks`.
* **`over_or_move`**: from `Cast`, `Sides`, `Sinks` the start is over within `2 + callEpochs` epochs, or within the first two a leader calls as `OldMove` says: a follower has an old target, and the other leader rests on top, or heads under
  its home line over a half that is not guarded.  Moreover `H ≤ Ξ ≤ H + 1/4`.

For `n = 8` a half has three followers.  It is guarded if two followers of the colour `a` rest in it, or if all three rest and have three colours.

## The proof

* **Kind 2** (`Kept`).  From time `0` on the target of a leader is not above its place, or its place is strictly inside its base column and its target is not outside it.  A look at a homecoming, a complete break or a bad view raises nothing.
  In a good view (`good_look`) no leader is outside.  A service puts the target on the ray on which the leader stands, higher only from strictly inside.  In a final phase a leader from inside goes to `(b, X)`; one on its base column stays, or
  goes down to the row of a caller, since in `Cast` every colour has a follower.  A move from inside that comes to the base column has arrived at its target.
* **Kind 1, guarded** (`Held`).  No final phase fits, for no robot that looks (`no_rows`): two resting followers of different colours at one height do not fit; and one of the colour `a` at `Ξ` puts a follower of another colour `1/2` or more
  above `Ξ`, but in `Sinks` places and targets are at most `1/4` above `Ξ` (`band_of_sinks`).  So only a service of the level `Ξ` with `l'` on top fits (`only_top`).  Then `l'` gives no signal and its half goes on to rest (`foll_guard`).
  When `l'` has left the top, there is no homecoming and it has no good view (`Held.blind`), and `SevenLastAloneAfter.dark_over` ends the start (`Held.ends`).

**By hand, with no theorem, why `OldMove` stays open.**  If `l'` rests on top, both leaders may serve before the old moves spoil the service.  A leader that then breaks goes down or out from its ray, and can stop on the steeper ray of a
follower that is farther away; if the nearer followers are on their rows, its view can be good again.  If `l'` goes under its line over a half that is not guarded, the places can fit a service of the level `H`, or a final phase of a level other
than `Ξ`.  Since the rays only get steeper and followers only leave `Ξ` once, we expect that this ends, but we have no invariant that covers the final phases too.  No run was searched for this file, and no run that reaches `OldMove` is known
to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `O : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a
step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and
`hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Team* is `tm : Team` with `ho : ¬ Odd n`.  *Colours* are `last` and `hues`: `a` has the highest rank, and followers of two other colours exist.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`never_climbs`** | Duo, Frame, Cast, `hx` (`l'` is at `(b', Ξ)`) | PROVED here, at every time of the run |
| **`old_follower`** | Duo, Frame, Cast, `V : OldCall` | PROVED here, at every time of the run |
| **`guarded_ends`** | Open, Low, Sizes, Cast, Sinks, `top : Tops`, `hu` (the target of `l'` is `UnderLine`), `G : Guarded` at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| **`over_or_move`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `OldMove` before `v` |
| **`over_or_never_moves`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `over_or_never_common`; `LeaderLeft`, `EightLeft` and `OldMove` are OPEN |
| `kept` | Duo, Frame, Cast | PROVED here, at every time of the run |
| `Kept.next` | Duo, Cast, `K : Kept` | PROVED here, one event |
| `Held.ends` | Open, Low, Sizes, Cast, `M : Held` at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| `Held.next`, `Held.foll`, `Held.stays` | Open, `t ≤ T`, Cast, `M : Held`; `hi` (a follower) for the second, `h : Stays` for the third | PROVED here, one event |
| `Held.blind` | Duo, Cast, `M : Held`, `hu` (`l'` is `UnderLine`) | PROVED here, one state |
| `band_of_sinks` | Cast, Sinks, `flat` (all followers at `Ξ`) | PROVED here, one state |
| `Guarded.at` | Duo, `G : Guarded` | PROVED here, one state |
| `good_look` | Team, `hp` (a leader), `inn` (no leader outside), `hP` (every colour has a follower), `hue` (followers of two colours), `hT` (its look), `hS` (its good view) | PROVED here, one look |
| `foll_guard` | Team, `hl` (`l'` leads `b'`), `hu` (it is on or under its line), `gd : GuardX`, `ceil` (no follower more than `1/4` above `Ξ`), Colours, `hW`, `hH` (no complete break, no homecoming), `hi`, `hT` (a follower looks) | PROVED here, one look |
| `only_top` | Team, `hl`, `hu`, `gd`, `ceil`, Colours as before, `hc`, `cf` (the colours of the view), `hS` (a level fits) | PROVED here, one state |
| `no_rows` | `gd`, `ceil`, Colours as before, `h` (all followers but `i` within `1/4` of their rows) | PROVED here, one state: `False` |
| `no_line` | `5 ≤ n`, `ho : ¬ Odd n`, `hp` (a leader), `inn` (no leader outside) | PROVED here, one state |
| `GuardX`, `Kept`, `Stays`, `Guarded`, `Held`, `Slack`, `OldMove` | | DEFINED |
| No state after `Sinks` is an `OldMove`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OldCall` or `OldMove` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`OldMove`** (the rest of item 2 of the task): the first call since `s`, within two epochs, while a follower has an old target, and the leader that does not look (a) rests on top, or (b) heads under its home line over a half that is not
  guarded.
* So `over_or_move` and `over_or_never_moves` keep an alternative (item 3 of the task).
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `over_or_never_moves` says nothing about it.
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

namespace SevenLastManyEightOld

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero)
open SevenLastBadInside (Shown)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks lag)
open SevenLastManyEightAligned (Tops Calling EarlyCall)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink UnderLine.weak not_underLine_top ClimbsOff OldCall callEpochs over_or_old)

/-! ## 1. One look of a leader with a good view -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b' β Ξ ρ v X : ℝ} {l' p i : Fin n} {a : Fin m} {c : Fin n → Fin m} {z : ℝ × ℝ}

/-- With no leader outside there is no homecoming and no complete break. -/
theorem no_line (hn : 5 ≤ n) (ho : ¬ Odd n) (hp : Leads x β p) (inn : ∀ β q, Leads x β q → offs β (x q).1 ≤ 0) : (¬ ∃ H, HomeX x H) ∧ ¬ ∃ H, WaitX x H := by
  constructor
  · rintro ⟨H, -, h2, γ, q, hq, ne⟩
    exact ne (SevenHaltSix.base_of_offs (ne_zero hn ho hq.1) (le_antisymm (inn γ q hq) (h2 γ q hq).1.1))
  · rintro ⟨H, h1, -⟩
    have h2 := inn β p hp
    rw [(h1 β p hp).1] at h2
    norm_num at h2

/-- **A good view raises a leader only from strictly inside its base column, and then not to a point outside.**  Every colour has a follower, and the followers have two colours. -/
theorem good_look (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (inn : ∀ β q, Leads x β q → offs β (x q).1 ≤ 0)
    (hP : ∀ d ∈ palette col, ∃ f, Foll n (x f).1 ∧ col f = d) (hue : ∃ f g, (Foll n (x f).1 ∧ Foll n (x g).1) ∧ col f ≠ col g) (hT : Turn col x p ρ z) (hS : Snd col x p) :
    z.2 ≤ (x p).2 ∨ (offs β (x p).1 < 0 ∧ offs β z.1 ≤ 0) := by
  have hβ := ne_zero tm.n5 ho hp.1
  obtain ⟨hH, hW⟩ := no_line tm.n5 ho hp inn
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun b q hq => SevenHaltSix.not_outside (ne_zero tm.n5 ho hq.1) (inn b q hq)
  by_cases hF : ∃ d ∈ palette col, ∃ Z, InFinal n (palette col) (seenBy col x p d) Z
  swap
  · obtain ⟨d, hd, -, Z, h | h⟩ := hS
    swap
    · exact absurd ⟨d, hd, Z, h⟩ hF
    obtain ⟨S, -⟩ := SevenSeenService.lead_look tm hp hT h hF
    obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S.lead β p hp
    rw [Function.update_self] at e2
    obtain ⟨h1, h2, -, -⟩ := sig_point (Ξ := Z) tm.n5 ho hp.1 (tm.onCol hf) of hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
    have h1 : offs β (signalFor col x β Z f).1 < 0 := h1
    have h2 : (signalFor col x β Z f).2 < Z := h2
    have o : ∀ s, offs β (onWay β Z (signalFor col x β Z f) s).1 = s * offs β (signalFor col x β Z f).1 := fun s => by
      have h := offs_mix hβ β (signalFor col x β Z f).1 s
      rw [SevenOver.offs_self] at h
      show offs β (β + s * ((signalFor col x β Z f).1 - β)) = _
      rw [h]; ring
    rcases le_or_gt s s' with h | h
    · left
      rw [e1, e2]
      show Z + s' * ((signalFor col x β Z f).2 - Z) ≤ Z + s * ((signalFor col x β Z f).2 - Z)
      nlinarith
    · right
      rw [e1, e2, o, o]
      exact ⟨mul_neg_of_pos_of_neg (by linarith) h1, mul_nonpos_of_nonneg_of_nonpos s0' h1.le⟩
  obtain ⟨d, hd, Z, hF⟩ := hF
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x Z f = 0 := by
    obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := hue
    by_contra h
    push Not at h
    exact ne (SevenLooseHalt.one_colour tm hp hF hg hf (fun h' => h g hg (by rw [← lev_gap, h', sub_self])) (fun h' => h f hf (by rw [← lev_gap, h', sub_self])))
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hp hT hH hW hin hd hF hex
  rcases (inn β p hp).lt_or_eq with lt | eq
  · refine .inr ⟨lt, ?_⟩
    have h1 : zt.1 = β := by
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
      · exact h
    have h2 : offs β (partWay (x p) zt s).1 = offs β (x p).1 + s * (offs β zt.1 - offs β (x p).1) := offs_mix hβ _ _ _
    rw [ez, h2, h1, SevenOver.offs_self]
    nlinarith
  left
  have hx : (x p).1 = β := SevenHaltSix.base_of_offs hβ eq
  have pl := SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hF hp hx
  simp only [↓reduceIte] at pl
  obtain ⟨f₀, i0, c0⟩ := hP d hd
  have n0 := ne_of tm i0 hp
  have h1 : zt.2 ≤ (x p).2 := by
    rcases h with ⟨h | ⟨β', q, hq, -, hall⟩, -⟩ | ⟨-, -, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨h, hk⟩⟩⟩
    · exact absurd hx h
    · obtain ⟨f, hf, hfc⟩ := hP _ (mem_palette col q)
      exact absurd hfc (hall f hf)
    · have hf' := inner_of tm hf
      have fl := ne_of tm hf hp
      have hg : gap col x Z f ≠ 0 := by rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      have elv := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
      obtain ⟨β', q, hq, hcq, -, hdir⟩ := SevenSeenInside.final_off hF hf' fl (fun h => hg (by rw [← elv, h, sub_self]))
      have hb : β = β' := by
        by_contra hne
        have bb := SevenLastHomeWide.bases ho hq.1 hp.1 (Ne.symm hne)
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfu with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hne (own_unique hp.1 hq.1 (tm.onCol hf) h3 h2)
        · linarith
        · linarith
        · have h2 : ¬ 0 ≤ (x f).1 * β' := h2
          have h3 : ¬ 0 ≤ (x f).1 * β := h3
          rw [bb, mul_neg] at h3
          linarith [not_le.1 h2, not_le.1 h3]
      subst hb
      rw [ite_eq_left (tm.lead_one hq hp)] at hcq
      have ezt : zt.2 = row Z (rk (palette col) d) := by rw [h, hcq]; rfl
      have low := rowOf_le col Z f
      rcases pl with ⟨h2, -⟩ | h2 | ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [ezt, h2]
      · rw [h, h2]; linarith
      · rw [ezt]; exact h2
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0)
    · rw [h]
    · rcases pl with ⟨h2, -⟩ | h2 | ⟨-, -, f, hf, -, hcall, hoff⟩ | ⟨h2, -⟩
      · exact absurd h2 (hk _ (rk_pos hd) (rk_le _ _))
      · rw [h, h2]
      · exfalso
        have e1 : (if f = p then d else col f) = col f := ite_eq_right (ne_of tm hf hp)
        rw [e1] at hoff hcall
        have hoff : |gap col x Z f| = 1 / 4 := hoff
        obtain ⟨-, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hcall
        · have h : gap col x Z f < 0 := h
          rw [abs_of_neg h] at hoff
          exact hno ⟨f, hf, .inl ⟨h', by linarith⟩⟩
        · have h : 0 < gap col x Z f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, hf, .inr ⟨h', hoff⟩⟩
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0)
  rw [ez]
  show (x p).2 + s * (zt.2 - (x p).2) ≤ (x p).2
  nlinarith

/-! ## 2. Views over a guarded half -/

/-- Beside every robot two followers are at `Ξ` (they may be the same), the first of the last colour `a`, or the two of different colours. -/
def GuardX (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (Ξ : ℝ) : Prop :=
  ∀ i, ∃ k k', ((Foll n (x k).1 ∧ (x k).2 = Ξ) ∧ Foll n (x k').1 ∧ (x k').2 = Ξ) ∧ (k ≠ i ∧ k' ≠ i) ∧ (col k = a ∨ col k ≠ col k')

/-- **No rows fit** within `1/4` to all followers but one, if no follower is more than `1/4` above `Ξ`. -/
theorem no_rows (gd : GuardX x col a Ξ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ + 1 / 4)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') {Y : ℝ}
    (h : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  obtain ⟨k, k', ⟨⟨hk, kΞ⟩, hk', kΞ'⟩, ⟨ki, ki'⟩, hc⟩ := gd i
  have h1 := abs_le.1 (h k ki hk)
  have h2 := abs_le.1 (h k' ki' hk')
  rw [kΞ] at h1
  rw [kΞ'] at h2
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

/-- **What fits over a guarded half** whose leader is on or under its home line, not inside: only a service of the level `Ξ`, with this leader on top. -/
theorem only_top (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hu : 0 ≤ offs b' (x l').1 ∧ (x l').2 ≤ Ξ + min (offs b' (x l').1) (2 / 5) / 4)
    (gd : GuardX x col a Ξ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ + 1 / 4)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c v) X ∨ InFinal n (palette col) (Shown x c v) X) :
    (InService n (palette col) (Shown x c v) X ∧ X + v = Ξ) ∧ x l' = (b', Ξ) := by
  rcases hS with hS | hS
  swap
  · refine (no_rows (i := i) (Y := X + v) gd ceil last hues fun f hf h => ?_).elim
    have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (x f).2 - (X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = (x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2)) by ring]
  have h1 := lead_in_service tm ho hl hu.1 hc hS
  obtain ⟨k, -, ⟨⟨hk, kΞ⟩, -⟩, -⟩ := gd i
  have h2 := foll_le hk (.inl hS)
  have h3 := hu.2
  rw [h1] at h3
  have h3 : X + v ≤ Ξ + min (offs b' b') (2 / 5) / 4 := h3
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h3
  have h4 : X + v = Ξ := by linarith
  exact ⟨⟨hS, h4⟩, by rw [h1, h4]⟩

/-- **One look of a follower over a guarded half**: it stays; or it is of the other half and goes down, not lower than `κ + 2` under `Ξ`. -/
theorem foll_guard (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hu : 0 ≤ offs b' (x l').1 ∧ (x l').2 ≤ Ξ + min (offs b' (x l').1) (2 / 5) / 4)
    (gd : GuardX x col a Ξ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ + 1 / 4)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f')
    (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) :
    z = x i ∨ (¬ Own b' (x i).1 ∧ Ξ - (palette col).card - 2 ≤ z.2 ∧ z.2 ≤ (x i).2) := by
  rcases SevenLastBadInside.gate tm hW hH hi hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact .inl h
  obtain ⟨⟨hS, eX⟩, top⟩ := only_top tm ho hl hu gd ceil last hues hc cf hS
  rcases SevenSeenService.foll_look tm hW hH hi hT with h | home | ⟨β, p, hp, o, Ξ', k, k1, k2, e1, -, -, z1, z2⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm ho hi hT home with h | ⟨a', X', V, -⟩
    · exact .inl h
    · exact (no_rows (i := i) (Y := X') gd ceil last hues fun f hf h => (V.others f hf h).1).elim
  obtain ⟨s1, s2, -, -⟩ := sig_point (Ξ := Ξ') tm.n5 ho hp.1 (tm.onCol hi) o hi k1 k2
  rw [← e1] at s1 s2
  refine .inr ⟨fun o' => ?_, ?_, z2⟩
  · obtain rfl := own_unique hp.1 hl.1 (tm.onCol hi) o o'
    obtain rfl := tm.lead_one hp hl
    rw [top] at s1
    have s1 : offs β β < 0 := s1
    rw [SevenOver.offs_self] at s1
    exact lt_irrefl _ s1
  have h1 : Ξ - 1 / 3 ≤ (x p).2 := by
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

end places

/-! ## 3. Kind 2: no leader climbs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v : ℕ}

/-- **The target of the leader is not above its place, or its place is strictly inside its base column and its target not outside.** -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  (tgt r α c t l).2 ≤ (plc r α c t l).2 ∨ (offs b (plc r α c t l).1 < 0 ∧ offs b (tgt r α c t l).1 ≤ 0)

/-- One event. -/
theorem Kept.next (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (K : Kept r α c b' l' t) : Kept r α c b' l' (t + 1) := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have y : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rcases K with h | ⟨h1, h2⟩
    · left; rw [e2, y]; nlinarith
    rcases g1.lt_or_eq with g1 | rfl
    · right; rw [e2, o]; exact ⟨by nlinarith, h2⟩
    · left; rw [e2, y]; linarith
  unfold Kept
  rw [e1]
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have inn := SevenLooseHalt.inside_of D hS
    have tm := team_le D inn
    refine good_look tm D.even (D.lead' t) inn (fun d hd => ?_) ?_ hT hS
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
      rcases tm.foll_or j with hf | ⟨β, hf⟩
      · exact ⟨j, hf, rfl⟩
      · obtain ⟨h, -, ⟨hh, -⟩, -⟩ := C.kin
        exact ⟨h, (D.inner t hh.1).foll, hh.2.trans (C.leads D β j hf).symm⟩
    · obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
      exact ⟨f, g, ⟨(D.inner t hf.1).foll, (D.inner t hg.1).foll⟩, ne⟩
  left
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', h, β, g0, g1, hz⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, w', -, -, t', β, g0, g1, hz, -, hG⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := h.2.1 b' l' (D.lead' t)
    rw [hz]
    show (plc r α c t l').2 + β * (H' - (plc r α c t l').2) ≤ _
    nlinarith
  · rw [h]
  · exact absurd h hS
  · rw [hz]; exact (SevenMixed.goes_mono D.b0' hG g0 g1).2

/-- **At every time of the run**, from rest at time `0`. -/
theorem kept (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (C : Cast r α c l l' a) (t : ℕ) : Kept r α c b' l' t := by
  induction t with
  | zero =>
    have h : tgt r α c 0 l' = plc r α c 0 l' := by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]
    exact .inl (by rw [h])
  | succ t ih => exact ih.next D C

/-- **A leader on top does not climb**, at any time of the run, however old its target is. -/
theorem never_climbs (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (C : Cast r α c l l' a) (hx : plc r α c t l' = (b', Ξ)) :
    ¬ ClimbsOff r α c b' Ξ l' t := fun V => by
  refine V.high D.b0' (congrArg Prod.snd hx) ((kept D hF C t).resolve_right fun h => ?_)
  have h1 := h.1
  rw [hx] at h1
  have h1 : offs b' b' < 0 := h1
  rw [SevenOver.offs_self] at h1
  exact lt_irrefl _ h1

/-- **Kind 2 of `OldCall` does not occur**: in every `OldCall` a follower has an old target. -/
theorem old_follower (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (C : Cast r α c l l' a) (V : OldCall r α c b b' Ξ l l' s t) :
    ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f := by
  rcases V.left with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h
  · exact absurd h (never_climbs D hF C V.early.top.2.2)
  · exact absurd h (never_climbs D.symm hF C.symm V.early.top.2.1)

/-! ## 4. Kind 1: a guarded half whose leader goes down -/

/-- The follower `k` of the half of `b'` rests at `Ξ`. -/
def Stays (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (k : Fin w.1.n) (t : ℕ) : Prop :=
  Mate r α c b' k ∧ (plc r α c t k).2 = Ξ ∧ (tgt r α c t k).2 = Ξ

/-- **The half of `b'` is guarded** at `Ξ`: beside every robot two of its followers rest at `Ξ` (they may be the same), the first of the colour `a`, or the two of different colours. -/
def Guarded (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop :=
  ∀ i, ∃ k k', (Stays r α c b' Ξ k t ∧ Stays r α c b' Ξ k' t) ∧ (k ≠ i ∧ k' ≠ i) ∧ (w.1.col k = a ∨ w.1.col k ≠ w.1.col k')

/-- `l'` is on or under its home line to `Ξ` and goes to a point under it; its half is guarded; all followers are, with their targets, between `κ + 2` under `Ξ` and `1/4` above it. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t : ℕ) : Prop where
  spot : 0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ Ξ + min (offs b' (plc r α c t l').1) (2 / 5) / 4
  aim : UnderLine b' Ξ (tgt r α c t l')
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Ξ + 1 / 4) ∧
    Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ Ξ + 1 / 4
  guard : Guarded r α c b' Ξ a t

theorem Guarded.at (D : Duo r α c e b b' l l') (G : Guarded r α c b' Ξ a t) : GuardX (plc r α c t) w.1.col a Ξ := fun i => by
  obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := G i
  exact ⟨k, k', ⟨⟨(h1.1.at D t).1.foll, h1.2.1⟩, (h2.1.at D t).1.foll, h2.2.1⟩, h3, h4⟩

/-- **Once `l'` is strictly under its line** there is no homecoming, and it has no good view. -/
theorem Held.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : Held r α c b' Ξ a l' t) (hu : UnderLine b' Ξ (plc r α c t l')) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
    obtain rfl : H' = Ξ := (h1 k (hk.1.at D t).1).symm.trans hk.2.1
    obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
    have h5 := hu.2
    rw [h4, min_eq_left h3] at h5
    exact lt_irrefl _ h5
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  obtain ⟨d, hd, -, X, h⟩ := hS
  have e1 : Shown (plc r α c t) (fun j => if j = l' then d else w.1.col j) 0 = Finset.univ.image fun j => (plc r α c t j, if j = l' then d else w.1.col j) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h
  have top := (only_top (i := l') tm D.even (D.lead' t) M.spot (M.guard.at D) (fun f hf => (M.band f (inn hf)).1.2) (fun f hf h => C.last f ⟨inn hf, h⟩)
    (by obtain ⟨f, g, ⟨h1, h2⟩, ne⟩ := C.hues; exact ⟨f, g, ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩)
    (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h).2
  rw [top] at hu
  exact not_underLine_top hu

/-- One event for the followers: the target is kept, or the follower is of the other half and goes down. -/
theorem Held.foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Held r α c b' Ξ a l' t) {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) :
    tgt r α c (t + 1) i = tgt r α c t i ∨ (¬ Mate r α c b' i ∧ Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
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
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  rcases foll_guard (a := a) tm D.even (D.lead' t) M.spot (M.guard.at D) (fun f hf => (M.band f (inn hf)).1.2) (fun f hf h => C.last f ⟨inn hf, h⟩)
    (by obtain ⟨f, g, ⟨h1, h2⟩, ne⟩ := C.hues; exact ⟨f, g, ⟨⟨(D.inner t h1.1).foll, h1.2⟩, (D.inner t h2.1).foll, h2.2⟩, ne⟩)
    (O.no_wait ht) (no_line D.n5 D.even (D.lead' t) ins).1 hi'.foll hT with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨fun hm => h1 (hm.at D t).2, h2⟩

/-- A follower of the guarded half that rests goes on to rest. -/
theorem Held.stays (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Held r α c b' Ξ a l' t) (h : Stays r α c b' Ξ k t) : Stays r α c b' Ξ k (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, by rw [(M.foll O ht C h1.1).resolve_right fun h => h.1 h1]; exact h3⟩
  rcases O.duo.one t k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]
    show (plc r α c t k).2 + γ * ((tgt r α c t k).2 - (plc r α c t k).2) = Ξ
    rw [h2, h3]; ring
  · rw [e1]; exact h2

/-- **One event**; and once `l'` is strictly under its line it stays there. -/
theorem Held.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : Held r α c b' Ξ a l' t) :
    Held r α c b' Ξ a l' (t + 1) ∧ (UnderLine b' Ξ (plc r α c t l') → UnderLine b' Ξ (plc r α c (t + 1) l')) := by
  have D := O.duo
  have lead : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ Ξ + min (offs b' (plc r α c (t + 1) l').1) (2 / 5) / 4) ∧
      UnderLine b' Ξ (tgt r α c (t + 1) l') ∧ (UnderLine b' Ξ (plc r α c t l') → UnderLine b' Ξ (plc r α c (t + 1) l')) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e2]
      rcases g0.eq_or_lt with rfl | g0
      · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]
        exact ⟨M.spot, M.aim, id⟩
      · have h : UnderLine b' Ξ (plc r α c (t + 1) l') := by rw [e1]; exact .mix D.b0' M.spot M.aim g0 g1
        exact ⟨h.weak, M.aim, fun _ => h⟩
    · have hu := M.aim
      rw [e0] at hu
      have h := D.bad_mono hl (M.blind D C hu)
      rw [e1]
      exact ⟨M.spot, hu.sink h.1 h.2, id⟩
  refine ⟨⟨lead.1, lead.2.1, fun g hg => ?_, fun i => ?_⟩, lead.2.2⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    refine ⟨?_, ?_⟩
    · rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        exact ⟨SevenLastManyEightLook.mix_ge g0 g1 h1 h3, SevenLastManyEightLook.mix_le g0 g1 h2 h4⟩
      · rw [e1]; exact ⟨h1, h2⟩
    · rcases M.foll O ht C hg with h | ⟨-, h5, h6⟩
      · rw [h]; exact ⟨h3, h4⟩
      · exact ⟨h5, h6.trans h2⟩
  · obtain ⟨k, k', ⟨h1, h2⟩, h3⟩ := M.guard i
    exact ⟨k, k', ⟨M.stays O ht C h1, M.stays O ht C h2⟩, h3⟩

/-- **From such a state the start is over in time.** -/
theorem Held.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : Held r α c b' Ξ a l' s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k, -, ⟨hk, -⟩, -⟩ := M.guard l
  have run : ∀ t, s ≤ t → t ≤ T → Held r α c b' Ξ a l' t ∧ Stays r α c b' Ξ k t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨M, hk⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) C).1, h1.stays O (by omega) C h2⟩
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have under : ∀ t, v ≤ t → t ≤ T → UnderLine b' Ξ (plc r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rw [v4]; exact M.aim
    | succ t ht ih => exact fun hT => ((run t (by omega) (by omega)).1.next O (by omega) C).2 (ih (by omega))
  have A := (run u₁ (by omega) uT).1.aim
  have B := under u₁ (by omega) uT
  have m1 := min_le_right (offs b' (plc r α c u₁ l').1) (2 / 5)
  have m2 := min_le_right (offs b' (tgt r α c u₁ l').1) (2 / 5)
  have dark : ∀ τ, u₁ ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 => (run τ (by omega) h2).1.blind D C (under τ (by omega) h2)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := Ξ) (F := Ξ - (palette w.1.col).card - 2) D O.frame hH hN hJ hk.1.1
    ⟨fun τ h1 h2 => (dark τ h1 h2).1, fun τ h1 h2 => (dark τ h1 h2).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).1.band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => (run τ (by omega) h2).2.2⟩
    ⟨by linarith [B.2, hH.1], by linarith [A.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-- **The common height at a call is at most `1/4` above `H`**, and places and targets of all followers are near it. -/
theorem band_of_sinks (C : Cast r α c l l' a) (F : Sinks r α c H a t) (flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ) :
    (H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Ξ + 1 / 4) ∧
      Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ Ξ + 1 / 4 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hlag : ∀ g, lag w.1.col a g ≤ (palette w.1.col).card := fun g => by
    have h1 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have h2 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    unfold lag; linarith
  obtain ⟨h, -, ⟨hh, -⟩, -⟩ := C.kin
  obtain ⟨f₁, f₂, ⟨hf₁, hf₂⟩, ne⟩ := C.hues
  have key : (H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ ∀ g, Inner w.1.n (plc r α c 0 g).1 → Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ Ξ + 1 / 4 := by
    rcases F with F | ⟨u, σ, F⟩
    · have h1 := (F.foe f₁ hf₁).1.1
      have h2 := (F.kin h hh).1.1
      rw [flat _ hf₁.1] at h1
      rw [flat _ hh.1] at h2
      refine ⟨⟨h1, h2⟩, fun g hg => ?_⟩
      by_cases ga : w.1.col g = a
      · have h3 := (F.kin g ⟨hg, ga⟩).1.2
        have h4 := ((F.kin g ⟨hg, ga⟩).2 f₁ hf₁).2
        rw [flat _ hf₁.1] at h4
        exact ⟨by linarith [hlag f₁], by linarith⟩
      · rw [(F.foe g ⟨hg, ga⟩).2]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨g₀, hg₀, gu⟩ : ∃ g, Foe r α c a g ∧ g ≠ u := by
        by_cases h : f₁ = u
        · exact ⟨f₂, hf₂, fun h' => ne (by rw [h, h'])⟩
        · exact ⟨f₁, hf₁, h⟩
      have h1 := (F.foe g₀ hg₀ gu).1.1
      have h2 := (F.kin h hh).1.2
      have hσ := F.sunk
      rw [flat _ hg₀.1] at h1
      rw [flat _ hh.1] at h2
      refine ⟨⟨h1, h2⟩, fun g hg => ?_⟩
      by_cases ga : w.1.col g = a
      · have h3 := (F.kin g ⟨hg, ga⟩).2
        exact ⟨by linarith [h3.1, hσ.2], by linarith [h3.2]⟩
      by_cases gu : g = u
      · rw [gu]; have h3 := F.off.2
        exact ⟨by linarith [h3.1], by linarith [h3.2, hσ.1]⟩
      · rw [(F.foe g ⟨hg, ga⟩ gu).2]; exact ⟨by linarith, by linarith⟩
  exact ⟨key.1, fun g hg => ⟨by rw [flat g hg]; exact ⟨by linarith, by linarith⟩, key.2 g hg⟩⟩

/-- **A call while the other leader heads under its home line over a guarded half ends the start**, whatever old targets the other followers have. -/
theorem guarded_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (F : Sinks r α c H a s) (top : Tops r α c b b' Ξ l l' s)
    (hu : UnderLine b' Ξ (tgt r α c s l')) (G : Guarded r α c b' Ξ a s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  refine Held.ends O hH hN hJ C ⟨?_, hu, (band_of_sinks C F fun f hf => top.1 f (O.duo.inner s hf)).2, G⟩ hE
  rw [top.2.2]
  show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
  rw [SevenOver.offs_self]; norm_num

/-! ## 5. The residual that is left, and the join -/

/-- The leader `l'` that does not look rests on top, or it heads under its home line and its half is not guarded. -/
def Slack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  tgt r α c t l' = plc r α c t l' ∨ (UnderLine b' Ξ (tgt r α c t l') ∧ ¬ Guarded r α c b' Ξ a t)

/-- **The early call that is left**: the first call since `s`; a follower has an old target; and the leader that does not look rests, or heads under its home line over a half that is not guarded. -/
structure OldMove (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (s t : ℕ) : Prop where
  call : OldCall r α c b b' Ξ l l' s t
  old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f
  slack : (r.Looks t l ∧ Slack r α c b' Ξ a l' t) ∨ (r.Looks t l' ∧ Slack r α c b Ξ a l t)

/-- **`OldCall` made smaller.**  From `Cast`, `Sides` and `Sinks` the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls as `OldMove` says, at a height at most `1/4` above `H`. -/
theorem over_or_move (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldMove r α c b b' Ξ a l l' s t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  rcases over_or_old D n8 hF hH hN hJ C S F hk hE with ⟨u, h1, h2⟩ | ⟨t, Ξ, ⟨h1, h2⟩, ⟨S', F'⟩, V⟩
  · exact absurd h2 (hO u h1)
  have top := V.early.top
  obtain ⟨k, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  have hvk : v ≤ T' := by
    have h3 := epochs_le hE₁
    have h4 := epochs_le hE₀
    omega
  have hR : r.EpochsBetween (restEpochs J N) t T := epochs_earlier (by omega) hE₂
  have way : ∀ {β q}, 0 ≤ offs β (tgt r α c t q).1 → plc r α c t q = (β, Ξ) → ¬ ClimbsOff r α c β Ξ q t → tgt r α c t q = plc r α c t q ∨ UnderLine β Ξ (tgt r α c t q) :=
    fun {β q} h0 hx h => by
      by_cases h1 : tgt r α c t q = (β, Ξ)
      · exact .inl (h1.trans hx.symm)
      · exact .inr ⟨h0, not_le.1 fun h2 => h ⟨h0, h2, h1⟩⟩
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, (band_of_sinks C F' fun f hf => top.1 f (D.inner t hf)).1⟩, ⟨S', F'⟩, V, old_follower D hF C V, ?_⟩
  rcases V.early.look with h | h
  · refine .inl ⟨h, (way S'.2.2 top.2.2 (never_climbs D hF C top.2.2)).imp id fun hu => ⟨hu, fun G => ?_⟩⟩
    exact guarded_ends O hH hN hJ C F' top hu G hR
  · refine .inr ⟨h, (way S'.1.2 top.2.1 (never_climbs D.symm hF C.symm top.2.1)).imp id fun hu => ⟨hu, fun G => ?_⟩⟩
    exact guarded_ends O.symm hH.symm hN hJ C.symm F' top.symm hu G hR

/-- **The join, from a rest**, `n ≥ 8`: as `SevenLastManyEightCalls.over_or_never_called`, with `OldMove` in place of `OldCall`. -/
theorem over_or_never_moves (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ OldMove r α c b b' Ξ a l l' τ t) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  rcases SevenLastManyEightCommon.over_or_never_common D n8 hF hH hN hJ K hE with h | ⟨h1, h2⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (over_or_move D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
