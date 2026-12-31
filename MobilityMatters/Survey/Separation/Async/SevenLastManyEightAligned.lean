module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLook

/-!
# Even teams, C1 with three or more colours: the state `Aligned`, but for two kinds of calls

Hub task 7834, after 7828 (`SevenLastManyEightLook.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual `Aligned` of task 7828 is made smaller, not closed.  From `Cast`, `Sides`
and `Sinks` the start is over in time, or a leader calls at a common height in one of the two ways of `Left`.  `Left` is neither excluded nor shown to lead to the end of the start.  Items (2) and (3) of the task are NOT treated.**

## The result, every even `n ≥ 8`

`Aligned`: all followers are at one height `Ξ`, the leaders are on their home lines to `Ξ`, and some robot has another target.  `over_or_left`: from `Cast`, `Sides`, `Sinks` at `s`, with `k` three epochs later, the start is over within
`lateEpochs` epochs after `k`, or at some time `t` everybody is at one height `Ξ`, both leaders are **exactly** at `(b, Ξ)` and `(b', Ξ)`, **a leader looks**, and

1. (`EarlyCall`) `t < k`, some robot has another target, and neither leader goes down over a half as `Below.ends` (task 7819) asks; or
2. (`OneHue`) `k ≤ t`, all followers rest, the other leader goes down from the top, and its half has followers of one colour only.

So an `Aligned` state with a leader off its base column, or in which no leader looks, is no longer an alternative by itself; and after three epochs there is none if each half has two colours.

## The proof

* **`Sides` and `Sinks` last until a leader calls** (`lasts`).  A look at a homecoming sends a leader along its home line, not inside (`side_keeps`); a good view is a final phase, or everybody is at one height (`good_view`).
* After two epochs without a call **all followers rest** (`rests`).  After a third one each leader has looked at them.  If they are all at `Ξ`, its way is of one of four kinds (`Way`): homeward on the line, straight down, more than `1/10` above
  `Ξ`, or under `Ξ`.
* If in the next `darkEpochs` epochs the leaders are never both on their home lines to a common height of the followers, there is no homecoming and no good view, and `SevenLastAloneAfter.dark_over` ends the start.
* If they are, then either both go homeward, and the start is over (`over_of_homeward`), or one of them goes strictly under its line (`Way.slant`), and stays there for ever (`Slant.next`, `Lost.next`): `slant_ends`.  While nobody calls,
  `dark_over` applies to it.  A call needs it at the top, on its way down; if its half has two colours, `Below.ends` applies, whatever the other leader does.

**By hand, with no theorem, why `Left` stays open.**  In an early call at `Ξ > H` every follower of another colour than `a`, but for at most one, still goes to `H` (`old_targets`).  Before it goes, the calling leader can send followers to their
rows under `Ξ`; so followers at `H` and on rows for `Ξ` can occur together, and a leader that breaks can pass the points of a service with the level `H`.  In the second case a follower on its way down can fit a final phase with the
followers of one colour that rest at `Ξ`.  An invariant for the half that is served is missing in both cases.  No run was searched for this file, and no run that reaches `Left` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *no call* is `nc : ¬ Calling`
(for `lasts` and `rests` at all times from `s` to before `v`, with `hv : v ≤ T`), *Flat* is `F : Flat` (all followers at `Ξ`), *blind* is `hS` (a look of `l'` at `t` is without a good view).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_left`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, Cast, Sides at `s`, `F : Sinks` at `s`, `hk` (three epochs from `s` to `k`), `lateEpochs` epochs from `k` | PROVED here, over time: over, or `Left` |
| **`over_or_never_free`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `over_or_never_common`; `LeaderLeft`, `EightLeft` and `Left` are OPEN |
| `slant_ends` | Open, `8 ≤ n`, Low, Sizes, Cast, Sides, `F : Down`, `still` (all followers rest at `Ξ`), `L : OnLine`, `V : Slant` at `τ`, `restEpochs` epochs | PROVED here, over time: a later call with `OneHue` |
| `lasts` | Open, Cast, Sides at `s`, `F : Sinks` at `s`, no call | PROVED here, over time |
| `rests` | the same, `hk` (two epochs from `s` to `k`), `k ≤ v` | PROVED here, over time |
| `side_keeps`, `sides_next` | Open, `t ≤ T`, Cast, Sides, `F : Sinks`, no call at `t` | PROVED here, one event |
| `still_next` | Open, `t ≤ T`, Cast, Sides, `F : Down`, `hi` (a follower), `h` (it rests at `y`) | PROVED here, one event |
| `way_look`, `Way.look` | Open, `t ≤ T`, Flat, `hl` (`l'` looks), blind | PROVED here, one look |
| `Way.next` | Open, `t ≤ T`, Flat, blind, `W : Way` | PROVED here, one event |
| `Slant.next` | Open, `t ≤ T`, Flat, blind, `hx` (`x₀` is on the line), `S : Slant` | PROVED here, one event |
| `Lost.next` | Open, `S : Slant`, `B : Lost` | PROVED here, one event |
| `good_view` | Open, Cast, Sides, `F : Sinks`, `hp` (a leader), `hS` (its good view) | PROVED here, one state |
| `down_view` | the same with `F : Down` | PROVED here, one state |
| `over_of_homeward` | Duo, Flat, `F'` (all targets of followers at `Ξ`), `L`, `L'` (both leaders `OnLine`), `h`, `h'` (both `Homeward`) | PROVED here, one state |
| `Way.slant` | `W : Way`, `L : OnLine`, `h` (not `Homeward`) | PROVED here, one state |
| `below_of` | `F` (all followers rest at `Ξ`), Duo, `V : Dives` | PROVED here, one state |
| `home_level` | Duo, Flat, `h : HomeX` | PROVED here, one state |
| `old_targets` | `F : Sinks` | PROVED here, one state |
| `Tops.symm`, `Calling.symm` | the state itself | PROVED here |
| `Tops`, `Calling`, `Flat`, `OnLine`, `Homeward`, `Way`, `Lost`, `Slant`, `OneHue`, `EarlyCall`, `Left`, `lateEpochs` | | DEFINED |
| No state after `Sinks` is `Left`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks` or `Left` is given in Lean.

## Not covered here

* **`Left`, both kinds** (the rest of item 1 of the task): the early call, with an old target of a follower or of the other leader; and the later call over a half of one colour whose leader goes down.
* **Colours outside `Cast`** (item 2): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states** (item 3), and so the join without alternatives.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6` (`over_or_left` needs an even `n ≥ 8`), and what happens after the start is over.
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

namespace SevenLastManyEightAligned

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX Coming coming_clean)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (Mate Crew Dives Below Hues crew_on)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p i : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J k k₁ k₂ v τ : ℕ} {x₀ : ℝ × ℝ}

/-! ## 1. The state in which a leader calls, and what lasts without it -/

/-- All followers are at the height `Ξ`, and both leaders are exactly on top of their base columns, at `(b, Ξ)` and `(b', Ξ)`. -/
def Tops (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = Ξ) ∧ plc r α c t l = (b, Ξ) ∧ plc r α c t l' = (b', Ξ)

/-- **A leader looks while everybody is at one height**, both leaders on top of their base columns. -/
def Calling (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ Ξ, Tops r α c b b' Ξ l l' t) ∧ (r.Looks t l ∨ r.Looks t l')

theorem Tops.symm (h : Tops r α c b b' Ξ l l' t) : Tops r α c b' b Ξ l' l t := ⟨h.1, h.2.2, h.2.1⟩

theorem Calling.symm (h : Calling r α c b b' l l' t) : Calling r α c b' b l' l t := by
  obtain ⟨⟨Ξ, h1⟩, h2⟩ := h
  exact ⟨⟨Ξ, h1.symm⟩, h2.symm⟩

/-- **A good view of a leader** in the state `Sinks`: a final phase, or everybody is at one height. -/
theorem good_view (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) {β : ℝ}
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    (∃ a' ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a') Ξ) ∨ ∃ Ξ, Tops r α c b b' Ξ l l' t := by
  have D := O.duo
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have side : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := by
    intro β q hq
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.1.1
    · exact S.2.1
  obtain ⟨a', ha, Ξ, h | ⟨L, ⟨f, -, hf, ef⟩, all⟩⟩ := lead_view tm D.even hp side hS
  · exact .inl ⟨a', ha, Ξ, h⟩
  have lev := F.level C ⟨f, D.inner 0 (SevenLooseHalt.inner_of tm hf), ef⟩ fun g hg => all g (fun h => D.inner t hg β hp.1 (h ▸ hp.2)) (D.inner t hg).foll
  exact .inr ⟨Ξ, fun g hg => lev g (D.inner 0 hg), L _ _ (D.lead t), L _ _ (D.lead' t)⟩

/-- After the landing the second case is the only one. -/
theorem down_view (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : SevenLastManyEightLook.Down r α c H a t) {β : ℝ}
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : ∃ Ξ, Tops r α c b b' Ξ l l' t := by
  have D := O.duo
  refine (good_view O C S F.sinks hp hS).resolve_left ?_
  rintro ⟨a₁, -, Ξ', h⟩
  have np : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → k ≠ p := fun hk h => D.inner t hk β hp.1 (h ▸ hp.2)
  rcases F with ⟨F, land⟩ | ⟨u, σ, F, land⟩
  · obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
    have h1 := final_apart h (np hf.1) (np hg.1) (D.inner t hf.1).foll (D.inner t hg.1).foll ne
    have h2 := final_apart h (np hg.1) (np hf.1) (D.inner t hg.1).foll (D.inner t hf.1).foll ne.symm
    rw [land f hf, land g hg] at h1 h2
    exact ne (SevenLastFalls.rk_close (SevenLastManyEightCommon.mem_pal _ f) (SevenLastManyEightCommon.mem_pal _ g) (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨k, -, ⟨hk, -⟩, -⟩ := C.kin
    have h1 := final_apart h (np F.mem.1) (np hk.1) (D.inner t F.mem.1).foll (D.inner t hk.1).foll fun h => F.mem.2 (h.trans hk.2)
    have h2 := C.lag_ge F.mem
    unfold lag at h2
    rw [hk.2] at h1
    linarith [F.off.1.2, (F.kin k hk).1.1]

/-- **One event for a leader**: it does not go strictly inside, homecoming or not, unless it calls. -/
theorem side_keeps (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (nc : ¬ Calling r α c b b' l l' t) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e2, e1]
    refine ⟨?_, S.2.2⟩
    show 0 ≤ offs b' (_ + γ * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [S.2.1, S.2.2, mul_nonneg g0 S.2.2, mul_nonneg (sub_nonneg.2 g1) S.2.1]
  rw [e1]
  refine ⟨S.2.1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rcases good_view O C S F (D.lead' t) hS with ⟨a', ha, Ξ, hF⟩ | h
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
    have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
      obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
      have hf := (D.inner t hf.1).foll
      have hg := (D.inner t hg.1).foll
      by_contra h
      push Not at h
      exact ne (SevenLooseHalt.one_colour tm (D.lead' t) hF hg hf (fun h' => h g hg (by rw [← SevenSeenOver.lev_gap, h', sub_self])) (fun h' => h f hf (by rw [← SevenSeenOver.lev_gap, h', sub_self])))
    rw [(SevenHaltSix.final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hF hex).1]
    exact (SevenOver.offs_self b').ge
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', -, β, g0, g1, hz⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, w', -, -, t', β, g0, g1, hz, -, hG⟩
  · rw [hz]
    show 0 ≤ offs b' (_ + β * (b' - _))
    rw [offs_mix D.b0', SevenOver.offs_self]
    nlinarith [S.2.1, mul_nonneg (sub_nonneg.2 g1) S.2.1]
  · rw [h]; exact S.2.1
  · exact absurd h hS
  · rw [hz]; exact (le_min (by norm_num) S.2.1).trans (SevenMixed.goes_mono D.b0' hG g0 g1).1

theorem sides_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (nc : ¬ Calling r α c b b' l l' t) :
    Sides r α c b b' l l' (t + 1) :=
  ⟨side_keeps O.symm ht C.symm S.symm F fun h => nc h.symm, side_keeps O ht C S F nc⟩

/-- **The state lasts while no leader calls**; the followers of other colours than `a` go on to `H`, but for at most one. -/
theorem lasts (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) : ∀ t, s ≤ t → t ≤ v → (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧
      ((∀ τ, s ≤ τ → τ ≤ t → Early r α c H a τ) ∨ ∃ u σ, Late r α c H a u σ t ∧ ∀ τ, s ≤ τ → τ ≤ t → ∀ g, Foe r α c a g → g ≠ u → (tgt r α c τ g).2 = H) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine fun _ => ⟨⟨S, F⟩, ?_⟩
    rcases F with F | ⟨u, σ, F⟩
    · exact .inl fun τ h1 h2 => by obtain rfl := le_antisymm h2 h1; exact F
    · exact .inr ⟨u, σ, F, fun τ h1 h2 g hg gu => by obtain rfl := le_antisymm h2 h1; exact (F.foe g hg gu).2⟩
  | succ t ht ih =>
    intro h
    obtain ⟨⟨S, F⟩, his⟩ := ih (by omega)
    have S' := sides_next O (by omega) C S F (nc t ht (by omega))
    have his' : (∀ τ, s ≤ τ → τ ≤ t + 1 → Early r α c H a τ) ∨ ∃ u σ, Late r α c H a u σ (t + 1) ∧ ∀ τ, s ≤ τ → τ ≤ t + 1 → ∀ g, Foe r α c a g → g ≠ u → (tgt r α c τ g).2 = H := by
      rcases his with his | ⟨u, σ, F, his⟩
      · rcases (his t ht le_rfl).next O (by omega) C S with F' | ⟨u, σ, F'⟩
        · refine .inl fun τ h1 h2 => ?_
          rcases Nat.lt_or_ge t τ with h3 | h3
          · obtain rfl : τ = t + 1 := by omega
            exact F'
          · exact his τ h1 h3
        · refine .inr ⟨u, σ, F', fun τ h1 h2 g hg gu => ?_⟩
          rcases Nat.lt_or_ge t τ with h3 | h3
          · obtain rfl : τ = t + 1 := by omega
            exact (F'.foe g hg gu).2
          · exact ((his τ h1 h3).foe g hg).2
      · have F' := F.next O (by omega) C S
        refine .inr ⟨u, σ, F', fun τ h1 h2 g hg gu => ?_⟩
        rcases Nat.lt_or_ge t τ with h3 | h3
        · obtain rfl : τ = t + 1 := by omega
          exact (F'.foe g hg gu).2
        · exact his τ h1 h3 g hg gu
    refine ⟨⟨S', ?_⟩, his'⟩
    rcases his' with h1 | ⟨u, σ, F', -⟩
    · exact .inl (h1 _ (by omega) le_rfl)
    · exact .inr ⟨u, σ, F'⟩

/-- A follower at rest after the landing stays at rest. -/
theorem still_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : SevenLastManyEightLook.Down r α c H a t) (hi : Inner w.1.n (plc r α c 0 i).1) {y : ℝ}
    (h : (plc r α c t i).2 = y ∧ (tgt r α c t i).2 = y) : (plc r α c (t + 1) i).2 = y ∧ (tgt r α c (t + 1) i).2 = y := by
  refine ⟨?_, (F.keep O ht C S hi).trans h.2⟩
  rcases foll_ev O ht C S hi with ⟨γ, -, -, e1, -⟩ | ⟨-, e1, -⟩
  · rw [e1, h.1, h.2]; ring
  · rw [e1, h.1]

/-- **After two epochs without a call all followers rest.** -/
theorem rests (O : Opn r α c e b b' l l' T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s k) (kv : k ≤ v) (hv : v ≤ T)
    (nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t) : ∃ y : Fin w.1.n → ℝ, ∀ t, k ≤ t → t ≤ v → (Sides r α c b b' l l' t ∧ SevenLastManyEightLook.Down r α c H a t) ∧
      ∀ i, Inner w.1.n (plc r α c 0 i).1 → (plc r α c t i).2 = y i ∧ (tgt r α c t i).2 = y i := by
  have D := O.duo
  have run := lasts O C S F hv nc
  obtain ⟨k₁, ⟨k₁', E₁, h1⟩, hk⟩ := epochs_add 1 (b := 1) hk
  have h1 : k₁' ≤ k₁ := h1
  obtain ⟨k₂', E₂, h2⟩ := hk
  have h2 : k₂' ≤ k := h2
  have s1 := E₁.1
  have s2 := E₂.1
  have down₁ : SevenLastManyEightLook.Down r α c H a k₁' := by
    rcases (run k₁' s1 (by omega)).2 with his | ⟨u, σ, F', his⟩
    · exact .inl ⟨his _ s1 le_rfl, fun g hg => lands D E₁ fun t h1 h2 => ((his t h1 h2).foe g hg).2⟩
    · exact .inr ⟨u, σ, F', fun g hg gu => lands D E₁ fun t h1 h2 => his t h1 h2 g hg gu⟩
  have down : ∀ t, k₁' ≤ t → t ≤ v → SevenLastManyEightLook.Down r α c H a t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => down₁
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) C (run t (by omega) (by omega)).1.1
  have aim : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, k₁ ≤ t → t ≤ v → (tgt r α c t i).2 = (tgt r α c k₁ i).2 := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih => exact fun h => ((down t (by omega) (by omega)).keep O (by omega) C (run t (by omega) (by omega)).1.1 hi).trans (ih (by omega))
  have still : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, k₂' ≤ t → t ≤ v → (plc r α c t i).2 = (tgt r α c k₁ i).2 ∧ (tgt r α c t i).2 = (tgt r α c k₁ i).2 := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨lands D E₂ fun t h1 h2 => aim i hi t h1 (by omega), aim i hi _ (by omega) (by omega)⟩
    | succ t ht ih => exact fun h => still_next O (by omega) C (run t (by omega) (by omega)).1.1 (down t (by omega) (by omega)) hi (ih (by omega))
  exact ⟨fun i => (tgt r α c k₁ i).2, fun t t1 t2 => ⟨⟨(run t (by omega) t2).1.1, down t (by omega) t2⟩, fun i hi => still i hi t (by omega) t2⟩⟩

/-! ## 2. The leaders over followers that rest at one height -/

/-- All followers are at the height `Ξ`. -/
def Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop := ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = Ξ

/-- The leader `l'` is on its home line to `Ξ`. -/
def OnLine (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b' (plc r α c t l').1 ∧ offs b' (plc r α c t l').1 ≤ 2 / 5) ∧ (plc r α c t l').2 = Ξ + offs b' (plc r α c t l').1 / 4

/-- The target of `l'` is on its home line to `Ξ`, and not further outside than `l'`. -/
def Homeward (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b' (tgt r α c t l').1 ∧ offs b' (tgt r α c t l').1 ≤ offs b' (plc r α c t l').1) ∧ (tgt r α c t l').2 = Ξ + offs b' (tgt r α c t l').1 / 4

/-- **The way of a leader that has looked at followers that rest at `Ξ`**: homeward on the line; straight down; more than `1/10` above `Ξ`; or under `Ξ`. -/
def Way (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (OnLine r α c b' Ξ l' t ∧ Homeward r α c b' Ξ l' t) ∨
  (offs b' (tgt r α c t l').1 = offs b' (plc r α c t l').1 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2) ∨
  (Ξ + 1 / 10 < (plc r α c t l').2 ∧ Ξ + 1 / 10 < (tgt r α c t l').2) ∨
  ((plc r α c t l').2 < Ξ ∧ (tgt r α c t l').2 < Ξ)

/-- **With both leaders on their home lines and homeward, and the followers at rest at `Ξ`, the start is over.** -/
theorem over_of_homeward (D : Duo r α c e b b' l l') (F : Flat r α c Ξ t) (F' : ∀ f, Inner w.1.n (plc r α c t f).1 → (tgt r α c t f).2 = Ξ)
    (L : OnLine r α c b Ξ l t) (L' : OnLine r α c b' Ξ l' t) (h : Homeward r α c b Ξ l t) (h' : Homeward r α c b' Ξ l' t) : Over r α c t := by
  have line : ∀ β p, Leads (plc r α c t) β p → OnLine r α c β Ξ p t ∧ Homeward r α c β Ξ p t := by
    intro β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨L, h⟩
    · exact ⟨L', h'⟩
  by_cases hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · refine .inl (coming_clean (H := Ξ) D.n5 D.two (D.stay t).framed ⟨fun f hf => ⟨F f hf, F' f hf⟩, fun β p hp => ?_⟩ hb)
    obtain ⟨⟨⟨-, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := line β p hp
    refine ⟨⟨h4, h5, h2⟩, ⟨h3, h6⟩, fun h0 => ?_⟩
    rcases D.third hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (h1.symm.trans h0) D.b0
    · exact absurd (h1.symm.trans h0) D.b0'
  push Not at hb
  refine .inr (.inr ⟨Ξ, (SevenOver.homeAt_iff (SevenSpan.image_iff (plc r α c t))).2 (by rw [add_zero]; exact ⟨F, fun β p hp => (line β p hp).1, hb⟩), F', fun β p hp => (line β p hp).2⟩)

theorem home_level (D : Duo r α c e b b' l l') (F : Flat r α c Ξ t) {H' : ℝ} (h : HomeX (plc r α c t) H') : H' = Ξ := by
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
  exact (h.1 g hg).symm.trans (F g hg)

/-- **A look of `l'` without a good view**, over followers that are all at `Ξ`. -/
theorem way_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Flat r α c Ξ t) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') :
    (OnLine r α c b' Ξ l' t ∧ OnLine r α c b' Ξ l' (t + 1) ∧ Homeward r α c b' Ξ l' (t + 1)) ∨
      ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧ SevenCalledBack.Aim (Ξ - 2 * (palette w.1.col).card - 2) Ξ (offs b' (plc r α c t l').1) (plc r α c t l').2 o₁ h₁ ∧
        offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (o₁ - offs b' (plc r α c t l').1) ∧
        (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + β * (h₁ - (plc r α c t l').2) := by
  have D := O.duo
  obtain ⟨-, e1, hT⟩ := D.look hl
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    obtain rfl := home_level D F hH
    have L : OnLine r α c b' H' l' t := hH.2.1 b' l' (D.lead' t)
    obtain ⟨H₂, h₂, β, g0, g1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead' t) hH hT
    obtain rfl := home_level D F h₂
    refine .inl ⟨L, by unfold OnLine; rw [e1]; exact L, ?_⟩
    obtain ⟨⟨h1, -⟩, h3⟩ := L
    have o : offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (0 - offs b' (plc r α c t l').1) := by
      rw [hz, ← SevenOver.offs_self b', ← offs_mix D.b0']; rfl
    unfold Homeward
    rw [o, e1]
    refine ⟨⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) h1], by nlinarith [mul_nonneg g0 h1]⟩, ?_⟩
    rw [hz, SevenOver.part_snd, h3]
    ring
  · obtain ⟨W, ⟨g, hg, eg⟩, -, o₁, h₁, β, g0, g1, hA, h1, h2, -⟩ := O.bad_look ht hl hH hS
    obtain rfl : W = Ξ := eg.symm.trans (F g hg)
    exact .inr ⟨o₁, h₁, β, g0, g1, hA, h1, h2⟩

/-- After a look without a good view the way is of one of the four kinds. -/
theorem Way.look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Flat r α c Ξ t) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') : Way r α c b' Ξ l' (t + 1) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases way_look O ht F hl hS with ⟨-, h1, h2⟩ | ⟨o₁, h₁, β, g0, g1, hA, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  unfold Way
  rw [(O.duo.look hl).2.1, h1, h2]
  rcases hA with ⟨-, rfl, a2, -⟩ | ⟨-, a2, -, rfl⟩ | ⟨a1, -, rfl⟩ | ⟨-, a2, rfl, rfl⟩
  · exact .inr (.inl ⟨by ring, by nlinarith [mul_nonneg g0 (sub_nonneg.2 a2)]⟩)
  · exact .inr (.inr (.inl ⟨a2, by rw [sub_self, mul_zero, add_zero]; exact a2⟩))
  · exact .inr (.inr (.inr ⟨by linarith, by rw [sub_self, mul_zero, add_zero]; linarith⟩))
  · exact .inr (.inl ⟨by ring, by nlinarith [mul_nonneg g0 (sub_nonneg.2 a2.le)]⟩)

/-- One event. -/
theorem Way.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Flat r α c Ξ t) (hS : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (W : Way r α c b' Ξ l' t) :
    Way r α c b' Ξ l' (t + 1) := by
  have D := O.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact .look O ht F hl (hS hl)
  have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1]; exact offs_mix D.b0' _ _ _
  have y : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
  unfold Way OnLine Homeward at W ⊢
  rw [e2, o, y]
  rcases W with ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨⟨⟨mix_ge g0 g1 h1 h4, mix_le g0 g1 h2 (h5.trans h2)⟩, by rw [h3, h6]; ring⟩, ⟨h4, mix_ge g0 g1 h5 le_rfl⟩, h6⟩
  · exact .inr (.inl ⟨by rw [h1]; ring, mix_ge g0 g1 h2 le_rfl⟩)
  · exact .inr (.inr (.inl ⟨SevenLastManyEight.mix_gt g0 g1 h1 h2, h2⟩))
  · exact .inr (.inr (.inr ⟨SevenLastManyEight.mix_lt g0 g1 h1 h2, h2⟩))

/-- `l'` is not outside `2/5` and strictly under its home line. -/
def Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b' (plc r α c t l').1 ∧ offs b' (plc r α c t l').1 ≤ 2 / 5) ∧ (plc r α c t l').2 < Ξ + offs b' (plc r α c t l').1 / 4

/-- **`l'` leaves its home line downwards, for ever**: its target is strictly under the line, and it is there itself, or still at the point `x₀` of the line, straight above its target. -/
def Slant (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (x₀ : ℝ × ℝ) (t : ℕ) : Prop :=
  ((0 ≤ offs b' (tgt r α c t l').1 ∧ offs b' (tgt r α c t l').1 ≤ 2 / 5) ∧ (tgt r α c t l').2 < Ξ + offs b' (tgt r α c t l').1 / 4) ∧
    (Lost r α c b' Ξ l' t ∨ (plc r α c t l' = x₀ ∧ offs b' (tgt r α c t l').1 = offs b' x₀.1))

/-- A leader on its line that is not homeward leaves it. -/
theorem Way.slant (W : Way r α c b' Ξ l' t) (L : OnLine r α c b' Ξ l' t) (h : ¬ Homeward r α c b' Ξ l' t) : Slant r α c b' Ξ l' (plc r α c t l') t := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := L
  rcases W with ⟨-, h'⟩ | ⟨h4, h5⟩ | ⟨h4, -⟩ | ⟨h4, -⟩
  · exact absurd h' h
  · refine ⟨⟨by rw [h4]; exact ⟨h1, h2⟩, ?_⟩, .inr ⟨rfl, h4⟩⟩
    rcases h5.lt_or_eq with h5 | h5
    · rw [h4]; linarith
    · exact absurd ⟨by rw [h4]; exact ⟨h1, le_rfl⟩, by rw [h4, h5]; exact h3⟩ h
  · linarith
  · linarith

theorem Lost.next (O : Opn r α c e b b' l l' T) (S : Slant r α c b' Ξ l' x₀ t) (B : Lost r α c b' Ξ l' t) : Lost r α c b' Ξ l' (t + 1) := by
  have D := O.duo
  unfold Lost at B ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := B
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, -⟩ := S
  rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have y : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rw [o, y]
    refine ⟨⟨mix_ge g0 g1 h1 h4, mix_le g0 g1 h2 h5⟩, ?_⟩
    have := SevenLastManyEight.mix_lt (u := (plc r α c t l').2 - offs b' (plc r α c t l').1 / 4) (v := (tgt r α c t l').2 - offs b' (tgt r α c t l').1 / 4) (y := Ξ) g0 g1
      (by linarith) (by linarith)
    linarith
  · rw [e1]; exact ⟨⟨h1, h2⟩, h3⟩

theorem Slant.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Flat r α c Ξ t) (hS : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') (hx : x₀.2 = Ξ + offs b' x₀.1 / 4)
    (S : Slant r α c b' Ξ l' x₀ t) : Slant r α c b' Ξ l' x₀ (t + 1) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have S' := S
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, B⟩ := S
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [← e2] at h4 h5 h6
    refine ⟨⟨⟨h4, h5⟩, h6⟩, ?_⟩
    rcases B with B | ⟨B, B'⟩
    · exact .inl (B.next O S')
    rcases g0.eq_or_lt with rfl | g0
    · refine .inr ⟨?_, by rw [e2]; exact B'⟩
      rw [e1, B]; unfold partWay; simp
    refine .inl ?_
    rw [e2] at h4 h5 h6
    have o : offs b' (plc r α c (t + 1) l').1 = offs b' x₀.1 := by
      rw [e1, B]
      show offs b' (_ + γ * (_ - _)) = _
      rw [offs_mix D.b0', B']; ring
    have y : (plc r α c (t + 1) l').2 = x₀.2 + γ * ((tgt r α c t l').2 - x₀.2) := by rw [e1, B]; rfl
    unfold Lost
    rw [o, y, ← B']
    rw [← B'] at hx
    exact ⟨⟨h4, h5⟩, by rw [hx]; nlinarith⟩
  · have B : Lost r α c b' Ξ l' t := by unfold Lost; rw [← e0]; exact ⟨⟨h4, h5⟩, h6⟩
    refine ⟨?_, .inl (B.next O S')⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := B
    rcases way_look O ht F hl (hS hl) with ⟨h, -⟩ | ⟨o₁, h₁, β, g0, g1, hA, a1, a2⟩
    · exact absurd h.2 h3.ne
    have key : (offs b' (plc r α c t l').1 ≤ o₁ ∧ o₁ ≤ 2 / 5) ∧ h₁ ≤ (plc r α c t l').2 := by
      rcases hA with ⟨-, rfl, q, -⟩ | ⟨-, q, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, q, rfl, rfl⟩
      · exact ⟨⟨le_rfl, h2⟩, q⟩
      · linarith
      · exact ⟨⟨h2, le_rfl⟩, le_rfl⟩
      · exact ⟨⟨le_rfl, h2⟩, q.le⟩
    have q1 := mix_ge g0 g1 le_rfl key.1.1
    have q2 := mix_le g0 g1 h2 key.1.2
    have q3 := mix_le g0 g1 le_rfl key.2
    rw [a1, a2]
    exact ⟨⟨h1.trans q1, q2⟩, by linarith⟩

/-! ## 3. From a leader that leaves its line to the end of the start -/

/-- **A leader calls while the other one, `l'`, goes down from the top, and the half of `l'` has one colour only**: all followers are at rest at `Ξ`. -/
def OneHue (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ) ∧ Dives r α c b' Ξ l' t ∧ ¬ Hues r α c b' t

/-- With all followers at rest at `Ξ` and `l'` on its way down from the top, the state is `Below`. -/
theorem below_of (F : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ) (D : Duo r α c e b b' l l') (V : Dives r α c b' Ξ l' t) (u : Fin w.1.n) :
    Below r α c b' Ξ l' u t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine ⟨V, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := F g hg.1
    rw [h1, h2, sub_self, abs_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := F g (D.inner 0 hg)
    rw [h1, h2]; constructor <;> linarith

/-- **From the moment when `l'` leaves its home line**, with all followers at rest at `Ξ`: some later call has the form `OneHue`, or this is impossible while the start is not over. -/
theorem slant_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' τ) (F : SevenLastManyEightLook.Down r α c H a τ)
    (still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c τ f).2 = Ξ ∧ (tgt r α c τ f).2 = Ξ) (L : OnLine r α c b' Ξ l' τ) (V : Slant r α c b' Ξ l' (plc r α c τ l') τ)
    (hE : r.EpochsBetween (restEpochs J N) τ T) :
    ∃ t, τ ≤ t ∧ t ≤ T ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ Tops r α c b b' Ξ l l' t ∧ Calling r α c b b' l l' t ∧ OneHue r α c b' Ξ l' t := by
  have D := O.duo
  -- the state up to the first call
  have run : ∀ v, v ≤ T → (∀ t, τ ≤ t → t < v → ¬ Calling r α c b b' l l' t) → ∀ t, τ ≤ t → t ≤ v → (Sides r α c b b' l l' t ∧ SevenLastManyEightLook.Down r α c H a t) ∧
      (∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ) ∧ Slant r α c b' Ξ l' (plc r α c τ l') t := by
    intro v hv nc t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, F⟩, still, V⟩
    | succ t ht ih =>
      intro h
      obtain ⟨⟨S, F⟩, still, V⟩ := ih (by omega)
      have nc := nc t ht (by omega)
      exact ⟨⟨sides_next O (by omega) C S F.sinks nc, F.next O (by omega) C S⟩, fun f hf => still_next O (by omega) C S F hf (still f hf),
        V.next O (by omega) (fun f hf => (still f (D.inner 0 hf)).1) (fun hl hS => nc ⟨down_view O C S F (D.lead' t) hS, .inr hl⟩) L.2⟩
  by_cases hc : ∃ t, τ ≤ t ∧ t ≤ T ∧ Calling r α c b b' l l' t
  · obtain ⟨g1, g2, g3⟩ := Nat.find_spec hc
    have first : ∀ t, τ ≤ t → t < Nat.find hc → ¬ Calling r α c b b' l l' t := fun t h1 h2 h3 => Nat.find_min hc h2 ⟨h1, by omega, h3⟩
    obtain ⟨⟨S₁, F₁⟩, still₁, V₁⟩ := run _ g2 first _ g1 le_rfl
    generalize Nat.find hc = v at *
    obtain ⟨Ξ', top⟩ := g3.1
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells v)
    obtain rfl : Ξ' = Ξ := (top.1 g hg).symm.trans (still₁ g (D.inner 0 hg)).1
    obtain ⟨⟨h5, h6⟩, h7 | ⟨h7, h8⟩⟩ := V₁
    · have := h7.2
      rw [top.2.2] at this
      have o : offs b' b' = 0 := SevenOver.offs_self b'
      have this : Ξ' < Ξ' + offs b' b' / 4 := this
      rw [o] at this; linarith
    have x0 : plc r α c τ l' = (b', Ξ') := h7.symm.trans top.2.2
    have dive : ∀ {t}, Sides r α c b b' l l' t → Slant r α c b' Ξ' l' (plc r α c τ l') t → plc r α c t l' = (b', Ξ') → Dives r α c b' Ξ' l' t := by
      intro t S V h
      refine ⟨S.2, ?_, .inr h⟩
      obtain ⟨⟨-, h6⟩, h7 | ⟨-, h8⟩⟩ := V
      · have h7 := h7.2
        rw [h] at h7
        have h7 : Ξ' < Ξ' + offs b' b' / 4 := h7
        rw [SevenOver.offs_self] at h7; linarith
      · rw [h8, x0] at h6
        have h6 : _ < Ξ' + offs b' b' / 4 := h6
        rw [SevenOver.offs_self] at h6; linarith
    refine ⟨v, g1, g2, ⟨S₁, F₁.sinks⟩, top, g3, still₁, dive S₁ ⟨⟨h5, h6⟩, .inr ⟨h7, h8⟩⟩ top.2.2, fun hu => ?_⟩
    obtain ⟨u, K⟩ := crew_on D n8 (s := v) ⟨by rw [top.2.1], by rw [top.2.2]⟩ (D.lead' v).1 hu
    exact (below_of still D (dive S V x0) u).ends O hH hN hJ K hE
  exfalso
  push Not at hc
  have run := run T le_rfl fun t h1 h2 => hc t h1 h2.le
  have hE : r.EpochsBetween (1 + darkEpochs J N) τ T := hE
  obtain ⟨k₁, ⟨k₁', E, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : k₁' ≤ k₁ := h1
  have kT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have lost : ∀ t, v ≤ t → t ≤ T → Lost r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by unfold Lost; rw [v4]; exact V.1
    | succ t ht ih => exact fun h => (ih (by omega)).next O (run t (by omega) (by omega)).2.2
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have B := lost k₁ (by omega) kT
  have V₁ := (run k₁ (by omega) kT).2.2.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u₀, h3, h4⟩ := dark_over (k := g) (y := Ξ) (F := Ξ) D O.frame hH hN hJ hg
    ⟨fun t h1 h2 => by
        rintro ⟨H', h⟩
        obtain rfl := home_level D (fun f hf => ((run t (by omega) h2).2.1 f (D.inner 0 hf)).1) h
        exact (lost t (by omega) h2).2.ne (h.2.1 b' l' (D.lead' t)).2,
      fun t h1 h2 hS => by
        obtain ⟨⟨S, F⟩, still, -⟩ := run t (by omega) h2
        obtain ⟨Ξ', top⟩ := down_view O C S F (D.lead' t) hS
        obtain rfl : Ξ' = Ξ := (top.1 g (D.inner t hg)).symm.trans (still g hg).1
        have h := (lost t (by omega) h2).2
        rw [top.2.2] at h
        have h : Ξ' < Ξ' + offs b' b' / 4 := h
        rw [SevenOver.offs_self] at h; linarith,
      fun t h1 h2 i hi => ((run t (by omega) h2).2.1 i (D.inner 0 hi)).1.ge,
      fun t h1 h2 => (run t (by omega) h2).2.1 g hg⟩
    ⟨by linarith [B.1.2, B.2, hH.1], by linarith [V₁.1.2, V₁.2, hH.1]⟩ hE
  exact O.opn u₀ h3 h4

/-! ## 4. The result -/

/-- **An early call**: everybody is at the height `Ξ`, both leaders on top, a leader looks, some robot still has another target, and neither leader is on its way down over a half as `Below` asks (then the start would be over in time). -/
structure EarlyCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  top : Tops r α c b b' Ξ l l' t
  look : r.Looks t l ∨ r.Looks t l'
  old : tgt r α c t ≠ plc r α c t
  high : ∀ u, ¬ (Crew r α c b u ∧ Below r α c b Ξ l u t)
  high' : ∀ u, ¬ (Crew r α c b' u ∧ Below r α c b' Ξ l' u t)

/-- **The two calls that are left**, at the time `t` with the common height `Ξ`: an early call, before the time `k`; or a later one, while the other leader goes down over a half with followers of one colour only. -/
def Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (k t : ℕ) (Ξ : ℝ) : Prop :=
  (t < k ∧ EarlyCall r α c b b' Ξ l l' t) ∨
    (k ≤ t ∧ Tops r α c b b' Ξ l l' t ∧ Calling r α c b b' l l' t ∧ (OneHue r α c b' Ξ l' t ∨ OneHue r α c b Ξ l t))

/-- The epochs of `over_or_left` after the first three. -/
def lateEpochs (J N : ℕ) : ℕ := darkEpochs J N + restEpochs J N

/-- **The state `Aligned` of task 7828, but for two kinds of calls.**  From `Cast`, `Sides` and `Sinks` the start is over within `3 + lateEpochs` epochs, or a leader calls at a common height in one of the two ways of `Left`. -/
theorem over_or_left (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 3 s k) (hE : r.EpochsBetween (lateEpochs J N) k T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, (s ≤ t ∧ t ≤ T) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ Left r α c b b' l l' k t Ξ := by
  by_contra hO
  push Not at hO
  obtain ⟨hO, no⟩ := hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨k₄, hE, hE'⟩ := epochs_add _ hE
  have k4 := epochs_le hE
  have k5 := epochs_le hE'
  -- no call in the first three epochs
  have early : ∀ t, s ≤ t → t < k → ¬ Calling r α c b b' l l' t := by
    intro t h1 h2 h3
    have hc : ∃ t, s ≤ t ∧ Calling r α c b b' l l' t := ⟨t, h1, h3⟩
    obtain ⟨g1, g3⟩ := Nat.find_spec hc
    have g2 : Nat.find hc ≤ t := Nat.find_min' hc ⟨h1, h3⟩
    have first : ∀ t, s ≤ t → t < Nat.find hc → ¬ Calling r α c b b' l l' t := fun t h1 h2 h3 => Nat.find_min hc h2 ⟨h1, h3⟩
    generalize Nat.find hc = v at *
    have SF := (lasts O C S F (by omega) first v g1 le_rfl).1
    obtain ⟨⟨Ξ, top⟩, hl⟩ := g3
    have hE₁ : r.EpochsBetween (restEpochs J N) v T := epochs_earlier (by omega) hE'
    refine no v Ξ ⟨g1, by omega⟩ SF (.inl ⟨by omega, top, hl, fun rest => ?_, fun u h => h.2.ends O.symm hH.symm hN hJ h.1 hE₁, fun u h => h.2.ends O hH hN hJ h.1 hE₁⟩)
    have o := SevenOver.offs_self b
    have o' := SevenOver.offs_self b'
    refine hO v (by omega) (over_of_homeward D top.1 (fun f hf => by rw [rest]; exact top.1 f hf) ?_ ?_ ?_ ?_) <;> first
      | (unfold OnLine; rw [top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ 2 / 5) ∧ Ξ = Ξ + offs b b / 4; rw [o]; norm_num)
      | (unfold OnLine; rw [top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ 2 / 5) ∧ Ξ = Ξ + offs b' b' / 4; rw [o']; norm_num)
      | (unfold Homeward; rw [rest, top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ offs b b) ∧ Ξ = Ξ + offs b b / 4; rw [o]; norm_num)
      | (unfold Homeward; rw [rest, top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ offs b' b') ∧ Ξ = Ξ + offs b' b' / 4; rw [o']; norm_num)
  obtain ⟨m, hm, E₃⟩ : ∃ m, r.EpochsBetween 2 s m ∧ r.EpochsBetween 1 m k := epochs_add 2 hk
  obtain ⟨m', E₃, hm'⟩ := E₃
  have hm' : m' ≤ k := hm'
  have sm := epochs_le hm
  have mm := E₃.1
  -- the first time after them with both leaders on their home lines
  by_cases hc : ∃ t, k ≤ t ∧ t ≤ k₄ ∧ ∃ Ξ, Flat r α c Ξ t ∧ OnLine r α c b Ξ l t ∧ OnLine r α c b' Ξ l' t
  · obtain ⟨g1, g2, g3⟩ := Nat.find_spec hc
    have first : ∀ t, k ≤ t → t < Nat.find hc → ¬ ∃ Ξ, Flat r α c Ξ t ∧ OnLine r α c b Ξ l t ∧ OnLine r α c b' Ξ l' t := fun t h1 h2 h3 => Nat.find_min hc h2 ⟨h1, by omega, h3⟩
    generalize Nat.find hc = v at *
    obtain ⟨Ξ, F₁, L, L'⟩ := g3
    have nc : ∀ t, s ≤ t → t < v → ¬ Calling r α c b b' l l' t := by
      intro t h1 h2 h3
      rcases Nat.lt_or_ge t k with h4 | h4
      · exact early t h1 h4 h3
      obtain ⟨Ξ', top⟩ := h3.1
      refine first t h4 h2 ⟨Ξ', top.1, ?_, ?_⟩
      · unfold OnLine; rw [top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ 2 / 5) ∧ Ξ' = Ξ' + offs b b / 4; rw [SevenOver.offs_self]; norm_num
      · unfold OnLine; rw [top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ 2 / 5) ∧ Ξ' = Ξ' + offs b' b' / 4; rw [SevenOver.offs_self]; norm_num
    obtain ⟨y, run⟩ := rests O C S F hm (by omega) (by omega : v ≤ T) nc
    have yΞ : ∀ i, Inner w.1.n (plc r α c 0 i).1 → y i = Ξ := fun i hi => ((run v (by omega) le_rfl).2 i hi).1.symm.trans (F₁ i (D.inner v hi))
    have still : ∀ t, m ≤ t → t ≤ v → ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ := fun t h1 h2 f hf => by
      rw [← yΞ f hf]; exact (run t h1 h2).2 f hf
    have flat : ∀ t, m ≤ t → t ≤ v → Flat r α c Ξ t := fun t h1 h2 f hf => (still t h1 h2 f (D.inner 0 hf)).1
    have blind' : ∀ t, m ≤ t → t < v → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l' := fun t h1 h2 hl hS =>
      nc t (by omega) h2 ⟨down_view O C (run t h1 h2.le).1.1 (run t h1 h2.le).1.2 (D.lead' t) hS, .inr hl⟩
    have blind : ∀ t, m ≤ t → t < v → r.Looks t l → ¬ Snd w.1.col (plc r α c t) l := fun t h1 h2 hl hS =>
      nc t (by omega) h2 ⟨down_view O C (run t h1 h2.le).1.1 (run t h1 h2.le).1.2 (D.lead t) hS, .inl hl⟩
    have way' : Way r α c b' Ξ l' v := by
      obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E₃ l'
      have : ∀ t, q + 1 ≤ t → t ≤ v → Way r α c b' Ξ l' t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => .look O (by omega) (flat q q1 (by omega)) q3 (blind' q q1 (by omega) q3)
        | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) (flat t (by omega) (by omega)) (blind' t (by omega) (by omega))
      exact this v (by omega) le_rfl
    have way : Way r α c b Ξ l v := by
      obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D.symm E₃ l
      have : ∀ t, q + 1 ≤ t → t ≤ v → Way r α c b Ξ l t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => .look O.symm (by omega) (flat q q1 (by omega)) q3 (blind q q1 (by omega) q3)
        | succ t ht ih => exact fun h => (ih (by omega)).next O.symm (by omega) (flat t (by omega) (by omega)) (blind t (by omega) (by omega))
      exact this v (by omega) le_rfl
    obtain ⟨⟨S₁, D₁⟩, -⟩ := run v (by omega) le_rfl
    have st := still v (by omega) le_rfl
    have hE₁ : r.EpochsBetween (restEpochs J N) v T := epochs_earlier g2 hE'
    by_cases h' : Homeward r α c b' Ξ l' v
    · by_cases h : Homeward r α c b Ξ l v
      · exact hO v (by omega) (over_of_homeward D F₁ (fun f hf => (st f (D.inner 0 hf)).2) L L' h h')
      · obtain ⟨t, t1, t2, ⟨S₂, F₂⟩, top, call, one⟩ := slant_ends O.symm n8 hH.symm hN hJ C.symm S₁.symm D₁ st L (way.slant L h) hE₁
        exact no t Ξ ⟨by omega, t2⟩ ⟨S₂.symm, F₂⟩ (.inr ⟨by omega, top.symm, call.symm, .inr one⟩)
    · obtain ⟨t, t1, t2, SF, top, call, one⟩ := slant_ends O n8 hH hN hJ C S₁ D₁ st L' (way'.slant L' h') hE₁
      exact no t Ξ ⟨by omega, t2⟩ SF (.inr ⟨by omega, top, call, .inl one⟩)
  -- no such time: no home line and no good view
  push Not at hc
  have tops : ∀ t, k ≤ t → t ≤ k₄ → ¬ ∃ Ξ, Tops r α c b b' Ξ l l' t := by
    rintro t h1 h2 ⟨Ξ, top⟩
    refine hc t h1 h2 Ξ top.1 ?_ ?_
    · unfold OnLine; rw [top.2.1]; show (0 ≤ offs b b ∧ offs b b ≤ 2 / 5) ∧ Ξ = Ξ + offs b b / 4; rw [SevenOver.offs_self]; norm_num
    · unfold OnLine; rw [top.2.2]; show (0 ≤ offs b' b' ∧ offs b' b' ≤ 2 / 5) ∧ Ξ = Ξ + offs b' b' / 4; rw [SevenOver.offs_self]; norm_num
  have nc : ∀ t, s ≤ t → t < k₄ → ¬ Calling r α c b b' l l' t := fun t h1 h2 h3 => by
    rcases Nat.lt_or_ge t k with h4 | h4
    · exact early t h1 h4 h3
    · exact tops t h4 h2.le h3.1
  obtain ⟨y, run⟩ := rests O C S F hm (by omega) (by omega : k₄ ≤ T) nc
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g => Inner w.1.n (plc r α c 0 g).1) y
    (by obtain ⟨g, hg, -⟩ := C.foe l; exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.1⟩⟩)
  have hj := (Finset.mem_filter.1 hj).2
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := (hrel k (by omega)).2 j (D.inner _ hj)
  have ej := ((run k (by omega) k4).2 j hj).1
  obtain ⟨u₀, h3, h4⟩ := dark_over (k := j) (y := y j) (F := y j) D hF hH hN hJ hj
    ⟨fun t h1 h2 => by
        rintro ⟨H', h⟩
        exact hc t h1 h2 H' h.1 (h.2.1 b l (D.lead t)) (h.2.1 b' l' (D.lead' t)),
      fun t h1 h2 hS => tops t h1 h2 (down_view O C (run t (by omega) h2).1.1 (run t (by omega) h2).1.2 (D.lead' t) hS),
      fun t h1 h2 i hi => by
        rw [((run t (by omega) h2).2 i (D.inner 0 hi)).1]
        exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner 0 hi⟩),
      fun t h1 h2 => (run t (by omega) h2).2 j hj⟩
    ⟨by linarith, by linarith⟩ hE
  exact hO u₀ (by omega) h4

/-- **Whose targets can be old in an early call**: every follower of another colour than `a`, but for at most one, has a target at the height `H`.  So if the common height is above `H`, they all still go down; if it is `H`, they rest. -/
theorem old_targets (l : Fin w.1.n) (F : Sinks r α c H a t) : ∃ u, ∀ g, Foe r α c a g → g ≠ u → (tgt r α c t g).2 = H := by
  rcases F with F | ⟨u, σ, F⟩
  · exact ⟨l, fun g hg _ => (F.foe g hg).2⟩
  · exact ⟨u, fun g hg gu => (F.foe g hg gu).2⟩

/-- **The join, from a rest**, `n ≥ 8`: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then none of the states of tasks 7812 and 7819 occurs in time, and after every state `Cast`, `Sides`, `Sinks` that occurs
in time a leader calls in one of the two ways of `Left`. -/
theorem over_or_never_free (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ k, r.EpochsBetween 3 τ k → r.EpochsBetween (lateEpochs J N) k T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, (τ ≤ t ∧ t ≤ T) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ Left r α c b b' l l' k t Ξ) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  rcases SevenLastManyEightCommon.over_or_never_common D n8 hF hH hN hJ K hE with h | ⟨h1, h2⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨⟨h1, fun τ k h3 h4 a H C S F => (over_or_left D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end SevenLastManyEightAligned

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
