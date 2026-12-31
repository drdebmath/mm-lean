module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadFew
public import MobilityMatters.Survey.Separation.Async.SevenLastManyHuesSmall

@[expose] public section

/-!
# Even teams, `n ≥ 8`, two colours: after case (3) with rank `1` of a last step of a leader the start is over in time

Hub task 7896, after 7882 (`SevenLastLeadFew.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: case (3) of `LeadOne`, rank `1`, is closed in full; case (1), leaders of different
colours, is open.**

`SevenLastLeadFew.LeadOne` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, and a leader makes the last step from a final view of the level `X`.  Its cases
(`LeadOne.cases`): (1) leaders of different colours; (3) both leaders have one colour `a` of rank `1`, all followers of the other colour are on their rows, and each half has at most two followers of the colour `a` (`Few`).

## Results

1. **Case (3) with rank `1` ends the start in time** (`One.ends_of`), two colours, every even `n ≥ 8`: `1 + darkEpochs J N` epochs after `t` the start is over.  It is not claimed that this case occurs, and not that it does not occur.
2. **The smaller residual** `LeadHues`: `LeadFew` with leaders of different colours, a condition on one state.  Reductions `over_or_leadHues`, `over_or_bareHues`, `start_or_bareHues`.

## Why

The colour `a` has row `X - 3/2`, the other colour has row `X - 5/2`.  Every follower of the colour `a` is at most `1/4` off its row, and its target is under `X - 7/4` (`One`).
* **The followers of the other colour rest** (`One.quiet`).  Suppose one of them, `k`, has an old target.  If it is not the nearest one of its half, a third follower gives a call that the final view or the order of the calls excludes
  (`no_pending`).  If it is the nearest one and another one was called, `Level.top` excludes its target.  If it alone was called, its leader is inside and lower than all followers, so it does not get home (`stuck`).
* **In a half with a follower of the colour `a` the leader is at `X - 7/12` or higher, and it rests** (`One.high`): from `Level.low`, or from `high_lone` if only the nearest one was called.  A leader at home that does not rest looked when
  no follower was more than `3/4` under it (`rest_or_dive`); the calls after that have higher targets than those at `t` (`no_dive`).
* **From there the start ends** (`Fade`).  The followers of the other colour never move.  Those of the colour `a` get under `X - 7/4` and stay there.  The high leader stays at `X - 3/2` or higher until it goes outside, so no home line
  and no service comes (`no_home`), and a good view of a leader is a final view of `X`, which needs all followers of the colour `a` at `X - 7/4` or higher (`Men.good`).  Once one of them has reached its target, no leader has a good view
  again, and `SevenLastAloneAfter.dark_over` applies.

## Status table

*Flow* is `F : Flow` of `SevenLastHomeInside.lean`, one half from the rest `s₀` to `t`, in numbers.  *Rows* is `W : Rows` at `t`.  *Scene* is `Z : SevenLastLeadThin.Scene`: the run is open up to `T`, `8 ≤ n`, two colours, both `Side`s from
the rest `s₀` to `t ≤ T`, leaders `Indoors`.  *Duo* is `D : Duo`: an admitted run, `n ≥ 5` even, a pair of bases with their leaders; *Open* is `O : Opn`: *Duo*, a frame at the start, and the start is not over up to `T`.  *Bounds*:
`hF` (frame), `hH : Low`, `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours.  *Two colours*: `card`.  *Stop*: `S : Stop`, `t` is the first last step after the rest at `s₀`.  *Men* is `M : Men`: the
leaders have the colour `a` of rank `1`, the other colours have rank `2`, two followers `u ≠ v` have another colour, the follower `k` has the colour `a`.  *Team* is `tm : Team` at `t`.  *At home*: the leaders are on their base columns at
`t`; *Home*: with their targets.  *Final*: a leader has at `t` a final view of the level `X`, seeing itself in some colour of the palette.  *Present*: the colour of each leader occurs among the followers.

| Statement | Hypotheses | Status |
|---|---|---|
| `no_pending` | *Flow*, `M = 2`, `s₀ ≤ t`, *Rows*, `k` a follower of the half of the other colour and not the nearest one, `three` (a third follower) | PROVED, numbers |
| `stuck` | *Flow*, `s₀ ≤ x ≤ t`, `oth` (a follower `q` of the half rests at `Y₀`), `low` (no follower lower), `px`, `vx` (the leader is inside and under `Y₀` at `x`) | PROVED, numbers |
| `hold_any` | *Flow*, `s₀ ≤ x`, `oth` (`q` of the half rests at `R`), `vx : R + ρ q - 1/3 ≤ v x` | PROVED, numbers |
| `rest_or_dive` | *Flow*, `s₀ ≤ t`, `p0`, `p0'` (the leader is home with its target) | PROVED, numbers |
| `no_dive` | *Flow*, `M = 2`, `s₀ ≤ t`, *Rows*, a follower of each colour in the half, `p0`, `p0'`, `high : L - 7/12 ≤ v t` | PROVED, numbers |
| `high_lone` | *Flow*, `s₀ ≤ t`, *Rows*, `nK` (the nearest one has the leaders' colour), `q` of the half and of the other colour, `oth` (it rests on `L - 5/2`) | PROVED, numbers |
| `One.rows`; `One.floor` | *Scene*, `One`; `floor`: `s₀ ≤ v ≤ t`, `g` a follower | PROVED |
| `One.quiet` | *Scene*, `One`, `home` (`l'` is on its base column), `k` of the half of `l'` and of another colour than `a` | PROVED, over time |
| `One.high` | *Scene*, `One`, `home` (`l'` is on its base column with its target), `few` (at most two of the colour `a` in the half of `l'`), `g` of this half and of the colour `a` | PROVED, over time |
| `One.deep` | *Scene*, `One`, `g` of the half of `l'` and of the colour `a` | PROVED |
| `Men.symm`, `.am`; `.gap1`, `.gap2`; `.ld` | *Men*; `gap1`, `gap2`: the colour of `i` is, or is not, `a`; `ld`: *Duo*, `q` a leader | PROVED |
| `Men.good` | *Men*, *Duo*, *Team*, *At home*, `mu` (the other colour is on `X - 5/2`), `la` (the colour `a` is at most at `X - 5/4`), `hp`, `hq` (leaders `p`, `q`), `far` (`q` is not in `[X - 5/2, X - 3/2)`), `hS : Snd` for `p` | PROVED, one state |
| `Men.look` | *Men*, *Duo*, *Team*, *At home*, `mu`, `hW` (no waiting line), *Final*, `hT : Turn` of this leader | PROVED, one look |
| `Men.foll` | *Men*, *Duo*, *Team*, *At home*, `mu`, `i` a follower, `hT : Turn` of `i` | PROVED, one look |
| `Fade.no_home` | `Fade`, *Open*, *Men*, `t ≤ T` | PROVED |
| `Fade.bright` | `Fade`, *Open*, *Men* | PROVED |
| `Lead.next` | `Lead`, *Open*, *Men*, `t ≤ T`, `mu`, no home line, `Bright` | PROVED, one event |
| `Lead.wide` | `Lead`, *Duo*, `l'` is `2/5` or more outside | PROVED, one event |
| `Fade.next` | `Fade`, *Open*, *Men*, `t ≤ T` | PROVED, one event |
| **`Fade.ends`** | `Fade` at `s`, *Open*, *Men*, *Two colours*, `hH`, `hN`, `hJ`, `1 + darkEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| `one_of_few` | *Two colours*, *Team*, `sink` (no target of a follower above its place), `hp`, `hI` (*Final*, here for any colour), `am`, `ra` (`a` is in the palette, with rank `1`), `Few` | PROVED, one state |
| **`One.ends_of`** | *Scene*, `One`, `hH`, `hN`, `hJ`, *Home*, `hld` (both leaders have the colour `a`), `ra`, `few`, *Final*, `g` of the half of `l'` and of the colour `a`, `1 + darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `LeadHues.one`, `BareHues.one` | `LeadHues`; `BareHues` | PROVED: they are part of `LeadOne`, `BareOne` |
| **`over_or_leadHues`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, *Home*, `L : LeadOne`, *Present*, `twoEpochs` epochs from `t` to `T` | PROVED, over time; `LeadHues` is OPEN |
| **`over_or_bareHues`**, **`start_or_bareHues`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `huesEpochs` epochs | PROVED, over time; `BareHues` is OPEN |
| `Rows`, `One`, `Men`, `Lead`, `Away`, `Fade`, `Bright`, `LeadHues`, `BareHues`, `huesEpochs` | | DEFINED |

All of this is proof; no computer search was used.  `hold_any` is `SevenLastLeadFew.hold` for each rank, `stuck` follows the proof of `SevenLastLeadFew.lone_low`, and `Lead`, `Away`, `Fade` follow `SevenLastManyPlaces.lean`.

**Not covered here.**

* **`LeadHues`**, two colours: case (1), leaders of different colours.  Whether it occurs at a first last step after a rest is not known, and nothing new is proved about it.
* Whether case (3) occurs, with rank `1` or `2`.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* **`OutFar` and `InLess`** (in `HomeSmall`, part of `BareHues`), as `SevenLastBareJoin.lean` leaves them.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastLeadOne

/-! ## 1. One half, in numbers -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (sank)
open SevenLastManyHuesSmall (no_nearer)
open SevenLastManyAfter (mix_up' mix_up)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j k q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {R Y₀ L : ℝ} {K : Fin N → Prop}

/-- **One half at `t`**, `L` is the level; `K` are the followers of the leaders' colour, of rank `1`: they are at most `1/4` off their row, their targets are more than `1/4` under it, and only the closest one is under it (`dip`).
The others have rank `2` and are on their row. -/
structure Rows (H : Finset (Fin N)) (ρ κ y z : Fin N → ℝ) (L : ℝ) (K : Fin N → Prop) : Prop where
  one : ∀ q ∈ H, K q → ρ q = 3 / 2 ∧ L - 7 / 4 ≤ y q ∧ y q ≤ L - 5 / 4 ∧ z q < L - 7 / 4
  two : ∀ q ∈ H, ¬ K q → ρ q = 5 / 2 ∧ y q = L - 5 / 2
  dip : ∀ i ∈ H, ∀ k ∈ H, K i → K k → y i < L - 3 / 2 → κ i ≤ κ k

/-- **No follower of the other colour is pending**, if it is not the nearest one of its half and the half has a third follower. -/
theorem no_pending (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (st : s₀ ≤ t) (W : Rows H ρ κ (y t) (z t) L K) (hk : k ∈ H) (kK : ¬ K k) (kν : k ≠ ν)
    (three : ∃ j ∈ H, j ≠ ν ∧ j ≠ k) : ¬ z t k < y t k := by
  intro pend
  obtain ⟨x, x1, x2, hc, -⟩ := F.last hk st le_rfl pend
  obtain ⟨Y, k', c1, c2, e1, e2, oth, near, -, land⟩ := id hc
  have k3 : (k' : ℝ) ≤ 2 := by rw [hM] at c2; exact_mod_cast c2
  obtain ⟨r2, yk⟩ := W.two k hk kK
  have hν := near ν F.mem (F.min k hk kν)
  have aν := F.anti F.mem x1 x2.le le_rfl
  by_cases nK : K ν
  swap
  · obtain ⟨n1, n2⟩ := W.two ν F.mem nK
    rw [n1] at hν; linarith
  obtain ⟨n1, n2, n3, n4⟩ := W.one ν F.mem nK
  rw [n1] at hν
  have hY : Y < L := by linarith
  obtain ⟨j, hj, jν, jk⟩ := three
  have aj := F.anti hj x1 x2.le le_rfl
  have row : y x j ≠ Y - ρ j := fun h => by
    by_cases jK : K j
    · obtain ⟨j1, -⟩ := W.one j hj jK
      rw [j1] at h
      exact absurd (W.dip j hj ν F.mem jK nK (by linarith)) (not_le.2 (F.min j hj jν))
    · obtain ⟨j1, j2⟩ := W.two j hj jK
      rw [j1] at h; linarith
  have top : y x j = Y := (oth j hj jk).resolve_right row
  have low : y t j < y x j := by
    by_cases jK : K j
    · linarith [(W.one j hj jK).2.2.1]
    · linarith [(W.two j hj jK).2]
  have kj : κ k < κ j := by
    rcases lt_trichotomy (κ k) (κ j) with h | h | h
    · exact h
    · exact absurd (F.fan.key k hk j hj h).symm jk
    · exact absurd (near j hj h) row
  obtain ⟨x', a1, a2, hc', -⟩ := sank F hj x1 x2.le le_rfl low
  rcases Nat.lt_or_ge x x' with h | h
  · obtain ⟨Y', _, -, -, -, -, -, near', -⟩ := hc'
    have b1 := near' k hk kj
    have b2 := near' ν F.mem (F.min j hj jν)
    have b3 := F.anti hk a1 a2.le le_rfl
    have b4 := F.anti F.mem x1 h.le a2.le
    rw [r2] at b1; rw [n1] at b2
    linarith
  · exact no_nearer F hj hk kj a1 hc' h x2.le hc

/-- **A leader inside and lower than all followers does not get home**, while one follower rests at `Y₀` and none is lower: it can only go inwards or down. -/
theorem stuck (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) (hq : q ∈ H) (oth : ∀ w, s₀ ≤ w → w ≤ t → y w q = Y₀) (low : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ I, Y₀ ≤ y w g)
    (px : 0 < P x) (vx : v x < Y₀) : 0 < P t := by
  have rq := (F.sg.nums hq).2.2.2
  have ray : ∀ {w X' : ℝ} {w₀ : ℕ} {g : Fin N} {s s' : ℝ}, s₀ ≤ w₀ → w₀ ≤ t → g ∈ H → 0 ≤ s → s ≤ 1 → w = X' - s * d g → w < Y₀ → (∀ q ∈ H, y w₀ q = X' ∨ y w₀ q = X' - ρ q) →
      ((s < s' ∧ y w₀ g = X') ∨ (s' < s ∧ y w₀ g = X' - ρ g)) → s < s' := by
    intro w X' w₀ g s s' w1 w2 hg a0 a1 e hw all io
    obtain ⟨-, d0, d1, r1⟩ := F.sg.nums hg
    have h5 : s * d g ≤ 1 / 3 := by nlinarith
    have eX : X' = Y₀ := by
      have h6 := oth w₀ w1 w2
      rcases all q hq with h | h <;> rw [h6] at h <;> linarith
    rcases io with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact h6
    · linarith [low w₀ w1 w2 g (F.sub hg)]
  have inv : ∀ w, x ≤ w → w ≤ t → (v w < Y₀ ∧ v' w ≤ v w) ∧ 0 < P w ∧ 0 < P' w := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      intro _
      rcases F.leg h0 h1 with ⟨⟨e1, e2⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
      · exact ⟨⟨vx, e2.le⟩, px, by rw [e1]; exact px⟩
      obtain ⟨γ, g0, g1, e1, e2, -⟩ := way x w2.le le_rfl
      rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, -⟩
      · rw [h2] at e1 ⊢; rw [h3] at e2 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨⟨vx, by linarith⟩, px, by rw [← e1]; exact px⟩
      · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
        obtain ⟨t0, t1⟩ := SevenLastLeadThin.mix_unit g0 g1 a0 a1 a0' a1'
        have lt := ray (s := s + γ * (s' - s)) (s' := if s < s' then 2 else -1) w1 (w2.le.trans h1) hj t0 t1 (w := v x) (by rw [e2, b2, b4]; ring) vx all (by
          rcases io with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · left; rw [ite_eq_left h4]; exact ⟨by linarith, h5⟩
          · right; rw [ite_eq_right (not_lt.2 h4.le)]; exact ⟨by linarith, h5⟩)
        have hs : s < s' := by by_contra h; rw [ite_eq_right h] at lt; linarith
        refine ⟨⟨vx, ?_⟩, px, by rw [b3]; exact mul_pos (lt_of_le_of_lt a0 hs) A0⟩
        rw [e2, b4, b2]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 hs.le)) d0.le]
      · rw [h2, sub_self, mul_zero, add_zero] at e2
        linarith [low w₀ w1 (w2.le.trans h1) g hg]
      · rw [h2] at e1 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨⟨vx, by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h3)]⟩, px, by rw [← e1]; exact px⟩
    | succ w hw ih =>
      intro w1
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      rcases F.lead w (by omega) w1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, -, m⟩
      · rw [e1, e2, e3, e4]
        exact ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 i2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)]⟩, mix_up' b0 b1 i3 i4, i4⟩
      · rw [e1, e2]
        rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, -⟩
        · rw [h2, h3]; exact ⟨⟨i1, le_rfl⟩, i3, i3⟩
        · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
          have hs := ray (by omega) (by omega) hj a0 a1 b2 i1 all io
          exact ⟨⟨i1, by rw [b2, b4]; nlinarith⟩, i3, by rw [b3]; exact mul_pos (lt_of_le_of_lt a0 hs) A0⟩
        · linarith [low w (by omega) (by omega) g hg]
        · exact ⟨⟨i1, h3⟩, i3, by rw [h2]; exact i3⟩
  exact (inv t h1 le_rfl).2.1

/-- **A leader high over a resting follower `q` stays high**: `SevenLastLeadFew.hold` for each rank of `q`. -/
theorem hold_any (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (hq : q ∈ H) (oth : ∀ w, s₀ ≤ w → w ≤ t → y w q = R) (vx : R + ρ q - 1 / 3 ≤ v x) :
    ∀ w, x ≤ w → w ≤ t → R + ρ q - 1 / 3 ≤ v w ∧ R + ρ q - 1 / 3 ≤ v' w := by
  have rq := (F.sg.nums hq).2.2.2
  have ray : ∀ {w₀ : ℕ} {X' s s' w : ℝ} {g : Fin N}, s₀ ≤ w₀ → w₀ ≤ t → g ∈ H → 0 ≤ s → w = X' - s * d g → R + ρ q - 1 / 3 ≤ w → s' ≤ 1 → (∀ q ∈ H, y w₀ q = X' ∨ y w₀ q = X' - ρ q) → R + ρ q - 1 / 3 ≤ X' - s' * d g := by
    intro w₀ X' s s' w g w1 w2 hg a0 e hw a1' all
    obtain ⟨-, d0, d1, -⟩ := F.sg.nums hg
    have h1 := mul_nonneg a0 d0.le
    have h2 : s' * d g ≤ 1 / 3 := by nlinarith
    have h3 := all q hq
    rw [oth w₀ w1 w2] at h3
    rcases h3 with h | h <;> linarith
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    intro h1
    refine ⟨vx, ?_⟩
    rcases F.leg h0 h1 with ⟨⟨-, e2⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
    · rw [e2]; exact vx
    obtain ⟨γ, g0, g1, -, e2, -⟩ := way x w2.le le_rfl
    rcases m with ⟨-, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h2, -⟩ | ⟨-, h3, h4⟩
    · rw [h3] at e2 ⊢; linarith
    · rw [b4]
      exact ray (s := s + γ * (s' - s)) w1 (w2.le.trans h1) hj (by nlinarith [mul_nonneg g0 a0', mul_nonneg (sub_nonneg.2 g1) a0]) (by rw [e2, b2, b4]; ring) vx a1' all
    · rw [h2] at e2 ⊢; linarith
    · exfalso
      have h5 := h4 q (F.sub hq)
      rw [oth w₀ w1 (w2.le.trans h1)] at h5
      have := mul_nonneg g0 (sub_nonneg.2 h3)
      linarith
  | succ w hw ih =>
    intro w1
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) w1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, -, m⟩
    · rw [e2, e4]; exact ⟨mix_up b0 b1 i1 i2, i2⟩
    · rw [e2]
      refine ⟨i1, ?_⟩
      rcases m with ⟨-, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h2, -⟩ | ⟨-, h3, h4⟩
      · rw [h3]; exact i1
      · rw [b4]; exact ray (by omega) (by omega) hj a0 b2 i1 a1' all
      · rw [h2]; exact i1
      · exfalso
        have h5 := h4 q (F.sub hq)
        rw [oth w (by omega) (by omega)] at h5
        linarith

/-- **A leader at home with its target at home rests, or it dives**, from a look at `w₀` at which no follower was more than `3/4` under it, and it is at home since. -/
theorem rest_or_dive (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (p0 : P t = 0) (p0' : P' t = 0) :
    v' t = v t ∨ ∃ w₀, s₀ ≤ w₀ ∧ w₀ < t ∧ v t ≤ v w₀ ∧ (∀ g ∈ I, v w₀ - 3 / 4 ≤ y w₀ g) ∧ ∀ w, w₀ ≤ w → w ≤ t → P w = 0 := by
  rcases F.leg st le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · exact .inl h
  obtain ⟨γ, g0, g1, e1, e2, -⟩ := way t w2.le le_rfl
  rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, -, -, io⟩ | ⟨h2, -⟩ | ⟨h2, h3, h4⟩
  · left; rw [h3] at e2 ⊢; linarith
  · left
    obtain ⟨A0, -, -, -⟩ := F.sg.nums hj
    have hs' : s' = 0 := by
      rw [p0'] at b3
      exact (mul_eq_zero.1 b3.symm).resolve_right A0.ne'
    have hs : 0 < s := by
      rcases io with ⟨h, -⟩ | ⟨h, -⟩
      · linarith
      · linarith
    have h5 : s * A j * (1 - γ) = 0 := by rw [p0, p0', b1] at e1; linarith
    have h6 : γ = 1 := by
      have := (mul_eq_zero.1 h5).resolve_left (mul_pos hs A0).ne'
      linarith
    rw [e2, h6]; ring
  · left; rw [h2] at e2 ⊢; linarith
  · right
    have p1 : P w₀ = 0 := by rw [← h2]; exact p0'
    refine ⟨w₀, w1, w2, ?_, h4, fun w a b => ?_⟩
    · rw [e2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h3)]
    · obtain ⟨γ', -, -, e, -⟩ := way w a b
      rw [e, p0', p1]; ring

/-- **A high leader at home rests**, in a half with followers of both colours. -/
theorem no_dive (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (st : s₀ ≤ t) (W : Rows H ρ κ (y t) (z t) L K) (hk : k ∈ H) (kK : ¬ K k) (hg : g ∈ H) (gK : K g) (p0 : P t = 0) (p0' : P' t = 0)
    (high : L - 7 / 12 ≤ v t) : v' t = v t := by
  rcases rest_or_dive F st p0 p0' with h | ⟨w₀, w1, w2, up, all, zero⟩
  · exact h
  exfalso
  have hy : ∀ q ∈ H, L - 4 / 3 ≤ y w₀ q := fun q hq => by linarith [all q (F.sub hq)]
  have early : ∀ {x q z'}, x < t → q ∈ H → Cal H ρ κ M C S q (y x) (P x) (v x) z' → x < w₀ := fun {x q z'} h1 hq hc => by
    by_contra h
    obtain ⟨_, k', c1, c2, e1, -⟩ := hc
    have := (F.sg.pos q hq k' c1 c2).1
    rw [← e1, zero x (not_lt.1 h) h1.le] at this; exact lt_irrefl _ this
  obtain ⟨-, yk⟩ := W.two k hk kK
  obtain ⟨x', a1, a2, hc', le⟩ := sank F hk w1 w2.le le_rfl (by linarith [hy k hk])
  have a3 := early a2 hk hc'
  obtain ⟨Y, k', c1, c2, -, -, -, near, -, land⟩ := id hc'
  have k3 : (k' : ℝ) ≤ 2 := by rw [hM] at c2; exact_mod_cast c2
  have rν := (F.sg.nums F.mem).2.2.2
  by_cases kν : k = ν
  · subst kν
    have gk : g ≠ k := fun h => kK (h ▸ gK)
    obtain ⟨-, g2, -, g4⟩ := W.one g hg gK
    obtain ⟨x, x1, x2, hc, -⟩ := F.last hg st le_rfl (by linarith)
    have x3 := early x2 hg hc
    obtain ⟨Y', m, d1, d2, -, -, -, near', -, land'⟩ := hc
    have m3 : (m : ℝ) ≤ 2 := by rw [hM] at d2; exact_mod_cast d2
    have h1 := near' k F.mem (F.min g hg gk)
    have h2 := F.anti F.mem x1 x3.le w2.le
    rw [(W.two k hk kK).1] at h1
    linarith [hy k hk]
  · have h1 := near ν F.mem (F.min k hk kν)
    have h2 := F.anti F.mem a1 a3.le w2.le
    linarith [hy ν F.mem]

/-- **If the nearest follower has the leaders' colour and a follower `q` of the other colour rested all the time, the leader is at `L - 1/3` or higher.** -/
theorem high_lone (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (W : Rows H ρ κ (y t) (z t) L K) (nK : K ν) (hq : q ∈ H) (qK : ¬ K q) (oth : ∀ w, s₀ ≤ w → w ≤ t → y w q = L - 5 / 2) :
    L - 1 / 3 ≤ v t := by
  obtain ⟨-, n2, -, n4⟩ := W.one ν F.mem nK
  obtain ⟨r2, -⟩ := W.two q hq qK
  obtain ⟨x, x1, x2, hc, -⟩ := F.last F.mem st le_rfl (by linarith)
  obtain ⟨Y, k, c1, c2, e1, e2, all, -, le, -⟩ := hc
  have aν := F.anti F.mem x1 x2.le le_rfl
  have qν : q ≠ ν := fun h => qK (h ▸ nK)
  have hY : Y = L := by
    have h := all q hq qν
    rw [oth x x1 x2.le, r2] at h
    rcases h with h | h <;> linarith
  have h3 := F.sg.third F.mem c1 c2
  have := (hold_any F x1 hq oth (by rw [e2, r2, hY]; linarith) t x2.le le_rfl).1
  rw [r2] at this; linarith

end numbers

/-! ## 2. Case (3), rank `1`, at the last step -/

section run

open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseHalves (folls mem_folls)
open SevenSeenService (halfOf mem_half below far)
open SevenLastPending (Present)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of)
open SevenLastManyLeader (Sent levels)
open SevenLastTrueLeft (unsent home_down)
open SevenLastManyTrue (height_ne)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastLeadBad (lead_spot)
open SevenLastLeadThin (Few LeadFew)
open SevenLastLeadFew (LeadOne twoEpochs oneEpochs BareOne)
open SevenOver (HomeX WaitX)
open SevenLastAloneAfter (Dark darkEpochs)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q u v ν ν' : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ} {a : Fin w.1.m}

/-- **What is known at `t` in case (3) if the leaders' colour `a` has rank `1`**, one configuration, for the level `X`: the followers of the other colour have rank `2` and are on their row; those of the colour `a` are at most `1/4`
off their row, their targets are more than `1/4` under it, and only the closest one of a half is under it. -/
structure One (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → below w.1.col i = 5 / 2 ∧ (plc r α c t i).2 = X - 5 / 2
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → below w.1.col i = 3 / 2 ∧ X - 7 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 5 / 4 ∧ (tgt r α c t i).2 < X - 7 / 4
  dip : ∀ β i k, Base w.1.n β → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t i).1 → w.1.col i = a → w.1.col k = a → (plc r α c t i).2 < X - 3 / 2 →
    |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|

theorem One.rows (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) :
    Rows (halfOf (plc r α c s₀) b') (below w.1.col) (far (plc r α c s₀) b') (fun g => (plc r α c t g).2) (fun g => (tgt r α c t g).2) X fun g => w.1.col g = a :=
  ⟨fun q hq h => S.la q (Z.inner hq t) h, fun q hq h => S.mu q (Z.inner hq t) h, fun i hi k hk ci ck h => by
    rw [Z.far_eq hi, Z.far_eq hk]; exact S.dip b' i k (Z.opn.duo.lead' t).1 (Z.inner hi t) (Z.inner hk t) (Z.own hi) ci ck h⟩

/-- All followers were at `X - 5/2` or higher since `s₀`. -/
theorem One.floor (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) {v : ℕ} (h1 : s₀ ≤ v) (h2 : v ≤ t) (hg : g ∈ folls (plc r α c s₀)) : X - 5 / 2 ≤ (plc r α c v g).2 := by
  have hi : Inner w.1.n (plc r α c t g).1 := Z.opn.duo.inner t (mem_folls.1 hg)
  have h3 : (plc r α c t g).2 ≤ (plc r α c v g).2 := (Z.split hi).elim (fun h => Z.side.flow.anti h h1 h2 le_rfl) fun h => Z.side'.flow.anti h h1 h2 le_rfl
  by_cases h : w.1.col g = a
  · linarith [(S.la g hi h).2.1]
  · linarith [(S.mu g hi h).2]

/-- **The followers of the other colour rest.** -/
theorem One.quiet (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (home : (plc r α c t l').1 = b') (hk : k ∈ halfOf (plc r α c s₀) b') (hc : w.1.col k ≠ a) : tgt r α c t k = plc r α c t k := by
  have F := Z.side'.flow
  have D := Z.opn.duo
  by_contra old
  have pend : (tgt r α c t k).2 < (plc r α c t k).2 := lt_of_le_of_ne (F.sink t Z.late le_rfl k hk) (height_ne D (Z.inner hk t) old)
  by_cases kν : k = ν'
  swap
  · exact no_pending F Z.card Z.late (S.rows Z) hk hc kν (Z.side'.three k hk kν) pend
  subst kν
  obtain ⟨r2, yk⟩ := S.mu k (Z.inner hk t) hc
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  have un : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ k → ¬ Sent r α c s₀ t q := fun q hq h hs => by
    obtain ⟨Y, V⟩ := lv q hq hs
    have h1 := V.near k hk (F.min q hq h)
    have h2 := V.top h
    rw [r2] at h1; linarith
  obtain ⟨q, hq, qk⟩ := Z.side'.ex
  have rest := rs q hq (un q hq qk)
  have qc : w.1.col q ≠ a := fun h => by
    obtain ⟨-, h1, -, h2⟩ := S.la q (Z.inner hq t) h
    rw [rest] at h2; linarith
  obtain ⟨q2, yq⟩ := S.mu q (Z.inner hq t) qc
  have oth : ∀ w, s₀ ≤ w → w ≤ t → (plc r α c w q).2 = X - 5 / 2 := fun w h1 h2 => (unsent D Z.side' Z.still (fun v _ _ q hq => Z.inner hq v) hq (un q hq qk) rest h1 h2).trans yq
  obtain ⟨x, x1, x2, ⟨Y, m, c1, c2, e1, e2, all, -, -, land⟩, -⟩ := F.last hk Z.late le_rfl pend
  obtain ⟨c3, c4, -⟩ := F.sg.pos k hk m c1 c2
  have m3 : (m : ℝ) ≤ 2 := by rw [Z.card] at c2; exact_mod_cast c2
  have h1 := all q hq qk
  simp only [oth x x1 x2.le, q2] at h1
  rcases h1 with h1 | h1
  · have := stuck F x1 x2.le hq oth (fun w h1 h2 g hg => S.floor Z h1 h2 hg) (by rw [e1]; exact c3) (by rw [e2, ← h1]; linarith)
    simp only [home, offs_base D.b0', neg_zero] at this
    exact lt_irrefl _ this
  · linarith

/-- **In a half with a follower of the colour `a` the leader is at `X - 7/12` or higher, and it rests.** -/
theorem One.high (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (home : (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b')
    (few : ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) :
    X - 7 / 12 ≤ (plc r α c t l').2 ∧ (tgt r α c t l').2 = (plc r α c t l').2 := by
  have F := Z.side'.flow
  have D := Z.opn.duo
  obtain ⟨m, hm, mc⟩ : ∃ m ∈ halfOf (plc r α c s₀) b', w.1.col m ≠ a := by
    by_contra hno
    push Not at hno
    obtain ⟨i, j, h⟩ := few
    have h := fun k hk => h k (Z.inner hk t) (Z.own hk) (hno k hk)
    obtain ⟨q, hq, qν⟩ := Z.side'.ex
    obtain ⟨f, hf, fν, fq⟩ := Z.side'.three q hq qν
    rcases h _ F.mem with h1 | h1 <;> rcases h q hq with h2 | h2 <;> rcases h f hf with h3 | h3 <;> simp_all
  have W := S.rows Z
  have high : X - 7 / 12 ≤ (plc r α c t l').2 := by
    obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
    by_cases hs : ∃ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' ∧ Sent r α c s₀ t q
    · obtain ⟨q, hq, qν, hs⟩ := hs
      obtain ⟨Y, V⟩ := lv q hq hs
      have h1 := V.low qν
      by_cases h : w.1.col ν' = a
      · obtain ⟨h2, h3, -⟩ := S.la ν' (Z.inner F.mem t) h
        rw [h2] at h1; linarith
      · obtain ⟨h2, h3⟩ := S.mu ν' (Z.inner F.mem t) h
        rw [h2, h3] at h1; linarith
    · push Not at hs
      have key : ∀ q ∈ halfOf (plc r α c s₀) b', w.1.col q = a → q = ν' := fun q hq h => by_contra fun h' => by
        obtain ⟨-, h1, -, h2⟩ := S.la q (Z.inner hq t) h
        rw [rs q hq (hs q hq h')] at h2; linarith
      have hν := key g hg hc
      have mν : m ≠ ν' := fun h => mc (by rw [h, ← hν]; exact hc)
      have := high_lone F Z.late W (by rw [← hν]; exact hc) hm mc fun w h1 h2 =>
        (unsent D Z.side' Z.still (fun v _ _ q hq => Z.inner hq v) hm (hs m hm mν) (rs m hm (hs m hm mν)) h1 h2).trans (S.mu m (Z.inner hm t) mc).2
      linarith
  exact ⟨high, no_dive F Z.card Z.late W hm mc hg hc (by simp only [home.1, offs_base D.b0', neg_zero]) (by simp only [home.2, offs_base D.b0', neg_zero]) high⟩

/-- The targets of the followers are not under `X - 5`. -/
theorem One.deep (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) : X - 5 ≤ (tgt r α c t g).2 := by
  have F := Z.side'.flow
  obtain ⟨-, h1, -, h2⟩ := S.la g (Z.inner hg t) hc
  obtain ⟨x, x1, x2, ⟨Y, m, c1, c2, -, -, -, -, le, land⟩, -⟩ := F.last hg Z.late le_rfl (h2.trans_le h1)
  have m3 : (m : ℝ) ≤ 2 := by rw [Z.card] at c2; exact_mod_cast c2
  have h3 := F.anti hg x1 x2.le le_rfl
  linarith

/-! ## 3. One look -/

/-- **The team**: both leaders have the colour `a` of rank `1`, all other colours have rank `2`, two followers have another colour and one has the colour `a`. -/
structure Men (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (l l' u v k : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 1
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2
  cl : w.1.col l = a
  cl' : w.1.col l' = a
  uv : u ≠ v
  hu : Inner w.1.n (plc r α c 0 u).1 ∧ w.1.col u ≠ a
  hv : Inner w.1.n (plc r α c 0 v).1 ∧ w.1.col v ≠ a
  hk : Inner w.1.n (plc r α c 0 k).1 ∧ w.1.col k = a

theorem Men.symm (M : Men r α c a l l' u v k) : Men r α c a l' l u v k := ⟨M.ra, M.rm, M.cl', M.cl, M.uv, M.hu, M.hv, M.hk⟩

theorem Men.am (M : Men r α c a l l' u v k) : a ∈ palette w.1.col := M.hk.2 ▸ mem_palette _ _

theorem Men.gap1 (M : Men r α c a l l' u v k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i = a) : gap w.1.col x X i = (x i).2 + 3 / 2 - X := by
  rw [SevenLastFalls.gap_eq, h, M.ra]; push_cast; ring

theorem Men.gap2 (M : Men r α c a l l' u v k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) h]; push_cast; ring

/-- The leaders have the colour `a`. -/
theorem Men.ld (M : Men r α c a l l' u v k) (D : Duo r α c e b b' l l') (h : Leads (plc r α c t) β q) : w.1.col q = a := by
  rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [M.cl, M.cl']

/-- **A good view of a leader is a final view of `X`**, and no follower of the colour `a` is more than `1/4` under its row: all leaders are at home, one of them (`q`) not between `X - 5/2` and `X - 3/2`. -/
theorem Men.good (M : Men r α c a l l' u v k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2) (la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (plc r α c t i).2 ≤ X - 5 / 4)
    (hp : Leads (plc r α c t) β p) {γ : ℝ} (hq : Leads (plc r α c t) γ q) (far : X - 3 / 2 ≤ (plc r α c t q).2 ∨ (plc r α c t q).2 < X - 5 / 2) (hS : Snd w.1.col (plc r α c t) p) :
    (∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → X - 7 / 4 ≤ (plc r α c t i).2 := by
  have hu := D.inner t M.hu.1
  have hv := D.inner t M.hv.1
  suffices h : ∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X by
    refine ⟨h, fun i hi hc => ?_⟩
    obtain ⟨d, -, hI⟩ := h
    have h1 := final_near hI hi (ne_of tm hi.foll hp)
    rw [lev_gap, M.gap1 hc] at h1
    linarith [(abs_le.1 h1).1]
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · have key : ∀ i, Foll w.1.n (plc r α c t i).1 → (plc r α c t i).2 = Y ∨ gap w.1.col (plc r α c t) Y i = 0 := fun i hi =>
      SevenLastMono.service_good tm hp hI hi fun β q hq _ => home β q hq
    have at_ : ∀ {γ q}, Leads (plc r α c t) γ q → plc r α c t q = (γ, Y) := fun hq => SevenLastMono.service_home tm hp hI hq (home _ _ hq)
    have hY : Y = X := by
      have h1 := key u hu.foll
      rw [M.gap2 M.hu.2, mu u hu M.hu.2] at h1
      rw [at_ hq] at far
      have far : X - 3 / 2 ≤ Y ∨ Y < X - 5 / 2 := far
      rcases h1 with h1 | h1 <;> rcases far with h2 | h2 <;> linarith
    subst hY
    have g0 : ∀ i, Foll w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) Y i = 0 := fun i hi => (key i hi).resolve_left fun h => by
      have hi := inner_of tm hi
      by_cases hc : w.1.col i = a
      · linarith [la i hi hc]
      · linarith [mu i hi hc]
    refine ⟨d, hd, fun s hs hf => ?_, fun β' hβ' s hs hw => .inr (.inl ?_)⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      have hf : Foll w.1.n (plc r α c t j).1 := hf
      have e0 : off (palette w.1.col) Y (plc r α c t j, if j = p then d else w.1.col j) = 0 := by
        rw [ite_eq_right (ne_of tm hf hp), ← g0 j hf]; unfold off gap rowOf row; ring
      rw [e0]
      exact ⟨by norm_num, fun h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      exact at_ ⟨hβ', hw⟩
  · -- one of `u`, `v` is on its row
    have off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) Y i ≠ 0 → ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β| :=
      fun i hi hc h0 k hk hkc => by
        obtain ⟨β', q', hq', h1, h2, -⟩ := final_off hI hi (ne_of tm hi.foll hp) (SevenHaltSix.lev_ne h0)
        have e1 : q' = p := by
          by_contra h
          rw [ite_eq_right h, M.ld D hq'] at h1; exact hc h1.symm
        subst e1
        have e2 : β' = β := by
          rw [← home _ _ hq', home _ _ hp]
        subst e2
        exact h2 k (ne_of tm hk.foll hp) hk hkc
    have cuv : w.1.col u = w.1.col v := rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) M.hu.2).trans (M.rm _ (mem_palette _ _) M.hv.2).symm)
    have h0 : gap w.1.col (plc r α c t) Y u = 0 := by
      by_contra h
      have h' : gap w.1.col (plc r α c t) Y v ≠ 0 := by
        rw [M.gap2 M.hv.2, mu v hv M.hv.2]
        rwa [M.gap2 M.hu.2, mu u hu M.hu.2] at h
      exact M.uv (SevenHaltSix.only_one tm D.even hp.1 hu.foll hv.foll (off u hu M.hu.2 h v hv cuv.symm) (off v hv M.hv.2 h' u hu cuv))
    have hY : Y = X := by
      rw [M.gap2 M.hu.2, mu u hu M.hu.2] at h0; linarith
    exact ⟨d, hd, hY ▸ hI⟩

/-- **A look of a leader in a final view of `X`**, both leaders at home: it stays on its base column, does not go up, and does not come under `X - 3/2` from above. -/
theorem Men.look (M : Men r α c a l l' u v k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2) (hW : ¬ ∃ H, WaitX (plc r α c t) H)
    (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) p ρ z) :
    z.1 = β ∧ z.2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ z.2) := by
  have hu := D.inner t M.hu.1
  have hk := D.inner t M.hk.1
  have g2 : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ a → gap w.1.col (plc r α c t) X f = 0 := fun f hf hc => by rw [M.gap2 hc, mu f (inner_of tm hf) hc]; ring
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := ⟨u, hu.foll, g2 u hu.foll M.hu.2⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even hp home hT hW hd hI hex
  refine ⟨z1, z2 fun β q hq => ⟨k, hk.foll, M.hk.2.trans (M.ld D hq).symm⟩, fun hi => ?_⟩
  have hin : ∀ b l, Leads (plc r α c t) b l → ¬ Outside b (plc r α c t l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero D.n5 D.even hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  obtain ⟨zt, β', b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm D.even hp hT hH hW hin hd hI hex
  suffices h : X - 3 / 2 ≤ zt.2 by
    rw [SevenOver.part_snd]; exact mix_up b0 b1 hi h
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · show X - 3 / 2 ≤ X; linarith
  · by_cases hc : w.1.col f = a
    · rw [h]; unfold rowOf; rw [hc, M.ra]; unfold row; norm_num
    · have h0 := g2 f hf hc
      rcases hF with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h0] at h1 <;> norm_num at h1
  · exact hi
  · rw [h]; linarith

/-- **A look of a follower that rests**, both leaders at home: one of the other colour stays, and one of the colour `a` under `X - 7/4` does not get higher than that, nor under `X - 5`. -/
theorem Men.foll (M : Men r α c a l l' u v k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2) (hi : Inner w.1.n (plc r α c t i).1) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) :
    (w.1.col i ≠ a → z.2 = X - 5 / 2) ∧ (w.1.col i = a → X - 5 ≤ (plc r α c t i).2 → (plc r α c t i).2 < X - 7 / 4 → X - 5 ≤ z.2 ∧ z.2 < X - 7 / 4) := by
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, β, s, b0, b1, hz, -, hs⟩
  · exact ⟨fun h => mu i hi h, fun _ h1 h2 => ⟨h1, h2⟩⟩
  have hY : Y = X := by
    obtain ⟨g, hg, gi, gc⟩ : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ g ≠ i ∧ w.1.col g ≠ a := by
      by_cases h : u = i
      · exact ⟨_, D.inner t M.hv.1, fun h' => M.uv (h.trans h'.symm), M.hv.2⟩
      · exact ⟨u, D.inner t M.hu.1, h, M.hu.2⟩
    obtain ⟨-, h⟩ := V.others g gi hg.foll
    have h0 : gap w.1.col (plc r α c t) Y g = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hpc, -⟩ := h h0
      rw [M.ld D hp] at hpc; exact gc hpc.symm
    rw [M.gap2 gc, mu g hg gc] at h0; linarith
  subst hY
  have own := abs_le.1 V.own.1
  have r2 : d ≠ a → row Y (rk (palette w.1.col) d) = Y - 5 / 2 := fun h => by rw [M.rm d V.mem h]; unfold row; norm_num
  have r1 : d = a → row Y (rk (palette w.1.col) d) = Y - 3 / 2 := fun h => by rw [h, M.ra]; unfold row; norm_num
  have s0 : d ≠ a → s = 0 := fun h => by
    by_contra h0
    obtain ⟨β, p, hp, hpc, -⟩ := hs h0
    exact h (hpc.symm.trans (M.ld D hp))
  constructor
  · intro hc
    have h1 := mu i hi hc
    by_cases h : d = a
    · rw [r1 h, h1] at own; linarith [own.1]
    · rw [hz, r2 h, s0 h, h1]; ring
  · intro hc h1 h2
    by_cases h : d = a
    · rw [r1 h] at own; linarith [own.1]
    · rw [r2 h] at own hz
      rw [s0 h] at hz
      rw [hz]
      exact ⟨mix_up b0 b1 h1 (by linarith), mix_dn' b0 b1 h2 (by linarith)⟩

/-! ## 4. The state after the last step -/

/-- **What is known of the leader `p` with base `β`**: it is at home or outside, place and target; it is on the way outwards, or its target is `2/5` or more outside; it goes down, and it is not above `X`. -/
structure Lead (r : SepERun (axesAt δ) program w.1 w.junk) (α c X β : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 ≤ offs β (plc r α c t p).1
  aim : min (2 / 5) (offs β (plc r α c t p).1) ≤ offs β (tgt r α c t p).1
  down : (tgt r α c t p).2 ≤ (plc r α c t p).2
  top : (plc r α c t p).2 ≤ X

/-- **The leader `l'` is not on a home line to `X - 5/2`, and does not get there**: it is high, or it is lower than `X - 5/2`, or it is more than `2/5` outside, or both leaders are at least `2/5` outside. -/
def Away (r : SepERun (axesAt δ) program w.1 w.junk) (α c X b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (X - 3 / 2 ≤ (plc r α c t l').2 ∧ X - 3 / 2 ≤ (tgt r α c t l').2) ∨ (plc r α c t l').2 < X - 5 / 2 ∨ (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b' (plc r α c t l').1)

/-- **The state from the last step on**, places and targets, for the level `X`: the followers of the other colour rest on `X - 5/2` (`mu`); those of the colour `a` have targets under `X - 7/4` (`la`); the leaders (`lead`, `lead'`), and
`l'` is `Away`. -/
structure Fade (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2 ∧ (tgt r α c t i).2 = X - 5 / 2
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (X - 5 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < X - 7 / 4) ∧ X - 5 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 5 / 4
  lead : Lead r α c X b l t
  lead' : Lead r α c X b' l' t
  away : Away r α c X b b' l l' t

/-- What a good view of any leader gives (`Men.good`), at `t`. -/
def Bright (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (t : ℕ) : Prop :=
  ∀ β p, Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p → Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
    (∃ d ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → X - 7 / 4 ≤ (plc r α c t i).2

namespace Fade

/-- **There is no home line.** -/
theorem no_home (S : Fade r α c X a b b' l l' t) (O : Opn r α c e b b' l l' T) (M : Men r α c a l l' u v k) (ht : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := O.duo
  rintro ⟨H, h1, h2, -⟩
  have h3 := h1 u (D.inner t M.hu.1)
  rw [(S.mu u (D.inner t M.hu.1) M.hu.2).1] at h3
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2 _ _ (D.lead t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2 _ _ (D.lead' t)
  rcases S.away with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, h'⟩
  · linarith
  · linarith
  · linarith
  · have e1 := le_antisymm a2 h
    have e2 := le_antisymm c2 h'
    rw [e1] at a3; rw [e2] at c3
    refine O.no_wait ht ⟨H + 1 / 10, fun β q hq => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e1, by rw [a3]; ring⟩
    · exact ⟨e2, by rw [c3]; ring⟩

theorem bright (S : Fade r α c X a b b' l l' t) (O : Opn r α c e b b' l l' T) (M : Men r α c a l l' u v k) : Bright r α c X a e t := by
  have D := O.duo
  intro β p hp hS
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have h0 : offs b' (plc r α c t l').1 = 0 := by rw [home _ _ (D.lead' t)]; exact offs_base D.b0'
  have far : X - 3 / 2 ≤ (plc r α c t l').2 ∨ (plc r α c t l').2 < X - 5 / 2 := by
    rcases S.away with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
    · rw [h0] at h; norm_num at h
    · rw [h0] at h; norm_num at h
  exact ⟨tm, home, M.good D tm home (fun i hi hc => (S.mu i hi hc).1) (fun i hi hc => (S.la i hi hc).2.2) hp (D.lead' t) far hS⟩

end Fade

/-- **One event of a leader**, if no home line is there. -/
theorem Lead.next (L : Lead r α c X b' l' t) (O : Opn r α c e b b' l l' T) (M : Men r α c a l l' u v k) (ht : t ≤ T) (mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (plc r α c t i).2 = X - 5 / 2)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (B : Bright r α c X a e t) : Lead r α c X b' l' (t + 1) := by
  have D := O.duo
  have out' : 0 ≤ offs b' (tgt r α c t l').1 := (le_min (by norm_num) L.out).trans L.aim
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
    have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    refine ⟨by rw [e3]; exact mix_up b0 b1 L.out out', ?_, by rw [e2, e4]; exact mix_up b0 b1 L.down le_rfl, by rw [e4]; exact mix_dn b0 b1 L.top (L.down.trans L.top)⟩
    rw [e2, e3]
    rcases min_le_iff.1 L.aim with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
  · have key : min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨tm, home, ⟨d, hd, hI⟩, -⟩ := B _ _ (D.lead' t) hS
        obtain ⟨z1, z2, -⟩ := M.look D tm home mu (O.no_wait ht) (D.lead' t) hd hI hT
        refine ⟨?_, z2⟩
        rw [z1, home _ _ (D.lead' t)]; exact min_le_right _ _
      · exact D.bad_mono hl ⟨hH, hS⟩
    exact ⟨by rw [e1]; exact L.out, by rw [e1]; exact key.1, by rw [e1]; exact key.2, by rw [e1]; exact L.top⟩

/-- A leader that is `2/5` or more outside stays so. -/
theorem Lead.wide (L : Lead r α c X b' l' t) (D : Duo r α c e b b' l l') (h : 2 / 5 ≤ offs b' (plc r α c t l').1) : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 := by
  have h2 := L.aim
  rw [min_eq_left h] at h2
  rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']; exact mix_up b0 b1 h h2
  · rw [e1]; exact h

namespace Fade

theorem next (S : Fade r α c X a b b' l l' t) (O : Opn r α c e b b' l l' T) (M : Men r α c a l l' u v k) (ht : t ≤ T) : Fade r α c X a b b' l l' (t + 1) := by
  have D := O.duo
  have hH := S.no_home O M ht
  have B := S.bright O M
  have mu := fun i hi hc => (S.mu i hi hc).1
  have L := S.lead
  have L' := S.lead'
  have hW := O.no_wait ht
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  -- one event of a follower
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c t i).2 = (plc r α c t i).2 ∧ ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
        ((w.1.col i ≠ a → (tgt r α c (t + 1) i).2 = X - 5 / 2) ∧ (w.1.col i = a → X - 5 ≤ (plc r α c t i).2 → (plc r α c t i).2 < X - 7 / 4 → X - 5 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 < X - 7 / 4)))) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], by rw [e0], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := ho
      left; rw [SevenLastMono.out_stay O ht hi hT hp h]
    · push Not at ho
      exact .inr (M.foll D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) mu hi hT)
  refine ⟨fun i hi hc => ?_, fun i hi hc => ?_, L.next O.symm M.symm ht mu hH B, L'.next O M ht mu hH B, ?_⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.mu i hi hc
    rcases ev i hi with ⟨β, -, -, e1, e2⟩ | ⟨e1, -, h | ⟨h, -⟩⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [h, e1]; exact ⟨h1, h1⟩
    · rw [e1]; exact ⟨h1, h hc⟩
  · have hi := D.inner t hi
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := S.la i hi hc
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e0, h | ⟨-, h⟩⟩
    · rw [e1, e2]; exact ⟨⟨h1, h2⟩, mix_up b0 b1 h3 h1, mix_dn b0 b1 h4 (by linarith)⟩
    · rw [h, e1, ← e0]; exact ⟨⟨h1, h2⟩, h1, by linarith⟩
    · rw [e1]; exact ⟨h hc h3 (by rw [← e0]; exact h2), h3, h4⟩
  -- `l'` is still away
  have hu := D.inner t M.hu.1
  have yu := mu u hu M.hu.2
  rcases S.away with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | ⟨z1, z2⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · left; rw [e1, e2, SevenOver.part_snd]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨tm, home, ⟨d, hd, hI⟩, -⟩ := B _ _ (D.lead' t) hS
      left; rw [e1]; exact ⟨z1, (M.look D tm home mu hW (D.lead' t) hd hI hT).2.2 z1⟩
    rcases SevenLastDown.high_look (R := X) D.n5 (D.lead' t) D.b0' hT hW hH hS hu yu.le z1 with h | h | ⟨h, β, j, hne, hj, h', -⟩
    · left; rw [e1]; exact ⟨z1, h⟩
    · right; right; left; rw [e1]; exact h
    · right; right; right
      rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨L.wide D.symm h'.ge, L'.wide D h.ge⟩
      · exact absurd rfl hne
  · right; left
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]; exact mix_dn' b0 b1 z1 (L'.down.trans_lt z1)
    · rw [e1]; exact z1
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · right; right; left; rw [e1, e2, SevenOver.part_fst, SevenReturns.offs_mix D.b0']; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
    · rcases SevenLastDown.far_look D.n5 (D.lead' t) D.b0' hT hW hH hu z1 with h | h
      · right; right; left; rw [e1]; exact ⟨z1, h⟩
      · right; left; rw [e1]; linarith
  · right; right; right; exact ⟨L.wide D.symm z1, L'.wide D z2⟩

/-- **From this state the start is over in time**: in one epoch the follower `k` of the colour `a` gets to its target, and from then on no leader has a good view. -/
theorem ends (S : Fade r α c X a b b' l l' s) (O : Opn r α c e b b' l l' T) (M : Men r α c a l l' u v k) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨x, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ x := h1
  have xT := epochs_le E₂
  obtain ⟨y, y1, y2, -, y3, -⟩ := SevenLooseCut.next_look D E k
  have all : ∀ τ, s ≤ τ → τ ≤ T → Fade r α c X a b b' l l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have hk := fun τ => D.inner τ M.hk.1
  have dn : ∀ τ, y ≤ τ → τ ≤ T → (plc r α c τ k).2 < X - 7 / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [y3]; exact (S.la k (hk s) M.hk.2).1.2
    | succ τ hτ ih =>
        intro h
        rcases D.one τ k with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd]; exact mix_dn' b0 b1 (ih (by omega)) ((all τ (by omega) (by omega)).la k (hk τ) M.hk.2).1.2
        · rw [e1]; exact ih (by omega)
  have L := (all x (by omega) xT).lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 5) (y := X - 5 / 2) (k := u) (s := x) D O.frame hH hN hJ M.hu.1
    ⟨fun τ h1 h2 => (all τ (by omega) h2).no_home O M h2, fun τ h1 h2 hS => absurd (((all τ (by omega) h2).bright O M _ _ (D.lead' τ) hS).2.2.2 k (hk τ) M.hk.2) (not_le.2 (dn τ (by omega) h2)),
      fun τ h1 h2 i hi => by
        by_cases hc : w.1.col i = a
        · exact ((all τ (by omega) h2).la i hi hc).2.1
        · rw [((all τ (by omega) h2).mu i hi hc).1]; linarith,
      fun τ h1 h2 => (all τ (by omega) h2).mu u (D.inner τ M.hu.1) M.hu.2⟩ (by rw [hκ]; constructor <;> linarith [L.top, L.down]) E₂
  exact O.opn τ h2 h3

end Fade

/-! ## 5. Case (3) with rank `1` ends the start in time -/

/-- `Few` of a final view of the level `X` gives `One`, if `a` has rank `1`. -/
theorem one_of_few (card : (palette w.1.col).card = 2) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t)
    (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (am : a ∈ palette w.1.col) (ra : rk (palette w.1.col) a = 1) (h : Few r α c X a t) :
    One r α c X a t := by
  have eg : ∀ i, rowOf w.1.col X i = X - below w.1.col i := fun i => by unfold rowOf row below; ring
  have b2 : ∀ i, w.1.col i ≠ a → below w.1.col i = 5 / 2 := fun i hc => by
    have h1 := rk_pos (mem_palette w.1.col i)
    have h2 := rk_le (palette w.1.col) (w.1.col i)
    have h3 : rk (palette w.1.col) (w.1.col i) ≠ 1 := fun h => hc (rk_eq_of_mem (mem_palette _ _) am (h.trans ra.symm))
    have h4 : rk (palette w.1.col) (w.1.col i) = 2 := by omega
    unfold below; rw [h4]; norm_num
  have b1 : ∀ i, w.1.col i = a → below w.1.col i = 3 / 2 := fun i hc => by unfold below; rw [hc, ra]; norm_num
  refine ⟨fun i hi hc => ?_, fun i hi hc => ?_, fun γ i k hγ hi hk own ci ck h1 => ?_⟩
  · have h1 := h.on i hi hc
    unfold gap at h1
    rw [eg, b2 i hc] at h1
    exact ⟨b2 i hc, by linarith⟩
  · have h1 := final_near hI hi (ne_of tm hi.foll hp)
    rw [lev_gap] at h1
    have h1 : |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := (mem_off.1 (h.off i hi hc)).2
    have h5 := sink i hi
    rw [eg, b1 i hc] at h2 h3 h4
    refine ⟨b1 i hc, by linarith, by linarith, ?_⟩
    rcases lt_abs.1 h4 with h | h <;> linarith
  · have g1 : gap w.1.col (plc r α c t) X i < 0 := by unfold gap; rw [eg, b1 i ci]; linarith
    obtain ⟨β', q, hq, -, h2, h3⟩ := final_off hI hi (ne_of tm hi.foll hp) (SevenHaltSix.lev_ne g1.ne)
    rw [← sub_neg, ← sub_pos (b := X), lev_gap] at h3
    rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [own_unique hγ hq.1 (tm.onCol hi.foll) own h3]
      exact h2 k (ne_of tm hk.foll hp) hk (ck.trans ci.symm)
    · linarith

/-- **Case (3) with rank `1`: the start is over in time**, if the half of `l'` has a follower of the colour `a`. -/
theorem One.ends_of (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : One r α c X a t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : w.1.col l = a ∧ w.1.col l' = a) (ra : rk (palette w.1.col) a = 1)
    (few : ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : False := by
  have D := Z.opn.duo
  have tm := Z.team Z.late le_rfl
  have am : a ∈ palette w.1.col := hc ▸ mem_palette _ _
  have h1 := home _ _ (D.lead t)
  have h2 := home _ _ (D.lead' t)
  obtain ⟨high, rest⟩ := S.high Z h2 few hg hc
  have inn : ∀ i, w.1.col i ≠ a → Inner w.1.n (plc r α c t i).1 := fun i h β hβ hw => by
    rcases D.third ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [h hld.1, h hld.2]
  -- two followers of the other colour
  obtain ⟨u, v, uv, hu, hv⟩ : ∃ u v, u ≠ v ∧ w.1.col u ≠ a ∧ w.1.col v ≠ a := by
    obtain ⟨u, hu⟩ : ∃ u, w.1.col u ≠ a := by
      obtain ⟨i, j, h⟩ := D.two
      by_cases hi : w.1.col i = a
      · exact ⟨j, fun hj => h (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨v, h3, h4⟩ := w.2.2.2 u
    exact ⟨u, v, Ne.symm h3, hu, by rw [h4]; exact hu⟩
  have rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2 := fun d hd h => by
    have h3 := rk_pos hd
    have h4 := rk_le (palette w.1.col) d
    have h5 : rk (palette w.1.col) d ≠ 1 := fun h' => h (rk_eq_of_mem hd am (h'.trans ra.symm))
    have := Z.card
    omega
  have M : Men r α c a l l' u v g := ⟨ra, rm, hld.1, hld.2, uv, ⟨D.inner 0 (inn u hu), hu⟩, ⟨D.inner 0 (inn v hv), hv⟩, D.inner 0 (Z.inner hg t), hc⟩
  -- the heights of the leaders
  have top : ∀ β q, Leads (plc r α c t) β q → (plc r α c t q).2 ≤ X := fun β q hq => by
    have rows : ∀ d ∈ palette w.1.col, row X (rk (palette w.1.col) d) ≤ X := fun d _ => by
      have : (0 : ℝ) ≤ rk (palette w.1.col) d := Nat.cast_nonneg _
      unfold row; linarith
    obtain ⟨d', hd', h | h | ⟨-, h, -⟩⟩ := lead_spot tm hp hd hI (fun d hd => by
      by_cases h : d = a
      · exact ⟨g, (Z.inner hg t).foll, hc.trans h.symm⟩
      · exact ⟨u, (inn u hu).foll, rk_eq_of_mem (mem_palette _ _) hd ((rm _ (mem_palette _ _) hu).trans (rm d hd h).symm)⟩) hq (home _ _ hq).1
    · rw [h]; exact rows _ hd'
    · exact h.le
    · exact h
  have low : ∀ {β q}, (plc r α c t q).1 = β → (tgt r α c t q).1 = β → β ≠ 0 → (tgt r α c t q).2 ≤ (plc r α c t q).2 → (plc r α c t q).2 ≤ X → Lead r α c X β q t := fun {β q} h1 h2 h0 h3 h4 =>
    ⟨by rw [h1, offs_base h0], by rw [h1, h2, offs_base h0]; exact min_le_right _ _, h3, h4⟩
  have dn : (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases home_down Z.side.flow Z.late (by simp only [h1.1, offs_base D.b0, neg_zero]) (by simp only [h1.2, offs_base D.b0, neg_zero]) with h | h
    exacts [h.le, h.1]
  refine Fade.ends (X := X) ⟨fun i hi hic => ?_, fun i hi hic => ?_, low h1.1 h1.2 D.b0 dn (top _ _ (D.lead t)), low h2.1 h2.2 D.b0' rest.le (top _ _ (D.lead' t)), .inl ⟨by linarith, by rw [rest]; linarith⟩⟩
    Z.opn M Z.card hH hN hJ hE
  · have h3 := (S.mu i hi hic).2
    have h4 : tgt r α c t i = plc r α c t i := (Z.split hi).elim (fun h => S.quiet Z.symm h1.1 h hic) fun h => S.quiet Z h2.1 h hic
    rw [h4]; exact ⟨h3, h3⟩
  · obtain ⟨-, h3, h4, h5⟩ := S.la i hi hic
    exact ⟨⟨(Z.split hi).elim (fun h => S.deep Z.symm h hic) fun h => S.deep Z h hic, h5⟩, by linarith, h4⟩

/-! ## 6. The smaller residual -/

/-- **What is left of `LeadFew`**: the leaders have different colours. -/
def LeadHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  LeadFew r α c b b' l l' t ∧ w.1.col l ≠ w.1.col l'

/-- It is part of `LeadOne`. -/
theorem LeadHues.one (h : LeadHues r α c b b' l l' t) : LeadOne r α c b b' l l' t := ⟨h.1, fun h' => absurd h' h.2⟩

/-- **`LeadOne` with two colours**: the start is over in time, or `LeadHues` holds. -/
theorem over_or_leadHues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadOne r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : (∃ x ≤ T, Over r α c x) ∨ LeadHues r α c b b' l l' t := by
  by_cases hno : ∃ x ≤ T, Over r α c x
  · exact .inl hno
  refine .inr ⟨L.1, fun hc => ?_⟩
  have ra := L.2 hc
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun x h1 h2 => hno ⟨x, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E₁ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold twoEpochs darkEpochs; omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN E₁ st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN E₁ st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  obtain ⟨-, X, ⟨β, p, d, hp, hd, hI⟩, -, -, -, -, -, few⟩ := L.1
  have few := few hc
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  have W := one_of_few card (Z.team st le_rfl) S.loose.sink hp hI (mem_palette _ _) ra few
  have two := few.one (by rw [ra]; norm_num)
  rcases Z.split (D.inner t hg) with h | h
  · exact W.ends_of Z.symm hH.symm hN hJ home ⟨hc.symm, rfl⟩ ra (two b (D.lead t).1) hp hd hI h hgc hE
  · exact W.ends_of Z hH hN hJ home ⟨rfl, hc.symm⟩ ra (two b' (D.lead' t).1) hp hd hI h hgc hE

/-- **What is left with two colours**: `SevenLastLeadFew.BareOne` with `LeadHues` in the place of `LeadOne`. -/
def BareHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadHues r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareHues` is part of `BareOne`. -/
theorem BareHues.one (h : BareHues r α c b b' l l' s T) : BareOne r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.one, pres⟩⟩]

/-- The epochs of the reductions. -/
def huesEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := oneEpochs n κ d H J N S + twoEpochs J N

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareHues` at the first last step. -/
theorem over_or_bareHues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ x ≤ T, Over r α c x) ∨ BareHues r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadFew.over_or_bareOne (T := T') D n8 hF hH hN hJ card K
  unfold huesEpochs at hE
  generalize oneEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨x, hx, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨x, hx.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (over_or_leadHues D n8 hF hH hN hJ card S home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareHues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ x ≤ T, Over r α c x) ∨ BareHues r α c b b' l l' 0 T := by
  have left := over_or_bareHues D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end run

end SevenLastLeadOne
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
