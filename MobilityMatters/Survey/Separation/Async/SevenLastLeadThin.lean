module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLess

@[expose] public section


/-!
# Even teams, `n ≥ 8`, two colours: case (4) of a last step of a leader with both leaders home does not occur

Hub task 7870, after 7850 (`SevenLastLeadLess.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: case (4) of `LeadThin` does not occur in a run that is still open, case (3) is
smaller but open, case (1) is not treated, and `WithinBad` is not treated.**

`SevenLastLeadLess.LeadThin` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, a leader `p` makes the last step from a final view of the level `X`, and a target of
a follower is forbidden.  Its cases (`LeadThin.cases`): (1) leaders of different colours; (3) leaders of one colour, all followers of the other colour on their rows, and the followers outside `offRows` have the other colour;
(4) leaders of one colour of rank `1`, all followers of the other colour on their rows with old targets, one of them outside `offRows`.

## Results

1. **Case (4) does not occur** (`Low4.false`, `low4_of`), two colours, every even `n ≥ 8`, every run whose start is not over within `N + 3` epochs after `t`: so in case (4) the start is over in time.
2. **Case (3) has few followers of the leaders' colour `a`** (`Few`).  If `a` has rank `1`, each half has at most two (`Dips.few`).  If `a` has rank `2`, such a follower is the closest one of its half to the base, and all others of this
   half have the other colour and rest (`Dips.alone`).  Whether case (3) occurs is not known.
3. **The smaller residual** `LeadFew`: `LeadThin` with `Few` if the leaders have one colour.  `LeadFew.cases`: the cases (1) and (3).  Reductions `over_or_leadFew`, `over_or_bareFew`, `start_or_bareFew`.

## Why case (4) does not occur

`L` is the level; the leaders' colour `a` has rank `1` (row `L - 3/2`), the other colour has rank `2` (row `L - 5/2`), and its followers are on their row with targets under it.
* **One in each half** (`Low4.one`).  Of two such followers in one half the farther one was called at a level `Z` at which the nearer one was on its row, so `Z ≥ L`; its target is then not under `L - 5/2`.  Both leaders have the
  colour `a`, so there are at least two such followers: one in each half.
* **It is not the nearest one of its half** (`Low4.trio`, first part).  Else nobody else of its half was called; all others rest at `L - 3/2`, because only the closest one may be under the row and only the farthest one above it; and the
  leader, home again after the call, is strictly between `L - 7/4` and `L - 3/2` (`alone_low`).  The final view has no leader there.
* **So each half has three followers of a fixed kind** (`Trio`): the nearest one `ν` and a farther one `j`, both of the colour `a`, and between them the follower `m` of the other colour; `m` and `j` were called, `m` at a level under `L`,
  `j` at `L` or higher.
* **The calls of the two halves exclude each other** (`Trio.cross`).  A call of `m` in one half sees the other half, `m'` and `j'` too.  If it is after the call of `j'`, then `m'` is on its row for that higher level, neither at the level
  of `m` nor on its row, so the leader of the other half would be exactly on its signal point for `m'`; after the call of `j'` it never comes back to that point (`passed`).  If it is before the call of `j'`, then at that call `ν` is on a
  row under the lower level, and the leader beside `ν` would have to be on the signal point of `ν`; it is not there after a call of `m` (`SevenLastManyLeader.shut`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Two colours* is
`card : (palette w.1.col).card = 2`.  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)`, `κ` the number of colours; *Bounds+* are
these and `hJ : H + 8κ + 10 ≤ J(δ/α)`.  *Stop* is `S : Stop` (`t` is the first last step after a rest at `s₀`).  *Home* is `home`: both leaders are on their base columns with their targets at `t`.  *Present* is `pres` (the colours of
both leaders occur among the followers).  *Scene* is `Z : Scene`: *Open*, `8 ≤ n`, *Two colours*, `t ≤ T`, `s₀ ≤ t`, `Side` for both halves (`ν`, `ν'` are the nearest followers), no leader outside from `s₀` to `t` (`Indoors`), and all
robots rest at `s₀`.  "Over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `leg_on` | `F : Flow` (numbers of one half from `s₀` to `t`), `s₀ ≤ u ≤ x ≤ t` | PROVED |
| `mix_unit` | three numbers of `[0, 1]` | PROVED |
| **`passed`** | `Flow`; `q ≠ ν` nearer than `j`; at `u ≥ s₀` the leader is on a signal point of `j` for the level `Z` (`e1`, `e2`) and all nearer followers are on their rows under `Z` (`near`); `X < Z`; `u ≤ x ≤ t`; `j` is at `X` or higher at `x` | PROVED |
| `Scene.symm`, `.team`, `.inner`, `.mem`, `.own`, `.far_eq`, `.split` | *Scene* (and a follower, a time) | PROVED |
| `Scene.call_cross` | *Scene*, `s₀ ≤ x < t`, a call at `x` of a follower of the half of `l'` | PROVED |
| **`Trio.cross`** | *Scene*, a `Trio` in each half | PROVED: impossible |
| `alone_low` | *Scene*; `lo` (no follower under `L - 5/2`); `data` (all but `ν'` in the half of `l'` were not called and rest at `L - 3/2`, rank `1`); `rν`, `zν`, `yν` (`ν'` has rank `2`, is on its row, target under it); `h0` (`l'` on its base column) | PROVED |
| `Low4.one` | *Scene*, `Low4`, two followers of the other colour in one half | PROVED: they are equal |
| `Low4.trio` | *Scene*, `Low4`, a follower of the other colour in the half | PROVED |
| **`Low4.false`** | *Scene*, `Low4` | PROVED: impossible |
| **`low4_of`** | *Scene*; `sink` (no target of a follower above its place); `home` (the leaders are on their base columns); `hp`, `ha'`, `hI` (a leader has a final view of the level `X`); `hld` (both leaders have the colour `a`); `hg`, `hga` (a follower of the colour `a`); `rank` (`a` has not rank `2`); `W : Wait` | PROVED, one state |
| **`Dips.few`** | *Scene*, `Dips`, `ra` (`a` has rank `1`) | PROVED |
| **`Dips.alone`** | *Scene*, `Dips`, `ra` (`a` has rank `2`), `hi`, `ho`, `hc` (a follower of the colour `a` in the half) | PROVED |
| `LeadFew.thin`, `BareFew.thin` | the smaller residual | PROVED: it is part of the old one |
| **`LeadFew.cases`** | `LeadFew` | PROVED, one state |
| **`over_or_leadFew`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, *Home*, `L : LeadThin`, *Present*, `N + 3` epochs from `t` to `T` | PROVED, over time; `LeadFew` is OPEN |
| **`over_or_bareFew`**, **`start_or_bareFew`** | *Duo*, `8 ≤ n`, *Bounds+*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `fewEpochs` epochs | PROVED, over time; `BareFew` is OPEN |
| `Scene`, `Trio`, `Low4`, `Dips`, `Few`, `LeadFew`, `BareFew`, `fewEpochs` | | DEFINED |

All of this is proof.  `Scene.call_cross` follows `SevenLastHueLast.call_sees`, and `alone_low` follows `SevenLastTrueLeft.alone_home`, with a weaker bound for the target.

**A computation, not a proof.**  Before the proof, z3 looked at linear facts of one time that a run has at `t`; each script took less than one CPU-second.  In case (4) it found numbers with 3 and with 4 followers in each half, one
pattern of colours for each, and none with 5: so facts of one time do not exclude case (4), and the proof uses the order of the calls.  In case (3) it found numbers for both ranks with 3, 4 and 5 followers in a half, for rank `2` only
if `p` takes its own colour.  These numbers are not runs, and nothing is claimed from them.

**Not covered here.**

* **`LeadFew`**, two colours: case (1), leaders of different colours; and case (3) with `Few`, for the rank `1` (at most two followers of the leaders' colour in each half) and for the rank `2` (such a follower is the closest one of its
  half, the others of the half rest).  Whether these occur at a first last step after a rest is not known.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* `OutFar` and `InLess` (in `HomeSmall`, part of `BareFew`), as `SevenLastBareJoin.lean` leaves them.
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

namespace SevenLastLeadThin

/-! ## 1. The leader does not come back to a follower that it has passed -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u x : ℕ} {X Z : ℝ}

/-- **The leg of the leader at `x`, seen from `u`**: either its target is the one of `u`, and it is on the way there, or the target is from a *Look* at some `w₀` from `u` on. -/
theorem leg_on (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ u) (h : u ≤ x) : x ≤ t →
    ((P' x = P' u ∧ v' x = v' u) ∧ ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ P x = P u + γ * (P' u - P u) ∧ v x = v u + γ * (v' u - v u)) ∨
      ∃ w₀, u ≤ w₀ ∧ w₀ < x ∧ Move H I A d ρ κ (y w₀) (P w₀) (v w₀) (P' x) (v' x) ∧
        ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ P x = P w₀ + γ * (P' x - P w₀) ∧ v x = v w₀ + γ * (v' x - v w₀) := by
  induction x, h using Nat.le_induction with
  | base => exact fun _ => .inl ⟨⟨rfl, rfl⟩, 0, le_rfl, zero_le_one, by ring, by ring⟩
  | succ x h ih =>
    intro h1
    rcases F.lead x (by omega) h1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, -, mv⟩
    · rcases ih (by omega) with ⟨⟨h2, h3⟩, γ, g0, g1, h4, h5⟩ | ⟨w₀, w1, w2, w3, γ, g0, g1, h4, h5⟩
      · refine .inl ⟨⟨e1.trans h2, e2.trans h3⟩, γ + β * (1 - γ), by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [e3, h2, h4]; ring
        · rw [e4, h3, h5]; ring
      · refine .inr ⟨w₀, w1, by omega, by rw [e1, e2]; exact w3, γ + β * (1 - γ), by nlinarith, by nlinarith, ?_, ?_⟩
        · rw [e1]; linear_combination e3 + (1 - β) * h4
        · rw [e2]; linear_combination e4 + (1 - β) * h5
    · exact .inr ⟨x, h, Nat.lt_succ_self x, mv, 0, le_rfl, zero_le_one, by rw [e1]; ring, by rw [e2]; ring⟩

/-- A mix of two numbers of `[0, 1]`. -/
theorem mix_unit {s s' γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (a0 : 0 ≤ s) (a1 : s ≤ 1) (b0 : 0 ≤ s') (b1 : s' ≤ 1) : 0 ≤ s + γ * (s' - s) ∧ s + γ * (s' - s) ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg g0 b0, mul_nonneg (sub_nonneg.2 g1) a0]
  · nlinarith [mul_nonneg g0 (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]

/-- **After a call of `j` at the level `Z` the leader does not come to the signal point of a nearer follower `q` under a lower level `X`**, while `j` is at `X` or higher (`q` is not the nearest one).  At the call `q` is on its row
under `Z`, and it stays far under the leader; to go inwards beyond the signal points of `j` the leader would need a nearer follower that waits at the level. -/
theorem passed (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hq : q ∈ H) (qν : q ≠ ν) (hκ : κ q < κ j) {k : ℕ} (h0 : s₀ ≤ u) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P u = C j k)
    (e2 : v u = Z - S j k) (near : ∀ i ∈ H, κ i < κ j → y u i = Z - ρ i) (hX : X < Z) (h : u ≤ x) : x ≤ t → X ≤ y x j → ¬ (A q ≤ P x ∧ v x = X - d q) := by
  obtain ⟨o1, o2⟩ := F.sg.own q hq
  have F1 := F.sg.far q hq j hj hκ _ _ (F.sg.rk1 q hq) (F.sg.rkM q hq) k1 k2
  have F2 := F.sg.wide hq hj (F.sg.rk1 q hq) (F.sg.rkM q hq) k1 k2 F1
  rw [← o1] at F2; rw [← o2] at F1
  have κν := F.min q hq qν
  have jν : j ≠ ν := fun h => by rw [h] at hκ; exact lt_asymm hκ κν
  have dn : ∀ w, u ≤ w → w ≤ t → ∀ i ∈ H, κ i < κ j → SevenLastHomeInside.Down y v v' i w := fun w h1 h2 i hi hij =>
    F.down_on hi h0 h1 ((F.at_call hj jν h0 (h1.trans h2) k1 k2 e1 e2 near).2.2 i hi (near i hi hij)) h2
  have ord : ∀ g ∈ H, κ q < κ g → A g < A q := fun g hg h => by
    have h1 := F.sg.far q hq g hg h _ _ (F.sg.rk1 q hq) (F.sg.rkM q hq) (F.sg.rk1 g hg) (F.sg.rkM g hg)
    have h2 := F.sg.wide hq hg (F.sg.rk1 q hq) (F.sg.rkM q hq) (F.sg.rk1 g hg) (F.sg.rkM g hg) h1
    rwa [← (F.sg.own g hg).1, ← o1] at h2
  -- a point of a ray that is the signal point of `q`, or farther inside at this height
  have ray : ∀ w₀ x, s₀ ≤ w₀ → w₀ ≤ x → x ≤ t → X ≤ y x j → ∀ g ∈ H, ∀ σ X', 0 ≤ σ → σ ≤ 1 → (∀ i ∈ H, y w₀ i = X' ∨ y w₀ i = X' - ρ i) → A q ≤ σ * A g → X' - σ * d g = X - d q → g = q ∧ σ = 1 ∧ X' = X := by
    intro w₀ x h1 h2 h3 h4 g hg σ X' s0 s1 all p1 p2
    obtain ⟨a1, a2, -, -⟩ := F.sg.nums hg
    have aq := (F.sg.nums hq).1
    rcases lt_trichotomy (κ g) (κ q) with h5 | h5 | h5
    · exfalso
      have h6 := F.fan.turn g hg q hq h5
      have h7 := (F.sg.nums hj).2.2.2
      have h8 := F.anti hj h1 h2 h3
      have h9 : σ * d g ≤ d g := by nlinarith
      rcases all j hj with h | h <;> linarith
    · obtain rfl := F.fan.key g hg q hq h5
      have h6 : σ = 1 := le_antisymm s1 (by by_contra h; nlinarith [not_le.1 h])
      subst h6
      exact ⟨rfl, rfl, by linarith⟩
    · exfalso
      have h6 := ord g hg h5
      nlinarith
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rintro h1 hy ⟨p1, p2⟩
    have back : ∀ w₀, u ≤ w₀ → w₀ < x → ¬ (A q ≤ P w₀ ∧ v w₀ = X - d q) := fun w₀ h2 h3 => ih w₀ h3 h2 (by omega) (hy.trans (F.anti hj (by omega) h3.le h1))
    rcases leg_on F h0 h h1 with ⟨-, γ, g0, g1, m1, m2⟩ | ⟨w₀, w1, w2, mv, γ, g0, g1, m1, m2⟩
    · -- the leg began before `u`
      rcases F.leg h0 (h.trans h1) with ⟨⟨h2, h3⟩, -⟩ | ⟨w₀, w1, w2, -, mv, on⟩
      · rw [h2, sub_self, mul_zero, add_zero] at m1; linarith
      obtain ⟨θ, t0, t1, n1, n2, -⟩ := on u w2.le le_rfl
      rcases mv with ⟨h2, -⟩ | ⟨X', g, hg, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, nr, -⟩ | ⟨-, h2, -⟩ | ⟨h2, -⟩
      · have : P' u = P u := by rw [n1, h2]; ring
        rw [this] at m1; linarith
      · obtain ⟨c0, c1⟩ := mix_unit t0 t1 a0 a1 a0' a1'
        obtain ⟨c2, c3⟩ := mix_unit g0 g1 c0 c1 a0' a1'
        obtain ⟨rfl, -, rfl⟩ := ray w₀ x w1 (by omega) h1 hy g hg _ X' c2 c3 all (by rw [m1, n1, b3, b1] at p1; linarith) (by rw [m2, n2, b4, b2] at p2; linarith)
        have h3 := nr ν F.mem κν
        have h4 := near ν F.mem (κν.trans hκ)
        have h5 := F.anti F.mem w1 w2.le (h.trans h1)
        linarith
      · have : P' u ≤ P u := by rw [n1]; nlinarith
        nlinarith
      · have : P' u = P u := by rw [n1, h2]; ring
        rw [this] at m1; linarith
    · have nb := back w₀ w1 w2
      rcases mv with ⟨h2, h3⟩ | ⟨X', g, hg, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, dir⟩ | ⟨h2, h3, -⟩ | ⟨-, -, h3⟩
      · rw [h2] at m1; rw [h3] at m2
        exact nb ⟨by linarith, by linarith⟩
      · obtain ⟨c0, c1⟩ := mix_unit g0 g1 a0 a1 a0' a1'
        obtain ⟨rfl, c2, rfl⟩ := ray w₀ x (by omega) w2.le h1 hy g hg _ X' c0 c1 all (by rw [m1, b3, b1] at p1; linarith) (by rw [m2, b4, b2] at p2; linarith)
        rcases dir with ⟨-, h4⟩ | ⟨h3, -⟩
        · have h5 := (dn w₀ w1 (by omega) g hg hκ).1
          have h6 := (F.ray_near hg (X := X') a0 a1).1
          rw [← b2] at h6; linarith
        · have : s = 1 := by nlinarith
          subst this
          exact nb ⟨by linarith, by linarith⟩
      · rw [h2] at m2
        exact nb ⟨by nlinarith, by linarith⟩
      · have h4 := (dn w₀ w1 (by omega) ν F.mem (κν.trans hκ)).1
        linarith [h3 ν (F.sub F.mem)]

end numbers

/-! ## 2. Two calls in the two halves -/

section run

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseHalves (folls mem_folls)
open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastHomeInside (ptC ptS)
open SevenLastBadInside (gate)
open SevenLastManyStates (Side side_of called_level pending_call sees_of_gate)
open SevenLastManyLeader (Sent levels shut)
open SevenLastTrueLeft (unsent lone_home)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastStepLeft (Mono)
open SevenLastLeadBad (Shut Wait leadEpochs lead_spot)
open SevenLastLeadLess (LeadThin BareThin thinEpochs bases_sum)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k m m' j' p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {H X L : ℝ} {a : Fin w.1.m}

/-- **The time from a rest at `s₀` to `t`**, both halves: a run that is still open up to `T`, even `n ≥ 8`, two colours; the leaders are not outside from `s₀` to `t`; `ν` and `ν'` are the nearest followers. -/
structure Scene (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' ν ν' : Fin w.1.n) (s₀ t T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  eight : 8 ≤ w.1.n
  card : (palette w.1.col).card = 2
  le : t ≤ T
  late : s₀ ≤ t
  side : Side r α c b l ν s₀ t
  side' : Side r α c b' l' ν' s₀ t
  ins : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v
  still : tgt r α c s₀ = plc r α c s₀

namespace Scene

theorem symm (Z : Scene r α c e b b' l l' ν ν' s₀ t T) : Scene r α c e b' b l' l ν' ν s₀ t T :=
  ⟨Z.opn.symm, Z.eight, Z.card, Z.le, Z.late, Z.side', Z.side, fun v h1 h2 => (Z.ins v h1 h2).symm, Z.still⟩

theorem team (Z : Scene r α c e b b' l l' ν ν' s₀ t T) {v : ℕ} (h0 : s₀ ≤ v) (h1 : v ≤ t) : Team (plc r α c v) w.1.col e := team_le Z.opn.duo ((Z.ins v h0 h1).all Z.opn.duo)

theorem inner (Z : Scene r α c e b b' l l' ν ν' s₀ t T) {γ : ℝ} (hq : q ∈ halfOf (plc r α c s₀) γ) (v : ℕ) : Inner w.1.n (plc r α c v q).1 :=
  Z.opn.duo.inner v (inner_of (Z.team le_rfl Z.late) (mem_half.1 hq).1)

theorem mem (Z : Scene r α c e b b' l l' ν ν' s₀ t T) {γ : ℝ} (hi : Inner w.1.n (plc r α c t q).1) (ho : Own γ (plc r α c t q).1) : q ∈ halfOf (plc r α c s₀) γ :=
  (same_half (Z.team le_rfl Z.late) (Z.team Z.late le_rfl)).2 ⟨hi.foll, ho⟩

theorem own (Z : Scene r α c e b b' l l' ν ν' s₀ t T) {γ : ℝ} (hq : q ∈ halfOf (plc r α c s₀) γ) : Own γ (plc r α c t q).1 :=
  ((same_half (Z.team le_rfl Z.late) (Z.team Z.late le_rfl)).1 hq).2

theorem far_eq (Z : Scene r α c e b b' l l' ν ν' s₀ t T) {γ : ℝ} (hq : q ∈ halfOf (plc r α c s₀) γ) : far (plc r α c s₀) γ q = |(plc r α c t q).1 - γ| := by
  unfold far; rw [Z.opn.duo.column s₀ (Z.inner hq t)]

/-- Each follower is in one of the halves. -/
theorem split (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (hi : Inner w.1.n (plc r α c t q).1) : q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' := by
  by_cases h : Own b (plc r α c t q).1
  · exact .inl (Z.mem hi h)
  · refine .inr (Z.mem hi (by_contra fun h' => ?_))
    exact Z.opn.duo.ne (not_own_one (Z.opn.duo.lead t).1 (Z.opn.duo.lead' t).1 h h')

/-- **A call at `x` of a follower `f` of the half of `l'`**: its level `X`, the signal of `l'`, the heights in its own half, and what it says of the other half (`Sees`). -/
theorem call_cross (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (h0 : s₀ ≤ x) (h1 : x < t) (hf : f ∈ halfOf (plc r α c s₀) b') (hc : SevenLooseCut.Called r α c x f) :
    ∃ X, ∃ k : ℕ, (1 ≤ k ∧ k ≤ (palette w.1.col).card) ∧ (-offs b' (plc r α c x l').1 = ptC (plc r α c s₀) w.1.col b' f k ∧ (plc r α c x l').2 = X - ptS (plc r α c s₀) w.1.col b' f k) ∧
      (∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → (plc r α c x q).2 = X ∨ (plc r α c x q).2 = X - below w.1.col q) ∧
      (∀ q ∈ halfOf (plc r α c s₀) b', far (plc r α c s₀) b' q < far (plc r α c s₀) b' f → (plc r α c x q).2 = X - below w.1.col q) ∧ X - 5 / 2 ≤ (tgt r α c (x + 1) f).2 ∧
      SevenLastManyStates.Sees (halfOf (plc r α c s₀) b) (inA w.1.col (plc r α c s₀) b) (sigD w.1.col (plc r α c s₀) b) (below w.1.col) ν X (fun g => (plc r α c x g).2) (-offs b (plc r α c x l).1) (plc r α c x l).2 := by
  have O := Z.opn
  have D := O.duo
  have JK := Z.ins
  obtain ⟨hC, -⟩ := called_level O Z.eight Z.card Z.le Z.side Z.side' h0 h1 JK hf hc
  obtain ⟨hi, hlk, hz⟩ := hc
  obtain ⟨-, -, hT⟩ := D.look hlk
  have F := Z.side'.flow
  have G := Z.side.flow
  obtain ⟨X, k, k1, k2, p1, p2, oth, near, le, land⟩ := hC
  have hin := (JK x h0 h1.le).all D
  have tm := Z.team h0 h1.le
  have tm₀ := Z.team le_rfl Z.late
  have colm : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → (plc r α c x q).1 = (plc r α c s₀ q).1 := fun {γ q} hq => D.column x fun β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hq).1
  have hh : ∀ γ, halfOf (plc r α c x) γ = halfOf (plc r α c s₀) γ := fun γ => by ext q; rw [same_half tm₀ tm, mem_half]
  obtain ⟨c0, c1, -⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have ins : offs b' (plc r α c x l').1 < 0 := by linarith
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait (h1.le.trans Z.le)) (SevenLooseOver.no_home hin D.even D.n5) hi.foll hT).resolve_left hz
  obtain ⟨v1, v2, v3⟩ := sees_of_gate (ν := ν) tm D.even Z.eight (D.lead x) (D.lead' x) D.ne ins (JK x h0 h1.le).1.1 (by rw [hh]; exact hf) hd hdf hG (Ξ := X) (by linarith) (by linarith)
    (fun q hq hqf => oth q (by rwa [hh] at hq) hqf) (by rw [hh]; exact G.mem) (fun q hq hne => by
      rw [hh] at hq
      have := G.min q hq hne
      unfold far at this ⊢
      rwa [colm hq, colm G.mem])
  have num : ∀ q ∈ halfOf (plc r α c s₀) b, _ := fun q hq => SevenLoosePending.sigNum_eq (col := w.1.col) (b := b) (colm hq)
  rw [(num ν G.mem).1, (num ν G.mem).2] at v2
  have k3 : (k : ℝ) ≤ 2 := by rw [Z.card] at k2; exact_mod_cast k2
  have land : X - (k + 1 / 2) ≤ (tgt r α c (x + 1) f).2 := land
  refine ⟨X, k, ⟨k1, k2⟩, ⟨p1, p2⟩, oth, near, by linarith, v1, v2, fun q hq => ?_⟩
  have := v3 q (by rw [hh]; exact hq)
  rwa [(num q hq).1, (num q hq).2] at this

end Scene

/-- **Three followers of one half at `t`**, `L` is the level: the nearest one `ν'` has rank `1` and is at most `1/4` under its row; `m` has rank `2` and is on its row with an old target, `j` is farther than `m`, it has rank `1` and
is at most `1/4` above its row; `m` and `j` were called. -/
structure Trio (r : SepERun (axesAt δ) program w.1 w.junk) (α c L b' : ℝ) (ν' m j : Fin w.1.n) (s₀ t : ℕ) : Prop where
  hm : m ∈ halfOf (plc r α c s₀) b'
  hj : j ∈ halfOf (plc r α c s₀) b'
  mν : m ≠ ν'
  jν : j ≠ ν'
  mj : far (plc r α c s₀) b' m < far (plc r α c s₀) b' j
  bν : below w.1.col ν' = 3 / 2
  bm : below w.1.col m = 5 / 2
  bj : below w.1.col j = 3 / 2
  yν : L - 7 / 4 ≤ (plc r α c t ν').2
  ym : (plc r α c t m).2 = L - 5 / 2
  zm : (tgt r α c t m).2 < L - 5 / 2
  yj : L - 3 / 2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ L - 5 / 4
  sm : Sent r α c s₀ t m
  sj : Sent r α c s₀ t j

/-- **Both halves cannot have such three followers.**  If `m` is called after `j'` of the other half, `m'` is on its row since the call of `j'`, and the call of `m` sees it neither at its level nor on its row, so the leader of the
other half would be on its signal point for `m'`; it does not come back there (`passed`).  If `m` is called before `j'`, the nearest follower `ν` is under its row when `j'` is called. -/
theorem Trio.cross (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (A : Trio r α c L b ν m j s₀ t) (B : Trio r α c L b' ν' m' j' s₀ t) : False := by
  have F := Z.side'.flow
  have G := Z.side.flow
  obtain ⟨x, x0, x1, xc, xz⟩ := A.sm
  obtain ⟨x', x0', x1', xc', xz'⟩ := B.sj
  obtain ⟨X, k, -, -, -, near, land, see⟩ := Z.symm.call_cross x0 x1 A.hm xc
  obtain ⟨Y, k', ⟨k1, k2⟩, ⟨p1, p2⟩, -, near', land', see'⟩ := Z.call_cross x0' x1' B.hj xc'
  have n1 := near ν G.mem (G.min m A.hm A.mν)
  have n2 := near' m' B.hm B.mj
  rw [A.bν] at n1; rw [B.bm] at n2
  have g1 : (plc r α c t ν).2 ≤ (plc r α c x ν).2 := G.anti G.mem x0 x1.le le_rfl
  have g2 : (plc r α c t m').2 ≤ (plc r α c x' m').2 := F.anti B.hm x0' x1'.le le_rfl
  have g3 : (tgt r α c t j').2 ≤ (plc r α c t j').2 := F.sink t Z.late le_rfl j' B.hj
  have := A.yν; have := A.zm; have := B.ym; have := B.yj
  rcases Nat.lt_or_ge x' x with h | h
  · have g4 : (plc r α c x m').2 ≤ (plc r α c x' m').2 := F.anti B.hm x0' h.le x1.le
    have g5 : (plc r α c t m').2 ≤ (plc r α c x m').2 := F.anti B.hm x0 x1.le le_rfl
    have g6 : (plc r α c t j').2 ≤ (plc r α c x j').2 := F.anti B.hj x0 x1.le le_rfl
    obtain ⟨-, -, v⟩ := see
    have v1 := v m' B.hm
    have v2 := v j' B.hj
    simp only [B.bm, B.bj] at v1 v2
    obtain ⟨-, -, e1, e2, -⟩ := (v1.resolve_left fun h => by linarith).resolve_left fun h => by linarith
    have v3 : (plc r α c x j').2 = X := by
      rcases v2 with h | h | ⟨-, -, h, -⟩
      · exact h
      · linarith
      · exfalso
        have h3 := F.sg.far m' B.hm j' B.hj B.mj _ _ (F.sg.rk1 m' B.hm) (F.sg.rkM m' B.hm) (F.sg.rk1 j' B.hj) (F.sg.rkM j' B.hj)
        have h4 := F.sg.wide B.hm B.hj (F.sg.rk1 m' B.hm) (F.sg.rkM m' B.hm) (F.sg.rk1 j' B.hj) (F.sg.rkM j' B.hj) h3
        rw [← (F.sg.own m' B.hm).1, ← (F.sg.own j' B.hj).1] at h4
        linarith
    exact passed F B.hj B.hm B.mν B.mj x0' k1 k2 p1 p2 near' (by linarith : X < Y) h.le x1.le v3.ge ⟨e1.ge, e2⟩
  · have g4 : (plc r α c x' ν).2 ≤ (plc r α c x ν).2 := G.anti G.mem x0 h x1'.le
    obtain ⟨-, -, v⟩ := see'
    have v1 := v ν G.mem
    simp only [A.bν] at v1
    obtain ⟨-, -, e1, -⟩ := (v1.resolve_left fun h => by linarith).resolve_left fun h => by linarith
    obtain ⟨hC, -⟩ := called_level Z.symm.opn Z.eight Z.card Z.le Z.side' Z.side x0 x1 Z.symm.ins A.hm xc
    have h5 := (shut G A.hm A.mν x0 hC h x1'.le _ (G.sg.rk1 ν G.mem) (G.sg.rkM ν G.mem)).1
    rw [← (G.sg.own ν G.mem).1] at h5
    exact h5.ne e1

/-! ## 3. Case (4) of `LeadThin` -/

/-- **The state of case (4)**, one configuration, for the level `L`; the leaders have the colour `a` of rank `1`.  `mu`: the followers of the other colour are on their rows with old targets.  `la`: those of the colour `a` are at most
`1/4` off their rows, and only the closest one of a half may be under its row (`dip`), only the farthest one above it (`rise`).  `lead`: the leaders are on their base columns, and not between `L - 7/4` and `L - 3/2`. -/
structure Low4 (r : SepERun (axesAt δ) program w.1 w.junk) (α c L : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → below w.1.col i = 5 / 2 ∧ (plc r α c t i).2 = L - 5 / 2 ∧ (tgt r α c t i).2 < L - 5 / 2
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → below w.1.col i = 3 / 2 ∧ L - 7 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ L - 5 / 4
  dip : ∀ β i k, Base w.1.n β → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t i).1 → w.1.col i = a → w.1.col k = a → (plc r α c t i).2 < L - 3 / 2 →
    |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|
  rise : ∀ β i k, Base w.1.n β → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t i).1 → w.1.col i = a → w.1.col k = a → L - 3 / 2 < (plc r α c t i).2 →
    |(plc r α c t k).1 - β| ≤ |(plc r α c t i).1 - β|
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ ((plc r α c t p).2 ≤ L - 7 / 4 ∨ L - 3 / 2 ≤ (plc r α c t p).2)

/-- `SevenLastTrueLeft.alone_home` for a target of `ν'` anywhere under the lower row. -/
theorem alone_low (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (lo : ∀ q, Inner w.1.n (plc r α c t q).1 → L - 5 / 2 ≤ (plc r α c t q).2)
    (data : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = L - 3 / 2 ∧ below w.1.col k = 3 / 2)
    (rν : below w.1.col ν' = 5 / 2) (zν : (tgt r α c t ν').2 < L - 5 / 2) (yν : (plc r α c t ν').2 = L - 5 / 2) (h0 : (plc r α c t l').1 = b') : L - 7 / 4 < (plc r α c t l').2 ∧ (plc r α c t l').2 < L - 3 / 2 := by
  have F := Z.side'.flow
  have hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1 := fun v _ _ q hq => Z.inner hq v
  obtain ⟨x, x1, x2, x3, x4⟩ := pending_call Z.opn.duo Z.late Z.still (Z.inner F.mem t) fun h => by rw [h] at zν; linarith
  obtain ⟨X, k, ⟨k1, k2⟩, ⟨p1, p2⟩, oth, -, land, -⟩ := Z.call_cross x1 x2 F.mem x3
  obtain ⟨q, hq, qν⟩ := Z.side'.ex
  have flat : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' → below w.1.col q = 3 / 2 ∧ (plc r α c v q).2 = L - 3 / 2 := fun v h1 h2 q hq h => by
    obtain ⟨d1, d2, d3, d4⟩ := data q hq h
    exact ⟨d4, (unsent Z.opn.duo Z.side' Z.still hin hq d1 d2 h1 h2).trans d3⟩
  obtain ⟨c0, c1, -⟩ := F.sg.pos ν' F.mem k k1 k2
  obtain ⟨f1, f2⟩ := flat x x1 x2.le q hq qν
  rw [x4] at land
  have eX : X = L - 3 / 2 := by rcases oth q hq qν with h | h <;> linarith
  have anti : ∀ g ∈ folls (plc r α c s₀), ∀ v v', s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' g).2 ≤ (plc r α c v g).2 := fun g hg v v' h1 h2 h3 =>
    (Z.split (Z.opn.duo.inner t (mem_folls.1 hg))).elim (fun h => Z.side.flow.anti h h1 h2 h3) fun h => F.anti h h1 h2 h3
  have := lone_home (Y₀ := L - 3 / 2) F x1 x2.le flat ⟨hq, qν⟩ rν (fun v h1 h2 g hg => by linarith [lo g (Z.opn.duo.inner t (mem_folls.1 hg)), anti g hg v t h1 h2 le_rfl]) anti (by rw [p1]; exact c0)
    (by rw [p2, eX]; linarith) (by rw [h0, offs_base Z.opn.duo.b0', neg_zero])
  exact ⟨by linarith [this.1], this.2⟩

/-- In a half with the state of case (4) at most one follower has the other colour: else the farther one was called at the level `L` or higher, and its target would not be under its row. -/
theorem Low4.one (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (S : Low4 r α c L a t) (hi : i ∈ halfOf (plc r α c s₀) b') (hj : j ∈ halfOf (plc r α c s₀) b') (ci : w.1.col i ≠ a) (cj : w.1.col j ≠ a) : i = j := by
  have F := Z.side'.flow
  have key : ∀ {i j}, i ∈ halfOf (plc r α c s₀) b' → j ∈ halfOf (plc r α c s₀) b' → w.1.col i ≠ a → w.1.col j ≠ a → ¬ far (plc r α c s₀) b' i < far (plc r α c s₀) b' j := fun {i j} hi hj ci cj h => by
    obtain ⟨a1, a2, -⟩ := S.mu i (Z.inner hi t) ci
    obtain ⟨-, b2, b3⟩ := S.mu j (Z.inner hj t) cj
    obtain ⟨x, x1, x2, x3, x4⟩ := pending_call Z.opn.duo Z.late Z.still (Z.inner hj t) fun h => by rw [h] at b3; linarith
    obtain ⟨X, k, -, -, -, near, land, -⟩ := Z.call_cross x1 x2 hj x3
    have h1 := near i hi h
    have h2 : (plc r α c t i).2 ≤ (plc r α c x i).2 := F.anti hi x1 x2.le le_rfl
    rw [x4] at land; rw [a1] at h1; linarith
  exact F.fan.key i hi j hj (le_antisymm (not_lt.1 (key hj hi cj ci)) (not_lt.1 (key hi hj ci cj)))

/-- **A half in the state of case (4) that has a follower `m` of the other colour has a `Trio`.** -/
theorem Low4.trio (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (S : Low4 r α c L a t) (hm : m ∈ halfOf (plc r α c s₀) b') (cm : w.1.col m ≠ a) : ∃ j, Trio r α c L b' ν' m j s₀ t := by
  have F := Z.side'.flow
  have D := Z.opn.duo
  have hb' := (D.lead' t).1
  have hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1 := fun v _ _ q hq => Z.inner hq v
  obtain ⟨m1, m2, m3⟩ := S.mu m (Z.inner hm t) cm
  have ca : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ m → w.1.col k = a := fun k hk h => by_contra fun h' => h (S.one Z hk hm h' cm)
  have la := fun k hk h => S.la k (Z.inner hk t) (ca k hk h)
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  obtain ⟨x, x1, x2, x3, x4⟩ := pending_call D Z.late Z.still (Z.inner hm t) fun h => by rw [h] at m3; linarith
  obtain ⟨X, k₀, -, -, oth, near, land, -⟩ := Z.call_cross x1 x2 hm x3
  rw [x4] at land
  have fix : ∀ k ∈ halfOf (plc r α c s₀) b', ¬ Sent r α c s₀ t k → k ≠ m → (plc r α c t k).2 = X ∨ (plc r α c t k).2 = X - below w.1.col k := fun k hk hs h => by
    rw [← unsent D Z.side' Z.still hin hk hs (rs k hk hs) x1 x2.le]; exact oth k hk h
  -- a follower of the colour `a` that is not the nearest one of them is not under its row
  have up : ∀ k ∈ halfOf (plc r α c s₀) b', ∀ i ∈ halfOf (plc r α c s₀) b', k ≠ m → i ≠ m → far (plc r α c s₀) b' i < far (plc r α c s₀) b' k → L - 3 / 2 ≤ (plc r α c t k).2 ∧ (plc r α c t i).2 ≤ L - 3 / 2 := fun k hk i hi h1 h2 h3 => by
    rw [Z.far_eq hi, Z.far_eq hk] at h3
    exact ⟨not_lt.1 fun h => absurd h3 (not_lt.2 (S.dip b' k i hb' (Z.inner hk t) (Z.inner hi t) (Z.own hk) (ca k hk h1) (ca i hi h2) h)),
      not_lt.1 fun h => absurd h3 (not_lt.2 (S.rise b' i k hb' (Z.inner hi t) (Z.inner hk t) (Z.own hi) (ca i hi h2) (ca k hk h1) h))⟩
  by_cases mν : m = ν'
  · -- `m` is the nearest one: nobody else was called
    exfalso
    subst mν
    have un : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ m → ¬ Sent r α c s₀ t k := fun k hk h hs => by
      obtain ⟨Y, V⟩ := lv k hk hs
      have h1 := V.near m hm (F.min k hk h)
      have h2 := V.top h
      rw [m1] at h1; linarith
    have key : ∀ i ∈ halfOf (plc r α c s₀) b', ∀ k ∈ halfOf (plc r α c s₀) b', i ≠ m → k ≠ m → far (plc r α c s₀) b' i < far (plc r α c s₀) b' k → X = L - 3 / 2 := fun i hi k hk h1 h2 h3 => by
      obtain ⟨u1, u2⟩ := up k hk i hi h2 h1 h3
      obtain ⟨b1, -, b2⟩ := la k hk h2
      obtain ⟨b3, b4, -⟩ := la i hi h1
      have h4 := fix k hk (un k hk h2) h2
      have h5 := fix i hi (un i hi h1) h1
      rw [b1] at h4; rw [b3] at h5
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> linarith
    have eX : X = L - 3 / 2 := by
      obtain ⟨i, hi, h1⟩ := Z.side'.ex
      obtain ⟨k, hk, h2, h3⟩ := Z.side'.three i hi h1
      rcases lt_trichotomy (far (plc r α c s₀) b' i) (far (plc r α c s₀) b' k) with h | h | h
      · exact key i hi k hk h1 h2 h
      · exact absurd (F.fan.key i hi k hk h).symm h3
      · exact key k hk i hi h2 h1 h
    have := alone_low Z (fun q hq => by
      by_cases h : w.1.col q = a
      · linarith [(S.la q hq h).2.1]
      · exact (S.mu q hq h).2.1.ge) (fun k hk h => by
        obtain ⟨b1, b2, b3⟩ := la k hk h
        have h4 := fix k hk (un k hk h) h
        rw [b1] at h4
        exact ⟨un k hk h, rs k hk (un k hk h), by rcases h4 with h4 | h4 <;> linarith, b1⟩) m1 m3 m2 (S.lead _ _ (D.lead' t)).1
    rcases (S.lead _ _ (D.lead' t)).2 with h | h <;> linarith
  · obtain ⟨j, hj, jν, jm⟩ := Z.side'.three m hm mν
    obtain ⟨n1, n2, -⟩ := la ν' F.mem (Ne.symm mν)
    obtain ⟨j1, -, j3⟩ := la j hj jm
    have h1 := near ν' F.mem (F.min m hm mν)
    have h2 : (plc r α c t ν').2 ≤ (plc r α c x ν').2 := F.anti F.mem x1 x2.le le_rfl
    have h3 : (plc r α c t j).2 ≤ (plc r α c x j).2 := F.anti hj x1 x2.le le_rfl
    rw [n1] at h1
    have h4 := (up j hj ν' F.mem jm (Ne.symm mν) (F.min j hj jν)).1
    refine ⟨j, hm, hj, mν, jν, ?_, n1, m1, j1, n2, m2, m3, ⟨h4, j3⟩, ⟨x, x1, x2, x3, by rw [x4]⟩, by_contra fun hs => ?_⟩
    · rcases lt_trichotomy (far (plc r α c s₀) b' m) (far (plc r α c s₀) b' j) with h | h | h
      · exact h
      · exact absurd (F.fan.key m hm j hj h).symm jm
      · have h5 := near j hj h
        rw [j1] at h5; linarith
    · have h5 := fix j hj hs jm
      rw [j1] at h5
      rcases h5 with h5 | h5 <;> linarith

/-- **Case (4) does not occur** in a run that is still open. -/
theorem Low4.false (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (S : Low4 r α c L a t) : False := by
  obtain ⟨i, j, ij, ⟨hi, ci⟩, hj, cj⟩ := S.two
  have key : ∀ {i j}, i ∈ halfOf (plc r α c s₀) b → j ∈ halfOf (plc r α c s₀) b' → w.1.col i ≠ a → w.1.col j ≠ a → False := fun {i j} hi hj ci cj => by
    obtain ⟨_, A⟩ := S.trio Z.symm hi ci
    obtain ⟨_, B⟩ := S.trio Z hj cj
    exact A.cross Z B
  rcases Z.split hi with h1 | h1 <;> rcases Z.split hj with h2 | h2
  · exact ij (S.one Z.symm h1 h2 ci cj)
  · exact key h1 h2 ci cj
  · exact key h2 h1 cj ci
  · exact ij (S.one Z h1 h2 ci cj)

/-- **From the run to `Low4`**: both leaders are on their base columns and have the colour `a` of rank `1`, a leader has a final view of the level `X`, and the followers of the other colour `Wait`. -/
theorem low4_of (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (sink : AllSink r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) {a' : Fin w.1.m} (hp : Leads (plc r α c t) β p) (ha' : a' ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (hg : Inner w.1.n (plc r α c t g).1) (hga : w.1.col g = a)
    (rank : rk (palette w.1.col) a ≠ 2) (W : Wait r α c a X t) : Low4 r α c X a t := by
  have D := Z.opn.duo
  have ho := D.even
  have tm := Z.team Z.late le_rfl
  have mp := mem_palette w.1.col
  have ma : a ∈ palette w.1.col := hga ▸ mp g
  have hr : ∀ {d}, d ∈ palette w.1.col → rk (palette w.1.col) d = 1 ∨ rk (palette w.1.col) d = 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette w.1.col) d
    rw [Z.card] at h2; omega
  have ra : rk (palette w.1.col) a = 1 := (hr ma).resolve_right rank
  have rm : ∀ {d}, d ∈ palette w.1.col → d ≠ a → rk (palette w.1.col) d = 2 := fun {d} hd h => (hr hd).resolve_left fun h' => h (rk_eq_of_mem hd ma (h'.trans ra.symm))
  have bel : ∀ i, w.1.col i = a → below w.1.col i = 3 / 2 := fun i h => by unfold below; rw [h, ra]; norm_num
  have bel' : ∀ i, w.1.col i ≠ a → below w.1.col i = 5 / 2 := fun i h => by unfold below; rw [rm (mp i) h]; norm_num
  have eg : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - X + below w.1.col i := fun i => by unfold gap rowOf row below; ring
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := final_near hI hi (ne_of tm hi.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  have call : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i ≠ 0 → ∃ γ, Base w.1.n γ ∧ (∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - γ| ≤ |(plc r α c t k).1 - γ|) ∧
      ((gap w.1.col (plc r α c t) X i < 0 ∧ Own γ (plc r α c t i).1) ∨ (0 < gap w.1.col (plc r α c t) X i ∧ ¬ Own γ (plc r α c t i).1)) := fun i hi h0 => by
    obtain ⟨γ, q, hq, -, h1, h2⟩ := final_off hI hi (ne_of tm hi.foll hp) (SevenHaltSix.lev_ne h0)
    rw [← sub_neg, ← sub_pos (b := X), SevenSeenOver.lev_gap] at h2
    exact ⟨γ, hq.1, fun k hk hc => h1 k (ne_of tm hk.foll hp) hk hc, h2⟩
  have mu2 : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a := by
    have key : ∀ j, w.1.col j ≠ a → Inner w.1.n (plc r α c t j).1 := fun j hj β hβ hw => hj (hld β j ⟨hβ, hw⟩)
    obtain ⟨p', hp'⟩ : ∃ p', w.1.col p' ≠ a := by
      obtain ⟨i₁, i₂, h7⟩ := D.two
      by_cases h8 : w.1.col i₁ = a
      · exact ⟨i₂, fun h9 => h7 (h8.trans h9.symm)⟩
      · exact ⟨i₁, h8⟩
    obtain ⟨p'', h7, h8⟩ := w.2.2.2 p'
    have hp'' : w.1.col p'' ≠ a := by rw [h8]; exact hp'
    exact ⟨p'', p', h7, ⟨key _ hp'', hp''⟩, key _ hp', hp'⟩
  have all : ∀ d ∈ palette w.1.col, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = d := fun d hd => by
    by_cases h : d = a
    · exact ⟨g, hg.foll, hga.trans h.symm⟩
    · obtain ⟨i, -, -, ⟨hi, hia⟩, -⟩ := mu2
      exact ⟨i, hi.foll, rk_eq_of_mem (mp i) hd ((rm (mp i) hia).trans (rm hd h).symm)⟩
  refine ⟨fun i hi hc => ?_, fun i hi hc => ?_, fun β i k hβ hi hk own ci ck h => ?_, fun β i k hβ hi hk own ci ck h => ?_, mu2, fun β q hq => ⟨home β q hq, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := W i hi hc
    have h3 := lt_of_le_of_ne (sink i hi) (SevenLastManyTrue.height_ne D hi h2)
    rw [eg, bel' i hc] at h1
    exact ⟨bel' i hc, by linarith, by linarith⟩
  · have h1 := abs_le.1 (near i hi)
    rw [eg, bel i hc] at h1
    exact ⟨bel i hc, by linarith, by linarith⟩
  · have h1 : gap w.1.col (plc r α c t) X i < 0 := by rw [eg, bel i ci]; linarith
    obtain ⟨γ, hγ, h2, ⟨-, h3⟩ | ⟨h3, -⟩⟩ := call i hi h1.ne
    · rw [own_unique hβ hγ (tm.onCol hi.foll) own h3]
      exact h2 k hk (ck.trans ci.symm)
    · linarith
  · have h1 : 0 < gap w.1.col (plc r α c t) X i := by rw [eg, bel i ci]; linarith
    obtain ⟨γ, hγ, h2, ⟨h3, -⟩ | ⟨-, h3⟩⟩ := call i hi h1.ne'
    · linarith
    · have ne : β ≠ γ := fun h => h3 (h ▸ own)
      have h4 := h2 k hk (ck.trans ci.symm)
      have h5 := bases_sum ho hβ hγ ne (onCol_abs (tm.onCol hi.foll))
      have h6 := bases_sum ho hβ hγ ne (onCol_abs (tm.onCol hk.foll))
      linarith
  · obtain ⟨d, hd, h⟩ := lead_spot tm hp ha' hI all hq (home β q hq)
    by_cases hda : d = a
    · subst hda
      right
      unfold row at h; rw [ra] at h; push_cast at h
      rcases h with h | h | ⟨h, -⟩ <;> linarith
    · unfold row at h; rw [rm hd hda] at h; push_cast at h
      rcases h with h | h | ⟨-, -, f, hf, hc, h1, h2, -⟩
      · left; linarith
      · right; linarith
      · exfalso
        have h3 := (W f (inner_of tm hf) (by rw [hc]; exact hda)).1
        by_cases ho' : Own β (plc r α c t f).1
        · have := h1 ho'; linarith
        · have := h2 ho'; linarith

/-! ## 4. Case (3): few followers of the leaders' colour -/

/-- All followers are at most `1/4` under their rows under `L`, and those of the colour `a` have targets more than `1/4` under their rows. -/
structure Dips (r : SepERun (axesAt δ) program w.1 w.junk) (α c L : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  y : ∀ i, Inner w.1.n (plc r α c t i).1 → L - below w.1.col i - 1 / 4 ≤ (plc r α c t i).2
  z : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (tgt r α c t i).2 < L - below w.1.col i - 1 / 4

/-- **Rank `1`: each half has at most two followers of the colour `a`**, the nearest one and the one follower that may have been sent under its row. -/
theorem Dips.few (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (S : Dips r α c L a t) (ra : ∀ i, w.1.col i = a → below w.1.col i = 3 / 2) :
    ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j := by
  have F := Z.side'.flow
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  refine ⟨ν', q₀, fun k hi ho hc => by_contra fun h => ?_⟩
  obtain ⟨h1, h2⟩ := not_or.1 h
  have hk := Z.mem hi ho
  have h3 := S.z k hi hc
  have hs : Sent r α c s₀ t k := by_contra fun hs => by
    have h4 := S.y k hi
    rw [rs k hk hs] at h3; linarith
  obtain ⟨Y, V⟩ := lv k hk hs
  have h4 := V.wrong h1 h2
  have h5 := V.near ν' F.mem (F.min k hk h1)
  have h6 := S.y ν' (Z.inner F.mem t)
  rw [ra k hc] at h3 h4
  linarith

/-- **Rank `2`: a follower of the colour `a` is the nearest one of its half**, and all others of this half have the other colour and rest. -/
theorem Dips.alone (Z : Scene r α c e b b' l l' ν ν' s₀ t T) (S : Dips r α c L a t) (ra : ∀ i, w.1.col i = a → below w.1.col i = 5 / 2) (hi : Inner w.1.n (plc r α c t g).1) (ho : Own b' (plc r α c t g).1) (hc : w.1.col g = a) :
    ∀ k, Inner w.1.n (plc r α c t k).1 → Own b' (plc r α c t k).1 → k ≠ g → |(plc r α c t g).1 - b'| < |(plc r α c t k).1 - b'| ∧ w.1.col k ≠ a ∧ tgt r α c t k = plc r α c t k := by
  have F := Z.side'.flow
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  have h6 := S.y ν' (Z.inner F.mem t)
  have key : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a → k = ν' := fun k hk hc => by_contra fun h1 => by
    have hi := Z.inner hk t
    have h3 := S.z k hi hc
    have hs : Sent r α c s₀ t k := by_contra fun hs => by
      have h4 := S.y k hi
      rw [rs k hk hs] at h3; linarith
    obtain ⟨Y, V⟩ := lv k hk hs
    have h4 := V.tgt
    have h5 := V.near ν' F.mem (F.min k hk h1)
    rw [ra k hc] at h3
    linarith
  obtain rfl := key g (Z.mem hi ho) hc
  intro k hik hok h
  have hk := Z.mem hik hok
  refine ⟨by rw [← Z.far_eq F.mem, ← Z.far_eq hk]; exact F.min k hk h, fun h' => h (key k hk h'), rs k hk fun hs => ?_⟩
  obtain ⟨Y, V⟩ := lv k hk hs
  have h4 := V.top h
  have h5 := V.near g F.mem (F.min k hk h)
  have h3 := S.z g hi hc
  rw [ra g hc] at h3
  linarith

/-! ## 5. The smaller residual -/

/-- **What the leaders' colour `a` looks like in case (3)**, one configuration: every follower of another colour is on its row, every follower of the colour `a` is in `offRows`, some target is `3/4` or more under its row, and
* if `a` has not rank `2`, each half has at most two followers of the colour `a`;
* if `a` has rank `2`, a follower of the colour `a` is the closest one of its half to the base, and the others of this half have other colours and rest. -/
structure Few (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  on : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) X i = 0
  off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ∈ offRows r α c X t
  deep : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  one : rk (palette w.1.col) a ≠ 2 → ∀ β, Base w.1.n β → ∃ i j, ∀ k, Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k = a → k = i ∨ k = j
  two : rk (palette w.1.col) a = 2 → ∀ β g, Base w.1.n β → Inner w.1.n (plc r α c t g).1 → Own β (plc r α c t g).1 → w.1.col g = a → ∀ k, Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → k ≠ g →
    |(plc r α c t g).1 - β| < |(plc r α c t k).1 - β| ∧ w.1.col k ≠ a ∧ tgt r α c t k = plc r α c t k

/-- **What is left of `LeadThin`**: the same, for a level `X` under which `Few` holds if both leaders have one colour.  So case (4) is gone, and case (3) has few followers of the leaders' colour. -/
def LeadFew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ SevenHaltSix.Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))) ∧ ¬ Shut r α c l l' X t ∧
    (w.1.col l = w.1.col l' → Few r α c X (w.1.col l) t)

/-- It is part of `LeadThin`. -/
theorem LeadFew.thin (h : LeadFew r α c b b' l l' t) : LeadThin r α c b b' l l' t := by
  obtain ⟨h1, X, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, X, h2, h3, h4, h5, h6, h7, fun hc => (h8 hc).on⟩

/-- **`LeadFew` in two cases**: (1) the leaders have different colours; (3) they have one colour, and `Few` holds. -/
theorem LeadFew.cases (h : LeadFew r α c b b' l l' t) :
    ∃ X β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧ (w.1.col l ≠ w.1.col l' ∨ (w.1.col l = w.1.col l' ∧ Few r α c X (w.1.col l) t)) := by
  obtain ⟨-, X, ⟨β, p, a, hp, ha, hI⟩, -, -, -, -, -, h⟩ := h
  exact ⟨X, β, p, a, hp, ha, hI, (em (w.1.col l = w.1.col l')).symm.imp id fun hc => ⟨hc, h hc⟩⟩

/-- **`LeadThin` with two colours**: the start is over in time, or `LeadFew` holds. -/
theorem over_or_leadFew (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadThin r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (N + 2 + 1) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadFew r α c b b' l l' t := by
  by_cases hno : ∃ u ≤ T, Over r α c u
  · exact .inl hno
  right
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  obtain ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, kind, open', on⟩ := L
  refine ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, kind, open', fun hc => ?_⟩
  have on := on hc
  have tm := Z.team st le_rfl
  have hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col l := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  have non : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → tgt r α c t i = plc r α c t i → i ∉ offRows r α c X t := fun i hi hic h hM => by
    have h1 := (mem_off.1 hM).2
    have h2 : (plc r α c t i).2 - rowOf w.1.col X i = 0 := on i hi hic
    rw [h, h2, abs_zero] at h1; linarith
  obtain ⟨i, iM, hi, hic⟩ : ∃ i, i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l := by
    by_contra hno
    push Not at hno
    exact open' ⟨hc, fun i hi hic => ⟨on i hi hic, fun h => hic (hno i (non i hi hic h) hi)⟩, .inr fun i hi hic => by_contra fun h => hic (hno i h hi)⟩
  by_cases hues : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  swap
  · -- case (4)
    exfalso
    obtain ⟨-, free⟩ := kind.resolve_right hues
    have W : Wait r α c (w.1.col l) X t := fun j hj hjc => ⟨on j hj hjc, fun h => by
      obtain ⟨β', q, hq, h1, -⟩ := free j (non j hj hjc h) hj h (on j hj hjc)
      exact hjc (h1.symm.trans (hld _ _ hq))⟩
    exact (low4_of Z S.loose.sink (fun β p h => (home β p h).1) hp ha hI hld (D.inner t hg) hgc (fun h => open' ⟨hc, W, .inl h⟩) W).false Z
  -- case (3)
  have off : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col l → j ∈ offRows r α c X t := fun j hj hjc => by_contra fun jM => hues.1 ⟨j, i, ⟨jM, hj⟩, ⟨iM, hi⟩, fun h => hic (h.symm.trans hjc)⟩
  have eg : ∀ i, rowOf w.1.col X i = X - below w.1.col i := fun i => by unfold rowOf row below; ring
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := fun i hi => by
    have := final_near hI hi (ne_of tm hi.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  have dips : Dips r α c X (w.1.col l) t := by
    refine ⟨fun i hi => ?_, fun i hi hc => ?_⟩
    · have := (abs_le.1 (near i hi)).1
      rw [eg] at this; linarith
    · have h1 := (mem_off.1 (off i hi hc)).2
      have h2 := (abs_le.1 (near i hi)).2
      have h3 := S.loose.sink i hi
      rw [eg] at h1 h2
      rcases lt_abs.1 h1 with h | h <;> linarith
  have hb : ∀ {β}, Base w.1.n β → β = b ∨ β = b' := fun {β} hβ => by_contra fun h => by
    obtain ⟨h1, h2⟩ := not_or.1 h
    have s1 := SevenLastHomeWide.bases D.even hβ (D.lead t).1 h1
    have s2 := SevenLastHomeWide.bases D.even hβ (D.lead' t).1 h2
    exact D.ne (by linarith)
  have mp := mem_palette w.1.col
  refine ⟨on, off, hues.2, fun rank β hβ => ?_, fun rank β g hβ hg ho hgc => ?_⟩
  · have ra : ∀ i, w.1.col i = w.1.col l → below w.1.col i = 3 / 2 := fun i h => by
      have h1 := rk_pos (mp l)
      have h2 := rk_le (palette w.1.col) (w.1.col l)
      rw [card] at h2
      have h3 : rk (palette w.1.col) (w.1.col l) = 1 := by omega
      unfold below; rw [h, h3]; norm_num
    rcases hb hβ with rfl | rfl
    exacts [dips.few Z.symm ra, dips.few Z ra]
  · have ra : ∀ i, w.1.col i = w.1.col l → below w.1.col i = 5 / 2 := fun i h => by unfold below; rw [h, rank]; norm_num
    rcases hb hβ with rfl | rfl
    exacts [dips.alone Z.symm ra hg ho hgc, dips.alone Z ra hg ho hgc]

/-- **What is left with two colours**: `SevenLastLeadLess.BareThin` with `LeadFew` in the place of `LeadThin`. -/
def BareFew (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadFew r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareFew` is part of `BareThin`. -/
theorem BareFew.thin (h : BareFew r α c b b' l l' s T) : BareThin r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.thin, pres⟩⟩]

/-- The epochs of the reductions. -/
def fewEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := thinEpochs n κ d H J N S + (N + 2 + 1)

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareFew` at the first last step. -/
theorem over_or_bareFew (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (fewEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareFew r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadLess.over_or_bareThin (T := T') D n8 hF hH hN hJ card K
  unfold fewEpochs at hE
  generalize thinEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (over_or_leadFew D n8 hF hH hN card S home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareFew (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (fewEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareFew r α c b b' l l' 0 T := by
  have left := over_or_bareFew D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize fewEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end run

end SevenLastLeadThin
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
