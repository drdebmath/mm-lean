module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightSameLow

/-!
# Even teams, eight robots, C1 with three or more colours: the residual `SameLowLeft` is over in time

Hub task 8083, after 8067 (`SevenLastManyEightSameLow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); never the
printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Item (1), for every even `n ≥ 8` and three or more colours: in the second case (`g` reads a colour `a` that is not its own), at the first last step after a rest
of an open run, `NextState` gives `NextLevel`.  So `SameLowLeft` is impossible in an open run, and from it the start is over in time.  For `n = 8` in the class `HomeLed` two residuals are left: `LeaderLeft` (item 2) and `HomeRayLeft`; both stay OPEN.**

`t` is the first last step after a rest `s₀`; `g` is called at `t` and reads the colour `a` and the level `X`.  `κ` is the number of colours, `Y` the row of `a` for `X`, and `below i` the depth of the row of `i` under its level (its rank and `1/2`).
`H` is the half of `g` with the leader `l`, `H'` the other one with `l'`; `ν`, `ν'` are their nearest followers.  `NextState` says: both leaders have the colour `a`, resting followers but `g` have the colour `a` and are at `Y`, and every pending one can come to `Y`, or to its
row under `Y`, on the way to its target.  `NextLevel` says: `a` is the last colour, and the targets of the other colours, but the one of `g`, are exactly `Y`.

## The argument (`sameLowLeft_level`)

0. Beside `g` only two followers rest, `k` in `H` and `f` in `H'` (`two_rest` of task 7909).  So `ν'` and one more follower `j` of `H'` are pending.  At the last call `x₁` of `j`, at a level `L₁`, `ν'` is on its row for `L₁`, and then it only falls: `L₁ ≥ X - 1/4`.
   All pending targets are at most `Y`.
1. **`a` is the last colour.**  Else a follower `z ≠ g` has the last colour, since each colour occurs twice, and its target is at most `Y - (κ + 1/2)`.
   * In `H'` this is against the floor of task 8046 (`sameApart_half`).
   * In `H` the last call `x₃` of `z` was at a level of at most `Y`.  `k` is not lower than `Y`, so the level is `Y`.  Then `ν` would be too low for its place at `t`, unless `z` is `ν`.
   * If `x₁ ≤ x₃`, the leader `l'` is over `X - 7/12` at `x₃` (`sameLowLeft_spot`), but the call of `z` sees it at most at `Y`.
   * If `x₃ < x₁`, then `g` is not over `Y` at `x₁`.  So the call of `j` can see `g` only with `l` at the signal point of `g` for `L₁`; but `l` is at most at `Y + 2/3` (`under_call` of task 7909).
2. **The half `H'`.**  If `ν'` had the colour `a`, it would not be pending, by the floor.  So it has another colour and is on its row, `L₁ = X`, and all pending targets of `H'` are `Y`.
3. **The half `H`.**  The rank of `g` is lower than the one of `a`.  At `x₁` the follower `g` was on its row for `X` or higher, and at `t` it is at most at `Y`; so `g` was called.  Let `q` be another pending follower of `H`.
   * `q = ν`: the call of `g` is a call beside `ν`, and the floor holds (`sameLowLeft_floor`).
   * `q ≠ ν` and `ν ≠ g`: `ν` is on its row at the call of `q` and on its row for `X` at `t`, so the level of the call is at least `X`.
   * `q ≠ ν` and `ν = g`: let the level `L₃` of the last call of `q` be under `X`.  Before `x₁`, `g` would be too low at `x₁`.  From `x₁` on, the call sees `ν'`, which is on its row for `X`: at the height `L₃`, and then `l'` is too high for it; or with `l'` at
     its signal point for a level under `X`, which `sameLowLeft_spot` excludes.

## Status

*Duo* is `D : Duo` (even team, two leaders `l`, `l'` on the bases `b`, `b'`).  *Open* is `O : Opn` (Duo, `hF : IsFrame`, not over up to `T`).  *Low* is `hH : Low` with the bound `H`.  *Rest* is `still` (all targets are the places at `s₀`), `st : s₀ ≤ t`, `JK` (`Indoors` and
`LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Sizes* is `hN`, `hJ` (`N`, `J` large for `H`, `κ`, `δ / α`).  *Half* is `F : Flow`, `three` (a third follower beside the nearest), `nn` (no target of the leader outside).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`sameLowLeft_level`** | Open, `n8 : 8 ≤ n`, Low, `hN`, `hE` (`N + 3` epochs from `t` to `T`), Rest, `S : HomeState`, `ne : a ≠ col g`, `Q : NextState`, `c3 : 3 ≤ κ` | PROVED here: `NextLevel` at `t` |
| **`sameLowLeft_over`** | Duo, `n8 : 8 ≤ n`, `hF`, Low, Sizes, `c3 : 3 ≤ κ`, `K : RestRooted` at `s`, `h : SameLowLeft` from `s`, `leftEpochs + (N + 3)` epochs from `s` | PROVED here, over time: over |
| **`over_or_sameLowLeft`** | Duo, `n8 : n = 8`, `hF`, Low, Sizes (with `H + 1`), `K : RestRooted` at `s`, `W : HomeLed`, `c3 : 3 ≤ κ`, `sameLowEpochs` epochs from `s` | PROVED here, over time: over, or `LeaderLeft`, or `HomeRayLeft`; the last two are OPEN |
| **`sameLowLeft_spot`** | Half, `hq`, `qν` (`q` is a follower of the half, not `ν`), `h0`, `h1`, `xu`, `ut` (`s₀ ≤ x < t`, `x ≤ u ≤ t`), `hc` (a call of `q` at `x`) | PROVED here, numbers |
| **`sameLowLeft_floor`** | Half, `st`, `old` (`ν` is pending), `hg`, `gν` (`g` is a follower of the half, not `ν`), `low` (`g` is lower at `t` than at `s₀`) | PROVED here, numbers |
| `sameLowLeft_cut` | `F : Flow`, `ut : u ≤ t` | PROVED here, numbers |
| `LeaderLeft` (item 2) | | OPEN |

No search and no simulation was made for this file; everything is a proof.  The first step of `sameLowLeft_spot` (the first call beside `ν`) is as in `sameApart_floor` of task 8046 and `sameLow_gone` of task 8067, whose statements are for a pending follower and for one
signal point.  The way from the rest to the first last step in `sameLowLeft_over` is as in `sameLow_of_apart` of task 8067, which keeps the second case as a residual.  No run is repeated.

## Not covered here

* **`LeaderLeft`** (item 2): no attempt is made here.
* **`HomeRayLeft`**: the states of both cases with `NextLevel` go there or are over in time (task 7931).  So it is not proved that C1 in the class `HomeLed` is over; `CallRayLeft` and the later forms are of other tasks.
* **Whether an admitted run reaches the second case with `NextState`**, and so with `NextLevel`: neither shown nor excluded.  The run `second_reached` of task 7909 is in the second case, but `NextState` fails there.
* `sameLowLeft_level` at other times than the first last step after a rest, or in a run that is over: a state with `NextState` and without `NextLevel` is not excluded there.
* Two colours only (`κ ≤ 2`) at C1; `Bunch`; the floor for the exception of `Floors` (task 7909) outside `NextState`.
* `over_or_sameLowLeft` is for `n = 8` only; `n ≥ 10` needs the state `HomeState` there.
* Two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightSameLowLeft

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastManyStates (same_point)
open SevenLastHueLast (spots)
open SevenLastManyEightSameApart (sameApart_floor)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν g q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x u : ℕ} {z' : ℝ}

/-- The events of one half up to an earlier time. -/
theorem sameLowLeft_cut (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (ut : u ≤ t) : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ u :=
  ⟨F.fan, F.sg, F.sub, F.mem, F.min, fun w a b => F.sink w a (b.trans ut), fun w a b => F.fall w a (b.trans_le ut), F.root, fun w a b => F.foll w a (b.trans_le ut), fun w a b => F.lead w a (b.trans_le ut),
    fun w a b => F.half w a (b.trans ut)⟩

/-- **From a call of a follower `q` beside the nearest one `ν` on**, the leader is at most `1/3` under the level for which `ν` is on its row; and if it is at a signal point of `ν`, for any rank and a level `L`, then `L` is not under this level. -/
theorem sameLowLeft_spot (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (hq : q ∈ H) (qν : q ≠ ν)
    (h0 : s₀ ≤ x) (h1 : x < t) (xu : x ≤ u) (ut : u ≤ t) (hc : Cal H ρ κ M C S q (y x) (P x) (v x) z') :
    y u ν + ρ ν - 1 / 3 ≤ v u ∧ ∀ (L : ℝ) (k : ℕ), 1 ≤ k → k ≤ M → P u = C ν k → v u = L - S ν k → y u ν + ρ ν ≤ L := by
  -- the first call of a follower beside `ν`
  have hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ ν ∧ ∃ z', Cal H ρ κ M C S f (y x) (P x) (v x) z' := ⟨x, h0, h1, q, hq, qν, z', hc⟩
  have first : Nat.find hex ≤ x := Nat.find_min' hex ⟨h0, h1, q, hq, qν, z', hc⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, z₀, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, _, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before first
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := id hc₀
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  rcases (spots F three nn hf₀ f0ν x0 x1 hc₀ rest k1 k2 e1 e2 oth (near ν F.mem (F.min f₀ hf₀ f0ν)) u (first.trans xu) ut).1 with ⟨h, h2, h3, -, h5⟩ | ⟨g, hg, h2, h3⟩ | ⟨h2, h3, h4⟩
  · refine ⟨by nlinarith [sq_nonneg (P u)], fun L k i1 i2 i3 i4 => ?_⟩
    obtain ⟨c0, c1, c2⟩ := F.sg.pos ν F.mem k i1 i2
    rw [i3] at h5
    have : h < S ν k := by nlinarith
    linarith
  · refine ⟨by linarith [(F.sg.nums hg).2.2.1], fun L k i1 i2 i3 i4 => ?_⟩
    rw [i3, (F.sg.own g hg).1] at h2
    obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg F.mem hg i1 i2 (F.sg.rk1 g hg) (F.sg.rkM g hg) h2
    rw [(F.sg.own ν F.mem).2] at h3
    linarith
  · have h6 := F.sg.third hf₀ k1 k2
    refine ⟨by linarith, fun L k i1 i2 i3 i4 => ?_⟩
    rw [i3, e1] at h2
    exact absurd (same_point F.fan F.sg F.mem hf₀ i1 i2 k1 k2 h2).1.symm f0ν

/-- **The floor for the nearest follower `ν`, if another follower `g` was called**: `sameApart_floor` of task 8046, where `g` need not be pending at `t`; it is only lower than at the rest `s₀`. -/
theorem sameLowLeft_floor (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (st : s₀ ≤ t) (old : z t ν < y t ν)
    (hg : g ∈ H) (gν : g ≠ ν) (low : y t g < y s₀ g) : y t ν + ρ ν ≤ z t ν + (M + 1 / 2) := by
  obtain ⟨w, w0, w1, hw⟩ : ∃ w, s₀ ≤ w ∧ w ≤ t ∧ z w g < y w g := by
    by_contra hno
    push Not at hno
    have key : ∀ w, s₀ ≤ w → w ≤ t → y w g = y s₀ g := by
      intro w h
      induction w, h using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ w h ih =>
        intro h1
        have h2 := F.fall w h (by omega) g hg
        have h3 := hno w h (by omega)
        rw [← ih (by omega)]
        linarith [h2.1, h2.2]
    exact low.ne (key t st le_rfl)
  obtain ⟨x, h0, h1, hc, h4⟩ := F.last F.mem st le_rfl old
  obtain ⟨x₂, i0, i1, hc₂, -⟩ := F.last hg w0 w1 hw
  rcases Nat.lt_or_ge x w with hx | hx
  · have e := h4 w hx w1
    have fall := F.anti F.mem w0 w1 le_rfl
    have := sameApart_floor (sameLowLeft_cut F w1) three (fun u a b => nn u a (b.trans w1)) w0 F.mem (by rw [e]; linarith) (.inr ⟨g, hg, gν, hw⟩)
    rw [e] at this
    linarith
  · obtain ⟨L, k, k1, k2, e1, e2, -, -, -, zq⟩ := id hc
    have h5 := (sameLowLeft_spot F three nn hg gν i0 (by omega) (i1.le.trans hx) h1.le hc₂).2 L k k1 k2 e1 e2
    have fall := F.anti F.mem h0 h1.le le_rfl
    have kM : (k : ℝ) ≤ M := by exact_mod_cast k2
    linarith

end numbers

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of)
open SevenLastManyHuesSmall (rung_of_call)
open SevenLastHueLast (call_sees)
open SevenLastManyLeader (LeaderLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLastPending (leftEpochs)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLoosePending (team_le)
open SevenLastManyEightCast (IsFol)
open SevenLastManyEightTwoWear (HomeLed HomeState apart in_half)
open SevenLastManyEightHomeNext (NextState NextLevel HomeRayLeft)
open SevenLastManyEightHomeState (half_floor two_rest under_call)
open SevenLastManyEightSameMeets
open SevenLastManyEightSameApart
open SevenLastManyEightSameLow

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T T' N J : ℕ} {H X : ℝ}

/-! ## 2. The second case gives `NextLevel` -/

/-- **In the second case `NextState` gives `NextLevel`**, at the first last step `t` after a rest `s₀` of an open run, every even `n ≥ 8`: `a` is the last colour, and all pending targets are on its row `Y`. -/
theorem sameLowLeft_level (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (S : HomeState r α c b b' l l' g a X t) (ne : a ≠ w.1.col g) (Q : NextState r α c l l' g a X t) (c3 : 3 ≤ (palette w.1.col).card) : NextLevel r α c l l' g a X t := by
  obtain ⟨⟨cl, cl'⟩, resting, meets, -⟩ := Q ne
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨ν', S₂⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨n1, m1, -⟩ := half_floor D S₁ tm₀ tm st sink X
  obtain ⟨n2, m2, -⟩ := half_floor D S₂ tm₀ tm st sink X
  have hs : ∀ {γ i}, i ∈ halfOf (plc r α c t) γ → i ∈ halfOf (plc r α c s₀) γ := fun {γ i} => by rw [same_half tm₀ tm, mem_half]; exact id
  have fo : ∀ {γ i}, i ∈ halfOf (plc r α c t) γ → Foll w.1.n (plc r α c t i).1 := fun hi => (mem_half.1 hi).1
  have inn : ∀ {γ i}, i ∈ halfOf (plc r α c t) γ → ∀ u, Inner w.1.n (plc r α c u i).1 := fun {γ i} hi u => D.inner u (SevenLooseHalt.inner_of tm (fo hi))
  have ng : ∀ {i}, i ∈ halfOf (plc r α c t) b' → i ≠ g := fun h h' => apart D tm S.half h h'.symm
  -- colours, ranks and rows
  have mem : ∀ i, w.1.col i ∈ palette w.1.col := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ma : a ∈ palette w.1.col := cl ▸ mem l
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ma
  have sep : ∀ i, w.1.col i ≠ a → (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a ∨ (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := fun i hi => by
    rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col i)) (rk (palette w.1.col) a) with h | h | h
    · exact .inl (by exact_mod_cast h)
    · exact absurd (rk_inj (mem i) ma h) hi
    · exact .inr (by exact_mod_cast h)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  have eY : Y = X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) := hY
  have bel : ∀ i, below w.1.col i = (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2 := fun i => rfl
  have rb : ∀ i, 3 / 2 ≤ below w.1.col i := fun i => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem i)
    rw [bel]; linarith
  have places : ∀ i, i ≠ g → Foll w.1.n (plc r α c t i).1 → X - below w.1.col i - 1 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - below w.1.col i := fun i ig hi =>
    sameMeets_places D S ig (SevenLooseHalt.inner_of tm hi)
  have own : Y - 1 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ Y := by
    have := S.own
    rw [← hY] at this
    exact ⟨by linarith [this.1], this.2⟩
  rw [← hY] at resting meets
  -- who rests
  obtain ⟨-, -, k, hk, kg, rk'⟩ := S.cases.resolve_left fun h => ne h.1
  obtain ⟨f, hf, rf, k', hk', near'⟩ := S.some
  obtain ⟨ck, yk⟩ := resting k kg (inn hk t) rk'
  have pend : ∀ i, Foll w.1.n (plc r α c t i).1 → i ≠ g → i ≠ k → i ≠ f → tgt r α c t i ≠ plc r α c t i := fun i hi ig ik jf ri =>
    two_rest D tm S ⟨hi, ig, ri⟩ ⟨fo hk, kg, rk'⟩ ⟨fo hf, ng hf, rf⟩ ik jf (apart D tm hk hf) fun q h => in_half D h
  have lo : ∀ i, Foll w.1.n (plc r α c t i).1 → i ≠ g → tgt r α c t i ≠ plc r α c t i → (tgt r α c t i).2 < (plc r α c t i).2 := fun i hi ig old => S.olds i ig hi old
  have top : ∀ i, i ≠ g → Foll w.1.n (plc r α c t i).1 → (tgt r α c t i).2 ≤ Y := fun i ig hi => by
    obtain ⟨y, h1 | h1, h2, -⟩ := meets i ig (SevenLooseHalt.inner_of tm hi)
    · exact h2.trans h1.le
    · have := rb i
      rw [bel] at this
      linarith
  -- in the other half the nearest follower and another one, `j`, are pending
  have ν'f : ν' ≠ f := fun h => by
    by_cases h1 : k' = ν'
    · rw [h1, h] at near'; exact lt_irrefl _ near'
    · have h2 := m2 k' hk' h1
      rw [h] at h2; exact lt_asymm near' h2
  obtain ⟨j, hj, jν, jf⟩ : ∃ j ∈ halfOf (plc r α c t) b', j ≠ ν' ∧ j ≠ f := by
    obtain ⟨i, j, ⟨hi, hj⟩, ij, iν, jν⟩ := sameApart_others D tm n8 (D.lead' t).1 ν'
    by_cases h : i = f
    · exact ⟨j, hj, jν, fun h' => ij (h.trans h'.symm)⟩
    · exact ⟨i, hi, iν, h⟩
  have oj := pend j (fo hj) (ng hj) (fun h => apart D tm hk hj h.symm) jf
  have oν' := pend ν' (fo n2) (ng n2) (fun h => apart D tm hk n2 h.symm) ν'f
  have floor' : ∀ i ∈ halfOf (plc r α c t) b', tgt r α c t i ≠ plc r α c t i → (plc r α c t ν').2 + below w.1.col ν' ≤ (tgt r α c t i).2 + ((palette w.1.col).card + 1 / 2) := fun i hi old => by
    have h1 := sameApart_half D S₂ tm₀ tm st sink X hi old (by
      by_cases h : i = ν'
      · exact .inr ⟨j, hj, jν, oj⟩
      · exact .inl h)
    have h2 : gap w.1.col (plc r α c t) X ν' = (plc r α c t ν').2 - (X - below w.1.col ν') := rfl
    rw [h2] at h1; linarith
  -- the last call of `j`
  obtain ⟨x₁, i0, i1, call₁, e₁⟩ := sameLow_last D S₂ st (hs hj) (inn hj) (lo j (fo hj) (ng hj) oj)
  obtain ⟨L₁, k₁, -, k1, -, -, n₁, land₁, P₁, -, see₁⟩ := call_sees O n8 tT S₁ S₂ i0 i1 (fun v h1 h2 => (JK v h1 h2).1) (hs hj) call₁
  have n₁ := n₁ jν
  have k1 : (k₁ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k1
  rw [e₁] at land₁
  have ge₁ : (plc r α c t ν').2 + below w.1.col ν' ≤ L₁ := by
    have : (plc r α c t ν').2 ≤ (plc r α c x₁ ν').2 := S₂.flow.anti S₂.flow.mem i0 i1.le le_rfl
    linarith
  have ge₁' : X - 1 / 4 ≤ L₁ := by linarith [(places ν' (ng n2) (fo n2)).1]
  -- the leader of the other half from this call on
  have spot := fun u (h1 : x₁ ≤ u) (h2 : u ≤ t) => sameLowLeft_spot S₂.flow S₂.three S₂.nn (hs hj) jν i0 i1 h1 h2 (rung_of_call D S₂ (hs hj) i0 i1 call₁)
  have high : ∀ u, x₁ ≤ u → u ≤ t → (plc r α c t ν').2 + below w.1.col ν' - 1 / 3 ≤ (plc r α c u l').2 := fun u h1 h2 => by
    have h3 : (plc r α c u ν').2 + below w.1.col ν' - 1 / 3 ≤ (plc r α c u l').2 := (spot u h1 h2).1
    have h4 : (plc r α c t ν').2 ≤ (plc r α c u ν').2 := S₂.flow.anti S₂.flow.mem (i0.trans h1) h2 le_rfl
    linarith
  have falls : ∀ {i}, i ∈ halfOf (plc r α c t) b → ∀ {u u'}, s₀ ≤ u → u ≤ u' → u' ≤ t → (plc r α c u' i).2 ≤ (plc r α c u i).2 := fun {i} hi {u u'} h0 h1 h2 => S₁.flow.anti (hs hi) h0 h1 h2
  -- a pending follower of the half of `g`: its last call, and what this call sees of the other half
  have calls : ∀ q ∈ halfOf (plc r α c t) b, q ≠ g → tgt r α c t q ≠ plc r α c t q → ∃ x₃ L₃, s₀ ≤ x₃ ∧ x₃ < t ∧ SevenLooseCut.Called r α c x₃ q ∧ (tgt r α c (x₃ + 1) q).2 = (tgt r α c t q).2 ∧ L₃ - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t q).2 ∧
      (∀ i ∈ halfOf (plc r α c t) b, i ≠ q → (plc r α c x₃ i).2 = L₃ ∨ (plc r α c x₃ i).2 = L₃ - below w.1.col i) ∧ (q ≠ ν → (plc r α c x₃ ν).2 = L₃ - below w.1.col ν) ∧ (plc r α c x₃ l').2 ≤ L₃ ∧
      ((plc r α c x₃ ν').2 = L₃ ∨ (plc r α c x₃ ν').2 = L₃ - below w.1.col ν' ∨ (x₁ ≤ x₃ → (plc r α c x₃ ν').2 + below w.1.col ν' ≤ L₃)) := fun q hq qg old => by
    obtain ⟨x₃, j0, j1, call₃, e₃⟩ := sameLow_last D S₁ st (hs hq) (inn hq) (lo q (fo hq) qg old)
    obtain ⟨L₃, k₃, -, k3, -, oth, n₃, land₃, P₃, u₃, see₃⟩ := call_sees O.symm n8 tT S₂ S₁ j0 j1 (fun v h1 h2 => (JK v h1 h2).1.symm) (hs hq) call₃
    have k3 : (k₃ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k3
    rw [e₃] at land₃
    obtain ⟨A0, d0, -, -⟩ := S₂.flow.sg.nums S₂.flow.mem
    refine ⟨x₃, L₃, j0, j1, call₃, e₃, by linarith, fun i hi iq => oth i (hs hi) iq, n₃, ?_, ?_⟩
    · have := mul_nonneg P₃ (div_pos d0 A0).le
      linarith
    · rcases see₃ ν' S₂.flow.mem with h | h | ⟨-, -, h1, h2, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr fun h3 => ?_)
        rw [(S₂.flow.sg.own ν' S₂.flow.mem).1] at h1
        rw [(S₂.flow.sg.own ν' S₂.flow.mem).2] at h2
        exact (spot x₃ h3 j1.le).2 L₃ _ (S₂.flow.sg.rk1 ν' S₂.flow.mem) (S₂.flow.sg.rkM ν' S₂.flow.mem) h1 h2
  -- **`a` is the last colour**
  have hκ : (rk (palette w.1.col) a : ℝ) = (palette w.1.col).card := by
    by_contra hne
    obtain ⟨z, hz, zg⟩ : ∃ z, rk (palette w.1.col) (w.1.col z) = (palette w.1.col).card ∧ z ≠ g := by
      obtain ⟨z, hz⟩ := sameMeets_top w g
      by_cases zg : z = g
      · obtain ⟨z₂, h1, h2⟩ := w.2.2.2 z
        exact ⟨z₂, by rw [h2]; exact hz, fun h => h1 (h.trans zg.symm)⟩
      · exact ⟨z, hz, zg⟩
    have za : w.1.col z ≠ a := fun h => hne (by rw [← h]; exact_mod_cast hz)
    have hz' : (rk (palette w.1.col) (w.1.col z) : ℝ) = (palette w.1.col).card := by exact_mod_cast hz
    have az : (rk (palette w.1.col) a : ℝ) + 1 ≤ (palette w.1.col).card := by
      rcases sep z za with h | h
      · have : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        linarith
      · linarith
    have iz : Inner w.1.n (plc r α c t z).1 := D.inner t (show IsFol r α c z from fun β hβ hw => by
      rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
      · exact za (h ▸ cl)
      · exact za (h ▸ cl'))
    have oz : tgt r α c t z ≠ plc r α c t z := fun h => za (resting z zg iz h).1
    have bz : below w.1.col z = (palette w.1.col).card + 1 / 2 := by rw [bel, hz']
    -- its target is on its row under `Y`
    have tz : (tgt r α c t z).2 ≤ Y - ((palette w.1.col).card + 1 / 2) := by
      obtain ⟨y, h1 | h1, h2, h3⟩ := meets z zg iz
      · have := (places z zg iz.foll).2
        linarith
      · rw [hz'] at h1; linarith
    rcases in_half D iz.foll with hzb | hzb
    swap
    · linarith [floor' z hzb oz, (places ν' (ng n2) (fo n2)).1]
    obtain ⟨x₃, L₃, j0, j1, call₃, e₃, land₃, oth, n₃, low₃, -⟩ := calls z hzb zg oz
    have le₃ : L₃ ≤ Y := by linarith
    have kz : k ≠ z := fun h => za (by rw [← h]; exact ck)
    have gz : g ≠ z := fun h => zg h.symm
    -- a call of `z` has the level `Y`
    have lev : ∀ L, L ≤ Y → ((plc r α c x₃ k).2 = L ∨ (plc r α c x₃ k).2 = L - below w.1.col k) → L = Y ∧ (plc r α c x₃ k).2 = Y := fun L h1 h2 => by
      have h3 := falls hk j0 j1.le le_rfl
      rw [yk] at h3
      rcases h2 with h2 | h2
      · have : L = Y := by linarith
        exact ⟨this, h2.trans this⟩
      · linarith [rb k]
    obtain ⟨eL₃, yk₃⟩ := lev L₃ le₃ (oth k hk kz)
    have zν : z = ν := by
      by_contra h
      have h1 := n₃ h
      have h2 := falls n1 j0 j1.le le_rfl
      by_cases νg : ν = g
      · rw [νg] at h1 h2; linarith [rb g, own.1]
      · linarith [(places ν νg (fo n1)).1, rb ν]
    rcases Nat.lt_or_ge x₃ x₁ with hx | hx
    swap
    · linarith [high x₃ hx j1.le, (places ν' (ng n2) (fo n2)).1]
    -- the call of `j` is later: it sees `g` only if the leader is at the signal point of `g`
    obtain ⟨L, k₄, k3, k4, -, e4, oth₄, -, yz, zq⟩ := rung_of_call D S₁ (hs hzb) j0 j1 call₃
    obtain ⟨-, s4, -⟩ := S₁.flow.sg.pos z (hs hzb) k₄ k3 k4
    have k4 : (k₄ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k4
    rw [e₃] at zq
    obtain ⟨eL, -⟩ := lev L (by linarith) (oth₄ k (hs hk) kz)
    have uc := under_call S₁.flow (Y := Y) j0 (by show (plc r α c x₃ l).2 ≤ Y; linarith) (fun i hi => by
      show (plc r α c x₃ i).2 ≤ Y
      by_cases h : i = z
      · rw [h, ← eL]; exact yz
      · rcases oth₄ i hi h with h | h
        · exact (h.trans eL).le
        · have h : (plc r α c x₃ i).2 = L - below w.1.col i := h
          linarith [rb i]) hx.le i1.le
    have vl : (plc r α c x₁ l).2 ≤ Y + 2 / 3 := by
      rcases uc with ⟨h, -⟩ | ⟨X', h, -, h', -⟩
      · have h : (plc r α c x₁ l).2 ≤ Y + 1 / 3 := h
        linarith
      · exact h'.trans h
    have yg₃ : (plc r α c x₃ g).2 ≤ Y := by
      rcases oth g S.half gz with h | h
      · linarith
      · linarith [rb g]
    have yg₁ := falls S.half j0 hx.le i1.le
    have yg₁' := falls S.half i0 i1.le le_rfl
    have yk₁ := falls hk j0 hx.le i1.le
    have yk₁' := falls hk i0 i1.le le_rfl
    have bk : below w.1.col k = (rk (palette w.1.col) a : ℝ) + 1 / 2 := by rw [bel, ck]
    have le₁ : L₁ ≤ X := by
      rcases see₁ k (hs hk) with h | h | ⟨h, -⟩
      · have h : (plc r α c x₁ k).2 = L₁ := h
        linarith
      · have h : (plc r α c x₁ k).2 = L₁ - below w.1.col k := h
        linarith
      · have h : L₁ - below w.1.col k ≤ (plc r α c x₁ k).2 := h
        linarith
    rcases see₁ g (hs S.half) with h | h | ⟨-, -, -, h, -⟩
    · have h : (plc r α c x₁ g).2 = L₁ := h
      linarith
    · have h : (plc r α c x₁ g).2 = L₁ - below w.1.col g := h
      rw [bel] at h
      rcases sep g ne.symm with h1 | h1 <;> linarith [own.1]
    · have h1 := (S₁.flow.sg.nums (hs S.half)).2.2.1
      linarith
  -- **the other half**: `ν'` is on its row, `j` was called for the level `X`, and all targets are `Y`
  have eY' : Y = X - ((palette w.1.col).card + 1 / 2) := by rw [eY, hκ]
  have ν'a : w.1.col ν' ≠ a := fun h => by
    have h1 := floor' ν' n2 oν'
    rw [bel, h, hκ] at h1
    linarith [lo ν' (fo n2) (ng n2) oν']
  have yν' : (plc r α c t ν').2 = X - below w.1.col ν' := (S.rows' ν' n2).resolve_right fun h => ν'a (h.2.1.trans cl')
  have eL₁ : L₁ = X := le_antisymm (by linarith [top j (ng hj) (fo hj)]) (by linarith)
  have yν₁ : ∀ u, x₁ ≤ u → u ≤ t → (plc r α c u ν').2 = X - below w.1.col ν' := fun u h1 h2 => by
    have h3 : (plc r α c u ν').2 ≤ (plc r α c x₁ ν').2 := S₂.flow.anti S₂.flow.mem i0 h1 h2
    have h4 : (plc r α c t ν').2 ≤ (plc r α c u ν').2 := S₂.flow.anti S₂.flow.mem (i0.trans h1) h2 le_rfl
    linarith
  -- **`g` was on its row for `X`, or higher**, so it was called too
  have rg : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := (sep g ne.symm).resolve_right fun h => by
    have : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    linarith
  have yg : X - below w.1.col g ≤ (plc r α c x₁ g).2 := by
    rcases see₁ g (hs S.half) with h | h | ⟨h, -⟩
    · have h : (plc r α c x₁ g).2 = L₁ := h
      linarith [rb g]
    · have h : (plc r α c x₁ g).2 = L₁ - below w.1.col g := h
      linarith
    · have h : L₁ - below w.1.col g ≤ (plc r α c x₁ g).2 := h
      linarith
  have bg := bel g
  -- **all pending targets are `Y`**
  have aim : ∀ q, q ≠ g → Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q → Y ≤ (tgt r α c t q).2 := fun q qg hq old => by
    rcases in_half D hq with hqb | hqb
    swap
    · linarith [floor' q hqb old]
    by_cases qν : q = ν
    · subst qν
      have h1 : (plc r α c t q).2 + below w.1.col q ≤ (tgt r α c t q).2 + ((palette w.1.col).card + 1 / 2) :=
        sameLowLeft_floor S₁.flow S₁.three S₁.nn st (lo q hq qg old) (hs S.half) (Ne.symm qg) (by
          show (plc r α c t g).2 < (plc r α c s₀ g).2
          linarith [falls S.half le_rfl i0 i1.le, own.2])
      have h2 : (plc r α c t q).2 = X - below w.1.col q := S.rows q hqb qg
      linarith
    obtain ⟨x₃, L₃, j0, j1, -, -, land₃, -, n₃, low₃, see₃⟩ := calls q hqb qg old
    have n₃ := n₃ qν
    suffices X ≤ L₃ by linarith
    by_cases νg : ν = g
    swap
    · have h1 : (plc r α c t ν).2 = X - below w.1.col ν := S.rows ν n1 νg
      linarith [falls n1 j0 j1.le le_rfl]
    rw [νg] at n₃
    rcases Nat.lt_or_ge x₃ x₁ with hx | hx
    · linarith [falls S.half j0 hx.le i1.le]
    · have h1 := yν₁ x₃ hx j1.le
      rcases see₃ with h | h | h
      · linarith [high x₃ hx j1.le, rb ν']
      · linarith
      · linarith [h hx]
  refine ⟨c3, ⟨cl, cl'⟩, fun q hq => ⟨fun qa => ⟨?_, fun qg => ?_⟩, fun _ qg => ?_⟩⟩
  · rcases sep q qa with h | h
    · have : (rk (palette w.1.col) (w.1.col q) : ℝ) < rk (palette w.1.col) a := by linarith
      exact_mod_cast this
    · have : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      linarith
  · rw [← hY]
    exact le_antisymm (top q qg hq.foll) (aim q qg hq.foll fun h => qa (resting q qg hq h).1)
  · rw [← hY]
    by_cases h : tgt r α c t q = plc r α c t q
    · rw [h, (resting q qg hq h).2]; linarith
    · linarith [aim q qg hq.foll h]

/-! ## 3. `SameLowLeft` is over in time -/

/-- **From a rest, every even `n ≥ 8`: from `SameLowLeft` the start is over in time.**  In an open run its state at the first last step has `NextLevel` by `sameLowLeft_level`, and the residual says that it has not.  The way from the rest to this step is the one of
`SevenLastManyTrue.over_or_left_root`, as in `sameLow_of_apart` of task 8067. -/
theorem sameLowLeft_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (c3 : 3 ≤ (palette w.1.col).card) (K : RestRooted r α c b b' l l' s)
    (h : SameLowLeft r α c b b' l l' s T') (hE : r.EpochsBetween (leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 2 + 1)) s T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  -- the number of epochs is large, and Lean must not compute it
  generalize leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t₁, t0, tT, hL, first, -, way⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans (epochs_le hE₂), h⟩
  obtain ⟨t, st, tT', hL', first', home, g, a, X, call, V, c1, cases⟩ := h
  -- both speak of one time
  obtain rfl : t₁ = t := by
    rcases lt_trichotomy t₁ t with h5 | h5 | h5
    · rcases Nat.lt_or_ge t₁ s with h6 | h6
      · exact absurd hL (h4 t₁ t0 h6)
      · exact absurd hL (first' t₁ h6 h5)
    · exact h5
    · exact absurd hL' (first t (s1.trans (h1.trans st)) h5)
  have JK : ∀ v, s₀ ≤ v → v ≤ t₁ → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v := fun v h5 h6 => by
    rcases way with h7 | ⟨β, p, h7, h8⟩ | ⟨-, h7, -⟩
    · exact absurd ⟨g, call, fun β p hp => (home β p hp).1⟩ h7
    · exact absurd (home β p h7).2 h8
    · exact h7 v (s1.trans h5) h6
  have first₀ : ∀ v, s₀ ≤ v → v < t₁ → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans h5) h6
  have hE₃ := epochs_earlier tT hE₂
  rcases cases with ⟨S, -, q1, q2, q3⟩ | ⟨S, -, q1, q2, q3⟩
  · exact q2 (sameLowLeft_level O n8 hH hN hE₃ t0 still JK first₀ S q3 q1.1.1 c3)
  · exact q2 (sameLowLeft_level O.symm n8 hH.symm hN hE₃ t0 still (fun v h5 h6 => ⟨(JK v h5 h6).1.symm, (JK v h5 h6).2.symm⟩) first₀ S q3 q1.1.1 c3)

/-- **From a rest, eight robots, the class `HomeLed`, three colours or more**: the start is over in time, or `LeaderLeft`, or `HomeRayLeft`.  The epochs are those of `over_or_sameLow`. -/
theorem over_or_sameLowLeft (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (sameLowEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  rcases over_or_sameLow D n8 hF hH hN hJ K W c3 hE with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨T₁, h1, h2⟩ := epochs_add _ hE
    obtain ⟨u, h3, h4⟩ := sameLowLeft_over D n8.ge hF hH (by linarith) (by linarith) c3 K h h1
    exact .inl ⟨u, h3.trans (epochs_le h2), h4⟩
  · exact .inr (.inr h)

end SevenLastManyEightSameLowLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
