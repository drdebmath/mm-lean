module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutEightFlat

@[expose] public section

/-!
# Even teams, case B with both leaders home: `Flat` is not reached if the old targets of `F` are not all low

Hub task 8032, after 8011 (`SevenLastHomeOutEightFlat.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatRest`, item (1) of the brief: some of the `Strayed` states that were left are over in time; the rest is open.

**The question.**  In `HalfWrong` the leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target (one from an earlier look) is wrong.  `Strayed` for a set `F` with `|F| + 6 ≤ n`: the robots of `F` are followers on their own rows
under `H`, each with a target at least `1/2` and less than `3/2` below it, and the leader of its half has another colour.  8011 ends the start with `Kin` or `Sole`.  Without them it ends the start or reaches `Flat`, all followers level at `H - 5/2`, with both leaders on the
home line to this height (`Homeline`).  What follows this state was open, and still is; here we show for more states that it is not reached.

## Results

1. **`over_of_flatRestShallow`**: a `Strayed` state is over in time if some target of `F` is above `H - 9/4`, or if two targets of `F` are above `H - 5/2` (`FlatRestShallow`).
2. **The smaller residual** (`over_or_flatRestDeep`): `HalfWrong` with two colours is over in time or `FlatRestDeep`, a condition on one state.  It is contained in `FlatRest` (`FlatRestDeep.old`), and what it takes out is over in time.  `over_or_homeFlatRestDeep` is the same
   for case B with both leaders home.
3. **What is left of `Strayed`** (`FlatRestDeep.targets`): `F` is the set of *all* followers of the first colour, at least two; both leaders and all other followers have the second colour; every target of `F` is above `H - 3` and at most at `H - 9/4`, and at most one is above
   `H - 5/2`.  The case that all these targets are exactly at `H - 5/2`, the row of the second colour, is one of them.

## Why

* **The first colour is in `F`** (`flatRest_first`).  Without `Kin` and `Sole` both leaders have the second colour.  The leader of the half of a robot of `F` has another colour than this robot, so the robot has the first; and no follower outside `F` has it.
* **After the fall only the fallen robot can change its target** (`flatRest_frozen`).  Let `f` be the robot of `F` that has left its row.  Every other follower that looks stays (`flat_still` of 8011), so the other robots of `F` keep their old targets for good, whether they have
  left their rows or not.
* **One such target above `H - 5/2` is enough.**  This robot comes from its row `H - 3/2`, so it stays above `H - 5/2`.  A `Homeline` needs all followers at `H - 5/2`.  So there is none, and `flat_ends` of 8011 ends the start.  Of two robots of `F` one is not `f`.
* **`f` keeps its target too if it is above `H - 9/4`** (`flatRest_still`, `flatRest_kept`).  Let `f` look at its target, with another robot `g` of `F` and a mark `k` (a resting follower of the second colour).
  In a final phase a follower is at most `1/4` from its row.  For `f` this gives a level above `H`.  Then `k` and `g` are both off their rows, but two followers off their rows have one colour.
  In a service `g` bounds the level from above and `k` from below, so it is `H`.  A signal for `f` then has the level `H` and, since the way of the leader is in the disc about its end, the right rank (`InDisc.right`).  This is the first row, which is above `f`, and a signal never sends a
  follower up.

## Status

The names of hypotheses are those of 8011.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, `halfWrongEpochs J N` epochs from the state to `T`.  *Team*: `h : Team` for the places.  *Even*: `ho`.  *Slid*: `S : Slid` for places and targets.  *No wait*: `hW`, no complete break.  *Off line*: `hN`, no
`Homeline`.  *Turn*: `hT`, one look with its new target.  *Ranks*: `rf`, `rg`: `f` and another follower `g ≠ f` have the first colour; `rM`: the marks have the second; `gp`: `g` is not above its row.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_flatRestShallow`** | Duo, Two, Frame, Low, Sizes, Epochs; `A : HalfAway` at `s`; `L : Strayed` for `F` at `s`; `K : FlatRestShallow` for `F` at `s` | PROVED: over by `T` |
| **`over_or_flatRestDeep`** | Duo, Two, Frame, Low, Sizes, Epochs; `HalfWrong` at `t` | PROVED: over by `T`, or `FlatRestDeep` at `t` |
| `over_or_homeFlatRestDeep` | Duo, `n ≥ 8`, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatRestDeep` for one of the leaders |
| `FlatRestDeep.old`; `FlatRestStep.flatStep`; `HomeFlatRestDeep.homeFlatRest` | the smaller residual | PROVED: containment |
| `FlatRestDeep.targets` | `FlatRestDeep` at `t`, Duo, Two; `Strayed` for `F` at `t` | PROVED: what is left of `Strayed` |
| `flatRest_first` | Duo, Two; `Strayed` for `F`; `hK`, `hS`: neither `Kin` nor `Sole`; a follower `j` | PROVED, one state: `j ∈ F` if and only if it has the first colour |
| `flatRest_frozen` | Slid, Open, `ht`, Two, Off line; a follower `j ≠ f` | PROVED, one event: the target of `j` is kept |
| `flatRest_kept` | Slid, Open, `ht`, `n ≥ 8`, Two, Off line, Ranks; `lo`: the target of `f` is above `H - 9/4` | PROVED, one event: the target of `f` is kept |
| `flatRest_still` | Slid, Team, Even, `n ≥ 8`, Two, Off line, No wait, Ranks, Turn for `f`; `lo`, `hi`: `f` is above `H - 9/4` and at most at `H - 2` | PROVED, one look: `f` stays |
| `flatRest_hold` | `Strayed` for `F`, Duo, a robot of `F` | PROVED, one event: its target is kept |
| `flatRest_height` | Duo | PROVED: helper |
| `FlatRestShallow`, `FlatRestDeep`, `FlatRestStep`, `HomeFlatRestDeep` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted, all in `FlatRestDeep`:

* **The rest of item (1)**: the `Strayed` states of `FlatRestDeep.targets`, so all targets of `F` in `(H - 3, H - 9/4]` and at most one of them above `H - 5/2`.  For them only `over_or_homeline` of 8011 is proved.  What follows a `Flat` state with both leaders on the home line is
  open, also whether such a state occurs.
* **More than `n - 6` wrong targets**, for example three or more for `n = 8` (item (2) of the brief, not touched).
* **A wrong target of a follower that is not on its own row**: it is on `H`, or between `H` and its row, or below its row (item (3), not touched).
* **Another depth**: a target above the place, or less than `1/2` below it, or `3/2` or more below it (item (3), not touched).
* **The leader of its half has its colour**.
* **The leader `l` with a wrong target**, for example straight up from its end.
* **Which of these cases, and which states of `Strayed`, occur** in an admitted run: no run is given.  So it is not proved that `FlatRestDeep` is strictly smaller than `FlatRest`, only that it is contained in it and that the difference is over in time.
* **Whether any of it occurs after a first last step** of case B (7932), and **three or more colours**.
* **`HalfStuck`**, the other alternative of `FlatRestStep`, and everything else that 7940, 7962, 7988, 8011 and the files before them list as open: taken over.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastBadInside (Shown svc_foll rank_ge gate)
open SevenLastAloneAfter (darkEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt)
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat

/-! ## 1. A fallen follower that is not deep keeps its place when it looks -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' H ρ : ℝ} {g l l' f : Fin n} {z : ℝ × ℝ} {M F : Finset (Fin n)}

/-- **One look of the fallen follower `f`** at a place above `H - 9/4`: it stays.  `f` and another follower `g`, not above its row, have the first colour, and the marks have the second. -/
theorem flatRest_still (S : Slid col e x y b b' l l' f F M H) (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H)
    (hW : ¬ ∃ H, WaitX x H) (rf : (rk (palette col) (col f) : ℝ) = 1) (rM : ∀ k ∈ M, (rk (palette col) (col k) : ℝ) = 2) (gi : Inner n (x g).1) (ng : g ≠ f)
    (rg : (rk (palette col) (col g) : ℝ) = 1) (gp : (x g).2 ≤ rowOf col H g) (lo : H - 9 / 4 < (x f).2) (hi : (x f).2 ≤ H - 2) (hT : Turn col x f ρ z) : z = x f := by
  obtain ⟨k₁, h1, k₂, h2, n1⟩ := S.pair
  have up : ∀ k ∈ M, (x k).2 = H ∨ (x k).2 = H - 5 / 2 := fun k hk => (S.mark k hk).2.2.2.imp id fun h => by
    rw [h, row_val, rM k hk]; ring
  have gp' : (x g).2 ≤ H - 3 / 2 := by rw [row_val, rg] at gp; linarith
  rcases SevenSeenService.foll_look h hW (flat_home S hκ hN) S.ff.foll hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, oth, -, z1, z2⟩
  · exact h3
  · rcases look_pat h ho S.ff.foll hT home with h3 | ⟨a, X, ha, P, near, -⟩
    · exact h3
    exfalso
    obtain ⟨m1, m2⟩ := abs_le.1 near
    have er : row X (rk (palette col) a) = X - ((rk (palette col) a : ℝ) + 1 / 2) := rfl
    rw [er] at m1 m2
    have ge : H ≤ X := not_below h ho P (S.mark k₁ h1).2.1.foll (S.mark k₂ h2).2.1.foll (S.mark_ne h1) (S.mark_ne h2) n1 (S.mark_up h1) (S.mark_up h2)
    rcases two_ranks hκ ha with ra | ra <;> rw [ra] at m1 m2
    · linarith
    · have k3 := (S.rows P (by linarith) h1 (S.mark_ne h1)).2
      have k4 : gap col x X g < 0 := by unfold gap; rw [row_val, rg]; linarith
      have k5 := P.one k₁ g (S.mark_ne h1) ng (S.mark k₁ h1).2.1.foll gi.foll (by rw [k3]; linarith) k4.ne
      have k6 := rM k₁ h1
      rw [k5, rg] at k6
      norm_num at k6
  · obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h S.ff.foll hob q1 q2 hs
    rcases gate h hW (flat_home S hκ hN) S.ff.foll hT with h3 | ⟨c, hc, ht, X, hI | hF⟩
    · exact h3
    · exfalso
      have low : H - 1 / 3 ≤ X + (x f).2 := by
        have h4 := S.high h ho hp p0
        have : (x p).2 - (x f).2 ≤ X := reach_le h hc hp.1 (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
        linarith
      -- the level of the service is `H`
      have le : X + (x f).2 ≤ H := by
        rcases svc_foll (ht g ng gi.foll) gi.foll hI with h4 | h4 | ⟨β', p', a1, a2, a3, a4, -⟩
        · linarith
        · rw [row_val, rg] at h4; linarith
        · have := S.sent h ho a1 gi.foll a2 a3
          rw [row_val, rg] at a4; linarith
      have eL : X + (x f).2 = H := by
        have kf := (S.mark k₁ h1).2.1.foll
        rcases svc_foll (ht k₁ (S.mark_ne h1) kf) kf hI with h4 | h4 | ⟨β', p', a1, a2, a3, -⟩
        · rcases up k₁ h1 with h5 | h5 <;> linarith
        · rw [row_val, rM k₁ h1] at h4
          rcases up k₁ h1 with h5 | h5 <;> linarith
        · exact le_antisymm le (S.sent h ho a1 kf a2 a3)
      -- the signal is not read under a level above `H`
      have leΞ : Ξ ≤ H := by
        obtain ⟨j, -, -, nj, -, ⟨jf, jo⟩, -⟩ := SevenLastBadInside.others_of h ho n8 hp.1 f
        have rj := rank_ge col j
        have top : Ξ ≤ H + 1 / 3 := by
          have c1 := (SevenLowWide.sig_circle (Ξ := Ξ) hp.1 (h.onCol S.ff.foll) hob S.ff.foll q1 q2).1
          rw [← hs] at c1
          have c2 := (S.lane_of h ho hp).2.1.start.1
          nlinarith [sq_nonneg ((x p).1 - β)]
        have at' : (x j).2 = H ∨ (x j).2 = rowOf col H j := by
          rcases svc_foll (ht j nj jf) jf hI with h4 | h4 | ⟨β', p', a1, a2, a3, -⟩
          · exact .inl (h4.trans eL)
          · rw [eL] at h4; exact .inr h4
          · exfalso
            obtain rfl := own_unique a1.1 hp.1 (h.onCol jf) a2 jo
            obtain rfl := h.lead_one a1 hp
            exact nj (h.foll_inj S.ff.foll jf (SevenLowWide.sig_tells hp.1 (h.onCol S.ff.foll) hob S.ff.foll q1 q2 (h.onCol jf) jo jf (rk_pos (mem_palette col j)) (rk_le _ _)
              (congrArg Prod.fst (hs.symm.trans a3))).1).symm
        rw [row_val] at at'
        rcases oth j jf jo nj with h4 | h4
        · rcases at' with h5 | h5 <;> linarith
        · rw [row_val] at h4
          rcases at' with h5 | h5 <;> linarith
      have ef := h.abs_foll S.ff.foll
      obtain ⟨e1, e2⟩ := (S.lane_of h ho hp).2.1.start.right hp.1 (S.lane_of h ho hp).1 (i := f) (by rw [← ef]; exact S.ff.foll) (by rw [← ef]; exact hob) q1 q2 (by rw [← ef]; exact hs) leΞ
      have z1 : Ξ - ((q : ℝ) + 1 / 2) ≤ z.2 := z1
      rw [e1, e2, rf] at z1
      linarith
    · exfalso
      rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h4 | h4 | h4 | ⟨h4, -⟩
      · exact absurd (show offs β (x p).1 = 0 by rw [show (x p).1 = β from h4.2.1]; exact SevenRowGroups.offs_base (S.lane_of h ho hp).1) p0.ne
      · exact absurd (show offs β (x p).1 = 0 by rw [show (x p).1 = β from congrArg Prod.fst h4]; exact SevenRowGroups.offs_base (S.lane_of h ho hp).1) p0.ne
      · exact absurd (show offs β (x p).1 = 0 by rw [show (x p).1 = β from h4.1]; exact SevenRowGroups.offs_base (S.lane_of h ho hp).1) p0.ne
      · have kf := (S.mark k₁ h1).2.1.foll
        have e1 : (x f).2 - (x f).2 = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h4 _ (Shown.mem f) S.ff.foll
        have e2 : (x g).2 - (x f).2 = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h4 _ (Shown.mem g) gi.foll
        have e3 : (x k₁).2 - (x f).2 = X - ((rk (palette col) (c k₁) : ℝ) + 1 / 2) := h4 _ (Shown.mem k₁) kf
        rw [ht g ng gi.foll, rg] at e2
        rw [ht k₁ (S.mark_ne h1) kf, rM k₁ h1] at e3
        rcases two_ranks hκ (hc f) with r | r <;> rw [r] at e1 <;> rcases up k₁ h1 with h5 | h5 <;> linarith

end static

/-! ## 2. After the fall, over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j : Fin w.1.n}
  {s t T T' T₁ N J : ℕ} {H B : ℝ} {M F : Finset (Fin w.1.n)}

/-- **After the fall every follower other than `f` keeps its target for good**, outside a `Homeline`. -/
theorem flatRest_frozen (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2)
    (hN : ¬ Homeline (plc r α c t) b b' l l' H) (hj : Fo r α c j) (ne : j ≠ f) : tgt r α c (t + 1) j = tgt r α c t j := by
  have D := O.duo
  have hin := D.inner t hj
  rcases D.one t j with ⟨-, -, -, -, h⟩ | ⟨-, idle, -, hT⟩
  · exact h
  rw [idle]
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastMono.out_stay O ht hin hT (D.lead t) z
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact SevenLastMono.out_stay O ht hin hT (D.lead' t) z'
  exact flat_still S (SevenLastMono.team_in D z z') D.even hκ hN (O.no_wait ht) hin.foll ne hT

/-- **The fallen follower keeps its target too**, if its place and target are above `H - 9/4`. -/
theorem flatRest_kept (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2)
    (hN : ¬ Homeline (plc r α c t) b b' l l' H) (rf : (rk (palette w.1.col) (w.1.col f) : ℝ) = 1) (rM : ∀ k ∈ M, (rk (palette w.1.col) (w.1.col k) : ℝ) = 2) (gi : Fo r α c g) (ng : g ≠ f)
    (rg : (rk (palette w.1.col) (w.1.col g) : ℝ) = 1) (gp : (plc r α c t g).2 ≤ rowOf w.1.col H g) (lo : H - 9 / 4 < (tgt r α c t f).2) : tgt r α c (t + 1) f = tgt r α c t f := by
  have D := O.duo
  rcases D.one t f with ⟨-, -, -, -, h⟩ | ⟨-, idle, -, hT⟩
  · exact h
  have hi := S.aim
  rw [row_val, rf] at hi
  rw [idle] at lo hi ⊢
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastMono.out_stay O ht S.ff hT (D.lead t) z
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact SevenLastMono.out_stay O ht S.ff hT (D.lead' t) z'
  exact flatRest_still S (SevenLastMono.team_in D z z') D.even n8 hκ hN (O.no_wait ht) rf rM (D.inner t gi) ng rg gp lo (by linarith) hT

/-- One event moves the height of a robot towards its target, or not at all. -/
theorem flatRest_height (D : Duo r α c e b b' l l') (t : ℕ) (j : Fin w.1.n) : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by
  rcases D.one t j with ⟨γ, g0, g1, h, -⟩ | ⟨-, -, h, -⟩
  · exact ⟨γ, g0, g1, by rw [h]; rfl⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [h]; ring⟩

/-- **Before the fall the robots of `F` keep their targets.** -/
theorem flatRest_hold (L : Strayed r α c e b b' l l' F H t) (D : Duo r α c e b b' l l') (hg : g ∈ F) : tgt r α c (t + 1) g = tgt r α c t g := by
  rcases D.one t g with ⟨-, -, -, -, h⟩ | ⟨-, idle, -⟩
  · exact h
  · have h1 := (L.lone g hg).aim.2
    rw [idle, (L.lone g hg).row] at h1
    linarith

/-- **Some wrong target of `F` is above `H - 9/4`, or two are above `H - 5/2`**, the row of the second colour.  A condition on one state. -/
def FlatRestShallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (F : Finset (Fin w.1.n)) (H : ℝ) (t : ℕ) : Prop :=
  (∃ g ∈ F, H - 9 / 4 < (tgt r α c t g).2) ∨ ∃ g ∈ F, ∃ g' ∈ F, g ≠ g' ∧ H - 5 / 2 < (tgt r α c t g).2 ∧ H - 5 / 2 < (tgt r α c t g').2

/-- **The colours of a `Strayed` state with neither `Kin` nor `Sole`**: `F` is the set of all followers of the first colour. -/
theorem flatRest_first (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (L : Strayed r α c e b b' l l' F H t) (hK : ¬ Kin r α c F) (hS : ¬ Sole r α c l l' F) (hj : Fo r α c j) :
    j ∈ F ↔ (rk (palette w.1.col) (w.1.col j) : ℝ) = 1 := by
  obtain ⟨-, out, a, a'⟩ := flat_colours D hκ hK hS
  constructor
  · intro h
    refine (two_ranks hκ (mem_palette w.1.col j)).resolve_right fun h2 => ?_
    rcases (L.lone j h).side with ⟨-, k⟩ | ⟨-, k⟩
    · exact k (flat_hue (a.trans h2.symm))
    · exact k (flat_hue (a'.trans h2.symm))
  · intro h
    by_contra h2
    have := out j h2 hj
    rw [h] at this; norm_num at this

/-- **A `Strayed` state with a `FlatRestShallow` set `F` is over in time**, two colours: with neither `Kin` nor `Sole` some robot of `F` stays above `H - 5/2` for good, so the followers are never level. -/
theorem over_of_flatRestShallow (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (K : FlatRestShallow r α c F H s) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_cases hK : Kin r α c F
  · exact over_of_sole D hκ hF hB hN hJ A L (.inl hK) hE
  by_cases hS : Sole r α c l l' F
  · exact over_of_sole D hκ hF hB hN hJ A L (.inr hS) hE
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨⟨a₁, a1, a₂, a2, a3, -⟩, out, -⟩ := flat_colours D hκ hK hS
  have n8 : 8 ≤ w.1.n := by
    have h1 : 1 < F.card := Finset.one_lt_card.2 ⟨a₁, a1, a₂, a2, a3⟩
    have := L.few
    omega
  have one : ∀ g ∈ F, (rk (palette w.1.col) (w.1.col g) : ℝ) = 1 := fun g hg => (flatRest_first D hκ L hK hS (L.lone g hg).ff).1 hg
  unfold halfWrongEpochs at hE
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨t, t1, t2, L', same, f, M, S⟩ := flat_enter (fun τ => ∀ g ∈ F, tgt r α c τ g = tgt r α c s g) L D E (fun _ _ => rfl) fun τ _ L' h g hg => (flatRest_hold L' D hg).trans (h g hg)
  have hE' : r.EpochsBetween (darkEpochs J N) (t + 1) T := epochs_earlier (by omega) E₂
  have aim : ∀ g ∈ F, tgt r α c (t + 1) g = tgt r α c s g := fun g hg => (flatRest_hold L' D hg).trans (same g hg)
  -- places after the fall
  have above : ∀ g ∈ F, ∀ Z, Z < H - 3 / 2 → Z < (tgt r α c s g).2 → Z < (plc r α c (t + 1) g).2 := fun g hg Z h3 h4 => by
    obtain ⟨γ, g0, g1, h5⟩ := flatRest_height D t g
    have h6 : Z < (plc r α c t g).2 := by rw [(L'.lone g hg).row, row_val, one g hg]; linarith
    rw [h5, same g hg]
    exact mix_gt g0 g1 h6 h4
  have under : ∀ g ∈ F, (plc r α c (t + 1) g).2 ≤ rowOf w.1.col H g ∧ (tgt r α c (t + 1) g).2 ≤ rowOf w.1.col H g := fun g hg => by
    obtain ⟨γ, g0, g1, h5⟩ := flatRest_height D t g
    have h6 := (L'.lone g hg).aim.2
    refine ⟨?_, by rw [flatRest_hold L' D hg]; linarith⟩
    rw [h5]
    exact SevenLastInside.mix_le g0 g1 (L'.lone g hg).row.le (by linarith)
  -- one half
  have half : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Opn r α c e b₁ b₂ l₁ l₂ T → Low r α c B l₁ l₂ → Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f F M H → False := by
    intro b₁ b₂ l₁ l₂ O' hB' S'
    have D' := O'.duo
    -- a robot of `F` other than `f` above `H - 5/2`
    have frozen : ∀ g ∈ F, g ≠ f → H - 5 / 2 < (tgt r α c s g).2 → False := fun g hg ne hi => by
      have hin := (L.lone g hg).ff
      refine flat_ends (fun τ => H - 5 / 2 < (plc r α c τ g).2 ∧ H - 5 / 2 < (tgt r α c τ g).2) S' O' hκ hB' hN hJ hE' ⟨above g hg _ (by linarith) hi, by rw [aim g hg]; exact hi⟩
        (fun τ _ _ _ I hh => absurd (hh.1 g (D.inner τ hin)) I.1.ne') fun τ _ h4 S'' I => ?_
      have hN' : ¬ Homeline (plc r α c τ) b₁ b₂ l₁ l₂ H := fun hh => absurd (hh.1 g (D.inner τ hin)) I.1.ne'
      obtain ⟨γ, g0, g1, h5⟩ := flatRest_height D τ g
      exact ⟨by rw [h5]; exact mix_gt g0 g1 I.1 I.2, by rw [flatRest_frozen S'' O' h4 hκ hN' hin ne]; exact I.2⟩
    rcases K with ⟨g, hg, hi⟩ | ⟨g, hg, g', hg', ne, hi, hi'⟩
    · by_cases ne : g = f
      swap
      · exact frozen g hg ne (by linarith)
      subst ne
      obtain ⟨g', hg', ng⟩ : ∃ g' ∈ F, g' ≠ g := by
        by_cases h : a₁ = g
        · exact ⟨a₂, a2, fun h' => a3 (h.trans h'.symm)⟩
        · exact ⟨a₁, a1, h⟩
      have gi := (L.lone g' hg').ff
      have rM : ∀ k ∈ M, (rk (palette w.1.col) (w.1.col k) : ℝ) = 2 := fun k hk => out k (S'.mark k hk).1 (D.inner 0 (S'.mark k hk).2.1)
      have no : ∀ τ, H - 9 / 4 < (plc r α c τ g).2 → ¬ Homeline (plc r α c τ) b₁ b₂ l₁ l₂ H := fun τ h3 hh => by
        have := hh.1 g (D.inner τ (L.lone g hg).ff)
        linarith
      refine flat_ends (fun τ => (H - 9 / 4 < (plc r α c τ g).2 ∧ H - 9 / 4 < (tgt r α c τ g).2) ∧ (plc r α c τ g').2 ≤ rowOf w.1.col H g' ∧ (tgt r α c τ g').2 ≤ rowOf w.1.col H g') S' O' hκ hB' hN hJ hE'
        ⟨⟨above g hg _ (by linarith) hi, by rw [aim g hg]; exact hi⟩, under g' hg'⟩ (fun τ _ _ _ I => no τ I.1.1) fun τ _ h4 S'' ⟨I, I'⟩ => ?_
      obtain ⟨γ, g0, g1, h5⟩ := flatRest_height D τ g
      obtain ⟨γ', g0', g1', h5'⟩ := flatRest_height D τ g'
      exact ⟨⟨by rw [h5]; exact mix_gt g0 g1 I.1 I.2, by rw [flatRest_kept S'' O' h4 n8 hκ (no τ I.1) (one g hg) rM gi ng (one g' hg') I'.1 I.2]; exact I.2⟩,
        by rw [h5']; exact SevenLastInside.mix_le g0' g1' I'.1 I'.2, by rw [flatRest_frozen S'' O' h4 hκ (no τ I.1) gi ng]; exact I'.2⟩
    · by_cases h : g = f
      · exact frozen g' hg' (fun h' => ne (h.trans h'.symm)) hi'
      · exact frozen g hg h hi
  rcases S with S | S
  · exact half O hB S
  · exact half O.symm hB.symm S

/-! ## 3. A smaller residual -/

/-- **What is left of `FlatRest`**: no set `F` makes the state `Strayed` with `FlatRestShallow`.  A condition on one state. -/
structure FlatRestDeep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : FlatRest r α c e b b' l l' H t
  none : ¬ ∃ F, Strayed r α c e b b' l l' F H t ∧ FlatRestShallow r α c F H t

/-- **The `Strayed` states that are left**: `F` is the set of all followers of the first colour, at least two; both leaders have the second colour; every target of `F` is at most at `H - 9/4`, and at most one is above `H - 5/2`. -/
theorem FlatRestDeep.targets (h : FlatRestDeep r α c e b b' l l' H t) (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (L : Strayed r α c e b b' l l' F H t) :
    (∀ j, Fo r α c j → (j ∈ F ↔ (rk (palette w.1.col) (w.1.col j) : ℝ) = 1)) ∧ 2 ≤ F.card ∧ (rk (palette w.1.col) (w.1.col l) : ℝ) = 2 ∧ (rk (palette w.1.col) (w.1.col l') : ℝ) = 2 ∧
      (∀ g ∈ F, H - 3 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ H - 9 / 4) ∧ ∀ g ∈ F, ∀ g' ∈ F, H - 5 / 2 < (tgt r α c t g).2 → H - 5 / 2 < (tgt r α c t g').2 → g = g' := by
  have hK : ¬ Kin r α c F := fun K => h.old.none ⟨F, L, .inl K⟩
  have hS : ¬ Sole r α c l l' F := fun K => h.old.none ⟨F, L, .inr K⟩
  obtain ⟨⟨a₁, a1, a₂, a2, a3, -⟩, -, a4, a5⟩ := flat_colours D hκ hK hS
  have first : ∀ j, Fo r α c j → (j ∈ F ↔ (rk (palette w.1.col) (w.1.col j) : ℝ) = 1) := fun j hj => flatRest_first D hκ L hK hS hj
  refine ⟨first, Finset.one_lt_card.2 ⟨a₁, a1, a₂, a2, a3⟩, a4, a5, fun g hg => ⟨?_, not_lt.1 fun h1 => h.none ⟨F, L, .inl ⟨g, hg, h1⟩⟩⟩, fun g hg g' hg' h1 h2 => ?_⟩
  · have h1 := (L.lone g hg).aim.1
    rw [row_val, (first g (L.lone g hg).ff).1 hg] at h1
    linarith
  · by_contra ne
    exact h.none ⟨F, L, .inr ⟨g, hg, g', hg', ne, h1, h2⟩⟩

/-- **What `FlatRestDeep` takes out of `FlatRest` is over in time**, two colours. -/
theorem over_or_flatRestDeep (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (halfWrongEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatRestDeep r α c e b b' l l' H t := by
  by_cases h1 : ∃ F, Strayed r α c e b b' l l' F H t ∧ FlatRestShallow r α c F H t
  · obtain ⟨F, L, K⟩ := h1
    exact .inl (over_of_flatRestShallow D hκ hF hB hN hJ h.away L K hE)
  · exact (over_or_flatRest D hκ hF hB hN hJ h hE).imp id fun h2 => ⟨h2, h1⟩

/-- `FlatStep` with `FlatRestDeep` in place of `FlatRest`. -/
def FlatRestStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatRestDeep r α c e b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatRestStep.flatStep (h : FlatRestStep r α c e b b' l l' s T) : FlatStep r α c e b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatRestStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatRestDeep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatRestStep r α c e b b' l l' s T ∧ FlatRestStep r α c e b' b l' l s T

/-- **`HomeFlatRestDeep` is contained in `HomeFlatRest`.** -/
theorem HomeFlatRestDeep.homeFlatRest (h : HomeFlatRestDeep r α c e b b' l l' t T₁ T) : HomeFlatRest r α c e b b' l l' t T₁ T :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatStep, (h.rest s hs).2.flatStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatRestDeep` for one of the leaders.  The hypotheses and the epochs are those of `SevenLastHomeOutEightFlat.over_or_homeFlatRest`. -/
theorem over_or_homeFlatRestDeep (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (halfWrongEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatRestDeep r α c e b b' l l' t T₁ T ∨ HomeFlatRestDeep r α c e b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatStep r α c e b b' l l' s T → FlatRestStep r α c e b b' l l' s T := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatRestDeep D hκ hF hB hN hJ h.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatRest D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃).resolve_left hO with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
