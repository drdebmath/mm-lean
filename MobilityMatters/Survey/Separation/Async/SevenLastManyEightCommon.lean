module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightRest

/-!
# Even teams, `n = 8`, C1 with three or more colours: everybody is called to one common height

Hub task 7819, after 7812 (`SevenLastManyEightRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: from the state with one common height, as `Common` defines it (two followers of
different colours beside every robot have already landed), the start is over in time; before the landing (`Called`) it is over in time or, within one epoch, some robot gets a view of the final phase or a new target.  That a run always reaches `Common` or one of the four states of task 7812 is NOT proved.**

## Results, every even `n ≥ 8`, any palette, every scheduler

`Common` at the height `H` is one of two states of places and targets.

1. **`Under`**: some follower is, with its target, strictly between `H - 1` and `H`; no leader is or goes strictly inside its base column; and beside every robot there are two followers of different colours at rest, one at `H` and one at
   most `1/4` under `H`.  The heights of the leaders play no role.
2. **`Frozen`**: every follower has a target at the height `H` and is at most `1/4` under it, or above; each leader heads for the top `(b, H)` or is already on its way down from it; beside every robot two followers of different colours are
   at `H`.  In addition the leaders are on their base columns and each half has followers of two colours.

`over_of_common`: from `Common` the start is over within `1 + restEpochs` epochs.

**Before the landing** (`over_or_call`).  `Called`: every follower heads for `H` from `H` or above, or rests at most `3/4` under it; some follower is not above `H`; beside every robot two followers of different
colours head for `H`; the leaders are as in `Frozen`.  With both leaders on their base columns and two colours in each half: within the next epoch a leader looks and has a view of the final phase, or a follower looks and gets a new
target; or the start is over in `1 + restEpochs` more epochs.

**Join** (`over_or_never_common`), from a rest: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then neither one of the four states of task 7812 nor `Common` occurs, for either leader and any height, while
`1 + restEpochs` epochs are left.  So "over in time or `LeaderLeft`" for `n = 8` with three or more colours is still **not** proved.

## The proof

* **`Under`** is the state `Stuck` of task 7812 (`Under.stuck`): the held follower does not fit the level `H`, and the pair fits no other level.
* **`Frozen`.**  Two followers of different colours at one height fit no final phase (`no_final`), and a service that shows them has the level `H` (`level_of_pair`).  So a leader has a good view only when all followers and both leaders are
  at `H` (`Frozen.shown`).  If then no leader is about to leave, everybody rests and the start is over.  Every other look of a leader is blind and sends it straight down (`goes_down`), and followers keep their targets.  After one epoch
  every follower has landed and both leaders have looked, so a leader is on its way down (`Frozen.ends`).
* **`Below`**: `l'` goes down from `(b', H)` and all followers are at `H`.  The other leader may still get a good view and call followers of its own half.  In the half of `l'` every follower stays at `H`, but for one member `u`, the one
  whose colour is alone in the half if there is one (`crew_of`); it goes at most `1/4` away (`one_goes`).  So `l'` never has a good view again (`Below.not_snd`), and `SevenLastAloneAfter.dark_over` ends the start (`Below.ends`).
* **`Called`.**  While no such look occurs, targets of followers stay, and a leader has no good view before all followers are at `H` (`Called.shown`: a service has its level at the height of the leader, which is at most `H`).  After the epoch
  all followers rest: all at `H` (`Frozen`), or one is held under `H` (`Under`).

**Simulation, evidence and no proof.**  Random continuations of the C1 states of task 7808 with three colours (exact arithmetic, rules of the revision, two parts of 45 CPU-seconds).  173 of them came to a moment with both leaders on their
base columns, both leader targets at one height and all follower targets at most `1/4` from it.  All 173 got over; 165 passed through `Common`, always as `Under`, and 8 did not.  1441 other continuations were stopped by a step limit and say
nothing.  A repeat that records the cause (two parts of 20 CPU-seconds, 632 stopped) has all of them in epoch `0` of a schedule that is biased to hold back robots with a pending move: the first epoch never ended, and none had come
to the common height.  In a third run (two parts of 25 CPU-seconds) 63 of 96 such moments satisfied `Called`, with its extra conditions on the leaders and the halves, when they arose.  Task 7812 reports 18 of 468920 continuations that miss its four states, all with one common height.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction, and
`False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and
`hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Nobody leaves* is `no`: if all followers are at `H`, no leader is on its way down.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_of_common`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `S : Common` at `s`, `1 + restEpochs` epochs | PROVED here, over time |
| **`over_or_never_common`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `SevenLastManyEight.over_or_left_many`; `LeaderLeft` and `EightLeft` are OPEN |
| **`over_or_call`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `S : Called` at `s`, `on` (leaders on their base columns at `s`), `hu`, `hu'` (two colours in each half), `E` (an epoch from `s` to `k`), `1 + restEpochs` epochs from `k` | PROVED here, over time: over, or one of the two kinds of look before `k` |
| `Called.lead_next` | Open, `t ≤ T`, `F : Called`, `nf` (no look of `l'` with a view of the final phase), `nl` (not all followers at `H`) | PROVED here, one event |
| `Called.shown`, `Called.no_home`, `Called.frozen`, `Called.above`, `Called.symm` | `F : Called`; Duo for `shown` and `no_home`; for `shown` also `hl`, `hS` (`l'` looks and has a good view); for `frozen` `land`; for `above` `hg`, `h` (a follower that heads for `H`) | PROVED here, one state |
| `crew_on` | Duo, `8 ≤ n`, `on`, `hβ`, `hu` (two colours in the half of `β`) | PROVED here, one state |
| `Frozen.ends` | Open, Low, Sizes, `C`, `C'` (a `Crew` in each half), `F : Frozen` at `s`, `1 + restEpochs` epochs | PROVED here, over time |
| `Below.ends` | Open, Low, Sizes, `C : Crew`, `B : Below` at `s`, `restEpochs` epochs | PROVED here, over time |
| `Frozen.next`, `Frozen.lead_next` | Open, `t ≤ T`, `F : Frozen`, `no` | PROVED here, one event |
| `Frozen.not_snd` | Open, `t ≤ T`, `F : Frozen`, `no`, `hp` (the robot is a leader) | PROVED here, one state |
| `Below.next` | Open, `t ≤ T`, `C : Crew`, `B : Below` | PROVED here, one event |
| `goes_down` | Open, `t ≤ T`, `hl` (`l'` looks), `hx` (it is at `(b', H)`), `hH`, `hS` (no home line, no good view), `low` (no follower more than `3/4` under `H`), `hf`, `at_` (a follower not above `H`) | PROVED here, one look |
| `Dives.move`, `Dives.look` | Duo, `V : Dives`; the move `g0`, `g1`, `e1`, `e2`; or the look `hl` with `hH`, `hS` | PROVED here, one event |
| `Under.stuck` | `U : Under` | PROVED here, one state |
| `Frozen.no_home`, `Frozen.shown`, `Frozen.below` | Duo, `F : Frozen`; for `shown` also `hS` (a good view); for `below` also `land` (all followers at `H`) and `V : Dives` | PROVED here, one state |
| `Below.not_snd`, `Below.no_home`, `Below.near` | Duo, `C : Crew`, `B : Below`, `low` (`l'` is under `H`); for `near` only `B`, `hf`, `hg`, `ne` (two members of the half) | PROVED here, one state |
| `crew_of` | `three` (two other members beside every robot), `hues` (two colours in the half) | PROVED here |
| `no_final` | `hf`, `hg`, `cf`, `cg`, `ne`, `near` (two followers shown with their own, different, colours, at most `1/4` apart in height) | PROVED here, one view |
| `foll_in_service`, `level_of_pair`, `lead_in_service` | `tm : Team`, `n` even, `hc` (colours of the palette), `h` (a service); `side` (no leader strictly inside, for `lead_in_service` only `hp`, the leader itself); `hf` (a follower); for `level_of_pair` the pair of `no_final` | PROVED here, one view |
| `snd_shown` | `h : Snd` | PROVED here, one view |
| `own_column` | `tm : Team`, `hi` (a follower), `hT` (its look), `hp`, `o`, `hx` (its own leader is on the base column), `hW` (no waiting line) | PROVED here, one look |
| `one_goes` | `tm : Team`, `n` even, `hβ`, `hi`, `hT`, `home` (leaders on their base columns), `hf`, `hg`, `of`, `og`, `fi`, `gi`, `fg` (two other followers of the half of `β`), `yf`, `yg` (at `H`), `yi` (the robot at most `1/4` away) | PROVED here, one look |
| `pair_stays` | `tm : Team`, `n` even, `hi`, `hT`, `home`, `hf`, `hg`, `fi`, `gi`, `ne`, `near` (two other followers of different colours, at most `1/4` apart in height) | PROVED here, one look |
| `Mate.at`, `Mate.of`, `comes_side`, `Frozen.symm`, `mem_pal` | Duo and the state; for the last three only the state, or nothing | PROVED here |
| `Mate`, `Crew`, `Dives`, `Below`, `Comes`, `Frozen`, `Under`, `Hues`, `Common`, `Called`, `FinalView` | | DEFINED |
| From `EightLeft` with three or more colours `Common` or one of the four states is reached in time | | OPEN |

No run that reaches `Common` is given in Lean.

## Not covered here

* What happens after a look of the kind in `over_or_call`: before two followers of different colours have landed at `H` beside every robot, a leader may get a view of the final phase at a level under the top, or a follower a new target.  Such
  views are not excluded, and followers of the colour of the leaders could sink with the level.  So the common height of task 7812 is covered only from the landing on, and there only under the hypotheses of `Common` (the third item names what they leave out).
* That `EightLeft` with three or more colours leads to `Common` or to one of the four states (item 3 of the task), and so the join without alternatives (item 4).
* `Frozen` or `Called` with a half of one colour only, or with a leader already off its base column at `s`; `Under` with only one robot of some colour among the landed ones; followers that cross `H - 1` or rise to `H` from more than `1/4` under it while
  nobody is held under `H` (in `Called`: that rise to `H` at all).
* The state `Top` of task 7812 where `rim` fails; `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6` (the theorems need an even `n ≥ 8`), and what happens after the start is over.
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

namespace SevenLastManyEightCommon

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown)
open SevenLastMono (out_stay)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastManyEight (mix_gt mix_lt)
open SevenLastManyEightRest (Stuck restEpochs foll_le)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastFalls (Views look_read rk_close)

/-! ## 1. One state -/

section state

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i p : Fin n} {β v H Ξ ρ : ℝ} {z : ℝ × ℝ}

theorem mem_pal (col : Fin n → Fin m) (i : Fin n) : col i ∈ palette col := Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- **Two followers of different colours at almost one height fit no final phase**, whatever the other colours are. -/
theorem no_final (hf : Foll n (x f).1) (hg : Foll n (x g).1) (cf : c f = col f) (cg : c g = col g) (ne : col f ≠ col g)
    (near : |(x f).2 - (x g).2| ≤ 1 / 4) : ¬ InFinal n (palette col) (Shown x c v) Ξ := by
  intro h
  have h1 : |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem f) hf).1
  have h2 : |(x g).2 - v - (Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem g) hg).1
  rw [cf] at h1; rw [cg] at h2
  refine ne (rk_close (mem_pal col f) (mem_pal col g) ?_)
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 near
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.2], by linarith [h1.2, h2.1, h3.1]⟩

/-- In a service under `Ξ` a leader that is not strictly inside is at `(β, Ξ)`. -/
theorem lead_in_service (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (side : 0 ≤ offs β (x p).1) (hc : ∀ j, c j ∈ palette col)
    (h : InService n (palette col) (Shown x c v) Ξ) : x p = (β, Ξ + v) := by
  have hβ := SevenRowGroups.ne_zero tm.n5 ho hp.1
  rcases h.2.2 β hp.1 _ (Shown.mem p) hp.2 with h | ⟨q, hq, hf, hw, ⟨s, s0, s1, h1, h2⟩, -⟩
  · have h1 : (x p).1 = β := congrArg Prod.fst h
    have h2 : (x p).2 - v = Ξ := congrArg Prod.snd h
    exact Prod.ext h1 (by show (x p).2 = Ξ + v; linarith)
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have h3 : offs β (sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).1 < 0 :=
      (SevenRowGroups.sig_point tm.n5 ho hp.1 (tm.onCol hf) hw hf (rk_pos (hc j)) (rk_le _ _)).1
    have h1 : (x p).1 - β = s * ((sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).1 - β) := h1
    have h2 : (x p).2 - v - Ξ = s * ((sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).2 - Ξ) := h2
    have h4 : (x p).1 = β + s * ((sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).1 - β) := by linarith
    rw [h4, offs_mix hβ, SevenOver.offs_self] at side
    have hs : s = 0 := by
      by_contra h0
      nlinarith [lt_of_le_of_ne s0 (Ne.symm h0)]
    rw [hs, zero_mul] at h2 h4
    exact Prod.ext (by rw [h4, add_zero]) (by show (x p).2 = Ξ + v; linarith)

/-- With no leader strictly inside, every follower is in a service at the level, or on its row, `3/2` or more lower; whatever its colour is. -/
theorem foll_in_service (tm : Team x col e) (ho : ¬ Odd n) (side : ∀ β q, Leads x β q → 0 ≤ offs β (x q).1) (hc : ∀ j, c j ∈ palette col) (hf : Foll n (x f).1)
    (h : InService n (palette col) (Shown x c v) Ξ) : (x f).2 = Ξ + v ∨ (x f).2 = Ξ + v - ((rk (palette col) (c f) : ℝ) + 1 / 2) := by
  rcases h.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨b, hb, hw, -, l, hl, hlw, hlp⟩
  · have h1 : (x f).2 - v = Ξ := h1
    exact .inl (by linarith)
  · have h1 : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h1
    exact .inr (by linarith)
  · obtain ⟨j, rfl⟩ := Shown.ex hl
    have h4 := (SevenRowGroups.sig_point tm.n5 ho hb (tm.onCol hf) hw hf (rk_pos (hc f)) (rk_le _ _) (Ξ := Ξ)).1
    have h5 : (x j).1 = (sigOf n (palette col) b Ξ (((x f).1, (x f).2 - v), c f)).1 := by
      have h7 := congrArg Prod.fst hlp
      exact h7
    have h6 := side b j ⟨hb, hlw⟩
    rw [h5] at h6
    exact absurd h6 (not_le.2 h4)

/-- Two followers of different colours at almost one height are at the level of the service. -/
theorem level_of_pair (tm : Team x col e) (ho : ¬ Odd n) (side : ∀ β q, Leads x β q → 0 ≤ offs β (x q).1) (hc : ∀ j, c j ∈ palette col)
    (hf : Foll n (x f).1) (hg : Foll n (x g).1) (cf : c f = col f) (cg : c g = col g) (ne : col f ≠ col g) (near : |(x f).2 - (x g).2| ≤ 1 / 4)
    (h : InService n (palette col) (Shown x c v) Ξ) : (x f).2 = Ξ + v := by
  have k1 : (1 : ℝ) ≤ rk (palette col) (c f) := by exact_mod_cast rk_pos (hc f)
  have near := abs_le.1 near
  rcases foll_in_service tm ho side hc hf h with h1 | h1
  · exact h1
  exfalso
  rcases foll_in_service tm ho side hc hg h with h2 | h2
  · linarith [near.1]
  rw [cf] at h1; rw [cg] at h2
  refine ne (rk_close (mem_pal col f) (mem_pal col g) ?_)
  exact abs_lt.2 ⟨by linarith [near.2], by linarith [near.1]⟩

/-- A good view as a service or a final phase in which only the robot that looks may have a wrong colour. -/
theorem snd_shown (h : Snd col x i) : ∃ c : Fin n → Fin m, (∀ j, c j ∈ palette col) ∧ (∀ f, f ≠ i → c f = col f) ∧
    ∃ Ξ, InService n (palette col) (Shown x c 0) Ξ ∨ InFinal n (palette col) (Shown x c 0) Ξ := by
  obtain ⟨a, ha, -, Ξ, h1⟩ := h
  have e1 : Shown x (fun j => if j = i then a else col j) 0 = Finset.univ.image fun j => (x j, if j = i then a else col j) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h1
  refine ⟨fun j => if j = i then a else col j, fun j => ?_, fun f hf => ite_eq_right hf, Ξ, h1⟩
  show (if j = i then a else col j) ∈ _
  split_ifs
  · exact ha
  · exact mem_pal col j

/-- **A follower whose own leader is on its base column** stays, or both leaders are on their base columns. -/
theorem own_column (h : Team x col e) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (hp : Leads x β p) (o : Own β (x i).1) (hx : (x p).1 = β)
    (hW : ¬ ∃ H, WaitX x H) : z = x i ∨ ∀ b l, Leads x b l → (x l).1 = b := by
  obtain ⟨Q, σ, γ, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) γ
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hA', -⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    obtain rfl := own_unique hb' hp.1 (h.onCol hi) hog o
    obtain rfl := h.lead_one ⟨hb', wide_of_near hn⟩ hp
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans hx)
  · exact .inl (stay ht)
  · refine .inr fun b l hl => ?_
    by_contra hne
    have hli : l ≠ i := fun h1 => hu b hl.1 (h1 ▸ hl.2)
    exact hA' ⟨b, hl.1, _, hQ.mem hli, hl.2, hne⟩

/-- **A follower beside two others of one colour that are exactly at `H`** is taken for one of them if it is within `1/4` of `H`, and then its target is within `1/4` of `H`. -/
theorem one_goes (tm : Team x col e) (ho : ¬ Odd n) (hβ : Base n β) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hf : Foll n (x f).1) (hg : Foll n (x g).1) (of : Own β (x f).1) (og : Own β (x g).1) (fi : f ≠ i) (gi : g ≠ i) (fg : f ≠ g) (yf : (x f).2 = H) (yg : (x g).2 = H)
    (yi : |(x i).2 - H| ≤ 1 / 4) : |z.2 - H| ≤ 1 / 4 := by
  rcases look_read tm ho hi hT home with rfl | ⟨a, X, V, γ, s, g0, g1, hz, hs, -⟩
  · exact yi
  obtain ⟨f1, f2⟩ := V.others f fi hf
  obtain ⟨g1', g2⟩ := V.others g gi hg
  have e1 := SevenLastFalls.gap_eq (col := col) (x := x) (Ξ := X) (f := f)
  have e2 := SevenLastFalls.gap_eq (col := col) (x := x) (Ξ := X) (f := g)
  rw [yf] at e1; rw [yg] at e2
  have cc : col f = col g := by
    refine rk_close (mem_pal col f) (mem_pal col g) ?_
    have h1 := abs_le.1 f1
    have h2 := abs_le.1 g1'
    exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have e3 : gap col x X f = gap col x X g := by rw [e1, e2, cc]
  have zero : gap col x X f = 0 := by
    by_contra h0
    obtain ⟨b, p, hp, -, d1, d2, -⟩ := f2 h0
    obtain ⟨b', p', hp', -, d1', d2', -⟩ := g2 (e3 ▸ h0)
    have hb : b = b' := by
      rw [← e3] at d1'
      rcases d1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases d1' with ⟨k3, k4⟩ | ⟨k3, k4⟩
      · exact (own_unique hp.1 hβ (tm.onCol hf) k2 of).trans (own_unique hp'.1 hβ (tm.onCol hg) k4 og).symm
      · linarith
      · linarith
      · have n1 : b ≠ β := fun h => k2 (h ▸ of)
        have n2 : b' ≠ β := fun h => k4 (h ▸ og)
        by_contra h
        rcases SevenLastManyHuesSmall.only_bases ho hp.1 hp'.1 h hβ with h | h
        · exact n1 h.symm
        · exact n2 h.symm
    subst hb
    exact fg (SevenLastManyLeader.closest_one tm ho hp.1 hf hg (d2 g gi hg cc.symm) (d2' f fi hf cc))
  have hX : X = H + rk (palette col) (col f) + 1 / 2 := by linarith
  have o1 : |(x i).2 - (X - ((rk (palette col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
  have ea : a = col f := by
    refine rk_close V.mem (mem_pal col f) ?_
    have h1 := abs_le.1 o1
    have h2 := abs_le.1 yi
    exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hr : row X (rk (palette col) a) = H := by
    show X - ((rk (palette col) a : ℝ) + 1 / 2) = H
    rw [ea]; linarith
  rw [hr] at hz
  have h1 := abs_le.1 yi
  have h2 := abs_le.1 hs
  rw [hz]
  exact abs_le.2 ⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) (by linarith [h1.1] : 0 ≤ (x i).2 - H + 1 / 4), mul_nonneg g0 (by linarith [h2.1] : 0 ≤ s + 1 / 4)],
    by nlinarith [mul_nonneg (sub_nonneg.2 g1) (by linarith [h1.2] : 0 ≤ 1 / 4 - ((x i).2 - H)), mul_nonneg g0 (by linarith [h2.2] : 0 ≤ 1 / 4 - s)]⟩

/-- While the leaders are on their base columns, a follower beside two others of different colours at almost one height stays. -/
theorem pair_stays (tm : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hf : Foll n (x f).1) (hg : Foll n (x g).1) (fi : f ≠ i) (gi : g ≠ i) (ne : col f ≠ col g) (near : |(x f).2 - (x g).2| ≤ 1 / 4) : z = x i := by
  refine (look_read tm ho hi hT home).resolve_right ?_
  rintro ⟨a, X, V, -⟩
  have h1 := (V.others f fi hf).1
  have h2 := (V.others g gi hg).1
  rw [SevenLastFalls.gap_eq] at h1 h2
  refine ne (rk_close (mem_pal col f) (mem_pal col g) ?_)
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 near
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.2], by linarith [h1.2, h2.1, h3.1]⟩

end state

/-! ## 2. A leader that goes down from the common height -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H Hₗ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i k u : Fin w.1.n}
  {s t T N J : ℕ}

/-- `g` is a follower of the half of `b'`. -/
def Mate (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (g : Fin w.1.n) : Prop := Inner w.1.n (plc r α c 0 g).1 ∧ Own b' (plc r α c 0 g).1

theorem Mate.at (D : Duo r α c e b b' l l') (h : Mate r α c β g) (t : ℕ) : Inner w.1.n (plc r α c t g).1 ∧ Own β (plc r α c t g).1 :=
  ⟨D.inner t h.1, by rw [D.column t h.1]; exact h.2⟩

theorem Mate.of (D : Duo r α c e b b' l l') (h : Inner w.1.n (plc r α c t g).1 ∧ Own β (plc r α c t g).1) : Mate r α c β g :=
  ⟨D.inner 0 h.1, by rw [D.column 0 h.1]; exact h.2⟩

/-- The half of `b'` and a member `u`, the only one that may leave the height `H`: beside every other robot there are two followers of the half with different colours, and beside `u` there are two. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (u : Fin w.1.n) : Prop where
  mem : Mate r α c b' u
  two : ∀ i, i ≠ u → ∃ f g, (Mate r α c b' f ∧ Mate r α c b' g) ∧ (f ≠ i ∧ g ≠ i) ∧ w.1.col f ≠ w.1.col g
  rest : ∃ f g, (Mate r α c b' f ∧ Mate r α c b' g) ∧ (f ≠ u ∧ g ≠ u) ∧ f ≠ g

/-- **A half with three followers and two colours has such a member**: the one whose colour is alone in the half, if there is one. -/
theorem crew_of (three : ∀ i, ∃ f g, (Mate r α c b' f ∧ Mate r α c b' g) ∧ (f ≠ i ∧ g ≠ i) ∧ f ≠ g)
    (hues : ∃ f g, (Mate r α c b' f ∧ Mate r α c b' g) ∧ w.1.col f ≠ w.1.col g) : ∃ u, Crew r α c b' u := by
  by_cases h : ∀ i, ∃ f g, (Mate r α c b' f ∧ Mate r α c b' g) ∧ (f ≠ i ∧ g ≠ i) ∧ w.1.col f ≠ w.1.col g
  · obtain ⟨f, -, ⟨hf, -⟩, -⟩ := hues
    exact ⟨f, hf, fun i _ => h i, three f⟩
  push Not at h
  obtain ⟨u, hu⟩ := h
  -- two members of different colours: one of them is `u`
  have key : Mate r α c b' u ∧ ∀ f, Mate r α c b' f → f ≠ u → w.1.col f ≠ w.1.col u := by
    obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := hues
    by_cases fu : f = u
    · subst fu
      have gu : g ≠ f := fun h => ne (by rw [h])
      exact ⟨hf, fun k hk ku h => ne (h.symm.trans (hu k g ⟨hk, hg⟩ ⟨ku, gu⟩))⟩
    · have gu : g = u := by
        by_contra gu; exact ne (hu f g ⟨hf, hg⟩ ⟨fu, gu⟩)
      subst gu
      exact ⟨hg, fun k hk ku h => ne ((hu f k ⟨hf, hk⟩ ⟨fu, ku⟩).trans h)⟩
  refine ⟨u, key.1, fun i iu => ?_, three u⟩
  obtain ⟨f, g, ⟨hf, hg⟩, ⟨fu, gu⟩, fg⟩ := three u
  by_cases fi : f = i
  · exact ⟨u, g, ⟨key.1, hg⟩, ⟨iu.symm, fun h => fg (fi.trans h.symm)⟩, (key.2 g hg gu).symm⟩
  · exact ⟨u, f, ⟨key.1, hf⟩, ⟨iu.symm, fi⟩, (key.2 f hf fu).symm⟩

/-- **The leader `l'` goes down from `(b', H)`**: it is not strictly inside, its target is under `H`, and it is under `H` itself or still at `(b', H)`. -/
def Dives (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) ∧ (tgt r α c t l').2 < H ∧ ((plc r α c t l').2 < H ∨ plc r α c t l' = (b', H))

/-- A move of a leader that goes down. -/
theorem Dives.move (D : Duo r α c e b b' l l') (V : Dives r α c b' H l' t) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1)
    (e1 : plc r α c (t + 1) l' = partWay (plc r α c t l') (tgt r α c t l') γ) (e2 : tgt r α c (t + 1) l' = tgt r α c t l') : Dives r α c b' H l' (t + 1) := by
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := V
  unfold Dives
  rw [e2, e1]
  refine ⟨⟨?_, a1⟩, a2, ?_⟩
  · show 0 ≤ offs b' (_ + γ * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg g0 a1, mul_nonneg (sub_nonneg.2 g1) a0]
  · rcases a3 with a3 | a3
    · exact .inl (mix_lt g0 g1 a3 a2)
    · rcases g0.eq_or_lt with rfl | g0
      · refine .inr ?_
        rw [a3]; unfold partWay; simp
      · refine .inl ?_
        rw [SevenOver.part_snd, a3]
        show H + γ * (_ - H) < H
        nlinarith

/-- A blind look of a leader under `H`. -/
theorem Dives.look (D : Duo r α c e b b' l l') (V : Dives r α c b' H l' t) (hl : r.Looks t l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    Dives r α c b' H l' (t + 1) := by
  obtain ⟨e0, e1, -⟩ := D.look hl
  have h1 := D.bad_mono hl ⟨hH, hS⟩
  have low : (plc r α c t l').2 < H := by rw [← e0]; exact V.2.1
  unfold Dives
  rw [e1]
  exact ⟨⟨V.1.1, (le_min (by norm_num) V.1.1).trans h1.1⟩, h1.2.trans_lt low, .inl low⟩

/-- **The state under a leader that goes down**: `l'` goes down from `(b', H)`; the followers of its half rest at `H`, but `u` may be, and go, up to `1/4` off; all other followers are, with their targets, at most `2 κ + 2` under `H`.
Nothing is said about the other leader, which may serve its half. -/
structure Below (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' u : Fin w.1.n) (t : ℕ) : Prop where
  dive : Dives r α c b' H l' t
  half : ∀ g, Mate r α c b' g → (|(plc r α c t g).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t g).2 - H| ≤ 1 / 4) ∧ (g ≠ u → (plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H)
  floor : ∀ g, Inner w.1.n (plc r α c t g).1 → H - 2 * (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ H - 2 * (palette w.1.col).card - 2 ≤ (tgt r α c t g).2

/-- Two members of the half are at almost one height. -/
theorem Below.near (B : Below r α c b' H l' u t) (hf : Mate r α c b' f) (hg : Mate r α c b' g) (ne : f ≠ g) : |(plc r α c t f).2 - (plc r α c t g).2| ≤ 1 / 4 := by
  by_cases fu : f = u
  · rw [((B.half g hg).2 fun h => ne (fu.trans h.symm)).1]; exact (B.half f hf).1.1
  · rw [((B.half f hf).2 fu).1, abs_sub_comm]; exact (B.half g hg).1.1

/-- **Once `l'` is under `H`, it has no good view.** -/
theorem Below.not_snd (D : Duo r α c e b b' l l') (C : Crew r α c b' u) (B : Below r α c b' H l' u t) (low : (plc r α c t l').2 < H) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenMixed.out_not_snd hp h (SevenRowGroups.ne_zero D.n5 D.even hp.1) l' hS
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have lu : l' ≠ u := fun h => (D.inner t C.mem.1) b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  obtain ⟨cc, hc, cf, Ξ, h | h⟩ := snd_shown hS
  · have h1 := lead_in_service tm D.even (D.lead' t) B.dive.1.1 hc h
    obtain ⟨f, -, ⟨hf, -⟩, ⟨fu, -⟩, -⟩ := C.rest
    have h2 := foll_le (D.inner t hf.1).foll (.inl h)
    rw [((B.half f hf).2 fu).1] at h2
    rw [h1] at low
    have low : Ξ + 0 < H := low
    linarith
  · obtain ⟨f, g, ⟨hf, hg⟩, ⟨fi, gi⟩, ne⟩ := C.two l' lu
    exact no_final (D.inner t hf.1).foll (D.inner t hg.1).foll (cf f fi) (cf g gi) ne (B.near hf hg fun h => ne (by rw [h])) h

theorem Below.no_home (D : Duo r α c e b b' l l') (C : Crew r α c b' u) (B : Below r α c b' H l' u t) (low : (plc r α c t l').2 < H) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h, h', -⟩
  obtain ⟨f, -, ⟨hf, -⟩, ⟨fu, -⟩, -⟩ := C.rest
  have h1 := h f (D.inner t hf.1)
  rw [((B.half f hf).2 fu).1] at h1
  obtain ⟨⟨h2, -⟩, h3⟩ := h' b' l' (D.lead' t)
  linarith

/-- **One event under a leader that goes down.** -/
theorem Below.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b' u) (B : Below r α c b' H l' u t) : Below r α c b' H l' u (t + 1) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine ⟨?_, fun g hg => ?_, fun g hg => ?_⟩
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, -, -⟩
    · exact B.dive.move D g0 g1 e1 e2
    · have low : (plc r α c t l').2 < H := by rw [← e0]; exact B.dive.2.1
      exact B.dive.look D hl (B.no_home D C low) (B.not_snd D C low)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := B.half g hg
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨⟨?_, h2⟩, fun gu => ?_⟩
      · obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨a3, a4⟩ := abs_le.1 h2
        exact abs_le.2 ⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) (by linarith : 0 ≤ (plc r α c t g).2 - H + 1 / 4), mul_nonneg g0 (by linarith : 0 ≤ (tgt r α c t g).2 - H + 1 / 4)],
          by nlinarith [mul_nonneg (sub_nonneg.2 g1) (by linarith : 0 ≤ 1 / 4 - ((plc r α c t g).2 - H)), mul_nonneg g0 (by linarith : 0 ≤ 1 / 4 - ((tgt r α c t g).2 - H))]⟩
      · obtain ⟨a1, a2⟩ := h3 gu
        rw [a1, a2]; exact ⟨by ring, rfl⟩
    · rw [e1]
      have hi := (hg.at D t).1
      suffices h : tgt r α c (t + 1) g = plc r α c t g ∨ (g = u ∧ |(tgt r α c (t + 1) g).2 - H| ≤ 1 / 4) by
        rcases h with h | ⟨h, h'⟩
        · rw [h]; exact ⟨⟨h1, h1⟩, fun gu => ⟨(h3 gu).1, (h3 gu).1⟩⟩
        · exact ⟨⟨h1, h'⟩, fun gu => absurd h gu⟩
      by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
      · obtain ⟨β, p, hp, h⟩ := out
        exact .inl (out_stay O ht hi hT hp h)
      have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
      have col : (plc r α c t l').1 = b' :=
        SevenHaltSix.base_of_offs D.b0' (le_antisymm (not_lt.1 fun h => out ⟨b', l', D.lead' t, h⟩) B.dive.1.1)
      rcases own_column tm hi.foll hT (D.lead' t) (hg.at D t).2 col (O.no_wait ht) with h | home
      · exact .inl h
      by_cases gu : g = u
      · subst gu
        obtain ⟨f, k, ⟨hf, hk⟩, ⟨fu, ku⟩, fk⟩ := C.rest
        exact .inr ⟨rfl, one_goes tm D.even (D.lead' t).1 hi.foll hT home (D.inner t hf.1).foll (D.inner t hk.1).foll (hf.at D t).2 (hk.at D t).2 fu ku fk
          ((B.half f hf).2 fu).1 ((B.half k hk).2 ku).1 h1⟩
      · obtain ⟨f, k, ⟨hf, hk⟩, ⟨fg, kg⟩, ne⟩ := C.two g gu
        exact .inl (pair_stays tm D.even hi.foll hT home (D.inner t hf.1).foll (D.inner t hk.1).foll fg kg ne (B.near hf hk fun h => ne (by rw [h])))
  · have hg := D.inner t hg
    obtain ⟨h1, h2⟩ := B.floor g hg
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd]
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1), mul_nonneg g0 (sub_nonneg.2 h2)], h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      by_cases hz : tgt r α c (t + 1) g = plc r α c t g
      · rw [hz]; exact h1
      obtain ⟨X, h3, -⟩ := SevenLooseBreak.foll_band hg hT (O.no_wait ht) hz
      obtain ⟨f, -, ⟨hf, -⟩, ⟨fu, -⟩, -⟩ := C.rest
      have h4 := (h3 f (D.inner t hf.1)).2
      rw [((B.half f hf).2 fu).1] at h4
      have h5 := (h3 g hg).1
      rcases O.foll_ev ht hg with ⟨-, -, -, -, h6⟩ | ⟨-, h6 | ⟨h6, -⟩⟩
      · rw [h6]; exact h2
      · exact absurd h6 hz
      · linarith

/-- **A leader that goes down from the common height ends the start** in `1 + darkEpochs` epochs. -/
theorem Below.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Crew r α c b' u) (B : Below r α c b' H l' u s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → Below r α c b' H l' u t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => B
    | succ t ht ih => exact fun hT => (ih (by omega)).next O (by omega) C
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ t, v ≤ t → t ≤ T → (plc r α c t l').2 < H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [v4]; exact B.dive.2.1
    | succ t ht ih =>
      intro hT
      have h1 := ih (by omega)
      rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact mix_lt g0 g1 h1 (run t (by omega) (by omega)).dive.2.1
      · rw [e1]; exact h1
  obtain ⟨f, -, ⟨hf, -⟩, ⟨fu, -⟩, -⟩ := C.rest
  have B' := run v v1 (by omega)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := f) (y := H) (F := H - 2 * (palette w.1.col).card - 2) D O.frame hH hN hJ hf.1
    ⟨fun τ h1 h2 => (run τ (by omega) h2).no_home D C (low τ h1 h2), fun τ h1 h2 => (run τ (by omega) h2).not_snd D C (low τ h1 h2),
      fun τ h1 h2 i hi => ((run τ (by omega) h2).floor i hi).1, fun τ h1 h2 => ((run τ (by omega) h2).half f hf).2 fu⟩
    ⟨by linarith [low v le_rfl (by omega), hH.1], by linarith [B'.dive.2.1, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact O.opn u₀ h1 h2

/-! ## 3. All robots head for one height -/

/-- The leader is on its base column and heads for the height `H`. -/
def Comes (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t l).1 = b ∧ tgt r α c t l = (b, H)

theorem comes_side (V : Comes r α c b H l t ∨ Dives r α c b H l t) : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1 := by
  rcases V with ⟨h1, h2⟩ | h
  · rw [h1, h2]; exact ⟨(SevenOver.offs_self b).ge, (SevenOver.offs_self b).ge⟩
  · exact h.1

/-- **A blind look of a leader at `(b', H)`, while the lowest follower is at most at `H` and not more than `3/4` under it, sends the leader down.** -/
theorem goes_down (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hx : plc r α c t l' = (b', H)) (hH : ¬ ∃ H, HomeX (plc r α c t) H)
    (hS : ¬ Snd w.1.col (plc r α c t) l') (low : ∀ g, Inner w.1.n (plc r α c t g).1 → H - 3 / 4 ≤ (plc r α c t g).2)
    (hf : Inner w.1.n (plc r α c t f).1) (at_ : (plc r α c t f).2 ≤ H) : Dives r α c b' H l' (t + 1) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨-, e1, hT⟩ := D.look hl
  have o0 : offs b' (plc r α c t l').1 = 0 := by rw [hx]; exact SevenOver.offs_self b'
  have h2 : (plc r α c t l').2 = H := by rw [hx]
  have mono := D.bad_mono hl ⟨hH, hS⟩
  have side : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := (le_min (by norm_num) o0.ge).trans mono.1
  refine ⟨⟨by rw [e1, o0], side⟩, ?_, .inr (by rw [e1]; exact hx)⟩
  obtain ⟨W, ⟨⟨k, hk, hkW⟩, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by rw [o0]; norm_num) hH (O.no_wait ht) hS
  have a1 := low k hk
  have a2 := hm f hf
  have col : (tgt r α c (t + 1) l').1 = (plc r α c t l').1 := by
    rcases h1 with h1 | ⟨-, -, h1⟩ | ⟨h1, -⟩
    · linarith
    · linarith
    · exact h1
  have o1 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [col, o0]
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, w', ⟨k', hk', e'⟩, hm', t', γ, g0, g1, hz, hd, hG⟩
  · exact absurd ⟨H', h⟩ hH
  · exact absurd h (O.no_wait ht)
  · exact absurd h hS
  rcases SevenMixed.goes_far D.b0' D.step_pos hG g0 g1 o0.le hz hd with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · rw [o1] at h; norm_num at h
  · rw [o1, o0, h2] at h
    have := D.step_pos
    linarith
  · have a3 := hm' f hf
    rw [h]; linarith

/-- **Everybody heads for `H`**: every follower goes to `H` from at most `1/4` lower or from above, or is there; each leader heads for the top `(b, H)` or goes down from it; beside every robot two followers of different colours are
at `H`. -/
structure Frozen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  lead : Comes r α c b H l t ∨ Dives r α c b H l t
  lead' : Comes r α c b' H l' t ∨ Dives r α c b' H l' t
  foll : ∀ g, Inner w.1.n (plc r α c t g).1 → H - 1 / 4 ≤ (plc r α c t g).2 ∧ (tgt r α c t g).2 = H
  pair : ∀ i, ∃ f g, (Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t g).1) ∧ (f ≠ i ∧ g ≠ i) ∧ w.1.col f ≠ w.1.col g ∧ (plc r α c t f).2 = H ∧ (plc r α c t g).2 = H

theorem Frozen.symm (F : Frozen r α c b b' H l l' t) : Frozen r α c b' b H l' l t := ⟨F.lead', F.lead, F.foll, F.pair⟩

theorem Frozen.no_home (D : Duo r α c e b b' l l') (F : Frozen r α c b b' H l l' t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h, h', β, p, hp, ne⟩
  obtain ⟨f, -, ⟨hf, -⟩, -, -, ef, -⟩ := F.pair l
  have e1 : H' = H := (h f hf).symm.trans ef
  subst e1
  have key : ∀ {b l}, b ≠ 0 → Leads (plc r α c t) b l → (Comes r α c b H' l t ∨ Dives r α c b H' l t) → (plc r α c t l).1 = b := by
    intro b l hb hl V
    rcases V with V | V
    · exact V.1
    obtain ⟨⟨h2, -⟩, h3⟩ := h' b l hl
    rcases V.2.2 with h4 | h4
    · linarith
    · rw [h4]
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne (key D.b0 (D.lead t) F.lead)
  · exact ne (key D.b0' (D.lead' t) F.lead')

/-- When all followers have landed and `l'` goes down, the state is that of section 2. -/
theorem Frozen.below (D : Duo r α c e b b' l l') (F : Frozen r α c b b' H l l' t) (land : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H)
    (V : Dives r α c b' H l' t) (u : Fin w.1.n) : Below r α c b' H l' u t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine ⟨V, fun g hg => ?_, fun g hg => ?_⟩
  · have hg := (hg.at D t).1
    rw [land g hg, (F.foll g hg).2, sub_self, abs_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rw [land g hg, (F.foll g hg).2]; constructor <;> linarith

/-- **A good view of a leader shows everybody at `H`.** -/
theorem Frozen.shown (D : Duo r α c e b b' l l') (F : Frozen r α c b b' H l l' t) (hS : Snd w.1.col (plc r α c t) i) :
    (∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) ∧ plc r α c t l = (b, H) ∧ plc r α c t l' = (b', H) := by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have side : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := by
    intro β q hq
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (comes_side F.lead).1
    · exact (comes_side F.lead').1
  obtain ⟨f, g, ⟨hf, hg⟩, ⟨fi, gi⟩, ne, ef, eg⟩ := F.pair i
  have near : |(plc r α c t f).2 - (plc r α c t g).2| ≤ 1 / 4 := by rw [ef, eg, sub_self, abs_zero]; norm_num
  obtain ⟨cc, hc, cf, Ξ, h | h⟩ := snd_shown hS
  · have h1 := level_of_pair tm D.even side hc hf.foll hg.foll (cf f fi) (cf g gi) ne near h
    rw [ef] at h1
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (cc k) := by exact_mod_cast rk_pos (hc k)
      have h2 := (F.foll k hk).1
      rcases foll_in_service tm D.even side hc hk.foll h with h3 | h3 <;> linarith
    · rw [lead_in_service tm D.even (D.lead t) (side _ _ (D.lead t)) hc h, ← h1]
    · rw [lead_in_service tm D.even (D.lead' t) (side _ _ (D.lead' t)) hc h, ← h1]
  · exact absurd h (no_final hf.foll hg.foll (cf f fi) (cf g gi) ne near)

/-- With a good view of a leader one of the leaders goes down, or the start is over. -/
theorem Frozen.not_snd (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Frozen r α c b b' H l l' t)
    (no : (∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) → ¬ Dives r α c b H l t ∧ ¬ Dives r α c b' H l' t) (hp : Leads (plc r α c t) β i) :
    ¬ Snd w.1.col (plc r α c t) i := by
  intro hS
  have D := O.duo
  obtain ⟨land, h1, h2⟩ := F.shown D hS
  obtain ⟨n1, n2⟩ := no land
  have rest : tgt r α c t = plc r α c t := by
    funext j
    rcases Settle.inner_or D.n5 (D.cells t) j with hj | ⟨γ, hj⟩
    · exact Prod.ext (SevenLastInsideOld.tgt_fst D hj) ((F.foll j hj).2.trans (land j hj).symm)
    · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [(F.lead.resolve_right n1).2, h1]
      · rw [(F.lead'.resolve_right n2).2, h2]
  rcases SevenLooseHalt.final_or_over D rest hp hS with h | ⟨a, ha, Ξ, h⟩
  · exact O.opn t ht h
  obtain ⟨f, g, ⟨hf, hg⟩, ⟨fi, gi⟩, ne, ef, eg⟩ := F.pair i
  have e1 : Shown (plc r α c t) (fun j => if j = i then a else w.1.col j) 0 = SevenSeenInside.seenBy w.1.col (plc r α c t) i a := by
    unfold Shown SevenSeenInside.seenBy; simp only [sub_zero]
  rw [← e1] at h
  exact no_final hf.foll hg.foll (ite_eq_right fi) (ite_eq_right gi) ne (by rw [ef, eg, sub_self, abs_zero]; norm_num) h

/-- One event for a leader; a look sends it down. -/
theorem Frozen.lead_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Frozen r α c b b' H l l' t)
    (no : (∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) → ¬ Dives r α c b H l t ∧ ¬ Dives r α c b' H l' t) :
    (Comes r α c b' H l' (t + 1) ∨ Dives r α c b' H l' (t + 1)) ∧ (Dives r α c b' H l' t ∨ r.Looks t l' → Dives r α c b' H l' (t + 1)) := by
  have D := O.duo
  have look : r.Looks t l' → Dives r α c b' H l' (t + 1) := by
    intro hl
    have hS := F.not_snd O ht no (D.lead' t)
    rcases F.lead' with V | V
    · obtain ⟨f, -, ⟨hf, -⟩, -, -, ef, -⟩ := F.pair l
      exact goes_down O ht hl ((D.look hl).1.symm.trans V.2) (F.no_home D) hS (fun g hg => by linarith [(F.foll g hg).1]) hf ef.le
    · exact V.look D hl (F.no_home D) hS
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  · have mv : Dives r α c b' H l' t → Dives r α c b' H l' (t + 1) := fun V => V.move D g0 g1 e1 e2
    refine ⟨?_, fun h => h.elim mv look⟩
    rcases F.lead' with V | V
    · refine .inl ⟨?_, e2.trans V.2⟩
      rw [e1, V.2]
      show (plc r α c t l').1 + γ * (b' - (plc r α c t l').1) = b'
      rw [V.1]; ring
    · exact .inr (mv V)
  · exact ⟨.inr (look hl), fun _ => look hl⟩

/-- **One event**, unless everybody has landed and a leader goes down. -/
theorem Frozen.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Frozen r α c b b' H l l' t)
    (no : (∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) → ¬ Dives r α c b H l t ∧ ¬ Dives r α c b' H l' t) : Frozen r α c b b' H l l' (t + 1) := by
  have D := O.duo
  have ev : ∀ g, Inner w.1.n (plc r α c t g).1 → ((plc r α c t g).2 = H → (plc r α c (t + 1) g).2 = H) ∧ H - 1 / 4 ≤ (plc r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 = H := by
    intro g hg
    obtain ⟨h1, h2⟩ := F.foll g hg
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2, SevenOver.part_snd, h2]
      exact ⟨fun h => by rw [h]; ring, by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)], rfl⟩
    · have h3 : (plc r α c t g).2 = H := by rw [← e0]; exact h2
      rw [e1]
      refine ⟨id, h1, ?_⟩
      suffices h : tgt r α c (t + 1) g = plc r α c t g by rw [h, h3]
      by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
      · obtain ⟨β, p, hp, h⟩ := out
        exact out_stay O ht hg hT hp h
      have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
      have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
        intro β p hp
        have h4 := not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 (comes_side F.lead).1)
        · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 (comes_side F.lead').1)
      obtain ⟨f, k, ⟨hf, hk⟩, ⟨fg, kg⟩, ne, ef, ek⟩ := F.pair g
      exact pair_stays tm D.even hg.foll hT home hf.foll hk.foll fg kg ne (by rw [ef, ek, sub_self, abs_zero]; norm_num)
  refine ⟨(F.symm.lead_next O.symm ht fun h => (no h).symm).1, (F.lead_next O ht no).1, fun g hg => (ev g (D.inner t hg)).2, fun i => ?_⟩
  obtain ⟨f, k, ⟨hf, hk⟩, ne, col, ef, ek⟩ := F.pair i
  exact ⟨f, k, ⟨D.inner _ hf, D.inner _ hk⟩, ne, col, (ev f hf).1 ef, (ev k hk).1 ek⟩

/-- **The state in which everybody heads for one height ends the start** in `1 + restEpochs` epochs. -/
theorem Frozen.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : ∃ u, Crew r α c b u) (C' : ∃ u, Crew r α c b' u) (F : Frozen r α c b b' H l l' s)
    (hE : r.EpochsBetween (1 + restEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  have hs := E.1
  obtain ⟨m, C⟩ := C
  obtain ⟨m', C'⟩ := C'
  have no : ∀ t, t ≤ u → Frozen r α c b b' H l l' t → (∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) → ¬ Dives r α c b H l t ∧ ¬ Dives r α c b' H l' t :=
    fun t ht F land => ⟨fun V => (F.symm.below D.symm land V m).ends O.symm hH.symm hN hJ C (epochs_earlier ht hE), fun V => (F.below D land V m').ends O hH hN hJ C' (epochs_earlier ht hE)⟩
  have run : ∀ t, s ≤ t → t ≤ u → Frozen r α c b b' H l l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => F
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) (no t (by omega) (ih (by omega)))
  -- the leader `l'` has looked
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  have dive : ∀ t, v + 1 ≤ t → t ≤ u → Dives r α c b' H l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun h => ((run v v1 (by omega)).lead_next O (by omega) (no v (by omega) (run v v1 (by omega)))).2 (.inr v3)
    | succ t ht ih => exact fun h => ((run t (by omega) (by omega)).lead_next O (by omega) (no t (by omega) (run t (by omega) (by omega)))).2 (.inl (ih (by omega)))
  -- every follower has landed
  have land : ∀ g, Inner w.1.n (plc r α c u g).1 → (plc r α c u g).2 = H := by
    intro g hg
    obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D E g
    have at_q : (plc r α c q g).2 = H := by rw [q4]; exact (F.foll g (D.inner s hg)).2
    have : ∀ t, q ≤ t → t ≤ u → (plc r α c t g).2 = H := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => at_q
      | succ t ht ih =>
        intro h
        have h1 := ih (by omega)
        rcases D.one t g with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd, h1, ((run t (by omega) (by omega)).foll g (D.inner t hg)).2]; ring
        · rw [e1]; exact h1
    exact this u (by omega) le_rfl
  exact (no u le_rfl (run u (by omega) le_rfl) land).2 (dive u (by omega) le_rfl)

/-! ## 4. The state with one common height, and the start -/

/-- **A follower is held strictly between `H - 1` and `H`**, no leader is or goes strictly inside, and beside every robot there are two followers of different colours at rest, one at `H` and one at most `1/4` under `H`.
The heights of the leaders play no role. -/
structure Under (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  held : ∃ j, Inner w.1.n (plc r α c t j).1 ∧ (H - 1 < (plc r α c t j).2 ∧ (plc r α c t j).2 < H) ∧ H - 1 < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < H
  pair : ∀ i, ∃ f g, (Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t g).1) ∧ (f ≠ i ∧ g ≠ i) ∧ w.1.col f ≠ w.1.col g ∧
    ((plc r α c t f).2 = H ∧ (tgt r α c t f).2 = H) ∧ (tgt r α c t g).2 = (plc r α c t g).2 ∧ H - 1 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ H

/-- **Such a state is stuck**: the held follower does not fit the level `H`, and the pair fits no other level. -/
theorem Under.stuck (U : Under r α c b b' H l l' t) : Stuck r α c b b' l l' t := by
  refine ⟨U.side, U.side', fun i Ξ => ?_⟩
  by_cases e : Ξ = H
  · subst e
    obtain ⟨j, hj, ⟨h1, h2⟩, h3, h4⟩ := U.held
    refine ⟨j, hj, fun a ha _ y hy => ?_⟩
    have y1 : Ξ - 1 < y := (lt_min h1 h3).trans_le hy.1
    have y2 : y < Ξ := hy.2.trans_lt (max_lt h2 h4)
    have k1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
    refine ⟨y2.ne, lt_of_lt_of_le ?_ (le_abs_self _)⟩
    show 1 / 4 < y - (Ξ - ((rk (palette w.1.col) a : ℝ) + 1 / 2))
    linarith
  obtain ⟨f, g, ⟨hf, hg⟩, ⟨fi, gi⟩, ne, ⟨f1, f2⟩, g1, g2, g3⟩ := U.pair i
  have kf : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_pal w.1.col f)
  by_cases hr : 1 / 4 < |H - row Ξ (rk (palette w.1.col) (w.1.col f))|
  · refine ⟨f, hf, fun a _ h y hy => ?_⟩
    rw [f1, f2, Set.uIcc_self] at hy
    obtain rfl : y = H := hy
    rw [h fi]
    exact ⟨Ne.symm e, hr⟩
  · have hr := abs_le.1 (not_lt.1 hr)
    have r1 : row Ξ (rk (palette w.1.col) (w.1.col f)) = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := rfl
    rw [r1] at hr
    refine ⟨g, hg, fun a _ h y hy => ?_⟩
    rw [g1, Set.uIcc_self] at hy
    obtain rfl : y = (plc r α c t g).2 := hy
    rw [h gi]
    refine ⟨fun h => by linarith [hr.1], not_le.1 fun h => ne (rk_close (mem_pal w.1.col f) (mem_pal w.1.col g) ?_)⟩
    have r2 : row Ξ (rk (palette w.1.col) (w.1.col g)) = Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := rfl
    rw [r2] at h
    have h := abs_le.1 h
    exact abs_lt.2 ⟨by linarith [hr.1, h.2], by linarith [hr.2, h.1]⟩

/-- The half of `b` has followers of two colours. -/
def Hues (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (t : ℕ) : Prop :=
  ∃ f g, ((Inner w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1) ∧ Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1) ∧ w.1.col f ≠ w.1.col g

/-- With both leaders on their base columns, a half with two colours has a `Crew`. -/
theorem crew_on (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (on : (plc r α c s l).1 = b ∧ (plc r α c s l').1 = b') (hβ : Base w.1.n β) (hu : Hues r α c β s) : ∃ u, Crew r α c β u := by
  have tm : Team (plc r α c s) w.1.col e := team_le D fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [on.1]; exact (SevenOver.offs_self _).le
    · rw [on.2]; exact (SevenOver.offs_self _).le
  obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := hu
  refine crew_of (fun i => ?_) ⟨f, g, ⟨Mate.of D hf, Mate.of D hg⟩, ne⟩
  obtain ⟨f, g, ne, fi, gi, ⟨hf, of⟩, hg, og⟩ := SevenLastBadInside.others_of tm D.even n8 hβ i
  exact ⟨f, g, ⟨Mate.of D ⟨SevenLooseHalt.inner_of tm hf, of⟩, Mate.of D ⟨SevenLooseHalt.inner_of tm hg, og⟩⟩, ⟨fi, gi⟩, ne⟩

/-- **The state with one common height `H`.**  Either a follower is held under `H`; or everybody heads for `H`, the leaders are on their base columns, and each half has followers of two colours. -/
def Common (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  Under r α c b b' H l l' t ∨ (Frozen r α c b b' H l l' t ∧ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ Hues r α c b t ∧ Hues r α c b' t)

/-- **From the state with one common height the start is over in time**: every even `n ≥ 8`, any palette. -/
theorem over_of_common (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Common r α c b b' H l l' s) (hE : r.EpochsBetween (1 + restEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  rcases S with U | ⟨F, ⟨h1, h2⟩, hu, hu'⟩
  · exact U.stuck.ends O hH hN hJ (epochs_fewer hE (by omega))
  exact F.ends O hH hN hJ (crew_on D n8 ⟨h1, h2⟩ (D.lead s).1 hu) (crew_on D n8 ⟨h1, h2⟩ (D.lead' s).1 hu') hE

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then neither one of the four states of `SevenLastManyEightRest` nor the state with one common height
occurs, for either leader and any height, at any time with `1 + restEpochs` epochs left. -/
theorem over_or_never_common (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ Common r α c b b' H l l' τ) ∧
      ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧ (LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have ready := fun τ (h1 : r.EpochsBetween (1 + restEpochs J N) τ T) h2 =>
    hO (SevenLastManyEightRest.over_of_ready D hF hH hN hJ h2 (epochs_fewer h1 (by omega)))
  refine .inr ⟨fun τ h1 => ⟨fun h2 => ready τ h1 (.inl h2), fun h2 => ready τ h1 (.inr h2), fun H h2 => hO (over_of_common D n8 hF hH hN hJ h2 h1)⟩, ?_⟩
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  refine ⟨T', h2, (SevenLastManyEight.over_or_left_many D n8 hF hH hN hJ K h1).resolve_left ?_⟩
  rintro ⟨u, h3, h4⟩
  exact hO ⟨u, h3.trans (epochs_le h2), h4⟩

/-! ## 5. Before the followers have landed -/

/-- **Everybody is called to `H`, and nobody need have landed**: every follower heads for `H` from `H` or above, or rests less than `3/4` under it; some follower is not above `H`; beside every robot two followers of different colours head
for `H`; each leader heads for the top `(b, H)` or goes down from it. -/
structure Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  lead : Comes r α c b H l t ∨ Dives r α c b H l t
  lead' : Comes r α c b' H l' t ∨ Dives r α c b' H l' t
  foll : ∀ g, Inner w.1.n (plc r α c t g).1 → (H ≤ (plc r α c t g).2 ∧ (tgt r α c t g).2 = H) ∨
    ((H - 3 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 < H) ∧ (tgt r α c t g).2 = (plc r α c t g).2)
  base : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 ≤ H
  pair : ∀ i, ∃ f g, (Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t g).1) ∧ (f ≠ i ∧ g ≠ i) ∧ w.1.col f ≠ w.1.col g ∧ (tgt r α c t f).2 = H ∧ (tgt r α c t g).2 = H

theorem Called.symm (F : Called r α c b b' H l l' t) : Called r α c b' b H l' l t := ⟨F.lead', F.lead, F.foll, F.base, F.pair⟩

/-- A follower that heads for `H` is not under `H`. -/
theorem Called.above (F : Called r α c b b' H l l' t) (hg : Inner w.1.n (plc r α c t g).1) (h : (tgt r α c t g).2 = H) : H ≤ (plc r α c t g).2 := by
  rcases F.foll g hg with h1 | ⟨⟨-, h1⟩, h2⟩
  · exact h1.1
  · linarith

theorem Called.no_home (D : Duo r α c e b b' l l') (F : Called r α c b b' H l l' t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h, h', β, p, hp, ne⟩
  obtain ⟨f, -, ⟨hf, -⟩, -, -, ef, -⟩ := F.pair l
  have e1 : H ≤ H' := by rw [← h f hf]; exact F.above hf ef
  have key : ∀ {b l}, Leads (plc r α c t) b l → (Comes r α c b H l t ∨ Dives r α c b H l t) → (plc r α c t l).1 = b := by
    intro b l hl V
    rcases V with V | V
    · exact V.1
    obtain ⟨⟨h2, -⟩, h3⟩ := h' b l hl
    rcases V.2.2 with h4 | h4
    · linarith
    · rw [h4]
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne (key (D.lead t) F.lead)
  · exact ne (key (D.lead' t) F.lead')

/-- When all followers are at `H`, the state is `Frozen`. -/
theorem Called.frozen (F : Called r α c b b' H l l' t) (land : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) : Frozen r α c b b' H l l' t := by
  refine ⟨F.lead, F.lead', fun g hg => ⟨by rw [land g hg]; linarith, ?_⟩, fun i => ?_⟩
  · rcases F.foll g hg with h | ⟨-, h⟩
    · exact h.2
    · rw [h, land g hg]
  · obtain ⟨f, g, ⟨hf, hg⟩, h1, h2, -⟩ := F.pair i
    exact ⟨f, g, ⟨hf, hg⟩, h1, h2, land f hf, land g hg⟩

/-- **The robot has a view of the final phase**: at some level every other follower is with its own colour within `1/4` of its row. -/
def FinalView (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ cc : Fin w.1.n → Fin w.1.m, (∀ f, f ≠ i → cc f = w.1.col f) ∧ ∃ Ξ, InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc 0) Ξ

/-- A leader that looks has a good view only in the final phase or when all followers are at `H`. -/
theorem Called.shown (D : Duo r α c e b b' l l') (F : Called r α c b b' H l l' t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    FinalView r α c l' t ∨ ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H := by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have side : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := by
    intro β q hq
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (comes_side F.lead).1
    · exact (comes_side F.lead').1
  obtain ⟨cc, hc, cf, Ξ, h | h⟩ := snd_shown hS
  swap
  · exact .inl ⟨cc, cf, Ξ, h⟩
  have h1 : (plc r α c t l').2 = Ξ + 0 := by rw [lead_in_service tm D.even (D.lead' t) (side _ _ (D.lead' t)) hc h]
  have h2 : (plc r α c t l').2 ≤ H := by
    rw [← (D.look hl).1]
    rcases F.lead' with V | V
    · rw [V.2]
    · exact V.2.1.le
  refine .inr fun g hg => ?_
  have up : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 = Ξ + 0 ∨ (plc r α c t k).2 ≤ Ξ + 0 - 3 / 2 := by
    intro k hk
    have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (cc k) := by exact_mod_cast rk_pos (hc k)
    exact (foll_in_service tm D.even side hc hk.foll h).imp id fun h3 => by linarith
  obtain ⟨f, -, ⟨hf, -⟩, -, -, ef, -⟩ := F.pair l
  have h3 := F.above hf ef
  have h4 : Ξ + 0 = H := by rcases up f hf with h | h <;> linarith
  rcases up g hg with h | h
  · rw [h, h4]
  · rcases F.foll g hg with h5 | h5
    · linarith [h5.1]
    · linarith [h5.1.1]

/-- One event for a leader, without a view of the final phase and before all followers are at `H`. -/
theorem Called.lead_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Called r α c b b' H l l' t) (nf : r.Looks t l' → ¬ FinalView r α c l' t)
    (nl : ¬ ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H) : Comes r α c b' H l' (t + 1) ∨ Dives r α c b' H l' (t + 1) := by
  have D := O.duo
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -⟩
  · rcases F.lead' with V | V
    · refine .inl ⟨?_, e2.trans V.2⟩
      rw [e1, V.2]
      show (plc r α c t l').1 + γ * (b' - (plc r α c t l').1) = b'
      rw [V.1]; ring
    · exact .inr (V.move D g0 g1 e1 e2)
  · have hS : ¬ Snd w.1.col (plc r α c t) l' := fun h => (F.shown D hl h).elim (nf hl) nl
    rcases F.lead' with V | V
    · obtain ⟨g, hg, h⟩ := F.base
      refine .inr (goes_down O ht hl ((D.look hl).1.symm.trans V.2) (F.no_home D) hS (fun k hk => ?_) hg h)
      rcases F.foll k hk with h | h
      · linarith [h.1]
      · exact h.1.1
    · exact .inr (V.look D hl (F.no_home D) hS)

/-- **Everybody called to one height, nobody need have landed**: within the epoch that follows some robot looks and gets a view of the final phase (a leader) or a new target (a follower), or the start is over in `1 + restEpochs` more epochs. -/
theorem over_or_call (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Called r α c b b' H l l' s) (on : (plc r α c s l).1 = b ∧ (plc r α c s l').1 = b') (hu : Hues r α c b s) (hu' : Hues r α c b' s)
    (E : r.Epoch s k) (hE : r.EpochsBetween (1 + restEpochs J N) k T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t < k ∧ ∃ i, r.Looks t i ∧
      (((i = l ∨ i = l') ∧ FinalView r α c i t) ∨ (Inner w.1.n (plc r α c t i).1 ∧ tgt r α c (t + 1) i ≠ plc r α c t i)) := by
  by_contra hO
  push Not at hO
  obtain ⟨hO, calm⟩ := hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have kT := epochs_le hE
  have nl : ∀ t, s ≤ t → t ≤ k → Called r α c b b' H l l' t →
      ¬ ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 = H := by
    intro t _ h2 F land
    obtain ⟨m, C⟩ := crew_on D n8 on (D.lead s).1 hu
    obtain ⟨m', C'⟩ := crew_on D n8 on (D.lead' s).1 hu'
    exact (F.frozen land).ends O hH hN hJ ⟨m, C⟩ ⟨m', C'⟩ (epochs_earlier h2 hE)
  have foll : ∀ t, s ≤ t → t < k → Called r α c b b' H l l' t → ∀ g, Inner w.1.n (plc r α c t g).1 → tgt r α c (t + 1) g = tgt r α c t g ∧
      ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := by
    intro t h1 h2 F g hg
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨e2, γ, g0, g1, by rw [e1]; rfl⟩
    · exact ⟨((calm t h1 h2 g hl).2 hg).trans e0.symm, 0, le_rfl, zero_le_one, by rw [e1]; ring⟩
  have run : ∀ t, s ≤ t → t ≤ k → Called r α c b b' H l l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro h
      have F := ih (by omega)
      have n1 := nl t ht (by omega) F
      have nf : ∀ i, (i = l ∨ i = l') → r.Looks t i → ¬ FinalView r α c i t := fun i hi hl => (calm t ht (by omega) i hl).1 hi
      refine ⟨F.symm.lead_next O.symm (by omega) (nf l (.inl rfl)) n1, F.lead_next O (by omega) (nf l' (.inr rfl)) n1, fun g hg => ?_, ?_, fun i => ?_⟩
      · obtain ⟨e2, γ, g0, g1, e1⟩ := foll t ht (by omega) F g (D.inner t hg)
        rw [e2, e1]
        rcases F.foll g (D.inner t hg) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact .inl ⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)], rfl⟩
        · rw [h2, sub_self, mul_zero, add_zero]; exact .inr ⟨h1, rfl⟩
      · obtain ⟨g, hg, h1⟩ := F.base
        obtain ⟨-, γ, g0, g1, e1⟩ := foll t ht (by omega) F g hg
        refine ⟨g, D.inner _ hg, ?_⟩
        rw [e1]
        rcases F.foll g hg with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [h2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
        · rw [h2]; linarith
      · obtain ⟨f, g, ⟨hf, hg⟩, h1, h2, h3, h4⟩ := F.pair i
        exact ⟨f, g, ⟨D.inner _ hf, D.inner _ hg⟩, h1, h2, by rw [(foll t ht (by omega) F f hf).1, h3], by rw [(foll t ht (by omega) F g hg).1, h4]⟩
  have F := run k E.1 le_rfl
  -- after the epoch every follower is at its target
  have rest : ∀ g, Inner w.1.n (plc r α c k g).1 → (plc r α c k g).2 = (tgt r α c k g).2 := by
    intro g hg
    obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E g
    have at_q : (plc r α c q g).2 = (tgt r α c q g).2 := by rw [q4, q5]
    have : ∀ t, q ≤ t → t ≤ k → (plc r α c t g).2 = (tgt r α c t g).2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => at_q
      | succ t ht ih =>
        intro h
        obtain ⟨e2, γ, -, -, e1⟩ := foll t (by omega) (by omega) (run t (by omega) (by omega)) g (D.inner t hg)
        rw [e1, e2, ih (by omega)]; ring
    exact this k q2.le le_rfl
  have n1 := nl k E.1 le_rfl F
  push Not at n1
  obtain ⟨j, hj, h1⟩ := n1
  have U : Under r α c b b' H l l' k := by
    refine ⟨comes_side F.lead, comes_side F.lead', ⟨j, hj, ?_⟩, fun i => ?_⟩
    · rcases F.foll j hj with ⟨-, h2⟩ | ⟨⟨h2, h3⟩, h4⟩
      · exact absurd ((rest j hj).trans h2) h1
      · rw [h4]; exact ⟨⟨by linarith, h3⟩, by linarith, h3⟩
    · obtain ⟨f, g, ⟨hf, hg⟩, h1, h2, h3, h4⟩ := F.pair i
      have a := (rest f hf).trans h3
      have a' := (rest g hg).trans h4
      exact ⟨f, g, ⟨hf, hg⟩, h1, h2, ⟨a, h3⟩, by rw [a', h4], by rw [a']; linarith, a'.le⟩
  exact U.stuck.ends O hH hN hJ (epochs_fewer hE (by omega))

end runs

end SevenLastManyEightCommon

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
