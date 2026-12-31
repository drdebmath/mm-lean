module

public import MobilityMatters.Survey.Separation.Async.SixPotential
public import MobilityMatters.Survey.Separation.Async.FiveBreak

@[expose] public section

/-!
# Sixth revision for `separation/async`: a deep leader stays deep, but `CommitEnds6` is false

Hub task 7103.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own sixth revision** (`Async/RevisedSix.lean`, task
7047), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours: every event keeps a deep leader deep, or the break is complete | `deepKeeps : DeepKeeps` | PROVED, exactly as stated in `RevisedSix` (its hypotheses: admitted run, `5 ≤ n`, two colours, `Framed` and `Deep` at time `t`) |
| ours, on pp. 187-189: from a deep leader or a complete break to a level row within `C · epochs` | `not_commitEnds6 : ¬ CommitEnds6` | REFUTED: the negation is PROVED, no hypothesis |
| for every `E` an admitted run with a deep leader and no level row for `E` epochs after it | `Chain.bad_run` | PROVED, `n = 6`, three colours, `δ = 1/8` |
| one round of the run | `Chain.Round.next` | PROVED for `B + 1/8 ≤ A ≤ B + 4 - 1/8`, `A ≤ 1` |
| the destinations in the run | `Chain.dest_side_2`, `dest_side_3`, `dest_down_2`, `dest_down_3`, `dest_sink` | PROVED |
| with the shortest moves a height changes by at most `1/8` in one event | `Chain.slow_step`, `Chain.slow_near` | PROVED |
| `CommitEnds6` from a complete break only | | NOT STATED: the run here starts from a deep leader |
| the same for odd `n` | | NOT STATED: the run needs two leaders |

**What follows for `Async/RevisedSix.lean`.**  `settle_of`, `main_of_parts` and `theorem2_of_parts` have the false
hypothesis `CommitEnds6`, so they prove nothing until the statement or the rule is changed.

## Why `CommitEnds6` is false

`epochs` counts the height and the width of the **start**.  After a commitment every robot goes down to the leaders, so the
time depends on the spread of the heights **at the commitment**, and this has no bound: one follower can be led down as far
as we like while the other followers sleep.  The reason is that a complete break can last for a moment only.  Then a
follower looks, applies rule E and gets the height of the leaders as its target, but one of the leaders already has a target
further down.

## The run

Folded units, spacing `1`, `κ + 1 = 4`, `2κ + 3 + n = 15`.  The start is that of `Async/SixPotential.lean`: colours
`2, 1, 0, 2, 0, 1`, heights `1/4, 1, 1, 0, 2, 1`, the robots `2` and `3` lead on their base columns, all robots are idle.
The robots `1`, `4` and `5` sleep until the end.

**First moves.**  Follower `0` looks: its target is its row, the height `0`.  The places are not sound for leader `3`
(`Chain.start_unsound`), so it breaks, and is stopped at the height `1/4 - 4`; then leader `2` does the same.

**One round**, from: follower `0` at `A` with the target `B`, `0 < A - B < 4`, both leaders waiting at the height `A - 4`,
not at `1/2`.

1. Both leaders look.  They are `4` below all followers, so they go sideways to `1/2`.  Leader `3` arrives, leader `2` not yet.
2. Follower `0` arrives at `B`.  Now it is less than `4` above the leaders.
3. Leader `3` looks: the break is not complete, so it goes down; it will be stopped at `B - 4`.
4. Leader `2` arrives at `1/2`.  **Now the break is complete**, though leader `3` has a target.
5. Follower `0` looks: its target is the height `A - 4` of the leaders.
6. Leader `3` ends its move.  Leader `2` looks: the break is no longer complete, so it goes down, to `B - 4` too.

This is the start of a round with `B` and `A - 4` for `A` and `B`.  Two rounds lead everything down by `4`.

**The end.**  After `2k` rounds follower `0` ends its move at `-4k`, and leader `3` goes to `-4k - 4`: it is deep.  From now
on robot after robot makes a cycle, and every move is stopped after `δ = 1/8`.  After `E` epochs (`24 E` events) every height
has changed by at most `3 E`, whatever the rules say.  For `k = 2E` robot `1` is still above robot `0`, so there is no level row.

The prefix is not a cycle of a fair scheduler, and it need not be: `CommitEnds6` speaks about every time `s` of a fair run.

## Tests: evidence, not a proof

Programs with the rule written from the Lean text; doubles, tolerance `10⁻⁷`, not exact arithmetic.

* **Control**: on the `n = 5` start of task 7043 the fifth revision has a fair cycle (search cut off at `2·10⁶` states); the
  sixth has none (complete, 2790 states).
* **Random walks** from idle frames, also past clean states and rows: `n = 5` (two
  colours), `6` and `7` (two, three), `8` (two to four).  About `2.6·10⁶` walks and `4.6·10⁶` deep or complete states, each with three fair continuations: all came to a
  row.  `DeepKeeps` was never violated in about `8.7·10⁸` steps from a deep state.  **The walks did not find the run
  above**; it was found by hand, from the missing bound on the spread.  They are random, so nothing is a complete search.
* **The run above**, replayed: `N = 0, 10, 40, 160` rounds need `54, 212, 692, 2612` slow epochs from the deep leader to the row.
* **A second run, by program only, not in Lean**: `n = 6`, three colours, a fair run in which all robots go down by `3/2` in
  every period and the start is never over.  So `StartCommits6` seems false too, and the program itself does not separate on
  this run.  The run is in the notes of task 7103.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## One event of a run -/

section events

/-- **The grid rules in folded units, heights from the robot that looks**, for the sixth revision. -/
theorem grid_units {w : SepWorld} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ}
    {p g : Fin w.1.n → P} (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α))) {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m}
    (hv : Two.ViewOf p w.1.col i O) (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p)
    (hB : ¬ Broken w.1.n α c (Finset.univ.image p)) (hB3 : ¬ Three.Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  have hF := hFr.isFrame
  obtain ⟨α', c', hin, z, hz, hu⟩ : OnFrame σ (p i) O D := by
    rcases Caller.rule_cases hn hv h2 (hFr.inj hn) hD with ⟨hu, -⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, -⟩⟩
    · exact absurd hu hun
    · exact hG
    · exact absurd ⟨α, c, hF, hB⟩ hno
  have hin3 : Three.InFrame (O.card + 1) α' c' (pos (p i) O) := by
    refine ⟨hin.1, ?_⟩
    have h1 := hin.1
    rw [hv.card, hv.pos_eq] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := frame_same hn hF h1
    exact hB3
  exact step_units_of (w := w)
    (fun σ own O D => ∃ α' c', Three.InFrame (O.card + 1) α' c' (pos own O) ∧ ∃ z,
      (GridStep σ (O.card + 1) (pal O) (view (O.card + 1) α' c' (own 1) O)
        (spot (O.card + 1) α' c' (own 1) own).1 z ∧ unit α' c' (own 1) D = (unfold (O.card + 1) z.1, z.2)))
    GridStep (by intro p col i O _ _ _ σ D h; exact .inr (.inl h)) gridStep_cell hn h2 hFr he hv hσ hun hB3
    ⟨α', c', hin3, z, hz, hu⟩

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **What a robot aims at after a *Look***: a point between its place and the destination `D` of the rules. -/
theorem stop_dest {adv : PlaneAdv w.1.n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin w.1.n → P} (hp : Function.Injective p) (i : Fin w.1.n) :
    ∃ (σ : ℝ) (D : P) (β : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (∀ k, Two.stopBy program δ adv (fun j => (p j, w.1.col j)) i k = p i k + β * (D k - p i k)) ∧
      Step σ (p i) (othersOf (fun j => (p j, w.1.col j)) i) D := by
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (p j, w.1.col j) with hcfg
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (Two.stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl adv cfg i (program.dest w.1.m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  have hσ : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame (adv.frames i) (hF i)).hε
  obtain ⟨β, h0, h1, hb⟩ := Two.Pre.seg hmv.1
  exact ⟨_, _, β, hσ, h0, h1, hb, worldDest_spec hσ (scene_of_world w.2 hp i)⟩

/-- **One event of an admitted run**: nothing changes, one robot advances towards its target, or a waiting
robot looks and gets a target between its place and the destination of the rules. -/
theorem run_event (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} (hp : Function.Injective (r.posAt t)) :
    (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m),
        r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
        Two.ViewOf (r.posAt t) w.1.col i O ∧ (σ = 1 ∨ σ = -1) ∧
        0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
        Step σ (r.posAt t i) O D := by
  have hc := coloured_at hr t
  obtain ⟨-, hcase⟩ := Two.run_casesBy program w.junk (r.state t) hc (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (Two.stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  rcases hcase with h | h | ⟨i, -, hpos, hg⟩
  · exact .inl h
  · exact .inr (.inl h)
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (hc j).1
  rw [e] at hg
  obtain ⟨σ, D, β, hσ, h0, h1, hz, hD⟩ := stop_dest (hr.2.2.left t) hp i
  exact .inr (.inr ⟨i, _, σ, D, β, _, hpos, hg, Two.viewOf hp w.2.2.2 i, hσ, h0, h1, hz, hD⟩)

end events

/-! ## A deep leader stays deep -/

open Settle (Cells same_lead same_inner inner_ex move_units look_units mix_le le_mix)

/-- **`DeepKeeps` holds**: every event keeps a deep leader deep, unless the break is complete. -/
theorem deepKeeps : DeepKeeps := by
  intro δ _ w r hr hn h2 α c t hFr hDeep
  by_cases hB : Broken w.1.n α c (Finset.univ.image (r.posAt t))
  · exact .inr hB
  left
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (shape w.1.n α c (r.posAt t)) e := fun j => (he j).1
  obtain ⟨b, l, hl, hf⟩ := hDeep
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨f₀, hf₀⟩ := inner_ex hn hc
  -- the leader is strictly below the follower `f₀`
  have hlow : r.posAt t l 1 < r.posAt t f₀ 1 := by
    have h : (r.posAt t l 1 - 0) / α + (palette w.1.col).card + 1 ≤ (r.posAt t f₀ 1 - 0) / α := (hf f₀ hf₀).1.1
    have h' : (r.posAt t l 1 - 0) / α < (r.posAt t f₀ 1 - 0) / α := by linarith
    have := (div_lt_div_iff_of_pos_right hα).1 h'
    linarith
  rcases run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e)) with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hp, hg, hv, hσ, b0, b1, hz, hD⟩
  · rw [hp, hg]; exact ⟨b, l, hl, hf⟩
  · -- a robot advances: its height is between its old height and its target
    obtain ⟨β, b0, b1, hm, hne, hc'⟩ := move_units hn hα he hq
    rw [hp, hg]
    refine ⟨b, l, same_lead hn hc hc' hl, fun f hf' => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hf f (same_inner hn hc' hc hf')
    have up : ∀ {j v}, (shape w.1.n α c (r.posAt t) j).2 ≤ v → (shape w.1.n α c (aimAt r t) j).2 ≤ v →
        (shape w.1.n α c (Function.update (r.posAt t) i q) j).2 ≤ v := by
      intro j v h1 h3
      by_cases hj : j = i
      · subst hj; rw [hm]; exact mix_le b0 b1 h1 h3
      · rwa [hne j hj]
    have dn : ∀ {j v}, v ≤ (shape w.1.n α c (r.posAt t) j).2 → v ≤ (shape w.1.n α c (aimAt r t) j).2 →
        v ≤ (shape w.1.n α c (Function.update (r.posAt t) i q) j).2 := by
      intro j v h1 h3
      by_cases hj : j = i
      · subst hj; rw [hm]; exact le_mix b0 b1 h1 h3
      · rwa [hne j hj]
    have k1 := dn a1 a2
    have k2 := dn a3 a4
    have k3 := up (j := l) (v := (shape w.1.n α c (Function.update (r.posAt t) i q) f).2 - (palette w.1.col).card - 1)
      (by linarith) (by linarith)
    have k4 := up (j := l) (v := (shape w.1.n α c (aimAt r t) f).2 - (palette w.1.col).card - 1)
      (by linarith) (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, k2, a4⟩
  · -- a robot looks
    have hun : ¬ Two.Uneven w.1.n (r.posAt t) := fun hu => hlow.ne (hu.1 l f₀)
    have hB3 : ¬ Three.Broken w.1.n α c (Finset.univ.image (r.posAt t)) := fun h =>
      absurd ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl.1 hl.2).2 _
        (Finset.mem_image_of_mem _ (Finset.mem_univ f₀))) (not_le.2 hlow)
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := grid_units hn h2 hFr (fun i => (he i).1) hv hσ hun hB hB3 hD
    obtain ⟨hm, hne⟩ := look_units (g := aimAt r t) hn (he i).1 b0 b1 hcD hz
    have hs2 : (spot w.1.n α c 0 D).2 = (shape w.1.n α c (r.posAt t) i).2 + s.2 := by
      rw [← eD]
      show (D 1 - 0) / α = (r.posAt t i 1 - 0) / α + (D 1 - r.posAt t i 1) / α
      ring
    have hy : (shape w.1.n α c (Function.update (aimAt r t) i z) i).2 =
        (shape w.1.n α c (r.posAt t) i).2 + β * s.2 := by
      rw [hm]
      show (shape w.1.n α c (r.posAt t) i).2 +
        β * ((spot w.1.n α c 0 D).2 - (shape w.1.n α c (r.posAt t) i).2) = _
      rw [hs2]; ring
    rw [hp, hg]
    refine ⟨b, l, hl, fun f hf' => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hf f hf'
    by_cases hil : i = l
    · -- the deep leader itself: it does not go up
      subst hil
      have hfi : f ≠ i := fun h => hf' b hl.1 (by rw [h]; exact hl.2)
      have ht : LeaderStep σ w.1.n (palette w.1.col) Q b (shape w.1.n α c (r.posAt t) i).1 s := by
        rcases hs with ⟨h, -⟩ | ⟨-, b', hb', hw', ht⟩
        · exact absurd hl.2 (h b hl.1)
        · rwa [wide_unique hn hl.1 hb' hl.2 hw']
      have h0 := (leaderStep_low hn hl.1 hl.2 ⟨_, hQ.mem hfi, hf'⟩ (fun q hq hi => by
        obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        have := (hf j hi).1.1
        show _ ≤ (shape w.1.n α c (r.posAt t) j).2 - (shape w.1.n α c (r.posAt t) i).2
        linarith) ht).1
      have h1 : β * s.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0 h0
      rw [hy, hne f hfi]
      exact ⟨⟨a1, a2⟩, by linarith, by linarith⟩
    · rw [hne l fun h => hil h.symm]
      by_cases hfi : f = i
      · -- a follower: it stays
        subst hfi
        have ht : FollowerStep w.1.n (palette w.1.col) Q (shape w.1.n α c (r.posAt t) f).1 s := by
          rcases hs with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd hf' h
        have h0 := followerStep_low hf' (hQ.mem fun h => hil h.symm) hl.1 hl.2 (by
          show (shape w.1.n α c (r.posAt t) l).2 - (shape w.1.n α c (r.posAt t) f).2 + _ + 1 ≤ 0
          linarith) ht
        have h1 : (shape w.1.n α c (Function.update (aimAt r t) f z) f).2 = (shape w.1.n α c (r.posAt t) f).2 := by
          rw [hy, h0]; ring
        rw [h1]
        exact ⟨⟨a1, a1⟩, a3, a3⟩
      · rw [hne f hfi]
        exact ⟨⟨a1, a2⟩, a3, a4⟩

/-! ## The team of the run, and its destinations -/

namespace Chain

open Dodge (spotX foldX base_six cellOf inner_of baseX_foll foldX_foll IsFoll lead_cases Ok In in_zero spotX_mono
  fold_at cell_at cell_pos frame_at shape_at)
open Caller (colW tw team_wf pal_univ card_three rk_0 rk_1 rk_2 signal_far)

/-- The heights: follower `0` is at `a`, the leaders `2` and `3` are at `z` and `z'`, the others sleep. -/
def hh (a z z' : ℝ) : Fin 6 → ℝ := ![a, 1, z, z', 2, 1]

/-- What robot `i` sees. -/
abbrev seesW (x y : Fin 6 → ℝ) (i : Fin 6) : Seen 3 := othersOf (fun j => (cexPos x y j, colW j)) i

variable {s s' a z z' v : ℝ} {Q : GridView 3} {t : ℝ × ℝ} {i : Fin 6}

theorem foll_0 : IsFoll 0 := ⟨by decide, by decide⟩
theorem foll_1 : IsFoll 1 := ⟨by decide, by decide⟩
theorem foll_4 : IsFoll 4 := ⟨by decide, by decide⟩

theorem inner_foll {j : Fin 6} (hj : IsFoll j) (s s' : ℝ) : Inner 6 (foldX s s' j) := by
  rw [foldX_foll hj]; exact inner_of (baseX_foll hj).1

theorem at_l (hs : Ok s) (s' : ℝ) : Wide (foldX s s' 2) (-(5 / 2)) := Dodge.wide_l hs
theorem at_r (s : ℝ) (hs' : Ok s') : Wide (foldX s s' 3) (5 / 2) := Dodge.wide_r hs'

/-- A leader is at `1/2` only if its offset is `1/2`. -/
theorem abs_half (hs : Ok s) (h : |s| = 1 / 2) : s = 1 / 2 := by
  rcases le_total 0 s with h0 | h0
  · rwa [abs_of_nonneg h0] at h
  · rw [abs_of_nonpos h0] at h; linarith [hs.1]

/-- Who stands at a base, and how far outside. -/
theorem lead_at (hs : Ok s) (hs' : Ok s') {j : Fin 6} {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s' j) b) :
    (j = 2 ∧ b = -(5 / 2) ∧ |foldX s s' j - b| = |s|) ∨ (j = 3 ∧ b = 5 / 2 ∧ |foldX s s' j - b| = |s'|) := by
  by_cases hj : IsFoll j
  · exact absurd hw (inner_foll hj s s' b hb)
  rcases lead_cases hj with rfl | rfl
  · obtain rfl := wide_unique (by norm_num) hb Caller.base_l hw (at_l hs s')
    refine .inl ⟨rfl, rfl, ?_⟩
    show |-(5 / 2) - s - -(5 / 2)| = _
    rw [show -(5 / 2) - s - -(5 / 2) = -s by ring, abs_neg]
  · obtain rfl := wide_unique (by norm_num) hb Caller.base_r hw (at_r s hs')
    refine .inr ⟨rfl, rfl, ?_⟩
    show |5 / 2 + s' - 5 / 2| = _
    rw [add_sub_cancel_left]

theorem fold_pos (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) (j : Fin 6) :
    fold 6 ((cexPos (spotX s s') y j 0 - 0) / 1) = foldX s s' j := by
  rw [sub_zero, div_one]
  show fold 6 (pt (spotX s s' j) (y j) 0) = _
  rw [pt_zero, fold_at hs hs']

/-- The leaders are both at `1/2` in a complete break, of this and of the third revision. -/
theorem half_of (hs : Ok s) (hs' : Ok s')
    (h : ∀ j b, Base 6 b → Wide (foldX s s' j) b → |foldX s s' j - b| = 1 / 2) : s = 1 / 2 ∧ s' = 1 / 2 := by
  constructor
  · have h1 := h 2 _ Caller.base_l (at_l hs s')
    rcases lead_at hs hs' Caller.base_l (at_l hs s') with ⟨-, -, e⟩ | ⟨h', -⟩
    · exact abs_half hs (e ▸ h1)
    · exact absurd h' (by decide)
  · have h1 := h 3 _ Caller.base_r (at_r s hs')
    rcases lead_at hs hs' Caller.base_r (at_r s hs') with ⟨h', -⟩ | ⟨-, -, e⟩
    · exact absurd h' (by decide)
    · exact abs_half hs' (e ▸ h1)

theorem pos_inj (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) : Function.Injective (cexPos (spotX s s') y) :=
  cexPos_inj (spotX_mono hs hs')

theorem col_inj (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) :
    Function.Injective fun j => cexPos (spotX s s') y j 0 := fun j j' e =>
  (spotX_mono hs hs').injective (by simpa [cexPos] using e)

theorem not_uneven {y : Fin 6 → ℝ} (hy : y 1 ≠ y 4) (x : Fin 6 → ℝ) : ¬ Two.Uneven 6 (cexPos x y) := fun hu => by
  have h := hu.1 1 4
  change pt _ _ 1 = pt _ _ 1 at h
  rw [pt_one, pt_one] at h
  exact hy h

theorem step_of (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) (i : Fin 6) :
    Two.ViewOf (cexPos (spotX s s') y) colW i (seesW (spotX s s') y i) ∧
      Step 1 (cexPos (spotX s s') y i) (seesW (spotX s s') y i)
        (worldDest 1 (cexPos (spotX s s') y i) (seesW (spotX s s') y i)) :=
  ⟨Two.viewOf (pos_inj hs hs' y) team_wf.2.2 i,
    worldDest_spec (.inl rfl) (scene_of_world (w := Caller.team) team_wf (pos_inj hs hs' y) i)⟩

/-- **One *Look* under the grid rules**: if every grid step of the view goes to the offsets `r`, `r'` and the height `h`,
this is the destination. -/
theorem dest_grid (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) (i : Fin 6) (hy : y 1 ≠ y 4)
    (hh : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) {r r' h : ℝ} (hr : Ok r) (hr' : Ok r')
    (H : ∀ Q t, Sight (fun j => (foldX s s' j, y j - y i)) colW i Q →
      GridStep 1 6 Finset.univ Q (foldX s s' i) t → t = (foldX r r' i, h - y i)) :
    worldDest 1 (cexPos (spotX s s') y i) (seesW (spotX s s') y i) = pt (spotX r r' i) h := by
  obtain ⟨hv, hD⟩ := step_of hs hs' y i
  generalize worldDest 1 (cexPos (spotX s s') y i) (seesW (spotX s s') y i) = D at hD
  have hF := frame_at hs hs' y
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := fun hB =>
    hh (half_of hs hs' fun j b hb hw => by
      have := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) b hb (by rwa [fold_pos hs hs'])).1
      rwa [fold_pos hs hs'] at this)
  have hbr3 : ¬ Three.Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := fun hB =>
    hh (half_of hs hs' fun j b hb hw => by
      have := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) b hb (by rwa [fold_pos hs hs'])).1
      rwa [fold_pos hs hs'] at this)
  obtain ⟨Q, t, hQ, hg, e, -⟩ := grid_units (w := tw) (α := 1) (c := 0) (e := cellOf) (i := i)
    (by show 5 ≤ 6; norm_num) ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩
    (framed_of_vert (by show 5 ≤ 6; norm_num) hF fun _ => rfl) (cell_pos hs hs' y) hv (.inl rfl)
    (not_uneven hy _) hbr hbr3 hD
  have ex : shape 6 1 0 (cexPos (spotX s s') y) = fun j => (foldX s s' j, y j) := funext (shape_at hs hs' y)
  have hQ' : Sight (fun j => (foldX s s' j, y j - y i)) colW i Q := by
    have : lower (shape 6 1 0 (cexPos (spotX s s') y) i).2 (shape 6 1 0 (cexPos (spotX s s') y)) =
        fun j => (foldX s s' j, y j - y i) := by rw [ex]; rfl
    rw [← this]; exact hQ
  have hg' : GridStep 1 6 Finset.univ Q (foldX s s' i) t := by
    have hg : GridStep (m := 3) 1 6 (palette colW) Q (shape 6 1 0 (cexPos (spotX s s') y) i).1 t := hg
    rw [pal_univ, ex] at hg; exact hg
  rw [H Q t hQ' hg'] at e
  have hcell : FCol 6 (cellOf i) (foldX r r' i) := cell_at hr hr' i
  have e0 : fold 6 ((D 0 - 0) / 1) = foldX r r' i := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX s s' i) (y i) 1) / 1 = h - y i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have hc0 : FCol 6 (cellOf i) (fold 6 (D 0)) := by rw [e0]; exact hcell
  have u1 : unfold 6 (fold 6 (D 0)) = D 0 := unfold_fold (by norm_num) (cellOf i).isLt hc0
  have u2 : unfold 6 (fold 6 (spotX r r' i)) = spotX r r' i :=
    unfold_fold (by norm_num) (cellOf i).isLt (by rw [fold_at hr hr' i]; exact hcell)
  refine eq_pt ?_ (by linarith)
  rw [← u1, e0, ← fold_at hr hr' i, u2]

/-- **One *Look* in a complete break**: go down to the height of the leaders. -/
theorem dest_sink (y : Fin 6 → ℝ) (i : Fin 6) (hy : y 1 ≠ y 4) (h23 : y 2 = y 3) (hlow : ∀ j, y 2 ≤ y j) :
    worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (seesW (spotX (1 / 2) (1 / 2)) y i) =
      pt (spotX (1 / 2) (1 / 2) i) (y 2) := by
  have hk : Ok (1 / 2) := ⟨by norm_num, le_rfl⟩
  obtain ⟨hv, hD⟩ := step_of hk hk y i
  generalize worldDest 1 (cexPos (spotX (1 / 2) (1 / 2)) y i) (seesW (spotX (1 / 2) (1 / 2)) y i) = D at hD
  have hF := frame_at hk hk y
  have hbr : Broken 6 1 0 (Finset.univ.image (cexPos (spotX (1 / 2) (1 / 2)) y)) := by
    intro p hp b hb hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_pos hk hk] at hw ⊢
    have h2 : (|(1 / 2 : ℝ)|) = 1 / 2 := abs_of_pos (by norm_num)
    have hj : y j = y 2 ∧ |foldX (1 / 2) (1 / 2) j - b| = 1 / 2 := by
      rcases lead_at hk hk hb hw with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩
      · exact ⟨rfl, e.trans h2⟩
      · exact ⟨h23.symm, e.trans h2⟩
    refine ⟨hj.2, fun q hq => ?_⟩
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq
    show pt _ (y j) 1 ≤ pt _ (y j') 1
    rw [pt_one, pt_one, hj.1]; exact hlow j'
  have hno : ¬ ∃ α c, InFrame 6 α c (Finset.univ.image (cexPos (spotX (1 / 2) (1 / 2)) y)) := by
    rintro ⟨α, c, hF', hB'⟩
    obtain ⟨rfl, rfl⟩ := frame_same (by norm_num) hF hF'
    exact hB' hbr
  rcases Caller.rule_cases (by norm_num) hv ⟨0, 2, by decide⟩ (col_inj hk hk y) hD with
    ⟨hu, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, h0, ⟨p, hp, h1⟩, h2⟩ | ⟨h, -⟩⟩⟩
  · exact absurd hu (not_uneven hy _)
  · exact absurd h hno
  · rw [hv.pos_eq] at hp h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    refine eq_pt (h0.trans (pt_zero _ _)) (le_antisymm ?_ ?_)
    · have := h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2))
      change _ ≤ pt _ (y 2) 1 at this
      rwa [pt_one] at this
    · rw [h1]
      show _ ≤ pt _ (y j) 1
      rw [pt_one]; exact hlow j
  · exact absurd ⟨1, 0, hF⟩ h

/-! ### A leader breaks -/

/-- Follower `0` is the lowest one. -/
theorem hh_foll (ha : a ≤ 1) {j : Fin 6} (hj : IsFoll j) : a ≤ hh a z z' j := by
  obtain ⟨h1, h3⟩ := hj
  fin_cases j
  · exact le_rfl
  · exact ha
  · exact absurd rfl h1
  · exact absurd rfl h3
  · show a ≤ 2; linarith
  · exact ha

theorem inner_isFoll (hs : Ok s) (hs' : Ok s') {j : Fin 6} (h : Inner 6 (foldX s s' j)) : IsFoll j := by
  constructor
  · rintro rfl; exact h _ Caller.base_l (at_l hs s')
  · rintro rfl; exact h _ Caller.base_r (at_r s hs')

/-- **The places are not sound if a leader is `4` below robot `4`.** -/
theorem low_unsound (hQ : Sight (fun j => (foldX s s' j, hh a z z' j - v)) colW i Q) (hv : v = hh a z z' i)
    (hi : i ≠ 4) {l : Fin 6} {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s' l) b) (hl : hh a z z' l ≤ -2) :
    ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX s s' i, 0), c) Q) := by
  rintro ⟨c, -, hS⟩
  have h4 : ((foldX s s' 4, hh a z z' 4 - v), colW 4) ∈ insert ((foldX s s' i, 0), c) Q :=
    Finset.mem_insert_of_mem (hQ.mem hi.symm)
  have key : ∃ q ∈ insert ((foldX s s' i, (0 : ℝ)), c) Q, Wide q.1.1 b ∧ q.1.2 = hh a z z' l - v := by
    by_cases h : l = i
    · subst h
      exact ⟨_, Finset.mem_insert_self _ _, hw, by show (0 : ℝ) = _; rw [hv, sub_self]⟩
    · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem h), hw, rfl⟩
  obtain ⟨q, hq, hqw, e⟩ := key
  have h1 := sound_low hS hb hq hqw h4 (inner_foll foll_4 s s')
  rw [e, card_three] at h1
  change (2 : ℝ) - v < hh a z z' l - v + ((3 : ℕ) : ℝ) + 1 at h1
  push_cast at h1
  linarith

/-- **A leader in a view that is not sound applies rule B**, and `a` is the least height of a follower. -/
theorem breaks_of (hs : Ok s) (hs' : Ok s') (ha : a ≤ 1)
    (hQ : Sight (fun j => (foldX s s' j, hh a z z' j - v)) colW i Q) {b : ℝ} (hb : Base 6 b)
    (hw : Wide (foldX s s' i) b)
    (hS : ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX s s' i, 0), c) Q))
    (hg : GridStep 1 6 Finset.univ Q (foldX s s' i) t) : BreakAt 1 6 3 Q b (foldX s s' i) (a - v) t := by
  have hi0 : (0 : Fin 6) ≠ i := by rintro rfl; exact inner_foll foll_0 s s' b hb hw
  rcases hg with ⟨h, -⟩ | ⟨-, b', hb', hw', ⟨h, -⟩ | ⟨-, w, ⟨⟨q, hq, hf, e⟩, hlow⟩, ht⟩⟩
  · exact absurd hw (h b hb)
  · exact absurd h hS
  obtain rfl := wide_unique (by norm_num) hb hb' hw hw'
  rw [card_three] at ht
  have e' : w = a - v := by
    refine le_antisymm ?_ ?_
    · have h0 := inner_foll foll_0 s s'
      exact hlow _ (inner_tidy (hQ.mem hi0) h0) h0.foll
    · obtain ⟨h1, h2⟩ := tidy_inner (by norm_num) hq hf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have := hh_foll (z := z) (z' := z') ha (inner_isFoll hs hs' h2)
      rw [← e]
      show a - v ≤ hh a z z' j - v
      linarith
  rwa [e'] at ht

/-- **From `4` below all followers a leader goes sideways to `1/2`.** -/
theorem break_side {b : ℝ} (hd : 4 ≤ a - v) (hu : |foldX s s' i - b| ≠ 1 / 2)
    (ht : BreakAt 1 6 3 Q b (foldX s s' i) (a - v) t) : t = (b + outward 1 b (foldX s s' i) / 2, 0) := by
  rcases ht with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩⟩
  · exact absurd h hu
  · exact absurd h hu
  · exact h
  · exact absurd (by push_cast; linarith) h

/-- **From less than `4` below the lowest follower a leader goes down**, if not both leaders are at `1/2`. -/
theorem break_down (hs : Ok s) (hs' : Ok s') (ha : a ≤ 1) {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s' i) b)
    (hQ : Sight (fun j => (foldX s s' j, hh a z z' j - v)) colW i Q) (hd : a - v < 4)
    (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) (ht : BreakAt 1 6 3 Q b (foldX s s' i) (a - v) t) :
    t = (b + outward 1 b (foldX s s' i) * (2 / 5), a - 15 - v) := by
  have hi : IsFoll i → False := fun h => inner_foll h s s' b hb hw
  rcases ht with ⟨⟨h, l, hl, b', hb', hne, hw', hl', -⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨⟨-, -, h⟩, -⟩ | ⟨-, h⟩⟩⟩
  · exfalso
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    rcases lead_at hs hs' hb hw with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases lead_at hs hs' hb' hw' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩
    · exact hj rfl
    · exact hh' ⟨abs_half hs (e ▸ h), abs_half hs' (e' ▸ hl')⟩
    · exact hh' ⟨abs_half hs (e' ▸ hl'), abs_half hs' (e ▸ h)⟩
    · exact hj rfl
  · push_cast at h; linarith
  · exfalso
    have h0 := inner_foll foll_0 s s'
    have h4 := inner_foll foll_4 s s'
    have := h _ (inner_tidy (hQ.mem (j := 0) (by rintro rfl; exact hi foll_0)) h0) _
      (inner_tidy (hQ.mem (j := 4) (by rintro rfl; exact hi foll_4)) h4) h0.foll h4.foll
    change a - v = 2 - v at this
    linarith
  · rw [h]
    refine Prod.ext rfl ?_
    show a - v - 2 * ((3 : ℕ) : ℝ) - 3 - ((6 : ℕ) : ℝ) = a - 15 - v
    push_cast; ring

theorem out_l (u : ℝ) : outward 1 (-(5 / 2)) u = -1 := by
  unfold outward; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]

theorem out_r (u : ℝ) : outward 1 (5 / 2) u = 1 := by
  unfold outward; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]

theorem hy (a z z' : ℝ) : hh a z z' 1 ≠ hh a z z' 4 := by show (1 : ℝ) ≠ 2; norm_num

theorem ok_half : Ok (1 / 2) := ⟨by norm_num, le_rfl⟩
theorem ok_two : Ok (2 / 5) := ⟨by norm_num, by norm_num⟩

/-- Leader `2` goes sideways. -/
theorem dest_side_2 (hs : Ok s) (hs' : Ok s') (h2 : s ≠ 1 / 2) (ha : a ≤ 1) (hz : z ≤ -2) (hd : z + 4 ≤ a) :
    worldDest 1 (cexPos (spotX s s') (hh a z z') 2) (seesW (spotX s s') (hh a z z') 2) =
      pt (spotX (1 / 2) s' 2) z := by
  refine dest_grid hs hs' _ 2 (hy a z z') (fun h => h2 h.1) ok_half hs' fun Q t hQ hg => ?_
  have hB := breaks_of hs hs' ha hQ Caller.base_l (at_l hs s')
    (low_unsound hQ rfl (by decide) Caller.base_l (at_l hs s') hz) hg
  have hn : |foldX s s' 2 - -(5 / 2)| ≠ 1 / 2 := fun h => by
    rcases lead_at hs hs' Caller.base_l (at_l hs s') with ⟨-, -, e⟩ | ⟨h', -⟩
    · exact h2 (abs_half hs (e ▸ h))
    · exact absurd h' (by decide)
  rw [break_side (by show 4 ≤ a - z; linarith) hn hB, out_l]
  refine Prod.ext ?_ ?_
  · show -(5 / 2) + -1 / 2 = -(5 / 2) - 1 / 2; norm_num
  · show (0 : ℝ) = z - z; ring

/-- Leader `3` goes sideways. -/
theorem dest_side_3 (hs : Ok s) (hs' : Ok s') (h2 : s' ≠ 1 / 2) (ha : a ≤ 1) (hz : z' ≤ -2) (hd : z' + 4 ≤ a) :
    worldDest 1 (cexPos (spotX s s') (hh a z z') 3) (seesW (spotX s s') (hh a z z') 3) =
      pt (spotX s (1 / 2) 3) z' := by
  refine dest_grid hs hs' _ 3 (hy a z z') (fun h => h2 h.2) hs ok_half fun Q t hQ hg => ?_
  have hB := breaks_of hs hs' ha hQ Caller.base_r (at_r s hs')
    (low_unsound hQ rfl (by decide) Caller.base_r (at_r s hs') hz) hg
  have hn : |foldX s s' 3 - 5 / 2| ≠ 1 / 2 := fun h => by
    rcases lead_at hs hs' Caller.base_r (at_r s hs') with ⟨h', -⟩ | ⟨-, -, e⟩
    · exact absurd h' (by decide)
    · exact h2 (abs_half hs' (e ▸ h))
  rw [break_side (by show 4 ≤ a - z'; linarith) hn hB, out_r]
  refine Prod.ext ?_ ?_
  · show 5 / 2 + 1 / 2 = 5 / 2 + 1 / 2; rfl
  · show (0 : ℝ) = z' - z'; ring

/-- Leader `2` goes down. -/
theorem dest_down_2 (hs : Ok s) (hs' : Ok s') (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) (ha : a ≤ 1)
    (hlow : z ≤ -2 ∨ z' ≤ -2) (hd : a - z < 4) :
    worldDest 1 (cexPos (spotX s s') (hh a z z') 2) (seesW (spotX s s') (hh a z z') 2) =
      pt (spotX (2 / 5) s' 2) (a - 15) := by
  refine dest_grid hs hs' _ 2 (hy a z z') hh' ok_two hs' fun Q t hQ hg => ?_
  have hS := hlow.elim
    (low_unsound hQ rfl (by decide) Caller.base_l (at_l hs s'))
    (low_unsound hQ rfl (by decide) Caller.base_r (at_r s hs'))
  rw [break_down hs hs' ha Caller.base_l (at_l hs s') hQ hd hh'
    (breaks_of hs hs' ha hQ Caller.base_l (at_l hs s') hS hg), out_l]
  refine Prod.ext ?_ rfl
  show -(5 / 2) + -1 * (2 / 5) = -(5 / 2) - 2 / 5; ring

/-- Leader `3` goes down, if the places are not sound. -/
theorem dest_down_3 (hs : Ok s) (hs' : Ok s') (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) (ha : a ≤ 1)
    (hS : ∀ Q, Sight (fun j => (foldX s s' j, hh a z z' j - z')) colW 3 Q →
      ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX s s' 3, 0), c) Q))
    (hd : a - z' < 4) :
    worldDest 1 (cexPos (spotX s s') (hh a z z') 3) (seesW (spotX s s') (hh a z z') 3) =
      pt (spotX s (2 / 5) 3) (a - 15) := by
  refine dest_grid hs hs' _ 3 (hy a z z') hh' hs ok_two fun Q t hQ hg => ?_
  rw [break_down hs hs' ha Caller.base_r (at_r s hs') hQ hd hh'
    (breaks_of hs hs' ha hQ Caller.base_r (at_r s hs') (hS Q hQ) hg), out_r]
  refine Prod.ext ?_ rfl
  show 5 / 2 + 1 * (2 / 5) = 5 / 2 + 2 / 5; ring

/-- **The places of the start are not sound for leader `3`.**  All followers except `0` allow only `Ξ = 7/2`; then `0` is off
its row, and leader `2`, which has a smaller colour, is not on its row. -/
theorem start_unsound (Q : GridView 3) (hQ : Sight (fun j => (foldX 0 0 j, hh (1 / 4) 1 0 j - 0)) colW 3 Q) :
    ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX 0 0 3, 0), c) Q) := by
  rintro ⟨c, -, -, Ξ, hS | hF⟩
  all_goals
    have m0 : ((foldX 0 0 0, hh (1 / 4) 1 0 0 - 0), colW 0) ∈ insert ((foldX 0 0 3, 0), c) Q :=
      Finset.mem_insert_of_mem (hQ.mem (by decide))
    have m1 : ((foldX 0 0 1, hh (1 / 4) 1 0 1 - 0), colW 1) ∈ insert ((foldX 0 0 3, 0), c) Q :=
      Finset.mem_insert_of_mem (hQ.mem (by decide))
    have m2 : ((foldX 0 0 2, hh (1 / 4) 1 0 2 - 0), colW 2) ∈ insert ((foldX 0 0 3, 0), c) Q :=
      Finset.mem_insert_of_mem (hQ.mem (by decide))
    have m4 : ((foldX 0 0 4, hh (1 / 4) 1 0 4 - 0), colW 4) ∈ insert ((foldX 0 0 3, 0), c) Q :=
      Finset.mem_insert_of_mem (hQ.mem (by decide))
    have f0 := (inner_foll foll_0 0 0).foll
    have f1 := (inner_foll foll_1 0 0).foll
    have f4 := (inner_foll foll_4 0 0).foll
  · -- a service: a leader on its base column shows no signal, so every follower is on `Ξ` or on its row
    have good : ∀ j, IsFoll j → j ≠ 3 → hh (1 / 4) 1 0 j - 0 = Ξ ∨
        hh (1 / 4) 1 0 j - 0 = row Ξ (rk Finset.univ (colW j)) := by
      intro j hj hj3
      have hm : ((foldX 0 0 j, hh (1 / 4) 1 0 j - 0), colW j) ∈ insert ((foldX 0 0 3, 0), c) Q :=
        Finset.mem_insert_of_mem (hQ.mem hj3)
      rcases hS.2.1 _ hm (inner_foll hj 0 0).foll with h | ⟨b, hb, ho, -, l, hl, hw, e⟩
      · exact h
      · exfalso
        have hl1 : l.1.1 = b := by
          rcases Finset.mem_insert.1 hl with rfl | hl
          · obtain rfl := wide_unique (by norm_num) hb Caller.base_r hw (at_r 0 in_zero.ok)
            show (5 / 2 : ℝ) + 0 = _; ring
          · obtain ⟨k, -, rfl⟩ := (hQ l).1 hl
            rcases lead_at in_zero.ok in_zero.ok hb hw with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
            · show -(5 / 2 : ℝ) - 0 = _; ring
            · show (5 / 2 : ℝ) + 0 = _; ring
        have hk : 1 ≤ rk (Finset.univ : Finset (Fin 3)) (colW j) ∧ rk (Finset.univ : Finset (Fin 3)) (colW j) ≤ 3 := by
          generalize colW j = d
          fin_cases d
          · show 1 ≤ rk Finset.univ 0 ∧ rk Finset.univ 0 ≤ 3; rw [rk_0]; omega
          · show 1 ≤ rk Finset.univ 1 ∧ rk Finset.univ 1 ≤ 3; rw [rk_1]; omega
          · show 1 ≤ rk Finset.univ 2 ∧ rk Finset.univ 2 ≤ 3; rw [rk_2]; omega
        have hon : OnCol 6 (foldX 0 0 j) := by rw [foldX_foll hj]; exact (baseX_foll hj).2
        have hsg : Signals 6 Finset.univ (∅ : GridView 3) b l.1 Ξ (foldX 0 0 j, 0)
            (rk Finset.univ (colW j)) :=
          ⟨e, hk.1, by rw [card_three]; exact hk.2, ho, (inner_foll hj 0 0).foll, fun q hq => absurd hq (Finset.notMem_empty q)⟩
        have := signal_far hb hon hsg
        rw [hl1, sub_self, abs_zero] at this
        norm_num at this
    have g0 := good 0 foll_0 (by decide)
    have g1 := good 1 foll_1 (by decide)
    have g4 := good 4 foll_4 (by decide)
    change (1 / 4 : ℝ) - 0 = Ξ ∨ (1 / 4 : ℝ) - 0 = row Ξ (rk Finset.univ 2) at g0
    change (1 : ℝ) - 0 = Ξ ∨ (1 : ℝ) - 0 = row Ξ (rk Finset.univ 1) at g1
    change (2 : ℝ) - 0 = Ξ ∨ (2 : ℝ) - 0 = row Ξ (rk Finset.univ 0) at g4
    unfold row at g0 g1 g4
    rw [rk_2] at g0
    rw [rk_1] at g1
    rw [rk_0] at g4
    push_cast at g0 g1 g4
    rcases g4 with g4 | g4 <;> rcases g1 with g1 | g1 <;> rcases g0 with g0 | g0 <;> linarith
  · have o0 : off Finset.univ Ξ (((foldX 0 0 0, hh (1 / 4) 1 0 0 - 0), colW 0) : (ℝ × ℝ) × Fin 3) = 15 / 4 - Ξ := by
      show (1 / 4 : ℝ) - 0 - (Ξ - ((rk Finset.univ 2 : ℕ) + 1 / 2)) = _
      rw [rk_2]; push_cast; ring
    have o1 : off Finset.univ Ξ (((foldX 0 0 1, hh (1 / 4) 1 0 1 - 0), colW 1) : (ℝ × ℝ) × Fin 3) = 7 / 2 - Ξ := by
      show (1 : ℝ) - 0 - (Ξ - ((rk Finset.univ 1 : ℕ) + 1 / 2)) = _
      rw [rk_1]; push_cast; ring
    have o4 : off Finset.univ Ξ (((foldX 0 0 4, hh (1 / 4) 1 0 4 - 0), colW 4) : (ℝ × ℝ) × Fin 3) = 7 / 2 - Ξ := by
      show (2 : ℝ) - 0 - (Ξ - ((rk Finset.univ 0 : ℕ) + 1 / 2)) = _
      rw [rk_0]; push_cast; ring
    have hΞ : Ξ = 7 / 2 := by
      by_contra hne
      have hne' : (7 / 2 : ℝ) - Ξ ≠ 0 := fun h => hne (by linarith)
      have := ((hF.1 _ m4 f4).2 (by rw [o4]; exact hne')).1 _ m1 f1 (by rw [o1]; exact hne')
      exact absurd this (by decide)
    have hT := ((hF.1 _ m0 f0).2 (by rw [o0, hΞ]; norm_num)).2.2
    have hP := (hT _ Caller.base_l _ m2 (at_l in_zero.ok 0)).2.1 (by decide)
    have h2 : (1 : ℝ) - 0 = Ξ - ((rk Finset.univ 0 : ℕ) + 1 / 2) := hP.2.2
    rw [rk_0, hΞ] at h2
    norm_num at h2

/-! ## The states of the run -/

/-- The event runs of the sixth revision on this world, for the least move `1/8`. -/
abbrev CRun := SepERun (axesAt (1 / 8)) program tw.1 tw.junk

/-- The states of these runs. -/
abbrev CState := EState (colouredSystem (axesAt (1 / 8)) 6 3) (Fin 3)

/-- The algorithm of these runs. -/
abbrev alg := progAlg (axesAt (1 / 8)) program 6 3 tw.junk

/-- The paths of these runs. -/
abbrev ways := colouredPaths (axesAt (1 / 8)) 6 3

/-- The phase of a robot with the pending target `t`. -/
def phaseW : Option P → Phase (colouredSystem (axesAt (1 / 8)) 6 3)
  | none => .idle
  | some y => .moving y

/-- The state with abscissae `x`, heights `y` and pending targets `t`. -/
def stW (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : CState :=
  ⟨fun i => ((cexPos x y i, colW i), colW i), fun i => phaseW (t i)⟩

/-- The state occurs in a run from the start with frames of the axes. -/
def Occ (S : CState) : Prop :=
  ∃ r : CRun, r.c₀ = startConf (axesAt (1 / 8)) Caller.team ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧ ∃ N, r.state N = S

theorem Occ.step {S : CState} (h : Occ S) (τ : ℝ) (e : Ev 6 P) : Occ (S.run alg ways (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N, rfl⟩ := h
  exact ⟨glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N (fun _ => e)
      (fun _ => stopAdv τ), h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ, N + 1,
    glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N e (stopAdv τ)⟩

theorem Occ.congr {S S' : CState} (h : Occ S) (e : S' = S) : Occ S' := e ▸ h

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Can (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop := Occ (stW x y t)

theorem Can.start : Can (spotX 0 0) (hh (1 / 4) 1 0) fun _ => none := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 8)) program Caller.team tw.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, ?_⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CState) = _
  rw [hr.1]
  rfl

section moves

variable {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- *Look* and *Compute*; the move ends at `q`, the destination or a stop on the way. -/
theorem Can.look (h : Can x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (seesW x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Can x y t' := by
  subst ht
  have hp : (stW x y t).phase i = .idle := by
    show phaseW (t i) = _
    rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have h3 := (Occ.step h τ (.look i)).step τ (.compute i)
  have e := run_look_compute (alg := alg) (paths := ways) _ (stopAdv τ) (stopAdv τ) i hp
  refine h3.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseW (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseW (Function.update t i (some q) j) = phaseW (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot ends its *Move*. -/
theorem Can.arrive (h : Can x y t) (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b) (ht : t' = Function.update t i none) :
    Can x' y' t' := by
  subst hx hy ht
  have hp : (stW x y t).phase i = .moving (pt a b) := by
    show phaseW (t i) = _
    rw [hi]; rfl
  have e := run_arrive (alg := alg) (paths := ways) _ (stopAdv 1) i (pt a b) hp
  refine (Occ.step h 1 (.arrive i)).congr
    ((EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).trans e.symm)
  · show ((pt (Function.update x i a i) (Function.update y i b i), colW i), colW i) = _
    rw [Function.update_self, Function.update_self]; rfl
  · show ((pt (Function.update x i a j) (Function.update y i b j), colW j), colW j) = _
    rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
  · show phaseW (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseW (Function.update t i none j) = phaseW (t j)
    rw [Function.update_of_ne hj]

end moves

/-- **A stop on the way down**, at the height `e`, at least `1/8` below the place. -/
theorem stop_down {x₀ x₁ h h' e : ℝ} (h1 : h' < e) (h2 : e + 1 / 8 ≤ h) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (pt x₀ h) (pt x₁ h') ∧
      pt (x₀ + τ * (x₁ - x₀)) e = pt x₀ h + τ • (pt x₁ h' - pt x₀ h) := by
  have h0 : 0 < h - h' := by linarith
  have e1 : (h - e) / (h - h') * (h - h') = h - e := div_mul_cancel₀ _ h0.ne'
  have hτ : 0 < (h - e) / (h - h') := div_pos (by linarith) h0
  refine ⟨(h - e) / (h - h'), hτ, (div_lt_one h0).2 (by linarith), ?_, ?_⟩
  · have h3 : h - h' ≤ dist (pt x₀ h) (pt x₁ h') := by
      have := PiLp.norm_apply_le (pt x₀ h - pt x₁ h') 1
      rw [dist_eq_norm]
      refine le_trans ?_ this
      show _ ≤ ‖pt x₀ h 1 - pt x₁ h' 1‖
      rw [pt_one, pt_one]; exact le_abs_self _
    calc (1 / 8 : ℝ) ≤ h - e := by linarith
      _ = (h - e) / (h - h') * (h - h') := e1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hτ.le
  · refine (eq_pt ?_ ?_).symm
    · show pt x₀ h 0 + (h - e) / (h - h') * (pt x₁ h' 0 - pt x₀ h 0) = _
      rw [pt_zero, pt_zero]
    · show pt x₀ h 1 + (h - e) / (h - h') * (pt x₁ h' 1 - pt x₀ h 1) = _
      rw [pt_one, pt_one]
      linarith

/-- The pending targets of the robots `0`, `2` and `3`. -/
def pd (u v w : Option P) : Fin 6 → Option P := ![u, none, v, w, none, none]

variable {u v₂ v₃ : Option P}

theorem pd_none : (fun _ => none) = pd none none none := by funext j; fin_cases j <;> rfl

theorem pd_0 (q : Option P) : pd q v₂ v₃ = Function.update (pd u v₂ v₃) 0 q :=
  update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
theorem pd_2 (q : Option P) : pd u q v₃ = Function.update (pd u v₂ v₃) 2 q :=
  update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
theorem pd_3 (q : Option P) : pd u v₂ q = Function.update (pd u v₂ v₃) 3 q :=
  update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj

/-! ### The moves of the run -/

theorem Can.end0 {b : ℝ} (h : Can (spotX s s') (hh a z z') (pd (some (pt (-(5 / 2)) b)) v₂ v₃)) :
    Can (spotX s s') (hh b z z') (pd none v₂ v₃) :=
  h.arrive 0 _ _ rfl (update_ext rfl fun _ _ => rfl)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (pd_0 _)

theorem Can.end2 {r h₁ : ℝ} (h : Can (spotX s s') (hh a z z') (pd u (some (pt (spotX r s' 2) h₁)) v₃)) :
    Can (spotX r s') (hh a h₁ z') (pd u none v₃) :=
  h.arrive 2 _ _ rfl (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (pd_2 _)

theorem Can.end3 {s₀ r h₁ : ℝ} (h : Can (spotX s s') (hh a z z') (pd u v₂ (some (pt (spotX s₀ r 3) h₁)))) :
    Can (spotX s r) (hh a z h₁) (pd u v₂ none) :=
  h.arrive 3 _ _ rfl (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (pd_3 _)

/-- The offset where a leader stops on its way to `2/5` is less than `1/2`. -/
theorem stop_ok (hs : Ok s) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    Ok (s + τ * (2 / 5 - s)) ∧ s + τ * (2 / 5 - s) < 1 / 2 := by
  have a1 : 0 < (1 - τ) * (s + 1 / 3) := mul_pos (by linarith) (by linarith [hs.1])
  have a2 : 0 ≤ (1 - τ) * (1 / 2 - s) := mul_nonneg (by linarith) (by linarith [hs.2])
  have h3 : s + τ * (2 / 5 - s) < 1 / 2 := by nlinarith
  exact ⟨⟨by nlinarith, h3.le⟩, h3⟩

/-- Leader `2` looks and goes down; it is stopped at the height `e`. -/
theorem Can.down2 {e : ℝ} (h : Can (spotX s s') (hh a z z') (pd u none v₃)) (hs : Ok s) (hs' : Ok s')
    (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) (ha : a ≤ 1) (hlow : z ≤ -2 ∨ z' ≤ -2) (hd : a - z < 4) (he : a - 15 < e)
    (he' : e + 1 / 8 ≤ z) :
    ∃ r, Ok r ∧ r < 1 / 2 ∧ Can (spotX s s') (hh a z z') (pd u (some (pt (spotX r s' 2) e)) v₃) := by
  obtain ⟨τ, t0, t1, h1, h2⟩ := stop_down (x₀ := spotX s s' 2) (x₁ := spotX (2 / 5) s' 2) he he'
  obtain ⟨k1, k2⟩ := stop_ok hs t0 t1
  refine ⟨_, k1, k2, h.look 2 rfl τ (dest_down_2 hs hs' hh' ha hlow hd) (.inr ⟨t0.le, t1, h1, ?_⟩) (pd_2 _)⟩
  refine Eq.trans ?_ h2
  congr 1
  show -(1 / 2) - (s + τ * (2 / 5 - s)) = -(1 / 2) - s + τ * (-(1 / 2) - 2 / 5 - (-(1 / 2) - s))
  ring

/-- Leader `3` looks and goes down; it is stopped at the height `e`. -/
theorem Can.down3 {e : ℝ} (h : Can (spotX s s') (hh a z z') (pd u v₂ none)) (hs : Ok s) (hs' : Ok s')
    (hh' : ¬ (s = 1 / 2 ∧ s' = 1 / 2)) (ha : a ≤ 1)
    (hS : ∀ Q, Sight (fun j => (foldX s s' j, hh a z z' j - z')) colW 3 Q →
      ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX s s' 3, 0), c) Q))
    (hd : a - z' < 4) (he : a - 15 < e) (he' : e + 1 / 8 ≤ z') :
    ∃ r, Ok r ∧ r < 1 / 2 ∧ Can (spotX s s') (hh a z z') (pd u v₂ (some (pt (spotX s r 3) e))) := by
  obtain ⟨τ, t0, t1, h1, h2⟩ := stop_down (x₀ := spotX s s' 3) (x₁ := spotX s (2 / 5) 3) he he'
  obtain ⟨k1, k2⟩ := stop_ok hs' t0 t1
  refine ⟨_, k1, k2, h.look 3 rfl τ (dest_down_3 hs hs' hh' ha hS hd) (.inr ⟨t0.le, t1, h1, ?_⟩) (pd_3 _)⟩
  refine Eq.trans ?_ h2
  congr 1
  show 1 / 2 + (s' + τ * (2 / 5 - s')) = 1 / 2 + s' + τ * (1 / 2 + 2 / 5 - (1 / 2 + s'))
  ring

theorem low_3 (hs' : Ok s') (hz : z' ≤ -2) (Q : GridView 3)
    (hQ : Sight (fun j => (foldX s s' j, hh a z z' j - z')) colW 3 Q) :
    ¬ ∃ c ∈ (Finset.univ : Finset (Fin 3)), Sound 6 Finset.univ (insert ((foldX s s' 3, 0), c) Q) :=
  low_unsound hQ rfl (by decide) Caller.base_r (at_r s hs') hz

/-! ### The round -/

/-- **The state of the round**: follower `0` is at `A` with the old target `B`, and both leaders wait at `A - 4`, not at
`1/2`. -/
def Round (A B : ℝ) : Prop :=
  (B + 1 / 8 ≤ A ∧ A + 1 / 8 ≤ B + 4 ∧ A ≤ 1) ∧ ∃ s s', (Ok s ∧ s < 1 / 2) ∧ (Ok s' ∧ s' < 1 / 2) ∧
    Can (spotX s s') (hh A (A - 4) (A - 4)) (pd (some (pt (-(5 / 2)) B)) none none)

/-- **The first moves**: follower `0` gets its target, and both leaders break down to `4` below it. -/
theorem Round.first : Round (1 / 4) 0 := by
  have h := Can.start
  rw [pd_none] at h
  have h := h.look 0 rfl 1 (t' := pd (some (pt (-(5 / 2)) 0)) none none) Caller.dest_0 (.inl ⟨rfl, rfl⟩) (pd_0 _)
  obtain ⟨r', k1, k2, h⟩ := h.down3 (e := 1 / 4 - 4) in_zero.ok in_zero.ok (fun h => by norm_num at h) (by norm_num)
    start_unsound (by norm_num) (by norm_num) (by norm_num)
  have h := h.end3
  obtain ⟨r, k3, k4, h⟩ := h.down2 (e := 1 / 4 - 4) in_zero.ok k1 (fun h => by norm_num at h) (by norm_num)
    (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, r, r', ⟨k3, k4⟩, ⟨k1, k2⟩, h.end2⟩

/-- **One round.**  The break is complete for a moment, with an old target of leader `3`; follower `0` looks then, and gets
the height of the leaders as its new target. -/
theorem Round.next {A B : ℝ} (h : Round A B) : Round B (A - 4) := by
  obtain ⟨⟨h1, h2, h3⟩, s, s', ⟨k1, k2⟩, ⟨k3, k4⟩, h⟩ := h
  have hB : B ≤ 1 := by linarith
  -- both leaders look: sideways to `1/2`
  have h := h.look 2 rfl 1 (dest_side_2 k1 k3 k2.ne h3 (by linarith) (by linarith)) (.inl ⟨rfl, rfl⟩) (pd_2 _)
  have h := h.look 3 rfl 1 (dest_side_3 k1 k3 k4.ne h3 (by linarith) (by linarith)) (.inl ⟨rfl, rfl⟩) (pd_3 _)
  -- leader `3` arrives, and the follower ends its old move
  have h := h.end3.end0
  -- leader `3` looks: a follower is less than `4` above, so it goes down
  obtain ⟨r', j1, j2, h⟩ := h.down3 (e := B - 4) k1 ok_half (fun h => k2.ne h.1) hB (low_3 ok_half (by linarith))
    (by linarith) (by linarith) (by linarith)
  -- leader `2` arrives at `1/2`: now the break is complete
  have h := h.end2
  have hD := dest_sink (hh B (A - 4) (A - 4)) 0 (hy _ _ _) rfl fun j => by
    fin_cases j
    · show A - 4 ≤ B; linarith
    · show A - 4 ≤ 1; linarith
    · exact le_rfl
    · exact le_rfl
    · show A - 4 ≤ 2; linarith
    · show A - 4 ≤ 1; linarith
  have h := h.look 0 rfl 1 (t' := pd (some (pt (-(5 / 2)) (A - 4))) none (some (pt (spotX s r' 3) (B - 4)))) hD
    (.inl ⟨rfl, rfl⟩) (pd_0 _)
  -- leader `3` ends its move, and leader `2` goes down too
  have h := h.end3
  obtain ⟨r, j3, j4, h⟩ := h.down2 (e := B - 4) ok_half j1 (fun h => j2.ne h.2) hB (.inl (by linarith))
    (by linarith) (by linarith) (by linarith)
  exact ⟨⟨by linarith, by linarith, hB⟩, r, r', ⟨j3, j4⟩, ⟨j1, j2⟩, h.end2⟩

theorem rounds : ∀ k : ℕ, Round (1 / 4 - 4 * k) (0 - 4 * k)
  | 0 => by simpa using Round.first
  | k + 1 => by
    have h := (rounds k).next.next
    have e1 : (1 / 4 : ℝ) - 4 * k - 4 = 1 / 4 - 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have e2 : (0 : ℝ) - 4 * k - 4 = 0 - 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [e1, e2] at h

/-- **After `2 k` rounds**: all robots are idle, leader `3` is `4` below follower `0`, and `0` is at the height `-4 k`. -/
theorem deep_state (k : ℕ) : ∃ s s' z, Ok s ∧ Ok s' ∧
    Can (spotX s s') (hh (0 - 4 * k) z (0 - 4 * k - 4)) fun _ => none := by
  obtain ⟨⟨h1, h2, h3⟩, s, s', ⟨k1, k2⟩, ⟨k3, k4⟩, h⟩ := rounds k
  have h := h.end0
  obtain ⟨r', j1, j2, h⟩ := h.down3 (e := 0 - 4 * k - 4) k1 k3 (fun h => k2.ne h.1) (by linarith)
    (low_3 k3 (by linarith)) (by linarith) (by linarith) (by linarith)
  refine ⟨s, r', 1 / 4 - 4 * k - 4, k1, j1, ?_⟩
  rw [pd_none]
  exact h.end3

/-! ## The slow end: every move is stopped after `1/8` -/

/-- The places of a state. -/
abbrev plcOf (S : CState) (i : Fin 6) : P := (S.conf i).1.1

/-- **One event with the shortest moves**: every target is at most `1/8` away, and no robot moves farther than `1/8`. -/
theorem slow_step {S S' : CState} (hc : Columns.Coloured colW S)
    (h : ∀ i, dist (plcOf S i) (Two.aimBy program S i) ≤ 1 / 8) (e : Ev 6 P)
    (hS : S' = S.run alg ways (stopAdv 0) e) :
    Columns.Coloured colW S' ∧ (∀ i, dist (plcOf S' i) (Two.aimBy program S' i) ≤ 1 / 8) ∧
      ∀ i, dist (plcOf S i) (plcOf S' i) ≤ 1 / 8 := by
  obtain ⟨hc', hcase⟩ := Two.run_casesBy program tw.junk S hc (stopAdv 0) e S' hS
  refine ⟨hc', ?_⟩
  change (plcOf S' = plcOf S ∧ Two.aimBy program S' = Two.aimBy program S) ∨
    (∃ i, ∃ q ∈ segment ℝ (plcOf S i) (Two.aimBy program S i),
      plcOf S' = Function.update (plcOf S) i q ∧ Two.aimBy program S' = Two.aimBy program S) ∨
    ∃ i, S.phase i = .idle ∧ plcOf S' = plcOf S ∧ Two.aimBy program S' = Function.update (Two.aimBy program S) i
      (Two.stopBy program (1 / 8) (stopAdv 0) S.seen i) at hcase
  have h0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, -, hp, hg⟩
  · rw [hp, hg]; exact ⟨h, fun i => by rw [dist_self]; exact h0⟩
  · rw [hp, hg]
    obtain ⟨β, b0, b1, hβ⟩ := Two.Pre.seg hq
    have eq : q = plcOf S i + β • (Two.aimBy program S i - plcOf S i) := AxisMap.ext_P (hβ 0) (hβ 1)
    have d1 : dist (plcOf S i) q = β * dist (plcOf S i) (Two.aimBy program S i) := by
      rw [eq, dist_self_add_right, norm_smul, ← dist_eq_norm, dist_comm (Two.aimBy program S i), Real.norm_of_nonneg b0]
    have d2 : dist q (Two.aimBy program S i) = (1 - β) * dist (plcOf S i) (Two.aimBy program S i) := by
      have e : q - Two.aimBy program S i = (1 - β) • (plcOf S i - Two.aimBy program S i) := by rw [eq]; module
      rw [dist_eq_norm q, e, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - β), ← dist_eq_norm]
    have hi := h i
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      nlinarith [mul_nonneg b0 (dist_nonneg (x := plcOf S j) (y := Two.aimBy program S j))]
    · rw [Function.update_of_ne hj]; exact h j
    · subst hj; rw [Function.update_self]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (dist_nonneg (x := plcOf S j) (y := Two.aimBy program S j))]
    · rw [Function.update_of_ne hj, dist_self]; exact h0
  · rw [hp, hg]
    refine ⟨fun j => ?_, fun j => by rw [dist_self]; exact h0⟩
    by_cases hj : j = i
    swap
    · rw [Function.update_of_ne hj]; exact h j
    subst hj
    rw [Function.update_self]
    have key : ∀ p D : P, dist p (stopPoint p D 0 (1 / 8)) ≤ 1 / 8 := by
      intro p D
      unfold stopPoint
      rw [dite_eq_right (by norm_num), dite_eq_right (by rintro ⟨-, h⟩; rw [zero_mul] at h; norm_num at h)]
      split_ifs with h3
      · have hD : 0 < dist p D := lt_of_lt_of_le h3.1 h3.2
        rw [dist_self_add_right, norm_smul, ← dist_eq_norm, dist_comm D p, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hD.ne']
      · by_contra hc
        exact h3 ⟨by norm_num, (not_le.1 hc).le⟩
    exact key _ _

section tail

variable (r : CRun) (N : ℕ)

/-- The run `r` up to time `N`; then robot after robot makes a cycle, with the shortest moves. -/
abbrev slow : CRun :=
  glue (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N tailEv fun _ => stopAdv 0

theorem slow_ev (u : ℕ) : (slow r N).ev (N + u) = tailEv u :=
  glue_ev (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N tailEv _ u

theorem slow_succ (u : ℕ) {e : Ev 6 P} (he : tailEv u = e) :
    (slow r N).state (N + u + 1) = ((slow r N).state (N + u)).run alg ways (stopAdv 0) e := by
  have h1 : (slow r N).adv (N + u) = stopAdv 0 := ite_eq_right (by omega)
  exact congrArg₂ (fun a e => ((slow r N).state (N + u)).run alg ways a e) h1 ((slow_ev r N u).trans he)

variable {r N}

/-- **After `u` events of the slow end no robot is farther than `u/8` from where it was.** -/
theorem slow_near (hc : Columns.Coloured colW ((slow r N).state N)) (hi : ∀ i, ((slow r N).state N).phase i = .idle)
    (u : ℕ) : Columns.Coloured colW ((slow r N).state (N + u)) ∧
      (∀ i, dist (plcOf ((slow r N).state (N + u)) i) (Two.aimBy program ((slow r N).state (N + u)) i) ≤ 1 / 8) ∧
      ∀ i, dist (plcOf ((slow r N).state N) i) (plcOf ((slow r N).state (N + u)) i) ≤ u * (1 / 8) := by
  induction u with
  | zero =>
    refine ⟨hc, fun i => ?_, fun i => ?_⟩
    · have : Two.aimBy program ((slow r N).state N) i = plcOf ((slow r N).state N) i := by
        unfold Two.aimBy; rw [hi i]
      show dist (plcOf ((slow r N).state N) i) (Two.aimBy program ((slow r N).state N) i) ≤ _
      rw [this, dist_self]; norm_num
    · show dist (plcOf ((slow r N).state N) i) (plcOf ((slow r N).state N) i) ≤ _
      rw [dist_self]; norm_num
  | succ u ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k1, k2, k3⟩ := slow_step h1 h2 (tailEv u) (slow_succ r N u rfl)
    refine ⟨k1, k2, fun i => (dist_triangle _ (plcOf ((slow r N).state (N + u)) i) _).trans ?_⟩
    have : dist (plcOf ((slow r N).state (N + u)) i) (plcOf ((slow r N).state (N + (u + 1))) i) ≤ 1 / 8 := k3 i
    push_cast
    linarith [h3 i]

/-- One block of four events is one cycle of one robot. -/
theorem slow_block (k : ℕ) (hi : ∀ i, ((slow r N).state (N + 4 * k)).phase i = .idle) {j : Fin 6}
    (hj : (j : ℕ) = k % 6) :
    (slow r N).Looks (N + (4 * k + 1)) j ∧ (slow r N).Completes (N + (4 * k + 3)) j ∧
      ∀ i, ((slow r N).state (N + 4 * (k + 1))).phase i = .idle := by
  have hrob : ∀ u < 4, (⟨(4 * k + u) / 4 % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = j := fun u hu => by
    exact Fin.ext (by show (4 * k + u) / 4 % 6 = (j : ℕ); omega)
  have t0 : (tailEv (4 * k) : Ev 6 P) = .arrive j := by
    rw [← hrob 0 (by norm_num)]; exact ite_eq_left (by omega)
  have t1 : (tailEv (4 * k + 1) : Ev 6 P) = .look j := by
    rw [← hrob 1 (by norm_num)]; exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
  have t2 : (tailEv (4 * k + 2) : Ev 6 P) = .compute j := by
    rw [← hrob 2 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left (by omega)))
  have t3 : (tailEv (4 * k + 3) : Ev 6 P) = .arrive j := by
    rw [← hrob 3 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  have s1 : (slow r N).state (N + (4 * k + 1)) = (slow r N).state (N + 4 * k) := by
    refine (slow_succ r N (4 * k) t0).trans ?_
    simp only [EState.run, hi j]
  have p1 : ∀ i, ((slow r N).state (N + (4 * k + 1))).phase i = .idle := by rw [s1]; exact hi
  have s2 := (slow_succ r N (4 * k + 1) t1).trans (run_look (alg := alg) (paths := ways) _ (stopAdv 0) j (p1 j))
  have p2 : ((slow r N).state (N + (4 * k + 2))).phase j =
      .looked (stopAdv 0) ((slow r N).state (N + (4 * k + 1))).seen :=
    (congrArg (fun S : CState => S.phase j) s2).trans (Function.update_self ..)
  have p2' : ∀ i, i ≠ j → ((slow r N).state (N + (4 * k + 2))).phase i = .idle := fun i hne =>
    (congrArg (fun S : CState => S.phase i) s2).trans ((Function.update_of_ne hne _ _).trans (p1 i))
  have s3 := (slow_succ r N (4 * k + 2) t2).trans
    (run_compute (alg := alg) (paths := ways) _ (stopAdv 0) (stopAdv 0) _ j p2)
  have p3 : ∃ y, ((slow r N).state (N + (4 * k + 3))).phase j = .moving y :=
    ⟨_, (congrArg (fun S : CState => S.phase j) s3).trans (Function.update_self ..)⟩
  have p3' : ∀ i, i ≠ j → ((slow r N).state (N + (4 * k + 3))).phase i = .idle := fun i hne =>
    (congrArg (fun S : CState => S.phase i) s3).trans ((Function.update_of_ne hne _ _).trans (p2' i hne))
  refine ⟨⟨(slow_ev r N _).trans t1, p1 j⟩, ⟨(slow_ev r N _).trans t3, p3⟩, fun i => ?_⟩
  obtain ⟨y, hy⟩ := p3
  have s4 := (slow_succ r N (4 * k + 3) t3).trans (run_arrive (alg := alg) (paths := ways) _ (stopAdv 0) j y hy)
  show ((slow r N).state (N + (4 * k + 3) + 1)).phase i = _
  by_cases hne : i = j
  · subst hne
    exact (congrArg (fun S : CState => S.phase i) s4).trans (Function.update_self ..)
  · exact (congrArg (fun S : CState => S.phase i) s4).trans ((Function.update_of_ne hne _ _).trans (p3' i hne))

theorem slow_idle (hi : ∀ i, ((slow r N).state N).phase i = .idle) :
    ∀ k i, ((slow r N).state (N + 4 * k)).phase i = .idle
  | 0 => hi
  | k + 1 => (slow_block k (slow_idle hi k) (j := ⟨k % 6, Nat.mod_lt _ (by norm_num)⟩) rfl).2.2

/-- **`24` events are an epoch.** -/
theorem slow_epochs (hi : ∀ i, ((slow r N).state N).phase i = .idle) :
    ∀ E, (slow r N).EpochsBetween E N (N + 24 * E)
  | 0 => le_rfl
  | E + 1 => by
    refine epochs_snoc (t := N + 24 * E) ⟨by omega, fun i => ?_⟩ (slow_epochs hi E)
    have h6 : (i : ℕ) < 6 := i.isLt
    obtain ⟨h1, h2, -⟩ := slow_block (6 * E + i) (slow_idle hi _) (j := i) (by omega)
    exact ⟨_, _, by omega, by omega, by omega, h1, h2⟩

end tail

/-- **The bad runs**: for every number `E` of epochs an admitted run and a time `s` with a deep leader, such that `E` epochs
later the level row has not begun. -/
theorem bad_run (E : ℕ) : ∃ r : CRun, EAdmitted (axesAt (1 / 8)) tw.1 r ∧ ∃ s,
    Deep (palette colW).card (shape 6 1 0 (r.posAt s)) (shape 6 1 0 (aimAt r s)) ∧
      r.EpochsBetween E s (s + 24 * E) ∧
      ∀ u, s ≤ u → u ≤ s + 24 * E → ¬ RowPhase (r.posAt u) (aimAt r u) := by
  obtain ⟨o, o', z, ho, ho', r, h0, hf, N, hN⟩ := deep_state (2 * E)
  have hst : (slow r N).state N = stW (spotX o o') (hh (0 - 4 * (2 * E : ℕ)) z (0 - 4 * (2 * E : ℕ) - 4)) fun _ => none :=
    (glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N tailEv _ N le_rfl).trans hN
  have hi : ∀ i, ((slow r N).state N).phase i = .idle := fun i => by rw [hst]; rfl
  have hc : Columns.Coloured colW ((slow r N).state N) := by rw [hst]; exact fun i => ⟨rfl, rfl⟩
  have hp : plcOf ((slow r N).state N) = cexPos (spotX o o') (hh (0 - 4 * (2 * E : ℕ)) z (0 - 4 * (2 * E : ℕ) - 4)) := by
    rw [hst]; rfl
  have hE : (0 : ℝ) ≤ ((2 * E : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨slow r N, ⟨h0, glue_fair (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N _,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 3) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 0⟩, N, ?_, slow_epochs hi E, fun u h1 h2 => ?_⟩
  · -- deep
    have e1 : (slow r N).posAt N = cexPos (spotX o o') (hh (0 - 4 * (2 * E : ℕ)) z (0 - 4 * (2 * E : ℕ) - 4)) := hp
    have e2 : aimAt (slow r N) N = (slow r N).posAt N := by
      funext i
      show Two.aimBy program ((slow r N).state N) i = _
      unfold Two.aimBy; rw [hi i]; rfl
    rw [e2, e1, pal_univ, card_three, funext (shape_at ho ho' _)]
    refine ⟨5 / 2, 3, ⟨Caller.base_r, Dodge.wide_r ho'⟩, fun f hf => ?_⟩
    have h := hh_foll (a := 0 - 4 * (2 * E : ℕ)) (z := z) (z' := 0 - 4 * (2 * E : ℕ) - 4) (by linarith)
      (inner_isFoll ho ho' hf)
    have h' : (0 - 4 * ((2 * E : ℕ) : ℝ) - 4) + ((3 : ℕ) : ℝ) + 1 ≤
        hh (0 - 4 * (2 * E : ℕ)) z (0 - 4 * (2 * E : ℕ) - 4) f := by push_cast at h ⊢; linarith
    exact ⟨⟨h', h'⟩, h', h'⟩
  · -- robot `1` is still above robot `0`
    rintro ⟨_, _, _, hrow⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hnear := (slow_near hc hi d).2.2
    have hd : (d : ℝ) ≤ 24 * E := by exact_mod_cast (by omega : d ≤ 24 * E)
    have key : ∀ i, |(plcOf ((slow r N).state N) i) 1 - (plcOf ((slow r N).state (N + d)) i) 1| ≤ 3 * E := fun i => by
      have h := PiLp.norm_apply_le (plcOf ((slow r N).state N) i - plcOf ((slow r N).state (N + d)) i) 1
      rw [← dist_eq_norm] at h
      have h' := h.trans (hnear i)
      change |(plcOf ((slow r N).state N) i) 1 - (plcOf ((slow r N).state (N + d)) i) 1| ≤ _ at h'
      linarith
    have k0 := key 0
    have k1 := key 1
    rw [hp] at k0 k1
    change |pt _ (0 - 4 * ((2 * E : ℕ) : ℝ)) 1 - _| ≤ _ at k0
    change |pt _ (1 : ℝ) 1 - _| ≤ _ at k1
    rw [pt_one] at k0 k1
    have e := hrow.row (0 : Fin 6) (1 : Fin 6)
    change (plcOf ((slow r N).state (N + d)) 0) 1 = (plcOf ((slow r N).state (N + d)) 1) 1 at e
    have a0 := (abs_le.1 k0).1
    have a1 := (abs_le.1 k1).2
    have hE' : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    push_cast at a0
    linarith

end Chain

/-- **`CommitEnds6` is false**: no bound `C · epochs` holds for the time from a deep leader to the level row. -/
theorem not_commitEnds6 : ¬ CommitEnds6 := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, s, hD, hE, hno⟩ := Chain.bad_run (C * epochs (1 / 8) Caller.tw.1)
  obtain ⟨u, h1, h2, h3⟩ := h (1 / 8) (by norm_num) Caller.tw (by show 5 ≤ 6; norm_num)
    ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩ r hr 1 0 (Dodge.frame_at Dodge.in_zero.ok Dodge.in_zero.ok _) s (.inl hD) _ hE
  exact hno u h1 h2 h3

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six
