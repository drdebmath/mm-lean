module

public import MobilityMatters.Survey.Separation.Async.SevenMoreLoss
public import MobilityMatters.Survey.Separation.Async.SevenQuietInstance

@[expose] public section

/-!
# Seventh revision for `separation/async`: two wrong calls before the first complete break, 39/10 rows lost in all (`n = 7`)

Hub task 7339, continues task 7329.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenMoreLoss` shows that after a call as in `Fell` (all other followers rest on their rows) nothing more is lost before the first complete break.
The brief asks whether every loss before that break is such a call, and whether at most `κ - 1` rows are lost in all, `κ` the number of colours.
**Both are false for `n = 7`**: one admitted run from idle robots has two calls to a wrong row, neither is `Fell`, and two robots lose rows at once.

| source | Lean | status |
|---|---|---|
| ours: before a complete break every loss of rows is a call as in `Fell` (`n = 7`) | `SevenLossCalls.OnlyFell` | **REFUTED**: `not_onlyFell` (`δ = 1/100`, three colours) |
| ours: before a complete break at most `κ - 1` rows are lost in all (`n = 7`) | `SevenLossCalls.TotalLoss` | **REFUTED**: `not_totalLoss`; `39/10` rows instead of `2` (`lost_big`) |
| ours: the run behind both, with the places and targets at the two calls | `two_calls` | PROVED (`n = 7`, three colours, least move `0 < δ <= 1/100` of the spacing, start of idle robots on a level row) |
| ours: neither call is `Fell`, for any row, follower and rank | `calls_not_fell` | PROVED (for these two states) |
| ours: seven robots, event runs from any start | `chain_ext`, `fair_run`, `start_dest` | PROVED (`n = 7`, three colours; the proofs of `SevenIdleLoss` and `SevenQuietInstance` with a free start) |
| ours: a true bound on the loss for `n = 7` | none | NOT STATED, open |
| ours: odd `n >= 9` | none | NOT STATED, open |

No theorem has an open `Prop` as a hypothesis.  Hypotheses: of `two_calls`, `0 < δ` and `δ <= 1/100`; of `lost_big`, that the height `Ξ` is not below `-1/10`;
of `level_not_fell`, that robots `0, 1, 5, 6` have one height; of `chain_ext`, `0 < δ`, two colours, a frame at an earlier time, and events of the grid rules;
of the events `mv`, `mvl`, `dn`, `wide`, `ob`, `hm`, `out`, `wt`, what is written there on the heights, the leader and the least move.

## The run

The columns are `-3, ..., 3` (robots `0, ..., 6`, the leader is robot `3`), the ranks are `3, 2, 1, (1), 1, 2, 3`, `τ = π / 21`, `Sn k = sin (k τ) / 3`,
`Cn k = cos (k τ) / 3`, `hi = Sn 1 - Sn 3`, about `-0.095`.  All robots are idle on a level row, the leader at `-3/5`.

1. The leader goes to the middle and is stopped at `(-Cn 3, 0)`.  While it passes `(-2/5, 0)`, rule W gives old targets: `-1/10` to robots `0, 1, 5, 6`, and
   `hi` to robot `4`, which is stopped a little earlier.  Robot `2` does not look.  The leader stops: this is time `s`.
2. The row is level, so the leader sees no sound places and goes straight down.  It is stopped at `A`, the signal point of robot `2` for the rank `3`
   under `0`.  **First call**: robot `2`, of rank `1`, gets the target `-7/2` (`call_one`).
3. Robot `2` moves only as far as its row under `hi`.  Robots `0, 1` end their moves at `hi`; now there are two heights, and the leader goes out to the signal point of robot `2`
   under `hi`.  The others come to `hi` too.  So the leader goes home, serves robot `4` and goes home again (`seg_two`, `seg_three`).
4. The next one is robot `5`: robots `1` and `5` are at one distance, and the side of the compass frame decides for the right one.  The leader is stopped on this way at the height
   `-1/10 - Sn 3`.  Robots `0, 1` go on to `-1/10`: two heights again.  The leader goes out and is stopped at `B`, the signal point of robot `4` for the rank `3` under `-1/10`.
5. All others come to `-1/10`, robot `2` to its row under `-1/10`.  **Second call**: robot `4`, of rank `1`, gets the target `-18/5` (`call_two`).

At the end robot `2` still has the target `-7/2` and robot `4` has `-18/5`.  Under the height `-1/10` the rows of both are at `-8/5`, so `19/10` and `2` rows are lost.
From `s` on the leader is less than `2/5` from the middle, so there is no complete break.

**Why `Fell` does not fit.**  `Fell` asks that all followers but the called one rest on their rows.  Here robots `0, 1, 5, 6` have one common height at both calls, and their
ranks are `3, 2, 2, 3`.  The statement of `SevenMoreLoss`, that nothing is lost after a call as in `Fell`, is not touched.

## Does the program fall?

**Only this route falls, not the program.**  The run is followed up to the second call and no further; it has no collision, no lost colour and no endless course.
What `SevenMoreLoss.fell_ends` gives after a call as in `Fell` is not known after these two calls.
A proof for `n = 7` needs a larger state than `Fell`: followers on a common height, and more than one follower with a target below its row.

## The search that came first

Exact arithmetic on the program for `n = 7` (images modulo a prime of 61 bits, with a check in floating point), less than one CPU-minute in all.
* The run above was found by hand and replayed event by event, with the same losses `19/10` and `2`; the least gap in a comparison was `0.0037`.  The replay starts **planted**, when the
  leader passes `(-2/5, 0)`; the first look, from **idle** robots, is only proved here (`start_dest`, `reach_drop`).
* Control 1, the known loss of two rows from a **planted** start: found, 35974 states, not cut.
* Control 2, the false homecoming of task 7160 (`n = 6`, **idle** starts, with the program of task 7311, as the script is for odd `n`): found.

The proofs do not use the search.

## What is left

* What happens after the second call: whether a third robot can lose rows, and whether the first complete break leads to a clean run.
* The least true bound on the total loss for `n = 7`.  At least `39/10` rows with three colours is shown here; no upper bound is shown.
* Odd `n >= 9`: neither the calls nor the bound were looked at.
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

namespace SevenLossCalls

open Settle (Cells lead_one)
open SevenOver (WaitX homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act Step leads_of tau seat half_seven seat_far seat_four tau_bds move_full look_full toward_down no_wait goes_down goes_wide
  split_unsound sig_one serve_order goes_home dest_unit look_ex way_one)
open SevenQuarterOther (sig_beside)
open SevenIdleLoss (look_act move_act level level_lead level_foll level_cells join join_state join_adv join_succ ev_look ev_compute
  ev_progress ev_arrive rest join_fair plane St halt halt_ok place vis stop_toward Fr)
open SevenQuietInstance (Norm Norm.vis two_cols dest_grid tint tint_twice)
open SevenMoreLoss (Fell)

/-! ## Event runs of seven robots from any start

`SevenIdleLoss` and `SevenQuietInstance` have these statements for one start.  Here the start `p₀` and the colouring are free; the proofs are the
ones there, and the lemmas on single events and on gluing are used from there. -/

section runs

variable {p₀ : Fin 7 → ℝ × ℝ} {hp : Function.Injective (plane p₀)} {col : Fin 7 → Fin 3} {tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {δ : ℝ}

/-- The world with the start `p₀` and the colours `col`. -/
abbrev World (hp : Function.Injective (plane p₀)) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : SepWorld :=
  ⟨⟨7, 3, col, plane p₀⟩, ⟨by show 0 < 7; norm_num, hp, tw⟩⟩

/-- The event runs of the program on this world. -/
abbrev Run (hp : Function.Injective (plane p₀)) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) := SepERun (axesAt δ) program (World hp tw).1 (World hp tw).junk

/-- One event, with compass frames and stops at the fraction `τ`. -/
def go (hp : Function.Injective (plane p₀)) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (s : St δ) (τ : ℝ) (e : Ev 7 P) : St δ :=
  s.run (progAlg (axesAt δ) program 7 3 (World hp tw).junk) (colouredPaths (axesAt δ) 7 3) (halt τ) e

theorem places_vis (r : Run hp tw δ) (t : ℕ) : placesAt r 1 0 t = (vis (r.state t)).1 := by
  funext i
  show (fold 7 ((r.posAt t i 0 - 0) / 1), (r.posAt t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

theorem aims_vis (r : Run hp tw δ) (t : ℕ) : aimsAt r 1 0 t = (vis (r.state t)).2 := by
  funext i
  show (fold 7 ((aimAt r t i 0 - 0) / 1), (aimAt r t i 1 - 0) / 1) = _
  rw [fold_odd (by decide), sub_zero, div_one, sub_zero, div_one]; rfl

variable {R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop} {r r' r'' : Run hp tw δ} {N N' N'' s : ℕ}
  {x y : Fin 7 → ℝ × ℝ} {i : Fin 7}

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run hp tw δ) : Prop where
  start : r.c₀ = startConf (axesAt δ) (World hp tw).1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and at each event the places and targets do not change or change by `R`. -/
structure Ext (R : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop) (r r' : Run hp tw δ) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  step : ∀ k, N ≤ k → k < N' → vis (r'.state (k + 1)) = vis (r'.state k) ∨ R (vis (r'.state k)) (vis (r'.state (k + 1)))

theorem Ext.refl (r : Run hp tw δ) (N : ℕ) : Ext R r r N N := ⟨le_rfl, fun _ _ => rfl, fun _ h h' => absurd h (not_le.2 h')⟩

theorem Ext.trans (h : Ext R r r' N N') (h' : Ext R r' r'' N' N'') : Ext R r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k < N'
  · rw [h'.old k hk.le, h'.old (k + 1) hk]; exact h.step k h1 hk
  · exact h'.step k (not_lt.1 hk) h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev 7 P)
    (h : vis (go hp tw (r.state N) τ e) = vis (r.state N) ∨ R (vis (r.state N)) (vis (go hp tw (r.state N) τ e))) :
    ∃ r', Good r' ∧ Ext R r r' N (N + 1) ∧ r'.state (N + 1) = go hp tw (r.state N) τ e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k h1 h2 => ?_⟩, hs⟩
  obtain rfl : k = N := by omega
  rw [hs, ho k le_rfl]; exact h

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hR : R (x, y) (Function.update x i (partWay (x i) (y i) β), y)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (Function.update x i (partWay (x i) (y i) β), y) := by
  rcases hN.2 i with ⟨h1, h2⟩ | h1
  · refine ⟨r, N, hG, Ext.refl r N, ?_⟩
    have h2 : y i = x i := h2
    have e : Function.update x i (partWay (x i) (y i) β) = x := by
      have : partWay (x i) (y i) β = x i := by rw [h2]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · set x' := Function.update x i (partWay (x i) (y i) β) with hx'
    have x'i : x' i = partWay (x i) (y i) β := Function.update_self ..
    have hq : (colouredPaths (axesAt δ) 7 3).on ((r.state N).conf i).1.1 (plane y i) (plane x' i) := by
      rw [hN.1 i]
      show plane x' i ∈ segment ℝ (plane x i) (plane y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      unfold plane; rw [x'i]
      refine eq_pt ?_ ?_
      · show (pt (x i).1 (x i).2) 0 + β * ((pt (y i).1 (y i).2) 0 - (pt (x i).1 (x i).2) 0) = _
        rw [pt_zero, pt_zero]; rfl
      · show (pt (x i).1 (x i).2) 1 + β * ((pt (y i).1 (y i).2) 1 - (pt (x i).1 (x i).2) 1) = _
        rw [pt_one, pt_one]; rfl
    have e1 : go hp tw (r.state N) 1 (.progress i (plane x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((plane x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (plane y i) (plane x' i) h1 hq
    have n1 : Norm col (go hp tw (r.state N) 1 (.progress i (plane x' i))) (x', y) := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.1 j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.1 j)).trans ?_
          show ((plane x j, col j), col j) = ((plane x' j, col j), col j)
          unfold plane; rw [hx', Function.update_of_ne hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h1
        · refine (hN.2 j).imp (fun h => ⟨h.1, ?_⟩) id
          show y j = x' j
          rw [hx', Function.update_of_ne hj]; exact h.2
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.progress i (plane x' i)) (.inr (by rw [n1.vis, hN.vis]; exact hR))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) (hy : y i = x i) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (x, y) ∧ (r'.state N').phase i = .idle := by
  rcases hN.2 i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r N, hN, h1⟩
  · have e1 : go hp tw (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((plane y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (plane y i) h1
    have p1 : (go hp tw (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm col (go hp tw (r.state N) 1 (.arrive i)) (x, y) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.1 j]
          show ((plane y j, col j), col j) = ((plane x j, col j), col j)
          unfold plane; rw [hy]
        · exact (Function.update_of_ne hj _ _).trans (hN.1 j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go hp tw (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.2 j
    obtain ⟨r', g, E, e⟩ := one (R := R) hG N 1 (.arrive i) (.inl (by rw [n1.vis, hN.vis]))
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events; the target changes at the *Look*. -/
theorem look_ext (hG : Good r) (hN : Norm col (r.state N) (x, y)) (hy : y i = x i) {z d : ℝ × ℝ}
    (hD : worldDest 1 (plane x i) (othersOf (fun j => (plane x j, col j)) i) = pt d.1 d.2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z) (hR : R (x, y) (x, Function.update y i z)) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') (x, Function.update y i z) := by
  obtain ⟨r₁, N₁, g₁, E₁, n₁, hi⟩ := idle_ext (R := R) hG hN hy
  set cfg : Fin 7 → P × Fin 3 := fun j => (plane x j, col j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = pt z.1 z.2 := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    rw [← stop_toward b0 b1 hz h, ← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.1 j)
  -- the Look
  have e1 : go hp tw (r₁.state N₁) β (.look i) = { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go hp tw (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go hp tw (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go hp tw (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : vis (go hp tw (r₁.state N₁) β (.look i)) = (x, Function.update y i z) := by
    have hv := n₁.vis
    refine Prod.ext ?_ (funext fun j => ?_)
    · have : (vis (go hp tw (r₁.state N₁) β (.look i))).1 = (vis (r₁.state N₁)).1 := by
        have hpl : place (go hp tw (r₁.state N₁) β (.look i)) = place (r₁.state N₁) := by unfold place; rw [c1]
        show (fun j => (place (go hp tw (r₁.state N₁) β (.look i)) j 0, place (go hp tw (r₁.state N₁) β (.look i)) j 1)) = _
        rw [hpl]; rfl
      rw [this, hv]
    · show (Two.aimBy program (go hp tw (r₁.state N₁) β (.look i)) j 0, Two.aimBy program (go hp tw (r₁.state N₁) β (.look i)) j 1) = Function.update y i z j
      by_cases hj : j = i
      · subst hj
        have : Two.aimBy program (go hp tw (r₁.state N₁) β (.look j)) j = pt z.1 z.2 := by unfold Two.aimBy; rw [p1]; exact hstop
        rw [this, Function.update_self, pt_zero, pt_one]
      · have : Two.aimBy program (go hp tw (r₁.state N₁) β (.look i)) j = Two.aimBy program (r₁.state N₁) j := by
          unfold Two.aimBy; rw [o1 j hj, c1]
        rw [this, Function.update_of_ne hj]
        exact congrFun (congrArg Prod.snd hv) j
  obtain ⟨r₂, g₂, E₂, s₂⟩ := one (R := R) g₁ N₁ β (.look i) (.inr (by rw [v1, n₁.vis]; exact hR))
  -- the Compute
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : vis (r₂.state (N₁ + 1)) = (x, Function.update y i z) := by rw [s₂]; exact v1
  have e2 : go hp tw (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm col (go hp tw (r₂.state (N₁ + 1)) β (.compute i)) (x, Function.update y i z) := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.1 j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.1 j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ Function.update y i z j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (plane (Function.update y i z) j)
      by_cases hj : j = i
      · subst hj; refine .inr ((Function.update_self ..).trans ?_)
        unfold plane; rw [Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, o2 j hj]
        have : plane (Function.update y i z) j = plane y j := by unfold plane; rw [Function.update_of_ne hj]
        rw [this]; exact n₁.2 j
  obtain ⟨r₃, g₃, E₃, s₃⟩ := one (R := R) g₂ (N₁ + 1) β (.compute i) (.inl (by rw [n2.vis, v2]))
  exact ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2⟩
/-! ## The start: rule C -/

/-- **The start**: a level row, the followers in the columns `-3, -2, -1, 1, 2, 3`, the leader outside the middle at `3/5`. -/
def start : Fin 7 → ℝ × ℝ := level (-(3 / 5), 0)

theorem start_lead : start 3 = (-(3 / 5), 0) := level_lead _

theorem start_foll {j : Fin 7} (h : j ≠ 3) : start j = (seat j, 0) := level_foll _ h

theorem start_lt {i j : Fin 7} (h : i < j) : (start i).1 < (start j).1 := by
  have key : ∀ a b : Fin 7, a < b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := fun a b h => by exact_mod_cast h
  have h3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  by_cases hi : i = 3
  · subst hi
    have := key _ _ h
    rw [start_lead, start_foll h.ne']
    show (-(3 / 5) : ℝ) < ((j : ℕ) : ℝ) - 3
    linarith
  · by_cases hj : j = 3
    · subst hj
      have := key _ _ h
      rw [start_lead, start_foll hi]
      show ((i : ℕ) : ℝ) - 3 < (-(3 / 5) : ℝ)
      linarith
    · have := key _ _ h
      rw [start_foll hi, start_foll hj]
      show ((i : ℕ) : ℝ) - 3 < ((j : ℕ) : ℝ) - 3
      linarith

theorem start_lt_iff {i j : Fin 7} : (start i).1 < (start j).1 ↔ i < j :=
  ⟨fun h => by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h' | h'
    · exact lt_asymm h (start_lt h')
    · rw [h'] at h; exact lt_irrefl _ h, start_lt⟩

theorem start_inj : Function.Injective (plane start) := fun i j h => by
  have h0 : (start i).1 = (start j).1 := by simpa [plane] using congrArg (fun p : P => p 0) h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h0 (start_lt h').ne
  · exact h'
  · exact absurd h0 (start_lt h').ne'


/-- **The start is in no frame**: the leader is farther than `1/2` from the middle. -/
theorem start_no_frame {α c : ℝ} : ¬ IsFrame 7 α c (Finset.univ.image (plane start)) := by
  rintro ⟨hα, h⟩
  have ho : Odd 7 := by decide
  have h' : ∀ i : Fin 7, ∃ j : Fin 7, FCol 7 i (((start j).1 - c) / α) := fun i => by
    obtain ⟨p, hp, hf⟩ := h i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    rw [fold_odd ho] at hf
    unfold plane at hf; rw [pt_zero] at hf
    exact ⟨j, hf⟩
  choose f hf using h'
  have mono : ∀ i j : Fin 7, i < j → (f i : ℕ) < (f j : ℕ) := fun i j hij => by
    have h1 := (hf i).lt (by norm_num) (hf j) hij
    have h2 : (start (f i)).1 < (start (f j)).1 := by
      have := (div_lt_div_iff_of_pos_right hα).1 h1
      linarith
    exact start_lt_iff.1 h2
  have a0 := mono 0 1 (by decide)
  have a1 := mono 1 2 (by decide)
  have a2 := mono 2 3 (by decide)
  have a3 := mono 3 4 (by decide)
  have a4 := mono 4 5 (by decide)
  have a5 := mono 5 6 (by decide)
  have a6 := (f 6).isLt
  have f0 : f 0 = 0 := Fin.ext (by show (f 0 : ℕ) = 0; omega)
  have f3 : f 3 = 3 := Fin.ext (by show (f 3 : ℕ) = 3; omega)
  have f6 : f 6 = 6 := Fin.ext (by show (f 6 : ℕ) = 6; omega)
  have h0 := hf 0
  have h6 := hf 6
  have h3 := (hf 3).abs
  rw [f0, start_foll (by decide)] at h0
  rw [f6, start_foll (by decide)] at h6
  rw [f3, start_lead, half_seven] at h3
  have k0 : (((0 : Fin 7) : ℕ) : ℝ) = 0 := by norm_num
  have k3 : (((3 : Fin 7) : ℕ) : ℝ) = 3 := by norm_num
  have k6 : (((6 : Fin 7) : ℕ) : ℝ) = 6 := by norm_num
  have e0 : (-3 - c) / α = -3 := by
    rcases h0 with ⟨hb, -⟩ | ⟨-, h0⟩
    · have := (base_odd ho).1 hb
      rw [half_seven, k0] at this; norm_num at this
    · have h0 : ((((0 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h0
      rw [half_seven, k0] at h0
      rw [show (-3 - c : ℝ) = 0 - 3 - c by ring, h0]; norm_num
  have e6 : (3 - c) / α = 3 := by
    rcases h6 with ⟨hb, -⟩ | ⟨-, h6⟩
    · have := (base_odd ho).1 hb
      rw [half_seven, k6] at this; norm_num at this
    · have h6 : ((((6 : Fin 7) : ℕ) : ℝ) - 3 - c) / α = _ := h6
      rw [half_seven, k6] at h6
      rw [show (3 - c : ℝ) = 6 - 3 - c by ring, h6]; norm_num
  rw [div_eq_iff hα.ne'] at e0 e6
  have c0 : c = 0 := by linarith
  have α1 : α = 1 := by linarith
  rw [k3, c0, α1] at h3
  have h3 : |(-((3 : ℝ) / 5) - 0) / 1 - (3 - 3)| ≤ 1 / 2 := h3
  rw [show (-((3 : ℝ) / 5) - 0) / 1 - (3 - 3) = -(3 / 5) by norm_num, abs_neg, abs_of_pos (by norm_num)] at h3
  norm_num at h3

theorem start_left : leftOf (Finset.univ.image (plane start)) (plane start 3 0) = 3 := by
  unfold leftOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ start_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane start j 0 < plane start 3 0) = {0, 1, 2} := by
    ext j
    rw [Finset.mem_filter]
    have : plane start j 0 < plane start 3 0 ↔ j < 3 := by unfold plane; rw [pt_zero, pt_zero]; exact start_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

theorem start_right : rightOf (Finset.univ.image (plane start)) (plane start 3 0) = 3 := by
  unfold rightOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ start_inj]
  have e : (Finset.univ.filter fun j : Fin 7 => plane start 3 0 < plane start j 0) = {4, 5, 6} := by
    ext j
    rw [Finset.mem_filter]
    have : plane start 3 0 < plane start j 0 ↔ 3 < j := by unfold plane; rw [pt_zero, pt_zero]; exact start_lt_iff
    rw [this]; clear this
    revert j; decide
  rw [e]; rfl

variable (h01 : col 0 ≠ col 1)

include h01

omit h01 in
/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run hp tw δ, EAdmitted (axesAt δ) (World hp tw).1 r' ∧ ∀ k ≤ N, r'.state k = r.state k :=
  ⟨join r N rest (fun _ => halt 1), ⟨hG.start, join_fair r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩, join_state r N _ _⟩

/-- The frame is kept, so that the places are in cells. -/
theorem cells_at (hδ : 0 < δ) (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) : ∃ e, Cells (vis (r.state N)).1 e := by
  obtain ⟨r₁, h1, h2⟩ := fair_run hG N
  have hF' : Fr (r₁.state s) := by rw [h2 s hs]; exact hF
  obtain ⟨e, h⟩ := cells_run hδ h1 (by show 5 ≤ 7; norm_num) (two_cols tw h01) (s := s) (α := 1) (c := 0) hF'
  refine ⟨e, ?_⟩
  have := h N hs
  rw [places_vis, h2 N le_rfl] at this
  exact this

/-- **Every chain of literal events of the grid rules is a stretch of an event run**, once the robots are in the frame. -/
theorem chain_ext (hδ : 0 < δ) {p p' : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (hS : ∀ p p', R p p' → Act col δ p p')
    (h : Relation.ReflTransGen R p p') (hG : Good r) (hs : s ≤ N) (hF : Fr (r.state s)) (hN : Norm col (r.state N) p) :
    ∃ r' N', Good r' ∧ Ext R r r' N N' ∧ Norm col (r'.state N') p' := by
  induction h with
  | refl => exact ⟨r, N, hG, Ext.refl r N, hN⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r₁, N₁, g₁, E₁, n₁⟩ := ih
    have hA := hS b c hbc
    have hF₁ : Fr (r₁.state s) := by rw [E₁.old s hs]; exact hF
    obtain ⟨e, hc⟩ := cells_at h01 hδ g₁ (hs.trans E₁.le) hF₁
    rw [n₁.vis] at hc
    suffices H : ∃ r' N', Good r' ∧ Ext R r₁ r' N₁ N' ∧ Norm col (r'.state N') c by
      obtain ⟨r₂, N₂, g₂, E₂, n₂⟩ := H
      exact ⟨r₂, N₂, g₂, E₁.trans E₂, n₂⟩
    cases hA with
    | move x y i β b0 b1 => exact move_ext g₁ n₁ b0 b1 hbc
    | look x y i z Q t hy hQ ht hT =>
      obtain ⟨β, b0, b1, hz, h⟩ := hT
      exact look_ext g₁ n₁ hy (d := (t.1, t.2 + (x i).2)) (dest_grid h01 tw hc hQ ht) b0 b1 hz h hbc

/-- **Rule C at the start**: the leader has three robots on each side, so its place is the middle; no robot is on its way. -/
theorem start_dest (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : worldDest 1 (plane start 3) (othersOf (fun j => (plane start j, col j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := col) start_inj tw 3
  have hsc := scene_of_world (World start_inj tw).2 (p := plane start) start_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane start 3) (othersOf (fun j => (plane start j, col j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane start j, col j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane start j, col j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨col 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, col 1, Finset.mem_image.2 ⟨_, mO 1 (by decide), rfl⟩, h01⟩
  have hS : pos (plane start 3) O = Finset.univ.image (plane start) := hv.pos_eq
  have p0 : ∀ j, plane start j 0 = (start j).1 := fun j => pt_zero _ _
  have p1 : ∀ j, plane start j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, start_lead]
    · rw [start_foll hj]
  have f0 : (start 0).1 = -3 := by rw [start_foll (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (start 6).1 = 3 := by rw [start_foll (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane start j ∈ pos (plane start 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (start_lt h').ne h
    · exact hne (by rw [h'])
    · exact (start_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact start_no_frame h
  · refine ⟨by rw [pt_one, p1], plane start 0, mS 0, plane start 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (start_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (start_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, start_left, start_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane start j 0 - plane start 3 0) * (plane start j 0 - 0) ≤ 0 := h
      rw [p0, p0, start_foll hj, start_lead] at h
      have h : (seat j - -(3 / 5)) * (seat j - 0) ≤ 0 := h
      fin_cases j <;> first | exact hj rfl | (norm_num [seat] at h)

end runs

/-! ## The numbers -/

/-- The sines of the signal angles, as heights: `sin (k τ) / 3`, `τ = π / 21`. -/
def Sn (k : ℕ) : ℝ := Real.sin (k * tau) / 3

/-- The cosines of the signal angles, as abscissae. -/
def Cn (k : ℕ) : ℝ := Real.cos (k * tau) / 3

/-- The first common height, `(sin τ - sin 3τ) / 3`, about `-0.095`. -/
def hi : ℝ := Sn 1 - Sn 3

/-- The way of the leader towards the signal point for column `2`, as a fraction, up to the height `-1/10 - sin 3τ / 3`. -/
def frac : ℝ := (Sn 1 + 1 / 10) / Sn 5

theorem nums : (0 < Sn 1 ∧ Sn 1 < 1 / 20) ∧ (1 / 100 ≤ Sn 3 ∧ Sn 3 < 1 / 3) ∧ (0 < Cn 3 ∧ Cn 3 + 1 / 100 ≤ Cn 1 ∧ Cn 1 < 1 / 3) ∧
    (-(1 / 10) < hi ∧ hi ≤ -(1 / 100)) ∧ 0 < Sn 5 ∧ (0 < frac ∧ frac ≤ 1) ∧ 0 < frac * Cn 5 ∧ frac * Cn 5 + 1 / 100 ≤ Cn 3 := by
  obtain ⟨t1, t2⟩ := tau_bds
  have p := Real.pi_gt_d2
  obtain ⟨n1, n2, n3, -, -, n6, -, n8⟩ := SevenLossRun.numbers
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := SevenQuietInstance.deep_numbers
  have e1 : Sn 1 = Real.sin tau / 3 := by unfold Sn; norm_num
  have e2 : Cn 1 = Real.cos tau / 3 := by unfold Cn; norm_num
  have e3 : Sn 3 = Real.sin (3 * tau) / 3 := by unfold Sn; norm_num
  have e4 : Cn 3 = Real.cos (3 * tau) / 3 := by unfold Cn; norm_num
  have e5 : Sn 5 = Real.sin (5 * tau) / 3 := by unfold Sn; norm_num
  have e6 : Cn 5 = Real.cos (5 * tau) / 3 := by unfold Cn; norm_num
  have s0 : 0 < Real.sin tau := by linarith
  have s1 := Real.sin_lt (x := tau) (by linarith)
  have h3 := Real.sin_three_mul tau
  have s3 : 0 < Real.sin tau ^ 3 := by positivity
  have q2 : tau ^ 2 < 0.0225 := by nlinarith
  have c3 := Real.one_sub_sq_div_two_le_cos (x := 3 * tau)
  have c3' : 0.29 < Cn 3 := by rw [e4]; nlinarith
  have s5 := Real.sin_gt_sub_cube (x := 5 * tau) (by linarith)
  have q3 : tau ^ 3 < 0.003375 := by
    have : tau ^ 3 = tau ^ 2 * tau := by ring
    nlinarith [sq_nonneg tau]
  have q5 : (5 * tau) ^ 3 = 125 * tau ^ 3 := by ring
  have s5' : 0.21 < Sn 5 := by rw [e5]; rw [q5] at s5; linarith
  have c5 : 0 < Cn 5 := by
    rw [e6]; have := Real.cos_pos_of_mem_Ioo (x := 5 * tau) ⟨by linarith, by linarith⟩; positivity
  have c5' : Cn 5 ≤ 1 / 3 := by rw [e6]; linarith [Real.cos_le_one (5 * tau)]
  have b1 : Sn 1 < 1 / 20 := by rw [e1]; linarith
  have b0 : 0 < Sn 1 := by rw [e1]; linarith
  have f0 : 0 < frac := div_pos (by linarith) (by linarith)
  have f1 : frac ≤ 0.72 := (div_le_iff₀ (by linarith)).2 (by linarith)
  refine ⟨⟨b0, b1⟩, ⟨by rw [e3]; exact n8, by rw [e3]; exact n6⟩, ⟨by linarith, by rw [e4, e2]; linarith, by rw [e2]; exact a2⟩, ⟨?_, ?_⟩,
    by linarith, ⟨f0, by linarith⟩, mul_pos f0 c5, ?_⟩
  · unfold hi; rw [e1, e3, h3]; linarith
  · unfold hi; rw [e1, e3]; exact a6
  · have := mul_le_mul f1 c5' c5.le (by norm_num)
    linarith

theorem seat_two : seat 2 = -1 := by unfold seat; show ((2 : ℕ) : ℝ) - 3 = -1; norm_num

theorem seat_five : seat 5 = 2 := by unfold seat; show ((5 : ℕ) : ℝ) - 3 = 2; norm_num

theorem card_tint : (palette tint).card = 3 := by decide

theorem sig_four (Ξ : ℝ) (k : ℕ) : sig 7 (palette tint).card 0 Ξ (seat 4) k = (Cn k, Ξ - Sn k) := by
  have pK' : (palette SevenHeightLoss.hue).card = 3 := by decide
  rw [card_tint, ← pK', sig_one, one_mul]; rfl

theorem sig_two (Ξ : ℝ) (k : ℕ) : sig 7 (palette tint).card 0 Ξ (seat 2) k = (-Cn k, Ξ - Sn k) := by
  have ea : ang 7 3 0 (-1) k = k * tau := by unfold ang tau; rw [sub_zero, abs_neg, abs_one]; push_cast; ring
  rw [card_tint, seat_two]
  unfold sig Cn Sn
  rw [ea, sub_zero, Real.sign_of_neg (by norm_num)]
  exact Prod.ext (by simp only; ring) rfl

theorem sig_five (Ξ : ℝ) : sig 7 (palette tint).card 0 Ξ (seat 5) 2 = (Cn 5, Ξ - Sn 5) := by
  have ea : ang 7 3 0 2 2 = (5 : ℕ) * tau := by unfold ang tau; rw [sub_zero, abs_of_pos (by norm_num)]; push_cast; ring
  rw [card_tint, seat_five]
  unfold sig Cn Sn
  rw [ea, sub_zero, Real.sign_of_pos (by norm_num)]
  exact Prod.ext (by simp only; ring) rfl

/-! ## Literal events of seven robots, each follower with its own height -/

section events

variable {L L' z : ℝ × ℝ} {h h' t t' : Fin 7 → ℝ} {q Ξ v H H' : ℝ} {j g a b : Fin 7} {k : ℕ}

/-- The leader is at `L`, the follower in the column `seat j` has the height `h j`. -/
def st (L : ℝ × ℝ) (h : Fin 7 → ℝ) (j : Fin 7) : ℝ × ℝ := if j = 3 then L else (seat j, h j)

theorem st_l : st L h 3 = L := ite_eq_left rfl

theorem st_f (hj : j ≠ 3) : st L h j = (seat j, h j) := ite_eq_right hj

theorem st_upd_l : Function.update (st L h) 3 L' = st L' h := funext fun j => by
  by_cases hj : j = 3
  · rw [hj, Function.update_self, st_l]
  · rw [Function.update_of_ne hj, st_f hj, st_f hj]

theorem st_upd (hj : j ≠ 3) : Function.update (st L h) j (seat j, v) = st L (Function.update h j v) := funext fun i => by
  by_cases hi : i = j
  · rw [hi, Function.update_self, st_f hj, Function.update_self]
  · rw [Function.update_of_ne hi]
    unfold st
    rw [Function.update_of_ne hi]

theorem level_st (L : ℝ × ℝ) : level L = st L fun _ => 0 := funext fun j => by
  by_cases hj : j = 3
  · rw [hj, level_lead, st_l]
  · rw [level_foll L hj, st_f hj]

theorem st_cells (hL : |L.1| ≤ 1 / 2) : Cells (st L h) (Equiv.refl _) := fun j => by
  have := level_cells hL j
  rw [level_st] at this
  by_cases hj : j = 3
  · subst hj; rw [st_l] at *; exact this
  · rw [st_f hj] at *; exact this

theorem odd7 : Odd 7 := by decide

theorem st_leads (hL : |L.1| ≤ 1 / 2) : Leads (st L h) 0 3 := leads_of odd7 (by rw [st_l]; exact hL)

theorem mk_step (hA : Act tint q (st L h, st z t) (st L' h', st z t')) (h1 : |L.1| < 2 / 5) (h2 : |L'.1| < 2 / 5) :
    SevenLossRun.Step tint q 3 (st L h, st z t) (st L' h', st z t') :=
  ⟨hA, by show |(st L h 3).1| < _; rw [st_l]; exact h1, by show |(st L' h' 3).1| < _; rw [st_l]; exact h2⟩

/-- **A follower goes on down** to the height `v`, not below its target. -/
theorem mv (hj : j ≠ 3) (v : ℝ) (h1 : t j ≤ v) (h2 : v ≤ h j) (hL : |L.1| < 2 / 5)
    (hh : Function.update h j v = h' := by funext k; fin_cases k <;> rfl) : SevenLossRun.Step tint q 3 (st L h, st z t) (st L h', st z t) := by
  refine mk_step ?_ hL hL
  subst hh
  rcases (h1.trans h2).eq_or_lt with e | e
  · have ev : v = t j := le_antisymm (by linarith) h1
    have := move_full (col := tint) (q := q) (st L h) (st z t) j (st_f hj)
    rwa [st_upd hj, ← ev] at this
  · have den : 0 < h j - t j := sub_pos.2 e
    have := Act.move (col := tint) (q := q) (st L h) (st z t) j ((h j - v) / (h j - t j)) (div_nonneg (by linarith) den.le)
      ((div_le_one den).2 (by linarith))
    have e1 : partWay (st L h j) (st z t j) ((h j - v) / (h j - t j)) = (seat j, v) := by
      have := div_mul_cancel₀ (h j - v) den.ne'
      rw [st_f hj, st_f hj]; unfold partWay
      refine Prod.ext (by simp) ?_
      simp only
      linear_combination -this
    rwa [e1, st_upd hj] at this

/-- **The leader comes to its target.** -/
theorem mvl (hL : |L.1| < 2 / 5) (hz : |z.1| < 2 / 5) : SevenLossRun.Step tint q 3 (st L h, st z t) (st z h, st z t) := by
  refine mk_step ?_ hL hz
  have := move_full (col := tint) (q := q) (st L h) (st z t) 3 st_l
  rwa [st_upd_l] at this

/-- **A look of the leader.** -/
theorem lk {Q : GridView 3} {s : ℝ × ℝ} (hL : |L.1| < 2 / 5) (hQ : Sight (lower (st L h 3).2 (st L h)) tint 3 Q)
    (hs : GridStep 1 7 (palette tint) Q (st L h 3).1 s) (hT : SevenOver.Toward q L z s) : SevenLossRun.Step tint q 3 (st L h, st L t) (st L h, st z t) := by
  have := Act.look (q := q) (st L h) (st L t) 3 z Q s (by rw [st_l, st_l]) hQ hs (by rw [st_l]; exact hT)
  rw [st_upd_l] at this
  exact ⟨this, by show |(st L h 3).1| < _; rw [st_l]; exact hL, by show |(st L h 3).1| < _; rw [st_l]; exact hL⟩

/-- **From a level row the leader goes down.** -/
theorem dn {d : ℝ} (hL : |L.1| < 2 / 5) (l0 : L.1 ≠ 0) (lev : ∀ j, j ≠ 3 → h j = L.2) (hq : 0 ≤ q) (hd : q ≤ d ∧ d ≤ 1) :
    SevenLossRun.Step tint q 3 (st L h, st L t) (st L h, st (L.1, L.2 + -d) t) := by
  have hc := st_cells (h := h) (L := L) (by linarith)
  have hl := st_leads (h := h) (L := L) (by linarith)
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) tint 3 (st L h 3).2
  have hs := goes_down (σ := 1) (f := 0) (g := 1) odd7 (by norm_num) hc hl (by rw [st_l]; exact hL) (by rw [st_l]; exact l0) (by decide) (by decide)
    (by decide) (fun j hj => by rw [st_l, st_f hj]; exact lev j hj) hQ
  refine lk hL hQ hs ?_
  rw [st_l, card_tint]
  exact toward_down (by norm_num) (by push_cast; linarith [hd.2]) (by linarith [hd.1]) hq (by linarith [hd.1])

/-- **With followers at two heights and one `3/4` lower the leader goes out**, on its side. -/
theorem wide {s u u' : ℝ} (hs : s = 1 ∨ s = -1) (hL : L.1 = s * u) (u0 : 0 < u) (hu : u + 1 / 100 ≤ u') (u1 : u' < 2 / 5) (hq : 0 ≤ q ∧ q ≤ 1 / 100)
    (hj : j ≠ 3) (low : h j + 3 / 4 < L.2) (h0 : h 0 = H) (h1 : h 1 = H) (h5 : h 5 = H') (h6 : h 6 = H') (ne : H ≠ H') (a0 : L.2 ≤ H) (a1 : L.2 ≤ H') :
    SevenLossRun.Step tint q 3 (st L h, st L t) (st L h, st (s * u', L.2) t) := by
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sabs : |s * u| = u := by rcases hs with rfl | rfl <;> simp [abs_of_pos u0]
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have l0 : (st L h 3).1 ≠ 0 := by rw [st_l, hL]; exact mul_ne_zero s0 u0.ne'
  have hL' : |L.1| < 2 / 5 := by rw [hL, sabs]; linarith
  have hc := st_cells (h := h) (L := L) (by linarith)
  have hl := st_leads (h := h) (L := L) (by linarith)
  have f : ∀ i : Fin 7, i ≠ 3 → (st L h i).2 = h i := fun i hi => by rw [st_f hi]
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) tint 3 (st L h 3).2
  have hG := goes_wide (σ := 1) odd7 (by norm_num) hc hl (by rw [st_l]; exact hL') l0 hj (by rw [st_l, f j hj]; exact low)
    (by
      rintro ⟨K, k1, -⟩
      have e1 := k1 0 ((inner_ne odd7 (by norm_num) hc hl).2 (by decide))
      have e2 := k1 5 ((inner_ne odd7 (by norm_num) hc hl).2 (by decide))
      rw [f 0 (by decide), h0] at e1
      rw [f 5 (by decide), h5] at e2
      exact ne (e1.trans e2.symm))
    (fun S hV => split_unsound (f := 0) (g := 1) (f' := 5) (g' := 6) (H := H) (H' := H') odd7 (by norm_num) hc hl l0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by rw [f 0 (by decide), h0]) (by rw [f 1 (by decide), h1]) (by rw [f 5 (by decide), h5])
      (by rw [f 6 (by decide), h6]) (by rw [st_l]; exact a0) (by rw [st_l]; exact a1) ne hV) hQ
  refine lk hL' hQ hG ?_
  have sg : Real.sign (s * u) = s := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact Real.sign_of_pos u0
    · exact Real.sign_of_neg (by linarith)
  have den : 0 < 1 / 2 - u := by linarith
  rw [st_l, hL, sg]
  refine ⟨(u' - u) / (1 / 2 - u), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
  · have := div_mul_cancel₀ (u' - u) den.ne'
    unfold partWay
    rw [hL]
    refine Prod.ext ?_ (by simp)
    simp only
    linear_combination (-s) * this
  · unfold Six.Service.sqDist
    rw [hL]; simp only
    have : (s * u - s * u') ^ 2 = (u' - u) ^ 2 := by linear_combination (u' - u) ^ 2 * s2
    nlinarith

/-- **A follower obeys the signal for the rank `k` under `Ξ`**; the nearer ones are on their rows, the others there or on `Ξ`. -/
theorem ob (hj : j ≠ 3) (hk : 1 ≤ k ∧ k ≤ 3) (hL : L = sig 7 (palette tint).card 0 Ξ (seat j) k) (hL' : |L.1| < 2 / 5) (idle : t j = h j)
    (hb : row Ξ k < h j ∧ h j ≤ Ξ) (hg : ∀ g, g ≠ 3 → g ≠ j → h g = rowOf tint Ξ g ∨ h g = Ξ ∧ ¬ |seat g| < |seat j|)
    (hm : ∃ g : Fin 7, g ≠ 3 ∧ g ≠ j ∧ rk (palette tint) (tint g) ≠ k)
    (hh : Function.update t j (row Ξ k) = t' := by funext k; fin_cases k <;> rfl) : SevenLossRun.Step tint q 3 (st L h, st z t) (st L h, st z t') := by
  refine mk_step ?_ hL' hL'
  subst hh
  have hc := st_cells (h := h) (L := L) (by linarith)
  have hl := st_leads (h := h) (L := L) (by linarith)
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) tint j (st L h j).2
  have hG := obeys_any (σ := 1) (Ξ := Ξ) (k := k) odd7 (by norm_num) hc hl hj ⟨hk.1, by rw [card_tint]; exact hk.2⟩ (by rw [st_l, st_f hj]; exact hL)
    (by rw [st_f hj]; exact hb) (fun g h1 h2 => by rw [st_f h1, st_f hj]; exact hg g h1 h2) hm hQ
  have := look_full (q := q) (y := st z t) (by rw [st_f hj, st_f hj, idle]) hQ hG
  have e : (((st L h j).1, row Ξ k - (st L h j).2 + (st L h j).2) : ℝ × ℝ) = (seat j, row Ξ k) := by rw [sub_add_cancel, st_f hj]
  rwa [e, st_upd hj] at this

theorem two_tint : ∃ f f' : Fin 7, f ≠ 3 ∧ f' ≠ 3 ∧ tint f ≠ tint f' := ⟨0, 1, by decide, by decide, by decide⟩

/-- **After an obeyed signal the leader goes home.** -/
theorem hm (hL : |L.1| < 1 / 3) (hg : g ≠ 3) (hx : L = sig 7 (palette tint).card 0 Ξ (seat g) (rk (palette tint) (tint g))) (hr : h g = rowOf tint Ξ g)
    (good : ∀ f, f ≠ 3 → h f = Ξ ∨ h f = rowOf tint Ξ f) (clear : ∀ f, f ≠ 3 → |seat f| < |seat g| → h f = rowOf tint Ξ f)
    (todo : ∃ f, f ≠ 3 ∧ h f ≠ rowOf tint Ξ f) : SevenLossRun.Step tint q 3 (st L h, st L t) (st L h, st (0, Ξ) t) := by
  have hc := st_cells (h := h) (L := L) (by linarith)
  have hl := st_leads (h := h) (L := L) (by linarith)
  have hN : Near (st L h 3).1 0 := by unfold Near; rw [sub_zero, st_l]; exact hL
  have hT := team_near (by norm_num) odd7 hc ⟨0, 1, by decide⟩ tint_twice hl hN
  have hx' : st L h 3 = signalFor tint (st L h) 0 Ξ g := by unfold signalFor; rw [st_l, st_f hg]; exact hx
  obtain ⟨hS, hO⟩ := serve_order (g := g) odd7 hT hc hl hN hg zero_le_one le_rfl (by rw [way_one]; exact hx')
    (fun f hf => by rw [st_f hf]; exact good f hf) (fun _ f hf hlt => by rw [st_f hf, st_f hg] at *; exact clear f hf hlt) two_tint
  obtain ⟨Q, s, hQ, hs⟩ := look_ex (by norm_num) hc 3 tint
  have es := goes_home odd7 hT hc hl hN hg hx' (by rw [st_f hg]; exact hr) hS (todo.imp fun f hf => ⟨hf.1, by rw [st_f hf.1]; exact hf.2⟩)
    (dest_unit (.inl rfl) hT hO hQ hs)
  refine lk (by linarith) hQ hs ⟨1, zero_le_one, le_rfl, ?_, .inl rfl⟩
  rw [st_l] at es
  rw [es]; unfold partWay; exact Prod.ext (by simp) (by simp)

/-- **From home the leader goes towards the signal point of the first follower `g` that is off its row**: the nearest one, and of two at one distance the one
on the right (the side `1` of the compass frame).  It is stopped at the fraction `β`. -/
theorem out {β : ℝ} (hg : g ≠ 3) (hoff : h g ≠ rowOf tint Ξ g) (good : ∀ f, f ≠ 3 → h f = Ξ ∨ h f = rowOf tint Ξ f)
    (near : ∀ f, f ≠ 3 → h f ≠ rowOf tint Ξ f → f ≠ g → |seat g| < |seat f| ∨ |seat g| = |seat f| ∧ seat f < seat g)
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = onWay 0 Ξ (sig 7 (palette tint).card 0 Ξ (seat g) (rk (palette tint) (tint g))) β)
    (hb : β = 1 ∨ q ^ 2 ≤ Six.Service.sqDist (0, Ξ) z) : SevenLossRun.Step tint q 3 (st (0, Ξ) h, st (0, Ξ) t) (st (0, Ξ) h, st z t) := by
  have a0 : |((0 : ℝ), Ξ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have hc := st_cells (h := h) (L := (0, Ξ)) (by linarith)
  have hl := st_leads (h := h) (L := (0, Ξ)) (by linarith)
  set x := st (0, Ξ) h with hx
  have xl : x 3 = (0, Ξ) := st_l
  have hN : Near (x 3).1 0 := by unfold Near; rw [sub_zero, xl]; exact a0
  have hT := team_near (by norm_num) odd7 hc ⟨0, 1, by decide⟩ tint_twice hl hN
  obtain ⟨hS, hO⟩ := serve_order (g := g) (Ξ := Ξ) odd7 hT hc hl hN hg le_rfl zero_le_one
    (by rw [xl]; unfold onWay; exact Prod.ext (by simp) (by simp)) (fun f hf => by rw [hx, st_f hf]; exact good f hf) (fun h => absurd h (lt_irrefl _)) two_tint
  obtain ⟨Q, s, hQ, hs⟩ := look_ex (by norm_num) hc 3 tint
  have hT' := Six.Service.team_shift hT (x 3).2
  have hO' := Six.Service.inOrder_shift (x 3).2 hO
  have h0 : (lower (x 3).2 x 3).2 = 0 := sub_self _
  have hs3 := (Six.Service.look_same hT' hO' hQ h0).1 ((look_six (σ := 1) hT' hO' hQ h0).1 hs)
  have fo : ∀ f, f ≠ 3 → Foll 7 (x f).1 := fun f hf => foll_of ((inner_ne odd7 (by norm_num) hc hl).2 hf)
  have ne3 : ∀ {f}, Foll 7 (x f).1 → f ≠ 3 := fun {f} hf e' => hf 0 hl.1 (by rw [e']; exact hN)
  have offg : Six.Service.OffRow tint (lower (x 3).2 x) (Ξ - (x 3).2) g :=
    (Six.Service.offRow_shift _ _).2 ⟨fo g hg, by rw [hx, st_f hg]; exact hoff⟩
  have key : (s.1, s.2 + (x 3).2) = signalFor tint x 0 Ξ g := by
    rcases hs3 with ⟨hi', -⟩ | ⟨-, b', hb', hw', hs3⟩
    · exact absurd hl.2 (hi' 0 hl.1)
    obtain rfl := (base_odd odd7).1 hb'
    rcases Six.Service.leader_go hT' (serve_shift (x 3).2 hS) hQ h0 ⟨g, offg⟩ hl hs3 with ⟨-, g', hO3⟩ | hSS
    · have := ((Six.Service.obeys_shift _).1 hO3)
      have e1 := this.2.2.2.2
      exact absurd (by rw [← e1, xl]) (sig_beside (col := tint) odd7 (by norm_num) hc hl (ne3 this.1) Ξ)
    · rcases hSS with ⟨-, ⟨-, p, hp, hpt, hfirst, e1⟩ | ⟨hno, -⟩⟩ | ⟨hnb, -⟩
      · obtain ⟨g', g3, rfl⟩ := (hQ p).1 hp
        have e2 : g' = g := by
          by_contra hne
          have o1 := (Six.Service.offRow_shift (x 3).2 g').1 ⟨hpt.1, hpt.2.2⟩
          have n1 := near g' (ne3 o1.1) (by have := o1.2; rwa [hx, st_f (ne3 o1.1)] at this) hne
          have n2 := hfirst _ ((hQ _).2 ⟨g, hg, rfl⟩) ⟨offg.1, own_zero _, offg.2⟩
          have n2 : |(x g').1 - 0| < |(x g).1 - 0| ∨ |(x g').1 - 0| = |(x g).1 - 0| ∧ 1 * (x g).1 ≤ 1 * (x g').1 := n2
          rw [hx, st_f (ne3 o1.1), st_f hg] at n2
          simp only [sub_zero, one_mul] at n2
          rcases n1 with n1 | ⟨n1, n1'⟩ <;> rcases n2 with n2 | ⟨n2, n2'⟩ <;> linarith
        subst e2
        have e1 : s = signalFor tint (lower (x 3).2 x) 0 (Ξ - (x 3).2) g' := e1
        rw [e1, Six.Service.signal_shift]
        exact Prod.ext rfl (by simp)
      · exact absurd ⟨_, (hQ _).2 ⟨g, hg, rfl⟩, offg.1, own_zero _, offg.2⟩ hno
      · refine absurd ⟨by show (x 3).1 = 0; rw [xl], ?_⟩ hnb
        rw [xl]; exact (sub_self _).symm
  refine lk (by linarith) hQ hs ⟨β, b0, b1, ?_, hb⟩
  rw [xl] at key
  rw [hz, show ((s.1, s.2 + ((0 : ℝ), Ξ).2) : ℝ × ℝ) = _ from key]
  unfold signalFor partWay onWay
  rw [hx, st_f hg]

end events

/-! ## The chain of events -/

section chain

variable {q : ℝ}

theorem ranks : ∀ f : Fin 7, rk (palette tint) (tint f) = (![3, 2, 1, 1, 1, 2, 3] : Fin 7 → ℕ) f := by decide

theorem rows (Ξ : ℝ) : rowOf tint Ξ = ![Ξ - 7 / 2, Ξ - 5 / 2, Ξ - 3 / 2, Ξ - 3 / 2, Ξ - 3 / 2, Ξ - 5 / 2, Ξ - 7 / 2] := by
  have e : ∀ (f : Fin 7) (k : ℕ), rk (palette tint) (tint f) = k → rowOf tint Ξ f = Ξ - (k + 1 / 2) := fun f k h => by unfold rowOf row; rw [h]
  funext f
  rw [e f _ (ranks f)]
  fin_cases f <;> norm_num

theorem r_two (Ξ : ℝ) : Ξ - 3 / 2 = rowOf tint Ξ 2 := (congrFun (rows Ξ) 2).symm

theorem r_four (Ξ : ℝ) : Ξ - 3 / 2 = rowOf tint Ξ 4 := (congrFun (rows Ξ) 4).symm

theorem seats : seat = ![-3, -2, -1, 0, 1, 2, 3] := by
  funext f
  unfold seat
  fin_cases f <;> norm_num

theorem row_three (Ξ : ℝ) : row Ξ 3 = Ξ - 7 / 2 := by unfold row; norm_num

theorem row_one (Ξ : ℝ) : row Ξ 1 = Ξ - 3 / 2 := by unfold row; norm_num

/-- The targets of the followers after rule W: robot `2` has none. -/
def t₀ : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10), 0, 0, hi, -(1 / 10), -(1 / 10)]

/-- Robot `2` has the target `-7/2`, the row of rank `3` under `0`. -/
def t₁ : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10), -(7 / 2), 0, hi, -(1 / 10), -(1 / 10)]

/-- Robot `4` has the target on its row under `hi`. -/
def t₂ : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10), -(7 / 2), 0, hi - 3 / 2, -(1 / 10), -(1 / 10)]

/-- Robot `4` has the target `-18/5`, the row of rank `3` under `-1/10`. -/
def t₃ : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10), -(7 / 2), 0, -(18 / 5), -(1 / 10), -(1 / 10)]

/-- The heights at the second call. -/
def h₃ : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10), -(1 / 10) - 3 / 2, 0, hi - 3 / 2, -(1 / 10), -(1 / 10)]

/-- The leader at the first call: the signal point of the column `-1` for the rank `3` under `0`. -/
def A : ℝ × ℝ := (-Cn 3, -Sn 3)

/-- The leader at the second call: the signal point of the column `1` for the rank `3` under `-1/10`. -/
def B : ℝ × ℝ := (1 * Cn 3, -(1 / 10) - Sn 3)

/-- **To the first call**: the leader sees no sound places, goes down, and is stopped. -/
theorem seg_one (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    Relation.ReflTransGen (SevenLossRun.Step tint q 3) (st (-Cn 3, 0) fun _ => 0, st (-Cn 3, 0) t₀) (st A fun _ => 0, st A t₀) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, -, -, -, -⟩ := nums
  have ab : |-Cn 3| < 2 / 5 := by rw [abs_neg, abs_of_pos c1]; linarith
  have s1 := dn (h := fun _ => 0) (t := t₀) (L := (-Cn 3, 0)) (d := Sn 3) ab (by show -Cn 3 ≠ 0; linarith) (fun _ _ => rfl) hq.1 ⟨by linarith [hq.2], by linarith⟩
  have e : (((-Cn 3, 0) : ℝ × ℝ).1, ((-Cn 3, 0) : ℝ × ℝ).2 + -Sn 3) = A := Prod.ext rfl (zero_add _)
  rw [e] at s1
  exact (Relation.ReflTransGen.single s1).tail (mvl ab ab)

/-- **The first call**: all followers are on the row `0`, robot `2` of rank `1` obeys the signal for the rank `3`. -/
theorem call_one : SevenLossRun.Step tint q 3 (st A fun _ => 0, st A t₀) (st A fun _ => 0, st A t₁) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, -⟩ := nums
  refine ob (j := 2) (k := 3) (Ξ := 0) (by decide) (by norm_num) (by rw [sig_two, zero_sub]; rfl) (by show |-Cn 3| < _; rw [abs_neg, abs_of_pos c1]; linarith) rfl
    (by rw [row_three]; norm_num) (fun g h1 h2 => .inr ⟨rfl, ?_⟩) ⟨1, by decide, by decide, by rw [ranks]; decide⟩ ?_
  · rw [seats]; fin_cases g; exacts [by norm_num, by norm_num, absurd rfl h2, absurd rfl h1, by norm_num, by norm_num, by norm_num]
  · rw [row_three]; funext k; fin_cases k <;> first | rfl | exact zero_sub _

/-- **Two heights**: robot `2` goes down to its row under `hi`, robots `0` and `1` end their old moves, the leader goes out to the signal point of robot `2` under `hi`. -/
theorem seg_two (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    Relation.ReflTransGen (SevenLossRun.Step tint q 3) (st A fun _ => 0, st A t₁)
      (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, f5, ⟨f1, f2⟩, f3, f4⟩ := nums
  have hid : hi = Sn 1 - Sn 3 := rfl
  have l1 : |-1 * Cn 1| < 1 / 3 := by rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; exact c3
  have lA : |A.1| < 2 / 5 := by show |-Cn 3| < _; rw [abs_neg, abs_of_pos c1]; linarith
  have s1 : SevenLossRun.Step tint q 3 (st A fun _ => 0, st A t₁) (st A ![0, 0, hi - 3 / 2, 0, 0, 0, 0], st A t₁) :=
    mv (j := 2) (by decide) (hi - 3 / 2) (by show -(7 / 2 : ℝ) ≤ _; linarith) (by show _ ≤ (0 : ℝ); linarith) lA
  have s2 : SevenLossRun.Step tint q 3 (st A ![0, 0, hi - 3 / 2, 0, 0, 0, 0], st A t₁) (st A ![hi, 0, hi - 3 / 2, 0, 0, 0, 0], st A t₁) :=
    mv (j := 0) (by decide) hi (by show -(1 / 10 : ℝ) ≤ _; linarith) (by show _ ≤ (0 : ℝ); linarith) lA
  have s3 : SevenLossRun.Step tint q 3 (st A ![hi, 0, hi - 3 / 2, 0, 0, 0, 0], st A t₁) (st A ![hi, hi, hi - 3 / 2, 0, 0, 0, 0], st A t₁) :=
    mv (j := 1) (by decide) hi (by show -(1 / 10 : ℝ) ≤ _; linarith) (by show _ ≤ (0 : ℝ); linarith) lA
  have s4 : SevenLossRun.Step tint q 3 (st A ![hi, hi, hi - 3 / 2, 0, 0, 0, 0], st A t₁) (st A ![hi, hi, hi - 3 / 2, 0, 0, 0, 0], st (-1 * Cn 1, -Sn 3) t₁) :=
    wide (s := -1) (u := Cn 3) (u' := Cn 1) (j := 2) (H := hi) (H' := 0) (.inr rfl) (neg_one_mul _).symm c1 c2 (by linarith) hq (by decide)
      (by show hi - 3 / 2 + 3 / 4 < -Sn 3; linarith) rfl rfl rfl rfl (by linarith) (by show -Sn 3 ≤ _; linarith) (by show -Sn 3 ≤ _; linarith)
  have s5 : SevenLossRun.Step tint q 3 (st A ![hi, hi, hi - 3 / 2, 0, 0, 0, 0], st (-1 * Cn 1, -Sn 3) t₁)
      (st A ![hi, hi, hi - 3 / 2, 0, hi, 0, 0], st (-1 * Cn 1, -Sn 3) t₁) := mv (j := 4) (by decide) hi le_rfl (by show _ ≤ (0 : ℝ); linarith) lA
  have s6 : SevenLossRun.Step tint q 3 (st A ![hi, hi, hi - 3 / 2, 0, hi, 0, 0], st (-1 * Cn 1, -Sn 3) t₁)
      (st A ![hi, hi, hi - 3 / 2, 0, hi, hi, 0], st (-1 * Cn 1, -Sn 3) t₁) :=
    mv (j := 5) (by decide) hi (by show -(1 / 10 : ℝ) ≤ _; linarith) (by show _ ≤ (0 : ℝ); linarith) lA
  have s7 : SevenLossRun.Step tint q 3 (st A ![hi, hi, hi - 3 / 2, 0, hi, hi, 0], st (-1 * Cn 1, -Sn 3) t₁)
      (st A ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁) :=
    mv (j := 6) (by decide) hi (by show -(1 / 10 : ℝ) ≤ _; linarith) (by show _ ≤ (0 : ℝ); linarith) lA
  have s8 : SevenLossRun.Step tint q 3 (st A ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁)
      (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁) := mvl lA (by show |-1 * Cn 1| < _; linarith)
  exact (((((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8

/-- **The service under `hi`**: home, out to robot `4`, robot `4` goes to its row, home. -/
theorem seg_three :
    Relation.ReflTransGen (SevenLossRun.Step tint q 3) (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁)
      (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, f5, ⟨f1, f2⟩, f3, f4⟩ := nums
  have hid : hi = Sn 1 - Sn 3 := rfl
  have l1 : |-1 * Cn 1| < 1 / 3 := by rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; exact c3
  have l1' : |Cn 1| < 1 / 3 := by rw [abs_of_pos (by linarith)]; exact c3
  have l0 : |(0 : ℝ)| < 2 / 5 := by rw [abs_zero]; norm_num
  have s9 : SevenLossRun.Step tint q 3 (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (-1 * Cn 1, -Sn 3) t₁)
      (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (0, hi) t₁) := by
    refine hm (g := 2) l1 (by decide) ?_ ?_ ?_ ?_ ⟨4, by decide, ?_⟩
    · rw [ranks 2, show (![3, 2, 1, 1, 1, 2, 3] : Fin 7 → ℕ) 2 = 1 from rfl, sig_two, hid]; exact Prod.ext (neg_one_mul _) (by simp only; ring)
    · exact r_two _
    · intro f hf; fin_cases f; exacts [.inl rfl, .inl rfl, .inr (r_two _), absurd rfl hf, .inl rfl, .inl rfl, .inl rfl]
    · rw [seats]; intro f hf h; fin_cases f; exacts [absurd h (by norm_num), absurd h (by norm_num), absurd h (by norm_num), absurd rfl hf,
        absurd h (by norm_num), absurd h (by norm_num), absurd h (by norm_num)]
    · rw [rows]; show hi ≠ hi - 3 / 2; linarith
  have s10 : SevenLossRun.Step tint q 3 (st (-1 * Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (0, hi) t₁)
      (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (0, hi) t₁) := mvl (by show |-1 * Cn 1| < _; linarith) l0
  have s11 : SevenLossRun.Step tint q 3 (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (0, hi) t₁)
      (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₁) := by
    refine out (g := 4) (β := 1) (by decide) ?_ ?_ ?_ zero_le_one le_rfl ?_ (.inl rfl)
    · rw [rows]; show hi ≠ hi - 3 / 2; linarith
    · intro f hf; fin_cases f; exacts [.inl rfl, .inl rfl, .inr (r_two _), absurd rfl hf, .inl rfl, .inl rfl, .inl rfl]
    · rw [seats]; intro f hf h h'
      fin_cases f; exacts [.inl (by norm_num), .inl (by norm_num), absurd (r_two _) h, absurd rfl hf, absurd rfl h', .inl (by norm_num), .inl (by norm_num)]
    · rw [ranks 4, show (![3, 2, 1, 1, 1, 2, 3] : Fin 7 → ℕ) 4 = 1 from rfl, sig_four, hid]; unfold onWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
  have s12 : SevenLossRun.Step tint q 3 (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₁)
      (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₁) := mvl l0 (by show |Cn 1| < _; linarith)
  have s13 : SevenLossRun.Step tint q 3 (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₁)
      (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₂) := by
    refine ob (j := 4) (k := 1) (Ξ := hi) (by decide) (by norm_num) ?_ (by show |Cn 1| < _; linarith) rfl ?_ ?_ ⟨1, by decide, by decide, by rw [ranks]; decide⟩ ?_
    · rw [sig_four, hid]; exact Prod.ext rfl (by simp only; ring)
    · rw [row_one]; exact ⟨by show _ < hi; linarith, le_rfl⟩
    · rw [seats]; intro g h1 h2
      fin_cases g; exacts [.inr ⟨rfl, by norm_num⟩, .inr ⟨rfl, by norm_num⟩, .inl (r_two _), absurd rfl h1, absurd rfl h2, .inr ⟨rfl, by norm_num⟩, .inr ⟨rfl, by norm_num⟩]
    · rw [row_one]; funext k; fin_cases k <;> rfl
  have s14 : SevenLossRun.Step tint q 3 (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi, hi, hi], st (Cn 1, -Sn 3) t₂)
      (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (Cn 1, -Sn 3) t₂) :=
    mv (j := 4) (by decide) (hi - 3 / 2) le_rfl (by show _ ≤ hi; linarith) (by show |Cn 1| < _; linarith)
  have s15 : SevenLossRun.Step tint q 3 (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (Cn 1, -Sn 3) t₂)
      (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂) := by
    refine hm (g := 4) l1' (by decide) ?_ ?_ ?_ ?_ ⟨0, by decide, ?_⟩
    · rw [ranks 4, show (![3, 2, 1, 1, 1, 2, 3] : Fin 7 → ℕ) 4 = 1 from rfl, sig_four, hid]; exact Prod.ext rfl (by simp only; ring)
    · exact r_four _
    · intro f hf; fin_cases f; exacts [.inl rfl, .inl rfl, .inr (r_two _), absurd rfl hf, .inr (r_four _), .inl rfl, .inl rfl]
    · rw [seats]; intro f hf h; fin_cases f; exacts [absurd h (by norm_num), absurd h (by norm_num), absurd h (by norm_num), absurd rfl hf,
        absurd h (by norm_num), absurd h (by norm_num), absurd h (by norm_num)]
    · rw [rows]; show hi ≠ hi - 7 / 2; linarith
  have s16 : SevenLossRun.Step tint q 3 (st (Cn 1, -Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂)
      (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂) := mvl (by show |Cn 1| < _; linarith) l0
  exact (((((((Relation.ReflTransGen.single s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail s16

/-- **Two heights again**: out towards robot `5`, stopped on the way; robots `0` and `1` end their old moves; the leader goes out to the signal point
of robot `4` for the rank `3` under `-1/10`; the other old moves end. -/
theorem seg_four (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    Relation.ReflTransGen (SevenLossRun.Step tint q 3) (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂)
      (st B h₃, st B t₂) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, f5, ⟨f1, f2⟩, f3, f4⟩ := nums
  have hid : hi = Sn 1 - Sn 3 := rfl
  have l0 : |(0 : ℝ)| < 2 / 5 := by rw [abs_zero]; norm_num
  have lc : |frac * Cn 5| < 2 / 5 := by rw [abs_of_pos f3]; linarith
  have l3 : |1 * Cn 3| < 2 / 5 := by rw [one_mul, abs_of_pos c1]; linarith
  have s17 : SevenLossRun.Step tint q 3 (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (0, hi) t₂)
      (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂) := by
    refine out (g := 5) (β := frac) (by decide) ?_ ?_ ?_ f1.le f2 ?_ (.inr ?_)
    · rw [rows]; show hi ≠ hi - 5 / 2; linarith
    · intro f hf; fin_cases f; exacts [.inl rfl, .inl rfl, .inr (r_two _), absurd rfl hf, .inr (r_four _), .inl rfl, .inl rfl]
    · rw [seats]; intro f hf h h'
      fin_cases f; exacts [.inl (by norm_num), .inr (by norm_num), absurd (r_two _) h, absurd rfl hf, absurd (r_four _) h, absurd rfl h', .inl (by norm_num)]
    · have : frac * Sn 5 = Sn 1 + 1 / 10 := div_mul_cancel₀ _ f5.ne'
      rw [ranks 5, show (![3, 2, 1, 1, 1, 2, 3] : Fin 7 → ℕ) 5 = 2 from rfl, sig_five, hid]; unfold onWay
      exact Prod.ext (by simp only; ring) (by simp only; linear_combination this)
    · unfold Six.Service.sqDist
      simp only
      rw [hid]
      nlinarith [sq_nonneg (0 - frac * Cn 5)]
  have s18 : SevenLossRun.Step tint q 3 (st (0, hi) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂)
      (st (frac * Cn 5, -(1 / 10) - Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂) := mvl l0 lc
  have s19 : SevenLossRun.Step tint q 3 (st (frac * Cn 5, -(1 / 10) - Sn 3) ![hi, hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂)
      (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂) :=
    mv (j := 0) (by decide) (-(1 / 10)) le_rfl d1.le lc
  have s20 : SevenLossRun.Step tint q 3 (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), hi, hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂)
      (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂) :=
    mv (j := 1) (by decide) (-(1 / 10)) le_rfl d1.le lc
  have s21 : SevenLossRun.Step tint q 3 (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st (frac * Cn 5, -(1 / 10) - Sn 3) t₂)
      (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st B t₂) :=
    wide (s := 1) (u := frac * Cn 5) (u' := Cn 3) (j := 4) (H := -(1 / 10)) (H' := hi) (.inl rfl) (one_mul _).symm f3 f4 (by linarith) hq (by decide)
      (by show hi - 3 / 2 + 3 / 4 < -(1 / 10) - Sn 3; linarith) rfl rfl rfl rfl (by linarith) (by show -(1 / 10) - Sn 3 ≤ _; linarith)
      (by show -(1 / 10) - Sn 3 ≤ _; linarith)
  have s22 : SevenLossRun.Step tint q 3 (st (frac * Cn 5, -(1 / 10) - Sn 3) ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st B t₂)
      (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st B t₂) := mvl lc l3
  have s23 : SevenLossRun.Step tint q 3 (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, hi, hi], st B t₂)
      (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, -(1 / 10), hi], st B t₂) := mv (j := 5) (by decide) (-(1 / 10)) le_rfl d1.le l3
  have s24 : SevenLossRun.Step tint q 3 (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, -(1 / 10), hi], st B t₂)
      (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, -(1 / 10), -(1 / 10)], st B t₂) := mv (j := 6) (by decide) (-(1 / 10)) le_rfl d1.le l3
  have s25 : SevenLossRun.Step tint q 3 (st B ![-(1 / 10), -(1 / 10), hi - 3 / 2, 0, hi - 3 / 2, -(1 / 10), -(1 / 10)], st B t₂) (st B h₃, st B t₂) :=
    mv (j := 2) (by decide) (-(1 / 10) - 3 / 2) (by show -(7 / 2 : ℝ) ≤ _; norm_num) (by show _ ≤ hi - 3 / 2; linarith) l3
  exact ((((((((Relation.ReflTransGen.single s17).tail s18).tail s19).tail s20).tail s21).tail s22).tail s23).tail s24).tail s25

/-- **The second call**: robot `4` of rank `1`, on its row under `hi`, obeys the signal for the rank `3` under `-1/10`. -/
theorem call_two : SevenLossRun.Step tint q 3 (st B h₃, st B t₂) (st B h₃, st B t₃) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, -⟩ := nums
  refine ob (j := 4) (k := 3) (Ξ := -(1 / 10)) (by decide) (by norm_num) (by rw [sig_four]; exact Prod.ext (one_mul _) rfl)
    (by show |1 * Cn 3| < _; rw [one_mul, abs_of_pos c1]; linarith) rfl ?_ ?_ ⟨1, by decide, by decide, by rw [ranks]; decide⟩ ?_
  · rw [row_three]; exact ⟨by show _ < hi - 3 / 2; linarith, by show hi - 3 / 2 ≤ _; linarith⟩
  · rw [seats]; intro g h1 h2
    fin_cases g; exacts [.inr ⟨rfl, by norm_num⟩, .inr ⟨rfl, by norm_num⟩, .inl (r_two _), absurd rfl h1, absurd rfl h2, .inr ⟨rfl, by norm_num⟩, .inr ⟨rfl, by norm_num⟩]
  · rw [row_three, show (-(1 / 10) - 7 / 2 : ℝ) = -(18 / 5) by norm_num]; funext k; fin_cases k <;> rfl

/-- **Rule W for one follower**, while the leader passes `(-2/5, 0)`: the destination is `-1/10`, it is stopped at `v`. -/
theorem wt {L : ℝ × ℝ} {t t' : Fin 7 → ℝ} {v : ℝ} {i : Fin 7} (h3 : i ≠ 3) (hq : 0 ≤ q ∧ q ≤ 1 / 100) (hv : -(1 / 10) ≤ v ∧ v ≤ -(1 / 100)) (idle : t i = 0)
    (hh : Function.update t i v = t' := by funext k; fin_cases k <;> rfl) :
    Act tint q (st (-(2 / 5), 0) fun _ => 0, st L t) (st (-(2 / 5), 0) fun _ => 0, st L t') := by
  subst hh
  have lp : |((-(2 / 5) : ℝ), (0 : ℝ)).1| ≤ 1 / 2 := by show |(-(2 / 5) : ℝ)| ≤ _; rw [abs_neg, abs_of_pos] <;> norm_num
  have hc := st_cells (h := fun _ => 0) lp
  have hl := st_leads (h := fun _ => 0) lp
  set x := st (-(2 / 5), 0) fun _ => 0 with hx
  have xi : ∀ {f}, f ≠ 3 → x f = (seat f, 0) := fun hf => st_f hf
  have xl : x 3 = (-(2 / 5), 0) := st_l
  have io := fun f => inner_ne odd7 (by norm_num) hc hl (f := f)
  obtain ⟨Q, hQ⟩ := sight_ex x tint i (x i).2
  have hp := view_pts hQ
  have hwt : WaitX x (0 + (x i).2) := by
    rw [xi h3]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd odd7).1 h.1
      obtain rfl := lead_one (by norm_num) hc h hl
      rw [xl, offs_mid]
      exact ⟨by rw [abs_neg]; exact abs_of_pos (by norm_num), by norm_num⟩
    · rw [xi ((io f).1 hf)]; norm_num
  have hwt := (waitAt_iff hp).2 hwt
  have hs : GridStep 1 7 (palette tint) Q (x i).1 ((x i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨(io i).2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hp).1 h
    have a1 := h1 0 ((io 0).2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [xi (by decide)] at a1
    rw [xl, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(-(2 / 5) : ℝ)| / 4 := a2
    rw [abs_neg, abs_of_pos (by norm_num)] at a2
    linarith
  refine look_act (by rw [xi h3, st_f h3, idle]) hQ hs (st_upd h3).symm ?_
  rw [xi h3]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := v) (by norm_num) (by linarith [hv.1]) (by linarith [hv.2]) hq.1
    (by linarith [hv.2, hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + v) = (seat i, v) from by rw [zero_add]] at this

/-- **From the leader at `(-2/5, 0)` to the dropped row**: five looks by rule W, one move. -/
theorem to_drop (hq : 0 ≤ q ∧ q ≤ 1 / 100) :
    Relation.ReflTransGen (Act tint q) (st (-(2 / 5), 0) fun _ => 0, st (-Cn 3, 0) fun _ => 0) (st (-Cn 3, 0) fun _ => 0, st (-Cn 3, 0) t₀) := by
  obtain ⟨-, -, -, ⟨d1, d2⟩, -⟩ := nums
  have z : -(1 / 10 : ℝ) ≤ -(1 / 10) ∧ -(1 / 10 : ℝ) ≤ -(1 / 100) := by norm_num
  have s1 := wt (L := (-Cn 3, 0)) (t := fun _ => 0) (t' := ![-(1 / 10), 0, 0, 0, 0, 0, 0]) (i := 0) (by decide) hq z rfl
  have s2 := wt (L := (-Cn 3, 0)) (t := ![-(1 / 10), 0, 0, 0, 0, 0, 0]) (t' := ![-(1 / 10), -(1 / 10), 0, 0, 0, 0, 0]) (i := 1) (by decide) hq z rfl
  have s3 := wt (L := (-Cn 3, 0)) (t := ![-(1 / 10), -(1 / 10), 0, 0, 0, 0, 0]) (t' := ![-(1 / 10), -(1 / 10), 0, 0, hi, 0, 0]) (i := 4) (by decide) hq
    ⟨d1.le, d2⟩ rfl
  have s4 := wt (L := (-Cn 3, 0)) (t := ![-(1 / 10), -(1 / 10), 0, 0, hi, 0, 0]) (t' := ![-(1 / 10), -(1 / 10), 0, 0, hi, -(1 / 10), 0]) (i := 5) (by decide) hq z rfl
  have s5 := wt (L := (-Cn 3, 0)) (t := ![-(1 / 10), -(1 / 10), 0, 0, hi, -(1 / 10), 0]) (t' := t₀) (i := 6) (by decide) hq z rfl
  have s6 := move_full (col := tint) (q := q) (st (-(2 / 5), 0) fun _ => 0) (st (-Cn 3, 0) t₀) 3 st_l
  rw [st_upd_l] at s6
  exact (((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6

end chain

/-! ## The run -/

section final

variable {δ : ℝ}

theorem lead_one' {h : Fin 7 → ℝ} {L : ℝ × ℝ} (hL : |L.1| ≤ 1 / 2) {l : Fin 7} (hl : Leads (st L h) 0 l) : l = 3 :=
  lead_one (by norm_num) (st_cells hL) hl (st_leads hL)

/-- **An event run from the start at rest reaches the dropped row**, robot `2` without a target of rule W. -/
theorem reach_drop (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ (r : Run start_inj tint_twice δ) (s : ℕ), Good r ∧ Fr (r.state s) ∧ Norm tint (r.state s) (st (-Cn 3, 0) fun _ => 0, st (-Cn 3, 0) t₀) := by
  let any : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun _ _ => True
  have h01 : tint 0 ≠ tint 1 := by decide
  obtain ⟨-, -, ⟨n1, n2, n3⟩, -⟩ := nums
  let r₀ : Run start_inj tint_twice δ := ⟨startConf (axesAt δ) (World start_inj tint_twice).1, fun _ => .arrive (0 : Fin 7), fun _ => halt 1⟩
  have g₀ : Good r₀ := ⟨rfl, fun _ => halt_ok δ 1⟩
  have m₀ : Norm tint (r₀.state 0) (start, start) := ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
  have es : start = st (-(3 / 5), 0) fun _ => 0 := level_st _
  -- the leader looks and is stopped at `(-cos 3τ / 3, 0)`
  have den : 0 < 3 / 5 - Cn 3 := by linarith
  obtain ⟨r₁, N₁, g₁, -, m₁⟩ := look_ext (R := any) (i := 3) (d := (0, 0)) (z := (-Cn 3, 0)) (β := 1 - 5 / 3 * Cn 3) g₀ m₀ rfl (start_dest h01 tint_twice)
    (by linarith) (by linarith) (by rw [start_lead]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp))
    (.inr (by rw [start_lead]; unfold Six.Service.sqDist; simp only; nlinarith)) trivial
  have e₁ : (start, Function.update start 3 (-Cn 3, 0)) = (st (-(3 / 5), 0) (fun _ => 0), st (-Cn 3, 0) fun _ => 0) := by rw [es, st_upd_l]
  rw [e₁] at m₁
  -- it passes `(-2/5, 0)`
  obtain ⟨r₂, N₂, g₂, -, m₂⟩ := move_ext (R := any) (i := 3) (β := 1 / 5 / (3 / 5 - Cn 3)) g₁ m₁ (by positivity) ((div_le_one den).2 (by linarith)) trivial
  have e₂ : partWay (st (-(3 / 5), 0) (fun _ => 0) 3) (st (-Cn 3, 0) (fun _ => 0) 3) (1 / 5 / (3 / 5 - Cn 3)) = (-(2 / 5), 0) := by
    have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
    rw [st_l, st_l]; unfold partWay
    refine Prod.ext ?_ (by simp)
    simp only
    linear_combination this
  rw [e₂, st_upd_l] at m₂
  -- now there is a frame
  have F₂ : Fr (r₂.state N₂) := by
    have c1 := st_cells (L := (-(2 / 5), 0)) (h := fun _ => 0) (by show |(-(2 / 5) : ℝ)| ≤ _; rw [abs_neg, abs_of_pos] <;> norm_num)
    have c2 := st_cells (L := (-Cn 3, 0)) (h := fun _ => 0) (by show |-Cn 3| ≤ _; rw [abs_neg, abs_of_pos n1]; linarith)
    have hv := m₂.vis
    have key : ∀ (p : P) (a : ℝ × ℝ) (i : ℕ), (p 0, p 1) = a → FCol 7 i a.1 → FCol 7 i (fold 7 ((p 0 - 0) / 1)) := fun p a i h h' => by
      have h0 : p 0 = a.1 := congrArg Prod.fst h
      rw [fold_odd odd7, sub_zero, div_one, h0]; exact h'
    exact ⟨one_pos, Equiv.refl _, fun i => ⟨key (place (r₂.state N₂) i) _ _ (congrFun (congrArg Prod.fst hv) i) (c1 i),
      key (Two.aimBy program (r₂.state N₂) i) _ _ (congrFun (congrArg Prod.snd hv) i) (c2 i)⟩⟩
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h01 h0 (fun _ _ h => h) (to_drop ⟨h0.le, h1⟩) g₂ le_rfl F₂ m₂
  obtain ⟨r₄, a₄, st⟩ := fair_run g₃ N₃
  refine ⟨r₃, N₃, g₃, ?_, m₃⟩
  have F₃ : Fr (r₄.state N₂) := by rw [st N₂ E₃.le, E₃.old N₂ le_rfl]; exact F₂
  have := p2_frame δ h0 (World start_inj tint_twice) r₄ a₄ (by show 5 ≤ 7; norm_num) (two_cols tint_twice h01) 1 0 N₂ F₃ N₃ E₃.le
  have : Fr (r₄.state N₃) := this
  rwa [st N₃ le_rfl] at this

/-- A sequence that goes from `p` to `p' ≠ p` only by the one change has an exact time of it. -/
theorem jump {T : Type*} {f : ℕ → T} {p p' : T} (hne : p ≠ p') {N N' : ℕ} (hN : N ≤ N') (h0 : f N = p) (h1 : f N' = p')
    (hs : ∀ k, N ≤ k → k < N' → f (k + 1) = f k ∨ f k = p ∧ f (k + 1) = p') : ∃ k, (N ≤ k ∧ k < N') ∧ f k = p ∧ f (k + 1) = p' := by
  by_contra hno
  have key : ∀ k, N ≤ k → k ≤ N' → f k = p := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h0
    | succ k hk ih =>
      intro h
      rcases hs k hk h with e | e
      · rw [e]; exact ih (by omega)
      · exact absurd ⟨k, ⟨hk, h⟩, e⟩ hno
  exact hne ((key N' hN le_rfl).symm.trans h1)

/-- **Two wrong calls in one admitted run from a start at rest** (`n = 7`, three colours, least move `δ ≤ 1/100` of the spacing), before a complete break.
At time `s` the robots are in the frame and the row is `Dropped`.  The event `a` gives robot `2` the target `-7/2`, the event `b` robot `4` the target `-18/5`;
both have rank `1`, and robot `2` keeps its target.  Places and targets at `a`, `a + 1`, `b`, `b + 1` are listed. -/
theorem two_calls (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run start_inj tint_twice δ, EAdmitted (axesAt δ) (World start_inj tint_twice).1 r ∧ ∃ s a b, (s ≤ a ∧ a < b) ∧
      Framed 1 0 (r.posAt s) (aimAt r s) ∧ Dropped r 1 0 0 s ∧ (∀ u, s ≤ u → u ≤ b + 1 → ¬ ∃ h, WaitX (placesAt r 1 0 u) h) ∧
      ((placesAt r 1 0 a = st A (fun _ => 0) ∧ aimsAt r 1 0 a = st A t₀) ∧ placesAt r 1 0 (a + 1) = st A (fun _ => 0) ∧ aimsAt r 1 0 (a + 1) = st A t₁) ∧
      (placesAt r 1 0 b = st B h₃ ∧ aimsAt r 1 0 b = st B t₂) ∧ placesAt r 1 0 (b + 1) = st B h₃ ∧ aimsAt r 1 0 (b + 1) = st B t₃ := by
  have h01 : tint 0 ≠ tint 1 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  obtain ⟨-, -, ⟨n1, n2, n3⟩, ⟨d1, d2⟩, -⟩ := nums
  have ab : |-Cn 3| < 2 / 5 := by rw [abs_neg, abs_of_pos n1]; linarith
  let S := SevenLossRun.Step tint δ 3
  let R₁ : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun p p' =>
    p = (st A fun _ => 0, st A t₀) ∧ p' = (st A fun _ => 0, st A t₁)
  let R₂ : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun p p' => p = (st B h₃, st B t₂) ∧ p' = (st B h₃, st B t₃)
  have c₁ : ∀ p p', R₁ p p' → S p p' := by rintro _ _ ⟨rfl, rfl⟩; exact call_one
  have c₂ : ∀ p p', R₂ p p' → S p p' := by rintro _ _ ⟨rfl, rfl⟩; exact call_two
  obtain ⟨r₀, s, g₀, F₀, m₀⟩ := reach_drop h0 h1
  obtain ⟨r₁, N₁, g₁, E₁, m₁⟩ := chain_ext h01 h0 (fun _ _ h => h.1) (seg_one hq) g₀ le_rfl F₀ m₀
  have F₁ : Fr (r₁.state s) := by rw [E₁.old s le_rfl]; exact F₀
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := chain_ext h01 h0 (fun _ _ h => (c₁ _ _ h).1) (.single ⟨rfl, rfl⟩ : Relation.ReflTransGen R₁ _ _) g₁ E₁.le F₁ m₁
  have F₂ : Fr (r₂.state s) := by rw [E₂.old s E₁.le]; exact F₁
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h01 h0 (fun _ _ h => h.1) (((seg_two hq).trans seg_three).trans (seg_four hq)) g₂ (E₁.le.trans E₂.le) F₂ m₂
  have F₃ : Fr (r₃.state s) := by rw [E₃.old s (E₁.le.trans E₂.le)]; exact F₂
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := chain_ext h01 h0 (fun _ _ h => (c₂ _ _ h).1) (.single ⟨rfl, rfl⟩ : Relation.ReflTransGen R₂ _ _) g₃
    ((E₁.le.trans E₂.le).trans E₃.le) F₃ m₃
  obtain ⟨r, hr, st'⟩ := fair_run g₄ N₄
  have l₁ := E₁.le
  have l₂ := E₂.le
  have l₃ := E₃.le
  have l₄ := E₄.le
  have o₃ : ∀ k ≤ N₃, r.state k = r₃.state k := fun k hk => (st' k (hk.trans l₄)).trans (E₄.old k hk)
  have o₂ : ∀ k ≤ N₂, r.state k = r₂.state k := fun k hk => (o₃ k (hk.trans l₃)).trans (E₃.old k hk)
  have o₁ : ∀ k ≤ N₁, r.state k = r₁.state k := fun k hk => (o₂ k (hk.trans l₂)).trans (E₂.old k hk)
  have V₀ : vis (r.state s) = (st (-Cn 3, 0) fun _ => 0, st (-Cn 3, 0) t₀) := by rw [o₁ s l₁, E₁.old s le_rfl, m₀.vis]
  have V₁ : vis (r.state N₁) = (st A fun _ => 0, st A t₀) := by rw [o₁ _ le_rfl, m₁.vis]
  have V₂ : vis (r.state N₂) = (st A fun _ => 0, st A t₁) := by rw [o₂ _ le_rfl, m₂.vis]
  have V₃ : vis (r.state N₃) = (st B h₃, st B t₂) := by rw [o₃ _ le_rfl, m₃.vis]
  have V₄ : vis (r.state N₄) = (st B h₃, st B t₃) := by rw [st' _ le_rfl, m₄.vis]
  have J₁ : ∀ k, N₁ ≤ k → k < N₂ → vis (r.state (k + 1)) = vis (r.state k) ∨ R₁ (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [o₂ k h'.le, o₂ (k + 1) h']; exact E₂.step k h h'
  have J₂ : ∀ k, N₃ ≤ k → k < N₄ → vis (r.state (k + 1)) = vis (r.state k) ∨ R₂ (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st' k h'.le, st' (k + 1) h']; exact E₄.step k h h'
  have J : ∀ k, s ≤ k → k < N₄ → vis (r.state (k + 1)) = vis (r.state k) ∨ S (vis (r.state k)) (vis (r.state (k + 1))) := by
    intro k h h'
    by_cases k₁ : k < N₁
    · rw [o₁ k k₁.le, o₁ (k + 1) k₁]; exact E₁.step k h k₁
    by_cases k₂ : k < N₂
    · exact (J₁ k (not_lt.1 k₁) k₂).imp_right (c₁ _ _)
    by_cases k₃ : k < N₃
    · rw [o₃ k k₃.le, o₃ (k + 1) k₃]; exact E₃.step k (not_lt.1 k₂) k₃
    · exact (J₂ k (not_lt.1 k₃) h').imp_right (c₂ _ _)
  have near : ∀ k, s ≤ k → k ≤ N₄ → |((vis (r.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [V₀]; show |(st (-Cn 3, 0) (fun _ => 0) 3).1| < _; rw [st_l]; exact ab
    | succ k hk ih =>
      intro hT
      rcases J k hk hT with h | h
      · rw [h]; exact ih (by omega)
      · exact h.2.2
  have ne₁ : ((st A fun _ => 0, st A t₀) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) ≠ (st A fun _ => 0, st A t₁) := fun h => by
    have h : (st A t₀ 2).2 = (st A t₁ 2).2 := congrArg (fun p => (p.2 2).2) h
    rw [st_f (by decide), st_f (by decide)] at h
    have h : (0 : ℝ) = -(7 / 2) := h
    norm_num at h
  have ne₂ : ((st B h₃, st B t₂) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) ≠ (st B h₃, st B t₃) := fun h => by
    have h : (st B t₂ 4).2 = (st B t₃ 4).2 := congrArg (fun p => (p.2 4).2) h
    rw [st_f (by decide), st_f (by decide)] at h
    have h : hi - 3 / 2 = -(18 / 5) := h
    linarith
  obtain ⟨a, ⟨a1, a2⟩, A1, A2⟩ := jump (f := fun k => vis (r.state k)) ne₁ l₂ V₁ V₂ J₁
  obtain ⟨b, ⟨b1, b2⟩, B1, B2⟩ := jump (f := fun k => vis (r.state k)) ne₂ l₄ V₃ V₄ J₂
  have A1 : vis (r.state a) = _ := A1
  have A2 : vis (r.state (a + 1)) = _ := A2
  have B1 : vis (r.state b) = _ := B1
  have B2 : vis (r.state (b + 1)) = _ := B2
  refine ⟨r, hr, s, a, b, ⟨l₁.trans a1, by omega⟩, ?_, ?_, fun u h h' => ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have : Fr (r.state s) := by rw [o₂ s (l₁.trans l₂)]; exact F₂
    exact this
  · have hL : |((-Cn 3, 0) : ℝ × ℝ).1| ≤ 1 / 2 := by show |-Cn 3| ≤ _; linarith
    show SevenRowRest.Drop (placesAt r 1 0 s) (aimsAt r 1 0 s) 0 ∧ ∀ l : Fin 7, Leads (placesAt r 1 0 s) 0 l →
      aimsAt r 1 0 s l = placesAt r 1 0 s l ∧ |(placesAt r 1 0 s l).1| < 2 / 5
    rw [places_vis, aims_vis, V₀]
    refine ⟨⟨fun l h => ?_, fun f hf => ?_⟩, fun l h => ?_⟩
    · obtain rfl := lead_one' hL h
      exact ⟨by simp only [st_l], by simp only [st_l]⟩
    · have hne : f ≠ 3 := (inner_ne odd7 (by norm_num) (st_cells hL) (st_leads hL)).1 hf
      show 0 - 1 / 10 ≤ (st (-Cn 3, 0) t₀ f).2 ∧ (st (-Cn 3, 0) t₀ f).2 ≤ (st (-Cn 3, 0) (fun _ => 0) f).2 ∧ (st (-Cn 3, 0) (fun _ => 0) f).2 ≤ 0
      rw [st_f hne, st_f hne]
      have u : ∀ f, 0 - 1 / 10 ≤ t₀ f ∧ t₀ f ≤ 0 := by
        have e1 : (0 - 1 / 10 : ℝ) ≤ -(1 / 10) ∧ -(1 / 10 : ℝ) ≤ 0 := by norm_num
        have e2 : (0 - 1 / 10 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := by norm_num
        have e3 : (0 - 1 / 10 : ℝ) ≤ hi ∧ hi ≤ 0 := ⟨by linarith, by linarith⟩
        intro f; fin_cases f; exacts [e1, e1, e2, e2, e3, e1, e1]
      exact ⟨(u f).1, (u f).2, le_rfl⟩
    · obtain rfl := lead_one' hL h
      exact ⟨by simp only [st_l], by simp only [st_l]; exact ab⟩
  · rw [places_vis]; exact no_wait odd7 (near u h (by omega))
  · rw [places_vis, A1]
  · rw [aims_vis, A1]
  · rw [places_vis, A2]
  · rw [aims_vis, A2]
  · rw [places_vis, B1]
  · rw [aims_vis, B1]
  · rw [places_vis, B2]
  · rw [aims_vis, B2]

/-! ## The two claims of the brief, and their negations -/

/-- **Every loss of rows is a call as in `Fell`**: if an event before a complete break gives a follower `f` a target below its row under `ρ - 1/10`
(so below its row under every height of the phase), then the state after it is `Fell` for some row, some follower and some rank.
**A refuted statement** (`not_onlyFell`), not to be used as a hypothesis. -/
def OnlyFell : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  w.1.n = 7 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c ρ s t, Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s → s ≤ t →
  (∀ u, s ≤ u → u ≤ t + 1 → ¬ ∃ h, WaitX (placesAt r α c u) h) → ∀ l f, Leads (placesAt r α c (t + 1)) 0 l → f ≠ l →
  aimsAt r α c (t + 1) f ≠ aimsAt r α c t f → (aimsAt r α c (t + 1) f).2 < rowOf w.1.col (ρ - 1 / 10) f →
  ∃ Ξ g k, g ≠ l ∧ Fell w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ l g k

/-- The rows lost by the followers under the height `Ξ`: the sum of the ways from the right rows down to the targets. -/
def lost {n m : ℕ} (col : Fin n → Fin m) (l : Fin n) (Ξ : ℝ) (y : Fin n → ℝ × ℝ) : ℝ := ∑ f ∈ Finset.univ.erase l, max 0 (rowOf col Ξ f - (y f).2)

/-- **At most `κ - 1` rows are lost in all** before a complete break, `κ` the number of colours, for some height not below `ρ - 1/10`.
**A refuted statement** (`not_totalLoss`), not to be used as a hypothesis. -/
def TotalLoss : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  w.1.n = 7 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c ρ s t, Framed α c (r.posAt s) (aimAt r s) → Dropped r α c ρ s → s ≤ t →
  (∀ u, s ≤ u → u ≤ t → ¬ ∃ h, WaitX (placesAt r α c u) h) → ∀ l, Leads (placesAt r α c t) 0 l →
  ∃ Ξ, ρ - 1 / 10 ≤ Ξ ∧ lost w.1.col l Ξ (aimsAt r α c t) ≤ ((palette w.1.col).card : ℝ) - 1

/-- Two followers of different ranks at one height are not both on their rows; with two such pairs the state is not `Fell`. -/
theorem level_not_fell {L : ℝ × ℝ} {h : Fin 7 → ℝ} {y : Fin 7 → ℝ × ℝ} {v Ξ : ℝ} {g : Fin 7} {k : ℕ} (e0 : h 0 = v) (e1 : h 1 = v) (e5 : h 5 = v)
    (e6 : h 6 = v) : ¬ Fell tint (st L h) y Ξ 3 g k := fun hF => by
  have pl : ∀ f, f ≠ 3 → f ≠ g → h f = rowOf tint Ξ f := fun f h3 hg => by
    have := (hF.rest f h3 hg).1
    rwa [st_f h3] at this
  have c0 : rowOf tint Ξ 0 = Ξ - 7 / 2 := congrFun (rows Ξ) 0
  have c1 : rowOf tint Ξ 1 = Ξ - 5 / 2 := congrFun (rows Ξ) 1
  have c5 : rowOf tint Ξ 5 = Ξ - 5 / 2 := congrFun (rows Ξ) 5
  have c6 : rowOf tint Ξ 6 = Ξ - 7 / 2 := congrFun (rows Ξ) 6
  by_cases hg : g = 0 ∨ g = 1
  · have a := pl 5 (by decide) (by rcases hg with rfl | rfl <;> decide)
    have b := pl 6 (by decide) (by rcases hg with rfl | rfl <;> decide)
    linarith
  · have a := pl 0 (by decide) fun e => hg (.inl e.symm)
    have b := pl 1 (by decide) fun e => hg (.inr e.symm)
    linarith

/-- **Neither wrong call of the run is `Fell`**, for any row, any follower and any rank. -/
theorem calls_not_fell {Ξ : ℝ} {g : Fin 7} {k : ℕ} : ¬ Fell tint (st A fun _ => 0) (st A t₁) Ξ 3 g k ∧ ¬ Fell tint (st B h₃) (st B t₃) Ξ 3 g k :=
  ⟨level_not_fell (v := 0) rfl rfl rfl rfl, level_not_fell (v := -(1 / 10)) rfl rfl rfl rfl⟩

/-- **Refuted for admitted runs from a start at rest.** -/
theorem not_onlyFell : ¬ OnlyFell := fun H => by
  obtain ⟨r, hr, s, a, b, ⟨h1, h2⟩, hF, hD, hW, -, ⟨p1, y1⟩, p2, y2⟩ := two_calls (δ := 1 / 100) (by norm_num) le_rfl
  obtain ⟨-, -, ⟨n1, n2, n3⟩, ⟨d1, d2⟩, -⟩ := nums
  have hB : |B.1| ≤ 1 / 2 := by show |1 * Cn 3| ≤ _; rw [one_mul, abs_of_pos n1]; linarith
  have ea : st B t₃ 4 = (seat 4, -(18 / 5)) := st_f (by decide)
  have eb : st B t₂ 4 = (seat 4, hi - 3 / 2) := st_f (by decide)
  obtain ⟨Ξ, g, k, -, h⟩ := H _ (by norm_num) (World start_inj tint_twice) r hr rfl ⟨(0 : Fin 7), (1 : Fin 7), by decide⟩ 1 0 0 s b hF hD (by omega) hW
    (3 : Fin 7) (4 : Fin 7) (by rw [p2]; exact st_leads hB) (by decide)
    (by
      rw [y1, y2]
      intro e
      have e : (st B t₃ 4).2 = (st B t₂ 4).2 := congrArg Prod.snd e
      rw [ea, eb] at e
      have e : -(18 / 5) = hi - 3 / 2 := e
      linarith)
    (by
      rw [y2]
      show (st B t₃ 4).2 < rowOf tint (0 - 1 / 10) 4
      rw [ea, ← r_four]
      show (-(18 / 5) : ℝ) < _
      norm_num)
  rw [p2, y2] at h
  exact calls_not_fell.2 h

/-- **At the end of the run at least `39/10` rows are lost**, by robots `2` and `4` alone, for every height that is not below `-1/10`; `κ - 1 = 2`. -/
theorem lost_big {Ξ : ℝ} (hΞ : -(1 / 10) ≤ Ξ) : 39 / 10 ≤ lost tint 3 Ξ (st B t₃) := by
  have ea : st B t₃ 4 = (seat 4, -(18 / 5)) := st_f (by decide)
  have eb : st B t₃ 2 = (seat 2, -(7 / 2)) := st_f (by decide)
  have h1 : ∑ f ∈ ({2, 4} : Finset (Fin 7)), max 0 (rowOf tint Ξ f - (st B t₃ f).2) ≤ lost tint 3 Ξ (st B t₃) :=
    Finset.sum_le_sum_of_subset_of_nonneg (by decide) fun _ _ _ => le_max_left _ _
  rw [Finset.sum_pair (by decide), ea, eb, ← r_two, ← r_four] at h1
  have m1 := le_max_right 0 (Ξ - 3 / 2 - -(7 / 2))
  have m2 := le_max_right 0 (Ξ - 3 / 2 - -(18 / 5))
  have h1 : max 0 (Ξ - 3 / 2 - -(7 / 2)) + max 0 (Ξ - 3 / 2 - -(18 / 5)) ≤ lost tint 3 Ξ (st B t₃) := h1
  linarith

/-- **Refuted for admitted runs from a start at rest**: the bound `κ - 1` of one call does not hold for the sum. -/
theorem not_totalLoss : ¬ TotalLoss := fun H => by
  obtain ⟨r, hr, s, a, b, ⟨h1, h2⟩, hF, hD, hW, -, -, p2, y2⟩ := two_calls (δ := 1 / 100) (by norm_num) le_rfl
  obtain ⟨-, -, ⟨n1, n2, n3⟩, -⟩ := nums
  have hB : |B.1| ≤ 1 / 2 := by show |1 * Cn 3| ≤ _; rw [one_mul, abs_of_pos n1]; linarith
  obtain ⟨Ξ, hΞ, h⟩ := H _ (by norm_num) (World start_inj tint_twice) r hr rfl ⟨(0 : Fin 7), (1 : Fin 7), by decide⟩ 1 0 0 s (b + 1) hF hD (by omega) hW
    (3 : Fin 7) (by rw [p2]; exact st_leads hB)
  rw [y2] at h
  have h : lost tint 3 Ξ (st B t₃) ≤ ((palette tint).card : ℝ) - 1 := h
  rw [card_tint] at h
  have := lost_big (Ξ := Ξ) (by linarith)
  push_cast at h
  linarith

end final

end SevenLossCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
