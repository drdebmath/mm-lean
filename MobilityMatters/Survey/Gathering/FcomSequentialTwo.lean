module

public import MobilityMatters.Survey.Gathering.Models.FcomSequential
public import MobilityMatters.Assemble.Plane.ArbitraryLights.ComposeFacts
public import MobilityMatters.Survey.Gathering.Models.Assumptions.FcomSequential
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Terai et al., Algorithm 7 (Cent-Ext-Light-Gather), in the generated model

Row `Claims.gathering.obligation_Terai2023Gathering_fcom_sequential_0` for the model
`model_fcom_sequential` (W6; tracker row 69 of `verify/survey/gathering.md`; proof design in
`proof/gathering-fcom-sequential-two.md` §8).

## The proposition, unfolded one level

`obligation_Terai2023Gathering_fcom_sequential_0 model_fcom_sequential _` is

```
ClaimT model_fcom_sequential .finite (Bound.atMost (fun _ => 2)) .finite .finite
  = ∃ u C, MeetsOn model_fcom_sequential (Covers model_fcom_sequential .finite C u)
             (atMost 2) .finite .finite u
```

that is: **one** uniform program `u` (a `PlaneUniformProgram axes_fcom_sequential`, one
`compute` for every team size, reading a team-free view) such that some world is covered,
`coloursAt u w = u.c ≤ 2` on every covered world, and `Solves u w` on every covered world.
With the class `.finite`, the covered worlds are the admitted ones, and every world is
admitted (`assembleT_admits`).

**Admitted worlds.**  A world is a `LightWorld` `⟨⟨k, inst⟩, initial⟩` whose base is well
formed for `axes_fcom_sequential` and `goal_fcom_sequential`: `k ≥ 3` (team `threePlus`),
any start `inst.start : Fin k → P` (point robots, towers allowed: `PointConfig` is `True`;
no connectivity requirement), any pattern (unused), and any initial colour code
`initial : Fin k → ℕ`, read as `initial i % 2` in the program's palette.

**Solves.**  `Solves u w` says: every run `e` of the program on the team `k` whose initial
configuration is the instance's (positions and colours), whose round schedule is
**sequential** (`IsSequential`: exactly one robot per round, fair), whose frames are any
similarities (no agreement, self-inconsistent), and which is **fault-free**, gathers:
`∃ T p, ∀ t ≥ T, ∀ i, pos t i = p`.  The system is the transparent FCOM plane system with
unlimited visibility, no multiplicity detection and non-rigid moves of minimum distance `1`;
the view of the activated robot gives its own local position, the set of local positions
(with its own), no own colour, and the **set** of local `(position, colour)` pairs of the
other robots, *including those at its own position* (local-aware).

## The program

Algorithm 7 with colours `T = 0` and `M = 1`.  The activated robot discards the coloured
positions at zero displacement (its own position): this is the source's local-unaware
set-view (`unawareView`), and the program reads nothing else (`program_local_unaware`).
Let `S` be the set of `T` positions it then sees: (1) `S = ∅`: become `T`, stay; (2) `S = {q}`:
become `M`, go to `q`; (3) otherwise become `M`, stay.

## The proof

`StepSpec` is the transition of the activated robot in global coordinates; the engine's step
satisfies it (`native_stepSpec`).  Over any fair sequence of `StepSpec` steps:
L1 (`pos_eq_of_colT`), L2 (`colM_of_two_le`, `tIdx_succ_subset`), L3 (`exists_card_tPos_le_one`), L4
(`tPos_singleton_succ`, `tPos_empty_succ`, `exists_tPos_singleton_forever`) and L5
(`reach_target`, `gathers_of_spec`).
-/

namespace MobilityMatters.Survey.Gathering.FcomSequentialTwo

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- The colour `T` (target). -/
def colT : Fin 2 := 0
/-- The colour `M` (move). -/
def colM : Fin 2 := 1

/-- The two colours `colM` and `colT` differ, so a robot coloured `colM` is not a `T` robot. Used in
the one-step lemmas `pos_eq_of_colT`, `tIdx_succ_subset` and `tPos_singleton_succ`. -/
theorem colM_ne_colT : colM ≠ colT := by decide

/-! ## The transition in global coordinates -/

section Dynamics

variable {k : ℕ}

/-- The robots of colour `T`. -/
noncomputable def tIdx (col : Fin k → Fin 2) : Finset (Fin k) :=
  Finset.univ.filter (fun j => col j = colT)

/-- `P_T`: the positions that host a robot of colour `T`. -/
noncomputable def tPos (pos : Fin k → P) (col : Fin k → Fin 2) : Finset P :=
  (tIdx col).image pos

/-- A robot `j` belongs to `tIdx col` exactly when its colour `col j` is `colT`. -/
theorem mem_tIdx {col : Fin k → Fin 2} {j : Fin k} : j ∈ tIdx col ↔ col j = colT := by
  simp [tIdx]

/-- A point `y` belongs to `tPos pos col` exactly when some robot `j` of colour `colT` is at `y`. -/
theorem mem_tPos {pos : Fin k → P} {col : Fin k → Fin 2} {y : P} :
    y ∈ tPos pos col ↔ ∃ j, col j = colT ∧ pos j = y := by
  simp [tPos, tIdx]

/-- **One activation of Algorithm 7, in global coordinates**: the robot `r` is activated, the
others do not change; `D = P_T \ {pos r}` is the set of `T` positions `r` sees. -/
structure StepSpec (r : Fin k) (pos pos' : Fin k → P) (col col' : Fin k → Fin 2) : Prop where
  others : ∀ j, j ≠ r → pos' j = pos j ∧ col' j = col j
  rule1 : tPos pos col \ {pos r} = ∅ → pos' r = pos r ∧ col' r = colT
  rule2 : ∀ q, tPos pos col \ {pos r} = {q} →
    col' r = colM ∧ pos' r ∈ segment ℝ (pos r) q ∧ (pos' r = q ∨ 1 ≤ dist (pos r) (pos' r))
  rule3 : 2 ≤ (tPos pos col \ {pos r}).card → pos' r = pos r ∧ col' r = colM

section OneStep

variable {r : Fin k} {pos pos' : Fin k → P} {col col' : Fin k → Fin 2}

/-- **L1 (`T` robots do not move)**: a robot that ends its activation with colour `T` used
rule (1) and stayed; so `P_T` changes only by the activated robot's colour, at its own
position. -/
theorem pos_eq_of_colT (h : StepSpec r pos pos' col col') (hT : col' r = colT) :
    pos' r = pos r := by
  rcases Nat.lt_or_ge (tPos pos col \ {pos r}).card 2 with hlt | h2
  · rcases Nat.lt_succ_iff.1 hlt |> Nat.le_one_iff_eq_zero_or_eq_one.1 with h0 | h1
    · exact (h.rule1 (Finset.card_eq_zero.1 h0)).1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
      exact absurd ((h.rule2 q hq).1.symm.trans hT) colM_ne_colT
  · exact absurd ((h.rule3 h2).2.symm.trans hT) colM_ne_colT

/-- **L2 (the activated robot becomes `M` while `|P_T| ≥ 2`).** -/
theorem colM_of_two_le (h : StepSpec r pos pos' col col') (h2 : 2 ≤ (tPos pos col).card) :
    col' r = colM := by
  have hcard : (tPos pos col).card ≤ (tPos pos col \ {pos r}).card + 1 := by
    have := Finset.card_le_card_sdiff_add_card (s := tPos pos col) (t := {pos r})
    simpa using this
  by_cases h1 : (tPos pos col \ {pos r}).card = 1
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
    exact (h.rule2 q hq).1
  · exact (h.rule3 (by omega)).2

/-- **L1–L2 (no new `T` robot while `|P_T| ≥ 2`)**: the `T` robots after the step are `T`
robots before it, other than the activated one. -/
theorem tIdx_succ_subset (h : StepSpec r pos pos' col col') (h2 : 2 ≤ (tPos pos col).card) :
    tIdx col' ⊆ (tIdx col).erase r := by
  intro j hj
  rw [mem_tIdx] at hj
  have hjr : j ≠ r := by
    rintro rfl
    rw [colM_of_two_le h h2] at hj
    exact colM_ne_colT hj
  rw [Finset.mem_erase, mem_tIdx, ← (h.others j hjr).2]
  exact ⟨hjr, hj⟩

/-- **L4 (`P_T = {q}` is kept).** -/
theorem tPos_singleton_succ (h : StepSpec r pos pos' col col') {q : P}
    (hq : tPos pos col = {q}) : tPos pos' col' = {q} := by
  by_cases hx : pos r = q
  · -- the activated robot is at `q`: it sees no `T`, becomes `T` and stays.
    have hD : tPos pos col \ {pos r} = ∅ := by rw [hq, hx, Finset.sdiff_self]
    obtain ⟨hp, hc⟩ := h.rule1 hD
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨mem_tPos.2 ⟨r, hc, hp.trans hx⟩, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_tPos.1 hy
    by_cases hjr : j = r
    · subst hjr; rw [hp, hx]
    · obtain ⟨hpj, hcj⟩ := h.others j hjr
      have : pos j ∈ tPos pos col := mem_tPos.2 ⟨j, hcj ▸ hj, rfl⟩
      rw [hq, Finset.mem_singleton] at this
      rw [hpj, this]
  · -- the activated robot is elsewhere: it sees `{q}`, becomes `M` (it was not `T`).
    have hD : tPos pos col \ {pos r} = {q} := by
      rw [hq, Finset.sdiff_singleton_eq_erase]
      exact Finset.erase_eq_of_notMem (by rw [Finset.mem_singleton]; exact hx)
    have hc := (h.rule2 q hD).1
    rw [Finset.eq_singleton_iff_unique_mem]
    have hqT : q ∈ tPos pos col := by rw [hq]; exact Finset.mem_singleton_self q
    obtain ⟨j, hj, hjq⟩ := mem_tPos.1 hqT
    have hjr : j ≠ r := by rintro rfl; exact hx hjq
    obtain ⟨hpj, hcj⟩ := h.others j hjr
    refine ⟨mem_tPos.2 ⟨j, hcj.trans hj, hpj.trans hjq⟩, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_tPos.1 hy
    have hir : i ≠ r := by
      rintro rfl; rw [hc] at hi; exact colM_ne_colT hi
    obtain ⟨hpi, hci⟩ := h.others i hir
    have : pos i ∈ tPos pos col := mem_tPos.2 ⟨i, hci ▸ hi, rfl⟩
    rw [hq, Finset.mem_singleton] at this
    rw [hpi, this]

/-- **L4 (`P_T = ∅` becomes the activated robot's position).** -/
theorem tPos_empty_succ (h : StepSpec r pos pos' col col') (he : tPos pos col = ∅) :
    tPos pos' col' = {pos r} := by
  have hD : tPos pos col \ {pos r} = ∅ := by rw [he, Finset.empty_sdiff]
  obtain ⟨hp, hc⟩ := h.rule1 hD
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨mem_tPos.2 ⟨r, hc, hp⟩, fun y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_tPos.1 hy
  by_cases hjr : j = r
  · subst hjr; exact hp
  · obtain ⟨-, hcj⟩ := h.others j hjr
    have : pos j ∈ tPos pos col := mem_tPos.2 ⟨j, hcj ▸ hj, rfl⟩
    rw [he] at this
    exact absurd this (Finset.notMem_empty _)

/-- **L5, one step**: with `P_T = {q}`, a robot at `q` stays at `q`. -/
theorem stays_at_target (h : StepSpec r pos pos' col col') {q : P}
    (hq : tPos pos col = {q}) {i : Fin k} (hi : pos i = q) : pos' i = q := by
  by_cases hir : i = r
  · subst hir
    have hD : tPos pos col \ {pos i} = ∅ := by rw [hq, hi, Finset.sdiff_self]
    rw [(h.rule1 hD).1, hi]
  · rw [(h.others i hir).1, hi]

/-- **L5, one step**: with `P_T = {q}`, the activated robot not at `q` moves on the segment
to `q`, and reaches it or travels at least `1`. -/
theorem moves_to_target (h : StepSpec r pos pos' col col') {q : P}
    (hq : tPos pos col = {q}) (hx : pos r ≠ q) :
    pos' r ∈ segment ℝ (pos r) q ∧ (pos' r = q ∨ 1 ≤ dist (pos r) (pos' r)) := by
  have hD : tPos pos col \ {pos r} = {q} := by
    rw [hq, Finset.sdiff_singleton_eq_erase]
    exact Finset.erase_eq_of_notMem (by rw [Finset.mem_singleton]; exact hx)
  exact (h.rule2 q hD).2

/-- **L5, one step**: with `P_T = {q}`, no robot's distance to `q` increases. -/
theorem dist_target_succ_le (h : StepSpec r pos pos' col col') {q : P}
    (hq : tPos pos col = {q}) (i : Fin k) : dist (pos' i) q ≤ dist (pos i) q := by
  by_cases hir : i = r
  · subst hir
    by_cases hx : pos i = q
    · rw [stays_at_target h hq hx, hx]
    · have hseg := (moves_to_target h hq hx).1
      have := dist_add_dist_of_mem_segment hseg
      linarith [dist_nonneg (x := pos i) (y := pos' i)]
  · rw [(h.others i hir).1]

/-- **L5, one step**: with `P_T = {q}`, the activated robot not at `q` reaches `q` or gets
at least `1` closer. -/
theorem dist_target_progress (h : StepSpec r pos pos' col col') {q : P}
    (hq : tPos pos col = {q}) (hx : pos r ≠ q) :
    pos' r = q ∨ dist (pos' r) q + 1 ≤ dist (pos r) q := by
  obtain ⟨hseg, hfar⟩ := moves_to_target h hq hx
  rcases hfar with hfar | hfar
  · exact Or.inl hfar
  · right
    have := dist_add_dist_of_mem_segment hseg
    linarith

end OneStep

/-! ### Fair sequences of activations -/

section Runs

variable {pos : ℕ → Fin k → P} {col : ℕ → Fin k → Fin 2} {act : ℕ → Fin k}

/-- **L3 (`|P_T| ≤ 1` is reached).**  While `|P_T| ≥ 2`, the set of `T` robots only shrinks,
and every `T` robot is eventually activated and becomes `M`. -/
theorem exists_card_tPos_le_one
    (hstep : ∀ t, StepSpec (act t) (pos t) (pos (t + 1)) (col t) (col (t + 1)))
    (hfair : ∀ i t, ∃ t' ≥ t, act t' = i) :
    ∃ t, (tPos (pos t) (col t)).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have h2 : ∀ t, 2 ≤ (tPos (pos t) (col t)).card := fun t => hcon t
  -- the set of `T` robots is antitone
  have hanti : ∀ t s, tIdx (col (t + s)) ⊆ tIdx (col t) := by
    intro t s
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      exact ((tIdx_succ_subset (hstep (t + s)) (h2 _)).trans (Finset.erase_subset _ _)).trans ih
  -- it strictly shrinks at some later round
  have hdesc : ∀ t, ∃ t' > t, (tIdx (col t')).card < (tIdx (col t)).card := by
    intro t
    have hne : (tPos (pos t) (col t)).Nonempty := Finset.card_pos.1 (by linarith [h2 t])
    obtain ⟨y, hy⟩ := hne
    obtain ⟨j, hj, -⟩ := mem_tPos.1 hy
    obtain ⟨t', ht', hact⟩ := hfair j t
    refine ⟨t' + 1, by omega, ?_⟩
    have hsub : tIdx (col (t' + 1)) ⊆ (tIdx (col t)).erase j := by
      have h1 := tIdx_succ_subset (hstep t') (h2 t')
      rw [hact] at h1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht'
      exact h1.trans (Finset.erase_subset_erase _ (hanti t s))
    calc (tIdx (col (t' + 1))).card ≤ ((tIdx (col t)).erase j).card := Finset.card_le_card hsub
      _ < (tIdx (col t)).card := Finset.card_erase_lt_of_mem (mem_tIdx.2 hj)
  -- infinite descent
  have key : ∀ n, ∀ t, (tIdx (col t)).card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      obtain ⟨t', -, hlt⟩ := hdesc t
      exact ih _ (ht ▸ hlt) t' rfl
  exact key _ 0 rfl

/-- **L4 (`P_T = {q}` is reached and kept for ever).** -/
theorem exists_tPos_singleton_forever
    (hstep : ∀ t, StepSpec (act t) (pos t) (pos (t + 1)) (col t) (col (t + 1)))
    (hfair : ∀ i t, ∃ t' ≥ t, act t' = i) :
    ∃ t₀ q, ∀ t ≥ t₀, tPos (pos t) (col t) = {q} := by
  have hkeep : ∀ t₀ q, tPos (pos t₀) (col t₀) = {q} → ∀ t ≥ t₀, tPos (pos t) (col t) = {q} := by
    intro t₀ q h0 t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction s with
    | zero => exact h0
    | succ s ih => exact tPos_singleton_succ (hstep _) (ih (by omega))
  obtain ⟨t₁, h1⟩ := exists_card_tPos_le_one hstep hfair
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1
  · refine ⟨t₁ + 1, pos t₁ (act t₁), hkeep _ _ ?_⟩
    exact tPos_empty_succ (hstep t₁) (Finset.card_eq_zero.1 h0)
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
    exact ⟨t₁, q, hkeep _ _ hq⟩

/-- **L5 (every robot reaches the target and stays there).** -/
theorem reach_target
    (hstep : ∀ t, StepSpec (act t) (pos t) (pos (t + 1)) (col t) (col (t + 1)))
    (hfair : ∀ i t, ∃ t' ≥ t, act t' = i) {t₀ : ℕ} {q : P}
    (hq : ∀ t ≥ t₀, tPos (pos t) (col t) = {q}) (i : Fin k) :
    ∃ T ≥ t₀, ∀ t ≥ T, pos t i = q := by
  -- once at `q`, for ever at `q`
  have hstay : ∀ t ≥ t₀, pos t i = q → ∀ s ≥ t, pos s i = q := by
    intro t ht hpt s hs
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    clear hs
    induction u with
    | zero => exact hpt
    | succ u ih => exact stays_at_target (hstep _) (hq _ (ht.trans (Nat.le_add_right _ _))) ih
  -- the distance to `q` never increases
  have hmono : ∀ t ≥ t₀, ∀ s ≥ t, dist (pos s i) q ≤ dist (pos t i) q := by
    intro t ht s hs
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    clear hs
    induction u with
    | zero => exact le_rfl
    | succ u ih =>
      exact (dist_target_succ_le (hstep _) (hq _ (ht.trans (Nat.le_add_right _ _))) i).trans ih
  -- each activation away from `q` brings the robot to `q` or `1` closer
  have hreach : ∀ m : ℕ, ∀ t ≥ t₀, dist (pos t i) q ≤ m → ∃ t' ≥ t, pos t' i = q := by
    intro m
    induction m with
    | zero =>
      intro t _ hd
      exact ⟨t, le_rfl, dist_le_zero.1 (by exact_mod_cast hd)⟩
    | succ m ih =>
      intro t ht hd
      obtain ⟨s, hs, hact⟩ := hfair i t
      by_cases hps : pos s i = q
      · exact ⟨s, hs, hps⟩
      · have hx : pos s (act s) ≠ q := by rw [hact]; exact hps
        rcases dist_target_progress (hstep s) (hq s (by omega)) hx with h | h
        · rw [hact] at h; exact ⟨s + 1, by omega, h⟩
        · rw [hact] at h
          have hle := hmono t ht s hs
          obtain ⟨t', ht', h'⟩ := ih (s + 1) (by omega) (by push_cast at hd; linarith)
          exact ⟨t', by omega, h'⟩
  obtain ⟨t', ht', h'⟩ := hreach ⌈dist (pos t₀ i) q⌉₊ t₀ le_rfl (Nat.le_ceil _)
  exact ⟨t', ht', hstay t' ht' h'⟩

/-- **Algorithm 7 gathers** along every fair sequence of single activations. -/
theorem gathers_of_spec
    (hstep : ∀ t, StepSpec (act t) (pos t) (pos (t + 1)) (col t) (col (t + 1)))
    (hfair : ∀ i t, ∃ t' ≥ t, act t' = i) :
    ∃ T p, ∀ t ≥ T, ∀ i, pos t i = p := by
  obtain ⟨t₀, q, hq⟩ := exists_tPos_singleton_forever hstep hfair
  choose f _ hf using reach_target hstep hfair hq
  exact ⟨Finset.univ.sup f, q, fun t ht i => hf i t ((Finset.le_sup (Finset.mem_univ i)).trans ht)⟩

end Runs

end Dynamics

/-! ## The program -/

/-- The view of the uniform program (its team index `0` is phantom: `reindexPlaneView`). -/
abbrev View := planeView .none .others 2 0

/-- **The source's view** (local-unaware set-view, [Terai2023Gathering] §2 and footnote 4):
the robot's own local position, and the coloured positions of the robots it sees **minus those
at zero displacement** from it.  The generated view is local-aware (`othersLights` lists the
other robots at the observer's position too); this filter discards them. -/
noncomputable def unawareView (v : View) : P × Finset (P × Fin 2) :=
  (v.own, v.othersLights.filter (fun pc => pc.1 ≠ v.own))

/-- `P_T(SS_i)`: the positions of the `T` robots in a local-unaware view. -/
noncomputable def seenT (sv : P × Finset (P × Fin 2)) : Finset P :=
  (sv.2.filter (fun pc => pc.2 = colT)).image Prod.fst

/-- **Algorithm 7** on the source's view: the new colour and the destination (local
coordinates).  (1) no `T` seen: `T`, stay; (2) `T` at exactly one position: `M`, go there (the
sum of a one-point set is that point); (3) otherwise `M`, stay. -/
noncomputable def rule (sv : P × Finset (P × Fin 2)) : Fin 2 × P :=
  if seenT sv = ∅ then (colT, sv.1)
  else if (seenT sv).card = 1 then (colM, ∑ p ∈ seenT sv, p)
  else (colM, sv.1)

/-- **The program**: one index-free rule for every team, two colours.  The state is unused
(the program is deterministic); the initial colour is irrelevant (the instance chooses it). -/
noncomputable def program : PlaneUniformProgram axes_fcom_sequential where
  c := 2
  init := fun _ => false
  initLight := colT
  compute := fun _ v => (fun _ => false, (rule (unawareView v)).1, (rule (unawareView v)).2)

/-- **The program reads only the source's view**: two views with the same local-unaware view
(in particular, two views that differ only in the robots at the observer's own position) give
the same output, for every pattern. -/
theorem program_local_unaware (F F' : Multiset P) (v v' : View)
    (h : unawareView v = unawareView v') : program.compute F v = program.compute F' v' := by
  show (fun _ => false, (rule (unawareView v)).1, (rule (unawareView v)).2) =
    ((fun _ => false, (rule (unawareView v')).1, (rule (unawareView v')).2) :
      (ℕ → Bool) × Fin 2 × P)
  rw [h]

/-- The program uses two colours. -/
theorem program_c : program.c = 2 := rfl

/-! ## The engine's step is the transition of Algorithm 7 -/

section Engine

variable {k : ℕ}

/-- The view the engine hands to the program of the activated robot `r`. -/
noncomputable def actualView (adv : PlaneAdv k) (cfg : Fin k → P × Fin 2) (r : Fin k) : View :=
  reindexPlaneView (planeSnapshot.view .others
    ((planeLightSystem k .none .unlimited (.nonRigid 1) .others 2).look adv cfg r))

/-- In the view `actualView adv cfg r`, the own position is the position `(cfg r).1` of the robot `r`
in the local coordinates of its frame `adv.frames r`. Used in `seenT_actual`. -/
theorem actualView_own (adv : PlaneAdv k) (cfg : Fin k → P × Fin 2) (r : Fin k) :
    (actualView adv cfg r).own = (adv.frames r).toLocal (cfg r).1 := rfl

/-- In the view `actualView adv cfg r`, the lights of the others are the set of pairs (position in
the frame `adv.frames r`, colour) of the robots other than `r`, under unlimited visibility.
`toFinset` drops multiplicities; robots at the position of `r` are included. Used in
`seenT_actual`. -/
theorem actualView_othersLights (adv : PlaneAdv k) (cfg : Fin k → P × Fin 2) (r : Fin k) :
    (actualView adv cfg r).othersLights =
      (visibleColoredRobots .unlimited (adv.frames r) (fun j => (cfg j).1)
        (fun j => (cfg j).2) r).toFinset := rfl

/-- For every frame `Fr`, the map `Fr.toLocal` to local coordinates is injective, because
`Fr.toGlobal` undoes it. Used in `seenT_actual` and `rule_cases`: distinct positions stay distinct
in the local view. -/
theorem toLocal_injective (Fr : Frame) : Function.Injective Fr.toLocal :=
  Function.LeftInverse.injective (Frame.toGlobal_toLocal Fr)

/-- **The `T` positions the activated robot sees** are `P_T \ {its position}`, in its local
coordinates: the filter removes exactly the robots at its own position. -/
theorem seenT_actual (adv : PlaneAdv k) (cfg : Fin k → P × Fin 2) (r : Fin k) :
    seenT (unawareView (actualView adv cfg r)) =
      (tPos (fun j => (cfg j).1) (fun j => (cfg j).2) \ {(cfg r).1}).image
        (adv.frames r).toLocal := by
  have hinj := toLocal_injective (adv.frames r)
  ext y
  simp only [seenT, unawareView, actualView_own, actualView_othersLights, Finset.mem_image,
    Finset.mem_filter, Multiset.mem_toFinset, visibleColoredRobots, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_univ, true_and, Visibility.Sees, SeesUnlimited,
    and_true, Finset.mem_sdiff, Finset.mem_singleton, mem_tPos, Prod.exists]
  constructor
  · rintro ⟨_, c, ⟨⟨⟨j, hj, hjeq⟩, hne⟩, hcT⟩, rfl⟩
    simp only [Prod.mk.injEq] at hjeq
    obtain ⟨rfl, rfl⟩ := hjeq
    exact ⟨(cfg j).1, ⟨⟨j, hcT, rfl⟩, fun h => hne (by rw [h])⟩, rfl⟩
  · rintro ⟨z, ⟨⟨j, hcT, rfl⟩, hne⟩, rfl⟩
    have hjr : j ≠ r := by rintro rfl; exact hne rfl
    exact ⟨_, (cfg j).2, ⟨⟨⟨j, hjr, rfl⟩, fun h => hne (hinj h)⟩, hcT⟩, rfl⟩

/-- A move to one's own position stays there. -/
theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- Staying put, in local coordinates, is staying put. -/
theorem stopPoint_back (Fr : Frame) (p : P) (τ : ℝ) :
    stopPoint p (Fr.toGlobal (Fr.toLocal p)) τ 1 = p := by
  rw [Frame.toGlobal_toLocal, stopPoint_self]

/-- **Algorithm 7 in global coordinates**, from the frame-independent description of the
`T` positions seen. -/
theorem rule_cases (sv : P × Finset (P × Fin 2)) (Fr : Frame) (x : P) (D : Finset P)
    (h1 : sv.1 = Fr.toLocal x) (h2 : seenT sv = D.image Fr.toLocal) :
    (D = ∅ → rule sv = (colT, Fr.toLocal x)) ∧
    (∀ q, D = {q} → rule sv = (colM, Fr.toLocal q)) ∧
    (2 ≤ D.card → rule sv = (colM, Fr.toLocal x)) := by
  have hcard : (seenT sv).card = D.card := by
    rw [h2, Finset.card_image_of_injective _ (toLocal_injective Fr)]
  refine ⟨fun hD => ?_, fun q hD => ?_, fun hD => ?_⟩
  · have : seenT sv = ∅ := by rw [h2, hD, Finset.image_empty]
    simp only [rule, this, ite_true, h1]
  · have hs : seenT sv = {Fr.toLocal q} := by rw [h2, hD, Finset.image_singleton]
    simp only [rule, hs, Finset.singleton_ne_empty, ite_false, Finset.card_singleton,
      Finset.sum_singleton, ite_true]
  · have hne : seenT sv ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at hcard; omega
    have hne1 : (seenT sv).card ≠ 1 := by omega
    simp only [rule, hne, hne1, ite_false, h1]

variable (F : Multiset P)

/-- The system of the program on the team `k`. -/
noncomputable abbrev Sys (k : ℕ) (F : Multiset P) := PlaneAlgo.system axes_fcom_sequential ((program.run k).at F)

/-- The engine's algorithm of the program on the team `k`. -/
noncomputable abbrev Alg (k : ℕ) (F : Multiset P) :=
  PlaneAlgo.algorithm axes_fcom_sequential ((program.run k).at F)

/-- **The engine's step, for the activated robot**: it goes (non-rigidly, `δ = 1`) towards
the global point of the destination of `rule` on its local-unaware view. -/
theorem step_active (r : Fin k) (adv : PlaneAdv k)
    (c : Configuration (Sys k F) (planeState axes_fcom_sequential.memory)) :
    (Common.step (Sys k F) (Alg k F) {r} adv c r).1 =
      (stopPoint (c r).1.1 ((adv.frames r).toGlobal
          (rule (unawareView (actualView adv (fun j => (c j).1) r))).2) (adv.travel r) 1,
        (rule (unawareView (actualView adv (fun j => (c j).1) r))).1) := by
  simp only [Common.step, Set.mem_singleton_iff, ite_true]
  rfl

/-- **The engine's step is the transition of Algorithm 7** (`StepSpec`). -/
theorem native_stepSpec (r : Fin k) (adv : PlaneAdv k)
    (c c' : Configuration (Sys k F) (planeState axes_fcom_sequential.memory))
    (hc' : ∀ j, c' j = Common.step (Sys k F) (Alg k F) {r} adv c j) :
    StepSpec r (fun j => (c j).1.1) (fun j => (c' j).1.1)
      (fun j => (c j).1.2) (fun j => (c' j).1.2) := by
  have hA := step_active F r adv c
  rw [← hc' r] at hA
  have hcases := rule_cases (unawareView (actualView adv (fun j => (c j).1) r)) (adv.frames r)
    (c r).1.1 _ rfl (seenT_actual adv (fun j => (c j).1) r)
  refine ⟨fun j hj => ?_, fun hD => ?_, fun q hD => ?_, fun hD => ?_⟩
  · have hj' : j ∉ ({r} : Set (Fin k)) := by simpa using hj
    rw [hc' j, Common.step_inactive (Sys k F) (Alg k F) {r} adv c hj']
    exact ⟨rfl, rfl⟩
  · rw [hA, hcases.1 hD]
    exact ⟨stopPoint_back _ _ _, rfl⟩
  · rw [hA, hcases.2.1 q hD]
    dsimp only
    rw [Frame.toGlobal_toLocal]
    exact ⟨rfl, stopPoint_nonRigid _ _ _ _⟩
  · rw [hA, hcases.2.2 hD]
    exact ⟨stopPoint_back _ _ _, rfl⟩

/-- **Every fault-free sequential run of the program gathers**, from every configuration
(every start, every colour): the theorem reads no initial configuration. -/
theorem program_gathers (e : PlaneRun axes_fcom_sequential ((program.run k).at F))
    (hs : IsSequential e.sched) (hnf : NoFaults e) :
    ∃ T p, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = p := by
  choose act hact using hs.1
  refine gathers_of_spec (col := fun t j => (e.conf t j).1.2) (act := act) (fun t => ?_)
    (fun i t => ?_)
  · apply native_stepSpec F (act t) (e.adv t) (e.conf t) (e.conf (t + 1))
    intro j
    have := hnf t j
    rw [RelaxedExecution.FollowsStep, hact t] at this
    exact this
  · obtain ⟨t', ht', hi⟩ := hs.2 i t
    rw [hact t', Set.mem_singleton_iff] at hi
    exact ⟨t', ht', hi.symm⟩

end Engine

/-! ## The generated row -/

/-- Algorithm 7 as an algorithm of the generated model. -/
noncomputable def algorithmU : model_fcom_sequential.Algo :=
  ⟨program, MobilityMatters.Assemble.Plane.Compose.Parts.uniform_admissible parts_fcom_sequential axes_fcom_sequential
    goal_fcom_sequential rfl program⟩

/-- **Algorithm 7 solves every admitted instance** (every team of at least three robots, every
start, every initial colour), with one program. -/
theorem algorithmU_solves (w : model_fcom_sequential.World) :
    model_fcom_sequential.Solves algorithmU w := by
  intro e he
  obtain ⟨-, hs, -, hfl⟩ := he
  have hnf : NoFaults e :=
    (MobilityMatters.Assemble.Plane.Compose.Parts.none_holdsRun (X := parts_fcom_sequential) (goal := goal_fcom_sequential) e rfl).1 hfl
  exact (MobilityMatters.Assemble.Plane.Compose.Parts.holdsRun_all (X := parts_fcom_sequential) e w.1.base.2.pattern rfl rfl
    (fun _ => Iff.rfl)).mpr
    (program_gathers _ e hs hnf)

/-- A world of the model: three robots on the spread start, all of colour code `0`. -/
noncomputable def w₀ : model_fcom_sequential.World :=
  ⟨⟨⟨3, MobilityMatters.Assemble.Plane.Compose.spreadInstance 3⟩, fun _ => 0⟩, show 3 ≤ 3 from le_refl 3, trivial, trivial⟩

/-- **Row 69: [Terai2023Gathering] Theorem 9 (Algorithm 7)** in the generated model: one
uniform program with two colours gathers in every admitted instance (sequential scheduler,
non-rigid moves, external lights, no chirality, arbitrary initial positions and colours,
every team of at least three robots). -/
theorem obligation_Terai2023Gathering_fcom_sequential_0_discharged :
    Claims.gathering.obligation_Terai2023Gathering_fcom_sequential_0 model_fcom_sequential
      model_fcom_sequential_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.claimT_of_solves _ _ _ algorithmU 2 w₀
    (fun _ => le_of_eq rfl) algorithmU_solves

end MobilityMatters.Survey.Gathering.FcomSequentialTwo
