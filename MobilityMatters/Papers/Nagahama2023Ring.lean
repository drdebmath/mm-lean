module

public import MobilityMatters.Papers.Ooshita2022RingAsync

@[expose] public section

/-!
# Ring exploration of myopic luminous robots with visibility two (Nagahama, Ooshita, Inoue, 2023): the model

Shota Nagahama, Fukuhito Ooshita and Michiko Inoue, *Ring exploration of myopic luminous robots
with visibility more than one*, Information and Computation 292:105036, 2023 (SSS 2019).  The
PDF read here is the journal version (`pdftotext -layout` and `-raw`).

This file is the **model** of the paper with `φ = 2` (as the grid and torus precedents fix `φ`),
under its **ASYNC** scheduler; the algorithms and the impossibilities are in
`Papers/Nagahama2023RingPerpetual.lean`, `Papers/Nagahama2023RingStop.lean` and
`Papers/Nagahama2023RingLower.lean`.

## The model (§2.1–§2.3)

* An anonymous unoriented ring of `n` nodes (`ZMod n`); the line `ℤ` is used in the proofs of
  the impossibilities.  Robots do not know `n`.  The ring, the configurations (`Config`), the
  multisets `M_i` (`occ`), the movements `⊥, ←, →, ← ∨ →` (`Move`), the orientations (`Orient`)
  and the destination of a move (`target`) are those of `Papers/Ooshita2022Ring.lean`.
* **The view with `φ = 2`** (§2.1): "the forward and backward views of `r` are
  `V_f = (c_r, M_{i-φ}, ..., M_{i+φ})` and `V_b = (c_r, M_{i+φ}, ..., M_{i-φ})`": here
  `View2 = (M_{i-2}, M_{i-1}, M_i, M_{i+1}, M_{i+2}, c_r)` (`view2`), multiplicities visible.
* **An algorithm** maps a view to an action (new colour, movement) or to `none` (not enabled);
  `WellDefined2` says that the robot cannot tell its forward view from its backward view: a rule
  matching `v` matches `v.rev` with the mirrored movement ("if a forward or backward view of
  robot `r` matches a guard [...] `r` is enabled", §2.2).  `close2` builds such an algorithm from
  a rule table.
* **ASYNC** (§2.1): "the scheduler activates a non-empty subset of robots at every instant `t`,
  and every activated robot executes one of Look, Compute, and Move phases.  If robot `r`
  executes a Look phase and another robot `r'` executes a Compute or Move phase at instant `t`,
  `r` obtains a snapshot before `r'` changes its color or its position."  `AExec` is the ASYNC
  execution of `Papers/Ooshita2022RingAsync.lean` with the radius-two view: every robot is at a
  stage of its cycle (`0`: before the Look, `1`: after the Look, `2`: after the Compute), the
  scheduler lets each robot execute `0`–`3` consecutive phases per instant (at least one robot
  executes one), the Looks of an instant read the configuration of the instant (before the
  colour changes and moves of the instant), the colour changes at the end of the Compute, a robot
  moves on its (possibly outdated) snapshot, and every robot Looks infinitely often (fairness).
* **Definition 1** (perpetual): "every robot visits every node infinitely many times"; the
  survey's statement of the family is "every node is visited infinitely often", which is
  `ExploresPerpA` (the weaker reading; the algorithm of `Nagahama2023RingPerpetual.lean` meets
  the stronger one too, both of its robots walking around the ring).
* **Definition 2** (terminating): every node is visited and the execution ends in a terminal
  configuration; under ASYNC, as in `Papers/Ooshita2022RingAsyncStop.lean`, "terminal" asks
  that from some instant on no robot is enabled **and no robot has a pending action**
  (`ExploresTermA`).

## Machinery

| statement | Lean name |
|---|---|
| a rule matched in either orientation gives the move (well-defined algorithms) | `newPos2_of_rule` |
| a sequential phase (one robot enabled, its intermediate configuration quiet) is crossed | `phase_progress2` |
| **independent movers**: robots that each make one move, without changing colour, while every other robot is disabled, all arrive (in any interleaving) | `movers_progress` |
| a terminal configuration reached with every robot quiet is kept | `static_forever2`, `terminates_of_start2` |
| an FSYNC execution chosen by a policy is an ASYNC execution | `fsExec` |
| locality: a configuration of the line placed on a large ring has the same views | `view2_castAt`, `newPos2_castAt`, `fsRun_castAt` |
| a phase in which one robot only changes its colour is crossed | `recolour_progress` |
| renaming the colours | `mapAlgo2`, `solvesA_perp_map`, `solvesA_term_map` |
-/

namespace MobilityMatters.Papers.Nagahama2023Ring

open MobilityMatters.Papers.Ooshita2022Ring (Config occ Move Orient leftNode rightNode target
  mirrorAct mirrorAct_mirrorAct reach asyncConf asyncStage castC)
open MobilityMatters.Theorems.RingCrashTerminating (cast_eq_iff)

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The model with `φ = 2` -/

section Model

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- An oriented **view** with `φ = 2` (§2.1): `(M_{i-2}, M_{i-1}, M_i, M_{i+1}, M_{i+2})` and the
robot's own colour. -/
structure View2 (Col : Type u) where
  /-- the colours on the node at distance two on the robot's left -/
  l2 : Multiset Col
  /-- the colours on the left neighbour -/
  l1 : Multiset Col
  /-- the colours on the robot's own node -/
  own : Multiset Col
  /-- the colours on the right neighbour -/
  r1 : Multiset Col
  /-- the colours on the node at distance two on the right -/
  r2 : Multiset Col
  /-- the robot's own colour -/
  colour : Col

/-- The other orientation of a view (forward view ↔ backward view). -/
def View2.rev (v : View2 Col) : View2 Col := ⟨v.r2, v.r1, v.own, v.l1, v.l2, v.colour⟩

@[simp] lemma View2.rev_rev (v : View2 Col) : v.rev.rev = v := by cases v; rfl

/-- An **algorithm** (§2.2): the action of the rule whose guard is the given oriented view,
`none` when no guard matches. -/
abbrev Algo2 (Col : Type u) := View2 Col → Option (Col × Move)

/-- **Well-definedness**: a rule matching `v` matches `v.rev` with the mirrored movement. -/
def WellDefined2 (A : Algo2 Col) : Prop := ∀ v, A v.rev = (A v).map mirrorAct

/-- The node at distance two on the robot's left in orientation `o`. -/
def left2 (x : G) : Orient → G
  | .fwd => x - 2
  | .bwd => x + 2

/-- The node at distance two on the robot's right in orientation `o`. -/
def right2 (x : G) : Orient → G
  | .fwd => x + 2
  | .bwd => x - 2

/-- The view of robot `i` in orientation `o`. -/
def view2 (c : Config G Col k) (i : Fin k) (o : Orient) : View2 Col :=
  ⟨occ c (left2 (c i).1 o), occ c (leftNode (c i).1 o), occ c (c i).1,
    occ c (rightNode (c i).1 o), occ c (right2 (c i).1 o), (c i).2⟩

lemma view2_bwd (c : Config G Col k) (i : Fin k) : view2 c i .bwd = (view2 c i .fwd).rev := rfl

/-- The rule a robot follows, with the orientation in which its guard matched. -/
def act2 (A : Algo2 Col) (c : Config G Col k) (i : Fin k) : Option ((Col × Move) × Orient) :=
  match A (view2 c i .fwd) with
  | some a => some (a, .fwd)
  | none => (A (view2 c i .bwd)).map fun a => (a, .bwd)

/-- Node and colour of robot `i` after a full cycle; `s = ±1` is the scheduler's choice for
`← ∨ →`. -/
def newPos2 (A : Algo2 Col) (c : Config G Col k) (i : Fin k) (s : ℤ) : G × Col :=
  match act2 A c i with
  | none => c i
  | some ((col, mv), o) => (target (c i).1 o s mv, col)

/-- No robot is enabled. -/
def NoEnabled2 (A : Algo2 Col) (c : Config G Col k) : Prop := ∀ i, act2 A c i = none

/-- A robot is **disabled** when its cycle leaves it in place with its colour. -/
def Disabled2 (A : Algo2 Col) (c : Config G Col k) (i : Fin k) : Prop :=
  ∀ d, newPos2 A c i d = c i

end Model

/-! ## Rule tables -/

section Rules

variable {Col : Type u}

/-- The algorithm of a rule table: a robot follows the rule matched by its forward view, else
the rule matched by its backward view (mirrored). -/
def close2 (A₀ : Algo2 Col) : Algo2 Col := fun v =>
  match A₀ v with
  | some a => some a
  | none => (A₀ v.rev).map mirrorAct

/-- A rule table is **consistent** when a view and its reverse never get conflicting actions. -/
def Consistent2 (A₀ : Algo2 Col) : Prop :=
  ∀ v a b, A₀ v = some a → A₀ v.rev = some b → b = mirrorAct a

theorem close2_wellDefined {A₀ : Algo2 Col} (h : Consistent2 A₀) : WellDefined2 (close2 A₀) := by
  intro v
  unfold close2
  cases h1 : A₀ v with
  | none =>
    cases h2 : A₀ v.rev with
    | none => simp [h1, h2]
    | some b => simp [h1, h2]
  | some a =>
    cases h2 : A₀ v.rev with
    | none => simp [h1, h2]
    | some b => simp [h1, h2, h v a b h1 h2]

lemma close2_of_some {A₀ : Algo2 Col} {v : View2 Col} {a : Col × Move} (h : A₀ v = some a) :
    close2 A₀ v = some a := by
  unfold close2; rw [h]

lemma close2_none {A₀ : Algo2 Col} {v : View2 Col} (h : A₀ v = none) (h' : A₀ v.rev = none) :
    close2 A₀ v = none := by
  unfold close2; rw [h, h']; rfl

end Rules

/-! ## Basic facts -/

section Basic

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo2 Col}

lemma mirror_target (x : G) (s : ℤ) (mv : Move) :
    target x .fwd s mv.mirror = target x .bwd s mv := by
  cases mv <;> rfl

/-- **The move of a robot, read from either orientation**: for a well-defined algorithm, a rule
matched by the view in orientation `o` gives the robot's cycle. -/
lemma newPos2_of_rule (hA : WellDefined2 A) {c : Config G Col k} {i : Fin k} {o : Orient}
    {col : Col} {mv : Move} (h : A (view2 c i o) = some (col, mv)) (s : ℤ) :
    newPos2 A c i s = (target (c i).1 o s mv, col) := by
  cases o with
  | fwd => unfold newPos2 act2; rw [h]
  | bwd =>
    have hf : A (view2 c i .fwd) = some (col, mv.mirror) := by
      have h2 := hA (view2 c i .fwd)
      rw [← view2_bwd, h] at h2
      cases h3 : A (view2 c i .fwd) with
      | none => rw [h3] at h2; cases h2
      | some b =>
        rw [h3] at h2
        simp only [Option.map_some, Option.some.injEq] at h2
        obtain ⟨b1, b2⟩ := b
        simp only [mirrorAct, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        simp
    unfold newPos2 act2
    rw [hf]
    simp only [mirror_target]

/-- A robot matched by no rule in one orientation is matched by none in the other. -/
lemma act2_none_of (hA : WellDefined2 A) {c : Config G Col k} {i : Fin k} {o : Orient}
    (h : A (view2 c i o) = none) : act2 A c i = none := by
  have hboth : A (view2 c i .fwd) = none ∧ A (view2 c i .bwd) = none := by
    cases o with
    | fwd => exact ⟨h, by rw [view2_bwd, hA, h]; rfl⟩
    | bwd =>
      refine ⟨?_, h⟩
      have h2 := hA (view2 c i .bwd)
      rw [view2_bwd, View2.rev_rev] at h2
      rw [h2, ← view2_bwd, h]; rfl
  unfold act2; rw [hboth.1, hboth.2]; rfl

lemma newPos2_none {c : Config G Col k} {i : Fin k} (h : act2 A c i = none) (s : ℤ) :
    newPos2 A c i s = c i := by
  unfold newPos2; rw [h]

lemma disabled_of (hA : WellDefined2 A) {c : Config G Col k} {i : Fin k} {o : Orient}
    (h : A (view2 c i o) = none) : Disabled2 A c i :=
  fun s => newPos2_none (act2_none_of hA h) s

/-- A robot moves to a neighbouring node or stays. -/
lemma newPos2_mem (c : Config G Col k) (i : Fin k) (s : ℤ) :
    (newPos2 A c i s).1 = (c i).1 ∨ (newPos2 A c i s).1 = (c i).1 + 1 ∨
      (newPos2 A c i s).1 = (c i).1 - 1 := by
  unfold newPos2
  rcases act2 A c i with _ | ⟨⟨col, mv⟩, o⟩
  · exact Or.inl rfl
  · cases mv <;> cases o <;> simp only [target, leftNode, rightNode] <;> (try split_ifs) <;>
      simp

/-- A **symmetric view** (`v.rev = v`) gets `⊥` or `← ∨ →` (§2.4). -/
lemma sym_move (hA : WellDefined2 A) {v : View2 Col} (hv : v.rev = v) {col : Col} {mv : Move}
    (h : A v = some (col, mv)) : mv = .stay ∨ mv = .either := by
  have h2 := hA v
  rw [hv, h] at h2
  simp only [Option.map_some, mirrorAct, Option.some.injEq, Prod.mk.injEq, true_and] at h2
  cases mv <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h2 (by decide)

lemma occ_eq_zero' {c : Config G Col k} {x : G} (h : ∀ i, (c i).1 ≠ x) : occ c x = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [h i]

/-- **An isolated robot** (no other robot within distance two) stays, or moves where the
scheduler sends it, keeping or changing its colour. -/
lemma newPos2_isolated (hA : WellDefined2 A) {c : Config G Col k} {i : Fin k}
    (hiso : ∀ j, j ≠ i → (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1 ∧
      (c j).1 ≠ (c i).1 + 2 ∧ (c j).1 ≠ (c i).1 - 2)
    (h1 : (1 : G) ≠ 0) (h2 : (2 : G) ≠ 0) (s : ℤ) :
    (newPos2 A c i s).1 = (c i).1 ∨
      (newPos2 A c i s).1 = (if s = 1 then (c i).1 + 1 else (c i).1 - 1) := by
  have hz : ∀ y, (y = (c i).1 + 1 ∨ y = (c i).1 - 1 ∨ y = (c i).1 + 2 ∨ y = (c i).1 - 2) →
      occ c y = 0 := by
    intro y hy
    apply occ_eq_zero'
    intro j hj
    by_cases hji : j = i
    · subst hji
      rcases hy with rfl | rfl | rfl | rfl
      · exact h1 (by linear_combination -hj)
      · exact h1 (by linear_combination hj)
      · exact h2 (by linear_combination -hj)
      · exact h2 (by linear_combination hj)
    · obtain ⟨a1, a2, a3, a4⟩ := hiso j hji
      rcases hy with rfl | rfl | rfl | rfl
      · exact a1 hj
      · exact a2 hj
      · exact a3 hj
      · exact a4 hj
  have hsym : (view2 c i .fwd).rev = view2 c i .fwd := by
    simp only [view2, View2.rev, left2, right2, leftNode, rightNode]
    rw [hz ((c i).1 + 2) (by simp), hz ((c i).1 - 2) (by simp),
      hz ((c i).1 + 1) (by simp), hz ((c i).1 - 1) (by simp)]
  cases hfa : A (view2 c i .fwd) with
  | none =>
    left
    rw [newPos2_none (act2_none_of hA hfa)]
  | some a =>
    obtain ⟨col, mv⟩ := a
    rw [newPos2_of_rule hA hfa]
    rcases sym_move hA hsym hfa with rfl | rfl
    · left; rfl
    · right; rfl

end Basic

/-! ## ASYNC executions -/

section Async

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- The plan of a robot after an instant at which it executes `m` phases from stage `s`: a Look
records the node and colour of its cycle on the current snapshot. -/
def asyncPlan2 (A : Algo2 Col) (c : Config G Col k) (i : Fin k) (d : ℤ) (s m : ℕ)
    (p : G × Col) : G × Col :=
  if s = 0 ∧ 1 ≤ m then newPos2 A c i d else p

/-- An **execution** under a fair **ASYNC** scheduler, with the views of radius two (see the
module documentation and `Papers/Ooshita2022RingAsync.lean`). -/
structure AExec (A : Algo2 Col) (c₀ : Config G Col k) where
  conf : ℕ → Config G Col k
  stage : ℕ → Fin k → ℕ
  plan : ℕ → Fin k → G × Col
  phases : ℕ → Fin k → ℕ
  dir : ℕ → Fin k → ℤ
  start : conf 0 = c₀
  stage_start : ∀ i, stage 0 i = 0
  phases_le : ∀ t i, stage t i + phases t i ≤ 3
  step_plan : ∀ t i,
    plan (t + 1) i = asyncPlan2 A (conf t) i (dir t i) (stage t i) (phases t i) (plan t i)
  step_conf : ∀ t i, conf (t + 1) i = asyncConf (conf t) i (stage t i) (phases t i) (plan (t + 1) i)
  step_stage : ∀ t i, stage (t + 1) i = asyncStage (stage t i) (phases t i)
  dir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1
  nonempty : ∀ t, ∃ i, 1 ≤ phases t i
  fair : ∀ i t, ∃ t' ≥ t, stage t' i = 0 ∧ 1 ≤ phases t' i

variable {A : Algo2 Col} {c₀ : Config G Col k}

/-- **Definition 1** (the survey's reading): every node is visited infinitely often. -/
def ExploresPerpA (e : AExec A c₀) : Prop :=
  ∀ x : G, ∀ t, ∃ t' ≥ t, ∃ i, (e.conf t' i).1 = x

/-- A robot is **quiet** when it has not looked in its current cycle, or its plan is null. -/
def Quiet (e : AExec A c₀) (t : ℕ) (i : Fin k) : Prop :=
  e.stage t i = 0 ∨ e.plan t i = e.conf t i

/-- **Definition 2 under ASYNC**: every node is visited, and from some instant on no robot is
enabled and no robot has a pending action. -/
def ExploresTermA (e : AExec A c₀) : Prop :=
  (∀ x : G, ∃ t i, (e.conf t i).1 = x) ∧
    ∃ t₀, ∀ t ≥ t₀, NoEnabled2 A (e.conf t) ∧ ∀ i, Quiet e t i

/-- `A` solves `P` from `c₀` under ASYNC: every fair ASYNC execution is in `P`. -/
def SolvesA (A : Algo2 Col) (c₀ : Config G Col k) (P : AExec A c₀ → Prop) : Prop :=
  ∀ e : AExec A c₀, P e

lemma quiet_nolook (e : AExec A c₀) {t : ℕ} {i : Fin k} (hq : Quiet e t i)
    (hl : ¬ (e.stage t i = 0 ∧ 1 ≤ e.phases t i)) :
    e.conf (t + 1) i = e.conf t i ∧ Quiet e (t + 1) i := by
  have hp := e.step_plan t i
  have hc := e.step_conf t i
  have hs := e.step_stage t i
  have hp' : e.plan (t + 1) i = e.plan t i := by rw [hp, asyncPlan2, ite_eq_right hl]
  by_cases h0 : e.stage t i = 0
  · have hm0 : e.phases t i = 0 := by omega
    refine ⟨?_, Or.inl ?_⟩
    · rw [hc, asyncConf, h0, hm0]; simp
    · rw [hs, asyncStage, h0, hm0]; simp
  · have hpl : e.plan t i = e.conf t i := hq.resolve_left h0
    have hc' : e.conf (t + 1) i = e.conf t i := by
      rw [hc, asyncConf, hp', hpl]; simp
    exact ⟨hc', Or.inr (by rw [hp', hpl, hc'])⟩

lemma quiet_step (e : AExec A c₀) {t : ℕ} {i : Fin k} (hq : Quiet e t i)
    (hd : Disabled2 A (e.conf t) i) :
    e.conf (t + 1) i = e.conf t i ∧ Quiet e (t + 1) i := by
  by_cases hl : e.stage t i = 0 ∧ 1 ≤ e.phases t i
  · have hp' : e.plan (t + 1) i = e.conf t i := by
      rw [e.step_plan, asyncPlan2, ite_eq_left hl, hd]
    have hc' : e.conf (t + 1) i = e.conf t i := by
      rw [e.step_conf, asyncConf, hp']; simp
    exact ⟨hc', Or.inr (by rw [hp', hc'])⟩
  · exact quiet_nolook e hq hl

/-- The **start of a phase** at `t`: the configuration is `X` and every robot is quiet. -/
def Start (e : AExec A c₀) (t : ℕ) (X : Config G Col k) : Prop :=
  e.conf t = X ∧ ∀ j, Quiet e t j

lemma start_zero (e : AExec A c₀) : Start e 0 c₀ :=
  ⟨e.start, fun j => Or.inl (e.stage_start j)⟩

/-- A configuration in which no robot is enabled is kept for ever, once every robot is quiet. -/
theorem static_forever2 (e : AExec A c₀) {X : Config G Col k}
    (hd : ∀ j, Disabled2 A X j) {t : ℕ} (h : Start e t X) : ∀ w, Start e (t + w) X := by
  intro w
  induction w with
  | zero => simpa using h
  | succ w ih =>
    obtain ⟨hX, hq⟩ := ih
    have hj : ∀ j, e.conf (t + w + 1) j = X j ∧ Quiet e (t + w + 1) j := by
      intro j
      obtain ⟨h1, h2⟩ := quiet_step e (hq j) (by rw [hX]; exact hd j)
      exact ⟨by rw [h1, hX], h2⟩
    exact ⟨funext fun j => (hj j).1, fun j => (hj j).2⟩

/-- **A terminal configuration reached with every robot quiet**: the execution terminates. -/
theorem terminates_of_start2 (e : AExec A c₀) {X : Config G Col k}
    (hX : NoEnabled2 A X) {t : ℕ} (h : Start e t X) :
    ∃ t₀, ∀ t' ≥ t₀, NoEnabled2 A (e.conf t') ∧ ∀ i, Quiet e t' i := by
  refine ⟨t, fun t' ht' => ?_⟩
  obtain ⟨hc, hq⟩ := static_forever2 e (fun j s => newPos2_none (hX j) s) h (t' - t)
  rw [Nat.add_sub_cancel' ht'] at hc hq
  exact ⟨by rw [hc]; exact hX, hq⟩

/-- The data of a **sequential phase**: in `X` only robot `r` is enabled, its cycle takes it to
`Y r`; `X'` is the intermediate configuration (robot `r` with its new colour, not moved yet), in
which no other robot is enabled either. -/
structure PhaseData2 (A : Algo2 Col) (X X' Y : Config G Col k) (r : Fin k) : Prop where
  move : ∀ d, newPos2 A X r d = Y r
  others : ∀ j, j ≠ r → Y j = X j
  mid_r : X' r = ((X r).1, (Y r).2)
  mid_o : ∀ j, j ≠ r → X' j = X j
  dis : ∀ j, j ≠ r → Disabled2 A X j
  dis' : ∀ j, j ≠ r → Disabled2 A X' j

/-- **A sequential phase is crossed** by every fair ASYNC execution. -/
theorem phase_progress2 (e : AExec A c₀) {X X' Y : Config G Col k} {r : Fin k}
    (hP : PhaseData2 A X X' Y r) {t : ℕ} (h : Start e t X) : ∃ t' > t, Start e t' Y := by
  have hoth : ∀ u, (e.conf u = X ∨ e.conf u = X') → (∀ j, j ≠ r → Quiet e u j) →
      ∀ j, j ≠ r → e.conf (u + 1) j = X j ∧ Quiet e (u + 1) j := by
    intro u hu hq j hj
    rcases hu with hu | hu
    · obtain ⟨h1, h2⟩ := quiet_step e (hq j hj) (by rw [hu]; exact hP.dis j hj)
      exact ⟨by rw [h1, hu], h2⟩
    · obtain ⟨h1, h2⟩ := quiet_step e (hq j hj) (by rw [hu]; exact hP.dis' j hj)
      exact ⟨by rw [h1, hu, hP.mid_o j hj], h2⟩
  have ext : ∀ u (Z : Config G Col k), e.conf (u + 1) r = Z r →
      (∀ j, j ≠ r → e.conf (u + 1) j = Z j) → e.conf (u + 1) = Z := by
    intro u Z hr ho
    funext j
    by_cases hj : j = r
    · subst hj; exact hr
    · exact ho j hj
  let PA : ℕ → Prop := fun u => Start e u X
  let PR : ℕ → Prop := fun u => (∀ j, j ≠ r → Quiet e u j) ∧ e.plan u r = Y r ∧
    ((e.stage u r = 1 ∧ e.conf u = X) ∨ (e.stage u r = 2 ∧ e.conf u = X'))
  let Q : ℕ → Prop := fun u => Start e u Y
  let L : ℕ → Prop := fun u => e.stage u r = 0 ∧ 1 ≤ e.phases u r
  refine reach (PA := PA) (PR := PR) (Q := Q) (L := L) ?_ ?_ ?_ ?_ ?_ h
  · rintro u ⟨hX, hq⟩ hl
    have ho := hoth u (Or.inl hX) (fun j _ => hq j)
    obtain ⟨hr1, hr2⟩ := quiet_nolook e (hq r) hl
    refine ⟨ext u X (by rw [hr1, hX]) (fun j hj => (ho j hj).1), fun j => ?_⟩
    by_cases hj : j = r
    · subst hj; exact hr2
    · exact (ho j hj).2
  · rintro u ⟨hX, hq⟩ ⟨hs0, hm⟩
    have ho := hoth u (Or.inl hX) (fun j _ => hq j)
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan2, ite_eq_left ⟨hs0, hm⟩, hX, hP.move]
    have hc := e.step_conf u r
    have hs := e.step_stage u r
    have hle := e.phases_le u r
    rw [asyncConf, hp', hs0, hX] at hc
    rw [asyncStage, hs0] at hs
    rcases (by omega : e.phases u r = 1 ∨ e.phases u r = 2 ∨ e.phases u r = 3) with
      hm1 | hm2 | hm3
    · left
      refine ⟨fun j hj => (ho j hj).2, hp', Or.inl ⟨by rw [hs, hm1]; rfl, ?_⟩⟩
      exact ext u X (by rw [hc, hm1]; simp) (fun j hj => (ho j hj).1)
    · left
      refine ⟨fun j hj => (ho j hj).2, hp', Or.inr ⟨by rw [hs, hm2]; rfl, ?_⟩⟩
      exact ext u X' (by rw [hc, hm2, hP.mid_r]; simp)
        (fun j hj => by rw [(ho j hj).1, hP.mid_o j hj])
    · right
      refine ⟨ext u Y (by rw [hc, hm3]; simp) (fun j hj => by rw [(ho j hj).1, hP.others j hj]),
        fun j => ?_⟩
      by_cases hj : j = r
      · subst hj; left; rw [hs, hm3]; rfl
      · exact (ho j hj).2
  · rintro u ⟨hq, hpl, hst⟩
    have hle := e.phases_le u r
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan2, ite_eq_right (by omega), hpl]
    have hc := e.step_conf u r
    have hs := e.step_stage u r
    rw [asyncConf, hp'] at hc
    rw [asyncStage] at hs
    rcases hst with ⟨hs1, hX⟩ | ⟨hs2, hX'⟩
    · have ho := hoth u (Or.inl hX) hq
      rw [hs1, hX] at hc
      rw [hs1] at hs
      rcases (by omega : e.phases u r = 0 ∨ e.phases u r = 1 ∨ e.phases u r = 2) with
        hm0 | hm1 | hm2
      · left
        refine ⟨fun j hj => (ho j hj).2, hp', Or.inl ⟨by rw [hs, hm0]; rfl, ?_⟩⟩
        exact ext u X (by rw [hc, hm0]; simp) (fun j hj => (ho j hj).1)
      · left
        refine ⟨fun j hj => (ho j hj).2, hp', Or.inr ⟨by rw [hs, hm1]; rfl, ?_⟩⟩
        exact ext u X' (by rw [hc, hm1, hP.mid_r]; simp)
          (fun j hj => by rw [(ho j hj).1, hP.mid_o j hj])
      · right
        refine ⟨ext u Y (by rw [hc, hm2]; simp)
          (fun j hj => by rw [(ho j hj).1, hP.others j hj]), fun j => ?_⟩
        by_cases hj : j = r
        · subst hj; left; rw [hs, hm2]; rfl
        · exact (ho j hj).2
    · have ho := hoth u (Or.inr hX') hq
      rw [hs2, hX', hP.mid_r] at hc
      rw [hs2] at hs
      rcases (by omega : e.phases u r = 0 ∨ e.phases u r = 1) with hm0 | hm1
      · left
        refine ⟨fun j hj => (ho j hj).2, hp', Or.inr ⟨by rw [hs, hm0]; rfl, ?_⟩⟩
        refine ext u X' (by rw [hc, hm0, hP.mid_r]; simp)
          (fun j hj => by rw [(ho j hj).1, hP.mid_o j hj])
      · right
        refine ⟨ext u Y (by rw [hc, hm1]; simp)
          (fun j hj => by rw [(ho j hj).1, hP.others j hj]), fun j => ?_⟩
        by_cases hj : j = r
        · subst hj; left; rw [hs, hm1]; rfl
        · exact (ho j hj).2
  · rintro u ⟨-, -, hst⟩ ⟨hs0, -⟩
    rcases hst with ⟨hs, -⟩ | ⟨hs, -⟩ <;> omega
  · intro u
    exact e.fair r u

/-- **A phase in which one robot only changes its colour** (rule `⊥` with a new colour): it is
crossed as soon as the robot has ended its Compute phase; its remaining Move is null.  The other
robots need only be disabled in `X`. -/
theorem recolour_progress (e : AExec A c₀) {X Y : Config G Col k} {r : Fin k}
    (hmove : ∀ d, newPos2 A X r d = Y r) (hpos : (Y r).1 = (X r).1)
    (hothers : ∀ j, j ≠ r → Y j = X j) (hdis : ∀ j, j ≠ r → Disabled2 A X j)
    {t : ℕ} (h : Start e t X) : ∃ t' > t, Start e t' Y := by
  have hoth : ∀ u, e.conf u = X → (∀ j, j ≠ r → Quiet e u j) →
      ∀ j, j ≠ r → e.conf (u + 1) j = Y j ∧ Quiet e (u + 1) j := by
    intro u hu hq j hj
    obtain ⟨h1, h2⟩ := quiet_step e (hq j hj) (by rw [hu]; exact hdis j hj)
    exact ⟨by rw [h1, hu, hothers j hj], h2⟩
  have hYr : ((X r).1, (Y r).2) = Y r := by rw [← hpos]
  have ext : ∀ u (Z : Config G Col k), e.conf (u + 1) r = Z r →
      (∀ j, j ≠ r → e.conf (u + 1) j = Z j) → e.conf (u + 1) = Z := by
    intro u Z hr ho
    funext j
    by_cases hj : j = r
    · subst hj; exact hr
    · exact ho j hj
  have hYX : ∀ j, j ≠ r → X j = Y j := fun j hj => (hothers j hj).symm
  refine reach (PA := fun u => Start e u X)
    (PR := fun u => (∀ j, j ≠ r → Quiet e u j) ∧ e.conf u = X ∧ e.stage u r = 1 ∧
      e.plan u r = Y r)
    (Q := fun u => Start e u Y) (L := fun u => e.stage u r = 0 ∧ 1 ≤ e.phases u r)
    ?_ ?_ ?_ ?_ (fun u => e.fair r u) h
  · rintro u ⟨hX, hq⟩ hl
    have ho := hoth u hX (fun j _ => hq j)
    obtain ⟨hr1, hr2⟩ := quiet_nolook e (hq r) hl
    refine ⟨ext u X (by rw [hr1, hX]) (fun j hj => by rw [(ho j hj).1, hYX j hj]), fun j => ?_⟩
    by_cases hj : j = r
    · subst hj; exact hr2
    · exact (ho j hj).2
  · rintro u ⟨hX, hq⟩ ⟨hs0, hm⟩
    have ho := hoth u hX (fun j _ => hq j)
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan2, if_pos ⟨hs0, hm⟩, hX, hmove]
    have hc := e.step_conf u r
    have hs := e.step_stage u r
    have hle := e.phases_le u r
    rw [asyncConf, hp', hs0, hX] at hc
    rw [asyncStage, hs0] at hs
    rcases (by omega : e.phases u r = 1 ∨ 2 ≤ e.phases u r) with hm1 | hm2
    · left
      refine ⟨fun j hj => (ho j hj).2, ext u X (by rw [hc, hm1]; simp)
        (fun j hj => by rw [(ho j hj).1, hYX j hj]), by rw [hs, hm1]; rfl, ?_⟩
      rw [e.step_plan, asyncPlan2, if_pos ⟨hs0, hm⟩, hX, hmove]
    · right
      have hcr : e.conf (u + 1) r = Y r := by
        rw [hc]
        rw [← hYr]
        split_ifs <;> simp_all
      refine ⟨ext u Y hcr (fun j hj => (ho j hj).1), fun j => ?_⟩
      by_cases hj : j = r
      · subst hj; right; rw [hp', hcr]
      · exact (ho j hj).2
  · rintro u ⟨hq, hX, hs1, hpl⟩
    have ho := hoth u hX hq
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan2, if_neg (by omega), hpl]
    have hc := e.step_conf u r
    have hs := e.step_stage u r
    have hle := e.phases_le u r
    rw [asyncConf, hp', hs1, hX] at hc
    rw [asyncStage, hs1] at hs
    rcases (by omega : e.phases u r = 0 ∨ 1 ≤ e.phases u r) with hm0 | hm1
    · left
      refine ⟨fun j hj => (ho j hj).2, ext u X (by rw [hc, hm0]; simp)
        (fun j hj => by rw [(ho j hj).1, hYX j hj]), by rw [hs, hm0]; rfl, hp'⟩
    · right
      have hcr : e.conf (u + 1) r = Y r := by
        rw [hc, ← hYr]
        split_ifs <;> simp_all
      refine ⟨ext u Y hcr (fun j hj => (ho j hj).1), fun j => ?_⟩
      by_cases hj : j = r
      · subst hj; right; rw [hp', hcr]
      · exact (ho j hj).2
  · rintro u ⟨-, -, hs, -⟩ ⟨hs0, -⟩
    omega

/-! ### Independent movers -/

/-- The configuration in which the robots with `b j = true` are at their goal `F j`, the others
at their initial place `I j`. -/
def mix (I F : Config G Col k) (b : Fin k → Bool) : Config G Col k :=
  fun j => if b j then F j else I j

/-- A configuration of the family `mix I F` that is not the final one: some mover has not
arrived. -/
def Pending (I F : Config G Col k) (b : Fin k → Bool) : Prop := ∃ j, b j = false ∧ I j ≠ F j

/-- The data of **independent movers**: every robot `j` with `I j ≠ F j` makes one move to
`F j` without changing its colour, whatever the others have done; while some mover has not
arrived, every robot that has arrived (or does not move) is disabled. -/
structure MoversData (A : Algo2 Col) (I F : Config G Col k) : Prop where
  colour : ∀ j, (F j).2 = (I j).2
  move : ∀ b j, Pending I F b → b j = false → I j ≠ F j → ∀ d, newPos2 A (mix I F b) j d = F j
  dis : ∀ b j, Pending I F b → (b j = true ∨ I j = F j) → Disabled2 A (mix I F b) j

/-- One instant of a robot whose plan after the instant is `Fj` (same colour as its current
`Ij`) and which executes a phase or has looked: it completes its move, or keeps a pending plan. -/
lemma pending_step (e : AExec A c₀) {u : ℕ} {j : Fin k} {Ij Fj : G × Col}
    (hc : e.conf u j = Ij) (hcol : Fj.2 = Ij.2) (hplan : e.plan (u + 1) j = Fj)
    (hact : e.stage u j ≠ 0 ∨ 1 ≤ e.phases u j) :
    (e.conf (u + 1) j = Fj ∧ e.stage (u + 1) j = 0) ∨
      (e.conf (u + 1) j = Ij ∧ e.stage (u + 1) j ≠ 0 ∧ e.plan (u + 1) j = Fj) := by
  have hcf := e.step_conf u j
  have hsf := e.step_stage u j
  rw [asyncConf, hplan, hc] at hcf
  rw [asyncStage] at hsf
  by_cases h3 : e.stage u j + e.phases u j = 3
  · left
    refine ⟨?_, by rw [hsf, if_pos h3]⟩
    rw [hcf, if_pos h3, Prod.ext_iff]
    refine ⟨rfl, ?_⟩
    simp only
    split_ifs <;> simp [hcol]
  · right
    refine ⟨?_, by rw [hsf, if_neg h3]; omega, hplan⟩
    rw [hcf, if_neg h3, Prod.ext_iff]
    refine ⟨rfl, ?_⟩
    simp only
    split_ifs <;> simp [hcol]

/-- **Independent movers arrive** in every fair ASYNC execution (in any interleaving of their
phases). -/
theorem movers_progress (e : AExec A c₀) {I F : Config G Col k} (hM : MoversData A I F)
    {t : ℕ} (h : Start e t I) : ∃ t' ≥ t, Start e t' F := by
  classical
  by_contra hne
  push Not at hne
  -- a pending move of robot `j`
  let R : ℕ → Fin k → Prop := fun u j =>
    e.conf u j = I j ∧ e.stage u j ≠ 0 ∧ e.plan u j = F j
  let Inv : ℕ → Prop := fun u => ∀ j, (e.conf u j = F j ∧ Quiet e u j) ∨
    (e.conf u j = I j ∧ Quiet e u j) ∨ (I j ≠ F j ∧ R u j)
  have hcfg : ∀ u, t ≤ u → Inv u → Pending I F (fun j => decide (e.conf u j = F j)) ∧
      e.conf u = mix I F (fun j => decide (e.conf u j = F j)) := by
    intro u htu hI
    have hm : e.conf u = mix I F (fun j => decide (e.conf u j = F j)) := by
      funext j
      simp only [mix]
      by_cases hj : e.conf u j = F j
      · simp [hj]
      · simp only [hj, decide_false, Bool.false_eq_true, if_false]
        rcases hI j with h1 | h1 | h1
        · exact absurd h1.1 hj
        · exact h1.1
        · exact h1.2.1
    refine ⟨?_, hm⟩
    by_contra hp
    apply hne u htu
    have hall : ∀ j, e.conf u j = F j ∧ Quiet e u j := by
      intro j
      rcases hI j with h1 | h1 | h1
      · exact h1
      · by_cases hIF : I j = F j
        · exact ⟨h1.1.trans hIF, h1.2⟩
        · exact absurd ⟨j, by simp [h1.1, hIF], hIF⟩ hp
      · exact absurd ⟨j, by simp [h1.2.1, h1.1], h1.1⟩ hp
    exact ⟨funext fun j => (hall j).1, fun j => (hall j).2⟩
  have hstep : ∀ u, t ≤ u → Inv u → Inv (u + 1) ∧
      (∀ j, e.conf u j = F j ∧ Quiet e u j → e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j) ∧
      (∀ j, I j ≠ F j → e.conf u j = I j → e.stage u j = 0 ∧ 1 ≤ e.phases u j →
        (e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j) ∨ R (u + 1) j) ∧
      (∀ j, R u j → (e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j) ∨ R (u + 1) j) := by
    intro u htu hI
    obtain ⟨hP, hm⟩ := hcfg u htu hI
    have hdis : ∀ j, (e.conf u j = F j ∨ I j = F j) → Disabled2 A (e.conf u) j := by
      intro j hj
      rw [hm]
      apply hM.dis _ j hP
      rcases hj with hj | hj
      · left; simp [hj]
      · right; exact hj
    have hmove : ∀ j, e.conf u j = I j → I j ≠ F j → ∀ d,
        newPos2 A (e.conf u) j d = F j := by
      intro j hj hne' d
      rw [hm]
      exact hM.move _ j hP (by simp [hj, hne']) hne' d
    have hF : ∀ j, e.conf u j = F j ∧ Quiet e u j →
        e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j := by
      rintro j ⟨hc, hq⟩
      obtain ⟨h1, h2⟩ := quiet_step e hq (hdis j (Or.inl hc))
      exact ⟨h1.trans hc, h2⟩
    have hL : ∀ j, I j ≠ F j → e.conf u j = I j → e.stage u j = 0 ∧ 1 ≤ e.phases u j →
        (e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j) ∨ R (u + 1) j := by
      intro j hIF hc hl
      have hplan : e.plan (u + 1) j = F j := by
        rw [e.step_plan, asyncPlan2, if_pos hl]; exact hmove j hc hIF _
      rcases pending_step e hc (hM.colour j) hplan (Or.inr hl.2) with h' | h'
      · exact Or.inl ⟨h'.1, Or.inl h'.2⟩
      · exact Or.inr h'
    have hRR : ∀ j, R u j → (e.conf (u + 1) j = F j ∧ Quiet e (u + 1) j) ∨ R (u + 1) j := by
      rintro j ⟨hc, hs, hpl⟩
      have hplan : e.plan (u + 1) j = F j := by
        rw [e.step_plan, asyncPlan2, if_neg (by omega), hpl]
      rcases pending_step e hc (hM.colour j) hplan (Or.inl hs) with h' | h'
      · exact Or.inl ⟨h'.1, Or.inl h'.2⟩
      · exact Or.inr h'
    refine ⟨fun j => ?_, hF, hL, hRR⟩
    rcases hI j with h1 | ⟨hc, hq⟩ | ⟨hne', hR⟩
    · exact Or.inl (hF j h1)
    · by_cases hIF : I j = F j
      · obtain ⟨h1, h2⟩ := quiet_step e hq (hdis j (Or.inr hIF))
        exact Or.inr (Or.inl ⟨h1.trans hc, h2⟩)
      · by_cases hl : e.stage u j = 0 ∧ 1 ≤ e.phases u j
        · rcases hL j hIF hc hl with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨hIF, h'⟩)
        · obtain ⟨h1, h2⟩ := quiet_nolook e hq hl
          exact Or.inr (Or.inl ⟨h1.trans hc, h2⟩)
    · rcases hRR j hR with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨hne', h'⟩)
  have hInv : ∀ w, Inv (t + w) := by
    intro w
    induction w with
    | zero =>
      obtain ⟨hX, hq⟩ := h
      intro j
      right; left
      exact ⟨by rw [Nat.add_zero, hX], by simpa using hq j⟩
    | succ w ih => exact (hstep (t + w) (by omega) ih).1
  have hInv' : ∀ u, t ≤ u → Inv u := by
    intro u hu
    have := hInv (u - t)
    rwa [Nat.add_sub_cancel' hu] at this
  have harr : ∀ j, ∃ tj, ∀ w, e.conf (tj + w) j = F j ∧ Quiet e (tj + w) j := by
    intro j
    by_cases hIF : I j = F j
    · refine ⟨t, fun w => ?_⟩
      rcases hInv w j with h1 | h1 | h1
      · exact h1
      · exact ⟨h1.1.trans hIF, h1.2⟩
      · exact absurd hIF h1.1
    · obtain ⟨t', ht', hQ⟩ := reach
        (PA := fun u => t ≤ u ∧ e.conf u j = I j ∧ Quiet e u j)
        (PR := fun u => t ≤ u ∧ R u j)
        (Q := fun u => t ≤ u ∧ e.conf u j = F j ∧ Quiet e u j)
        (L := fun u => e.stage u j = 0 ∧ 1 ≤ e.phases u j)
        (fun u ⟨hu, hc, hq⟩ hl => by
          obtain ⟨h1, h2⟩ := quiet_nolook e hq hl
          exact ⟨by omega, h1.trans hc, h2⟩)
        (fun u ⟨hu, hc, _⟩ hl => by
          rcases (hstep u hu (hInv' u hu)).2.2.1 j hIF hc hl with h' | h'
          · exact Or.inr ⟨by omega, h'⟩
          · exact Or.inl ⟨by omega, h'⟩)
        (fun u ⟨hu, hR⟩ => by
          rcases (hstep u hu (hInv' u hu)).2.2.2 j hR with h' | h'
          · exact Or.inr ⟨by omega, h'⟩
          · exact Or.inl ⟨by omega, h'⟩)
        (fun u ⟨_, hR⟩ hl => hR.2.1 hl.1)
        (fun u => e.fair j u)
        (t := t) ⟨le_rfl, by rw [h.1], h.2 j⟩
      refine ⟨t', fun w => ?_⟩
      induction w with
      | zero => exact hQ.2
      | succ w ih =>
        have := (hstep (t' + w) (by omega) (hInv' _ (by omega))).2.1 j ih
        simpa [Nat.add_assoc] using this
  choose tj htj using harr
  let T := max t (Finset.univ.sup tj)
  have hle : ∀ j, tj j ≤ T := fun j =>
    le_trans (Finset.le_sup (f := tj) (Finset.mem_univ j)) (le_max_right _ _)
  have hT : ∀ j, e.conf T j = F j ∧ Quiet e T j := by
    intro j
    have := htj j (T - tj j)
    rwa [Nat.add_sub_cancel' (hle j)] at this
  exact hne T (le_max_left _ _) ⟨funext fun j => (hT j).1, fun j => (hT j).2⟩

/-- **A single mover without colour change**: the special case of `movers_progress` in which
one robot moves and the others are disabled. -/
theorem single_progress (e : AExec A c₀) {X Y : Config G Col k} {r : Fin k}
    (hmove : ∀ d, newPos2 A X r d = Y r) (hcol : (Y r).2 = (X r).2)
    (hothers : ∀ j, j ≠ r → Y j = X j) (hdis : ∀ j, j ≠ r → Disabled2 A X j)
    {t : ℕ} (h : Start e t X) : ∃ t' ≥ t, Start e t' Y := by
  classical
  by_cases hXY : X r = Y r
  · have : X = Y := funext fun j => by
      by_cases hj : j = r
      · subst hj; exact hXY
      · exact (hothers j hj).symm
    exact ⟨t, le_rfl, this ▸ h⟩
  have hmix : ∀ b : Fin k → Bool, Pending X Y b → mix X Y b = X := by
    rintro b ⟨j, hbj, hj⟩
    have hjr : j = r := by
      by_contra hjr; exact hj (hothers j hjr).symm
    subst hjr
    funext i
    simp only [mix]
    by_cases hi : i = j
    · subst hi; simp [hbj]
    · split_ifs <;> simp [hothers i hi]
  refine movers_progress e ⟨fun j => ?_, fun b j hP hbj hne d => ?_, fun b j hP hj => ?_⟩ h
  · by_cases hj : j = r
    · subst hj; exact hcol
    · rw [hothers j hj]
  · rw [hmix b hP]
    have hjr : j = r := by by_contra hjr; exact hne (hothers j hjr).symm
    subst hjr; exact hmove d
  · rw [hmix b hP]
    have hjr : j ≠ r := by
      rintro rfl
      obtain ⟨i, hbi, hi⟩ := hP
      have hir : i = j := by by_contra hir; exact hi (hothers i hir).symm
      subst hir
      rcases hj with hj | hj
      · rw [hbi] at hj; cases hj
      · exact hi hj
    exact hdis j hjr

end Async

/-! ## FSYNC executions chosen by a policy -/

section Fsync

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- The configurations of the FSYNC execution in which the scheduler resolves `← ∨ →` by the
policy `pol` (a function of the instant and of the configuration). -/
def fsRun (A : Algo2 Col) (pol : ℕ → Config G Col k → Fin k → ℤ) (c₀ : Config G Col k) :
    ℕ → Config G Col k
  | 0 => c₀
  | t + 1 => fun i => newPos2 A (fsRun A pol c₀ t) i (pol t (fsRun A pol c₀ t) i)

/-- **An FSYNC execution is an ASYNC execution**: at every instant every robot executes its
whole cycle. -/
def fsExec (A : Algo2 Col) (pol : ℕ → Config G Col k → Fin k → ℤ) (c₀ : Config G Col k)
    (hk : 0 < k) (hpol : ∀ t c i, pol t c i = 1 ∨ pol t c i = -1) : AExec A c₀ where
  conf := fsRun A pol c₀
  stage := fun _ _ => 0
  plan := fsRun A pol c₀
  phases := fun _ _ => 3
  dir := fun t => pol t (fsRun A pol c₀ t)
  start := rfl
  stage_start := fun _ => rfl
  phases_le := fun _ _ => le_rfl
  step_plan := by intro t i; simp [asyncPlan2, fsRun]
  step_conf := by intro t i; simp [asyncConf]
  step_stage := by intro t i; simp [asyncStage]
  dir_range := fun _ _ => hpol _ _ _
  nonempty := fun _ => ⟨⟨0, hk⟩, by norm_num⟩
  fair := fun _ t => ⟨t, le_rfl, rfl, by norm_num⟩

@[simp] lemma fsExec_conf (A : Algo2 Col) (pol : ℕ → Config G Col k → Fin k → ℤ)
    (c₀ : Config G Col k) (hk : 0 < k) (hpol : ∀ t c i, pol t c i = 1 ∨ pol t c i = -1) :
    (fsExec A pol c₀ hk hpol).conf = fsRun A pol c₀ := rfl

lemma not_perp_of_unvisited {A : Algo2 Col} {c₀ : Config G Col k} {e : AExec A c₀} {x : G}
    (h : ∀ t i, (e.conf t i).1 ≠ x) : ¬ ExploresPerpA e := by
  intro hp
  obtain ⟨t, -, i, hi⟩ := hp x 0
  exact h t i hi

lemma not_term_of_unvisited {A : Algo2 Col} {c₀ : Config G Col k} {e : AExec A c₀} {x : G}
    (h : ∀ t i, (e.conf t i).1 ≠ x) : ¬ ExploresTermA e := by
  intro hp
  obtain ⟨t, i, hi⟩ := hp.1 x
  exact h t i hi

end Fsync

/-! ## Locality: configurations of the line placed on a ring -/

section Cast

variable {Col : Type u} {k : ℕ} {A : Algo2 Col} {n : ℕ}

/-- The robots of a configuration of the line are within distance `W` of one another. -/
def Spread (W : ℕ) (c : Config ℤ Col k) : Prop := ∀ i j, ((c i).1 - (c j).1).natAbs ≤ W

/-- A configuration of the line placed on the ring of `n` nodes, with its node `0` on `y`. -/
def castAt (n : ℕ) (y : ZMod n) (c : Config ℤ Col k) : Config (ZMod n) Col k :=
  fun i => (((c i).1 : ZMod n) + y, (c i).2)

lemma occ_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) {c : Config ℤ Col k} (hc : Spread W c)
    {i : Fin k} {z : ℤ} (hz : (z - (c i).1).natAbs ≤ 2) :
    occ (castAt n y c) ((z : ZMod n) + y) = occ c z := by
  unfold occ
  apply Finset.sum_congr rfl
  intro j _
  have hj : ((c j).1 - z).natAbs < n := by have := hc j i; omega
  have : ((c j).1 : ZMod n) + y = (z : ZMod n) + y ↔ (c j).1 = z := by
    rw [add_left_inj]; exact cast_eq_iff hj
  simp only [castAt, this]

lemma view2_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) {c : Config ℤ Col k}
    (hc : Spread W c) (i : Fin k) (o : Orient) : view2 (castAt n y c) i o = view2 c i o := by
  have hx : (castAt n y c i).1 = ((c i).1 : ZMod n) + y := rfl
  have e1 : left2 (((c i).1 : ZMod n) + y) o = ((left2 (c i).1 o : ℤ) : ZMod n) + y := by
    cases o <;> simp [left2] <;> ring
  have e2 : leftNode (((c i).1 : ZMod n) + y) o = ((leftNode (c i).1 o : ℤ) : ZMod n) + y := by
    cases o <;> simp [leftNode] <;> ring
  have e3 : rightNode (((c i).1 : ZMod n) + y) o = ((rightNode (c i).1 o : ℤ) : ZMod n) + y := by
    cases o <;> simp [rightNode] <;> ring
  have e4 : right2 (((c i).1 : ZMod n) + y) o = ((right2 (c i).1 o : ℤ) : ZMod n) + y := by
    cases o <;> simp [right2] <;> ring
  simp only [view2, hx, e1, e2, e3, e4]
  rw [occ_castAt hn y hc (i := i) (by cases o <;> simp [left2]),
    occ_castAt hn y hc (i := i) (by cases o <;> simp [leftNode]),
    occ_castAt hn y hc (i := i) (by simp),
    occ_castAt hn y hc (i := i) (by cases o <;> simp [rightNode]),
    occ_castAt hn y hc (i := i) (by cases o <;> simp [right2])]
  rfl

lemma act2_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) {c : Config ℤ Col k}
    (hc : Spread W c) (i : Fin k) : act2 A (castAt n y c) i = act2 A c i := by
  unfold act2; rw [view2_castAt hn y hc, view2_castAt hn y hc]

lemma target_castAt (x : ℤ) (y : ZMod n) (o : Orient) (s : ℤ) (mv : Move) :
    target ((x : ZMod n) + y) o s mv = ((target x o s mv : ℤ) : ZMod n) + y := by
  cases mv
  · rfl
  · cases o <;> simp [target, leftNode] <;> ring
  · cases o <;> simp [target, rightNode] <;> ring
  · simp only [target]; split_ifs <;> push_cast <;> ring

lemma newPos2_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) {c : Config ℤ Col k}
    (hc : Spread W c) (i : Fin k) (s : ℤ) :
    newPos2 A (castAt n y c) i s = castAt n y (fun j => newPos2 A c j s) i := by
  rw [show castAt n y (fun j => newPos2 A c j s) i =
    (((newPos2 A c i s).1 : ZMod n) + y, (newPos2 A c i s).2) from rfl]
  unfold newPos2
  rw [act2_castAt hn y hc]
  rcases act2 A c i with _ | ⟨⟨col, mv⟩, o⟩
  · rfl
  · simp only [castAt, target_castAt]

lemma noEnabled2_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) {c : Config ℤ Col k}
    (hc : Spread W c) : NoEnabled2 A (castAt n y c) ↔ NoEnabled2 A c := by
  unfold NoEnabled2; simp only [act2_castAt hn y hc]

/-- **Locality** ("as long as two robots remain connected, they do not recognize the difference
between `R₁` and `R₂`", proof of Theorem 3): an FSYNC run of the line whose robots stay within
`W` of one another, placed on a ring of more than `W + 2` nodes, is an FSYNC run of the ring. -/
lemma fsRun_castAt {W : ℕ} (hn : W + 2 < n) (y : ZMod n) (pol : ℕ → Config ℤ Col k → Fin k → ℤ)
    (P : Config ℤ Col k) (hs : ∀ t, Spread W (fsRun A pol P t)) (t : ℕ) :
    fsRun A (fun t _ => pol t (fsRun A pol P t)) (castAt n y P) t =
      castAt n y (fsRun A pol P t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    show newPos2 A _ i _ = _
    rw [ih, newPos2_castAt hn y (hs t)]
    rfl

/-- A run of the line confined to `[-W', W']`, placed on a ring of more than `2 W' + 1` nodes,
leaves a node unvisited. -/
lemma castAt_unvisited {W' : ℕ} (hn : 2 * W' + 1 < n) (y : ZMod n) (L : ℕ → Config ℤ Col k)
    (h : ∀ t i, ((L t i).1).natAbs ≤ W') :
    ∃ x : ZMod n, ∀ t i, (castAt n y (L t) i).1 ≠ x := by
  obtain ⟨x, hx⟩ := MobilityMatters.Theorems.RingCrashTerminating.exists_unvisited (k := k)
    hn (fun t i => (L t i).1) h
  refine ⟨x + y, fun t i hti => hx t i ?_⟩
  simp only [castAt] at hti
  exact add_right_cancel hti

end Cast

/-! ## Renaming the colours -/

section Transport

variable {Col Col' : Type} {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}

/-- The view with its colours renamed. -/
def mapView2 (f : Col → Col') (v : View2 Col) : View2 Col' :=
  ⟨v.l2.map f, v.l1.map f, v.own.map f, v.r1.map f, v.r2.map f, f v.colour⟩

/-- The algorithm with its colours renamed along an equivalence. -/
def mapAlgo2 (e : Col ≃ Col') (A : Algo2 Col) : Algo2 Col' := fun v =>
  (A (mapView2 e.symm v)).map (fun a => (e a.1, a.2))

/-- The configuration with its colours renamed. -/
def mapConf2 (f : Col → Col') (c : Config G Col k) : Config G Col' k :=
  fun i => ((c i).1, f (c i).2)

lemma occ_map2 (f : Col → Col') (c : Config G Col k) (x : G) :
    occ (mapConf2 f c) x = (occ c x).map f := by
  unfold occ mapConf2
  have h := map_sum (Multiset.mapAddMonoidHom f)
    (fun i => if (c i).1 = x then ({(c i).2} : Multiset Col) else 0) Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (c i).1 = x <;> simp [h]

lemma view2_map (f : Col → Col') (c : Config G Col k) (i : Fin k) (o : Orient) :
    view2 (mapConf2 f c) i o = mapView2 f (view2 c i o) := by
  simp [view2, occ_map2, mapView2, mapConf2]

lemma mapView2_symm (e : Col ≃ Col') (v : View2 Col) : mapView2 e.symm (mapView2 e v) = v := by
  cases v
  simp [mapView2, Multiset.map_map]

lemma mapView2_rev (f : Col → Col') (v : View2 Col) : mapView2 f v.rev = (mapView2 f v).rev :=
  rfl

lemma mapAlgo2_wellDefined (e : Col ≃ Col') {A : Algo2 Col} (hA : WellDefined2 A) :
    WellDefined2 (mapAlgo2 e A) := by
  intro v
  simp only [mapAlgo2, mapView2_rev]
  rw [hA]
  cases h : A (mapView2 e.symm v) with
  | none => rfl
  | some a => simp [mirrorAct]

lemma act2_map (e : Col ≃ Col') (A : Algo2 Col) (c : Config G Col k) (i : Fin k) :
    act2 (mapAlgo2 e A) (mapConf2 e c) i =
      (act2 A c i).map (fun p => ((e p.1.1, p.1.2), p.2)) := by
  unfold act2
  rw [view2_map, view2_map]
  have h1 : mapAlgo2 e A (mapView2 e (view2 c i .fwd)) = (A (view2 c i .fwd)).map
      (fun a => (e a.1, a.2)) := by simp [mapAlgo2, mapView2_symm]
  have h2 : mapAlgo2 e A (mapView2 e (view2 c i .bwd)) = (A (view2 c i .bwd)).map
      (fun a => (e a.1, a.2)) := by simp [mapAlgo2, mapView2_symm]
  rw [h1, h2]
  cases hf : A (view2 c i .fwd) with
  | some a => simp
  | none => cases hb : A (view2 c i .bwd) <;> simp

lemma newPos2_map (e : Col ≃ Col') (A : Algo2 Col) (c : Config G Col k) (i : Fin k) (s : ℤ) :
    newPos2 (mapAlgo2 e A) (mapConf2 e c) i s =
      ((newPos2 A c i s).1, e (newPos2 A c i s).2) := by
  unfold newPos2
  rw [act2_map]
  cases h : act2 A c i with
  | none => simp [mapConf2]
  | some p => simp; rfl

lemma mapConf2_symm (e : Col ≃ Col') (c : Config G Col k) :
    mapConf2 e.symm (mapConf2 e c) = c := by
  funext i; simp [mapConf2]

lemma mapConf2_symm' (e : Col ≃ Col') (c : Config G Col' k) :
    mapConf2 e (mapConf2 e.symm c) = c := by
  funext i; simp [mapConf2]

/-- An ASYNC execution of the renamed algorithm, with its colours renamed back, is an ASYNC
execution of the original algorithm (same positions). -/
def mapAExec (e : Col ≃ Col') {A : Algo2 Col} {c₀ : Config G Col k}
    (x : AExec (mapAlgo2 e A) (mapConf2 e c₀)) : AExec A c₀ where
  conf := fun t => mapConf2 e.symm (x.conf t)
  stage := x.stage
  plan := fun t i => ((x.plan t i).1, e.symm (x.plan t i).2)
  phases := x.phases
  dir := x.dir
  start := by rw [x.start, mapConf2_symm]
  stage_start := x.stage_start
  phases_le := x.phases_le
  step_plan := by
    intro t i
    rw [x.step_plan]
    unfold asyncPlan2
    split_ifs
    · have h := newPos2_map e A (mapConf2 e.symm (x.conf t)) i (x.dir t i)
      rw [mapConf2_symm'] at h
      rw [h]; simp
    · rfl
  step_conf := by
    intro t i
    show mapConf2 e.symm (x.conf (t + 1)) i = _
    simp only [mapConf2]
    rw [x.step_conf]
    unfold asyncConf
    split_ifs <;> rfl
  step_stage := x.step_stage
  dir_range := x.dir_range
  nonempty := x.nonempty
  fair := x.fair

lemma quiet_mapAExec (e : Col ≃ Col') {A : Algo2 Col} {c₀ : Config G Col k}
    (x : AExec (mapAlgo2 e A) (mapConf2 e c₀)) {t : ℕ} {i : Fin k}
    (h : Quiet (mapAExec e x) t i) : Quiet x t i := by
  rcases h with h0 | hp
  · exact Or.inl h0
  · right
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [mapAExec, mapConf2] at h1 h2
    exact Prod.ext h1 (e.symm.injective h2)

/-- Renaming the colours preserves "solves perpetual exploration" under ASYNC. -/
theorem solvesA_perp_map (e : Col ≃ Col') {A : Algo2 Col} {c₀ : Config G Col k}
    (h : SolvesA A c₀ ExploresPerpA) : SolvesA (mapAlgo2 e A) (mapConf2 e c₀) ExploresPerpA := by
  intro x y t
  obtain ⟨t', ht', i, hi⟩ := h (mapAExec e x) y t
  exact ⟨t', ht', i, hi⟩

/-- Renaming the colours preserves "solves terminating exploration" under ASYNC. -/
theorem solvesA_term_map (e : Col ≃ Col') {A : Algo2 Col} {c₀ : Config G Col k}
    (h : SolvesA A c₀ ExploresTermA) : SolvesA (mapAlgo2 e A) (mapConf2 e c₀) ExploresTermA := by
  intro x
  obtain ⟨hv, t₀, ht⟩ := h (mapAExec e x)
  refine ⟨fun y => ?_, t₀, fun t htt => ?_⟩
  · obtain ⟨t, i, hi⟩ := hv y
    exact ⟨t, i, hi⟩
  · obtain ⟨hne, hq⟩ := ht t htt
    refine ⟨fun i => ?_, fun i => quiet_mapAExec e x (hq i)⟩
    have hc : x.conf t = mapConf2 e (mapConf2 e.symm (x.conf t)) := (mapConf2_symm' e _).symm
    rw [hc, act2_map, show act2 A (mapConf2 e.symm (x.conf t)) i = none from hne i]
    rfl

end Transport

#print axioms movers_progress
#print axioms phase_progress2
#print axioms fsRun_castAt
#print axioms solvesA_term_map

end MobilityMatters.Papers.Nagahama2023Ring
