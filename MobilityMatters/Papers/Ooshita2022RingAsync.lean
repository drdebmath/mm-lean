module

public import MobilityMatters.Papers.Ooshita2022Ring

@[expose] public section

/-!
# Ring exploration with myopic luminous robots: the ASYNC model (Ooshita and Tixeuil, 2022)

The model of `Papers/Ooshita2022Ring.lean` has the FSYNC and SSYNC executions only.  This file
adds the **ASYNC** executions of [Ooshita2022Ring, §2.1–§2.2] and proves Theorem 13 in them for
the start `WWG`.

## The ASYNC model (§2.1)

"Each robot executes an algorithm by repeating three-phases cycles: Look, Compute, and Move
(L-C-M). [...] The robot may change its color at the end of the Compute phase. [...] In the
ASYNC model, the scheduler executes cycles of robots asynchronously. Note that in the ASYNC
model, a robot `r` can move based on an outdated view observed previously by `r`. [...] we
assume that the scheduler is fair, that is, each robot is activated infinitely often."

`AsyncExecution` formalises this with discrete instants.  Every robot has a **stage** in its
cycle: `0` (its next phase is a Look), `1` (it has looked; its next event is the end of its
Compute phase) or `2` (it has computed; its next phase is its Move).  At every instant the
scheduler (the adversary) lets each robot execute `phases t i ∈ {0, 1, 2, 3}` consecutive
phases of its cycle, never past the end of the cycle, and at least one robot executes one:

* a **Look** (stage `0`) takes the snapshot of the current configuration; the robot's action is
  a function of that snapshot only, so the snapshot is recorded as the robot's **plan**, the
  node and the colour the rule matched by the snapshot gives it (`newPos`; the scheduler's
  choice for `← ∨ →` is made here, `dir`); a robot that is not enabled gets the null plan;
* the **end of the Compute phase** sets the robot's light to the colour of its plan; from the
  next instant on the other robots see the new colour, while the robot has not moved yet;
* the **Move** takes the robot to the node of its plan, computed from a snapshot that may be
  outdated by then (other robots may have moved or changed colour since the Look).

All the events of one instant read the configuration of that instant: the simultaneous Looks
see the same snapshot, and they happen before the colour changes and moves of the instant.
This is the order "Looks first" of a continuous-time execution, so every `AsyncExecution` is an
ASYNC execution of the paper.  The paper itself merges Look and Compute ("we combine the two
phases because a Look phase does not change a configuration", Fig. 5); here they are separate
events, which gives the scheduler **more** executions (a robot that has looked may still show
its old colour), so an algorithm proved correct here is correct in the paper's ASYNC model.
**Fairness**: every robot Looks infinitely often; since a Look needs stage `0`, every robot
completes infinitely many cycles.

Moves are instantaneous (the ring is a graph; a robot is always on a node).

## Results

| statement | Lean name |
|---|---|
| every SSYNC execution is an ASYNC execution (same configurations) | `Execution.toAsync`, `solvesSSYNC_of_solvesASYNC` |
| hence every FSYNC execution is one | `solvesFSYNC_of_solvesASYNC` |
| a sequential phase (one robot enabled, the intermediate configuration with its new colour quiet) is crossed by every fair ASYNC execution | `phase_progress` |
| **Theorem 13** (p. 12), from `WWG`: Algorithm 3 explores perpetually under ASYNC, `n ≥ 4` | `theorem13_async` |
| the same on the ring of three nodes (the robots occupy all nodes, none enabled) | `theorem13_async_three` |

The proof of Theorem 13 follows the paper (Fig. 3): in `WWG`, `WW` with the tower `{W, G}`,
and `W` with the tower `{W, G}` exactly one robot is enabled; every other robot either has not
looked yet or has a null plan; when the enabled robot changes its colour before moving, the
intermediate configuration ("some robots may observe the intermediate configuration before
`r₂` moves toward `r₁`. However, since no rule matches the intermediate configuration, robots do
not move based on the configuration", p. 11) is checked to enable no other robot.
-/

namespace MobilityMatters.Papers.Ooshita2022Ring

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The ASYNC executions -/

section Async

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- The plan of a robot after an instant at which it executes `m` phases from stage `s`: a Look
(stage `0`, `m ≥ 1`) records the node and colour that the rule matched by the current
configuration gives it; otherwise the plan is kept. -/
def asyncPlan (A : Algo Col) (c : Config G Col k) (i : Fin k) (d : ℤ) (s m : ℕ)
    (p : G × Col) : G × Col :=
  if s = 0 ∧ 1 ≤ m then newPos A c i d else p

/-- The node and colour of a robot after an instant at which it executes `m` phases from stage
`s`, with plan `p'`: it takes the colour of its plan if it ends its Compute phase (passes from
stage `≤ 1` to stage `≥ 2`) and the node of its plan if it ends its Move (reaches `3`). -/
def asyncConf (c : Config G Col k) (i : Fin k) (s m : ℕ) (p' : G × Col) : G × Col :=
  (if s + m = 3 then p'.1 else (c i).1, if s ≤ 1 ∧ 2 ≤ s + m then p'.2 else (c i).2)

/-- The stage after the instant: back to `0` at the end of the cycle. -/
def asyncStage (s m : ℕ) : ℕ := if s + m = 3 then 0 else s + m

/-- An **execution** under a fair **ASYNC** scheduler (§2.1–§2.2).  See the module
documentation. -/
structure AsyncExecution (A : Algo Col) (c₀ : Config G Col k) where
  /-- the configuration at every instant -/
  conf : ℕ → Config G Col k
  /-- the stage of every robot in its cycle (`0`: before the Look, `1`: after the Look, `2`:
  after the Compute) -/
  stage : ℕ → Fin k → ℕ
  /-- the plan of every robot (node and colour computed at its last Look) -/
  plan : ℕ → Fin k → G × Col
  /-- the number of phases every robot executes at the instant (scheduler) -/
  phases : ℕ → Fin k → ℕ
  /-- the scheduler's choice for `← ∨ →` at a Look -/
  dir : ℕ → Fin k → ℤ
  start : conf 0 = c₀
  stage_start : ∀ i, stage 0 i = 0
  phases_le : ∀ t i, stage t i + phases t i ≤ 3
  step_plan : ∀ t i,
    plan (t + 1) i = asyncPlan A (conf t) i (dir t i) (stage t i) (phases t i) (plan t i)
  step_conf : ∀ t i, conf (t + 1) i = asyncConf (conf t) i (stage t i) (phases t i) (plan (t + 1) i)
  step_stage : ∀ t i, stage (t + 1) i = asyncStage (stage t i) (phases t i)
  dir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1
  nonempty : ∀ t, ∃ i, 1 ≤ phases t i
  /-- fairness: every robot Looks infinitely often (so it completes infinitely many cycles) -/
  fair : ∀ i t, ∃ t' ≥ t, stage t' i = 0 ∧ 1 ≤ phases t' i

variable {A : Algo Col} {c₀ : Config G Col k}

/-- **Definition 1** for an ASYNC execution. -/
def ExploresPerpetuallyA (e : AsyncExecution A c₀) : Prop :=
  ∀ x : G, ∀ t, ∃ t' ≥ t, ∃ i, (e.conf t' i).1 = x

/-- `A` solves `P` from `c₀` in the ASYNC model (§2.2). -/
def SolvesASYNC (A : Algo Col) (c₀ : Config G Col k) (P : AsyncExecution A c₀ → Prop) : Prop :=
  ∀ e : AsyncExecution A c₀, P e

/-! ## SSYNC ⊂ ASYNC -/

/-- **Every SSYNC execution is an ASYNC execution**: a round of SSYNC is the instant at which
the active robots execute a whole cycle (Look, Compute, Move), the others nothing. -/
def Execution.toAsync (e : Execution A c₀) : AsyncExecution A c₀ where
  conf := e.conf
  stage := fun _ _ => 0
  plan := e.conf
  phases := fun t i => if e.active t i then 3 else 0
  dir := e.dir
  start := e.start
  stage_start := fun _ => rfl
  phases_le := by
    intro t i
    by_cases h : e.active t i = true <;> simp [h]
  step_plan := by
    intro t i
    rw [e.step]
    by_cases h : e.active t i = true <;> simp [asyncPlan, stepS, h]
  step_conf := by
    intro t i
    rw [e.step]
    by_cases h : e.active t i = true <;> simp [asyncConf, stepS, h]
  step_stage := by
    intro t i
    by_cases h : e.active t i = true <;> simp [asyncStage, h]
  dir_range := e.dir_range
  nonempty := by
    intro t
    obtain ⟨i, hi⟩ := e.nonempty t
    exact ⟨i, by simp [hi]⟩
  fair := by
    intro i t
    obtain ⟨t', ht', h⟩ := e.fair i t
    exact ⟨t', ht', rfl, by simp [h]⟩

@[simp] lemma Execution.toAsync_conf (e : Execution A c₀) : e.toAsync.conf = e.conf := rfl

/-- A solution under ASYNC is a solution under SSYNC (the lower bounds transfer upwards). -/
theorem solvesSSYNC_of_solvesASYNC (h : SolvesASYNC A c₀ ExploresPerpetuallyA) :
    SolvesSSYNC A c₀ ExploresPerpetually :=
  fun e => h e.toAsync

/-- A solution under ASYNC is a solution under FSYNC. -/
theorem solvesFSYNC_of_solvesASYNC (h : SolvesASYNC A c₀ ExploresPerpetuallyA) :
    SolvesFSYNC A c₀ ExploresPerpetually :=
  fun e _ => solvesSSYNC_of_solvesASYNC h e

/-! ## Quiet robots and sequential phases -/

/-- A robot is **quiet** when it has not looked in its current cycle, or its plan is null
(its own node and colour): whatever it does next changes nothing until it looks again. -/
def Quiet (e : AsyncExecution A c₀) (t : ℕ) (i : Fin k) : Prop :=
  e.stage t i = 0 ∨ e.plan t i = e.conf t i

/-- A robot is **disabled** in `c` when its cycle from `c` leaves it in place, with its colour,
whatever the scheduler's choice. -/
def Disabled (A : Algo Col) (c : Config G Col k) (i : Fin k) : Prop :=
  ∀ d, newPos A c i d = c i

/-- A quiet robot that does not Look stays where it is, with its colour, and stays quiet. -/
lemma quiet_nolook (e : AsyncExecution A c₀) {t : ℕ} {i : Fin k} (hq : Quiet e t i)
    (hl : ¬ (e.stage t i = 0 ∧ 1 ≤ e.phases t i)) :
    e.conf (t + 1) i = e.conf t i ∧ Quiet e (t + 1) i := by
  have hp := e.step_plan t i
  have hc := e.step_conf t i
  have hs := e.step_stage t i
  have hp' : e.plan (t + 1) i = e.plan t i := by rw [hp, asyncPlan, ite_eq_right hl]
  by_cases h0 : e.stage t i = 0
  · have hm0 : e.phases t i = 0 := by omega
    refine ⟨?_, Or.inl ?_⟩
    · rw [hc, asyncConf, h0, hm0]; simp
    · rw [hs, asyncStage, h0, hm0]; simp
  · have hpl : e.plan t i = e.conf t i := hq.resolve_left h0
    have hc' : e.conf (t + 1) i = e.conf t i := by
      rw [hc, asyncConf, hp', hpl]; simp
    exact ⟨hc', Or.inr (by rw [hp', hpl, hc'])⟩

/-- A quiet robot that is disabled stays where it is, with its colour, and stays quiet. -/
lemma quiet_step (e : AsyncExecution A c₀) {t : ℕ} {i : Fin k} (hq : Quiet e t i)
    (hd : Disabled A (e.conf t) i) :
    e.conf (t + 1) i = e.conf t i ∧ Quiet e (t + 1) i := by
  by_cases hl : e.stage t i = 0 ∧ 1 ≤ e.phases t i
  · have hp' : e.plan (t + 1) i = e.conf t i := by
      rw [e.step_plan, asyncPlan, ite_eq_left hl, hd]
    have hc' : e.conf (t + 1) i = e.conf t i := by
      rw [e.step_conf, asyncConf, hp']; simp
    exact ⟨hc', Or.inr (by rw [hp', hc'])⟩
  · exact quiet_nolook e hq hl

/-- The **start of a phase** at `t`: the configuration is `X` and every robot is quiet. -/
def Start (e : AsyncExecution A c₀) (t : ℕ) (X : Config G Col k) : Prop :=
  e.conf t = X ∧ ∀ j, Quiet e t j

/-- The data of a **sequential phase**: in `X` only robot `r` is enabled, its cycle takes it to
`Y r`; `X'` is the intermediate configuration (robot `r` with its new colour, not moved yet),
in which no other robot is enabled either. -/
structure PhaseData (A : Algo Col) (X X' Y : Config G Col k) (r : Fin k) : Prop where
  move : ∀ d, newPos A X r d = Y r
  others : ∀ j, j ≠ r → Y j = X j
  mid_r : X' r = ((X r).1, (Y r).2)
  mid_o : ∀ j, j ≠ r → X' j = X j
  dis : ∀ j, j ≠ r → Disabled A X j
  dis' : ∀ j, j ≠ r → Disabled A X' j

/-- **Progress with a look-gated robot**: an abstract induction for the phases. -/
theorem reach {PA PR Q L : ℕ → Prop}
    (hA : ∀ t, PA t → ¬ L t → PA (t + 1))
    (hAL : ∀ t, PA t → L t → PR (t + 1) ∨ Q (t + 1))
    (hR : ∀ t, PR t → PR (t + 1) ∨ Q (t + 1))
    (hRL : ∀ t, PR t → ¬ L t)
    (fair : ∀ t, ∃ t' ≥ t, L t') {t : ℕ} (h : PA t) : ∃ t' > t, Q t' := by
  classical
  by_contra hQ
  push Not at hQ
  have hRfor : ∀ u, t < u → PR u → ∀ w, PR (u + w) := by
    intro u hu hpr w
    induction w with
    | zero => simpa using hpr
    | succ w ih =>
      rcases hR _ ih with h | h
      · simpa [add_assoc] using h
      · exact absurd h (hQ _ (by omega))
  have hstay : ∀ w, (∀ v < w, ¬ L (t + v)) → PA (t + w) := by
    intro w
    induction w with
    | zero => intro _; simpa using h
    | succ w ih =>
      intro hno
      exact hA _ (ih (fun v hv => hno v (by omega))) (hno w (by omega))
  obtain ⟨t1, ht1, hL1⟩ := fair t
  have hex : ∃ w, L (t + w) := ⟨t1 - t, by rwa [Nat.add_sub_cancel' ht1]⟩
  have hPA : PA (t + Nat.find hex) := hstay _ (fun v hv => Nat.find_min hex hv)
  rcases hAL _ hPA (Nat.find_spec hex) with hpr | hq
  · obtain ⟨t2, ht2, hL2⟩ := fair (t + Nat.find hex + 1)
    have := hRfor (t + Nat.find hex + 1) (by omega) hpr (t2 - (t + Nat.find hex + 1))
    rw [Nat.add_sub_cancel' ht2] at this
    exact hRL _ this hL2
  · exact hQ _ (by omega) hq

/-- **A sequential phase is crossed** by every fair ASYNC execution: from the start of the
phase `X`, the execution reaches the start of the phase `Y`. -/
theorem phase_progress (e : AsyncExecution A c₀) {X X' Y : Config G Col k} {r : Fin k}
    (hP : PhaseData A X X' Y r) {t : ℕ} (h : Start e t X) : ∃ t' > t, Start e t' Y := by
  -- the other robots, at a configuration `X` or `X'`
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
  · -- no Look of `r`: nothing moves
    rintro u ⟨hX, hq⟩ hl
    have ho := hoth u (Or.inl hX) (fun j _ => hq j)
    obtain ⟨hr1, hr2⟩ := quiet_nolook e (hq r) hl
    refine ⟨ext u X (by rw [hr1, hX]) (fun j hj => (ho j hj).1), fun j => ?_⟩
    by_cases hj : j = r
    · subst hj; exact hr2
    · exact (ho j hj).2
  · -- a Look of `r` at `X`
    rintro u ⟨hX, hq⟩ ⟨hs0, hm⟩
    have ho := hoth u (Or.inl hX) (fun j _ => hq j)
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan, ite_eq_left ⟨hs0, hm⟩, hX, hP.move]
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
  · -- `r` has its plan: it ends its Compute, then its Move
    rintro u ⟨hq, hpl, hst⟩
    have hle := e.phases_le u r
    have hp' : e.plan (u + 1) r = Y r := by
      rw [e.step_plan, asyncPlan, ite_eq_right (by omega), hpl]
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

/-- **A configuration in which no robot is enabled is kept for ever**, once every robot is
quiet. -/
theorem static_forever (e : AsyncExecution A c₀) {X : Config G Col k}
    (hd : ∀ j, Disabled A X j) {t : ℕ} (h : Start e t X) : ∀ w, Start e (t + w) X := by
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

/-- At the start, every robot is quiet. -/
lemma start_zero (e : AsyncExecution A c₀) : Start e 0 c₀ :=
  ⟨e.start, fun j => Or.inl (e.stage_start j)⟩

end Async

/-! ## Theorem 13 under ASYNC -/

section Theorem13Async

open Colour

variable {n : ℕ}

/-- Phase (b) with the colour of `v` already changed to `G` (it has not moved yet). -/
def sB' (x : ZMod n) (b : ℤ) (u v : Fin 3) : Config (ZMod n) Colour 3 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), G) else (pos x (b + 1), G)

/-- Phase (c) with the colour of `v` already changed to `W` (it has not moved yet). -/
def sC' (x : ZMod n) (b : ℤ) (u v : Fin 3) : Config (ZMod n) Colour 3 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x b, W) else (pos x (b + 1), G)

lemma fin3_cases {u v : Fin 3} (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (j : Fin 3) :
    j = u ∨ j = v ∨ j = 2 := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp

/-- **Phase (a)**: only `G` is enabled (rule `0GW`); it keeps its colour. -/
lemma phaseA (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :
    PhaseData algorithm3 (sA x b u v) (sA x b u v) (sB x b u v) 2 := by
  have hv2 : view (sA x b u v) 2 .fwd = h0GW.rev := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0GW, View.rev]
  have hvu : view (sA x b u v) u .fwd = ⟨0, {W}, {W}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hvv : view (sA x b u v) v .fwd = ⟨{W}, {W}, {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {W}, {W}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨nv, nv'⟩ := a3_none ⟨{W}, {W}, {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  have hdis : ∀ j, j ≠ 2 → Disabled algorithm3 (sA x b u v) j := by
    intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · exact newPos_stays hvu nu nu'
    · exact newPos_stays hvv nv nv'
    · exact absurd rfl hj
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, hdis, hdis⟩
  · intro d
    rw [newPos_fwd hv2 a3_0GWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sB, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sB]
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sB]
    · exact absurd rfl hj
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sB]

/-- **Phase (b)**: only the `W` of the tower is enabled (rule `0TW`); it turns `G` (the
intermediate configuration `sB'`, in which nobody else is enabled) and then moves. -/
lemma phaseB (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :
    PhaseData algorithm3 (sB x b u v) (sB' x b u v) (sC x b u v) v := by
  have hvv : view (sB x b u v) v .fwd = h0TW.rev := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0TW, View.rev]
  have hvu : view (sB x b u v) u .fwd = ⟨0, {W}, {G} + {W}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2 : view (sB x b u v) 2 .fwd = ⟨{W}, {G} + {W}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hvu' : view (sB' x b u v) u .fwd = ⟨0, {W}, {G} + {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB', leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2' : view (sB' x b u v) 2 .fwd = ⟨{W}, {G} + {G}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB', leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {W}, {G} + {W}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨n2, n2'⟩ := a3_none ⟨{W}, {G} + {W}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨mu, mu'⟩ := a3_none ⟨0, {W}, {G} + {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨m2, m2'⟩ := a3_none ⟨{W}, {G} + {G}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd hvv a3_0TWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sB, sC, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sC]
    · exact absurd rfl hj
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sC]
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sB', sC]
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sB']
    · exact absurd rfl hj
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sB']
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · exact newPos_stays hvu nu nu'
    · exact absurd rfl hj
    · exact newPos_stays hv2 n2 n2'
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · exact newPos_stays hvu' mu mu'
    · exact absurd rfl hj
    · exact newPos_stays hv2' m2 m2'

/-- **Phase (c)**: only the `G` of the tower is enabled (rule `0TG`); it turns `W` (the
intermediate configuration `sC'`, in which nobody else is enabled) and then moves away, giving
`WWG` one node further. -/
lemma phaseC (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :
    PhaseData algorithm3 (sC x b u v) (sC' x b u v) (sA x (b - 1) v u) v := by
  have hvv : view (sC x b u v) v .fwd = h0TG := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0TG]
  have hvu : view (sC x b u v) u .fwd = ⟨0, {G} + {W}, {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2 : view (sC x b u v) 2 .fwd = ⟨{G} + {W}, {G}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hvu' : view (sC' x b u v) u .fwd = ⟨0, {W} + {W}, {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC', leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2' : view (sC' x b u v) 2 .fwd = ⟨{W} + {W}, {G}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC', leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {G} + {W}, {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨n2, n2'⟩ := a3_none ⟨{G} + {W}, {G}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨mu, mu'⟩ := a3_none ⟨0, {W} + {W}, {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨m2, m2'⟩ := a3_none ⟨{W} + {W}, {G}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd hvv a3_0TG]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sC, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := omega) [sA, sC, pos_eq_true]
    · exact absurd rfl hj
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := omega) [sA, sC, pos_eq_true]
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sC, sC']
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sC, sC']
    · exact absurd rfl hj
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sC, sC']
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · exact newPos_stays hvu nu nu'
    · exact absurd rfl hj
    · exact newPos_stays hv2 n2 n2'
  · intro j hj
    rcases fin3_cases huv j with rfl | rfl | rfl
    · exact newPos_stays hvu' mu mu'
    · exact absurd rfl hj
    · exact newPos_stays hv2' m2 m2'

/-- **Theorem 13** (p. 12), in the **ASYNC** model and from `WWG`: with `φ = 1` and `k = 3`,
Algorithm 3 solves perpetual exploration from `WWG` for every `n ≥ 4` under every fair ASYNC
scheduler. -/
theorem theorem13_async (hn : 4 ≤ n) (x : ZMod n) :
    SolvesASYNC algorithm3 (sA x 0 0 1) ExploresPerpetuallyA := by
  intro e
  have laps : ∀ L : ℕ, ∃ t ≥ L, ∃ u v : Fin 3, ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      Start e t (sA x (-(L : ℤ)) u v) := by
    intro L
    induction L with
    | zero => exact ⟨0, le_rfl, 0, 1, Or.inl ⟨rfl, rfl⟩, by simpa using start_zero e⟩
    | succ L ih =>
      obtain ⟨t, ht, u, v, huv, hc⟩ := ih
      obtain ⟨t₁, ht₁, h₁⟩ := phase_progress e (phaseA hn x _ huv) hc
      obtain ⟨t₂, ht₂, h₂⟩ := phase_progress e (phaseB hn x _ huv) h₁
      obtain ⟨t₃, ht₃, h₃⟩ := phase_progress e (phaseC hn x _ huv) h₂
      refine ⟨t₃, by omega, v, u, by tauto, ?_⟩
      have : -(L : ℤ) - 1 = -((L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [← this]
      exact h₃
  intro z t
  have : NeZero n := ⟨by omega⟩
  let L := n * t + (x - z).val
  have htn : t ≤ n * t := Nat.le_mul_of_pos_left t (by omega)
  obtain ⟨t', ht', u, v, huv, hc, -⟩ := laps L
  refine ⟨t', by omega, u, ?_⟩
  rw [hc]
  simp only [sA, ite_true, pos]
  have hL : ((L : ℤ) : ZMod n) = x - z := by
    simp only [L]; push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  push_cast at hL ⊢
  rw [hL]; ring

/-- Every guard of Algorithm 3 has an empty neighbour. -/
lemma algorithm3_some_empty {v : View Colour} {a : Colour × Move} (h : algorithm3 v = some a) :
    v.left = 0 ∨ v.right = 0 := by
  unfold algorithm3 close at h
  cases h1 : alg3Rules v with
  | some b =>
    left
    unfold alg3Rules at h1
    split_ifs at h1 with c1 c2 c3 c4 <;> subst v <;> rfl
  | none =>
    rw [h1] at h
    cases h2 : alg3Rules v.rev with
    | none => rw [h2] at h; cases h
    | some b =>
      right
      unfold alg3Rules at h2
      split_ifs at h2 with c1 c2 c3 c4 <;>
        first
        | (have := congrArg View.left c1; simpa [View.rev, h0GW] using this)
        | (have := congrArg View.left c2; simpa [View.rev, h0TW] using this)
        | (have := congrArg View.left c3; simpa [View.rev, h0TG] using this)
        | (have := congrArg View.left c4; simpa [View.rev, h0WG] using this)

/-- A node with a robot has a non-empty multiset. -/
lemma occ_ne_zero {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}
    {c : Config G Col k} {i : Fin k} {y : G} (h : (c i).1 = y) : occ c y ≠ 0 := by
  intro h0
  have hmem : (c i).2 ∈ occ c y := by
    unfold occ
    rw [Multiset.mem_sum]
    exact ⟨i, Finset.mem_univ _, by simp [h]⟩
  rw [h0] at hmem
  simp at hmem

/-- On the ring of three nodes, `WWG` occupies every node. -/
lemma sA_three_covers (y : ZMod 3) : ∃ i, (sA (0 : ZMod 3) 0 0 1 i).1 = y := by
  fin_cases y
  · exact ⟨0, by simp [sA, pos]; rfl⟩
  · exact ⟨1, by simp [sA, pos]; rfl⟩
  · exact ⟨2, by simp [sA, pos]; rfl⟩

/-- On the ring of three nodes no robot of `WWG` is enabled: every neighbour is occupied. -/
lemma sA_three_disabled (j : Fin 3) : Disabled algorithm3 (sA (0 : ZMod 3) 0 0 1) j := by
  intro d
  apply newPos_none
  unfold act
  have hne : ∀ o, (algorithm3 (view (sA (0 : ZMod 3) 0 0 1) j o)) = none := by
    intro o
    cases h : algorithm3 (view (sA (0 : ZMod 3) 0 0 1) j o) with
    | none => rfl
    | some a =>
      exfalso
      rcases algorithm3_some_empty h with hl | hr
      · obtain ⟨i, hi⟩ := sA_three_covers (leftNode (sA (0 : ZMod 3) 0 0 1 j).1 o)
        exact occ_ne_zero hi hl
      · obtain ⟨i, hi⟩ := sA_three_covers (rightNode (sA (0 : ZMod 3) 0 0 1 j).1 o)
        exact occ_ne_zero hi hr
  rw [hne .fwd, hne .bwd]
  rfl

/-- **Theorem 13 on the ring of three nodes**, under ASYNC: from `WWG` the three robots occupy
the three nodes and none is ever enabled, so every node is occupied at every instant. -/
theorem theorem13_async_three :
    SolvesASYNC algorithm3 (sA (0 : ZMod 3) 0 0 1) ExploresPerpetuallyA := by
  intro e z t
  obtain ⟨hX, -⟩ := static_forever e sA_three_disabled (start_zero e) t
  rw [zero_add] at hX
  obtain ⟨i, hi⟩ := sA_three_covers z
  refine ⟨t, le_rfl, i, ?_⟩
  simpa [hX] using hi

/-- **Theorem 12 is not vacuous under ASYNC**: three robots solve perpetual exploration under
every fair ASYNC scheduler (Algorithm 3, Theorem 13). -/
theorem theorem12_nonvacuous_async {n : ℕ} (hn : 4 ≤ n) : ∃ c₀ : Config (ZMod n) Colour 3,
    ∃ A : Algo Colour, WellDefined A ∧ SolvesASYNC A c₀ ExploresPerpetuallyA :=
  ⟨sA 0 0 0 1, algorithm3, algorithm3_wellDefined, theorem13_async hn 0⟩

end Theorem13Async

#print axioms theorem13_async
#print axioms theorem13_async_three
#print axioms solvesSSYNC_of_solvesASYNC

end MobilityMatters.Papers.Ooshita2022Ring
