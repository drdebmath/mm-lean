module

public import MobilityMatters.Papers.Ooshita2022RingAsync

@[expose] public section

/-!
# Terminating ring exploration under ASYNC (Ooshita and Tixeuil, 2022)

`Papers/Ooshita2022RingAsync.lean` gives the paper's model its **ASYNC** executions
(`AsyncExecution`) and proves Theorem 13 (perpetual exploration) in them.  This file adds the
**terminating** goal under ASYNC and an ASYNC terminating algorithm with four robots and two
colours.

## Definition 2 under ASYNC

Definition 2 (p. 5): "every node is visited by at least one robot, and *all robots
eventually terminate*", a robot being terminated when no rule is enabled.  Under ASYNC this
is not enough: a robot that looked at a configuration in which it was enabled has a **pending**
colour change or move, which it will execute although nobody is enabled in the current
configuration.  So `ExploresTerminatingA` asks that from some instant `t₀` on

* no robot is enabled in the configuration (`NoEnabled`), and
* no robot has a pending action: every robot is `Quiet` -- it has not looked in its current
  cycle (stage `0`), or the plan it computed is its own node and colour (a null plan).

A robot that has looked and has a null plan is terminated: its remaining phases change
nothing.  (Requiring stage `0` at every instant would make termination impossible: the fair
scheduler keeps activating every robot.)  Under SSYNC every robot is always at stage `0`, so the
definition is Definition 2 (`exploresTerminatingA_toAsync`), and a solution under ASYNC is a
solution under SSYNC and FSYNC (`solvesSSYNC_term_of_solvesASYNC`,
`solvesFSYNC_term_of_solvesASYNC`): the lower bounds proved under SSYNC or FSYNC hold under
ASYNC.

## A sequential variant of Algorithm 4

The paper's Algorithm 4 (p. 13, Theorem 16) ends in the symmetric configuration `GWWG`, in which
two robots are enabled at once, and its ASYNC proof is the case analysis of Fig. 5.  It is
**not** formalised here.  Instead, `algorithm4Seq` is a variant in which exactly one robot is
enabled in every configuration of every execution (including the intermediate configurations
in which a robot has changed its colour but not moved yet), so that the sequential-phase
machinery of `Ooshita2022RingAsync.lean` (`phase_progress`) proves it:

* the rules of Algorithm 3 (`0GW`, `0TW`, `0TG`, `0WG`) and one more rule,
  `R1 : ∅ (G) G :: W, ←` (an end robot `G` next to a `G` turns `W` and moves away);
* the start `WWGG` (robots `0, 1, 2, 3` on nodes `0, 1, 2, 3`).

From `WWGG` only robot `3` is enabled (rule `R1`): it becomes a `W` landmark on node `4`.  The
three others form `WWG` and run Algorithm 3 (Fig. 3) towards the decreasing nodes, one node per
cycle of three sequential phases, while the landmark sees nobody.  When the trio arrives next to
the landmark from the other side (`W` landmark, then `WWG`), the `G` joins the second `W` (rule
`0GW`), the `W` of the tower turns `G` and joins the first `W` (rule `0TW`), and the resulting
configuration `W`, tower `{W, G}`, `G` is terminal: every guard needs an empty neighbour on one
side and a lone `G` (or `W`) on the other.  Every node has been visited.  On the rings of three
and four nodes, `WWGG` occupies every node and no robot is ever enabled.

| statement | Lean name |
|---|---|
| Definition 2 under ASYNC | `ExploresTerminatingA` |
| SSYNC executions: the same goal | `exploresTerminatingA_toAsync` |
| lower bounds transfer (ASYNC solution ⇒ SSYNC, FSYNC solution) | `solvesSSYNC_term_of_solvesASYNC`, `solvesFSYNC_term_of_solvesASYNC` |
| the variant of Algorithm 4 is well defined | `algorithm4Seq_wellDefined` |
| **it explores every ring `C_n`, `n ≥ 3`, and terminates, under ASYNC**, from `WWGG` | `algorithm4Seq_async`, `algorithm4Seq_async_small` |
-/

namespace MobilityMatters.Papers.Ooshita2022Ring

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Definition 2 under ASYNC -/

section AsyncStop

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}
variable {A : Algo Col} {c₀ : Config G Col k}

/-- **Definition 2 under ASYNC**: every node is visited, and from some instant on no robot is
enabled and no robot has a pending action (every robot is `Quiet`). -/
def ExploresTerminatingA (e : AsyncExecution A c₀) : Prop :=
  (∀ x : G, ∃ t i, (e.conf t i).1 = x) ∧
    ∃ t₀, ∀ t ≥ t₀, NoEnabled A (e.conf t) ∧ ∀ i, Quiet e t i

/-- On an SSYNC execution, ASYNC termination is Definition 2. -/
theorem exploresTerminatingA_toAsync (e : Execution A c₀) :
    ExploresTerminatingA e.toAsync ↔ ExploresTerminating e := by
  constructor
  · rintro ⟨hv, t₀, ht⟩
    exact ⟨hv, t₀, fun t h => (ht t h).1⟩
  · rintro ⟨hv, t₀, ht⟩
    exact ⟨hv, t₀, fun t h => ⟨ht t h, fun _ => Or.inl rfl⟩⟩

/-- A terminating solution under ASYNC is one under SSYNC. -/
theorem solvesSSYNC_term_of_solvesASYNC (h : SolvesASYNC A c₀ ExploresTerminatingA) :
    SolvesSSYNC A c₀ ExploresTerminating :=
  fun e => (exploresTerminatingA_toAsync e).mp (h e.toAsync)

/-- A terminating solution under ASYNC is one under FSYNC. -/
theorem solvesFSYNC_term_of_solvesASYNC (h : SolvesASYNC A c₀ ExploresTerminatingA) :
    SolvesFSYNC A c₀ ExploresTerminating :=
  fun e _ => solvesSSYNC_term_of_solvesASYNC h e

/-- A robot that is not enabled is disabled. -/
lemma disabled_of_act_none {c : Config G Col k} {i : Fin k} (h : act A c i = none) :
    Disabled A c i :=
  fun d => newPos_none h d

/-- **A terminal configuration reached with every robot quiet**: the execution terminates. -/
theorem terminates_of_start (e : AsyncExecution A c₀) {X : Config G Col k}
    (hX : NoEnabled A X) {t : ℕ} (h : Start e t X) :
    ∃ t₀, ∀ t' ≥ t₀, NoEnabled A (e.conf t') ∧ ∀ i, Quiet e t' i := by
  refine ⟨t, fun t' ht' => ?_⟩
  obtain ⟨hc, hq⟩ := static_forever e (fun j => disabled_of_act_none (hX j)) h (t' - t)
  rw [Nat.add_sub_cancel' ht'] at hc hq
  exact ⟨by rw [hc]; exact hX, hq⟩

end AsyncStop

/-! ## The variant of Algorithm 4 -/

section Algorithm4Seq

open Colour

variable {n : ℕ}

/-- The guard of rule `R1`: an empty node, a `G` (own colour `G`), a `G`. -/
def gR1 : View Colour := ⟨0, {G}, {G}, G⟩

/-- The rule table of the variant: rule `R1 : ∅ (G) G :: W, ←` and the rules of
Algorithm 3. -/
noncomputable def alg4SeqRules : Algo Colour := fun v =>
  open Classical in
  if v = gR1 then some (W, .left) else alg3Rules v

/-- **The variant of Algorithm 4**. -/
noncomputable def algorithm4Seq : Algo Colour := close alg4SeqRules

lemma alg4SeqRules_of_ne {v : View Colour} (h : v ≠ gR1) : alg4SeqRules v = alg3Rules v := by
  unfold alg4SeqRules
  split_ifs with h'
  · exact absurd h' h
  · rfl

lemma alg4SeqRules_consistent : Consistent alg4SeqRules := by
  intro v a b h1 h2
  by_cases hv : v = gR1
  · subst hv
    exfalso
    rw [alg4SeqRules_of_ne (by simp [gR1, View.rev]),
      alg3Rules_none (by simp [gR1, View.rev, h0GW]) (by simp [gR1, View.rev, h0TW])
        (by simp [gR1, View.rev, h0TG]) (by simp [gR1, View.rev, h0WG])] at h2
    cases h2
  · by_cases hv' : v.rev = gR1
    · exfalso
      have hv2 : v = gR1.rev := by rw [← hv', View.rev_rev]
      subst hv2
      rw [alg4SeqRules_of_ne hv,
        alg3Rules_none (by simp [gR1, View.rev, h0GW]) (by simp [gR1, View.rev, h0TW])
          (by simp [gR1, View.rev, h0TG]) (by simp [gR1, View.rev, h0WG])] at h1
      cases h1
    · rw [alg4SeqRules_of_ne hv] at h1
      rw [alg4SeqRules_of_ne hv'] at h2
      exact alg3Rules_consistent v a b h1 h2

/-- The variant is well defined. -/
theorem algorithm4Seq_wellDefined : WellDefined algorithm4Seq :=
  close_wellDefined alg4SeqRules_consistent

lemma a4_none (v : View Colour)
    (h : v ≠ h0GW ∧ v ≠ h0TW ∧ v ≠ h0TG ∧ v ≠ h0WG ∧ v ≠ gR1)
    (h' : v.rev ≠ h0GW ∧ v.rev ≠ h0TW ∧ v.rev ≠ h0TG ∧ v.rev ≠ h0WG ∧ v.rev ≠ gR1) :
    algorithm4Seq v = none ∧ algorithm4Seq v.rev = none := by
  have e1 : alg4SeqRules v = none := by
    rw [alg4SeqRules_of_ne h.2.2.2.2]
    exact alg3Rules_none h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have e2 : alg4SeqRules v.rev = none := by
    rw [alg4SeqRules_of_ne h'.2.2.2.2]
    exact alg3Rules_none h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1
  refine ⟨?_, ?_⟩
  · unfold algorithm4Seq close; rw [e1, e2]; rfl
  · unfold algorithm4Seq close; rw [e2, View.rev_rev, e1]; rfl

lemma a4_0GWrev : algorithm4Seq h0GW.rev = some (G, .left) := by
  rw [algorithm4Seq_wellDefined, show algorithm4Seq h0GW = some (G, .right) from
    close_of_some (by rw [alg4SeqRules_of_ne (by simp [gR1, h0GW])]; simp [alg3Rules])]
  rfl

lemma a4_0TWrev : algorithm4Seq h0TW.rev = some (G, .left) := by
  rw [algorithm4Seq_wellDefined, show algorithm4Seq h0TW = some (G, .right) from
    close_of_some (by
      rw [alg4SeqRules_of_ne (by simp [gR1, h0TW])]; simp [alg3Rules, h0GW, h0TW])]
  rfl

lemma a4_0TG : algorithm4Seq h0TG = some (W, .left) :=
  close_of_some (by
    rw [alg4SeqRules_of_ne (by simp [gR1, h0TG])]; simp [alg3Rules, h0GW, h0TW, h0TG])

lemma a4_R1rev : algorithm4Seq gR1.rev = some (W, .right) := by
  rw [algorithm4Seq_wellDefined, show algorithm4Seq gR1 = some (W, .left) from
    close_of_some (by simp [alg4SeqRules])]
  rfl

/-! ### The configurations -/

lemma occ_four (c : Config (ZMod n) Colour 4) (y : ZMod n) :
    occ c y = (if (c 0).1 = y then {(c 0).2} else 0) + (if (c 1).1 = y then {(c 1).2} else 0) +
      (if (c 2).1 = y then {(c 2).2} else 0) + (if (c 3).1 = y then {(c 3).2} else 0) :=
  Fin.sum_univ_four _

/-- The start `WWGG`: robots `0, 1, 2, 3` on nodes `0, 1, 2, 3`. -/
def q0 (x : ZMod n) : Config (ZMod n) Colour 4 :=
  ![(pos x 0, W), (pos x 1, W), (pos x 2, G), (pos x 3, G)]

/-- `WWGG` after robot `3` has turned `W` (it has not moved yet). -/
def q0' (x : ZMod n) : Config (ZMod n) Colour 4 :=
  ![(pos x 0, W), (pos x 1, W), (pos x 2, G), (pos x 3, W)]

/-- Phase (a) of the trio with the landmark: `W` (robot `u`) on `b`, `W` (robot `v`) on
`b + 1`, `G` (robot 2) on `b + 2`; the landmark `W` (robot 3) on `ℓ`. -/
def tA (x : ZMod n) (ℓ b : ℤ) (u v : Fin 4) : Config (ZMod n) Colour 4 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), W)
  else if i = 2 then (pos x (b + 2), G) else (pos x ℓ, W)

/-- Phase (b): `G` has joined the second `W`. -/
def tB (x : ZMod n) (ℓ b : ℤ) (u v : Fin 4) : Config (ZMod n) Colour 4 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), W)
  else if i = 2 then (pos x (b + 1), G) else (pos x ℓ, W)

/-- Phase (b) with the colour of `v` changed to `G` (not moved yet). -/
def tB' (x : ZMod n) (ℓ b : ℤ) (u v : Fin 4) : Config (ZMod n) Colour 4 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), G)
  else if i = 2 then (pos x (b + 1), G) else (pos x ℓ, W)

/-- Phase (c): robot `v`, now `G`, has joined robot `u`. -/
def tC (x : ZMod n) (ℓ b : ℤ) (u v : Fin 4) : Config (ZMod n) Colour 4 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x b, G)
  else if i = 2 then (pos x (b + 1), G) else (pos x ℓ, W)

/-- Phase (c) with the colour of `v` changed to `W` (not moved yet). -/
def tC' (x : ZMod n) (ℓ b : ℤ) (u v : Fin 4) : Config (ZMod n) Colour 4 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x b, W)
  else if i = 2 then (pos x (b + 1), G) else (pos x ℓ, W)

lemma fin4_cases {u v : Fin 4} (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (j : Fin 4) :
    j = u ∨ j = v ∨ j = 2 ∨ j = 3 := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp

/-- A view with no guard of the variant, in either orientation. -/
macro "a4none_tac" : tactic =>
  `(tactic| exact a4_none _ (by simp [h0GW, h0TW, h0TG, h0WG, gR1])
      (by simp [View.rev, h0GW, h0TW, h0TG, h0WG, gR1]))

set_option hygiene false in
/-- The views of a configuration of four robots, computed (the hypothesis `huv` of the
context is used, so the macro is not hygienic). -/
macro "a4view_tac" : tactic =>
  `(tactic| (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_four, tA, tB, tB', tC, tC', leftNode, rightNode,
      pos_sub_one, pos_add_one, pos_eq_false, pos_eq_true, h0GW, h0TW, h0TG, gR1, View.rev]))

/-! ### The start: the landmark leaves -/

/-- **The first phase**: in `WWGG` only robot `3` is enabled (rule `R1`); it turns `W` (in
the intermediate configuration nobody else is enabled) and moves away to node `4`. -/
lemma phaseStart (hn : 5 ≤ n) (x : ZMod n) :
    PhaseData algorithm4Seq (q0 x) (q0' x) (tA x 4 0 0 1) 3 := by
  have h3 : view (q0 x) 3 .fwd = gR1.rev := by
    simp (disch := omega) [view, occ_four, q0, leftNode, rightNode, pos_sub_one, pos_add_one,
      pos_eq_false, pos_eq_true, gR1, View.rev]
  have h0 : view (q0 x) 0 .fwd = ⟨0, {W}, {W}, W⟩ := by
    simp (disch := omega) [view, occ_four, q0, leftNode, rightNode, pos_sub_one, pos_add_one,
      pos_eq_false, pos_eq_true]
  have h1 : view (q0 x) 1 .fwd = ⟨{W}, {W}, {G}, W⟩ := by
    simp (disch := omega) [view, occ_four, q0, leftNode, rightNode, pos_sub_one, pos_add_one,
      pos_eq_false, pos_eq_true]
  have h2 : view (q0 x) 2 .fwd = ⟨{W}, {G}, {G}, G⟩ := by
    simp (disch := omega) [view, occ_four, q0, leftNode, rightNode, pos_sub_one, pos_add_one,
      pos_eq_false, pos_eq_true]
  have h0' : view (q0' x) 0 .fwd = ⟨0, {W}, {W}, W⟩ := by
    simp (disch := omega) [view, occ_four, q0', leftNode, rightNode,
      pos_sub_one, pos_add_one, pos_eq_false, pos_eq_true]
  have h1' : view (q0' x) 1 .fwd = ⟨{W}, {W}, {G}, W⟩ := by
    simp (disch := omega) [view, occ_four, q0', leftNode, rightNode,
      pos_sub_one, pos_add_one, pos_eq_false, pos_eq_true]
  have h2' : view (q0' x) 2 .fwd = ⟨{W}, {G}, {W}, G⟩ := by
    simp (disch := omega) [view, occ_four, q0', leftNode, rightNode,
      pos_sub_one, pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨n0, n0'⟩ : algorithm4Seq ⟨0, {W}, {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n1, n1'⟩ : algorithm4Seq ⟨{W}, {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n2, n2'⟩ : algorithm4Seq ⟨{W}, {G}, {G}, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨m2, m2'⟩ : algorithm4Seq ⟨{W}, {G}, {W}, G⟩ = none ∧ _ := by a4none_tac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd h3 a4_R1rev]
    simp (disch := omega) [q0, tA, target, rightNode, pos_add_one, pos_eq_true]
  · intro j hj
    fin_cases j <;> simp [q0, tA] at hj ⊢
  · simp [q0, q0', tA, Function.update]
  · intro j hj
    fin_cases j <;> simp [q0, q0', Function.update] at hj ⊢
  · intro j hj
    fin_cases j
    · exact newPos_stays h0 n0 n0'
    · exact newPos_stays h1 n1 n1'
    · exact newPos_stays h2 n2 n2'
    · exact absurd rfl hj
  · intro j hj
    fin_cases j
    · exact newPos_stays h0' n0 n0'
    · exact newPos_stays h1' n1 n1'
    · exact newPos_stays h2' m2 m2'
    · exact absurd rfl hj

/-! ### The trio away from the landmark (Algorithm 3, Fig. 3) -/

section Far

variable (hn : 5 ≤ n) (x : ZMod n) {b : ℤ} (hb1 : 6 - (n : ℤ) ≤ b) (hb2 : b ≤ 0)
  {u v : Fin 4} (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
include hn hb1 hb2 huv

/-- **Phase (a)** away from the landmark: only `G` is enabled (rule `0GW`). -/
lemma farA : PhaseData algorithm4Seq (tA x 4 b u v) (tA x 4 b u v) (tB x 4 b u v) 2 := by
  have h2 : view (tA x 4 b u v) 2 .fwd = h0GW.rev := by a4view_tac
  have hu : view (tA x 4 b u v) u .fwd = ⟨0, {W}, {W}, W⟩ := by a4view_tac
  have hv : view (tA x 4 b u v) v .fwd = ⟨{W}, {W}, {G}, W⟩ := by a4view_tac
  have h3 : view (tA x 4 b u v) 3 .fwd = ⟨0, {W}, 0, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨0, {W}, {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨nv, nv'⟩ : algorithm4Seq ⟨{W}, {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, 0, W⟩ = none ∧ _ := by a4none_tac
  have hdis : ∀ j, j ≠ 2 → Disabled algorithm4Seq (tA x 4 b u v) j := by
    intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu nu nu'
    · exact newPos_stays hv nv nv'
    · exact absurd rfl hj
    · exact newPos_stays h3 n3 n3'
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, hdis, hdis⟩
  · intro d
    rw [newPos_fwd h2 a4_0GWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [tA, tB, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA, tB])
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA, tB]

/-- **Phase (b)** away from the landmark: only the `W` of the tower is enabled (rule `0TW`). -/
lemma farB : PhaseData algorithm4Seq (tB x 4 b u v) (tB' x 4 b u v) (tC x 4 b u v) v := by
  have hv : view (tB x 4 b u v) v .fwd = h0TW.rev := by a4view_tac
  have hu : view (tB x 4 b u v) u .fwd = ⟨0, {W}, {G} + {W}, W⟩ := by a4view_tac
  have h2 : view (tB x 4 b u v) 2 .fwd = ⟨{W}, {G} + {W}, 0, G⟩ := by a4view_tac
  have h3 : view (tB x 4 b u v) 3 .fwd = ⟨0, {W}, 0, W⟩ := by a4view_tac
  have hu' : view (tB' x 4 b u v) u .fwd = ⟨0, {W}, {G} + {G}, W⟩ := by a4view_tac
  have h2' : view (tB' x 4 b u v) 2 .fwd = ⟨{W}, {G} + {G}, 0, G⟩ := by a4view_tac
  have h3' : view (tB' x 4 b u v) 3 .fwd = ⟨0, {W}, 0, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨0, {W}, {G} + {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n2, n2'⟩ : algorithm4Seq ⟨{W}, {G} + {W}, 0, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, 0, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨mu, mu'⟩ : algorithm4Seq ⟨0, {W}, {G} + {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨m2, m2'⟩ : algorithm4Seq ⟨{W}, {G} + {G}, 0, G⟩ = none ∧ _ := by a4none_tac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd hv a4_0TWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [tB, tC, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tC])
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tB', tC]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tB'])
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu nu nu'
    · exact absurd rfl hj
    · exact newPos_stays h2 n2 n2'
    · exact newPos_stays h3 n3 n3'
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu' mu mu'
    · exact absurd rfl hj
    · exact newPos_stays h2' m2 m2'
    · exact newPos_stays h3' n3 n3'

/-- **Phase (c)** away from the landmark: only the `G` of the tower is enabled (rule `0TG`); it
turns `W` and moves away, giving `WWG` one node further. -/
lemma farC : PhaseData algorithm4Seq (tC x 4 b u v) (tC' x 4 b u v) (tA x 4 (b - 1) v u) v := by
  have hv : view (tC x 4 b u v) v .fwd = h0TG := by a4view_tac
  have hu : view (tC x 4 b u v) u .fwd = ⟨0, {G} + {W}, {G}, W⟩ := by a4view_tac
  have h2 : view (tC x 4 b u v) 2 .fwd = ⟨{G} + {W}, {G}, 0, G⟩ := by a4view_tac
  have h3 : view (tC x 4 b u v) 3 .fwd = ⟨0, {W}, 0, W⟩ := by a4view_tac
  have hu' : view (tC' x 4 b u v) u .fwd = ⟨0, {W} + {W}, {G}, W⟩ := by a4view_tac
  have h2' : view (tC' x 4 b u v) 2 .fwd = ⟨{W} + {W}, {G}, 0, G⟩ := by a4view_tac
  have h3' : view (tC' x 4 b u v) 3 .fwd = ⟨0, {W}, 0, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨0, {G} + {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n2, n2'⟩ : algorithm4Seq ⟨{G} + {W}, {G}, 0, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, 0, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨mu, mu'⟩ : algorithm4Seq ⟨0, {W} + {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨m2, m2'⟩ : algorithm4Seq ⟨{W} + {W}, {G}, 0, G⟩ = none ∧ _ := by a4none_tac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd hv a4_0TG]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [tA, tC, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp (disch := omega) [tA, tC, pos_eq_true])
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA, tC, tC']
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tC, tC'])
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu nu nu'
    · exact absurd rfl hj
    · exact newPos_stays h2 n2 n2'
    · exact newPos_stays h3 n3 n3'
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu' mu mu'
    · exact absurd rfl hj
    · exact newPos_stays h2' m2 m2'
    · exact newPos_stays h3' n3 n3'

end Far

/-! ### The arrival at the landmark -/

section Arrival

variable (hn : 5 ≤ n) (x : ZMod n) (b : ℤ)
  {u v : Fin 4} (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
include hn huv

/-- **Arrival, phase (a)**: the landmark `W` on `b - 1`, then `WWG`; only `G` is enabled. -/
lemma arrA : PhaseData algorithm4Seq (tA x (b - 1) b u v) (tA x (b - 1) b u v)
    (tB x (b - 1) b u v) 2 := by
  have h2 : view (tA x (b - 1) b u v) 2 .fwd = h0GW.rev := by a4view_tac
  have hu : view (tA x (b - 1) b u v) u .fwd = ⟨{W}, {W}, {W}, W⟩ := by a4view_tac
  have hv : view (tA x (b - 1) b u v) v .fwd = ⟨{W}, {W}, {G}, W⟩ := by a4view_tac
  have h3 : view (tA x (b - 1) b u v) 3 .fwd = ⟨0, {W}, {W}, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨{W}, {W}, {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨nv, nv'⟩ : algorithm4Seq ⟨{W}, {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, {W}, W⟩ = none ∧ _ := by a4none_tac
  have hdis : ∀ j, j ≠ 2 → Disabled algorithm4Seq (tA x (b - 1) b u v) j := by
    intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu nu nu'
    · exact newPos_stays hv nv nv'
    · exact absurd rfl hj
    · exact newPos_stays h3 n3 n3'
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, hdis, hdis⟩
  · intro d
    rw [newPos_fwd h2 a4_0GWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [tA, tB, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA, tB])
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA, tB]

/-- **Arrival, phase (b)**: only the `W` of the tower is enabled (rule `0TW`); it turns `G`
and joins the first `W`. -/
lemma arrB : PhaseData algorithm4Seq (tB x (b - 1) b u v) (tB' x (b - 1) b u v)
    (tC x (b - 1) b u v) v := by
  have hv : view (tB x (b - 1) b u v) v .fwd = h0TW.rev := by a4view_tac
  have hu : view (tB x (b - 1) b u v) u .fwd = ⟨{W}, {W}, {G} + {W}, W⟩ := by a4view_tac
  have h2 : view (tB x (b - 1) b u v) 2 .fwd = ⟨{W}, {G} + {W}, 0, G⟩ := by a4view_tac
  have h3 : view (tB x (b - 1) b u v) 3 .fwd = ⟨0, {W}, {W}, W⟩ := by a4view_tac
  have hu' : view (tB' x (b - 1) b u v) u .fwd = ⟨{W}, {W}, {G} + {G}, W⟩ := by a4view_tac
  have h2' : view (tB' x (b - 1) b u v) 2 .fwd = ⟨{W}, {G} + {G}, 0, G⟩ := by a4view_tac
  have h3' : view (tB' x (b - 1) b u v) 3 .fwd = ⟨0, {W}, {W}, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨{W}, {W}, {G} + {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n2, n2'⟩ : algorithm4Seq ⟨{W}, {G} + {W}, 0, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, {W}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨mu, mu'⟩ : algorithm4Seq ⟨{W}, {W}, {G} + {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨m2, m2'⟩ : algorithm4Seq ⟨{W}, {G} + {G}, 0, G⟩ = none ∧ _ := by a4none_tac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [newPos_fwd hv a4_0TWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [tB, tC, target, leftNode, pos_sub_one, pos_eq_true]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tC])
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tB', tC]
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tB, tB'])
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu nu nu'
    · exact absurd rfl hj
    · exact newPos_stays h2 n2 n2'
    · exact newPos_stays h3 n3 n3'
  · intro j hj
    rcases fin4_cases huv j with rfl | rfl | rfl | rfl
    · exact newPos_stays hu' mu mu'
    · exact absurd rfl hj
    · exact newPos_stays h2' m2 m2'
    · exact newPos_stays h3' n3 n3'

/-- **The terminal configuration**: the landmark `W`, the tower `{W, G}`, a `G`; no robot is
enabled. -/
lemma arrEnd : NoEnabled algorithm4Seq (tC x (b - 1) b u v) := by
  have hu : view (tC x (b - 1) b u v) u .fwd = ⟨{W}, {G} + {W}, {G}, W⟩ := by a4view_tac
  have hv : view (tC x (b - 1) b u v) v .fwd = ⟨{W}, {G} + {W}, {G}, G⟩ := by a4view_tac
  have h2 : view (tC x (b - 1) b u v) 2 .fwd = ⟨{G} + {W}, {G}, 0, G⟩ := by a4view_tac
  have h3 : view (tC x (b - 1) b u v) 3 .fwd = ⟨0, {W}, {G} + {W}, W⟩ := by a4view_tac
  obtain ⟨nu, nu'⟩ : algorithm4Seq ⟨{W}, {G} + {W}, {G}, W⟩ = none ∧ _ := by a4none_tac
  obtain ⟨nv, nv'⟩ : algorithm4Seq ⟨{W}, {G} + {W}, {G}, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n2, n2'⟩ : algorithm4Seq ⟨{G} + {W}, {G}, 0, G⟩ = none ∧ _ := by a4none_tac
  obtain ⟨n3, n3'⟩ : algorithm4Seq ⟨0, {W}, {G} + {W}, W⟩ = none ∧ _ := by a4none_tac
  intro j
  rcases fin4_cases huv j with rfl | rfl | rfl | rfl
  · exact act_none_of hu nu nu'
  · exact act_none_of hv nv nv'
  · exact act_none_of h2 n2 n2'
  · exact act_none_of h3 n3 n3'

end Arrival

/-! ### The theorem -/

/-- After the start phase and `m` cycles of the trio (`m ≤ n - 5`), the execution is at the
start of phase (a) with the trio on `-m`. -/
lemma laps4 (hn : 5 ≤ n) (x : ZMod n) (e : AsyncExecution algorithm4Seq (q0 x)) :
    ∀ m : ℕ, m ≤ n - 5 → ∃ t, ∃ u v : Fin 4, ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      Start e t (tA x 4 (-(m : ℤ)) u v) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨t, -, h⟩ := phase_progress e (phaseStart hn x) (start_zero e)
    exact ⟨t, 0, 1, Or.inl ⟨rfl, rfl⟩, by simpa using h⟩
  | succ m ih =>
    intro hm
    obtain ⟨t, u, v, huv, hc⟩ := ih (by omega)
    have hb1 : 6 - (n : ℤ) ≤ -(m : ℤ) := by omega
    have hb2 : -(m : ℤ) ≤ 0 := by omega
    obtain ⟨t₁, -, h₁⟩ := phase_progress e (farA hn x hb1 hb2 huv) hc
    obtain ⟨t₂, -, h₂⟩ := phase_progress e (farB hn x hb1 hb2 huv) h₁
    obtain ⟨t₃, -, h₃⟩ := phase_progress e (farC hn x hb1 hb2 huv) h₂
    refine ⟨t₃, v, u, by tauto, ?_⟩
    have : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← this]
    exact h₃

/-- The landmark on node `4` is the node before the trio on `5 - n`. -/
lemma tA_wrap (hn : 5 ≤ n) (x : ZMod n) (u v : Fin 4) :
    tA x 4 (-((n - 5 : ℕ) : ℤ)) u v = tA x (-((n - 5 : ℕ) : ℤ) - 1) (-((n - 5 : ℕ) : ℤ)) u v := by
  have h4 : pos x 4 = pos x (-((n - 5 : ℕ) : ℤ) - 1) :=
    of_eq_true (pos_eq_true_n (by omega))
  funext i
  simp only [tA, h4]

/-- **The variant of Algorithm 4 explores every ring of `n ≥ 5` nodes and terminates, under
every fair ASYNC scheduler**, from `WWGG`. -/
theorem algorithm4Seq_async (hn : 5 ≤ n) (x : ZMod n) :
    SolvesASYNC algorithm4Seq (q0 x) ExploresTerminatingA := by
  intro e
  have hL := laps4 hn x e
  have key : ∀ d : ℕ, d < n → ∃ t i, (e.conf t i).1 = pos x d := by
    intro d hdn
    by_cases h4 : d ≤ 3
    · refine ⟨0, ⟨d, by omega⟩, ?_⟩
      rw [e.start]
      interval_cases d <;> simp [q0]
    · by_cases h5 : d = 4
      · obtain ⟨t, u, v, huv, hc, -⟩ := hL 0 (by omega)
        refine ⟨t, 3, ?_⟩
        rw [hc, h5]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tA]
      · obtain ⟨t, u, v, huv, hc, -⟩ := hL (n - d) (by omega)
        refine ⟨t, u, ?_⟩
        rw [hc]
        simp only [tA, ite_true]
        exact of_eq_true (pos_eq_true_n' (by omega))
  constructor
  · intro z
    have : NeZero n := ⟨by omega⟩
    have hz : z = pos x ((z - x).val : ℤ) := by
      simp only [pos]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hz]
    exact key _ (ZMod.val_lt _)
  · obtain ⟨t, u, v, huv, hc⟩ := hL (n - 5) le_rfl
    rw [tA_wrap hn] at hc
    obtain ⟨t₁, -, h₁⟩ := phase_progress e (arrA hn x _ huv) hc
    obtain ⟨t₂, -, h₂⟩ := phase_progress e (arrB hn x _ huv) h₁
    exact terminates_of_start e (arrEnd hn x _ huv) h₂

/-! ### The rings of three and four nodes -/

/-- Every guard of the variant has an empty neighbour. -/
lemma algorithm4Seq_some_empty {v : View Colour} {a : Colour × Move}
    (h : algorithm4Seq v = some a) : v.left = 0 ∨ v.right = 0 := by
  unfold algorithm4Seq close at h
  cases h1 : alg4SeqRules v with
  | some b =>
    by_cases hv : v = gR1
    · left; subst hv; rfl
    · rw [alg4SeqRules_of_ne hv] at h1
      exact algorithm3_some_empty (close_of_some h1)
  | none =>
    rw [h1] at h
    cases h2 : alg4SeqRules v.rev with
    | none => rw [h2] at h; cases h
    | some b =>
      by_cases hv : v.rev = gR1
      · right; have := congrArg View.left hv; simpa [View.rev, gR1] using this
      · rw [alg4SeqRules_of_ne hv] at h2
        rcases algorithm3_some_empty (close_of_some h2) with h3 | h3
        · right; simpa [View.rev] using h3
        · left; simpa [View.rev] using h3

/-- On a ring of at most four nodes in which every node is occupied, no robot is enabled. -/
lemma noEnabled_of_covers {m : ℕ} {c : Config (ZMod m) Colour 4}
    (hc : ∀ y : ZMod m, ∃ i, (c i).1 = y) : NoEnabled algorithm4Seq c := by
  intro j
  unfold act
  have hne : ∀ o, algorithm4Seq (view c j o) = none := by
    intro o
    cases h : algorithm4Seq (view c j o) with
    | none => rfl
    | some a =>
      exfalso
      rcases algorithm4Seq_some_empty h with hl | hr
      · obtain ⟨i, hi⟩ := hc (leftNode (c j).1 o)
        exact occ_ne_zero hi hl
      · obtain ⟨i, hi⟩ := hc (rightNode (c j).1 o)
        exact occ_ne_zero hi hr
  rw [hne .fwd, hne .bwd]
  rfl

/-- **The rings of three and four nodes**: `WWGG` occupies every node, no robot is ever
enabled, and the execution terminates at once. -/
theorem algorithm4Seq_async_small {m : ℕ} (hm : m = 3 ∨ m = 4) :
    SolvesASYNC algorithm4Seq (q0 (0 : ZMod m)) ExploresTerminatingA := by
  intro e
  have hcov : ∀ y : ZMod m, ∃ i, (q0 (0 : ZMod m) i).1 = y := by
    rcases hm with rfl | rfl <;> intro y <;> fin_cases y
    · exact ⟨0, by simp [q0, pos]; rfl⟩
    · exact ⟨1, by simp [q0, pos]; rfl⟩
    · exact ⟨2, by simp [q0, pos]; rfl⟩
    · exact ⟨0, by simp [q0, pos]; rfl⟩
    · exact ⟨1, by simp [q0, pos]; rfl⟩
    · exact ⟨2, by simp [q0, pos]; rfl⟩
    · exact ⟨3, by simp [q0, pos]; rfl⟩
  refine ⟨fun y => ?_, terminates_of_start e (noEnabled_of_covers hcov) (start_zero e)⟩
  obtain ⟨i, hi⟩ := hcov y
  exact ⟨0, i, by rw [e.start]; exact hi⟩

end Algorithm4Seq

#print axioms algorithm4Seq_async
#print axioms algorithm4Seq_async_small
#print axioms solvesSSYNC_term_of_solvesASYNC

end MobilityMatters.Papers.Ooshita2022Ring
