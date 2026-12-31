module

public import MobilityMatters.Theorems.UniversalExploration.Definitions

@[expose] public section

/-!
# Hub task #2136 piece: the schedule facts of `kStep`

In a walking half the solo agent follows `U (2^k)` and returns; in a waiting half it stays.

| source | Lean name | status |
|---|---|---|
| [Kowalski2008Meet] schedule of the solo run (internal piece of the row) | `KowalskiSchedule.scheduleFacts` | PROVED |

Route: `phaseStart`, `segState` (the state at `segStart`), the block lemma `iterate_block`
(forward, back along the stack, one `kAdv` step), then `walk_fact` and `wait_fact`.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiSchedule

open MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in a walking half (`walks lab i = true`) with a usable head port. The state is at `u` with plan `p :: rest` and stack `st`, and `hp` says `p % G.degree u` is below both `G.degree u` and `D`, so it names a port of `u`. The step consumes `p`, moves to `G.nbr u ⟨p % G.degree u, hp.2⟩`, keeps `k`, `i` and `h`, and pushes the arrival port `((G.rev u ⟨p % G.degree u, hp.2⟩).val + 1)` onto `st`. -/
theorem step_walk_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (k i h p : ℕ) (rest st : List ℕ) (hc : walks lab i = true)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    kStep G U lab (u, (k, i, h, p :: rest, st)) =
      (G.nbr u ⟨p % G.degree u, hp.2⟩,
        (k, i, h, rest, ((G.rev u ⟨p % G.degree u, hp.2⟩).val + 1) :: st)) := by
  simp only [kStep, kDecide, ite_eq_left hc, dite_eq_left hp]
  simp only [DelayRows.actMove, hp.1, ↓reduceIte]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in a walking half (`walks lab i = true`) with an unusable head port. The state is at `u` with plan `p :: rest` and stack `st`, and `hp` says `p % G.degree u` is not below both `G.degree u` and `D`. The step consumes `p` and stays at `u`, keeping `k`, `i` and `h`, and pushes `0` onto `st`. -/
theorem step_walk_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (k i h p : ℕ) (rest st : List ℕ) (hc : walks lab i = true)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    kStep G U lab (u, (k, i, h, p :: rest, st)) = (u, (k, i, h, rest, 0 :: st)) := by
  simp only [kStep, kDecide, ite_eq_left hc, dite_eq_right hp, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in a waiting half (`walks lab i = false`). The state is at `u` with plan `p :: rest` and stack `st`. Regardless of `p`, the step consumes `p` and stays at `u`, keeping `k`, `i` and `h`, and pushes `0` onto `st`. -/
theorem step_wait {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (k i h p : ℕ) (rest st : List ℕ) (hc : walks lab i = false) :
    kStep G U lab (u, (k, i, h, p :: rest, st)) = (u, (k, i, h, rest, 0 :: st)) := by
  have hnc : ¬ (walks lab i = true) := by simp [hc]
  simp only [kStep, kDecide, ite_eq_right hnc, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in the return part, with plan `[]` and stack head `r + 1`. The state is at `x`, and `hr` says `r` is below both `D` and `G.degree x`, so `r` names a port of `x`. The step pops the head, moves to `G.nbr x ⟨r, hr.1⟩`, and keeps `k`, `i` and `h`. -/
theorem step_back_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (k i h r : ℕ) (st : List ℕ) (hr : r < D ∧ r < G.degree x) :
    kStep G U lab (x, (k, i, h, [], (r + 1) :: st)) = (G.nbr x ⟨r, hr.1⟩, (k, i, h, [], st)) := by
  simp only [kStep, kDecide, dite_eq_left hr.1, DelayRows.actMove, hr.2, ↓reduceIte]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in the return part, with plan `[]` and stack head `r + 1`. The state is at `x`, and `hr` says `r` is not below both `D` and `G.degree x`. The step pops the head and stays at `x`, keeping `k`, `i` and `h`. -/
theorem step_back_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (k i h r : ℕ) (st : List ℕ) (hr : ¬ (r < D ∧ r < G.degree x)) :
    kStep G U lab (x, (k, i, h, [], (r + 1) :: st)) = (x, (k, i, h, [], st)) := by
  by_cases hD : r < D
  · have hd : ¬ r < G.degree x := fun hd => hr ⟨hD, hd⟩
    simp only [kStep, kDecide, dite_eq_left hD, DelayRows.actMove, hd, ↓reduceIte]
  · simp only [kStep, kDecide, dite_eq_right hD, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` in the return part, with plan `[]` and stack head `0`. The state is at `x`. The step pops the `0` and stays at `x`, keeping `k`, `i` and `h`. -/
theorem step_back_zero {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (k i h : ℕ) (st : List ℕ) :
    kStep G U lab (x, (k, i, h, [], 0 :: st)) = (x, (k, i, h, [], st)) := by
  simp only [kStep, kDecide, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound in
/-- One `kStep` at the end of a block: plan `[]` and stack `[]`, at `x` with phase `k`, segment `i` and half `h`. The step stays at `x` and replaces the state by `kAdv U k i h`, the first block of the next half or segment. -/
theorem step_adv {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (k i h : ℕ) :
    kStep G U lab (x, (k, i, h, [], [])) = (x, kAdv U k i h) := by
  simp only [kStep, kDecide, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound in
/-- Unfolding one step of `DelayRows.follow` when the head port `p` is usable at `u`: `hp` says `p % G.degree u` is below both `G.degree u` and `D`. Following `p :: ℓ` from `u` is following `ℓ` from `G.nbr u ⟨p % G.degree u, hp.2⟩`. -/
theorem follow_cons_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    DelayRows.follow G u (p :: ℓ) = DelayRows.follow G (G.nbr u ⟨p % G.degree u, hp.2⟩) ℓ := by
  rw [DelayRows.follow, dite_eq_left hp]

open MobilityMatters.Graphs.AgentsRound in
/-- Unfolding one step of `DelayRows.follow` when the head port `p` is unusable at `u`: `hp` says `p % G.degree u` is not below both `G.degree u` and `D`. Following `p :: ℓ` from `u` is following `ℓ` from `u` itself. -/
theorem follow_cons_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    DelayRows.follow G u (p :: ℓ) = DelayRows.follow G u ℓ := by
  rw [DelayRows.follow, dite_eq_right hp]

open MobilityMatters.Graphs.AgentsRound in
/-- Unfolding one step of `DelayRows.fwdStack` when the head port `p` is usable at `u`: `hp` says `p % G.degree u` is below both `G.degree u` and `D`. The stack left by `p :: ℓ` from `u` is the stack left by `ℓ` from `G.nbr u ⟨p % G.degree u, hp.2⟩`, with the arrival port `((G.rev u ⟨p % G.degree u, hp.2⟩).val + 1)` appended. -/
theorem fwdStack_cons_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    DelayRows.fwdStack G u (p :: ℓ) =
      DelayRows.fwdStack G (G.nbr u ⟨p % G.degree u, hp.2⟩) ℓ
        ++ [(G.rev u ⟨p % G.degree u, hp.2⟩).val + 1] := by
  rw [DelayRows.fwdStack, dite_eq_left hp]

open MobilityMatters.Graphs.AgentsRound in
/-- Unfolding one step of `DelayRows.fwdStack` when the head port `p` is unusable at `u`: `hp` says `p % G.degree u` is not below both `G.degree u` and `D`. The stack left by `p :: ℓ` from `u` is the stack left by `ℓ` from `u`, with `0` appended. -/
theorem fwdStack_cons_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    DelayRows.fwdStack G u (p :: ℓ) = DelayRows.fwdStack G u ℓ ++ [0] := by
  rw [DelayRows.fwdStack, dite_eq_right hp]

open MobilityMatters.Graphs.AgentsRound in
/-- Unfolding one step of `DelayRows.retrace` when the stack head `r + 1` names a usable port at `x`: `hr` says `r` is below both `D` and `G.degree x`. Retracing `(r + 1) :: st` from `x` is retracing `st` from `G.nbr x ⟨r, hr.1⟩`. -/
theorem retrace_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (r : ℕ) (st : List ℕ)
    (hr : r < D ∧ r < G.degree x) :
    DelayRows.retrace G x ((r + 1) :: st) = DelayRows.retrace G (G.nbr x ⟨r, hr.1⟩) st := by
  rw [DelayRows.retrace, dite_eq_left hr]

open MobilityMatters.Graphs.AgentsRound in
theorem retrace_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (r : ℕ) (st : List ℕ)
    (hr : ¬ (r < D ∧ r < G.degree x)) :
    DelayRows.retrace G x ((r + 1) :: st) = DelayRows.retrace G x st := by
  rw [DelayRows.retrace, dite_eq_right hr]

open MobilityMatters.Graphs.AgentsRound in
theorem iterate_fwd_walk {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (k i h : ℕ) (hc : walks lab i = true) :
    ∀ (ℓ1 ℓ2 : List ℕ) (u : V) (st : List ℕ),
      (kStep G U lab)^[ℓ1.length] (u, (k, i, h, ℓ1 ++ ℓ2, st)) =
        (DelayRows.follow G u ℓ1, (k, i, h, ℓ2, DelayRows.fwdStack G u ℓ1 ++ st))
  | [], ℓ2, u, st => by simp [DelayRows.follow, DelayRows.fwdStack]
  | p :: ℓ1, ℓ2, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    by_cases hp : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [step_walk_pos G U lab u k i h p (ℓ1 ++ ℓ2) st hc hp,
        iterate_fwd_walk G U lab k i h hc ℓ1 ℓ2, follow_cons_pos G u p ℓ1 hp,
        fwdStack_cons_pos G u p ℓ1 hp]
      simp
    · rw [step_walk_neg G U lab u k i h p (ℓ1 ++ ℓ2) st hc hp,
        iterate_fwd_walk G U lab k i h hc ℓ1 ℓ2, follow_cons_neg G u p ℓ1 hp,
        fwdStack_cons_neg G u p ℓ1 hp]
      simp

open MobilityMatters.Graphs.AgentsRound in
theorem iterate_fwd_wait {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (k i h : ℕ) (hc : walks lab i = false) :
    ∀ (ℓ1 ℓ2 : List ℕ) (u : V) (st : List ℕ),
      (kStep G U lab)^[ℓ1.length] (u, (k, i, h, ℓ1 ++ ℓ2, st)) =
        (u, (k, i, h, ℓ2, List.replicate ℓ1.length 0 ++ st))
  | [], ℓ2, u, st => by simp
  | p :: ℓ1, ℓ2, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append,
      step_wait G U lab u k i h p (ℓ1 ++ ℓ2) st hc, iterate_fwd_wait G U lab k i h hc ℓ1 ℓ2,
      List.replicate_succ']
    simp

open MobilityMatters.Graphs.AgentsRound in
theorem iterate_back {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (k i h : ℕ) : ∀ (st : List ℕ) (x : V) (rest : List ℕ),
    (kStep G U lab)^[st.length] (x, (k, i, h, [], st ++ rest)) =
      (DelayRows.retrace G x st, (k, i, h, [], rest))
  | [], x, rest => by simp [DelayRows.retrace]
  | 0 :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append,
      step_back_zero G U lab x k i h (st ++ rest), iterate_back G U lab k i h st,
      DelayRows.retrace]
  | (r + 1) :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    by_cases hr : r < D ∧ r < G.degree x
    · rw [step_back_pos G U lab x k i h r (st ++ rest) hr, iterate_back G U lab k i h st,
        retrace_pos G x r st hr]
    · rw [step_back_neg G U lab x k i h r (st ++ rest) hr, iterate_back G U lab k i h st,
        retrace_neg G x r st hr]

open MobilityMatters.Graphs.AgentsRound in
/-- A block (walking or waiting) returns to its start and advances. -/
theorem iterate_block {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (k i h : ℕ) :
    (kStep G U lab)^[bl U k] (u, (k, i, h, U (2 ^ k), [])) = (u, kAdv U k i h) := by
  have hb : bl U k = 1 + ((U (2 ^ k)).length + (U (2 ^ k)).length) := by unfold bl; omega
  rw [hb, Function.iterate_add_apply (kStep G U lab) 1
      ((U (2 ^ k)).length + (U (2 ^ k)).length),
    Function.iterate_add_apply (kStep G U lab) (U (2 ^ k)).length (U (2 ^ k)).length]
  cases hw : walks lab i
  · have h1 := iterate_fwd_wait G U lab k i h hw (U (2 ^ k)) [] u []
    rw [List.append_nil (U (2 ^ k))] at h1
    have h2 := iterate_back G U lab k i h (List.replicate (U (2 ^ k)).length 0) u []
    rw [List.length_replicate] at h2
    rw [h1, h2, DelayRows.retrace_zeros, Function.iterate_one, step_adv]
  · have h1 := iterate_fwd_walk G U lab k i h hw (U (2 ^ k)) [] u []
    rw [List.append_nil (U (2 ^ k))] at h1
    have h2 := iterate_back G U lab k i h (DelayRows.fwdStack G u (U (2 ^ k)))
      (DelayRows.follow G u (U (2 ^ k))) []
    rw [DelayRows.fwdStack_length] at h2
    rw [h1, h2, DelayRows.retrace_fwd, Function.iterate_one, step_adv]

/-- After a walking-or-waiting half with half-index `h = 0` ends, `kAdv` moves to the second half of the same segment: the phase `k` and segment index `i` are kept, `h` becomes `1`, the plan is reloaded as `U (2 ^ k)` and the return stack is empty. -/
theorem kAdv_zero (U : ℕ → List ℕ) (k i : ℕ) : kAdv U k i 0 = (k, i, 1, U (2 ^ k), []) := by
  simp [kAdv]

/-- If `h = 1` and the segment index satisfies `i < M k`, `kAdv` moves to the next segment of the same phase: `i` becomes `i + 1`, `h` becomes `0`, the plan is reloaded as `U (2 ^ k)` and the stack is empty. -/
theorem kAdv_one_lt (U : ℕ → List ℕ) (k i : ℕ) (hi : i < M k) :
    kAdv U k i 1 = (k, i + 1, 0, U (2 ^ k), []) := by
  simp [kAdv, hi]

/-- If `h = 1` and `i = M k` (the last segment of phase `k`), `kAdv` starts phase `k + 1`: segment `0`, half `0`, the plan reloaded as `U (2 ^ (k + 1))` and the stack empty. -/
theorem kAdv_one_last (U : ℕ → List ℕ) (k : ℕ) :
    kAdv U k (M k) 1 = (k + 1, 0, 0, U (2 ^ (k + 1)), []) := by
  simp [kAdv]

open MobilityMatters.Graphs.AgentsRound in
/-- A whole segment (two halves). -/
theorem iterate_seg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (k i : ℕ) :
    (kStep G U lab)^[2 * bl U k] (s, (k, i, 0, U (2 ^ k), [])) = (s, kAdv U k i 1) := by
  rw [two_mul, Function.iterate_add_apply, iterate_block G U lab s k i 0, kAdv_zero,
    iterate_block G U lab s k i 1]

open MobilityMatters.Graphs.AgentsRound in
theorem segReach {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (k : ℕ) : ∀ i, i ≤ M k →
    (kStep G U lab)^[i * (2 * bl U k)] (s, (k, 0, 0, U (2 ^ k), [])) =
      (s, (k, i, 0, U (2 ^ k), []))
  | 0, _ => by simp
  | i + 1, hi => by
    have e : (i + 1) * (2 * bl U k) = 2 * bl U k + i * (2 * bl U k) := by ring
    rw [e, Function.iterate_add_apply, segReach G U lab s k i (by omega),
      iterate_seg G U lab s k i, kAdv_one_lt U k i (by omega)]

open MobilityMatters.Graphs.AgentsRound in
theorem phaseStart {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) : ∀ k,
    (kStep G U lab)^[P U k] (s, kInit U) = (s, (k, 0, 0, U (2 ^ k), []))
  | 0 => by simp [P, kInit]
  | k + 1 => by
    have e : P U (k + 1) = (M k + 1) * (2 * bl U k) + P U k := by rw [P]; ring
    have e2 : (M k + 1) * (2 * bl U k) = 2 * bl U k + M k * (2 * bl U k) := by ring
    rw [e, Function.iterate_add_apply, phaseStart G U lab s k, e2, Function.iterate_add_apply,
      segReach G U lab s k (M k) le_rfl, iterate_seg G U lab s k (M k), kAdv_one_last]

open MobilityMatters.Graphs.AgentsRound in
theorem segState {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (k i h : ℕ) (hi : i ≤ M k) (hh : h ≤ 1) :
    (kStep G U lab)^[segStart U k i h] (s, kInit U) = (s, (k, i, h, U (2 ^ k), [])) := by
  have e : segStart U k i h = h * bl U k + (i * (2 * bl U k) + P U k) := by
    unfold segStart; ring
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, phaseStart G U lab s k,
    segReach G U lab s k i hi]
  interval_cases h
  · simp
  · rw [one_mul, iterate_block G U lab s k i 0, kAdv_zero]

open MobilityMatters.Graphs.AgentsRound in
theorem stay_all {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (k i h : ℕ) (hc : walks lab i = false) :
    ∀ (n : ℕ) (rest st : List ℕ), (∀ r ∈ st, r = 0) → n ≤ 2 * rest.length + st.length + 1 →
      ((kStep G U lab)^[n] (u, (k, i, h, rest, st))).1 = u
  | 0, _, _, _, _ => rfl
  | n + 1, p :: rest, st, hz, hn => by
    rw [Function.iterate_succ_apply, step_wait G U lab u k i h p rest st hc]
    refine stay_all G U lab u k i h hc n rest (0 :: st) ?_ ?_
    · intro r hr
      rcases List.mem_cons.1 hr with h' | h'
      · exact h'
      · exact hz r h'
    · simp only [List.length_cons] at hn ⊢; omega
  | n + 1, [], [], _, hn => by
    have hn0 : n = 0 := by simp only [List.length_nil] at hn; omega
    subst hn0
    show (kStep G U lab (u, (k, i, h, [], []))).1 = u
    rw [step_adv]
  | n + 1, [], r :: st, hz, hn => by
    have hr0 : r = 0 := hz r (by simp)
    subst hr0
    rw [Function.iterate_succ_apply, step_back_zero G U lab u k i h st]
    refine stay_all G U lab u k i h hc n [] st
      (fun r' hr' => hz r' (List.mem_cons_of_mem _ hr')) ?_
    simp only [List.length_cons, List.length_nil] at hn ⊢; omega

open MobilityMatters.Graphs.AgentsRound in
theorem walk_fact {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (k i h j : ℕ) (hi : i ≤ M k) (hh : h ≤ 1) (hc : walks lab i = true)
    (hj : j ≤ (U (2 ^ k)).length) :
    ((kStep G U lab)^[segStart U k i h + j] (s, kInit U)).1 =
      DelayRows.follow G s ((U (2 ^ k)).take j) := by
  have hsplit : (U (2 ^ k)).take j ++ (U (2 ^ k)).drop j = U (2 ^ k) :=
    List.take_append_drop j _
  have hlen : ((U (2 ^ k)).take j).length = j := by
    rw [List.length_take]; exact min_eq_left hj
  have h1 := iterate_fwd_walk G U lab k i h hc ((U (2 ^ k)).take j) ((U (2 ^ k)).drop j) s []
  rw [hlen, hsplit] at h1
  rw [Nat.add_comm (segStart U k i h) j, Function.iterate_add_apply,
    segState G U lab s k i h hi hh]
  exact congrArg Prod.fst h1

open MobilityMatters.Graphs.AgentsRound in
theorem wait_fact {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (k i t : ℕ) (hi : i ≤ M k) (hc : walks lab i = false)
    (ht : t < 2 * bl U k) :
    ((kStep G U lab)^[segStart U k i 0 + t] (s, kInit U)).1 = s := by
  have hs := segState G U lab s k i 0 hi (Nat.zero_le 1)
  have hbl : bl U k = 1 + 2 * (U (2 ^ k)).length := rfl
  rw [Nat.add_comm (segStart U k i 0) t, Function.iterate_add_apply, hs]
  by_cases htb : t ≤ bl U k
  · exact stay_all G U lab s k i 0 hc t (U (2 ^ k)) [] (by simp)
      (by simp only [List.length_nil]; omega)
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + bl U k := ⟨t - bl U k, by omega⟩
    rw [Function.iterate_add_apply, iterate_block G U lab s k i 0, kAdv_zero]
    exact stay_all G U lab s k i 1 hc t' (U (2 ^ k)) [] (by simp)
      (by simp only [List.length_nil]; omega)

/-- **The schedule facts of the solo run.** -/
theorem scheduleFacts (U : ℕ → List ℕ) : ScheduleFacts U := by
  constructor
  · intro V D G lab s k i h j hi hh hw hj
    exact walk_fact G U lab s k i h j hi hh hw hj
  · intro V D G lab s k i t hi hw ht
    exact wait_fact G U lab s k i t hi hw ht

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiSchedule
