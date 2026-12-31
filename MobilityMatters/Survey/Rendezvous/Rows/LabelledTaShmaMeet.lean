module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaDefs
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaMeetDefs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Hub task #2137 piece: a decision rule whose solo runs meet within `O(n^5 (log₂ λ + 1) (log₂ n + 1)^p)` rounds of the later wake-up, whatever the delay ([TaShma2014Deterministic] Section 2, with backtracking allowed).

| source | Lean name | status |
|---|---|---|
| [TaShma2014Deterministic] Section 2 (Thms 2.1–2.3): solo runs meet within `O(n^5 log λ polylog n)` of the later wake-up, any delay (from a UTS family of length `C (N+1)^5 (log₂ N + 1)`) | `solo_meet_tz` | PROVED (from `IsUTS5 U C`; constants `c = 2^50 C`, `p = 8`; the algorithm is a variant, not the source's) |
| schedule of the rule (walking halves follow `U (2^k)`, waiting segments stay) | `walk_fact`, `wait_fact` | PROVED |
| budgets `0..t` last `≤ 1024 C 2^t` rounds (`∑ 1/(k+1)^2 ≤ 2`) | `B_le`, `segEnd_le` | PROVED |
| prefix code: distinct positive labels differ at an index `< 2 size(min) + 2` | `code_differ` | PROVED |

Rule (`TaShmaMeetDefs.tzDecide`): budgets `t = 0, 1, …`; budget `t` runs the levels `k` with
`32^k (k+1)^3 ≤ 2^t`, level `k` with `2^t / (32^k (k+1)^3)` segments, each two blocks of walking
`U (2^k)` forward and back (or waiting as long) by the label's code bit. Block lengths are
label-independent and the level weight `(k+1)^3` makes a budget cost `O(C 2^t)`, so no
`log log λ` factor appears. Argument (`core`): `A` wakes first, `τ = wB - wA`. If `τ` exceeds the
first walking segment of level `k0 = log₂ n + 1` (budget `t1`), `A` meets the dormant `B` at its
start (`r ≤ wB`). Otherwise `τ ≤ bl (k1)` (`thresh`), and in budget `t2` level `k1` has a segment
`m` where the codes differ: one agent walks a full half inside the other's waiting segment.
`r - max ≤ B (t2 + 1) ≤ 1024 C 2^t2 ≤ tzB (2^50 C) 8 n λ` (`final_le`); `r - min` is bounded by
`B (t1 + 1) + B (t2 + 1)`, independent of the delay.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.TaShmaMeet

open MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One forward step of a walking half. From `(u, (t, k, i, h, p :: rest, st))`, with `hc : code lab i = true` and `hp` saying `p % G.degree u` is a valid port at `u` (below both `G.degree u` and `D`), the step consumes `p`, moves to `G.nbr u ⟨p % G.degree u, hp.2⟩`, and pushes the arrival port plus one onto `st`; `t, k, i, h` are unchanged. -/
theorem step_walk_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (t k i h p : ℕ) (rest st : List ℕ) (hc : code lab i = true)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    step (tzDecide U) G lab (u, (t, k, i, h, p :: rest, st)) =
      (G.nbr u ⟨p % G.degree u, hp.2⟩,
        (t, k, i, h, rest, ((G.rev u ⟨p % G.degree u, hp.2⟩).val + 1) :: st)) := by
  simp only [step, tzDecide, ite_eq_left hc, dite_eq_left hp]
  simp only [DelayRows.actMove, arrivalAt, hp.1, ↓reduceIte]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One forward step of a walking half when the head port is unusable. From `(u, (t, k, i, h, p :: rest, st))`, with `hc : code lab i = true` but `hp` saying `p % G.degree u` is not below both `G.degree u` and `D`, the step consumes `p`, stays at `u`, and pushes `0` onto `st`; `t, k, i, h` are unchanged. -/
theorem step_walk_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (t k i h p : ℕ) (rest st : List ℕ) (hc : code lab i = true)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    step (tzDecide U) G lab (u, (t, k, i, h, p :: rest, st)) = (u, (t, k, i, h, rest, 0 :: st)) := by
  simp only [step, tzDecide, ite_eq_left hc, dite_eq_right hp, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One forward step of a waiting half. From `(u, (t, k, i, h, p :: rest, st))`, with `hc : code lab i = false`, the step consumes `p`, stays at `u`, and pushes `0` onto `st` (no port-validity hypothesis is needed); `t, k, i, h` are unchanged. -/
theorem step_wait {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (t k i h p : ℕ) (rest st : List ℕ) (hc : code lab i = false) :
    step (tzDecide U) G lab (u, (t, k, i, h, p :: rest, st)) = (u, (t, k, i, h, rest, 0 :: st)) := by
  have hnc : ¬ (code lab i = true) := by simp [hc]
  simp only [step, tzDecide, ite_eq_right hnc, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One backtracking step over a return port. From `(x, (t, k, i, h, [], (r + 1) :: st))`, with `hr : r < D ∧ r < G.degree x` (a port of `x`), the step pops the head, leaves `x` by port `r` to `G.nbr x ⟨r, hr.1⟩`, and leaves `t, k, i, h` unchanged. -/
theorem step_back_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (t k i h r : ℕ) (st : List ℕ) (hr : r < D ∧ r < G.degree x) :
    step (tzDecide U) G lab (x, (t, k, i, h, [], (r + 1) :: st)) = (G.nbr x ⟨r, hr.1⟩, (t, k, i, h, [], st)) := by
  simp only [step, tzDecide, dite_eq_left hr.1, DelayRows.actMove, hr.2, ↓reduceIte]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One backtracking step over an unusable return port. From `(x, (t, k, i, h, [], (r + 1) :: st))`, with `hr : ¬ (r < D ∧ r < G.degree x)` (not a port of `x`), the step pops the head, stays at `x`, and leaves `t, k, i, h` unchanged. -/
theorem step_back_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (t k i h r : ℕ) (st : List ℕ) (hr : ¬ (r < D ∧ r < G.degree x)) :
    step (tzDecide U) G lab (x, (t, k, i, h, [], (r + 1) :: st)) = (x, (t, k, i, h, [], st)) := by
  by_cases hD : r < D
  · have hd : ¬ r < G.degree x := fun hd => hr ⟨hD, hd⟩
    simp only [step, tzDecide, dite_eq_left hD, DelayRows.actMove, hd, ↓reduceIte]
  · simp only [step, tzDecide, dite_eq_right hD, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- One backtracking step over the `0` marker. From `(x, (t, k, i, h, [], 0 :: st))`, the step pops the head, stays at `x`, and leaves `t, k, i, h` unchanged. -/
theorem step_back_zero {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (t k i h : ℕ) (st : List ℕ) :
    step (tzDecide U) G lab (x, (t, k, i, h, [], 0 :: st)) = (x, (t, k, i, h, [], st)) := by
  simp only [step, tzDecide, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- The advance step, when both lists are empty. From `(x, (t, k, i, h, [], []))`, the step stays at `x` and replaces the state by `tzAdv U t k i h`. -/
theorem step_adv {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (x : V) (t k i h : ℕ) :
    step (tzDecide U) G lab (x, (t, k, i, h, [], [])) = (x, tzAdv U t k i h) := by
  simp only [step, tzDecide, DelayRows.actMove]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.follow` at a valid head port. With `hp` saying `p % G.degree u` is below both `G.degree u` and `D`, following `p :: ℓ` from `u` is following `ℓ` from `G.nbr u ⟨p % G.degree u, hp.2⟩`. -/
theorem follow_cons_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    DelayRows.follow G u (p :: ℓ) = DelayRows.follow G (G.nbr u ⟨p % G.degree u, hp.2⟩) ℓ := by
  rw [DelayRows.follow, dite_eq_left hp]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.follow` at an unusable head port. With `hp` saying `p % G.degree u` is not below both `G.degree u` and `D`, following `p :: ℓ` from `u` is following `ℓ` from `u`. -/
theorem follow_cons_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    DelayRows.follow G u (p :: ℓ) = DelayRows.follow G u ℓ := by
  rw [DelayRows.follow, dite_eq_right hp]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.fwdStack` at a valid head port. With `hp` saying `p % G.degree u` is below both `G.degree u` and `D`, the stack left by `p :: ℓ` from `u` is the stack left by `ℓ` from `G.nbr u ⟨p % G.degree u, hp.2⟩`, with the arrival port plus one appended at the end. -/
theorem fwdStack_cons_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : p % G.degree u < G.degree u ∧ p % G.degree u < D) :
    DelayRows.fwdStack G u (p :: ℓ) =
      DelayRows.fwdStack G (G.nbr u ⟨p % G.degree u, hp.2⟩) ℓ
        ++ [(G.rev u ⟨p % G.degree u, hp.2⟩).val + 1] := by
  rw [DelayRows.fwdStack, dite_eq_left hp]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.fwdStack` at an unusable head port. With `hp` saying `p % G.degree u` is not below both `G.degree u` and `D`, the stack left by `p :: ℓ` from `u` is the stack left by `ℓ` from `u`, with `0` appended at the end. -/
theorem fwdStack_cons_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (u : V) (p : ℕ) (ℓ : List ℕ)
    (hp : ¬ (p % G.degree u < G.degree u ∧ p % G.degree u < D)) :
    DelayRows.fwdStack G u (p :: ℓ) = DelayRows.fwdStack G u ℓ ++ [0] := by
  rw [DelayRows.fwdStack, dite_eq_right hp]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.retrace` at a usable return port. With `hr : r < D ∧ r < G.degree x`, retracing `(r + 1) :: st` from `x` is retracing `st` from `G.nbr x ⟨r, hr.1⟩`. -/
theorem retrace_pos {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (r : ℕ) (st : List ℕ)
    (hr : r < D ∧ r < G.degree x) :
    DelayRows.retrace G x ((r + 1) :: st) = DelayRows.retrace G (G.nbr x ⟨r, hr.1⟩) st := by
  rw [DelayRows.retrace, dite_eq_left hr]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Unfolding `DelayRows.retrace` at an unusable return port. With `hr` saying `r` is not below both `D` and `G.degree x`, retracing `(r + 1) :: st` from `x` is retracing `st` from `x` (the head is dropped and the agent stays at `x`). -/
theorem retrace_neg {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (r : ℕ) (st : List ℕ)
    (hr : ¬ (r < D ∧ r < G.degree x)) :
    DelayRows.retrace G x ((r + 1) :: st) = DelayRows.retrace G x st := by
  rw [DelayRows.retrace, dite_eq_right hr]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Iterating `step (tzDecide U)` over the first `ℓ1.length` steps of a walking half. With `hc : code lab i = true`, starting from `(u, (t, k, i, h, ℓ1 ++ ℓ2, st))`, after `ℓ1.length` steps the agent is at `DelayRows.follow G u ℓ1`, with `ℓ2` still to follow, `DelayRows.fwdStack G u ℓ1 ++ st` on the return stack, and `t, k, i, h` unchanged. Individual steps move along usable ports and stay on unusable ones, as in `step_walk_pos` and `step_walk_neg`. -/
theorem iterate_fwd_walk {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (t k i h : ℕ) (hc : code lab i = true) :
    ∀ (ℓ1 ℓ2 : List ℕ) (u : V) (st : List ℕ),
      (step (tzDecide U) G lab)^[ℓ1.length] (u, (t, k, i, h, ℓ1 ++ ℓ2, st)) =
        (DelayRows.follow G u ℓ1, (t, k, i, h, ℓ2, DelayRows.fwdStack G u ℓ1 ++ st))
  | [], ℓ2, u, st => by simp [DelayRows.follow, DelayRows.fwdStack]
  | p :: ℓ1, ℓ2, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    by_cases hp : p % G.degree u < G.degree u ∧ p % G.degree u < D
    · rw [step_walk_pos G U lab u t k i h p (ℓ1 ++ ℓ2) st hc hp,
        iterate_fwd_walk G U lab t k i h hc ℓ1 ℓ2, follow_cons_pos G u p ℓ1 hp,
        fwdStack_cons_pos G u p ℓ1 hp]
      simp
    · rw [step_walk_neg G U lab u t k i h p (ℓ1 ++ ℓ2) st hc hp,
        iterate_fwd_walk G U lab t k i h hc ℓ1 ℓ2, follow_cons_neg G u p ℓ1 hp,
        fwdStack_cons_neg G u p ℓ1 hp]
      simp

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Iterating `step (tzDecide U)` over the first `ℓ1.length` steps of a waiting half. With `hc : code lab i = false`, starting from `(u, (t, k, i, h, ℓ1 ++ ℓ2, st))`, after `ℓ1.length` steps the agent is still at `u`, with `ℓ2` still to consume, a `0` marker pushed for each consumed entry of `ℓ1` (`List.replicate ℓ1.length 0 ++ st`), and `t, k, i, h` unchanged. -/
theorem iterate_fwd_wait {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (t k i h : ℕ) (hc : code lab i = false) :
    ∀ (ℓ1 ℓ2 : List ℕ) (u : V) (st : List ℕ),
      (step (tzDecide U) G lab)^[ℓ1.length] (u, (t, k, i, h, ℓ1 ++ ℓ2, st)) =
        (u, (t, k, i, h, ℓ2, List.replicate ℓ1.length 0 ++ st))
  | [], ℓ2, u, st => by simp
  | p :: ℓ1, ℓ2, u, st => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append,
      step_wait G U lab u t k i h p (ℓ1 ++ ℓ2) st hc, iterate_fwd_wait G U lab t k i h hc ℓ1 ℓ2,
      List.replicate_succ']
    simp

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Iterating `step (tzDecide U)` over a return stack. Starting from `(x, (t, k, i, h, [], st ++ rest))`, after `st.length` steps the agent is at `DelayRows.retrace G x st`, with `rest` left on the stack and `t, k, i, h` unchanged. Entries `r + 1` retrace along usable ports and are dropped (staying put) when unusable, as in `step_back_pos` and `step_back_neg`; entries `0` are dropped without moving, as in `step_back_zero`. -/
theorem iterate_back {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (t k i h : ℕ) : ∀ (st : List ℕ) (x : V) (rest : List ℕ),
    (step (tzDecide U) G lab)^[st.length] (x, (t, k, i, h, [], st ++ rest)) =
      (DelayRows.retrace G x st, (t, k, i, h, [], rest))
  | [], x, rest => by simp [DelayRows.retrace]
  | 0 :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append,
      step_back_zero G U lab x t k i h (st ++ rest), iterate_back G U lab t k i h st,
      DelayRows.retrace]
  | (r + 1) :: st, x, rest => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    by_cases hr : r < D ∧ r < G.degree x
    · rw [step_back_pos G U lab x t k i h r (st ++ rest) hr, iterate_back G U lab t k i h st,
        retrace_pos G x r st hr]
    · rw [step_back_neg G U lab x t k i h r (st ++ rest) hr, iterate_back G U lab t k i h st,
        retrace_neg G x r st hr]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- A block (walking or waiting) returns to its start and advances. -/
theorem iterate_block {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (t k i h : ℕ) :
    (step (tzDecide U) G lab)^[bl U k] (u, (t, k, i, h, U (2 ^ k), [])) = (u, tzAdv U t k i h) := by
  have hb : bl U k = 1 + ((U (2 ^ k)).length + (U (2 ^ k)).length) := by unfold bl; omega
  rw [hb, Function.iterate_add_apply (step (tzDecide U) G lab) 1
      ((U (2 ^ k)).length + (U (2 ^ k)).length),
    Function.iterate_add_apply (step (tzDecide U) G lab) (U (2 ^ k)).length (U (2 ^ k)).length]
  cases hw : code lab i
  · have h1 := iterate_fwd_wait G U lab t k i h hw (U (2 ^ k)) [] u []
    rw [List.append_nil (U (2 ^ k))] at h1
    have h2 := iterate_back G U lab t k i h (List.replicate (U (2 ^ k)).length 0) u []
    rw [List.length_replicate] at h2
    rw [h1, h2, DelayRows.retrace_zeros, Function.iterate_one, step_adv]
  · have h1 := iterate_fwd_walk G U lab t k i h hw (U (2 ^ k)) [] u []
    rw [List.append_nil (U (2 ^ k))] at h1
    have h2 := iterate_back G U lab t k i h (DelayRows.fwdStack G u (U (2 ^ k)))
      (DelayRows.follow G u (U (2 ^ k))) []
    rw [DelayRows.fwdStack_length] at h2
    rw [h1, h2, DelayRows.retrace_fwd, Function.iterate_one, step_adv]

open TaShmaMeetDefs in
/-- The advance after a first half: `tzAdv U t k i 0` is the start of the second half of the same segment, `(t, k, i, 1, U (2 ^ k), [])`. No hypothesis is needed; the `h = 0` branch of `tzAdv` is taken first. -/
theorem tzAdv_zero (U : ℕ → List ℕ) (t k i : ℕ) :
    tzAdv U t k i 0 = (t, k, i, 1, U (2 ^ k), []) := by
  simp [tzAdv]

open TaShmaMeetDefs in
/-- The advance after a second half when a next segment exists: with `hi : i < M t k`, `tzAdv U t k i 1` is the start of segment `i + 1` of the same level `k` and budget `t`, `(t, k, i + 1, 0, U (2 ^ k), [])`. -/
theorem tzAdv_one_lt (U : ℕ → List ℕ) (t k i : ℕ) (hi : i < M t k) :
    tzAdv U t k i 1 = (t, k, i + 1, 0, U (2 ^ k), []) := by
  simp [tzAdv, hi]

open TaShmaMeetDefs in
/-- The advance after the last segment `M t k` of level `k` when the next level runs: with `hk : wgt (k + 1) ≤ 2 ^ t`, `tzAdv U t k (M t k) 1` is the start of level `k + 1` in the same budget `t`, `(t, k + 1, 0, 0, U (2 ^ (k + 1)), [])`. -/
theorem tzAdv_next (U : ℕ → List ℕ) (t k : ℕ) (hk : wgt (k + 1) ≤ 2 ^ t) :
    tzAdv U t k (M t k) 1 = (t, k + 1, 0, 0, U (2 ^ (k + 1)), []) := by
  simp [tzAdv, hk]

open TaShmaMeetDefs in
/-- The advance after the last segment `M t k` of level `k` when no further level runs: with `hk : ¬ wgt (k + 1) ≤ 2 ^ t`, `tzAdv U t k (M t k) 1` is the start of the next budget, `(t + 1, 0, 0, 0, U (2 ^ 0), [])`. -/
theorem tzAdv_last (U : ℕ → List ℕ) (t k : ℕ) (hk : ¬ wgt (k + 1) ≤ 2 ^ t) :
    tzAdv U t k (M t k) 1 = (t + 1, 0, 0, 0, U (2 ^ 0), []) := by
  simp [tzAdv, hk]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- A whole segment (two halves). -/
theorem iterate_seg {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (t k i : ℕ) :
    (step (tzDecide U) G lab)^[2 * bl U k] (s, (t, k, i, 0, U (2 ^ k), [])) =
      (s, tzAdv U t k i 1) := by
  rw [two_mul, Function.iterate_add_apply, iterate_block G U lab s t k i 0, tzAdv_zero,
    iterate_block G U lab s t k i 1]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- Reaching the start of segment `i` of level `k` in budget `t`. With `i ≤ M t k`, after `i * (2 * bl U k)` steps from `(s, (t, k, 0, 0, U (2 ^ k), []))` the agent is at `s` in state `(t, k, i, 0, U (2 ^ k), [])`. Each step of the induction applies `iterate_seg` and then `tzAdv_one_lt` to advance one segment. -/
theorem segReach {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (t k : ℕ) : ∀ i, i ≤ M t k →
    (step (tzDecide U) G lab)^[i * (2 * bl U k)] (s, (t, k, 0, 0, U (2 ^ k), [])) =
      (s, (t, k, i, 0, U (2 ^ k), []))
  | 0, _ => by simp
  | i + 1, hi => by
    have e : (i + 1) * (2 * bl U k) = 2 * bl U k + i * (2 * bl U k) := by ring
    rw [e, Function.iterate_add_apply, segReach G U lab s t k i (by omega),
      iterate_seg G U lab s t k i, tzAdv_one_lt U t k i (by omega)]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- A whole running level. -/
theorem levelEnd {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (t k : ℕ) (hk : wgt k ≤ 2 ^ t) :
    (step (tzDecide U) G lab)^[sp U t k] (s, (t, k, 0, 0, U (2 ^ k), [])) =
      (s, tzAdv U t k (M t k) 1) := by
  have e : sp U t k = 2 * bl U k + M t k * (2 * bl U k) := by
    simp only [sp, hk, ↓reduceIte]; ring
  rw [e, Function.iterate_add_apply, segReach G U lab s t k (M t k) le_rfl,
    iterate_seg G U lab s t k (M t k)]

open TaShmaMeetDefs in
/-- Monotonicity of the level weight: with `h : a ≤ b`, `wgt a ≤ wgt b`. This is the product of `32 ^ a ≤ 32 ^ b` and `(a + 1) ^ 3 ≤ (b + 1) ^ 3`, since `wgt k = 32 ^ k * (k + 1) ^ 3`. -/
theorem wgt_mono {a b : ℕ} (h : a ≤ b) : wgt a ≤ wgt b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (Nat.pow_le_pow_left (by omega) 3)

open TaShmaMeetDefs in
/-- The weight eventually outgrows the budget bound: for every `t`, `¬ wgt (t + 1) ≤ 2 ^ t`. Indeed `2 ^ t < 2 ^ (t + 1) ≤ 32 ^ (t + 1) ≤ wgt (t + 1)`, so level `t + 1` does not run in budget `t`. -/
theorem wgt_big (t : ℕ) : ¬ wgt (t + 1) ≤ 2 ^ t := by
  intro h
  have h1 : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (t + 1) ≤ 32 ^ (t + 1) := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 32 ^ (t + 1) ≤ wgt (t + 1) := by
    unfold wgt
    exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- The state at the start of every running level of a budget. -/
theorem levelStart {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (t : ℕ) : ∀ k, wgt k ≤ 2 ^ t →
    (step (tzDecide U) G lab)^[Q U t k] (s, (t, 0, 0, 0, U (2 ^ 0), [])) =
      (s, (t, k, 0, 0, U (2 ^ k), []))
  | 0, _ => by simp [Q]
  | k + 1, hk => by
    have hk' : wgt k ≤ 2 ^ t := (wgt_mono (Nat.le_succ k)).trans hk
    have e : Q U t (k + 1) = sp U t k + Q U t k := by
      rw [Q, Finset.sum_range_succ, Q, Nat.add_comm]
    rw [e, Function.iterate_add_apply, levelStart G U lab s t k hk',
      levelEnd G U lab s t k hk', tzAdv_next U t k hk]

open TaShmaMeetDefs in
/-- Extending the level offset past the running levels does not change it: if `hz` says `sp U t j = 0` for every `j` with `k < j`, then for every `d`, `Q U t (k + 1 + d) = Q U t (k + 1)`. The extra terms `sp U t (k + 1 + d')` all vanish by `hz`, so the sum over `Finset.range (k + 1 + d)` agrees with the sum over `Finset.range (k + 1)`. -/
theorem Q_stable (U : ℕ → List ℕ) (t k : ℕ) (hz : ∀ j, k < j → sp U t j = 0) :
    ∀ d, Q U t (k + 1 + d) = Q U t (k + 1)
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Q, Finset.sum_range_succ, ← Q, Q_stable U t k hz d,
      hz _ (by omega), Nat.add_zero]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- The state at the start of every budget. -/
theorem budgetStart {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) : ∀ t,
    (step (tzDecide U) G lab)^[B U t] (s, tzInit U) = (s, (t, 0, 0, 0, U (2 ^ 0), []))
  | 0 => by simp [B, tzInit]
  | t + 1 => by
    have hex : ∃ k, ¬ wgt (k + 1) ≤ 2 ^ t := ⟨t, wgt_big t⟩
    classical
    let K := Nat.find hex
    have hK1 : ¬ wgt (K + 1) ≤ 2 ^ t := Nat.find_spec hex
    have hK : wgt K ≤ 2 ^ t := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0]; simp [wgt]; exact Nat.one_le_two_pow
      · obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
        have := Nat.find_min hex (show j < K by omega)
        rw [hj]; simpa using this
    have hKt : K ≤ t := Nat.find_min' hex (wgt_big t)
    have hz : ∀ j, K < j → sp U t j = 0 := by
      intro j hj
      have : ¬ wgt j ≤ 2 ^ t := fun h => hK1 ((wgt_mono (by omega)).trans h)
      simp only [sp, this, ↓reduceIte]
    have hQ : Q U t (t + 1) = sp U t K + Q U t K := by
      have := Q_stable U t K hz (t - K)
      rw [show K + 1 + (t - K) = t + 1 by omega] at this
      rw [this, Q, Finset.sum_range_succ, ← Q, Nat.add_comm]
    have e : B U (t + 1) = Q U t (t + 1) + B U t := by rw [B, Nat.add_comm]
    rw [e, Function.iterate_add_apply, budgetStart G U lab s t, hQ, Function.iterate_add_apply,
      levelStart G U lab s t K hK, levelEnd G U lab s t K hK, tzAdv_last U t K hK1]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
theorem segState {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (s : V) (t k i h : ℕ) (hk : wgt k ≤ 2 ^ t) (hi : i ≤ M t k) (hh : h ≤ 1) :
    (step (tzDecide U) G lab)^[segStart U t k i h] (s, tzInit U) =
      (s, (t, k, i, h, U (2 ^ k), [])) := by
  have e : segStart U t k i h = h * bl U k + (i * (2 * bl U k) + (Q U t k + B U t)) := by
    unfold segStart; ring
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    budgetStart G U lab s t, levelStart G U lab s t k hk, segReach G U lab s t k i hi]
  interval_cases h
  · simp
  · rw [one_mul, iterate_block G U lab s t k i 0, tzAdv_zero]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
theorem stay_all {V : Type*} {D : ℕ} (G : PortGraph V D) (U : ℕ → List ℕ) (lab : ℕ)
    (u : V) (t k i h : ℕ) (hc : code lab i = false) :
    ∀ (n : ℕ) (rest st : List ℕ), (∀ r ∈ st, r = 0) → n ≤ 2 * rest.length + st.length + 1 →
      ((step (tzDecide U) G lab)^[n] (u, (t, k, i, h, rest, st))).1 = u
  | 0, _, _, _, _ => rfl
  | n + 1, p :: rest, st, hz, hn => by
    rw [Function.iterate_succ_apply, step_wait G U lab u t k i h p rest st hc]
    refine stay_all G U lab u t k i h hc n rest (0 :: st) ?_ ?_
    · intro r hr
      rcases List.mem_cons.1 hr with h' | h'
      · exact h'
      · exact hz r h'
    · simp only [List.length_cons] at hn ⊢; omega
  | n + 1, [], [], _, hn => by
    have hn0 : n = 0 := by simp only [List.length_nil] at hn; omega
    subst hn0
    show (step (tzDecide U) G lab (u, (t, k, i, h, [], []))).1 = u
    rw [step_adv]
  | n + 1, [], r :: st, hz, hn => by
    have hr0 : r = 0 := hz r (by simp)
    subst hr0
    rw [Function.iterate_succ_apply, step_back_zero G U lab u t k i h st]
    refine stay_all G U lab u t k i h hc n [] st
      (fun r' hr' => hz r' (List.mem_cons_of_mem _ hr')) ?_
    simp only [List.length_cons, List.length_nil] at hn ⊢; omega

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- **Walking half**: `j` steps into a walking half the agent is at `follow s (take j (U (2^k)))`. -/
theorem walk_fact (U : ℕ → List ℕ) {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ) (s : V)
    (t k i h j : ℕ) (hk : wgt k ≤ 2 ^ t) (hi : i ≤ M t k) (hh : h ≤ 1)
    (hc : code lab i = true) (hj : j ≤ (U (2 ^ k)).length) :
    ((step (tzDecide U) G lab)^[segStart U t k i h + j] (s, tzInit U)).1 =
      DelayRows.follow G s ((U (2 ^ k)).take j) := by
  have hsplit : (U (2 ^ k)).take j ++ (U (2 ^ k)).drop j = U (2 ^ k) :=
    List.take_append_drop j _
  have hlen : ((U (2 ^ k)).take j).length = j := by
    rw [List.length_take]; exact min_eq_left hj
  have h1 := iterate_fwd_walk G U lab t k i h hc ((U (2 ^ k)).take j) ((U (2 ^ k)).drop j) s []
  rw [hlen, hsplit] at h1
  rw [Nat.add_comm (segStart U t k i h) j, Function.iterate_add_apply,
    segState G U lab s t k i h hk hi hh]
  exact congrArg Prod.fst h1

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- **Waiting segment**: through a waiting segment the agent stays at its start. -/
theorem wait_fact (U : ℕ → List ℕ) {V : Type*} {D : ℕ} (G : PortGraph V D) (lab : ℕ) (s : V)
    (t k i x : ℕ) (hk : wgt k ≤ 2 ^ t) (hi : i ≤ M t k) (hc : code lab i = false)
    (hx : x < 2 * bl U k) :
    ((step (tzDecide U) G lab)^[segStart U t k i 0 + x] (s, tzInit U)).1 = s := by
  have hs := segState G U lab s t k i 0 hk hi (Nat.zero_le 1)
  have hbl : bl U k = 1 + 2 * (U (2 ^ k)).length := rfl
  rw [Nat.add_comm (segStart U t k i 0) x, Function.iterate_add_apply, hs]
  by_cases htb : x ≤ bl U k
  · exact stay_all G U lab s t k i 0 hc x (U (2 ^ k)) [] (by simp)
      (by simp only [List.length_nil]; omega)
  · obtain ⟨x', rfl⟩ : ∃ x', x = x' + bl U k := ⟨x - bl U k, by omega⟩
    rw [Function.iterate_add_apply, iterate_block G U lab s t k i 0, tzAdv_zero]
    exact stay_all G U lab s t k i 1 hc x' (U (2 ^ k)) [] (by simp)
      (by simp only [List.length_nil]; omega)




open TaShmaMeetDefs in
lemma pow32 (k : ℕ) : 32 ^ k = (2 ^ k) ^ 5 := by
  rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, mul_comm]

open TaShmaMeetDefs in
lemma wgt_pos (k : ℕ) : 0 < wgt k := by unfold wgt; positivity

open TaShmaMeetDefs in
lemma le_of_wgt {t k : ℕ} (hk : wgt k ≤ 2 ^ t) : k ≤ t := by
  by_contra h
  rw [Nat.not_le] at h
  have h1 : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) h
  have h2 : 2 ^ k ≤ 32 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h3 : 32 ^ k ≤ wgt k := by
    unfold wgt; exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

open TaShmaMeetDefs in
/-- A segment of a running level ends before the next budget starts. -/
theorem segEnd_le (U : ℕ → List ℕ) (t k i : ℕ) (hk : wgt k ≤ 2 ^ t) (hi : i ≤ M t k) :
    segStart U t k i 0 + 2 * bl U k ≤ B U (t + 1) := by
  have hkt := le_of_wgt hk
  have hsp : sp U t k = (M t k + 1) * (2 * bl U k) := by simp [sp, hk]
  have hQ : Q U t (k + 1) = Q U t k + sp U t k := by simp [Q, Finset.sum_range_succ]
  have hmono : Q U t (k + 1) ≤ Q U t (t + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hi2 : (i + 1) * (2 * bl U k) ≤ (M t k + 1) * (2 * bl U k) :=
    Nat.mul_le_mul_right _ (by omega)
  have hB : B U (t + 1) = B U t + Q U t (t + 1) := rfl
  simp only [segStart]
  rw [hB]
  nlinarith

open TaShmaMeetDefs in
lemma bl_eq (U : ℕ → List ℕ) (C : ℕ)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (k : ℕ) :
    bl U k = 1 + 2 * (C * ((2 ^ k + 1) ^ 5 * (k + 1))) := by
  rw [bl, hlen, Nat.log2_two_pow]

open TaShmaMeetDefs in
lemma bl_bound (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (k : ℕ) :
    bl U k * (k + 1) ^ 2 ≤ 65 * C * wgt k := by
  rw [bl_eq U C hlen k]
  unfold wgt
  rw [pow32]
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = P at hP ⊢
  have hY : (P + 1) ^ 5 ≤ 32 * P ^ 5 := by
    calc (P + 1) ^ 5 ≤ (2 * P) ^ 5 := by gcongr; omega
      _ = 32 * P ^ 5 := by ring
  have hZ : 1 ≤ P ^ 5 := Nat.one_le_pow _ _ hP
  have hm : 1 ≤ k + 1 := by omega
  generalize k + 1 = m at hm ⊢
  generalize (P + 1) ^ 5 = Y at hY ⊢
  generalize P ^ 5 = Z at hY hZ ⊢
  have h1 : m ^ 2 ≤ C * Z * m ^ 3 := by
    calc m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
      _ = 1 * 1 * m ^ 3 := by ring
      _ ≤ C * Z * m ^ 3 := by gcongr
  calc (1 + 2 * (C * (Y * m))) * m ^ 2 = m ^ 2 + 2 * C * Y * m ^ 3 := by ring
    _ ≤ C * Z * m ^ 3 + 2 * C * (32 * Z) * m ^ 3 := Nat.add_le_add h1 (by gcongr)
    _ = 65 * C * (Z * m ^ 3) := by ring

open TaShmaMeetDefs in
lemma sp_bound (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (t k : ℕ) :
    sp U t k * (k + 1) ^ 2 ≤ 130 * C * 2 ^ t := by
  unfold sp
  split_ifs with hk
  · have hM : (M t k + 1) * wgt k ≤ 2 ^ t := by
      have hw := wgt_pos k
      have hd : 1 ≤ 2 ^ t / wgt k := (Nat.one_le_div_iff hw).mpr hk
      have : M t k + 1 = 2 ^ t / wgt k := by unfold M; omega
      rw [this]; exact Nat.div_mul_le_self _ _
    have hbl := bl_bound U C hC hlen k
    calc (M t k + 1) * (2 * bl U k) * (k + 1) ^ 2
        = 2 * (M t k + 1) * (bl U k * (k + 1) ^ 2) := by ring
      _ ≤ 2 * (M t k + 1) * (65 * C * wgt k) := by gcongr
      _ = 130 * C * ((M t k + 1) * wgt k) := by ring
      _ ≤ 130 * C * 2 ^ t := by gcongr
  · simp

open TaShmaMeetDefs in
lemma sum_inv_sq (a : ℕ → ℕ) (X : ℕ) (ha : ∀ k, a k * (k + 1) ^ 2 ≤ X) (K : ℕ) :
    (∑ k ∈ Finset.range K, a k) ≤ 2 * X := by
  have key : ∀ K, 1 ≤ K → (∑ k ∈ Finset.range K, a k) * K + X ≤ 2 * X * K := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h
        have := ha 0
        simp at this ⊢
        omega
      · have ih := ih h
        rw [Finset.sum_range_succ]
        have h0 := ha K
        have h1 : a K * K * (K + 1) ≤ X :=
          le_trans (by nlinarith) h0
        have h2 := Nat.mul_le_mul_right (K + 1) ih
        apply Nat.le_of_mul_le_mul_left _ h
        nlinarith
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · have := key K h
    have h3 : (∑ k ∈ Finset.range K, a k) * K ≤ (2 * X) * K := by linarith
    exact Nat.le_of_mul_le_mul_right h3 h

open TaShmaMeetDefs in
lemma Q_bound (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (t K : ℕ) :
    Q U t K ≤ 260 * C * 2 ^ t := by
  have := sum_inv_sq (sp U t) (130 * C * 2 ^ t) (sp_bound U C hC hlen t) K
  unfold Q; linarith

open TaShmaMeetDefs in
lemma B_le' (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (t : ℕ) :
    B U (t + 1) ≤ 520 * C * 2 ^ t := by
  induction t with
  | zero =>
    have hB : B U (0 + 1) = 0 + Q U 0 1 := rfl
    have := Q_bound U C hC hlen 0 1
    rw [hB]; simp at this ⊢; omega
  | succ t ih =>
    have hB : B U (t + 1 + 1) = B U (t + 1) + Q U (t + 1) (t + 1 + 1) := rfl
    have := Q_bound U C hC hlen (t + 1) (t + 1 + 1)
    rw [hB, pow_succ]; rw [pow_succ] at this; nlinarith

open TaShmaMeetDefs in
/-- **Budgets `0..t` last at most `1024 C 2^t` rounds** (the `∑ 1/(k+1)^2` bound). -/
theorem B_le (U : ℕ → List ℕ) (C : ℕ) (hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (t : ℕ) :
    B U (t + 1) ≤ 1024 * C * 2 ^ t := by
  have := B_le' U C hC hlen t
  have h2 : 520 * C * 2 ^ t ≤ 1024 * C * 2 ^ t := by gcongr; norm_num
  omega




open TaShmaMeetDefs in
/-- Level `k0 n` has at least two segments in budget `t1 n`. -/
theorem t1_two (n : ℕ) : 2 * wgt (k0 n) ≤ 2 ^ t1 n := by
  have h : wgt (k0 n) < 2 ^ (Nat.log2 (wgt (k0 n)) + 1) := Nat.lt_log2_self
  unfold t1
  rw [pow_succ] at h
  rw [pow_succ, pow_succ]
  omega

open TaShmaMeetDefs in
/-- Level `k1 n` runs in budget `t2 n l` and has a segment `m` for each `m < mB l`. -/
theorem t2_seg (n l m : ℕ) (hm : m + 1 ≤ mB l) :
    wgt (k1 n) ≤ 2 ^ t2 n l ∧ m ≤ M (t2 n l) (k1 n) := by
  have hw := wgt_pos (k1 n)
  have hmB : 1 ≤ mB l := by unfold mB; omega
  have hx : wgt (k1 n) * mB l < 2 ^ t2 n l := Nat.lt_log2_self
  have h1 : (m + 1) * wgt (k1 n) ≤ 2 ^ t2 n l := by
    have : (m + 1) * wgt (k1 n) ≤ mB l * wgt (k1 n) := Nat.mul_le_mul_right _ hm
    rw [mul_comm (mB l)] at this; omega
  have h0 : wgt (k1 n) ≤ wgt (k1 n) * mB l := Nat.le_mul_of_pos_right _ hmB
  refine ⟨by omega, ?_⟩
  have h2 : m + 1 ≤ 2 ^ t2 n l / wgt (k1 n) := (Nat.le_div_iff_mul_le hw).mpr h1
  unfold M; omega

open TaShmaMeetDefs in
/-- The block of level `k1 n` outlasts `1024 C 2^(t1 n)` rounds. -/
theorem thresh (U : ℕ → List ℕ) (C : ℕ) (_hC : 1 ≤ C)
    (hlen : ∀ N, (U N).length = C * ((N + 1) ^ 5 * (Nat.log2 N + 1))) (n : ℕ) :
    1024 * C * 2 ^ t1 n ≤ bl U (k1 n) := by
  have hx : wgt (k0 n) ≠ 0 := (wgt_pos _).ne'
  have h1 : 2 ^ t1 n ≤ 4 * wgt (k0 n) := by
    have := Nat.log2_self_le hx
    unfold t1; rw [pow_succ, pow_succ]; omega
  rw [bl_eq U C hlen]
  have hL : k0 n + 1 < 2 * 2 ^ Nat.log2 (k0 n + 1) := by
    have : k0 n + 1 < 2 ^ (Nat.log2 (k0 n + 1) + 1) := Nat.lt_log2_self
    rw [pow_succ] at this; omega
  have hk1 : 2 ^ k1 n = 2 ^ k0 n * 8 * 2 ^ Nat.log2 (k0 n + 1) := by
    unfold k1; rw [pow_add, pow_add]; norm_num
  have hw : wgt (k0 n) = (2 ^ k0 n) ^ 5 * (k0 n + 1) ^ 3 := by
    unfold wgt; rw [pow32]
  have hP : 1 ≤ 2 ^ Nat.log2 (k0 n + 1) := Nat.one_le_two_pow
  have hP35 : (2 ^ Nat.log2 (k0 n + 1)) ^ 3 ≤ (2 ^ Nat.log2 (k0 n + 1)) ^ 5 :=
    Nat.pow_le_pow_right hP (by norm_num)
  have hlast : (2 ^ k1 n) ^ 5 ≤ (2 ^ k1 n + 1) ^ 5 * (k1 n + 1) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_right _ (by omega))
  rw [hk1] at hlast ⊢
  rw [hw] at h1
  generalize 2 ^ Nat.log2 (k0 n + 1) = P at hL hP hP35 hlast ⊢
  generalize 2 ^ k0 n = A at h1 hlast ⊢
  calc 1024 * C * 2 ^ t1 n ≤ 1024 * C * (4 * (A ^ 5 * (k0 n + 1) ^ 3)) := by gcongr
    _ ≤ 1024 * C * (4 * (A ^ 5 * (2 * P) ^ 3)) := by gcongr
    _ = 32768 * C * (A ^ 5 * P ^ 3) := by ring
    _ ≤ 65536 * C * (A ^ 5 * P ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) (Nat.mul_le_mul le_rfl hP35)
    _ = 2 * C * ((A * 8 * P) ^ 5) := by ring
    _ ≤ 2 * C * ((A * 8 * P + 1) ^ 5 * (k1 n + 1)) := by gcongr
    _ ≤ 1 + 2 * (C * ((A * 8 * P + 1) ^ 5 * (k1 n + 1))) := by rw [mul_assoc]; omega

open TaShmaMeetDefs in
/-- **The final arithmetic**: `1024 C 2^(t2 n l) ≤ tzB (2^50 C) 8 n l`. -/
theorem final_le (C n l : ℕ) (hn : 1 ≤ n) (_hl : 1 ≤ l) :
    1024 * C * 2 ^ t2 n l ≤ tzB (2 ^ 50 * C) 8 n l := by
  have hx : wgt (k1 n) * mB l ≠ 0 :=
    Nat.mul_ne_zero (wgt_pos _).ne' (by unfold mB; omega)
  have ht2 : 2 ^ t2 n l ≤ 2 * (wgt (k1 n) * mB l) := by
    have := Nat.log2_self_le hx
    unfold t2; rw [pow_succ]; omega
  have hmB : mB l ≤ 4 * (Nat.log2 l + 1) := by unfold mB; omega
  have hLn : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hk0 : k0 n = Nat.log2 n + 1 := rfl
  have hJ : 2 ^ Nat.log2 (k0 n + 1) ≤ k0 n + 1 := Nat.log2_self_le (by omega)
  have hJ' : Nat.log2 (k0 n + 1) ≤ k0 n + 1 := Nat.log2_le_self _
  have hk1 : k1 n = k0 n + 3 + Nat.log2 (k0 n + 1) := rfl
  have hk1p : 2 ^ k1 n = 2 ^ Nat.log2 n * 16 * 2 ^ Nat.log2 (k0 n + 1) := by
    rw [hk1, hk0, pow_add, pow_add, pow_add]; ring
  have hw : wgt (k1 n) = (2 ^ k1 n) ^ 5 * (k1 n + 1) ^ 3 := by
    unfold wgt; rw [pow32]
  have hA : 2 ^ k1 n ≤ 32 * n * (Nat.log2 n + 1) := by
    rw [hk1p]
    calc 2 ^ Nat.log2 n * 16 * 2 ^ Nat.log2 (k0 n + 1) ≤ n * 16 * (k0 n + 1) := by gcongr
      _ ≤ 32 * n * (Nat.log2 n + 1) := by rw [hk0]; nlinarith
  have hK : k1 n + 1 ≤ 7 * (Nat.log2 n + 1) := by omega
  have hW : wgt (k1 n) ≤ (2 ^ 25 * 343) * (n ^ 5 * (Nat.log2 n + 1) ^ 8) := by
    rw [hw]
    calc (2 ^ k1 n) ^ 5 * (k1 n + 1) ^ 3
        ≤ (32 * n * (Nat.log2 n + 1)) ^ 5 * (7 * (Nat.log2 n + 1)) ^ 3 := by gcongr
      _ = (2 ^ 25 * 343) * (n ^ 5 * (Nat.log2 n + 1) ^ 8) := by ring
  unfold tzB
  generalize Nat.log2 n + 1 = L at hW ⊢
  generalize Nat.log2 l + 1 = Λ at hmB ⊢
  generalize wgt (k1 n) = w at hW ht2 ⊢
  generalize mB l = b at hmB ht2 ⊢
  generalize 2 ^ t2 n l = T at ht2 ⊢
  calc 1024 * C * T ≤ 1024 * C * (2 * (w * b)) := by gcongr
    _ ≤ 1024 * C * (2 * ((2 ^ 25 * 343) * (n ^ 5 * L ^ 8) * (4 * Λ))) := by gcongr
    _ = (2 ^ 38 * 343) * C * ((n ^ 5 * Λ) * L ^ 8) := by ring
    _ ≤ 2 ^ 50 * C * ((n ^ 5 * Λ) * L ^ 8) := by gcongr; norm_num
    _ ≤ 2 ^ 50 * C * ((n ^ 5 * Λ) * L ^ 8) + 2 ^ 50 * C := Nat.le_add_right _ _


/-- Index `1` of the code of a positive label is the marker `1`. -/
theorem code_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : TaShmaMeetDefs.code ℓ 1 = true := by
  have h : 0 < Nat.size ℓ := Nat.size_pos.2 (by omega)
  simp [TaShmaMeetDefs.code, h]

/-- Odd indices of the code: for every label `ℓ` and `t`, the code bit `TaShmaMeetDefs.code ℓ (2 * t + 1)` is `true` exactly when `t < Nat.size ℓ`. These are the marker bits, which are `1` for the first `size ℓ` pairs and `0` afterwards. -/
theorem code_odd (ℓ t : ℕ) : TaShmaMeetDefs.code ℓ (2 * t + 1) = decide (t < Nat.size ℓ) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  unfold TaShmaMeetDefs.code
  simp only [h1, h2, ↓reduceIte]

/-- Even indices of the code: for every label `ℓ` and `t`, the code bit `TaShmaMeetDefs.code ℓ (2 * t)` is `true` exactly when `t < Nat.size ℓ` and the bit of `ℓ` at position `Nat.size ℓ - 1 - t` is set. These are the data bits, read from the most significant bit down, and `0` past the length of `ℓ`. -/
theorem code_even (ℓ t : ℕ) :
    TaShmaMeetDefs.code ℓ (2 * t) =
      (decide (t < Nat.size ℓ) && Nat.testBit ℓ (Nat.size ℓ - 1 - t)) := by
  have h1 : ¬ (2 * t) % 2 = 1 := by omega
  have h2 : (2 * t) / 2 = t := by omega
  unfold TaShmaMeetDefs.code
  simp only [h1, h2, ↓reduceIte]

/-- **Distinct positive labels have different code words at an index `< 2 size(min) + 2`**
(the argument of `KowalskiMeet.codeW_differ`, for the same code). -/
theorem code_differ (a b : ℕ) (hab : a ≠ b) :
    ∃ m, m + 1 ≤ 2 * (Nat.log2 (min a b) + 1) + 2 ∧
      TaShmaMeetDefs.code a m ≠ TaShmaMeetDefs.code b m := by
  have hs : Nat.size (min a b) ≤ Nat.log2 (min a b) + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hsm : Nat.size (min a b) = min (Nat.size a) (Nat.size b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Nat.size_le_size h)]
    · rw [min_eq_right h, min_eq_right (Nat.size_le_size h)]
  rcases lt_trichotomy (Nat.size a) (Nat.size b) with h | h | h
  · rw [hsm, min_eq_left h.le] at hs
    refine ⟨2 * Nat.size a + 1, by omega, ?_⟩
    rw [code_odd, code_odd]
    simp [h]
  · rw [hsm, ← h, min_self] at hs
    obtain ⟨i, hi⟩ : ∃ i, Nat.testBit a i ≠ Nat.testBit b i := by
      by_contra hc
      push Not at hc
      exact hab (Nat.eq_of_testBit_eq hc)
    have his : i < Nat.size a := by
      by_contra hc
      push Not at hc
      have hc' : Nat.size b ≤ i := by rw [← h]; exact hc
      apply hi
      rw [Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) hc)),
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) hc'))]
    refine ⟨2 * (Nat.size a - 1 - i), by omega, ?_⟩
    rw [code_even, code_even, ← h, show Nat.size a - 1 - (Nat.size a - 1 - i) = i by omega]
    simp [show Nat.size a - 1 - i < Nat.size a by omega, hi]
  · rw [hsm, min_eq_right h.le] at hs
    refine ⟨2 * Nat.size b + 1, by omega, ?_⟩
    rw [code_odd, code_odd]
    simp [h]

open MobilityMatters.Graphs.AgentsRound TaShmaMeetDefs in
/-- **The meeting, the first agent woken no later than the second.** -/
theorem core (U : ℕ → List ℕ) (C : ℕ) (hU : IsUTS5 U C)
    {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (hadj : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (la lb : ℕ) (hla : 1 ≤ la) (hlb : 1 ≤ lb) (hne : la ≠ lb)
    (sA sB : V) (wA wB : ℕ) (hw : wA ≤ wB) :
    ∃ r, r - wB ≤ tzB (2 ^ 50 * C) 8 (Fintype.card V) (min la lb) ∧
      r - wA ≤ B U (t1 (Fintype.card V) + 1) + B U (t2 (Fintype.card V) (min la lb) + 1) ∧
      posAt (tzDecide U) G la (tzInit U) sA wA r = posAt (tzDecide U) G lb (tzInit U) sB wB r := by
  obtain ⟨hC, hlen, huts⟩ := hU
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨sA⟩
  have hk0 : Fintype.card V ≤ 2 ^ k0 (Fintype.card V) := Nat.lt_log2_self.le
  have hk01 : k0 (Fintype.card V) ≤ k1 (Fintype.card V) := by unfold k1; omega
  have hk1 : Fintype.card V ≤ 2 ^ k1 (Fintype.card V) :=
    hk0.trans (Nat.pow_le_pow_right (by norm_num) hk01)
  have reach : ∀ k, Fintype.card V ≤ 2 ^ k → ∀ s v : V,
      ∃ j ≤ (U (2 ^ k)).length, DelayRows.follow G s ((U (2 ^ k)).take j) = v :=
    fun k hk s v => huts (2 ^ k) G H hadj hconn hk s v
  have hblk : ∀ k, bl U k = 1 + 2 * (U (2 ^ k)).length := fun k => rfl
  have hS1 : ∀ t k i, segStart U t k i 1 = segStart U t k i 0 + bl U k := by
    intro t k i; simp only [segStart]; ring
  -- level `k0` in budget `t1`
  have hw0 : 0 < wgt (k0 (Fintype.card V)) := by unfold wgt; positivity
  have ht1 := t1_two (Fintype.card V)
  have hpres1 : wgt (k0 (Fintype.card V)) ≤ 2 ^ t1 (Fintype.card V) := by omega
  have hM1 : 1 ≤ M (t1 (Fintype.card V)) (k0 (Fintype.card V)) := by
    have : 2 ≤ 2 ^ t1 (Fintype.card V) / wgt (k0 (Fintype.card V)) :=
      (Nat.le_div_iff_mul_le hw0).2 (by omega)
    unfold M; omega
  have hend1 := segEnd_le U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 hpres1 hM1
  have hL0 := hblk (k0 (Fintype.card V))
  by_cases hcase : segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0
      + (U (2 ^ k0 (Fintype.card V))).length ≤ wB - wA
  · -- the first agent visits the start of the dormant second agent
    obtain ⟨j, hj, hfj⟩ := reach (k0 (Fintype.card V)) hk0 sA sB
    refine ⟨wA + (segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j), ?_, ?_, ?_⟩
    · omega
    · omega
    · have hA : posAt (tzDecide U) G la (tzInit U) sA wA
          (wA + (segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j)) = sB := by
        unfold posAt
        rw [show wA + (segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j) - wA
            = segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j by omega,
          walk_fact U G la sA _ _ 1 0 j hpres1 hM1 (by norm_num) (code_one la hla) hj]
        exact hfj
      have hB : posAt (tzDecide U) G lb (tzInit U) sB wB
          (wA + (segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j)) = sB := by
        unfold posAt
        rw [show wA + (segStart U (t1 (Fintype.card V)) (k0 (Fintype.card V)) 1 0 + j) - wB
            = 0 by omega]
        rfl
      rw [hA, hB]
  · -- the delay is shorter than a block of level `k1`
    have hBk := (B_le U C hC hlen (t1 (Fintype.card V))).trans (thresh U C hC hlen (Fintype.card V))
    have hτ : wB - wA ≤ bl U (k1 (Fintype.card V)) := by omega
    obtain ⟨m, hm, hdiff⟩ := code_differ la lb hne
    obtain ⟨hpres2, hM2⟩ := t2_seg (Fintype.card V) (min la lb) m (by unfold mB; exact hm)
    have hend2 := segEnd_le U _ _ m hpres2 hM2
    have hbig := (B_le U C hC hlen (t2 (Fintype.card V) (min la lb))).trans
      (final_le C (Fintype.card V) (min la lb) hn (le_min hla hlb))
    have hL1 := hblk (k1 (Fintype.card V))
    have hS := hS1 (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m
    cases hca : code la m <;> cases hcb : code lb m
    · exact absurd (hca.trans hcb.symm) hdiff
    · -- `la` waits, `lb` walks
      obtain ⟨j, hj, hfj⟩ := reach (k1 (Fintype.card V)) hk1 sB sA
      refine ⟨wB + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0 + j),
        ?_, ?_, ?_⟩
      · omega
      · omega
      · have hA : posAt (tzDecide U) G la (tzInit U) sA wA
            (wB + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0 + j))
              = sA := by
          unfold posAt
          rw [show wB + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0
              + j) - wA = segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0
              + (wB - wA + j) by omega]
          exact wait_fact U G la sA _ _ m _ hpres2 hM2 hca (by omega)
        have hB : posAt (tzDecide U) G lb (tzInit U) sB wB
            (wB + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0 + j))
              = sA := by
          unfold posAt
          rw [show wB + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0
              + j) - wB = segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0
              + j by omega,
            walk_fact U G lb sB _ _ m 0 j hpres2 hM2 (by norm_num) hcb hj]
          exact hfj
        rw [hA, hB]
    · -- `la` walks, `lb` waits
      obtain ⟨j, hj, hfj⟩ := reach (k1 (Fintype.card V)) hk1 sA sB
      refine ⟨wA + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1 + j),
        ?_, ?_, ?_⟩
      · omega
      · omega
      · have hA : posAt (tzDecide U) G la (tzInit U) sA wA
            (wA + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1 + j))
              = sB := by
          unfold posAt
          rw [show wA + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1
              + j) - wA = segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1
              + j by omega,
            walk_fact U G la sA _ _ m 1 j hpres2 hM2 (by norm_num) hca hj]
          exact hfj
        have hB : posAt (tzDecide U) G lb (tzInit U) sB wB
            (wA + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1 + j))
              = sB := by
          unfold posAt
          rw [show wA + (segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 1
              + j) - wB = segStart U (t2 (Fintype.card V) (min la lb)) (k1 (Fintype.card V)) m 0
              + (bl U (k1 (Fintype.card V)) + j - (wB - wA)) by omega]
          exact wait_fact U G lb sB _ _ m _ hpres2 hM2 hcb (by omega)
        rw [hA, hB]
    · exact absurd (hca.trans hcb.symm) hdiff

open TaShmaMeetDefs in
/-- **The rule `tzDecide U` meets within `tzB (2^50 C) 8 n λ` rounds of the later wake-up.** -/
theorem solo_meet_aux (U : ℕ → List ℕ) (C : ℕ) (hU : IsUTS5 U C) :
    SoloMeetTZ St (tzInit U) (tzDecide U) (2 ^ 50 * C) 8 := by
  refine ⟨fun n la lb => B U (t1 n + 1) + B U (t2 n (min la lb) + 1), ?_⟩
  intro V _ D G H hadj hconn la lb hla hlb hne sA sB wA wB
  rcases le_total wA wB with hw | hw
  · obtain ⟨r, h1, h2, h3⟩ := core U C hU G H hadj hconn la lb hla hlb hne sA sB wA wB hw
    exact ⟨r, by rwa [max_eq_right hw], by rwa [min_eq_left hw], h3⟩
  · obtain ⟨r, h1, h2, h3⟩ :=
      core U C hU G H hadj hconn lb la hlb hla (Ne.symm hne) sB sA wB wA hw
    refine ⟨r, ?_, ?_, h3.symm⟩
    · rw [max_eq_left hw, min_comm]; exact h1
    · rw [min_eq_right hw]; beta_reduce; rw [min_comm la lb]; exact h2

/-- **From a universal traversal sequence family, a rule that meets in `Õ(n^5 log λ)` rounds of the later wake-up.** -/
theorem solo_meet_tz (U : ℕ → List ℕ) (C : ℕ) (hU : IsUTS5 U C) :
    ∃ (St : Type) (_ : Denumerable St) (init : St) (dec : Rule St) (c p : ℕ),
      SoloMeetTZ St init dec c p := by
  exact ⟨TaShmaMeetDefs.St, inferInstance, _, _, _, _, solo_meet_aux U C hU⟩

end MobilityMatters.Survey.Rendezvous.Rows.TaShmaMeet
