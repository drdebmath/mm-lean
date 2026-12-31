module

public import MobilityMatters.Theorems.TreesKnownN
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.haveILetI false

/-!
# The free walk of the corridor pumping lemma (Lemma P of the report "Tree exploration with stop when `n`
is known exactly")

**Report.** `proof/trees-known-n-every-n-closure.md`, Section 4.1.

The report's Lemma P is

> **Lemma P (corridor pumping).** Let `C` be a finite tree of maximum degree 3, `ell` a
> node of `C` of degree at most 2, `p_ell` a port number at `ell`, and let `C_L` be `C`
> with the path `v_1 ... v_L` attached at `ell` through port `p_ell` of `ell`.  Let `R`
> have `K` states and let `x` be a node of `C`.  If `L, L' >= K + 2` and
> `L = L' (mod Lambda_K)`, then `R`, started at `x`, halts on `C_L` iff it halts on
> `C_{L'}`.  More precisely, the two runs visit the nodes of `C` in the same order and
> in the same states.

This file formalises the **free walk** of the corridor part of that lemma (Section 4.1 of
the report): the maps `eps` and `sigma`, the free walk and its periodicity (the paragraphs
"Free walks" and (F1)), and the constant `Lambda_K` (`lambdaK`, `dvd_lambdaK`).  The step
(F2), the corridor dynamics and the forward phase (with its pumping statement
`forward_pumping`) are formalised in the continuation
`MobilityMatters.Theorems.TreesEveryNPumping` (13 Nov 2026); the tip phase, the excursion
function, the gluing and the pumping lemma itself are **not** formalised (corrected
12 Nov 2026: an earlier version of this docstring and of the table below named declarations
`corrRun_eq_free`, `firstHit_add`, `firstHit_chain`, `forward_case` and `corridor_pumping` that
are not in the library).

## Linkage to the survey (artifact audit, hub task 332)

* **Class**: (d) (reclassified from (b) by the cleanup hub task 625, per the #332 coordinator
  ruling): an unreachable artifact with no survey target.  Its only user,
  `Theorems/TreesEveryNPumping.lean` (Lemma P of the report), is itself unreachable and
  proves no row, so this file supports nothing that reaches the survey; equivalently, class
  (c) (an own-model result) with no survey target.  It proves no generated row.  It uses
  `TreesKnownN.lemma2` (`orbit_case`).
* **Survey records**: none.  The report's Theorem A (`Ω(log log n)` bits for every large `n`,
  `n` known exactly) is a project result (`verify/survey/NEW-RESULTS.md`), not a survey
  record, and is not formalised.
* **Reachability**: not reachable from the root: it is imported only by
  `TreesEveryNPumping.lean`, which nothing imports (`proof/unreachable-modules-review.md`,
  ASK item 6; the correction of the table it asked for was made on 12 Nov 2026, and every name
  of the table below exists in this file or in `TreesEveryNPumping.lean`).

## The model

* **Trees.**  A tree is a set of nodes with a *port* at each node: the node `v` has
  `deg v` ports `0, …, deg v - 1`, the port `p` at `v` leads to a neighbour `w` and to
  the port `q` at `w`, and the port `q` at `w` leads back to `v` by the port `p` (the
  involution property).  This is `PTree`; the port numbering is the adversary's choice,
  as in the report.
* **The corridor.**  The report attaches the path `v_1 … v_L` at the node `ell` of the
  core tree `C` through a port of `ell`; the ports of `C` at `ell` are unchanged and the
  corridor occupies a *new* port.  In the application of the report (`C` is the ball
  `B`, `ell` a leaf of `B`) the new port is `deg_B(ell) = 1`.  The port convention on
  the path is the one of Section 3 of the report: at `v_i` (`i < L`) the port `0` leads
  towards `ell` and the port `1` towards `v_{i+1}`; the tip `v_L` has the single port
  `0`.
* **The robot.**  The Moore machine `A` of `MobilityMatters.Theorems.ExplorationKnownN`:
  an output `lambda` (the exit port) and a transition `delta` reading the entry port and
  the degree of the node entered; the robot stops in a halting state.  As in the report,
  the robot leaves a node of degree `d` by the port `lambda s mod d`.
* **Levels.**  Inside the corridor the robot is at the *level* `0` when it stands at
  `v_1`; `ell` is at the level `-1` and the tip of a corridor of length `L` at the
  level `L - 1`.

## The proof, in outline

1. **The free walk** (`eps`, `sigma`, `qSeq`, `dSeq`): the state sequence and the level
   sequence of the robot while it walks inside the corridor, away from the two ends.
   The state sequence is the iteration of the single map `sigma` and the level changes by
   `±1` at every step.
2. **The orbit of the states** (`orbit_case`): the pigeonhole of the report's Lemma 2
   (the lemma `lemma2` of `MobilityMatters.Theorems.TreesKnownN`), which gives either a
   halting state among the first `K` terms of the orbit or a tail `μ` and a period `p`
   with `μ + p ≤ K`.
3. **The periodicity** (`qSeq_periodic`, `dSeq_periodic`, `dSeq_strand`): the state
   sequence is periodic with period `p` from `μ` on, the level sequence grows by the
   *drift* `Δ` over one period, and every level is `dSeq (μ + r) + j Δ`.
4. **(F1)** (`level_bounded_above`, `level_bounded_below`): if the drift is non-positive
   the level never exceeds the level of the first period on the same strand, and if the
   drift is non-negative it never falls below it.
5. **(F2)** (in `TreesEveryNPumping.lean`: `f2_reaches`, `f2_hitTime_add`, `f2_state_mod`,
   and `f2_neg_*` for a negative drift): the first time the walk reaches a level
   above the first period is followed, one period later, by the first time it reaches
   the level shifted by the drift; the state before the two hits is the same.  This is
   what makes the pumping lemma work: the drift divides `Lambda`.
   The two bounds on every level (`level_le`, `level_ge`) follow from (F1).
6. **The corridor dynamics** (in `TreesEveryNPumping.lean`: `tau`, `corrStep`, `corrRun`,
   `corrRun_free`): the robot's behaviour inside the corridor, and the fact that the run
   follows the free walk as long as the walk stays between `ell` and the tip.  The corridor
   run is written directly from the report; it is not derived from a run of the robot on a
   whole tree.
7. **The pumping lemma**: the excursion of the robot into the corridor of length `L` has
   the same outcome as the excursion into the corridor of length `L'`, whenever
   `L = L' (mod Lambda)`, `L, L' ≥ K + 2`.  Its forward phase (up to the first visit of the
   tip) is `forward_pumping` in `TreesEveryNPumping.lean`; the tip phase and the whole
   excursion are *not formalised*.

## What is not proved here

* The **tip phase** of the report (the return of the robot from the tip to `ell`): the
  analysis of the excursion that reaches the tip and comes back is not formalised.  The
  pumping statement `forward_pumping` (in `TreesEveryNPumping.lean`) is about the outcome
  of the excursion *up to* its first visit of the tip.
* The **tree-level** part of the report's Lemma P ("the two runs visit the nodes of `C`
  in the same order and in the same states"): the gluing of the corridor excursions with
  the stretches of the run inside `C` is not formalised here.
* The **unfolding lemma** (Lemma 3 of `proof/trees-known-n.md`), on which the report's
  Theorem A rests.  The report's Theorem A is therefore **not** formalised here.

## Correspondence

| human proof (report `proof/trees-known-n-every-n-closure.md`) | Lean declaration | status |
|---|---|---|
| §4.1 "Corridor dynamics": the maps `eps`, `sigma`, `tau` | `eps`, `sigma`; `tau`, `corrStep`, `corrRun`, `corrRun_free` (`TreesEveryNPumping.lean`) | defined; proved (the corridor run is the report's dynamics written directly, not derived from a run on a tree) |
| §4.1 "Free walks": `q_t = sigma^t(q)`, `d_{t+1} = d_t + eps(q_t)` | `qSeq`, `dSeq`, `dSeq_step`, `dSeq_abs_le` | proved |
| §4.1 the pigeonhole over the states (Lemma 2 of `proof/trees-known-n.md`) | `orbit_case` | proved |
| §4.1 the periodicity of the orbit (tail `mu`, period `p`, `mu + p ≤ K`) | `qSeq_periodic`, `dSeq_periodic`, `dSeq_strand` | proved |
| §4.1 "(F1)" | `level_bounded_above`, `level_bounded_below`, `level_le`, `level_ge` | proved |
| §4.1 the constant `Lambda_K` | `lambdaK`, `dvd_lambdaK` | proved |
| §4.1 "(F2)" | `hitTime`, `f2_reaches`, `f2_hitTime_gt`, `f2_hitTime_add`, `f2_state`, `f2_state_mod`, `f2_neg_*` (`TreesEveryNPumping.lean`) | proved |
| §4.1 "Forward phase", the four cases | `FwdOutcome`, `FwdResult`, `FwdResult.unique`, `forward_halts_early`, `forward_drift_nonpos`, `forward_returns_early`, `forward_reaches_tip`, `forward_common`, **`forward_pumping`** (`TreesEveryNPumping.lean`) | proved (the step bounds of cases 1 and 3 are not part of the conclusions) |
| §4.1 "Tip phase" | — | not formalised |
| §4.1 "Excursion function" (the pumping lemma) | — | not formalised |
| §4.1 "The runs" (the gluing with the core tree) | — | not formalised |
| §4.2 "Theorem A" | — | not formalised (it needs the unfolding lemma, Lemma 3 of `proof/trees-known-n.md`) |

-/

namespace MobilityMatters.Theorems.TreesEveryN

open MobilityMatters.Theorems.ExplorationKnownN
open MobilityMatters.Theorems.TreesKnownN

variable {S : Type}

/-! ## The model -/

/-- A **port-labelled tree** on the node type `V` (Section 1 of the report): the node `v`
has `deg v` ports, the port `p` at `v` leads to a neighbour `w` and to the port `q` at
`w`, and the port `q` at `w` leads back to `v` by the port `p` (the involution property).
The port numbering is the adversary's choice. -/
structure PTree (V : Type) where
  /-- the degree of a node -/
  deg : V → ℕ
  /-- the neighbour reached through a port, and the port at that neighbour -/
  port : V → ℕ → Option (V × ℕ)
  /-- the ports of `v` are exactly `0, …, deg v - 1` -/
  exists_port : ∀ v p, (port v p).isSome ↔ p < deg v
  /-- the involution property of the ports at the two ends of an edge -/
  inv : ∀ v p w q, port v p = some (w, q) → port w q = some (v, p)

/-- The **corridor** of length `L` attached at a node `ell` of a tree: the path
`v_1 … v_L`.  The port `pℓ` of `ell` leads to `v_1`; `degℓ` is the degree of `ell` in the
corridor tree (the degree of `ell` in the core tree plus one). -/
structure Corr where
  /-- the length of the corridor -/
  len : ℕ
  /-- the port of `ell` through which the corridor is entered -/
  pℓ : ℕ
  /-- the degree of `ell` in the corridor tree -/
  degℓ : ℕ

/-- `Lambda K` is the least common multiple of `1, …, K`: the report's `Lambda_K`.  It is
the period of the pumping lemma. -/
def lambdaK : ℕ → ℕ
  | 0 => 1
  | K + 1 => Nat.lcm (lambdaK K) (K + 1)

/-- Every integer `d` with `1 ≤ d ≤ K` divides `lambdaK K`. -/
theorem dvd_lambdaK (K : ℕ) : ∀ d, 1 ≤ d → d ≤ K → d ∣ lambdaK K := by
  induction K with
  | zero =>
    intro d hd1 hd2
    omega
  | succ K ih =>
    intro d hd1 hd2
    by_cases h : d = K + 1
    · subst h
      exact Nat.dvd_lcm_right _ _
    · have hd : d ≤ K := by omega
      have h1 := ih d hd1 hd
      exact h1.trans (Nat.dvd_lcm_left _ _)

/-! ## The free walk inside the corridor -/

/-- The **direction** of the robot inside the corridor: `1` if it moves forward (towards
the tip) and `-1` if it moves backward (towards `ell`).  At an inner node of the corridor
the robot leaves by the port `lambda q mod 2`: the port `1` leads forward and the port `0`
backward (the port convention of Section 3 of the report). -/
def eps (A : MooreAgent S) (q : S) : ℤ := if A.lambda q % 2 = 1 then 1 else -1

/-- The state of the robot after one step **inside** the corridor, away from the two
ends: a forward move arrives at a node of degree two by the port `0` and a backward move
by the port `1` (the "Corridor dynamics" paragraph of the report). -/
def sigma (A : MooreAgent S) (q : S) : S :=
  if A.lambda q % 2 = 1 then A.delta q 0 2 else A.delta q 1 2

/-- The sequence of states of the **free walk** from the state `q`: the states of the
robot while it walks inside the corridor. -/
def qSeq (A : MooreAgent S) (q : S) : ℕ → S
  | 0 => q
  | t + 1 => sigma A (qSeq A q t)

/-- The **level** of the free walk from `q`: the level of the robot, counted from the
node `v_1` at which the walk starts.  The node `ell` is at the level `-1` and the tip of
a corridor of length `L` at the level `L - 1`. -/
def dSeq (A : MooreAgent S) (q : S) : ℕ → ℤ
  | 0 => 0
  | t + 1 => dSeq A q t + eps A (qSeq A q t)

/-- The state sequence starts at `q`. -/
theorem qSeq_zero (A : MooreAgent S) (q : S) : qSeq A q 0 = q := rfl

/-- The state sequence is the iteration of `sigma`. -/
theorem qSeq_succ (A : MooreAgent S) (q : S) (t : ℕ) :
    qSeq A q (t + 1) = sigma A (qSeq A q t) := rfl

/-- The state sequence is the iteration of `sigma`, in the notation of
`MobilityMatters.Theorems.TreesKnownN`. -/
theorem qSeq_eq_iterate (A : MooreAgent S) (q : S) (t : ℕ) :
    qSeq A q t = iterateF (sigma A) t q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [qSeq_succ, ih]
    rfl

/-- The level sequence starts at `0`. -/
theorem dSeq_zero (A : MooreAgent S) (q : S) : dSeq A q 0 = 0 := rfl

/-- The level sequence is the running sum of the directions. -/
theorem dSeq_succ (A : MooreAgent S) (q : S) (t : ℕ) :
    dSeq A q (t + 1) = dSeq A q t + eps A (qSeq A q t) := rfl

/-- The direction is `1` or `-1`, according to the parity of the exit port. -/
theorem eps_cases (A : MooreAgent S) (q : S) :
    (A.lambda q % 2 = 1 ∧ eps A q = 1) ∨ (A.lambda q % 2 ≠ 1 ∧ eps A q = -1) := by
  by_cases h : A.lambda q % 2 = 1
  · exact Or.inl ⟨h, by simp [eps, h]⟩
  · exact Or.inr ⟨h, by simp [eps, h]⟩

/-- The level changes by exactly one at every step. -/
theorem dSeq_step (A : MooreAgent S) (q : S) (t : ℕ) :
    dSeq A q (t + 1) - dSeq A q t = 1 ∨ dSeq A q (t + 1) - dSeq A q t = -1 := by
  rw [dSeq_succ]
  rcases eps_cases A (qSeq A q t) with h | h
  · rw [h.2]; exact Or.inl (by ring)
  · rw [h.2]; exact Or.inr (by ring)

/-- The level sequence, unfolded at an arbitrary successor index. -/
theorem dSeq_eq_succ (A : MooreAgent S) (q : S) (n : ℕ) (h : 0 < n) :
    dSeq A q n = dSeq A q (n - 1) + eps A (qSeq A q (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [dSeq_succ]
  simp only [Nat.succ_sub_one]

/-- The state sequence, unfolded at an arbitrary successor index. -/
theorem qSeq_eq_succ (A : MooreAgent S) (q : S) (n : ℕ) (h : 0 < n) :
    qSeq A q n = sigma A (qSeq A q (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [qSeq_succ]
  simp only [Nat.succ_sub_one]

/-- The level at time `t` is between `-t` and `t`. -/
theorem dSeq_bounds (A : MooreAgent S) (q : S) (t : ℕ) :
    -(t : ℤ) ≤ dSeq A q t ∧ dSeq A q t ≤ (t : ℤ) := by
  induction t with
  | zero => simp [dSeq_zero]
  | succ t ih =>
    rw [dSeq_succ]
    rcases eps_cases A (qSeq A q t) with h | h
    · rw [h.2]; constructor <;> omega
    · rw [h.2]; constructor <;> omega

/-- The level at time `t` is at most `t` in absolute value. -/
theorem dSeq_abs_le (A : MooreAgent S) (q : S) (t : ℕ) : |dSeq A q t| ≤ t := by
  have h := dSeq_bounds A q t
  rw [abs_le]
  exact ⟨h.1, h.2⟩

/-! ## The orbit of the states -/

/-- **The pigeonhole over the states** (the lemma `lemma2` of
`MobilityMatters.Theorems.TreesKnownN`, used by the report as its Lemma 2): either the
orbit of the states meets a halting state among its first `K` terms, or it is eventually
periodic with a tail `μ` and a period `p` with `μ + p ≤ K`. -/
theorem orbit_case {S : Type} [Fintype S] (A : MooreAgent S) (K : ℕ)
    (hK : Fintype.card S = K) (q : S) :
    (∃ i : ℕ, i < K ∧ MooreAgent.IsHalt A (qSeq A q i)) ∨
      (∃ μ p : ℕ, μ + p ≤ K ∧ 1 ≤ p ∧ qSeq A q (μ + p) = qSeq A q μ) := by
  have h := lemma2 (A := A) (F := sigma A) (σ := q) hK
  rcases h with ⟨i, hi, hP⟩ | ⟨μ, p, h1, h2, h3⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    rw [qSeq_eq_iterate]
    exact hP
  · refine Or.inr ⟨μ, p, h1, h2, ?_⟩
    rw [qSeq_eq_iterate, qSeq_eq_iterate]
    exact h3

/-- If the state sequence repeats at `μ` and `μ + p`, it is periodic with period `p` from
`μ` on. -/
theorem qSeq_periodic {A : MooreAgent S} {q : S} {μ p : ℕ}
    (h : qSeq A q (μ + p) = qSeq A q μ) :
    ∀ t, μ ≤ t → qSeq A q (t + p) = qSeq A q t := by
  have key : ∀ k : ℕ, qSeq A q (μ + k + p) = qSeq A q (μ + k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have h1 : μ + (k + 1) + p = (μ + k + p) + 1 := by omega
      have h2 : μ + (k + 1) = (μ + k) + 1 := by omega
      rw [h1, h2, qSeq_succ, qSeq_succ, ih]
  intro t ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk]
  exact key k

/-- The **drift** of the free walk: the change of the level over one period. -/
def drift (A : MooreAgent S) (q : S) (μ p : ℕ) : ℤ := dSeq A q (μ + p) - dSeq A q μ

/-- The level grows by the drift over one period, once the orbit is periodic. -/
theorem dSeq_periodic {A : MooreAgent S} {q : S} {μ p : ℕ}
    (h : qSeq A q (μ + p) = qSeq A q μ) :
    ∀ t, μ ≤ t → dSeq A q (t + p) = dSeq A q t + drift A q μ p := by
  have hstep : ∀ t, μ ≤ t → eps A (qSeq A q (t + p)) = eps A (qSeq A q t) := by
    intro t ht
    have h2 := qSeq_periodic h t ht
    rw [h2]
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases h0 : t = μ
    · subst h0
      rw [drift]
      ring
    · have h1 : μ ≤ t - 1 := by omega
      have hprev := ih (t - 1) (by omega) h1
      have h3 : t + p = (t - 1 + p) + 1 := by omega
      have h4 : dSeq A q (t + p) = dSeq A q (t - 1 + p) + eps A (qSeq A q (t - 1 + p)) := by
        rw [h3, dSeq_succ]
      have h5 : dSeq A q (t - 1 + p) = dSeq A q (t - 1) + drift A q μ p := hprev
      have h6 : dSeq A q t = dSeq A q (t - 1) + eps A (qSeq A q (t - 1)) := by
        rw [dSeq_eq_succ A q t (by omega)]
      have h7 : eps A (qSeq A q ((t - 1) + p)) = eps A (qSeq A q (t - 1)) := hstep (t - 1) h1
      rw [h4, h5, h6, h7]
      ring

/-- Every level of the walk, after the tail, is `dSeq (μ + r) + j Δ` on the strand `r`,
with `r < p` and `j ≥ 0`: this is the "Writing `t = mu + jp + r`" step of the report. -/
theorem dSeq_strand {A : MooreAgent S} {q : S} {μ p : ℕ} (hp : 0 < p)
    (h : qSeq A q (μ + p) = qSeq A q μ) :
    ∀ t, μ ≤ t → ∃ r : ℕ, r < p ∧ ∃ j : ℕ, t = μ + r + j * p ∧
      dSeq A q t = dSeq A q (μ + r) + (j : ℤ) * drift A q μ p := by
  intro t ht
  set j : ℕ := (t - μ) / p with hj
  set r : ℕ := (t - μ) % p with hr
  have hmod : r < p := Nat.mod_lt _ (by omega : 0 < p)
  have hdecomp : t - μ = p * j + r := by
    have h := Nat.div_add_mod (t - μ) p
    rw [← hj, ← hr] at h
    exact h.symm
  have ht' : t = μ + (p * j + r) := by
    have h2 : t - μ + μ = t := Nat.sub_add_cancel ht
    omega
  have hkey : dSeq A q (μ + j * p + r) = dSeq A q (μ + r) + (j : ℤ) * drift A q μ p := by
    induction j with
    | zero =>
      simp
    | succ j ih =>
      have h1 : μ + (j + 1) * p + r = (μ + j * p + r) + p := by
        rw [Nat.succ_mul]
        omega
      have h2 : dSeq A q ((μ + j * p + r) + p) = dSeq A q (μ + j * p + r) + drift A q μ p := by
        have h3 : μ ≤ μ + j * p + r := by omega
        exact dSeq_periodic h _ h3
      rw [h1, h2, ih]
      push_cast
      ring
  refine ⟨r, hmod, j, ?_, ?_⟩
  · rw [ht']
    ring
  · have h5 : μ + (p * j + r) = μ + j * p + r := by ring
    rw [ht', h5, hkey]

/-! ## (F1): the level stays on one side of the first period -/

/-- **(F1), the upper bound.**  If the drift is non-positive, the level never exceeds the
level of the first period on the same strand. -/
theorem level_bounded_above {A : MooreAgent S} {q : S} {μ p : ℕ} (hp : 0 < p)
    (h : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p ≤ 0) :
    ∀ t : ℕ, μ ≤ t → ∃ r : ℕ, r < p ∧ dSeq A q t ≤ dSeq A q (μ + r) := by
  intro t ht
  obtain ⟨r, hr, j, hj, hlev⟩ := dSeq_strand hp h t ht
  refine ⟨r, hr, ?_⟩
  rw [hlev]
  have h1 : (j : ℤ) * drift A q μ p ≤ 0 := by
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Nat.zero_le j)
    have h2 := mul_le_mul_of_nonneg_left hΔ hj0
    have h3 : (j : ℤ) * drift A q μ p = drift A q μ p * (j : ℤ) := by ring
    rw [h3] at h2
    linarith
  linarith

/-- **(F1), the lower bound.**  If the drift is non-negative, the level never falls below
the level of the first period on the same strand. -/
theorem level_bounded_below {A : MooreAgent S} {q : S} {μ p : ℕ} (hp : 0 < p)
    (h : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 ≤ drift A q μ p) :
    ∀ t : ℕ, μ ≤ t → ∃ r : ℕ, r < p ∧ dSeq A q (μ + r) ≤ dSeq A q t := by
  intro t ht
  obtain ⟨r, hr, j, hj, hlev⟩ := dSeq_strand hp h t ht
  refine ⟨r, hr, ?_⟩
  rw [hlev]
  have h1 : (0 : ℤ) ≤ (j : ℤ) * drift A q μ p := by
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Nat.zero_le j)
    exact Int.mul_nonneg_of_nonneg_or_nonpos (Or.inl ⟨hj0, hΔ⟩)
  linarith

/-- If the drift is non-positive, the level never exceeds `K - 1` (provided the tail and
the period fit in `K` states): the tip of the corridor, at the level `L - 1 ≥ K + 1`, is
out of reach. -/
theorem level_le {A : MooreAgent S} {q : S} {μ p : ℕ} (hp : 0 < p) (hK : μ + p ≤ K)
    (h : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p ≤ 0) :
    ∀ t : ℕ, dSeq A q t ≤ (K : ℤ) - 1 := by
  have hK1 : 1 ≤ K := by omega
  intro t
  by_cases ht : μ ≤ t
  · obtain ⟨r, hr, hle⟩ := level_bounded_above hp h hΔ t ht
    have h1 : dSeq A q (μ + r) ≤ (K : ℤ) - 1 := by
      have h3 := (dSeq_bounds A q (μ + r)).2
      have h4 : μ + r ≤ K - 1 := by omega
      omega
    linarith
  · have h3 := (dSeq_bounds A q t).2
    have h4 : t < μ := by omega
    have h5 : μ ≤ K := by omega
    omega

/-- If the drift is non-negative, the level never falls below `-(K - 1)`. -/
theorem level_ge {A : MooreAgent S} {q : S} {μ p : ℕ} (hp : 0 < p) (hK : μ + p ≤ K)
    (h : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 ≤ drift A q μ p) :
    ∀ t : ℕ, (1 - (K : ℤ)) ≤ dSeq A q t := by
  have hK1 : 1 ≤ K := by omega
  intro t
  by_cases ht : μ ≤ t
  · obtain ⟨r, hr, hle⟩ := level_bounded_below hp h hΔ t ht
    have h1 : (1 - (K : ℤ)) ≤ dSeq A q (μ + r) := by
      have h3 := (dSeq_bounds A q (μ + r)).1
      have h4 : μ + r ≤ K - 1 := by omega
      omega
    linarith
  · have h3 := (dSeq_bounds A q t).1
    have h4 : t < μ := by omega
    have h5 : μ ≤ K := by omega
    omega

end MobilityMatters.Theorems.TreesEveryN
