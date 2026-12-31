module

public import MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Even

@[expose] public section

/-!
# The model of the variant `line-pebbles` of the family `treasure-hunt` (hub task #835)

NOT GENERATED. A leaf module (coordinator ruling of 9 Dec 2026 on #835): the variant's source
model is `Assemble/GraphAgents/FiniteStateAgent.lean` (#785). The route of `line-pebbles` in
`VARIANT_MODELS` of `scripts/generate_models.py` and the binding of the generated rows are
coordinator work (patch text posted on #835). Until then the generated all-finite obligations
of `Formalization/Claims/TreasureHunt/LinePebbles.lean` stay unbound ("NO MODEL"); this file
does not bind them. The module lives outside the generated-output directory `Models/` (moved
from `Models/LinePebbles.lean`, coordinator ruling of 9 Dec 2026, as `AdviceModel.lean` for #834),
so that the generator may write `Models/LinePebbles.lean` and import it. `Solves` and
`hitCost_ne_none` are local: `FiniteStateAgent.lean` has no equivalent.

## The model ([Dobrev2026Pebbles] §2.1-2.2, LNCS pp. 256-257; contract of #892)

Axes: `dynamics = static`, `direction = undirected`, `graph-size = locally-finite` (the infinite
path `ℤ`), `agent-memory = finite` (`FSAgent K`, `K` states, independent of the treasure),
`markers = pebbles` (identical pebbles, at most one per cell, starting supply `k` given by
`hasSupply (some k)`, `none` = the unlimited bag of Thm 8), `topology = path`.
* Observations: the state, "a pebble lies here", "the bag is empty". The supply `k` is not an
  input of the controller.
* Scheduler: one deterministic agent, synchronous (`frun`).
* Admissible starts: the agent at `0`, empty tape, the treasure at any `z ∈ ℤ`.
* Goal: arrive at `z` (`hitCost`, the first arrival; `none` = missed).
* Resource measures: the moves `W(A,k,d) = max(H(A,k,d), H(A,k,-d))` (`worstHit`), the
  distance `d = |z|`, the number `K` of states and the supply `k`.

## Rows (statuses)

| Row | Lean name | Status |
|---|---|---|
| R1, Thm 5 upper (k = 2, `O(d²/K)`) | `thm5Upper` | STATED ONLY |
| L1, Thm 5 lower (k = 2, `Ω(d²/K)`) | `thm5Lower` | STATED ONLY |
| Thm 7 for each fixed `k ≥ 4` | `thm7Small`, `thm7Large`, `thm7` | STATED ONLY |
| R0, `O(d log d)` with `O(log log d)` pebbles | `r0Supply` | STATED ONLY |
| L0, Thm 8 (unlimited bag, `Ω(d log d)`) | `thm8Lower` | STATED ONLY |
| OPT time (tight `Θ(d log d)`) | `optTimeConditional` | STATED ONLY (CONDITIONAL: the lower half is Thm 8, unlimited bag only) |
| Thm 4 (`k < 2` impossible), OPT memory | `thm4Impossible` | STATED ONLY (proof omitted in the source) |
| OPEN (pebbles needed for `O(d log d)`) | none | text only |
| admitted world, solver vs failing algorithm | `solver_vs_failure` | PROVED |

Notes on the statements.
* Asymptotics are read with an eventual-in-`d` qualifier (`∃ d₀, ∀ d ≥ d₀`), with the constant
  outside the quantifier over controllers when the source's bound is uniform (Thm 5: `Θ(d²/K)`
  with a universal constant). `log` is `Nat.log 2` (the floor), which changes only constants
  for `d ≥ 2`.
* Thm 5: the construction displayed in the proof needs `K - 2 ≥ 2` and even, kept as `4 ≤ K`
  and `Even K`; the theorem is stated for every `K` in the paper, the restriction is the
  construction's own.
* Thm 7: the ratio `W/d = O(d^{1/(k-2)})` is written without reals as
  `W^{k-2} ≤ C^{k-2} d^{k-1}`; for `k ≥ 11`, `W/d = O(10^r d^{1/4^r})`, `r = ⌊k/5⌋`, as
  `W^{4^r} ≤ (C·10^r)^{4^r} d^{4^r+1}`. The exponent is `1/4^r`, not the survey's `1/(4r)`
  (contract of #892: "each level of recursion reduces k by 5 and log d by a factor of 4", p.266;
  the correction is in the survey-data batch). Constants are per fixed `k` ("for fixed k").
* R0 is a corollary in which the supply grows with `d` against one fixed controller: one `A`, a
  supply schedule `k(d) ≤ C(log log d + 1)`, and `W(A, k(d), d) ≤ C d log d` for every `d ≥ 2`.
  The record of #892 notes a concern about the overhead of Lemma 6 (`(log d)^{1.66}`), a
  recorded remark, not a claimed error; R0 stays at the paper's word.
* Thm 8 is stated with `hasSupply none`. The survey's "no number of pebbles gives fewer steps"
  transfers to a fixed finite `k` by simulation (argued in #892, not formalised here), not to a
  supply growing with `d`.
* Thm 4, OPT memory and OPEN have their proofs omitted or are open in the source.

## What is proved

`rightAgent` (one state, never writes, moves right) reaches `d ≥ 0` in exactly `d` moves with any
supply and never reaches `-1` (`rightAgent_hit`, `rightAgent_miss`), so it does not solve the
problem with any supply. `sweepAgent` (two states) marks every new cell and turns there; with the
unlimited bag (the world of Thm 8) the marked cells form an interval that grows by one on
alternating sides, so it reaches every `z ∈ ℤ` (`sweep_solves`). Both run in the same admitted
world (start `0`, empty tape). This distinguishes a solver from a failing algorithm; it is not
any of the source's theorems.
-/

namespace MobilityMatters.Survey.TreasureHunt.Models.LinePebbles

open MobilityMatters.Assemble.GraphAgents.FiniteStateAgent

variable {K : ℕ}

/-- The controller finds the treasure wherever it lies. -/
def Solves (A : FSAgent K) (k : Option ℕ) : Prop := ∀ z : ℤ, hitCost A k z ≠ none

/-! ## The rows of the source (STATED ONLY) -/

/-- **R1, Thm 5, upper bound** (p. 267-268): with two pebbles, for every even `K ≥ 4` a `K`-state
controller solves the problem with `W ≤ C d²/K` for all large `d`, `C` universal. -/
def thm5Upper : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, 4 ≤ K → Even K → ∃ A : FSAgent K, Solves A (some 2) ∧
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ T, worstHit A (some 2) d = some T ∧ T * K ≤ C * d ^ 2

/-- **L1, Thm 5, lower bound** (p. 267-268): every `K`-state controller that solves the problem
with two pebbles has `W ≥ d²/(cK)` for all large `d`, `c` universal. -/
def thm5Lower : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (K : ℕ) (A : FSAgent K), Solves A (some 2) →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T, worstHit A (some 2) d = some T → d ^ 2 ≤ c * K * T

/-- **Thm 7, `4 ≤ k ≤ 10`** (p. 268), for a fixed `k`: `W/d = O(d^{1/(k-2)})`. -/
def thm7Small (k : ℕ) : Prop :=
  ∃ (K : ℕ) (A : FSAgent K), Solves A (some k) ∧ ∃ C d₀ : ℕ, ∀ d ≥ d₀,
    ∃ T, worstHit A (some k) d = some T ∧ T ^ (k - 2) ≤ C ^ (k - 2) * d ^ (k - 1)

/-- **Thm 7, `k ≥ 11`** (p. 268), for a fixed `k`, `r = ⌊k/5⌋`: `W/d = O(10^r d^{1/4^r})`. -/
def thm7Large (k : ℕ) : Prop :=
  ∃ (K : ℕ) (A : FSAgent K), Solves A (some k) ∧ ∃ C d₀ : ℕ, ∀ d ≥ d₀,
    ∃ T, worstHit A (some k) d = some T ∧
      T ^ (4 ^ (k / 5)) ≤ (C * 10 ^ (k / 5)) ^ (4 ^ (k / 5)) * d ^ (4 ^ (k / 5) + 1)

/-- **Thm 7** (p. 268), both ranges. -/
def thm7 : Prop := (∀ k, 4 ≤ k → k ≤ 10 → thm7Small k) ∧ (∀ k, 11 ≤ k → thm7Large k)

/-- **R0** (abstract p. 253; p. 255; Thm 2 p. 266; after Thm 7 p. 268): one finite controller and
a supply schedule `k(d) = O(log log d)` give `W = O(d log d)`. -/
def r0Supply : Prop :=
  ∃ (C K : ℕ) (A : FSAgent K) (k : ℕ → ℕ),
    (∀ d, k d ≤ C * (Nat.log 2 (Nat.log 2 d) + 1)) ∧
    ∀ d, 2 ≤ d → ∃ T, worstHit A (some (k d)) d = some T ∧ T ≤ C * d * Nat.log 2 d

/-- **L0, Thm 8** (p. 268, proof omitted): with an unlimited bag every finite controller that
solves the problem has `W ≥ (d log d)/c` for all large `d`. -/
def thm8Lower : Prop :=
  ∀ (K : ℕ) (A : FSAgent K), Solves A none →
    ∃ c : ℕ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T, worstHit A none d = some T →
      d * Nat.log 2 d ≤ c * T

/-- **OPT time** (CONDITIONAL): the upper half is R0, the lower half is Thm 8, which the source
proves (proof omitted) for an unlimited bag only. -/
def optTimeConditional : Prop := r0Supply ∧ thm8Lower

/-- **Thm 4** (p. 267, proof omitted): with fewer than two pebbles no finite controller solves
the problem. -/
def thm4Impossible : Prop :=
  ∀ (K : ℕ) (A : FSAgent K) (k : ℕ), k < 2 → ¬ Solves A (some k)

/-! ## Facts of the measure -/

/-- If the run of `A` with supply `k` is at `z` at some time `t`, then the first-hit cost `hitCost A k z` is defined (not `none`). -/
theorem hitCost_ne_none {A : FSAgent K} {k : Option ℕ} {z : ℤ}
    (h : ∃ t, (frun A k t).pos = z) : hitCost A k z ≠ none := by
  unfold hitCost firstHit
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Option.some_ne_none _

/-- A solver has a finite worst cost at every distance. -/
theorem worstHit_of_solves {A : FSAgent K} {k : Option ℕ} (h : Solves A k) (d : ℕ) :
    ∃ T, worstHit A k d = some T := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h d)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (h (-(d : ℤ)))
  unfold worstHit
  rw [ha, hb]
  exact ⟨_, rfl⟩

/-! ## A failing algorithm -/

/-- One state; never writes, never halts, always moves right. -/
def rightAgent : FSAgent 1 := ⟨0, fun _ _ _ => ⟨0, false, true, false⟩⟩

/-- After `t` steps, `rightAgent` with any supply `k` is at position `(t : ℤ)` in state `0`, with an empty tape and not halted: it moves one cell right each step and never writes. -/
theorem rightAgent_run (k : Option ℕ) (t : ℕ) :
    frun rightAgent k t = ⟨(t : ℤ), 0, ∅, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show frun rightAgent k (t + 1) = fstep rightAgent k (frun rightAgent k t) from rfl, ih]
    simp [fstep, fact, srcOut, newTape, rightAgent]

/-- The cost is the number of moves, which is the distance, on the side it sweeps. -/
theorem rightAgent_hit (k : Option ℕ) (d : ℕ) : hitCost rightAgent k (d : ℤ) = some d := by
  rw [hitCost, firstHit_eq_some_iff]
  refine ⟨by simp [rightAgent_run], fun t ht => ?_⟩
  simp [rightAgent_run]; omega

/-- It never reaches `-1`, with any supply. -/
theorem rightAgent_miss (k : Option ℕ) : hitCost rightAgent k (-1) = none := by
  unfold hitCost firstHit
  rw [dite_eq_right_of_eq_false (eq_false _)]
  rintro ⟨t, ht⟩
  simp [rightAgent_run] at ht

/-- For every supply `k`, `rightAgent` does not solve the problem: it never reaches `-1`, so `Solves rightAgent k` is false. -/
theorem rightAgent_fails (k : Option ℕ) : ¬ Solves rightAgent k :=
  fun h => h (-1) (rightAgent_miss k)

/-! ## A solver with the unlimited bag -/

/-- State `0` sweeps right, state `1` sweeps left, over marked cells; on an unmarked cell the
agent marks it and turns. -/
def sweepAgent : FSAgent 2 :=
  ⟨0, fun s m _ => if m then ⟨s, true, decide (s = 0), false⟩
    else ⟨if s = 0 then 1 else 0, true, decide (s ≠ 0), false⟩⟩

/-- In state `0` (sweeping right) at a marked cell `p ∈ T`, one step of `sweepAgent` with the unlimited bag moves to `p + 1`, keeping state `0` and the tape `T` unchanged and not halting. -/
theorem sweep_R_mem {p : ℤ} {T : Finset ℤ} (h : p ∈ T) :
    fstep sweepAgent none ⟨p, 0, T, false⟩ = ⟨p + 1, 0, T, false⟩ := by
  simp [fstep, fact, srcOut, newTape, hasSupply, sweepAgent, h]

/-- In state `0` (sweeping right) at an unmarked cell `p ∉ T`, one step of `sweepAgent` with the unlimited bag marks `p` (tape `insert p T`), turns to state `1` (sweeping left), moves to `p - 1`, and does not halt. -/
theorem sweep_R_not {p : ℤ} {T : Finset ℤ} (h : p ∉ T) :
    fstep sweepAgent none ⟨p, 0, T, false⟩ = ⟨p - 1, 1, insert p T, false⟩ := by
  simp [fstep, fact, srcOut, newTape, hasSupply, sweepAgent, h]

/-- In state `1` (sweeping left) at a marked cell `p ∈ T`, one step of `sweepAgent` with the unlimited bag moves to `p - 1`, keeping state `1` and the tape `T` unchanged and not halting. -/
theorem sweep_L_mem {p : ℤ} {T : Finset ℤ} (h : p ∈ T) :
    fstep sweepAgent none ⟨p, 1, T, false⟩ = ⟨p - 1, 1, T, false⟩ := by
  simp [fstep, fact, srcOut, newTape, hasSupply, sweepAgent, h]

/-- In state `1` (sweeping left) at an unmarked cell `p ∉ T`, one step of `sweepAgent` with the unlimited bag marks `p` (tape `insert p T`), turns to state `0` (sweeping right), moves to `p + 1`, and does not halt. -/
theorem sweep_L_not {p : ℤ} {T : Finset ℤ} (h : p ∉ T) :
    fstep sweepAgent none ⟨p, 1, T, false⟩ = ⟨p + 1, 0, insert p T, false⟩ := by
  simp [fstep, fact, srcOut, newTape, hasSupply, sweepAgent, h]

/-- A configuration of the sweep run. -/
def Reach (c : FConf 2) : Prop := ∃ t, frun sweepAgent none t = c

/-- Reachability under `sweepAgent` with the unlimited bag is preserved by one `fstep`: a successor of a reachable configuration is reachable. -/
theorem reach_step {c : FConf 2} (h : Reach c) : Reach (fstep sweepAgent none c) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by rw [← ht]; rfl⟩

/-- Reachability of a non-halted `sweepAgent` configuration is unchanged by rewriting its position `x` to `y` and its tape `T` to `T'` along equalities `hx : x = y` and `hT : T = T'`; the state `s` is unchanged. -/
theorem reach_congr {x y : ℤ} {s : Fin 2} {T T' : Finset ℤ} (h : Reach ⟨x, s, T, false⟩)
    (hx : x = y) (hT : T = T') : Reach ⟨y, s, T', false⟩ := by
  subst hx hT; exact h

/-- From a reachable configuration at `p` in state `0` with tape `T`, if the next `m` cells `p + i` (`i < m`) are all marked in `T`, then the run reaches `p + m` in state `0` with the same tape `T`, moving right through marked cells only. -/
theorem sweep_right {T : Finset ℤ} (m : ℕ) : ∀ p : ℤ, Reach ⟨p, 0, T, false⟩ →
    (∀ i : ℕ, i < m → p + i ∈ T) → Reach ⟨p + m, 0, T, false⟩ := by
  induction m with
  | zero => intro p h _; exact reach_congr h (by simp) rfl
  | succ m ih =>
    intro p h hm
    have h1 := reach_step h
    rw [sweep_R_mem (by simpa using hm 0 (Nat.succ_pos m))] at h1
    have := ih (p + 1) h1 (fun i hi => by
      have := hm (i + 1) (by omega); push_cast at this; rwa [add_assoc, add_comm 1])
    exact reach_congr this (by push_cast; ring) rfl

/-- From a reachable configuration at `p` in state `1` with tape `T`, if the next `m` cells `p - i` (`i < m`) are all marked in `T`, then the run reaches `p - m` in state `1` with the same tape `T`, moving left through marked cells only. -/
theorem sweep_left {T : Finset ℤ} (m : ℕ) : ∀ p : ℤ, Reach ⟨p, 1, T, false⟩ →
    (∀ i : ℕ, i < m → p - i ∈ T) → Reach ⟨p - m, 1, T, false⟩ := by
  induction m with
  | zero => intro p h _; exact reach_congr h (by simp) rfl
  | succ m ih =>
    intro p h hm
    have h1 := reach_step h
    rw [sweep_L_mem (by simpa using hm 0 (Nat.succ_pos m))] at h1
    have := ih (p - 1) h1 (fun i hi => by
      have := hm (i + 1) (by omega); push_cast at this
      rwa [show p - 1 - (i : ℤ) = p - ((i : ℤ) + 1) by ring])
    exact reach_congr this (by push_cast; ring) rfl

/-- One phase: the marked interval `[a, b]` grows to `[a - 1, b + 1]`. -/
theorem phase {a b : ℤ} (hab : a ≤ b + 1) (h : Reach ⟨b + 1, 0, Finset.Icc a b, false⟩) :
    Reach ⟨a - 1, 1, Finset.Icc a (b + 1), false⟩ ∧
    Reach ⟨b + 2, 0, Finset.Icc (a - 1) (b + 1), false⟩ := by
  have h1 : Reach ⟨b, 1, Finset.Icc a (b + 1), false⟩ := by
    have := reach_step h
    rw [sweep_R_not (by simp only [Finset.mem_Icc]; omega)] at this
    refine reach_congr this (by ring) ?_
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Reach ⟨a - 1, 1, Finset.Icc a (b + 1), false⟩ := by
    have := sweep_left (b - a + 1).toNat b h1 (fun i hi => by
      simp only [Finset.mem_Icc]; omega)
    exact reach_congr this (by omega) rfl
  refine ⟨h2, ?_⟩
  have h3 : Reach ⟨a, 0, Finset.Icc (a - 1) (b + 1), false⟩ := by
    have := reach_step h2
    rw [sweep_L_not (by simp only [Finset.mem_Icc]; omega)] at this
    refine reach_congr this (by ring) ?_
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have := sweep_right (b + 2 - a).toNat a h3 (fun i hi => by
    simp only [Finset.mem_Icc]; omega)
  exact reach_congr this (by omega) rfl

/-- After `n` phases, `sweepAgent` with the unlimited bag reaches position `(n : ℤ)` in state `0`, not halted, with exactly the cells `Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)` marked. -/
theorem sweep_phase (n : ℕ) : Reach ⟨(n : ℤ), 0, Finset.Icc (-(n : ℤ)) (n - 1), false⟩ := by
  induction n with
  | zero =>
    have h0 : Reach ⟨0, 0, ∅, false⟩ := ⟨0, rfl⟩
    exact reach_congr h0 (by simp) (Finset.Icc_eq_empty (by norm_num)).symm
  | succ n ih =>
    have := (phase (a := -(n : ℤ)) (b := (n : ℤ) - 1) (by omega)
      (reach_congr ih (by ring) rfl)).2
    exact reach_congr this (by push_cast; ring) (by congr 1 <;> push_cast <;> ring)

/-- With the unlimited bag the sweep agent reaches every cell. -/
theorem sweep_solves : Solves sweepAgent none := by
  intro z
  apply hitCost_ne_none
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨t, ht⟩ := sweep_phase z.toNat
    exact ⟨t, by rw [ht]; show ((z.toNat : ℕ) : ℤ) = z; omega⟩
  · obtain ⟨t, ht⟩ := (phase (a := -(((-z - 1).toNat : ℕ) : ℤ))
      (b := (((-z - 1).toNat : ℕ) : ℤ) - 1) (by omega)
      (reach_congr (sweep_phase (-z - 1).toNat) (by ring) rfl)).1
    exact ⟨t, by rw [ht]; show -((((-z - 1).toNat : ℕ) : ℤ)) - 1 = z; omega⟩

/-- **Solver vs failing algorithm** in the same admitted world (start `0`, empty tape): the
sweep agent with the unlimited bag reaches every treasure, with a finite worst cost at every
distance; the right-walker fails with every supply. -/
theorem solver_vs_failure :
    Solves sweepAgent none ∧ (∀ d : ℕ, ∃ T, worstHit sweepAgent none d = some T) ∧
    ∀ k : Option ℕ, ¬ Solves rightAgent k :=
  ⟨sweep_solves, worstHit_of_solves sweep_solves, rightAgent_fails⟩

end MobilityMatters.Survey.TreasureHunt.Models.LinePebbles
