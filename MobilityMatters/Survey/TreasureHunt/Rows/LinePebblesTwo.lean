module

public import MobilityMatters.Survey.TreasureHunt.LinePebblesModel
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Two pebbles on the line: [Dobrev2026Pebbles] Theorems 4 and 5 (hub task #6470)

Proofs over the accepted hand-written model `Survey/TreasureHunt/LinePebblesModel.lean`. No statement
is changed.

| Source | Lean name | Status |
|---|---|---|
| Thm 4 (p. 267; proof omitted in the source): fewer than two pebbles do not suffice | `thm4Impossible_holds : thm4Impossible` | PROVED (own proof) |
| Thm 5, upper bound (pp. 267-268): `W ≤ C d²/K` for two pebbles and large `d` | `thm5Upper_holds : thm5Upper` | PROVED for even `K ≥ 4`, `C = 152` |
| Thm 5, lower bound (pp. 267-268): `W ≥ d²/(cK)` for every solver and large `d` | `thm5Lower_holds : thm5Lower` | PROVED, `c = 64` |

## Proofs

* **Theorem 4.** With at most one pebble call a configuration tight if the pebble is carried or the
  agent stands on it. There are at most `4K` classes of tight configurations up to translation. Either
  one repeats, or the agent leaves the pebble for good and then its observations are constant
  (`dich`). In both cases the positions are eventually periodic with a drift, so one side of the line
  is explored only up to a bound (`not_solves_of_ep`).
* **Theorem 5, upper bound.** `twoAgent` is the agent of the source: two states travel between the
  pebbles, `m = (K-2)/2` states carry each pebble `m` cells outwards. After `n` rounds the pebbles are
  at `-1 - mn` and `mn`, at cost at most `2 + 9mn²` (`rounds`).
* **Theorem 5, lower bound.** A solver is in a tight configuration (on a pebble, all pebbles within a
  constant `L`) only finitely often (`tight_finite`). Afterwards the run from one pebble to the other,
  a phase, is the run with supply one in which the far pebble is erased (`couple`, `phase_next`). In a
  phase the pebble that the agent leaves moves by at most `4K` cells, and the phase costs at least the
  gap. The last `⌊d/(16K)⌋` phases before the visit of `d` each cost at least `d/2` (`numeric`).

## Declared deviations

* The source's restriction of the construction to even `K - 2 ≥ 2` is kept in the statement
  `thm5Upper` of the model file, and both bounds hold for all large `d`, with `d₀` depending on the
  controller.
* Our lower-bound proof makes explicit a step that the source leaves implicit. The source says that
  the right pebble is near the right border when that border is expanded. The count also needs the left
  pebble to stay on its side, so that the gap is linear in `d`. `left_bdd` proves this: the phases are
  eventually periodic in the state, the side and the gap modulo the product of the drifts.
* The source allows the pebble to move by at most `s` cells per phase; we prove `4K`, which changes
  only the constant.
-/

namespace MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesTwo

open MobilityMatters.Assemble.GraphAgents.FiniteStateAgent
open MobilityMatters.Survey.TreasureHunt.Models.LinePebbles

variable {K : ℕ}

/-! ## Runs from an arbitrary configuration, and translations -/

/-- The run of `A` with supply `k` from the configuration `c`. -/
def run (A : FSAgent K) (k : ℕ) (c : FConf K) : ℕ → FConf K
  | 0 => c
  | n + 1 => fstep A (some k) (run A k c n)

/-- One more round of `run`: the run of `A` with supply `k` from `c` for `n + 1`
rounds is one `fstep A (some k)` applied to the run for `n` rounds. This is the
defining clause of `run` at a successor, so it holds definitionally. -/
theorem run_succ (A : FSAgent K) (k : ℕ) (c : FConf K) (n : ℕ) :
    run A k c (n + 1) = fstep A (some k) (run A k c n) := rfl

/-- Splitting a `run` at `m`: `m + n` rounds of `A` with supply `k` from `c`
are first `m` rounds from `c`, then `n` rounds from the intermediate
configuration `run A k c m`. No side hypothesis is needed. -/
theorem run_add (A : FSAgent K) (k : ℕ) (c : FConf K) (m n : ℕ) :
    run A k c (m + n) = run A k (run A k c m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, run_succ, run_succ, ih]

/-- The source run is the run from the source start. -/
theorem frun_eq (A : FSAgent K) (k t : ℕ) : frun A (some k) t = run A k (finit A) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ← ih]; rfl

/-- Splitting a source `frun`: `m + n` rounds of `A` with supply `some k` from
the source start are `n` rounds, with the same supply `k`, from the
configuration `frun A (some k) m` reached after `m` rounds. This follows from
`frun_eq` and `run_add`. -/
theorem frun_add (A : FSAgent K) (k m n : ℕ) :
    frun A (some k) (m + n) = run A k (frun A (some k) m) n := by
  rw [frun_eq, frun_eq, run_add]

/-- Extensionality for `FConf`: configurations `c` and `d` are equal when they
agree on every field — `h1` on `pos`, `h2` on `state`, `h3` on `tape` and `h4`
on `halted`. -/
theorem confExt {c d : FConf K} (h1 : c.pos = d.pos) (h2 : c.state = d.state)
    (h3 : c.tape = d.tape) (h4 : c.halted = d.halted) : c = d := by
  cases c; cases d; simp_all

/-- The agent moves by at most one cell in a round. -/
theorem fstep_pos (A : FSAgent K) (k : Option ℕ) (c : FConf K) :
    c.pos - 1 ≤ (fstep A k c).pos ∧ (fstep A k c).pos ≤ c.pos + 1 := by
  unfold fstep fact
  split
  · omega
  · dsimp only; split
    · omega
    · split <;> omega

/-- The position after `n` rounds is within `n` cells of the starting position:
`c.pos - n ≤ (run A k c n).pos ≤ c.pos + n`. This is the induction on `n` of
the one-cell-per-round bound `fstep_pos` for a single step. -/
theorem run_pos (A : FSAgent K) (k : ℕ) (c : FConf K) (n : ℕ) :
    c.pos - n ≤ (run A k c n).pos ∧ (run A k c n).pos ≤ c.pos + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have := fstep_pos A (some k) (run A k c n)
    rw [run_succ]; push_cast; omega

/-- The tape translated by `v`. -/
def sh (v : ℤ) (T : Finset ℤ) : Finset ℤ := T.map (addRightEmbedding v)

/-- Membership in a translated tape: `x` lies in `sh v T`, the tape `T`
translated by `v` via `addRightEmbedding v`, exactly when `x - v` lies in
`T`. -/
theorem mem_sh {v x : ℤ} {T : Finset ℤ} : x ∈ sh v T ↔ x - v ∈ T := by
  simp only [sh, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨_, h, by ring⟩

/-- The configuration translated by `v`. -/
def shift (v : ℤ) (c : FConf K) : FConf K := ⟨c.pos + v, c.state, sh v c.tape, c.halted⟩

/-- One step commutes with translation by `v`: stepping `A` with supply
`some k` from the translated configuration `shift v c` gives the translation
by `v` of stepping from `c`. Translation preserves whether `pos` is in the
`tape` and the value of `hasSupply (some k)`, and it leaves `state` and
`halted` unchanged. -/
theorem fstep_shift (A : FSAgent K) (k : ℕ) (v : ℤ) (c : FConf K) :
    fstep A (some k) (shift v c) = shift v (fstep A (some k) c) := by
  have hm : (shift v c).pos ∈ (shift v c).tape ↔ c.pos ∈ c.tape := by simp [shift, mem_sh]
  have hs : hasSupply (some k) (shift v c).tape = hasSupply (some k) c.tape := by
    simp [shift, hasSupply, sh]
  have ho : srcOut A (some k) (shift v c) = srcOut A (some k) c := by
    unfold srcOut; rw [hs, decide_eq_decide.mpr hm]; rfl
  cases hc : c.halted
  · rw [fstep_of_active A _ hc, fstep_of_active A _ (show (shift v c).halted = false from hc)]
    refine confExt ?_ ?_ ?_ ?_
    · simp only [fact, ho]
      simp only [shift]
      split
      · rfl
      · split <;> ring
    · simp only [fact, ho]; rfl
    · ext x
      simp only [fact, ho, newTape, hs]
      simp only [shift, mem_sh]
      split
      · split
        · simp only [Finset.mem_insert, mem_sh, sub_eq_iff_eq_add]
        · simp only [mem_sh]
      · simp only [Finset.mem_erase, mem_sh, ne_eq, sub_eq_iff_eq_add]
    · simp only [fact, ho]; rfl
  · rw [fstep_of_halted A _ hc, fstep_of_halted A _ (show (shift v c).halted = true from hc)]

/-- Running commutes with translation by `v`: `n` rounds of `A` with supply
`k` from the translated configuration `shift v c` equal the translation by
`v` of the `n` rounds from `c`. This is the induction on `n` of `fstep_shift`. -/
theorem run_shift (A : FSAgent K) (k : ℕ) (v : ℤ) (c : FConf K) (n : ℕ) :
    run A k (shift v c) n = shift v (run A k c n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, fstep_shift, run_succ]

/-- A repeated configuration up to translation propagates: if the hypothesis
`h` says the run of `A` with supply `k` from `c` at round `j` is the
translation by `v` of its configuration at round `i`, then for every further
number `n` of rounds the run at `j + n` is the translation by `v` of the run
at `i + n`. No order hypothesis on `i` and `j` is needed. -/
theorem run_repeat {A : FSAgent K} {k : ℕ} {c : FConf K} {i j : ℕ} {v : ℤ}
    (h : run A k c j = shift v (run A k c i)) (n : ℕ) :
    run A k c (j + n) = shift v (run A k c (i + n)) := by
  rw [run_add, h, run_shift, ← run_add]

/-! ## Eventually periodic positions -/

/-- Positions and states are periodic from some round on, up to a drift. -/
def EP (r : ℕ → FConf K) : Prop :=
  ∃ (N M : ℕ) (v : ℤ), 0 < M ∧ ∀ n ≥ N, (r (n + M)).pos = (r n).pos + v ∧
    (r (n + M)).state = (r n).state

/-- Every finite prefix of a sequence `p : ℕ → ℤ` is bounded: for the bound
`n` there is a natural `B` such that every `m < n` satisfies
`-(B : ℤ) ≤ p m ∧ p m ≤ B`. -/
theorem prefix_bdd (p : ℕ → ℤ) (n : ℕ) : ∃ B : ℕ, ∀ m < n, -(B : ℤ) ≤ p m ∧ p m ≤ B := by
  induction n with
  | zero => exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    have h1 := neg_abs_le (p n)
    have h2 := le_abs_self (p n)
    refine ⟨B + (p n).natAbs, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · have := hB m h; push_cast; omega
    · push_cast; omega

/-- An eventually arithmetic-progression sequence with non-negative drift is
bounded below. Under `hM : 0 < M`, the step law `h : p (n + M) = p n + v` for
all `n ≥ N`, and `hv : 0 ≤ v`, there is a natural `B` with `-(B : ℤ) ≤ p n`
for every `n`. The values reduce modulo `M` to the finite prefix below
`N + M`, bounded by `prefix_bdd`. -/
theorem seq_lb {p : ℕ → ℤ} {N M : ℕ} {v : ℤ} (hM : 0 < M)
    (h : ∀ n ≥ N, p (n + M) = p n + v) (hv : 0 ≤ v) : ∃ B : ℕ, ∀ n, -(B : ℤ) ≤ p n := by
  obtain ⟨B, hB⟩ := prefix_bdd p (N + M)
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < N + M
    · exact (hB n hn).1
    · have h1 := h (n - M) (by omega)
      rw [show n - M + M = n by omega] at h1
      have := ih (n - M) (by omega)
      omega

/-- An eventually arithmetic-progression sequence with non-positive drift is
bounded above. Under `hM : 0 < M`, the step law `h : p (n + M) = p n + v` for
all `n ≥ N`, and `hv : v ≤ 0`, there is a natural `B` with `p n ≤ B` for
every `n`. This is `seq_lb` applied to `-p` with drift `-v`. -/
theorem seq_ub {p : ℕ → ℤ} {N M : ℕ} {v : ℤ} (hM : 0 < M)
    (h : ∀ n ≥ N, p (n + M) = p n + v) (hv : v ≤ 0) : ∃ B : ℕ, ∀ n, p n ≤ B := by
  obtain ⟨B, hB⟩ := seq_lb (p := fun n => - p n) (v := -v) hM
    (fun n hn => by rw [h n hn]; ring) (by omega)
  exact ⟨B, fun n => by have := hB n; omega⟩

/-- A solver visits every cell. -/
theorem solves_hits {A : FSAgent K} {k : Option ℕ} (h : Solves A k) (z : ℤ) :
    ∃ t, (frun A k t).pos = z := by
  by_contra hc
  exact h z (by rw [hitCost, firstHit, dite_eq_right_of_eq_false (eq_false hc)])

/-- An agent with eventually periodic positions misses a whole side. -/
theorem not_solves_of_ep {A : FSAgent K} {k : Option ℕ} (h : EP (frun A k)) : ¬ Solves A k := by
  intro hs
  obtain ⟨N, M, v, hM, hp⟩ := h
  rcases le_total 0 v with hv | hv
  · obtain ⟨B, hB⟩ := seq_lb (p := fun n => (frun A k n).pos) hM (fun n hn => (hp n hn).1) hv
    obtain ⟨t, ht⟩ := solves_hits hs (-(B : ℤ) - 1)
    have := hB t; omega
  · obtain ⟨B, hB⟩ := seq_ub (p := fun n => (frun A k n).pos) hM (fun n hn => (hp n hn).1) hv
    obtain ⟨t, ht⟩ := solves_hits hs ((B : ℤ) + 1)
    have := hB t; omega

/-- A repeat up to translation gives eventual periodicity. If `hij : i < j` and
`h` says the run of `A` with supply `k` from `c` at round `j` is the translation
by `v` of its configuration at round `i`, then `EP (run A k c)` holds with
preperiod `i`, period `j - i` and drift `v`: `run_repeat` propagates the repeat
to every later round. -/
theorem ep_of_repeat {A : FSAgent K} {k : ℕ} {c : FConf K} {i j : ℕ} {v : ℤ} (hij : i < j)
    (h : run A k c j = shift v (run A k c i)) : EP (run A k c) := by
  refine ⟨i, j - i, v, by omega, fun n hn => ?_⟩
  have := run_repeat h (n - i)
  rw [show j + (n - i) = n + (j - i) by omega, show i + (n - i) = n by omega] at this
  rw [this]; exact ⟨rfl, rfl⟩

/-- If from some round on the tape is constant and the agent is never on a pebble, then the
observations are constant and the positions are eventually periodic. -/
theorem ep_of_fixed {A : FSAgent K} {k : ℕ} {c : FConf K} {N : ℕ} {T : Finset ℤ}
    (h : ∀ n ≥ N, (run A k c n).tape = T ∧ (run A k c n).pos ∉ T) : EP (run A k c) := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => ((run A k c (N + n)).state, (run A k c (N + n)).halted))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have key : ∀ n, (run A k c (N + b + n)).state = (run A k c (N + a + n)).state ∧
      (run A k c (N + b + n)).halted = (run A k c (N + a + n)).halted ∧
      (run A k c (N + b + n)).pos = (run A k c (N + a + n)).pos +
        ((run A k c (N + b)).pos - (run A k c (N + a)).pos) := by
    intro n
    induction n with
    | zero => exact ⟨h1.symm, h2.symm, by simp⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      obtain ⟨t1, p1⟩ := h (N + b + n) (by omega)
      obtain ⟨t2, p2⟩ := h (N + a + n) (by omega)
      rw [← add_assoc, ← add_assoc, run_succ, run_succ]
      have ho : srcOut A (some k) (run A k c (N + b + n)) =
          srcOut A (some k) (run A k c (N + a + n)) := by
        unfold srcOut; rw [t1, t2, i1]; simp [p1, p2]
      cases hh : (run A k c (N + a + n)).halted
      · rw [fstep_of_active A _ hh, fstep_of_active A _ (i2.trans hh)]
        simp only [fact, ho, true_and]
        split
        · exact i3
        · split <;> omega
      · rw [fstep_of_halted A _ hh, fstep_of_halted A _ (i2.trans hh)]
        exact ⟨i1, i2, i3⟩
  refine ⟨N + a, b - a, (run A k c (N + b)).pos - (run A k c (N + a)).pos, by omega,
    fun n hn => ?_⟩
  have := key (n - (N + a))
  rw [show N + b + (n - (N + a)) = n + (b - a) by omega,
    show N + a + (n - (N + a)) = n by omega] at this
  exact ⟨this.2.2, this.1⟩

/-! ## One pebble: tight configurations -/

/-- With supply `1`: the pebble is carried, or the agent stands on it. -/
def Tight1 (c : FConf K) : Prop := c.tape = ∅ ∨ c.pos ∈ c.tape

/-- The class of a tight configuration up to translation. -/
def cl (c : FConf K) : Fin K × Bool × Bool := (c.state, c.halted, decide (c.tape = ∅))

/-- Tight configurations with the same class differ only by translation. If
`hc` and `hd` say `c` and `d` are `Tight1`, `h1` and `h2` bound both tapes by
one pebble, and `h : cl c = cl d` — the same `state`, `halted` and tape
emptiness — then `d` is `c` translated by `d.pos - c.pos`: at most one pebble
and tightness force the tape to be empty or the single cell `pos`. -/
theorem tight_shift {c d : FConf K} (hc : Tight1 c) (hd : Tight1 d) (h1 : c.tape.card ≤ 1)
    (h2 : d.tape.card ≤ 1) (h : cl c = cl d) : d = shift (d.pos - c.pos) c := by
  simp only [cl, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨hs, hh, ht⟩ := h
  refine confExt (by simp [shift]) hs.symm ?_ hh.symm
  rcases hc with hc | hc
  · rw [ht.mp hc]; simp [shift, sh, hc]
  · have hd' : d.pos ∈ d.tape := by
      rcases hd with hd | hd
      · rw [ht.mpr hd] at hc; simp at hc
      · exact hd
    ext x
    simp only [shift, mem_sh]
    constructor
    · intro hx
      rw [Finset.card_le_one.mp h2 x hx _ hd']; simpa using hc
    · intro hx
      have := Finset.card_le_one.mp h1 _ hx _ hc
      rw [show x = d.pos by omega]; exact hd'

/-- Where the pebble is: on its cell, or with the agent. -/
def hold (c : FConf K) : ℤ := if c.tape = ∅ then c.pos else ∑ x ∈ c.tape, x

/-- The tape bound is preserved by a run. If `h : c.tape.card ≤ k`, then after
`n` rounds of `A` with supply `k` from `c` the tape still has at most `k`
pebbles: a single `fstep` inserts or erases one cell, or leaves the tape
unchanged when halted. -/
theorem run_card (A : FSAgent K) (k : ℕ) (c : FConf K) (h : c.tape.card ≤ k) (n : ℕ) :
    (run A k c n).tape.card ≤ k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run_succ]
    cases hc : (run A k c n).halted
    · rw [fstep_of_active A _ hc]
      simp only [fact, newTape]
      split
      · split
        · rename_i hs
          simp only [hasSupply, decide_eq_true_eq] at hs
          exact (Finset.card_insert_le _ _).trans hs
        · exact ih
      · exact (Finset.card_erase_le).trans ih
    · rw [fstep_of_halted A _ hc]; exact ih

/-- A non-tight step leaves the tape unchanged. If `h : ¬ Tight1 c` and
`h1 : c.tape.card ≤ 1`, then `c.tape` is nonempty and `c.pos ∉ c.tape`, so the
agent neither drops nor picks up a pebble and `(fstep A (some 1) c).tape =
c.tape`. -/
theorem step_not_tight (A : FSAgent K) {c : FConf K} (h : ¬ Tight1 c) (h1 : c.tape.card ≤ 1) :
    (fstep A (some 1) c).tape = c.tape := by
  simp only [Tight1, not_or] at h
  have hc : ¬ c.tape.card < 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h.1); omega
  unfold fstep
  split
  · rfl
  · simp only [fact, newTape, hasSupply, hc, decide_false]
    split
    · simp
    · exact Finset.erase_eq_of_notMem h.2

/-- The pebble position `hold` moves by at most one cell in a round. Under
`h1 : c.tape.card ≤ 1`, `hold (fstep A (some 1) c)` lies between `hold c - 1`
and `hold c + 1`: if `c` is tight, `hold c = c.pos` and the bound is
`fstep_pos`; otherwise `step_not_tight` leaves the tape, hence `hold`, fixed. -/
theorem step_hold (A : FSAgent K) {c : FConf K} (h1 : c.tape.card ≤ 1) :
    hold c - 1 ≤ hold (fstep A (some 1) c) ∧ hold (fstep A (some 1) c) ≤ hold c + 1 := by
  by_cases h : Tight1 c
  · have hp := fstep_pos A (some 1) c
    have hhc : hold c = c.pos := by
      unfold hold
      split
      · rfl
      · rename_i hne
        have hm := h.resolve_left hne
        have : c.tape = {c.pos} := by
          ext x; rw [Finset.mem_singleton]
          exact ⟨fun hx => Finset.card_le_one.mp h1 x hx _ hm, fun hx => hx ▸ hm⟩
        rw [this]; simp
    have hsub : (fstep A (some 1) c).tape ⊆ {c.pos} := by
      have hT : c.tape ⊆ {c.pos} := by
        rcases h with h | h
        · rw [h]; simp
        · intro x hx; rw [Finset.mem_singleton]; exact Finset.card_le_one.mp h1 x hx _ h
      unfold fstep
      split
      · exact hT
      · simp only [fact, newTape]
        split
        · split
          · exact Finset.insert_subset (by simp) hT
          · exact hT
        · exact (Finset.erase_subset _ _).trans hT
    rw [hhc]
    unfold hold
    split
    · exact hp
    · rename_i hne
      rw [(Finset.subset_singleton_iff.mp hsub).resolve_left hne]; simp
  · have ht := step_not_tight A h h1
    have hne : c.tape ≠ ∅ := fun he => h (Or.inl he)
    unfold hold; rw [ht]; simp [hne]

/-- **Dichotomy for one pebble.** Either a configuration repeats up to translation, or the agent
leaves the pebble for good, at most `4K` cells from where it was. -/
theorem dich (A : FSAgent K) (c : FConf K) (hc : c.tape.card ≤ 1) :
    (∃ i j v, i < j ∧ run A 1 c j = shift v (run A 1 c i)) ∨
    ∃ N x, (∀ n ≥ N, (run A 1 c n).tape = {x} ∧ (run A 1 c n).pos ≠ x) ∧
      hold c - 4 * K ≤ x ∧ x ≤ hold c + 4 * K := by
  classical
  have hcard := run_card A 1 c hc
  by_cases H : ∃ i j, i < j ∧ Tight1 (run A 1 c i) ∧ Tight1 (run A 1 c j) ∧
      cl (run A 1 c i) = cl (run A 1 c j)
  · obtain ⟨i, j, hij, h1, h2, h3⟩ := H
    exact Or.inl ⟨i, j, _, hij, tight_shift h1 h2 (hcard i) (hcard j) h3⟩
  right
  have hinj : Set.InjOn (fun n => cl (run A 1 c n)) {n | Tight1 (run A 1 c n)} := by
    intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact H ⟨i, j, h, hi, hj, hij⟩
    · exact H ⟨j, i, h, hj, hi, hij.symm⟩
  have hfin : {n | Tight1 (run A 1 c n)}.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hlate : ∀ n ≥ N + 1, ¬ Tight1 (run A 1 c n) := fun n hn ht => by
    have := hN ht; omega
  have hcount : ∀ n, hold c - ((Finset.range n).filter (fun m => Tight1 (run A 1 c m))).card ≤
      hold (run A 1 c n) ∧ hold (run A 1 c n) ≤
      hold c + ((Finset.range n).filter (fun m => Tight1 (run A 1 c m))).card := by
    intro n
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, run_succ]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
        have := step_hold A (hcard n); push_cast; omega
      · rename_i hnt
        have ht := step_not_tight A hnt (hcard n)
        have hne : (run A 1 c n).tape ≠ ∅ := fun he => hnt (Or.inl he)
        have : hold (fstep A (some 1) (run A 1 c n)) = hold (run A 1 c n) := by
          unfold hold; rw [ht]; simp [hne]
        rw [this]; exact ih
  have hle : ∀ n, ((Finset.range n).filter (fun m => Tight1 (run A 1 c m))).card ≤ 4 * K := by
    intro n
    have := Finset.card_le_card_of_injOn (s := (Finset.range n).filter
      (fun m => Tight1 (run A 1 c m))) (t := (Finset.univ : Finset (Fin K × Bool × Bool)))
      (fun n => cl (run A 1 c n)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (hinj.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2))
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  have hnt := hlate (N + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x, (run A 1 c (N + 1)).tape = {x} := by
    rw [← Finset.card_eq_one]
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun he => hnt (Or.inl he)))
    have := hcard (N + 1); omega
  have hfix : ∀ m, (run A 1 c (N + 1 + m)).tape = {x} := by
    intro m
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [← add_assoc, run_succ, step_not_tight A (hlate _ (by omega)) (hcard _), ih]
  refine ⟨N + 1, x, fun n hn => ?_, ?_⟩
  · have h1 := hfix (n - (N + 1))
    rw [show N + 1 + (n - (N + 1)) = n by omega] at h1
    refine ⟨h1, fun he => hlate n hn (Or.inr ?_)⟩
    rw [h1, he]; simp
  · have h1 := hcount (N + 1)
    have h2 := hle (N + 1)
    have h3 : hold (run A 1 c (N + 1)) = x := by unfold hold; rw [hx]; simp
    omega

/-- Every one-pebble run is eventually periodic up to a drift. Under
`hc : c.tape.card ≤ 1`, `EP (run A 1 c)` follows from the dichotomy `dich`: a
repeat up to translation gives `ep_of_repeat`, while a configuration that
leaves its pebble for good gives a fixed tape, hence `ep_of_fixed`. -/
theorem ep_one (A : FSAgent K) (c : FConf K) (hc : c.tape.card ≤ 1) : EP (run A 1 c) := by
  rcases dich A c hc with ⟨i, j, v, hij, h⟩ | ⟨N, x, h, -⟩
  · exact ep_of_repeat hij h
  · exact ep_of_fixed (N := N) (T := {x}) fun n hn => ⟨(h n hn).1, by simpa using (h n hn).2⟩

/-- A run with no pebbles is eventually periodic. Under `hc : c.tape = ∅`,
`run_card` keeps the tape empty with supply `0`, so `ep_of_fixed` applies with
`N = 0` and `T = ∅`: the agent is never on a pebble. -/
theorem ep_zero (A : FSAgent K) (c : FConf K) (hc : c.tape = ∅) : EP (run A 0 c) :=
  ep_of_fixed (N := 0) (T := ∅) fun n _ =>
    ⟨Finset.card_eq_zero.mp (Nat.le_zero.mp (run_card A 0 c (by simp [hc]) n)), by simp⟩

/-- **[Dobrev2026Pebbles] Theorem 4** (p. 267): fewer than two pebbles do not suffice. -/
theorem thm4Impossible_holds : thm4Impossible := by
  intro K A k hk
  apply not_solves_of_ep
  have : frun A (some k) = run A k (finit A) := funext (frun_eq A k)
  rw [this]
  interval_cases k
  · exact ep_zero A _ rfl
  · exact ep_one A _ (by simp [finit])

/-! ## Lower bound of Theorem 5: a far pebble does not matter -/

/-- The configuration with one more pebble, at `y`. -/
def addP (y : ℤ) (c : FConf K) : FConf K := ⟨c.pos, c.state, insert y c.tape, c.halted⟩

/-- Away from the cell `y`, a round with an extra pebble at `y` is the round with supply one less. -/
theorem couple_step (A : FSAgent K) (k : ℕ) {y : ℤ} {c : FConf K} (hy : y ∉ c.tape)
    (hp : c.pos ≠ y) : fstep A (some (k + 1)) (addP y c) = addP y (fstep A (some k) c) ∧
      y ∉ (fstep A (some k) c).tape := by
  have hm : (addP y c).pos ∈ (addP y c).tape ↔ c.pos ∈ c.tape := by simp [addP, hp]
  have hs : hasSupply (some (k + 1)) (addP y c).tape = hasSupply (some k) c.tape := by
    simp [addP, hasSupply, Finset.card_insert_of_notMem hy]
  have ho : srcOut A (some (k + 1)) (addP y c) = srcOut A (some k) c := by
    unfold srcOut; rw [hs, decide_eq_decide.mpr hm]; rfl
  cases hc : c.halted
  · rw [fstep_of_active A _ hc, fstep_of_active A _ (show (addP y c).halted = false from hc)]
    refine ⟨confExt ?_ ?_ ?_ ?_, ?_⟩
    · simp only [fact, ho]; rfl
    · simp only [fact, ho]; rfl
    · simp only [fact, ho, newTape, hs]
      simp only [addP]
      split
      · split
        · exact Finset.insert_comm _ _ _
        · rfl
      · exact Finset.erase_insert_of_ne (Ne.symm hp)
    · simp only [fact, ho]; rfl
    · simp only [fact, newTape]
      split
      · split
        · simp [hy, Ne.symm hp]
        · exact hy
      · exact fun h => hy (Finset.mem_of_mem_erase h)
  · rw [fstep_of_halted A _ hc, fstep_of_halted A _ (show (addP y c).halted = true from hc)]
    exact ⟨rfl, hy⟩

/-- A far extra pebble does not affect the run. If `hy : y ∉ c.tape` and `hp`
says the position of the run of `A` with supply `k` from `c` never equals `y`
for `m < n`, then `n` rounds with supply `k + 1` from `addP y c` are `addP y`
of the `n` rounds with supply `k`, and `y` is still not in the tape. This is
the induction on `n` of the one-step coupling `couple_step`. -/
theorem couple (A : FSAgent K) (k : ℕ) {y : ℤ} {c : FConf K} (hy : y ∉ c.tape) (n : ℕ)
    (hp : ∀ m < n, (run A k c m).pos ≠ y) :
    run A (k + 1) (addP y c) n = addP y (run A k c n) ∧ y ∉ (run A k c n).tape := by
  induction n with
  | zero => exact ⟨rfl, hy⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun m hm => hp m (by omega)
    rw [run_succ, run_succ, h1]
    exact couple_step A k h2 (hp n (by omega))

/-- The one-pebble run from state `s`, on its pebble at cell `0`. -/
def W (A : FSAgent K) (s : Fin K) : ℕ → FConf K := run A 1 ⟨0, s, {0}, false⟩

/-- Uniform facts of the one-pebble runs of all states: preperiod `N`, period `M`, drift `v`,
final pebble cell `δ`, and one bound `L` for all of them. -/
structure Loc (A : FSAgent K) (L : ℕ) (N M : Fin K → ℕ) (v δ : Fin K → ℤ) : Prop where
  hM : ∀ s, 0 < M s
  per : ∀ s, ∀ n ≥ N s, (W A s (n + M s)).pos = (W A s n).pos + v s ∧
    (W A s (n + M s)).state = (W A s n).state
  hNM : ∀ s, N s + M s ≤ L
  lb : ∀ s, 0 ≤ v s → ∀ n, -(L : ℤ) ≤ (W A s n).pos
  ub : ∀ s, v s ≤ 0 → ∀ n, (W A s n).pos ≤ L
  peb : ∀ s, (∀ n, ∀ y ∈ (W A s n).tape, -(L : ℤ) ≤ y - (W A s n).pos ∧
      y - (W A s n).pos ≤ L) ∨
    ((∀ n ≥ L, (W A s n).tape = {δ s}) ∧ -(4 * K : ℤ) ≤ δ s ∧ δ s ≤ 4 * K)
  h4 : 4 * K ≤ L

/-- If a configuration repeats up to translation, the pebble stays near the agent. -/
theorem near_of_repeat {A : FSAgent K} {k : ℕ} {c : FConf K} {i j : ℕ} {v : ℤ} (hij : i < j)
    (h : run A k c j = shift v (run A k c i)) : ∃ B : ℕ, ∀ n, ∀ y ∈ (run A k c n).tape,
      -(B : ℤ) ≤ y - (run A k c n).pos ∧ y - (run A k c n).pos ≤ B := by
  let f : ℕ → ℕ := fun n => (run A k c n).tape.sup fun y => (y - (run A k c n).pos).natAbs
  have hf : ∀ n ≥ i, ((f (n + (j - i)) : ℕ) : ℤ) = (f n : ℤ) + 0 := by
    intro n hn
    have := run_repeat h (n - i)
    rw [show j + (n - i) = n + (j - i) by omega, show i + (n - i) = n by omega] at this
    simp only [f, this, shift, sh, Finset.sup_map, add_zero, Nat.cast_inj]
    refine Finset.sup_congr rfl fun y _ => ?_
    simp
  obtain ⟨B, hB⟩ := seq_ub (p := fun n => (f n : ℤ)) (by omega) hf le_rfl
  refine ⟨B, fun n y hy => ?_⟩
  have h1 : (y - (run A k c n).pos).natAbs ≤ f n :=
    Finset.le_sup (f := fun y => (y - (run A k c n).pos).natAbs) hy
  have h2 := hB n
  omega

/-- Uniform eventually-periodic data for all one-pebble starting states. For
every `s : Fin K`, `ep_one` applied to `W A s` — the run from `⟨0, s, {0},
false⟩` — gives a preperiod `N s`, period `M s` and drift `v s`, and `dich`
gives the final pebble cell `δ s`; taking `L` as the supremum over all states
of the per-state bounds, plus `4 * K`, makes one `Loc A L N M v δ` work for
every state at once. -/
theorem exists_loc (A : FSAgent K) : ∃ L N M v δ, Loc A L N M v δ := by
  have hep : ∀ s, EP (W A s) := fun s => ep_one A _ (by simp)
  choose N M v hM hper using hep
  have h1 : ∀ s, ∃ B : ℕ, 0 ≤ v s → ∀ n, -(B : ℤ) ≤ (W A s n).pos := fun s => by
    by_cases hv : 0 ≤ v s
    · obtain ⟨B, hB⟩ := seq_lb (p := fun n => (W A s n).pos) (hM s)
        (fun n hn => (hper s n hn).1) hv
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hv⟩
  have h2 : ∀ s, ∃ B : ℕ, v s ≤ 0 → ∀ n, (W A s n).pos ≤ B := fun s => by
    by_cases hv : v s ≤ 0
    · obtain ⟨B, hB⟩ := seq_ub (p := fun n => (W A s n).pos) (hM s)
        (fun n hn => (hper s n hn).1) hv
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hv⟩
  have h3 : ∀ s, ∃ (B : ℕ) (x : ℤ), (∀ n, ∀ y ∈ (W A s n).tape, -(B : ℤ) ≤ y - (W A s n).pos ∧
      y - (W A s n).pos ≤ B) ∨
      ((∀ n ≥ B, (W A s n).tape = {x}) ∧ -(4 * K : ℤ) ≤ x ∧ x ≤ 4 * K) := fun s => by
    rcases dich A ⟨0, s, {0}, false⟩ (by simp) with ⟨i, j, w, hij, h⟩ | ⟨N, x, h, hx⟩
    · obtain ⟨B, hB⟩ := near_of_repeat hij h
      exact ⟨B, 0, Or.inl hB⟩
    · have h0 : hold (⟨0, s, {0}, false⟩ : FConf K) = 0 := by simp [hold]
      rw [h0] at hx
      exact ⟨N, x, Or.inr ⟨fun n hn => (h n hn).1, by omega, by omega⟩⟩
  choose B1 hB1 using h1
  choose B2 hB2 using h2
  choose B3 δ hB3 using h3
  let g : Fin K → ℕ := fun s => N s + M s + B1 s + B2 s + B3 s
  have hg : ∀ s, g s ≤ Finset.univ.sup g := fun s => Finset.le_sup (Finset.mem_univ s)
  refine ⟨Finset.univ.sup g + 4 * K, N, M, v, δ, hM, hper, ?_, ?_, ?_, ?_, by omega⟩
  · intro s; have := hg s; simp only [g] at this ⊢; omega
  · intro s hv n; have := hg s; have := hB1 s hv n; simp only [g] at *; omega
  · intro s hv n; have := hg s; have := hB2 s hv n; simp only [g] at *; omega
  · intro s
    have := hg s
    rcases hB3 s with h | ⟨h, h'⟩
    · left; intro n y hy; have := h n y hy; simp only [g] at *; omega
    · right; exact ⟨fun n hn => h n (by simp only [g] at *; omega), h'⟩

/-- `h` is the first round at which the one-pebble run from `s` is at `z`. -/
def FH (A : FSAgent K) (s : Fin K) (z : ℤ) (h : ℕ) : Prop :=
  (W A s h).pos = z ∧ ∀ m < h, (W A s m).pos ≠ z

/-- The first hitting round of a cell is unique. If `h1` and `h2` say that
`h` and `h'` are both first rounds at which `W A s` is at `z` (position `z`,
and no earlier round is at `z`), then `h = h'`: the earlier of two distinct
candidates would contradict the later one's minimality. -/
theorem FH.unique {A : FSAgent K} {s : Fin K} {z : ℤ} {h h' : ℕ} (h1 : FH A s z h)
    (h2 : FH A s z h') : h = h' := by
  rcases Nat.lt_trichotomy h h' with h3 | h3 | h3
  · exact absurd h1.1 (h2.2 h h3)
  · exact h3
  · exact absurd h2.1 (h1.2 h' h3)

/-- The one-pebble run stays within `n` cells of its start. Since `W A s`
starts at position `0`, `run_pos` gives `-(n : ℤ) ≤ (W A s n).pos ≤ n`. -/
theorem W_pos (A : FSAgent K) (s : Fin K) (n : ℕ) :
    -(n : ℤ) ≤ (W A s n).pos ∧ (W A s n).pos ≤ n := by
  have := run_pos A 1 ⟨0, s, {0}, false⟩ n
  dsimp only at this
  unfold W; omega

section Lower

variable {A : FSAgent K} {L : ℕ} {N M : Fin K → ℕ} {v δ : Fin K → ℤ}

/-- A first visit far from the origin fixes the sign of the drift. Under
`hL : Loc A L N M v δ` and `hz : FH A s z h`, a first visit at `z < -L` forces
`v s < 0` (a non-negative drift would keep every position at least `-L`, by
`Loc.lb`), and a first visit at `(L : ℤ) < z` forces `0 < v s` (a
non-positive drift would keep every position at most `L`, by `Loc.ub`). -/
theorem fh_sign (hL : Loc A L N M v δ) {s : Fin K} {z : ℤ} {h : ℕ} (hz : FH A s z h) :
    (z < -L → v s < 0) ∧ ((L : ℤ) < z → 0 < v s) := by
  constructor
  · intro h1; by_contra h2
    have := hL.lb s (by omega) h; rw [hz.1] at this; omega
  · intro h1; by_contra h2
    have := hL.ub s (by omega) h; rw [hz.1] at this; omega

/-- A target one drift further away is first reached one period later, in the same state. -/
theorem fh_next (hL : Loc A L N M v δ) {s : Fin K} {z : ℤ} {h : ℕ} (hz : FH A s z h)
    (hb : z < -L ∨ (L : ℤ) < z) : FH A s (z + v s) (h + M s) ∧
      (W A s (h + M s)).state = (W A s h).state := by
  have hs := fh_sign hL hz
  have h1 := W_pos A s h
  rw [hz.1] at h1
  have h2 := hL.hNM s
  have h3 := hL.per s h (by omega)
  refine ⟨⟨by rw [h3.1, hz.1], fun m hm he => ?_⟩, h3.2⟩
  by_cases hm' : m < N s + M s
  · have := W_pos A s m; rw [he] at this; omega
  · have h4 := (hL.per s (m - M s) (by omega)).1
    rw [show m - M s + M s = m by omega, he] at h4
    exact hz.2 (m - M s) (by omega) (by omega)

theorem fh_iter (hL : Loc A L N M v δ) {s : Fin K} {z : ℤ} {h : ℕ} (hz : FH A s z h)
    (hb : z < -L ∨ (L : ℤ) < z) (k : ℕ) : ∃ h', FH A s (z + v s * k) h' ∧
      (W A s h').state = (W A s h).state ∧
      (z < -L → z + v s * k < -L) ∧ ((L : ℤ) < z → (L : ℤ) < z + v s * k) := by
  have hs := fh_sign hL hz
  induction k with
  | zero => exact ⟨h, by simpa using hz, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨h', h1, h2, h3, h4⟩ := ih
    obtain ⟨h5, h6⟩ := fh_next hL h1 (hb.imp h3 h4)
    have e : z + v s * ((k + 1 : ℕ) : ℤ) = z + v s * k + v s := by push_cast; ring
    rw [e]
    exact ⟨_, h5, h6.trans h2, fun h => by have := h3 h; have := hs.1 h; omega,
      fun h => by have := h4 h; have := hs.2 h; omega⟩

/-- The arrival state depends only on the state, the side and the distance modulo the drift. -/
theorem fh_det (hL : Loc A L N M v δ) {s : Fin K} {z z' : ℤ} {h h' : ℕ} (hz : FH A s z h)
    (hz' : FH A s z' h') (hb : z < -L ∨ (L : ℤ) < z) (hb' : z' < -L ∨ (L : ℤ) < z')
    (hd : v s ∣ z - z') : (W A s h).state = (W A s h').state := by
  obtain ⟨k, hk⟩ := hd
  rcases Int.le_total 0 k with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨h1, h2, h3, -⟩ := fh_iter hL hz' hb' n
    rw [show z' + v s * (n : ℤ) = z by omega] at h2
    rw [hz.unique h2, h3]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    obtain ⟨h1, h2, h3, -⟩ := fh_iter hL hz hb n
    have : z + v s * (n : ℤ) = z' := by rw [← hn, mul_neg]; omega
    rw [this] at h2
    rw [hz'.unique h2, h3]

/-! ### Phases -/

/-- The agent stands on a pebble and every pebble is within `L`. -/
def Tight2 (L : ℕ) (c : FConf K) : Prop :=
  c.pos ∈ c.tape ∧ ∀ y ∈ c.tape, -(L : ℤ) ≤ y - c.pos ∧ y - c.pos ≤ L

/-- A solver is in a tight configuration only finitely often. -/
theorem tight_finite (hS : Solves A (some 2)) (L : ℕ) :
    ∃ t0, ∀ t ≥ t0, ¬ Tight2 L (frun A (some 2) t) := by
  classical
  have hfin : {t | Tight2 L (frun A (some 2) t)}.Finite := by
    by_contra hinf
    let f : ℕ → Fin K × Bool × Finset ℤ := fun t =>
      ((frun A (some 2) t).state, (frun A (some 2) t).halted,
        sh (-(frun A (some 2) t).pos) (frun A (some 2) t).tape)
    have hmaps : Set.MapsTo f {t | Tight2 L (frun A (some 2) t)}
        ↑((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
          (Finset.Icc (-(L : ℤ)) L).powerset) := by
      intro t ht
      simp only [f, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      intro y hy
      rw [mem_sh] at hy
      have := ht.2 _ hy
      rw [Finset.mem_Icc]; omega
    obtain ⟨i, -, j, -, hne, he⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo hinf hmaps
      (Finset.finite_toSet _)
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm he.symm (by omega)
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    refine not_solves_of_ep ?_ hS
    have hfun : frun A (some 2) = run A 2 (finit A) := funext (frun_eq A 2)
    rw [hfun] at e1 e2 e3 ⊢
    refine ep_of_repeat (v := (run A 2 (finit A) j).pos - (run A 2 (finit A) i).pos) hij
      (confExt (by simp [shift]) e1.symm ?_ e2.symm)
    ext x
    have := Finset.ext_iff.mp e3 (x - (run A 2 (finit A) j).pos)
    simp only [mem_sh, sub_neg_eq_add, sub_add_cancel] at this
    simp only [shift, mem_sh]
    rw [← this]
    rw [show x - ((run A 2 (finit A) j).pos - (run A 2 (finit A) i).pos) =
      x - (run A 2 (finit A) j).pos + (run A 2 (finit A) i).pos by ring]
  obtain ⟨T, hT⟩ := hfin.bddAbove
  exact ⟨T + 1, fun t ht h => by have := hT h; omega⟩

/-- A solver never halts. -/
theorem not_halted (hS : Solves A (some 2)) (t : ℕ) : (frun A (some 2) t).halted = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hc : ∀ n, frun A (some 2) (t + n) = frun A (some 2) t := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, show frun A (some 2) (t + n + 1) = fstep A _ (frun A _ (t + n)) from rfl,
        ih, fstep_of_halted A _ h]
  refine not_solves_of_ep ⟨t, 1, 0, one_pos, fun n hn => ?_⟩ hS
  have h1 := hc (n - t); have h2 := hc (n + 1 - t)
  rw [show t + (n - t) = n by omega] at h1
  rw [show t + (n + 1 - t) = n + 1 by omega] at h2
  rw [h1, h2]; simp

/-- The data at the start of a phase: the round, the cell of the agent (which is on a pebble),
the offset of the other pebble, and the state. -/
structure PhT (K : ℕ) where
  t : ℕ
  x : ℤ
  z : ℤ
  s : Fin K

/-- `q` is the start of a phase of the run of `A`. -/
structure Ph (A : FSAgent K) (L t0 : ℕ) (q : PhT K) : Prop where
  conf : frun A (some 2) q.t = ⟨q.x, q.s, {q.x, q.x + q.z}, false⟩
  ht : t0 ≤ q.t
  big : q.z < -L ∨ (L : ℤ) < q.z

/-- `q'` is the phase start after `q`. -/
structure Nx (A : FSAgent K) (δ : Fin K → ℤ) (h : ℕ) (q q' : PhT K) : Prop where
  ht : q'.t = q.t + h
  hx : q'.x = q.x + q.z
  hz : q'.z = δ q.s - q.z
  hs : q'.s = (W A q.s h).state
  fh : FH A q.s q.z h
  pos : ∀ m ≤ h, (frun A (some 2) (q.t + m)).pos = q.x + (W A q.s m).pos
  hδ : -(4 * K : ℤ) ≤ δ q.s ∧ δ q.s ≤ 4 * K

theorem phase_next (hS : Solves A (some 2)) (hL : Loc A L N M v δ) {t0 : ℕ}
    (hT : ∀ t ≥ t0, ¬ Tight2 L (frun A (some 2) t)) {q : PhT K} (hq : Ph A L t0 q) :
    ∃ q' h, Ph A L t0 q' ∧ Nx A δ h q q' := by
  obtain ⟨t, x, z, s⟩ := q
  obtain ⟨hconf, ht, hbig⟩ := hq
  dsimp only at hconf ht hbig
  have hz0 : z ≠ 0 := by omega
  have hstart : frun A (some 2) t = shift x (addP z ⟨0, s, {0}, false⟩) := by
    rw [hconf]
    refine confExt (by simp [shift, addP]) rfl ?_ rfl
    ext y
    simp only [shift, addP, mem_sh, Finset.mem_insert, Finset.mem_singleton]
    omega
  have key : ∀ m, (∀ m' < m, (W A s m').pos ≠ z) →
      frun A (some 2) (t + m) = shift x (addP z (W A s m)) ∧ z ∉ (W A s m).tape := by
    intro m hm
    obtain ⟨h1, h2⟩ := couple A 1 (y := z) (c := ⟨0, s, {0}, false⟩) (by simpa using hz0) m hm
    refine ⟨?_, h2⟩
    rw [frun_add, hstart, run_shift, h1]; rfl
  have hhit : ∃ m, (W A s m).pos = z := by
    by_contra hno
    have hno' : ∀ m, (W A s m).pos ≠ z := fun m hm => hno ⟨m, hm⟩
    refine not_solves_of_ep ⟨t + N s, M s, v s, hL.hM s, fun n hn => ?_⟩ hS
    have h1 := (key (n - t) fun m _ => hno' m).1
    have h2 := (key (n - t + M s) fun m _ => hno' m).1
    rw [show t + (n - t) = n by omega] at h1
    rw [show t + (n - t + M s) = n + M s by omega] at h2
    have h3 := hL.per s (n - t) (by omega)
    rw [h1, h2]
    simp only [shift, addP]
    exact ⟨by rw [h3.1]; ring, h3.2⟩
  classical
  obtain ⟨h, hh1, hh2⟩ : ∃ h, (W A s h).pos = z ∧ ∀ m < h, (W A s m).pos ≠ z :=
    ⟨Nat.find hhit, Nat.find_spec hhit, fun m hm => Nat.find_min hhit hm⟩
  obtain ⟨hc, hz⟩ := key h hh2
  have hle := W_pos A s h
  rw [hh1] at hle
  have hnt := hT (t + h) (by omega)
  rw [hc] at hnt
  obtain ⟨hpeb, hdel⟩ : (W A s h).tape = {δ s} ∧ -(4 * K : ℤ) ≤ δ s ∧ δ s ≤ 4 * K := by
    rcases hL.peb s with hp | hp
    · exfalso; apply hnt
      refine ⟨by simp [shift, addP, mem_sh, hh1], fun y hy => ?_⟩
      simp only [shift, addP, mem_sh, Finset.mem_insert, hh1] at hy ⊢
      rcases hy with hy | hy
      · omega
      · have := hp h _ hy; rw [hh1] at this; omega
    · exact ⟨hp.1 h (by omega), hp.2⟩
  have hhalt : (W A s h).halted = false := by
    have := not_halted hS (t + h); rw [hc] at this; exact this
  refine ⟨⟨t + h, x + z, δ s - z, (W A s h).state⟩, h, ⟨?_, by dsimp only; omega, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, ⟨hh1, hh2⟩, ?_, hdel⟩⟩
  · rw [hc]
    refine confExt (by simp [shift, addP, hh1, add_comm]) rfl ?_ hhalt
    ext y
    simp only [shift, addP, mem_sh, hpeb, Finset.mem_insert, Finset.mem_singleton]
    omega
  · dsimp only
    by_contra hsmall
    apply hnt
    refine ⟨by simp [shift, addP, mem_sh, hh1], fun y hy => ?_⟩
    simp only [shift, addP, mem_sh, hpeb, Finset.mem_insert, Finset.mem_singleton, hh1] at hy ⊢
    omega
  · intro m hm
    dsimp only
    rw [(key m fun m' hm' => hh2 m' (by omega)).1]
    simp only [shift, addP]; ring

/-- A solver reaches the start of a phase. -/
theorem phase_start (hS : Solves A (some 2)) {t0 : ℕ}
    (hT : ∀ t ≥ t0, ¬ Tight2 L (frun A (some 2) t)) : ∃ q, Ph A L t0 q := by
  by_cases hex : ∃ t ≥ t0, (frun A (some 2) t).pos ∈ (frun A (some 2) t).tape
  · obtain ⟨t, ht, hm⟩ := hex
    have h1 := hT t ht
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ (frun A (some 2) t).tape,
        ¬ (-(L : ℤ) ≤ y - (frun A (some 2) t).pos ∧ y - (frun A (some 2) t).pos ≤ L) := by
      by_contra hno
      exact h1 ⟨hm, fun y hy => by_contra fun h => hno ⟨y, hy, h⟩⟩
    refine ⟨⟨t, (frun A (some 2) t).pos, y - (frun A (some 2) t).pos, (frun A (some 2) t).state⟩,
      confExt rfl rfl ?_ (not_halted hS t), ht, by dsimp only; omega⟩
    dsimp only
    rw [add_sub_cancel]
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hy)
    · rw [Finset.card_pair (by omega)]; exact frun_card_le A 2 t
  · exfalso
    have hno : ∀ t ≥ t0, (frun A (some 2) t).pos ∉ (frun A (some 2) t).tape :=
      fun t ht hm => hex ⟨t, ht, hm⟩
    let S : Set ℕ := {n | ∃ t ≥ t0, (frun A (some 2) t).tape.card = n}
    have hb : BddAbove S := ⟨2, by rintro n ⟨t, -, rfl⟩; exact frun_card_le A 2 t⟩
    obtain ⟨t1, ht1, hmax⟩ := Nat.sSup_mem (s := S) ⟨_, t0, le_rfl, rfl⟩ hb
    have hfix : ∀ m, (frun A (some 2) (t1 + m)).tape = (frun A (some 2) t1).tape := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hp := hno (t1 + m) (by omega)
        have hle : (frun A (some 2) (t1 + m + 1)).tape.card ≤ (frun A (some 2) t1).tape.card := by
          rw [hmax]; exact le_csSup hb ⟨_, by omega, rfl⟩
        have hst : frun A (some 2) (t1 + m + 1) = fact A (some 2) (frun A (some 2) (t1 + m)) :=
          fstep_of_active A _ (not_halted hS _)
        rw [← add_assoc]
        rw [hst] at hle ⊢
        rw [← ih] at hle ⊢
        simp only [fact, newTape] at hle ⊢
        split
        · rename_i hw
          rw [ite_eq_left hw] at hle
          split
          · rename_i hs
            rw [ite_eq_left hs, Finset.card_insert_of_notMem hp] at hle
            omega
          · rfl
        · exact Finset.erase_eq_of_notMem hp
    have hfun : frun A (some 2) = run A 2 (finit A) := funext (frun_eq A 2)
    refine not_solves_of_ep ?_ hS
    rw [hfun]
    refine ep_of_fixed (N := t1) (T := (frun A (some 2) t1).tape) fun n hn => ?_
    have h1 := hfix (n - t1)
    rw [show t1 + (n - t1) = n by omega] at h1
    rw [← frun_eq]
    exact ⟨h1, h1 ▸ hno n (by omega)⟩

/-- The infinite sequence of phases. -/
theorem phases (hS : Solves A (some 2)) (hL : Loc A L N M v δ) {t0 : ℕ}
    (hT : ∀ t ≥ t0, ¬ Tight2 L (frun A (some 2) t)) :
    ∃ (q : ℕ → PhT K) (h : ℕ → ℕ), ∀ n, Ph A L t0 (q n) ∧ Nx A δ (h n) (q n) (q (n + 1)) := by
  obtain ⟨q0, h0⟩ := phase_start hS hT
  have hnx : ∀ q : {q // Ph A L t0 q}, ∃ q' : {q // Ph A L t0 q}, ∃ h, Nx A δ h q.1 q'.1 := by
    rintro ⟨q, hq⟩
    obtain ⟨q', h, h1, h2⟩ := phase_next hS hL hT hq
    exact ⟨⟨q', h1⟩, h, h2⟩
  choose f g hf using hnx
  let r : ℕ → {q // Ph A L t0 q} := fun n => Nat.rec ⟨q0, h0⟩ (fun _ q => f q) n
  exact ⟨fun n => (r n).1, fun n => g (r n), fun n => ⟨(r n).2, hf (r n)⟩⟩

/-- Every round after the start of phase `n0` lies in a phase. -/
theorem phase_of {t0 : ℕ} {q : ℕ → PhT K} {h : ℕ → ℕ}
    (hq : ∀ n, Ph A L t0 (q n) ∧ Nx A δ (h n) (q n) (q (n + 1))) {n0 t : ℕ}
    (ht : (q n0).t ≤ t) : ∃ n ≥ n0, (q n).t ≤ t ∧ t < (q (n + 1)).t := by
  have hlt : ∀ n, (q n).t < (q (n + 1)).t := by
    intro n
    have h1 := (hq n).2.ht; have h2 := (hq n).1.big
    have h3 := W_pos A (q n).s (h n); rw [(hq n).2.fh.1] at h3
    omega
  induction t, ht using Nat.le_induction with
  | base => exact ⟨n0, le_rfl, le_rfl, hlt n0⟩
  | succ t _ ih =>
    obtain ⟨n, h1, h2, h3⟩ := ih
    by_cases h4 : t + 1 < (q (n + 1)).t
    · exact ⟨n, h1, by omega, h4⟩
    · exact ⟨n + 1, by omega, by omega, by have := hlt (n + 1); omega⟩

/-- Within a phase the agent stays between the two pebbles, up to `L`. -/
theorem phase_range (hL : Loc A L N M v δ) {t0 h : ℕ} {q q' : PhT K} (hq : Ph A L t0 q)
    (hn : Nx A δ h q q') {m : ℕ} (hm : m ≤ h) :
    min q.x q'.x - L ≤ (frun A (some 2) (q.t + m)).pos ∧
    (frun A (some 2) (q.t + m)).pos ≤ max q.x q'.x + L := by
  rw [hn.pos m hm, hn.hx]
  have hs := fh_sign hL hn.fh
  have hb := hq.big
  have hcross : ∀ m ≤ h, (q.z < 0 → q.z ≤ (W A q.s m).pos) ∧ (0 < q.z → (W A q.s m).pos ≤ q.z) := by
    intro m
    induction m with
    | zero => intro _; simp only [W, run]; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hn.fh.2 m (by omega)
      have h3 := fstep_pos A (some 1) (W A q.s m)
      change _ ≤ (W A q.s (m + 1)).pos ∧ (W A q.s (m + 1)).pos ≤ _ at h3
      omega
  have hc := hcross m hm
  rcases hb with hb | hb
  · have h1 := hL.ub q.s (hs.1 hb).le m
    omega
  · have h1 := hL.lb q.s (hs.2 hb).le m
    omega

/-- **The phases are eventually periodic** in the state, the side and the drift class of the gap,
so the left pebble stays bounded above. -/
theorem left_bdd (hS : Solves A (some 2)) (hL : Loc A L N M v δ) {t0 : ℕ} {q : ℕ → PhT K}
    {h : ℕ → ℕ} (hq : ∀ n, Ph A L t0 (q n) ∧ Nx A δ (h n) (q n) (q (n + 1))) :
    ∃ (n0 : ℕ) (C : ℕ), ∀ n ≥ n0, min (q n).x (q (n + 1)).x ≤ C := by
  classical
  let V : ℤ := ∏ s, if v s = 0 then 1 else v s
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => by split <;> simp_all
  have hVd : ∀ s, v s ≠ 0 → v s ∣ V := fun s hs => by
    have := Finset.dvd_prod_of_mem (fun s => if v s = 0 then 1 else v s) (Finset.mem_univ s)
    simpa [hs] using this
  have hx2 : ∀ n, (q (n + 2)).x = (q n).x + δ (q n).s := by
    intro n
    rw [(hq (n + 1)).2.hx, (hq n).2.hx, (hq n).2.hz]; ring
  have hδ : ∀ n, -(4 * K : ℤ) ≤ δ (q n).s ∧ δ (q n).s ≤ 4 * K :=
    fun n => (hq n).2.hδ
  have h4 := hL.h4
  have hflip : ∀ n, (0 < (q (n + 1)).z ↔ (q n).z < 0) := by
    intro n
    have h1 := (hq n).1.big; have h2 := hδ n
    rw [(hq n).2.hz]; omega
  -- two phases of the same class
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ (q a).s = (q b).s ∧ V ∣ (q a).z - (q b).z ∧
      (0 < (q a).z ↔ 0 < (q b).z) := by
    obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => ((q n).s, (⟨((q n).z % V).toNat, by
        have := Int.emod_nonneg (q n).z hV0
        have := Int.emod_lt_abs (q n).z hV0
        have h3 : |V| = (V.natAbs : ℤ) := Int.abs_eq_natAbs V
        omega⟩ : Fin V.natAbs), decide (0 < (q n).z)))
    simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at he
    obtain ⟨h1, h2, h3⟩ := he
    have h5 := Int.emod_nonneg (q a).z hV0
    have h6 := Int.emod_nonneg (q b).z hV0
    have h7 : (q a).z % V = (q b).z % V := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b, hlt, h1, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h7),
        h3⟩
    · exact ⟨b, a, hlt, h1.symm,
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h7.symm), h3.symm⟩
  have hper : ∀ n, (q (a + n)).s = (q (b + n)).s ∧ V ∣ (q (a + n)).z - (q (b + n)).z ∧
      (0 < (q (a + n)).z ↔ 0 < (q (b + n)).z) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hA := hq (a + n); have hB := hq (b + n)
      have fA := hA.2.fh; have fB := hB.2.fh
      rw [← h1] at fB
      have hv : v (q (a + n)).s ≠ 0 := by
        have := fh_sign hL fA; have := hA.1.big; omega
      have hdet := fh_det hL fA fB hA.1.big hB.1.big ((hVd _ hv).trans h2)
      rw [← add_assoc, ← add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · rw [hA.2.hs, hB.2.hs, ← h1]; exact hdet
      · rw [hA.2.hz, hB.2.hz, ← h1]
        have := (dvd_neg (a := V)).mpr h2
        rwa [show δ (q (a + n)).s - (q (a + n)).z - (δ (q (a + n)).s - (q (b + n)).z) =
          -((q (a + n)).z - (q (b + n)).z) by ring]
      · rw [hflip, hflip]
        have := hA.1.big; have := hB.1.big; omega
  obtain ⟨P, hP⟩ : ∃ P, P = b - a := ⟨_, rfl⟩
  have hsP : ∀ n ≥ a, (q (n + P)).s = (q n).s := by
    intro n hn
    have := (hper (n - a)).1
    rw [show a + (n - a) = n by omega, show b + (n - a) = n + P by omega] at this
    exact this.symm
  have hsP2 : ∀ n ≥ a, (q (n + 2 * P)).s = (q n).s := by
    intro n hn
    rw [show n + 2 * P = n + P + P by ring, hsP _ (by omega), hsP n hn]
  -- the first phase that starts at the left pebble
  obtain ⟨c, hca, hc⟩ : ∃ c ≥ a, 0 < (q c).z := by
    by_cases h : 0 < (q a).z
    · exact ⟨a, le_rfl, h⟩
    · exact ⟨a + 1, by omega, (hflip a).mpr (by have := (hq a).1.big; omega)⟩
  have hside : ∀ k, 0 < (q (c + 2 * k)).z := by
    intro k
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [show c + 2 * (k + 1) = c + 2 * k + 1 + 1 by ring, hflip]
      have h1 := hflip (c + 2 * k); have h2 := (hq (c + 2 * k + 1)).1.big; omega
  have hD : ∀ k, (q (c + 2 * (k + P))).x = (q (c + 2 * k)).x + ((q (c + 2 * P)).x - (q c).x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show c + 2 * (k + 1 + P) = c + 2 * (k + P) + 2 by ring, hx2, ih,
        show c + 2 * (k + 1) = c + 2 * k + 2 by ring, hx2,
        show c + 2 * (k + P) = c + 2 * k + 2 * P by ring, hsP2 _ (by omega)]
      ring
  -- the smaller pebble of a phase is one of the left pebbles
  have hmin : ∀ n ≥ c, ∃ k, min (q n).x (q (n + 1)).x = (q (c + 2 * k)).x := by
    intro n hn
    obtain ⟨k, hk | hk⟩ : ∃ k, n = c + 2 * k ∨ n = c + 2 * k + 1 := ⟨(n - c) / 2, by omega⟩
    · refine ⟨k, ?_⟩
      have h1 := hside k; have h2 := (hq n).2.hx
      rw [← hk] at h1 ⊢; omega
    · refine ⟨k + 1, ?_⟩
      have h1 := hside (k + 1); have h2 := (hq n).2.hx
      rw [show c + 2 * (k + 1) = n + 1 by omega] at h1 ⊢
      rw [hflip] at h1; omega
  have hPpos : 0 < P := by omega
  by_cases hneg : (q (c + 2 * P)).x - (q c).x ≤ 0
  · obtain ⟨C, hC⟩ := seq_ub (p := fun k => (q (c + 2 * k)).x) (N := 0) hPpos
      (fun k _ => hD k) hneg
    exact ⟨c, C, fun n hn => by obtain ⟨k, hk⟩ := hmin n hn; rw [hk]; exact hC k⟩
  · exfalso
    obtain ⟨C, hC⟩ := seq_lb (p := fun k => (q (c + 2 * k)).x) (N := 0) hPpos
      (fun k _ => hD k) (by omega)
    obtain ⟨t, ht⟩ := solves_hits hS (-((C : ℤ) + L + (q c).t + 1))
    have h1 := run_pos A 2 (finit A) t
    rw [← frun_eq, ht] at h1
    simp only [finit] at h1
    obtain ⟨n, hn, hn1, hn2⟩ := phase_of (h := h) hq (n0 := c) (t := t) (by omega)
    have h2 := (phase_range hL (hq n).1 (hq n).2 (m := t - (q n).t)
      (by have := (hq n).2.ht; omega)).1
    rw [show (q n).t + (t - (q n).t) = t by omega, ht] at h2
    obtain ⟨k, hk⟩ := hmin n hn
    have h3 := hC k
    omega

/-- The numerical part: the visited pebble moves by at most `D` per phase and a phase costs at
least the gap, so the last `d/(4D)` phases before the visit of `d` cost `d²/(16D)`. -/
theorem numeric {X : ℕ → ℤ} {τ : ℕ → ℕ} {D C L d n T : ℕ} (hD : 0 < D)
    (hX : ∀ m, X (m + 2) ≤ X m + D) (hmin : ∀ m, min (X m) (X (m + 1)) ≤ C)
    (hτ : ∀ m, (τ m : ℤ) + |X (m + 1) - X m| ≤ τ (m + 1)) (hn : τ n ≤ T)
    (hd : (d : ℤ) ≤ max (X n) (X (n + 1)) + L)
    (hd0 : 8 * D + 4 * (L + C) + 4 * (max (X 0) (X 1)).natAbs < d) : d ^ 2 ≤ 16 * D * T := by
  have hR : ∀ j ≤ n, (d : ℤ) - L - D * j ≤ max (X (n - j)) (X (n - j + 1)) := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.sub_zero, Nat.cast_zero, mul_zero]; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hX (n - (j + 1))
      rw [show n - j = n - (j + 1) + 1 by omega] at h1
      rw [show n - (j + 1) + 1 + 1 = n - (j + 1) + 2 by omega] at h1
      have h3 : (D : ℤ) * ((j + 1 : ℕ) : ℤ) = D * j + D := by push_cast; ring
      rw [h3]; omega
  obtain ⟨J, hJ⟩ : ∃ J, J = d / (4 * D) := ⟨_, rfl⟩
  have hJ1 : 4 * (D * J) ≤ d := by
    have := Nat.mul_div_le d (4 * D); rw [← hJ] at this; rw [← mul_assoc]; exact this
  have hJ2 : d < 4 * (D * J) + 4 * D := by
    have := Nat.lt_mul_div_succ d (show 0 < 4 * D by omega)
    rw [← hJ] at this; rw [← mul_assoc]; rwa [mul_add, mul_one] at this
  have hJn : J ≤ n := by
    by_contra hlt
    have h1 := hR n le_rfl
    rw [Nat.sub_self] at h1
    have h2 : D * n ≤ D * J := Nat.mul_le_mul_left D (by omega)
    have h3 : (D : ℤ) * n = ((D * n : ℕ) : ℤ) := by push_cast; rfl
    rw [h3] at h1
    simp only [Nat.zero_add] at h1
    omega
  obtain ⟨G, hG⟩ : ∃ G : ℤ, G = d - L - C - D * J := ⟨_, rfl⟩
  have hsum : ∀ j ≤ J, (j : ℤ) * G ≤ τ n := by
    have : ∀ j ≤ J, (τ (n - j) : ℤ) + j * G ≤ τ n := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hτ (n - (j + 1))
        rw [show n - (j + 1) + 1 = n - j by omega] at h2
        have h3 := hR (j + 1) (by omega)
        have h4 := hmin (n - (j + 1))
        rw [show n - (j + 1) + 1 = n - j by omega] at h3 h4
        have h5 : D * (j + 1) ≤ D * J := Nat.mul_le_mul_left D hj
        have h6 : (D : ℤ) * ((j + 1 : ℕ) : ℤ) ≤ D * J := by exact_mod_cast h5
        have h7 := le_abs_self (X (n - j) - X (n - (j + 1)))
        have h8 := neg_abs_le (X (n - j) - X (n - (j + 1)))
        have h9 : (((j + 1 : ℕ) : ℤ)) * G = j * G + G := by push_cast; ring
        rw [h9]; omega
    intro j hj
    have := this j hj; omega
  have h1 := hsum J le_rfl
  have h2 : (D : ℤ) * J = ((D * J : ℕ) : ℤ) := by push_cast; rfl
  have h3 : (d : ℤ) ≤ 2 * G := by omega
  have h4 : (d : ℤ) ≤ 8 * (D * J) := by omega
  have h5 : (J : ℤ) * G ≤ T := h1.trans (by exact_mod_cast hn)
  have h6 : (d : ℤ) * d ≤ 8 * (D * J) * (2 * G) :=
    mul_le_mul h4 h3 (by omega) (by omega)
  have h7 : (D : ℤ) * (J * G) ≤ D * T := mul_le_mul_of_nonneg_left h5 (by omega)
  have h8 : (d : ℤ) ^ 2 ≤ 16 * D * T := by nlinarith
  exact_mod_cast h8

end Lower

/-- **[Dobrev2026Pebbles] Theorem 5, lower bound** (p. 267-268), with the constant `64`. -/
theorem thm5Lower_holds : thm5Lower := by
  refine ⟨64, by norm_num, fun K A hS => ?_⟩
  have hK : 0 < K := A.init.pos
  obtain ⟨L, N, M, v, δ, hL⟩ := exists_loc A
  obtain ⟨t0, hT⟩ := tight_finite hS L
  obtain ⟨q, h, hq⟩ := phases hS hL hT
  obtain ⟨n0, C, hC⟩ := left_bdd hS hL hq
  refine ⟨8 * (4 * K) + 4 * (L + C) + 4 * (max (q n0).x (q (n0 + 1)).x).natAbs + (q n0).t + 1,
    fun d hd T hW => ?_⟩
  -- the visit of `d`
  obtain ⟨a, haT, ha⟩ : ∃ a ≤ T, (frun A (some 2) a).pos = d := by
    unfold worstHit at hW
    split at hW
    · rename_i a b h1 h2
      exact ⟨a, by rw [← Option.some.inj hW]; exact le_max_left _ _,
        ((firstHit_eq_some_iff _ _ _).mp h1).1⟩
    · simp at hW
  have h1 := run_pos A 2 (finit A) a
  rw [← frun_eq, ha] at h1
  simp only [finit] at h1
  obtain ⟨n, hn, hn1, hn2⟩ := phase_of (h := h) hq (n0 := n0) (t := a) (by omega)
  have h2 := (phase_range hL (hq n).1 (hq n).2 (m := a - (q n).t)
    (by have := (hq n).2.ht; omega)).2
  rw [show (q n).t + (a - (q n).t) = a by omega, ha] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = n0 + k := ⟨n - n0, by omega⟩
  have := numeric (X := fun m => (q (n0 + m)).x) (τ := fun m => (q (n0 + m)).t) (D := 4 * K)
    (C := C) (L := L) (d := d) (n := k) (T := T) (by omega)
    (fun m => by
      have h3 := (hq (n0 + m)).2.hx; have h4 := (hq (n0 + m + 1)).2.hx
      have h5 := (hq (n0 + m)).2.hz; have h6 := (hq (n0 + m)).2.hδ
      rw [show n0 + (m + 2) = n0 + m + 1 + 1 by ring]; push_cast; omega)
    (fun m => hC (n0 + m) (by omega))
    (fun m => by
      have h3 := (hq (n0 + m)).2.hx; have h4 := (hq (n0 + m)).2.ht
      have h5 := W_pos A (q (n0 + m)).s (h (n0 + m)); rw [(hq (n0 + m)).2.fh.1] at h5
      rw [← add_assoc, h3, h4, add_sub_cancel_left]
      have := abs_le.mpr h5; push_cast; omega)
    (by omega) h2 (by simp only [add_zero]; omega)
  calc d ^ 2 ≤ 16 * (4 * K) * T := this
    _ = 64 * K * T := by ring

/-! ## Upper bound of Theorem 5: the agent -/

/-- The agent of p. 267 with `K = 2m + 2` states. State `0` travels right and state `1` travels
left up to a pebble. The states `2i` (`2i + 1`) carry the right (left) pebble outwards, then drop
it and turn. With pebbles in the bag, states `0` and `1` drop one and turn (the first two rounds). -/
def twoAgent (K : ℕ) (hK : 4 ≤ K) : FSAgent K where
  init := ⟨0, by omega⟩
  δ := fun s m e =>
    if s.val = 0 then
      (if m then ⟨⟨2, by omega⟩, false, true, false⟩
       else if e then ⟨⟨0, by omega⟩, false, true, false⟩ else ⟨⟨1, by omega⟩, true, false, false⟩)
    else if s.val = 1 then
      (if m then ⟨⟨3, by omega⟩, false, false, false⟩
       else if e then ⟨⟨1, by omega⟩, false, false, false⟩ else ⟨⟨0, by omega⟩, true, true, false⟩)
    else if h : s.val + 2 < K then ⟨⟨s.val + 2, h⟩, false, decide (s.val % 2 = 0), false⟩
    else if s.val % 2 = 0 then ⟨⟨1, by omega⟩, true, false, false⟩
    else ⟨⟨0, by omega⟩, true, true, false⟩

section Upper

variable (hK : 4 ≤ K)

/-- The source run is at position `p`, state `s`, with tape `T`, at round `t`. -/
def At (t : ℕ) (p : ℤ) (s : ℕ) (T : Finset ℤ) : Prop :=
  ∃ h : s < K, frun (twoAgent K hK) (some 2) t = ⟨p, ⟨s, h⟩, T, false⟩

variable {hK}

theorem at_congr {t t' : ℕ} {p p' : ℤ} {s s' : ℕ} {T T' : Finset ℤ} (h : At hK t p s T)
    (h1 : t = t') (h2 : p = p') (h3 : s = s') (h4 : T = T') : At hK t' p' s' T' := by
  subst h1 h2 h3 h4; exact h

theorem at_step {t : ℕ} {p : ℤ} {s : ℕ} {T : Finset ℤ} (h : At hK t p s T) :
    ∃ hs : s < K, frun (twoAgent K hK) (some 2) (t + 1) =
      fact (twoAgent K hK) (some 2) ⟨p, ⟨s, hs⟩, T, false⟩ := by
  obtain ⟨hs, h⟩ := h
  exact ⟨hs, by
    rw [show frun (twoAgent K hK) (some 2) (t + 1) = fstep _ _ (frun _ _ t) from rfl, h]; rfl⟩

theorem at_R {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 0 T) (hp : p ∉ T) (hT : T.card = 2) :
    At hK (t + 1) (p + 1) 0 T := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hp, hT]

theorem at_L {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 1 T) (hp : p ∉ T) (hT : T.card = 2) :
    At hK (t + 1) (p - 1) 1 T := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hp, hT]

theorem at_R_mem {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 0 T) (hp : p ∈ T) :
    At hK (t + 1) (p + 1) 2 (T.erase p) := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, twoAgent, hp]

theorem at_L_mem {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 1 T) (hp : p ∈ T) :
    At hK (t + 1) (p - 1) 3 (T.erase p) := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, twoAgent, hp]

theorem at_R_drop {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 0 T) (hp : p ∉ T)
    (hT : T.card < 2) : At hK (t + 1) (p - 1) 1 (insert p T) := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hp, hT]

theorem at_L_drop {t : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p 1 T) (hp : p ∉ T)
    (hT : T.card < 2) : At hK (t + 1) (p + 1) 0 (insert p T) := by
  obtain ⟨hs, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hp, hT]

theorem at_carry {t s : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p s T) (h2 : 2 ≤ s)
    (hs : s + 2 < K) (hp : p ∉ T) :
    At hK (t + 1) (if s % 2 = 0 then p + 1 else p - 1) (s + 2) T := by
  obtain ⟨_, h⟩ := at_step h
  refine ⟨hs, h.trans ?_⟩
  simp [fact, srcOut, newTape, twoAgent, hp, hs, show s ≠ 0 by omega, show s ≠ 1 by omega]

theorem at_put_R {t s : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p s T) (h2 : 2 ≤ s)
    (hs : ¬ s + 2 < K) (h0 : s % 2 = 0) (hT : T.card < 2) :
    At hK (t + 1) (p - 1) 1 (insert p T) := by
  obtain ⟨_, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hs, hT, h0, show s ≠ 0 by omega,
    show s ≠ 1 by omega]

theorem at_put_L {t s : ℕ} {p : ℤ} {T : Finset ℤ} (h : At hK t p s T) (h2 : 2 ≤ s)
    (hs : ¬ s + 2 < K) (h0 : s % 2 = 1) (hT : T.card < 2) :
    At hK (t + 1) (p + 1) 0 (insert p T) := by
  obtain ⟨_, h⟩ := at_step h
  refine ⟨by omega, h.trans ?_⟩
  simp [fact, srcOut, newTape, hasSupply, twoAgent, hs, hT, h0, show s ≠ 0 by omega,
    show s ≠ 1 by omega]

theorem travel_R {T : Finset ℤ} (hT : T.card = 2) (n : ℕ) : ∀ {t : ℕ} {p : ℤ}, At hK t p 0 T →
    (∀ i : ℕ, i < n → p + i ∉ T) → At hK (t + n) (p + n) 0 T := by
  induction n with
  | zero => intro t p h _; exact at_congr h rfl (by simp) rfl rfl
  | succ n ih =>
    intro t p h hn
    have h1 := at_R h (by simpa using hn 0 (by omega)) hT
    refine at_congr (ih h1 fun i hi => ?_) (by omega) (by push_cast; ring) rfl rfl
    have := hn (i + 1) (by omega); push_cast at this
    rwa [show p + 1 + (i : ℤ) = p + (i + 1) by ring]

theorem travel_L {T : Finset ℤ} (hT : T.card = 2) (n : ℕ) : ∀ {t : ℕ} {p : ℤ}, At hK t p 1 T →
    (∀ i : ℕ, i < n → p - i ∉ T) → At hK (t + n) (p - n) 1 T := by
  induction n with
  | zero => intro t p h _; exact at_congr h rfl (by simp) rfl rfl
  | succ n ih =>
    intro t p h hn
    have h1 := at_L h (by simpa using hn 0 (by omega)) hT
    refine at_congr (ih h1 fun i hi => ?_) (by omega) (by push_cast; ring) rfl rfl
    have := hn (i + 1) (by omega); push_cast at this
    rwa [show p - 1 - (i : ℤ) = p - (i + 1) by ring]

theorem carry_R {a : ℤ} (n : ℕ) : ∀ {t s : ℕ} {p : ℤ}, At hK t p s {a} → 2 ≤ s → s % 2 = 0 →
    s + 2 * n < K → a < p → At hK (t + n) (p + n) (s + 2 * n) {a} := by
  induction n with
  | zero => intro t s p h _ _ _ _; exact at_congr h rfl (by simp) (by simp) rfl
  | succ n ih =>
    intro t s p h h2 h0 hs ha
    have h1 := at_carry h h2 (by omega) (by simp; omega)
    rw [ite_eq_left h0] at h1
    exact at_congr (ih h1 (by omega) (by omega) (by omega) (by omega)) (by omega)
      (by push_cast; ring) (by ring) rfl

theorem carry_L {b : ℤ} (n : ℕ) : ∀ {t s : ℕ} {p : ℤ}, At hK t p s {b} → 2 ≤ s → s % 2 = 1 →
    s + 2 * n < K → p < b → At hK (t + n) (p - n) (s + 2 * n) {b} := by
  induction n with
  | zero => intro t s p h _ _ _ _; exact at_congr h rfl (by simp) (by simp) rfl
  | succ n ih =>
    intro t s p h h2 h0 hs ha
    have h1 := at_carry h h2 (by omega) (by simp; omega)
    rw [ite_eq_right (by omega)] at h1
    exact at_congr (ih h1 (by omega) (by omega) (by omega) (by omega)) (by omega)
      (by push_cast; ring) (by ring) rfl

/-- The right pebble moves `m` cells outwards and the agent returns to the left pebble. -/
theorem half_R {m t : ℕ} {a b : ℤ} (hm : K = 2 * m + 2) (hab : a < b)
    (h : At hK t b 0 {a, b}) :
    At hK (t + (2 * m + (b - a).toNat)) a 1 {a, b + m} := by
  have h1 := at_R_mem h (by simp)
  have h2 : At hK (t + 1) (b + 1) 2 {a} := at_congr h1 rfl rfl rfl (by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h3 := carry_R (m - 1) h2 le_rfl rfl (by omega) (by omega)
  have h4 := at_put_R h3 (by omega) (by omega) (by omega) (by simp)
  have h5 : At hK (t + m + 1) (b + m - 1) 1 {a, b + m} := at_congr h4 (by omega) (by omega) rfl (by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have h6 := travel_L (Finset.card_pair (by omega)) (b + m - 1 - a).toNat h5 (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  exact at_congr h6 (by omega) (by omega) rfl rfl

/-- The left pebble moves `m` cells outwards and the agent returns to the right pebble. -/
theorem half_L {m t : ℕ} {a b : ℤ} (hm : K = 2 * m + 2) (hab : a < b)
    (h : At hK t a 1 {a, b}) :
    At hK (t + (2 * m + (b - a).toNat)) b 0 {a - m, b} ∧
      (frun (twoAgent K hK) (some 2) (t + m)).pos = a - m := by
  have h1 := at_L_mem h (by simp)
  have h2 : At hK (t + 1) (a - 1) 3 {b} := at_congr h1 rfl rfl rfl (by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega)
  have h3 := carry_L (m - 1) h2 (by omega) rfl (by omega) (by omega)
  have h4 := at_put_L h3 (by omega) (by omega) (by omega) (by simp)
  have h5 : At hK (t + m + 1) (a - m + 1) 0 {a - m, b} := at_congr h4 (by omega) (by omega) rfl (by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have h6 := travel_R (Finset.card_pair (by omega)) (b - (a - m + 1)).toNat h5 (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨at_congr h6 (by omega) (by omega) rfl rfl, ?_⟩
  obtain ⟨_, h7⟩ := at_congr h3 (show _ = t + m by omega) (show _ = a - m by omega) rfl rfl
  rw [h7]

/-- After `n` rounds the pebbles are at `-1 - mn` and `mn`; the cell `-mn` was visited. -/
theorem rounds {m : ℕ} (hm : K = 2 * m + 2) (n : ℕ) : ∃ t : ℕ, t ≤ 2 + 9 * m * n ^ 2 ∧
    At hK t (m * n) 0 {(-1 : ℤ) - m * n, (m : ℤ) * n} ∧
    ∃ t' ≤ t, (frun (twoAgent K hK) (some 2) t').pos ≤ -((m : ℤ) * n) := by
  induction n with
  | zero =>
    have h0 : At hK 0 0 0 ∅ := ⟨by omega, rfl⟩
    have h1 := at_R_drop h0 (by simp) (by simp)
    have h2 := at_L_drop h1 (by simp) (by simp)
    exact ⟨2, by simp, at_congr h2 rfl (by simp) rfl (by simp), 0, by omega,
      by simp [frun, finit]⟩
  | succ n ih =>
    obtain ⟨t, ht, h, -⟩ := ih
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = m * n := ⟨_, rfl⟩
    have hq' : (m : ℤ) * n = q := by rw [hq]; push_cast; rfl
    have hq2 : (m : ℤ) * ((n + 1 : ℕ) : ℤ) = q + m := by push_cast; rw [mul_add, hq']; ring
    rw [hq'] at h
    rw [hq2]
    have h1 := half_R hm (by omega) h
    obtain ⟨h2, h3⟩ := half_L hm (by omega) h1
    refine ⟨_, ?_, at_congr h2 rfl rfl rfl (by congr 1; ring),
      t + (2 * m + ((q : ℤ) - (-1 - q)).toNat) + m, by omega, by rw [h3]; omega⟩
    have e1 : ((q : ℤ) - (-1 - q)).toNat = 2 * q + 1 := by omega
    have e2 : ((q : ℤ) + m - (-1 - q)).toNat = 2 * q + m + 1 := by omega
    rw [e1, e2]
    have hm1 : 1 ≤ m := by omega
    have : 9 * m * (n + 1) ^ 2 = 9 * m * n ^ 2 + 18 * (m * n) + 9 * m := by ring
    rw [this, ← hq]; omega

/-- Moves of at most one cell visit every cell in between. -/
theorem visits_right (A : FSAgent K) (k t : ℕ) (z : ℤ) (h0 : 0 ≤ z)
    (h : z ≤ (frun A (some k) t).pos) : ∃ t' ≤ t, (frun A (some k) t').pos = z := by
  induction t with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 h⟩
  | succ t ih =>
    have := fstep_pos A (some k) (frun A (some k) t)
    change _ ∧ (frun A (some k) (t + 1)).pos ≤ _ at this
    by_cases hz : z ≤ (frun A (some k) t).pos
    · obtain ⟨t', ht', he⟩ := ih hz; exact ⟨t', by omega, he⟩
    · exact ⟨t + 1, le_rfl, by omega⟩

theorem visits_left (A : FSAgent K) (k t : ℕ) (z : ℤ) (h0 : z ≤ 0)
    (h : (frun A (some k) t).pos ≤ z) : ∃ t' ≤ t, (frun A (some k) t').pos = z := by
  induction t with
  | zero => exact ⟨0, le_rfl, le_antisymm h h0⟩
  | succ t ih =>
    have := (fstep_pos A (some k) (frun A (some k) t)).1
    change _ ≤ (frun A (some k) (t + 1)).pos at this
    by_cases hz : (frun A (some k) t).pos ≤ z
    · obtain ⟨t', ht', he⟩ := ih hz; exact ⟨t', by omega, he⟩
    · exact ⟨t + 1, le_rfl, by omega⟩

/-- A visit at round `t` bounds the first-hit cost. -/
theorem hitCost_le {A : FSAgent K} {k : Option ℕ} {z : ℤ} {t : ℕ}
    (h : (frun A k t).pos = z) : ∃ a ≤ t, hitCost A k z = some a := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hitCost_ne_none ⟨t, h⟩)
  refine ⟨a, ?_, ha⟩
  by_contra hlt
  exact ((firstHit_eq_some_iff _ _ _).mp ha).2 t (by omega) h

/-- After `n` rounds both cells at distance `d ≤ mn` were visited. -/
theorem twoAgent_cost {m : ℕ} (hm : K = 2 * m + 2) {n d : ℕ} (hd : d ≤ m * n) :
    ∃ T, worstHit (twoAgent K hK) (some 2) d = some T ∧ T ≤ 2 + 9 * m * n ^ 2 := by
  obtain ⟨t, ht, ⟨_, h1⟩, t', ht', h2⟩ := rounds (hK := hK) hm n
  have hd' : (d : ℤ) ≤ m * n := by exact_mod_cast hd
  obtain ⟨u, hu, hu'⟩ := visits_right _ 2 t d (by omega) (by rw [h1]; exact hd')
  obtain ⟨w, hw, hw'⟩ := visits_left _ 2 t' (-(d : ℤ)) (by omega) (h2.trans (by omega))
  obtain ⟨a, ha, ha'⟩ := hitCost_le hu'
  obtain ⟨b, hb, hb'⟩ := hitCost_le hw'
  refine ⟨max a b, ?_, by omega⟩
  unfold worstHit; rw [ha', hb']

theorem twoAgent_solves {m : ℕ} (hm : K = 2 * m + 2) : Solves (twoAgent K hK) (some 2) := by
  intro z
  have hm1 : 1 ≤ m := by omega
  obtain ⟨T, hT, -⟩ := twoAgent_cost (hK := hK) hm (Nat.le_mul_of_pos_left z.natAbs hm1)
  unfold worstHit at hT
  split at hT
  · rename_i a b ha hb
    rcases Int.natAbs_eq z with h | h
    · rw [h, ha]; simp
    · rw [h, hb]; simp
  · simp at hT

end Upper

/-- **[Dobrev2026Pebbles] Theorem 5, upper bound** (p. 267), with the constant `152`. -/
theorem thm5Upper_holds : thm5Upper := by
  refine ⟨152, fun K hK hev => ?_⟩
  obtain ⟨r, hr⟩ := hev
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : K = 2 * m + 2 := by omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨twoAgent K hK, twoAgent_solves hm, m, fun d hd => ?_⟩
  have hn : d ≤ m * (d / m + 1) := (Nat.lt_mul_div_succ d hm1).le
  obtain ⟨T, hT, hle⟩ := twoAgent_cost (hK := hK) hm hn
  refine ⟨T, hT, ?_⟩
  have h1 : m * (d / m + 1) ≤ 2 * d := by
    have := Nat.mul_div_le d m
    rw [mul_add]; omega
  have h2 : (m * (d / m + 1)) ^ 2 ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : m ≤ d ^ 2 := by nlinarith
  calc T * K ≤ (2 + 9 * m * (d / m + 1) ^ 2) * (4 * m) := Nat.mul_le_mul hle (by omega)
    _ = 8 * m + 36 * (m * (d / m + 1)) ^ 2 := by ring
    _ ≤ 8 * d ^ 2 + 36 * (2 * d) ^ 2 := by omega
    _ ≤ 152 * d ^ 2 := by nlinarith [sq_nonneg d]

end MobilityMatters.Survey.TreasureHunt.Rows.LinePebblesTwo
