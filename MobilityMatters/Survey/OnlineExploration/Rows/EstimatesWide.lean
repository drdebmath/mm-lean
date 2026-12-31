module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesReturn

@[expose] public section

/-!
# Online exploration, variant `estimates`: links dearer than a round trip, and a bound above `5/3` for `ϑ > 2`

Hub task #7462, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Result.**  For every `ϑ ≥ 5/3`, no algorithm has a ratio below `min((9 + 3 ϑ)/(7 + ϑ), √3)` (`ratio_ge_wide`).  This is
above `5/3`, the bound of `EstimatesReturn`, for every `ϑ > 2`, and it is `√3 = 1.732…` for `ϑ ≥ 2 √3 - 1 = 2.464…`.  It is the best
bound in the library for `2 < ϑ < 3` (`returnBound_le_wideBound`).  **Row E2 is not proved here**: it stays open for
`5/3 < ϑ < 15/4`, and for `5/3 < ϑ ≤ 2` the best bound is still `5/3`.

## The way back by hops, and the way out

Take a row of components `0, 1, …, k`, with cut `j` between component `j` and component `j + 1`.  A component may have
any type `P` of ports.  A way back may *hop*: it enters a component at a port and leaves it from the same port, without going
inside.  `w j a b` is the weight of the link at cut `j` from port `a` of component `j` to port `b` of component `j + 1`.

* `hop_le`: if the offline tour uses only links of weight at most `ω`, and all links weigh at most `(1 + σ) ω`, then the
  hop walk costs at most `k ω + ⌊k/2⌋ σ ω`, for any number of ports.  The hypothesis `hall` ranges over all pairs of ports, so it
  assumes that every link between consecutive components exists.
* `two_ge`: with two ports this is tight, among the walks with one port per component and one link per cut.

So (on paper only) more ports do not help on such a row.  A better level needs missing links, dear links on the offline tour,
a graph that is not a row, or links dearer than `(1 + σ) ω`, where `σ ω` is what a round trip of one component gains.  This
file takes the last way.  (`hop_le` assumes that the robot knows the ports of the offline tour.  No robot strategy is
formalised here.)

## The level

The graph is the two-port chain of `EstimatesLower`, and the adversary has the memory of `EstimatesLevels` (`memW`): from the
first moment with `m` unpaid cuts, the cuts not yet seen form a fixed path.  In the earlier files one number `σ` says both how dear a
link is and how much a round trip of a component gains.  Here they are two numbers.

* Links weigh `ω` or `(1 + σ) ω`, with `σ = ϑ - 1`.
* Every covering set of excursions of a component pays at least the floor `b` (`WideFloor`), and a round trip `b + s ω`, with
  `s ≤ σ`.  In terms of `Gadget` and `LoopPays`: `a + σ ω = b + s ω`.

## The argument

* *From port to port* (`wide_any`): `b + (1 + s) ω` per component, if `s K + 3 ≤ 2 m`, as in `EstimatesLevels`.
* *Round trips* (`wide_loop`).  On the fixed path the robot returns inside a component, for `s ω`, or takes a dear link, for
  `σ ω`, which serves at most two components.  So a component gains `k ω` with `k = min(s, σ/2)`, not `s ω/2`.  All but `m + 5`
  components gain this: a round trip pays at least `K (b + 2 ω) + k ω (K - 5 - m)`.
* *Growth.*  The next links can weigh `K ω` if `K (2 s - 1) ≤ k (K - 5 - m)`.  With `m` about `s K/2` this holds for large `K` if
  `2 s - 1 < k (1 - s/2)`.  For `k = s` this is `(1 + s)² < 3`; for `k = σ/2` it is `1 + s < (9 + 3 ϑ)/(7 + ϑ)`.  The ratio tends
  to `1 + s` (`ratio_ge_of_wide`).

`wide_gain`, `wide_any` and `wide_loop` follow the proofs of `gain`, `level_any` and `level_loop` of `EstimatesLevels`, which
have `s = σ` and `k = σ/2` built in and cannot be applied here.  Everything else about the level is used from there.

## Status

| source | Lean | status |
|---|---|---|
| (none) hop walk back over a row, any ports | `hop_le` | PROVED (hypotheses: `hy` offline links at most `ω`; `hall` the link between ANY two ports of consecutive components weighs at most `(1 + σ) ω`, so all links exist) |
| (none) the bound is tight with two ports | `two_ge`, `two_offline`, `hop_exact` | PROVED (hypotheses: `0 ≤ σ`, `0 ≤ ω`; one port per component, one link per cut) |
| (none) one more level, links dearer than a round trip | `wideGadget`, `wide_any`, `wide_loop` | PROVED (hypotheses: `0 < ω`, `LoopPays G`, `WideFloor G b`, `a + σ ω = b + s ω`, `0 ≤ s ≤ 1`, `s ≤ σ`, `0 ≤ k ≤ s`, `2 k ≤ σ`, `0 < K`, `0 < m`, `s K + 3 ≤ 2 m`, `K (2 s - 1) ≤ k (K - 5 - m)`) |
| (none) the recursive instance | `exists_wide` | PROVED (hypotheses: those on `σ, s, k, K, m`) |
| [Gehnen2025Graph] Thm 3 p. 7 with `min((9 + 3 ϑ)/(7 + ϑ), √3)` for `min(ϑ, 2)` | `ratio_ge_wide` | PROVED (hypotheses: the algorithm explores every instance; `5/3 ≤ θ`; `0 < ε`) |
| the same with `√3` | `ratio_ge_sqrt_three` | PROVED (hypotheses: the algorithm explores every instance; `2 √3 - 1 ≤ θ`; `0 < ε`) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_wideBound`, `returnBound_le_wideBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 15/4` |
| (none) with links of at most `(1 + σ) ω` no rule on a two-port chain gains more than `σ/2 · ω` per component | none | NOT STATED: argument on paper only |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 15/4`, and any bound above `5/3` for `ϑ ≤ 2`.
* A robot strategy with ratio `5/3 + o(1)` on a class of two-port chains.
* Rows with missing links, offline tours with dear links, cycles and trees of components; randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesWide

/-! ## The way back over a row of components -/

section hops

open Finset

variable {P : Type}

/-- The hop walk back: at even components the port where the offline traversal leaves, at odd components the port
where it enters. -/
def hop (x y : ℕ → P) (j : ℕ) : P := if j % 2 = 0 then y j else x j

/-- Cost of a port sequence `z` over the cuts `0, …, k - 1`: the link at cut `j` goes from port `z j` of component `j`
to port `z (j + 1)` of component `j + 1`. -/
def hopCost (w : ℕ → P → P → ℝ) (z : ℕ → P) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, w j (z j) (z (j + 1))

theorem hopCost_zero (w : ℕ → P → P → ℝ) (z : ℕ → P) : hopCost w z 0 = 0 := by
  simp [hopCost]

theorem hopCost_succ (w : ℕ → P → P → ℝ) (z : ℕ → P) (n : ℕ) :
    hopCost w z (n + 1) = hopCost w z n + w n (z n) (z (n + 1)) := by
  unfold hopCost
  rw [sum_range_succ]

theorem hop_even {x y : ℕ → P} {j : ℕ} (h : j % 2 = 0) : hop x y j = y j := by
  simp [hop, h]

theorem hop_odd {x y : ℕ → P} {j : ℕ} (h : j % 2 = 1) : hop x y j = x j := by
  simp [hop, h]

/-- The way back by hops pays at most one dear link for two cuts, whatever the ports. -/
theorem hop_le (σ ω : ℝ) (x y : ℕ → P) (w : ℕ → P → P → ℝ) (k : ℕ)
    (hy : ∀ j < k, w j (y j) (x (j + 1)) ≤ ω)
    (hall : ∀ j < k, ∀ a b, w j a b ≤ (1 + σ) * ω) :
    hopCost w (hop x y) k ≤ (k : ℝ) * ω + ((k / 2 : ℕ) : ℝ) * (σ * ω) := by
  induction k with
  | zero => simp [hopCost_zero]
  | succ n ih =>
    have ih' := ih (fun j hj => hy j (by omega)) (fun j hj => hall j (by omega))
    rw [hopCost_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e : (n + 1) / 2 = n / 2 := by omega
      have h1 : (n + 1) % 2 = 1 := by omega
      have hw : w n (hop x y n) (hop x y (n + 1)) ≤ ω := by
        rw [hop_even h, hop_odd h1]
        exact hy n (by omega)
      rw [e]
      push_cast
      linarith
    · have e : (n + 1) / 2 = n / 2 + 1 := by omega
      have hw : w n (hop x y n) (hop x y (n + 1)) ≤ ω + σ * ω := by
        have := hall n (by omega) (hop x y n) (hop x y (n + 1))
        linarith [show (1 + σ) * ω = ω + σ * ω by ring]
      calc hopCost w (hop x y) n + w n (hop x y n) (hop x y (n + 1))
          ≤ ((n : ℝ) * ω + ((n / 2 : ℕ) : ℝ) * (σ * ω)) + (ω + σ * ω) := add_le_add ih' hw
        _ = (((n + 1 : ℕ) : ℝ)) * ω + (((n + 1) / 2 : ℕ) : ℝ) * (σ * ω) := by
          rw [e]
          push_cast
          ring

/-- The two-port instance: links from port `true` to port `false` are cheap, all others dear. -/
def two (σ ω : ℝ) (_ : ℕ) (a b : Bool) : ℝ := if a = true ∧ b = false then ω else (1 + σ) * ω

/-- In `two`, the offline traversal (leave at `true`, enter at `false`) uses cheap links only. -/
theorem two_offline (σ ω : ℝ) (j : ℕ) : two σ ω j true false = ω := by
  simp [two]

theorem two_ge_one {σ ω : ℝ} (hσ : 0 ≤ σ) (hω : 0 ≤ ω) (j : ℕ) (a b : Bool) : ω ≤ two σ ω j a b := by
  unfold two
  split_ifs
  · exact le_refl ω
  · nlinarith [mul_nonneg hσ hω]

/-- Two consecutive cuts of `two` are never both cheap. -/
theorem two_pair {σ ω : ℝ} (hσ : 0 ≤ σ) (hω : 0 ≤ ω) (z : ℕ → Bool) (j : ℕ) :
    2 * ω + σ * ω ≤ two σ ω j (z j) (z (j + 1)) + two σ ω (j + 1) (z (j + 1)) (z (j + 1 + 1)) := by
  have h1 := two_ge_one hσ hω j (z j) (z (j + 1))
  have h2 := two_ge_one hσ hω (j + 1) (z (j + 1)) (z (j + 1 + 1))
  cases hz : z (j + 1) with
  | false =>
    have : two σ ω (j + 1) false (z (j + 1 + 1)) = (1 + σ) * ω := by simp [two]
    rw [hz] at h1
    rw [this]
    nlinarith
  | true =>
    have : two σ ω j (z j) true = (1 + σ) * ω := by simp [two]
    rw [hz] at h2
    rw [this]
    nlinarith

/-- In `two`, every port sequence pays at least one dear link for two cuts. -/
theorem two_ge {σ ω : ℝ} (hσ : 0 ≤ σ) (hω : 0 ≤ ω) (z : ℕ → Bool) (k : ℕ) :
    (k : ℝ) * ω + ((k / 2 : ℕ) : ℝ) * (σ * ω) ≤ hopCost (two σ ω) z k := by
  have key : ∀ n : ℕ,
      ((n : ℝ) * ω + ((n / 2 : ℕ) : ℝ) * (σ * ω) ≤ hopCost (two σ ω) z n) ∧
      (((n + 1 : ℕ) : ℝ) * ω + (((n + 1) / 2 : ℕ) : ℝ) * (σ * ω) ≤ hopCost (two σ ω) z (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [hopCost_zero], ?_⟩
      rw [hopCost_succ, hopCost_zero]
      have := two_ge_one hσ hω 0 (z 0) (z (0 + 1))
      simp only [Nat.zero_add, Nat.reduceDiv, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, one_mul] at this ⊢
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [hopCost_succ, hopCost_succ, e]
      have hp := two_pair hσ hω z m
      have := ih.1
      push_cast at this ⊢
      nlinarith
  exact (key k).1

/-- Both halves: the hop walk achieves `k ω + ⌊k/2⌋ σ ω` on every row with cheap offline links, and on the two-port
instance `two` no port sequence does better. -/
theorem hop_exact {σ ω : ℝ} (hσ : 0 ≤ σ) (hω : 0 ≤ ω) (k : ℕ) :
    (∀ (P : Type) (x y : ℕ → P) (w : ℕ → P → P → ℝ),
      (∀ j < k, w j (y j) (x (j + 1)) ≤ ω) → (∀ j < k, ∀ a b, w j a b ≤ (1 + σ) * ω) →
        hopCost w (hop x y) k ≤ (k : ℝ) * ω + ((k / 2 : ℕ) : ℝ) * (σ * ω)) ∧
    (∀ j, two σ ω j true false = ω) ∧
    (∀ z : ℕ → Bool, (k : ℝ) * ω + ((k / 2 : ℕ) : ℝ) * (σ * ω) ≤ hopCost (two σ ω) z k) :=
  ⟨fun _ x y w hy hall => hop_le σ ω x y w k hy hall, two_offline σ ω, fun z => two_ge hσ hω z k⟩

end hops

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesExit (dear chainGadget)
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels
open MobilityMatters.Survey.OnlineExploration.EstimatesReturn (returnBound needsAt_returnBound)

/-! ## A level with links dearer than the round trip of a component -/

section wide

variable {σ a p ω b s k : ℝ} {G : Gadget σ a p ω} {K : ℕ}

variable (G) in
/-- Every covering set of excursions pays at least `b`.  In a `Gadget` the number `a` fixes the payment `a + σ ω` of a
round trip; with `a < b` the round trip pays only `a + σ ω - b` more than the floor, less than a dear link does. -/
def WideFloor (b : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → b ≤ esum (G.W Es.flatten) Es

variable {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- The floor of a component of the chain. -/
theorem wide_inside (hF : WideFloor G b) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    {j : ℕ} (hj : j < K) : b ≤ inside G Es j :=
  hF _ (subs_valid hV j) (subs_cover hC hj)

/-- **What is paid above the floor**: `s ω` for each paying owner, and `k ω` for each component on the fixed path, if half
of the dear links at its two cuts covers it.  (`EstimatesLevels.gain` is the case `s = σ`, `k = σ/2`.) -/
theorem wide_gain (hF : WideFloor G b) (h0 : 0 ≤ σ) (hω : 0 < ω) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {m : ℕ}
    (S Q : Finset ℕ)
    (hS : ∀ l ∈ S, l ≤ K ∧ ¬ onPath G m l Es.flatten ∧ ∃ j e, Owns G.port Es.flatten l j e ∧
      b + s * ω ≤ inside G Es j + σ * ω * dear G.port l Es)
    (hQ : ∀ j ∈ Q, j < K ∧ onPath G m j Es.flatten ∧ onPath G m (j + 1) Es.flatten ∧
      b + k * ω ≤ inside G Es j + σ * ω / 2 * (offPath G.port j Es + offPath G.port (j + 1) Es)) :
    K * b + (S.card * (s * ω) + Q.card * (k * ω)) ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es := by
  classical
  obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
  have hq : 0 ≤ σ * ω := by positivity
  have hS' : ∀ l ∈ S, ∃ e, Owns G.port Es.flatten l (J l) e ∧
      b + s * ω ≤ inside G Es (J l) + σ * ω * dear G.port l Es := by
    intro l hl
    obtain ⟨-, -, j, e, h1, h2⟩ := hS l hl
    rw [(hJE l j e h1).1]; exact ⟨e, h1, h2⟩
  have i1 := charge (a := b) (K := K) (X := inside G Es) (S := S) (Q := Q) (J := J)
    (fun j hj => wide_inside hF hV hC (Finset.mem_range.1 hj)) (by
      intro l hl l' hl' h
      obtain ⟨e, h1, -⟩ := hS' l hl
      obtain ⟨e', h2, -⟩ := hS' l' hl'
      have h : J l = J l' := h
      rw [h] at h1
      exact owns_inj hV h1 h2) (by
      intro l hl
      obtain ⟨e, ⟨w, -, -, h, -⟩, -⟩ := hS' l hl
      exact Finset.mem_range.2 h) (fun j hj => Finset.mem_range.2 (hQ j hj).1) (by
      intro l hl hj
      obtain ⟨e, ⟨w, -, -, -, h⟩, -⟩ := hS' l hl
      obtain ⟨-, h1, h2, -⟩ := hQ _ hj
      have h3 := (hS l hl).2.1
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · rw [← h] at h1; exact h3 h1
      · rw [← h] at h2; exact h3 h2)
  let D := (Finset.range (K + 1)).filter (fun l => onPath G m l Es.flatten)
  have hSD : Disjoint S D := Finset.disjoint_left.2 (fun l hl h => (hS l hl).2.1 (Finset.mem_filter.1 h).2)
  have i2 : ∑ l ∈ S, σ * ω * (dear G.port l Es : ℝ) + ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) ≤
      ∑ l ∈ Finset.range (K + 1), σ * ω * (costly G m l Es : ℝ) := by
    have e1 : ∑ l ∈ S, σ * ω * (dear G.port l Es : ℝ) = ∑ l ∈ S, σ * ω * (costly G m l Es : ℝ) :=
      Finset.sum_congr rfl (fun l hl => by unfold costly; rw [ite_eq_right (hS l hl).2.1])
    have e2 : ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) = ∑ l ∈ D, σ * ω * (costly G m l Es : ℝ) :=
      Finset.sum_congr rfl (fun l hl => by unfold costly; rw [ite_eq_left (Finset.mem_filter.1 hl).2])
    rw [e1, e2, ← Finset.sum_union hSD]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (fun l hl => ?_) (Finset.filter_subset _ _))
      (fun l _ _ => by positivity)
    have := (hS l hl).1
    exact Finset.mem_range.2 (by omega)
  have i3 : ∑ _l ∈ S, s * ω ≤ ∑ l ∈ S, ((inside G Es (J l) - b) + σ * ω * (dear G.port l Es : ℝ)) :=
    Finset.sum_le_sum (fun l hl => by obtain ⟨e, -, h⟩ := hS' l hl; linarith)
  have i4 : ∑ _j ∈ Q, k * ω ≤ ∑ j ∈ Q, ((inside G Es j - b) + (σ * ω * (offPath G.port j Es : ℝ) +
      σ * ω * (offPath G.port (j + 1) Es : ℝ)) / 2) :=
    Finset.sum_le_sum (fun j hj => by have := (hQ j hj).2.2.2; linarith)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at i3
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib] at i4
  have i5 : ∑ j ∈ Q, σ * ω * (offPath G.port j Es : ℝ) ≤ ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun l _ _ => by positivity)
    have := hQ j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), this.2.1⟩
  have i6 : ∑ j ∈ Q, σ * ω * (offPath G.port (j + 1) Es : ℝ) ≤ ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) := by
    rw [← Finset.sum_image (f := fun l => σ * ω * (offPath G.port l Es : ℝ)) (g := fun j => j + 1)
      (fun x _ y _ h => Nat.succ_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by positivity)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    have := hQ j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), this.2.2.1⟩
  linarith

/-- **Every covering set of excursions** pays `b + (1 + s) ω` per component. -/
theorem wide_any (hF : WideFloor G b) (h0 : 0 ≤ σ) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K) {m : ℕ} (hm : 0 < m)
    (hmK : s * K + 3 ≤ 2 * m) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    K * (b + (1 + s) * ω) ≤ esum (memW G m Es.flatten) Es := by
  classical
  have hq : 0 ≤ s * ω := by positivity
  rw [cost_eq hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨N, hN⟩ := cnt_parity hV
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  · have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
      (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
    have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 := wide_gain (s := 0) (k := 0) hF h0 hω hV hC (m := m) ∅ ∅ (by simp) (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    have h5 : 0 ≤ (1 - s) * (ω * K) := by
      have : 0 ≤ 1 - s := by linarith
      positivity
    nlinarith
  · have hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1 := fun l hl => by rw [hN l hl, hN2]
    -- the number of crossings
    have h2 : (K + 1) + 2 * (thrice Es).card ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
      have : ∑ l ∈ Finset.range (K + 1), (1 + if 3 ≤ cnt l Es then 2 else 0) ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have := hodd l (by have := Finset.mem_range.1 hl; omega)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range] at this
      simp only [smul_eq_mul, mul_one] at this
      unfold thrice
      omega
    have h2 : ((K : ℝ) + 1) + 2 * (thrice Es).card ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
    -- a set of owners
    have main : ∀ B : Finset ℕ, (∀ l ∈ B, l ≤ K ∧ ¬ onPath G m l Es.flatten ∧ ∃ j e, Owns G.port Es.flatten l j e) →
        K * b + s * ω * (B.card - (thrice Es).card) ≤ ∑ j ∈ Finset.range K, inside G Es j +
          ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es := by
      intro B hB
      have hB' : ∀ l ∈ B, ∃ j, Owns G.port Es.flatten l j (E l) := by
        intro l hl
        obtain ⟨-, -, j, e, h⟩ := hB l hl
        rw [(hJE l j e h).2]; exact ⟨j, h⟩
      have k1 := card_once hV hC hodd B hB'
      have k2 := wide_gain (s := s) (k := 0) hF h0 hω hV hC (m := m) (B.filter (fun l => cnt (E l) Es = 1)) ∅ (by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
        obtain ⟨j, hj⟩ := hB' l h5
        exact ⟨(hB l h5).1, (hB l h5).2.1, j, _, hj, hs ▸ owner_pays h0 hω hL hV hC hj h6⟩) (by simp)
      have k1 : (B.card : ℝ) ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card := by exact_mod_cast k1
      have k3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 k1) hq
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at k2
      linarith
    by_cases hex : ∃ g, g <+: Es.flatten ∧ m ≤ (unpaid G g).card
    · obtain ⟨g, g1, g2, g3, -, g5⟩ := first_unpaid h0 hω hm (flat_chain hV) hex
      have k1 := main (unpaid G g) (by
        intro l hl
        obtain ⟨j, e, h5, -⟩ := unpaid_owns hl
        refine ⟨by unfold unpaid at hl; have := Finset.mem_range.1 (Finset.mem_filter.1 hl).1; omega, fun h => ?_, j, e, ?_⟩
        · obtain ⟨w, h6, -⟩ := h5
          obtain ⟨h7, h8⟩ := owner_some h6
          exact (g5 l).1 h w h7 h8
        · obtain ⟨r, hr⟩ := g1
          rw [← hr]; exact h5.append r)
      have k2 := unpaid_le h0 hω hL hK hV hC hodd g1 g2
      have k2 : ((unpaid G g).card : ℝ) ≤ (thrice Es).card + 2 := by exact_mod_cast k2
      have g3 : (m : ℝ) ≤ (unpaid G g).card := by exact_mod_cast g3
      -- `2 T + s (U - T) ≥ 2 m - 4 + 2 s ≥ s K - 1`
      have k3 : s * K - 1 ≤ 2 * ((thrice Es).card : ℝ) + s * ((unpaid G g).card - (thrice Es).card) := by
        nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ 2 - s)]
      have k4 := mul_le_mul_of_nonneg_left k3 hω.le
      nlinarith
    · have hD : ∀ l, ¬ onPath G m l Es.flatten := fun l ⟨g, h5, h6, _⟩ => hex ⟨g, h5, h6⟩
      have k1 := main (Finset.Ico 1 K) (by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hl
        exact ⟨by omega, hD l, inner_owns hC h5 h6⟩)
      rw [Nat.card_Ico, Nat.cast_sub hK, Nat.cast_one] at k1
      have k5 : (0 : ℝ) ≤ (thrice Es).card := Nat.cast_nonneg _
      have k6 : 0 ≤ ω * ((2 - s) * (thrice Es).card + (1 - s)) := by
        have : 0 ≤ 1 - s := by linarith
        have : 0 ≤ 2 - s := by linarith
        positivity
      nlinarith

/-- **A round trip pays `2 ω` per component, and `k ω` more** for all but `m + 5` components: it returns inside, for
`s ω`, or takes a dear link, for `σ ω ≥ 2 k ω`, which serves two components. -/
theorem wide_loop (hF : WideFloor G b) (h0 : 0 ≤ σ) (hk0 : 0 ≤ k) (hks : k ≤ s) (hkσ : 2 * k ≤ σ)
    (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K) {m : ℕ} (hm : 0 < m)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hl : Loop Es) : K * b + 2 * K * ω + k * ω * (K - 5 - m) ≤ esum (memW G m Es.flatten) Es := by
  classical
  have hq : 0 ≤ k * ω := by positivity
  rw [cost_eq hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l _ => loop_even hV hC hl l)
    (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
  have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left h2 hω.le
  suffices H : K * b + k * ω * ((K : ℝ) - 5 - m) ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es by
    linarith
  have hsk : k * ω ≤ s * ω := mul_le_mul_of_nonneg_right hks hω.le
  by_cases hex : ∃ g, g <+: Es.flatten ∧ m ≤ (unpaid G g).card
  · obtain ⟨g, g1, g2, -, g4, g5⟩ := first_unpaid h0 hω hm (flat_chain hV) hex
    have hgc : g.IsChain (Flat G.Adj G.port) := (flat_chain hV).prefix g1
    let D := (Finset.range (K + 1)).filter (fun l => onPath G m l Es.flatten)
    let S := (Finset.Ico 1 K \ D) \ unpaid G g
    let Q := D.filter (fun l => l < K ∧ l + 1 ∈ D)
    have hSc : K ≤ S.card + D.card + m + 3 := by
      have k1 := Finset.le_card_sdiff D (Finset.Ico 1 K)
      have k2 := Finset.le_card_sdiff (unpaid G g) (Finset.Ico 1 K \ D)
      rw [Nat.card_Ico] at k1
      show K ≤ ((Finset.Ico 1 K \ D) \ unpaid G g).card + D.card + m + 3
      omega
    -- no visited node between two untouched cuts
    obtain ⟨b, hb⟩ : ∃ b, g.head? = some (Sum.inl b) := by
      cases hE : Es with
      | nil => rw [hE] at hC; exact absurd (hC (Sum.inl false)) (by simp)
      | cons E Fs =>
        obtain ⟨h1, -, ⟨b, hb⟩, -⟩ := hV E (by rw [hE]; simp)
        refine ⟨b, ?_⟩
        have h2 : Es.flatten.head? = some (Sum.inl b) := by
          rw [hE, List.flatten_cons, List.head?_append_of_ne_nil _ h1, hb]
        obtain ⟨r, hr⟩ := g1
        rw [← h2, ← hr]; exact (List.head?_append_of_ne_nil _ g2).symm
    have hun : ∀ l, onPath G m l Es.flatten → fcnt G l g = 0 := by
      intro l hl
      unfold fcnt
      refine (stepSum_congr (g := fun _ _ => 0) _ (fun u v hs => ite_eq_right ?_)).trans (stepSum_zero _)
      rintro ⟨h5, h6⟩
      have h7 := h5.port_of_ne (cross_ne G h6)
      have h8 := h5.pos
      have h9 := (g5 l).1 hl u (step_both hs).1
      refine h9 ⟨h7.1, ?_⟩
      unfold cross at h6; omega
    have hQc : D.card ≤ Q.card + 2 := by
      have k1 : D.card = Q.card + (D.filter (fun l => ¬ (l < K ∧ l + 1 ∈ D))).card :=
        (Finset.card_filter_add_card_filter_not (s := D) (fun l => l < K ∧ l + 1 ∈ D)).symm
      have k2 : D.filter (fun l => ¬ (l < K ∧ l + 1 ∈ D)) ⊆ D.filter (fun l => l < K ∧ l + 1 ∉ D) ∪ {K} := by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
        have h7 := Finset.mem_range.1 (Finset.mem_filter.1 h5).1
        by_cases h8 : l < K
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h5, h8, fun h => h6 ⟨h8, h⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.2 (by omega))
      have k3 : (D.filter (fun l => l < K ∧ l + 1 ∉ D)).card ≤ 1 := by
        rw [Finset.card_le_one]
        have hlt : ∀ l ∈ D.filter (fun l => l < K ∧ l + 1 ∉ D), ∀ l' ∈ D.filter (fun l => l < K ∧ l + 1 ∉ D),
            ¬ l < l' := by
          intro l hl l' hl' hlt
          obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hl
          obtain ⟨h5', h6', -⟩ := Finset.mem_filter.1 hl'
          have d1 := (Finset.mem_filter.1 h5).2
          have d2 := (Finset.mem_filter.1 h5').2
          have d3 : ¬ onPath G m (l + 1) Es.flatten :=
            fun h => h7 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
          rw [g5] at d3
          push Not at d3
          obtain ⟨v, hv, hv1, hv2⟩ := d3
          have d4 : pos v = l + 2 := by
            rcases hv2 with h | h
            · exact absurd ⟨hv1, Or.inr h⟩ ((g5 l).1 d1 v hv)
            · omega
          have d5 : l' ≠ l + 1 := by rintro rfl; exact h7 h5'
          exact zone_empty hK hlt h6'.le hgc hb (hun l d1) (hun l' d2) v hv ⟨by omega, by omega⟩
        intro l hl l' hl'
        have := hlt l hl l' hl'
        have := hlt l' hl' l hl
        omega
      have k4 := (Finset.card_le_card k2).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at k4
      omega
    have H := wide_gain (s := s) (k := k) hF h0 hω hV hC (m := m) S Q (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hl
      obtain ⟨h5, h7⟩ := Finset.mem_sdiff.1 h5
      obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 h5
      have h10 : ¬ onPath G m l Es.flatten := fun h => h7 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
      obtain ⟨j, e, h11⟩ := inner_owns hC h8 h9
      refine ⟨by omega, h10, j, e, h11, ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, owner G.port g l = some w := by
        refine Option.ne_none_iff_exists'.1 (fun h => h10 ?_)
        exact (g5 l).2 (owner_none.1 h)
      obtain ⟨w', k1, k2, k3, -⟩ := h11
      obtain ⟨r, hr⟩ := g1
      have k4 := owner_append hw r
      rw [hr, k1] at k4
      obtain rfl := Option.some.inj k4
      have k5 : ¬ pay G l j g < a + σ * ω := fun h => h6 (by
        unfold unpaid
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w', j, hw, k2, k3, h⟩)
      have k6 := pay_mono h0 hω (r := r) (j := j) hgc hw
      rw [hr, pay_flat hK hV] at k6
      linarith) (by
      intro j hj
      obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hj
      refine ⟨h6, (Finset.mem_filter.1 h5).2, (Finset.mem_filter.1 h7).2, ?_⟩
      by_cases h8 : offPath G.port j Es = 0 ∧ offPath G.port (j + 1) Es = 0
      · have := path_pays hL hV hC hl h6 h8.1 h8.2
        rw [h8.1, h8.2]; simp only [Nat.cast_zero, add_zero, mul_zero]; linarith
      · have h9 : 1 ≤ offPath G.port j Es + offPath G.port (j + 1) Es := by omega
        have h9 : (1 : ℝ) ≤ (offPath G.port j Es : ℝ) + offPath G.port (j + 1) Es := by exact_mod_cast h9
        have := wide_inside hF hV hC h6
        have h10 : k * ω ≤ σ * ω / 2 := by nlinarith
        have h11 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ σ * ω / 2)
        linarith)
    refine le_trans ?_ H
    have hSc : (K : ℝ) ≤ S.card + D.card + m + 3 := by exact_mod_cast hSc
    have hQc : (D.card : ℝ) ≤ Q.card + 2 := by exact_mod_cast hQc
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (by linarith : (K : ℝ) - 5 - m ≤ S.card + Q.card) hq
    have := mul_le_mul_of_nonneg_left hsk hS0
    linarith
  · have hD : ∀ l, ¬ onPath G m l Es.flatten := fun l ⟨g, h5, h6, _⟩ => hex ⟨g, h5, h6⟩
    have hU : (unpaid G Es.flatten).card < m := not_le.1 (fun h => hex ⟨_, List.prefix_refl _, h⟩)
    let S := Finset.Ico 1 K \ unpaid G Es.flatten
    have hSc : K ≤ S.card + m + 1 := by
      have k1 := Finset.le_card_sdiff (unpaid G Es.flatten) (Finset.Ico 1 K)
      rw [Nat.card_Ico] at k1
      show K ≤ (Finset.Ico 1 K \ unpaid G Es.flatten).card + m + 1
      omega
    have H := wide_gain (s := s) (k := k) hF h0 hω hV hC (m := m) S ∅ (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hl
      obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 h5
      obtain ⟨j, e, h11⟩ := inner_owns hC h8 h9
      refine ⟨by omega, hD l, j, e, h11, ?_⟩
      obtain ⟨w, k1, k2, k3, -⟩ := h11
      rw [← pay_flat hK hV, ← hs]
      refine not_lt.1 (fun h => h6 ?_)
      unfold unpaid
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w, j, k1, k2, k3, h⟩) (by simp)
    refine le_trans ?_ H
    have hSc : (K : ℝ) ≤ S.card + m + 1 := by exact_mod_cast hSc
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (by linarith : (K : ℝ) - 5 - m ≤ S.card) hq
    have := mul_le_mul_of_nonneg_left hsk hS0
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    linarith

/-- **The level**: a chain of `K` components with the memory of `EstimatesLevels`.  Its links weigh `ω` or `(1 + σ) ω`; a
round trip of a component pays only `s ω` more than its floor `b`. -/
noncomputable def wideGadget (h0 : 0 ≤ σ) (hω : 0 < ω) (G : Gadget σ a p ω) (hL : LoopPays G) (hF : WideFloor G b)
    (hs : a + σ * ω = b + s * ω) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hk0 : 0 ≤ k) (hks : k ≤ s) (hkσ : 2 * k ≤ σ)
    {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (hm1 : s * K + 3 ≤ 2 * m) (hm2 : K * (2 * s - 1) ≤ k * (K - 5 - m)) :
    Gadget σ (K * (b + (1 + s) * ω) + (s - σ) * (K * ω)) (K * p + (K + 1) * ω) (K * ω) where
  V := Bool ⊕ (Fin K × G.V)
  fin := by have := G.fin; infer_instance
  Adj := SAdj G.Adj G.port
  adj_symm := (chainGadget h0 hω hω.le G K).adj_symm
  adj_irrefl := (chainGadget h0 hω hω.le G K).adj_irrefl
  port := Sum.inl
  port_ne := by simp
  conn := (chainGadget h0 hω hω.le G K).conn
  lo := glue (fun _ => G.lo) (fun _ _ => ω) ω
  lo_symm := (chainGadget h0 hω hω.le G K).lo_symm
  lo_pos := (chainGadget h0 hω hω.le G K).lo_pos
  W := memW G m
  W_symm h := glue_symm (fun _ => G.W_symm _) (fun u v => by
    have e : PathLink G.port u v ↔ PathLink G.port v u :=
      ⟨fun ⟨l, h⟩ => ⟨l, h.symm⟩, fun ⟨l, h⟩ => ⟨l, h.symm⟩⟩
    unfold memLink
    rw [min_comm (pos u) (pos v), linkW_symm σ ω G.port h u v]
    by_cases hp : PathLink G.port u v
    · rw [ite_eq_left (c := PathLink G.port u v) hp, ite_eq_left (c := PathLink G.port v u) (e.1 hp)]
    · rw [ite_eq_right (c := PathLink G.port u v) hp,
        ite_eq_right (c := PathLink G.port v u) (fun h => hp (e.2 h))])
  lo_le h := glue_le (fun _ => G.lo_le _) (fun u v => by
    unfold memLink
    split_ifs
    · exact le_rfl
    · nlinarith
    · exact linkW_ge G h0 hω h u v) le_rfl
  le_hi h u v := by
    rw [← glue_mul]
    refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
    unfold memLink linkW
    split_ifs <;> nlinarith
  stable h v x y hxy hm := by
    classical
    rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
    · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), memW G m h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
          G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
      rw [key, key, List.filterMap_append]
      refine W_append h' ?_ _
      rcases hm with hm | hm
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
    · have hne : pos x ≠ pos y := by omega
      obtain ⟨z, hz, hzc⟩ : ∃ z ∈ h, atCut G.port (min (pos x) (pos y)) z := by
        rcases hm with hm | hm
        · exact ⟨x, hm, p1, by omega⟩
        · exact ⟨y, hm, p2, by omega⟩
      have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), memW G m h' x y = memLink G m h' x y := by
        intro h'; unfold memW glue; rw [ite_eq_right hne]
      have ho : owner G.port (h ++ [v]) (min (pos x) (pos y)) = owner G.port h (min (pos x) (pos y)) := by
        cases hc : owner G.port h (min (pos x) (pos y)) with
        | none => exact absurd hzc (owner_none.1 hc z hz)
        | some w => exact owner_append hc [v]
      rw [key, key]
      unfold memLink linkW
      rw [ho]
      simp only [onPath_append hz hzc [v]]
  any _ hV hC := by
    refine le_trans ?_ (wide_any hF h0 hs0 h1 hs hω hL hK hm hm1 hV hC)
    have : 0 ≤ (σ - s) * (K * ω) := mul_nonneg (sub_nonneg.2 hsσ) (by positivity)
    linarith
  closed E hV hC hE := by
    have := wide_loop (Es := [E]) hF h0 hk0 hks hkσ hs hω hL hK hm hV (by simpa using hC) ⟨by simp, by simpa using hE⟩
    rw [List.flatten_singleton] at this
    simp only [esum_cons, esum_nil, add_zero] at this
    have h5 := mul_le_mul_of_nonneg_left hm2 hω.le
    linarith
  tour _ hV hC := level_tour hV hC m

end wide

/-! ## The recursion -/

/-- **The recursive instance** of depth `n`: the robot pays `(1 + s) K ^ n` per level, the offline tour about `K ^ n`. -/
theorem exists_wide {σ s k : ℝ} (h0 : 0 ≤ σ) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hk0 : 0 ≤ k) (hks : k ≤ s)
    (hkσ : 2 * k ≤ σ) {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (hm1 : s * K + 3 ≤ 2 * m)
    (hm2 : K * (2 * s - 1) ≤ k * (K - 5 - m)) : ∀ n : ℕ, ∃ a b p ω : ℝ,
      b = n * (1 + s) * K ^ n ∧ p = K ^ n * (1 + n * ((K + 1) / K)) ∧ ω = K ^ n ∧ a + σ * ω = b + s * ω ∧
        ∃ G : Gadget σ a p ω, LoopPays G ∧ WideFloor G b
  | 0 => by
    obtain ⟨G, hG⟩ := exists_base hs0 h1
    have hc : (s - σ) + σ * 1 = 0 + s * 1 := by ring
    refine ⟨s - σ, 0, 1, 1, by simp, by simp, by simp, hc, {
      V := G.V
      fin := G.fin
      Adj := G.Adj
      adj_symm := G.adj_symm
      adj_irrefl := G.adj_irrefl
      port := G.port
      port_ne := G.port_ne
      conn := G.conn
      lo := G.lo
      lo_symm := G.lo_symm
      lo_pos := G.lo_pos
      W := G.W
      W_symm := G.W_symm
      lo_le := G.lo_le
      le_hi := fun h x y => (G.le_hi h x y).trans
        (mul_le_mul_of_nonneg_right (by linarith) (G.lo_pos x y).le)
      stable := G.stable
      any := fun Es hV hC => (sub_nonpos.2 hsσ).trans (G.any Es hV hC)
      closed := fun E hV hC hE => hc.le.trans (G.closed E hV hC hE)
      tour := G.tour }, fun Es hV hC hl => hc.le.trans (hG Es hV hC hl), fun Es hV hC => G.any Es hV hC⟩
  | n + 1 => by
    obtain ⟨a, b, p, ω, hb, hp, hw, hs, G, hL, hF⟩ := exists_wide h0 hs0 h1 hsσ hk0 hks hkσ hK hm hm1 hm2 n
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hω : 0 < ω := by rw [hw]; positivity
    refine ⟨_, K * (b + (1 + s) * ω), _, _, ?_, ?_, ?_, ?_,
      wideGadget h0 hω G hL hF hs hs0 h1 hsσ hk0 hks hkσ hK hm hm1 hm2, fun Es hV hC hl => ?_, fun Es hV hC =>
        wide_any hF h0 hs0 h1 hs hω hL hK hm hm1 hV hC⟩
    · rw [hb, hw]; push_cast; ring
    · rw [hp, hw]; push_cast; field_simp; ring
    · rw [hw]; ring
    · ring
    · have := wide_loop hF h0 hk0 hks hkσ hs hω hL hK hm hV hC hl
      have h5 := mul_le_mul_of_nonneg_left hm2 hω.le
      refine le_trans ?_ this
      linarith

/-! ## The bound for all algorithms -/

/-- **From one level to a bound**: if `2 s - 1 < k (1 - s/2)` with `k ≤ s` and `2 k ≤ σ`, then for every algorithm that
explores all instances and every `θ ≥ 1 + σ`, some instance with `ϑ = θ` has ratio at least `1 + s - ε`. -/
theorem ratio_ge_of_wide (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {σ s k θ : ℝ} (hs0 : 0 ≤ s) (h1 : s ≤ 1)
    (hsσ : s ≤ σ) (hk0 : 0 ≤ k) (hks : k ≤ s) (hkσ : 2 * k ≤ σ) (hgap : 2 * s - 1 < k * (1 - s / 2)) (hθ : 1 + σ ≤ θ)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Instance, I.known.vartheta = θ ∧ 1 + s - ε ≤ ratio A I := by
  have h0 : 0 ≤ σ := hs0.trans hsσ
  have hδ : 0 < k * (1 - s / 2) - (2 * s - 1) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (8 * k / (k * (1 - s / 2) - (2 * s - 1))) (4 / ε))
  have n1 := (le_max_left _ _).trans_lt hN
  have n2 := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ hδ] at n1
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 4 / ε).trans n2
  rw [div_lt_iff₀ hε] at n2
  have hN0' : 0 < N := by exact_mod_cast hN0
  -- the threshold
  have hpos : 0 < (s * N + 3) / 2 := by positivity
  have m1 := Nat.le_ceil ((s * N + 3) / 2)
  have m2 := Nat.ceil_lt_add_one hpos.le
  have m3 : 0 < ⌈(s * N + 3) / 2⌉₊ := Nat.ceil_pos.2 hpos
  have m4 := mul_le_mul_of_nonneg_left m2.le hk0
  obtain ⟨a, b, p, ω, hb, hp, -, -, G, -, hF⟩ := exists_wide h0 hs0 h1 hsσ hk0 hks hkσ hN0' m3 (by linarith)
    (by linarith) N
  -- the same component, with its floor for `a`
  let G' : Gadget σ b p 0 := {
    V := G.V
    fin := G.fin
    Adj := G.Adj
    adj_symm := G.adj_symm
    adj_irrefl := G.adj_irrefl
    port := G.port
    port_ne := G.port_ne
    conn := G.conn
    lo := G.lo
    lo_symm := G.lo_symm
    lo_pos := G.lo_pos
    W := G.W
    W_symm := G.W_symm
    lo_le := G.lo_le
    le_hi := G.le_hi
    stable := G.stable
    any := hF
    closed := fun E hV hC _ => by simpa [esum_cons, esum_nil] using hF [E] hV (by simpa using hC)
    tour := G.tour }
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 hθ G'
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [hp, e1] at i4
  rw [hb] at i2
  rcases le_total (1 + s - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc i3.le).trans (le_trans ?_ i2)
    positivity
  · refine (mul_le_mul_of_nonneg_left i4 hc).trans (le_trans ?_ i2)
    have key : (1 + s - ε) * (N + 2) ≤ N * (1 + s) := by nlinarith
    calc (1 + s - ε) * ((N : ℝ) ^ N * (N + 2)) = (N : ℝ) ^ N * ((1 + s - ε) * (N + 2)) := by ring
      _ ≤ (N : ℝ) ^ N * (N * (1 + s)) := mul_le_mul_of_nonneg_left key hpow.le
      _ = _ := by ring

/-- **The lower bound `min((9 + 3 θ)/(7 + θ), √3)`**: for every algorithm that explores all instances, every `θ ≥ 5/3` and
every `ε > 0`, some instance with `ϑ = θ` has at least this ratio, up to `ε`.  It is above `5/3` for every `θ > 2`. -/
theorem ratio_ge_wide (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 5 / 3 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = θ ∧ min ((9 + 3 * θ) / (7 + θ)) (√3) - ε ≤ ratio A I := by
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have r2 : √3 < 2 := by nlinarith
  have r3 : 1 < √3 := by nlinarith
  set τ := min ((9 + 3 * θ) / (7 + θ)) (√3) with hτ
  have t1 : 1 < τ := lt_min ((lt_div_iff₀ (by linarith)).2 (by linarith)) r3
  have t2 : τ * (7 + θ) ≤ 9 + 3 * θ := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have t3 : τ ≤ √3 := min_le_right _ _
  -- a slightly smaller `s`
  obtain ⟨s, h0, h1, h2⟩ : ∃ s : ℝ, 0 ≤ s ∧ 1 + s < τ ∧ τ - ε / 2 ≤ 1 + s := by
    refine ⟨max 0 (τ - 1 - ε / 2), le_max_left _ _, ?_, ?_⟩
    · have : max 0 (τ - 1 - ε / 2) < τ - 1 := max_lt (by linarith) (by linarith)
      linarith
    · have := le_max_right 0 (τ - 1 - ε / 2); linarith
  have h3 : (1 + s) * (7 + θ) < 9 + 3 * θ := lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (by linarith)) t2
  have h4 : 1 + s < √3 := h1.trans_le t3
  have h5 : (1 + s) * (1 + s) < 3 := by nlinarith
  have h6 : s ≤ θ - 1 := by nlinarith
  have hgap : 2 * s - 1 < min s ((θ - 1) / 2) * (1 - s / 2) := by
    rcases min_cases s ((θ - 1) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
  obtain ⟨I, i1, i2⟩ := ratio_ge_of_wide A hsol (σ := θ - 1) (s := s) (k := min s ((θ - 1) / 2)) h0 (by linarith) h6
    (le_min h0 (by linarith)) (min_le_left _ _) (by linarith [min_le_right s ((θ - 1) / 2)]) hgap
    (show 1 + (θ - 1) ≤ θ by linarith) (ε / 2) (by linarith)
  exact ⟨I, i1, by linarith⟩

/-- For `θ ≥ 2 √3 - 1 = 2.4641…` the bound is `√3`. -/
theorem ratio_ge_sqrt_three (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 2 * √3 - 1 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Instance, I.known.vartheta = θ ∧ √3 - ε ≤ ratio A I := by
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r3 : √3 < 2 := by nlinarith
  obtain ⟨I, h1, h2⟩ := ratio_ge_wide A hsol θ (by linarith) ε hε
  have : √3 ≤ (9 + 3 * θ) / (7 + θ) := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  rw [min_eq_right this] at h2
  exact ⟨I, h1, h2⟩

/-! ## Over the survey's model -/

/-- The best bound proved so far: `min((9 + 3 θ)/(7 + θ), √3)` for `θ ≥ 2`, or `EstimatesReturn.returnBound` where that is
larger. -/
noncomputable def wideBound (θ : ℝ) : ℝ :=
  if 2 ≤ θ then max (min ((9 + 3 * θ) / (7 + θ)) (√3)) (returnBound θ) else returnBound θ

/-- `wideBound` is nowhere below `EstimatesReturn.returnBound`; for `2 < θ < 3` it is above it, and above `5/3`. -/
theorem returnBound_le_wideBound (θ : ℝ) : returnBound θ ≤ wideBound θ ∧
    (2 < θ → θ < 3 → returnBound θ < wideBound θ ∧ 5 / 3 < wideBound θ) := by
  constructor
  · unfold wideBound
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  intro h1 h2
  have s2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s3 : √13 < 11 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e1 : EstimatesLanes.lanesBound θ = EstimatesMiddle.bound θ := by
    unfold EstimatesLanes.lanesBound
    exact ite_eq_right (fun h => by linarith [h.1])
  have e2 : EstimatesMiddle.bound θ = if 5 / 2 ≤ θ then 17 / 10 else 21 / 13 := by
    unfold EstimatesMiddle.bound
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h1.le]
  have e3 : EstimatesExit.exitBound θ = EstimatesMiddle.bound θ := by
    unfold EstimatesExit.exitBound
    rw [ite_eq_right (fun h => by linarith [h.2]), e1]
  have h3 : 5 / 3 < min ((9 + 3 * θ) / (7 + θ)) (√3) :=
    lt_min ((lt_div_iff₀ (by linarith)).2 (by linarith)) (by linarith)
  have h4 : EstimatesExit.exitBound θ < min ((9 + 3 * θ) / (7 + θ)) (√3) := by
    rw [e3, e2]
    split_ifs with h
    · exact lt_min ((lt_div_iff₀ (by linarith)).2 (by linarith)) s2
    · linarith
  have h5 : returnBound θ < min ((9 + 3 * θ) / (7 + θ)) (√3) := by
    unfold returnBound levelsBound
    have k1 := min_le_right θ (5 / 3)
    have k2 := min_le_right θ (√13 - 2)
    exact max_lt (by linarith) (max_lt (by linarith) h4)
  have e : wideBound θ = max (min ((9 + 3 * θ) / (7 + θ)) (√3)) (returnBound θ) := ite_eq_left h1.le
  rw [e]
  exact ⟨h5.trans_le (le_max_left _ _), h3.trans_le (le_max_left _ _)⟩

/-- **The lower bound `wideBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 15/4`. -/
theorem needsAt_wideBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => wideBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : 2 ≤ model_estimates.q w₀ ∧
      returnBound (model_estimates.q w₀) ≤ min ((9 + 3 * model_estimates.q w₀) / (7 + model_estimates.q w₀)) (√3)
  · obtain ⟨I, h1, h2⟩ := ratio_ge_wide alg (fun I => hsol I trivial) (model_estimates.q w₀) (by linarith [h.1]) ε hε
    have e : wideBound (model_estimates.q w₀) =
        min ((9 + 3 * model_estimates.q w₀) / (7 + model_estimates.q w₀)) (√3) := by
      unfold wideBound; rw [ite_eq_left h.1, max_eq_left h.2]
    exact ⟨I, trivial, h1, by simp only [e]; exact h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_returnBound alg hsol w₀ hw₀ hw ε hε
    have e : wideBound (model_estimates.q w₀) = returnBound (model_estimates.q w₀) := by
      unfold wideBound
      split_ifs with h2
      · exact max_eq_right (le_of_not_ge (fun h3 => h ⟨h2, h3⟩))
      · rfl
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesWide
