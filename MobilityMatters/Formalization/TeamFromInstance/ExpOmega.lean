module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The team from the instance: an exponential `Ω` of the time (task #48, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #48 (1/3), decision A2, 15 Nov 2026), next to `NeedsOmegaTimeT`
(`TeamFromInstance/Omega.lean`).  `NeedsExpOmegaTimeT M f P` is the time lower bound `2^{Ω(f)}`
in the shape of `NeedsOmegaTimeT` (option A, with the growth clause): every algorithm that meets the
goal on every admitted instance of `P` has, for some `c > 0` and every `N`, an admitted instance of
`P` with `f ≥ N` on which the time is unbounded or `2^{f/c} ≤ c · time + c`.  First use: the row
`rendezvous/anonymous`, lower bound 1 ([Pelc2019Time] Theorem 4.1).

`NeedsExpOmegaTimeT.toNeedsOmegaTimeT` checks that the shape is at least as strong as the linear one
(`f ≤ c · 2^{f/c}`).

| declaration | meaning | status |
|---|---|---|
| `NeedsExpOmegaTimeT` | a time `2^{Ω(f)}` with the growth clause | DEFINED |
| `NeedsExpOmegaTimeT.toNeedsOmegaTimeT` | `2^{Ω(f)}` implies `Ω(f)` | PROVED |
-/

namespace MobilityMatters.Formalization

/-- **A time `2^{Ω(f)}`** (option A, with the growth clause): an unbounded time meets the bound. -/
def NeedsExpOmegaTimeT (M : Model) (f : M.World → ℕ) (P : M.World → Prop := fun _ => True) :
    Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w, M.admits alg w ∧ P w ∧ N ≤ f w ∧
      (¬ M.timeBounded alg w ∨ 2 ^ (f w / c) ≤ c * M.time alg w + c)

/-- `f ≤ c · 2^{f / c}` for `c > 0`. -/
theorem le_mul_two_pow_div (f c : ℕ) (hc : 0 < c) : f ≤ c * 2 ^ (f / c) := by
  have h1 : f / c < 2 ^ (f / c) := Nat.lt_two_pow_self
  have h2 : f < c * (f / c + 1) := by
    have := Nat.lt_mul_div_succ f hc
    linarith
  calc f ≤ c * (f / c + 1) := h2.le
    _ ≤ c * 2 ^ (f / c) := Nat.mul_le_mul_left c h1

/-- **`2^{Ω(f)}` implies `Ω(f)`**: a sanity check of the shape. -/
theorem NeedsExpOmegaTimeT.toNeedsOmegaTimeT {M : Model} {f : M.World → ℕ} {P : M.World → Prop}
    (h : NeedsExpOmegaTimeT M f P) : NeedsOmegaTimeT M f P := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg hsol
  refine ⟨c * c, Nat.mul_pos hc hc, fun N => ?_⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := hN N
  refine ⟨w, h1, h2, h3, h4.imp id fun h4 => ?_⟩
  calc f w ≤ c * 2 ^ (f w / c) := le_mul_two_pow_div _ _ hc
    _ ≤ c * (c * M.time alg w + c) := Nat.mul_le_mul_left c h4
    _ = c * c * M.time alg w + c * c := by ring

end MobilityMatters.Formalization
