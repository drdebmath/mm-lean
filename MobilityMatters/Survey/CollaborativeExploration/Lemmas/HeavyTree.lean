module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.HlevNodeat

@[expose] public section

/-!
# Collaborative exploration, large teams: the heavy-tree vocabulary shared by the adversaries

Shared lemma file (hub task 6480).  The level function `hLev` of the hard trees `T(q)` of
[Dereniowski2015Fast] Thm 4.1 (`LargeTeam/HardTree.lean`), the agreement `Agree` of two
heavy-column choices below a level, the congruence lemmas of the tree functions
(`isHeavy`, `hPar`, `hDeg`, `hNbr`, `hRev`), the level step `hNbr_lev`, and the window recurrences
`r_step0`, `r_step1`, `r_step2`.  They were repeated word for word in
`LargeTeam/HardTreeAdversary.lean` (local run) and `LargeGlobal/TreeLowerGlobalRun.lean`
(global run); both import this file now.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1, p.47-48 (levels, locality) | `hLev`, `hLev_le`, `hLev_nodeAt`, `hLev_top`, `Agree`, `*_congr`, `hPar_cases`, `hLev_hPar`, `hNbr_lev` | PROVED |
| [Dereniowski2015Fast] Thm 4.1, p.48 (window recurrence) | `r_step0`, `r_step1`, `r_step2` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## Helpers: levels, locality, indistinguishability, windows, the invariant -/

/-- The level of a node: `lvOf` on the level nodes `1 … DΔ`, `0` on the root and the extra
leaves. -/
def hLev (D Δ x : ℕ) : ℕ := if 1 ≤ x ∧ x ≤ D * Δ then lvOf Δ x else 0

/-- The root `0` has level `0`: `hLev D Δ 0 = 0` for all `D` and `Δ`, since `0` is outside the range `1 ≤ x ∧ x ≤ D * Δ` on which `hLev` is `lvOf Δ x`. -/
theorem hLev_zero (D Δ : ℕ) : hLev D Δ 0 = 0 := by
  unfold hLev; rw [ite_eq_right (by omega)]

/-- Every node has level at most `D` when `1 ≤ Δ`: `hLev D Δ x ≤ D` for all `x`. Inside `1 ≤ x ≤ D * Δ` the level is `lvOf Δ x = (x - 1) / Δ + 1 ≤ D`; outside that range `hLev` is `0`. -/
theorem hLev_le {D Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℕ) : hLev D Δ x ≤ D := by
  unfold hLev lvOf
  split_ifs with h
  · have : (x - 1) / Δ < D := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega
  · omega

/-- If `1 ≤ i`, `i ≤ D` and `c < Δ`, then the node of level `i` and column `c` has level `i`: `hLev D Δ (nodeAt Δ i c) = i`. The hypothesis `hΔ : 1 ≤ Δ` is used in the underlying `lvOf` calculation. -/
theorem hLev_nodeAt {D Δ : ℕ} (hΔ : 1 ≤ Δ) {i c : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D) (hc : c < Δ) :
    hLev D Δ (nodeAt Δ i c) = i :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.guardedLvOf_nodeAt hΔ hi hiD hc

/-- For a fixed level `i`, `nodeAt Δ i ·` is injective in the column: if `nodeAt Δ i c = nodeAt Δ i c'`, then `c = c'`. -/
theorem nodeAt_inj {Δ i c c' : ℕ} (h : nodeAt Δ i c = nodeAt Δ i c') : c = c' := by
  unfold nodeAt at h; omega

/-- A node `x` in the top-level range `1 + (D - 1) * Δ ≤ x ≤ D * Δ` has level `D`, provided `1 ≤ D`. The hypothesis `_hΔ : 1 ≤ Δ` is not used. -/
theorem hLev_top {D Δ x : ℕ} (_hΔ : 1 ≤ Δ) (hD : 1 ≤ D) (h1 : 1 + (D - 1) * Δ ≤ x)
    (h2 : x ≤ D * Δ) : hLev D Δ x = D := by
  unfold hLev lvOf
  rw [ite_eq_left ⟨by omega, h2⟩]
  have : (x - 1) / Δ = D - 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have : D - 1 + 1 = D := by omega
      rw [this]; omega
  omega

/-- `q` and `q'` agree on the levels below `i`. -/
def Agree {Δ : ℕ} (q q' : ℕ → Fin Δ) (i : ℕ) : Prop := ∀ l < i, q l = q' l

/-- If `q` and `q'` agree on the levels below `i` (`Agree q q' i`) and `x` is below level `i` (`hLev D Δ x < i`), then `x` is heavy for `q` exactly when it is heavy for `q'`: `isHeavy D Δ q x = isHeavy D Δ q' x`. The only `q`-dependence of `isHeavy` at `x` is through `q (lvOf Δ x)`, and `lvOf Δ x < i` under `hx`. -/
theorem isHeavy_congr {D Δ i x : ℕ} {q q' : ℕ → Fin Δ} (hq : Agree q q' i)
    (hx : hLev D Δ x < i) : isHeavy D Δ q x = isHeavy D Δ q' x := by
  have key : ∀ (a : 1 ≤ x) (b : x ≤ D * Δ), lvOf Δ x < i := by
    intro a b; unfold hLev at hx; rwa [ite_eq_left ⟨a, b⟩] at hx
  unfold isHeavy
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, by rw [← hq _ (key a b)]; exact d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, by rw [hq _ (key a b)]; exact d⟩

/-- If `q` and `q'` agree on the levels below `i` (`Agree q q' i`) and `x` is below level `i` (`hLev D Δ x < i`), then `x` has the same parent under `q` and under `q'`: `hPar D Δ q x = hPar D Δ q' x`. The only `q`-dependence of `hPar` at `x` is through `q (lvOf Δ x - 1)`, whose level is `< i` when the parent is not the root `0`. -/
theorem hPar_congr {D Δ i x : ℕ} {q q' : ℕ → Fin Δ} (hq : Agree q q' i)
    (hx : hLev D Δ x < i) : hPar D Δ q x = hPar D Δ q' x := by
  unfold hPar
  split_ifs with h
  · have : lvOf Δ x < i := by unfold hLev at hx; rwa [ite_eq_left ⟨h.1, h.2.1⟩] at hx
    rw [hq _ (by omega)]
  · rfl

/-- If `q` and `q'` agree on the levels below `i` (`Agree q q' i`) and `x` is below level `i` (`hLev D Δ x < i`), then `x` has the same degree under `q` and under `q'`: `hDeg D Δ κ q x = hDeg D Δ κ q' x`. The only `q`-dependence of `hDeg` is through `isHeavy`, which is invariant by `isHeavy_congr`. -/
theorem hDeg_congr {D Δ κ i x : ℕ} {q q' : ℕ → Fin Δ} (hq : Agree q q' i)
    (hx : hLev D Δ x < i) : hDeg D Δ κ q x = hDeg D Δ κ q' x := by
  unfold hDeg; rw [isHeavy_congr hq hx]

/-- If `q` and `q'` agree on the levels below `i` (`Agree q q' i`) and `x` is below level `i` (`hLev D Δ x < i`), then for every port `r` the neighbour behind `r` is the same under `q` and under `q'`: `hNbr D Δ κ q x r = hNbr D Δ κ q' x r`. The `q`-dependence of `hNbr` is only through `hPar` and `isHeavy`, both invariant by `hPar_congr` and `isHeavy_congr`. -/
theorem hNbr_congr {D Δ κ i x : ℕ} {q q' : ℕ → Fin Δ} (hq : Agree q q' i)
    (hx : hLev D Δ x < i) (r : ℕ) : hNbr D Δ κ q x r = hNbr D Δ κ q' x r := by
  unfold hNbr; rw [isHeavy_congr hq hx, hPar_congr hq hx]

/-- If `q` and `q'` agree on the levels below `i` (`Agree q q' i`) and `x` is below level `i` (`hLev D Δ x < i`), then for every port `r` the reverse port is the same under `q` and under `q'`: `hRev D Δ κ q x r = hRev D Δ κ q' x r`. The only `q`-dependence of `hRev` is through `hDeg`, which is invariant by `hDeg_congr`. -/
theorem hRev_congr {D Δ κ i x : ℕ} {q q' : ℕ → Fin Δ} (hq : Agree q q' i)
    (hx : hLev D Δ x < i) (r : ℕ) : hRev D Δ κ q x r = hRev D Δ κ q' x r := by
  unfold hRev; rw [hDeg_congr hq hx]

/-- The parent of a node `z` is described by its level: either `2 ≤ hLev D Δ z` and `hPar D Δ q z` is the heavy node of the level above, `nodeAt Δ (hLev D Δ z - 1) (q (hLev D Δ z - 1)).val`; or `hLev D Δ z ≤ 1` and `hPar D Δ q z = 0` (the root). The hypotheses `_hΔ : 1 ≤ Δ` and `_hz : z ≠ 0` are not used. -/
theorem hPar_cases {D Δ : ℕ} (_hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {z : ℕ} (_hz : z ≠ 0) :
    (2 ≤ hLev D Δ z ∧ hPar D Δ q z = nodeAt Δ (hLev D Δ z - 1) (q (hLev D Δ z - 1)).val) ∨
      (hLev D Δ z ≤ 1 ∧ hPar D Δ q z = 0) := by
  by_cases h : 1 ≤ z ∧ z ≤ D * Δ ∧ 2 ≤ lvOf Δ z
  · left
    have hl : hLev D Δ z = lvOf Δ z := by unfold hLev; rw [ite_eq_left ⟨h.1, h.2.1⟩]
    rw [hl]; exact ⟨h.2.2, by unfold hPar; rw [ite_eq_left h]⟩
  · right
    refine ⟨?_, by unfold hPar; rw [ite_eq_right h]⟩
    unfold hLev; split_ifs with h'
    · omega
    · omega

/-- Refinement of `hPar_cases` with the level of the parent: either `2 ≤ hLev D Δ z`, the parent has level one less, `hLev D Δ (hPar D Δ q z) + 1 = hLev D Δ z`, and the parent is the heavy node of that level, `hPar D Δ q z = nodeAt Δ (hLev D Δ (hPar D Δ q z)) (q (hLev D Δ (hPar D Δ q z))).val`; or `hLev D Δ z ≤ 1` and `hPar D Δ q z = 0`. Uses `hΔ : 1 ≤ Δ`. -/
theorem hLev_hPar {D Δ : ℕ} (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {z : ℕ} (hz : z ≠ 0) :
    (2 ≤ hLev D Δ z ∧ hLev D Δ (hPar D Δ q z) + 1 = hLev D Δ z ∧
        hPar D Δ q z = nodeAt Δ (hLev D Δ (hPar D Δ q z)) (q (hLev D Δ (hPar D Δ q z))).val) ∨
      (hLev D Δ z ≤ 1 ∧ hPar D Δ q z = 0) := by
  rcases hPar_cases (D := D) hΔ q hz with ⟨h2, hp⟩ | h
  · left
    have hl : hLev D Δ (hPar D Δ q z) = hLev D Δ z - 1 := by
      rw [hp]; exact hLev_nodeAt hΔ (by omega) (by have := hLev_le (D := D) hΔ z; omega)
        (q _).isLt
    refine ⟨h2, by omega, ?_⟩
    rw [hl]; exact hp
  · right; exact h

/-- **One step changes the level by at most one**: up only from the heavy node, and a step
inside the level `≥ 1` stays on the node. -/
theorem hNbr_lev {D Δ κ : ℕ} (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (q : ℕ → Fin Δ) {x : ℕ}
    (hx : x < hN D Δ κ) (r : ℕ) :
    hLev D Δ (hNbr D Δ κ q x r) ≤ hLev D Δ x + 1 ∧
      (hLev D Δ (hNbr D Δ κ q x r) = hLev D Δ x + 1 → 1 ≤ hLev D Δ x →
        x = nodeAt Δ (hLev D Δ x) (q (hLev D Δ x)).val) ∧
      (hLev D Δ (hNbr D Δ κ q x r) = hLev D Δ x → 1 ≤ hLev D Δ x →
        hNbr D Δ κ q x r = x) := by
  rcases hNbr_cases hD hΔ q hx r with h | ⟨hx0, h⟩ | ⟨hy0, h⟩
  · rw [h]; exact ⟨by omega, fun e => by omega, fun _ _ => rfl⟩
  · rw [← h]
    rcases hLev_hPar (D := D) hΔ q hx0 with ⟨h2, hl, _⟩ | ⟨h1, hp⟩
    · exact ⟨by omega, fun e => by omega, fun e => by omega⟩
    · rw [hp, hLev_zero]; exact ⟨by omega, fun e => by omega, fun e h1 => by omega⟩
  · rcases hLev_hPar (D := D) hΔ q hy0 with ⟨h2, hl, hp⟩ | ⟨h1, hp⟩
    · rw [h] at hl hp
      exact ⟨by omega, fun _ _ => hp, fun e => by omega⟩
    · rw [h] at hp; subst hp; rw [hLev_zero]
      exact ⟨by omega, fun _ h => by omega, fun _ h => by omega⟩
theorem r_step0 {β y w a b y' w' B R : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (hy'0 : 0 ≤ y')
    (hw'0 : 0 ≤ w') (ha : β * a ≤ y) (hb : β * b ≤ w) (hy' : y' ≤ a) (hw' : w' ≤ b)
    (hinv : y * w * B ≤ R) : y' * w' * (B * β ^ 2) ≤ R := by
  have h1 : β * y' ≤ y := le_trans (mul_le_mul_of_nonneg_left hy' hβ) ha
  have h2 : β * w' ≤ w := le_trans (mul_le_mul_of_nonneg_left hw' hβ) hb
  have h3 : (β * y') * (β * w') ≤ y * w :=
    mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  calc y' * w' * (B * β ^ 2) = (β * y') * (β * w') * B := by ring
    _ ≤ y * w * B := mul_le_mul_of_nonneg_right h3 hB
    _ ≤ R := hinv

theorem r_step1 {β K y w b y' w' B R : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (_hy'0 : 0 ≤ y') (hw'0 : 0 ≤ w') (hy1 : 1 ≤ y) (hw0 : 0 ≤ w) (hb : β * b ≤ w)
    (hy' : y' ≤ b) (hw' : w' ≤ K) (hinv : y * w * B ≤ R) :
    y' * w' * (B * β ^ 2) ≤ R * (β * K) := by
  have h1 : β * y' ≤ w := le_trans (mul_le_mul_of_nonneg_left hy' hβ) hb
  have h2 : β * w' ≤ β * K := mul_le_mul_of_nonneg_left hw' hβ
  have h3 : (β * y') * (β * w') ≤ w * (β * K) := mul_le_mul h1 h2 (by positivity) hw0
  have h4 : w * B ≤ y * w * B := by nlinarith [mul_nonneg hw0 hB]
  calc y' * w' * (B * β ^ 2) = (β * y') * (β * w') * B := by ring
    _ ≤ w * (β * K) * B := mul_le_mul_of_nonneg_right h3 hB
    _ = (w * B) * (β * K) := by ring
    _ ≤ (y * w * B) * (β * K) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ R * (β * K) := mul_le_mul_of_nonneg_right hinv (by positivity)

theorem r_step2 {β K y w y' w' B R : ℝ} (_hβ : 0 ≤ β) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hw'0 : 0 ≤ w') (hy1 : 1 ≤ y) (hw1 : 1 ≤ w) (hy' : y' ≤ K) (hw' : w' ≤ K)
    (hinv : y * w * B ≤ R) : y' * w' * (B * β ^ 2) ≤ R * (β * K) ^ 2 := by
  have h1 : y' * w' ≤ K * K := mul_le_mul hy' hw' hw'0 hK
  have h5 : 1 ≤ y * w := by nlinarith
  have h4 : B ≤ y * w * B := by nlinarith
  calc y' * w' * (B * β ^ 2) ≤ K * K * (B * β ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = B * (β * K) ^ 2 := by ring
    _ ≤ (y * w * B) * (β * K) ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ R * (β * K) ^ 2 := mul_le_mul_of_nonneg_right hinv (by positivity)

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
