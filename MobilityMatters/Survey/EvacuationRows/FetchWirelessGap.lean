module

public import MobilityMatters.Survey.EvacuationRows.FetchWirelessRange

@[expose] public section

/-!
# Search-and-fetch with two wireless robots, `2.52 ≤ α ≤ π` (hub task #7418)

[Georgiou2019SearchFetch] Theorem 2.1 (p. 6) claims the time `1 + π - α + 4 sin (α / 2)` for every known arc distance
`α ∈ [0, π]` of treasure and exit.  `FetchRows.lean` proves it for `α ≤ 2π/3`, `FetchWirelessRange.lean` refutes it for
`α ≥ 2.7`.  **It is false for every `α ∈ [2.52, π]`** (`fetchWirelessGap_lower`), for every algorithm; `2.52` is just
above `4π/5 ≈ 2.5133`, where the two arguments below stop fitting.

Let `β = π - α`, `M = 1 + β + 2 sin (α / 2)` (the last time at which the treasure can be reached) and `c m` the distance
of two points at the angle `m α`.  Consider the run in which nothing is found, after time `1 + β`.
* **Edge rule** (`fetchWirelessGap_near`).  If a robot finds `p` at time `Y` and `q`, at arc distance `α`, is unvisited,
  then `p` may be the exit and `q` the treasure; the finder is too late, so the other robot is within `M - Y` of `q`.
* **Middle rule** (`fetchWirelessGap_middle`).  If both points at arc distance `α` from `p` are unvisited, the other
  robot must visit both: it is within `M - c 2 - Y` of one of them.
* **Triple rule** (`fetchWirelessGap_triple`).  Hence one of `p, p + α, p + 2 α` is found by time `M - c 2`.

**Six points** `θ + k α`, `k = 0, …, 5`, all unvisited until after `1 + β`, contradict the first two rules
(`fetchWirelessGap_chain_six`, a case analysis over the first finds, the robots and the order of the finds).  Such a `θ`
exists for all positions of the robots at time `1 + x / 2`, `x` just above `β`, unless the two robots are near the
    circle
and almost opposite (`fetchWirelessGap_six_exists`).  For `α ≥ 2.62` there is no exception.

**Opposite robots.**  Five points `θ + k α`, `k = 0, …, 4`, are placed symmetrically between them
(`fetchWirelessGap_chain_five`).  By time `M - c 2` one robot reaches only the points `1` and `4`, and not both, the
    other
only `0` and `3`, and not both.  The triple rule leaves the finds of `1` and `3`; at the first of them the middle rule
fails.

**The rest, `2π/3 < α < 2.52`,** is not treated here; the claim is false there too (`fetchWirelessTwoTimes_lower`,
`FetchWirelessTwoTimes.lean`, #7432).  Computed before that proof, not proved, and no evidence that is used here:
* On a grid of robot positions at time `1 + x / 2` and at `α = 2.4`, some chain of four to six points contradicts the
  same rules in every case, so the bound is probably false there too.  At `α = 2.3` the test leaves nearly opposite
      robots.
* No search that attains the bound was found.  A local search over searches of up to six arcs and chords for each robot,
  500 starts for each `α`, on a grid of 630 points (so with an error of about `0.01`), gave these excesses over the
  claimed time, if the robots move as well as possible after the first find:

| `α` | opposite search | best search found |
|---|---|---|
| 2.104 | 0.005 | -0.010 (within the grid error) |
| 2.154 | 0.040 | 0.028 |
| 2.204 | 0.077 | 0.062 |
| 2.304 | 0.140 | 0.128 |
| 2.404 | 0.200 | 0.187 |
| 2.503 | 0.249 | 0.238 |

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] Theorem 2.1, p. 6, at one `α ∈ [2.52, π]` | `fetchWirelessGap_not_wirelessRowAt` | FALSE; hypotheses `252/100 ≤ α`, `α ≤ π` |
| the same up to `A`, for any `A ≥ 2.52` | `fetchWirelessGap_not_wirelessRowUpTo` | FALSE; hypothesis `252/100 ≤ A` |
| the lower bound for one algorithm | `fetchWirelessGap_lower` | PROVED (ours); hypotheses: admissible, solves every placement at `α`, `252/100 ≤ α ≤ π` |
| the edge, middle and triple rules | `fetchWirelessGap_near`, `fetchWirelessGap_middle`, `fetchWirelessGap_triple` | PROVED (ours) |
| Theorem 2.1 for `2π/3 < α < 2.52` | — | FALSE, proved later: `fetchWirelessTwoTimes_lower` (`FetchWirelessTwoTimes.lean`, #7432) |
| a search that attains the bound for some `α > 2π/3` | — | IMPOSSIBLE, by the same theorem |
-/

namespace MobilityMatters.Survey.EvacuationRows.FetchWirelessGap

open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationRows.Fetch
open MobilityMatters.Survey.EvacuationRows.FetchWirelessRange
open MobilityMatters.Survey.EvacuationDisk (circlePoint dist_circlePoint_sq)
open MobilityMatters.Techniques.Geometry.UnitCircle (exists_angle)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion (norm_circlePoint)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-! ## The combinatorial core: six points -/

/-- The separation `|m - n|` of two indices. -/
def fetchWirelessGapSep (m n : ℕ) : ℕ := (m - n) + (n - m)

/-- **No silent run copes with six points `p, p + α, …, p + 5 α`.**  The index `k` is the `k`-th point, `D v u` says
that `v` is found, by robot `ι v` at time `τ v`, while its neighbour `u` is unvisited; `c m` bounds the distance of
points whose indices differ by `m` from below and `M` is the last time at which the treasure can be reached. -/
theorem fetchWirelessGap_chain_six {c : ℕ → ℝ} {M : ℝ} (ι : ℕ → Fin 2) (τ : ℕ → ℝ) (V : ℕ → Prop) (D : ℕ → ℕ → Prop)
    (f0 : 0 ≤ c 0) (f2 : c 2 ≤ 1.185) (f4 : 0.67 ≤ c 4 - c 2)
    (hE : ∀ k, k < 5 → D k (k + 1) ∨ D (k + 1) k) (hV : ∀ v u, D v u → V v)
    (lo : ∀ v, V v → M - c 1 < τ v ∧ M - 2 * c 2 < τ v) (up : ∀ v, V v → τ v ≤ M)
    (S : ∀ v w, V v → V w → ι v = ι w → τ v ≤ τ w → c (fetchWirelessGapSep v w) ≤ τ w - τ v)
    (O : ∀ v u, D v u → V u → τ v ≤ τ u)
    (N1 : ∀ v u w, D v u → V w → ι w ≠ ι v → τ v ≤ τ w → c (fetchWirelessGapSep w u) ≤ M - 2 * τ v + τ w)
    (N2 : ∀ v u w, D v u → V w → ι w ≠ ι v → τ w ≤ τ v → c (fetchWirelessGapSep w u) ≤ M - τ w)
    (Mid : ∀ a v b, v = a + 1 → b = a + 2 → b ≤ 5 → D v a → D v b →
      (∀ w, V w → ι w ≠ ι v → (τ v ≤ τ w → c (fetchWirelessGapSep w a) ≤ M - c 2 - 2 * τ v + τ w) ∧
        (τ w ≤ τ v → c (fetchWirelessGapSep w a) ≤ M - c 2 - τ w)) ∨
      (∀ w, V w → ι w ≠ ι v → (τ v ≤ τ w → c (fetchWirelessGapSep w b) ≤ M - c 2 - 2 * τ v + τ w) ∧
        (τ w ≤ τ v → c (fetchWirelessGapSep w b) ≤ M - c 2 - τ w))) : False := by
  have Df : ∀ v u, fetchWirelessGapSep v u = 1 → D v u → V u → ι v ≠ ι u := by
    intro v u h1 hd hu he
    have h2 := S v u (hV _ _ hd) hu he (O v u hd hu)
    rw [h1] at h2
    linarith [(lo v (hV _ _ hd)).1, up u hu]
  rcases hE 0 (by norm_num) with d01 | d10
  · rcases hE 1 (by norm_num) with d12 | d21
    · rcases hE 2 (by norm_num) with d23 | d32
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v2 := hV _ _ d23
            have v3 := hV _ _ d34
            have v4 := hV _ _ d45
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
            · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
              have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
              linarith [(lo _ v0).2, z1, z2]
            · have z4 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
              linarith [(lo _ v4).2, up _ v4, o0_1, o1_2, z4]
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v2 := hV _ _ d23
            have v3 := hV _ _ d34
            have v5 := hV _ _ d54
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            by_cases e5 : ι 0 = ι 5
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                linarith [(lo _ v0).2, z1, z2]
              · have z4 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                linarith [(lo _ v5).2, up _ v5, o0_1, o1_2, z4]
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                linarith [(lo _ v0).2, z1, z2]
              · have z4 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                linarith [(lo _ v5).2, up _ v5, o0_1, o1_2, z4]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v2 := hV _ _ d23
            have v4 := hV _ _ d43
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            by_cases e4 : ι 0 = ι 4
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases Mid 3 4 5 rfl rfl (by norm_num) d43 d45 with m4 | m4
                · have z1 : c 2 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1]
                · have z1 : c 4 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1, f4]
              · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                · have z1 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                  have z2 : c 2 ≤ M - τ 1 := N2 2 3 1 d23 v1 (by omega) o1_2
                  have z3 : c 4 ≤ M - 2 * τ 4 + τ 1 := N1 4 5 1 d45 v1 (by omega) o4_1
                  linarith [(lo _ v0).2, z1, z2, z3, f4]
                · have z1 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                  have z2 : c 2 ≤ M - τ 0 := N2 1 2 0 d12 v0 (by omega) o0_1
                  linarith [(lo _ v4).2, z1, z2, f4]
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z1 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v4).1, z1]
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v2 := hV _ _ d23
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e4 : ι 0 = ι 4
            · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
              · have z1 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                have z2 : c 2 ≤ M - τ 5 := N2 4 3 5 d43 v5 (by omega) o5_4
                linarith [(lo _ v1).2, z1, z2, f4]
              · have z1 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                have z2 : c 2 ≤ M - τ 1 := N2 2 3 1 d23 v1 (by omega) o1_2
                linarith [(lo _ v5).2, z1, z2, f4]
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z2 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v5).1, o5_4, z2]
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v3 := hV _ _ d32
            have v4 := hV _ _ d45
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            by_cases e3 : ι 0 = ι 3
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v3).1, z1]
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  have z2 : c 2 ≤ M - τ 3 := N2 4 5 3 d45 v3 (by omega) o3_4
                  linarith [(lo _ v1).2, z1, z2]
                · have z1 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  have z2 : c 4 ≤ M - τ 1 := N2 4 5 1 d45 v1 (by omega) o1_4
                  linarith [(lo _ v3).2, z1, z2, f4]
              · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                · have z1 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                  have z2 : c 2 ≤ M - τ 4 := N2 1 2 4 d12 v4 (by omega) o4_1
                  linarith [(lo _ v0).2, z1, z2, f4]
                · have z1 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                  have z2 : c 2 ≤ M - τ 0 := N2 1 2 0 d12 v0 (by omega) o0_1
                  linarith [(lo _ v4).2, z1, z2, f4]
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v3 := hV _ _ d32
            have v5 := hV _ _ d54
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            by_cases e3 : ι 0 = ι 3
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                  linarith [(lo _ v1).1, z1]
                · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                  linarith [(lo _ v3).1, z1]
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                  linarith [(lo _ v1).1, z1]
                · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                  linarith [(lo _ v3).1, z1]
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                  linarith [(lo _ v3).1, z1]
                · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                  linarith [(lo _ v5).1, z1]
              · rcases le_total (τ 0) (τ 3) with o0_3 | o3_0
                · rcases le_total (τ 0) (τ 5) with o0_5 | o5_0
                  · rcases Mid 2 3 4 rfl rfl (by norm_num) d32 d34 with m3 | m3
                    · have z1 : c 2 ≤ M - c 2 - τ 0 := (m3 0 v0 (by omega)).2 o0_3
                      linarith [(lo _ v0).2, z1]
                    · have z1 : c 4 ≤ M - c 2 - τ 0 := (m3 0 v0 (by omega)).2 o0_3
                      linarith [(lo _ v0).2, z1, f4]
                  · rcases Mid 2 3 4 rfl rfl (by norm_num) d32 d34 with m3 | m3
                    · have z2 : c 2 ≤ M - c 2 - τ 0 := (m3 0 v0 (by omega)).2 o0_3
                      linarith [(lo _ v5).2, o5_0, z2]
                    · have z1 : c 4 ≤ M - c 2 - τ 0 := (m3 0 v0 (by omega)).2 o0_3
                      have z2 : c 4 ≤ M - 2 * τ 5 + τ 0 := N1 5 4 0 d54 v0 (by omega) o5_0
                      linarith [(lo _ v5).2, z1, z2, f2, f4]
                · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                  · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                    · have z4 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                      linarith [(lo _ v5).2, up _ v5, o0_1, o3_0, z4]
                    · have z2 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                      have z3 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                      linarith [(lo _ v3).2, up _ v5, z2, z3, f4]
                  · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                    · have z2 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                      have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      linarith [up _ v1, (lo _ v3).2, z2, z3, f4]
                    · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      have z2 : c 2 ≤ M - τ 0 := N2 1 2 0 d12 v0 (by omega) o0_1
                      have z3 : c 4 ≤ M - 2 * τ 3 + τ 0 := N1 3 4 0 d34 v0 (by omega) o3_0
                      linarith [(lo _ v5).2, z1, z2, z3, f4]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            by_cases e3 : ι 0 = ι 3
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z2 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v4).1, o4_3, z2]
            · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
              · have z1 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                have z2 : c 2 ≤ M - τ 4 := N2 3 2 4 d32 v4 (by omega) o4_3
                linarith [(lo _ v0).2, z1, z2, f4]
              · have z1 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                have z2 : c 2 ≤ M - τ 0 := N2 1 2 0 d12 v0 (by omega) o0_1
                linarith [(lo _ v4).2, z1, z2, f4]
          · have v0 := hV _ _ d01
            have v1 := hV _ _ d12
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o0_1 := O 0 1 d01 v1
            have n01 : ι 0 ≠ ι 1 := Df 0 1 rfl d01 v1
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e3 : ι 0 = ι 3
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z3 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v5).1, o4_3, o5_4, z3]
            · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
              · have z1 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                have z2 : c 2 ≤ M - τ 4 := N2 3 2 4 d32 v4 (by omega) o4_3
                linarith [(lo _ v0).2, z1, z2, f4]
              · have z2 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                have z3 : c 2 ≤ M - τ 0 := N2 1 2 0 d12 v0 (by omega) o0_1
                linarith [(lo _ v5).2, o5_4, z2, z3, f4]
    · rcases hE 2 (by norm_num) with d23 | d32
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d34
            have v4 := hV _ _ d45
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            by_cases e2 : ι 0 = ι 2
            · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                  have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                  linarith [(lo _ v0).2, z1, z2]
                · have z2 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                  have z3 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                  linarith [(lo _ v2).2, up _ v4, z2, z3, f4]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z2 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                  have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                  linarith [up _ v0, (lo _ v2).2, z2, z3, f4]
                · have z1 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                  have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                  linarith [(lo _ v4).2, z1, z2]
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                linarith [(lo _ v0).1, z1]
              · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                linarith [(lo _ v2).1, z1]
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d34
            have v5 := hV _ _ d54
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            by_cases e2 : ι 0 = ι 2
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                  linarith [(lo _ v3).1, z1]
                · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                  linarith [(lo _ v5).1, z1]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                  have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                  linarith [(lo _ v0).2, z1, z2]
                · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                  · rcases le_total (τ 0) (τ 5) with o0_5 | o5_0
                    · have z1 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                      have z2 : c 4 ≤ M - τ 0 := N2 5 4 0 d54 v0 (by omega) o0_5
                      linarith [(lo _ v2).2, z1, z2, f4]
                    · have z1 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      have z2 : c 4 ≤ M - τ 5 := N2 0 1 5 d01 v5 (by omega) o5_0
                      linarith [(lo _ v3).2, z1, z2, f4]
                  · rcases le_total (τ 0) (τ 3) with o0_3 | o3_0
                    · have z1 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                      have z2 : c 4 ≤ M - τ 0 := N2 3 4 0 d34 v0 (by omega) o0_3
                      linarith [(lo _ v2).2, z1, z2, f4]
                    · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      have z2 : c 2 ≤ M - τ 3 := N2 0 1 3 d01 v3 (by omega) o3_0
                      linarith [(lo _ v5).2, z1, z2]
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v4 := hV _ _ d43
            by_cases e2 : ι 0 = ι 2
            · by_cases e4 : ι 0 = ι 4
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                  · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                    · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                      have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                      linarith [(lo _ v0).2, up _ v4, z2, z3]
                    · have z2 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                      have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                      linarith [(lo _ v0).2, up _ v2, z2, z3, f4]
                  · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                    have z3 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                    linarith [up _ v2, (lo _ v4).2, z2, z3, f4]
                · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                  · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                    have z3 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                    linarith [(lo _ v2).2, up _ v4, z2, z3, f4]
                  · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                    · have z2 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                      have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                      linarith [up _ v0, (lo _ v2).2, z2, z3, f4]
                    · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                      have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                      linarith [up _ v0, (lo _ v4).2, z2, z3]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                  linarith [(lo _ v2).1, z1]
                · have z1 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                  linarith [(lo _ v4).1, z1]
            · by_cases e4 : ι 0 = ι 4
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e2 : ι 0 = ι 2
            · by_cases e4 : ι 0 = ι 4
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                  · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                    · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                      have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                      linarith [(lo _ v0).2, up _ v4, z2, z3]
                    · have z2 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                      have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                      linarith [(lo _ v0).2, up _ v2, z2, z3, f4]
                  · have z3 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                    have z4 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                    linarith [up _ v2, (lo _ v5).2, o5_4, z3, z4, f4]
                · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                  · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                    have z3 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                    linarith [(lo _ v2).2, up _ v4, z2, z3, f4]
                  · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                    · have z2 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                      have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                      linarith [up _ v0, (lo _ v2).2, z2, z3, f4]
                    · have z3 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                      have z4 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                      linarith [up _ v0, (lo _ v5).2, o5_4, z3, z4]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                  linarith [(lo _ v2).1, z1]
                · have z2 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                  linarith [(lo _ v5).1, o5_4, z2]
            · by_cases e4 : ι 0 = ι 4
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z1 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v2).1, z1]
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d45
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            by_cases e2 : ι 0 = ι 2
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                  · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                    have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                    linarith [(lo _ v0).2, up _ v4, z2, z3]
                  · have z2 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                    have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                    linarith [(lo _ v0).2, up _ v2, z2, z3, f4]
                · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                  have z3 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                  linarith [up _ v2, (lo _ v4).2, z2, z3, f4]
              · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                · have z3 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                  have z4 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                  linarith [(lo _ v3).2, up _ v4, o3_2, z3, z4, f4]
                · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                  · have z3 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                    have z4 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                    linarith [up _ v0, (lo _ v3).2, o3_2, z3, z4, f4]
                  · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                    have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                    linarith [up _ v0, (lo _ v4).2, z2, z3]
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                linarith [(lo _ v0).1, z1]
              · have z2 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                linarith [(lo _ v3).1, o3_2, z2]
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v5 := hV _ _ d54
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            by_cases e2 : ι 0 = ι 2
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                  linarith [(lo _ v3).1, z1]
                · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                  linarith [(lo _ v5).1, z1]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · rcases le_total (τ 2) (τ 5) with o2_5 | o5_2
                  · have z1 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                    have z2 : c 2 ≤ M - τ 2 := N2 5 4 2 d54 v2 (by omega) o2_5
                    linarith [(lo _ v0).2, z1, z2]
                  · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                    · have z1 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      have z2 : c 4 ≤ M - τ 5 := N2 2 1 5 d21 v5 (by omega) o5_2
                      linarith [(lo _ v3).2, z1, z2, f4]
                    · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      have z2 : c 2 ≤ M - τ 3 := N2 2 1 3 d21 v3 (by omega) o3_2
                      linarith [(lo _ v5).2, z1, z2]
                · rcases le_total (τ 0) (τ 5) with o0_5 | o5_0
                  · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                    have z3 : c 4 ≤ M - τ 0 := N2 5 4 0 d54 v0 (by omega) o0_5
                    linarith [(lo _ v3).2, o3_2, z2, z3, f4]
                  · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                    · have z1 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      have z2 : c 4 ≤ M - τ 5 := N2 0 1 5 d01 v5 (by omega) o5_0
                      linarith [(lo _ v3).2, z1, z2, f4]
                    · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      have z2 : c 2 ≤ M - τ 3 := N2 2 1 3 d21 v3 (by omega) o3_2
                      linarith [(lo _ v5).2, z1, z2]
            · by_cases e5 : ι 0 = ι 5
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z2 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v3).1, o3_2, z2]
              · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
                · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                  linarith [(lo _ v0).1, z1]
                · have z2 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                  linarith [(lo _ v3).1, o3_2, z2]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            by_cases e2 : ι 0 = ι 2
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · rcases le_total (τ 0) (τ 4) with o0_4 | o4_0
                · have z1 : c 4 ≤ τ 4 - τ 0 := S 0 4 v0 v4 (by omega) o0_4
                  have z2 : c 2 ≤ M - τ 4 := N2 3 2 4 d32 v4 (by omega) o4_3
                  linarith [(lo _ v0).2, z1, z2, f4]
                · have z2 : c 2 ≤ τ 2 - τ 0 := S 0 2 v0 v2 (by omega) o0_2
                  have z3 : c 4 ≤ τ 0 - τ 4 := S 4 0 v4 v0 (by omega) o4_0
                  linarith [up _ v2, (lo _ v4).2, z2, z3, f4]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z2 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                  have z3 : c 2 ≤ M - 2 * τ 4 + τ 3 := N1 4 5 3 d45 v3 (by omega) o4_3
                  linarith [(lo _ v4).2, o3_2, z2, z3]
                · have z2 : c 2 ≤ τ 0 - τ 2 := S 2 0 v2 v0 (by omega) o2_0
                  have z3 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                  linarith [up _ v0, (lo _ v4).2, z2, z3]
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                linarith [(lo _ v0).1, z1]
              · have z3 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                linarith [(lo _ v4).1, o3_2, o4_3, z3]
          · have v0 := hV _ _ d01
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e2 : ι 0 = ι 2
            · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
              · have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                have z4 : c 0 ≤ M - 2 * τ 5 + τ 4 := N1 5 4 4 d54 v4 (by omega) o5_4
                linarith [(lo _ v5).2, o4_3, o5_4, z3, z4, f0]
              · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                have z2 : c 2 ≤ M - τ 3 := N2 2 1 3 d21 v3 (by omega) o3_2
                linarith [(lo _ v5).2, z1, z2]
            · rcases le_total (τ 0) (τ 2) with o0_2 | o2_0
              · have z1 : c 1 ≤ M - τ 0 := N2 2 1 0 d21 v0 (by omega) o0_2
                linarith [(lo _ v0).1, z1]
              · have z4 : c 1 ≤ M - τ 2 := N2 0 1 2 d01 v2 (by omega) o2_0
                linarith [(lo _ v5).1, o3_2, o4_3, o5_4, z4]
  · rcases hE 1 (by norm_num) with d12 | d21
    · rcases hE 2 (by norm_num) with d23 | d32
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d23
            have v3 := hV _ _ d34
            have v4 := hV _ _ d45
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
            · have z1 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
              have z2 : c 2 ≤ M - τ 3 := N2 4 5 3 d45 v3 (by omega) o3_4
              linarith [(lo _ v1).2, z1, z2]
            · have z4 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
              linarith [(lo _ v4).2, up _ v4, o1_2, o2_3, z4]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d23
            have v3 := hV _ _ d34
            have v5 := hV _ _ d54
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            by_cases e5 : ι 1 = ι 5
            · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z2 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                  have z3 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  linarith [(lo _ v1).2, up _ v5, z2, z3]
                · have z4 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  linarith [(lo _ v5).2, up _ v5, o1_2, o2_3, z4]
              · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                · have z2 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                  have z3 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                  linarith [(lo _ v1).2, up _ v3, z2, z3, f4]
                · have z1 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                  have z2 : c 2 ≤ M - τ 1 := N2 2 3 1 d23 v1 (by omega) o1_2
                  linarith [(lo _ v5).2, z1, z2, f4]
            · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
              · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                linarith [(lo _ v3).1, z1]
              · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                linarith [(lo _ v5).1, z1]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d23
            have v4 := hV _ _ d43
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            by_cases e4 : ι 1 = ι 4
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z1 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v4).1, z1]
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases Mid 3 4 5 rfl rfl (by norm_num) d43 d45 with m4 | m4
                · have z1 : c 2 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1]
                · have z1 : c 4 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1, f4]
              · rcases Mid 0 1 2 rfl rfl (by norm_num) d10 d12 with m1 | m1
                · have z1 : c 4 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1, f4]
                · have z1 : c 2 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d23
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o1_2 := O 1 2 d12 v2
            have n12 : ι 1 ≠ ι 2 := Df 1 2 rfl d12 v2
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e4 : ι 1 = ι 4
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z2 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v5).1, o5_4, z2]
            · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
              · have z1 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                have z2 : c 2 ≤ M - τ 5 := N2 4 3 5 d43 v5 (by omega) o5_4
                linarith [(lo _ v1).2, z1, z2, f4]
              · have z1 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                have z2 : c 2 ≤ M - τ 1 := N2 2 3 1 d23 v1 (by omega) o1_2
                linarith [(lo _ v5).2, z1, z2, f4]
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v3 := hV _ _ d32
            have v4 := hV _ _ d45
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            by_cases e3 : ι 1 = ι 3
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  have z2 : c 2 ≤ M - τ 3 := N2 4 5 3 d45 v3 (by omega) o3_4
                  linarith [(lo _ v1).2, z1, z2]
                · have z1 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  have z2 : c 4 ≤ M - τ 1 := N2 4 5 1 d45 v1 (by omega) o1_4
                  linarith [(lo _ v3).2, z1, z2, f4]
              · rcases Mid 0 1 2 rfl rfl (by norm_num) d10 d12 with m1 | m1
                · have z1 : c 4 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1, f4]
                · have z1 : c 2 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1]
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v3).1, z1]
          · have v1 := hV _ _ d10
            have v3 := hV _ _ d32
            have v5 := hV _ _ d54
            by_cases e3 : ι 1 = ι 3
            · by_cases e5 : ι 1 = ι 5
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                  · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                    · have z2 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                      have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      linarith [(lo _ v1).2, up _ v5, z2, z3]
                    · have z2 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                      have z3 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      linarith [(lo _ v1).2, up _ v3, z2, z3, f4]
                  · have z2 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                    have z3 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                    linarith [up _ v3, (lo _ v5).2, z2, z3, f4]
                · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                  · have z2 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                    have z3 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                    linarith [(lo _ v3).2, up _ v5, z2, z3, f4]
                  · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                    · have z2 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                      have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                      linarith [up _ v1, (lo _ v3).2, z2, z3, f4]
                    · have z2 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                      have z3 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                      linarith [up _ v1, (lo _ v5).2, z2, z3]
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                  linarith [(lo _ v3).1, z1]
                · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                  linarith [(lo _ v5).1, z1]
            · by_cases e5 : ι 1 = ι 5
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                  linarith [(lo _ v1).1, z1]
                · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                  linarith [(lo _ v3).1, z1]
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                  linarith [(lo _ v1).1, z1]
                · have z1 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                  linarith [(lo _ v3).1, z1]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            by_cases e3 : ι 1 = ι 3
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases Mid 3 4 5 rfl rfl (by norm_num) d43 d45 with m4 | m4
                · have z1 : c 2 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1]
                · have z1 : c 4 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v1).2, z1, f4]
              · rcases Mid 0 1 2 rfl rfl (by norm_num) d10 d12 with m1 | m1
                · have z1 : c 4 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1, f4]
                · have z1 : c 2 ≤ M - c 2 - τ 4 := (m1 4 v4 (by omega)).2 o4_1
                  linarith [(lo _ v4).2, z1]
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z2 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v4).1, o4_3, z2]
          · have v1 := hV _ _ d10
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e3 : ι 1 = ι 3
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                · have z1 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                  have z2 : c 2 ≤ M - τ 5 := N2 4 3 5 d43 v5 (by omega) o5_4
                  linarith [(lo _ v1).2, z1, z2, f4]
                · have z2 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  have z3 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                  linarith [up _ v3, (lo _ v5).2, z2, z3, f4]
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                  have z4 : c 0 ≤ M - 2 * τ 5 + τ 4 := N1 5 4 4 d54 v4 (by omega) o5_4
                  linarith [(lo _ v5).2, o4_3, o5_4, z3, z4, f0]
                · have z2 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  have z3 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                  linarith [up _ v1, (lo _ v5).2, z2, z3]
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z1 : c 1 ≤ M - τ 1 := N2 3 2 1 d32 v1 (by omega) o1_3
                linarith [(lo _ v1).1, z1]
              · have z3 : c 1 ≤ M - τ 3 := N2 1 2 3 d12 v3 (by omega) o3_1
                linarith [(lo _ v5).1, o4_3, o5_4, z3]
    · rcases hE 2 (by norm_num) with d23 | d32
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d34
            have v4 := hV _ _ d45
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z2 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                have z3 : c 2 ≤ M - τ 3 := N2 4 5 3 d45 v3 (by omega) o3_4
                linarith [(lo _ v2).2, o2_1, z2, z3]
              · have z1 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                have z2 : c 4 ≤ M - τ 1 := N2 4 5 1 d45 v1 (by omega) o1_4
                linarith [(lo _ v3).2, z1, z2, f4]
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                have z2 : c 4 ≤ M - τ 4 := N2 1 0 4 d10 v4 (by omega) o4_1
                linarith [(lo _ v2).2, z1, z2, f4]
              · have z1 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                have z2 : c 2 ≤ M - τ 2 := N2 3 4 2 d34 v2 (by omega) o2_3
                linarith [(lo _ v4).2, z1, z2]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d34
            have v5 := hV _ _ d54
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o2_3 := O 2 3 d23 v3
            have n23 : ι 2 ≠ ι 3 := Df 2 3 rfl d23 v3
            by_cases e5 : ι 1 = ι 5
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                  · have z3 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                    have z4 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                    linarith [(lo _ v2).2, up _ v5, o2_1, z3, z4]
                  · have z3 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                    have z4 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                    linarith [(lo _ v2).2, up _ v3, o2_1, z3, z4, f4]
                · have z2 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  have z3 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                  linarith [up _ v3, (lo _ v5).2, z2, z3, f4]
              · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                · have z2 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  have z3 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                  linarith [(lo _ v3).2, up _ v5, z2, z3, f4]
                · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                  · have z2 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                    have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                    linarith [up _ v1, (lo _ v3).2, z2, z3, f4]
                  · have z2 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                    have z3 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                    linarith [up _ v1, (lo _ v5).2, z2, z3]
            · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
              · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                linarith [(lo _ v3).1, z1]
              · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                linarith [(lo _ v5).1, z1]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v4 := hV _ _ d43
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            by_cases e4 : ι 1 = ι 4
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z1 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v4).1, z1]
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases Mid 3 4 5 rfl rfl (by norm_num) d43 d45 with m4 | m4
                · have z2 : c 2 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v2).2, o2_1, z2]
                · have z2 : c 4 ≤ M - c 2 - τ 1 := (m4 1 v1 (by omega)).2 o1_4
                  linarith [(lo _ v2).2, o2_1, z2, f4]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z1 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                  have z2 : c 4 ≤ M - τ 4 := N2 1 0 4 d10 v4 (by omega) o4_1
                  linarith [(lo _ v2).2, z1, z2, f4]
                · have z1 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                  have z2 : c 2 ≤ M - τ 2 := N2 1 0 2 d10 v2 (by omega) o2_1
                  linarith [(lo _ v4).2, z1, z2]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            by_cases e4 : ι 1 = ι 4
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z1 : c 1 ≤ M - τ 2 := N2 4 3 2 d43 v2 (by omega) o2_4
                linarith [(lo _ v2).1, z1]
              · have z2 : c 1 ≤ M - τ 4 := N2 2 3 4 d23 v4 (by omega) o4_2
                linarith [(lo _ v5).1, o5_4, z2]
            · rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
              · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
                · have z2 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                  have z3 : c 2 ≤ M - τ 5 := N2 4 3 5 d43 v5 (by omega) o5_4
                  linarith [(lo _ v2).2, o2_1, z2, z3, f4]
                · have z1 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                  have z2 : c 2 ≤ M - τ 1 := N2 4 3 1 d43 v1 (by omega) o1_4
                  linarith [(lo _ v5).2, z1, z2, f4]
              · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
                · have z1 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                  have z2 : c 4 ≤ M - τ 4 := N2 1 0 4 d10 v4 (by omega) o4_1
                  linarith [(lo _ v2).2, z1, z2, f4]
                · have z2 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                  have z3 : c 2 ≤ M - τ 2 := N2 1 0 2 d10 v2 (by omega) o2_1
                  linarith [(lo _ v5).2, o5_4, z2, z3]
      · rcases hE 3 (by norm_num) with d34 | d43
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d45
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o3_4 := O 3 4 d34 v4
            have n34 : ι 3 ≠ ι 4 := Df 3 4 rfl d34 v4
            rcases le_total (τ 1) (τ 4) with o1_4 | o4_1
            · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
              · have z4 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                linarith [(lo _ v4).2, up _ v4, o2_1, o3_2, z4]
              · have z1 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                have z2 : c 4 ≤ M - τ 1 := N2 4 5 1 d45 v1 (by omega) o1_4
                linarith [(lo _ v3).2, z1, z2, f4]
            · rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
              · have z2 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
                have z3 : c 4 ≤ M - τ 4 := N2 1 0 4 d10 v4 (by omega) o4_1
                linarith [(lo _ v3).2, o3_2, z2, z3, f4]
              · have z1 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
                have z2 : c 2 ≤ M - τ 2 := N2 1 0 2 d10 v2 (by omega) o2_1
                linarith [(lo _ v4).2, z1, z2]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v5 := hV _ _ d54
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            by_cases e5 : ι 1 = ι 5
            · rcases le_total (τ 1) (τ 5) with o1_5 | o5_1
              · rcases le_total (τ 1) (τ 3) with o1_3 | o3_1
                · have z4 : c 2 ≤ τ 3 - τ 1 := S 1 3 v1 v3 (by omega) o1_3
                  linarith [(lo _ v5).2, up _ v5, o2_1, o3_2, z4]
                · have z2 : c 4 ≤ τ 5 - τ 1 := S 1 5 v1 v5 (by omega) o1_5
                  have z3 : c 2 ≤ τ 1 - τ 3 := S 3 1 v3 v1 (by omega) o3_1
                  linarith [(lo _ v3).2, up _ v5, z2, z3, f4]
              · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
                · have z2 : c 4 ≤ τ 1 - τ 5 := S 5 1 v5 v1 (by omega) o5_1
                  have z3 : c 2 ≤ τ 5 - τ 3 := S 3 5 v3 v5 (by omega) o3_5
                  linarith [up _ v1, (lo _ v3).2, z2, z3, f4]
                · have z1 : c 2 ≤ τ 3 - τ 5 := S 5 3 v5 v3 (by omega) o5_3
                  have z2 : c 2 ≤ M - τ 3 := N2 2 1 3 d21 v3 (by omega) o3_2
                  linarith [(lo _ v5).2, z1, z2]
            · rcases le_total (τ 3) (τ 5) with o3_5 | o5_3
              · have z1 : c 1 ≤ M - τ 3 := N2 5 4 3 d54 v3 (by omega) o3_5
                linarith [(lo _ v3).1, z1]
              · have z1 : c 1 ≤ M - τ 5 := N2 3 4 5 d34 v5 (by omega) o5_3
                linarith [(lo _ v5).1, z1]
        · rcases hE 4 (by norm_num) with d45 | d54
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
            · have z2 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
              have z3 : c 2 ≤ M - 2 * τ 4 + τ 3 := N1 4 5 3 d45 v3 (by omega) o4_3
              linarith [(lo _ v4).2, o3_2, z2, z3]
            · have z1 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
              have z2 : c 2 ≤ M - τ 2 := N2 1 0 2 d10 v2 (by omega) o2_1
              linarith [(lo _ v4).2, z1, z2]
          · have v1 := hV _ _ d10
            have v2 := hV _ _ d21
            have v3 := hV _ _ d32
            have v4 := hV _ _ d43
            have v5 := hV _ _ d54
            have o2_1 := O 2 1 d21 v1
            have n21 : ι 2 ≠ ι 1 := Df 2 1 rfl d21 v1
            have o3_2 := O 3 2 d32 v2
            have n32 : ι 3 ≠ ι 2 := Df 3 2 rfl d32 v2
            have o4_3 := O 4 3 d43 v3
            have n43 : ι 4 ≠ ι 3 := Df 4 3 rfl d43 v3
            have o5_4 := O 5 4 d54 v4
            have n54 : ι 5 ≠ ι 4 := Df 5 4 rfl d54 v4
            rcases le_total (τ 2) (τ 4) with o2_4 | o4_2
            · have z3 : c 2 ≤ τ 4 - τ 2 := S 2 4 v2 v4 (by omega) o2_4
              have z4 : c 2 ≤ M - τ 5 := N2 4 3 5 d43 v5 (by omega) o5_4
              linarith [(lo _ v5).2, o3_2, o4_3, z3, z4]
            · have z2 : c 2 ≤ τ 2 - τ 4 := S 4 2 v4 v2 (by omega) o4_2
              have z3 : c 2 ≤ M - τ 2 := N2 1 0 2 d10 v2 (by omega) o2_1
              linarith [(lo _ v5).2, o5_4, z2, z3]

/-! ## What a silent run must satisfy -/

/-- No robot is at `p` before time `Y` in the run `r`. -/
def fetchWirelessGap_Avoid (r : Fin 2 → ℝ → Point) (p : Point) (Y : ℝ) : Prop :=
  ∀ j v, 0 ≤ v → v < Y → r j v ≠ p

/-- At every placement at the arc distance `α` some robot is at the treasure by time `M`. -/
def fetchWirelessGap_Reaches (A : FetchStrategy) (α M : ℝ) : Prop :=
  ∀ t e : Point, (⟨t, e, α⟩ : FetchInstance).WellFormed → ∃ r s, 0 ≤ s ∧ s ≤ M ∧ A.γ ⟨t, e, α⟩ r s = t

/-- An algorithm that meets the claimed time reaches the treasure by `1 + π - α + 2 sin (α / 2)`. -/
theorem fetchWirelessGap_reaches {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (hT : A.T α ≤ 1 + Real.pi - α + 4 * Real.sin (α / 2))
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α)) :
    fetchWirelessGap_Reaches A α (1 + Real.pi - α + 2 * Real.sin (α / 2)) := by
  intro t e hw
  obtain ⟨r, t₁, t₂, h0, h12, h2, hp, -, hq⟩ := hS _ hw rfl
  refine ⟨r, t₁, h0, ?_, hp⟩
  have h := hA.speedBounded hw r t₁ t₂ h0 h12
  rw [hp, hq, dist_comm, hw.2.2.2.2] at h
  change 2 * Real.sin (α / 2) ≤ _ at h
  linarith

/-- If the run at `w` is silent and avoids both points of `w'`, then the run at `w'` is silent. -/
theorem fetchWirelessGap_transfer {A : FetchStrategy} (hA : A.Admissible .wireless) {w w' : FetchInstance}
    (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α) {u : ℝ} (hc : Clear A w u)
    (ht : fetchWirelessGap_Avoid (A.γ w) w'.treasure u) (he : fetchWirelessGap_Avoid
        (A.γ w) w'.exit u) : Clear A w' u := by
  intro j v hv hvu
  by_contra hno
  have hno' : A.γ w' j v = w'.treasure ∨ A.γ w' j v = w'.exit := by
    by_contra h
    exact hno ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩
  obtain ⟨Y, hY0, ⟨i, hi⟩, hmin⟩ := exists_first_visit (γ := A.γ w')
    (fun j => hA.speedBounded hw' j) (p := w'.treasure) (q := w'.exit) ⟨v, hv, j, hno'⟩
  have hYv : Y ≤ v := by
    by_contra hlt
    exact hno (hmin j v hv (not_le.mp hlt))
  have hYu := hYv.trans_lt hvu
  have hag := agree_of_clear hA hw hw' hα hY0 (fun j v h0 h1 => hc j v h0 (h1.trans hYu)) hmin
    i Y hY0 le_rfl
  rcases hi with h | h
  · exact ht i Y hY0 hYu (hag.trans h)
  · exact he i Y hY0 hYu (hag.trans h)

/-- **Edge rule.**  If robot `i` finds `p` after time `1 + π - α` and `q`, at arc distance `α`, is unvisited, then the
other robot is near enough to `q` to be there by time `M`: `p` may be the exit and `q` the treasure. -/
theorem fetchWirelessGap_near {A : FetchStrategy} (hA : A.Admissible .wireless) {α M : ℝ}
    (hR : fetchWirelessGap_Reaches A α M)
    {w : FetchInstance} (hw : w.WellFormed) (hα : w.α = α) {Y : ℝ} (hY0 : 0 ≤ Y) (hc : Clear A w Y)
    {p q : Point} (hpq : (⟨q, p, α⟩ : FetchInstance).WellFormed) {i j : Fin 2} (hij : j ≠ i)
    (hi : A.γ w i Y = p) (hp : fetchWirelessGap_Avoid (A.γ w) p Y) (hq : fetchWirelessGap_Avoid (A.γ w) q Y)
    (hlate : M - 2 * Real.sin (α / 2) < Y) : dist (A.γ w j Y) q ≤ M - Y := by
  have hC : Clear A ⟨q, p, α⟩ Y := fetchWirelessGap_transfer hA hw hpq hα hc hq hp
  have hag := agree_of_clear hA hw hpq hα hY0 hc hC
  obtain ⟨r, s, hs0, hs, hr⟩ := hR q p hpq
  have hYs : Y ≤ s := by
    by_contra h
    exact (hC r s hs0 (not_le.mp h)).1 hr
  have hd := hA.speedBounded hpq r Y s hY0 hYs
  rw [hr, ← hag r Y hY0 le_rfl] at hd
  by_cases h : r = i
  · subst h
    have h2 : dist p q = 2 * Real.sin (α / 2) := hpq.2.2.2.2
    rw [hi, h2] at hd
    linarith
  · have h3 : r = j := by omega
    subst h3
    linarith

/-- Two placements with the same exit look the same until a treasure is found. -/
theorem fetchWirelessGap_agree_exit {A : FetchStrategy} (hA : A.Admissible .wireless) {w w' : FetchInstance}
    (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α) (he : w.exit = w'.exit) {u : ℝ}
    (h : fetchWirelessGap_Avoid (A.γ w) w.treasure u) (h' : fetchWirelessGap_Avoid (A.γ w') w'.treasure u) (j : Fin 2) :
    A.Agree w w' j u := by
  have hlt : ∀ s, 0 ≤ s → s < u → A.γ w j s = A.γ w' j s := by
    intro s hs hsu
    by_contra hne
    obtain ⟨i, r, hr0, hrs, hag, hobs⟩ := hA.information w w' hw hw' hα j s hs hne
    have h1 := h i r hr0 (hrs.trans_lt hsu)
    have h2 := h' i r hr0 (hrs.trans_lt hsu)
    have h3 := hag r hr0 le_rfl
    rw [h3] at h1
    exact hobs (by simp [FetchStrategy.observe, h1, h2, h3, he])
  intro v hv hvu
  rcases hvu.lt_or_eq with hvu | rfl
  · exact hlt v hv hvu
  · rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, hA.start w hw j, hA.start w' hw' j]
    · exact agree_at_limit (hA.speedBounded hw j) (hA.speedBounded hw' j) h0 hlt

/-- The first time at the treasure is at most `M`. -/
theorem fetchWirelessGap_first_treasure {A : FetchStrategy} (hA : A.Admissible .wireless) {α M : ℝ}
    (hR : fetchWirelessGap_Reaches A α M) {p q : Point} (hw : (⟨q, p, α⟩ : FetchInstance).WellFormed) :
    ∃ u k, 0 ≤ u ∧ u ≤ M ∧ A.γ ⟨q, p, α⟩ k u = q ∧ fetchWirelessGap_Avoid (A.γ ⟨q, p, α⟩) q u := by
  obtain ⟨r, s, hs0, hs, hr⟩ := hR q p hw
  obtain ⟨u, hu0, ⟨k, hk⟩, hmin⟩ := exists_first_visit (γ := A.γ ⟨q, p, α⟩)
    (fun j => hA.speedBounded hw j) (p := q) (q := q) ⟨s, hs0, r, Or.inl hr⟩
  refine ⟨u, k, hu0, ?_, hk.elim id id, fun j v h0 h1 => (hmin j v h0 h1).1⟩
  by_contra h
  exact (hmin r s hs0 (by linarith [not_le.mp h])).1 hr

/-- The middle rule when the treasure at `q` would be reached first. -/
theorem fetchWirelessGap_middle_aux {A : FetchStrategy} (hA : A.Admissible .wireless) {α M C : ℝ}
    {w : FetchInstance} (hw : w.WellFormed) (hα : w.α = α) {Y : ℝ} (hY0 : 0 ≤ Y) (hc : Clear A w Y)
    {p q q' : Point} (hpq : (⟨q, p, α⟩ : FetchInstance).WellFormed)
    (hpq' : (⟨q', p, α⟩ : FetchInstance).WellFormed) (hC : C ≤ dist q q') {i j : Fin 2} (hij : j ≠ i)
    (hi : A.γ w i Y = p) (hp : fetchWirelessGap_Avoid (A.γ w) p Y) (hq : fetchWirelessGap_Avoid (A.γ w) q Y)
    (hq' : fetchWirelessGap_Avoid (A.γ w) q' Y) (hlate : M - 2 * Real.sin (α / 2) < Y) {u u' : ℝ} {k k' : Fin 2}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hk : A.γ ⟨q, p, α⟩ k u = q) (hu : fetchWirelessGap_Avoid (A.γ ⟨q, p, α⟩) q u)
    (huM' : u' ≤ M) (hk' : A.γ ⟨q', p, α⟩ k' u' = q') (hu' : fetchWirelessGap_Avoid (A.γ ⟨q', p, α⟩) q' u')
    (huu : u ≤ u') : dist (A.γ w j Y) q ≤ M - C - Y := by
  have hC1 : Clear A ⟨q, p, α⟩ Y := fetchWirelessGap_transfer hA hw hpq hα hc hq hp
  have hC2 : Clear A ⟨q', p, α⟩ Y := fetchWirelessGap_transfer hA hw hpq' hα hc hq' hp
  have hag := agree_of_clear hA hw hpq hα hY0 hc hC1
  have hag' := agree_of_clear hA hw hpq' hα hY0 hc hC2
  have hYu : Y ≤ u := by
    by_contra h
    exact (hC1 k u hu0 (not_le.mp h)).1 hk
  have hd := hA.speedBounded hpq k Y u hY0 hYu
  rw [hk, ← hag k Y hY0 le_rfl] at hd
  have hkj : k = j := by
    by_contra h
    have h3 : k = i := by omega
    subst h3
    have h2 : dist p q = 2 * Real.sin (α / 2) := hpq.2.2.2.2
    rw [hi, h2] at hd
    linarith
  subst hkj
  have hd' := hA.speedBounded hpq' k' Y u' hY0 (hYu.trans huu)
  rw [hk', ← hag' k' Y hY0 le_rfl] at hd'
  have hkj' : k' = k := by
    by_contra h
    have h3 : k' = i := by omega
    subst h3
    have h2 : dist p q' = 2 * Real.sin (α / 2) := hpq'.2.2.2.2
    rw [hi, h2] at hd'
    linarith
  subst hkj'
  have he := fetchWirelessGap_agree_exit hA hpq hpq' rfl rfl hu (fun j v h0 h1 => hu' j v h0 (h1.trans_le huu)) k'
    u hu0 le_rfl
  have hs := hA.speedBounded hpq' k' u u' hu0 huu
  rw [hk', ← he, hk] at hs
  linarith

/-- **Middle rule.**  If robot `i` finds `p` after time `1 + π - α` and both points `q`, `q'` at arc distance `α` from
`p` are unvisited, then the other robot must be able to visit both by time `M`. -/
theorem fetchWirelessGap_middle {A : FetchStrategy} (hA : A.Admissible .wireless) {α M C : ℝ}
    (hR : fetchWirelessGap_Reaches A α M) {w : FetchInstance} (hw : w.WellFormed) (hα : w.α = α) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hc : Clear A w Y) {p q q' : Point} (hpq : (⟨q, p, α⟩ : FetchInstance).WellFormed)
    (hpq' : (⟨q', p, α⟩ : FetchInstance).WellFormed) (hC : C ≤ dist q q') {i j : Fin 2} (hij : j ≠ i)
    (hi : A.γ w i Y = p) (hp : fetchWirelessGap_Avoid (A.γ w) p Y) (hq : fetchWirelessGap_Avoid (A.γ w) q Y)
    (hq' : fetchWirelessGap_Avoid (A.γ w) q' Y) (hlate : M - 2 * Real.sin (α / 2) < Y) :
    dist (A.γ w j Y) q ≤ M - C - Y ∨ dist (A.γ w j Y) q' ≤ M - C - Y := by
  obtain ⟨u, k, hu0, huM, hk, hu⟩ := fetchWirelessGap_first_treasure hA hR hpq
  obtain ⟨u', k', hu0', huM', hk', hu'⟩ := fetchWirelessGap_first_treasure hA hR hpq'
  rcases le_total u u' with h | h
  · exact Or.inl (fetchWirelessGap_middle_aux hA hw hα hY0 hc hpq hpq' hC hij hi hp hq hq' hlate hu0 huM hk hu
      huM' hk' hu' h)
  · exact Or.inr (fetchWirelessGap_middle_aux hA hw hα hY0 hc hpq' hpq (by rwa [dist_comm]) hij hi hp hq' hq hlate
      hu0' huM' hk' hu' huM hk hu h)

/-! ## The silent run on a chain of points -/

/-- **The finds of the silent run on a chain** `P 0, P 1, …` of points, consecutive ones at arc distance `α`.  Robot
`ι v` finds `P v` at time `τ v` if `V v`; `D v u` says that then the neighbour `P u` is unvisited; `c m` is the distance
of points whose indices differ by `m`; `q` are the positions at time `s`. -/
structure FetchWirelessGapRun (P : ℕ → Point) (c : ℕ → ℝ) (M lo s : ℝ) (N : ℕ) (q : Fin 2 → Point) (ι : ℕ → Fin 2)
    (τ : ℕ → ℝ) (V : ℕ → Prop) (D : ℕ → ℕ → Prop) : Prop where
  edge : ∀ k, k < N → D k (k + 1) ∨ D (k + 1) k
  vis : ∀ v u, D v u → V v
  late : ∀ v, V v → lo ≤ τ v
  up : ∀ v, V v → τ v ≤ M
  same : ∀ v w, V v → V w → ι v = ι w → τ v ≤ τ w → c (fetchWirelessGapSep v w) ≤ τ w - τ v
  order : ∀ v u, D v u → V u → τ v ≤ τ u
  near₁ : ∀ v u w, D v u → V w → ι w ≠ ι v → τ v ≤ τ w → c (fetchWirelessGapSep w u) ≤ M - 2 * τ v + τ w
  near₂ : ∀ v u w, D v u → V w → ι w ≠ ι v → τ w ≤ τ v → c (fetchWirelessGapSep w u) ≤ M - τ w
  mid : ∀ a v b, v = a + 1 → b = a + 2 → D v a → D v b →
    (∀ w, V w → ι w ≠ ι v → (τ v ≤ τ w → c (fetchWirelessGapSep w a) ≤ M - c 2 - 2 * τ v + τ w) ∧
      (τ w ≤ τ v → c (fetchWirelessGapSep w a) ≤ M - c 2 - τ w)) ∨
    (∀ w, V w → ι w ≠ ι v → (τ v ≤ τ w → c (fetchWirelessGapSep w b) ≤ M - c 2 - 2 * τ v + τ w) ∧
      (τ w ≤ τ v → c (fetchWirelessGapSep w b) ≤ M - c 2 - τ w))
  mid_le : ∀ a v b, v = a + 1 → b = a + 2 → D v a → D v b → τ v ≤ M - c 2
  pos : ∀ v, V v → dist (q (ι v)) (P v) ≤ τ v - s

/-- **The silent run exists** on every chain whose placements are all unfound until `1 + x`, with `x > π - α`. -/
theorem fetchWirelessGap_exists_run {A : FetchStrategy} (hA : A.Admissible .wireless) {α M x s : ℝ}
    (hR : fetchWirelessGap_Reaches A α M) {P : ℕ → Point} {N : ℕ} (hN : 0 < N) {c : ℕ → ℝ}
    (hc : ∀ m n, dist (P m) (P n) = c (fetchWirelessGapSep m n))
    (hwf : ∀ k, (⟨P k, P (k + 1), α⟩ : FetchInstance).WellFormed) {w : FetchInstance}
    (hw : w.WellFormed) (hα : w.α = α) (hcw : Clear A w (1 + x)) (h0 : 0 ≤ s) (hs : s ≤ 1 + x)
    (hx : M - 2 * Real.sin (α / 2) < 1 + x)
    (hlate : ∀ k, k < N → Clear A ⟨P k, P (k + 1), α⟩ (1 + x)) :
    ∃ ι τ V D, FetchWirelessGapRun P c M (1 + x) s N (fun i => A.γ w i s) ι τ V D := by
  have hf : ∀ k : Fin N, ∃ Y, 0 ≤ Y ∧ Y ≤ M ∧
      (∃ i, A.γ ⟨P k, P (k + 1), α⟩ i Y = P k ∨ A.γ ⟨P k, P (k + 1), α⟩ i Y = P (k + 1)) ∧
      Clear A ⟨P k, P (k + 1), α⟩ Y := by
    intro k
    obtain ⟨r, t, ht0, ht, hr⟩ := hR _ _ (hwf k)
    obtain ⟨Y, hY0, hhit, hmin⟩ := exists_first_visit (γ := A.γ ⟨P k, P (k + 1), α⟩)
      (fun j => hA.speedBounded (hwf k) j) (p := P k) (q := P (k + 1)) ⟨t, ht0, r, Or.inl hr⟩
    refine ⟨Y, hY0, ?_, hhit, hmin⟩
    by_contra h
    exact (hmin r t ht0 (by linarith [not_le.mp h])).1 hr
  choose Y hY0 hYM hhit hclr using hf
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max Y
  have hYx : ∀ k, 1 + x ≤ Y k := by
    intro k
    by_contra h
    obtain ⟨i, hi⟩ := hhit k
    have h1 := hlate k k.2 i (Y k) (hY0 k) (not_le.mp h)
    exact hi.elim h1.1 h1.2
  obtain ⟨r, hr⟩ : ∃ r, r = A.γ ⟨P m, P (m + 1), α⟩ := ⟨_, rfl⟩
  have hagm : ∀ (k : Fin N) i v, 0 ≤ v → v ≤ Y k → r i v = A.γ ⟨P k, P (k + 1), α⟩ i v := by
    intro k i
    rw [hr]
    exact agree_of_clear hA (hwf m) (hwf k) rfl (hY0 k)
      (fun j v h0 h1 => hclr m j v h0 (h1.trans_le (hm k))) (hclr k) i
  have hspeed : ∀ i, SpeedBounded 1 (r i) := fun i => by
    rw [hr]
    exact hA.speedBounded (hwf m) i
  let G : ℕ → Fin 2 → ℝ → Prop := fun v i T => 1 + x ≤ T ∧ T ≤ Y m ∧ r i T = P v ∧ fetchWirelessGap_Avoid r (P v) T
  have hx0 : 0 ≤ 1 + x := h0.trans hs
  have huniq : ∀ {v i T i' T'}, G v i T → G v i' T' → T = T' := by
    intro v i T i' T' h h'
    rcases lt_trichotomy T T' with hl | hl | hl
    · exact absurd h.2.2.1 (h'.2.2.2 i T (hx0.trans h.1) hl)
    · exact hl
    · exact absurd h'.2.2.1 (h.2.2.2 i' T' (hx0.trans h'.1) hl)
  have hch : ∀ v, ∃ z : Fin 2 × ℝ, (∃ i T, G v i T) → G v z.1 z.2 := by
    intro v
    by_cases h : ∃ i T, G v i T
    · obtain ⟨i, T, h⟩ := h
      exact ⟨(i, T), fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose z hz using hch
  have hwu : ∀ {v u : ℕ}, (u = v + 1 ∨ v = u + 1) → (⟨P u, P v, α⟩ : FetchInstance).WellFormed := by
    intro v u h
    rcases h with rfl | rfl
    · exact wf_symm (hwf v)
    · exact hwf u
  have hcl : ∀ {v}, (∃ i T, G v i T) → Clear A ⟨P m, P (m + 1), α⟩ (z v).2 := fun hv j t h0 h1 =>
    hclr m j t h0 (h1.trans_le (hz _ hv).2.1)
  have hnear : ∀ v u, ((∃ i T, G v i T) ∧ fetchWirelessGap_Avoid r (P u) (z v).2 ∧ (u = v + 1 ∨ v = u + 1)) →
      ∀ j, j ≠ (z v).1 → dist (r j (z v).2) (P u) ≤ M - (z v).2 := by
    intro v u ⟨hv, hu, huv⟩ j hj
    have g := hz _ hv
    have h1 := hcl hv
    subst hr
    exact fetchWirelessGap_near hA hR (hwf m) rfl (hx0.trans g.1) h1 (hwu huv) hj g.2.2.1 g.2.2.2 hu
      (by linarith [g.1])
  have hmid : ∀ a v b, v = a + 1 → b = a + 2 → (∃ i T, G v i T) → fetchWirelessGap_Avoid r (P a) (z v).2 →
      fetchWirelessGap_Avoid r (P b) (z v).2 → ∀ j, j ≠ (z v).1 →
      dist (r j (z v).2) (P a) ≤ M - c 2 - (z v).2 ∨ dist (r j (z v).2) (P b) ≤ M - c 2 - (z v).2 := by
    intro a v b hva hba hv ha hb j hj
    have g := hz _ hv
    have h1 := hcl hv
    have h2 : c 2 ≤ dist (P a) (P b) := by
      rw [hc, hba, show fetchWirelessGapSep a (a + 2) = 2 by unfold fetchWirelessGapSep; omega]
    subst hr
    exact fetchWirelessGap_middle hA hR (hwf m) rfl (hx0.trans g.1) h1 (hwu (Or.inr hva)) (hwu (Or.inl (by omega))) h2
      hj g.2.2.1 g.2.2.2 ha hb (by linarith [g.1])
  have hfar : ∀ {v w : ℕ} {p : Point} {R : ℝ}, (∃ i T, G v i T) → (∃ i T, G w i T) →
      dist (r (z w).1 (z v).2) p ≤ R - (z v).2 →
      ((z v).2 ≤ (z w).2 → dist (P w) p ≤ R - 2 * (z v).2 + (z w).2) ∧
        ((z w).2 ≤ (z v).2 → dist (P w) p ≤ R - (z w).2) := by
    intro v w p R hv hw' hd
    have g := hz _ hv
    have g' := hz _ hw'
    have ht := dist_triangle (P w) (r (z w).1 (z v).2) p
    constructor
    · intro hle
      have h1 := hspeed (z w).1 (z v).2 (z w).2 (hx0.trans g.1) hle
      rw [g'.2.2.1, dist_comm] at h1
      linarith
    · intro hle
      have h1 := hspeed (z w).1 (z w).2 (z v).2 (hx0.trans g'.1) hle
      rw [g'.2.2.1] at h1
      linarith
  have hother : ∀ i : Fin 2, ∃ j, j ≠ i := fun i => ⟨1 - i, by omega⟩
  refine ⟨fun v => (z v).1, fun v => (z v).2, fun v => ∃ i T, G v i T,
    fun v u => (∃ i T, G v i T) ∧ fetchWirelessGap_Avoid r (P u) (z v).2 ∧ (u = v + 1 ∨ v = u + 1), ?_⟩
  refine ⟨?_, fun v u h => h.1, fun v h => (hz v h).1, fun v h => (hz v h).2.1.trans (hYM m), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi⟩ := hhit ⟨k, hk⟩
    have hav : fetchWirelessGap_Avoid r (P k) (Y ⟨k, hk⟩) ∧ fetchWirelessGap_Avoid r (P (k + 1)) (Y ⟨k, hk⟩) := by
      constructor
      · intro j v h0 h1
        rw [hagm ⟨k, hk⟩ j v h0 h1.le]
        exact (hclr ⟨k, hk⟩ j v h0 h1).1
      · intro j v h0 h1
        rw [hagm ⟨k, hk⟩ j v h0 h1.le]
        exact (hclr ⟨k, hk⟩ j v h0 h1).2
    rw [← hagm ⟨k, hk⟩ i _ (hY0 _) le_rfl] at hi
    rcases hi with hi | hi
    · have g : G k i (Y ⟨k, hk⟩) := ⟨hYx _, hm _, hi, hav.1⟩
      refine Or.inl ⟨⟨_, _, g⟩, ?_, Or.inl rfl⟩
      rw [huniq (hz k ⟨_, _, g⟩) g]
      exact hav.2
    · have g : G (k + 1) i (Y ⟨k, hk⟩) := ⟨hYx _, hm _, hi, hav.2⟩
      refine Or.inr ⟨⟨_, _, g⟩, ?_, Or.inr rfl⟩
      rw [huniq (hz (k + 1) ⟨_, _, g⟩) g]
      exact hav.1
  · intro v w hv hw' hi hle
    have hi' : (z v).1 = (z w).1 := hi
    have h1 := hspeed (z w).1 (z v).2 (z w).2 (hx0.trans (hz v hv).1) hle
    rw [(hz w hw').2.2.1, ← hi', (hz v hv).2.2.1, hc, one_mul] at h1
    exact h1
  · intro v u h hu
    by_contra hlt
    exact h.2.1 _ _ (hx0.trans (hz u hu).1) (not_le.mp hlt) (hz u hu).2.2.1
  · intro v u w h hw' hi hle
    rw [← hc]
    exact (hfar h.1 hw' (hnear v u h _ hi)).1 hle
  · intro v u w h hw' hi hle
    rw [← hc]
    exact (hfar h.1 hw' (hnear v u h _ hi)).2 hle
  · intro a v b hva hba ha hb
    obtain ⟨j, hj⟩ := hother (z v).1
    have hall : ∀ i : Fin 2, i ≠ (z v).1 → i = j := fun i hi => by omega
    rcases hmid a v b hva hba ha.1 ha.2.1 hb.2.1 j hj with h | h
    · refine Or.inl fun w hw' hi => ?_
      rw [← hall _ hi] at h
      rw [← hc]
      exact hfar ha.1 hw' h
    · refine Or.inr fun w hw' hi => ?_
      rw [← hall _ hi] at h
      rw [← hc]
      exact hfar ha.1 hw' h
  · intro a v b hva hba ha hb
    obtain ⟨j, hj⟩ := hother (z v).1
    rcases hmid a v b hva hba ha.1 ha.2.1 hb.2.1 j hj with h | h
    · linarith [dist_nonneg.trans h]
    · linarith [dist_nonneg.trans h]
  · intro v hv
    have g := hz v hv
    have hag := agree_of_clear hA hw (hwf m) hα hx0 hcw
      (fun j t h0 h1 => hclr m j t h0 (h1.trans_le (hYx m))) (z v).1 s h0 hs
    have h1 := hspeed (z v).1 s (z v).2 h0 (hs.trans g.1)
    rw [g.2.2.1, one_mul] at h1
    change dist (A.γ w (z v).1 s) (P v) ≤ _
    rw [hag, ← hr]
    exact h1

/-! ## Five points between two opposite robots -/

/-- **Triple rule.**  Of three consecutive points one is found by time `M - c 2`. -/
theorem fetchWirelessGap_triple {P : ℕ → Point} {c : ℕ → ℝ} {M lo s : ℝ} {N : ℕ} {q : Fin 2 → Point} {ι : ℕ → Fin 2}
    {τ : ℕ → ℝ} {V : ℕ → Prop} {D : ℕ → ℕ → Prop} (H : FetchWirelessGapRun P c M lo s N q ι τ V D) (hlo : M - c 1 < lo)
    (h21 : c 2 ≤ c 1) {a : ℕ} (ha : a + 2 ≤ N) :
    ∃ v, (v = a ∨ v = a + 1 ∨ v = a + 2) ∧ V v ∧ τ v ≤ M - c 2 := by
  by_contra hno
  have hl : ∀ v, (v = a ∨ v = a + 1 ∨ v = a + 2) → V v → M - c 2 < τ v := by
    intro v hv hV
    by_contra h
    exact hno ⟨v, hv, hV, not_lt.mp h⟩
  have s2 : fetchWirelessGapSep a (a + 2) = 2 := by unfold fetchWirelessGapSep; omega
  have s2' : fetchWirelessGapSep (a + 2) a = 2 := by unfold fetchWirelessGapSep; omega
  have s1 : fetchWirelessGapSep a (a + 1) = 1 := by unfold fetchWirelessGapSep; omega
  have s1' : fetchWirelessGapSep (a + 2) (a + 1) = 1 := by unfold fetchWirelessGapSep; omega
  rcases H.edge a (by omega) with d1 | d1 <;> rcases H.edge (a + 1) (by omega) with d2 | d2
  · have v0 := H.vis _ _ d1
    have v1 := H.vis _ _ d2
    have o := H.order _ _ d1 v1
    have hne : ι a ≠ ι (a + 1) := by
      intro he
      have h := H.same _ _ v0 v1 he o
      rw [s1] at h
      linarith [H.late _ v0, H.up _ v1]
    have h := H.near₂ _ _ a d2 v0 hne o
    rw [show a + 1 + 1 = a + 2 from rfl, s2] at h
    linarith [hl a (Or.inl rfl) v0]
  · have v0 := H.vis _ _ d1
    have v2 : V (a + 2) := H.vis _ _ d2
    have l0 := hl a (Or.inl rfl) v0
    have l2 := hl (a + 2) (Or.inr (Or.inr rfl)) v2
    by_cases he : ι a = ι (a + 2)
    · rcases le_total (τ a) (τ (a + 2)) with o | o
      · have h := H.same _ _ v0 v2 he o
        rw [s2] at h
        linarith [H.up _ v2]
      · have h := H.same _ _ v2 v0 he.symm o
        rw [s2'] at h
        linarith [H.up _ v0]
    · rcases le_total (τ a) (τ (a + 2)) with o | o
      · have h := H.near₂ _ _ a d2 v0 he o
        rw [s1] at h
        linarith [H.late _ v0]
      · have h := H.near₂ _ _ (a + 2) d1 v2 (Ne.symm he) o
        rw [s1'] at h
        linarith [H.late _ v2]
  · have h := H.mid_le a (a + 1) (a + 2) rfl rfl d1 d2
    linarith [hl (a + 1) (Or.inr (Or.inl rfl)) (H.vis _ _ d1)]
  · have v1 := H.vis _ _ d1
    have v2 : V (a + 2) := H.vis _ _ d2
    have o : τ (a + 2) ≤ τ (a + 1) := H.order _ _ d2 v1
    have hne : ι (a + 2) ≠ ι (a + 1) := by
      intro he
      have h := H.same _ _ v2 v1 he o
      rw [s1'] at h
      linarith [H.late _ v2, H.up _ v1]
    have h := H.near₂ _ _ (a + 2) d1 v2 hne o
    rw [s2'] at h
    linarith [hl (a + 2) (Or.inr (Or.inr rfl)) v2]

/-- **No silent run copes with five points placed symmetrically between two opposite robots.**  Robot `0` can reach
only `P 1` and `P 4` by time `M - c 2`, robot `1` only `P 0` and `P 3`.  So they find `P 1` and `P 3`, and at the first
of these finds the other robot is too far from both neighbours of the found point. -/
theorem fetchWirelessGap_chain_five {P : ℕ → Point} {c : ℕ → ℝ} {M lo s : ℝ} {q : Fin 2 → Point} {ι : ℕ → Fin 2}
    {τ : ℕ → ℝ} {V : ℕ → Prop} {D : ℕ → ℕ → Prop} (H : FetchWirelessGapRun P c M lo s 4 q ι τ V D) (hlo : M - c 1 < lo)
    (hslo : s ≤ lo) (h21 : c 2 ≤ c 1) (h3 : M - c 2 - s < c 3) (h4 : 2 * (M - c 2 - s - 0.77) < c 3)
    (h5 : 2 * (M - c 2 - s - 0.77) < c 1)
    (far₀ : M - c 2 - s < dist (q 0) (P 0) ∧ M - c 2 - s < dist (q 0) (P 2) ∧ M - c 2 - s < dist (q 0) (P 3))
    (far₁ : M - c 2 - s < dist (q 1) (P 1) ∧ M - c 2 - s < dist (q 1) (P 2) ∧ M - c 2 - s < dist (q 1) (P 4))
    (d₀ : 0.77 ≤ dist (q 0) (P 1)) (d₁ : 0.77 ≤ dist (q 1) (P 3)) : False := by
  have hrob : ∀ v i, V v → τ v ≤ M - c 2 → M - c 2 - s < dist (q i) (P v) → ι v ≠ i := by
    intro v i hv ht hd he
    have h := H.pos v hv
    rw [he] at h
    linarith
  have r2 : V 2 → ¬ τ 2 ≤ M - c 2 := by
    intro hv ht
    have h0 := hrob 2 0 hv ht far₀.2.1
    have h1 := hrob 2 1 hv ht far₁.2.1
    omega
  have r03 : V 0 → τ 0 ≤ M - c 2 → V 3 → τ 3 ≤ M - c 2 → False := by
    intro v0 t0 v3 t3
    have h0 := hrob 0 0 v0 t0 far₀.1
    have h1 := hrob 3 0 v3 t3 far₀.2.2
    have l0 := H.late _ v0
    have l3 := H.late _ v3
    rcases le_total (τ 0) (τ 3) with o | o
    · have h : c 3 ≤ τ 3 - τ 0 := H.same 0 3 v0 v3 (by omega) o
      linarith
    · have h : c 3 ≤ τ 0 - τ 3 := H.same 3 0 v3 v0 (by omega) o
      linarith
  have r14 : V 1 → τ 1 ≤ M - c 2 → V 4 → τ 4 ≤ M - c 2 → False := by
    intro v0 t0 v3 t3
    have h0 := hrob 1 1 v0 t0 far₁.1
    have h1 := hrob 4 1 v3 t3 far₁.2.2
    have l0 := H.late _ v0
    have l3 := H.late _ v3
    rcases le_total (τ 1) (τ 4) with o | o
    · have h : c 3 ≤ τ 4 - τ 1 := H.same 1 4 v0 v3 (by omega) o
      linarith
    · have h : c 3 ≤ τ 1 - τ 4 := H.same 4 1 v3 v0 (by omega) o
      linarith
  have main : (V 1 ∧ τ 1 ≤ M - c 2) ∧ V 3 ∧ τ 3 ≤ M - c 2 := by
    obtain ⟨a, ha, va, ta⟩ := fetchWirelessGap_triple H hlo h21 (a := 0) (by norm_num)
    obtain ⟨b, hb, vb, tb⟩ := fetchWirelessGap_triple H hlo h21 (a := 1) (by norm_num)
    obtain ⟨d, hd, vd, td⟩ := fetchWirelessGap_triple H hlo h21 (a := 2) (by norm_num)
    norm_num at ha hb hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      first
        | exact absurd ta (r2 va)
        | exact absurd tb (r2 vb)
        | exact absurd td (r2 vd)
        | exact ⟨⟨va, ta⟩, vd, td⟩
        | exact ⟨⟨va, ta⟩, vb, tb⟩
        | exact ⟨⟨vb, tb⟩, vd, td⟩
        | exact (r03 va ta vd td).elim
        | exact (r03 va ta vb tb).elim
        | exact (r14 va ta vd td).elim
        | exact (r14 vb tb vd td).elim
  obtain ⟨⟨v1, t1⟩, v3, t3⟩ := main
  have i1 := hrob 1 1 v1 t1 far₁.1
  have i3 := hrob 3 0 v3 t3 far₀.2.2
  have e1 : ι 1 = 0 := by omega
  have e3 : ι 3 = 1 := by omega
  have p1 := H.pos 1 v1
  have p3 := H.pos 3 v3
  rw [e1] at p1
  rw [e3] at p3
  have n0 : V 0 → ¬ τ 0 ≤ M - c 2 := fun v0 t0 => r03 v0 t0 v3 t3
  have n4 : V 4 → ¬ τ 4 ≤ M - c 2 := fun v4 t4 => r14 v1 t1 v4 t4
  have d10 : D 1 0 := by
    rcases H.edge 0 (by norm_num) with d | d
    · exact absurd ((H.order _ _ d v1).trans t1) (n0 (H.vis _ _ d))
    · exact d
  have d12 : D 1 2 := by
    rcases H.edge 1 (by norm_num) with d | d
    · exact d
    · exact absurd ((H.order _ _ d v1).trans t1) (r2 (H.vis _ _ d))
  have d32 : D 3 2 := by
    rcases H.edge 2 (by norm_num) with d | d
    · exact absurd ((H.order _ _ d v3).trans t3) (r2 (H.vis _ _ d))
    · exact d
  have d34 : D 3 4 := by
    rcases H.edge 3 (by norm_num) with d | d
    · exact d
    · exact absurd ((H.order _ _ d v3).trans t3) (n4 (H.vis _ _ d))
  rcases le_total (τ 1) (τ 3) with o | o
  · rcases H.mid 0 1 2 rfl rfl d10 d12 with h | h
    · have h' : c 3 ≤ M - c 2 - 2 * τ 1 + τ 3 := (h 3 v3 (by omega)).1 o
      linarith
    · have h' : c 1 ≤ M - c 2 - 2 * τ 1 + τ 3 := (h 3 v3 (by omega)).1 o
      linarith
  · rcases H.mid 2 3 4 rfl rfl d32 d34 with h | h
    · have h' : c 1 ≤ M - c 2 - 2 * τ 3 + τ 1 := (h 1 v1 (by omega)).1 o
      linarith
    · have h' : c 3 ≤ M - c 2 - 2 * τ 3 + τ 1 := (h 1 v1 (by omega)).1 o
      linarith

/-! ## Chains of points on the circle -/

/-- The point `k` of the chain `θ, θ + α, θ + 2 α, …`. -/
noncomputable def fetchWirelessGap_pt (θ α : ℝ) (k : ℕ) : Point := circlePoint (θ + k * α)

/-- The distance of two points of a chain whose indices differ by `m`. -/
noncomputable def fetchWirelessGap_chord (α : ℝ) (m : ℕ) : ℝ := |2 * Real.sin (m * α / 2)|

/-- Distances in a chain depend only on the difference of the indices. -/
theorem fetchWirelessGap_dist_pt (θ α : ℝ) (m n : ℕ) :
    dist (fetchWirelessGap_pt θ α m) (fetchWirelessGap_pt θ α n) = fetchWirelessGap_chord α
        (fetchWirelessGapSep m n) := by
  have hsq : dist (fetchWirelessGap_pt θ α m) (fetchWirelessGap_pt θ α n) ^ 2 = fetchWirelessGap_chord α
      (fetchWirelessGapSep m n) ^ 2 := by
    unfold fetchWirelessGap_pt fetchWirelessGap_chord
    rw [dist_circlePoint_sq, sq_abs]
    have h : Real.cos (θ + m * α - (θ + n * α)) = Real.cos (2 * ((fetchWirelessGapSep m n : ℕ) * α / 2)) := by
      rcases le_total m n with hmn | hmn
      · have e : ((fetchWirelessGapSep m n : ℕ) : ℝ) = n - m := by
          rw [show fetchWirelessGapSep m n = n - m by unfold fetchWirelessGapSep; omega, Nat.cast_sub hmn]
        rw [e, ← Real.cos_neg]
        congr 1
        ring
      · have e : ((fetchWirelessGapSep m n : ℕ) : ℝ) = m - n := by
          rw [show fetchWirelessGapSep m n = m - n by unfold fetchWirelessGapSep; omega, Nat.cast_sub hmn]
        rw [e]
        congr 1
        ring
    rw [h, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((fetchWirelessGapSep m n : ℕ) * α / 2)]
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).mp hsq

/-- Consecutive points of a chain are a placement at the arc distance `α`. -/
theorem fetchWirelessGap_pt_wf (θ : ℝ) {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) (k : ℕ) :
    (⟨fetchWirelessGap_pt θ α k, fetchWirelessGap_pt θ α (k + 1), α⟩ : FetchInstance).WellFormed := by
  refine ⟨norm_circlePoint _, norm_circlePoint _, h0, hπ, ?_⟩
  change dist (fetchWirelessGap_pt θ α (k + 1)) (fetchWirelessGap_pt θ α k) = _
  rw [fetchWirelessGap_dist_pt, show fetchWirelessGapSep (k + 1) k = 1 by unfold fetchWirelessGapSep; omega]
  unfold fetchWirelessGap_chord
  rw [Nat.cast_one, one_mul, abs_of_nonneg]
  exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- `cos x < cos h` if some `x + 2 π n` is between `h` and `2π - h`. -/
theorem fetchWirelessGap_cos_lt {h x : ℝ} (n : ℤ) (h0 : 0 ≤ h) (h1 : h < x + n * (2 * Real.pi))
    (h2 : x + n * (2 * Real.pi) < 2 * Real.pi - h) : Real.cos x < Real.cos h := by
  rw [← Real.cos_add_int_mul_two_pi x n]
  exact cos_lt_of_mem h0 h1 h2

/-- The same for `-x`. -/
theorem fetchWirelessGap_cos_lt' {h x : ℝ} (n : ℤ) (h0 : 0 ≤ h) (h1 : h < -x + n * (2 * Real.pi))
    (h2 : -x + n * (2 * Real.pi) < 2 * Real.pi - h) : Real.cos x < Real.cos h := by
  rw [← Real.cos_neg]
  exact fetchWirelessGap_cos_lt n h0 h1 h2

/-- **Four gaps between the six points `k (π - β)`** in which an arc of half-width `h` has room. -/
theorem fetchWirelessGap_room {β h t : ℝ} (hβ : 0 < β) (h0 : 0 < h) (hβπ : 5 * β < Real.pi)
    (ht : (Real.pi - β + h < t ∧ t < 2 * Real.pi - 4 * β - h) ∨
      (2 * Real.pi - 4 * β + h < t ∧ t < 2 * Real.pi - 2 * β - h) ∨
      (2 * Real.pi - 2 * β + h < t ∧ t < 2 * Real.pi - h) ∨
      (2 * Real.pi + h < t ∧ t < 3 * Real.pi - 5 * β - h)) (k : ℕ) (hk : k ≤ 5) :
    Real.cos (k * (Real.pi - β) - t) < Real.cos h := by
  have hπ := Real.pi_pos
  rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩ <;> interval_cases k <;> push_cast <;>
    first
      | exact fetchWirelessGap_cos_lt 0 h0.le (by push_cast; linarith) (by push_cast; linarith)
      | exact fetchWirelessGap_cos_lt' 0 h0.le (by push_cast; linarith) (by push_cast; linarith)
      | exact fetchWirelessGap_cos_lt (-1) h0.le (by push_cast; linarith) (by push_cast; linarith)
      | exact fetchWirelessGap_cos_lt' (-1) h0.le (by push_cast; linarith) (by push_cast; linarith)

/-- A number `t` with `t` in one interval and `t + δ` in another. -/
theorem fetchWirelessGap_exists_between {l₁ u₁ l₂ u₂ δ : ℝ} (h1 : l₁ < u₁) (h2 : l₂ < u₂) (h3 : l₁ + δ < u₂)
    (h4 : l₂ < u₁ + δ) : ∃ t, (l₁ < t ∧ t < u₁) ∧ l₂ < t + δ ∧ t + δ < u₂ := by
  obtain ⟨t, t1, t2⟩ := exists_between (max_lt (lt_min h1 (by linarith : l₁ < u₂ - δ))
    (lt_min (by linarith : l₂ - δ < u₁) (by linarith : l₂ - δ < u₂ - δ)))
  obtain ⟨a1, a2⟩ := max_lt_iff.mp t1
  obtain ⟨b1, b2⟩ := lt_min_iff.mp t2
  exact ⟨t, ⟨a1, b1⟩, by linarith, by linarith⟩

/-- Six points turned away from two arcs, the second one at the angle `δ ∈ [0, π]` ahead of the first. -/
theorem fetchWirelessGap_six_aux {β ha hb a δ : ℝ} (hβ : 0 < β) (h0 : 0 < ha) (h1 : 0 < hb)
    (hH : 2 * (ha + hb) + 3 * β < Real.pi) (h2b : hb < β) (hd0 : 0 ≤ δ) (hdπ : δ ≤ Real.pi)
    (hβπ : 5 * β < Real.pi)
    (hw : δ < Real.pi + β - (ha + hb) ∨ (2 * ha < Real.pi - 5 * β ∧ 2 * hb < Real.pi - 5 * β)) :
    ∃ θ : ℝ, ∀ k : ℕ, k ≤ 5 → Real.cos (θ + k * (Real.pi - β) - a) < Real.cos ha ∧
      Real.cos (θ + k * (Real.pi - β) - (a + δ)) < Real.cos hb := by
  have key : ∀ t, (∀ k : ℕ, k ≤ 5 → Real.cos (k * (Real.pi - β) - t) < Real.cos ha) →
      (∀ k : ℕ, k ≤ 5 → Real.cos (k * (Real.pi - β) - (t + δ)) < Real.cos hb) →
      ∃ θ : ℝ, ∀ k : ℕ, k ≤ 5 → Real.cos (θ + k * (Real.pi - β) - a) < Real.cos ha ∧
        Real.cos (θ + k * (Real.pi - β) - (a + δ)) < Real.cos hb := by
    intro t ht ht'
    refine ⟨a - t, fun k hk => ⟨?_, ?_⟩⟩
    · rw [show a - t + k * (Real.pi - β) - a = k * (Real.pi - β) - t by ring]
      exact ht k hk
    · rw [show a - t + k * (Real.pi - β) - (a + δ) = k * (Real.pi - β) - (t + δ) by ring]
      exact ht' k hk
  have hA : Real.pi - β + ha < 2 * Real.pi - 4 * β - ha := by linarith
  by_cases c1 : δ < Real.pi - 3 * β - (ha + hb)
  · obtain ⟨t, t1, t2⟩ := fetchWirelessGap_exists_between hA
      (by linarith : Real.pi - β + hb < 2 * Real.pi - 4 * β - hb) (δ := δ) (by linarith) (by linarith)
    exact key t (fetchWirelessGap_room hβ h0 hβπ (Or.inl t1)) (fetchWirelessGap_room hβ h1 hβπ (Or.inl t2))
  have c1 := not_lt.mp c1
  by_cases c2 : δ < Real.pi - β - (ha + hb)
  · obtain ⟨t, t1, t2⟩ := fetchWirelessGap_exists_between hA
      (by linarith : 2 * Real.pi - 4 * β + hb < 2 * Real.pi - 2 * β - hb) (δ := δ) (by linarith)
      (by linarith)
    exact key t (fetchWirelessGap_room hβ h0 hβπ (Or.inl t1)) (fetchWirelessGap_room hβ h1 hβπ (Or.inr (Or.inl t2)))
  have c2 := not_lt.mp c2
  rcases hw with hw | ⟨w1, w2⟩
  · obtain ⟨t, t1, t2⟩ := fetchWirelessGap_exists_between hA
      (by linarith : 2 * Real.pi - 2 * β + hb < 2 * Real.pi - hb) (δ := δ) (by linarith) (by linarith)
    exact key t (fetchWirelessGap_room hβ h0 hβπ (Or.inl t1)) (fetchWirelessGap_room hβ h1 hβπ (Or.inr (Or.inr
        (Or.inl t2))))
  · by_cases c3 : δ < Real.pi + β - (ha + hb)
    · obtain ⟨t, t1, t2⟩ := fetchWirelessGap_exists_between hA
        (by linarith : 2 * Real.pi - 2 * β + hb < 2 * Real.pi - hb) (δ := δ) (by linarith) (by linarith)
      exact key t (fetchWirelessGap_room hβ h0 hβπ (Or.inl t1)) (fetchWirelessGap_room hβ h1 hβπ (Or.inr (Or.inr
          (Or.inl t2))))
    have c3 := not_lt.mp c3
    obtain ⟨t, t1, t2⟩ := fetchWirelessGap_exists_between hA
      (by linarith : 2 * Real.pi + hb < 3 * Real.pi - 5 * β - hb) (δ := δ) (by linarith) (by linarith)
    exact key t (fetchWirelessGap_room hβ h0 hβπ (Or.inl t1)) (fetchWirelessGap_room hβ h1 hβπ (Or.inr (Or.inr
        (Or.inr t2))))

/-- **Six points `θ + k (π - β)` can be turned away from two arcs** of half-widths `ha`, `hb` around `a`, `b`, unless
the arcs are nearly opposite and together wider than `β`. -/
theorem fetchWirelessGap_six_exists {β ha hb : ℝ} (hβ : 0 < β) (h0 : 0 < ha) (h1 : 0 < hb)
    (hH : 2 * (ha + hb) + 3 * β < Real.pi) (h2a : ha < β) (h2b : hb < β) (hβπ : 5 * β < Real.pi) (a b : ℝ)
    (hw : ha + hb < β ∨ (2 * ha < Real.pi - 5 * β ∧ 2 * hb < Real.pi - 5 * β) ∨
      (β ≤ ha + hb ∧ -Real.cos (ha + hb - β) < Real.cos (b - a))) :
    ∃ θ : ℝ, ∀ k : ℕ, k ≤ 5 → Real.cos (θ + k * (Real.pi - β) - a) < Real.cos ha ∧
      Real.cos (θ + k * (Real.pi - β) - b) < Real.cos hb := by
  obtain ⟨n, hn⟩ := exists_turn (h := Real.pi) (y := b - a) Real.pi_pos.le
    (by rw [Real.cos_pi]; exact Real.neg_one_le_cos _)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = b - a - n * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hδ] at hn
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  have hcos : Real.cos (b - a) = Real.cos |δ| := by
    rw [Real.cos_abs, hδ, Real.cos_sub_int_mul_two_pi]
  have hw' : |δ| < Real.pi + β - (ha + hb) ∨
      (2 * ha < Real.pi - 5 * β ∧ 2 * hb < Real.pi - 5 * β) := by
    rcases hw with hw | hw | ⟨w1, w2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr hw
    · left
      by_contra hlt
      have hlt := not_lt.mp hlt
      rw [hcos, ← Real.cos_pi_sub] at w2
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi - (ha + hb - β)) hn
        (by linarith)
      linarith
  rcases le_total 0 δ with hs | hs
  · rw [abs_of_nonneg hs] at hw'
    obtain ⟨θ, hθ⟩ := fetchWirelessGap_six_aux (a := a) hβ h0 h1 hH h2b hs n2 hβπ hw'
    refine ⟨θ, fun k hk => ⟨(hθ k hk).1, ?_⟩⟩
    have e : θ + k * (Real.pi - β) - b = θ + k * (Real.pi - β) - (a + δ) - n * (2 * Real.pi) := by
      rw [hδ]; ring
    rw [e, Real.cos_sub_int_mul_two_pi]
    exact (hθ k hk).2
  · rw [abs_of_nonpos hs, add_comm ha hb] at hw'
    obtain ⟨θ, hθ⟩ := fetchWirelessGap_six_aux (a := b) (δ := -δ) hβ h1 h0 (by linarith) h2a (by linarith)
      (by linarith) hβπ (hw'.imp id And.symm)
    refine ⟨θ, fun k hk => ⟨?_, (hθ k hk).1⟩⟩
    have e : θ + k * (Real.pi - β) - a = θ + k * (Real.pi - β) - (b + -δ) + n * (2 * Real.pi) := by
      rw [hδ]; ring
    rw [e, Real.cos_add_int_mul_two_pi]
    exact (hθ k hk).2

/-- Polar coordinates of a point of the disk. -/
theorem fetchWirelessGap_polar (q : Point) : ∃ a r : ℝ, 0 ≤ r ∧ r = ‖q‖ ∧
    ∀ φ, dist (circlePoint φ) q ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (φ - a) := by
  obtain ⟨a, r, hr, hrq, hq⟩ : ∃ a r : ℝ, 0 ≤ r ∧ r = ‖q‖ ∧ q = r • circlePoint a := by
    by_cases h0 : q = 0
    · exact ⟨0, 0, le_rfl, by rw [h0, norm_zero], by rw [h0, zero_smul]⟩
    · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hs : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : Point) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      obtain ⟨a, -, -, ha⟩ := exists_angle _ hs
      change circlePoint a = ‖q‖⁻¹ • q at ha
      exact ⟨a, ‖q‖, norm_nonneg _, rfl, by rw [ha, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  refine ⟨a, r, hr, hrq, fun φ => ?_⟩
  rw [hq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, EvacuationDisk.circlePoint_zero,
    EvacuationDisk.circlePoint_one, sq_abs]
  have h1 := Real.cos_sq_add_sin_sq φ
  have h2 := Real.cos_sq_add_sin_sq a
  rw [Real.cos_sub φ a]
  linear_combination h1 + r ^ 2 * h2

/-- From the squared distance: the ball of radius `ρ < sin h` covers less than the arc of half-width `h`. -/
theorem fetchWirelessGap_far_wide {d ρ h r C : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.sin h)
    (hsq : d ^ 2 = 1 + r ^ 2 - 2 * r * C) (hC : C < Real.cos h) : ρ < d := by
  by_contra hlt
  have h4 : d ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hd (not_lt.mp hlt) 2
  have h5 : ρ ^ 2 < Real.sin h ^ 2 := pow_lt_pow_left₀ hρ hρ0 two_ne_zero
  have h6 := mul_le_mul_of_nonneg_left hC.le hr
  nlinarith [Real.sin_sq_add_cos_sq h, sq_nonneg (r - Real.cos h)]

/-! ## The numbers -/

/-- Bounds on `π`. -/
theorem fetchWirelessGap_pi : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.1416 := by
  have h1 := Real.pi_lt_d4
  have h2 := Real.pi_gt_d4
  norm_num at h1 h2 ⊢
  exact ⟨h2, h1⟩

/-- **The chords** for `α = π - β`, `0.4415 ≤ β ≤ 0.6217`. -/
theorem fetchWirelessGap_chords {β : ℝ} (h1 : 0.4415 ≤ β) (h2 : β ≤ 0.6217) :
    fetchWirelessGap_chord (Real.pi - β) 1 = 2 * Real.sin ((Real.pi - β) / 2) ∧ fetchWirelessGap_chord
        (Real.pi - β) 1 ≤ 1.953 ∧
      1.89 ≤ fetchWirelessGap_chord (Real.pi - β) 1 ∧ fetchWirelessGap_chord (Real.pi - β) 2 ≤ 1.185 ∧
      2 * (0.85735 * β + 0.0486) ≤ fetchWirelessGap_chord (Real.pi - β) 2 ∧
      2.34 ≤ fetchWirelessGap_chord (Real.pi - β) 3 + fetchWirelessGap_chord (Real.pi - β) 2 ∧
      0.67 ≤ fetchWirelessGap_chord (Real.pi - β) 4 - fetchWirelessGap_chord (Real.pi - β) 2 := by
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  norm_num at h1 h2 p1 p2 ⊢
  have m1 : 0 ≤ (β - 883 / 2000) * (6217 / 10000 - β) := mul_nonneg (by linarith) (by linarith)
  have hcube : β ^ 3 ≤ 0.8559 * β - 0.29179 := by
    have h := mul_nonneg m1 (by linarith : 0 ≤ β + 883 / 2000 + 6217 / 10000)
    norm_num
    nlinarith
  norm_num at hcube
  have hs := Real.sin_ge_sub_cube (x := β) (by linarith)
  have hs1 : 0.85735 * β + 0.0486 ≤ Real.sin β := by
    norm_num
    linarith
  norm_num at hs1
  have hs2 : Real.sin β ≤ 0.5925 := by
    have h := (abs_le.mp (Real.sin_bound (x := β) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
    rw [abs_of_nonneg (by linarith : 0 ≤ β)] at h
    have h3 : 1.08 * β - 0.432 ≤ β ^ 3 := by
      norm_num
      nlinarith [mul_nonneg (by linarith : 0 ≤ β + 6 / 5) (sq_nonneg (β - 3 / 5))]
    have h4 : β ^ 5 ≤ 0.093 := by
      have h5 : β ^ 5 ≤ (6217 / 10000) ^ 5 := pow_le_pow_left₀ (by linarith) h2 5
      norm_num at h5 ⊢
      linarith
    norm_num at h3 h4 ⊢
    linarith
  norm_num at hs2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
  -- the first chord
  have e1 : fetchWirelessGap_chord (Real.pi - β) 1 = 2 * Real.sin ((Real.pi - β) / 2) := by
    unfold fetchWirelessGap_chord
    rw [Nat.cast_one, one_mul, abs_of_nonneg]
    exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have e1' : fetchWirelessGap_chord (Real.pi - β) 1 = 2 - 4 * Real.sin (β / 4) ^ 2 := by
    rw [e1, show (Real.pi - β) / 2 = Real.pi / 2 - 2 * (β / 4) by ring, Real.sin_pi_div_two_sub,
      Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (β / 4)]
  have q1 : 0.109 ≤ Real.sin (β / 4) := by
    have h := Real.sin_ge_sub_cube (x := β / 4) (by linarith)
    have h5 : (β / 4) ^ 3 ≤ 0.0038 := by
      have h6 : (β / 4) ^ 3 ≤ (6217 / 40000) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      norm_num at h6 ⊢
      linarith
    norm_num at h5 ⊢
    linarith
  have q2 : Real.sin (β / 4) ≤ 0.156 := by
    have h := Real.sin_le (x := β / 4) (by linarith)
    norm_num
    linarith
  norm_num at q1 q2
  -- the second chord
  have e2 : fetchWirelessGap_chord (Real.pi - β) 2 = 2 * Real.sin β := by
    unfold fetchWirelessGap_chord
    rw [show ((2 : ℕ) : ℝ) * (Real.pi - β) / 2 = Real.pi - β by push_cast; ring, Real.sin_pi_sub,
      abs_of_nonneg]
    linarith
  -- the third chord
  have e3 : 2 - 4 * Real.sin (3 * β / 4) ^ 2 ≤ fetchWirelessGap_chord (Real.pi - β) 3 := by
    unfold fetchWirelessGap_chord
    have e : Real.sin (((3 : ℕ) : ℝ) * (Real.pi - β) / 2) = -Real.cos (2 * (3 * β / 4)) := by
      rw [show ((3 : ℕ) : ℝ) * (Real.pi - β) / 2 = Real.pi / 2 - 2 * (3 * β / 4) + Real.pi by push_cast; ring,
        Real.sin_add_pi, Real.sin_pi_div_two_sub]
    rw [e, Real.cos_two_mul]
    refine le_trans (le_of_eq ?_) (neg_le_abs _)
    linarith [Real.sin_sq_add_cos_sq (3 * β / 4)]
  have q3 : Real.sin (3 * β / 4) ≤ 0.69397 * β + 0.02134 := by
    obtain ⟨u, hu⟩ : ∃ u, u = 3 * β / 4 := ⟨_, rfl⟩
    rw [← hu]
    have u0 : 0.33 ≤ u := by norm_num; linarith
    have u1 : u ≤ 0.4663 := by norm_num; linarith
    norm_num at u0 u1
    have h := (abs_le.mp (Real.sin_bound (x := u) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
    rw [abs_of_nonneg (by linarith : 0 ≤ u)] at h
    have h3 : 0.48 * u - 0.128 ≤ u ^ 3 := by
      norm_num
      nlinarith [mul_nonneg (by linarith : 0 ≤ u + 4 / 5) (sq_nonneg (u - 2 / 5))]
    have h4 : u ^ 5 ≤ 0.0473 * u := by
      have h5 : u ^ 4 ≤ (4663 / 10000) ^ 4 := pow_le_pow_left₀ (by linarith) u1 4
      have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ u)
      have h7 : u ^ 5 = u ^ 4 * u := by ring
      rw [h7]
      norm_num at h6 ⊢
      linarith
    norm_num at h3 h4 ⊢
    linarith
  have q3' : 0 ≤ Real.sin (3 * β / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  norm_num at q3
  have q3s := pow_le_pow_left₀ q3' q3 2
  -- the fourth chord
  have e4 : 4 * Real.sin β * Real.cos β ≤ fetchWirelessGap_chord (Real.pi - β) 4 := by
    unfold fetchWirelessGap_chord
    have e : Real.sin (((4 : ℕ) : ℝ) * (Real.pi - β) / 2) = -Real.sin (2 * β) := by
      rw [show ((4 : ℕ) : ℝ) * (Real.pi - β) / 2 = -(2 * β) + 2 * Real.pi by push_cast; ring,
        Real.sin_add_two_pi, Real.sin_neg]
    rw [e, Real.sin_two_mul]
    refine le_trans (le_of_eq ?_) (neg_le_abs _)
    ring
  have q4 : 0.335 ≤ Real.sin β * (2 * Real.cos β - 1) := by
    have hb : 1.27447 - 1.0632 * β ≤ 2 * Real.cos β - 1 := by
      norm_num
      nlinarith
    norm_num at hb
    have h := mul_le_mul hs1 hb (by linarith) (by linarith)
    norm_num
    nlinarith
  norm_num at q4
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1']; nlinarith
  · rw [e1']; nlinarith
  · rw [e2]; linarith
  · rw [e2]; linarith
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

/-! ## The two cases -/

/-- The bound on the time at which the treasure is reached, as a function of `β = π - α`. -/
noncomputable def fetchWirelessGap_M (β : ℝ) : ℝ := 1 + β + fetchWirelessGap_chord (Real.pi - β) 1

/-- A chain far from both positions at time `1 + x / 2` gives a silent run. -/
theorem fetchWirelessGap_run_of_far {A : FetchStrategy} (hA : A.Admissible .wireless) {β x ρ : ℝ} (h1 : 0.4415 ≤ β)
    (h2 : β ≤ 0.6217) (hR : fetchWirelessGap_Reaches A (Real.pi - β) (fetchWirelessGap_M β)) {w : FetchInstance}
        (hw : w.WellFormed)
    (hα : w.α = Real.pi - β) (hx : β < x) (hxρ : x ≤ 2 * ρ) (hc : Clear A w (1 + x)) {N : ℕ} (hN : 0 < N)
    {θ : ℝ} (hfar : ∀ k, k ≤ N → ∀ i, ρ < dist (fetchWirelessGap_pt θ (Real.pi - β) k) (A.γ w i (1 + x / 2))) :
    ∃ ι τ V D, FetchWirelessGapRun (fetchWirelessGap_pt θ (Real.pi - β)) (fetchWirelessGap_chord (Real.pi - β))
        (fetchWirelessGap_M β) (1 + x) (1 + x / 2) N
      (fun i => A.γ w i (1 + x / 2)) ι τ V D := by
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  norm_num at h1 h2 p1 p2
  have hwf := fetchWirelessGap_pt_wf θ (α := Real.pi - β) (by linarith) (by linarith)
  refine fetchWirelessGap_exists_run hA hR hN (fetchWirelessGap_dist_pt θ _) hwf hw hα hc (by linarith)
      (by linarith) ?_ ?_
  · rw [← (fetchWirelessGap_chords (by norm_num; exact h1) (by norm_num; exact h2)).1]
    unfold fetchWirelessGap_M
    linarith
  · intro k hk j v h0 hv
    exact clear_extend hA hw (hwf k) hα (by linarith) hxρ hc (fun i => hfar k (by omega) i)
      (fun i => hfar (k + 1) (by omega) i) j v h0 (by linarith)

/-- **Six points far from both robots are impossible.** -/
theorem fetchWirelessGap_six_false {A : FetchStrategy} (hA : A.Admissible .wireless) {β x ρ : ℝ} (h1 : 0.4415 ≤ β)
    (h2 : β ≤ 0.6217) (hR : fetchWirelessGap_Reaches A (Real.pi - β) (fetchWirelessGap_M β)) {w : FetchInstance}
        (hw : w.WellFormed)
    (hα : w.α = Real.pi - β) (hx : β < x) (hx2 : 1.76 - 2.4294 * β < x) (hxρ : x ≤ 2 * ρ)
    (hc : Clear A w (1 + x)) {θ : ℝ}
    (hfar : ∀ k, k ≤ 5 → ∀ i, ρ < dist (fetchWirelessGap_pt θ (Real.pi - β) k) (A.γ w i (1 + x / 2))) : False := by
  obtain ⟨ι, τ, V, D, H⟩ := fetchWirelessGap_run_of_far hA h1 h2 hR hw hα hx hxρ hc (by norm_num) hfar
  obtain ⟨-, c1, -, c2, c2', -, c4⟩ := fetchWirelessGap_chords h1 h2
  refine fetchWirelessGap_chain_six ι τ V D (abs_nonneg _) c2 c4 H.edge H.vis (fun v hv => ?_) H.up H.same H.order
    H.near₁ H.near₂ (fun a v b h h' _ => H.mid a v b h h')
  have h := H.late v hv
  unfold fetchWirelessGap_M
  norm_num at hx2 c1 c2' ⊢
  constructor <;> linarith

/-- **The case `2.62 ≤ α ≤ 2.7`**: the six points always have room. -/
theorem fetchWirelessGap_case_high {A : FetchStrategy} (hA : A.Admissible .wireless) {β : ℝ} (h1 : Real.pi - 2.7 ≤ β)
    (h2 : β ≤ Real.pi - 2.62) (hR : fetchWirelessGap_Reaches A (Real.pi - β) (fetchWirelessGap_M β)) : False := by
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  obtain ⟨d, hd⟩ : ∃ d, d = Real.pi - β - 2.62 := ⟨_, rfl⟩
  norm_num at h1 h2 p1 p2 hd
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 2 / 25 := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 0.2655 + 1.47 * d := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 0.2619 + 1.376 * d := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 0.5235 + 2.75 * d := ⟨_, rfl⟩
  norm_num at hh hρ hx
  have b1 : 883 / 2000 ≤ β := by linarith
  have b2 : β ≤ 6217 / 10000 := by linarith
  have hsin : ρ < Real.sin h := by
    have hs := Real.sin_ge_sub_cube (x := h) (by linarith)
    have hc : h ^ 3 ≤ 0.3191 * h - 0.066 := by
      have m := mul_nonneg (mul_nonneg (by linarith : 0 ≤ h - 531 / 2000) (by linarith : 0 ≤ 3831 / 10000 - h))
        (by linarith : 0 ≤ h + 531 / 2000 + 3831 / 10000)
      norm_num
      nlinarith
    norm_num at hc
    linarith
  obtain ⟨w, hw, hα, hC⟩ := exists_clear hA (α := Real.pi - β) (ρ := ρ) (h := h) (by linarith) (by linarith)
    (by linarith) hsin (by linarith) (by linarith) (by linarith) 12
  have hc : Clear A w (1 + x) := by
    intro j v hv hvx
    refine hC j v hv (hvx.trans_le ?_)
    norm_num
    linarith
  obtain ⟨a, ha⟩ := exists_direction (A.γ w 0 (1 + x / 2)) (by linarith) hsin
  obtain ⟨b, hb⟩ := exists_direction (A.γ w 1 (1 + x / 2)) (by linarith) hsin
  obtain ⟨θ, hθ⟩ := fetchWirelessGap_six_exists (β := β) (ha := h) (hb := h) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) a b
    (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  exact fetchWirelessGap_six_false hA (by norm_num; exact b1) (by norm_num; exact b2) hR hw hα (by linarith)
    (by norm_num; linarith) (by linarith) hc
    (fun k hk => Fin.forall_fin_two.mpr ⟨ha _ (hθ k hk).1, hb _ (hθ k hk).2⟩)

/-- The directions of the five points, seen from robot `0` (direction `a`) and from robot `1` (direction `b`,
opposite up
to the error `2 e`). -/
theorem fetchWirelessGap_directions {a b β e θ : ℝ} (n : ℤ) (he : e = (b - a - Real.pi - n * (2 * Real.pi)) / 2)
    (hθ : θ = a + e + Real.pi / 2 + 2 * β) :
    (Real.cos (θ + (0 : ℕ) * (Real.pi - β) - a) = -Real.sin (2 * β + e) ∧
      Real.cos (θ + (1 : ℕ) * (Real.pi - β) - a) = Real.sin (β + e) ∧
      Real.cos (θ + (2 : ℕ) * (Real.pi - β) - a) = -Real.sin e ∧
      Real.cos (θ + (3 : ℕ) * (Real.pi - β) - a) = -Real.sin (β - e) ∧
      Real.cos (θ + (4 : ℕ) * (Real.pi - β) - a) = Real.sin (2 * β - e)) ∧
      Real.cos (θ + (0 : ℕ) * (Real.pi - β) - b) = Real.sin (2 * β - e) ∧
      Real.cos (θ + (1 : ℕ) * (Real.pi - β) - b) = -Real.sin (β - e) ∧
      Real.cos (θ + (2 : ℕ) * (Real.pi - β) - b) = -Real.sin e ∧
      Real.cos (θ + (3 : ℕ) * (Real.pi - β) - b) = Real.sin (β + e) ∧
      Real.cos (θ + (4 : ℕ) * (Real.pi - β) - b) = -Real.sin (2 * β + e) := by
  have hb : ∀ y, Real.cos (y - b) = -Real.cos (y - a - 2 * e) := by
    intro y
    rw [show y - b = y - a - 2 * e - Real.pi - n * (2 * Real.pi) by rw [he]; ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]
  -- the directions of the five points, seen from robot `0` and from robot `1`
  have a0 : Real.cos (θ + (0 : ℕ) * (Real.pi - β) - a) = -Real.sin (2 * β + e) := by
    rw [hθ, show a + e + Real.pi / 2 + 2 * β + (0 : ℕ) * (Real.pi - β) - a = 2 * β + e + Real.pi / 2 by
      push_cast; ring, Real.cos_add_pi_div_two]
  have a1 : Real.cos (θ + (1 : ℕ) * (Real.pi - β) - a) = Real.sin (β + e) := by
    rw [hθ, show a + e + Real.pi / 2 + 2 * β + (1 : ℕ) * (Real.pi - β) - a = β + e + Real.pi / 2 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  have a2 : Real.cos (θ + (2 : ℕ) * (Real.pi - β) - a) = -Real.sin e := by
    rw [hθ, show a + e + Real.pi / 2 + 2 * β + (2 : ℕ) * (Real.pi - β) - a = e + Real.pi / 2 + 2 * Real.pi by
      push_cast; ring, Real.cos_add_two_pi, Real.cos_add_pi_div_two]
  have a3 : Real.cos (θ + (3 : ℕ) * (Real.pi - β) - a) = -Real.sin (β - e) := by
    rw [hθ, show a + e + Real.pi / 2 + 2 * β + (3 : ℕ) * (Real.pi - β) - a =
      -(β - e) + Real.pi / 2 + Real.pi + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_add_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg]
  have a4 : Real.cos (θ + (4 : ℕ) * (Real.pi - β) - a) = Real.sin (2 * β - e) := by
    rw [hθ, show a + e + Real.pi / 2 + 2 * β + (4 : ℕ) * (Real.pi - β) - a =
      -(2 * β - e) + Real.pi / 2 + 2 * Real.pi + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg]
  have b0 : Real.cos (θ + (0 : ℕ) * (Real.pi - β) - b) = Real.sin (2 * β - e) := by
    rw [hb, hθ, show a + e + Real.pi / 2 + 2 * β + (0 : ℕ) * (Real.pi - β) - a - 2 * e =
      2 * β - e + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two, neg_neg]
  have b1 : Real.cos (θ + (1 : ℕ) * (Real.pi - β) - b) = -Real.sin (β - e) := by
    rw [hb, hθ, show a + e + Real.pi / 2 + 2 * β + (1 : ℕ) * (Real.pi - β) - a - 2 * e =
      β - e + Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  have b2 : Real.cos (θ + (2 : ℕ) * (Real.pi - β) - b) = -Real.sin e := by
    rw [hb, hθ, show a + e + Real.pi / 2 + 2 * β + (2 : ℕ) * (Real.pi - β) - a - 2 * e =
      -e + Real.pi / 2 + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi, Real.cos_add_pi_div_two,
      Real.sin_neg, neg_neg]
  have b3 : Real.cos (θ + (3 : ℕ) * (Real.pi - β) - b) = Real.sin (β + e) := by
    rw [hb, hθ, show a + e + Real.pi / 2 + 2 * β + (3 : ℕ) * (Real.pi - β) - a - 2 * e =
      -(β + e) + Real.pi / 2 + Real.pi + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_add_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg, neg_neg]
  have b4 : Real.cos (θ + (4 : ℕ) * (Real.pi - β) - b) = -Real.sin (2 * β + e) := by
    rw [hb, hθ, show a + e + Real.pi / 2 + 2 * β + (4 : ℕ) * (Real.pi - β) - a - 2 * e =
      -(2 * β + e) + Real.pi / 2 + 2 * Real.pi + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg]
  exact ⟨⟨a0, a1, a2, a3, a4⟩, b0, b1, b2, b3, b4⟩

/-- A robot near the circle is further than `1.3` from a point in a direction almost at a right angle or more. -/
theorem fetchWirelessGap_far_of_dir {d r C : ℝ} (hd0 : 0 ≤ d) (hr : 43 / 50 ≤ r) (hd : d ^ 2 = 1 + r ^ 2 - 2 * r * C)
    (hC : C ≤ 3 / 500) : 13 / 10 < d := by
  by_contra hlt
  have h4 := pow_le_pow_left₀ hd0 (not_lt.mp hlt) 2
  rw [hd] at h4
  norm_num at h4
  have h5 := mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ r)
  have h6 := mul_nonneg (by linarith : 0 ≤ r - 43 / 50) (by linarith : 0 ≤ r)
  nlinarith

/-- It is at least `0.77` away from a point in a direction with cosine at most `0.628`. -/
theorem fetchWirelessGap_near_of_dir {d r C : ℝ} (hd0 : 0 ≤ d) (hr : 0 ≤ r) (hd : d ^ 2 = 1 + r ^ 2 - 2 * r * C)
    (hC : C ≤ 157 / 250) : 77 / 100 ≤ d := by
  by_contra hlt
  have h4 := pow_le_pow_left₀ hd0 (not_le.mp hlt).le 2
  rw [hd] at h4
  norm_num at h4
  have h5 := mul_le_mul_of_nonneg_left hC hr
  nlinarith [sq_nonneg (r - 157 / 250)]

/-- **Opposite robots**: the five points of `fetchWirelessGap_chain_five`. -/
theorem fetchWirelessGap_opposite {A : FetchStrategy} (hA : A.Admissible .wireless) {β : ℝ} (h1 : 0.5215 ≤ β)
    (h2 : β ≤ 0.6216) (hR : fetchWirelessGap_Reaches A (Real.pi - β) (fetchWirelessGap_M β)) {w : FetchInstance}
        (hw : w.WellFormed)
    (hα : w.α = Real.pi - β) {x ρ : ℝ} (hx : x = β + 0.0005) (hρ : ρ = β / 2 + 0.0004)
    (hc : Clear A w (1 + x)) (hsin : ρ < Real.sin (β / 2 + 0.006)) {a b r₀ r₁ : ℝ} (hr0 : 0.86 ≤ r₀)
    (hr1 : 0.86 ≤ r₁)
    (hq0 : ∀ φ, dist (circlePoint φ) (A.γ w 0 (1 + x / 2)) ^ 2 = 1 + r₀ ^ 2 - 2 * r₀ * Real.cos (φ - a))
    (hq1 : ∀ φ, dist (circlePoint φ) (A.γ w 1 (1 + x / 2)) ^ 2 = 1 + r₁ ^ 2 - 2 * r₁ * Real.cos (φ - b))
    (hab : Real.cos (b - a) ≤ -Real.cos 0.012) : False := by
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  norm_num at h1 h2 p1 p2 hx hρ hr0 hr1 hab hsin
  obtain ⟨n, hn⟩ := exists_turn (h := 3 / 250) (y := b - a - Real.pi) (by norm_num)
    (by rw [Real.cos_sub_pi]; linarith)
  obtain ⟨e, he⟩ : ∃ e, e = (b - a - Real.pi - n * (2 * Real.pi)) / 2 := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : -(3 / 500) ≤ e ∧ e ≤ 3 / 500 := by
    obtain ⟨n1, n2⟩ := abs_le.mp hn
    constructor <;> linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = a + e + Real.pi / 2 + 2 * β := ⟨_, rfl⟩
  obtain ⟨-, c1, c1', c2, c2', c3, c4⟩ := fetchWirelessGap_chords (β := β) (by norm_num; linarith)
      (by norm_num; linarith)
  norm_num at c1 c1' c2 c2' c3 c4
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, b0, b1, b2, b3, b4⟩ := fetchWirelessGap_directions n he hθ
  -- the sines
  have s0 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 3 → 0 ≤ Real.sin y := fun h h' =>
    Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
  have sm : ∀ {y : ℝ}, 0 ≤ y → y ≤ 2 * β + 3 / 500 → Real.sin y < Real.cos (β / 2 + 3 / 500) := by
    intro y h h'
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have sc : 0 < Real.cos (β / 2 + 3 / 500) := (s0 le_rfl (by norm_num)).trans_lt (sm le_rfl (by linarith))
  have se : -Real.sin e ≤ 3 / 500 := by
    rw [← Real.sin_neg]
    rcases le_total 0 (-e) with h | h
    · linarith [Real.sin_le h]
    · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)]
  have se' : -Real.sin e < Real.cos (β / 2 + 3 / 500) := by
    rw [← Real.sin_neg]
    rcases le_total 0 (-e) with h | h
    · exact sm h (by linarith)
    · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)]
  have u1 := s0 (y := 2 * β + e) (by linarith) (by linarith)
  have u2 := s0 (y := β - e) (by linarith) (by linarith)
  have v1 := sm (y := β + e) (by linarith) (by linarith)
  have v2 := sm (y := 2 * β - e) (by linarith) (by linarith)
  have v3 := Real.sin_le (x := β + e) (by linarith)
  -- no point is found early
  have hfar : ∀ k, k ≤ 4 → ∀ i, ρ < dist (fetchWirelessGap_pt θ (Real.pi - β) k) (A.γ w i (1 + x / 2)) := by
    intro k hk
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine fetchWirelessGap_far_wide dist_nonneg (by linarith : 0 ≤ r₀) (by linarith) hsin (hq0 _) ?_
      interval_cases k
      · rw [a0]; linarith
      · rw [a1]; exact v1
      · rw [a2]; exact se'
      · rw [a3]; linarith
      · rw [a4]; exact v2
    · refine fetchWirelessGap_far_wide dist_nonneg (by linarith : 0 ≤ r₁) (by linarith) hsin (hq1 _) ?_
      interval_cases k
      · rw [b0]; exact v2
      · rw [b1]; linarith
      · rw [b2]; exact se'
      · rw [b3]; exact v1
      · rw [b4]; linarith
  obtain ⟨ι, τ, V, D, H⟩ := fetchWirelessGap_run_of_far hA (by norm_num; linarith) (by norm_num; linarith) hR hw hα
    (by linarith) (by linarith) hc (by norm_num) hfar
  -- distances from the positions at time `1 + x / 2`
  have hbig : fetchWirelessGap_M β - fetchWirelessGap_chord (Real.pi - β) 2 - (1 + x / 2) < 13 / 10 := by
    unfold fetchWirelessGap_M
    linarith
  have far : ∀ {q : Point} {k : ℕ} {r C : ℝ}, 43 / 50 ≤ r →
      dist (circlePoint (θ + k * (Real.pi - β))) q ^ 2 = 1 + r ^ 2 - 2 * r * C → C ≤ 3 / 500 →
      fetchWirelessGap_M β - fetchWirelessGap_chord (Real.pi - β) 2 - (1 + x / 2) < dist q (fetchWirelessGap_pt θ
          (Real.pi - β) k) := by
    intro q k r C hr hd hC
    rw [dist_comm]
    exact hbig.trans (fetchWirelessGap_far_of_dir dist_nonneg hr hd hC)
  have near : ∀ {q : Point} {k : ℕ} {r C : ℝ}, 43 / 50 ≤ r →
      dist (circlePoint (θ + k * (Real.pi - β))) q ^ 2 = 1 + r ^ 2 - 2 * r * C → C ≤ 157 / 250 →
      0.77 ≤ dist q (fetchWirelessGap_pt θ (Real.pi - β) k) := by
    intro q k r C hr hd hC
    rw [dist_comm]
    norm_num
    exact fetchWirelessGap_near_of_dir dist_nonneg (by linarith) hd hC
  refine fetchWirelessGap_chain_five H ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_
  · unfold fetchWirelessGap_M; linarith
  · linarith
  · linarith
  · unfold fetchWirelessGap_M; linarith
  · unfold fetchWirelessGap_M; norm_num; linarith
  · unfold fetchWirelessGap_M; norm_num; linarith
  · exact far hr0 (hq0 _) (by rw [a0]; linarith)
  · exact far hr0 (hq0 _) (by rw [a2]; exact se)
  · exact far hr0 (hq0 _) (by rw [a3]; linarith)
  · exact far hr1 (hq1 _) (by rw [b1]; linarith)
  · exact far hr1 (hq1 _) (by rw [b2]; exact se)
  · exact far hr1 (hq1 _) (by rw [b4]; linarith)
  · exact near hr0 (hq0 _) (by rw [a1]; linarith)
  · exact near hr1 (hq1 _) (by rw [b3]; linarith)

/-- **The case `2.52 ≤ α ≤ 2.62`.** -/
theorem fetchWirelessGap_case_low {A : FetchStrategy} (hA : A.Admissible .wireless) {β : ℝ} (h1 : 0.5215 ≤ β)
    (h2 : β ≤ 0.6216) (hR : fetchWirelessGap_Reaches A (Real.pi - β) (fetchWirelessGap_M β)) : False := by
  have h1' := h1
  have h2' := h2
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = β / 2 + 0.0004 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = β + 0.0005 := ⟨_, rfl⟩
  have hρ' := hρ
  have hx' := hx
  norm_num at h1 h2 p1 p2 hρ hx
  have hsin : ρ < Real.sin (β / 2 + 0.006) := by
    have hs := Real.sin_ge_sub_cube (x := β / 2 + 0.006) (by norm_num; linarith)
    have hc : (β / 2 + 0.006) ^ 3 ≤ (0.3168 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num; linarith) (by norm_num; linarith) 3
    norm_num at hs hc ⊢
    linarith
  obtain ⟨w, hw, hα, hC⟩ := exists_clear hA (α := Real.pi - β) (ρ := ρ) (h := β / 2 + 0.006) (by linarith)
    (by linarith) (by linarith) hsin (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) 12
  have hc : Clear A w (1 + x) := by
    intro j v hv hvx
    refine hC j v hv (hvx.trans_le ?_)
    norm_num
    linarith
  obtain ⟨a, r₀, hr0, -, hq0⟩ := fetchWirelessGap_polar (A.γ w 0 (1 + x / 2))
  obtain ⟨b, r₁, hr1, -, hq1⟩ := fetchWirelessGap_polar (A.γ w 1 (1 + x / 2))
  -- a robot that is not near the circle covers less
  have narrow : ∀ {d r C : ℝ}, 0 ≤ d → 0 ≤ r → r ≤ 0.86 → d ^ 2 = 1 + r ^ 2 - 2 * r * C →
      C < Real.cos (β / 2 - 0.0065) → ρ < d := by
    intro d r C hd hr hr' hsq hC'
    by_contra hlt
    have h4 : d ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hd (not_lt.mp hlt) 2
    have h6 := mul_le_mul_of_nonneg_left hC'.le hr
    have k1 := Real.one_sub_sq_div_two_le_cos (x := β / 2 - 0.0065)
    have k2 : β / 2 - 0.0113 ≤ Real.sin (β / 2 - 0.0065) := by
      have hs := Real.sin_ge_sub_cube (x := β / 2 - 0.0065) (by norm_num; linarith)
      have hc : (β / 2 - 0.0065) ^ 3 ≤ (0.3043 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num; linarith) (by norm_num; linarith) 3
      norm_num at hs hc ⊢
      linarith
    have k3 : (β / 2 - 0.0065) ^ 2 ≤ (0.3043 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num; linarith) (by norm_num; linarith) 2
    have k4 := pow_le_pow_left₀ (by norm_num; linarith) k2 2
    have k5 : (0.0936 : ℝ) ^ 2 ≤ (Real.cos (β / 2 - 0.0065) - r) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at k1 k3 hr' ⊢; linarith) 2
    have k6 := Real.sin_sq_add_cos_sq (β / 2 - 13 / 2000)
    rw [hρ] at h4
    norm_num at h4 h6 k4 k5
    nlinarith
  have six : ∀ {ha hb : ℝ}, 0 < ha → 0 < hb → 2 * (ha + hb) + 3 * β < Real.pi → ha < β → hb < β →
      (ha + hb < β ∨ (2 * ha < Real.pi - 5 * β ∧ 2 * hb < Real.pi - 5 * β) ∨
        (β ≤ ha + hb ∧ -Real.cos (ha + hb - β) < Real.cos (b - a))) →
      (∀ φ, Real.cos (φ - a) < Real.cos ha → ρ < dist (circlePoint φ) (A.γ w 0 (1 + x / 2))) →
      (∀ φ, Real.cos (φ - b) < Real.cos hb → ρ < dist (circlePoint φ) (A.γ w 1 (1 + x / 2))) → False := by
    intro ha hb k0 k1 k2 k3 k4 k5 fa fb
    obtain ⟨θ, hθ⟩ := fetchWirelessGap_six_exists (by linarith : 0 < β) k0 k1 k2 k3 k4 (by linarith) a b k5
    exact fetchWirelessGap_six_false hA (by norm_num; linarith) (by norm_num; linarith) hR hw hα (by linarith)
      (by norm_num; linarith) (by linarith) hc
      (fun k hk => Fin.forall_fin_two.mpr ⟨fa _ (hθ k hk).1, fb _ (hθ k hk).2⟩)
  have wide₀ : ∀ φ, Real.cos (φ - a) < Real.cos (β / 2 + 0.006) →
      ρ < dist (circlePoint φ) (A.γ w 0 (1 + x / 2)) := fun φ h =>
    fetchWirelessGap_far_wide dist_nonneg hr0 (by linarith) hsin (hq0 φ) h
  have wide₁ : ∀ φ, Real.cos (φ - b) < Real.cos (β / 2 + 0.006) →
      ρ < dist (circlePoint φ) (A.γ w 1 (1 + x / 2)) := fun φ h =>
    fetchWirelessGap_far_wide dist_nonneg hr1 (by linarith) hsin (hq1 φ) h
  by_cases r0 : r₀ ≤ 0.86
  · exact six (ha := β / 2 - 0.0065) (hb := β / 2 + 0.006) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (Or.inl (by norm_num; linarith))
      (fun φ h => narrow dist_nonneg hr0 r0 (hq0 φ) h) wide₁
  by_cases r1 : r₁ ≤ 0.86
  · exact six (ha := β / 2 + 0.006) (hb := β / 2 - 0.0065) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (Or.inl (by norm_num; linarith))
      wide₀ (fun φ h => narrow dist_nonneg hr1 r1 (hq1 φ) h)
  by_cases hab : Real.cos (b - a) ≤ -Real.cos 0.012
  · exact fetchWirelessGap_opposite hA h1' h2' hR hw hα hx' hρ' hc hsin (not_le.mp r0).le (not_le.mp r1).le hq0 hq1 hab
  · refine six (ha := β / 2 + 0.006) (hb := β / 2 + 0.006) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
      (Or.inr (Or.inr ⟨by norm_num; linarith, ?_⟩)) wide₀ wide₁
    rw [show β / 2 + 0.006 + (β / 2 + 0.006) - β = 0.012 by ring]
    exact not_le.mp hab

/-! ## The lower bound -/

/-- **Theorem 2.1 of [Georgiou2019SearchFetch] fails at every `α ∈ [2.52, π]`**: every algorithm for two wireless
robots that solves all placements at the arc distance `α` needs more than the claimed time. -/
theorem fetchWirelessGap_lower {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ} (h1 : 252 / 100 ≤ α)
    (h2 : α ≤ Real.pi) (hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α)) :
    1 + Real.pi - α + 4 * Real.sin (α / 2) < A.T α := by
  rcases le_total (27 / 10) α with h | h
  · exact wireless_range_lower hA h h2 hS
  by_contra hT
  obtain ⟨p1, p2⟩ := fetchWirelessGap_pi
  norm_num at h1 p1 p2
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.pi - α := ⟨_, rfl⟩
  obtain rfl : α = Real.pi - β := by linarith
  have hR := fetchWirelessGap_reaches hA (not_lt.mp hT) hS
  have hM : 1 + Real.pi - (Real.pi - β) + 2 * Real.sin ((Real.pi - β) / 2) = fetchWirelessGap_M β := by
    rw [fetchWirelessGap_M, (fetchWirelessGap_chords (β := β) (by norm_num; linarith) (by norm_num; linarith)).1]
    ring
  rw [hM] at hR
  rcases le_total β (Real.pi - 2.62) with hb | hb
  · exact fetchWirelessGap_case_high hA (by norm_num; linarith) hb hR
  · norm_num at hb
    exact fetchWirelessGap_case_low hA (by norm_num; linarith) (by norm_num; linarith) hR

/-- **The wireless row is false at every `α ∈ [2.52, π]`.** -/
theorem fetchWirelessGap_not_wirelessRowAt {α : ℝ} (h1 : 252 / 100 ≤ α) (h2 : α ≤ Real.pi) : ¬ WirelessRowAt α := by
  intro h
  obtain ⟨⟨A, hA⟩, -, -, -, -, hsol⟩ := h
  have hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α) := by
    intro w hw hα
    have hd : A.Delivers w (A.T w.α) := (hsol ⟨w, hw⟩ trivial hα).1
    rwa [hα] at hd
  have hw := hex_wf 0 (by linarith : 0 ≤ α) h2 0
  have hcost : A.T α ≤ 1 + Real.pi - α + 4 * Real.sin (α / 2) := (hsol ⟨_, hw⟩ trivial rfl).2
  linarith [fetchWirelessGap_lower hA h1 h2 hS]

/-- **The wireless row up to `A` is false for every `A ≥ 2.52`.** -/
theorem fetchWirelessGap_not_wirelessRowUpTo {A : ℝ} (hA : 252 / 100 ≤ A) : ¬ WirelessRowUpTo A := fun h =>
  fetchWirelessGap_not_wirelessRowAt le_rfl (by linarith [Real.pi_gt_three]) (h (252 / 100) (by norm_num) hA)

end MobilityMatters.Survey.EvacuationRows.FetchWirelessGap
