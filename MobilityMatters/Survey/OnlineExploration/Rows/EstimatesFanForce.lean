module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanHubs
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with any number of heavy changes that do not force `min(ϑ, 2)`

Hub task #7691 (continues `EstimatesFanChange`, #7684, and `EstimatesFanHubs`, #7681), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for a family of ladders with more and more heavy changes of the short side that forces `min(ϑ, 2)`, or for a natural class that cannot.  **Two classes that cannot are proved; no forcing family is given, and the class of all ladders with heavy changes is not settled.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1`.  `5/3 ≤ ϑ ≤ 2`.  A *change* is a column where the short side link moves to the other side.  In both classes the number of changes is arbitrary, the rungs at the changes may be heavy, and no two links have to be of similar size.

1. **A change at every gap** (`fanForce_ratio`): the ratio is at most `min(ϑ, 2) - 1/20`.  Hypotheses, all on the lower ends: each rung is at most as long as the long links next to it; the short links are together at most `1/160` of each tour; `s` and `t` are two of the three nodes in column `0` and at the end of the short link of gap `0`.  (The model asks for `s ≠ t`; with short links of length `0` the last two nodes are one, which is the case `s = t` at the left end.)
2. **A light rung between two changes** (`fanForce_middle_ratio`): the ratio is at most `min(ϑ, 2) - 1/2`.  The changes are in the columns `1, 3, …, 2 n - 1`; the rungs in the columns `0, 2, …, 2 n` and the short links are together at most `1/216` of each tour; `s` and `t` lie in the first hub.  Without the light links this is a chain of hubs, two neighbours joined by three links `X, R, Y`.
3. **Chains of hubs in any graph** (`fanForce_hubs_plan`), from which 2 follows: the links lead at most to the next hub, and each hub has light walks through all its nodes.

`fanForce_example` and `fanForce_middle_example` give the instances.

## Proof of 1

Contract the short links.  The ladder becomes the square of a path `h₀, h₁, …`: the rung `j` joins `h_j` and `h_{j+1}`, the long link `j` joins `h_j` and `h_{j+2}`.

*Offline* (`fanForce_offline`).  A walk crosses each cut `{h₀, …, h_j}` twice and reaches each `h_j`.  So for each `j` it pays the long link `l_j`, or `r'_j + r'_{j+1}`, where `r'_j` is the rung `j` or a long link next to it, if that is cheaper (such a link is then used twice).

*Online* (`fanForce_plans`).  For each `j` the robot takes the long link `l_j`, or the rungs `r_j + r_{j+1}`; each combination of choices is a walk.  When the choice `j` is due, the robot stands where it sees `l_j`, or where it sees both rungs.  It compares the known side with the lower end of the other side times `ϑ - 1/10`.

*Accounting* (`fanForce_account`).  Each choice costs at most `ϑ - 1/10` times what the offline walk pays for `j`, except where a rung counts only as a cheaper long link next to it.  If the robot takes this long link, it gains there, and this gain pays for the rung; if not, the rule bounds the rung by the long link.

## Proof of 3

The robot walks through the hub, sees all links to the next hub, takes the cheapest one and comes back over it.  An offline walk pays each cut twice (`fanForce_hubs_low`).

## Computation, not part of the proof

Before the proof, game values were computed for contracted ladders with 1 to 4 changes at `ϑ = 5/3, 9/5, 2`, weights at the two ends of the intervals only, `s = t` at the left end, over a small grid of sizes (table in the notes of #7691).  The best values found are between `1.03` and `1.12`, far below `min(ϑ, 2)`.  For runs of two gaps with a heavy rung in the middle, the table gives `1.034, 1.043, 1.049` at `5/3` and `1.060, 1.063, 1.068` at `9/5` for 1, 2, 3 changes: a small rise.  For that class the grid covers 1 to 3 changes at all three values of `ϑ`; 4 changes were run for one size at `ϑ = 2` only (`1.066`).  That class is **not** covered by the theorems here.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Hub data" means: a link leads at most to the next hub, lower ends `> 0`.

| source | Lean | status |
|---|---|---|
| (none) one choice more, its price | `fanForce_cons`, `fanForce_sum_cons` | PROVED (hypotheses: the rule from `i + 1` on, the comparison at `i`; `i < K`) |
| (none) the cap of a rung | `fanForce_cap_rung`, `fanForce_cap_left`, `fanForce_cap_right`, `fanForce_cap_cases` | PROVED (hypothesis for the second: `j < K`) |
| (none) the accounting | `fanForce_account` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, weights between the lower ends and `θ` times these, lower ends of the rungs `≥ 0` and at most those of the long links next to them, `FanForceRule`, `0 ≤ ε ≤ 1`) |
| (none) the offline side, in numbers | `fanForce_offline` | PROVED (hypotheses: weights `≥ 0`; the first cut is used `1 + e` times, `e ≤ 1`, the others twice; each short link is reached) |
| (none) at most three links in a cut | `fanForce_three`, `fanForce_left_cut` | PROVED (hypotheses: the members are among the three; the link is in the cut) |
| (none) cuts that a walk uses twice | `fanForce_twice`, `fanForce_cut`, `fanForce_first`, `fanForce_reach` | PROVED (hypotheses: `RungsLadder`, a tour; both ends on one side of the cut, for the second and third given by `FanForceStart` and by the case `n = 1`; `j < K`) |
| (none) online ways: weaker, fixed, continued, chosen | `FanForceWay.mono`, `FanForceWay.start`, `fanForce_fixed`, `FanForceWay.wrap`, `fanForce_choose` | PROVED (hypotheses: the ways fit together; for the last the test depends only on weights seen on the common beginning) |
| (none) short ways, links and weights of the ladder | `fanForce_steps`, `fanForce_single`, `fanForce_low_succ`, `fanForce_rung`, `fanForce_short`, `fanForce_long`, `fanForce_rung_weight`, `fanForce_rung_back`, `fanForce_short_weight`, `fanForce_short_back`, `fanForce_long_weight`, `fanForce_long_back`, `fanForce_ok` | PROVED (hypotheses: the links exist; `RungsLadder` and the column in range; for the last weights in the intervals) |
| (none) the three plans | `fanForce_plans` | PROVED (hypotheses: ladder data, `5/3 ≤ θ`) |
| (none) the plan, a change at every gap | `fanForce_plan` | PROVED (hypotheses: as for the next row, for a block `B` of any graph) |
| (none) **the ratio, a change at every gap** | `fanForce_ratio` | PROVED (hypotheses: `RungsLadder` with `K ≥ 1`, each rung at most as long as the long links next to it, `s` and `t` with `FanForceStart`, short links together at most `1/160` of each tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) its instances | `fanForce_example` | PROVED (hypotheses: `n ≥ 1`, sizes `> 0`, `l j ≥ r j, r (j + 1)`, short links together at most `r 0 / 160`, two different nodes with `FanForceStart`, `5/3 ≤ θ ≤ 2`) |
| (none) a way cut in two, round trips | `fanForce_split`, `FanForceRound.add`, `FanForceRound.between` | PROVED (hypotheses: the node is visited; a link from a visited node; for the last lower ends `> 0`) |
| (none) a walk pays for the cuts between hubs | `fanForce_far`, `fanForce_hubs_low` | PROVED (hypotheses: a link leads at most to the next hub, weights `≥ 0`, the links behind hub `i` are at least `μ i ≥ 0`; for the second both ends in the first hub and a node in hub `n`) |
| (none) the plan on a chain of hubs | `fanForce_hubs_plans`, `fanForce_hubs_plan` | PROVED (hypotheses: lower ends `> 0`, a link between any two neighbouring hubs, hubs `0, …, n`, a walk of price at most `κ` between any two nodes of a hub through all of it; for the first `θ ≥ 0` and both ends in the same hub; for the second hub data, `5/3 ≤ θ ≤ 2`, both ends in the first hub, `36 Σ κ` at most each tour) |
| (none) the hubs of a ladder | `fanForce_hub_even`, `fanForce_hub_odd`, `fanForce_hub_link`, `fanForce_hub_exists`, `fanForce_hub_round`, `fanForce_light_sum` | PROVED (hypotheses: `RungsLadder` with the columns `0, …, 2 n`; for the third a function that numbers the hubs; for the fifth `j ≤ n`) |
| (none) **the ratio, a light rung between two changes** | `fanForce_middle_ratio` | PROVED (hypotheses: `RungsLadder` with the columns `0, …, 2 n`, `s` and `t` in the first hub, the light links together at most `1/216` of each tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) its instances | `fanForce_middle_example` | PROVED (hypotheses: sizes `> 0`, the rungs at the changes and the long links at least `μ > 0`, the light links together at most `n μ / 108`, two different nodes of the first hub, `5/3 ≤ θ ≤ 2`) |
| [Gehnen2025Graph] Theorem 3, p. 7, and Remark 4, p. 9 | `obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (row E2, open for `5/3 < ϑ < 941/251`; nothing here proves or refutes it) |

**Not covered**, for `5/3 ≤ ϑ ≤ 2` and two or more heavy changes:

* a heavy rung in a column between two changes (runs of two or more gaps whose inner rungs are not light), also if all links at the changes are of similar size, except the case of `EstimatesFanStates` (`fanStates_ratio`): there the rung at each change is at most the long link of gap `i - 1` and that of gap `i`, `f` chooses a shorter side link in each gap by any factor, `s` and `t` lie on side `f 0` in columns up to the first change, and the ratio is at most `min(ϑ, 2) - 10⁻³⁹³`;
* for `fanForce_middle_ratio`, a heavy rung in an end column `0` or `2 n` (the rungs in the columns `0, 2, …, 2 n` must all be light together with the short links), and runs of three or more gaps whose inner rungs are all light: `fanForce_hubs_plan` is the general graph form and may apply if the hubs and their light walks are supplied, but it is not stated or proved for ladders here;
* ladders that mix the two classes, some runs of one gap and some longer ones;
* in the first class, a rung that is longer than a long link next to it, by any factor;
* `s` or `t` anywhere else: in the middle, or at different ends of the ladder (a class read from right to left is covered through `RungsLadder.turn`, but this is not stated);
* short links that are not light against every tour, unless an earlier file applies (`fanSides_ratio_short`, `fanHubs_ratio_mixed`).

Nothing is said for `ϑ > 2` or `ϑ < 5/3`.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanForce
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs

/-! ## The accounting -/

section Count

/-- The weight of rung `j` that counts against an offline walk: the rung, or a long link next to it if that is cheaper. -/
noncomputable def fanForceCap (K : ℕ) (r l : ℕ → ℝ) (j : ℕ) : ℝ := min (r j) (min (if j < K then l j else r j) (if j = 0 then r j else l (j - 1)))

/-- The price of a choice: `true` takes the long link `j`, `false` takes half of a double way over the rungs `j` and `j + 1`. -/
def fanForceSum (K : ℕ) (r l : ℕ → ℝ) (y : ℕ → Bool) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i K, if y j = true then l j else r j + r (j + 1)

/-- **What the rule of the robot guarantees** for its choices `y` at the links `i, …, K - 1`; `ρ` and `b` are the lower ends of `r` and `l`. -/
structure FanForceRule (θ : ℝ) (K : ℕ) (ρ b r l : ℕ → ℝ) (i : ℕ) (y : ℕ → Bool) : Prop where
  no : ∀ j, i ≤ j → j < K → y j = false → r j + r (j + 1) ≤ (θ - 1 / 10) * l j
  yes : ∀ j, i ≤ j → j < K → y j = true → l j ≤ (θ - 1 / 10) * (ρ j + ρ (j + 1)) ∨
    ((θ - 1 / 10) * b j < r j + r (j + 1) ∧ (i < j → y (j - 1) = true) ∧ (j + 1 < K → y (j + 1) = false → (θ - 1 / 10) * r (j + 1) ≤ θ * l (j + 1)))

/-- The first choice was made with the long link `i` known. -/
def FanForceFirst (θ : ℝ) (K : ℕ) (ρ r l : ℕ → ℝ) (i : ℕ) (y : ℕ → Bool) : Prop :=
  i < K → (y i = true → l i ≤ (θ - 1 / 10) * (ρ i + ρ (i + 1))) ∧ (y i = false → (θ - 1 / 10) * r i ≤ θ * l i)

variable {θ : ℝ} {K : ℕ} {ρ b r l : ℕ → ℝ} {y : ℕ → Bool}

/-- One choice more, on the left. -/
theorem fanForce_cons {i : ℕ} {v : Bool} (h : FanForceRule θ K ρ b r l (i + 1) y) (hv : v = true ∨ FanForceFirst θ K ρ r l (i + 1) y) (h0 : v = false → r i + r (i + 1) ≤ (θ - 1 / 10) * l i)
    (h1 : v = true → l i ≤ (θ - 1 / 10) * (ρ i + ρ (i + 1)) ∨ ((θ - 1 / 10) * b i < r i + r (i + 1) ∧ FanForceFirst θ K ρ r l (i + 1) y)) : FanForceRule θ K ρ b r l i (Function.update y i v) := by
  refine ⟨fun j hj hK hy => ?_, fun j hj hK hy => ?_⟩
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [Function.update_self] at hy; exact h0 hy
    · rw [Function.update_of_ne (by omega)] at hy; exact h.no j hj hK hy
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [Function.update_self] at hy
      refine (h1 hy).imp_right fun h2 => ⟨h2.1, fun h => absurd h (lt_irrefl _), fun h3 h4 => ?_⟩
      rw [Function.update_of_ne (by omega)] at h4
      exact (h2.2 h3).2 h4
    · rw [Function.update_of_ne (by omega)] at hy
      rcases h.yes j hj hK hy with h2 | ⟨h2, h3, h4⟩
      · exact Or.inl h2
      · by_cases e : j = i + 1
        · subst e
          rcases hv with rfl | hv
          · exact Or.inr ⟨h2, fun _ => by simp, fun h5 h6 => h4 h5 (by rwa [Function.update_of_ne (by omega)] at h6)⟩
          · exact Or.inl ((hv hK).1 hy)
        · exact Or.inr ⟨h2, fun _ => by rw [Function.update_of_ne (by omega)]; exact h3 (by omega), fun h5 h6 => h4 h5 (by rwa [Function.update_of_ne (by omega)] at h6)⟩

/-- The price of one choice more. -/
theorem fanForce_sum_cons {i : ℕ} (hi : i < K) (v : Bool) : fanForceSum K r l (Function.update y i v) i = (if v = true then l i else r i + r (i + 1)) + fanForceSum K r l y (i + 1) := by
  unfold fanForceSum
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hj).1; omega)]

/-- The cap is at most the rung. -/
theorem fanForce_cap_rung (j : ℕ) : fanForceCap K r l j ≤ r j := min_le_left _ _

/-- It is at most the long link that leaves column `j`. -/
theorem fanForce_cap_left {j : ℕ} (hj : j < K) : fanForceCap K r l j ≤ l j := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [ite_eq_left hj]

/-- It is at most the long link that ends in column `j + 1`. -/
theorem fanForce_cap_right (j : ℕ) : fanForceCap K r l (j + 1) ≤ l j := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  rw [ite_eq_right (Nat.succ_ne_zero j)]; simp

/-- The three cases of the cap. -/
theorem fanForce_cap_cases (K : ℕ) (r l : ℕ → ℝ) (j : ℕ) : fanForceCap K r l j = r j ∨ (j < K ∧ fanForceCap K r l j = l j) ∨ ∃ n, j = n + 1 ∧ fanForceCap K r l j = l n := by
  unfold fanForceCap
  rcases min_choice (r j) (min (if j < K then l j else r j) (if j = 0 then r j else l (j - 1))) with h | h
  · exact Or.inl h
  · rw [h]
    rcases min_choice (if j < K then l j else r j) (if j = 0 then r j else l (j - 1)) with h | h
    · rw [h]
      split_ifs with h1
      · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      · exact Or.inl rfl
    · rw [h]
      cases j with
      | zero => left; simp
      | succ n => right; right; exact ⟨n, rfl, by simp⟩

/-- **The accounting.**  The choices `y` of the robot cost at most `θ - 1/10` times those of an offline walk `z`, where the offline walk pays the capped rungs.  A rung that is capped by a long link which the robot takes is paid by the gain at this link. -/
theorem fanForce_account (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hρ : ∀ j ≤ K, 0 ≤ ρ j ∧ ρ j ≤ r j ∧ r j ≤ θ * ρ j) (hb : ∀ j < K, b j ≤ l j ∧ l j ≤ θ * b j) (hρb : ∀ j < K, ρ j ≤ b j ∧ ρ (j + 1) ≤ b j)
    (hy : FanForceRule θ K ρ b r l 0 y) (z : ℕ → Bool) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) :
    fanForceSum K r l y 0 + r K + ε * r 0 ≤ (θ - 1 / 10) * (∑ j ∈ Finset.range K, (if z j = true then l j else fanForceCap K r l j + fanForceCap K r l (j + 1)) + fanForceCap K r l K + ε * fanForceCap K r l 0) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = θ - 1 / 10 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (θ - 11 / 10) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fanForceCap K r l := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by linarith
  have c0 : 1 / 10 ≤ c := by linarith
  have kk : θ ≤ k * k := by subst hk; nlinarith
  have kc : θ * θ ≤ k * (k + c) := by subst hk hc; nlinarith
  have kkk : θ * θ ≤ k * (k * k) := by
    have : 13 / 10 * θ ≤ k * k := by subst hk; nlinarith
    have a1 : θ ≤ 13 / 10 * k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ k)]
  have m0 : ∀ j, m j ≤ r j := fun j => hm ▸ fanForce_cap_rung j
  have ml : ∀ j < K, m j ≤ l j := fun j hj => hm ▸ fanForce_cap_left hj
  have mr : ∀ j, m (j + 1) ≤ l j := fun j => hm ▸ fanForce_cap_right j
  have mc : ∀ j, m j = r j ∨ (j < K ∧ m j = l j) ∨ ∃ n, j = n + 1 ∧ m j = l n := fun j => hm ▸ fanForce_cap_cases K r l j
  have mρ : ∀ j ≤ K, ρ j ≤ m j := fun j hj => by
    rcases mc j with h | ⟨h3, h⟩ | ⟨n, rfl, h⟩
    · rw [h]; exact (hρ j hj).2.1
    · rw [h]; exact (hρb j h3).1.trans (hb j h3).1
    · rw [h]; exact (hρb n (by omega)).2.trans (hb n (by omega)).1
  have mp : ∀ j ≤ K, 0 ≤ m j := fun j hj => (hρ j hj).1.trans (mρ j hj)
  have l0 : ∀ j < K, 0 ≤ l j := fun j hj => (mp j hj.le).trans (ml j hj)
  have big : ∀ j < K, r j ≤ θ * l j ∧ r (j + 1) ≤ θ * l j := fun j hj =>
    ⟨(hρ j hj.le).2.2.trans (mul_le_mul_of_nonneg_left ((hρb j hj).1.trans (hb j hj).1) (by linarith)), (hρ (j + 1) hj).2.2.trans (mul_le_mul_of_nonneg_left ((hρb j hj).2.trans (hb j hj).1) (by linarith))⟩
  -- the charges at the two ends of a long link
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun j => if j < K ∧ y j = true ∧ m j = l j then c * l j else 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun j => if 0 < j ∧ j ≤ K ∧ y (j - 1) = true ∧ m j = l (j - 1) then c * l (j - 1) else 0 := ⟨_, rfl⟩
  have M0 : ∀ j, 0 ≤ M j := fun j => by
    rw [hM]; dsimp only; split_ifs with h
    · exact mul_nonneg (by linarith) (l0 j h.1)
    · exact le_rfl
  have P0 : ∀ j, 0 ≤ P j := fun j => by
    rw [hP]; dsimp only; split_ifs with h
    · exact mul_nonneg (by linarith) (l0 _ (by omega))
    · exact le_rfl
  have Mv : ∀ j < K, y j = true → m j = l j → M j = c * l j := fun j a1 a2 a3 => by rw [hM]; exact ite_eq_left ⟨a1, a2, a3⟩
  have Pv : ∀ j < K, y j = true → m (j + 1) = l j → P (j + 1) = c * l j := fun j a1 a2 a3 => by rw [hP]; exact ite_eq_left ⟨by omega, a1, a2, a3⟩
  have chL : ∀ j ≤ K, (j < K → y j = false) → r j ≤ k * m j + P j := fun j hj h => by
    have rj := (hρ j hj).1.trans (hρ j hj).2.1
    rcases mc j with h3 | ⟨h4, h3⟩ | ⟨n, rfl, h3⟩
    · rw [h3]; nlinarith [P0 j]
    · have a1 := hy.no j (Nat.zero_le _) h4 (h h4)
      have a2 := (hρ (j + 1) h4).1.trans (hρ (j + 1) h4).2.1
      rw [← hk] at a1; rw [h3]; linarith [P0 j]
    · have hn : n < K := by omega
      cases h5 : y n
      · have a1 := hy.no n (Nat.zero_le _) hn h5
        have a2 := (hρ n hn.le).1.trans (hρ n hn.le).2.1
        rw [← hk] at a1; rw [h3]; linarith [P0 (n + 1)]
      · rw [Pv n hn h5 h3, h3]
        have := (big n hn).2
        nlinarith [l0 n hn]
  have chR : ∀ j ≤ K, (∀ n, j = n + 1 → y n = false) → r j ≤ k * m j + M j := fun j hj h => by
    have rj := (hρ j hj).1.trans (hρ j hj).2.1
    rcases mc j with h3 | ⟨h4, h3⟩ | ⟨n, rfl, h3⟩
    · rw [h3]; nlinarith [M0 j]
    · cases h5 : y j
      · have a1 := hy.no j (Nat.zero_le _) h4 h5
        have a2 := (hρ (j + 1) h4).1.trans (hρ (j + 1) h4).2.1
        rw [← hk] at a1; rw [h3]; linarith [M0 j]
      · rw [Mv j h4 h5 h3, h3]
        have := (big j h4).1
        nlinarith [l0 j h4]
    · have hn : n < K := by omega
      have a1 := hy.no n (Nat.zero_le _) hn (h n rfl)
      have a2 := (hρ n hn.le).1.trans (hρ n hn.le).2.1
      rw [← hk] at a1; rw [h3]; linarith [M0 (n + 1)]
  have step : ∀ j < K, (if y j = true then l j else r j + r (j + 1)) + M j + P (j + 1) ≤ k * (if z j = true then l j else m j + m (j + 1)) + P j + M (j + 1) := fun j hj => by
    have lj := l0 j hj
    have mj := mp j hj.le
    have mj' := mp (j + 1) hj
    have Mc : M j ≤ c * m j := by
      rw [hM]; dsimp only; split_ifs with h
      · rw [h.2.2]
      · exact mul_nonneg (by linarith) mj
    have Pc : P (j + 1) ≤ c * m (j + 1) := by
      rw [hP]; dsimp only; split_ifs with h
      · rw [h.2.2.2]
      · exact mul_nonneg (by linarith) mj'
    cases hyj : y j
    · have M1 : M j = 0 := by rw [hM]; exact ite_eq_right fun h => by simp [hyj] at h
      have P1 : P (j + 1) = 0 := by rw [hP]; exact ite_eq_right fun h => by simp [hyj] at h
      rw [ite_eq_right (by simp), M1, P1]
      cases z j
      · rw [ite_eq_right (by simp)]
        have a1 := chL j hj.le fun _ => hyj
        have a2 := chR (j + 1) hj fun n hn => by rwa [← Nat.succ.inj hn]
        linarith
      · rw [ite_eq_left rfl]
        have a1 := hy.no j (Nat.zero_le _) hj hyj
        rw [← hk] at a1
        linarith [P0 j, M0 (j + 1)]
    · rw [ite_eq_left rfl]
      cases z j
      · rw [ite_eq_right (by simp)]
        by_cases h3 : m j = l j ∨ m (j + 1) = l j
        · have a1 : l j ≤ m j + m (j + 1) := by rcases h3 with h3 | h3 <;> linarith
          have a2 : (1 + c) * (m j + m (j + 1)) ≤ k * (m j + m (j + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith [P0 j, M0 (j + 1)]
        · push Not at h3
          have M1 : M j = 0 := by rw [hM]; exact ite_eq_right fun h => h3.1 h.2.2
          have P1 : P (j + 1) = 0 := by rw [hP]; exact ite_eq_right fun h => h3.2 h.2.2.2
          rw [M1, P1]
          rcases hy.yes j (Nat.zero_le _) hj hyj with h4 | ⟨h4, h5, h6⟩
          · rw [← hk] at h4
            have a1 := mul_le_mul_of_nonneg_left (add_le_add (mρ j hj.le) (mρ (j + 1) hj)) (by linarith : (0 : ℝ) ≤ k)
            linarith [P0 j, M0 (j + 1)]
          · rw [← hk] at h4 h6
            have a1 : θ * r j ≤ k * (k * m j + P j) := by
              have rj := (hρ j hj.le).1.trans (hρ j hj.le).2.1
              rcases mc j with h7 | ⟨-, h7⟩ | ⟨n, rfl, h7⟩
              · rw [h7]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (P0 j), mul_le_mul_of_nonneg_right kk rj]
              · exact absurd h7 h3.1
              · have hn : n < K := by omega
                rw [Pv n hn (h5 (by omega)) h7, h7]
                nlinarith [mul_le_mul_of_nonneg_left (big n hn).2 (by linarith : (0 : ℝ) ≤ θ), mul_le_mul_of_nonneg_right kc (l0 n hn)]
            have a2 : θ * r (j + 1) ≤ k * (k * m (j + 1) + M (j + 1)) := by
              have rj := (hρ (j + 1) hj).1.trans (hρ (j + 1) hj).2.1
              rcases mc (j + 1) with h7 | ⟨h8, h7⟩ | ⟨n, hn, h7⟩
              · rw [h7]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (M0 (j + 1)), mul_le_mul_of_nonneg_right kk rj]
              · have l1 := l0 (j + 1) h8
                cases h9 : y (j + 1)
                · have b1 := mul_le_mul_of_nonneg_left (h6 h8 h9) (by linarith : (0 : ℝ) ≤ θ)
                  have b2 := mul_le_mul_of_nonneg_right kkk l1
                  have b3 : k * (θ * r (j + 1)) ≤ k * (k * (k * l (j + 1))) := by nlinarith
                  have b4 := le_of_mul_le_mul_left b3 (by linarith)
                  rw [h7]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (M0 (j + 1))]
                · rw [Mv _ h8 h9 h7, h7]
                  nlinarith [mul_le_mul_of_nonneg_left (big _ h8).1 (by linarith : (0 : ℝ) ≤ θ), mul_le_mul_of_nonneg_right kc l1]
              · rw [← Nat.succ.inj hn] at h7
                exact absurd h7 h3.2
            have a3 : k * l j ≤ k * (k * (m j + m (j + 1)) + P j + M (j + 1)) := by
              have b1 := mul_le_mul_of_nonneg_left (hb j hj).2 (by linarith : (0 : ℝ) ≤ k)
              have b2 := mul_le_mul_of_nonneg_left h4.le (by linarith : (0 : ℝ) ≤ θ)
              nlinarith
            have := le_of_mul_le_mul_left a3 (by linarith)
            linarith
      · rw [ite_eq_left rfl]
        have a1 := mul_le_mul_of_nonneg_left (ml j hj) (by linarith : (0 : ℝ) ≤ c)
        have a2 := mul_le_mul_of_nonneg_left (mr j) (by linarith : (0 : ℝ) ≤ c)
        have a3 : l j + c * l j + c * l j = k * l j := by rw [hk, hc]; ring
        linarith [P0 j, M0 (j + 1)]
  have sum := Finset.sum_le_sum fun j hj => step j (Finset.mem_range.1 hj)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have t1 := Finset.sum_range_sub P K
  have t2 := Finset.sum_range_sub M K
  rw [Finset.sum_sub_distrib] at t1 t2
  have P00 : P 0 = 0 := by rw [hP]; exact ite_eq_right fun h => absurd h.1 (lt_irrefl _)
  have MK : M K = 0 := by rw [hM]; exact ite_eq_right fun h => absurd h.1 (lt_irrefl _)
  have E1 := chL K le_rfl fun h => absurd h (lt_irrefl _)
  have E2 := chR 0 (Nat.zero_le _) fun n hn => by omega
  have E3 := mul_le_mul_of_nonneg_left E2 e0
  have E4 := mul_le_mul_of_nonneg_right e1 (M0 0)
  have E5 : fanForceSum K r l y 0 = ∑ j ∈ Finset.range K, if y j = true then l j else r j + r (j + 1) := by rw [fanForceSum, Finset.range_eq_Ico]
  rw [← hk, ← hm, E5]
  linarith

/-- **The offline side.**  `x j` and `Z j` say how often a walk uses the rung `j` and the long link `j`.  If it crosses each cut twice and reaches each short link, it pays for each `j` the long link or two halves of capped rungs. -/
theorem fanForce_offline {x Z : ℕ → ℕ} {e : ℕ} (r0 : ∀ j ≤ K, 0 ≤ r j) (l0 : ∀ j < K, 0 ≤ l j) (hK : Z K = 0) (h0 : 1 + e ≤ x 0 + Z 0) (he : e ≤ 1) (hc : ∀ j < K, 2 ≤ x (j + 1) + Z (j + 1) + Z j)
    (hh : ∀ j < K, ¬ (x j = 0 ∧ x (j + 1) = 0 ∧ (∀ n, j = n + 1 → Z n = 0) ∧ Z (j + 1) = 0)) :
    ∑ j ∈ Finset.range K, (if decide (Z j ≠ 0) = true then l j else fanForceCap K r l j + fanForceCap K r l (j + 1)) + fanForceCap K r l K + e * fanForceCap K r l 0 ≤
      ∑ j ∈ Finset.range (K + 1), (x j : ℝ) * r j + ∑ j ∈ Finset.range K, (Z j : ℝ) * l j := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = fanForceCap K r l := ⟨_, rfl⟩
  have m0 : ∀ j, m j ≤ r j := fun j => hm ▸ fanForce_cap_rung j
  have ml : ∀ j < K, m j ≤ l j := fun j hj => hm ▸ fanForce_cap_left hj
  have mr : ∀ j, m (j + 1) ≤ l j := fun j => hm ▸ fanForce_cap_right j
  have mp : ∀ j ≤ K, 0 ≤ m j := fun j hj => by
    rcases (hm ▸ fanForce_cap_cases K r l j : m j = r j ∨ (j < K ∧ m j = l j) ∨ ∃ n, j = n + 1 ∧ m j = l n) with h | ⟨h3, h⟩ | ⟨n, rfl, h⟩
    · rw [h]; exact r0 j hj
    · rw [h]; exact l0 j h3
    · rw [h]; exact l0 n (by omega)
  -- a link used twice pays for a rung that is not used
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun j => if j < K ∧ x j = 0 ∧ 2 ≤ Z j ∧ (∀ n, j = n + 1 → Z n = 0) then l j else 0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun j => if 0 < j ∧ j ≤ K ∧ x j = 0 ∧ 2 ≤ Z (j - 1) ∧ Z j = 0 then l (j - 1) else 0 := ⟨_, rfl⟩
  have A0 : ∀ j, 0 ≤ A j := fun j => by
    rw [hA]; dsimp only; split_ifs with h
    · exact l0 j h.1
    · exact le_rfl
  have D0 : ∀ j, 0 ≤ D j := fun j => by
    rw [hD]; dsimp only; split_ifs with h
    · exact l0 _ (by omega)
    · exact le_rfl
  have link : ∀ j < K, (if Z j = 0 then 0 else l j) + A j + D (j + 1) ≤ (Z j : ℝ) * l j := fun j hj => by
    have lj := l0 j hj
    by_cases h3 : j < K ∧ x j = 0 ∧ 2 ≤ Z j ∧ (∀ n, j = n + 1 → Z n = 0)
    · have a1 : A j = l j := by rw [hA]; exact ite_eq_left h3
      have a2 : D (j + 1) = 0 := by rw [hD]; exact ite_eq_right fun h => hh j hj ⟨h3.2.1, h.2.2.1, h3.2.2.2, h.2.2.2.2⟩
      have a3 : (2 : ℝ) ≤ Z j := by exact_mod_cast h3.2.2.1
      rw [a1, a2, ite_eq_right (by omega)]; nlinarith
    · have a1 : A j = 0 := by rw [hA]; exact ite_eq_right h3
      by_cases h4 : 0 < j + 1 ∧ j + 1 ≤ K ∧ x (j + 1) = 0 ∧ 2 ≤ Z (j + 1 - 1) ∧ Z (j + 1) = 0
      · have a2 : D (j + 1) = l j := by rw [hD]; exact ite_eq_left h4
        have h5 : 2 ≤ Z j := h4.2.2.2.1
        have a3 : (2 : ℝ) ≤ Z j := by exact_mod_cast h5
        rw [a1, a2, ite_eq_right (by omega)]; nlinarith
      · have a2 : D (j + 1) = 0 := by rw [hD]; exact ite_eq_right h4
        rw [a1, a2]
        split_ifs with h5
        · rw [h5]; simp
        · have a3 : (1 : ℝ) ≤ Z j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h5
          nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun j => if j < K then (if Z j = 0 then 1 else 0) else 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun j => if j = 0 then e else (if Z (j - 1) = 0 then 1 else 0) := ⟨_, rfl⟩
  have rung : ∀ j ≤ K, m j * u j + m j * v j ≤ (x j : ℝ) * r j + A j + D j := fun j hj => by
    have mj := mp j hj
    have rj := r0 j hj
    by_cases h3 : u j + v j ≤ x j
    · have a1 : (u j : ℝ) + v j ≤ x j := by exact_mod_cast h3
      have a2 := mul_le_mul_of_nonneg_left a1 mj
      have a3 := mul_le_mul_of_nonneg_left (m0 j) (Nat.cast_nonneg (α := ℝ) (x j))
      linarith [A0 j, D0 j, mul_add (m j) (u j : ℝ) (v j)]
    · have fin : (u j : ℝ) + v j ≤ 1 → m j ≤ A j + D j → m j * u j + m j * v j ≤ (x j : ℝ) * r j + A j + D j := fun a1 a2 => by
        have := mul_le_mul_of_nonneg_left a1 mj
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (x j)) rj
        linarith [mul_add (m j) (u j : ℝ) (v j)]
      cases j with
      | zero =>
        have v0 : v 0 = e := by rw [hv]; rfl
        rcases Nat.eq_zero_or_pos K with hK0 | hK0
        · subst hK0
          have u0 : u 0 = 1 := by rw [hu]; rfl
          omega
        · have u0 : u 0 = if Z 0 = 0 then 1 else 0 := by rw [hu]; exact ite_eq_left hK0
          split_ifs at u0 with h4
          · omega
          · have a1 : A 0 = l 0 := by rw [hA]; exact ite_eq_left ⟨hK0, by omega, by omega, fun n hn => by omega⟩
            refine fin (by exact_mod_cast (by omega : u 0 + v 0 ≤ 1)) ?_
            rw [a1]; linarith [ml 0 hK0, D0 0]
      | succ j =>
        have c1 := hc j hj
        have v0 : v (j + 1) = if Z j = 0 then 1 else 0 := by rw [hv]; exact ite_eq_right (Nat.succ_ne_zero j)
        have u0 : u (j + 1) = if Z (j + 1) = 0 then 1 else 0 := by
          rw [hu]; dsimp only
          split_ifs with h4 h5 h5
          · rfl
          · rfl
          · rfl
          · exact absurd (by rw [show j + 1 = K by omega]; exact hK) h5
        split_ifs at u0 v0 with h4 h5 h5
        · omega
        · have a1 : D (j + 1) = l j := by rw [hD]; exact ite_eq_left ⟨by omega, hj, by omega, by change 2 ≤ Z j; omega, h4⟩
          refine fin (by exact_mod_cast (by omega : u (j + 1) + v (j + 1) ≤ 1)) ?_
          rw [a1]; linarith [mr j, A0 (j + 1)]
        · have h6 : j + 1 < K := by
            by_contra h; exact h4 (by rw [show j + 1 = K by omega]; exact hK)
          have a1 : A (j + 1) = l (j + 1) := by rw [hA]; exact ite_eq_left ⟨h6, by omega, by omega, fun n hn => by rw [← Nat.succ.inj hn]; exact h5⟩
          refine fin (by exact_mod_cast (by omega : u (j + 1) + v (j + 1) ≤ 1)) ?_
          rw [a1]; linarith [ml (j + 1) h6, D0 (j + 1)]
        · omega
  have s1 := Finset.sum_le_sum fun j hj => link j (Finset.mem_range.1 hj)
  have s2 := Finset.sum_le_sum fun j hj => rung j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  simp only [Finset.sum_add_distrib] at s1 s2
  have uK : u K = 1 := by rw [hu]; exact ite_eq_right (lt_irrefl _)
  have v0 : v 0 = e := by rw [hv]; rfl
  have AK : A K = 0 := by rw [hA]; exact ite_eq_right fun h => absurd h.1 (lt_irrefl _)
  have D00 : D 0 = 0 := by rw [hD]; exact ite_eq_right fun h => absurd h.1 (lt_irrefl _)
  have E1 : ∑ j ∈ Finset.range (K + 1), m j * (u j : ℝ) = ∑ j ∈ Finset.range K, (if Z j = 0 then m j else 0) + m K := by
    rw [Finset.sum_range_succ, uK]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : u j = if Z j = 0 then 1 else 0 := by rw [hu]; exact ite_eq_left (Finset.mem_range.1 hj)
      rw [this]; split_ifs <;> simp
    · simp
  have E2 : ∑ j ∈ Finset.range (K + 1), m j * (v j : ℝ) = ∑ j ∈ Finset.range K, (if Z j = 0 then m (j + 1) else 0) + e * m 0 := by
    rw [Finset.sum_range_succ', v0, mul_comm (m 0)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : v (j + 1) = if Z j = 0 then 1 else 0 := by rw [hv]; exact ite_eq_right (Nat.succ_ne_zero j)
    rw [this]; split_ifs <;> simp
  have E3 : ∑ j ∈ Finset.range (K + 1), A j = ∑ j ∈ Finset.range K, A j := by rw [Finset.sum_range_succ, AK, add_zero]
  have E4 : ∑ j ∈ Finset.range (K + 1), D j = ∑ j ∈ Finset.range K, D (j + 1) := by rw [Finset.sum_range_succ', D00, add_zero]
  have E5 : ∑ j ∈ Finset.range K, (if decide (Z j ≠ 0) = true then l j else m j + m (j + 1)) =
      ∑ j ∈ Finset.range K, (if Z j = 0 then 0 else l j) + ∑ j ∈ Finset.range K, (if Z j = 0 then m j else 0) + ∑ j ∈ Finset.range K, (if Z j = 0 then m (j + 1) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Z j = 0 <;> simp [h]
  rw [← hm, E5]
  linarith

end Count

/-! ## How often a walk uses the links -/

section Cuts

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {a : Bool} {g e : V}

/-- The side of the long link of gap `j`, if the long side changes at every gap and `a` is the first one. -/
def fanForceSide (a : Bool) : ℕ → Bool
  | 0 => a
  | j + 1 => !(fanForceSide a j)

/-- A sum over at most three numbers. -/
theorem fanForce_three {α : Type} [DecidableEq α] (f : α → ℕ) (S : Finset α) (x y z : α) (h : ∀ u ∈ S, u = x ∨ u = y ∨ u = z) : ∑ u ∈ S, f u ≤ (if x ∈ S then f x else 0) + (if y ∈ S then f y else 0) + (if z ∈ S then f z else 0) := by
  have h1 : ∑ u ∈ S, f u ≤ ∑ u ∈ S, ((if u = x then f u else 0) + (if u = y then f u else 0) + (if u = z then f u else 0)) := Finset.sum_le_sum fun u hu => by
    rcases h u hu with h | h | h <;> rw [ite_eq_left h] <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq'] at h1
  exact h1

/-- **A walk whose two ends lie on the same side of a cut crosses it at least twice.** -/
theorem fanForce_twice (H : RungsLadder G B K c) (Q : Bool → ℕ → Prop) {x y u : Bool} {i k m : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hm : m ≤ K) {P : List V} (hP : ModesTour G B (c x i) (c y k) P) (h1 : Q x i ↔ Q y k) (h2 : ¬ (Q x i ↔ Q u m)) :
    2 ≤ ∑ n ∈ oppositeCut K Q, longRungsUse c P n := by
  have h3 : ∑ n ∈ oppositeCut K Q, longRungsUse c P n ≠ 0 := fun h => h2 (longRungs_cut H Q hP (fun n hn => Finset.sum_eq_zero_iff.1 h n hn) hi hm)
  have h4 : (∑ n ∈ oppositeCut K Q, longRungsUse c P n) % 2 = 0 := by
    obtain ⟨hh, hla, hc, -⟩ := hP
    cases P with
    | nil => simp at hh
    | cons v t =>
      obtain rfl : v = c x i := by simpa using hh
      have h := ladders_parity (opposite_cut H Q) (c y k) t _ hla hc
      rw [Finset.sum_image (s := oppositeCut K Q) ((opposite_edge_inj H).mono fun x hx => Finset.mem_coe.2 (opposite_mem_cut.1 (Finset.mem_coe.1 hx)).1), opposite_set H hi, opposite_set H hk] at h
      exact h.2 h1
  omega

/-- How often the walk uses the long link `j`. -/
def fanForceUse (K : ℕ) (c : Bool → ℕ → V) (a : Bool) (P : List V) (j : ℕ) : ℕ := if j < K then longRungsUse c P (some (fanForceSide a j), j) else 0

/-- The nodes before column `j`, and the one of column `j` from which the long link `j` leaves. -/
def FanForceLeft (a : Bool) (j : ℕ) (f : Bool) (k : ℕ) : Prop := k < j ∨ (k = j ∧ f = fanForceSide a j)

/-- The links out of this set: the rung `j` and the long links `j` and `j - 1`. -/
theorem fanForce_left_cut (j : ℕ) {n : Option Bool × ℕ} (hn : n ∈ oppositeCut K (FanForceLeft a j)) : n = (none, j) ∨ (j < K ∧ n = (some (fanForceSide a j), j)) ∨ ∃ m, j = m + 1 ∧ n = (some (fanForceSide a m), m) := by
  obtain ⟨n, i⟩ := n
  obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hn
  rw [opposite_links] at h1
  rcases n with _ | f
  · left
    simp only [oppositeTail, oppositeHead, FanForceLeft] at h2
    have : i = j := by by_contra h; exact h2 (by simp [h])
    rw [this]
  · right
    simp only [oppositeTail, oppositeHead, FanForceLeft] at h2
    have hi : i < K := by simpa using h1.2
    by_cases h3 : i = j
    · subst h3
      left
      refine ⟨hi, ?_⟩
      have : f = fanForceSide a i := by by_contra h; exact h2 (by simp [h])
      rw [this]
    · by_cases h4 : j = i + 1
      · subst h4
        right
        refine ⟨i, rfl, ?_⟩
        have : f ≠ fanForceSide a (i + 1) := fun h => h2 (by simp [h])
        have h5 : f = fanForceSide a i := by
          revert this
          simp only [fanForceSide]
          cases f <;> cases fanForceSide a i <;> simp
        rw [h5]
      · exact absurd (by constructor <;> intro h <;> omega) h2

/-- A node of the first column or at the end of the first short link. -/
def FanForceStart (a : Bool) (f : Bool) (k : ℕ) : Prop := k = 0 ∨ (k = 1 ∧ f = !a)

/-- **The cuts behind the first column.** -/
theorem fanForce_cut (H : RungsLadder G B K c) {x y : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hx : FanForceStart a x i) (hy : FanForceStart a y k) {P : List V} (hP : ModesTour G B (c x i) (c y k) P) {j : ℕ} (hj : j < K) :
    2 ≤ longRungsUse c P (none, j + 1) + fanForceUse K c a P (j + 1) + fanForceUse K c a P j := by
  have key : ∀ {f : Bool} {n : ℕ}, FanForceStart a f n → FanForceLeft a (j + 1) f n := fun {f n} h => by
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact Or.inl (Nat.succ_pos _)
    · cases j with
      | zero => exact Or.inr ⟨rfl, rfl⟩
      | succ j => exact Or.inl (by omega)
  have h1 := fanForce_twice H (FanForceLeft a (j + 1)) (u := !(fanForceSide a (j + 1))) (m := j + 1) hi hk hj hP ⟨fun _ => key hy, fun _ => key hx⟩ fun h => by
    rcases h.1 (key hx) with h | ⟨-, h⟩
    · omega
    · revert h; cases fanForceSide a (j + 1) <;> simp
  have h2 := fanForce_three (longRungsUse c P) (oppositeCut K (FanForceLeft a (j + 1))) (none, j + 1) (some (fanForceSide a (j + 1)), j + 1) (some (fanForceSide a j), j) fun n hn => by
    rcases fanForce_left_cut (j + 1) hn with h | ⟨-, h⟩ | ⟨m, hm, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain rfl := Nat.succ.inj hm; exact Or.inr (Or.inr h)
  have h3 : (if (some (fanForceSide a (j + 1)), j + 1) ∈ oppositeCut K (FanForceLeft a (j + 1)) then longRungsUse c P (some (fanForceSide a (j + 1)), j + 1) else 0) ≤ fanForceUse K c a P (j + 1) := by
    split_ifs with h
    · have := (opposite_links.1 (opposite_mem_cut.1 h).1).2
      rw [fanForceUse, ite_eq_left (by simpa using this)]
    · exact Nat.zero_le _
  have h4 : fanForceUse K c a P j = longRungsUse c P (some (fanForceSide a j), j) := ite_eq_left hj
  rw [h4]
  split_ifs at h2 h3 <;> omega

/-- **The first cut**: the node `c a 0` alone. -/
theorem fanForce_first (H : RungsLadder G B K c) {x y : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) {P : List V} (hP : ModesTour G B (c x i) (c y k) P) {n : ℕ} (hn : n ≤ 1) (h : n = 1 → ((i = 0 ∧ x = a) ↔ (k = 0 ∧ y = a))) :
    1 + n ≤ longRungsUse c P (none, 0) + fanForceUse K c a P 0 := by
  have e : ∀ f m, FanForceLeft a 0 f m ↔ (m = 0 ∧ f = a) := fun f m => by simp [FanForceLeft, fanForceSide]
  have h1 : 1 + n ≤ ∑ m ∈ oppositeCut K (FanForceLeft a 0), longRungsUse c P m := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · refine Nat.one_le_iff_ne_zero.2 fun h => ?_
      have := longRungs_cut H (FanForceLeft a 0) hP (fun m hm => Finset.sum_eq_zero_iff.1 h m hm) (a := a) (b := !a) (Nat.zero_le _) (Nat.zero_le _)
      rw [e, e] at this
      simp at this
    · obtain rfl : n = 1 := by omega
      have h2 := h rfl
      rw [← e, ← e] at h2
      by_cases h3 : FanForceLeft a 0 x i
      · exact fanForce_twice H _ hi hk (Nat.zero_le _) hP h2 (u := !a) (m := 0) fun h => by have := h.1 h3; rw [e] at this; simp at this
      · exact fanForce_twice H _ hi hk (Nat.zero_le _) hP h2 (u := a) (m := 0) fun h => h3 (h.2 ((e _ _).2 ⟨rfl, rfl⟩))
  have h2 := fanForce_three (longRungsUse c P) (oppositeCut K (FanForceLeft a 0)) (none, 0) (some (fanForceSide a 0), 0) (none, 0) fun m hm => by
    rcases fanForce_left_cut 0 hm with h | ⟨-, h⟩ | ⟨m, hm, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
  have h2 : ∑ m ∈ oppositeCut K (FanForceLeft a 0), longRungsUse c P m ≤ longRungsUse c P (none, 0) + (if (some (fanForceSide a 0), 0) ∈ oppositeCut K (FanForceLeft a 0) then longRungsUse c P (some (fanForceSide a 0), 0) else 0) := by
    have hne : ((none : Option Bool), 0) ≠ (some (fanForceSide a 0), 0) := by simp
    have h5 : oppositeCut K (FanForceLeft a 0) ⊆ {(none, 0), (some (fanForceSide a 0), 0)} := fun m hm => by
      rcases fanForce_left_cut 0 hm with h | ⟨-, h⟩ | ⟨m, hm, h⟩
      · simp [h]
      · simp [h]
      · omega
    by_cases h6 : (some (fanForceSide a 0), 0) ∈ oppositeCut K (FanForceLeft a 0)
    · rw [ite_eq_left h6]
      exact (Finset.sum_le_sum_of_subset h5).trans (by rw [Finset.sum_pair hne])
    · rw [ite_eq_right h6, add_zero]
      have h7 : oppositeCut K (FanForceLeft a 0) ⊆ {(none, 0)} := fun m hm => by
        have := h5 hm
        rcases Finset.mem_insert.1 this with h | h
        · simp [h]
        · rw [Finset.mem_singleton.1 h] at hm; exact absurd hm h6
      exact (Finset.sum_le_sum_of_subset h7).trans (by rw [Finset.sum_singleton])
  have h3 : (if (some (fanForceSide a 0), 0) ∈ oppositeCut K (FanForceLeft a 0) then longRungsUse c P (some (fanForceSide a 0), 0) else 0) ≤ fanForceUse K c a P 0 := by
    split_ifs with h
    · have := (opposite_links.1 (opposite_mem_cut.1 h).1).2
      rw [fanForceUse, ite_eq_left (by simpa using this)]
    · exact Nat.zero_le _
  omega

/-- **Each short link is reached**, over a rung or a long link at one of its ends. -/
theorem fanForce_reach (H : RungsLadder G B K c) {P : List V} (hP : ModesTour G B g e P) {j : ℕ} (hj : j < K) :
    ¬ (longRungsUse c P (none, j) = 0 ∧ longRungsUse c P (none, j + 1) = 0 ∧ (∀ n, j = n + 1 → fanForceUse K c a P n = 0) ∧ fanForceUse K c a P (j + 1) = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  have := longRungs_cut H (fun f k => f = (!(fanForceSide a j)) ∧ (k = j ∨ k = j + 1)) hP (fun n hn => by
    obtain ⟨n, i⟩ := n
    obtain ⟨h5, h6⟩ := opposite_mem_cut.1 hn
    rw [opposite_links] at h5
    rcases n with _ | f
    · simp only [oppositeTail, oppositeHead] at h6
      have : i = j ∨ i = j + 1 := by by_contra h; exact h6 (by simp [h])
      rcases this with rfl | rfl
      · exact h1
      · exact h2
    · simp only [oppositeTail, oppositeHead] at h6
      have hi : i < K := by simpa using h5.2
      have hf : f = !(fanForceSide a j) := by by_contra h; exact h6 (by simp [h])
      have h7 : i = j + 1 ∨ j = i + 1 := by
        by_contra h
        refine h6 (and_congr_right fun _ => ?_)
        omega
      rcases h7 with rfl | rfl
      · rw [fanForceUse, ite_eq_left hi] at h4
        rw [hf]; exact h4
      · have := h3 i rfl
        rw [fanForceUse, ite_eq_left hi] at this
        rw [hf, fanForceSide, Bool.not_not]; exact this) (a := !(fanForceSide a j)) (b := fanForceSide a j) (i := j) (k := j) hj.le hj.le
  revert this
  cases fanForceSide a j <;> simp

end Cuts

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}

/-- **An online way** from `x` to `y` that begins with `l`, visits the nodes with `Cov`, and has a price with the property `Φ`. -/
def FanForceWay (G : SimpleGraph V) (B : Finset V) (l : List V) (x y : V) (Cov : V → Prop) (Φ : (Sym2 V → ℝ) → ℝ → Prop) : Prop :=
  ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B x y (W w)) ∧ (∀ w, l <+: W w) ∧ (∀ w v, Cov v → v ∈ W w) ∧ ∀ w, Φ w (walkWeight w (W w))

variable {l : List V} {x y x' y' : V} {Cov Cov' : V → Prop} {Φ Φ' Φ₁ Φ₂ : (Sym2 V → ℝ) → ℝ → Prop}

omit [DecidableEq V] in
/-- Fewer nodes, a weaker price. -/
theorem FanForceWay.mono (h : FanForceWay G B l x y Cov Φ) (hC : ∀ v, Cov' v → Cov v ∨ v = x ∨ v = y) (hΦ : ∀ w t, Φ w t → Φ' w t) : FanForceWay G B l x y Cov' Φ' := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨W, h1, h2, h3, fun w v hv => ?_, fun w => hΦ _ _ (h5 w)⟩
  rcases hC v hv with h | rfl | rfl
  · exact h4 w v h
  · exact List.mem_of_mem_head? (h2 w).head
  · exact List.mem_of_getLast? (h2 w).last

omit [DecidableEq V] in
/-- Only the first node. -/
theorem FanForceWay.start (h : FanForceWay G B l x y Cov Φ) : FanForceWay G B [x] x y Cov Φ := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨W, h1, h2, fun w => ?_, h4, h5⟩
  have := (h2 w).head
  cases h : W w with
  | nil => simp [h] at this
  | cons a t => obtain rfl : a = x := by simpa [h] using this
                exact ⟨t, rfl⟩

omit [DecidableEq V] in
/-- A fixed way. -/
theorem fanForce_fixed (h : LooksWay G B x y l) : FanForceWay G B l x y (fun v => v ∈ l) fun w t => t = walkWeight w l :=
  ⟨fun _ => l, modes_online_const l, fun _ => h, fun _ => List.prefix_rfl, fun _ _ hv => hv, fun _ => rfl⟩

omit [DecidableEq V] in
/-- **A fixed way before the plan and one behind it.** -/
theorem FanForceWay.wrap {A C : List V} (hA : LooksWay G B x x' A) (hC : LooksWay G B y' y C) (h : FanForceWay G B l x' y' Cov Φ) :
    FanForceWay G B A x y (fun v => v ∈ A ∨ Cov v ∨ v ∈ C) fun w t => ∃ s, Φ w s ∧ t = walkWeight w A + s + walkWeight w C := by
  obtain ⟨W, h1, h2, -, h4, h5⟩ := h
  have g1 : ∀ w, LooksWay G B x' y ((W w).dropLast ++ C) := fun w => (h2 w).glue hC
  refine ⟨fun w => A.dropLast ++ ((W w).dropLast ++ C), longRungs_then (modes_online_const A) (longRungs_then h1 (modes_online_const C) (fun w => (h2 w).last) fun _ => hC.head) (fun _ => hA.last) fun w => (g1 w).head,
    fun w => hA.glue (g1 w), fun w => ?_, fun w v hv => ?_, fun w => ⟨_, h5 w, ?_⟩⟩
  · obtain ⟨A', T', e1, -, e3⟩ := looks_glue hA.last (g1 w).head
    change A <+: A.dropLast ++ ((W w).dropLast ++ C)
    rw [e3]; nth_rw 1 [e1]; exact ⟨T', by simp⟩
  · rw [looks_glue_mem hA.last (g1 w).head, looks_glue_mem (h2 w).last hC.head]
    exact hv.imp_right fun h => h.imp_left (h4 w v)
  · rw [looks_glue_weight w hA.last (g1 w).head, looks_glue_weight w (h2 w).last hC.head]; ring

omit [DecidableEq V] in
/-- **A choice between two plans that begin alike**, by weights that are seen on the common part. -/
theorem fanForce_choose (D : (Sym2 V → ℝ) → Prop) (hD : ∀ w w', (∀ E, (∃ v ∈ l, v ∈ E) → w E = w' E) → D w → D w') (h1 : FanForceWay G B l x y Cov Φ₁) (h2 : FanForceWay G B l x y Cov Φ₂) :
    FanForceWay G B l x y Cov fun w t => (D w ∧ Φ₁ w t) ∨ (¬ D w ∧ Φ₂ w t) := by
  classical
  obtain ⟨W, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨W', b1, b2, b3, b4, b5⟩ := h2
  refine ⟨fun w => if D w then W w else W' w, fun w w' => ?_, fun w => ?_, fun w => ?_, fun w v hv => ?_, fun w => ?_⟩
  · by_cases hE : ∀ E, (∃ v ∈ l, v ∈ E) → w E = w' E
    · by_cases h : D w
      · have h' := hD w w' hE h
        simp only [ite_eq_left h, ite_eq_left h']; exact a1 w w'
      · have h' : ¬ D w' := fun h' => h (hD w' w (fun E hv => (hE E hv).symm) h')
        simp only [ite_eq_right h, ite_eq_right h']; exact b1 w w'
    · push Not at hE
      obtain ⟨E, h3, h4⟩ := hE
      have pre : ∀ w, l <+: if D w then W w else W' w := fun w => by split_ifs; exacts [a3 w, b3 w]
      exact Or.inr ⟨l, E, pre w, pre w', h3, h4⟩
  · dsimp only; split_ifs; exacts [a2 w, b2 w]
  · dsimp only; split_ifs; exacts [a3 w, b3 w]
  · dsimp only; split_ifs; exacts [a4 w v hv, b4 w v hv]
  · dsimp only; split_ifs with h; exacts [Or.inl ⟨h, a5 w⟩, Or.inr ⟨h, b5 w⟩]

omit [DecidableEq V] in
/-- Two steps. -/
theorem fanForce_steps {p q r : V} (h1 : BranchLink G B p q) (h2 : BranchLink G B q r) : LooksWay G B p r [p, q, r] :=
  ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨h1, List.isChain_pair.2 h2⟩, fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h1.2.1, h1.2.2, h2.2.2]⟩

omit [DecidableEq V] in
/-- The way that stays at a node. -/
theorem fanForce_single {p : V} (h : p ∈ B) : LooksWay G B p p [p] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact h⟩

variable {K : ℕ} {c : Bool → ℕ → V} {a : Bool} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The node of column `j` from which the long link `j` leaves. -/
def fanForceTop (c : Bool → ℕ → V) (a : Bool) (j : ℕ) : V := c (fanForceSide a j) j

/-- The other node of column `j`: the short link `j` leaves here, and the long link `j - 1` ends here. -/
def fanForceLow (c : Bool → ℕ → V) (a : Bool) (j : ℕ) : V := c (!(fanForceSide a j)) j

/-- The weight of the long link `j`. -/
def fanForceLong (c : Bool → ℕ → V) (a : Bool) (w : Sym2 V → ℝ) (j : ℕ) : ℝ := rungsSide c w (fanForceSide a j) j

/-- The weight of the short link `j`. -/
def fanForceShort (c : Bool → ℕ → V) (a : Bool) (w : Sym2 V → ℝ) (j : ℕ) : ℝ := rungsSide c w (!(fanForceSide a j)) j

omit [DecidableEq V] in
/-- The end of the long link `j`. -/
theorem fanForce_low_succ (j : ℕ) : fanForceLow c a (j + 1) = c (fanForceSide a j) (j + 1) := by rw [fanForceLow, fanForceSide, Bool.not_not]

omit [DecidableEq V] in
/-- The rung is a link. -/
theorem fanForce_rung (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) : BranchLink G B (fanForceTop c a j) (fanForceLow c a j) := H.rung _ hj

omit [DecidableEq V] in
/-- The short link is a link. -/
theorem fanForce_short (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) : BranchLink G B (fanForceLow c a j) (fanForceTop c a (j + 1)) := H.side _ hj

omit [DecidableEq V] in
/-- The long link is a link. -/
theorem fanForce_long (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) : BranchLink G B (fanForceTop c a j) (fanForceLow c a (j + 1)) := by
  rw [fanForce_low_succ]; exact H.side _ hj

omit [DecidableEq V] in
/-- The weight of the rung. -/
theorem fanForce_rung_weight (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceTop c a j, fanForceLow c a j) = rungsRung c w j := rungs_rung (c := c) w (fanForceSide a j) j

omit [DecidableEq V] in
/-- The rung, read backwards. -/
theorem fanForce_rung_back (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceLow c a j, fanForceTop c a j) = rungsRung c w j := by rw [Sym2.eq_swap]; exact rungs_rung (c := c) w (fanForceSide a j) j

omit [DecidableEq V] in
/-- The weight of the short link. -/
theorem fanForce_short_weight (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceLow c a j, fanForceTop c a (j + 1)) = fanForceShort c a w j := rfl

omit [DecidableEq V] in
/-- The short link, read backwards. -/
theorem fanForce_short_back (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceTop c a (j + 1), fanForceLow c a j) = fanForceShort c a w j := by rw [Sym2.eq_swap]; rfl

omit [DecidableEq V] in
/-- The weight of the long link. -/
theorem fanForce_long_weight (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceTop c a j, fanForceLow c a (j + 1)) = fanForceLong c a w j := by rw [fanForce_low_succ]; rfl

omit [DecidableEq V] in
/-- The long link, read backwards. -/
theorem fanForce_long_back (w : Sym2 V → ℝ) (j : ℕ) : w s(fanForceLow c a (j + 1), fanForceTop c a j) = fanForceLong c a w j := by rw [Sym2.eq_swap]; exact fanForce_long_weight w j

/-- The nodes behind column `i`. -/
def FanForceBehind (K : ℕ) (c : Bool → ℕ → V) (a : Bool) (i : ℕ) (v : V) : Prop := ∃ j, i < j ∧ j ≤ K ∧ (v = fanForceTop c a j ∨ v = fanForceLow c a j)

/-- The price of a plan from column `i` on, if it makes the choices `y`; `first`: the first choice was made with the long link known; `u`: how often the rung `i` is paid besides. -/
def FanForcePrice (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (K : ℕ) (c : Bool → ℕ → V) (a : Bool) (i : ℕ) (first : Bool) (u : ℝ) (w : Sym2 V → ℝ) (t : ℝ) : Prop :=
  ChordsOk G B lo θ w → ∃ y, FanForceRule θ K (rungsRung c lo) (fanForceLong c a lo) (rungsRung c w) (fanForceLong c a w) i y ∧ (first = true → FanForceFirst θ K (rungsRung c lo) (rungsRung c w) (fanForceLong c a w) i y) ∧
    t ≤ u * rungsRung c w i + rungsRung c w K + fanForceSum K (rungsRung c w) (fanForceLong c a w) y i + 2 * ∑ j ∈ Finset.Ico i K, fanForceShort c a w j

omit [DecidableEq V] in
/-- The weights of the links, from the intervals. -/
theorem fanForce_ok (H : RungsLadder G B K c) {w : Sym2 V → ℝ} (hw : ChordsOk G B lo θ w) :
    (∀ j ≤ K, rungsRung c lo j ≤ rungsRung c w j ∧ rungsRung c w j ≤ θ * rungsRung c lo j) ∧ (∀ j < K, fanForceLong c a lo j ≤ fanForceLong c a w j ∧ fanForceLong c a w j ≤ θ * fanForceLong c a lo j) ∧
      ∀ j < K, fanForceShort c a lo j ≤ fanForceShort c a w j ∧ fanForceShort c a w j ≤ θ * fanForceShort c a lo j :=
  ⟨fun _ hj => hw _ _ (H.rung false hj), fun _ hj => hw _ _ (H.side _ hj), fun _ hj => hw _ _ (H.side _ hj)⟩

omit [DecidableEq V] in
/-- **The three plans**, by induction from the right.  The robot stands at the top node of column `i` and comes back to it; it stands there and ends at the other node; it stands at the other node and ends at the top node.  In the first two the long link `i` is known at once, in the third the rungs `i` and `i + 1` are. -/
theorem fanForce_plans (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∀ d i, i + d = K →
    FanForceWay G B [fanForceTop c a i] (fanForceTop c a i) (fanForceTop c a i) (fun v => v = fanForceLow c a i ∨ FanForceBehind K c a i v) (FanForcePrice G B lo θ K c a i true 1) ∧
    FanForceWay G B [fanForceTop c a i] (fanForceTop c a i) (fanForceLow c a i) (FanForceBehind K c a i) (FanForcePrice G B lo θ K c a i true 0) ∧
    FanForceWay G B [fanForceLow c a i] (fanForceLow c a i) (fanForceTop c a i) (FanForceBehind K c a i) (FanForcePrice G B lo θ K c a i false 0) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = K := by omega
    have E : ∀ y v w u, FanForceRule θ i (rungsRung c lo) (fanForceLong c a lo) (rungsRung c w) (fanForceLong c a w) i y ∧ (v = true → FanForceFirst θ i (rungsRung c lo) (rungsRung c w) (fanForceLong c a w) i y) ∧
        u * rungsRung c w i + rungsRung c w i ≤ u * rungsRung c w i + rungsRung c w i + fanForceSum i (rungsRung c w) (fanForceLong c a w) y i + 2 * ∑ j ∈ Finset.Ico i i, fanForceShort c a w j := fun y v w u =>
      ⟨⟨fun j h3 h4 => by omega, fun j h3 h4 => by omega⟩, fun _ h => absurd h (lt_irrefl _), by simp [fanForceSum]⟩
    have hR := fanForce_rung (a := a) H (le_refl i)
    have none' : ∀ v, FanForceBehind i c a i v → False := fun v ⟨j, h3, h4, _⟩ => by omega
    refine ⟨(fanForce_fixed (fanForce_steps hR (looks_symm hR))).start.mono (fun v hv => ?_) fun w t ht _ => ⟨fun _ => true, (E _ true w 1).1, (E _ true w 1).2.1, ?_⟩,
      (fanForce_fixed (rungs_pair hR)).start.mono (fun v hv => (none' v hv).elim) fun w t ht _ => ⟨fun _ => true, (E _ true w 0).1, (E _ true w 0).2.1, ?_⟩,
      (fanForce_fixed (rungs_pair (looks_symm hR))).start.mono (fun v hv => (none' v hv).elim) fun w t ht _ => ⟨fun _ => true, (E _ false w 0).1, (E _ false w 0).2.1, ?_⟩⟩
    · rcases hv with rfl | hv
      · left; simp
      · exact (none' v hv).elim
    · refine le_trans (le_of_eq ?_) (E _ true w 1).2.2
      rw [ht]; simp only [walkWeight]; rw [fanForce_rung_weight w, fanForce_rung_back w]; ring
    · refine le_trans (le_of_eq ?_) (E _ true w 0).2.2
      rw [ht, rungs_pair_weight, fanForce_rung_weight w]; ring
    · refine le_trans (le_of_eq ?_) (E _ true w 0).2.2
      rw [ht, rungs_pair_weight, fanForce_rung_back w]; ring
  | succ d ih =>
    intro i hi
    have hK : i < K := by omega
    obtain ⟨C, M, P⟩ := ih (i + 1) (by omega)
    have hR := fanForce_rung (a := a) H hK.le
    have hS := fanForce_short (a := a) H hK
    have hL := fanForce_long (a := a) H hK
    have cov : ∀ v, FanForceBehind K c a i v → v = fanForceTop c a (i + 1) ∨ v = fanForceLow c a (i + 1) ∨ FanForceBehind K c a (i + 1) v := fun v ⟨j, h3, h4, h5⟩ => by
      by_cases h6 : j = i + 1
      · subst h6; exact h5.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨j, by omega, h4, h5⟩)
    -- numbers
    have k1 : θ ≤ (θ - 1 / 10) * (θ - 1 / 10) := by nlinarith
    have kp : 0 < θ - 1 / 10 := by linarith
    have low : ∀ w, ChordsOk G B lo θ w → ¬ fanForceLong c a w i ≤ (θ - 1 / 10) * (rungsRung c lo i + rungsRung c lo (i + 1)) → rungsRung c w i + rungsRung c w (i + 1) ≤ (θ - 1 / 10) * fanForceLong c a w i ∧ (θ - 1 / 10) * rungsRung c w i ≤ θ * fanForceLong c a w i := fun w hw h => by
      obtain ⟨o1, o2, o3⟩ := fanForce_ok (a := a) H hw
      have p0 : 0 < rungsRung c lo i := hlo _ _ (H.rung false hK.le)
      have p1 : 0 < rungsRung c lo (i + 1) := hlo _ _ (H.rung false hK)
      have q0 := (o1 i hK.le).2
      have q1 := (o1 (i + 1) hK).2
      push Not at h
      have b1 := mul_le_mul_of_nonneg_left h.le kp.le
      have b2 := mul_le_mul_of_nonneg_right k1 (add_pos p0 p1).le
      have b3 := mul_le_mul_of_nonneg_left h.le (by linarith : (0 : ℝ) ≤ θ)
      have b4 := mul_le_mul_of_nonneg_left q0 kp.le
      have b5 := mul_nonneg (mul_nonneg kp.le (by linarith : (0 : ℝ) ≤ θ)) p1.le
      constructor <;> nlinarith
    have shorts : ∀ w, ChordsOk G B lo θ w → 0 ≤ fanForceShort c a w i := fun w hw => (hlo _ _ hS).le.trans ((fanForce_ok (a := a) H hw).2.2 i hK).1
    have sumS : ∀ w, ∑ j ∈ Finset.Ico i K, fanForceShort c a w j = fanForceShort c a w i + ∑ j ∈ Finset.Ico (i + 1) K, fanForceShort c a w j := fun w => Finset.sum_eq_sum_Ico_succ_bot hK _
    have seenL : ∀ w w' : Sym2 V → ℝ, (∀ E, (∃ v ∈ [fanForceTop c a i], v ∈ E) → w E = w' E) → fanForceLong c a w i ≤ (θ - 1 / 10) * (rungsRung c lo i + rungsRung c lo (i + 1)) → fanForceLong c a w' i ≤ (θ - 1 / 10) * (rungsRung c lo i + rungsRung c lo (i + 1)) := fun w w' h h' => by
      have := h s(fanForceTop c a i, fanForceLow c a (i + 1)) ⟨_, List.mem_singleton.2 rfl, by simp⟩
      rw [fanForce_long_weight w, fanForce_long_weight w'] at this
      rwa [← this]
    have seenR : ∀ w w' : Sym2 V → ℝ, (∀ E, (∃ v ∈ [fanForceLow c a i, fanForceTop c a (i + 1)], v ∈ E) → w E = w' E) → (θ - 1 / 10) * fanForceLong c a lo i < rungsRung c w i + rungsRung c w (i + 1) → (θ - 1 / 10) * fanForceLong c a lo i < rungsRung c w' i + rungsRung c w' (i + 1) := fun w w' h h' => by
      have e1 := h s(fanForceTop c a i, fanForceLow c a i) ⟨fanForceLow c a i, by simp, by simp⟩
      have e2 := h s(fanForceTop c a (i + 1), fanForceLow c a (i + 1)) ⟨fanForceTop c a (i + 1), by simp, by simp⟩
      rw [fanForce_rung_weight w, fanForce_rung_weight w'] at e1 e2
      rwa [← e1, ← e2]
    -- the ways, one column at a time
    have CA := (C.wrap (fanForce_steps hR hS) (fanForce_steps (looks_symm hS) (looks_symm hR))).start
    have CB := (M.wrap (fanForce_steps hR hS) (rungs_pair (looks_symm hL))).start
    have MA := (C.wrap (fanForce_steps hR hS) (rungs_pair (looks_symm hS))).start
    have MB := (P.wrap (rungs_pair hL) (rungs_pair (looks_symm hS))).start
    have PA := C.wrap (rungs_pair hS) (fanForce_steps (looks_symm hS) (looks_symm hR))
    have PB := M.wrap (rungs_pair hS) (rungs_pair (looks_symm hL))
    refine ⟨(fanForce_choose (Cov := fun v => v = fanForceLow c a i ∨ FanForceBehind K c a i v) _ seenL (CB.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht) (CA.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht)).mono (fun v hv => Or.inl hv) fun w t ht hw => ?_,
      (fanForce_choose (Cov := FanForceBehind K c a i) _ seenL (MB.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht) (MA.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht)).mono (fun v hv => Or.inl hv) fun w t ht hw => ?_,
      ((fanForce_choose (Cov := FanForceBehind K c a i) _ seenR (PB.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht) (PA.mono (Φ' := fun w t => _) (fun v hv => ?_) fun w t ht => ht)).start).mono (fun v hv => Or.inl hv) fun w t ht hw => ?_⟩
    · rcases hv with rfl | hv
      · left; left; simp
      · rcases cov v hv with rfl | rfl | hv
        · left; left; simp
        · left; right; right; simp
        · left; right; left; exact hv
    · rcases hv with rfl | hv
      · left; left; simp
      · rcases cov v hv with rfl | rfl | hv
        · left; left; simp
        · left; right; left; left; rfl
        · left; right; left; right; exact hv
    · have s0 := shorts w hw
      rcases ht with ⟨hD, s, hs, rfl⟩ | ⟨hD, s, hs, rfl⟩
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        refine ⟨Function.update y i true, fanForce_cons r1 (Or.inl rfl) (fun h => by simp at h) fun _ => Or.inl hD, fun _ _ => ⟨fun _ => hD, fun h => by simp at h⟩, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_left rfl, sumS, rungs_pair_weight, fanForce_long_back w]
        simp only [walkWeight]; rw [fanForce_rung_weight w, fanForce_short_weight w]; linarith
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        have hl := low w hw hD
        refine ⟨Function.update y i false, fanForce_cons r1 (Or.inr (r2 rfl)) (fun _ => hl.1) fun h => by simp at h, fun _ _ => ⟨fun h => by simp at h, fun _ => hl.2⟩, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_right (by simp), sumS]
        simp only [walkWeight]; rw [fanForce_rung_weight w, fanForce_short_weight w, fanForce_short_back w, fanForce_rung_back w]; linarith
    · rcases cov v hv with rfl | rfl | hv
      · left; right; right; simp
      · left; left; simp
      · left; right; left; exact hv
    · rcases cov v hv with rfl | rfl | hv
      · left; left; simp
      · left; right; left; left; rfl
      · left; right; left; right; exact hv
    · have s0 := shorts w hw
      rcases ht with ⟨hD, s, hs, rfl⟩ | ⟨hD, s, hs, rfl⟩
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        refine ⟨Function.update y i true, fanForce_cons r1 (Or.inl rfl) (fun h => by simp at h) fun _ => Or.inl hD, fun _ _ => ⟨fun _ => hD, fun h => by simp at h⟩, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_left rfl, sumS, rungs_pair_weight, rungs_pair_weight, fanForce_long_weight w, fanForce_short_back w]; linarith
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        have hl := low w hw hD
        refine ⟨Function.update y i false, fanForce_cons r1 (Or.inr (r2 rfl)) (fun _ => hl.1) fun h => by simp at h, fun _ _ => ⟨fun h => by simp at h, fun _ => hl.2⟩, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_right (by simp), sumS, rungs_pair_weight, fanForce_short_back w]
        simp only [walkWeight]; rw [fanForce_rung_weight w, fanForce_short_weight w]; linarith
    · rcases cov v hv with rfl | rfl | hv
      · left; left; simp
      · left; right; right; simp
      · left; right; left; exact hv
    · rcases cov v hv with rfl | rfl | hv
      · left; left; simp
      · left; right; left; left; rfl
      · left; right; left; right; exact hv
    · have s0 := shorts w hw
      rcases ht with ⟨hD, s, hs, rfl⟩ | ⟨hD, s, hs, rfl⟩
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        refine ⟨Function.update y i true, fanForce_cons r1 (Or.inl rfl) (fun h => by simp at h) fun _ => Or.inr ⟨hD, r2 rfl⟩, fun h => by simp at h, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_left rfl, sumS, rungs_pair_weight, rungs_pair_weight, fanForce_long_back w, fanForce_short_weight w]; linarith
      · obtain ⟨y, r1, r2, r3⟩ := hs hw
        have hl : rungsRung c w i + rungsRung c w (i + 1) ≤ (θ - 1 / 10) * fanForceLong c a w i := (not_lt.1 hD).trans (mul_le_mul_of_nonneg_left ((fanForce_ok (a := a) H hw).2.1 i hK).1 kp.le)
        refine ⟨Function.update y i false, fanForce_cons r1 (Or.inr (r2 rfl)) (fun _ => hl) fun h => by simp at h, fun h => by simp at h, ?_⟩
        rw [fanForce_sum_cons hK, ite_eq_right (by simp), sumS, rungs_pair_weight, fanForce_short_weight w]
        simp only [walkWeight]; rw [fanForce_short_back w, fanForce_rung_back w]; linarith

/-- **The plan for the whole ladder**, if the walk begins and ends at nodes of the first column or at the end of the first short link. -/
theorem fanForce_plan (H : RungsLadder G B K c) (hK : 1 ≤ K) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hρ : ∀ j < K, rungsRung c lo j ≤ fanForceLong c a lo j ∧ rungsRung c lo (j + 1) ≤ fanForceLong c a lo j)
    {x y : Bool} {i k : ℕ} (hx : FanForceStart a x i) (hy : FanForceStart a y k) (hs : ∀ Q, ModesTour G B (c x i) (c y k) Q → 160 * ∑ j ∈ Finset.range K, fanForceShort c a lo j ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c x i) (c y k) (θ - 1 / 20) W := by
  obtain ⟨-, M, P⟩ := fanForce_plans (a := a) H h1 hlo K 0 (Nat.zero_add K)
  have hi : i ≤ K := by rcases hx with h | h <;> omega
  have hk : k ≤ K := by rcases hy with h | h <;> omega
  have hR := fanForce_rung (a := a) H (Nat.zero_le K)
  have hS := fanForce_short (a := a) H hK
  -- from a node of the first short link to its left end and back
  have near : ∀ {f : Bool} {n : ℕ}, FanForceStart a f n → c f n = fanForceTop c a 0 ∧ (n = 0 ∧ f = a) ∨ ((∃ A, LooksWay G B (c f n) (fanForceLow c a 0) A ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w A ≤ fanForceShort c a w 0) ∧
      (∃ C, LooksWay G B (fanForceLow c a 0) (c f n) C ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w C ≤ fanForceShort c a w 0)) ∧ ¬ (n = 0 ∧ f = a) := fun {f n} h => by
    have s0 : ∀ w, ChordsOk G B lo θ w → 0 ≤ fanForceShort c a w 0 := fun w hw => (hlo _ _ hS).le.trans ((fanForce_ok (a := a) H hw).2.2 0 hK).1
    rcases h with rfl | ⟨rfl, rfl⟩
    · by_cases hf : f = a
      · exact Or.inl ⟨by rw [hf]; rfl, rfl, hf⟩
      · have : c f 0 = fanForceLow c a 0 := by
          have : f = !a := by revert hf; cases f <;> cases a <;> simp
          rw [this]; rfl
        rw [this]
        have h0 := fanForce_single (G := G) hR.2.2
        exact Or.inr ⟨⟨⟨_, h0, fun w hw => by simpa [walkWeight] using s0 w hw⟩, ⟨_, h0, fun w hw => by simpa [walkWeight] using s0 w hw⟩⟩, fun h => hf h.2⟩
    · exact Or.inr ⟨⟨⟨_, rungs_pair (looks_symm hS), fun w hw => by rw [rungs_pair_weight]; exact (fanForce_short_back w 0).le⟩, ⟨_, rungs_pair hS, fun w hw => by rw [rungs_pair_weight]; exact (fanForce_short_weight w 0).le⟩⟩, fun h => by omega⟩
  -- the online way, with one rung more if the walk is closed
  have way : ∃ n : ℕ, n ≤ 1 ∧ (n = 1 → ((i = 0 ∧ x = a) ↔ (k = 0 ∧ y = a))) ∧ ∃ l, FanForceWay G B l (c x i) (c y k) (fun v => v ∈ B) fun w t => ChordsOk G B lo θ w → ∃ s, FanForcePrice G B lo θ K c a 0 false 0 w s ∧ t ≤ s + n * rungsRung c w 0 + 2 * fanForceShort c a w 0 := by
    have all : ∀ v ∈ B, v = fanForceTop c a 0 ∨ v = fanForceLow c a 0 ∨ FanForceBehind K c a 0 v := fun v hv => by
      obtain ⟨f, j, hj, rfl⟩ := (H.mem v).1 hv
      have h3 : c f j = fanForceTop c a j ∨ c f j = fanForceLow c a j := by
        unfold fanForceTop fanForceLow
        cases f <;> cases fanForceSide a j <;> simp
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact h3.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨j, h0, hj, h3⟩)
    have s0 : ∀ w, ChordsOk G B lo θ w → 0 ≤ fanForceShort c a w 0 := fun w hw => (hlo _ _ hS).le.trans ((fanForce_ok (a := a) H hw).2.2 0 hK).1
    have weak : ∀ w s, FanForcePrice G B lo θ K c a 0 true 0 w s → FanForcePrice G B lo θ K c a 0 false 0 w s := fun w s h hw => by
      obtain ⟨z, r1, -, r3⟩ := h hw
      exact ⟨z, r1, fun h => by simp at h, r3⟩
    have hT := fanForce_single (G := G) hR.2.1
    rcases near hx with ⟨ex, hx'⟩ | ⟨⟨⟨A, hA, wA⟩, -⟩, hx'⟩
    · rw [ex]
      rcases near hy with ⟨ey, hy'⟩ | ⟨⟨-, C, hC, wC⟩, hy'⟩
      · rw [ey]
        refine ⟨1, le_rfl, fun _ => ⟨fun _ => hy', fun _ => hx'⟩, _, (M.wrap hT (rungs_pair (looks_symm hR))).mono (fun v hv => ?_) fun w t ⟨s, hs, ht⟩ hw => ⟨s, weak w s hs, ?_⟩⟩
        · rcases all v hv with h | h | h
          · exact Or.inr (Or.inl h)
          · left; right; right; simp [h]
          · exact Or.inl (Or.inr (Or.inl h))
        · rw [ht, rungs_pair_weight, fanForce_rung_back w]
          have := s0 w hw
          simp only [walkWeight]; push_cast; linarith
      · refine ⟨0, by omega, fun h => by omega, _, (M.wrap hT hC).mono (fun v hv => ?_) fun w t ⟨s, hs, ht⟩ hw => ⟨s, weak w s hs, ?_⟩⟩
        · rcases all v hv with h | h | h
          · exact Or.inr (Or.inl h)
          · left; right; right; rw [h]; exact List.mem_of_mem_head? hC.head
          · exact Or.inl (Or.inr (Or.inl h))
        · have := wC w hw
          have := s0 w hw
          rw [ht]; simp only [walkWeight]; push_cast; linarith
    · rcases near hy with ⟨ey, hy'⟩ | ⟨⟨-, C, hC, wC⟩, hy'⟩
      · rw [ey]
        refine ⟨0, by omega, fun h => by omega, _, (P.wrap hA hT).mono (fun v hv => ?_) fun w t ⟨s, hs, ht⟩ hw => ⟨s, hs, ?_⟩⟩
        · rcases all v hv with h | h | h
          · exact Or.inr (Or.inr h)
          · left; left; rw [h]; exact List.mem_of_getLast? hA.last
          · exact Or.inl (Or.inr (Or.inl h))
        · have := wA w hw
          have := s0 w hw
          rw [ht]; simp only [walkWeight]; push_cast; linarith
      · refine ⟨1, le_rfl, fun _ => ⟨fun h => absurd h hx', fun h => absurd h hy'⟩, _, (P.wrap hA ((rungs_pair hR).glue hC)).mono (fun v hv => ?_) fun w t ⟨s, hs, ht⟩ hw => ⟨s, hs, ?_⟩⟩
        · rcases all v hv with h | h | h
          · left; right; right; rw [looks_glue_mem (rungs_pair hR).last hC.head]; left; simp [h]
          · left; left; rw [h]; exact List.mem_of_getLast? hA.last
          · exact Or.inl (Or.inr (Or.inl h))
        · have := wA w hw
          have := wC w hw
          rw [ht, looks_glue_weight w (rungs_pair hR).last hC.head, rungs_pair_weight, fanForce_rung_weight w]; push_cast; linarith
  obtain ⟨n, n1, hn, l, W, o1, o2, -, o4, o5⟩ := way
  refine ⟨W, o1, fun w => (o2 w).tour (o4 w), fun w hw Q hQ => ?_⟩
  obtain ⟨s, hsp, ht⟩ := o5 w hw
  obtain ⟨z, r1, -, r3⟩ := hsp hw
  obtain ⟨g1, g2, g3⟩ := fanForce_ok (a := a) H hw
  have p0 : ∀ j ≤ K, 0 ≤ rungsRung c lo j := fun j hj => (hlo _ _ (H.rung false hj)).le
  have p1 : ∀ j < K, 0 ≤ fanForceLong c a lo j := fun j hj => (hlo _ _ (H.side _ hj)).le
  have p2 : ∀ j < K, 0 ≤ fanForceShort c a lo j := fun j hj => (hlo _ _ (H.side _ hj)).le
  have a1 := fanForce_account h1 h2 (fun j hj => ⟨p0 j hj, g1 j hj⟩) g2 hρ r1 (fun j => decide (fanForceUse K c a Q j ≠ 0)) (Nat.cast_nonneg (α := ℝ) n) (by exact_mod_cast n1)
  have a2 := fanForce_offline (K := K) (r := rungsRung c w) (l := fanForceLong c a w) (x := fun j => longRungsUse c Q (none, j)) (Z := fanForceUse K c a Q) (e := n) (fun j hj => (p0 j hj).trans (g1 j hj).1) (fun j hj => (p1 j hj).trans (g2 j hj).1)
    (ite_eq_right (lt_irrefl _)) (fanForce_first H hi hk hQ n1 hn) n1 (fun j hj => fanForce_cut H hi hk hx hy hQ hj) fun j hj => fanForce_reach H hQ hj
  have a3 : ∑ j ∈ Finset.range (K + 1), (longRungsUse c Q (none, j) : ℝ) * rungsRung c w j + ∑ j ∈ Finset.range K, (fanForceUse K c a Q j : ℝ) * fanForceLong c a w j ≤ walkWeight w Q := by
    rw [longRungs_weight H w hQ]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    have q1 : ∀ f, 0 ≤ (longRungsUse c Q (some f, j) : ℝ) * rungsSide c w f j := fun f => mul_nonneg (Nat.cast_nonneg _) ((hlo _ _ (H.side f hj)).le.trans (hw _ _ (H.side f hj)).1)
    rw [fanForceUse, ite_eq_left hj, fanForceLong]
    have q2 := q1 false
    have q3 := q1 true
    cases fanForceSide a j <;> linarith
  have a4 : ∑ j ∈ Finset.range K, fanForceShort c a w j ≤ 2 * ∑ j ∈ Finset.range K, fanForceShort c a lo j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (g3 j (Finset.mem_range.1 hj)).2.trans (mul_le_mul_of_nonneg_right h2 (p2 j (Finset.mem_range.1 hj)))
  have a5 : fanForceShort c a w 0 ≤ ∑ j ∈ Finset.range K, fanForceShort c a w j := Finset.single_le_sum (f := fanForceShort c a w) (fun j hj => (p2 j (Finset.mem_range.1 hj)).trans (g3 j (Finset.mem_range.1 hj)).1) (Finset.mem_range.2 hK)
  have a6 : walkWeight lo Q ≤ walkWeight w Q := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Q hQ.chain
    linarith
  have a7 := hs Q hQ
  have a8 := mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith : (0 : ℝ) ≤ θ - 1 / 10)
  rw [← Finset.range_eq_Ico] at r3
  linarith

end Plan

/-! ## The ratio -/

section Ratio

variable {K : ℕ} {I : Instance}

/-- **Ladders in which the short side changes at every gap do not force `min(ϑ, 2)`**, whatever the number of changes and the sizes of the rungs are. -/
theorem fanForce_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (hK : 1 ≤ K) (a : Bool) (hρ : ∀ j < K, rungsRung c I.known.lo j ≤ fanForceLong c a I.known.lo j ∧ rungsRung c I.known.lo (j + 1) ≤ fanForceLong c a I.known.lo j)
    {x y : Bool} {i k : ℕ} (hs : I.known.s = c x i) (ht : I.known.t = c y k) (hx : FanForceStart a x i) (hy : FanForceStart a y k)
    (hε : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 160 * ∑ j ∈ Finset.range K, fanForceShort c a I.known.lo j ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 20)) I ≤ min I.known.vartheta 2 - 1 / 20 := by
  refine fanManyGates_rule h2 (by norm_num) ?_
  rw [hs, ht] at hε ⊢
  exact fanForce_plan H hK h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hρ hx hy hε

/-- **The instances**: `n ≥ 1` gaps, so `n - 1` changes; any rungs `r > 0`; any long links `l j` at least as long as the two rungs next to them; any short links `ε > 0` that are together at most `r 0 / 160`. -/
theorem fanForce_example {n : ℕ} (hn : 1 ≤ n) (a : Bool) {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, r j ≤ l j ∧ r (j + 1) ≤ l j) (hS : 160 * ∑ j ∈ Finset.range n, ε j ≤ r 0) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    {x y : Bool} {i k : ℕ} (hx : FanForceStart a x i) (hy : FanForceStart a y k) (hne : (x, i) ≠ (y, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, fanForceLong c a I.lo j = l j) ∧ (∀ j < n, fanForceShort c a I.lo j = ε j) ∧ I.s = c x i ∧ I.t = c y k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 20)) J ≤ min θ 2 - 1 / 20 := by
  have l0 : ∀ j, 0 < l j := fun j => (hr j).trans_le (hl j).1
  have hi : i ≤ n := by rcases hx with h | h <;> omega
  have hk : k ≤ n := by rcases hy with h | h <;> omega
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if fanForceSide a j = false then l j else ε j) (β := fun j => if fanForceSide a j = true then l j else ε j) hr (fun j => by split_ifs; exacts [l0 j, hε j])
    (fun j => by split_ifs; exacts [l0 j, hε j]) (by linarith : 1 ≤ θ) hi hk hne
  have f1 : ∀ j < n, fanForceLong c a I.lo j = l j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    unfold fanForceLong
    cases h : fanForceSide a j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  have f2 : ∀ j < n, fanForceShort c a I.lo j = ε j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    unfold fanForceShort
    cases h : fanForceSide a j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hlo : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have := fanForce_ratio (I := ⟨_, w, h'⟩) H hn a (fun j hj => by
    change rungsRung c I'.lo j ≤ fanForceLong c a I'.lo j ∧ rungsRung c I'.lo (j + 1) ≤ fanForceLong c a I'.lo j
    rw [e1 j hj.le, e1 (j + 1) hj, f1 j hj]; exact hl j) g1 g2 hx hy (fun Q hQ => by
    change 160 * ∑ j ∈ Finset.range n, fanForceShort c a I'.lo j ≤ walkWeight I'.lo Q
    rw [Finset.sum_congr rfl fun j hj => f2 j (Finset.mem_range.1 hj)]
    refine hS.trans (fanHubs_leave (G := I'.G) (B := Finset.univ) (x := c a 0) (fun a b h => (hlo a b h).le) (fun y hy => ?_) Q hQ.chain ((hQ.mem _).2 (Finset.mem_univ _)) (c (!a) 0) ((hQ.mem _).2 (Finset.mem_univ _)) fun h => by
      have := (H.inj _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) h).1
      revert this; cases a <;> simp)
    rcases (H.link _ _).1 hy with ⟨b, j, hj, h3, rfl⟩ | ⟨b, j, hj, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (Nat.zero_le _) hj h3
      rw [rungs_rung I'.lo, e1 0 (Nat.zero_le _)]
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (Nat.zero_le _) hj.le h3
      exact (hl 0).1.trans (f1 0 hj).ge
    · have := (H.inj _ _ _ _ (Nat.zero_le _) hj h3).2
      omega) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

/-! ## Chains of hubs, in any graph -/

section Hubs

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {h : V → ℕ} {n : ℕ} {lo : Sym2 V → ℝ} {θ : ℝ} {x y z u v : V}

/-- A way is cut at one of its nodes. -/
theorem fanForce_split {Q : List V} (hQ : LooksWay G B x y Q) (hz : z ∈ Q) : ∃ A C, LooksWay G B x z A ∧ LooksWay G B z y C ∧ (∀ v, v ∈ Q ↔ v ∈ A ∨ v ∈ C) ∧ ∀ w, walkWeight w Q = walkWeight w A + walkWeight w C := by
  obtain ⟨A, T, rfl⟩ := List.append_of_mem hz
  have hc := (modes_chain_mid A T z).1 hQ.chain
  refine ⟨A ++ [z], z :: T, ⟨?_, by simp, hc.1, fun v hv => hQ.sub v ?_⟩, ⟨rfl, ?_, hc.2, fun v hv => hQ.sub v (List.mem_append_right _ hv)⟩, fun v => ?_, fun w => modes_append_weight w A T z⟩
  · rw [← hQ.head]; cases A <;> rfl
  · rcases List.mem_append.1 hv with hv | hv
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (by rw [List.mem_singleton.1 hv]; exact List.mem_cons_self)
  · rw [← hQ.last, modes_last_mid]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- A round trip that visits the nodes with `S`, for at most `κ`. -/
def FanForceRound (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (x : V) (S : V → Prop) (κ : ℝ) : Prop := ∃ L, LooksWay G B x x L ∧ (∀ v, S v → v ∈ L) ∧ walkWeight lo L ≤ κ

/-- One node more, over a link from a visited node. -/
theorem FanForceRound.add {S : V → Prop} {κ : ℝ} (hS : FanForceRound G B lo x S κ) (hu : S u) (huv : BranchLink G B u v) : FanForceRound G B lo x (fun z => S z ∨ z = v) (κ + 2 * lo s(u, v)) := by
  obtain ⟨L, h1, h2, h3⟩ := hS
  obtain ⟨A, C, hA, hC, hm, hw⟩ := fanForce_split h1 (h2 u hu)
  have hD := fanForce_steps huv (looks_symm huv)
  refine ⟨_, hA.glue (hD.glue hC), fun z hz => ?_, ?_⟩
  · rw [looks_glue_mem hA.last (hD.glue hC).head, looks_glue_mem hD.last hC.head]
    rcases hz with hz | rfl
    · rcases (hm z).1 (h2 z hz) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · right; left; simp
  · rw [looks_glue_weight lo hA.last (hD.glue hC).head, looks_glue_weight lo hD.last hC.head]
    simp only [walkWeight]
    rw [hw] at h3
    rw [show s(v, u) = s(u, v) from Sym2.eq_swap]; linarith

/-- From any node of a round trip to any other one, through all its nodes. -/
theorem FanForceRound.between {S : V → Prop} {κ : ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hS : FanForceRound G B lo z S κ) (hx : S x) (hy : S y) : ∃ L, LooksWay G B x y L ∧ (∀ v, S v → v ∈ L) ∧ walkWeight lo L ≤ 3 * κ := by
  obtain ⟨L, h1, h2, h3⟩ := hS
  obtain ⟨A, C, hA, hC, -, hw⟩ := fanForce_split h1 (h2 x hx)
  obtain ⟨A', C', hA', hC', -, hw'⟩ := fanForce_split h1 (h2 y hy)
  refine ⟨_, hC.glue (h1.glue hA'), fun v hv => ?_, ?_⟩
  · rw [looks_glue_mem hC.last (h1.glue hA').head, looks_glue_mem h1.last hA'.head]
    exact Or.inr (Or.inl (h2 v hv))
  · rw [looks_glue_weight lo hC.last (h1.glue hA').head, looks_glue_weight lo h1.last hA'.head]
    have a1 := hw lo
    have a2 := hw' lo
    have a3 := fanLadders_nonneg hlo hA.chain
    have a4 := fanLadders_nonneg hlo hC'.chain
    linarith

/-- **A walk pays for each cut between its two ends**; `h` counts the hubs, and a link leads at most to the next hub. -/
theorem fanForce_far {w : Sym2 V → ℝ} {μ : ℕ → ℝ} (hh : ∀ u v, BranchLink G B u v → h v ≤ h u + 1) (h0 : ∀ i, 0 ≤ μ i) (hw : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hμ : ∀ u v, BranchLink G B u v → h v = h u + 1 → μ (h u) ≤ w s(u, v)) :
    ∀ (l : List V) (u : V), (u :: l).IsChain (BranchLink G B) → (u :: l).getLast? = some v → |∑ i ∈ Finset.range (h v), μ i - ∑ i ∈ Finset.range (h u), μ i| ≤ walkWeight w (u :: l)
  | [], u, _, hl => by
    obtain rfl : u = v := by simpa using hl
    simp [walkWeight]
  | b :: l, u, hc, hl => by
    have hc := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hl
    have ih := fanForce_far hh h0 hw hμ l b hc.2 hl
    have step : |∑ i ∈ Finset.range (h b), μ i - ∑ i ∈ Finset.range (h u), μ i| ≤ w s(u, b) := by
      have a1 := hh u b hc.1
      have a2 := hh b u (looks_symm hc.1)
      have a0 := hw u b hc.1
      rcases (by omega : h b = h u ∨ h b = h u + 1 ∨ h u = h b + 1) with h3 | h3 | h3
      · rw [h3]; simpa using a0
      · rw [h3, Finset.sum_range_succ, add_sub_cancel_left, abs_of_nonneg (h0 _)]; exact hμ u b hc.1 h3
      · have := hμ b u (looks_symm hc.1) h3
        rw [h3, Finset.sum_range_succ, sub_add_cancel_left, abs_neg, abs_of_nonneg (h0 _), Sym2.eq_swap]; exact this
    have := abs_sub_le (∑ i ∈ Finset.range (h v), μ i) (∑ i ∈ Finset.range (h b), μ i) (∑ i ∈ Finset.range (h u), μ i)
    change _ ≤ w s(u, b) + walkWeight w (b :: l)
    linarith

/-- **A walk from the first hub through all nodes and back to the first hub pays each cut twice.** -/
theorem fanForce_hubs_low {w : Sym2 V → ℝ} {μ : ℕ → ℝ} (hh : ∀ u v, BranchLink G B u v → h v ≤ h u + 1) (h0 : ∀ i, 0 ≤ μ i) (hw : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hμ : ∀ u v, BranchLink G B u v → h v = h u + 1 → μ (h u) ≤ w s(u, v))
    {Q : List V} (hQ : ModesTour G B x y Q) (hx : h x = 0) (hy : h y = 0) (hz : z ∈ B) (hn : h z = n) : 2 * ∑ i ∈ Finset.range n, μ i ≤ walkWeight w Q := by
  obtain ⟨A, C, hA, hC, -, e⟩ := fanForce_split (looks_way hQ) ((hQ.mem z).2 hz)
  have key : ∀ {p q : V} {L : List V}, LooksWay G B p q L → |∑ i ∈ Finset.range (h q), μ i - ∑ i ∈ Finset.range (h p), μ i| ≤ walkWeight w L := fun {p q L} hL => by
    cases L with
    | nil => have := hL.head; simp at this
    | cons a l => obtain rfl : a = p := by simpa using hL.head
                  exact fanForce_far hh h0 hw hμ l a hL.chain hL.last
  have a1 := key hA
  have a2 := key hC
  rw [hx, hn, Finset.range_zero, Finset.sum_empty, sub_zero] at a1
  rw [hy, hn, Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg] at a2
  have := le_abs_self (∑ i ∈ Finset.range n, μ i)
  rw [e]; linarith

variable [DecidableEq V] [Fintype V] {κ : ℕ → ℝ}

/-- **The plan on a chain of hubs**: look at all nodes of the hub, take the cheapest link to the next hub, and come back over the same link. -/
theorem fanForce_hubs_plans (h1 : 0 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hcut : ∀ i < n, ∃ u v, BranchLink G B u v ∧ h u = i ∧ h v = i + 1)
    (hκ : ∀ x ∈ B, ∀ y ∈ B, h x = h y → ∃ L, LooksWay G B x y L ∧ (∀ v ∈ B, h v = h x → v ∈ L) ∧ walkWeight lo L ≤ κ (h x)) (hn : ∀ v ∈ B, h v ≤ n) : ∀ d j, j + d = n → ∀ x ∈ B, ∀ y ∈ B, h x = j → h y = j →
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B x y (W w)) ∧ ∀ w, (∀ v ∈ B, j ≤ h v → v ∈ W w) ∧ (ChordsOk G B lo θ w → ∃ E : ℕ → Sym2 V, (∀ i, j ≤ i → i < n → 0 ≤ w (E i) ∧ ∀ u v, BranchLink G B u v → h u = i → h v = i + 1 → w (E i) ≤ w s(u, v)) ∧
      walkWeight w (W w) ≤ 2 * ∑ i ∈ Finset.Ico j n, w (E i) + 3 * θ * ∑ i ∈ Finset.Ico j (n + 1), κ i) := by
  classical
  have price : ∀ w, ChordsOk G B lo θ w → ∀ {p q : V} {L : List V} {t : ℝ}, LooksWay G B p q L → walkWeight lo L ≤ t → walkWeight w L ≤ θ * t := fun w hw {p q L t} hL ht =>
    (walkWeight_le_mul (fun u v h => (hw u v h).2) L hL.chain).trans (mul_le_mul_of_nonneg_left ht h1)
  intro d
  induction d with
  | zero =>
    intro j hj x hx y hy hxj hyj
    obtain rfl : j = n := by omega
    obtain ⟨L, l1, l2, l3⟩ := hκ x hx y hy (hxj.trans hyj.symm)
    refine ⟨fun _ => L, modes_online_const L, fun _ => l1, fun w => ⟨fun v hv hjv => l2 v hv (by have := hn v hv; omega), fun hw => ⟨fun _ => s(x, x), fun i h3 h4 => by omega, ?_⟩⟩⟩
    have a1 := price w hw l1 l3
    have a2 := fanLadders_nonneg hlo l1.chain
    rw [hxj] at a1 l3
    rw [Finset.Ico_self, Finset.sum_empty, Nat.Ico_succ_singleton, Finset.sum_singleton]
    nlinarith [mul_nonneg h1 (a2.trans l3)]
  | succ d ih =>
    intro j hj x hx y hy hxj hyj
    have hjn : j < n := by omega
    obtain ⟨L, l1, l2, l3⟩ := hκ x hx x hx rfl
    obtain ⟨W, o1, o2, o3⟩ := looks_step (e := y) l1 (fun _ => 0) (Good := fun w l => (∀ v ∈ B, j ≤ h v → v ∈ l) ∧ (ChordsOk G B lo θ w → ∃ E : ℕ → Sym2 V, (∀ i, j ≤ i → i < n → 0 ≤ w (E i) ∧ ∀ u v, BranchLink G B u v → h u = i → h v = i + 1 → w (E i) ≤ w s(u, v)) ∧
      walkWeight w l ≤ 2 * ∑ i ∈ Finset.Ico j n, w (E i) + 3 * θ * ∑ i ∈ Finset.Ico j (n + 1), κ i)) fun ν => by
      obtain ⟨u₀, v₀, b0, b1, b2⟩ := hcut j hjn
      obtain ⟨⟨u, v⟩, m1, m2⟩ := Finset.exists_min_image (Finset.univ.filter fun p : V × V => BranchLink G B p.1 p.2 ∧ h p.1 = j ∧ h p.2 = j + 1) (fun p => ν s(p.1, p.2)) ⟨(u₀, v₀), by simp [b0, b1, b2]⟩
      obtain ⟨huv, hu, hv⟩ := (Finset.mem_filter.1 m1).2
      dsimp only at huv hu hv
      obtain ⟨L₁, p1, p2, p3⟩ := hκ x hx u huv.2.1 (hxj.trans hu.symm)
      obtain ⟨L₂, q1, q2, q3⟩ := hκ u huv.2.1 y hy (hu.trans hyj.symm)
      obtain ⟨W, w1, w2, w3⟩ := ih (j + 1) (by omega) v huv.2.2 v huv.2.2 hv hv
      have gA := p1.glue (rungs_pair huv)
      have gC := (rungs_pair (looks_symm huv)).glue q1
      have g1 : ∀ w, LooksWay G B v y ((W w).dropLast ++ ([v, u].dropLast ++ L₂)) := fun w => (w2 w).glue gC
      refine ⟨_, longRungs_then (modes_online_const _) (longRungs_then w1 (modes_online_const _) (fun w => (w2 w).last) fun _ => gC.head) (fun _ => gA.last) fun w => (g1 w).head, fun w => gA.glue (g1 w), fun w hν => ⟨fun z hz hjz => ?_, fun hw => ?_⟩⟩
      · rw [looks_glue_mem l1.last (gA.glue (g1 w)).head]
        rcases Nat.eq_or_lt_of_le hjz with h3 | h3
        · exact Or.inl (l2 z hz (h3.symm.trans hxj.symm))
        · right
          rw [looks_glue_mem gA.last (g1 w).head, looks_glue_mem (w2 w).last gC.head]
          exact Or.inr (Or.inl ((w3 w).1 z hz h3))
      · obtain ⟨E, e1, e2⟩ := (w3 w).2 hw
        have seen : ∀ p q, BranchLink G B p q → h p = j → ν s(p, q) = w s(p, q) := fun p q hpq hp => by
          rw [← hν]; exact looks_seen (l2 p hpq.2.1 (hp.trans hxj.symm)) (Sym2.mem_mk_left p q)
        refine ⟨Function.update E j s(u, v), fun i h3 h4 => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le h3 with rfl | h3
          · rw [Function.update_self]
            refine ⟨(hlo _ _ huv).le.trans (hw _ _ huv).1, fun p q hpq hp hq => ?_⟩
            have := m2 (p, q) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq, hp, hq⟩)
            dsimp only at this
            rwa [seen u v huv hu, seen p q hpq hp] at this
          · rw [Function.update_of_ne (by omega)]; exact e1 i h3 h4
        · rw [looks_glue_weight w l1.last (gA.glue (g1 w)).head, looks_glue_weight w gA.last (g1 w).head, looks_glue_weight w (w2 w).last gC.head, looks_glue_weight w p1.last (rungs_pair huv).head,
            looks_glue_weight w (rungs_pair (looks_symm huv)).last q1.head, rungs_pair_weight, rungs_pair_weight, show s(v, u) = s(u, v) from Sym2.eq_swap, Finset.sum_eq_sum_Ico_succ_bot hjn, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < n + 1),
            Function.update_self, Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hi).1; omega)]]
          have a1 := price w hw l1 l3
          have a2 := price w hw p1 p3
          have a3 := price w hw q1 q3
          rw [hxj] at a1 a2
          rw [hu] at a3
          linarith
    exact ⟨W, o1, o2, o3⟩

/-- **A chain of hubs has a plan with ratio `θ - 1/2`**, in any graph, if both ends lie in the first hub and the hubs are light.  Nothing is asked of the links between the hubs. -/
theorem fanForce_hubs_plan (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hh : ∀ u v, BranchLink G B u v → h v ≤ h u + 1) (hcut : ∀ i < n, ∃ u v, BranchLink G B u v ∧ h u = i ∧ h v = i + 1)
    (hκ : ∀ x ∈ B, ∀ y ∈ B, h x = h y → ∃ L, LooksWay G B x y L ∧ (∀ v ∈ B, h v = h x → v ∈ L) ∧ walkWeight lo L ≤ κ (h x)) (hn : ∀ v ∈ B, h v ≤ n) (hx : x ∈ B) (hy : y ∈ B) (hx0 : h x = 0) (hy0 : h y = 0)
    (hs : ∀ Q, ModesTour G B x y Q → 36 * ∑ i ∈ Finset.range (n + 1), κ i ≤ walkWeight lo Q) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B x y (θ - 1 / 2) W := by
  obtain ⟨W, o1, o2, o3⟩ := fanForce_hubs_plans (by linarith : 0 ≤ θ) hlo hcut hκ hn n 0 (Nat.zero_add n) x hx y hy hx0 hy0
  refine ⟨W, o1, fun w => (o2 w).tour fun v hv => (o3 w).1 v hv (Nat.zero_le _), fun w hw Q hQ => ?_⟩
  obtain ⟨E, e1, e2⟩ := (o3 w).2 hw
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ B, h z = n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact ⟨x, hx, hx0.trans h0.symm⟩
    · obtain ⟨u, v, h3, -, h4⟩ := hcut (n - 1) (by omega)
      exact ⟨v, h3.2.2, by omega⟩
  have a1 := fanForce_hubs_low (w := w) (μ := fun i => if i < n then w (E i) else 0) hh (fun i => by split_ifs with h3; exacts [(e1 i (Nat.zero_le _) h3).1, le_rfl]) (fun u v h => (hlo u v h).le.trans (hw u v h).1) (fun u v h3 h4 => by
    have : h u < n := by have := hn v h3.2.2; omega
    rw [ite_eq_left this]; exact (e1 _ (Nat.zero_le _) this).2 u v h3 rfl h4) hQ hx0 hy0 hz hzn
  rw [Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)] at a1
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at e2
  have a2 := hs Q hQ
  have a3 : walkWeight lo Q ≤ walkWeight w Q := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun u v h => by rw [one_mul]; exact (hw u v h).1) Q hQ.chain
    linarith
  have a4 := fanLadders_nonneg hlo hQ.chain
  have a5 : 3 * θ * ∑ i ∈ Finset.range (n + 1), κ i ≤ walkWeight w Q / 6 := by
    have b1 : ∑ i ∈ Finset.range (n + 1), κ i ≤ walkWeight w Q / 36 := by linarith
    have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 3 * θ)
    nlinarith
  nlinarith

end Hubs

/-! ## Ladders with a light rung between two changes -/

section Middle

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {n : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {σ : ℕ → Bool}

/-- The hub of the node on the side `f` in column `i`: the columns `2 j` have light rungs, and the short side changes in the columns `2 j + 1`, from `σ j` to the other side. -/
def fanForceHub (σ : ℕ → Bool) (f : Bool) (i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else if f = σ (i / 2) then i / 2 else i / 2 + 1

/-- The light links: the rungs in the columns `2 j`, and the short links. -/
def fanForceLight (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (σ : ℕ → Bool) (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), rungsRung c w (2 * j) + ∑ j ∈ Finset.range n, (rungsSide c w (σ j) (2 * j) + rungsSide c w (!(σ j)) (2 * j + 1))

/-- The hub in a column with a light rung. -/
theorem fanForce_hub_even (f : Bool) (j : ℕ) : fanForceHub σ f (2 * j) = j := by
  rw [fanForceHub, ite_eq_left (by omega)]; omega

/-- The two hubs in a column where the short side changes. -/
theorem fanForce_hub_odd (f : Bool) (j : ℕ) : fanForceHub σ f (2 * j + 1) = if f = σ j then j else j + 1 := by
  rw [fanForceHub, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

/-- Neighbouring hubs. -/
theorem fanForce_hub_link (H : RungsLadder G B (2 * n) c) {h : V → ℕ} (hh : ∀ f, ∀ i ≤ 2 * n, h (c f i) = fanForceHub σ f i) {u v : V} (huv : BranchLink G B u v) : h v ≤ h u + 1 ∧
    (h v = h u + 1 → (∃ j < n, h u = j ∧ (lo s(u, v) = rungsRung c lo (2 * j + 1) ∨ lo s(u, v) = rungsSide c lo (!(σ j)) (2 * j) ∨ lo s(u, v) = rungsSide c lo (σ j) (2 * j + 1)))) := by
  have par : ∀ i, (∃ j, i = 2 * j) ∨ ∃ j, i = 2 * j + 1 := fun i => by
    rcases Nat.even_or_odd' i with ⟨j, h | h⟩
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr ⟨j, h⟩
  rcases (H.link u v).1 huv with ⟨f, i, hi, rfl, rfl⟩ | ⟨f, i, hi, h3⟩
  · rw [hh _ i hi, hh _ i hi]
    rcases par i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [fanForce_hub_even, fanForce_hub_even]; exact ⟨by omega, fun h => by omega⟩
    · rw [fanForce_hub_odd, fanForce_hub_odd]
      refine ⟨by split_ifs <;> omega, fun h => ⟨j, by omega, ?_, Or.inl (rungs_rung lo f _)⟩⟩
      split_ifs at h ⊢ <;> omega
  · rcases par i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have e1 := hh f (2 * j) hi.le
      have e2 := hh f (2 * j + 1) hi
      rw [fanForce_hub_even] at e1
      rw [fanForce_hub_odd] at e2
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2]
      · refine ⟨by split_ifs <;> omega, fun h => ⟨j, by omega, rfl, Or.inr (Or.inl ?_)⟩⟩
        have : f = !(σ j) := by
          by_cases h4 : f = σ j
          · rw [ite_eq_left h4] at h; omega
          · revert h4; cases f <;> cases σ j <;> simp
        rw [this]; rfl
      · exact ⟨by split_ifs <;> omega, fun h => by split_ifs at h <;> omega⟩
    · have e1 := hh f (2 * j + 1) hi.le
      have e2 := hh f (2 * j + 1 + 1) hi
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, fanForce_hub_even] at e2
      rw [fanForce_hub_odd] at e1
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, e1, e2]
      · refine ⟨by split_ifs <;> omega, fun h => ⟨j, by omega, ?_, Or.inr (Or.inr ?_)⟩⟩
        · split_ifs at h ⊢ <;> omega
        · have : f = σ j := by by_contra h4; rw [ite_eq_right h4] at h; omega
          rw [this]; rfl
      · exact ⟨by split_ifs <;> omega, fun h => by split_ifs at h <;> omega⟩

/-- The hubs of a ladder, as a function on the nodes. -/
theorem fanForce_hub_exists (H : RungsLadder G B (2 * n) c) (σ : ℕ → Bool) : ∃ h : V → ℕ, ∀ f, ∀ i ≤ 2 * n, h (c f i) = fanForceHub σ f i := by
  classical
  refine ⟨fun v => if e : ∃ p : Bool × ℕ, p.2 ≤ 2 * n ∧ c p.1 p.2 = v then fanForceHub σ e.choose.1 e.choose.2 else 0, fun f i hi => ?_⟩
  have e : ∃ p : Bool × ℕ, p.2 ≤ 2 * n ∧ c p.1 p.2 = c f i := ⟨(f, i), hi, rfl⟩
  dsimp only
  rw [dite_eq_left e]
  obtain ⟨h1, h2⟩ := H.inj _ _ _ _ e.choose_spec.1 hi e.choose_spec.2
  rw [h1, h2]

/-- The light links of hub `j`. -/
def fanForceHubLight (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (σ : ℕ → Bool) (n j : ℕ) : ℝ := rungsRung c w (2 * j) + (if j < n then rungsSide c w (σ j) (2 * j) else 0) + (if j = 0 then 0 else rungsSide c w (!(σ (j - 1))) (2 * (j - 1) + 1))

/-- A round trip through a hub. -/
theorem fanForce_hub_round (H : RungsLadder G B (2 * n) c) {j : ℕ} (hj : j ≤ n) : FanForceRound G B lo (c false (2 * j)) (fun v => ∃ f, ∃ i ≤ 2 * n, v = c f i ∧ fanForceHub σ f i = j) (2 * fanForceHubLight c lo σ n j) := by
  have r0 : FanForceRound G B lo (c false (2 * j)) (fun v => v = c false (2 * j)) 0 := ⟨[c false (2 * j)], fanForce_single (H.node _ (by omega)), fun v hv => by rw [hv]; exact List.mem_singleton.2 rfl, by simp [walkWeight]⟩
  have r1 := r0.add rfl (H.rung false (by omega : 2 * j ≤ 2 * n))
  have mem1 : ∀ f, (fun z => z = c false (2 * j) ∨ z = c (!false) (2 * j)) (c f (2 * j)) := fun f => by cases f <;> simp
  have r2 : FanForceRound G B lo (c false (2 * j)) (fun v => (∃ f, v = c f (2 * j)) ∨ (j < n ∧ v = c (σ j) (2 * j + 1))) (0 + 2 * rungsRung c lo (2 * j) + 2 * (if j < n then rungsSide c lo (σ j) (2 * j) else 0)) := by
    by_cases h3 : j < n
    · obtain ⟨L, l1, l2, l3⟩ := r1.add (mem1 (σ j)) (H.side (σ j) (by omega : 2 * j < 2 * n))
      refine ⟨L, l1, fun v hv => l2 v ?_, by rw [ite_eq_left h3]; exact l3⟩
      rcases hv with ⟨f, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl (mem1 f)
      · exact Or.inr rfl
    · obtain ⟨L, l1, l2, l3⟩ := r1
      refine ⟨L, l1, fun v hv => l2 v ?_, by rw [ite_eq_right h3, mul_zero, add_zero]; exact l3⟩
      rcases hv with ⟨f, rfl⟩ | ⟨h4, -⟩
      · exact mem1 f
      · exact absurd h4 h3
  have r3 : FanForceRound G B lo (c false (2 * j)) (fun v => ((∃ f, v = c f (2 * j)) ∨ (j < n ∧ v = c (σ j) (2 * j + 1))) ∨ ∃ m, j = m + 1 ∧ v = c (!(σ m)) (2 * m + 1)) (2 * fanForceHubLight c lo σ n j) := by
    cases j with
    | zero =>
      obtain ⟨L, l1, l2, l3⟩ := r2
      refine ⟨L, l1, fun v hv => l2 v ?_, l3.trans (le_of_eq ?_)⟩
      · rcases hv with hv | ⟨m, hm, -⟩
        · exact hv
        · omega
      · rw [fanForceHubLight, ite_eq_left (rfl : (0 : ℕ) = 0)]; ring
    | succ m =>
      have hl := H.side (!(σ m)) (by omega : 2 * m + 1 < 2 * n)
      obtain ⟨L, l1, l2, l3⟩ := r2.add (u := c (!(σ m)) (2 * (m + 1))) (Or.inl ⟨_, rfl⟩) (looks_symm hl)
      refine ⟨L, l1, fun v hv => l2 v ?_, l3.trans (le_of_eq ?_)⟩
      · rcases hv with hv | ⟨m', hm, rfl⟩
        · exact Or.inl hv
        · rw [← Nat.succ.inj hm]; exact Or.inr rfl
      · rw [fanForceHubLight, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, show lo s(c (!(σ m)) (2 * (m + 1)), c (!(σ m)) (2 * m + 1)) = rungsSide c lo (!(σ m)) (2 * m + 1) from congrArg lo Sym2.eq_swap]; ring
  obtain ⟨L, l1, l2, l3⟩ := r3
  refine ⟨L, l1, fun v ⟨f, i, hi, hv, h3⟩ => l2 v ?_, l3⟩
  subst hv
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [fanForce_hub_even] at h3
    rw [h3]; exact Or.inl (Or.inl ⟨f, rfl⟩)
  · rw [fanForce_hub_odd] at h3
    split_ifs at h3 with h4
    · subst h3; rw [h4]; exact Or.inl (Or.inr ⟨by omega, rfl⟩)
    · refine Or.inr ⟨m, h3.symm, ?_⟩
      have : f = !(σ m) := by revert h4; cases f <;> cases σ m <;> simp
      rw [this]

/-- The light links, hub by hub. -/
theorem fanForce_light_sum (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (σ : ℕ → Bool) (n : ℕ) : ∑ j ∈ Finset.range (n + 1), fanForceHubLight c w σ n j = fanForceLight c w σ n := by
  unfold fanForceHubLight fanForceLight
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 2
  · rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), add_zero]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)
  · rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]

variable {I : Instance}

/-- **Ladders with a light rung between two changes of the short side do not force `min(ϑ, 2)`**: the short side changes in the columns `1, 3, …, 2 n - 1`, the rungs in the columns `0, 2, …, 2 n` and the short links are light together.  Nothing is asked of the rungs at the changes and of the long links. -/
theorem fanForce_middle_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ (2 * n) c) (σ : ℕ → Bool) {x y : Bool} {i k : ℕ} (hi : i ≤ 2 * n) (hk : k ≤ 2 * n) (hs : I.known.s = c x i) (ht : I.known.t = c y k)
    (hx : fanForceHub σ x i = 0) (hy : fanForceHub σ y k = 0) (hε : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 216 * fanForceLight c I.known.lo σ n ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 2)) I ≤ min I.known.vartheta 2 - 1 / 2 := by
  refine fanManyGates_rule h2 (by norm_num) ?_
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  obtain ⟨h, hh⟩ := fanForce_hub_exists H σ
  have hn : ∀ v ∈ Finset.univ, h v ≤ n := fun v hv => by
    obtain ⟨f, i, hi, rfl⟩ := (H.mem v).1 hv
    rw [hh f i hi]
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [fanForce_hub_even]; omega
    · rw [fanForce_hub_odd]; split_ifs <;> omega
  refine fanForce_hubs_plan (h := h) (n := n) (κ := fun j => 3 * (2 * fanForceHubLight c I.known.lo σ n j)) h1 h2 hlo (fun u v huv => (fanForce_hub_link (lo := I.known.lo) H hh huv).1) (fun j hj => ?_) (fun u hu v hv huv => ?_) hn (Finset.mem_univ _) (Finset.mem_univ _)
    (by rw [hs, hh x i hi, hx]) (by rw [ht, hh y k hk, hy]) fun Q hQ => ?_
  · refine ⟨c (σ j) (2 * j + 1), c (!(σ j)) (2 * j + 1), H.rung _ (by omega), ?_, ?_⟩
    · rw [hh _ _ (by omega), fanForce_hub_odd, ite_eq_left rfl]
    · rw [hh _ _ (by omega), fanForce_hub_odd, ite_eq_right (by cases σ j <;> simp)]
  · have mem : ∀ z ∈ Finset.univ, h z = h u → ∃ f, ∃ i ≤ 2 * n, z = c f i ∧ fanForceHub σ f i = h u := fun z hz h3 => by
      obtain ⟨f, i, hi, rfl⟩ := (H.mem z).1 hz
      exact ⟨f, i, hi, rfl, by rw [← hh f i hi, h3]⟩
    obtain ⟨L, l1, l2, l3⟩ := (fanForce_hub_round (lo := I.known.lo) (σ := σ) H (hn u hu)).between hlo (mem u hu rfl) (mem v hv huv.symm)
    exact ⟨L, l1, fun z hz h3 => l2 z (mem z hz h3), l3⟩
  · have := hε Q hQ
    rw [← fanForce_light_sum] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    linarith

/-- **The instances**: any number `n ≥ 1` of changes, any choice `σ` of the short sides, any sizes of the rungs at the changes and of the long links, at least `μ > 0`; the light links are together at most `n μ / 108`. -/
theorem fanForce_middle_example {n : ℕ} (σ : ℕ → Bool) {r α β : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ) (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (g1 : ∀ j < n, μ ≤ r (2 * j + 1)) (g2 : ∀ j < n, μ ≤ if σ j = true then α (2 * j) else β (2 * j))
    (g3 : ∀ j < n, μ ≤ if σ j = true then β (2 * j + 1) else α (2 * j + 1))
    (hS : 108 * (∑ j ∈ Finset.range (n + 1), r (2 * j) + ∑ j ∈ Finset.range n, ((if σ j = true then β (2 * j) else α (2 * j)) + if σ j = true then α (2 * j + 1) else β (2 * j + 1))) ≤ n * μ) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    {x y : Bool} {i k : ℕ} (hi : i ≤ 2 * n) (hk : k ≤ 2 * n) (hx : fanForceHub σ x i = 0) (hy : fanForceHub σ y k = 0) (hne : (x, i) ≠ (y, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * n) c ∧ I.vartheta = θ ∧ (∀ i ≤ 2 * n, rungsRung c I.lo i = r i) ∧ (∀ j < 2 * n, rungsSide c I.lo true j = β j) ∧ (∀ j < 2 * n, rungsSide c I.lo false j = α j) ∧ I.s = c x i ∧ I.t = c y k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 2)) J ≤ min θ 2 - 1 / 2 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g4, g5⟩ := fanHubs_instance (n := 2 * n) hr hα hβ (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, e1, e2, e3, g4, g5, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hlo : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have side : ∀ f, ∀ j < 2 * n, rungsSide c I'.lo f j = if f = true then β j else α j := fun f j hj => by
    cases f
    · simpa using e3 j hj
    · simpa using e2 j hj
  have hL : fanForceLight c I'.lo σ n = ∑ j ∈ Finset.range (n + 1), r (2 * j) + ∑ j ∈ Finset.range n, ((if σ j = true then β (2 * j) else α (2 * j)) + if σ j = true then α (2 * j + 1) else β (2 * j + 1)) := by
    unfold fanForceLight
    congr 1
    · exact Finset.sum_congr rfl fun j hj => e1 _ (by have := Finset.mem_range.1 hj; omega)
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [side _ _ (by omega), side _ _ (by omega)]
      cases σ j <;> simp
  obtain ⟨h, hh⟩ := fanForce_hub_exists H σ
  have := fanForce_middle_ratio (I := ⟨_, w, h'⟩) H σ hi hk g4 g5 hx hy (fun Q hQ => by
    change 216 * fanForceLight c I'.lo σ n ≤ walkWeight I'.lo Q
    have low := fanForce_hubs_low (h := h) (n := n) (w := I'.lo) (μ := fun _ => μ) (fun u v huv => (fanForce_hub_link (lo := I'.lo) H hh huv).1) (fun _ => hμ.le) (fun u v huv => (hlo u v huv).le) (fun u v huv h3 => by
      obtain ⟨j, hj, -, h4⟩ := (fanForce_hub_link (lo := I'.lo) H hh huv).2 h3
      rcases h4 with h4 | h4 | h4 <;> rw [h4]
      · rw [e1 _ (by omega)]; exact g1 j hj
      · rw [side _ _ (by omega)]; have := g2 j hj; revert this; cases σ j <;> simp
      · rw [side _ _ (by omega)]; exact g3 j hj) hQ (by change h I'.s = 0; rw [g4, hh x i hi, hx]) (by change h I'.t = 0; rw [g5, hh y k hk, hy]) (Finset.mem_univ (c false (2 * n))) (by rw [hh _ _ le_rfl, fanForce_hub_even])
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
    rw [hL]; linarith) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Middle

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanForce
