# G7: real parameters in the search families (fix-queue lane, 11 Nov 2026)

Progress log; a session can be cut off, so this file is updated as the work goes.

## 0. Status

* **All four search families done** (moving-target-search and evacuation 11 Nov 2026;
  linear-search and patrolling, and the moving-target toward lower bounds, 11 Nov 2026, §§5–6).
  The audit's cause `real-parameter` has no unreviewed finding left.
* Starting point (11 Nov 2026, `scripts/audit_dropped_bounds.py`): 281 findings, 100 of cause
  `real-parameter` (moving-target-search 47 findings in all, evacuation 43, linear-search 10,
  patrolling 17).

## 1. Design

* `Framework.Model` gets one accessor, `realParam : RealParam → World → ℝ` (default the junk
  `0`), with `RealParam` = `targetSpeed` (`u`), `targetDist` (`d`), `robotSpeed` (`v`),
  `weight` (`w`). The generator reads a parameter only in the variants of the reviewed table
  `REAL_PARAM_VARIANTS` of `scripts/formalize.py`, whose models set it.
* Two shapes in `Framework.lean`:
  * `RClaimAt M a c b D f`: one algorithm, an admitted instance in the domain `D`, and on every
    admitted instance of `D` it meets the goal and its real measure is at most `f w`. Outside
    `D` the survey's bound is `+∞` (for example `1 + 1/u` at `u = 0`) and nothing is asked.
  * `RNeedsAt M p D f`: every algorithm that meets the goal on every admitted instance has, for
    every admitted instance `w₀` of `D` and every `ε > 0`, an admitted instance `w` with the same
    parameters (`p w = p w₀`) whose real measure is at least `f w₀ - ε` (the supremum, for each
    value of the parameters the bound is written in).
* A real `O`-term `E + O(G)` is `∃ C : ℝ, RClaimAt … (fun w => E + C * max 1 (G w))`: the
  `max 1` keeps the reading an upper bound where `G` is small or negative (`log log M < 0`).
* Rows whose formula cannot be stated literally are kept `finite`, with the reason in the
  `not_stated` field of their `REAL_PARAM_VARIANTS` entry; the audit classifies them as
  "real-parameter (reviewed, not stated)".
* A bound in the team `k` (evacuation) quantifies the prescribed team before the algorithm,
  `∀ k : ℕ, range → RClaimAt M (Bound.exact k) …`, as the reviewed rows of
  `SECTOR_TEAM_UPPER_TABLE`; in a lower bound the team is `M.team w`. The fault budget `f` is
  read at the model's budget (`fixed`, checked against `generate_models.SEARCH_FAULT_BUDGET`).
  An `O`-term in `k → ∞` is `C * G` (`o_plain`).

## 2. Moving-target-search (done, 11 Nov 2026)

* Generator: 25 reviewed variants in `REAL_PARAM_VARIANTS` (parameters `u`, `d`, and `m` =
  `M.edges w`); the bases of the logarithms checked in the papers (Coleman 2022: base 2,
  stated; Coleman 2024: `log_2` written; Jawhar 2025/2026: not given, so only inside `O`).
* **25 result statements changed**, 27 new obligations (18 lower bounds, 9 optimalities).
* Status changes (tracker `verify/survey/moving-target-search.md`, rows 1–71):
  * PROVED (GENERATOR LOST THE BOUND) → **PROVED** (7): `Coleman2022Line_line_one_toward_none_0`,
    `Jawhar2026Linear_line_two_f2f_toward_none_0`, `Jawhar2025Linear_line_two_sr_toward_none_0`
    (waiting, `1+1/u` on `u > 0`); `Coleman2022Line_line_one_toward_full_0`,
    `Jawhar2026Linear_line_two_f2f_toward_full_0` (turn at `d/(1+u)` or wait);
    `Coleman2022Line_line_one_away_full_0`, `Jawhar2026Linear_line_two_f2f_away_full_0` (turn at
    `d/(1-u)`).
  * PROVED (GENERATOR LOST THE BOUND) → **STATED ONLY** (18), old proofs kept as
    `Rows.<name>_weakened`: the away-speed (3), toward-speed (3), away-distance (4), away-none (2:
    `Coleman2024Linear_line_one_away_none_1`, `Jawhar2025Linear_line_two_sr_away_none_0`) and
    `m`-ray (6) results.
  * unchanged, reviewed not stated (2): `Coleman2022Line_line_one_away_none_0` (Theorem 16 as
    written gives ratio 1 at `M = 1`), `Jawhar2026Linear_line_two_f2f_away_none_0` (log base not
    given).
  * new **PROVED** (9): the 7 lower bounds `(3-u)/(1-u)` of the away variants (`away_lower`,
    `away_lower'`) and `optimal_time_line_one_away_full`, `optimal_time_line_two_f2f_away_full`.
  * new STATED ONLY (18).
* Counts: proved 9 → 25, restricted 27 → 2, vacuous 6, stated 2 → 38.
* Audit: 281 → 238 findings; this family 47 → 4 (the 2 results above and the 2 lower bounds
  `\text{not } O(...)`, now classified "real-parameter (reviewed, not stated)").

## 3. Evacuation (done, 11 Nov 2026)

* `Assemble/Search.lean`: `realParam` = `searchParam` (the weight `w` of the heavy robot).
* 20 reviewed variants; ranges of `k` from the sources (Leonardos 2023 Thms 3, 5, 6: `n > 1`;
  Georgiou 2023 Thms 1–3: `n ≥ 2`; Bagheri 2019 Thm 5.2: `k ≥ 8`; Czyzowicz 2014: `k ≥ 1`).
* 8 result statements changed, 1 optimality changed, 16 new rows.
* Status changes (`verify/survey/evacuation-tracker.md`, `evacuation-disk.md`):
  * PROVED (WEAKENED) → **STATED ONLY** (7), tour proofs kept as `_weakened`:
    `Czyzowicz2014Evacuating_disk_many_wireless_0`, `Leonardos2023Symmetric_disk_crash_f2f_0`,
    `Leonardos2023Symmetric_disk_byzantine_wireless_0`, `Leonardos2023Symmetric_disk_byzantine_f2f_0`,
    `Georgiou2023OptimalCircle_disk_search_crash_0`, `Georgiou2023OptimalCircle_disk_search_byzantine_0`,
    `Bagheri2019Triangles_triangle_many_wireless_1`.
  * **PROVED → STATED ONLY** (1): `optimal_time_triangle_many_wireless` (its upper half
    `∀ k ≥ 8, 1 + √3/3` is now stated; the lower half is kept as `…_weakened`).
  * STATED ONLY, statement changed (1): `Georgiou2023WeightedLine_line_weighted_wireless_0`.
  * new STATED ONLY (16): 13 lower bounds, 3 optimalities.
* Counts: proved 33 → 32, restricted 20 → 13, vacuous 26, stated 33 → 57.
* Not stated, with reasons (22 audit findings): `σ`, `α`, `x`, `y`, `a, b, c` (not parameters of
  the instance), the speed `v` (which robot of the speed vector is not reviewed), Behrouz 2025
  (`G_e`, `H_e`, a max over `j`), Georgiou 2025 weighted disk (`d` defined by a system), the range
  `6.60258 to 6.82843`, and the prose lower bounds `matching`.

## 4. What remains

* **linear-search** (8 findings): `1 + 2m^m/(m-1)^{m-1}` on `m` rays needs the number of rays as
  a parameter (the Search model's `edges` is `0`; a `RealParam.rays` reading `w.rays`, which is a
  Framework change); `\min_{γ>1}(…)` (Kao 1996) needs a minimum over a real variable; `ρ`
  (Czyzowicz 2019) is defined in the source; `9 (v ≥ 1/3)` needs the speed `v`.
* **patrolling** (4): `Σ v_i`, `CPT(G)`, `|E|` and `(f+1)` need the speed vector, the Chinese
  postman tour and the edges of the fence graph as parameters.
* **Proofs in reach:** the toward lower bounds of moving-target-search (Coleman 2022 Thms 3, 4;
  the same first-meeting argument as `away_lower`), and `1 + 1/u` with nothing known.

## 5. Moving-target-search, second pass (11 Nov 2026)

* `first_meeting` (the closed-first-time argument, generic) and `toward_lower_piecewise`
  ([Coleman2022Line, Theorems 3, 4]): **5 rows STATED ONLY → PROVED**:
  `lb_Coleman2022Line_line_one_toward_full_0`, `lb_Jawhar2026Linear_line_two_f2f_toward_full_0`,
  `lb_Jawhar2026Linear_line_two_f2f_toward_speed_0`, `optimal_time_line_one_toward_full`,
  `optimal_time_line_two_f2f_toward_full`. Counts: proved 25 → 30, stated 38 → 33.
* The `_weakened` results: none is cheap. Ranked: `Jawhar2026Linear_line_two_f2f_away_speed_0`
  (Algorithm 5, walk apart at `(3u+1)/(3+u)`, fetch; the algebra checked: ratio
  `1 + (1+s)²/((1-s)(s-u)) = (3+u)²/(1-u)²`; needs an adaptive strategy, its causality and a
  piecewise speed proof — medium); the sender/receiver rows (medium–high); the zigzags and
  guessing strategies (high). The lower bound `1 + 1/u` with nothing known needs an adversary over
  `d` (high).

## 6. Linear-search and patrolling (11 Nov 2026)

* `Framework.RealParam`: new `rays`, `fenceLength`, `speedOf (i : ℕ)`; `Assemble/Search.lean`
  (`searchParam`) sets them; the hand-written `model_rays` of `Survey/LinearSearch.lean` sets
  `rays`.
* Generator: Greek names (`γ`, `ρ`), `\min_{γ>1}(E)` as `⨅ g : Set.Ioi 1, E`, reviewed
  `rewrite` (Kao's `1+γ+…+γ^{m-1}` = `(γ^m-1)/(γ-1)` for `γ > 1`), reviewed `override` (the patrolled
  length `L ≤ Σ v_i` read as the idle time `≥ L/Σ v_i` on the circle of circumference `L`), and
  `p_override` (the lower bound fixes the whole speed vector).
* linear-search (`verify/survey/linear-search.md`): 4 statements changed; status changes:
  `Czyzowicz2019FaultyLine_line_crash_0` and `Chrobak2015GroupSearch_two_speeds_0` PROVED (WEAKENED)
  → **STATED ONLY** (old proofs `_weakened`, the crash one in both the generated and the
  hand-written model); `BaezaYates1993Searching_rays_0`, `Kao1996Randomized_rays_randomized_0`
  STATED ONLY (statements changed); 6 new rows STATED ONLY. Counts: restricted 4 → 2, stated 7 → 15.
* patrolling (`verify/survey/patrolling.md`): 1 new row STATED ONLY
  (`lb_Czyzowicz2011Patrolling_circle_0`). Not stated: Haeupler's `for large k`, `CPT(G)` and `|E|`
  (the graph instance has no edges), the prose cells. Counts: stated 8 → 9.
* Audit: 217 → **209** findings; `real-parameter` unreviewed 12 → **0**; reviewed not stated 35.
