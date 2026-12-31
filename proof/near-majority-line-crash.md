# Evacuation on the line, three robots, one crash fault: ratio `7.438` — 12 Nov 2026

Row: `evacuation-tracker` row 75, `obligation_Czyzowicz2021NearMajority_line_crash_0`
(`∀ k, k = 3 → RClaim M (Bound.exact k) Bound.finite Bound.finite (RBound.atMost (7438/1000))`,
model `Evacuation.Models.model_line_crash`: wireless, crash faults, budget `f = 1`, one exit at
`|x| ≥ 1` (`LineExit`), every robot the adversary has not made faulty must reach the exit by
`T·|x|`).  Source: [Czyzowicz2021NearMajority] Theorem 3.2 (`7.437011`), arXiv v1 2605.08355.

## 1. What the source proves, and what it does not

The schedule (§3, `n = 3`): turning points `d_{i,j} = r^{2i/3}(−r)^j` and, between `d_{i,j}` and
`d_{i,j+1}`, two sub-turning points `−a·d_{i,j}` and `(q(r−1) − r − a)·d_{i,j}`; the robots have
"always been moving" (turning points for `j → −∞`).  Theorem 3.2 takes `q` by (3.18) (robot `i`
is at its second sub-turning point exactly when robot `i + 2` reaches `d_{i,j}`) and `a` by (3.17)
(the two scenarios balance), and states the ratio `R₁ = max(R_A, R_B)` with
`R_A = 1 + 2(q + a)` (Lemma 3.9) and `R_B = 1 + 2qr^{2/3}/a` (Lemma 3.10); numerically
`r = 6.833921`, `a = 1.699557`, `q = 1.518949`, `R₁ = 7.437011`.

**Gap.**  The source analyses only the two *potential* worst cases (Scenarios A and B) and
says so ("a nightmarish case analysis … is not the approach we take"); it does not show that no
other target position or fault choice is worse.  The check below does, for our parameters, by
exhaustive exact arithmetic, and the Lean proof follows its piece table.

## 2. Parameters (rational; `search/near-majority/params.py`)

`ρ = r^{1/3} = 93/49` (`r ≈ 6.836922`), `a = 17/10`, `q = (r + 1 − a)/(r + 1 − 2ρ) =
7220027/4754200` (3.18, exact).  Then `R_A = 7.437326`, `R_B = 7.436002`; budget `7.438`
(margin `6.7·10⁻⁴`).  With `ρ` rational every turning point is a rational multiple of a power
of `ρ`, and every inequality below is a linear inequality with rational coefficients.

## 3. Two simplifications

* **One sequence.**  `d_{i,j} = (−ρ)^{3j + 2i}`: the main turning points of the three robots are
  the powers `e_g = (−ρ)^g`, taken in turn (robot `g mod 3` after relabelling).  Robot `i` visits
  `e_g` at the time `(2q − 1)ρ^g`, the sub-turning points `−a·e_g` at `(2q + a)ρ^g` and
  `(s − a)·e_g` at `(2q + a + s)ρ^g`, `s = q(r − 1) − r`, and then `e_{g+3}` at `(2q − 1)ρ^{g+3}`.
  So every window `ρ^g ≤ |x| < ρ^{g+1}` looks the same up to the scale `ρ^g` and a relabelling:
  two window types (the exit on the side of `e_g` or opposite), `x = ±λρ^g`, `λ ∈ [1, ρ]`.
* **Any reliable visit will do.**  After the news at the time `S` a robot walks to the exit and
  arrives at `S + |p_i(S) − x|`, a non-decreasing function of `S` (`p_i` is 1-Lipschitz).  So for
  each fault choice it suffices to name *some* visit of the exit by a reliable robot, at a time
  `τ ≥ S`, and to bound `τ + |p_i(τ) − x|` for each reliable `i`.  No first-visit time has to be
  computed, and no "nobody was there earlier" has to be proved.

## 4. The piece table (`search/near-majority/pieces.py`)

Robots named by the window: robot `k` owns the stages `g + k + 3ℤ`; a leg `(g', ℓ)` is the leg
of the owner of stage `g + g'` leaving its `ℓ`-th point of that stage.  On each piece, for each
fault `F` (none or one robot): the witness `j` and its leg, and the leg of each reliable robot at
the witness time; the ratio is affine-over-`λ` on a piece, so its sup is at an endpoint.

| side | piece `λ ∈` | worst | witnesses (`F`: robot, leg) |
|---|---|---|---|
| same | `[1, 1.000620]` | **7.437326** (A, `λ = 1`) | `∅, 0, 1`: robot 2 on `(−1, 2)`; `2`: robot 1 on `(1, 0)` |
| same | `[1.000620, ρ]` | 7.434576 | as above (robot 0 on its next leg) |
| opposite | `[1, 1.595406]` | 5.337946 | `∅, 0, 2`: robot 1 on `(−2, 2)`; `1`: robot 0 on `(0, 0)` |
| opposite | `[1.595406, 1.7]` | 4.465424 | as above (robot 2 on its next leg) |
| opposite | `[1.7, ρ]` | **7.436002** (B, `λ = a⁺`) | `∅, 0, 2`: robot 1 on `(−2, 2)`; `1`: robot 0 on `(0, 2)` |

So the supremum over every target and every fault choice is `max(R_A, R_B) = 7.437326`, as the
source says for its parameters; the two scenarios **are** the worst cases (checked here, not in
the source).

## 5. Lean plan (`MobilityMatters/Survey/EvacuationRows/NearMajority*.lean`)

* **A. Waypoint paths** (generic): waypoints `P n` at the times `T n` (`T 0 = 0`, strictly
  increasing, unbounded), `|P (n+1) − P n| ≤ T (n+1) − T n`; the position by linear interpolation
  (`Nat.find` of the leg).  Lemmas: on a leg the position is the interpolation; 1-Lipschitz;
  starts at `P 0`.
* **B. The schedule**: robot `i` owns the stages `g = −9 + i + 3m` (truncation: the scales
  below `ρ^{−6}` are never read for `|x| ≥ 1`); waypoint `0` the origin at time `0`, then the
  three points of each stage at their times (the first leg is slower than unit speed); the leg
  lemma "the owner of stage `h ≥ −6` is on its leg `(h, ℓ)` with this formula".
* **C. The window inequalities**: for each side and piece and fault, the witness visit and the
  bound `τ + |p_i(τ) − x| ≤ 7.438|x|`, uniform in the scale `ρ^g`; generated from the piece table
  as linear inequalities in `λ` with rational coefficients and checked by `linarith`/`norm_num`.
* **D. The strategy**: follow the schedule until `S` = the first visit by a robot outside the
  adversary's faulty set, then walk to the exit; admissibility (start, unit speed, line,
  wireless crash communication `CommOkF .crash`, truthful reports `FaultsOk .crash`,
  deterministic); the arrival monotonicity.
* **E. The row**: every `|x| ≥ 1` lies in a window `g ≥ 0`; the cover; `RClaim` with `T = 7.438`.

Status (12 Nov 2026): **A, B, C done** (`NearMajority.lean`: `Waypoints`, `wpos_lip`, the schedule
`way`, `leg_formula`, `on_leg`, `good_of_cert`; `NearMajorityCerts.lean`: the 20 generated
certificates and `good_all`).  **D, E done** (`NearMajorityRow.lean`: `newsTime`, `nmStrategy`,
`nm_admissible` — start, unit speed, line, `CommOkF .crash` with wireless news from a robot that is
not faulty, truthful reports, deterministic — `nm_arrive`, `nm_solves`, and the row
`obligation_Czyzowicz2021NearMajority_line_crash_0`, standard axioms only).  **Row 75 PROVED.**

## 6. What is certified (12 Nov 2026)

* For the rational parameters of §2, **every** exit `|x| ≥ 1` and every choice of at most one faulty
  robot: every reliable robot is at the exit by `7.438|x|` (Lean, `good_all`, `nm_solves`).  The
  computed supremum for these parameters is `7.437326` (`R_A`, attained at the turning points),
  so the certificates have a margin of `6.7·10⁻⁴`.
* Not certified: the source's own optimum `7.437011` at its irrational parameters (the rational
  `ρ = 93/49` is `0.00074` from the source's `r^{1/3}`), nor the claim that its choice of `(r, q, a)` is
  optimal (the source says it is not a full optimisation).  Our exact check confirms, for our
  parameters, the source's unproved claim that Scenarios A and B are the worst cases.
* The paper's "always moving" idealisation is replaced by a truncation (robot `i` starts at stage
  `−9 + i`, joining its schedule at a speed below `1`); `LineExit` (`|x| ≥ 1`) keeps the small
  scales out of every bound.

