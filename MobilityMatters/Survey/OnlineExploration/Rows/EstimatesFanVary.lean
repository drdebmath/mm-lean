module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanMiddle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose link sizes vary by any factor along the ladder

Hub task #7794 (continues `EstimatesFanMiddle`, #7785), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved in part**: for links `q ^ min(j, n - j)` there is a gain that does not depend on the length if `q` is very close to `1`, or if the changes of the short side are far apart, or if `q` is huge.  **It is open for the other `q`, for example `q = 2` with a change in every column.**
**Item (2) is proved only for links that grow by a factor of at least `16000`** and a light last short link.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  All prices in the conditions are lower ends.  In 1 to 5, `5/3 ≤ ϑ ≤ 2`.

1. **Slowly varying links** (`fanVary_slow_ratio`): between the columns of `s` and `t`, the longer links of two gaps at distance at most `2 N` differ at most by the factor `2`, and a rung is at most `C` times the longer links next to it.  Here `N = fanVaryWidth C` depends on `C` only.
   The gain is `10^-(fanSizesExp (2 C) + 1)`.  Over the whole length the longer links may differ by any factor, grow and shrink many times, and there may be any number of changes.  `fanSizes_ratio` has a gain that falls with this factor.
2. **Links `q ^ min(j, n - j)`, `q` near `1`** (`fanVary_bell_slow`): one gain for all `q ≥ 1` with `q ^ (2 N) ≤ 2`, `N = fanVaryWidth (2 C)`, all lengths, all sides and sizes of the shorter links, rungs up to `C` times this size, any `s` and `t`.  Such `q > 1` exist (`fanVary_bell_exists`), but `N` is an enormous number.
3. **Parts of different scales** (`fanVary_cuts_ratio`): the ladder may be cut at some columns between `s` and `t` whose rungs are light together.  Each part has its own scale `D`, with links up to `M D`.  The gain depends on `M` only, not on the number of parts or on the quotient of two scales.
4. **`m` heavy changes, all others light** (`fanVary_few_ratio`): the rungs at the other changes cost together at most `10^-(1218 m + 3704)` times every tour.  The gain is `10^-(1218 m + 3701)`.  Nothing is asked of the longer links and of the number of light changes.  `fanApart_ratio` has this for `m = 2`, with better constants.
5. **Links `q ^ min(j, n - j)` for any `q > 1`, changes far apart** (`fanVary_bell_apart`): two changes are at least `L` columns apart, with `q ^ L ≥ 10^2438` (for `q = 2`: `L ≥ 8099`; for `q ≥ 10^2438`: no condition).  The rungs have this size up to a factor `C`.  The gain depends on `q`, `C` and `L`, not on the length, the shorter links, `s` or `t`.
6. **Fast growing links, `1 ≤ ϑ ≤ 4`** (`fanVary_fast`): links `q ^ j` with `q ≥ 16000`, a last rung at least as long as the last long link, and a last short link of at most `1/8000` of it.  One rule has ratio `8/5`.  This contains `2 < ϑ < 941/251`.  It is an instance of `fanMiddle_gap_ratio` (#7785).

## Proof

*Cuts* (`fanVary_cuts`).  Cutting the ladder at a column loses at most `24` times its rung (`fanSizes_cut_part`, #7753).  Each part has one scale, so `fanSizes_plan` gains a fixed part `γ` of the least price of the part.  The least walks of the parts, joined, are a tour of the ladder.  So the gains add up to at least `γ T` minus the cuts, where `T` is the least price.  No scale is compared with another one.

*Slowly varying links* (`fanVary_slow_right`).  From one cut on, the next cut is at the cheapest rung of a window of `N` columns.  So all cuts together cost at most `24 / N` times the sum of the rungs.  This sum is at most `2 C T` (`fanVary_rungs`): at each inner column a tour uses the rung or a longer link next to it.  With `N` large against `C / γ` the cuts cost at most `γ T / 2`.

*Few heavy changes* (`fanVary_few_plan`).  The names of the sides are exchanged at each light change (`fanApart_twist`, #7711); in the new ladder only the heavy changes are left, and `fanMany_plan` (#7721) applies.

*Changes far apart* (`fanVary_bell_apart`).  At most `2 k` changes lie in the columns with an exponent above `n / 2 - k L` (`fanVary_count`).  The other rungs cost together at most a constant times `q ^ (n / 2 - k L)` (`fanVary_geometric`), and a tour costs at least `q ^ (n / 2) / (q C)` (`fanVary_pay`).  The factor `q ^ (k L)` grows faster with `k` than `10^(1218 · 2 k)`.

*Why `q` between the two cases is open.*  `fanMiddle_replace` does not help: with rungs of the size of the links every detour is as dear as the long link.  Restricting to `w` columns around the middle loses a part `q ^ -w` of the tour, and the gain known there is about `10^-(1218 w)`, which is smaller unless `q` is huge.

No theorem here rests on a computation; no search was run for this task.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "bounds" means `5/3 ≤ θ ≤ 2`.

| source | Lean | status |
|---|---|---|
| (none) a part of one scale | `FanVaryPart` | DEFINED |
| (none) its gain | `fanVary_part` | PROVED (hypotheses: ladder, bounds, positive, `M ≥ 1`, the ends in the columns `m, …, k` of the part, `FanVaryPart`, a walk of least price) |
| (none) **gains of parts add up** | `fanVary_cuts` | PROVED (hypotheses: ladder, bounds, positive, `M ≥ 1`, `y ≤ K`; from each column with `U` before `y`: one part up to `y` and `F ≥ 0`, or a next cut with `U`, a part up to it, and `F` pays `24` rungs; a walk of least price) |
| (none) the plan from the cuts | `fanVary_cuts_plan` | PROVED (the same hypotheses, `x < y`, `U x`, and `2 · 10^fanSizesExp M · F x` at most each tour) |
| (none) the rungs are paid | `fanVary_rungs` | PROVED (hypotheses: ladder, positive, `x ≤ y ≤ K`, `C ≥ 1`, inner rungs at most `C` times both longer links next to them, a tour from column `x` to column `y`) |
| (none) longer link, slowly varying links, width | `fanVaryMax`, `FanVarySlow`, `fanVaryWidth` | DEFINED |
| (none) near gaps have one scale | `fanVary_slow_part` | PROVED (hypotheses: ladder, positive, `y ≤ K`, `C ≥ 1`, `FanVarySlow`, at most `2 N` gaps between `x` and `y`) |
| (none) the plan for them | `fanVary_slow_right`, `fanVary_slow_plan` | PROVED (hypotheses: ladder on nodes `Fin n`, bounds, positive, `C ≥ 1`, `FanVarySlow` with `N = fanVaryWidth C` between the columns of the ends; for the first `x < y`) |
| (none) **slowly varying links** (item (1) in part) | `fanVary_slow_ratio` | PROVED (hypotheses: ladder on all nodes, `5/3 ≤ ϑ ≤ 2`, `C ≥ 1`, `FanVarySlow` with `N = fanVaryWidth C` between the columns of `s` and `t`) |
| (none) **parts of different scales** | `fanVary_cuts_ratio` | PROVED (hypotheses: ladder on all nodes, `5/3 ≤ ϑ ≤ 2`, `M ≥ 1`, `s` in a column before `t`, cuts strictly between them; in each part longer links in `[D, M D]` and rungs at most `M D` for some `D > 0`; the rungs at the cuts together at most `1 / (48 · 10^fanSizesExp M)` of each tour) |
| (none) light changes; the exchange of sides | `fanVaryRest`, `fanVaryTwist` | DEFINED |
| (none) the plan for `m` heavy changes | `fanVary_few_plan` | PROVED (hypotheses: ladder, bounds, positive, two nodes, at most `m` columns in `F`, `f` names the shorter links, the rungs at the changes outside `F` together at most `10^-(1218 m + 3704)` times each tour) |
| (none) **`m` heavy changes, others light** | `fanVary_few_ratio` | PROVED (the same hypotheses, ladder on all nodes) |
| (none) a tour pays for an inner column | `fanVary_pay` | PROVED (hypotheses: ladder, positive, `h + 1 < K`, the rung `h + 1` and the links on the sides `!f` next to it at least `X`, a tour) |
| (none) **links `q ^ min(j, n - j)`, `q` near `1`** (item (1) in part) | `fanVary_bell_slow` | PROVED (hypotheses: `C ≥ 1`, `q ≥ 1`, `q ^ (2 · fanVaryWidth (2 C)) ≤ 2`, rungs in `(0, C q ^ min(i, n - i)]`, shorter links in `(0, q ^ min(j, n - j)]`, `5/3 ≤ θ ≤ 2`, two different nodes) |
| (none) such `q` exist | `fanVary_bell_exists` | PROVED (no hypothesis) |
| (none) a geometric sum; the number of heavy changes | `fanVary_geometric`, `fanVary_count` | PROVED (hypotheses: `q > 1`; `L ≥ 1` and marked columns at least `L` apart) |
| (none) **links `q ^ min(j, n - j)`, changes far apart** (item (1) in part) | `fanVary_bell_apart` | PROVED (hypotheses: `q > 1`, `C ≥ 1`, `L ≥ 1`, `10^2438 ≤ q ^ L`, `n ≥ 2`, rungs between `q ^ min(i, n - i) / C` and `C q ^ min(i, n - i)`, shorter links in `(0, q ^ min(j, n - j)]`, changes of `f` at least `L` apart, `5/3 ≤ θ ≤ 2`, two different nodes; the exponent of the gain is not given as a formula) |
| (none) **fast growing links, `ϑ ≤ 4`** (item (2) in part) | `fanVary_fast` | PROVED (hypotheses: `q ≥ 16000`, rungs `> 0`, last rung at least the last long link, shorter links in `(0, q ^ j]`, the last one at most `1/8000` of the last long link, `1 ≤ θ ≤ 4`, two different nodes) |
| (none) a family on which the ratio of every strategy tends to `min(ϑ, 2)` (item (2)) | none | NOT STATED: not found, and not excluded outside the classes above |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Links `q ^ min(j, n - j)` with rungs of this size for the other `q`**: `q` neither so close to `1` that `q ^ (2 N) ≤ 2`, nor changes at least `L` apart with `q ^ L ≥ 10^2438`.  For `q = 2` this means changes less than `8099` columns apart.  No gain that is independent of the length is known there, and no family without a gain.
2. Slowly varying links with rungs dearer than `C` times a longer link next to them (between `s` and `t`), and links with a jump by more than a factor `2` inside a window, unless result 3 applies.  In result 3, ladders in which every column with a jump has a heavy rung.
3. The gains are extremely small, fall with `C` or `M`, and in result 5 also depend on `q`; result 4 falls with the number `m` of heavy changes, and it counts the changes outside the part between `s` and `t` too.
4. **`ϑ > 2`**: growing links with a factor below `16000`, a last short link above `1/8000` of the last long link, a last rung below the last long link, links that shrink (the ladder read from right to left is not stated), and all of results 1 to 5.  The gains of the parts come from lemmas that need `ϑ ≤ 2`.
5. `ϑ < 5/3` for results 1 to 5; graphs that are not ladders; randomised algorithms; lower bounds.

The constants are not optimised.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle

/-! ## Cutting a ladder into parts of one scale -/

section Cuts

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {M x y u p m k : ℕ} {b b' : Bool}

/-- **A part of one scale**: the columns `u, …, p` are in the class of `fanSizes_plan` for some size `D`, which may differ from part to part. -/
def FanVaryPart (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (M u p : ℕ) : Prop := ∃ D : ℝ, 0 < D ∧ FanLightSizes c lo f u p D M

/-- **The gain of one part**, inside the columns `m, …, k`. -/
theorem fanVary_part (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hm : m ≤ u) (hup : u ≤ p) (hpk : p ≤ k) (hk : k ≤ K)
    (d : FanVaryPart c lo f M u p) (b b' : Bool) {P : List V} (hmin : ∀ Q, ModesTour G (fanGateBlock c m (k - m)) (c b u) (c b' p) Q → walkWeight lo P ≤ walkWeight lo Q) :
    FanChangeGain G (fanGateBlock c m (k - m)) lo θ (c b u) (c b' p) (1 / 10 ^ fanSizesExp M * walkWeight lo P) := by
  refine fanSizes_of_plan (by positivity) hmin ?_
  obtain ⟨D, hD, q1, q2, q3⟩ := d
  have m1 : min (u - m) (p - m) = u - m := min_eq_left (by omega)
  have m2 : max (u - m) (p - m) = p - m := max_eq_right (by omega)
  have := fanSizes_plan (fanGate_block H (show m + (k - m) ≤ K by omega)) h1 h2 (fanSizes_part_pos H hlo (by omega) hk) hM (x := u - m) (y := p - m) (f := fun i => f (m + i)) (by omega) (by omega) hD (by
    rw [m1, m2]
    exact ⟨fun j j1 j2 => q1 (m + j) (by omega) (by omega), fun j j1 j2 => q2 (m + j) (by omega) (by omega), fun j j1 j2 => q3 (m + j) (by omega) (by omega)⟩) b b'
  simpa only [Nat.add_sub_cancel' hm, Nat.add_sub_cancel' (hm.trans hup)] using this

/-- **The parts together.**  `U` holds at the first column and at each cut, and `F` pays for the cuts: `24` rungs each.  The least walks of the parts, joined, are a tour, so the gains of the parts add up to a part of the least price of a tour. -/
theorem fanVary_cuts (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hy : y ≤ K) {U : ℕ → Prop} {F : ℕ → ℝ}
    (step : ∀ u, U u → u < y → (FanVaryPart c lo f M u y ∧ 0 ≤ F u) ∨ ∃ p, u < p ∧ p < y ∧ U p ∧ FanVaryPart c lo f M u p ∧ 24 * rungsRung c lo p + F p ≤ F u) (b' : Bool) :
    ∀ (n u m : ℕ) (a : Bool), y - u ≤ n → m ≤ u → u < y → U u → ∀ P, (∀ Q, ModesTour G (fanGateBlock c m (K - m)) (c a u) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) →
      FanChangeGain G (fanGateBlock c m (K - m)) lo θ (c a u) (c b' y) (1 / 10 ^ fanSizesExp M * walkWeight lo P - F u) := by
  intro n
  induction n with
  | zero => intro u m a hn hm hu; omega
  | succ n ih =>
    intro u m a hn hm hu hU P hmin
    rcases step u hU hu with ⟨d, hF⟩ | ⟨p, up, py, hp, d, hF⟩
    · exact (fanVary_part H h1 h2 hlo hM hm hu.le hy le_rfl d a b' hmin).mono (by linarith)
    · obtain ⟨P₁, p1, m1⟩ := chords_shortest (fanSizes_part_tour H a true hm up.le (by omega : m ≤ p) le_rfl (by omega : p ≤ K)) (fanSizes_part_pos H hlo (by omega) (by omega))
      obtain ⟨P₂, p2, m2⟩ := chords_shortest (fanSizes_part_tour H true b' le_rfl (by omega : p ≤ K) py.le hy le_rfl) (fanSizes_part_pos H hlo (by omega) le_rfl)
      have total : walkWeight lo P ≤ walkWeight lo P₁ + walkWeight lo P₂ := by
        have s1 : fanGateBlock c m (p - m) ⊆ fanGateBlock c m (K - m) := fun v hv => by
          obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hv
          exact fanGate_mem.2 ⟨a, i, by omega, rfl⟩
        have s2 : fanGateBlock c p (K - p) ⊆ fanGateBlock c m (K - m) := fun v hv => by
          obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hv
          exact fanGate_mem.2 ⟨a, p - m + i, by omega, by rw [← Nat.add_assoc, Nat.add_sub_cancel' (by omega)]⟩
        obtain ⟨L, l1, l2, l3⟩ := longRungs_glue (fanGate_lift s1 (looks_way p1)) (fanGate_lift s2 (looks_way p2))
        rw [← l2]
        refine hmin L (l1.tour fun v hv => ?_)
        obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hv
        rw [l3]
        by_cases h : m + i ≤ p
        · exact Or.inl ((p1.mem _).2 (fanGate_mem.2 ⟨a, i, by omega, rfl⟩))
        · exact Or.inr ((p2.mem _).2 (fanGate_mem.2 ⟨a, m + i - p, by omega, by rw [Nat.add_sub_cancel' (by omega)]⟩))
      have g1 := fanVary_part H h1 h2 hlo hM hm up.le le_rfl (by omega : p ≤ K) d a true m1
      have g2 := ih p p true (by omega) le_rfl py hp P₂ m2
      refine (fanSizes_cut_part H (by linarith) h2 hlo hm up py hy g1 g2).mono ?_
      have := mul_le_mul_of_nonneg_left total (by positivity : (0 : ℝ) ≤ 1 / 10 ^ fanSizesExp M)
      linarith

/-- **From the cuts to a plan**: the cuts cost at most half of the gains. -/
theorem fanVary_cuts_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hxy : x < y) (hy : y ≤ K) {U : ℕ → Prop} {F : ℕ → ℝ} (hU : U x)
    (step : ∀ u, U u → u < y → (FanVaryPart c lo f M u y ∧ 0 ≤ F u) ∨ ∃ p, u < p ∧ p < y ∧ U p ∧ FanVaryPart c lo f M u p ∧ 24 * rungsRung c lo p + F p ≤ F u) (b b' : Bool)
    (hF : ∀ Q, ModesTour G B (c b x) (c b' y) Q → 2 * 10 ^ fanSizesExp M * F x ≤ walkWeight lo Q) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (fanSizesExp M + 1)) W := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (by omega : x ≤ K) hy) hlo
  have all : fanGateBlock c 0 (K - 0) = B := by
    ext v
    rw [fanGate_mem, H.mem]
    simp only [Nat.zero_add, Nat.sub_zero]
  have g := fanVary_cuts H h1 h2 hlo hM hy step b' (y - x) x 0 b le_rfl (Nat.zero_le _) hxy hU P (by rw [all]; exact hmin)
  rw [all] at g
  have h := hF P hP
  have t0 : (0 : ℝ) < 10 ^ fanSizesExp M := by positivity
  have t1 : (1 : ℝ) ≤ 10 ^ fanSizesExp M := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  generalize (10 : ℝ) ^ fanSizesExp M = X at g h t0 t1
  refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 2 * X) h2 (by linarith) hlo (by linarith) hP (γ := 1 / X * walkWeight lo P - F x) ?_ g)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have : 2 * X * (1 / X * walkWeight lo P - F x) = 2 * walkWeight lo P - 2 * X * F x := by field_simp
    linarith

omit [Fintype V] in
/-- **The rungs are paid.**  At a column between the ends a tour uses the rung or a longer link next to it.  If no rung is dearer than `C` times these links, all rungs between the ends cost at most `2 C` times a tour. -/
theorem fanVary_rungs (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) {C : ℝ} (hC : 1 ≤ C)
    (hr : ∀ j, x ≤ j → j + 1 < y → rungsRung c lo (j + 1) ≤ C * rungsSide c lo (!f j) j ∧ rungsRung c lo (j + 1) ≤ C * rungsSide c lo (!f (j + 1)) (j + 1)) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∑ j ∈ Finset.Ico (x + 1) y, rungsRung c lo j ≤ 2 * C * walkWeight lo Q := by
  obtain ⟨ψ, ψ', a1, a2, -, -, -, -, a7⟩ := fanShared_parts H hlo hxy hy f
  have p0 := a7 _ _ Q hQ
  have p1 := fanSizes_nonneg a1 hQ.chain
  have p2 := fanSizes_nonneg a2 hQ.chain
  let F : ℕ → ℝ := fun j => (longRungsUse c Q (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j
  let R : ℕ → ℝ := fun j => (longRungsUse c Q (none, j) : ℝ) * rungsRung c lo j
  have r0 : ∀ j ≤ K, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false hj)
  have F0 : ∀ j, x ≤ j → j < y → 0 ≤ F j := fun j j1 j2 => mul_nonneg (Nat.cast_nonneg _) (hlo _ _ (H.side _ (by omega : j < K))).le
  have R0 : ∀ j ≤ K, 0 ≤ R j := fun j hj => mul_nonneg (Nat.cast_nonneg _) (r0 j hj).le
  have FD : ∀ j, x ≤ j → j < y → longRungsUse c Q (some (!f j), j) ≠ 0 → rungsSide c lo (!f j) j ≤ F j := fun j j1 j2 h =>
    le_mul_of_one_le_left (hlo _ _ (H.side _ (by omega : j < K))).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
  have C0 : 0 ≤ C := by linarith
  have one : ∀ j ∈ Finset.Ico (x + 1) y, rungsRung c lo j ≤ C * (F (j - 1) + (R j + F j)) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have f1 := F0 i (by omega) (by omega)
    have f2 := F0 (i + 1) (by omega) hj.2
    have f3 := R0 (i + 1) (by omega)
    have h := hr i (by omega) hj.2
    rw [Nat.add_sub_cancel]
    have key : ∀ t, t ≤ F i + (R (i + 1) + F (i + 1)) → rungsRung c lo (i + 1) ≤ C * t → rungsRung c lo (i + 1) ≤ C * (F i + (R (i + 1) + F (i + 1))) := fun t t1 t2 => t2.trans (mul_le_mul_of_nonneg_left t1 C0)
    by_cases h0 : longRungsUse c Q (none, i + 1) = 0
    · have or : longRungsUse c Q (some (!f i), i) ≠ 0 ∨ longRungsUse c Q (some (!f (i + 1)), i + 1) ≠ 0 := by
        by_cases hf : f i = f (i + 1)
        · have := (fanShared_node H (hxy.trans hy) hy hQ (!f (i + 1)) (j := i) (by omega) (by omega) (by omega)).2
          rw [hf]; omega
        · have := fanShared_change H hy hQ (!f (i + 1)) (j := i) (by omega) hj.2
          have e1 : (!!f (i + 1)) = !f i := by revert hf; cases f i <;> cases f (i + 1) <;> simp
          rw [e1] at this; omega
      rcases or with h' | h'
      · exact key _ (by linarith [FD i (by omega) (by omega) h']) h.1
      · exact key _ (by linarith [FD (i + 1) (by omega) hj.2 h']) h.2
    · have q1 : rungsRung c lo (i + 1) ≤ R (i + 1) := le_mul_of_one_le_left (r0 _ (by omega)).le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)
      exact key (rungsRung c lo (i + 1)) (by linarith) (le_mul_of_one_le_left (r0 _ (by omega)).le hC)
  have s1 := Finset.sum_le_sum one
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at s1
  have s2 := fanShared_shift F0
  have s3 : ∑ j ∈ Finset.Ico (x + 1) y, F j ≤ ∑ j ∈ Finset.Ico x y, F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => F0 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  have s4 : 0 ≤ ∑ j ∈ Finset.Ico (x + 1) y, R j := Finset.sum_nonneg fun j hj => R0 j (by have := Finset.mem_Ico.1 hj; omega)
  have p0' : ∑ j ∈ Finset.Ico x y, F j + ∑ j ∈ Finset.Ico (x + 1) y, R j ≤ walkWeight lo Q := by
    change ∑ j ∈ Finset.Ico x y, F j + ∑ j ∈ Finset.Ico (x + 1) y, R j + _ + _ ≤ _ at p0
    linarith
  have s5 : ∑ j ∈ Finset.Ico (x + 1) y, F (j - 1) + (∑ j ∈ Finset.Ico (x + 1) y, R j + ∑ j ∈ Finset.Ico (x + 1) y, F j) ≤ 2 * walkWeight lo Q := by linarith
  have := mul_le_mul_of_nonneg_left s5 C0
  linarith

end Cuts

/-! ## Links that vary slowly along the ladder, by any factor in all -/

section Slow

variable {n : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)} {K : ℕ} {c : Bool → ℕ → Fin n} {lo : Sym2 (Fin n) → ℝ} {θ : ℝ} {x y C : ℕ}

/-- The longer side link of gap `j`. -/
def fanVaryMax {V : Type} (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (j : ℕ) : ℝ := max (rungsSide c lo false j) (rungsSide c lo true j)

/-- **Slowly varying links** between the columns `x` and `y`: the longer links of two gaps at distance at most `2 N` differ at most by the factor `2`, and a rung is at most `C` times the longer links next to it.  Over many gaps the longer links may differ by any factor. -/
structure FanVarySlow {V : Type} (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (x y C N : ℕ) : Prop where
  slow : ∀ i j, x ≤ i → i < y → x ≤ j → j < y → i ≤ j + 2 * N → j ≤ i + 2 * N → fanVaryMax c lo i ≤ 2 * fanVaryMax c lo j
  rung : ∀ i j, x ≤ i → i < y → (j = i ∨ j = i + 1) → rungsRung c lo j ≤ C * fanVaryMax c lo i

/-- The width of a window.  It depends on `C` only. -/
def fanVaryWidth (C : ℕ) : ℕ := 96 * C * 10 ^ fanSizesExp (2 * C)

/-- **At most `2 N` neighbouring gaps have one scale.** -/
theorem fanVary_slow_part {N u p : ℕ} (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hy : y ≤ K) (hC : 1 ≤ C) (d : FanVarySlow c lo x y C N) (hu : x ≤ u) (hup : u < p) (hp : p ≤ y) (hN : p ≤ u + 2 * N) :
    FanVaryPart c lo (fun j => decide (rungsSide c lo true j ≤ rungsSide c lo false j)) (2 * C) u p := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.Ico u p) (fanVaryMax c lo) ⟨u, Finset.mem_Ico.2 ⟨le_rfl, hup⟩⟩
  have hi := Finset.mem_Ico.1 hi
  have D0 : 0 < fanVaryMax c lo i := lt_max_of_lt_left (hlo _ _ (H.side false (by omega : i < K)))
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have e : ((2 * C : ℕ) : ℝ) = 2 * C := by push_cast; ring
  have up : ∀ j, u ≤ j → j < p → fanVaryMax c lo j ≤ 2 * fanVaryMax c lo i := fun j j1 j2 => d.slow j i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, D0, fanLight_sides (fun j j1 j2 => ⟨hm j (Finset.mem_Ico.2 ⟨j1, j2⟩), (up j j1 j2).trans ?_⟩) fun j j1 j2 => ?_⟩
  · rw [e]; nlinarith
  · obtain ⟨k, k1, k2, hk⟩ : ∃ k, u ≤ k ∧ k < p ∧ (j = k ∨ j = k + 1) := by
      by_cases h : j < p
      · exact ⟨j, j1, h, Or.inl rfl⟩
      · exact ⟨j - 1, by omega, by omega, Or.inr (by omega)⟩
    have := mul_le_mul_of_nonneg_left (up k k1 k2) (by linarith : (0 : ℝ) ≤ C)
    rw [e]
    linarith [d.rung k j (by omega) (by omega) hk]

/-- The plan, if `s` lies before `t`. -/
theorem fanVary_slow_right (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hC : 1 ≤ C) (hxy : x < y) (hy : y ≤ K) (d : FanVarySlow c lo x y C (fanVaryWidth C)) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (fanSizesExp (2 * C) + 1)) W := by
  obtain ⟨N, hN⟩ : ∃ N, N = fanVaryWidth C := ⟨_, rfl⟩
  have eN : (N : ℝ) = 96 * C * 10 ^ fanSizesExp (2 * C) := by
    rw [hN, fanVaryWidth]
    generalize fanSizesExp (2 * C) = E
    push_cast
    rfl
  rw [← hN] at d
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have t0 : (0 : ℝ) < 10 ^ fanSizesExp (2 * C) := by positivity
  have N0 : (0 : ℝ) < N := by rw [eN]; positivity
  have N1 : 0 < N := by exact_mod_cast N0
  have q24 : (0 : ℝ) ≤ 24 / N := div_nonneg (by norm_num) N0.le
  have r0 : ∀ j ≤ K, 0 ≤ rungsRung c lo j := fun j hj => (hlo _ _ (H.rung false hj)).le
  let S : ℕ → ℝ := fun u => ∑ j ∈ Finset.Ico (u + N + 1) y, rungsRung c lo j
  have S0 : ∀ u, 0 ≤ S u := fun u => Finset.sum_nonneg fun j hj => r0 j (by have := Finset.mem_Ico.1 hj; omega)
  refine fanVary_cuts_plan (M := 2 * C) (f := fun j => decide (rungsSide c lo true j ≤ rungsSide c lo false j)) (U := fun u => x ≤ u) (F := fun u => 24 / N * S u) H h1 h2 hlo (by omega) hxy hy le_rfl (fun u hu huy => ?_) b b' fun Q hQ => ?_
  · by_cases h : y ≤ u + 2 * N
    · exact Or.inl ⟨fanVary_slow_part H hlo hy hC d hu huy le_rfl h, mul_nonneg q24 (S0 u)⟩
    obtain ⟨p, hp, hm⟩ := Finset.exists_min_image (Finset.Ico (u + N + 1) (u + 2 * N + 1)) (rungsRung c lo) ⟨u + N + 1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    have hp := Finset.mem_Ico.1 hp
    refine Or.inr ⟨p, by omega, by omega, by omega, fanVary_slow_part H hlo hy hC d hu (by omega) (by omega) (by omega), ?_⟩
    have c1 := Finset.card_nsmul_le_sum _ _ _ hm
    rw [Nat.card_Ico, nsmul_eq_mul, show u + 2 * N + 1 - (u + N + 1) = N by omega] at c1
    have c2 : S p ≤ ∑ j ∈ Finset.Ico (u + 2 * N + 1) y, rungsRung c lo j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => r0 j (by have := Finset.mem_Ico.1 hj; omega)
    have c3 := Finset.sum_Ico_consecutive (rungsRung c lo) (show u + N + 1 ≤ u + 2 * N + 1 by omega) (show u + 2 * N + 1 ≤ y by omega)
    have c4 : N * rungsRung c lo p + S p ≤ S u := by change _ ≤ ∑ j ∈ Finset.Ico (u + N + 1) y, rungsRung c lo j; linarith
    have c5 := mul_le_mul_of_nonneg_left c4 q24
    have c6 : 24 / (N : ℝ) * (N * rungsRung c lo p + S p) = 24 * rungsRung c lo p + 24 / N * S p := by field_simp
    change 24 * rungsRung c lo p + 24 / N * S p ≤ 24 / N * S u
    linarith
  · have side : ∀ j, rungsSide c lo (!decide (rungsSide c lo true j ≤ rungsSide c lo false j)) j = fanVaryMax c lo j := fun j => by
      unfold fanVaryMax
      by_cases h : rungsSide c lo true j ≤ rungsSide c lo false j
      · simp only [h, decide_true, Bool.not_true, max_eq_left]
      · simp only [h, decide_false, Bool.not_false, max_eq_right (not_le.1 h).le]
    have a1 := fanVary_rungs (f := fun j => decide (rungsSide c lo true j ≤ rungsSide c lo false j)) H hlo hxy.le hy hC' (fun j j1 j2 => by
      rw [side, side]
      exact ⟨d.rung j (j + 1) j1 (by omega) (Or.inr rfl), d.rung (j + 1) (j + 1) (by omega) j2 (Or.inl rfl)⟩) hQ
    have a2 : S x ≤ ∑ j ∈ Finset.Ico (x + 1) y, rungsRung c lo j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => r0 j (by have := Finset.mem_Ico.1 hj; omega)
    change 2 * 10 ^ fanSizesExp (2 * C) * (24 / N * S x) ≤ _
    generalize (10 : ℝ) ^ fanSizesExp (2 * C) = X at eN t0
    have C0 : (0 : ℝ) < C := by linarith
    have e1 : 2 * X * (24 / N * S x) = S x / (2 * C) := by rw [eN]; field_simp; norm_num
    rw [e1, div_le_iff₀ (by positivity)]
    linarith

/-- **The plan for slowly varying links**, `s` and `t` in any order. -/
theorem fanVary_slow_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hC : 1 ≤ C) (hx : x ≤ K) (hy : y ≤ K) (d : FanVarySlow c lo (min x y) (max x y) C (fanVaryWidth C)) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (fanSizesExp (2 * C) + 1)) W := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [min_eq_left hxy.le, max_eq_right hxy.le] at d
    exact fanVary_slow_right H h1 h2 hlo hC hxy hy d b b'
  · refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanSizes_plan (M := 2 * C) (D := rungsRung c lo x) (f := fun _ => false) H h1 h2 hlo (by omega) hx hx (hlo _ _ (H.rung false hx)) ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩ b b')
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    · rw [min_self] at j1; rw [max_self] at j2; omega
    · rw [min_self] at j1; rw [max_self] at j2; omega
    · rw [min_self] at j1; rw [max_self] at j2
      obtain rfl : j = x := by omega
      exact le_mul_of_one_le_left (hlo _ _ (H.rung false hx)).le (by exact_mod_cast (by omega : 1 ≤ 2 * C))
  · rw [min_eq_right hxy.le, max_eq_left hxy.le] at d
    have side : ∀ j < K, fanVaryMax (fun a j => c a (K - j)) lo j = fanVaryMax c lo (K - 1 - j) := fun j hj => by
      unfold fanVaryMax
      rw [fanApart_turned_side c lo _ hj, fanApart_turned_side c lo _ hj]
    have t : FanVarySlow (fun a j => c a (K - j)) lo (K - x) (K - y) C (fanVaryWidth C) := by
      obtain ⟨q1, q2⟩ := d
      generalize fanVaryWidth C = N at q1
      refine ⟨fun i j i1 i2 j1 j2 h h' => ?_, fun i j i1 i2 h => ?_⟩
      · rw [side i (by omega), side j (by omega)]
        exact q1 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [side i (by omega)]
        exact q2 (K - 1 - i) (K - j) (by omega) (by omega) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using fanVary_slow_right H.turn h1 h2 hlo hC (show K - x < K - y by omega) (Nat.sub_le _ _) t b b'

end Slow

/-! ## A few heavy changes, all others light -/

section Few

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {f : ℕ → Bool}

/-- The rungs at the changes of `f` outside the set `F`. -/
def fanVaryRest {V : Type} (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (f : ℕ → Bool) (F : Finset ℕ) : ℝ := ∑ j ∈ Finset.range (K - 1), if f j ≠ f (j + 1) ∧ j + 1 ∉ F then rungsRung c lo (j + 1) else 0

/-- The names of the sides are exchanged at each change of `f` outside `F`. -/
def fanVaryTwist (f : ℕ → Bool) (F : Finset ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => fanVaryTwist f F j ^^ decide (f j ≠ f (j + 1) ∧ j + 1 ∉ F)

/-- **The plan for a ladder with at most `m` heavy changes**, in the set `F`, and any number of light ones. -/
theorem fanVary_few_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (F : Finset ℕ) {m : ℕ} (hF : F.card ≤ m)
    (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hS : ∀ Q, ModesTour G B g e Q → 10 ^ (1218 * m + 3704) * fanVaryRest c lo K f F ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ (1218 * m + 3701)) W := by
  obtain ⟨s, hsd⟩ : ∃ s, s = fanVaryTwist f F := ⟨_, rfl⟩
  have s1 : ∀ j, s (j + 1) = (s j ^^ decide (f j ≠ f (j + 1) ∧ j + 1 ∉ F)) := fun j => by rw [hsd]; rfl
  have hh : fanHubsRungs c lo K s = fanVaryRest c lo K f F := Finset.sum_congr rfl fun j _ => by
    refine if_congr ?_ rfl rfl
    rw [s1 j]
    by_cases h : f j ≠ f (j + 1) ∧ j + 1 ∉ F
    · rw [decide_eq_true h]; simp [h]
    · rw [decide_eq_false h]; simp [h]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ (1218 * m + 3700) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have X1 : (10 : ℝ) ^ 2 ≤ X := by rw [hX]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (10 : ℝ) ^ (1218 * m + 3701) = X * 10 := by rw [hX, ← pow_succ]
  have e2 : (10 : ℝ) ^ (1218 * m + 3704) = X * 10 ^ 4 := by rw [hX, ← pow_add]
  have e3 : 10 * (1 / (X * 10)) = 1 / X := by field_simp
  rw [e1]
  refine fanApart_twist H hlo (fun j => s (min j (K - 1))) (by positivity) ?_ (fun Q hQ => ?_) hg h1 h2 fun G' c' lo' z H' pos' hz => ?_
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have a1 := hS Q hQ
    rw [fanHubs_cost_sum, hh, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    rw [e2] at a1
    linarith
  · obtain ⟨b, x, hx, rfl⟩ := (H'.mem g).1 hg
    obtain ⟨b', y, hy, rfl⟩ := (H'.mem e).1 he
    rw [e3, hX]
    refine fanMany_plan H' h1 h2 pos' m hx hy b b' (fun j => f j ^^ s j) (fun j _ j2 => ?_) ((Finset.card_le_card fun j hj => ?_).trans hF)
    · have hj : j < K := j2.trans_le (max_le hx hy)
      rw [hz _ j hj, hz _ j hj, show min j (K - 1) = j by omega]
      have e4 : ((f j ^^ s j) ^^ s j) = f j := by cases f j <;> cases s j <;> rfl
      have e5 : ((!(f j ^^ s j)) ^^ s j) = !f j := by cases f j <;> cases s j <;> rfl
      rw [e4, e5]
      linarith [hs j hj]
    · obtain ⟨hj, hc⟩ := Finset.mem_filter.1 hj
      have hj := Finset.mem_Ico.1 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      by_contra hn
      apply hc
      rw [Nat.add_sub_cancel, s1 i]
      by_cases h : f i = f (i + 1)
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, hn, and_self, decide_true]
        revert h; cases f i <;> cases f (i + 1) <;> cases s i <;> simp

omit [Fintype V] in
/-- **Every tour is as dear as an inner column**: it pays for the rung `h` or for a longer link next to it. -/
theorem fanVary_pay (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {h : ℕ} (hK : h + 1 < K) {X : ℝ} (x1 : X ≤ rungsRung c lo (h + 1)) (x2 : X ≤ rungsSide c lo (!f h) h) (x3 : X ≤ rungsSide c lo (!f (h + 1)) (h + 1))
    {Q : List V} (hQ : ModesTour G B g e Q) : X ≤ walkWeight lo Q := by
  have pay : ∀ z, longRungsUse c Q z ≠ 0 → lo (oppositeEdge c z) ≤ walkWeight lo Q := fun z hz => fanMiddle_pay hlo hQ.chain hz
  by_contra hn
  have z1 : longRungsUse c Q (none, h + 1) = 0 := by
    by_contra h0; exact hn (x1.trans (pay _ h0))
  have z2 : longRungsUse c Q (some (!f h), h) = 0 := by
    by_contra h0; exact hn (x2.trans (pay _ h0))
  have z3 : longRungsUse c Q (some (!f (h + 1)), h + 1) = 0 := by
    by_contra h0; exact hn (x3.trans (pay _ h0))
  by_cases hf : f h = f (h + 1)
  · rw [hf] at z2
    generalize (!f (h + 1)) = τ at z2 z3
    have := (longRungs_cut H (fun σ m => m = h + 1 ∧ σ = τ) hQ (fun ⟨z, m⟩ hz => ?_) (a := τ) (b := τ) (i := h + 1) (k := h) (by omega) (by omega)).1 ⟨rfl, rfl⟩
    · omega
    · rw [opposite_mem_cut, opposite_links] at hz
      have : (z, m) = (none, h + 1) ∨ (z, m) = (some τ, h) ∨ (z, m) = (some τ, h + 1) := by
        rcases z with _ | z
        · simp only [oppositeTail, oppositeHead, Prod.mk.injEq] at hz ⊢
          revert hz; cases τ <;> simp
        · simp only [oppositeTail, oppositeHead, Prod.mk.injEq] at hz ⊢
          revert hz; cases τ <;> cases z <;> simp <;> omega
      rcases this with h | h | h <;> rw [h] <;> assumption
  · have e1 : (!f (h + 1)) = f h := by revert hf; cases f h <;> cases f (h + 1) <;> simp
    rw [e1] at z3
    generalize f h = τ at z2 z3
    have := (longRungs_cut H (fun σ m => m < h + 1 ∨ (m = h + 1 ∧ σ = τ)) hQ (fun ⟨z, m⟩ hz => ?_) (a := τ) (b := τ) (i := h) (k := h + 2) (by omega) (by omega)).1 (Or.inl (by omega))
    · omega
    · rw [opposite_mem_cut, opposite_links] at hz
      have : (z, m) = (none, h + 1) ∨ (z, m) = (some (!τ), h) ∨ (z, m) = (some τ, h + 1) := by
        rcases z with _ | z
        · simp only [oppositeTail, oppositeHead, Prod.mk.injEq] at hz ⊢
          revert hz; cases τ <;> simp <;> omega
        · simp only [oppositeTail, oppositeHead, Prod.mk.injEq] at hz ⊢
          revert hz; cases τ <;> cases z <;> simp <;> omega
      rcases this with h | h | h <;> rw [h] <;> assumption

end Few

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K : ℕ} {c : Bool → ℕ → Fin I.known.n} {x y : ℕ}

/-- **Slowly varying links** (item (1) of the task in part): `FanVarySlow` between the columns of `s` and `t`, with windows of `fanVaryWidth C` gaps.  The gain depends on `C` only: not on the number of gaps, and not on the quotient of the largest and the smallest link.
Nothing is asked of the shorter side links, the number of changes, the light rungs, or the ladder before and behind these columns. -/
theorem fanVary_slow_ratio (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) {C : ℕ} (hC : 1 ≤ C) (d : FanVarySlow c I.known.lo (min x y) (max x y) C (fanVaryWidth C))
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (fanSizesExp (2 * C) + 1))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (fanSizesExp (2 * C) + 1) := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (Nat.le_add_left 1 _)) ?_
  rw [hg, he]
  exact fanVary_slow_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hC hx hy d b b'

/-- **Parts of different scales**: the ladder is cut at the columns of `S`, strictly between those of `s` and `t`.  Between two neighbouring cuts the longer links lie in `[D, M D]` and the rungs are at most `M D`, where `D` belongs to the part.  The rungs at the cuts are light together against every tour.
Nothing is asked of the number of parts, or of the scales of two parts against each other. -/
theorem fanVary_cuts_ratio (H : RungsLadder I.known.G Finset.univ K c) (hxy : x < y) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (hS : ∀ p ∈ S, x < p ∧ p < y)
    (hp : ∀ u p, (u = x ∨ u ∈ S) → (p = y ∨ p ∈ S) → u < p → (∀ j ∈ S, ¬ (u < j ∧ j < p)) → ∃ D : ℝ, 0 < D ∧ (∀ j, u ≤ j → j < p → D ≤ fanVaryMax c I.known.lo j ∧ fanVaryMax c I.known.lo j ≤ M * D) ∧ ∀ j, u ≤ j → j ≤ p → rungsRung c I.known.lo j ≤ M * D)
    (hl : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 48 * 10 ^ fanSizesExp M * ∑ p ∈ S, rungsRung c I.known.lo p ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (fanSizesExp M + 1))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (fanSizesExp M + 1) := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (Nat.le_add_left 1 _)) ?_
  rw [hg, he] at hl ⊢
  have pos : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have r0 : ∀ p ∈ S, 0 ≤ rungsRung c I.known.lo p := fun p h => (pos _ _ (H.rung false (by have := hS p h; omega : p ≤ K))).le
  have all : S.filter (fun j => x < j) = S := Finset.filter_true_of_mem fun p h => (hS p h).1
  refine fanVary_cuts_plan (f := fun j => decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) (U := fun u => u = x ∨ u ∈ S) (F := fun u => 24 * ∑ p ∈ S.filter (fun j => u < j), rungsRung c I.known.lo p) H h1 h2 pos hM hxy hy (Or.inl rfl) (fun u hu huy => ?_) b b' fun Q hQ => ?_
  · by_cases hn : (S.filter fun j => u < j).Nonempty
    · obtain ⟨p, hp', hm⟩ := Finset.exists_min_image _ id hn
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp'
      obtain ⟨D, D0, d1, d2⟩ := hp u p hu (Or.inr p1) p2 fun j j1 j2 => by
        have : p ≤ j := hm j (Finset.mem_filter.2 ⟨j1, j2.1⟩)
        omega
      refine Or.inr ⟨p, p2, (hS p p1).2, Or.inr p1, ⟨D, D0, fanLight_sides d1 d2⟩, ?_⟩
      have a1 : insert p (S.filter fun j => p < j) ⊆ S.filter fun j => u < j := fun j hj => by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hp'
        · obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨j1, by omega⟩
      have a2 := Finset.sum_le_sum_of_subset_of_nonneg (f := rungsRung c I.known.lo) a1 fun j hj _ => r0 j (Finset.mem_filter.1 hj).1
      rw [Finset.sum_insert (by simp)] at a2
      linarith
    · obtain ⟨D, D0, d1, d2⟩ := hp u y hu (Or.inl rfl) huy fun j j1 j2 => hn ⟨j, Finset.mem_filter.2 ⟨j1, j2.1⟩⟩
      refine Or.inl ⟨⟨D, D0, fanLight_sides d1 d2⟩, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hn]; simp
  · have := hl Q hQ
    simp only [all]
    linarith

/-- **A few heavy changes, any others light**: `f j` is a side with the shorter link in gap `j`; `F` is a set of at most `m` columns.  The rungs at the changes of `f` outside `F` cost together at most `10^-(1218 m + 3704)` times every tour.
Nothing is asked of the longer links, of the rungs elsewhere, of the length, or of `s` and `t`. -/
theorem fanVary_few_ratio (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (F : Finset ℕ) {m : ℕ} (hF : F.card ≤ m) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hS : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ (1218 * m + 3704) * fanVaryRest c I.known.lo K f F ≤ walkWeight I.known.lo Q) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ (1218 * m + 3701))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (1218 * m + 3701) :=
  fanManyGates_rule h2 (fanLight_exp_lt (by omega)) (fanVary_few_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) F hF hs hS)

end Ratio

/-! ## Links that grow to the middle and then shrink -/

section Bell

/-- **Links `q ^ min(j, n - j)`, `q` near `1`**: rungs up to `C` times this size, shorter links of any size on any sides `f`, `s` and `t` any two nodes.  One gain for all `q` with `1 ≤ q` and `q ^ (2 N) ≤ 2`, `N = fanVaryWidth (2 C)`, and for all lengths `n`. -/
theorem fanVary_bell_slow {n C : ℕ} (hC : 1 ≤ C) {q θ : ℝ} {r σ : ℕ → ℝ} (hq : 1 ≤ q) (hq2 : q ^ (2 * fanVaryWidth (2 * C)) ≤ 2) (hr : ∀ i, 0 < r i ∧ r i ≤ C * q ^ min i (n - i)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (n - j))
    (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ (fanSizesExp (2 * (2 * C)) + 1))) J ≤ min θ 2 - 1 / 10 ^ (fanSizesExp (2 * (2 * C)) + 1) := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (fun i => (hr i).1) (α := fun j => if f j then q ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else q ^ min j (n - j)) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hmax : max x y ≤ n := max_le hx hy
  have L : ∀ j < n, fanVaryMax c I'.lo j = q ^ min j (n - j) := fun j hj => by
    unfold fanVaryMax
    rw [e2 j hj, e3 j hj]
    cases f j
    · simpa using (hσ j).2
    · simpa using (hσ j).2
  have N1 : 1 ≤ 2 * fanVaryWidth (2 * C) := by
    have : 0 < fanVaryWidth (2 * C) := Nat.mul_pos (by omega) (pow_pos (by norm_num) _)
    omega
  have d : FanVarySlow c I'.lo (min x y) (max x y) (2 * C) (fanVaryWidth (2 * C)) := by
    generalize fanVaryWidth (2 * C) = N at hq2 N1
    refine ⟨fun i j i1 i2 j1 j2 h h' => ?_, fun i j i1 i2 h => ?_⟩
    · rw [L i (by omega), L j (by omega)]
      calc q ^ min i (n - i) ≤ q ^ (2 * N + min j (n - j)) := pow_le_pow_right₀ hq (by omega)
        _ = q ^ (2 * N) * q ^ min j (n - j) := pow_add _ _ _
        _ ≤ 2 * q ^ min j (n - j) := mul_le_mul_of_nonneg_right hq2 (p _).le
    · rw [L i (by omega), e1 j (by omega)]
      have a1 : q ^ min j (n - j) ≤ 2 * q ^ min i (n - i) :=
        calc q ^ min j (n - j) ≤ q ^ (2 * N + min i (n - i)) := pow_le_pow_right₀ hq (by omega)
          _ = q ^ (2 * N) * q ^ min i (n - i) := pow_add _ _ _
          _ ≤ 2 * q ^ min i (n - i) := mul_le_mul_of_nonneg_right hq2 (p _).le
      have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
      push_cast
      linarith [(hr j).2]
  have := fanVary_slow_ratio (I := ⟨_, w, h'⟩) H hx hy b b' g1 g2 (by omega : 1 ≤ 2 * C) d (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- There is such a `q > 1` for every `C`. -/
theorem fanVary_bell_exists (N : ℕ) : ∃ q : ℝ, 1 < q ∧ q ^ (2 * N) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨2, by norm_num, by norm_num⟩
  · refine ⟨2 ^ ((1 : ℝ) / (2 * N : ℕ)), Real.one_lt_rpow (by norm_num) (by positivity), le_of_eq ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]

/-- A geometric sum up to the exponent `h - d`. -/
theorem fanVary_geometric {q : ℝ} (hq : 1 < q) (t d h : ℕ) : (∑ i ∈ Finset.range t, if i + d ≤ h then q ^ i else 0) * q ^ d ≤ q / (q - 1) * q ^ h := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have q1 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  by_cases hd : d ≤ h
  · have a1 : (∑ i ∈ Finset.range t, if i + d ≤ h then q ^ i else 0) ≤ ∑ i ∈ Finset.range (h - d + 1), q ^ i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (p i).le
      have := (Finset.mem_filter.1 hi).2
      exact Finset.mem_range.2 (by omega)
    have a2 := fanGrow_sum hq p (fun j => by rw [pow_succ]; exact (mul_comm _ _).le) (h - d)
    calc _ ≤ q / (q - 1) * q ^ (h - d) * q ^ d := mul_le_mul_of_nonneg_right (a1.trans a2) (p d).le
      _ = q / (q - 1) * q ^ h := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), zero_mul]
    exact mul_nonneg q1.le (p h).le

/-- Changes at distance at least `L` from each other: at most `2 k` of them lie in the columns with exponent above `h - k L`, where `h = n / 2`. -/
theorem fanVary_count {n L k : ℕ} (hL : 1 ≤ L) {P : ℕ → Prop} [DecidablePred P] (hP : ∀ i j, 0 < i → i < j → j < n → P i → P j → i + L ≤ j) :
    ((Finset.Ico 1 n).filter fun j => P j ∧ n / 2 < min j (n - j) + k * L).card ≤ 2 * k := by
  rw [← Finset.card_range (2 * k)]
  refine Finset.card_le_card_of_injOn (fun j => (j + k * L - n / 2 - 1) / L) (fun j hj => ?_) fun i hi j hj hij => ?_
  · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have h1 := Finset.mem_Ico.1 h1
    refine Finset.mem_coe.2 (Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_))
    have : 2 * k * L = k * L + k * L := by ring
    omega
  · obtain ⟨i1, i2, i3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have i1 := Finset.mem_Ico.1 i1
    have j1 := Finset.mem_Ico.1 j1
    dsimp only at hij
    have key : ∀ u v, u + L ≤ v → n / 2 < u + k * L → (u + k * L - n / 2 - 1) / L ≠ (v + k * L - n / 2 - 1) / L := fun u v h h' h0 => by
      have a1 : (u + k * L - n / 2 - 1 + L) / L ≤ (v + k * L - n / 2 - 1) / L := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ (by omega)] at a1
      omega
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j (hP i j (by omega) h j1.2 i2 j2) (by omega))
    · exact h
    · exact absurd hij.symm (key j i (hP j i (by omega) h i1.2 j2 i2) (by omega))

/-- **Links `q ^ min(j, n - j)`, any `q > 1`, changes far apart**: two changes of the short side are at least `L` columns apart, where `q ^ L ≥ 10 ^ 2438`; for `q ≥ 10 ^ 2438` this is no condition (`L = 1`).
The rungs lie between `q ^ min(i, n - i) / C` and `C q ^ min(i, n - i)`, the shorter links have any size; `s` and `t` are any two nodes.  One gain for all lengths; the exponent `E` depends on `q`, `C` and `L` only. -/
theorem fanVary_bell_apart {q C : ℝ} (hq : 1 < q) (hC : 1 ≤ C) {L : ℕ} (hL : 1 ≤ L) (hqL : 10 ^ 2438 ≤ q ^ L) : ∃ E : ℕ, ∀ (n : ℕ), 2 ≤ n → ∀ (θ : ℝ) (r σ : ℕ → ℝ), (∀ i, q ^ min i (n - i) / C ≤ r i ∧ r i ≤ C * q ^ min i (n - i)) →
    (∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (n - j)) → 5 / 3 ≤ θ → θ ≤ 2 → ∀ f : ℕ → Bool, (∀ i j, 0 < i → i < j → j < n → f (i - 1) ≠ f i → f (j - 1) ≠ f j → i + L ≤ j) → ∀ (b b' : Bool) (x y : ℕ), x ≤ n → y ≤ n → (b, x) ≠ (b', y) →
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ E)) J ≤ min θ 2 - 1 / 10 ^ E := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  have C0 : 0 < C := by linarith
  have q0 : 0 < q := by linarith
  have q1 : 0 < q / (q - 1) := div_pos q0 (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (10 ^ 3704 * (2 * C * (q / (q - 1))) * (q * C)) (by norm_num : (1 : ℝ) < 100)
  refine ⟨1218 * (2 * k) + 3701, fun n hn θ r σ hr hσ h1 h2 f hf b b' x y hx hy hne => ?_⟩
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (fun i => (div_pos (p _) C0).trans_le (hr i).1) (α := fun j => if f j then q ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else q ^ min j (n - j)) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have a1 : ∀ j < n, rungsSide c I'.lo (!f j) j = q ^ min j (n - j) := fun j hj => by
    cases h : f j
    · rw [Bool.not_false, e2 j hj]; simp [h]
    · rw [Bool.not_true, e3 j hj]; simp [h]
  have a2 : ∀ j < n, rungsSide c I'.lo (f j) j = σ j := fun j hj => by
    cases h : f j
    · rw [e3 j hj]; simp [h]
    · rw [e2 j hj]; simp [h]
  let F := (Finset.Ico 1 n).filter fun j => f (j - 1) ≠ f j ∧ n / 2 < min j (n - j) + k * L
  have hF : F.card ≤ 2 * k := fanVary_count hL hf
  obtain ⟨h, hh⟩ : ∃ h, n / 2 = h + 1 := ⟨n / 2 - 1, by omega⟩
  -- the light changes
  let g : ℕ → ℝ := fun i => if i + k * L ≤ n / 2 then q ^ i else 0
  have g0 : ∀ i, 0 ≤ g i := fun i => by
    by_cases h : i + k * L ≤ n / 2
    · exact (p i).le.trans_eq (ite_eq_left h).symm
    · exact (ite_eq_right h).symm.le
  have rest : fanVaryRest c I'.lo n f F ≤ 2 * C * ∑ i ∈ Finset.range (n + 1), g i := by
    have b1 : fanVaryRest c I'.lo n f F ≤ ∑ j ∈ Finset.range (n - 1), C * (g (j + 1) + g (n - (j + 1))) := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      have n0 : 0 ≤ C * (g (j + 1) + g (n - (j + 1))) := mul_nonneg C0.le (add_nonneg (g0 _) (g0 _))
      split_ifs with hc
      · obtain ⟨c1, c2⟩ := hc
        have c3 : min (j + 1) (n - (j + 1)) + k * L ≤ n / 2 := by
          by_contra h0
          exact c2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rwa [Nat.add_sub_cancel], by omega⟩)
        rw [e1 (j + 1) (by omega)]
        refine (hr (j + 1)).2.trans (mul_le_mul_of_nonneg_left ?_ C0.le)
        rcases le_total (j + 1) (n - (j + 1)) with h | h
        · rw [min_eq_left h] at c3 ⊢
          have : g (j + 1) = q ^ (j + 1) := ite_eq_left c3
          linarith [g0 (n - (j + 1))]
        · rw [min_eq_right h] at c3 ⊢
          have : g (n - (j + 1)) = q ^ (n - (j + 1)) := ite_eq_left c3
          linarith [g0 (j + 1)]
      · exact n0
    have b2 : ∑ j ∈ Finset.range (n - 1), (g (j + 1) + g (n - (j + 1))) ≤ ∑ j ∈ Finset.range (n + 1), (g j + g (n - j)) := by
      have c1 : ∑ j ∈ Finset.range (n - 1), (g (j + 1) + g (n - (j + 1))) ≤ ∑ j ∈ Finset.range n, (g (j + 1) + g (n - (j + 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => add_nonneg (g0 _) (g0 _)
      rw [Finset.sum_range_succ' (fun j => g j + g (n - j))]
      linarith [g0 0, g0 (n - 0)]
    have b3 : ∑ j ∈ Finset.range (n + 1), g (n - j) = ∑ j ∈ Finset.range (n + 1), g j := by
      have := Finset.sum_range_reflect g (n + 1)
      simpa using this
    rw [← Finset.mul_sum] at b1
    rw [Finset.sum_add_distrib (s := Finset.range (n + 1)), b3] at b2
    have := mul_le_mul_of_nonneg_left b2 C0.le
    linarith
  -- a tour is dear
  have tour : ∀ Q, ModesTour I'.G Finset.univ I'.s I'.t Q → q ^ (n / 2) / (q * C) ≤ walkWeight I'.lo Q := fun Q hQ => by
    have m0 : min (h + 1) (n - (h + 1)) = h + 1 := by omega
    have m1 : min h (n - h) = h := by omega
    have x1 : q ^ (h + 1) / (q * C) ≤ q ^ (h + 1) / C := div_le_div_of_nonneg_left (p _).le C0 (le_mul_of_one_le_left C0.le hq.le)
    have x2 : q ^ (h + 1) / (q * C) ≤ q ^ h := by
      rw [div_le_iff₀ (by positivity), pow_succ]
      nlinarith [p h, mul_pos (p h) q0]
    rw [hh]
    refine fanVary_pay (f := f) (h := h) H (fun a b hab => I'.lo_pos _ hab.1) ?_ ?_ ?_ ?_ hQ
    · omega
    · rw [e1 _ (by omega)]
      have := (hr (h + 1)).1
      rw [m0] at this
      exact x1.trans this
    · rw [a1 _ (by omega), m1]; exact x2
    · rw [a1 _ (by omega), m0]; exact x2.trans (pow_le_pow_right₀ hq.le (Nat.le_succ h))
  have := fanVary_few_ratio (I := ⟨_, w, h'⟩) (m := 2 * k) H f F hF (fun j hj => by
    change rungsSide c I'.lo (f j) j ≤ rungsSide c I'.lo (!f j) j
    rw [a1 j hj, a2 j hj]; exact (hσ j).2) (fun Q hQ => ?_) (h1.trans hv.ge) (hv.le.trans h2)
  · rwa [hv] at this
  · refine le_trans ?_ (tour Q hQ)
    change 10 ^ (1218 * (2 * k) + 3704) * fanVaryRest c I'.lo n f F ≤ _
    have G1 := fanVary_geometric hq (n + 1) (k * L) (n / 2)
    change (∑ i ∈ Finset.range (n + 1), g i) * q ^ (k * L) ≤ _ at G1
    generalize fanVaryRest c I'.lo n f F = R at rest
    generalize ∑ i ∈ Finset.range (n + 1), g i = S at rest G1
    have Y0 := p (n / 2)
    have Z0 := p (k * L)
    have Z1 : (10 : ℝ) ^ (2436 * k) * 100 ^ k ≤ q ^ (k * L) := by
      have b1 : ((10 : ℝ) ^ 2438) ^ k ≤ (q ^ L) ^ k := pow_le_pow_left₀ (by positivity) hqL k
      rw [← pow_mul q, mul_comm L k, show (2438 : ℕ) = 2436 + 2 from rfl, pow_add, mul_pow, ← pow_mul] at b1
      rwa [show (10 : ℝ) ^ 2 = 100 by norm_num] at b1
    rw [show 1218 * (2 * k) + 3704 = 2436 * k + 3704 by omega, pow_add, le_div_iff₀ (by positivity)]
    generalize q ^ (n / 2) = Y at G1 Y0 ⊢
    generalize q ^ (k * L) = Z at G1 Z0 Z1
    have A0 : (0 : ℝ) < 10 ^ (2436 * k) := by positivity
    have N0 : (0 : ℝ) < 10 ^ 3704 := by positivity
    generalize (10 : ℝ) ^ (2436 * k) = A at A0 Z1 ⊢
    generalize (10 : ℝ) ^ 3704 = N at N0 hk ⊢
    generalize q / (q - 1) = t at G1 q1 hk
    refine le_of_mul_le_mul_right ?_ Z0
    calc A * N * R * (q * C) * Z = A * N * (q * C) * Z * R := by ring
      _ ≤ A * N * (q * C) * Z * (2 * C * S) := mul_le_mul_of_nonneg_left rest (by positivity)
      _ = A * N * (q * C) * (2 * C) * (S * Z) := by ring
      _ ≤ A * N * (q * C) * (2 * C) * (t * Y) := mul_le_mul_of_nonneg_left G1 (by positivity)
      _ = A * Y * (N * (2 * C * t) * (q * C)) := by ring
      _ ≤ A * Y * 100 ^ k := mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ = Y * (A * 100 ^ k) := by ring
      _ ≤ Y * Z := mul_le_mul_of_nonneg_left Z1 Y0.le

end Bell

/-! ## Fast growing links, also for ratios of the estimates above `2` -/

section Fast

/-- **Links that grow by a large factor, `ϑ ≤ 4`** (item (2) of the task in part): the longer link of gap `j` costs `q ^ j`, `q ≥ 16000`; the last rung is at least the last long link, and the last short link at most `1 / 8000` of it.  One rule has ratio at most `8 / 5`.
Nothing is asked of the other rungs, the other shorter links, the sides, the length, or `s` and `t`.  The range contains `2 < ϑ < 941 / 251`. -/
theorem fanVary_fast {n : ℕ} {q θ : ℝ} {r σ : ℕ → ℝ} (hq : 16000 ≤ q) (hr : ∀ i, 0 < r i) (hrn : q ^ n ≤ r (n + 1)) (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ j) (hσn : 8000 * σ n ≤ q ^ n) (h1 : 1 ≤ θ) (h2 : θ ≤ 4) (f : ℕ → Bool) (b b' : Bool)
    {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = r i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else q ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then q ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves fanMiddleRule J ∧ ratio fanMiddleRule J ≤ 8 / 5 := by
  have p : ∀ j : ℕ, 0 < q ^ j := fun j => pow_pos (by linarith) j
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) hr (α := fun j => if f j then q ^ j else σ j) (β := fun j => if f j then σ j else q ^ j) (fun j => by
    split_ifs
    exacts [p _, (hσ j).1]) (fun j => by
    split_ifs
    exacts [(hσ j).1, p _]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have a1 : ∀ a, ∀ j < n + 1, rungsSide c I'.lo a j ≤ q ^ j := fun a j hj => by
    have := (hσ j).2
    cases a
    · rw [e3 j hj]; split_ifs <;> linarith
    · rw [e2 j hj]; split_ifs <;> linarith
  have a2 : rungsSide c I'.lo (f n) n = σ n := by
    cases h : f n
    · rw [e3 n (Nat.lt_succ_self n)]; simp [h]
    · rw [e2 n (Nat.lt_succ_self n)]; simp [h]
  have a3 : rungsSide c I'.lo (!f n) n = q ^ n := by
    cases h : f n
    · rw [Bool.not_false, e2 n (Nat.lt_succ_self n)]; simp [h]
    · rw [Bool.not_true, e3 n (Nat.lt_succ_self n)]; simp [h]
  -- the links before the last gap
  have a4 : ∀ m, 8000 * ∑ j ∈ Finset.range m, q ^ j ≤ q ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [p m]
  have a5 : ∀ a, ∑ j ∈ Finset.range n, rungsSide c I'.lo a j ≤ ∑ j ∈ Finset.range n, q ^ j := fun a => Finset.sum_le_sum fun j hj => a1 a j (by have := Finset.mem_range.1 hj; omega)
  have a6 : (Finset.range (n + 1)).erase n = Finset.range n := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
  have a7 := a4 n
  have a8 := a5 (f n)
  have a9 := a5 (!f n)
  have a10 := p n
  refine fanMiddle_gap_ratio (I := ⟨_, w, h'⟩) (S := q ^ n / 2000) H (Nat.lt_succ_self n) (f n) ?_ ?_ (Or.inr fun i i1 i2 => ?_) (hv.le.trans h2)
  · change ∑ j ∈ Finset.range (n + 1), rungsSide c I'.lo (f n) j + ∑ j ∈ (Finset.range (n + 1)).erase n, rungsSide c I'.lo (!f n) j ≤ _
    rw [a6, Finset.sum_range_succ, a2]
    linarith
  · change 2000 * (q ^ n / 2000) ≤ rungsSide c I'.lo (!f n) n
    rw [a3]; linarith
  · obtain rfl : i = n + 1 := by omega
    change 2000 * (q ^ n / 2000) ≤ rungsRung c I'.lo (n + 1)
    rw [e1 _ le_rfl]; linarith

end Fast

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
