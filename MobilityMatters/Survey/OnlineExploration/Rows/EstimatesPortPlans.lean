module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesClosedTours

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on rows of any length with three-link cuts next to each other, at any growth of the weights and any depth

Hub task #7581 (continues #7575, `EstimatesClosedTours`, and #7573, `EstimatesThreeRow`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

1. **One long row at the critical growth** (`port_long`, `PortRow.through`): `N` cuts with lower ends `≥ o` and upper ends `≤ t ≤ 201/100 o`; the inner cuts are pairs or have exactly three links, **in any order**; a round trip through an inner part
   costs at most `23/20 o` more than a walk (`L + g`), and its closed tours cost at least `3/10 o` more offline (`κ`).  On the way through, the robot gains `297/10000 o` in every cut (up to `6/25 o` once) against the bound for tours of `EstimatesClosedTours`, for `N ≥ 9` (the bounds on `κ'` and on the gain need `49/100 N - 4 ≥ 3/10` and `297/10000 N - 6/25 > 0`).  The row is a part again, with its own `L`, `g` and `κ`.
2. **Any depth** (`PortNest`, `port_nested`): `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000` on rows of such rows, mixed with rows as in `EstimatesThreeRow`, as long as the numbers fulfil the conditions in `PortNest`.
3. **Levels, without a condition on the growth** (`portPlans_levels`): rows of `m` boxes at every level, `m ≥ 1` any number, weights that grow by any factor `≥ 9/5` from level to level, inner cuts pairs or three links in any order, each link with its own lower end in
   `[o n, 1001/1000 o n]`.  `EstimatesThreeRow.threeRow_levels` needs `m ≤ 250` or a growth outside `(9/10 m, 11/10 (m + 1))`; for these cuts this condition is gone.  `portPlans_critical` is the case `o n = m ^ (n + 1)` with all inner cuts of exactly three links.
4. **No family of these instances, or of those of `EstimatesThreeRow`, proves row E2 at `ϑ = 2`** (`portPlans_no_family`).

**Not reached**: long rows at the critical growth in which **inner cuts have all four links**; rows of different lengths or cuts of different weights in one level (there the conditions of `PortNest` must be checked by hand); item (3), one-sided cuts.

## Why it works

*Offline.*  `portCost … n y` is the least cost to arrive at port `y` of part `n`, if a part costs `Y`, and `κ` more when it is left at the port where it was entered.  It never exceeds `closedWalk` (`PortRow.arrive_le_walk`; `back_le_walk` from the other end).
A cut that is passed three times is never cheaper than one passage and `κ`.  With `κ = 3/10 o` this bound is at most `51/100 o` per cut above the least links (`PortRow.walk_le`), so closed tours keep a gap of `49/100 o` per cut, which the next level needs.

*Online.*  At most four cuts gain a fixed share of `o` (`PortRow.window`).  The robot uses only the links it sees, never the offline costs:
* `dear`: if all links at its port weigh `6/5 o` or more, it walks through the part and gains.
* `poor`: at the port with one link of a three-link cut, it walks through the part, goes to the port that both ports reach, and walks again.  The offline walk then either pays `κ`, or has used a link as dear as the robot's.
* `pass`: before a three-link cut it goes to the port that has one link there; if only a dear link leads to that port, two walks gain (`far`).
* `pairs`: between two pairs it walks, makes a round trip if the next link is cheap, and walks.

*Levels* (`PortInv`, `port_light_step`, `port_long_step`).  Parts that are cheap to come back through, or whose walks gain `27/1000 o`, use the row theorem of `EstimatesThreeRow`; all others use `port_long`.  The gap `κ` is there when it is needed, since a row whose tours have
no gap yet has a gain of `1/10 o`.

## Program, not a Lean proof

Model of #7568 (`ω = 1`, a round trip costs `1` more than a walk, online and offline), but the way through and the way there and back are played as two separate games; the program of #7575 played them together, which does not bound the two gains.  For all words, by closing the
set of value vectors under all kinds of cuts: the way through alone gains at least `2/5` per cut for three-link cuts, `1/3` for pairs and three-link cuts (links `1, 5/4, …, 2`), and still `1/8` if coming back costs only `1/4` offline.  With full cuts the way through may gain
nothing, but both gains together are at least `1/2` (links `1, 3/2, 2`).  With one-sided cuts the sum can be negative (`-1` for two one-sided cuts in turn), so this accounting does not reach item (3).

## Status

| source | Lean | status |
|---|---|---|
| (none) the costs at the ports never exceed the bound for tours | `port_route`, `port_walk_route`, `PortRow.arrive_le_walk`, `PortRow.back_le_walk` | PROVED (hypotheses: `PortRow`, `MissFrame`, weights in the intervals, `κ ≤ 99/100 o`) |
| (none) the bound for tours is at most `∑ κ + 21/100 N o` above the least links | `PortRow.walk_le` | PROVED (hypotheses: `PortRow`, weights in the intervals) |
| (none) item (1), online: a fixed gain in every four cuts, any length | `PortRow.window`, `PortRow.reach`, `PortRow.through` | PROVED (hypothesis: `PortRow`, that is plans for the parts, `2 o ≤ t ≤ 201/100 o`, inner cuts pairs or three links, `L + g ≤ 23/20 o` and `κ ≥ 3/10 o` for the inner parts) |
| (none) the same for rows whose ends need not be single nodes, to any target | `PortRow.core`, `PortCore.window`, `PortCore.reach`, `PortCore.through` | PROVED (hypotheses: `PortCore`, that is `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`, inner cuts pairs or three links, `0 ≤ κ i`, `L + g ≤ 23/20 o` and `κ ≥ 3/10 o` for inner parts; `reach` and `through` also `ThreeRowStop`; `window` the next four parts; `core`: `PortRow`) |
| (none) item (1): the row is a part again, for any length | `port_long` | PROVED (hypotheses: `ThreeLayout`, the parts are `PortPart`, the bounds above, `κ ≥ 0` at both ends, and the bounds on the new numbers `g'`, `L'`, `κ'`) |
| (none) rows with the least-link bound, with the gap of their closed tours | `port_light` | PROVED (hypotheses: as in `ThreePart.row`, `κ ≥ -d` for all parts, and the bounds on `κ'`) |
| (none) both halves for nested rows; ratio at most `2 - 1/10000` | `PortNest.part`, `PortChain.plan`, `port_nested` | PROVED (hypothesis: `PortNest`, or an instance that is `PortNested`) |
| (none) the numbers from level to level | `port_light_step`, `port_long_step`, `portLevels_good` | PROVED (hypotheses: `m ≥ 251`, `PortInv`; for the levels `o 0 ≥ 9/5` and `o (n + 1) ≥ 9/5 o n`) |
| (none) items (1) and (2) for levels with one row length `m` | `portPlans_levels` | PROVED (hypotheses: `m ≥ 1`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `PortLevels`) |
| (none) all inner cuts with exactly three links, at the critical growth, at every depth | `portPlans_critical` | PROVED (hypothesis: `m ≥ 2`; there are such cuts from `m = 2` on, and neighbouring ones from `m = 3` on) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `portPlans_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) long rows at the critical growth with full inner cuts; levels with rows of different lengths | none | NOT STATED |
| (none) item (3): one-sided cuts next to each other, to a pair, or to a heavier cut | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours

/-! ## The offline cost at each port -/

section Cost

/-- The least cost to reach a port of the next part: `a` and `a'` are the costs at the two ports of this part, `u` and `v` the links from them.  The part costs `z`, and `κ` more if the tour leaves it at the port where it came in. -/
noncomputable def portNext (κ z a a' u v : ℝ) : ℝ := min (min a' (a + κ) + z + u) (min a (a' + κ) + z + v)

theorem port_next_comm (κ z a a' u v : ℝ) : portNext κ z a a' u v = portNext κ z a' a v u := min_comm _ _

theorem port_le_next {κ z a a' u v l : ℝ} (h1 : l ≤ a' + z + u) (h2 : l ≤ a + κ + z + u) (h3 : l ≤ a + z + v) (h4 : l ≤ a' + κ + z + v) : l ≤ portNext κ z a a' u v := by
  unfold portNext
  refine le_min ?_ ?_
  · rcases min_choice a' (a + κ) with e | e <;> rw [e] <;> assumption
  · rcases min_choice a (a' + κ) with e | e <;> rw [e] <;> assumption

/-- **The least offline cost to arrive at port `y` of part `n`** (`true` is the port `q`).  `W i x y` is the link from port `x` to port `y` in cut `i`. -/
noncomputable def portCost (κ z : ℕ → ℝ) (W : ℕ → Bool → Bool → ℝ) : ℕ → Bool → ℝ
  | 0, _ => 0
  | n + 1, y => portNext (κ n) (z n) (portCost κ z W n false) (portCost κ z W n true) (W n false y) (W n true y)

/-- The least cost to arrive at part `n`. -/
noncomputable def portMin (κ z : ℕ → ℝ) (W : ℕ → Bool → Bool → ℝ) (n : ℕ) : ℝ := min (portCost κ z W n false) (portCost κ z W n true)

variable {κ z : ℕ → ℝ} {W : ℕ → Bool → Bool → ℝ} {n N : ℕ}

theorem port_cost_next (x y : Bool) : portCost κ z W (n + 1) y = portNext (κ n) (z n) (portCost κ z W n x) (portCost κ z W n !x) (W n x y) (W n (!x) y) := by
  cases x
  · rfl
  · exact port_next_comm _ _ _ _ _ _

theorem port_min_le (y : Bool) : portMin κ z W n ≤ portCost κ z W n y := by
  cases y
  exacts [min_le_left _ _, min_le_right _ _]

theorem port_le_min {l : ℝ} (y : Bool) (h : l ≤ portCost κ z W n y) (h' : l ≤ portCost κ z W n !y) : l ≤ portMin κ z W n := by
  cases y
  exacts [le_min h h', le_min h' h]

/-- Leave part `n` at port `x`. -/
theorem port_cost_le (x y : Bool) : portCost κ z W (n + 1) y ≤ min (portCost κ z W n !x) (portCost κ z W n x + κ n) + z n + W n x y := by
  rw [port_cost_next x y]; exact min_le_left _ _

/-- **A lower bound for the next port**, from the least cost `portMin` only. -/
theorem port_cost_ge {l : ℝ} (hκ : 0 ≤ κ n) (x y : Bool) (h1 : l ≤ portMin κ z W n + z n + W n x y) (h2 : l ≤ portMin κ z W n + z n + W n (!x) y) : l ≤ portCost κ z W (n + 1) y := by
  rw [port_cost_next x y]
  have := port_min_le (κ := κ) (z := z) (W := W) (n := n) x
  have := port_min_le (κ := κ) (z := z) (W := W) (n := n) !x
  exact port_le_next (by linarith) (by linarith) (by linarith) (by linarith)

theorem port_min_ge {l : ℝ} (hκ : 0 ≤ κ n) (h : ∀ x y, l ≤ portMin κ z W n + z n + W n x y) : l ≤ portMin κ z W (n + 1) :=
  port_le_min false (port_cost_ge hκ false _ (h _ _) (h _ _)) (port_cost_ge hκ false _ (h _ _) (h _ _))

/-- **Every offline way costs at least `portMin`.**  `e i` says how cut `i` is passed: once, from port to port, or more often (`none`), at the price of three links.  A part costs `κ` more if it is entered and left at one port. -/
theorem port_route {o t : ℝ} {e : ℕ → Option (Bool × Bool)} {c K : ℕ → ℝ} (hκ : ∀ i ≤ N, 0 ≤ κ i ∧ t + κ i ≤ 3 * o) (hz : ∀ i ≤ N, z i ≤ c i)
    (hc : ∀ i, i + 1 ≤ N → ∀ x y x' y', e i = some (x, y) → e (i + 1) = some (x', y') → y = x' → z (i + 1) + κ (i + 1) ≤ c (i + 1))
    (hK : ∀ i < N, ∀ x y, e i = some (x, y) → W i x y ≤ K i) (hK' : ∀ i < N, e i = none → 3 * o ≤ K i) (hW : ∀ i < N, ∀ y, ∃ x, W i x y ≤ t) :
    ∀ n ≤ N, ∀ y, (∀ i x' y', n = i + 1 → e i = some (x', y') → y = y') → portCost κ z W n y ≤ ∑ i ∈ Finset.range n, (c i + K i)
  | 0, _, y, _ => by simp [portCost]
  | n + 1, hn, y, hy => by
    have ih := port_route hκ hz hc hK hK' hW n (by omega)
    obtain ⟨k0, k1⟩ := hκ n (by omega)
    have z1 := hz n (by omega)
    rw [Finset.sum_range_succ]
    rcases he : e n with _ | ⟨x, y'⟩
    · obtain ⟨x, hx⟩ := hW n (by omega) y
      have k3 := hK' n (by omega) he
      obtain ⟨y0, hy0⟩ : ∃ y0, portCost κ z W n y0 ≤ ∑ i ∈ Finset.range n, (c i + K i) := by
        rcases n with _ | n
        · exact ⟨false, ih false fun i _ _ h => by omega⟩
        · rcases he' : e n with _ | ⟨x1, y1⟩
          · exact ⟨false, ih false fun i _ _ h h' => by obtain rfl : n = i := by omega
                                                        rw [he'] at h'; cases h'⟩
          · exact ⟨y1, ih y1 fun i _ _ h h' => by obtain rfl : n = i := by omega
                                                  rw [he'] at h'; cases h'; rfl⟩
      have h := port_cost_le (κ := κ) (z := z) (W := W) (n := n) x y
      have m1 := min_le_left (portCost κ z W n !x) (portCost κ z W n x + κ n)
      have m2 := min_le_right (portCost κ z W n !x) (portCost κ z W n x + κ n)
      have : y0 = x ∨ y0 = !x := by cases x <;> cases y0 <;> simp
      rcases this with rfl | rfl <;> linarith
    · obtain rfl := hy n x y' rfl he
      have k3 := hK n (by omega) x y he
      have h := port_cost_le (κ := κ) (z := z) (W := W) (n := n) x y
      have m1 := min_le_left (portCost κ z W n !x) (portCost κ z W n x + κ n)
      have m2 := min_le_right (portCost κ z W n !x) (portCost κ z W n x + κ n)
      rcases n with _ | n
      · simp only [portCost] at m1 h ⊢
        simp only [Finset.range_zero, Finset.sum_empty] at *
        linarith
      · by_cases hh : ∃ x1, e n = some (x1, x)
        · obtain ⟨x1, hh⟩ := hh
          have := hc n (by omega) _ _ _ _ hh he rfl
          have := ih x fun i _ _ h h' => by obtain rfl : n = i := by omega
                                            rw [hh] at h'; cases h'; rfl
          linarith
        · have := ih (!x) fun i x2 y2 h h' => by
            obtain rfl : n = i := by omega
            by_contra hne
            exact hh ⟨x2, by rw [h']; cases x <;> cases y2 <;> simp_all⟩
          linarith

end Cost

/-! ## The robot on the way from end to end -/

section Online

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H : ℝ} {i : ℕ} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {C : (Sym2 V → ℝ) → ℝ} {x y : Bool}

/-- The link from port `x` to port `y` in cut `i`; a missing link counts `4 o`. -/
noncomputable def portWeight (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (w : Sym2 V → ℝ) (i : ℕ) (x y : Bool) : ℝ := missWeight G (4 * o) w s(closedPort p q i x, closedPort p q (i + 1) y)

/-- Cut `i` has the link from port `x` to port `y`. -/
def PortLink (G : SimpleGraph V) (p q : ℕ → V) (i : ℕ) (x y : Bool) : Prop := G.Adj (closedPort p q i x) (closedPort p q (i + 1) y)

theorem port_pair (p q : ℕ → V) (i : ℕ) (x : Bool) : GrowthPair p q i (closedPort p q i x) (closedPort p q i !x) := by
  cases x
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

theorem port_name {a a' : V} (h : GrowthPair p q i a a') : ∃ x, a = closedPort p q i x ∧ a' = closedPort p q i !x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]

theorem port_three (h : MissCut G p q i .three) : ∃ x y, PortLink G p q i x y ∧ PortLink G p q i x (!y) ∧ PortLink G p q i (!x) y ∧ ¬ PortLink G p q i (!x) !y := by
  obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨x, rfl, rfl⟩ := port_name h1
  obtain ⟨y, rfl, rfl⟩ := port_name h2
  exact ⟨x, y, h3, h4, h5, h6⟩

theorem port_two_links (h : MissCut G p q i .pair) : ∃ x y, PortLink G p q i x y ∧ PortLink G p q i (!x) (!y) ∧ ¬ PortLink G p q i x (!y) ∧ ¬ PortLink G p q i (!x) y := by
  obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨x, rfl, rfl⟩ := port_name h1
  obtain ⟨y, rfl, rfl⟩ := port_name h2
  exact ⟨x, y, h3, h4, h5, h6⟩

theorem port_weight_link (h : PortLink G p q i x y) : portWeight G p q o w i x y = w s(closedPort p q i x, closedPort p q (i + 1) y) := missWeight_adj h
theorem port_weight_not (h : ¬ PortLink G p q i x y) : portWeight G p q o w i x y = 4 * o := missWeight_not h

/-- **A row whose inner cuts are pairs or have three links**, online: `ThreeRowRun` with one lower end `o` for all cuts and upper ends up to `t ≤ 201/100 o`.  A round trip through an inner part costs at most `23/20 o` more than a walk,
and offline it costs at least `κ ≥ 3/10 o` more than a walk. -/
structure PortRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L g κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  row : ThreeRowRun G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H
  up : t ≤ 201 / 100 * o
  kap : ∀ i ≤ N, 0 ≤ κ i
  loop : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i
  kind : ∀ i, 0 < i → i + 1 < N → k i = .pair ∨ k i = .three

/-- As `PortRow`, for rows whose ends need not be single nodes (`ThreeRowCore`). -/
structure PortCore (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L g κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  row : ThreeRowCore G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H
  up : t ≤ 201 / 100 * o
  kap : ∀ i < N, 0 ≤ κ i
  loop : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i
  kind : ∀ i, 0 < i → i + 1 < N → k i = .pair ∨ k i = .three

/-- The least offline cost to arrive at part `i`. -/
noncomputable def portArrive (G : SimpleGraph V) (p q : ℕ → V) (κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (w : Sym2 V → ℝ) (i : ℕ) : ℝ := portMin κ (fun j => Z j w) (portWeight G p q o w) i

/-- What the walks through the parts from `i` on gain. -/
noncomputable def portPaid (N : ℕ) (A g : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i (N + 1), (A j / 5000 + g j)

theorem port_paid_succ (hN : i ≤ N) : portPaid N A g i = A i / 5000 + g i + portPaid N A g (i + 1) := Finset.sum_eq_sum_Ico_succ_bot (by omega) _

/-- What is still to be paid from part `i` on, if the robot gains `Γ` more than its walks through the parts. -/
noncomputable def portRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A g κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (i : ℕ) (Γ : ℝ) (w : Sym2 V → ℝ) : ℝ :=
  2 * (portArrive G p q κ Z o w N + Z N w - portArrive G p q κ Z o w i) - portPaid N A g i - Γ

/-- **From both ports of part `i` the robot can go to the end and gain `Γ`.** -/
def PortReach [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (i : ℕ) (Γ : ℝ) : Prop :=
  ∀ x, GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ)

/-- `PortReach` with any target `e`. -/
def PortTo [DecidableEq V] (e : V) (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g κ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (i : ℕ) (Γ : ℝ) : Prop :=
  ∀ x, GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) e ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ)

/-- What the robot gains from the inner part `i` on, in a row of `N` cuts. -/
noncomputable def portGain (N : ℕ) (o : ℝ) (i : ℕ) : ℝ := (3 / 100 * ((N : ℝ) - i) - 1 / 5) * o

/-- All weights at port `x` of part `i` are known. -/
def PortSeen (p q : ℕ → V) (i : ℕ) (x : Bool) (ν w : Sym2 V → ℝ) : Prop := ∀ e, closedPort p q i x ∈ e → w e = ν e

namespace PortCore

variable (R : PortCore G B lo hi N S p q A L g κ Z o t k H)

include R

theorem weight (hN : i < N) (hw : GrowthOk G B lo hi w) (x y : Bool) : o ≤ portWeight G p q o w i x y ∧ (PortLink G p q i x y → portWeight G p q o w i x y ≤ t) := by
  have o0 := R.row.pos i hN
  by_cases h : PortLink G p q i x y
  · rw [port_weight_link h]
    have := R.row.lim hN hw (port_pair p q i x).left (port_pair p q (i + 1) y).left h
    exact ⟨this.1, fun _ => this.2⟩
  · rw [port_weight_not h]
    exact ⟨by linarith, fun c => absurd c h⟩

theorem start (hN : i < N) (x : Bool) : ∃ y, PortLink G p q i x y := by
  obtain ⟨b, h1, h2⟩ := R.row.start i hN _ (port_pair p q i x).left
  rcases h1 with rfl | rfl
  exacts [⟨false, h2⟩, ⟨true, h2⟩]

/-- **The least link at a port**, for weights that are known there. -/
theorem least (hN : i < N) (x : Bool) (ν : Sym2 V → ℝ) : ∃ y, PortLink G p q i x y ∧
    ∀ w, GrowthOk G B lo hi w → PortSeen p q i x ν w → ∀ y', w s(closedPort p q i x, closedPort p q (i + 1) y) ≤ portWeight G p q o w i x y' := by
  have o0 := R.row.pos i hN
  have big : ∀ {y y'}, PortLink G p q i x y → ¬ PortLink G p q i x y' → ∀ w, GrowthOk G B lo hi w → w s(closedPort p q i x, closedPort p q (i + 1) y) ≤ portWeight G p q o w i x y' := fun {y y'} h h' w hw => by
    rw [port_weight_not h', ← port_weight_link (o := o) (w := w) h]
    have := (R.weight hN hw x y).2 h
    have := R.up
    linarith
  obtain ⟨y, hy⟩ := R.start hN x
  by_cases h' : PortLink G p q i x !y
  · rcases le_total (ν s(closedPort p q i x, closedPort p q (i + 1) y)) (ν s(closedPort p q i x, closedPort p q (i + 1) !y)) with c | c
    · refine ⟨y, hy, fun w _ hs y' => ?_⟩
      rw [← hs _ (Sym2.mem_mk_left _ _), ← hs _ (Sym2.mem_mk_left _ _)] at c
      have : y' = y ∨ y' = !y := by cases y <;> cases y' <;> simp
      rcases this with rfl | rfl
      · rw [port_weight_link hy]
      · rw [port_weight_link h']; exact c
    · refine ⟨!y, h', fun w _ hs y' => ?_⟩
      rw [← hs _ (Sym2.mem_mk_left _ _), ← hs _ (Sym2.mem_mk_left _ _)] at c
      have : y' = y ∨ y' = !y := by cases y <;> cases y' <;> simp
      rcases this with rfl | rfl
      · rw [port_weight_link hy]; exact c
      · rw [port_weight_link h']
  · refine ⟨y, hy, fun w hw hs y' => ?_⟩
    by_cases hh : PortLink G p q i x y'
    · have : y' = y ∨ y' = !y := by cases y <;> cases y' <;> simp
      rcases this with rfl | rfl
      · rw [port_weight_link hy]
      · exact absurd hh h'
    · exact big hy hh w hw

theorem arrive_mono (hN : i < N) (hw : GrowthOk G B lo hi w) : portArrive G p q κ Z o w i + Z i w + o ≤ portArrive G p q κ Z o w (i + 1) :=
  port_min_ge (R.kap i hN) fun x y => by have := (R.weight hN hw x y).1; unfold portArrive; linarith

variable [DecidableEq V] {e₁ : V}

theorem look (hN : i ≤ N) (h : ∀ ν, GrowthPlan G B (fun w => Kn w ∧ PortSeen p q i x ν w) (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) C) :
    GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) C := growth_look (R.row.mem i hN _ (port_pair p q i x).left) h

/-- **Walk through part `i`, look, and cross to a port `y`.** -/
theorem walk (hN : i < N) (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (h : ∀ ν, ∃ y C', PortLink G p q i (!x) y ∧ GrowthPlan G B (fun w => Kn w ∧ PortSeen p q i (!x) ν w) (closedPort p q (i + 1) y) e₁ ((Finset.Icc (i + 1) N).biUnion S) C' ∧
      ∀ w, Kn w → PortSeen p q i (!x) ν w → 2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) y) + C' w ≤ C w) :
    GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) C := by
  refine ((R.row.walk hN (port_pair p q i x)).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover hN S hv
  obtain ⟨y, C', h1, h2, h3⟩ := h ν
  refine growth_cross (R.row.link hN (port_pair p q i x).right (port_pair p q (i + 1) y).left h1) fun _ => ?_
  exact h2.mono (fun _ h => h.1) subset_rfl fun w hw => by linarith [h3 w hw.1.1 hw.1.2]

/-- **A round trip through part `i`, then cross to a port `y`.** -/
theorem round (hN : i < N) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) {C' : (Sym2 V → ℝ) → ℝ} (h1 : PortLink G p q i x y) (h2 : GrowthPlan G B Kn (closedPort p q (i + 1) y) e₁ ((Finset.Icc (i + 1) N).biUnion S) C')
    (h3 : ∀ w, Kn w → 2 * Z i w - A i / 5000 + L i + w s(closedPort p q i x, closedPort p q (i + 1) y) + C' w ≤ C w) :
    GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) C := by
  refine ((R.row.round hN (port_pair p q i x)).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover hN S hv
  refine growth_cross (R.row.link hN (port_pair p q i x).left (port_pair p q (i + 1) y).left h1) fun _ => ?_
  exact h2.mono (fun _ h => h.1.1) subset_rfl fun w hw => by linarith [h3 w hw.1.1]

omit R in
/-- At the end only the last part is left. -/
theorem stop (F₀ : ThreeRowStop G B lo hi N S p q A g Z e₁) : PortTo e₁ G B lo hi N S p q A g κ Z o N 0 := fun x => by
  refine (F₀ _ (port_pair p q N x).left).mono (fun _ h => h) (by simp) fun w _ => ?_
  unfold portRest portPaid
  simp; linarith

/-- **One cut, whatever its kind**: a walk, then the least link; at most `t - 2 o` is lost. -/
theorem step (hN : i < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ - (t - 2 * o)) (F : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 1) Γ) : PortTo e₁ G B lo hi N S p q A g κ Z o i Γ' := fun x => by
  refine R.walk hN (fun _ h => h) fun ν => ?_
  obtain ⟨y, hy⟩ := R.start hN !x
  refine ⟨y, _, hy, (F y).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl, fun w hw _ => ?_⟩
  have h1 := R.arrive_mono hN hw
  have h2 := (R.weight hN hw (!x) y).2 hy
  rw [port_weight_link hy] at h2
  unfold portRest
  rw [port_paid_succ hN.le]
  linarith

/-- **All links at the port are dear**: a walk gains. -/
theorem dear (hN : i < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ + 39 / 100 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (hd : ∀ w, Kn w → ∀ y, 6 / 5 * o ≤ portWeight G p q o w i x y)
    (F : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 1) Γ) : GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') := by
  refine R.walk hN hK fun ν => ?_
  obtain ⟨y, hy, hl⟩ := R.least hN (!x) ν
  refine ⟨y, _, hy, (F y).mono (fun w h => hK w h.1) subset_rfl fun _ _ => le_rfl, fun w hk hs => ?_⟩
  have hw := hK w hk
  have l := hl w hw hs
  have h2 := R.weight hN hw (!x) y
  have h3 := h2.2 hy
  have h4 := h2.1
  rw [port_weight_link hy] at h3 h4
  have up := R.up
  have m : portArrive G p q κ Z o w i + Z i w + min (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y)) ≤ portArrive G p q κ Z o w (i + 1) := by
    refine port_le_min false (port_cost_ge (R.kap i hN) x _ ?_ ?_) (port_cost_ge (R.kap i hN) x _ ?_ ?_) <;> unfold portArrive
    · linarith [hd w hk false, min_le_left (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y))]
    · linarith [l false, min_le_right (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y))]
    · linarith [hd w hk !false, min_le_left (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y))]
    · linarith [l !false, min_le_right (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y))]
  unfold portRest
  rw [port_paid_succ hN.le]
  rcases min_choice (6 / 5 * o) (w s(closedPort p q i !x, closedPort p q (i + 1) y)) with e | e <;> rw [e] at m <;> linarith

omit [DecidableEq V] R in
/-- The least cost to arrive at part `i` is at most that at each port. -/
theorem arrive_le (y : Bool) : portArrive G p q κ Z o w i ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y := port_min_le y

omit [DecidableEq V] in
theorem cost_ge (hN : i < N) (x y : Bool) {l : ℝ} (h1 : l ≤ portArrive G p q κ Z o w i + Z i w + portWeight G p q o w i x y) (h2 : l ≤ portArrive G p q κ Z o w i + Z i w + portWeight G p q o w i (!x) y) :
    l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) (i + 1) y := port_cost_ge (R.kap i hN) x y h1 h2

omit [DecidableEq V] R in
/-- **Two cuts at once**: a lower bound from the costs at both ports of the part between them. -/
theorem arrive_ge (y : Bool) {l α β : ℝ} (ha : ∀ y', α ≤ portWeight G p q o w i y y') (hb : ∀ y', β ≤ portWeight G p q o w i (!y) y')
    (h1 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i (!y) + Z i w + α) (h2 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y + κ i + Z i w + α)
    (h3 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y + Z i w + β) (h4 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i (!y) + κ i + Z i w + β) :
    l ≤ portArrive G p q κ Z o w (i + 1) := by
  refine port_le_min false ?_ ?_ <;> rw [port_cost_next y]
  · exact port_le_next (by linarith [ha false]) (by linarith [ha false]) (by linarith [hb false]) (by linarith [hb false])
  · exact port_le_next (by linarith [ha !false]) (by linarith [ha !false]) (by linarith [hb !false]) (by linarith [hb !false])

/-- **From a port with one link of a three-link cut**, whatever the next cut is: a walk, on to the port that both ports reach (if it is not much dearer), and a second walk. -/
theorem poor (hN : i + 1 < N) {Γ₁ Γ₂ Γ' : ℝ} (hΓ₁ : Γ' ≤ Γ₁ + 12 / 25 * o) (hΓ₂ : Γ' ≤ Γ₂ + 12 / 25 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (h2 : PortLink G p q i (!x) y) (h3 : PortLink G p q i (!x) !y) (h4 : ¬ PortLink G p q i x !y)
    (F₁ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 1) Γ₁) (F₂ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 2) Γ₂) :
    GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') := by
  have hi : i < N := by omega
  have o0 : 0 < o := R.row.pos i hi
  have up := R.up
  have kp := (R.loop (i + 1) (by omega) hN).2
  refine R.walk hi hK fun ν => ?_
  by_cases c : ν s(closedPort p q i !x, closedPort p q (i + 1) y) ≤ ν s(closedPort p q i !x, closedPort p q (i + 1) !y) + o / 2
  · refine ⟨y, fun w => portRest G N p q A g κ Z o i Γ' w - (2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) y)), h2, ?_, fun w _ _ => by linarith⟩
    refine R.walk hN (fun w h => hK w h.1) fun ν₂ => ?_
    obtain ⟨y₂, hy, hl⟩ := R.least hN (!y) ν₂
    refine ⟨y₂, _, hy, (F₂ y₂).mono (fun w h => hK w h.1.1) subset_rfl fun _ _ => le_rfl, fun w hk hs => ?_⟩
    obtain ⟨hk, hν⟩ := hk
    have hw := hK w hk
    rw [← hν _ (Sym2.mem_mk_left _ _), ← hν _ (Sym2.mem_mk_left _ _)] at c
    have l := hl w hw hs
    have a1 := R.weight hi hw (!x) y
    have a2 := R.weight hi hw (!x) !y
    have a3 := R.weight hN hw (!y) y₂
    have a4 := (R.weight hi hw x y).1
    have b1 := a1.2 h2
    have b2 := a2.2 h3
    have b3 := a3.2 hy
    have d1 := R.cost_ge (w := w) hi x y (l := portArrive G p q κ Z o w i + Z i w + o) (by linarith) (by linarith [a1.1])
    have d2 := R.cost_ge (w := w) hi x (!y) (l := portArrive G p q κ Z o w i + Z i w + portWeight G p q o w i (!x) !y) (by rw [port_weight_not h4]; linarith) le_rfl
    have a5 := a2.1
    have a6 := a3.1
    rw [port_weight_link h2] at b1
    rw [port_weight_link h3] at d2 b2 a5
    rw [port_weight_link hy] at b3 a6
    have key := arrive_ge (κ := κ) (Z := Z) (w := w) (G := G) (p := p) (q := q) (o := o) (i := i + 1) y (α := o) (β := w s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) y₂))
      (l := portArrive G p q κ Z o w i + Z i w + Z (i + 1) w + (w s(closedPort p q i !x, closedPort p q (i + 1) y) + w s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) y₂) + 12 / 25 * o) / 2)
      (fun y' => (R.weight hN hw y y').1) l (by linarith) (by linarith) (by linarith) (by linarith)
    unfold portRest
    rw [port_paid_succ hi.le, port_paid_succ hN.le]
    linarith
  · refine ⟨!y, _, h3, (F₁ !y).mono (fun w h => hK w h.1) subset_rfl fun _ _ => le_rfl, fun w hk hν => ?_⟩
    have hw := hK w hk
    rw [← hν _ (Sym2.mem_mk_left _ _), ← hν _ (Sym2.mem_mk_left _ _)] at c
    have m := R.arrive_mono hi hw
    have b1 := (R.weight hi hw (!x) y).2 h2
    rw [port_weight_link h2] at b1
    unfold portRest
    rw [port_paid_succ hi.le]
    linarith

/-- **The only link to a port is dear**: two walks, first to the other port. -/
theorem far (hN : i + 1 < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ + 3 / 8 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (h1 : PortLink G p q i (!x) !y) (h2 : ¬ PortLink G p q i (!x) y)
    (hd : ∀ w, Kn w → 6 / 5 * o ≤ portWeight G p q o w i x y) (F : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 2) Γ) :
    GrowthPlan G B Kn (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') := by
  have hi : i < N := by omega
  have o0 : 0 < o := R.row.pos i hi
  have up := R.up
  have kp := (R.loop (i + 1) (by omega) hN).2
  refine R.walk hi hK fun ν => ?_
  refine ⟨!y, fun w => portRest G N p q A g κ Z o i Γ' w - (2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) !y)), h1, ?_, fun w _ _ => by linarith⟩
  refine R.walk hN (fun w h => hK w h.1) fun ν₂ => ?_
  obtain ⟨y₂, hy, hl⟩ := R.least hN (!!y) ν₂
  refine ⟨y₂, _, hy, (F y₂).mono (fun w h => hK w h.1.1) subset_rfl fun _ _ => le_rfl, fun w hk hs => ?_⟩
  obtain ⟨hk, -⟩ := hk
  have hw := hK w hk
  have l := hl w hw hs
  have b1 := (R.weight hi hw (!x) !y).2 h1
  have a3 := R.weight hN hw (!!y) y₂
  have b3 := a3.2 hy
  have a6 := a3.1
  have d1 := R.cost_ge (w := w) hi x (!!y) (l := portArrive G p q κ Z o w i + Z i w + 6 / 5 * o) (by rw [Bool.not_not]; linarith [hd w hk]) (by rw [Bool.not_not, port_weight_not h2]; linarith)
  have d2 := R.cost_ge (w := w) hi x (!y) (l := portArrive G p q κ Z o w i + Z i w + o) (by linarith [(R.weight hi hw x !y).1]) (by linarith [(R.weight hi hw (!x) !y).1])
  rw [port_weight_link h1] at b1
  rw [port_weight_link hy] at b3 a6
  have key := arrive_ge (κ := κ) (Z := Z) (w := w) (G := G) (p := p) (q := q) (o := o) (i := i + 1) (!y) (α := o) (β := w s(closedPort p q (i + 1) !!y, closedPort p q (i + 1 + 1) y₂))
    (l := portArrive G p q κ Z o w i + Z i w + Z (i + 1) w + (w s(closedPort p q i !x, closedPort p q (i + 1) !y) + w s(closedPort p q (i + 1) !!y, closedPort p q (i + 1 + 1) y₂) + 3 / 8 * o) / 2)
    (fun y' => (R.weight hN hw (!y) y').1) l (by linarith) (by linarith) (by linarith) (by linarith)
  unfold portRest
  rw [port_paid_succ hi.le, port_paid_succ hN.le]
  linarith

/-- **Two pairs next to each other**, from the first port of the second one, when the offline walk may stand at the other port: a round trip if the link here is cheap, then a walk. -/
theorem pairs (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} {c : Bool} (hΓ₂ : Γ' ≤ Γ₂ + 3 / 8 * o) (hΓ₃ : Γ' ≤ Γ₃ + 1 / 5 * o)
    (h1 : PortLink G p q i (!x) !y) (h3 : ¬ PortLink G p q i x !y)
    (k1 : PortLink G p q (i + 1) (!y) c) (k3 : ¬ PortLink G p q (i + 1) (!y) !c) (k4 : ¬ PortLink G p q (i + 1) y c)
    (F₂ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 3) Γ₃) :
    GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') := by
  have hi0 : i < N := by omega
  have hN1 : i + 1 < N := by omega
  have o0 : 0 < o := R.row.pos i hi0
  have up := R.up
  obtain ⟨lp, kp⟩ := R.loop (i + 1) (by omega) hN1
  have kp' := (R.loop (i + 2) (by omega) hN).2
  refine R.walk hi0 (fun _ h => h) fun ν => ?_
  refine ⟨!y, fun w => portRest G N p q A g κ Z o i Γ' w - (2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) !y)), h1, ?_, fun w _ _ => by linarith⟩
  refine R.look hN1.le fun ν₁ => ?_
  by_cases hc : 6 / 5 * o ≤ ν₁ s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) c)
  · refine (R.dear (Γ' := Γ₂ + 39 / 100 * o) hN1 le_rfl (fun w h => h.1.1) (fun w h y' => ?_) F₂).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · have : y' = c ∨ y' = !c := by cases c <;> cases y' <;> simp
      rcases this with rfl | rfl
      · rw [port_weight_link k1, h.2 _ (Sym2.mem_mk_left _ _)]; exact hc
      · rw [port_weight_not k3]; linarith
    · obtain ⟨⟨hw, -⟩, -⟩ := hw
      have m := R.arrive_mono hi0 hw
      have b1 := (R.weight hi0 hw (!x) !y).2 h1
      rw [port_weight_link h1] at b1
      unfold portRest
      rw [port_paid_succ hi0.le]
      linarith
  have hc := not_le.1 hc
  refine R.round (C' := fun w => portRest G N p q A g κ Z o i Γ' w - (2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) !y)) -
    (2 * Z (i + 1) w - A (i + 1) / 5000 + L (i + 1) + w s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) c))) hN1 (fun w h => h.1.1) k1 ?_ fun w _ => by linarith
  refine R.walk hN (fun w h => h.1.1) fun ν₂ => ?_
  obtain ⟨y₂, hy, hl⟩ := R.least hN (!c) ν₂
  refine ⟨y₂, _, hy, (F₃ y₂).mono (fun w h => h.1.1.1) subset_rfl fun _ _ => le_rfl, fun w hk hs => ?_⟩
  obtain ⟨⟨hw, -⟩, hν⟩ := hk
  rw [← hν _ (Sym2.mem_mk_left _ _)] at hc
  have l := hl w hw hs
  have a1 := R.weight hi0 hw (!x) !y
  have a2 := R.weight hN1 hw (!y) c
  have a3 := R.weight hN hw (!c) y₂
  have b1 := a1.2 h1
  have b2 := a2.2 k1
  have b3 := a3.2 hy
  have e1 := a1.1
  have e2 := a2.1
  have e3 := a3.1
  rw [port_weight_link h1] at b1 e1
  rw [port_weight_link k1] at b2 e2
  rw [port_weight_link hy] at b3 e3
  have d1 := R.cost_ge (w := w) hi0 x y (l := portArrive G p q κ Z o w i + Z i w + o) (by linarith [(R.weight hi0 hw x y).1]) (by linarith [(R.weight hi0 hw (!x) y).1])
  have d2 := R.cost_ge (w := w) hi0 x (!y) (l := portArrive G p q κ Z o w i + Z i w + w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (by rw [port_weight_not h3]; linarith)
    (by rw [port_weight_link h1])
  have m1 := R.arrive_mono hi0 hw
  have f1 := R.cost_ge (w := w) hN1 y c (l := portArrive G p q κ Z o w i + Z i w + Z (i + 1) w + o + w s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) c))
    (by rw [port_weight_not k4]; linarith) (by rw [port_weight_link k1]; linarith)
  have f2 : portArrive G p q κ Z o w i + Z i w + Z (i + 1) w + o + min (w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (13 / 10 * o) ≤
      portCost κ (fun j => Z j w) (portWeight G p q o w) (i + 1 + 1) !c := by
    have g1 := min_le_left (w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (13 / 10 * o)
    have g2 := min_le_right (w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (13 / 10 * o)
    have g3 := (R.weight hN1 hw y !c).1
    rw [port_cost_next y]
    exact port_le_next (by linarith) (by linarith) (by rw [port_weight_not k3]; linarith) (by rw [port_weight_not k3]; linarith)
  have key := arrive_ge (κ := κ) (Z := Z) (w := w) (G := G) (p := p) (q := q) (o := o) (i := i + 1 + 1) c (α := o) (β := w s(closedPort p q (i + 1 + 1) !c, closedPort p q (i + 1 + 1 + 1) y₂))
    (l := portArrive G p q κ Z o w i + Z i w + Z (i + 1) w + Z (i + 1 + 1) w + (w s(closedPort p q i !x, closedPort p q (i + 1) !y) + 23 / 20 * o + w s(closedPort p q (i + 1) !y, closedPort p q (i + 1 + 1) c) +
      w s(closedPort p q (i + 1 + 1) !c, closedPort p q (i + 1 + 1 + 1) y₂) + 1 / 5 * o) / 2)
    (fun y' => (R.weight hN hw c y').1) l
    (by rcases min_choice (w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (13 / 10 * o) with e | e <;> rw [e] at f2 <;> linarith) (by linarith) (by linarith)
    (by rcases min_choice (w s(closedPort p q i !x, closedPort p q (i + 1) !y)) (13 / 10 * o) with e | e <;> rw [e] at f2 <;> linarith)
  unfold portRest
  rw [port_paid_succ hi0.le, port_paid_succ hN1.le, port_paid_succ hN.le]
  linarith

omit [DecidableEq V] R in
theorem three_poor (h : MissCut G p q i .three) : ∃ x y, PortLink G p q i x y ∧ PortLink G p q i (!x) y ∧ PortLink G p q i (!x) (!y) ∧ ¬ PortLink G p q i x !y := by
  obtain ⟨x, y, h1, h2, h3, h4⟩ := port_three h
  exact ⟨!x, y, h3, by rwa [Bool.not_not], by rwa [Bool.not_not], h4⟩

omit [DecidableEq V] R in
theorem pair_at (h : MissCut G p q i .pair) (x : Bool) : ∃ y, PortLink G p q i x y ∧ PortLink G p q i (!x) (!y) ∧ ¬ PortLink G p q i x (!y) ∧ ¬ PortLink G p q i (!x) y := by
  obtain ⟨x', y, h1, h2, h3, h4⟩ := port_two_links h
  have : x = x' ∨ x = !x' := by cases x <;> cases x' <;> simp
  rcases this with rfl | rfl
  · exact ⟨y, h1, h2, h3, h4⟩
  · exact ⟨!y, h2, by simpa using h1, by simpa using h4, by simpa using h3⟩

/-- **Before a three-link cut**, from a port `x` that alone has a link to the port `y`: the robot reaches the port with one link of the next cut, or the link to it is dear, and then two walks gain. -/
theorem pass (hi' : 0 < i) (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} (hΓ₂ : Γ' ≤ Γ₂ + 13 / 100 * o) (hΓ₃ : Γ' ≤ Γ₃ + 13 / 100 * o)
    (h1 : PortLink G p q i x y) (h2 : PortLink G p q i (!x) !y) (h3 : ¬ PortLink G p q i (!x) y) (h : MissCut G p q (i + 1) .three)
    (F₂ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 3) Γ₃) :
    GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) e₁ ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') := by
  have hi0 : i < N := by omega
  have hN1 : i + 1 < N := by omega
  have o0 : 0 < o := R.row.pos i hi0
  have up := R.up
  obtain ⟨r, c, -, k2, k3, k4⟩ := three_poor h
  have : r = y ∨ r = !y := by cases r <;> cases y <;> simp
  rcases this with rfl | rfl
  · refine R.look hi0.le fun ν => ?_
    by_cases hc : 6 / 5 * o ≤ ν s(closedPort p q i x, closedPort p q (i + 1) r)
    · exact R.far hN1 (by linarith) (fun w h => h.1) h2 h3 (fun w hw => by rw [port_weight_link h1, hw.2 _ (Sym2.mem_mk_left _ _)]; exact hc) F₂
    · have hc := not_le.1 hc
      refine R.round hi0 (fun w h => h.1) h1 (R.poor (Γ' := Γ' + 7 / 20 * o) hN (by linarith) (by linarith) (fun w h => h.1) k2 k3 k4 F₂ F₃) fun w hw => ?_
      obtain ⟨hw, hν⟩ := hw
      rw [← hν _ (Sym2.mem_mk_left _ _)] at hc
      have m := R.arrive_mono hi0 hw
      have := (R.loop i hi' hi0).1
      unfold portRest
      rw [port_paid_succ hi0.le]
      linarith
  · refine R.walk hi0 (fun _ h => h) fun ν => ⟨!y, _, h2, R.poor (Γ' := Γ' + 1 / 100 * o) hN (by linarith) (by linarith) (fun w h => h.1) k2 k3 k4 F₂ F₃, fun w hw _ => ?_⟩
    have m := R.arrive_mono hi0 hw
    have b1 := (R.weight hi0 hw (!x) !y).2 h2
    rw [port_weight_link h2] at b1
    unfold portRest
    rw [port_paid_succ hi0.le]
    linarith

/-- **From a pair**, before a pair or a three-link cut. -/
theorem from_pair (hi' : 0 < i) (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} (hΓ₂ : Γ' ≤ Γ₂ + 13 / 100 * o) (hΓ₃ : Γ' ≤ Γ₃ + 13 / 100 * o) (h : MissCut G p q i .pair)
    (F₂ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortTo e₁ G B lo hi N S p q A g κ Z o (i + 3) Γ₃) : PortTo e₁ G B lo hi N S p q A g κ Z o i Γ' := fun x => by
  have o0 : 0 < o := R.row.pos i (by omega)
  obtain ⟨y, h1, h2, h3, h4⟩ := pair_at h x
  have c := R.row.cut (i + 1) (by omega)
  rcases R.kind (i + 1) (by omega) (by omega) with e | e <;> rw [e] at c
  · obtain ⟨c, k1, -, k3, k4⟩ := pair_at c !y
    rw [Bool.not_not] at k4
    exact R.pairs hN (by linarith) (by linarith) h2 h3 k1 k3 k4 F₂ F₃
  · exact R.pass hi' hN hΓ₂ hΓ₃ h1 h2 h4 c F₂ F₃

/-- **At most four cuts gain a fixed share of `o`**, whatever the kinds of these cuts are: pairs and three-link cuts in any order. -/
theorem window (hi' : 0 < i) (hN : i + 4 ≤ N) (F : ∀ j, i < j → j ≤ i + 4 → PortTo e₁ G B lo hi N S p q A g κ Z o j (portGain N o j)) :
    PortTo e₁ G B lo hi N S p q A g κ Z o i (portGain N o i) := by
  have o0 : 0 < o := R.row.pos i (by omega)
  have up := R.up
  have e : ∀ m : ℕ, portGain N o (i + m) = portGain N o i - 3 / 100 * m * o := fun m => by unfold portGain; push_cast; ring
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  push_cast at e1 e2 e3 e4
  have F1 := F (i + 1) (by omega) (by omega)
  have F2 := F (i + 2) (by omega) (by omega)
  have F3 := F (i + 3) (by omega) (by omega)
  have F4 := F (i + 4) (by omega) (by omega)
  have c := R.row.cut i (by omega)
  rcases R.kind i hi' (by omega) with h | h <;> rw [h] at c
  · exact R.from_pair hi' (by omega) (by linarith) (by linarith) c F2 F3
  · have c1 := R.row.cut (i + 1) (by omega)
    obtain ⟨r, y, h1, h2, h3, h4⟩ := three_poor c
    rcases R.kind (i + 1) (by omega) (by omega) with h' | h' <;> rw [h'] at c1
    · exact R.step (Γ := portGain N o i + 1 / 100 * o) (by omega) (by linarith) (R.from_pair (by omega) (by omega) (by linarith) (by linarith) c1 F3 F4)
    · intro x
      have : x = r ∨ x = !r := by cases x <;> cases r <;> simp
      rcases this with rfl | rfl
      · exact R.poor (by omega) (by linarith) (by linarith) (fun _ h => h) h2 h3 h4 F1 F2
      · exact R.pass hi' (by omega) (by linarith) (by linarith) (y := !y) h3 (by simpa using h1) (by simpa using h4) c1 F2 F3

theorem steps (F₀ : ThreeRowStop G B lo hi N S p q A g Z e₁) : ∀ d i, i + d = N → PortTo e₁ G B lo hi N S p q A g κ Z o i (-(d * (t - 2 * o)))
  | 0, i, h => by obtain rfl : i = N := by omega
                  simpa using stop F₀
  | d + 1, i, h => R.step (by omega) (by push_cast; linarith) (steps F₀ d (i + 1) (by omega))

/-- **From every inner part on the robot gains `3/100 o` in each cut**, up to `1/5 o` once. -/
theorem reach (F₀ : ThreeRowStop G B lo hi N S p q A g Z e₁) (hi' : 0 < i) (hN : i ≤ N) : PortTo e₁ G B lo hi N S p q A g κ Z o i (portGain N o i) := by
  obtain ⟨d, hd⟩ : ∃ d, i + d = N := ⟨N - i, by omega⟩
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    by_cases h : i + 4 ≤ N
    · exact R.window hi' h fun j h1 h2 => ih (N - j) (by omega) (by omega) (by omega) (by omega)
    · refine fun x => (R.steps F₀ d i hd x).mono (fun _ h => h) subset_rfl fun w _ => ?_
      have up := R.up
      have : portGain N o i = (3 / 100 * d - 1 / 5) * o := by unfold portGain; rw [← hd]; push_cast; ring
      unfold portRest
      rw [this]
      by_cases h0 : d = 0
      · subst h0
        have : 0 < o := R.row.pos 0 (by omega)
        push_cast; linarith
      have o0 : 0 < o := R.row.pos i (by omega)
      have d3 : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
      have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith [mul_le_mul_of_nonneg_left (show t - 2 * o ≤ 1 / 100 * o by linarith) d0, mul_le_mul_of_nonneg_right d3 o0.le]

/-- **The way through a row**: the cost is at most twice the least cost of the ports, less the gains of the parts, less `3/100 o` for each cut (up to `6/25 o` once). -/
theorem through (F₀ : ThreeRowStop G B lo hi N S p q A g Z e₁) (hN : 0 < N) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) e₁ (growthNodes N S)
    fun w => 2 * (portArrive G p q κ Z o w N + Z N w) - portPaid N A g 0 - (3 / 100 * N - 6 / 25) * o := by
  have up := R.up
  have h := R.step (Γ' := (3 / 100 * N - 6 / 25) * o) hN (by unfold portGain; push_cast; linarith) (R.reach F₀ one_pos hN) false
  refine h.mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
  unfold portRest
  have : portArrive G p q κ Z o w 0 = 0 := by simp [portArrive, portMin, portCost]
  linarith

end PortCore

namespace PortRow

variable (R : PortRow G B lo hi N S p q A L g κ Z o t k H)

include R

/-- A row between two nodes in the sense of `PortCore`. -/
theorem core : PortCore G B lo hi N S p q A L g κ Z o t k H := ⟨R.row.core, R.up, fun i hi => R.kap i hi.le, R.loop, R.kind⟩

theorem weight (hN : i < N) (hw : GrowthOk G B lo hi w) (x y : Bool) : o ≤ portWeight G p q o w i x y ∧ (PortLink G p q i x y → portWeight G p q o w i x y ≤ t) :=
  R.core.weight hN hw x y

theorem start (hN : i < N) (x : Bool) : ∃ y, PortLink G p q i x y :=
  R.core.start hN x

/-- **The least link at a port**, for weights that are known there. -/
theorem least (hN : i < N) (x : Bool) (ν : Sym2 V → ℝ) : ∃ y, PortLink G p q i x y ∧
    ∀ w, GrowthOk G B lo hi w → PortSeen p q i x ν w → ∀ y', w s(closedPort p q i x, closedPort p q (i + 1) y) ≤ portWeight G p q o w i x y' :=
  R.core.least hN x ν

theorem arrive_mono (hN : i < N) (hw : GrowthOk G B lo hi w) : portArrive G p q κ Z o w i + Z i w + o ≤ portArrive G p q κ Z o w (i + 1) :=
  R.core.arrive_mono hN hw

variable [DecidableEq V]

theorem look (hN : i ≤ N) (h : ∀ ν, GrowthPlan G B (fun w => Kn w ∧ PortSeen p q i x ν w) (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) C) :
    GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) C :=
  R.core.look hN h

/-- **Walk through part `i`, look, and cross to a port `y`.** -/
theorem walk (hN : i < N) (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (h : ∀ ν, ∃ y C', PortLink G p q i (!x) y ∧ GrowthPlan G B (fun w => Kn w ∧ PortSeen p q i (!x) ν w) (closedPort p q (i + 1) y) (p N) ((Finset.Icc (i + 1) N).biUnion S) C' ∧
      ∀ w, Kn w → PortSeen p q i (!x) ν w → 2 * Z i w - A i / 5000 - g i + w s(closedPort p q i !x, closedPort p q (i + 1) y) + C' w ≤ C w) :
    GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) C :=
  R.core.walk hN hK h

/-- **A round trip through part `i`, then cross to a port `y`.** -/
theorem round (hN : i < N) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) {C' : (Sym2 V → ℝ) → ℝ} (h1 : PortLink G p q i x y) (h2 : GrowthPlan G B Kn (closedPort p q (i + 1) y) (p N) ((Finset.Icc (i + 1) N).biUnion S) C')
    (h3 : ∀ w, Kn w → 2 * Z i w - A i / 5000 + L i + w s(closedPort p q i x, closedPort p q (i + 1) y) + C' w ≤ C w) :
    GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) C :=
  R.core.round hN hK h1 h2 h3

/-- At the end only the last part is left. -/
theorem stop : PortReach G B lo hi N S p q A g κ Z o N 0 :=
  PortCore.stop R.row.stop

/-- **One cut, whatever its kind**: a walk, then the least link; at most `t - 2 o` is lost. -/
theorem step (hN : i < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ - (t - 2 * o)) (F : PortReach G B lo hi N S p q A g κ Z o (i + 1) Γ) : PortReach G B lo hi N S p q A g κ Z o i Γ' :=
  R.core.step hN hΓ F

/-- **All links at the port are dear**: a walk gains. -/
theorem dear (hN : i < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ + 39 / 100 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (hd : ∀ w, Kn w → ∀ y, 6 / 5 * o ≤ portWeight G p q o w i x y)
    (F : PortReach G B lo hi N S p q A g κ Z o (i + 1) Γ) : GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') :=
  R.core.dear hN hΓ hK hd F

omit [DecidableEq V] R in
/-- The least cost to arrive at part `i` is at most that at each port. -/
theorem arrive_le (y : Bool) : portArrive G p q κ Z o w i ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y :=
  PortCore.arrive_le y

omit [DecidableEq V] in
theorem cost_ge (hN : i < N) (x y : Bool) {l : ℝ} (h1 : l ≤ portArrive G p q κ Z o w i + Z i w + portWeight G p q o w i x y) (h2 : l ≤ portArrive G p q κ Z o w i + Z i w + portWeight G p q o w i (!x) y) :
    l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) (i + 1) y :=
  R.core.cost_ge hN x y h1 h2

omit [DecidableEq V] R in
/-- **Two cuts at once**: a lower bound from the costs at both ports of the part between them. -/
theorem arrive_ge (y : Bool) {l α β : ℝ} (ha : ∀ y', α ≤ portWeight G p q o w i y y') (hb : ∀ y', β ≤ portWeight G p q o w i (!y) y')
    (h1 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i (!y) + Z i w + α) (h2 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y + κ i + Z i w + α)
    (h3 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i y + Z i w + β) (h4 : l ≤ portCost κ (fun j => Z j w) (portWeight G p q o w) i (!y) + κ i + Z i w + β) :
    l ≤ portArrive G p q κ Z o w (i + 1) :=
  PortCore.arrive_ge y ha hb h1 h2 h3 h4

/-- **From a port with one link of a three-link cut**, whatever the next cut is: a walk, on to the port that both ports reach (if it is not much dearer), and a second walk. -/
theorem poor (hN : i + 1 < N) {Γ₁ Γ₂ Γ' : ℝ} (hΓ₁ : Γ' ≤ Γ₁ + 12 / 25 * o) (hΓ₂ : Γ' ≤ Γ₂ + 12 / 25 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (h2 : PortLink G p q i (!x) y) (h3 : PortLink G p q i (!x) !y) (h4 : ¬ PortLink G p q i x !y)
    (F₁ : PortReach G B lo hi N S p q A g κ Z o (i + 1) Γ₁) (F₂ : PortReach G B lo hi N S p q A g κ Z o (i + 2) Γ₂) :
    GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') :=
  R.core.poor hN hΓ₁ hΓ₂ hK h2 h3 h4 F₁ F₂

/-- **The only link to a port is dear**: two walks, first to the other port. -/
theorem far (hN : i + 1 < N) {Γ Γ' : ℝ} (hΓ : Γ' ≤ Γ + 3 / 8 * o) (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (h1 : PortLink G p q i (!x) !y) (h2 : ¬ PortLink G p q i (!x) y)
    (hd : ∀ w, Kn w → 6 / 5 * o ≤ portWeight G p q o w i x y) (F : PortReach G B lo hi N S p q A g κ Z o (i + 2) Γ) :
    GrowthPlan G B Kn (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') :=
  R.core.far hN hΓ hK h1 h2 hd F

/-- **Two pairs next to each other**, from the first port of the second one, when the offline walk may stand at the other port: a round trip if the link here is cheap, then a walk. -/
theorem pairs (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} {c : Bool} (hΓ₂ : Γ' ≤ Γ₂ + 3 / 8 * o) (hΓ₃ : Γ' ≤ Γ₃ + 1 / 5 * o)
    (h1 : PortLink G p q i (!x) !y) (h3 : ¬ PortLink G p q i x !y)
    (k1 : PortLink G p q (i + 1) (!y) c) (k3 : ¬ PortLink G p q (i + 1) (!y) !c) (k4 : ¬ PortLink G p q (i + 1) y c)
    (F₂ : PortReach G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortReach G B lo hi N S p q A g κ Z o (i + 3) Γ₃) :
    GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') :=
  R.core.pairs hN hΓ₂ hΓ₃ h1 h3 k1 k3 k4 F₂ F₃

omit [DecidableEq V] R in
theorem three_poor (h : MissCut G p q i .three) : ∃ x y, PortLink G p q i x y ∧ PortLink G p q i (!x) y ∧ PortLink G p q i (!x) (!y) ∧ ¬ PortLink G p q i x !y :=
  PortCore.three_poor h

omit [DecidableEq V] R in
theorem pair_at (h : MissCut G p q i .pair) (x : Bool) : ∃ y, PortLink G p q i x y ∧ PortLink G p q i (!x) (!y) ∧ ¬ PortLink G p q i x (!y) ∧ ¬ PortLink G p q i (!x) y :=
  PortCore.pair_at h x

/-- **Before a three-link cut**, from a port `x` that alone has a link to the port `y`: the robot reaches the port with one link of the next cut, or the link to it is dear, and then two walks gain. -/
theorem pass (hi' : 0 < i) (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} (hΓ₂ : Γ' ≤ Γ₂ + 13 / 100 * o) (hΓ₃ : Γ' ≤ Γ₃ + 13 / 100 * o)
    (h1 : PortLink G p q i x y) (h2 : PortLink G p q i (!x) !y) (h3 : ¬ PortLink G p q i (!x) y) (h : MissCut G p q (i + 1) .three)
    (F₂ : PortReach G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortReach G B lo hi N S p q A g κ Z o (i + 3) Γ₃) :
    GrowthPlan G B (GrowthOk G B lo hi) (closedPort p q i x) (p N) ((Finset.Icc i N).biUnion S) (portRest G N p q A g κ Z o i Γ') :=
  R.core.pass hi' hN hΓ₂ hΓ₃ h1 h2 h3 h F₂ F₃

/-- **From a pair**, before a pair or a three-link cut. -/
theorem from_pair (hi' : 0 < i) (hN : i + 2 < N) {Γ₂ Γ₃ Γ' : ℝ} (hΓ₂ : Γ' ≤ Γ₂ + 13 / 100 * o) (hΓ₃ : Γ' ≤ Γ₃ + 13 / 100 * o) (h : MissCut G p q i .pair)
    (F₂ : PortReach G B lo hi N S p q A g κ Z o (i + 2) Γ₂) (F₃ : PortReach G B lo hi N S p q A g κ Z o (i + 3) Γ₃) : PortReach G B lo hi N S p q A g κ Z o i Γ' :=
  R.core.from_pair hi' hN hΓ₂ hΓ₃ h F₂ F₃

/-- **At most four cuts gain a fixed share of `o`**, whatever the kinds of these cuts are: pairs and three-link cuts in any order. -/
theorem window (hi' : 0 < i) (hN : i + 4 ≤ N) (F : ∀ j, i < j → j ≤ i + 4 → PortReach G B lo hi N S p q A g κ Z o j (portGain N o j)) :
    PortReach G B lo hi N S p q A g κ Z o i (portGain N o i) :=
  R.core.window hi' hN F

theorem steps (d i : ℕ) (h : i + d = N) : PortReach G B lo hi N S p q A g κ Z o i (-(d * (t - 2 * o))) := R.core.steps R.row.stop d i h

/-- **From every inner part on the robot gains `3/100 o` in each cut**, up to `1/5 o` once. -/
theorem reach (hi' : 0 < i) (hN : i ≤ N) : PortReach G B lo hi N S p q A g κ Z o i (portGain N o i) :=
  R.core.reach R.row.stop hi' hN

/-- **The way through a row**: the cost is at most twice the least cost of the ports, less the gains of the parts, less `3/100 o` for each cut (up to `6/25 o` once). -/
theorem through (hN : 0 < N) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S)
    fun w => 2 * (portArrive G p q κ Z o w N + Z N w) - portPaid N A g 0 - (3 / 100 * N - 6 / 25) * o :=
  R.core.through R.row.stop hN

end PortRow

end Online

/-! ## The port costs against the bound for tours -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H : ℕ → ℝ} {H' : ℝ} {w : Sym2 V → ℝ}

/-- `EstimatesClosedTours.closedWalk` for parts that cost `Z`, and `κ` more if the tour comes back to the same port. -/
noncomputable def portTour (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H' o : ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (κ : ℕ → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  closedWalk G N p q H' (fun _ => o) Z (fun i w => Z i w + κ i) (fun i w => Z i w + κ i) w

/-- **One way through a row, cut by cut**: the least choice of states in `closedWalk` as a route in the sense of `port_route`. -/
theorem port_walk_route (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (hκ : ∀ i ≤ N, 0 ≤ κ i) :
    ∃ (e : ℕ → Option (Bool × Bool)) (c K : ℕ → ℝ), (∀ i ≤ N, Z i w ≤ c i) ∧
      (∀ i, i + 1 < N → ∀ x y x' y', e i = some (x, y) → e (i + 1) = some (x', y') → y = x' → Z (i + 1) w + κ (i + 1) ≤ c (i + 1)) ∧
      (∀ i < N, ∀ x y, e i = some (x, y) → portWeight G p q o w i x y ≤ K i) ∧ (∀ i < N, e i = none → 3 * o ≤ K i) ∧
      portTour G N p q H' o Z κ w = ∑ i ∈ Finset.range N, (c i + K i) + c N := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := true) (P := fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i))
    (K := fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) (N := N)
  have m0 : ∀ i < N, o ≤ missCut G p q H' (fun _ => o) i w := fun i hi' => closed_miss_ge F hm hw hi'
  have pay : ∀ i ≤ N, ∀ σ σ', Z i w ≤ closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i) σ σ' := fun i hi' σ σ' => by
    have := hκ i hi'
    unfold closedPay; split_ifs <;> linarith
  refine ⟨fun i => match c (i + 1) with | .one x y => some (x, y) | _ => none, fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i) (c i) (if i < N then c (i + 1) else .zero),
    fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i (c (i + 1)), fun i hi' => pay i hi' _ _, fun i hi' x y x' y' h1 h2 hy => ?_, fun i hi' x y h => ?_, fun i hi' h => ?_, ?_⟩
  · have e1 : c (i + 1) = .one x y := by
      rcases closed_odd_state (hc (i + 1)) with ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> simp only [h] at h1 <;> cases h1; exact h
    have e2 : c (i + 1 + 1) = .one x' y' := by
      rcases closed_odd_state (hc (i + 1 + 1)) with ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> simp only [h] at h2 <;> cases h2; exact h
    subst hy
    beta_reduce
    rw [ite_eq_left hi', e1, e2]
    unfold closedPay
    simp [ClosedCross.head, ClosedCross.tail]
  · have e1 : c (i + 1) = .one x y := by
      rcases closed_odd_state (hc (i + 1)) with ⟨a, b, h'⟩ | ⟨a, b, h'⟩ <;> simp only [h'] at h <;> cases h; exact h'
    beta_reduce
    rw [e1]
    simp only [closedCut, closedLink, portWeight]
    by_cases hh : G.Adj (closedPort p q i x) (closedPort p q (i + 1) y)
    · rw [missWeight_adj hh, missWeight_adj hh]
    · rw [missWeight_not hh, missWeight_not hh]; linarith [m0 i hi']
  · rcases closed_odd_state (hc (i + 1)) with ⟨a, b, h'⟩ | ⟨a, b, h'⟩
    · simp only [h'] at h; cases h
    · simp only [h', closedCut, ite_true]; linarith [m0 i hi']
  · unfold portTour closedWalk closedRow
    rw [e, closedSum]
    beta_reduce
    rw [ite_eq_right (lt_irrefl N)]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi' => ?_)
    rw [ite_eq_left (Finset.mem_range.1 hi')]

omit [DecidableEq V] in
/-- Every port behind a cut is reached by a link. -/
theorem PortRow.enter (R : PortRow G B lo hi N S p q A L g κ Z o t k H') (hw : GrowthOk G B lo hi w) {i : ℕ} (hN : i < N) (y : Bool) : ∃ x, portWeight G p q o w i x y ≤ t := by
  obtain ⟨x, hx, h⟩ := (closed_open_ends (R.row.cut i hN) (R.row.kind i hN)).2 _ (port_pair p q (i + 1) y).left
  obtain ⟨b, rfl, -⟩ := closed_port hx
  exact ⟨b, (R.weight hN hw b y).2 h⟩

/-- **The port costs never exceed the bound for tours**, read forwards. -/
theorem PortRow.arrive_le_walk (R : PortRow G B lo hi N S p q A L g κ Z o t k H') (F : MissFrame G lo N S p q H (fun _ => o) k H') (hw : GrowthOk G B lo hi w) (h3 : ∀ i ≤ N, κ i ≤ 99 / 100 * o) :
    portArrive G p q κ Z o w N + Z N w ≤ portTour G N p q H' o Z κ w := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(R.row.run i hi').memp, (R.row.run i hi').memq⟩
  have hw' : GrowthOk G (growthNodes N S) lo hi w := fun a b h => hw a b ⟨h.1, by
    obtain ⟨i, hi', ha⟩ := closed_nodes.1 h.2.1; exact R.row.sub i hi' ha, by
    obtain ⟨i, hi', ha⟩ := closed_nodes.1 h.2.2; exact R.row.sub i hi' ha⟩
  obtain ⟨e, c, K, h1, h2, h4, h5, h6⟩ := port_walk_route (Z := Z) F hm hw' R.kap
  have up := R.up
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := F.some; omega⟩
  have key := port_route (κ := κ) (z := fun j => Z j w) (W := portWeight G p q o w) (o := o) (t := t) (e := e) (c := fun i => if i = n + 1 then Z i w + κ i else c i) (K := K) (N := n + 1)
    (fun i hi' => ⟨R.kap i hi', by linarith [h3 i hi']⟩) (fun i hi' => by
      split_ifs
      · linarith [R.kap i hi']
      · exact h1 i hi') (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · exact h2 i (by omega) x y x' y' a b d) h4 h5 (fun i hi' y => R.enter hw hi' y) (n + 1) le_rfl
  have s : ∑ i ∈ Finset.range (n + 1), ((if i = n + 1 then Z i w + κ i else c i) + K i) = ∑ i ∈ Finset.range (n + 1), (c i + K i) := Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_range.1 hi'
    rw [ite_eq_right (by omega)]
  beta_reduce at key
  rw [s] at key
  rw [h6]
  have : ∃ y, ∀ i x' y', n + 1 = i + 1 → e i = some (x', y') → y = y' := by
    rcases hh : e n with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                         rw [hh] at h'; cases h'⟩
    · exact ⟨b, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                     rw [hh] at h'; cases h'; rfl⟩
  obtain ⟨y, hy⟩ := this
  have a1 := key y hy
  have a2 := port_min_le (κ := κ) (z := fun j => Z j w) (W := portWeight G p q o w) (n := n + 1) y
  have a3 := h1 (n + 1) le_rfl
  unfold portArrive
  linarith

omit [DecidableEq V] in
/-- The row read from the other end. -/
theorem PortRow.rev (R : PortRow G B lo hi N S p q A L g κ Z o t k H') : PortRow G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) (fun j => A (N - j)) (fun j => L (N - j)) (fun j => g (N - j))
    (fun j => κ (N - j)) (fun j => Z (N - j)) o t (fun j => (k (N - 1 - j)).rev) H' where
  row := R.row.rev
  up := R.up
  kap i _ := R.kap _ (Nat.sub_le _ _)
  loop i h1 h2 := R.loop _ (by omega) (by omega)
  kind i h1 h2 := by
    rcases R.kind (N - 1 - i) (by omega) (by omega) with h | h <;> rw [h]
    exacts [Or.inl rfl, Or.inr rfl]

omit [DecidableEq V] in
theorem port_weight_rev {i : ℕ} (hi' : i < N) (x y : Bool) : portWeight G (fun j => q (N - j)) (fun j => p (N - j)) o w i x y = portWeight G p q o w (N - 1 - i) (!y) (!x) := by
  have e1 : N - (i + 1) = N - 1 - i := by omega
  have e2 : N - i = N - 1 - i + 1 := by omega
  have f1 : closedPort (fun j => q (N - j)) (fun j => p (N - j)) i x = closedPort p q (N - 1 - i + 1) !x := by unfold closedPort; beta_reduce; rw [e2]; cases x <;> rfl
  have f2 : closedPort (fun j => q (N - j)) (fun j => p (N - j)) (i + 1) y = closedPort p q (N - 1 - i) !y := by unfold closedPort; beta_reduce; rw [e1]; cases y <;> rfl
  unfold portWeight
  rw [f1, f2, Sym2.eq_swap]

/-- **The port costs never exceed the bound for tours**, read backwards. -/
theorem PortRow.back_le_walk (R : PortRow G B lo hi N S p q A L g κ Z o t k H') (F : MissFrame G lo N S p q H (fun _ => o) k H') (hw : GrowthOk G B lo hi w) (h3 : ∀ i ≤ N, κ i ≤ 99 / 100 * o) :
    portArrive G (fun j => q (N - j)) (fun j => p (N - j)) (fun j => κ (N - j)) (fun j => Z (N - j)) o w N + Z 0 w ≤ portTour G N p q H' o Z κ w := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(R.row.run i hi').memp, (R.row.run i hi').memq⟩
  have hw' : GrowthOk G (growthNodes N S) lo hi w := fun a b h => hw a b ⟨h.1, by
    obtain ⟨i, hi', ha⟩ := closed_nodes.1 h.2.1; exact R.row.sub i hi' ha, by
    obtain ⟨i, hi', ha⟩ := closed_nodes.1 h.2.2; exact R.row.sub i hi' ha⟩
  obtain ⟨e, c, K, h1, h2, h4, h5, h6⟩ := port_walk_route (Z := Z) F hm hw' R.kap
  have up := R.up
  have N0 := F.some
  have key := port_route (κ := fun j => κ (N - j)) (z := fun j => Z (N - j) w) (W := portWeight G (fun j => q (N - j)) (fun j => p (N - j)) o w) (o := o) (t := t)
    (e := fun i => (e (N - 1 - i)).map fun a => (!a.2, !a.1)) (c := fun i => if i = N then Z (N - i) w + κ (N - i) else c (N - i)) (K := fun i => K (N - 1 - i)) (N := N)
    (fun i hi' => ⟨R.kap _ (Nat.sub_le _ _), by linarith [h3 (N - i) (Nat.sub_le _ _)]⟩) (fun i hi' => by
      split_ifs
      · linarith [R.kap (N - i) (Nat.sub_le _ _)]
      · exact h1 _ (Nat.sub_le _ _)) (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := Option.map_eq_some_iff.1 b
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 + i := ⟨N - 2 - i, by omega⟩
        rw [show j + 2 + i - 1 - i = j + 1 by omega] at a3
        rw [show j + 2 + i - 1 - (i + 1) = j by omega] at b3
        rw [show j + 2 + i - (i + 1) = j + 1 by omega]
        refine h2 j (by omega) _ _ _ _ b3 a3 ?_
        simp only [Prod.mk.injEq] at a4 b4
        have := a4.2.trans (d.trans b4.1.symm)
        simpa using this.symm) (fun i hi' x y a => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
      simp only [Prod.mk.injEq] at a4
      rw [port_weight_rev hi', ← a4.1, ← a4.2, Bool.not_not, Bool.not_not]
      exact h4 _ (by omega) _ _ a3) (fun i hi' a => h5 _ (by omega) (by simpa using a)) (fun i hi' y => R.rev.enter hw hi' y) N le_rfl
  have : ∃ y, ∀ i x' y', N = i + 1 → (e (N - 1 - i)).map (fun a => (!a.2, !a.1)) = some (x', y') → y = y' := by
    rcases hh : e 0 with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by rw [show N - 1 - i = 0 by omega, hh] at h'; cases h'⟩
    · exact ⟨!a, fun i _ _ h h' => by rw [show N - 1 - i = 0 by omega, hh] at h'; cases h'; rfl⟩
  obtain ⟨y, hy⟩ := this
  have a1 := key y hy
  have a2 := port_min_le (κ := fun j => κ (N - j)) (z := fun j => Z (N - j) w) (W := portWeight G (fun j => q (N - j)) (fun j => p (N - j)) o w) (n := N) y
  have a3 := h1 0 (Nat.zero_le _)
  have s1 : ∑ i ∈ Finset.range N, ((if i = N then Z (N - i) w + κ (N - i) else c (N - i)) + K (N - 1 - i)) = ∑ i ∈ Finset.range N, c (N - i) + ∑ i ∈ Finset.range N, K i := by
    rw [← Finset.sum_range_reflect K N, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi' => by rw [ite_eq_right (Finset.mem_range.1 hi').ne]
  have s2 : ∑ i ∈ Finset.range N, c (N - i) + c 0 = ∑ i ∈ Finset.range N, c i + c N := by
    have := growth_sum_rev N c
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self] at this
    exact this
  beta_reduce at a1
  rw [s1] at a1
  rw [h6, Finset.sum_add_distrib]
  unfold portArrive
  linarith

/-- **The bound for tours is not far above the least links**: each part costs at most `κ` more, and each cut `21/100 o`. -/
theorem PortRow.walk_le (R : PortRow G B lo hi N S p q A L g κ Z o t k H') (hw : GrowthOk G B lo hi w) :
    portTour G N p q H' o Z κ w ≤ missLow G N p q H' (fun _ => o) Z w + ∑ i ∈ Finset.range (N + 1), κ i + 21 / 100 * (N * o) := by
  have up := R.up
  have ex : ∀ i, ∃ x y, i < N → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y ≤ missCut G p q H' (fun _ => o) i w + 21 / 100 * o := fun i => by
    by_cases hN : i < N
    · have o0 : 0 < o := R.row.pos i hN
      obtain ⟨-, h⟩ := miss_spec (ω := fun _ => o) (R.row.pos i hN) (R.row.cap i hN) (fun hx hy hxy => (R.row.lim hN hw hx hy hxy).1) (port_pair p q i false) (port_pair p q (i + 1) false)
      have lk : ∀ x y, PortLink G p q i x y → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y = w s(closedPort p q i x, closedPort p q (i + 1) y) := fun x y h => missWeight_adj h
      rcases h with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨y, hy⟩ := R.start hN false
        have := (R.weight hN hw false y).2 hy
        rw [port_weight_link hy] at this
        exact ⟨false, y, fun _ => by rw [lk _ _ hy]; linarith⟩
      all_goals exact ⟨_, _, fun _ => by rw [lk _ _ h1, h]; linarith⟩
    · exact ⟨false, false, fun h => absurd h hN⟩
  choose x y hxy using ex
  let c : ℕ → ClosedCross := fun i => match i with | 0 => .one false false | i + 1 => .one (x i) (y i)
  have hc : ∀ i ≤ N, c i ∈ closedStates true := fun i _ => closed_mem.2 (by cases i <;> rfl)
  have key := closed_least_le (P := fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (K := fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) hc
  have pay : ∀ i ≤ N, ∀ σ σ', closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i) σ σ' ≤ Z i w + κ i := fun i hi' σ σ' => by
    have := R.kap i hi'
    unfold closedPay; split_ifs <;> linarith
  have s : closedSum (fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) c N ≤
      ∑ i ∈ Finset.range N, ((Z i w + κ i) + (missCut G p q H' (fun _ => o) i w + 21 / 100 * o)) := Finset.sum_le_sum fun i hi' => by
    have := Finset.mem_range.1 hi'
    exact add_le_add (pay i this.le _ _) (hxy i this)
  have := pay N le_rfl (c N) .zero
  unfold portTour closedWalk closedRow missLow
  refine key.trans ((add_le_add s this).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Offline

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **What a part is**, online and offline.  Online: a round trip costs `L` more than `2 Y - A / 5000`, a walk `g` less.  Offline: a walk from port to port costs at least `Y`, a round trip `Y + max 0 κ`, two round trips `Y + κ`; here `κ` may be
negative, but not below `-H`. -/
structure PortPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A L g κ H : ℝ) (Y : (Sym2 V → ℝ) → ℝ) : Prop where
  run : ∀ B, S ⊆ B → MixedRun G B lo hi S p q A (threeW g) L Y
  off : ClosedPart G lo hi S p q Y (fun w => Y w + max 0 κ) (fun w => Y w + κ)
  posH : 0 ≤ H
  gap : -H ≤ κ
  two : ∀ w, GrowthOk G S lo hi w → Y w ≤ 2 * A

/-- The parts of `EstimatesThreeRow`, with `κ = -H`. -/
theorem port_part_old {S : Finset V} {p q : V} {A L g H κ : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : ThreePart G lo hi S p q A L g H Z) (h0 : ∀ x y, BranchLink G S x y → 0 ≤ lo s(x, y)) (hH : 0 ≤ H) (hκ : κ = -H) :
    PortPart G lo hi S p q A L g κ H Z := by
  subst hκ
  refine ⟨h.main.1, ?_, hH, le_rfl, h.main.2.2.1⟩
  rw [max_eq_left (by linarith)]
  simpa [sub_eq_add_neg] using closed_three h h0 hH

section Rows

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' : ℝ} {w : Sym2 V → ℝ}

theorem port_row_run (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, PortPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) {B : Finset V} (hB : growthNodes N S ⊆ B) :
    ThreeRowRun G B lo hi N S p q A L g Y (fun _ => o) (fun _ => t) k H' :=
  ⟨fun i hi => (h i hi).run B ((growth_sub hi S).trans hB), fun _ hi => (growth_sub hi S).trans hB, X.frame.first, X.frame.last, X.frame.pos, X.up, X.frame.cut, X.kind,
    fun i hi x y hx hy h => ⟨X.frame.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, X.frame.cap⟩

theorem port_row_sub {i : ℕ} (hi' : i ≤ N) (hw : GrowthOk G (growthNodes N S) lo hi w) : GrowthOk G (S i) lo hi w := fun a b h => hw a b ⟨h.1, growth_sub hi' S h.2.1, growth_sub hi' S h.2.2⟩

theorem port_low_two (h : ∀ i ≤ N, PortPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    missLow G N p q H' (fun _ => o) Y w ≤ 2 * growthAll N A fun _ => o := by
  unfold missLow growthAll
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (min_le_right _ _))
  have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
  exact (h j hj).two w (port_row_sub hj hw)

/-- **A row as in `EstimatesThreeRow`**, with the least-link bound, and with the gap `κ'` of its closed tours. -/
theorem port_light (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, PortPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) {g' κ' d : ℝ} (h0 : 0 ≤ g')
    (h1 : g' ≤ ∑ j ∈ Finset.range N, threeGain o t (L j) (g j) + g N) (h2 : g' ≤ ∑ j ∈ Finset.range N, threeGain o t (L (j + 1)) (g (j + 1)) + g 0)
    (d0 : 0 ≤ d) (hd : ∀ i ≤ N, -d ≤ κ i) (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - (N + 1) * d - 4 * o) :
    PortPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A fun _ => o) (threeLoop N g (fun _ => o) fun _ => t) g' κ' H' (missLow G N p q H' (fun _ => o) Y) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have H0 : 0 ≤ H' := by have := F.cap 0 F.some; beta_reduce at this; linarith
  refine ⟨fun B hB => (port_row_run X h hB).join h0 h1 h2, ?_, H0, k1, fun w hw => port_low_two h hw⟩
  have C := closed_row F fun i hi => (h i hi).off
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q H' (fun _ => o) Y w ≤ closedWalk G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
      missLow G N p q H' (fun _ => o) Y w + max 0 κ' ≤ closedRound G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
      missLow G N p q H' (fun _ => o) Y w + κ' ≤ closedSplit G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w := fun w hw => by
    obtain ⟨a, b, c⟩ := closed_ge_low (Z := Y) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(h i hi).gap]⟩
    rcases k2 with e | k2
    · rw [e, max_eq_left (by linarith)]
      exact ⟨a, by linarith, by linarith⟩
    · obtain ⟨b', c'⟩ := closed_round_ge (z := fun i => Y i w - d) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw (fun i hi =>
        ⟨by linarith, by linarith [le_max_left 0 (κ i)], by linarith [hd i hi]⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b' c'
      push_cast at b' c'
      unfold missLow at *
      refine ⟨a, ?_, by linarith⟩
      rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
  exact ⟨C.memp, C.memq, fun w hw μ U ho => (low w hw).1.trans (C.walk w hw μ U ho), fun w hw μ U he J => (low w hw).2.1.trans (C.round w hw μ U he J), fun w hw μ U he => (low w hw).2.2.trans (C.split w hw μ U he)⟩

/-- What the offline bound of a long row counts for coming back to the same port of a part: `3/10 o` at each inner part. -/
noncomputable def portKap (N : ℕ) (o : ℝ) (i : ℕ) : ℝ := if 0 < i ∧ i < N then 3 / 10 * o else 0

/-- **A row whose inner cuts are pairs or have three links, at the critical growth**: with the bound `portTour` for tours. -/
theorem port_long (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, PortPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (ht : t ≤ 201 / 100 * o)
    (hk : ∀ i, 0 < i → i + 1 < N → k i = .pair ∨ k i = .three) (hL : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N) {g' κ' L' : ℝ} (g0 : 0 ≤ g')
    (h1 : g' ≤ ∑ j ∈ Finset.range (N + 1), g j + (297 / 10000 * N - 6 / 25) * o) (h2 : threeLoop N g (fun _ => o) (fun _ => t) + N * o / 10000 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (49 / 100 * N - 4) * o) :
    PortPart G lo hi (growthNodes N S) (p 0) (p N) (∑ j ∈ Finset.range (N + 1), A j + 3 / 2 * (N * o)) L' g' κ' H' (portTour G N p q H' o Y (portKap N o)) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have No : 0 ≤ N * o := by positivity
  have H0 : 0 ≤ H' := by have := F.cap 0 F.some; beta_reduce at this; linarith
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have u0 : ∀ i, 0 ≤ portKap N o i ∧ portKap N o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have u1 : ∀ i ≤ N, portKap N o i ≤ κ i := fun i hi' => by
    unfold portKap; split_ifs with c
    · exact (hL i c.1 c.2).2
    · have : i = 0 ∨ i = N := by omega
      rcases this with rfl | rfl <;> assumption
  have R : ∀ B, growthNodes N S ⊆ B → PortRow G B lo hi N S p q A L g (portKap N o) Y o t k H' := fun B hB =>
    ⟨port_row_run X h hB, ht, fun i _ => (u0 i).1, fun i a b => ⟨(hL i a b).1, by unfold portKap; rw [ite_eq_left ⟨a, b⟩]⟩, hk⟩
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q H' (fun _ => o) Y w ≤ portTour G N p q H' o Y (portKap N o) w := fun w hw =>
    (closed_ge_low (Z := Y) (X := Y) (C := fun i w => Y i w + portKap N o i) (D := fun i w => Y i w + portKap N o i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, by linarith [(h i hi).posH, (u0 i).1]⟩).1
  have ok : ∀ B w, growthNodes N S ⊆ B → GrowthOk G B lo hi w → GrowthOk G (growthNodes N S) lo hi w := fun B w hB hw a b h => hw a b ⟨h.1, hB h.2.1, hB h.2.2⟩
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => by
    have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    exact ((h j hj).run _ (growth_sub hj S)).posA
  have paid : ∀ A g : ℕ → ℝ, portPaid N A g 0 = (∑ j ∈ Finset.range (N + 1), A j) / 5000 + ∑ j ∈ Finset.range (N + 1), g j := fun A g => by
    unfold portPaid; rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_div]
  have T0 : 0 ≤ threeLoop N g (fun _ => o) fun _ => t := le_max_left _ _
  have all : growthAll N A (fun _ => o) = ∑ j ∈ Finset.range (N + 1), A j + N * o := by unfold growthAll; simp
  have sumκ : ∑ i ∈ Finset.range (N + 1), portKap N o i ≤ 3 / 10 * (N * o) := by
    rw [Finset.sum_range_succ', show portKap N o 0 = 0 by simp [portKap], add_zero]
    have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => portKap N o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
    rw [Finset.card_range, nsmul_eq_mul] at this
    linarith
  have up : ∀ w, GrowthOk G (growthNodes N S) lo hi w → portTour G N p q H' o Y (portKap N o) w ≤ missLow G N p q H' (fun _ => o) Y w + 51 / 100 * (N * o) := fun w hw => by
    linarith [(R _ subset_rfl).walk_le hw]
  have κ1 : ∀ i ≤ N, portKap N o i ≤ 99 / 100 * o := fun i _ => by linarith [(u0 i).2]
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by linarith, by unfold threeW; linarith, by linarith, ?_, ?_, ?_, ?_⟩, ?_, H0, by linarith, fun w hw => ?_⟩
  · refine ((R B hB).through F.some).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := (R B hB).arrive_le_walk F hw κ1
    rw [threeRow_thru, paid]
    linarith
  · have h := (R B hB).rev.through F.some
    simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← F.first, ← F.last] at h
    refine h.mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := (R B hB).back_le_walk F hw κ1
    rw [threeRow_thru]
    rw [paid, growth_sum_rev, growth_sum_rev]
    linarith
  · refine (R B hB).row.circle.mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    rw [all]; linarith
  · have c := (R B hB).row.rev.circle
    have e : threeLoop N (fun j => g (N - j)) (fun _ => o) (fun _ => t) = threeLoop N g (fun _ => o) fun _ => t := by unfold threeLoop; rw [growth_sum_rev N g]
    have e2 := miss_low_rev (G := G) (N := N) (p := p) (q := q) (H := H') (ω := fun _ => o) (Z := Y)
    have e3 := firstLinks_all_rev N A fun _ => o
    beta_reduce at e2 e3
    simp only [firstLinks_nodes_rev, Nat.sub_zero, ← F.last, e, e2, e3] at c
    refine c.mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    rw [all]; linarith
  · have K : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (fun w => Y i w + portKap N o i) (fun w => Y i w + portKap N o i) := fun i hi' => by
      have O := (h i hi').off
      have := u1 i hi'
      exact ⟨O.memp, O.memq, O.walk, fun w hw μ U he J => le_trans (by linarith [le_max_right 0 (κ i)]) (O.round w hw μ U he J), fun w hw μ U he => le_trans (by linarith) (O.split w hw μ U he)⟩
    have C := closed_row F K
    have gap : ∀ w, GrowthOk G (growthNodes N S) lo hi w →
        portTour G N p q H' o Y (portKap N o) w + κ' ≤ closedRound G N p q H' (fun _ => o) Y (fun i w => Y i w + portKap N o i) (fun i w => Y i w + portKap N o i) w ∧
        portTour G N p q H' o Y (portKap N o) w + κ' ≤ closedSplit G N p q H' (fun _ => o) Y (fun i w => Y i w + portKap N o i) (fun i w => Y i w + portKap N o i) w := fun w hw => by
      obtain ⟨b, c⟩ := closed_round_ge (z := fun i => Y i w) (X := Y) (C := fun i w => Y i w + portKap N o i) (D := fun i w => Y i w + portKap N o i) F hm hw (fun i _ =>
        ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, le_add_of_nonneg_right (u0 i).1⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      have u := up w hw
      unfold missLow at u
      constructor <;> linarith
    rw [max_eq_right k0]
    exact ⟨C.memp, C.memq, C.walk, fun w hw μ U he J => (gap w hw).1.trans (C.round w hw μ U he J), fun w hw μ U he => (gap w hw).2.trans (C.split w hw μ U he)⟩
  · have a := up w hw
    have b := port_low_two (H' := H') (o := o) h hw
    rw [all] at b
    linarith

end Rows

end Nest

/-! ## Rows of any depth, and the strategy -/

section Deep

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows.**  A part is one of `EstimatesThreeRow`; or a row with the least-link bound (`light`, as in that file); or a row whose inner cuts are pairs or have three links, with the bound for tours (`long`, new here). -/
inductive PortNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | old {S : Finset V} {p q : V} {A L g H κ : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : ThreePart G lo hi S p q A L g H Z) (h0 : ∀ x y, BranchLink G S x y → 0 ≤ lo s(x, y)) (hH : 0 ≤ H) (hκ : κ = -H) :
      PortNest G lo hi S p q A L g κ H Z
  | light {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' g' κ' d : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → PortNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (h0 : 0 ≤ g')
      (h1 : g' ≤ ∑ j ∈ Finset.range N, threeGain o t (L j) (g j) + g N) (h2 : g' ≤ ∑ j ∈ Finset.range N, threeGain o t (L (j + 1)) (g (j + 1)) + g 0)
      (d0 : 0 ≤ d) (hd : ∀ i ≤ N, -d ≤ κ i) (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - (N + 1) * d - 4 * o) :
      PortNest G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A fun _ => o) (threeLoop N g (fun _ => o) fun _ => t) g' κ' H' (missLow G N p q H' (fun _ => o) Y)
  | long {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' g' κ' L' : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → PortNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (ht : t ≤ 201 / 100 * o)
      (hk : ∀ i, 0 < i → i + 1 < N → k i = .pair ∨ k i = .three) (hL : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N) (g0 : 0 ≤ g')
      (h1 : g' ≤ ∑ j ∈ Finset.range (N + 1), g j + (297 / 10000 * N - 6 / 25) * o) (h2 : threeLoop N g (fun _ => o) (fun _ => t) + N * o / 10000 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (49 / 100 * N - 4) * o) :
      PortNest G lo hi (growthNodes N S) (p 0) (p N) (∑ j ∈ Finset.range (N + 1), A j + 3 / 2 * (N * o)) L' g' κ' H' (portTour G N p q H' o Y (portKap N o))

theorem PortNest.part {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : PortNest G lo hi S p q A L g κ H Y) : PortPart G lo hi S p q A L g κ H Y := by
  induction h with
  | old h h0 hH hκ => exact port_part_old h h0 hH hκ
  | light X h h0 h1 h2 d0 hd k1 k2 ih => exact port_light X ih h0 h1 h2 d0 hd k1 k2
  | long X h ht hk hL h0 hN g0 h1 h2 k0 k1 ih => exact port_long X ih ht hk hL h0 hN g0 h1 h2 k0 k1

/-- A copy of nested rows inside another graph. -/
theorem PortNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L g κ H : ℝ}
    {Y : (Sym2 V → ℝ) → ℝ} (h : PortNest G lo hi S p q A L g κ H Y) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ A' Y', PortNest G' lo' hi' (S.map f) (f p) (f q) A' L g κ H Y' := by
  induction h with
  | old h h0 hH hκ =>
    intro hf
    obtain ⟨Z', hZ'⟩ := h.copy f hf
    refine ⟨_, Z', .old hZ' (fun x y hxy => ?_) hH hκ⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hxy.2.1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hxy.2.2
    have := (hf a ha b hb).1.1 hxy.1
    rw [((hf a ha b hb).2 this).1]
    exact h0 a b ⟨this, ha, hb⟩
  | @light N S p q A L g κ H Y o t k H' g' κ' d X h h0 h1 h2 d0 hd k1 k2 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, PortNest.light (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' h0 h1 h2 d0 hd k1 k2⟩
  | @long N S p q A L g κ H Y o t k H' g' κ' L' X h ht hk hL h0 hN g0 h1 h2 k0 k1 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, PortNest.long (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' ht hk hL h0 hN g0 h1 h2 k0 k1⟩

/-- **Nested rows of this file with nodes `S`** from `p` to `q`. -/
def PortChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L g κ H Y, PortNest G lo hi S p q A L g κ H Y

/-- **A plan for nested rows**, from one end to the other. -/
theorem PortChain.plan {S : Finset V} {p q : V} (h : PortChain G lo hi S p q) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, L, g, κ, H, Y, h⟩ := h
  have P := h.part
  have R := P.run S subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw Q hQ => ((t2 w).2.2 hw).trans ?_⟩
  have key : Y w ≤ walkWeight w Q := by
    by_cases hpq : p = q
    · subst hpq
      exact (le_add_of_nonneg_right (le_max_left 0 κ)).trans (closed_round_le P.off hw hQ)
    · exact closed_walk_le P.off hpq hw hQ
  have := P.two w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

end Deep

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def PortNested (K : Known) : Prop := PortChain K.G K.lo K.hi Finset.univ K.s K.t

theorem port_global {K : Known} (h : PortNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Nested rows with pairs and three-link cuts next to each other, of any length and at any growth of the weights**: `growthRule` has ratio at most `2 - 1/10000`, for all true weights. -/
theorem port_nested (h : PortNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (port_global h)).trans (min_le_right _ _)

/-- **No family of these instances, or of those of `EstimatesThreeRow`, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/10000`. -/
theorem portPlans_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (PortNested I.known ∨ ThreeTree I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  by_cases c : ∃ I : Instance, PortNested I.known ∧ v ≤ ratio growthRule I
  · obtain ⟨I, h1, h2⟩ := c
    exact h2.trans (port_nested h1)
  · obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
    rcases h1 with h1 | h1
    · exact absurd ⟨I, h1, h2⟩ c
    · obtain ⟨T, hT⟩ : ∃ T, ModesGlobal I.known growthRatio T := by
        rcases h1 with h | h | ⟨C, hC, h⟩
        · exact threeRow_global h
        · rcases h with h | (h | h | ⟨C, hC, h⟩) | ⟨C, hC, h⟩
          exacts [miss_global h, middle_global h, mixed_global h, middle_layout_plan hC h, miss_layout_plan hC h]
        · exact threeRow_layout_plan hC h
      exact h2.trans (((growthRule_of_plan I).2.2 ⟨T, hT⟩).trans (min_le_right _ _))

end Rule

/-! ## The numbers from level to level -/

section Numbers

/-- **What is kept from level to level**, against the weight `o` of the next cuts.  First: a round trip is cheap, or a walk gains enough, or the row is critical and its closed tours have a gap.  Second: what is needed for this gap one level later. -/
def PortInv (o L g κ : ℝ) : Prop :=
  0 ≤ g ∧ -o ≤ κ ∧ (L ≤ 17 / 20 * o ∨ 27 / 1000 * o ≤ g ∨ (L + g ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ)) ∧ (L ≤ 17 / 20 * o ∨ 1 / 10 * o ≤ g ∨ -(3 / 10 * o) ≤ κ)

/-- What a row of `m` equal boxes, with the least-link bound, gains. -/
noncomputable def portLightGain (m : ℕ) (o L g : ℝ) : ℝ := threeGain o (2 * (1001 / 1000) * o) 0 0 + m * threeGain o (2 * (1001 / 1000) * o) L g

/-- What a round trip through a row of `m` equal boxes costs more. -/
noncomputable def portLoop (m : ℕ) (o g : ℝ) : ℝ := max 0 ((m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - m * g)

theorem port_light_gain {m : ℕ} {o L g κ : ℝ} (o0 : 0 < o) (h : PortInv o L g κ) (hc : L ≤ 17 / 20 * o ∨ 27 / 1000 * o ≤ g) :
    6658 / 10000 * o ≤ portLightGain m o L g ∧ 6658 / 10000 * o + m * (g - 11 / 5000 * o) ≤ portLightGain m o L g ∧ (L ≤ 17 / 20 * o → 6658 / 10000 * o + 99 / 1000 * (m * o) ≤ portLightGain m o L g) := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a := threeGain_zero o
  obtain ⟨g1, g2⟩ := threeGain_ge o L g
  obtain ⟨g0, -⟩ := h
  have b1 := mul_le_mul_of_nonneg_left g1 m0
  have b2 : L ≤ 17 / 20 * o → m * (99 / 1000 * o) ≤ m * threeGain o (2 * (1001 / 1000) * o) L g := fun hL => mul_le_mul_of_nonneg_left (by linarith) m0
  unfold portLightGain
  refine ⟨?_, by linarith, fun hL => by linarith [b2 hL]⟩
  rcases hc with hL | hg
  · linarith [b2 hL, mul_nonneg m0 o0.le]
  · linarith [mul_nonneg m0 (show 0 ≤ g - 11 / 5000 * o by linarith)]

/-- **A row with the least-link bound keeps `PortInv`**, whatever the next weight `o'` is. -/
theorem port_light_step {m : ℕ} (hm : 251 ≤ m) {o o' L g κ : ℝ} (o0 : 0 < o) (o1 : 0 < o') (h : PortInv o L g κ) (hc : L ≤ 17 / 20 * o ∨ 27 / 1000 * o ≤ g) :
    ∃ d κ', 0 ≤ d ∧ -d ≤ κ ∧ -o' ≤ κ' ∧ (κ' = -o' ∨ κ' ≤ ((m : ℝ) + 1) * o - ((m : ℝ) + 1 + 1) * d - 4 * o) ∧ PortInv o' (portLoop m o g) (portLightGain m o L g) κ' := by
  obtain ⟨a1, a2, a3⟩ := port_light_gain (m := m) o0 h hc
  obtain ⟨g0, hκ, h1, h2⟩ := h
  have m1 : (251 : ℝ) ≤ m := by exact_mod_cast hm
  have P0 : 251 * o ≤ m * o := mul_le_mul_of_nonneg_right m1 o0.le
  have Q0 : 0 ≤ m * g := by positivity
  have m0 : (0 : ℝ) ≤ m := by linarith
  have Q1 : 27 / 1000 * o ≤ g → 27 / 1000 * (m * o) ≤ m * g := fun h => by linarith [mul_le_mul_of_nonneg_left h m0]
  have Q2 : 1 / 10 * o ≤ g → 1 / 10 * (m * o) ≤ m * g := fun h => by linarith [mul_le_mul_of_nonneg_left h m0]
  have l0 : 0 ≤ portLoop m o g := le_max_left _ _
  have l1 : portLoop m o g = 0 ∨ portLoop m o g = (m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - m * g := max_choice _ _
  set P := (m : ℝ) * o
  set Q := (m : ℝ) * g
  set Γ := portLightGain m o L g
  have l2 : portLoop m o g = 0 ∨ portLoop m o g = 5011 / 5000 * (P + o) - Q := l1.imp id fun h => by rw [h]; ring
  have G2 : 6658 / 10000 * o + Q - 11 / 5000 * P ≤ Γ := by linarith
  have big : 6 / 5 * (P + o) ≤ o' → portLoop m o g ≤ 17 / 20 * o' := fun h => by rcases l2 with e | e <;> rw [e] <;> linarith
  by_cases hk : -(3 / 10 * o) ≤ κ
  · refine ⟨3 / 10 * o, 7 / 10 * P - 18 / 5 * o, by linarith, by linarith, by linarith, Or.inr (le_of_eq (by simp only [P]; ring)), by linarith, by linarith, ?_, Or.inr (Or.inr (by linarith))⟩
    by_cases b : 6 / 5 * (P + o) ≤ o'
    · exact Or.inl (big b)
    by_cases c : 27 / 1000 * o' ≤ Γ
    · exact Or.inr (Or.inl c)
    refine Or.inr (Or.inr ⟨?_, by linarith⟩)
    have b := not_le.1 b
    have c := not_le.1 c
    rcases hc with hL | hg
    · linarith [a3 hL]
    · have := Q1 hg
      rcases l2 with e | e <;> rw [e] <;> linarith
  · have hg : 978 / 10000 * P ≤ Γ := by
      rcases h2 with h | h | h
      · linarith [a3 h]
      · linarith [Q2 h]
      · exact absurd h hk
    refine ⟨o, max (-o') (-(5 * o)), o0.le, by linarith, le_max_left _ _, ?_, by linarith, le_max_left _ _, ?_, ?_⟩
    · exact (max_choice (-o') (-(5 * o))).imp id fun e => by rw [e]; linarith
    · by_cases b : 6 / 5 * (P + o) ≤ o'
      · exact Or.inl (big b)
      · exact Or.inr (Or.inl (by linarith [not_le.1 b]))
    · by_cases b : 97 / 100 * P ≤ o'
      · exact Or.inr (Or.inr ((by linarith : -(3 / 10 * o') ≤ -(5 * o)).trans (le_max_right _ _)))
      · exact Or.inr (Or.inl (by linarith [not_le.1 b]))

/-- **A critical row keeps `PortInv`**, whatever the next weight `o'` is. -/
theorem port_long_step {m : ℕ} (hm : 251 ≤ m) {o o' g : ℝ} (o0 : 0 < o) (o1 : 0 < o') (g0 : 0 ≤ g) :
    0 ≤ m * g + (297 / 10000 * ((m : ℝ) + 1) - 6 / 25) * o ∧ 0 ≤ (49 / 100 * ((m : ℝ) + 1) - 4) * o ∧
      PortInv o' (portLoop m o g + ((m : ℝ) + 1) * o / 10000) (m * g + (297 / 10000 * ((m : ℝ) + 1) - 6 / 25) * o) ((49 / 100 * ((m : ℝ) + 1) - 4) * o) := by
  have m1 : (251 : ℝ) ≤ m := by exact_mod_cast hm
  have P0 : 251 * o ≤ m * o := mul_le_mul_of_nonneg_right m1 o0.le
  have Q0 : 0 ≤ m * g := by positivity
  have l1 : portLoop m o g = 0 ∨ portLoop m o g = (m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - m * g := max_choice _ _
  have e1 : (297 / 10000 * ((m : ℝ) + 1) - 6 / 25) * o = 297 / 10000 * (m * o) - 2103 / 10000 * o := by ring
  have e2 : (49 / 100 * ((m : ℝ) + 1) - 4) * o = 49 / 100 * (m * o) - 351 / 100 * o := by ring
  have e3 : ((m : ℝ) + 1) * o / 10000 = (m * o + o) / 10000 := by ring
  rw [e1, e2, e3]
  set P := (m : ℝ) * o
  set Q := (m : ℝ) * g
  have l2 : portLoop m o g = 0 ∨ portLoop m o g = 5011 / 5000 * (P + o) - Q := l1.imp id fun h => by rw [h]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, Or.inr (Or.inr (by linarith))⟩
  by_cases b : 6 / 5 * (P + o) ≤ o'
  · left; rcases l2 with e | e <;> rw [e] <;> linarith
  by_cases c : 27 / 1000 * o' ≤ Q + (297 / 10000 * P - 2103 / 10000 * o)
  · exact Or.inr (Or.inl c)
  have b := not_le.1 b
  have c := not_le.1 c
  refine Or.inr (Or.inr ⟨?_, by linarith⟩)
  rcases l2 with e | e <;> rw [e] <;> linarith

end Numbers

/-! ## The instances exist -/

/-- The box consists of nested rows of this file with the numbers `L`, `g`, `κ`, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def PortGood (X : GrowthBox) (L g κ H : ℝ) : Prop :=
  (∃ A Y, @PortNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L g κ H Y) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **Which cuts may be of which kind** in a row with `M` boxes: the first and the last cut have all links (there one part is a single node); every other cut is a pair or has three links. -/
def PortPattern (M : ℕ) (k : ℕ → MissKind) : Prop := ∀ i ≤ M, (k i = .full ∧ (i = 0 ∨ i = M)) ∨ ((k i = .pair ∨ k i = .three) ∧ 1 ≤ i ∧ i < M)

theorem PortPattern.three {M : ℕ} {k : ℕ → MissKind} (h : PortPattern M k) : ThreePattern M k := fun i hi => (h i hi).imp And.left fun h => ⟨Or.inr h.1, h.2⟩

/-- A number of the inner parts of a row, and `0` at both ends. -/
noncomputable def portInner (M : ℕ) (r : ℝ) (i : ℕ) : ℝ := if 1 ≤ i ∧ i ≤ M then r else 0

theorem port_inner_mid {M i : ℕ} (r : ℝ) (h : i < M) : portInner M r (i + 1) = r := ite_eq_left ⟨by omega, by omega⟩
theorem port_inner_zero (M : ℕ) (r : ℝ) : portInner M r 0 = 0 := ite_eq_right (by omega)
theorem port_inner_last (M : ℕ) (r : ℝ) : portInner M r (M + 1) = 0 := ite_eq_right (by omega)

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes with the same numbers**: its layout, its parts and its links. -/
theorem port_box_row {L g κ H : ℝ} (h : ∀ j, PortGood (X j) L g κ H) {o H' : ℝ} (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') :
    (∀ a b, (missBox X o c k).G.Adj a b → 0 < (missBox X o c k).lo s(a, b) ∧ (missBox X o c k).lo s(a, b) ≤ (missBox X o c k).hi s(a, b) ∧ (missBox X o c k).hi s(a, b) ≤ 2 * (missBox X o c k).lo s(a, b)) ∧
    (missBox X o c k).port false ≠ (missBox X o c k).port true ∧
    ∃ (S : ℕ → Finset (GrowthSum X)) (a h' : ℕ → ℝ) (y : ℕ → (Sym2 (GrowthSum X) → ℝ) → ℝ), (∀ i u, u ∈ S i ↔ growthPos u = i) ∧
      ThreeLayout (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => o) (fun _ => 2 * (1001 / 1000) * o) k H' ∧
      ∀ i ≤ M + 1, @PortNest _ (missBox X o c k).dec (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (S i) (firstDoor X false i) (firstDoor X true i) (a i) (portInner M L i) (portInner M g i) (portInner M κ i) (h' i) (y i) := by
  have cω : ∀ e, o ≤ c e * o ∧ c e * o ≤ 1001 / 1000 * o := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨fun u v huv => ?_, ?_, ?_⟩
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
    rcases miss_adj_sub (show missAdj X k u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (cω s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  · intro h; cases h
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c k).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have node : ∀ v, PortNest G l u' {v} v v 0 0 0 0 0 fun _ => 0 := fun v => by
    have := ThreePart.old (MissPart.middle (.node (G := G) (lo := l) (hi := u') v))
    rw [mul_zero] at this
    exact .old this (fun x y hxy => absurd ((Finset.mem_singleton.1 hxy.2.1).trans (Finset.mem_singleton.1 hxy.2.2).symm) hxy.1.ne) le_rfl neg_zero.symm
  have parts : ∀ i, ∃ a h' y, i ≤ M + 1 → PortNest G l u' (S i) (firstDoor X false i) (firstDoor X true i) a (portInner M L i) (portInner M g i) (portInner M κ i) h' y ∧ h' ≤ o := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e, port_inner_zero, port_inner_zero, port_inner_zero]; exact node _
      · refine ⟨0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last, port_inner_last, port_inner_last, port_inner_last]; exact node _
      · obtain ⟨⟨a, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨a', z', hz'⟩ := hP.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
          rcases miss_adj_sub (show missAdj X k _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a', H, z', fun _ => ⟨?_, hH⟩⟩
        have e : S (j + 1) = Finset.univ.map f := by
          ext u
          simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
            · exact absurd hu (by simp [growthPos])
            · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
            · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
              exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩; rfl
        rw [e, firstLinks_door_box, firstLinks_door_box, port_inner_mid _ j.isLt, port_inner_mid _ j.isLt, port_inner_mid _ j.isLt]; exact hz'
    · exact ⟨0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a h' y hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  refine ⟨S, a, h', y, hS, ?_, fun i hi => (hP i hi).1⟩
  refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of (fun i hi => (hk i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
    fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => hH'⟩,
    fun _ _ => ⟨by linarith, by linarith⟩, fun i hi => (hk i (by omega)).elim Or.inl And.left, fun i hi x y hx hy _ => ?_⟩
  · show o ≤ l s(x, y)
    rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
    exact (cω _).1
  · show u' s(x, y) ≤ 2 * (1001 / 1000) * o
    rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
    linarith [(cω s(x, y)).2]

theorem port_sum_mid (M : ℕ) (f : ℕ → ℝ) {r : ℝ} (h : ∀ i < M, f (i + 1) = r) : ∑ j ∈ Finset.range (M + 1), f j = f 0 + M * r ∧ ∑ j ∈ Finset.range (M + 1), f (j + 1) = M * r + f (M + 1) := by
  have e : ∑ j ∈ Finset.range M, f (j + 1) = M * r := by
    rw [Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)]; simp
  exact ⟨by rw [Finset.sum_range_succ', e, add_comm], by rw [Finset.sum_range_succ, e]⟩

theorem port_inner_loop (M : ℕ) (o g : ℝ) : threeLoop (M + 1) (portInner M g) (fun _ => o) (fun _ => 2 * (1001 / 1000) * o) = portLoop M o g := by
  have e : ∑ j ∈ Finset.range (M + 1 + 1), portInner M g j = M * g := by
    rw [Finset.sum_range_succ, (port_sum_mid M (portInner M g) fun i hi => port_inner_mid g hi).1, port_inner_zero, port_inner_last]; ring
  unfold threeLoop portLoop
  rw [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; rfl

/-- **A row of boxes with the least-link bound.** -/
theorem port_box_light {L g κ H : ℝ} (h : ∀ j, PortGood (X j) L g κ H) {o H' : ℝ} (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') (hg : 0 ≤ portLightGain M o L g) {d κ' : ℝ} (d0 : 0 ≤ d) (hd : -d ≤ κ) (k1 : -H' ≤ κ')
    (k2 : κ' = -H' ∨ κ' ≤ ((M : ℝ) + 1) * o - ((M : ℝ) + 1 + 1) * d - 4 * o) : PortGood (missBox X o c k) (portLoop M o g) (portLightGain M o L g) κ' H' := by
  obtain ⟨r1, r2, S, a, h', y, hS, K, P⟩ := port_box_row h h0 hH hc hk hH'
  refine ⟨?_, r1, r2⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  obtain ⟨s1, s2⟩ := port_sum_mid M (fun j => threeGain o (2 * (1001 / 1000) * o) (portInner M L j) (portInner M g j)) (r := threeGain o (2 * (1001 / 1000) * o) L g) fun i hi => by
    rw [port_inner_mid _ hi, port_inner_mid _ hi]
  have := PortNest.light (V := GrowthSum X) (G := (missBox X o c k).G) (g' := portLightGain M o L g) (κ' := κ') (d := d) K P hg (by rw [s1, port_inner_zero, port_inner_zero, port_inner_last, add_zero]; exact le_rfl)
    (by rw [s2, port_inner_zero, port_inner_last, port_inner_last, add_zero, add_comm]; exact le_rfl) d0 (fun i _ => by unfold portInner; split_ifs <;> linarith) k1 (by push_cast; exact k2)
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last, port_inner_loop] at this
  exact ⟨_, _, this⟩

/-- **A row of boxes at the critical growth**, whose inner cuts are pairs or have three links. -/
theorem port_box_long {L g κ H : ℝ} (h : ∀ j, PortGood (X j) L g κ H) {o H' : ℝ} (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000)
    {k : ℕ → MissKind} (hk : PortPattern M k) (hH' : 9 / 5 * o ≤ H') (hL : L + g ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ) (hg : 0 ≤ M * g + (297 / 10000 * ((M : ℝ) + 1) - 6 / 25) * o)
    (k0 : 0 ≤ (49 / 100 * ((M : ℝ) + 1) - 4) * o) :
    PortGood (missBox X o c k) (portLoop M o g + ((M : ℝ) + 1) * o / 10000) (M * g + (297 / 10000 * ((M : ℝ) + 1) - 6 / 25) * o) ((49 / 100 * ((M : ℝ) + 1) - 4) * o) H' := by
  obtain ⟨r1, r2, S, a, h', y, hS, K, P⟩ := port_box_row h h0 hH hc hk.three hH'
  refine ⟨?_, r1, r2⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  have s : ∑ j ∈ Finset.range (M + 1 + 1), portInner M g j = M * g := by
    rw [Finset.sum_range_succ, (port_sum_mid M (portInner M g) fun i hi => port_inner_mid g hi).1, port_inner_zero, port_inner_last]; ring
  have := PortNest.long (V := GrowthSum X) (G := (missBox X o c k).G) (g' := M * g + (297 / 10000 * ((M : ℝ) + 1) - 6 / 25) * o) (κ' := (49 / 100 * ((M : ℝ) + 1) - 4) * o) (L' := portLoop M o g + ((M : ℝ) + 1) * o / 10000) K P (by linarith)
    (fun i i0 i1 => by
      rcases hk i (by omega) with h | h
      · omega
      · exact h.1)
    (fun i i0 i1 => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [port_inner_mid _ (by omega), port_inner_mid _ (by omega), port_inner_mid _ (by omega)]; exact hL)
    (port_inner_zero _ _).ge (port_inner_last _ _).ge hg (by rw [s]; push_cast; exact le_rfl) (by rw [port_inner_loop]; push_cast; exact le_rfl) k0 (by push_cast; exact le_rfl)
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, this⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem PortGood.chain {X : GrowthBox} {L g κ H : ℝ} (h : PortGood X L g κ H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    PortChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨A', Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A', L, g, κ, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem PortGood.nested {X : GrowthBox} {L g κ H : ℝ} (h : PortGood X L g κ H) {K : Known} (hK : FirstCopy X K) : PortNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold PortNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-! ## Levels of every depth -/

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of `m` boxes of level `n`, which may differ; its inner cuts are pairs or have three links, in any order, each row its own; every link has a lower
end of its own in `[o n, 1001/1000 o n]`, and twice that as upper end. -/
inductive PortLevels (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : PortLevels m o 0 (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
  | succ {n : ℕ} {X : Fin m → GrowthBox} (h : ∀ j, PortLevels m o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {k : ℕ → MissKind} (hk : PortPattern m k) :
      PortLevels m o (n + 1) (missBox X (o n) c k)

theorem PortLevels.three {m : ℕ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : PortLevels m o n X) : ThreeLevels m o n X := by
  induction h with
  | zero => exact .zero
  | succ h hc hk ih => exact .succ ih hc hk.three

/-- **Every level of long rows is good**, for all weights that grow by `9/5` or more: the numbers depend on the level only. -/
theorem portLevels_good {m : ℕ} (hm : 251 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) :
    ∃ L g κ, PortInv (o n) L g κ ∧ ∀ X, PortLevels m o n X → PortGood X L g κ (o n) := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  induction n with
  | zero =>
    have a := threeGain_zero 1
    have zero := threeBox_good (M := 0) (X := fun j => j.elim0) (L := fun j => j.elim0) (g := fun j => j.elim0) (H := fun j => j.elim0) (fun j => j.elim0) one_pos (fun j => j.elim0) (lam := 1001 / 1000) (by norm_num)
      (c := fun _ => 1) (fun _ => by norm_num) (κ := fun _ => .full) (fun _ _ => Or.inl rfl) (H' := o 0) (by linarith) (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; linarith)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at zero
    refine ⟨max 0 ((((0 : ℕ) : ℝ) + 1) * (2 * (1001 / 1000) * 1 - 1 + 1 / 5000) - 0), threeGain 1 (2 * (1001 / 1000) * 1) 0 0, -o 0, ⟨?_, le_rfl, Or.inl ?_, Or.inl ?_⟩, fun X hX => ?_⟩
    rotate_right
    · cases hX
      obtain ⟨⟨A, Z, hP⟩, z1, z2⟩ := zero
      let dR := (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full).dec
      exact ⟨⟨A, Z, .old hP (fun x y hxy => (z1 x y hxy.1).1.le) (by linarith) rfl⟩, z1, z2⟩
    · linarith
    all_goals exact max_le (by linarith) (by push_cast; linarith)
  | succ n ih =>
    obtain ⟨L, g, κ, inv, ih⟩ := ih
    by_cases hc : L ≤ 17 / 20 * o n ∨ 27 / 1000 * o n ≤ g
    · obtain ⟨d, κ', d0, d1, k1, k2, inv'⟩ := port_light_step hm (pos n) (pos (n + 1)) inv hc
      refine ⟨_, _, κ', inv', fun X hX => ?_⟩
      cases hX with
      | succ hX hc hk => exact port_box_light (fun j => ih _ (hX j)) (pos n) le_rfl hc hk.three (h1 n) inv'.1 d0 d1 k1 k2
    · have crit : L + g ≤ 23 / 20 * o n ∧ 3 / 10 * o n ≤ κ := by
        rcases inv.2.2.1 with h | h | h
        exacts [absurd (Or.inl h) hc, absurd (Or.inr h) hc, h]
      obtain ⟨g1, k1, inv'⟩ := port_long_step hm (pos n) (pos (n + 1)) inv.1
      refine ⟨_, _, _, inv', fun X hX => ?_⟩
      cases hX with
      | succ hX hc hk => exact port_box_long (fun j => ih _ (hX j)) (pos n) le_rfl hc hk (h1 n) crit g1 k1

/-- **Rows of any length, any depth, any growth**: each box is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and `growthRule` has ratio at most `2 - 1/10000` on it for all true weights.  In particular at the critical
growth `o (n + 1) = m o n`. -/
theorem portPlans_levels {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : PortLevels m o n X) : MixedSolved n X := by
  by_cases hs : m ≤ 250
  · exact threeRow_levels hm h0 h1 (Or.inl hs) h.three
  obtain ⟨L, g, κ, -, hX⟩ := portLevels_good (m := m) (by omega) h0 h1 n
  have hX := hX X h
  obtain ⟨K, h2, h3⟩ := miss_known_of hX.2.1 hX.2.2 (fun e _ _ _ h1 h3 _ => (hX.chain e h1 h3).plan) (threeLevels_link h.three)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => port_nested (hX.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := threeLevels_card hm h.three
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Three-link cuts next to each other in rows of any length, at every depth and at the critical growth**: for every `m ≥ 2` and `o n = m ^ (n + 1)` there is a box of level `n + 1` in which all cuts `1, …, m - 1` have exactly three links, and it is solved
with ratio at most `2 - 1/10000`. -/
theorem portPlans_critical {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : ∃ (Y : Fin m → GrowthBox) (c : Sym2 (GrowthSum Y) → ℝ),
    PortLevels m (fun n => (m : ℝ) ^ (n + 1)) (n + 1) (missBox Y ((m : ℝ) ^ (n + 1)) c (threeAll m)) ∧ MixedSolved (n + 1) (missBox Y ((m : ℝ) ^ (n + 1)) c (threeAll m)) ∧
      ∀ i, 1 ≤ i → i < m → MissCut (missBox Y ((m : ℝ) ^ (n + 1)) c (threeAll m)).G (firstDoor Y false) (firstDoor Y true) i .three := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (9 / 5 : ℝ) ≤ (fun n : ℕ => (m : ℝ) ^ (n + 1)) 0 := by simp; linarith
  have h1 : ∀ n : ℕ, 9 / 5 * (fun n : ℕ => (m : ℝ) ^ (n + 1)) n ≤ (fun n : ℕ => (m : ℝ) ^ (n + 1)) (n + 1) := fun n => by
    have : (0 : ℝ) < (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [pow_succ _ (n + 1)]; nlinarith
  have pat : PortPattern m (threeAll m) := fun i hi => by
    by_cases h : 1 ≤ i ∧ i < m
    · exact Or.inr ⟨Or.inr (ite_eq_left h), h⟩
    · exact Or.inl ⟨ite_eq_right h, by omega⟩
  have ex : ∀ n, ∃ X, PortLevels m (fun n => (m : ℝ) ^ (n + 1)) n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ (fun _ => hX) (c := fun _ => 1) (fun _ => by norm_num) pat⟩
  obtain ⟨Y, hY⟩ := ex n
  have lev := PortLevels.succ (m := m) (o := fun n => (m : ℝ) ^ (n + 1)) (fun _ => hY) (c := fun _ => 1) (fun _ => by norm_num) pat
  have ne : Y.port false ≠ Y.port true := by cases hY <;> exact fun h => by cases h
  refine ⟨fun _ => Y, fun _ => 1, lev, portPlans_levels (by omega) h0 h1 lev, fun i i1 i2 => ?_⟩
  have := miss_box_cut_of (X := fun _ : Fin m => Y) (κ := threeAll m) (fun i hi => (threeAll_pattern m i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun _ => ne)
    (g := (missBox (fun _ : Fin m => Y) ((m : ℝ) ^ (n + 1)) (fun _ => 1) (threeAll m)).G) (fun _ _ => Iff.rfl) (i := i) (by omega)
  rwa [show threeAll m i = .three from ite_eq_left ⟨i1, i2⟩] at this

end MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
