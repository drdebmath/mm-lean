module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanTies
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with groups of long-side nodes before the heavy gaps

Hub task #7671 (continues `EstimatesFanTies`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **items (1), (2) and (3) are proved as upper bounds**, for groups whose rungs are all comparable with the heavy gap and for a very light short side; no family that forces `min(ϑ, 2)` was found.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `n` lies between the columns `n` and `n + 1` and has two side links, on the sides `false` (short) and `true` (long).  A **group** before gap `n` is the set of the long-side nodes of the columns `q, …, n`.
`FanGroupsNear c lo q n κ` says: `κ > 0` is at most every rung of the group, both side links of gap `n`, and the long link `q - 1` before the group (if `q ≥ 1`).  **Nothing is asked of the long links inside the group or of the number of its nodes.**

1. **One group, items (1) and (2)** (`fanGroups_one`): `s` on the short side; the short links between `s`, the group and the gap are together at most `κ / 1000`.  One look at all rungs from below gains `κ / 50`.  Ratio at most `min(ϑ, 2) - 1 / (10³³ C)` for `5/3 ≤ ϑ ≤ 2`, if the whole short side is at most `C κ` (`fanGroups_ratio_one`).
   Instances: `n + 1` nodes (two nodes for `n = 1`), any long links between them (`fanGroups_example`).
2. **Any number of groups and heavy gaps, item (3)** (`fanGroups_gain`): groups in different parts of any ladder, the short links below each group together at most `κ / 10¹⁹`; the gain is `(∑ κ) / (2 · 10¹⁹)`.  Blocks with a last group before each heavy gap (`FanGroupsBlocks`): ratio at most `min(ϑ, 2) - 1 / (10⁵⁴ C²)` (`fanGroups_ratio_blocks`).
   Instances: `fanGroups_example_many`.

## Proof

*One group.*  A tour that leaves out one side of the gap enters the group over a rung or over the long link `L` before it (`fanGroups_enter`).  All rungs are seen from the short side.  The robot looks at them, comes back and takes a tour of almost least lower weight, with a small price for tours without a cheap rung and a larger one for tours that also do without `L`.
An offline tour then shares a link with it, or uses a dear rung, or is longer.  No exchange of tours is needed.

*Many groups, light long links* (`fanGroups_step`, a `FanTiesStep`).  Now a tour has to be changed near one gap only.  If the robot's tour uses a dear rung and `Z` a cheap one, one use of each is exchanged (`fanGroups_replace`).  If one of them enters over `L` only, the exchanges of `EstimatesFanTies` are made for the whole group (`fanGroups_swap`, `fanGroups_both`).
The robot looks at `L` or at the rungs where it first can, and again when it comes to the group, by a light way there and back on the side where it is.

*Many groups, long links that add up* (`fanGroups_step_long`).  A tour that leaves out two long links of the group can be made shorter by almost two rungs (`fanGroups_improve`).  So two almost shortest tours share all long links of the group but two, and these pay.

*Any long links* (`fanGroups_scale`, `fanGroups_step_any`).  Either the links of the group are light; or one of them dominates all behind it, and the group is taken behind this link; or the last ones have a light sum that is not small and stays so without any two of them.

## Computation (evidence only, not part of any proof)

One group of 2 or 3 nodes with long links `0`, short side contracted, with and without `L`, one gap, one column behind it, weights from `{1/2, 1, 2}`.  The program computes in floating point the worst ratio of the rule "see all rungs, then the best fixed walk", with three values for each rung seen and the ends of the interval for the other links: up to this grid an **upper bound** on the value of the game, not the value.
Largest numbers: `1.143` for `θ = 5/3` and `1.200` for `θ = 2`, the same for 2 and 3 nodes; for the best fixed walk without a look `1.381` and `1.571`.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "At the gap" means: `n < K`, the start in the columns up to `n` and not in the group, the end behind the gap.

| source | Lean | status |
|---|---|---|
| (none) lists: first and last node with a property, first use of a link, a set of nodes cut out | `fanGroups_split`, `fanGroups_split_last`, `fanGroups_use_split`, `fanGroups_erase` | PROVED (hypotheses: for the first two a node with the property in the list; for the third `modesUse E T ≠ 0`; for the last `¬ P b`, `¬ P r`, a way from `p` to `r`, and entry into `P` only over `b` to `v`) |
| (none) ways along the group; a front of a tour changed at the group | `fanGroups_sweep`, `fanGroups_cross`, `fanGroups_down`, `fanGroups_unhang`, `fanGroups_rotate`, `fanGroups_hang` | PROVED (hypotheses: `RungsLadder`, `n < K`, the start not in the group, the uses named in the statement) |
| (none) two tours changed at the group | `fanGroups_recombine`, `fanGroups_swap`, `fanGroups_both`, `fanGroups_replace` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, at the gap, the uses named in the statement) |
| (none) how a tour enters the group | `fanGroups_enter` | PROVED (hypotheses: `RungsLadder`, at the gap, one side link of the gap unused) |
| (none) the step, light long links | `fanGroups_state`, `fanGroups_reach`, `fanGroups_step` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, `FanGroupsAt`; for the first the choices named in the statement) |
| (none) a part of the group is cut out | `fanGroups_skip` | PROVED (hypotheses: ladder data, `j ≤ K`, links with positive lower ends, lower ends `≥ 0` everywhere, rungs of the columns `i + 1, …, j` `≥ κ`, 3 times the short side links (side `false`) of the group at most `κ`, the walk ends outside the group, and a long link before or behind the group is not used by the walk `Q` when both its ends are in `Q`) |
| (none) the step, long links that add up | `fanGroups_improve`, `fanGroups_step_long` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `n < K`, the start not in the group, the end behind the gap, rungs of the group `≥ κ`, side links of the group together at most `κ / 10⁴` on each side; for `fanGroups_improve` also two long links of the group unused; for the step `θ ≥ 5/3` and the sum without any two links at least `10 γ`, `0 < γ ≤ κ / 10`) |
| (none) which step; the step for any long links | `fanGroups_scale`, `fanGroups_step_any` | PROVED (hypotheses: positive numbers; for the step ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, `FanGroupsNear`, short links of the group together at most `κ / 10¹⁹`) |
| (none) item (3): the gain | `fanGroups_gain` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, gaps between the ends, a start on the long side lies before all groups, `FanGroupsNear` and short links at most `κ / 10¹⁹` at each gap, the groups apart) |
| (none) items (1), (2): the gain | `fanGroups_one` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, start on the side `false` before the gap, end behind it, `FanGroupsNear`, short links between start, group and gap at most `κ / 1000`) |
| (none) items (1), (2): the ratio | `fanGroups_ratio_one` | PROVED (hypotheses: ladder data on all nodes, `5/3 ≤ θ ≤ 2`, `i ≤ n`, `n < k`, `k ≤ K`, `FanGroupsNear`, short links from column `min i q` to the gap together at most `κ / 1000`, `C ≥ 1`, whole short side at most `C κ`) |
| (none) items (1), (2): the instances | `fanGroups_example` | PROVED (hypotheses: rungs, short links, `μ` `> 0`, `ε j ≤ l j`, `C ≥ 1`, `μ ≤ C r j` for the rungs of the group, `1000 C ∑ ε ≤ μ`, `5/3 ≤ θ ≤ 2`, `s` on the short side before the gap, `t` in the column behind it) |
| (none) item (3): plan and ratio | `fanGroups_plan`, `fanGroups_blocks`, `fanGroups_ratio_blocks` | PROVED (hypotheses: ladder data, `5/3 ≤ ϑ ≤ 2`, ends on the side `false` in the columns `i ≤ k`; for the first `FanGroupsNear` and light short links at each gap, the short side at most `D` times the shorter side links, its part between the ends light or at most `D ∑ κ`, `D ≥ 1`; for the others `FanGroupsBlocks`, `N ≥ 1`, `C ≥ 1`) |
| (none) item (3): the instances | `fanGroups_example_many` | PROVED (hypotheses: rungs, short links, `μ` `> 0`, `ε j ≤ l j`, `N ≥ 1`, `C ≥ 1`, `μ ≤ C r j`, `10¹⁹ C ∑ ε ≤ μ` in each block, `5/3 ≤ θ ≤ 2`, `s` left of `t` on the short side) |
| (none) a family of such ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` and bounded `C` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **A group with a rung that is short against the heavy gap** (`κ` is at most every rung of the group), and a group whose next long link to the left is short while the rung behind that link is short too: the group cannot be made longer there.  Only `C` compares; the constant falls like `1 / C`, for many groups like `1 / C²`.
* **A short side that is not light below the group**: at most `κ / 1000` for one group, and only at most `κ / 10¹⁹` (in blocks `μ / (10¹⁹ C)`) for many.  The factor `10¹⁹` comes from the choice of the step for arbitrary long links and is not optimised; with light long links `fanGroups_step` needs `κ / 10⁴`.
* **One group in a longer ladder**: `fanGroups_ratio_one` asks that the whole short side is at most `C κ`.
* **Groups behind a gap**: all conditions look at the group before the gap in the direction from `s` to `t`.  If `t` lies to the left of `s`, the theorems are used for the ladder read from its other end (`RungsLadder.turn`), and then the conditions are on the groups to the right of the gaps.  A mixture of both directions is not covered.
* **Heavy gaps whose long link is shorter than the short one** in `FanGroupsBlocks` (`fanGroups_gain` allows them), different heavy gaps where a gap is more than `C` times the long link before its group, and ladders whose short side changes.
* **Ends on the long side**: for one group `s` is on the short side and `t` on either side; for many groups the gain allows both sides (a start on the long side before all groups), the ratio only the short side.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/


namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGroups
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies

/-! ## Walks: lists -/

section Lists

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {p r x y : V}

/-- Two walks one after the other; the first one is a prefix. -/
theorem fanGroups_glue {l T : List V} (h1 : LooksWay G B p x l) (h2 : LooksWay G B x r T) :
    ∃ M, LooksWay G B p r M ∧ (∀ w, walkWeight w M = walkWeight w l + walkWeight w T) ∧ (∀ v, v ∈ M ↔ v ∈ l ∨ v ∈ T) ∧ l <+: M := by
  refine ⟨_, h1.glue h2, fun w => looks_glue_weight w h1.last h2.head, looks_glue_mem h1.last h2.head, ?_⟩
  obtain ⟨A, T', e1, -, e3⟩ := looks_glue h1.last h2.head
  rw [e3, e1]; exact ⟨T', by simp⟩

/-- The weight of a walk, cut at one step. -/
theorem fanGroups_two (w : Sym2 V → ℝ) (A R : List V) (x y : V) : walkWeight w (A ++ x :: y :: R) = walkWeight w (A ++ [x]) + w s(x, y) + walkWeight w (y :: R) := by
  rw [modes_append_weight]; simp only [walkWeight]; ring

/-- The first node of a walk with a property. -/
theorem fanGroups_split (P : V → Prop) : ∀ Y : List V, (∃ x ∈ Y, P x) → ∃ A z R, Y = A ++ z :: R ∧ (∀ x ∈ A, ¬ P x) ∧ P z
  | [], h => by obtain ⟨x, hx, -⟩ := h; simp at hx
  | a :: Y, h => by
    by_cases ha : P a
    · exact ⟨[], a, Y, rfl, by simp, ha⟩
    · obtain ⟨A, z, R, h1, h2, h3⟩ := fanGroups_split P Y (by
        obtain ⟨x, hx, hP⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [absurd hP ha, ⟨x, hx, hP⟩])
      exact ⟨a :: A, z, R, by rw [h1]; rfl, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [ha, h2 x hx], h3⟩

/-- The last node of a walk with a property. -/
theorem fanGroups_split_last (P : V → Prop) (Y : List V) (h : ∃ x ∈ Y, P x) : ∃ A z R, Y = A ++ z :: R ∧ P z ∧ ∀ x ∈ R, ¬ P x := by
  obtain ⟨A, z, R, h1, h2, h3⟩ := fanGroups_split P Y.reverse (by simpa using h)
  refine ⟨R.reverse, z, A.reverse, ?_, h3, fun x hx => h2 x (List.mem_reverse.1 hx)⟩
  rw [← List.reverse_reverse Y, h1]; simp

/-- A prefix without the node `z` ends before `z`. -/
theorem fanGroups_before {A R π : List V} {z : V} (h : π <+: A ++ z :: R) (hz : z ∉ π) : π <+: A := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append A (z :: R)) with h1 | ⟨S, rfl⟩
  · exact h1
  · have h2 := (List.prefix_append_right_inj A).1 h
    cases S with
    | nil => simp
    | cons s S => exact absurd (by rw [(List.cons_prefix_cons.1 h2).1]; simp) hz

/-- A nonempty list and its last node. -/
theorem fanGroups_concat {A : List V} (h : A ≠ []) : ∃ A' x, A = A' ++ [x] := ⟨A.dropLast, A.getLast h, (List.dropLast_append_getLast h).symm⟩

variable [DecidableEq V]

/-- A step is a use. -/
theorem fanGroups_step_use (A R : List V) (x y : V) : modesUse s(x, y) (A ++ x :: y :: R) ≠ 0 := by
  have := shortSides_use_le s(x, y) (x :: y :: R) A
  rw [shortSides_use, ite_eq_left rfl] at this
  omega

/-- A link with a weight of at least its mark is used. -/
theorem fanGroups_used {E : Sym2 V} {l : List V} (h : ∀ w : Sym2 V → ℝ, (∀ F, 0 ≤ w F) → w E ≤ walkWeight w l) : modesUse E l ≠ 0 := fun h0 => by
  have := h (fanTwoGatesMark E) (fanTwoGates_mark E)
  rw [fanTwoGates_use, h0, show fanTwoGatesMark E E = 1 from ite_eq_left rfl] at this
  norm_num at this

/-- The first use of a link. -/
theorem fanGroups_use_split (E : Sym2 V) : ∀ T : List V, modesUse E T ≠ 0 → ∃ A x y R, T = A ++ x :: y :: R ∧ s(x, y) = E ∧ ∀ π, π <+: T → modesUse E π = 0 → π <+: A ++ [x]
  | [], h => absurd rfl h
  | [_], h => absurd rfl h
  | a :: b :: t, h => by
    by_cases hE : s(a, b) = E
    · refine ⟨[], a, b, t, rfl, hE, fun π h1 h2 => ?_⟩
      match π, h1, h2 with
      | [], _, _ => exact List.nil_prefix
      | [s], h1, _ => rw [(List.cons_prefix_cons.1 h1).1]; exact List.prefix_refl _
      | s :: s' :: π', h1, h2 =>
        obtain ⟨rfl, h3⟩ := List.cons_prefix_cons.1 h1
        obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h3
        rw [shortSides_use, ite_eq_left hE] at h2; omega
    · rw [shortSides_use, ite_eq_right hE, zero_add] at h
      obtain ⟨A, x, y, R, h1, h2, h3⟩ := fanGroups_use_split E (b :: t) h
      refine ⟨a :: A, x, y, R, by rw [h1]; rfl, h2, fun π h4 h5 => ?_⟩
      cases π with
      | nil => exact List.nil_prefix
      | cons s π =>
        obtain ⟨rfl, h6⟩ := List.cons_prefix_cons.1 h4
        refine List.cons_prefix_cons.2 ⟨rfl, h3 π h6 ?_⟩
        have := shortSides_use_le E π [s]
        exact Nat.le_zero.1 (this.trans h5.le)

/-- **A set `P` of nodes is cut out of a walk** that enters and leaves it only over the link from `b` to `v`. -/
theorem fanGroups_erase {P : V → Prop} {b v : V} (hb : ¬ P b) (hr : ¬ P r) : ∀ (Q : List V) (p : V), LooksWay G B p r Q → (∀ x y, modesUse s(x, y) Q ≠ 0 → ¬ P x → P y → x = b ∧ y = v) →
    (¬ P p → ∃ Q₀, LooksWay G B p r Q₀ ∧ (∀ x, x ∈ Q₀ ↔ x ∈ Q ∧ ¬ P x) ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → walkWeight w Q₀ ≤ walkWeight w Q ∧ ((∃ x ∈ Q, P x) → walkWeight w Q₀ + 2 * w s(b, v) ≤ walkWeight w Q)) ∧
      (∀ w : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → P x → w s(x, y) = 0) → walkWeight w Q₀ = walkWeight w Q) ∧ ∀ π, π <+: Q → (∀ x ∈ π, ¬ P x) → π <+: Q₀) ∧
    (P p → ∃ Q₀, LooksWay G B b r Q₀ ∧ (∀ x, x ∈ Q₀ ↔ x = b ∨ x ∈ Q ∧ ¬ P x) ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → walkWeight w Q₀ + w s(b, v) ≤ walkWeight w Q) ∧
      ∀ w : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → P x → w s(x, y) = 0) → walkWeight w Q₀ = walkWeight w Q)
  | [], _, h, _ => absurd h.head (by simp)
  | [z], p, h, _ => by
    obtain rfl : z = p := by simpa using h.head
    obtain rfl : z = r := by simpa using h.last
    refine ⟨fun hp => ⟨[z], h, fun x => ⟨fun hx => ⟨hx, by rw [List.mem_singleton.1 hx]; exact hp⟩, fun hx => hx.1⟩, fun w _ => ⟨le_rfl, fun ⟨x, hx, hx'⟩ => absurd (List.mem_singleton.1 hx ▸ hx') hp⟩, fun _ _ => rfl, fun _ h _ => h⟩, fun hp => absurd hp hr⟩
  | z :: z' :: t, p, h, hu => by
    obtain rfl : z = p := by simpa using h.head
    have hl := (List.isChain_cons_cons.1 h.chain).1
    obtain ⟨-, h2⟩ := fanGate_cut (A := [z]) (x := z') (R := t) h
    have e0 : ∀ w : Sym2 V → ℝ, walkWeight w (z :: z' :: t) = w s(z, z') + walkWeight w (z' :: t) := fun _ => rfl
    have hu' : ∀ x y, modesUse s(x, y) (z' :: t) ≠ 0 → ¬ P x → P y → x = b ∧ y = v := fun x y h3 => hu x y (by rw [shortSides_use]; omega)
    have us : modesUse s(z, z') (z :: z' :: t) ≠ 0 := fanGroups_step_use [] t z z'
    have us' : modesUse s(z', z) (z :: z' :: t) ≠ 0 := by rw [show s(z', z) = s(z, z') from Sym2.eq_swap]; exact us
    obtain ⟨i1, i2⟩ := fanGroups_erase hb hr (z' :: t) z' h2 hu'
    constructor
    · intro hp
      by_cases hz : P z'
      · obtain ⟨rfl, rfl⟩ := hu _ _ us hp hz
        obtain ⟨Q₀, a1, a2, a3, a4⟩ := i2 hz
        have key : ∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → walkWeight w Q₀ + 2 * w s(z, z') ≤ walkWeight w (z :: z' :: t) := fun w hw => by rw [e0]; linarith [a3 w hw]
        refine ⟨Q₀, a1, fun x => ?_, fun w hw => ⟨by linarith [key w hw, hw s(z, z')], fun _ => key w hw⟩, fun w hw => ?_, fun π h3 h4 => ?_⟩
        · rw [a2, List.mem_cons (a := x) (b := z)]
          constructor
          · rintro (rfl | h3)
            exacts [⟨Or.inl rfl, hp⟩, ⟨Or.inr h3.1, h3.2⟩]
          · rintro ⟨h3 | h3, h4⟩
            exacts [Or.inl h3, Or.inr ⟨h3, h4⟩]
        · rw [e0, a4 w hw, show s(z, z') = s(z', z) from Sym2.eq_swap, hw _ _ hl.symm hz, zero_add]
        · match π, h3, h4 with
          | [], _, _ => exact List.nil_prefix
          | [s], h3, _ =>
            rw [(List.cons_prefix_cons.1 h3).1]
            have := a1.head
            cases Q₀ with
            | nil => simp at this
            | cons s' T => rw [show s' = z by simpa using this]; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
          | s :: s' :: π', h3, h4 =>
            have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h3).2).1
            exact absurd hz (h4 z' (by simp [this]))
      · obtain ⟨Q₀, a1, a2, a3, a4, a5⟩ := i1 hz
        obtain ⟨b1, b2⟩ := fanTies_cons hl a1
        refine ⟨z :: Q₀, b1, fun x => ?_, fun w hw => ⟨by rw [e0, b2]; linarith [(a3 w hw).1], fun ⟨x, hx, hx'⟩ => ?_⟩, fun w hw => by rw [e0, b2, a4 w hw], fun π h3 h4 => ?_⟩
        · rw [List.mem_cons, a2, List.mem_cons (a := x) (b := z)]
          constructor
          · rintro (rfl | h3)
            exacts [⟨Or.inl rfl, hp⟩, ⟨Or.inr h3.1, h3.2⟩]
          · rintro ⟨h3 | h3, h4⟩
            exacts [Or.inl h3, Or.inr ⟨h3, h4⟩]
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hx' hp
          · rw [e0, b2]; linarith [(a3 w hw).2 ⟨x, hx, hx'⟩]
        · cases π with
          | nil => exact List.nil_prefix
          | cons s π' =>
            obtain ⟨rfl, h5⟩ := List.cons_prefix_cons.1 h3
            exact List.cons_prefix_cons.2 ⟨rfl, a5 _ h5 fun x hx => h4 x (List.mem_cons_of_mem _ hx)⟩
    · intro hp
      by_cases hz : P z'
      · obtain ⟨Q₀, a1, a2, a3, a4⟩ := i2 hz
        refine ⟨Q₀, a1, fun x => ?_, fun w hw => by rw [e0]; linarith [a3 w hw, hw s(z, z')], fun w hw => by rw [e0, a4 w hw, hw _ _ hl hp, zero_add]⟩
        rw [a2, List.mem_cons (a := x) (b := z)]
        constructor
        · rintro (h3 | h3)
          exacts [Or.inl h3, Or.inr ⟨Or.inr h3.1, h3.2⟩]
        · rintro (h3 | ⟨rfl | h3, h4⟩)
          exacts [Or.inl h3, absurd hp h4, Or.inr ⟨h3, h4⟩]
      · obtain ⟨rfl, rfl⟩ := hu _ _ us' hz hp
        obtain ⟨Q₀, a1, a2, a3, a4, -⟩ := i1 hz
        refine ⟨Q₀, a1, fun x => ?_, fun w hw => by rw [e0, show s(z, z') = s(z', z) from Sym2.eq_swap]; linarith [(a3 w hw).1], fun w hw => by rw [e0, a4 w hw, hw _ _ hl hp, zero_add]⟩
        rw [a2, List.mem_cons (a := x) (b := z)]
        constructor
        · rintro ⟨h3, h4⟩
          exact Or.inr ⟨Or.inr h3, h4⟩
        · rintro (rfl | ⟨rfl | h3, h4⟩)
          exacts [⟨List.mem_cons_self, hz⟩, absurd hp h4, ⟨h3, h4⟩]

end Lists

/-! ## Groups of long-side nodes: ways along a side, neighbours -/

section Side

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {q n : ℕ} {p x y : V}

/-- **The group**: the long-side nodes of the columns `q, …, n`. -/
def fanGroupsTop (c : Bool → ℕ → V) (q n : ℕ) (x : V) : Prop := ∃ i, q ≤ i ∧ i ≤ n ∧ x = c true i

/-- The side links on the side `a` in the columns `q, …, n`. -/
def fanGroupsSum (c : Bool → ℕ → V) (q n : ℕ) (w : Sym2 V → ℝ) (a : Bool) : ℝ := ∑ m ∈ Finset.Ico q n, rungsSide c w a m

/-- What the ways along both sides of the group cost. -/
def fanGroupsWay (c : Bool → ℕ → V) (q n : ℕ) (w : Sym2 V → ℝ) : ℝ := 6 * (fanGroupsSum c q n w false + fanGroupsSum c q n w true)

/-- Weights that live on the links before column `q - 1` only. -/
def FanGroupsLow (K : ℕ) (c : Bool → ℕ → V) (q : ℕ) (w : Sym2 V → ℝ) : Prop := (∀ E, 0 ≤ w E) ∧ ∀ x ∈ oppositeLinks K, q ≤ x.2 + 1 → w (oppositeEdge c x) = 0

/-- Membership in the group. -/
theorem fanGroups_top (H : RungsLadder G B K c) (hn : n ≤ K) {f : Bool} {i : ℕ} (hi : i ≤ K) : fanGroupsTop c q n (c f i) ↔ f = true ∧ q ≤ i ∧ i ≤ n :=
  ⟨fun ⟨j, h1, h2, h3⟩ => by obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi (h2.trans hn) h3; exact ⟨rfl, h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨i, h2, h3, by rw [h1]⟩⟩

/-- The sums are not negative. -/
theorem fanGroups_sum_nonneg {w : Sym2 V → ℝ} (hw : ∀ E, 0 ≤ w E) (a : Bool) : 0 ≤ fanGroupsSum c q n w a := Finset.sum_nonneg fun _ _ => hw _

/-- Low weights vanish at the group. -/
theorem FanGroupsLow.sum {w : Sym2 V → ℝ} (h : FanGroupsLow K c q w) (hn : n ≤ K) (a : Bool) : fanGroupsSum c q n w a = 0 :=
  Finset.sum_eq_zero fun m hm => by
    have := Finset.mem_Ico.1 hm
    exact h.2 (some a, m) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by dsimp only; omega)

/-- Low weights vanish on the rungs of the group. -/
theorem FanGroupsLow.rung {w : Sym2 V → ℝ} (h : FanGroupsLow K c q w) {j : ℕ} (h1 : q ≤ j) (hj : j ≤ K) : rungsRung c w j = 0 := h.2 (none, j) (opposite_links.2 ⟨hj, Or.inl rfl⟩) (by dsimp only; omega)

/-- Low weights vanish on all links of the group. -/
theorem FanGroupsLow.touch {w : Sym2 V → ℝ} (h : FanGroupsLow K c q w) (H : RungsLadder G B K c) (hn : n ≤ K) (hxy : BranchLink G B x y) (hx : fanGroupsTop c q n x) : w s(x, y) = 0 := by
  obtain ⟨i, h1, h2, rfl⟩ := hx
  obtain ⟨f, j, hj, rfl⟩ := (H.mem y).1 hxy.2.2
  rcases H.link_cases (by omega) hj hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rw [Sym2.eq_swap]; exact h.rung h1 hj
  · exact h.2 (some true, i) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by dsimp only; omega)
  · rw [Sym2.eq_swap]; exact h.2 (some true, j) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by dsimp only; omega)

/-- A way up along one side. -/
theorem fanGroups_up (H : RungsLadder G B K c) (a : Bool) {i : ℕ} : ∀ d, i + d ≤ K → ∃ l, LooksWay G B (c a i) (c a (i + d)) l ∧ (∀ w, walkWeight w l = ∑ m ∈ Finset.Ico i (i + d), rungsSide c w a m) ∧ ∀ x, x ∈ l ↔ ∃ m, i ≤ m ∧ m ≤ i + d ∧ x = c a m
  | 0, h => ⟨[c a i], ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact H.node a h⟩, fun w => by simp [walkWeight], fun x => by
      rw [List.mem_singleton]
      exact ⟨fun h => ⟨i, le_rfl, le_rfl, h⟩, fun ⟨m, h1, h2, h3⟩ => by rw [h3, show m = i by omega]⟩⟩
  | d + 1, h => by
    obtain ⟨l, h1, h2, h3⟩ := fanGroups_up H a (i := i) d (by omega)
    obtain ⟨g1, g2⟩ := fanTies_append (H.side a (show i + d < K by omega)) (⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact H.node a (show i + d + 1 ≤ K by omega)⟩ : LooksWay G B (c a (i + d + 1)) (c a (i + d + 1)) [c a (i + d + 1)]) l _ h1
    refine ⟨_, g1, fun w => ?_, fun x => ?_⟩
    · rw [g2, h2, ← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]; simp [walkWeight, rungsSide]
    · rw [List.mem_append, h3, List.mem_singleton]
      constructor
      · rintro (⟨m, m1, m2, m3⟩ | rfl)
        exacts [⟨m, m1, by omega, m3⟩, ⟨i + (d + 1), by omega, le_rfl, rfl⟩]
      · rintro ⟨m, m1, m2, rfl⟩
        rcases m2.lt_or_eq with h4 | h4
        exacts [Or.inl ⟨m, m1, by omega, rfl⟩, Or.inr (by rw [h4]; rfl)]

/-- **A way through all nodes of one side in the columns `q, …, n`**, between any two of them. -/
theorem fanGroups_sweep (H : RungsLadder G B K c) (hn : n ≤ K) (a : Bool) {i j : ℕ} (hi : q ≤ i ∧ i ≤ n) (hj : q ≤ j ∧ j ≤ n) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ x, x ∈ l ↔ ∃ m, q ≤ m ∧ m ≤ n ∧ x = c a m) ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → 0 ≤ walkWeight w l ∧ walkWeight w l ≤ 3 * fanGroupsSum c q n w a) := by
  have up : ∀ {i j}, q ≤ i → i ≤ j → j ≤ n → ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → walkWeight w l ≤ fanGroupsSum c q n w a) ∧ ∀ x, x ∈ l ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ x = c a m := fun {i j} h1 h2 h3 => by
    obtain ⟨l, l1, l2, l3⟩ := fanGroups_up H a (i := i) (j - i) (by omega)
    rw [Nat.add_sub_cancel' h2] at l1 l3
    refine ⟨l, l1, fun w hw => ?_, l3⟩
    rw [l2, Nat.add_sub_cancel' h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h3) fun _ _ _ => hw _
  obtain ⟨l₁, a1, a2, a3⟩ := up le_rfl hi.1 hi.2
  obtain ⟨l₂, b1, b2, b3⟩ := up le_rfl (hi.1.trans hi.2) le_rfl
  obtain ⟨l₃, c1, c2, c3⟩ := up hj.1 hj.2 le_rfl
  obtain ⟨M, m1, m2, m3, -⟩ := fanGroups_glue (ladders_reverse a1) b1
  obtain ⟨L, k1, k2, k3, -⟩ := fanGroups_glue m1 (ladders_reverse c1)
  refine ⟨L, k1, fun x => ?_, fun w hw => ⟨fanTwoGates_nonneg (fun _ _ _ => hw _) L k1.chain, ?_⟩⟩
  · rw [k3, m3, List.mem_reverse, List.mem_reverse, a3, b3, c3]
    constructor
    · rintro ((⟨m, h1, h2, h3⟩ | h) | ⟨m, h1, h2, h3⟩)
      exacts [⟨m, h1, h2.trans hi.2, h3⟩, h, ⟨m, hj.1.trans h1, h2, h3⟩]
    · exact fun h => Or.inl (Or.inr h)
  · rw [k2, m2, looks_reverse, looks_reverse]; linarith [a2 w hw, b2 w hw, c2 w hw]

variable [DecidableEq V]

/-- **Where a walk before the gap enters the group**: over a rung of the group or over the long link before it. -/
theorem fanGroups_nbr (H : RungsLadder G B K c) (hn : n < K) {Q : List V} (hQ : Q.IsChain (BranchLink G B)) (hl : ∀ x ∈ Q, fanTiesLeft c n x) (hu : modesUse s(x, y) Q ≠ 0) (hx : ¬ fanGroupsTop c q n x) (hy : fanGroupsTop c q n y) :
    (∃ i, q ≤ i ∧ i ≤ n ∧ x = c false i ∧ y = c true i ∧ modesUse s(c false i, c true i) Q ≠ 0) ∨ ∃ m, m + 1 = q ∧ x = c true m ∧ y = c true (m + 1) ∧ modesUse s(c true m, c true (m + 1)) Q ≠ 0 := by
  have h1 := fanTwoGates_link Q hQ hu
  have h2 : x ∈ Q := by by_contra h; exact hu (fanTwoGates_absent Q h)
  obtain ⟨f, i, hi, rfl⟩ := hl x h2
  obtain ⟨j, j1, j2, rfl⟩ := hy
  rw [fanGroups_top H hn.le (hi.trans hn.le)] at hx
  rcases H.link_cases (hi.trans hn.le) (j2.trans hn.le) h1 with ⟨h3, rfl⟩ | ⟨rfl, h3⟩
  · obtain rfl : f = false := by
      cases f
      exacts [rfl, absurd ⟨rfl, j1, j2⟩ hx]
    exact Or.inl ⟨i, j1, j2, rfl, rfl, hu⟩
  · have h4 : ¬ q ≤ i := fun h => hx ⟨rfl, h, hi⟩
    obtain rfl : j = i + 1 := by omega
    exact Or.inr ⟨i, by omega, rfl, rfl, hu⟩

end Side

/-! ## The front part of a tour, up to the gap, is changed at the group -/

section Front

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {q m n k : ℕ} {p : V}

/-- **A front**: a walk from `p` to `c a n` through all nodes of the columns `0, …, n` and no others. -/
structure FanGroupsFront (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (n : ℕ) (p : V) (a : Bool) (F : List V) : Prop where
  way : LooksWay G B p (c a n) F
  mem : ∀ x, x ∈ F ↔ fanTiesLeft c n x ∧ x ∈ B

omit [DecidableEq V] in
/-- One node alone is a way. -/
theorem fanGroups_single {x : V} (hx : x ∈ B) : LooksWay G B x x [x] := ⟨rfl, rfl, List.isChain_singleton _, fun y hy => by rw [List.mem_singleton.1 hy]; exact hx⟩

omit [DecidableEq V] in
/-- **Over the rung `k` at the end**: a walk that ends in `c (!a) n` goes on to the rung `k`, over it and to `c a n`, through all nodes of the group. -/
theorem fanGroups_cross (H : RungsLadder G B K c) (hn : n < K) (hk : q ≤ k ∧ k ≤ n) (a : Bool) {F : List V} (hF : LooksWay G B p (c (!a) n) F) :
    ∃ A, LooksWay G B p (c a n) A ∧ (∀ x, x ∈ A ↔ x ∈ F ∨ ∃ f m, q ≤ m ∧ m ≤ n ∧ x = c f m) ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → rungsRung c w k ≤ walkWeight w A ∧ walkWeight w F ≤ walkWeight w A ∧ walkWeight w A ≤ walkWeight w F + rungsRung c w k + fanGroupsWay c q n w) ∧ F <+: A := by
  have hnn : q ≤ n ∧ n ≤ n := ⟨hk.1.trans hk.2, le_rfl⟩
  obtain ⟨S, s1, s2, s3⟩ := fanGroups_sweep H hn.le (!a) hnn hk
  obtain ⟨T, t1, t2, t3⟩ := fanGroups_sweep H hn.le a hk hnn
  have hl : BranchLink G B (c (!a) k) (c a k) := (H.rung a (hk.2.trans hn.le)).symm
  obtain ⟨M, m1, m2, m3, m4⟩ := fanGroups_glue hF s1
  obtain ⟨g1, g2⟩ := fanTies_append hl t1 M p m1
  have hw' : ∀ w : Sym2 V → ℝ, w s(c (!a) k, c a k) = rungsRung c w k := fun w => by
    unfold rungsRung; cases a
    exacts [congrArg w Sym2.eq_swap, rfl]
  refine ⟨_, g1, fun x => ?_, fun w hw => ?_, m4.trans (List.prefix_append _ _)⟩
  · rw [List.mem_append, m3, s2, t2]
    constructor
    · rintro ((h | ⟨m, h⟩) | ⟨m, h⟩)
      exacts [Or.inl h, Or.inr ⟨_, m, h⟩, Or.inr ⟨_, m, h⟩]
    · rintro (h | ⟨f, m, h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hf : f = a
        · subst hf; exact Or.inr ⟨m, h⟩
        · have : f = !a := by cases f <;> cases a <;> simp_all
          subst this; exact Or.inl (Or.inr ⟨m, h⟩)
  · rw [g2, m2, hw' w]
    obtain ⟨u1, u2⟩ := s3 w hw
    obtain ⟨v1, v2⟩ := t3 w hw
    have := fanTwoGates_nonneg (fun a b _ => hw s(a, b)) F hF.chain
    have := hw s(c false k, c true k)
    have n1 := fanGroups_sum_nonneg (c := c) (q := q) (n := n) hw a
    have n2 := fanGroups_sum_nonneg (c := c) (q := q) (n := n) hw (!a)
    have e : fanGroupsWay c q n w = 6 * fanGroupsSum c q n w (!a) + 6 * fanGroupsSum c q n w a := by unfold fanGroupsWay; cases a <;> simp <;> ring
    rw [e]; unfold rungsRung at *
    exact ⟨by linarith, by linarith, by linarith⟩

omit [DecidableEq V] in
/-- Low weights do not see the ways at the group. -/
theorem FanGroupsLow.way {w : Sym2 V → ℝ} (h : FanGroupsLow K c q w) (hn : n ≤ K) : fanGroupsWay c q n w = 0 := by
  unfold fanGroupsWay; rw [h.sum hn, h.sum hn]; norm_num

omit [DecidableEq V] in
/-- A front that ends in the long side goes on over the rung `k` to the short side. -/
theorem fanGroups_down (H : RungsLadder G B K c) (hn : n < K) (hk : q ≤ k ∧ k ≤ n) {F : List V} (hF : FanGroupsFront G B c n p true F) :
    ∃ A, FanGroupsFront G B c n p false A ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → rungsRung c w k ≤ walkWeight w A ∧ walkWeight w A ≤ walkWeight w F + rungsRung c w k + fanGroupsWay c q n w) ∧ (∀ w, FanGroupsLow K c q w → walkWeight w A = walkWeight w F) ∧ F <+: A := by
  obtain ⟨A, a1, a2, a3, a4⟩ := fanGroups_cross H hn hk false hF.way
  refine ⟨A, ⟨a1, fun x => ?_⟩, fun w hw => ⟨(a3 w hw).1, (a3 w hw).2.2⟩, fun w hw => ?_, a4⟩
  · rw [a2, hF.mem]
    exact ⟨fun h => h.elim id fun ⟨f, m, h1, h2, h3⟩ => h3 ▸ ⟨⟨f, m, h2, rfl⟩, H.node f (h2.trans hn.le)⟩, Or.inl⟩
  · obtain ⟨-, h1, h2⟩ := a3 w hw.1
    rw [hw.rung hk.1 (hk.2.trans hn.le), hw.way hn.le] at h2
    linarith

/-- **The group is taken off the long link before it** and visited over the rung `k` instead, on the way to the long side of the gap. -/
theorem fanGroups_unhang (H : RungsLadder G B K c) (hn : n < K) (hk : m + 1 ≤ k ∧ k ≤ n) (hp : ¬ fanGroupsTop c (m + 1) n p) {F : List V} (hF : FanGroupsFront G B c n p false F) (h0 : ∀ j, m + 1 ≤ j → j ≤ n → modesUse s(c false j, c true j) F = 0) :
    ∃ A, FanGroupsFront G B c n p true A ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → rungsRung c w k ≤ walkWeight w A ∧ walkWeight w A + 2 * rungsSide c w true m ≤ walkWeight w F + rungsRung c w k + fanGroupsWay c (m + 1) n w) ∧
      (∀ w, FanGroupsLow K c (m + 1) w → walkWeight w A = walkWeight w F) ∧ ∀ π, π <+: F → (∀ x ∈ π, ¬ fanGroupsTop c (m + 1) n x) → π <+: A := by
  have nt : ∀ f i, i ≤ K → (f = false ∨ i ≤ m) → ¬ fanGroupsTop c (m + 1) n (c f i) := fun f i hi h => by
    rw [fanGroups_top H hn.le hi]; rintro ⟨rfl, h2, -⟩
    rcases h with h | h
    exacts [absurd h (by simp), by omega]
  obtain ⟨M, b1, b2, b3, b4, b5⟩ := (fanGroups_erase (P := fanGroupsTop c (m + 1) n) (v := c true (m + 1)) (nt true m (by omega) (Or.inr le_rfl)) (nt false n hn.le (Or.inl rfl)) F p hF.way fun x y hu hx hy => by
    rcases fanGroups_nbr H hn hF.way.chain (fun x hx => ((hF.mem x).1 hx).1) hu hx hy with ⟨i, i1, i2, -, -, i3⟩ | ⟨i, i1, i2, i3, -⟩
    · exact absurd (h0 i i1 i2) i3
    · obtain rfl : i = m := by omega
      exact ⟨i2, i3⟩).1 hp
  obtain ⟨A, a1, a2, a3, a4⟩ := fanGroups_cross H hn hk true b1
  refine ⟨A, ⟨a1, fun x => ?_⟩, fun w hw => ⟨(a3 w hw).1, ?_⟩, fun w hw => ?_, fun π h1 h2 => (b5 π h1 h2).trans a4⟩
  · rw [a2, b2, hF.mem]
    constructor
    · rintro (h | ⟨f, i, h1, h2, h3⟩)
      exacts [h.1, h3 ▸ ⟨⟨f, i, h2, rfl⟩, H.node f (h2.trans hn.le)⟩]
    · intro h
      by_cases h' : fanGroupsTop c (m + 1) n x
      · obtain ⟨i, i1, i2, i3⟩ := h'; exact Or.inr ⟨true, i, i1, i2, i3⟩
      · exact Or.inl ⟨h, h'⟩
  · have h1 := (b3 w hw).2 ⟨c true n, (hF.mem _).2 ⟨⟨true, n, le_rfl, rfl⟩, H.node true hn.le⟩, n, by omega, le_rfl, rfl⟩
    have h2 := (a3 w hw).2.2
    unfold rungsSide; linarith
  · obtain ⟨-, h1, h2⟩ := a3 w hw.1
    rw [hw.rung hk.1 (hk.2.trans hn.le), hw.way hn.le] at h2
    rw [← b4 w fun x y hxy hx => hw.touch H hn.le hxy hx]
    linarith

/-- A walk that enters the group over rungs only: the first or the last such step. -/
theorem fanGroups_rung (H : RungsLadder G B K c) (hn : n < K) {F : List V} {a : Bool} (hF : FanGroupsFront G B c n p a F) (hL : ∀ m, m + 1 = q → modesUse s(c true m, c true (m + 1)) F = 0) {x y : V}
    (hu : modesUse s(x, y) F ≠ 0) (hx : ¬ fanGroupsTop c q n x) (hy : fanGroupsTop c q n y) : ∃ i, q ≤ i ∧ i ≤ n ∧ x = c false i ∧ y = c true i ∧ modesUse s(c false i, c true i) F ≠ 0 :=
  (fanGroups_nbr H hn hF.way.chain (fun x hx => ((hF.mem x).1 hx).1) hu hx hy).resolve_right fun ⟨m, h1, _, _, h2⟩ => h2 (hL m h1)

/-- **The visit of the group is moved to the end**: a front that enters the group over rungs only and ends on the short side is changed into one that ends on the long side and saves a rung. -/
theorem fanGroups_rotate (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) (hp : ¬ fanGroupsTop c q n p) {F : List V} (hF : FanGroupsFront G B c n p false F) (hL : ∀ m, m + 1 = q → modesUse s(c true m, c true (m + 1)) F = 0) :
    ∃ k, (q ≤ k ∧ k ≤ n) ∧ modesUse s(c false k, c true k) F ≠ 0 ∧ ∃ A, FanGroupsFront G B c n p true A ∧ (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → walkWeight w A + rungsRung c w k ≤ walkWeight w F + fanGroupsWay c q n w) ∧
      (∀ w, FanGroupsLow K c q w → walkWeight w A = walkWeight w F) ∧ ∀ π, π <+: F → (∀ x ∈ π, ¬ fanGroupsTop c q n x) → π <+: A := by
  have hvF : c true n ∈ F := (hF.mem _).2 ⟨⟨true, n, le_rfl, rfl⟩, H.node true hn.le⟩
  obtain ⟨α, v, R, e1, α1, v1⟩ := fanGroups_split (fanGroupsTop c q n) F ⟨_, hvF, n, hq, le_rfl, rfl⟩
  obtain ⟨α', x, rfl⟩ := fanGroups_concat (A := α) fun h => by
    subst h; have := hF.way.head; rw [e1] at this
    exact hp (by rw [← show v = p by simpa using this]; exact v1)
  obtain ⟨γ, v', β, e2, v2, β1⟩ := fanGroups_split_last (fanGroupsTop c q n) (v :: R) ⟨v, List.mem_cons_self, v1⟩
  cases β with
  | nil =>
    have := hF.way.last
    rw [e1, e2, show α' ++ [x] ++ (γ ++ [v']) = (α' ++ [x] ++ γ) ++ [v'] by simp, List.getLast?_concat] at this
    rw [show v' = c false n by simpa using this, fanGroups_top H hn.le hn.le] at v2
    exact absurd v2.1 (by simp)
  | cons y β =>
    have x1 := α1 x (by simp)
    have y1 := β1 y (by simp)
    have E1 : F = α' ++ x :: v :: R := by rw [e1]; simp
    have E2 : F = (α' ++ [x] ++ γ) ++ v' :: y :: β := by rw [e1, e2]; simp
    obtain ⟨j, j1, j2, rfl, rfl, -⟩ := fanGroups_rung H hn hF hL (x := x) (y := v) (by rw [E1]; exact fanGroups_step_use _ _ _ _) x1 v1
    obtain ⟨k, k1, k2, rfl, rfl, k3⟩ := fanGroups_rung H hn hF hL (x := y) (y := v') (by rw [E2, show s(y, v') = s(v', y) from Sym2.eq_swap]; exact fanGroups_step_use _ _ _ _) y1 v2
    have w0 := hF.way
    rw [E1] at w0
    obtain ⟨w1, w2⟩ := fanGate_cut w0
    obtain ⟨-, w2⟩ := fanGate_cut (A := [c false j]) (x := c true j) (R := R) w2
    rw [e2] at w2
    obtain ⟨w3, w4⟩ := fanGate_cut w2
    obtain ⟨-, w4⟩ := fanGate_cut (A := [c true k]) (x := c false k) (R := β) w4
    obtain ⟨S, s1, s2, s3⟩ := fanGroups_sweep H hn.le false ⟨j1, j2⟩ ⟨k1, k2⟩
    obtain ⟨S', s1', s2', s3'⟩ := fanGroups_sweep H hn.le false (i := n) ⟨hq, le_rfl⟩ ⟨j1, j2⟩
    obtain ⟨T, t1, t2, t3⟩ := fanGroups_sweep H hn.le true ⟨k1, k2⟩ (j := n) ⟨hq, le_rfl⟩
    obtain ⟨M₁, a1, a2, a3, a4⟩ := fanGroups_glue w1 s1
    obtain ⟨M₂, b1, b2, b3, b4⟩ := fanGroups_glue a1 w4
    obtain ⟨M₃, c1, c2, c3, c4⟩ := fanGroups_glue b1 s1'
    obtain ⟨M₄, d1, d2, d3, -⟩ := fanGroups_glue w3 t1
    obtain ⟨g1, g2⟩ := fanTies_append (H.rung false (j2.trans hn.le)) d1 M₃ p c1
    have eF : ∀ w : Sym2 V → ℝ, walkWeight w F = walkWeight w (α' ++ [c false j]) + rungsRung c w j + (walkWeight w (γ ++ [c true k]) + rungsRung c w k + walkWeight w (c false k :: β)) := fun w => by
      rw [E1, fanGroups_two, e2, fanGroups_two, show s(c true k, c false k) = s(c false k, c true k) from Sym2.eq_swap]; rfl
    have eA : ∀ w : Sym2 V → ℝ, walkWeight w (M₃ ++ M₄) = walkWeight w (α' ++ [c false j]) + walkWeight w S + walkWeight w (c false k :: β) + walkWeight w S' + rungsRung c w j + (walkWeight w (γ ++ [c true k]) + walkWeight w T) := fun w => by
      rw [g2, c2, b2, a2, d2]; rfl
    refine ⟨k, ⟨k1, k2⟩, k3, M₃ ++ M₄, ⟨g1, fun z => ?_⟩, fun w hw => ?_, fun w hw => ?_, fun π h1 h2 => ?_⟩
    · have hF' : z ∈ F ↔ z ∈ α' ++ [c false j] ∨ z ∈ γ ++ [c true k] ∨ z ∈ c false k :: β := by rw [e1, e2]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
      have side : ∀ a, (∃ m, q ≤ m ∧ m ≤ n ∧ z = c a m) → z ∈ F := fun a ⟨m, h1, h2, h3⟩ => (hF.mem z).2 (h3 ▸ ⟨⟨a, m, h2, rfl⟩, H.node a (h2.trans hn.le)⟩)
      rw [← hF.mem, List.mem_append, c3, b3, a3, d3, s2, s2', t2]
      constructor
      · rintro ((((h | h) | h) | h) | (h | h))
        exacts [hF'.2 (Or.inl h), side _ h, hF'.2 (Or.inr (Or.inr h)), side _ h, hF'.2 (Or.inr (Or.inl h)), side _ h]
      · intro h
        rcases hF'.1 h with h | h | h
        exacts [Or.inl (Or.inl (Or.inl (Or.inl h))), Or.inr (Or.inl h), Or.inl (Or.inl (Or.inr h))]
    · rw [eF, eA]; unfold fanGroupsWay
      have h1 := (s3 w hw).2
      have h2 := (s3' w hw).2
      have h3 := (t3 w hw).2
      linarith [hw s(c false k, c true k), fanGroups_sum_nonneg (c := c) (q := q) (n := n) hw true]
    · have h1 := s3 w hw.1
      have h2 := s3' w hw.1
      have h3 := t3 w hw.1
      rw [hw.sum hn.le] at h1 h2 h3
      rw [eF, eA, hw.rung j1 (j2.trans hn.le), hw.rung k1 (k2.trans hn.le)]
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · rw [e1] at h1
      exact (((fanGroups_before h1 fun h => h2 _ h v1).trans a4).trans b4).trans ((c4.trans (List.prefix_append _ _)))

/-- **The group is hung on the long link before it**: a front that enters the group over rungs only and ends on the long side is changed into one that ends on the short side and visits the group from `c true m`, there and back. -/
theorem fanGroups_hang (H : RungsLadder G B K c) (hq : m + 1 ≤ n) (hn : n < K) (hp : ¬ fanGroupsTop c (m + 1) n p) {F : List V} (hF : FanGroupsFront G B c n p true F) (hL : modesUse s(c true m, c true (m + 1)) F = 0) :
    ∃ k, (m + 1 ≤ k ∧ k ≤ n) ∧ modesUse s(c false k, c true k) F ≠ 0 ∧ ∃ A, FanGroupsFront G B c n p false A ∧
      (∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → rungsSide c w true m ≤ walkWeight w A ∧ walkWeight w A + rungsRung c w k ≤ walkWeight w F + 2 * rungsSide c w true m + fanGroupsWay c (m + 1) n w) ∧
      (∀ w, FanGroupsLow K c (m + 1) w → walkWeight w A = walkWeight w F) ∧ ∀ ρ z, (ρ ++ [z]) <+: F → (∀ x ∈ ρ ++ [z], ¬ fanGroupsTop c (m + 1) n x) → c true m ∉ ρ → (ρ ++ [z]) <+: A := by
  have hpF : p ∈ F := List.mem_of_mem_head? hF.way.head
  obtain ⟨α, x, R, e1, x1, R1⟩ := fanGroups_split_last (fun x => ¬ fanGroupsTop c (m + 1) n x) F ⟨p, hpF, hp⟩
  cases R with
  | nil =>
    have := hF.way.last
    rw [e1, List.getLast?_concat] at this
    exact absurd ((fanGroups_top H hn.le hn.le).2 ⟨rfl, hq, le_rfl⟩) (by rw [← show x = c true n by simpa using this]; exact x1)
  | cons y R =>
    have y1 : fanGroupsTop c (m + 1) n y := not_not.1 (R1 y (by simp))
    obtain ⟨k, k1, k2, rfl, rfl, k3⟩ := fanGroups_rung H hn hF (fun m' h => by rwa [show m' = m by omega]) (x := x) (y := y) (by rw [e1]; exact fanGroups_step_use _ _ _ _) x1 y1
    have w0 := hF.way
    rw [e1] at w0
    obtain ⟨w1, w2⟩ := fanGate_cut w0
    obtain ⟨-, w2⟩ := fanGate_cut (A := [c false k]) (x := c true k) (R := R) w2
    obtain ⟨S, s1, s2, s3⟩ := fanGroups_sweep H hn.le false (j := n) ⟨k1, k2⟩ ⟨hq, le_rfl⟩
    obtain ⟨T, t1, t2, t3⟩ := fanGroups_sweep H hn.le true (i := m + 1) (j := m + 1) ⟨le_rfl, hq⟩ ⟨le_rfl, hq⟩
    obtain ⟨M, a1, a2, a3, a4⟩ := fanGroups_glue w1 s1
    have hs := H.side true (show m < K by omega)
    obtain ⟨g1, g2⟩ := fanTies_cons hs t1
    obtain ⟨g3, g4⟩ := fanTies_append hs.symm (fanGroups_single (G := G) (H.node true (show m ≤ K by omega))) _ _ g1
    have bt : ¬ fanGroupsTop c (m + 1) n (c true m) := by rw [fanGroups_top H hn.le (by omega)]; omega
    have hbF : c true m ∈ F := (hF.mem _).2 ⟨⟨true, m, by omega, rfl⟩, H.node true (by omega)⟩
    have hbM : c true m ∈ M := (a3 _).2 (Or.inl (by
      rw [e1] at hbF
      rcases List.mem_append.1 hbF with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; simp
        · exact absurd bt (R1 _ h)))
    obtain ⟨A₂, b, R₂, f1, f2, f3⟩ := fanGroups_split (fun x => x = c true m) M ⟨_, hbM, rfl⟩
    subst f3
    rw [f1] at a1
    obtain ⟨u1, u2⟩ := fanGate_cut a1
    obtain ⟨M₁, b1, b2, b3, b4⟩ := fanGroups_glue u1 g3
    obtain ⟨M₂, d1, d2, d3, d4⟩ := fanGroups_glue b1 u2
    have eF : ∀ w : Sym2 V → ℝ, walkWeight w F = walkWeight w (α ++ [c false k]) + rungsRung c w k + walkWeight w (c true k :: R) := fun w => by rw [e1, fanGroups_two]; rfl
    have eA : ∀ w : Sym2 V → ℝ, walkWeight w M₂ = walkWeight w (α ++ [c false k]) + walkWeight w S + (2 * rungsSide c w true m + walkWeight w T) := fun w => by
      have h1 := a2 w
      rw [f1, modes_append_weight] at h1
      rw [d2, b2, g4, g2, show s(c true (m + 1), c true m) = s(c true m, c true (m + 1)) from Sym2.eq_swap]
      simp only [walkWeight] at h1 ⊢; unfold rungsSide at *; linarith
    have n0 : ∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → ∀ {l : List V} {x y : V}, LooksWay G B x y l → 0 ≤ walkWeight w l := fun w hw l _ _ hl => fanTwoGates_nonneg (fun _ _ _ => hw _) l hl.chain
    refine ⟨k, ⟨k1, k2⟩, k3, M₂, ⟨d1, fun z => ?_⟩, fun w hw => ⟨?_, ?_⟩, fun w hw => ?_, fun ρ z h1 h2 h3 => ?_⟩
    · have hM : z ∈ M₂ ↔ z ∈ M ∨ z ∈ T := by
        rw [d3, b3, f1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
      rw [hM, a3, s2, t2, ← hF.mem]
      have side : ∀ a, (∃ i, m + 1 ≤ i ∧ i ≤ n ∧ z = c a i) → z ∈ F := fun a ⟨i, h1, h2, h3⟩ => (hF.mem z).2 (h3 ▸ ⟨⟨a, i, h2, rfl⟩, H.node a (h2.trans hn.le)⟩)
      constructor
      · rintro ((h | h) | h)
        · rw [e1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto
        · exact side _ h
        · exact side _ h
      · intro h
        by_cases h' : fanGroupsTop c (m + 1) n z
        · exact Or.inr h'
        · refine Or.inl (Or.inl ?_)
          rw [e1] at h
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.1 h with h | h
            · rw [h]; simp
            · exact absurd h' (R1 _ h)
    · rw [eA]; linarith [n0 w hw w1, (s3 w hw).1, (t3 w hw).1, show 0 ≤ rungsSide c w true m from hw _]
    · rw [eF, eA]; unfold fanGroupsWay
      linarith [(s3 w hw).2, (t3 w hw).2, n0 w hw w2, fanGroups_sum_nonneg (c := c) (q := m + 1) (n := n) hw true, fanGroups_sum_nonneg (c := c) (q := m + 1) (n := n) hw false]
    · have h1 := s3 w hw.1
      have h2 := t3 w hw.1
      rw [hw.sum hn.le] at h1 h2
      have h3 : rungsSide c w true m = 0 := hw.2 (some true, m) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) le_rfl
      have h4 : walkWeight w (c true k :: R) = 0 := by
        have key : ∀ (l : List V), (∀ x ∈ l, fanGroupsTop c (m + 1) n x) → l.IsChain (BranchLink G B) → walkWeight w l = 0 := fun l => by
          induction l with
          | nil => intro _ _; rfl
          | cons a l ih =>
            intro h5 h6
            cases l with
            | nil => rfl
            | cons b l =>
              obtain ⟨h7, h8⟩ := List.isChain_cons_cons.1 h6
              have := ih (fun x hx => h5 x (List.mem_cons_of_mem _ hx)) h8
              change w s(a, b) + walkWeight w (b :: l) = 0
              rw [this, hw.touch H hn.le h7 (h5 a List.mem_cons_self), add_zero]
        exact key _ (fun x hx => not_not.1 (R1 x hx)) w2.chain
      rw [eF, eA, h3, h4, hw.rung k1 (k2.trans hn.le)]
      linarith [h1.1, h1.2, h2.1, h2.2]
    · have h4 : (ρ ++ [z]) <+: α ++ [c false k] := by
        rw [e1, show α ++ c false k :: c true k :: R = (α ++ [c false k]) ++ c true k :: R by simp] at h1
        exact fanGroups_before h1 fun h => h2 _ h y1
      have h5 := h4.trans a4
      rw [f1, show A₂ ++ c true m :: R₂ = (A₂ ++ [c true m]) ++ R₂ by simp] at h5
      refine List.IsPrefix.trans ?_ (b4.trans d4)
      rcases List.prefix_or_prefix_of_prefix h5 (List.prefix_append _ _) with h6 | ⟨S', hS⟩
      · exact h6
      · rcases List.eq_nil_or_concat S' with rfl | ⟨S'', s, rfl⟩
        · rw [List.append_nil] at hS; rw [← hS]
        · rw [List.concat_eq_append, ← List.append_assoc] at hS
          exact absurd (by rw [← (List.append_inj' hS rfl).1]; simp) h3

end Front

/-! ## Two tours are changed at the group -/

section Exchange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {q m n : ℕ} {p e : V}

/-- Links with both ends in the columns `0, …, n`. -/
def fanGroupsInner (n : ℕ) (x : Option Bool × ℕ) : Prop := x.2 ≤ n ∧ (x.1 = none ∨ x.2 < n)

omit [DecidableEq V] in
/-- Their ends. -/
theorem fanGroups_inner {x : Option Bool × ℕ} (h : fanGroupsInner n x) : fanTiesLeft c n (c (oppositeTail x).1 (oppositeTail x).2) ∧ fanTiesLeft c n (c (oppositeHead x).1 (oppositeHead x).2) := by
  obtain ⟨x, i⟩ := x
  obtain ⟨h1, h2⟩ := h
  cases x with
  | none => exact ⟨⟨_, i, h1, rfl⟩, ⟨_, i, h1, rfl⟩⟩
  | some a =>
    have h3 : i < n := h2.resolve_left (by simp)
    exact ⟨⟨_, i, h1, rfl⟩, ⟨_, i + 1, h3, rfl⟩⟩

/-- The mark of a link before column `q - 1` is a low weight. -/
theorem fanGroups_mark (H : RungsLadder G B K c) (hq : q ≤ K) {y : Option Bool × ℕ} (hy : y.2 + 1 < q) : FanGroupsLow K c q (fanTwoGatesMark (oppositeEdge c y)) :=
  ⟨fanTwoGates_mark _, fun x hx h => ite_eq_right fun h' => by
    have := opposite_edge_inj H (Finset.mem_coe.2 hx) (Finset.mem_coe.2 (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩ : y ∈ oppositeLinks K)) h'
    rw [this] at h; omega⟩

/-- Walks with the same low weights use the links before column `q - 1` equally often. -/
theorem fanGroups_same (H : RungsLadder G B K c) (hq : q ≤ K) {T T' : List V} (h : ∀ w, FanGroupsLow K c q w → walkWeight w T' = walkWeight w T) : FanTiesSame c q T' T := fun y hy => by
  have := h _ (fanGroups_mark H hq hy)
  rw [fanTwoGates_use, fanTwoGates_use] at this
  exact_mod_cast this

/-- **Two tours over different sides of the gap change their ends.**  Their fronts are `F` and `F'`; any two new fronts that end on the other side each give two new tours. -/
theorem fanGroups_recombine (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : fanTiesLeft c n p) (he : ¬ fanTiesLeft c n e) (a : Bool) {X Z : List V} (hX : ModesTour G B p e X) (hZ : ModesTour G B p e Z)
    (x0 : longRungsUse c X (some (!a), n) = 0) (z0 : longRungsUse c Z (some a, n) = 0) :
    ∃ F F', FanGroupsFront G B c n p a F ∧ FanGroupsFront G B c n p (!a) F' ∧ (∀ x, fanGroupsInner n x → longRungsUse c X x = modesUse (oppositeEdge c x) F) ∧ (∀ x, fanGroupsInner n x → longRungsUse c Z x = modesUse (oppositeEdge c x) F') ∧
      (∀ π, π <+: X → (∀ x ∈ π, fanTiesLeft c n x) → π <+: F) ∧ (∀ π, π <+: Z → (∀ x ∈ π, fanTiesLeft c n x) → π <+: F') ∧
      ∀ Y Y' μ, FanGroupsFront G B c n p (!a) Y → FanGroupsFront G B c n p a Y' → walkWeight lo Y + walkWeight lo Y' ≤ walkWeight lo F + walkWeight lo F' + μ →
        (∀ w, FanGroupsLow K c q w → walkWeight w Y = walkWeight w F) → (∀ w, FanGroupsLow K c q w → walkWeight w Y' = walkWeight w F') →
        ∃ X' Z', ModesTour G B p e X' ∧ ModesTour G B p e Z' ∧ walkWeight lo X' + walkWeight lo Z' ≤ walkWeight lo X + walkWeight lo Z + μ ∧ FanTiesSame c q X' X ∧ FanTiesSame c q Z' Z ∧
          (∀ x, fanGroupsInner n x → longRungsUse c X' x = modesUse (oppositeEdge c x) Y) ∧ (∀ x, fanGroupsInner n x → longRungsUse c Z' x = modesUse (oppositeEdge c x) Y') ∧ Y <+: X' ∧ Y' <+: Z' ∧ longRungsUse c X' (some (!a), n) ≠ 0 ∧ longRungsUse c Z' (some a, n) ≠ 0 := by
  have hlo' : ∀ a b, BranchLink G B a b → 0 ≤ lo s(a, b) := fun a b h => (hlo a b h).le
  obtain ⟨F, R, a1, a2, a3, a4, a5, a6, a7⟩ := fanTies_cut H hn a hp he hX x0
  obtain ⟨F', R', b1, b2, b3, b4, b5, b6, b7⟩ := fanTies_cut H hn (!a) hp he hZ (by rw [Bool.not_not]; exact z0)
  have u1 : ∀ x, fanGroupsInner n x → longRungsUse c X x = modesUse (oppositeEdge c x) F := fun x hx => (a6 _ _ (fanGroups_inner hx).1 (fanGroups_inner hx).2).symm
  have u2 : ∀ x, fanGroupsInner n x → longRungsUse c Z x = modesUse (oppositeEdge c x) F' := fun x hx => (b6 _ _ (fanGroups_inner hx).1 (fanGroups_inner hx).2).symm
  refine ⟨F, F', ⟨a1, a3⟩, ⟨b1, b3⟩, u1, u2, a7, b7, fun Y Y' μ hY hY' hμ l1 l2 => ?_⟩
  obtain ⟨g1, g2, g3, g4, -⟩ := fanTies_join H hn (!a) hY.way b2 hY.mem b4
  obtain ⟨i1, i2, i3, i4, -⟩ := fanTies_join H hn a hY'.way a2 hY'.mem a4
  have v1 : ∀ x, fanGroupsInner n x → longRungsUse c (Y ++ R') x = modesUse (oppositeEdge c x) Y := fun x hx => g3 _ _ (fanGroups_inner hx).1 (fanGroups_inner hx).2
  have v2 : ∀ x, fanGroupsInner n x → longRungsUse c (Y' ++ R) x = modesUse (oppositeEdge c x) Y' := fun x hx => i3 _ _ (fanGroups_inner hx).1 (fanGroups_inner hx).2
  have same : ∀ {S S' : List V}, (∀ w, FanGroupsLow K c q w → walkWeight w S' = walkWeight w S) → ∀ y : Option Bool × ℕ, y.2 + 1 < q → modesUse (oppositeEdge c y) S' = modesUse (oppositeEdge c y) S := fun h y hy => fanGroups_same H (hq.trans hn.le) h y hy
  have inn : ∀ y : Option Bool × ℕ, y.2 + 1 < q → fanGroupsInner n y := fun y hy => ⟨by omega, Or.inr (by omega)⟩
  refine ⟨_, _, g1, i1, ?_, fun y hy => ?_, fun y hy => ?_, v1, v2, List.prefix_append _ _, List.prefix_append _ _, g4, i4⟩
  · rw [g2, i2]; linarith [a5 lo hlo', b5 lo hlo']
  · rw [v1 y (inn y hy), u1 y (inn y hy)]; exact same l1 y hy
  · rw [v2 y (inn y hy), u2 y (inn y hy)]; exact same l2 y hy

/-- What a new tour keeps: the uses before column `q - 1`, and the beginning of the old one, for beginnings with the property `P`. -/
def FanGroupsKeeps (c : Bool → ℕ → V) (q : ℕ) (P : List V → Prop) (T T' : List V) : Prop := FanTiesSame c q T' T ∧ ∀ π, π <+: T → P π → π <+: T'

/-- The beginning lies before the gap and before the group. -/
def fanGroupsEarly (c : Bool → ℕ → V) (q n : ℕ) (π : List V) : Prop := ∀ x ∈ π, fanTiesLeft c n x ∧ ¬ fanGroupsTop c q n x

/-- The beginning ends at the first visit of the node before the group, or earlier. -/
def fanGroupsFirst (c : Bool → ℕ → V) (q : ℕ) (π : List V) : Prop := ∃ ρ z, π = ρ ++ [z] ∧ ∀ m, m + 1 = q → c true m ∉ ρ

/-- **The tie, for a group.**  `M` enters the group over the long link before it only and goes on over the short side of the gap; `N` enters it over rungs only and goes on over the long side.  Then there are a tour `A` with the beginning of `M` that uses a rung `k` of `N`, and a tour `D` with the beginning of
`N` that uses the long link; together they are longer by light links only. -/
theorem fanGroups_swap (H : RungsLadder G B K c) (hq : m + 1 ≤ n) (hn : n < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c (m + 1) n p) (he : ¬ fanTiesLeft c n e) {M N : List V} (hM : ModesTour G B p e M) (hN : ModesTour G B p e N)
    (m1 : ∀ j, m + 1 ≤ j → j ≤ n → longRungsUse c M (none, j) = 0) (m2 : longRungsUse c M (some true, n) = 0) (n1 : longRungsUse c N (some true, m) = 0) (n2 : longRungsUse c N (some false, n) = 0) :
    ∃ k A D, (m + 1 ≤ k ∧ k ≤ n) ∧ longRungsUse c N (none, k) ≠ 0 ∧ ModesTour G B p e A ∧ ModesTour G B p e D ∧ walkWeight lo A + walkWeight lo D ≤ walkWeight lo M + walkWeight lo N + 2 * fanGroupsWay c (m + 1) n lo ∧
      longRungsUse c A (none, k) ≠ 0 ∧ FanGroupsKeeps c (m + 1) (fanGroupsEarly c (m + 1) n) M A ∧ longRungsUse c D (some true, m) ≠ 0 ∧ FanGroupsKeeps c (m + 1) (fun π => fanGroupsEarly c (m + 1) n π ∧ fanGroupsFirst c (m + 1) π) N D := by
  obtain ⟨F, F', f1, f2, u1, u2, p1, p2, key⟩ := fanGroups_recombine H hq hn hlo hp he false hM hN m2 n2
  have ir : ∀ j, j ≤ n → fanGroupsInner n (none, j) := fun j h => ⟨h, Or.inl rfl⟩
  have il : fanGroupsInner n (some true, m) := ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
  obtain ⟨k, hk, k1, D₁, d1, d2, d3, d4⟩ := fanGroups_hang H hq hn hpv f2 ((u2 _ il).symm.trans n1)
  obtain ⟨A₁, a1, a2, a3, a4⟩ := fanGroups_unhang H hn hk hpv f1 fun j j1 j2 => (u1 _ (ir j j2)).symm.trans (m1 j j1 j2)
  obtain ⟨A, D, g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -⟩ := key A₁ D₁ (2 * fanGroupsWay c (m + 1) n lo) a1 d1 (by linarith [(a2 lo l0).2, (d2 lo l0).2]) a3 d3
  refine ⟨k, A, D, hk, by rw [u2 _ (ir k hk.2)]; exact k1, g1, g2, g3, ?_, ⟨g4, fun π h1 h2 => ?_⟩, ?_, ⟨g5, fun π h1 h2 => ?_⟩⟩
  · rw [g6 _ (ir k hk.2)]; exact fanGroups_used fun w hw => (a2 w hw).1
  · exact (a4 π (p1 π h1 fun x hx => (h2 x hx).1) fun x hx => (h2 x hx).2).trans g8
  · rw [g7 _ il]; exact fanGroups_used fun w hw => (d2 w hw).1
  · obtain ⟨h2, ρ, z, rfl, h3⟩ := h2
    exact (d4 ρ z (p2 _ h1 fun x hx => (h2 x hx).1) (fun x hx => (h2 x hx).2) (h3 m rfl)).trans g9

/-- **No tie, for a group.**  `C` goes on over the long side of the gap; `N` enters the group over rungs only and goes on over the short side.  Then there are a tour `E` with the beginning of `C` that uses a rung `k` of `N`, and a tour `A` with the beginning of `N` that goes over the long side. -/
theorem fanGroups_both (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) {C N : List V} (hC : ModesTour G B p e C) (hN : ModesTour G B p e N)
    (m2 : longRungsUse c C (some false, n) = 0) (n1 : ∀ m, m + 1 = q → longRungsUse c N (some true, m) = 0) (n2 : longRungsUse c N (some true, n) = 0) :
    ∃ k E A, (q ≤ k ∧ k ≤ n) ∧ longRungsUse c N (none, k) ≠ 0 ∧ ModesTour G B p e E ∧ ModesTour G B p e A ∧ walkWeight lo E + walkWeight lo A ≤ walkWeight lo C + walkWeight lo N + 2 * fanGroupsWay c q n lo ∧
      longRungsUse c E (none, k) ≠ 0 ∧ FanGroupsKeeps c q (fun π => ∀ x ∈ π, fanTiesLeft c n x) C E ∧ longRungsUse c A (some true, n) ≠ 0 ∧ FanGroupsKeeps c q (fanGroupsEarly c q n) N A := by
  obtain ⟨F, F', f1, f2, u1, u2, p1, p2, key⟩ := fanGroups_recombine H hq hn hlo hp he true hC hN m2 n2
  have ir : ∀ j, j ≤ n → fanGroupsInner n (none, j) := fun j h => ⟨h, Or.inl rfl⟩
  obtain ⟨k, hk, k1, A₁, a1, a2, a3, a4⟩ := fanGroups_rotate H hq hn hpv f2 fun m hm => (u2 (some true, m) ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩).symm.trans (n1 m hm)
  obtain ⟨E₁, e1, e2, e3, e4⟩ := fanGroups_down H hn hk f1
  obtain ⟨E, A, g1, g2, g3, g4, g5, g6, g7, g8, g9, -, g10⟩ := key E₁ A₁ (2 * fanGroupsWay c q n lo) e1 a1 (by linarith [(e2 lo l0).2, a2 lo l0]) e3 a3
  refine ⟨k, E, A, hk, by rw [u2 _ (ir k hk.2)]; exact k1, g1, g2, g3, ?_, ⟨g4, fun π h1 h2 => ((p1 π h1 h2).trans e4).trans g8⟩, g10, ⟨g5, fun π h1 h2 => ?_⟩⟩
  · rw [g6 _ (ir k hk.2)]; exact fanGroups_used fun w hw => (e2 w hw).1
  · exact (a4 π (p2 π h1 fun x hx => (h2 x hx).1) fun x hx => (h2 x hx).2).trans g9

/-- **One use of the rung `i` is replaced by the rung `j`.** -/
theorem fanGroups_replace (H : RungsLadder G B K c) (hn : n < K) {i j : ℕ} (hi : q ≤ i ∧ i ≤ n) (hj : q ≤ j ∧ j ≤ n) (l0 : ∀ E, 0 ≤ lo E) {X : List V} (hX : ModesTour G B p e X) (h : longRungsUse c X (none, i) ≠ 0) :
    ∃ X', ModesTour G B p e X' ∧ longRungsUse c X' (none, j) ≠ 0 ∧ walkWeight lo X' + rungsRung c lo i ≤ walkWeight lo X + rungsRung c lo j + fanGroupsWay c q n lo ∧ FanGroupsKeeps c q (fun π => modesUse s(c false i, c true i) π = 0) X X' := by
  obtain ⟨A, x, y, R, rfl, h2, h3⟩ := fanGroups_use_split _ X h
  obtain ⟨a, rfl, rfl⟩ : ∃ a, x = c a i ∧ y = c (!a) i := by
    rcases Sym2.eq_iff.1 h2 with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨false, h, h'⟩, ⟨true, h, h'⟩]
  obtain ⟨w1, w2⟩ := fanGate_cut (looks_way hX)
  obtain ⟨-, w2⟩ := fanGate_cut (A := [c a i]) (x := c (!a) i) (R := R) w2
  obtain ⟨S, s1, s2, s3⟩ := fanGroups_sweep H hn.le a hi hj
  obtain ⟨T, t1, t2, t3⟩ := fanGroups_sweep H hn.le (!a) hj hi
  obtain ⟨M, a1, a2, a3, a4⟩ := fanGroups_glue w1 s1
  obtain ⟨N, b1, b2, b3, -⟩ := fanGroups_glue t1 w2
  obtain ⟨g1, g2⟩ := fanTies_append (H.rung a (hj.2.trans hn.le)) b1 M p a1
  have hr : ∀ (w : Sym2 V → ℝ) k, w s(c a k, c (!a) k) = rungsRung c w k := fun w k => by
    unfold rungsRung; cases a
    exacts [rfl, congrArg w Sym2.eq_swap]
  have eX : ∀ w : Sym2 V → ℝ, walkWeight w (A ++ c a i :: c (!a) i :: R) = walkWeight w (A ++ [c a i]) + rungsRung c w i + walkWeight w (c (!a) i :: R) := fun w => by rw [fanGroups_two, hr w]
  have eN : ∀ w : Sym2 V → ℝ, walkWeight w (M ++ N) = walkWeight w (A ++ [c a i]) + walkWeight w S + rungsRung c w j + (walkWeight w T + walkWeight w (c (!a) i :: R)) := fun w => by rw [g2, a2, b2, hr w]
  have n0 : ∀ w : Sym2 V → ℝ, (∀ E, 0 ≤ w E) → ∀ {l : List V} {x y : V}, LooksWay G B x y l → 0 ≤ walkWeight w l := fun w hw l _ _ hl => fanTwoGates_nonneg (fun _ _ _ => hw _) l hl.chain
  have hsum : ∀ w : Sym2 V → ℝ, fanGroupsWay c q n w = 6 * (fanGroupsSum c q n w a + fanGroupsSum c q n w (!a)) := fun w => by unfold fanGroupsWay; cases a <;> simp only [Bool.not_false, Bool.not_true]; ring
  refine ⟨M ++ N, g1.tour fun v hv => ?_, ?_, ?_, fanGroups_same H (hi.1.trans (hi.2.trans hn.le)) fun w hw => ?_, fun π h4 h5 => ((h3 π h4 h5).trans a4).trans (List.prefix_append _ _)⟩
  · have := (hX.mem v).2 hv
    rw [List.mem_append, a3, b3]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
  · refine fanGroups_used fun w hw => ?_
    rw [eN]
    linarith [n0 w hw w1, n0 w hw w2, (s3 w hw).1, (t3 w hw).1, show w (oppositeEdge c (none, j)) = rungsRung c w j from rfl]
  · rw [eX, eN, hsum]
    linarith [(s3 lo l0).2, (t3 lo l0).2, fanGroups_sum_nonneg (c := c) (q := q) (n := n) l0 a, fanGroups_sum_nonneg (c := c) (q := q) (n := n) l0 (!a)]
  · have h6 := s3 w hw.1
    have h7 := t3 w hw.1
    rw [hw.sum hn.le] at h6 h7
    rw [eX, eN, hw.rung hi.1 (hi.2.trans hn.le), hw.rung hj.1 (hj.2.trans hn.le)]
    linarith [h6.1, h6.2, h7.1, h7.2]

/-- **How a tour enters the group**, if it leaves out one side of the gap: over a rung of the group or over the long link before it. -/
theorem fanGroups_enter (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B) {T : List V} (hT : ModesTour G B p e T) (a : Bool) (h : longRungsUse c T (some a, n) = 0) :
    (∃ j, (q ≤ j ∧ j ≤ n) ∧ longRungsUse c T (none, j) ≠ 0) ∨ ∃ m, m + 1 = q ∧ longRungsUse c T (some true, m) ≠ 0 := by
  by_contra h'
  push Not at h'
  obtain ⟨h1, h2⟩ := h'
  obtain ⟨f, i, hi, rfl⟩ := hp
  obtain ⟨b, k, hk, rfl⟩ := (H.mem e).1 heB
  have hk' : n < k := by rw [fanTies_left H hn.le hk] at he; omega
  rw [fanGroups_top H hn.le (hi.trans hn.le)] at hpv
  cases a with
  | true =>
    have := longRungs_cut H (fun f' i' => f' = true ∧ q ≤ i' ∧ i' ≤ n) hT (fun x hx => ?_) (a := true) (b := f) hn.le (hi.trans hn.le)
    · exact hpv (this.1 ⟨rfl, hq, le_rfl⟩)
    · obtain ⟨-, h4⟩ := opposite_mem_cut.1 hx
      obtain ⟨x, j⟩ := x
      cases x with
      | none =>
        simp only [oppositeTail, oppositeHead] at h4
        exact h1 j (by by_contra h5; simp [h5] at h4)
      | some a =>
        simp only [oppositeTail, oppositeHead] at h4
        obtain rfl : a = true := by by_contra h3; simp [h3] at h4
        have : j = n ∨ j + 1 = q := by by_contra h3; apply h4; simp; omega
        rcases this with rfl | h5
        exacts [h, h2 j h5]
  | false =>
    have := longRungs_cut H (fun f' i' => i' ≤ n ∧ ¬ (f' = true ∧ q ≤ i' ∧ i' ≤ n)) hT (fun x hx => ?_) (a := f) (b := b) (hi.trans hn.le) hk
    · have := (this.1 ⟨hi, hpv⟩).1; omega
    · obtain ⟨-, h4⟩ := opposite_mem_cut.1 hx
      obtain ⟨x, j⟩ := x
      cases x with
      | none =>
        simp only [oppositeTail, oppositeHead] at h4
        exact h1 j (by by_contra h5; simp [h5] at h4)
      | some a =>
        simp only [oppositeTail, oppositeHead] at h4
        cases a
        · obtain rfl : j = n := by by_contra h3; apply h4; simp; omega
          exact h
        · exact h2 j (by by_contra h3; apply h4; simp; omega)

end Exchange

/-! ## One gap: the price and the choice after the looks -/

section Stage

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ κ : ℝ} {q n : ℕ} {p e : V}

/-- The links that count at gap `n` with the group `q, …, n`: the rungs of the group, both side links of the gap and the long link before the group (if there is one). -/
def fanGroupsLinks (K q n : ℕ) : Finset (Option Bool × ℕ) := (oppositeLinks K).filter fun x => (x.1 = none ∧ q ≤ x.2 ∧ x.2 ≤ n) ∨ (x.1 ≠ none ∧ x.2 = n) ∨ (x.1 = some true ∧ x.2 + 1 = q)

/-- **A group before a heavy gap**, for a robot that comes from the left.  The columns `q, …, n` form the group; `κ` is at most each rung of the group, both side links of the gap `n` and the long link before the group (if there is one).  Nothing is asked of the long links inside the group. -/
structure FanGroupsNear (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (q n : ℕ) (κ : ℝ) : Prop where
  pos : 0 < κ
  le : q ≤ n
  rung : ∀ j, q ≤ j → j ≤ n → κ ≤ rungsRung c lo j
  side : ∀ a, κ ≤ rungsSide c lo a n
  long : ∀ m, m + 1 = q → κ ≤ rungsSide c lo true m

/-- The same, and the side links between the columns `q, …, n` are light, on each side together. -/
structure FanGroupsAt (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (q n : ℕ) (κ : ℝ) : Prop extends FanGroupsNear c lo q n κ where
  light : ∀ a, 10000 * ∑ m ∈ Finset.Ico q n, rungsSide c lo a m ≤ κ

omit [DecidableEq V] in
/-- The links are links of the ladder, near the gap, and at least `κ`. -/
theorem FanGroupsNear.links (h : FanGroupsNear c lo q n κ) {x : Option Bool × ℕ} (hx : x ∈ fanGroupsLinks K q n) : x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q ≤ x.2 + 1 ∧ κ ≤ lo (oppositeEdge c x) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  have := h.le
  obtain ⟨x, i⟩ := x
  rcases h2 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> dsimp only at h3 h4
  · subst h3; exact ⟨h1, h5, by dsimp only; omega, h.rung i h4 h5⟩
  · subst h4
    cases x with
    | none => exact absurd rfl h3
    | some a => exact ⟨h1, le_rfl, by dsimp only; omega, h.side a⟩
  · subst h3; exact ⟨h1, by dsimp only; omega, h4.ge, h.long i h4⟩

open Classical in
/-- **The price of the wrong kind of tour.**  In the state `false` the long link before the group is wanted; in the state `true` it is dear, and a tour that uses it there and back and nothing else at the group is not wanted. -/
noncomputable def fanGroupsPrice (c : Bool → ℕ → V) (q n : ℕ) (A : Bool) (T : List V) : ℝ :=
  if A then (if (∃ j, (q ≤ j ∧ j ≤ n) ∧ longRungsUse c T (none, j) ≠ 0) ∨ longRungsUse c T (some true, n) ≠ 0 then 0 else 1)
  else (if ∃ m, m + 1 = q ∧ longRungsUse c T (some true, m) ≠ 0 then 0 else if longRungsUse c T (some true, n) ≠ 0 then 2 else 3)

open Classical in
/-- The price of a tour that uses no rung of the set `C` in the group. -/
noncomputable def fanGroupsMiss (c : Bool → ℕ → V) (q n : ℕ) (C : Set ℕ) (T : List V) : ℝ := if ∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c T (none, j) ≠ 0 then 0 else 1

/-- Its bounds. -/
theorem fanGroups_price (A : Bool) (T : List V) : 0 ≤ fanGroupsPrice c q n A T ∧ fanGroupsPrice c q n A T ≤ if A then 1 else 3 := by
  cases A <;> simp only [fanGroupsPrice, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> norm_num

/-- Its bounds. -/
theorem fanGroups_miss (C : Set ℕ) (T : List V) : 0 ≤ fanGroupsMiss c q n C T ∧ fanGroupsMiss c q n C T ≤ 1 := by
  unfold fanGroupsMiss; split_ifs <;> norm_num

/-- **The choice after the looks.**  `X₁` was chosen at the end of `ρ₀`, with the price `A`; the robot followed it along `ρ₁` and knows the set `C` of the cheap rungs of the group.  It takes a tour `X` of almost least lower weight plus both prices.  Against every offline walk `Z` a link pays, or `Z` is changed at the group
into a tour `Z'` that is shorter by more than the robot gave up. -/
theorem fanGroups_state (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (hκ : FanGroupsAt c lo q n κ) (A : Bool) (C : Set ℕ) {Y X₁ ρ₀ ρ₁ : List V} (hY : ModesTour G B p e Y) (y0 : ρ₀ <+: Y) (r0 : fanGroupsEarly c q n ρ₀ ∧ fanGroupsFirst c q ρ₀) (hX₁ : ModesTour G B p e X₁) (xs : FanTiesSame c q X₁ Y)
    (x1 : ∀ T, ModesTour G B p e T → ρ₀ <+: T → FanTiesSame c q T Y → walkWeight lo X₁ + κ / 100 * fanGroupsPrice c q n A X₁ ≤ walkWeight lo T + κ / 100 * fanGroupsPrice c q n A T + κ / 2000)
    (r1 : ρ₁ <+: X₁) (r2 : ∀ x ∈ ρ₁, fanTiesLeft c n x) (r3 : ∀ j, q ≤ j → j ≤ n → modesUse s(c false j, c true j) ρ₁ = 0) (r4 : ρ₀ <+: ρ₁) :
    ∃ X, ModesTour G B p e X ∧ ρ₁ <+: X ∧ FanTiesSame c q X Y ∧ ∀ w, ChordsOk G B lo θ w → (∀ j, q ≤ j → j ≤ n → (j ∈ C ↔ rungsRung c w j ≤ 5 / 4 * rungsRung c lo j)) →
      (if A then ∀ m, m + 1 = q → 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m else fanGroupsEarly c q n ρ₁ ∨ ∃ m, m + 1 = q ∧ rungsSide c w true m ≤ 5 / 4 * rungsSide c lo true m) →
      ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧
        walkWeight lo X + walkWeight lo Z' + κ / 220 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x) / 2 := by
  have κ0 := hκ.pos
  have hq := hκ.le
  have hway : fanGroupsWay c q n lo ≤ 12 / 10000 * κ := by
    have h1 : 10000 * fanGroupsSum c q n lo false ≤ κ := hκ.light false
    have h2 : 10000 * fanGroupsSum c q n lo true ≤ κ := hκ.light true
    unfold fanGroupsWay; linarith
  set φ := fanGroupsPrice c q n A with hφ
  set ψ := fanGroupsMiss c q n C with hψ
  have φ0 : ∀ T, 0 ≤ φ T := fun T => (fanGroups_price A T).1
  have φ1 : ∀ T, φ T ≤ if A then 1 else 3 := fun T => (fanGroups_price A T).2
  have φ3 : ∀ T, φ T ≤ 3 := fun T => (φ1 T).trans (by split_ifs <;> norm_num)
  have ψ0 : ∀ T, 0 ≤ ψ T := fun T => (fanGroups_miss C T).1
  have ψ1 : ∀ T, ψ T ≤ 1 := fun T => (fanGroups_miss C T).2
  have mφ0 : ∀ T, 0 ≤ κ / 100 * φ T := fun T => mul_nonneg (by linarith) (φ0 T)
  have mφ3 : ∀ T, κ / 100 * φ T ≤ κ / 100 * 3 := fun T => mul_le_mul_of_nonneg_left (φ3 T) (by linarith)
  have mψ0 : ∀ T, 0 ≤ κ / 10 * ψ T := fun T => mul_nonneg (by linarith) (ψ0 T)
  have mψ1 : ∀ T, κ / 10 * ψ T ≤ κ / 10 * 1 := fun T => mul_le_mul_of_nonneg_left (ψ1 T) (by linarith)
  obtain ⟨X, ⟨t1, t2, t3⟩, t4⟩ := fanTies_near (P := fun T => ModesTour G B p e T ∧ ρ₁ <+: T ∧ FanTiesSame c q T Y) (f := fun T => walkWeight lo T + κ / 100 * φ T + κ / 10 * ψ T)
    (fun T hT => by have := fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.1.chain; have := mφ0 T; have := mψ0 T; linarith) ⟨hX₁, r1, xs⟩ (show 0 < κ / 2000 by linarith)
  refine ⟨X, t1, t2, t3, fun w hw hC hA Z hZ => ?_⟩
  have tX := t4 X₁ ⟨hX₁, r1, xs⟩
  have tY := x1 Y hY y0 fun _ _ => rfl
  have θ0 : 0 ≤ θ := by linarith
  have mF : ∀ x, (x.1 = none ∧ q ≤ x.2 ∧ x.2 ≤ n) ∨ (x.1 ≠ none ∧ x.2 = n) ∨ (x.1 = some true ∧ x.2 + 1 = q) → x ∈ fanGroupsLinks K q n := fun x h => Finset.mem_filter.2 ⟨by
    obtain ⟨x, i⟩ := x
    refine opposite_links.2 ?_
    rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> dsimp only at *
    exacts [⟨by omega, Or.inl a1⟩, ⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inr (by omega)⟩], h⟩
  have mr : ∀ j, q ≤ j ∧ j ≤ n → (none, j) ∈ fanGroupsLinks K q n := fun j h => mF _ (Or.inl ⟨rfl, h⟩)
  have mg : ∀ a, (some a, n) ∈ fanGroupsLinks K q n := fun a => mF _ (Or.inr (Or.inl ⟨by simp, rfl⟩))
  have ml : ∀ m, m + 1 = q → (some true, m) ∈ fanGroupsLinks K q n := fun m h => mF _ (Or.inr (Or.inr ⟨rfl, h⟩))
  have term0 : 0 ≤ ∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x := Finset.sum_nonneg fun x hx => fanTies_term H θ0 hw X Z (hκ.links hx).1
  -- a link pays
  have pay : ∀ x ∈ fanGroupsLinks K q n, ((longRungsUse c X x ≠ 0 ∧ longRungsUse c Z x ≠ 0) ∨ (longRungsUse c X x ≠ 0 ∧ w (oppositeEdge c x) ≤ 5 / 4 * lo (oppositeEdge c x)) ∨ (longRungsUse c Z x ≠ 0 ∧ 5 / 4 * lo (oppositeEdge c x) ≤ w (oppositeEdge c x))) →
      ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧ walkWeight lo X + walkWeight lo Z' + κ / 220 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x) / 2 := fun x hx h => by
    have := fanTies_pay H h1 hlo hw (fun y hy => (hκ.links hy).1) hx (hκ.links hx).2.2.2 h
    exact ⟨Z, hZ, fun _ _ => rfl, by linarith [mφ0 X, mψ0 X, mφ0 X₁, mφ3 Y, mψ1 X₁]⟩
  by_cases sh : ∃ x ∈ fanGroupsLinks K q n, longRungsUse c X x ≠ 0 ∧ longRungsUse c Z x ≠ 0
  · obtain ⟨x, hx, h⟩ := sh
    exact pay x hx (Or.inl h)
  have sh' : ∀ x ∈ fanGroupsLinks K q n, longRungsUse c X x ≠ 0 → longRungsUse c Z x = 0 := fun x hx h => by_contra fun h' => sh ⟨x, hx, h, h'⟩
  have sh'' : ∀ x ∈ fanGroupsLinks K q n, longRungsUse c Z x ≠ 0 → longRungsUse c X x = 0 := fun x hx h => by_contra fun h' => sh ⟨x, hx, h', h⟩
  by_cases cX : ∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c X (none, j) ≠ 0
  · obtain ⟨j, hj, h2, h3⟩ := cX
    exact pay _ (mr j hj) (Or.inr (Or.inl ⟨h3, (hC j hj.1 hj.2).1 h2⟩))
  -- from now on the robot uses no cheap rung
  have ψX : ψ X = 1 := ite_eq_right cX
  have star : ∀ T, ModesTour G B p e T → ρ₀ <+: T → FanTiesSame c q T X → walkWeight lo X + κ / 100 * φ X ≤ walkWeight lo T + κ / 100 * φ T + κ / 1000 := fun T a1 a2 a3 => by
    have := x1 T a1 a2 fun x hx => (a3 x hx).trans (t3 x hx)
    rw [ψX] at tX
    linarith [mψ1 X₁]
  have starY := star Y hY y0 fun x hx => (t3 x hx).symm
  -- the offline walk is changed; the new tour of the robot has a cheap rung
  have trade : ∀ X' Z', ModesTour G B p e X' → ModesTour G B p e Z' → walkWeight lo X' + walkWeight lo Z' ≤ walkWeight lo X + walkWeight lo Z + 2 * fanGroupsWay c q n lo → ρ₁ <+: X' → FanTiesSame c q X' X → FanTiesSame c q Z' Z →
      (∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c X' (none, j) ≠ 0) → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧ walkWeight lo X + walkWeight lo Z' + κ / 220 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x) / 2 :=
    fun X' Z' a1 a2 a3 a4 a5 a6 a7 => by
      have b1 := t4 X' ⟨a1, a4, fun x hx => (a5 x hx).trans (t3 x hx)⟩
      rw [ψX, show ψ X' = 0 from ite_eq_left a7] at b1
      exact ⟨Z', a2, a6, by linarith [mφ0 X, mφ3 X', mφ3 Y]⟩
  -- the offline walk is changed; the new tour of the robot has a lower first price
  have trade' : ∀ X' Z', ModesTour G B p e X' → ModesTour G B p e Z' → walkWeight lo X' + walkWeight lo Z' ≤ walkWeight lo X + walkWeight lo Z + 2 * fanGroupsWay c q n lo → ρ₀ <+: X' → FanTiesSame c q X' X → FanTiesSame c q Z' Z →
      φ Y + φ X' + 1 ≤ 2 * φ X → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧ walkWeight lo X + walkWeight lo Z' + κ / 220 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x) / 2 :=
    fun X' Z' a1 a2 a3 a4 a5 a6 a7 => by
      have b1 := star X' a1 a4 a5
      have b2 := mul_le_mul_of_nonneg_left a7 (show 0 ≤ κ / 100 by linarith)
      exact ⟨Z', a2, a6, by linarith⟩
  have p0 : ρ₀ <+: X := r4.trans t2
  -- each of the two uses one side of the gap
  obtain ⟨a, xa⟩ := longRungs_gap H t1 hn
  have za := sh' _ (mg a) xa
  have zb : longRungsUse c Z (some (!a), n) ≠ 0 := by
    obtain ⟨b, hb⟩ := longRungs_gap H hZ hn
    have : b = !a := by cases a <;> cases b <;> first | rfl | exact absurd za hb
    rwa [this] at hb
  have xb := sh'' _ (mg (!a)) zb
  by_cases rZ : ∃ j, (q ≤ j ∧ j ≤ n) ∧ longRungsUse c Z (none, j) ≠ 0
  · have zC : ∀ j, q ≤ j ∧ j ≤ n → longRungsUse c Z (none, j) ≠ 0 → j ∉ C → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧ walkWeight lo X + walkWeight lo Z' + κ / 220 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x) / 2 := fun j hj h2 h3 =>
      pay _ (mr j hj) (Or.inr (Or.inr ⟨h2, (not_le.1 fun h => h3 ((hC j hj.1 hj.2).2 h)).le⟩))
    by_cases rX : ∃ i, (q ≤ i ∧ i ≤ n) ∧ longRungsUse c X (none, i) ≠ 0
    · obtain ⟨i, hi, xi⟩ := rX
      obtain ⟨j, hj, zj⟩ := rZ
      by_cases jC : j ∈ C
      · obtain ⟨X', a1, a2, a3, a4, a5⟩ := fanGroups_replace H hn hi hj l0 t1 xi
        obtain ⟨Z', b1, b2, b3, b4, -⟩ := fanGroups_replace H hn hj hi l0 hZ zj
        exact trade X' Z' a1 b1 (by linarith) (a5 _ t2 (r3 i hi.1 hi.2)) a4 b4 ⟨j, hj, jC, a2⟩
      · exact zC j hj zj jC
    · have rX' : ∀ j, q ≤ j → j ≤ n → longRungsUse c X (none, j) = 0 := fun j j1 j2 => by_contra fun h => rX ⟨j, ⟨j1, j2⟩, h⟩
      obtain ⟨m, hm, xl⟩ := (fanGroups_enter H hq hn hp hpv he heB t1 _ xb).resolve_left rX
      have zl := sh' _ (ml m hm) xl
      subst hm
      cases a with
      | false =>
        obtain ⟨k, A', D, hk, zk, a1, a2, a3, a4, ⟨a5, a6⟩, -, ⟨a7, -⟩⟩ := fanGroups_swap H hq hn hlo l0 hp hpv he t1 hZ rX' xb zl za
        cases A with
        | true =>
          refine trade' A' D a1 a2 a3 (a6 _ p0 r0.1) a5 a7 ?_
          have b1 : φ X = 1 := by
            have h2 : ¬ ((∃ j, (m + 1 ≤ j ∧ j ≤ n) ∧ longRungsUse c X (none, j) ≠ 0) ∨ longRungsUse c X (some true, n) ≠ 0) := fun h => h.elim rX fun h => h xb
            simp only [hφ, fanGroupsPrice, ite_true]; exact ite_eq_right h2
          have b2 : φ A' = 0 := by simp only [hφ, fanGroupsPrice, ite_true]; exact ite_eq_left (Or.inl ⟨k, hk, a4⟩)
          have b3 := φ1 Y
          rw [ite_eq_left rfl] at b3
          rw [b1, b2]; linarith
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hA
          rcases hA with hA | ⟨m', h2, h3⟩
          · by_cases kC : k ∈ C
            · exact trade A' D a1 a2 a3 (a6 _ t2 hA) a5 a7 ⟨k, hk, kC, a4⟩
            · exact zC k hk zk kC
          · obtain rfl : m' = m := by omega
            exact pay _ (ml _ h2) (Or.inr (Or.inl ⟨xl, h3⟩))
      | true =>
        obtain ⟨k, E, A', hk, zk, a1, a2, a3, a4, ⟨a5, a6⟩, -, ⟨a7, -⟩⟩ := fanGroups_both H hq hn hlo l0 hp hpv he t1 hZ xb (fun m' h => by rwa [show m' = m by omega]) za
        by_cases kC : k ∈ C
        · exact trade E A' a1 a2 a3 (a6 _ t2 r2) a5 a7 ⟨k, hk, kC, a4⟩
        · exact zC k hk zk kC
  · have rZ' : ∀ j, q ≤ j → j ≤ n → longRungsUse c Z (none, j) = 0 := fun j j1 j2 => by_contra fun h => rZ ⟨j, ⟨j1, j2⟩, h⟩
    obtain ⟨m, hm, zl⟩ := (fanGroups_enter H hq hn hp hpv he heB hZ _ za).resolve_left rZ
    have xl := sh'' _ (ml m hm) zl
    subst hm
    cases A with
    | true => exact pay _ (ml m rfl) (Or.inr (Or.inr ⟨zl, by simp only [ite_true] at hA; exact hA m rfl⟩))
    | false =>
      have nl : ¬ ∃ m', m' + 1 = m + 1 ∧ longRungsUse c X (some true, m') ≠ 0 := fun ⟨m', h2, h3⟩ => h3 (by rwa [show m' = m by omega])
      have b3 := φ1 Y
      simp only [Bool.false_eq_true, ite_false] at b3
      cases a with
      | true =>
        obtain ⟨k, A', D, -, -, a1, a2, a3, -, ⟨a5, -⟩, a4, ⟨a7, a6⟩⟩ := fanGroups_swap H hq hn hlo l0 hp hpv he hZ t1 rZ' za xl xb
        refine trade' D A' a2 a1 (by linarith) (a6 _ p0 r0) a7 a5 ?_
        have b1 : φ X = 2 := by simp only [hφ, fanGroupsPrice, Bool.false_eq_true, ite_false]; rw [ite_eq_right nl, ite_eq_left xa]
        have b2 : φ D = 0 := by simp only [hφ, fanGroupsPrice, Bool.false_eq_true, ite_false]; exact ite_eq_left ⟨m, rfl, a4⟩
        rw [b1, b2]; linarith
      | false =>
        obtain ⟨k, E, A', -, -, a1, a2, a3, -, ⟨a5, -⟩, a4, ⟨a7, a6⟩⟩ := fanGroups_both H hq hn hlo l0 hp hpv he hZ t1 za (fun m' h => by rwa [show m' = m by omega]) xb
        refine trade' A' E a2 a1 (by linarith) (a6 _ p0 r0.1) a7 a5 ?_
        have b1 : φ X = 3 := by simp only [hφ, fanGroupsPrice, Bool.false_eq_true, ite_false]; rw [ite_eq_right nl, ite_eq_right fun h => h xb]
        have b2 : φ A' ≤ 2 := by simp only [hφ, fanGroupsPrice, Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
        rw [b1]; linarith

omit [DecidableEq V] in
/-- **Where a walk first comes to the group**: the first node in a set `S` that holds both sides of the columns `q, …, n`.  It lies before the gap; if `S` also holds the node before the group, it is not in the group. -/
theorem fanGroups_reach (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) {S : V → Prop} (hS : ∀ f i, q ≤ i → i ≤ n → S (c f i)) : ∀ (Y : List V) (p : V), Y.head? = some p → Y.IsChain (BranchLink G B) → fanTiesLeft c n p → (∃ x ∈ Y, S x) →
    ∃ ρ z, (ρ ++ [z]) <+: Y ∧ S z ∧ (∀ x ∈ ρ, ¬ S x) ∧ (∀ x ∈ ρ ++ [z], fanTiesLeft c n x) ∧ ((∀ m, m + 1 = q → S (c true m)) → ¬ fanGroupsTop c q n p → ¬ fanGroupsTop c q n z)
  | [], _, h, _, _, _ => by simp at h
  | x :: t, p, h, hc, hp, hb => by
    obtain rfl : x = p := by simpa using h
    by_cases hx : S x
    · exact ⟨[], x, ⟨t, rfl⟩, hx, by simp, fun y hy => by simp at hy; rw [hy]; exact hp, fun _ h => h⟩
    · cases t with
      | nil =>
        obtain ⟨y, hy, hy'⟩ := hb
        exact absurd (List.mem_singleton.1 hy ▸ hy') hx
      | cons y t' =>
        obtain ⟨hl, hc'⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨f, i, hi, rfl⟩ := hp
        obtain ⟨f', j, hj, rfl⟩ := (H.mem y).1 hl.2.2
        have hi1 : i < q := by by_contra h'; exact hx (hS f i (by omega) hi)
        have hy : fanTiesLeft c n (c f' j) := by
          rcases H.link_cases (by omega) hj hl with ⟨-, rfl⟩ | ⟨rfl, h3⟩
          · exact ⟨_, _, hi, rfl⟩
          · exact ⟨_, j, by omega, rfl⟩
        obtain ⟨ρ, z, a1, a2, a3, a4, a5⟩ := fanGroups_reach H hq hn hS (c f' j :: t') _ rfl hc' hy (by
          obtain ⟨v, hv, hv'⟩ := hb
          rcases List.mem_cons.1 hv with rfl | hv
          exacts [absurd hv' hx, ⟨v, hv, hv'⟩])
        refine ⟨c f i :: ρ, z, List.cons_prefix_cons.2 ⟨rfl, a1⟩, a2, fun v hv => ?_, fun v hv => ?_, fun h2 _ => a5 h2 ?_⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [hx, a3 v hv]
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [⟨f, i, hi, rfl⟩, a4 v hv]
        · rw [fanGroups_top H hn.le hj]
          rintro ⟨rfl, h4, h5⟩
          rcases H.link_cases (by omega) hj hl with ⟨-, rfl⟩ | ⟨rfl, h3⟩
          · omega
          · exact hx (h2 i (by omega))

/-- **The step at a group.**  The robot goes on to the first node where it sees the long link before the group or stands below the group, chooses a tour, follows it to the first node of the group or below it, looks at all rungs of the group by a light way there and back, and chooses again. -/
theorem fanGroups_step (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (hκ : FanGroupsAt c lo q n κ) : FanTiesStep G B c lo θ p e q n (fanGroupsLinks K q n) (κ / 250) := by
  classical
  intro Y π hY p1 p2 Good hG
  have κ0 := hκ.pos
  have hq := hκ.le
  set S : V → Prop := fun x => (∃ f i, q ≤ i ∧ i ≤ n ∧ x = c f i) ∨ ∃ m, m + 1 = q ∧ x = c true m with hS
  have hmem : ∀ {T : List V}, ModesTour G B p e T → c false n ∈ T := fun hT => (hT.mem _).2 (H.node false hn.le)
  obtain ⟨ρ, z, a1, a2, a3, a4, a5⟩ := fanGroups_reach H hq hn (S := S) (fun f i i1 i2 => Or.inl ⟨f, i, i1, i2, rfl⟩) Y p hY.head hY.chain hp ⟨_, hmem hY, Or.inl ⟨false, n, hq, le_rfl, rfl⟩⟩
  have zt : ¬ fanGroupsTop c q n z := a5 (fun m hm => Or.inr ⟨m, hm, rfl⟩) hpv
  have early : fanGroupsEarly c q n (ρ ++ [z]) := fun x hx => ⟨a4 x hx, by
    rcases List.mem_append.1 hx with h | h
    · exact fun ⟨i, i1, i2, i3⟩ => a3 x h (Or.inl ⟨true, i, i1, i2, i3⟩)
    · rw [List.mem_singleton.1 h]; exact zt⟩
  have first : fanGroupsFirst c q (ρ ++ [z]) := ⟨ρ, z, rfl, fun m hm h => a3 _ h (Or.inr ⟨m, hm, rfl⟩)⟩
  have hπ : π <+: ρ ++ [z] := by
    rcases List.prefix_or_prefix_of_prefix p1 a1 with h | h
    · exact h
    · obtain ⟨f, i, i1, i2⟩ := p2 z (h.subset (by simp))
      exfalso
      rcases a2 with ⟨f', i', j1, j2, j3⟩ | ⟨m, j1, j3⟩
      · have := (H.inj _ _ _ _ (by omega) (by omega) (i2.symm.trans j3)).2; omega
      · have := (H.inj _ _ _ _ (by omega) (by omega) (i2.symm.trans j3)).2; omega
  -- the first look
  obtain ⟨W, w1, w2, w3⟩ := fanTies_look (I := fun _ => True) (fun w => decide (∃ m, m + 1 = q ∧ z = c true m ∧ 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m)) hπ (fun w w' h => by
    have : ∀ m, z = c true m → rungsSide c w true m = rungsSide c w' true m := fun m hm => h _ ⟨z, by simp, by rw [hm]; exact Sym2.mem_mk_left _ _⟩
    exact decide_eq_decide.2 (exists_congr fun m => and_congr_right fun _ => and_congr_right fun hm => by rw [this m hm])) (Good := Good) fun A => by
    obtain ⟨X₁, ⟨b1, b2, b3⟩, b4⟩ := fanTies_near (P := fun T => ModesTour G B p e T ∧ (ρ ++ [z]) <+: T ∧ FanTiesSame c q T Y) (f := fun T => walkWeight lo T + κ / 100 * fanGroupsPrice c q n A T)
      (fun T hT => add_nonneg (fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.1.chain) (mul_nonneg (by linarith) (fanGroups_price A T).1)) ⟨hY, a1, fun _ _ => rfl⟩ (show 0 < κ / 2000 by linarith)
    obtain ⟨ρ', z₁, c1, ⟨f, i, i1, i2, rfl⟩, c3, c4, -⟩ := fanGroups_reach H hq hn (S := fun x => ∃ f i, q ≤ i ∧ i ≤ n ∧ x = c f i) (fun f i i1 i2 => ⟨f, i, i1, i2, rfl⟩) X₁ p b1.head b1.chain hp ⟨_, hmem b1, false, n, hq, le_rfl, rfl⟩
    have r4 : (ρ ++ [z]) <+: ρ' ++ [c f i] := by
      rcases List.prefix_or_prefix_of_prefix b2 c1 with h | ⟨T, hT⟩
      · exact h
      · rcases List.eq_nil_or_concat T with rfl | ⟨T', s, rfl⟩
        · rw [List.append_nil] at hT; rw [hT]
        · rw [List.concat_eq_append, ← List.append_assoc] at hT
          exact absurd (Or.inl ⟨f, i, i1, i2, rfl⟩) (a3 (c f i) (by rw [← (List.append_inj' hT rfl).1]; simp))
    have r3 : ∀ j, q ≤ j → j ≤ n → modesUse s(c false j, c true j) (ρ' ++ [c f i]) = 0 := fun j j1 j2 => by
      have key : c (!f) j ∉ ρ' ++ [c f i] := fun h => by
        rcases List.mem_append.1 h with h | h
        · exact c3 _ h ⟨_, j, j1, j2, rfl⟩
        · have := (H.inj _ _ _ _ (by omega) (by omega) (List.mem_singleton.1 h)).1
          cases f <;> simp at this
      cases f
      · rw [Sym2.eq_swap]; exact fanTwoGates_absent _ key
      · exact fanTwoGates_absent _ key
    have way1 : LooksWay G B p (c f i) (ρ' ++ [c f i]) := by
      obtain ⟨R, hR⟩ := c1
      have := looks_way b1
      rw [← hR, List.append_assoc, List.singleton_append] at this
      exact (fanGate_cut this).1
    obtain ⟨L, s1, s2, s3⟩ := fanGroups_sweep H hn.le f ⟨i1, i2⟩ ⟨i1, i2⟩
    obtain ⟨M, m1, m2, m3, m4⟩ := fanGroups_glue way1 s1
    -- the second look
    refine fanTies_look (I := fun w => True ∧ decide (∃ m, m + 1 = q ∧ z = c true m ∧ 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m) = A) (fun w => {j : ℕ | (q ≤ j ∧ j ≤ n) ∧ rungsRung c w j ≤ 5 / 4 * rungsRung c lo j}) (r4.trans m4) (fun w w' h => ?_) fun C => ?_
    · ext j
      refine and_congr_right fun hj => ?_
      rw [show rungsRung c w j = rungsRung c w' j from h _ ⟨c f j, (m3 _).2 (Or.inr ((s2 _).2 ⟨j, hj.1, hj.2, rfl⟩)), by cases f; exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]⟩]
    · obtain ⟨X, x1, x2, x3, x4⟩ := fanGroups_state H h1 hlo l0 hn hp hpv he heB hκ A C hY a1 ⟨early, first⟩ b1 b3 (fun T t1 t2 t3 => b4 T ⟨t1, t2, t3⟩) c1 c4 r3 r4
      obtain ⟨R, hR⟩ := x2
      have hX := looks_way x1
      rw [← hR, List.append_assoc, List.singleton_append] at hX
      obtain ⟨-, way2⟩ := fanGate_cut hX
      obtain ⟨X₃, y1, y2, y3, y4⟩ := fanGroups_glue m1 way2
      have eX : ∀ w : Sym2 V → ℝ, walkWeight w X₃ = walkWeight w X + walkWeight w L := fun w => by
        have h2 := modes_append_weight w ρ' R (c f i)
        rw [show ρ' ++ c f i :: R = X by rw [← hR]; simp] at h2
        rw [y2, m2, h2]; ring
      have use : ∀ x, longRungsUse c X x ≤ longRungsUse c X₃ x := fun x => by
        have := eX (fanTwoGatesMark (oppositeEdge c x))
        rw [fanTwoGates_use, fanTwoGates_use] at this
        have h2 := (s3 _ (fanTwoGates_mark (oppositeEdge c x))).1
        have h3 : (modesUse (oppositeEdge c x) X : ℝ) ≤ modesUse (oppositeEdge c x) X₃ := by linarith
        exact_mod_cast h3
      have same : FanTiesSame c q X₃ X := fanGroups_same H (hq.trans hn.le) fun w hw => by
        have := s3 w hw.1
        rw [hw.sum hn.le] at this
        rw [eX]; linarith [this.1, this.2]
      refine hG X₃ M (fun w => (True ∧ decide (∃ m, m + 1 = q ∧ z = c true m ∧ 5 / 4 * rungsSide c lo true m ≤ rungsSide c w true m) = A) ∧ {j : ℕ | (q ≤ j ∧ j ≤ n) ∧ rungsRung c w j ≤ 5 / 4 * rungsRung c lo j} = C) (y1.tour fun v hv => ?_) y4 (fun x hx => ?_) (fun x hx => (same x hx).trans (x3 x hx)) fun w hw hI Z hZ => ?_
      · have := (x1.mem v).2 hv
        rw [y3, m3]
        rw [← hR] at this
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
      · rcases (m3 x).1 hx with h | h
        · exact c4 x h
        · obtain ⟨j, -, j2, rfl⟩ := (s2 x).1 h; exact ⟨f, j, j2, rfl⟩
      · obtain ⟨⟨-, hA⟩, hC⟩ := hI
        obtain ⟨Z', z1, z2, z3⟩ := x4 w hw (fun j j1 j2 => by rw [← hC]; exact ⟨fun h => h.2, fun h => ⟨⟨j1, j2⟩, h⟩⟩) (by
          cases A with
          | true =>
            obtain ⟨m, g1, -, g3⟩ := of_decide_eq_true hA
            simp only [ite_true]
            exact fun m' hm' => by rwa [show m' = m by omega]
          | false =>
            have hA := of_decide_eq_false hA
            simp only [Bool.false_eq_true, ite_false]
            rcases a2 with ⟨f', i', j1, j2, rfl⟩ | ⟨m, g1, g2⟩
            · left
              have hz : c f' i' = c f i := by
                rcases List.mem_append.1 (r4.subset (by simp : c f' i' ∈ ρ ++ [c f' i'])) with h | h
                exacts [absurd ⟨f', i', j1, j2, rfl⟩ (c3 _ h), List.mem_singleton.1 h]
              intro x hx
              refine ⟨c4 x hx, ?_⟩
              rcases List.mem_append.1 hx with h | h
              · exact fun ⟨i, i1, i2, i3⟩ => c3 x h ⟨true, i, i1, i2, i3⟩
              · rw [List.mem_singleton.1 h, ← hz]; exact zt
            · exact Or.inr ⟨m, g1, (not_le.1 fun h => hA ⟨m, g1, g2, h⟩).le⟩) Z hZ
        refine ⟨Z', z1, z2, ?_⟩
        have h2 : ∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X Z x ≤ ∑ x ∈ fanGroupsLinks K q n, fanTiesTerm c lo w θ X₃ Z x := Finset.sum_le_sum fun x hx => by
          have h3 := (hw _ _ (fanLightBlocks_link H (hκ.links hx).1)).2
          unfold fanTiesTerm
          exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (use x)) (sub_nonneg.2 h3)) _
        have h3 := (s3 lo l0).2
        have h4 : 10000 * fanGroupsSum c q n lo f ≤ κ := hκ.light f
        rw [eX]; linarith
  exact ⟨W, w1, w2, fun w => w3 w trivial⟩

end Stage

/-! ## Groups whose long links are not light together -/

section Long

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ κ : ℝ} {q n i j : ℕ} {p e r : V}

/-- **Part of a group is cut out**: the long-side nodes of the columns `i + 1, …, j`, if the walk enters and leaves them over rungs only.  Every visit is replaced by a light way below, and each saves two rungs. -/
theorem fanGroups_skip (H : RungsLadder G B K c) (hj : j ≤ K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hr : ∀ m, i + 1 ≤ m → m ≤ j → κ ≤ rungsRung c lo m) (hs : 3 * fanGroupsSum c (i + 1) j lo false ≤ κ) (hrP : ¬ fanGroupsTop c (i + 1) j r) :
    ∀ (Q : List V) (p : V), LooksWay G B p r Q → (∀ x y, BranchLink G B x y → (x ∈ Q ∧ y ∈ Q → ∀ m, (m = i ∨ m = j) → s(x, y) = s(c true m, c true (m + 1)) → ¬ [x, y] <:+: Q ∧ ¬ [y, x] <:+: Q)) →
    (¬ fanGroupsTop c (i + 1) j p → ∃ Q₀, LooksWay G B p r Q₀ ∧ (∀ x ∈ Q₀, ¬ fanGroupsTop c (i + 1) j x) ∧ (∀ x ∈ Q, ¬ fanGroupsTop c (i + 1) j x → x ∈ Q₀) ∧ walkWeight lo Q₀ ≤ walkWeight lo Q ∧ ((∃ x ∈ Q, fanGroupsTop c (i + 1) j x) → walkWeight lo Q₀ + κ ≤ walkWeight lo Q) ∧
      (∀ w, FanGroupsLow K c (i + 1) w → walkWeight w Q₀ = walkWeight w Q) ∧ ∀ π, π <+: Q → (∀ x ∈ π, ¬ fanGroupsTop c (i + 1) j x) → π <+: Q₀) ∧
    (fanGroupsTop c (i + 1) j p → ∀ k, i + 1 ≤ k → k ≤ j → ∃ Q₀, LooksWay G B (c false k) r Q₀ ∧ (∀ x ∈ Q₀, ¬ fanGroupsTop c (i + 1) j x) ∧ (∀ x ∈ Q, ¬ fanGroupsTop c (i + 1) j x → x ∈ Q₀) ∧ walkWeight lo Q₀ ≤ walkWeight lo Q ∧
      ∀ w, FanGroupsLow K c (i + 1) w → walkWeight w Q₀ = walkWeight w Q)
  | [], _, h, _ => absurd h.head (by simp)
  | [z], p, h, _ => by
    obtain rfl : z = p := by simpa using h.head
    obtain rfl : z = r := by simpa using h.last
    exact ⟨fun hp => ⟨[z], h, fun x hx => by rw [List.mem_singleton.1 hx]; exact hp, fun x hx _ => hx, le_rfl, fun ⟨x, hx, hx'⟩ => absurd (List.mem_singleton.1 hx ▸ hx') hp, fun _ _ => rfl, fun _ h _ => h⟩, fun hp => absurd hp hrP⟩
  | z :: z' :: t, p, h, hu => by
    obtain rfl : z = p := by simpa using h.head
    have hl := (List.isChain_cons_cons.1 h.chain).1
    obtain ⟨-, h2⟩ := fanGate_cut (A := [z]) (x := z') (R := t) h
    have e0 : ∀ w : Sym2 V → ℝ, walkWeight w (z :: z' :: t) = w s(z, z') + walkWeight w (z' :: t) := fun _ => rfl
    have hinf : (z' :: t) <:+: z :: z' :: t := ⟨[z], [], by simp⟩
    obtain ⟨i1, i2⟩ := fanGroups_skip H hj hlo l0 hr hs hrP (z' :: t) z' h2 fun x y hxy hm m hm' he => by
      obtain ⟨g1, g2⟩ := hu x y hxy ⟨List.mem_cons_of_mem _ hm.1, List.mem_cons_of_mem _ hm.2⟩ m hm' he
      exact ⟨fun h' => g1 (h'.trans hinf), fun h' => g2 (h'.trans hinf)⟩
    have h00 : [z, z'] <:+: z :: z' :: t := ⟨[], t, by simp⟩
    -- a step between the part and the rest goes over a rung
    have cross : ∀ x y, BranchLink G B x y → ((x = z ∧ y = z') ∨ (x = z' ∧ y = z)) → ¬ fanGroupsTop c (i + 1) j x → fanGroupsTop c (i + 1) j y → ∃ m, i + 1 ≤ m ∧ m ≤ j ∧ x = c false m ∧ y = c true m := fun x y hxy hor hx hy => by
      obtain ⟨f, a, ha, rfl⟩ := (H.mem x).1 hxy.2.1
      obtain ⟨b, b1, b2, rfl⟩ := hy
      rw [fanGroups_top H hj ha] at hx
      have no : ∀ m, (m = i ∨ m = j) → s(c f a, c true b) ≠ s(c true m, c true (m + 1)) := fun m hm he => by
        have hmem : c f a ∈ z :: z' :: t ∧ c true b ∈ z :: z' :: t := by rcases hor with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> simp
        obtain ⟨g1, g2⟩ := hu _ _ hxy hmem m hm he
        rcases hor with ⟨h3, h4⟩ | ⟨h3, h4⟩
        exacts [g1 (by rw [h3, h4]; exact h00), g2 (by rw [h3, h4]; exact h00)]
      rcases H.link_cases ha (b2.trans hj) hxy with ⟨h3, rfl⟩ | ⟨rfl, h3⟩
      · obtain rfl : f = false := by cases f; exacts [rfl, absurd h3 (by simp)]
        exact ⟨a, b1, b2, rfl, rfl⟩
      · have h4 : ¬ (i + 1 ≤ a ∧ a ≤ j) := fun h => hx ⟨rfl, h.1, h.2⟩
        rcases h3 with rfl | rfl
        · obtain rfl : a = i := by omega
          exact absurd rfl (no a (Or.inl rfl))
        · obtain rfl : b = j := by omega
          exact absurd Sym2.eq_swap (no b (Or.inr rfl))
    constructor
    · intro hp
      by_cases hz : fanGroupsTop c (i + 1) j z'
      · obtain ⟨k, k1, k2, rfl, rfl⟩ := cross z z' hl (Or.inl ⟨rfl, rfl⟩) hp hz
        obtain ⟨Q₀, a1, a2, a3, a4, a5⟩ := i2 hz k k1 k2
        have hk := hr k k1 k2
        have h0 : 0 ≤ lo s(c false k, c true k) := l0 _
        refine ⟨Q₀, a1, a2, fun x hx hx' => ?_, by rw [e0]; linarith, fun _ => by rw [e0]; unfold rungsRung at hk; linarith, fun w hw => by rw [e0, a5 w hw, show w s(c false k, c true k) = 0 from hw.rung k1 (k2.trans hj), zero_add], fun π h3 h4 => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [List.mem_of_mem_head? a1.head, a3 x hx hx']
        · match π, h3, h4 with
          | [], _, _ => exact List.nil_prefix
          | [s], h3, _ =>
            rw [(List.cons_prefix_cons.1 h3).1]
            have := a1.head
            cases Q₀ with
            | nil => simp at this
            | cons s' T => rw [show s' = c false k by simpa using this]; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
          | s :: s' :: π', h3, h4 =>
            have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h3).2).1
            exact absurd hz (h4 _ (by simp [this]))
      · obtain ⟨Q₀, a1, a2, a3, a4, a5, a6, a7⟩ := i1 hz
        obtain ⟨b1, b2⟩ := fanTies_cons hl a1
        refine ⟨z :: Q₀, b1, fun x hx => ?_, fun x hx hx' => ?_, by rw [e0, b2]; linarith, fun ⟨x, hx, hx'⟩ => ?_, fun w hw => by rw [e0, b2, a6 w hw], fun π h3 h4 => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [hp, a2 x hx]
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [List.mem_cons_self, List.mem_cons_of_mem _ (a3 x hx hx')]
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hx' hp
          · rw [e0, b2]; linarith [a5 ⟨x, hx, hx'⟩]
        · cases π with
          | nil => exact List.nil_prefix
          | cons s π' =>
            obtain ⟨rfl, h5⟩ := List.cons_prefix_cons.1 h3
            exact List.cons_prefix_cons.2 ⟨rfl, a7 _ h5 fun x hx => h4 x (List.mem_cons_of_mem _ hx)⟩
    · intro hp k k1 k2
      by_cases hz : fanGroupsTop c (i + 1) j z'
      · obtain ⟨Q₀, a1, a2, a3, a4, a5⟩ := i2 hz k k1 k2
        refine ⟨Q₀, a1, a2, fun x hx hx' => ?_, by rw [e0]; linarith [l0 s(z, z')], fun w hw => by rw [e0, a5 w hw, hw.touch H hj hl hp, zero_add]⟩
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [absurd hp hx', a3 x hx hx']
      · obtain ⟨m, m1, m2, rfl, rfl⟩ := cross z' z hl.symm (Or.inr ⟨rfl, rfl⟩) hz hp
        obtain ⟨Q₀, a1, a2, a3, a4, -, a6, -⟩ := i1 hz
        obtain ⟨S, s1, s2, s3⟩ := fanGroups_sweep H hj false ⟨k1, k2⟩ ⟨m1, m2⟩
        obtain ⟨M, b1, b2, b3, -⟩ := fanGroups_glue s1 a1
        have hm := hr m m1 m2
        refine ⟨M, b1, fun x hx => ?_, fun x hx hx' => ?_, ?_, fun w hw => ?_⟩
        · rcases (b3 x).1 hx with hx | hx
          · obtain ⟨a, -, a8, rfl⟩ := (s2 x).1 hx
            rw [fanGroups_top H hj (a8.trans hj)]; simp
          · exact a2 x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [absurd hp hx', (b3 x).2 (Or.inr (a3 x hx hx'))]
        · rw [e0, b2, show s(c true m, c false m) = s(c false m, c true m) from Sym2.eq_swap]
          unfold rungsRung at hm
          linarith [(s3 lo l0).2]
        · have h3 := s3 w hw.1
          rw [hw.sum hj] at h3
          rw [e0, b2, a6 w hw, hw.touch H hj hl hp]
          linarith [h3.1, h3.2]

variable [DecidableEq V]

/-- Two neighbours in a walk are a use of their link. -/
theorem fanGroups_infix {x y : V} {Q : List V} (h : [x, y] <:+: Q) : modesUse s(x, y) Q ≠ 0 := by
  obtain ⟨A, R, rfl⟩ := h
  have := fanGroups_step_use A R x y
  simpa using this

/-- **A tour that leaves out two long links of a group is not almost shortest**: the part between them is cut out and hung on the first of the two links. -/
theorem fanGroups_improve (H : RungsLadder G B K c) (hn : n < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hr : ∀ m, q ≤ m → m ≤ n → κ ≤ rungsRung c lo m) (hs : ∀ a, 10000 * fanGroupsSum c q n lo a ≤ κ) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e)
    (hi : q ≤ i) (hij : i < j) (hj : j < n) {T : List V} (hT : ModesTour G B p e T) (h1 : longRungsUse c T (some true, i) = 0) (h2 : longRungsUse c T (some true, j) = 0) :
    ∃ T', ModesTour G B p e T' ∧ walkWeight lo T' + κ / 2 ≤ walkWeight lo T ∧ FanTiesSame c q T' T ∧ ∀ π, π <+: T → (∀ x ∈ π, ¬ fanGroupsTop c q n x) → π <+: T' := by
  have jK : j ≤ K := by omega
  have sub : ∀ a x y, q ≤ x → y ≤ n → fanGroupsSum c x y lo a ≤ fanGroupsSum c q n lo a := fun a x y hx hy => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hx hy) fun _ _ _ => l0 _
  have top : ∀ x, fanGroupsTop c (i + 1) j x → fanGroupsTop c q n x := fun x ⟨m, m1, m2, m3⟩ => ⟨m, by omega, by omega, m3⟩
  have s1 := hs false
  have s2 := hs true
  have κ0 : 0 ≤ κ := by linarith [fanGroups_sum_nonneg (c := c) (q := q) (n := n) l0 false]
  have heP : ¬ fanGroupsTop c (i + 1) j e := fun h => by
    obtain ⟨m, -, m2, m3⟩ := h; exact he ⟨true, m, by omega, m3⟩
  obtain ⟨Q₀, a1, a2, a3, -, a4, a5, a6⟩ := (fanGroups_skip H jK hlo l0 (i := i) (fun m m1 m2 => hr m (by omega) (by omega)) (by linarith [sub false (i + 1) j (by omega) hj.le]) heP T p (looks_way hT) fun x y _ _ m hm he' => by
    have h0 : modesUse s(x, y) T = 0 := by
      rw [he']; rcases hm with rfl | rfl
      exacts [h1, h2]
    exact ⟨fun h => fanGroups_infix h h0, fun h => fanGroups_infix h (by rw [Sym2.eq_swap]; exact h0)⟩).1 fun h => hpv (top _ h)
  have a4 := a4 ⟨c true j, (hT.mem _).2 (H.node true jK), j, by omega, le_rfl, rfl⟩
  have hb : c true i ∈ Q₀ := a3 _ ((hT.mem _).2 (H.node true (by omega))) (by rw [fanGroups_top H jK (by omega)]; omega)
  obtain ⟨A, b, R, rfl, -, rfl⟩ := fanGroups_split (fun x => x = c true i) Q₀ ⟨_, hb, rfl⟩
  obtain ⟨w1, w2⟩ := fanGate_cut a1
  obtain ⟨S, t1, t2, t3⟩ := fanGroups_sweep H jK true (q := i) (i := i) (j := i) ⟨le_rfl, hij.le⟩ ⟨le_rfl, hij.le⟩
  obtain ⟨M, b1, b2, b3, b4⟩ := fanGroups_glue w1 t1
  obtain ⟨T', d1, d2, d3, d4⟩ := fanGroups_glue b1 w2
  have eT : ∀ w : Sym2 V → ℝ, walkWeight w T' = walkWeight w (A ++ c true i :: R) + walkWeight w S := fun w => by rw [d2, b2, modes_append_weight w A R]; ring
  refine ⟨T', d1.tour fun v hv => ?_, ?_, fanGroups_same H (by omega) fun w hw => ?_, fun π h3 h4 => ?_⟩
  · rw [d3, b3]
    by_cases hv' : fanGroupsTop c (i + 1) j v
    · obtain ⟨m, m1, m2, m3⟩ := hv'
      exact Or.inl (Or.inr ((t2 v).2 ⟨m, by omega, m2, m3⟩))
    · have := a3 v ((hT.mem v).2 hv) hv'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
  · rw [eT]; linarith [(t3 lo l0).2, sub true i j hi hj.le]
  · have low : ∀ x, q ≤ x → FanGroupsLow K c x w := fun x hx => ⟨hw.1, fun y hy hy' => hw.2 y hy (by omega)⟩
    have h3 := t3 w hw.1
    rw [(low i hi).sum jK] at h3
    rw [eT, a5 w (low _ (by omega))]; linarith [h3.1, h3.2]
  · have h5 := a6 π h3 fun x hx h => h4 x hx (top x h)
    exact (((fanGroups_before h5 fun h => h4 _ h ⟨i, hi, by omega, rfl⟩).trans (List.prefix_append _ _)).trans b4).trans d4

/-- **The step at a group with long links that add up**: no look is needed.  Two almost shortest tours leave out at most one long link of the group each, and share the others. -/
theorem fanGroups_step_long (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hn : n < K) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (hr : ∀ m, q ≤ m → m ≤ n → κ ≤ rungsRung c lo m)
    (hs : ∀ a, 10000 * fanGroupsSum c q n lo a ≤ κ) {γ : ℝ} (hγ : 0 < γ) (hγκ : γ ≤ κ / 10) (hR : ∀ a b, 10 * γ ≤ ∑ m ∈ (Finset.Ico q n).filter fun m => m ≠ a ∧ m ≠ b, rungsSide c lo true m) :
    FanTiesStep G B c lo θ p e q n ((Finset.Ico q n).image fun m => (some true, m)) γ := by
  classical
  intro Y π hY p1 p2 Good hG
  have hπ : ∀ x ∈ π, ¬ fanGroupsTop c q n x := fun x hx ⟨m, m1, m2, m3⟩ => by
    obtain ⟨f, i, i1, i2⟩ := p2 x hx
    have := (H.inj _ _ _ _ (by omega) (by omega) (i2.symm.trans m3)).2; omega
  obtain ⟨X, ⟨x1, x2, x3⟩, x4⟩ := fanTies_near (P := fun T => ModesTour G B p e T ∧ π <+: T ∧ FanTiesSame c q T Y) (f := fun T => walkWeight lo T) (fun T hT => fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.1.chain) ⟨hY, p1, fun _ _ => rfl⟩ hγ
  have xY := x4 Y ⟨hY, p1, fun _ _ => rfl⟩
  suffices h : ∀ w, ChordsOk G B lo θ w → True → ∀ Z, ModesTour G B p e Z → ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧
      walkWeight lo X + walkWeight lo Z' + γ ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ (Finset.Ico q n).image (fun m => ((some true, m) : Option Bool × ℕ)), fanTiesTerm c lo w θ X Z x) / 2 by
    obtain ⟨W, w1, w2, w3⟩ := hG X π (fun _ => True) x1 x2 (fun x hx => by
      obtain ⟨f, i, i1, i2⟩ := p2 x hx
      by_cases hq : q ≤ n + 2
      · exact ⟨f, i, by omega, i2⟩
      · exfalso
        have := hR 0 0
        rw [Finset.Ico_eq_empty (by omega)] at this
        simp at this; linarith) x3 h
    exact ⟨W, w1, w2, fun w => w3 w trivial⟩
  intro w hw _ Z hZ
  have link : ∀ m ∈ Finset.Ico q n, (some true, m) ∈ oppositeLinks K := fun m hm => opposite_links.2 ⟨by have := Finset.mem_Ico.1 hm; omega, Or.inr (by have := Finset.mem_Ico.1 hm; omega)⟩
  have t0 : ∀ m ∈ Finset.Ico q n, 0 ≤ fanTiesTerm c lo w θ X Z (some true, m) := fun m hm => fanTies_term H (by linarith) hw X Z (link m hm)
  have hsum : ∑ x ∈ (Finset.Ico q n).image (fun m => ((some true, m) : Option Bool × ℕ)), fanTiesTerm c lo w θ X Z x = ∑ m ∈ Finset.Ico q n, fanTiesTerm c lo w θ X Z (some true, m) := Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 h).2
  rw [hsum]
  have s0 := Finset.sum_nonneg t0
  -- at most one long link is left out, or the tour can be made shorter
  have two : ∀ T : List V, (∃ i j, q ≤ i ∧ i < j ∧ j < n ∧ longRungsUse c T (some true, i) = 0 ∧ longRungsUse c T (some true, j) = 0) ∨ ∃ a, ∀ m ∈ Finset.Ico q n, m ≠ a → longRungsUse c T (some true, m) ≠ 0 := fun T => by
    by_cases h : ∃ a ∈ Finset.Ico q n, longRungsUse c T (some true, a) = 0
    · obtain ⟨a, ha, h3⟩ := h
      by_cases h' : ∃ b ∈ Finset.Ico q n, b ≠ a ∧ longRungsUse c T (some true, b) = 0
      · obtain ⟨b, hb, h4, h5⟩ := h'
        rw [Finset.mem_Ico] at ha hb
        rcases Nat.lt_or_gt_of_ne h4 with h6 | h6
        exacts [Or.inl ⟨b, a, hb.1, h6, ha.2, h5, h3⟩, Or.inl ⟨a, b, ha.1, h6, hb.2, h3, h5⟩]
      · exact Or.inr ⟨a, fun m hm h4 h5 => h' ⟨m, hm, h4, h5⟩⟩
    · exact Or.inr ⟨0, fun m hm _ h5 => h ⟨m, hm, h5⟩⟩
  rcases two X with ⟨i, j, i1, i2, i3, i4, i5⟩ | ⟨a, ha⟩
  · obtain ⟨T', t1, t2, t3, t4⟩ := fanGroups_improve H hn hlo l0 hr hs hpv he i1 i2 i3 x1 i4 i5
    have := x4 T' ⟨t1, t4 π x2 hπ, fun x hx => (t3 x hx).trans (x3 x hx)⟩
    exfalso; linarith
  rcases two Z with ⟨i, j, i1, i2, i3, i4, i5⟩ | ⟨b, hb⟩
  · obtain ⟨Z', t1, t2, t3, -⟩ := fanGroups_improve H hn hlo l0 hr hs hpv he i1 i2 i3 hZ i4 i5
    exact ⟨Z', t1, t3, by linarith⟩
  refine ⟨Z, hZ, fun _ _ => rfl, ?_⟩
  have key : 2 / 5 * ∑ m ∈ (Finset.Ico q n).filter (fun m => m ≠ a ∧ m ≠ b), rungsSide c lo true m ≤ ∑ m ∈ Finset.Ico q n, fanTiesTerm c lo w θ X Z (some true, m) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun m hm => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => t0 m hm)
    obtain ⟨m1, m2, m3⟩ := Finset.mem_filter.1 hm
    have := fanTies_pay H h1 hlo hw (F := {(some true, m)}) (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact link m m1) (W := X) (Z := Z) (Finset.mem_singleton_self _) (κ := rungsSide c lo true m) le_rfl (Or.inl ⟨ha m m1 m2, hb m m1 m3⟩)
    rwa [Finset.sum_singleton] at this
  linarith [hR a b]

omit [DecidableEq V] in
/-- **Which step to take.**  Positive numbers `l q, …, l (n - 1)` and `κ > 0`: they are light together; or one of them is not small and dominates all behind it; or the last ones have a sum that is light, not small, and stays so when any two of them are left out. -/
theorem fanGroups_scale {l : ℕ → ℝ} (hq : q ≤ n) (hl : ∀ m, q ≤ m → m < n → 0 < l m) (hκ : 0 < κ) :
    10000 * ∑ m ∈ Finset.Ico q n, l m ≤ κ ∨ (∃ y, q ≤ y ∧ y < n ∧ 10000 * ∑ m ∈ Finset.Ico (y + 1) n, l m ≤ l y ∧ 10000 * ∑ m ∈ Finset.Ico (y + 1) n, l m ≤ κ ∧ κ / 10 ^ 15 ≤ l y) ∨
      ∃ y, q ≤ y ∧ y ≤ n ∧ 10000 * ∑ m ∈ Finset.Ico y n, l m ≤ κ ∧ ∀ a b, κ / 10 ^ 18 ≤ ∑ m ∈ (Finset.Ico y n).filter fun m => m ≠ a ∧ m ≠ b, l m := by
  classical
  set S : ℕ → ℝ := fun x => ∑ m ∈ Finset.Ico x n, l m with hS
  by_cases h0 : 10000 * S q ≤ κ
  · exact Or.inl h0
  right
  have step : ∀ x, x < n → S x = l x + S (x + 1) := fun x hx => Finset.sum_eq_sum_Ico_succ_bot hx l
  have mono : ∀ {x y}, q ≤ x → x ≤ y → S y ≤ S x := fun h1 h2 => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h2 le_rfl) fun m hm _ => (hl m (h1.trans (Finset.mem_Ico.1 hm).1) (Finset.mem_Ico.1 hm).2).le
  -- the last column with a sum that is not light
  obtain ⟨x, x1, x2, x3, x4⟩ : ∃ x, q ≤ x ∧ x < n ∧ ¬ 10000 * S x ≤ κ ∧ 10000 * S (x + 1) ≤ κ := by
    by_contra h
    push Not at h
    have all : ∀ d, q + d ≤ n → ¬ 10000 * S (q + d) ≤ κ := fun d => by
      induction d with
      | zero => exact fun _ => h0
      | succ d ih => exact fun hd => not_le.2 (h (q + d) (by omega) (by omega) (not_le.1 (ih (by omega))))
    have := all (n - q) (by omega)
    rw [Nat.add_sub_cancel' hq] at this
    exact this (by simp [hS, hκ.le])
  have x5 := step x x2
  rw [not_le] at x3
  by_cases c1 : 10000 * S (x + 1) ≤ l x
  · exact Or.inl ⟨x, x1, x2, c1, x4, by linarith⟩
  rw [not_le] at c1
  set T := S (x + 1) with hT
  have T1 : κ / (2 * 10 ^ 8) ≤ T := by linarith
  by_cases c2 : ∃ y, x + 1 ≤ y ∧ y < n ∧ T / 320000 ≤ l y ∧ 10000 * S (y + 1) ≤ l y
  · obtain ⟨y, y1, y2, y3, y4⟩ := c2
    exact Or.inl ⟨y, by omega, y2, y4, by linarith [mono (x := x + 1) (y := y + 1) (by omega) (by omega)], by linarith⟩
  push Not at c2
  refine Or.inr ⟨x + 1, by omega, x2, x4, fun a b => ?_⟩
  -- what is left without `a` and `b`
  have pos : ∀ m ∈ Finset.Ico (x + 1) n, 0 < l m := fun m hm => hl m (by have := Finset.mem_Ico.1 hm; omega) (Finset.mem_Ico.1 hm).2
  set R : ℕ → ℕ → ℝ := fun a b => ∑ m ∈ (Finset.Ico (x + 1) n).filter fun m => m ≠ a ∧ m ≠ b, l m with hRdef
  have sub : ∀ a b (s : Finset ℕ), s ⊆ Finset.Ico (x + 1) n → a ∉ s → b ∉ s → ∑ m ∈ s, l m ≤ R a b := fun a b s h1 h2 h3 =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_filter.2 ⟨h1 hm, fun h => h2 (h ▸ hm), fun h => h3 (h ▸ hm)⟩) fun m hm _ => (pos m (Finset.mem_filter.1 hm).1).le
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) T1
  have key : ∀ a b, a ≤ b → κ / 10 ^ 18 ≤ R a b := fun a b hab => by
    suffices h : T / (32 * 10 ^ 8) ≤ R a b by linarith
    -- the numbers behind `b`
    have tail : ∀ y, x + 1 ≤ y → b ≤ y → S (y + 1) ≤ R a b := fun y h1 h2 => sub a b _ (Finset.Ico_subset_Ico (by omega) le_rfl) (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)
    by_cases hb : x + 1 ≤ b ∧ b < n
    · by_cases b1 : T / 320000 ≤ l b
      · linarith [c2 b hb.1 hb.2 b1, tail b hb.1 le_rfl]
      · rw [not_le] at b1
        -- without `b` alone little is lost
        have but : ∀ y, x + 1 ≤ y → a < y → S y - l b ≤ R a b := fun y h1 h2 => by
          by_cases hy : y ≤ b
          · have h3 : ∑ m ∈ (Finset.Ico y n).erase b, l m = S y - l b := by
              change _ = (∑ m ∈ Finset.Ico y n, l m) - l b
              rw [← Finset.add_sum_erase _ l (Finset.mem_Ico.2 ⟨hy, hb.2⟩ : b ∈ Finset.Ico y n)]; ring
            rw [← h3]
            exact sub a b _ ((Finset.erase_subset _ _).trans (Finset.Ico_subset_Ico h1 le_rfl)) (fun h => by have := Finset.mem_Ico.1 (Finset.mem_of_mem_erase h); omega) (Finset.notMem_erase _ _)
          · have h3 : S y ≤ R a b := sub a b _ (Finset.Ico_subset_Ico h1 le_rfl) (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)
            linarith [pos b (Finset.mem_Ico.2 hb)]
        by_cases ha : x + 1 ≤ a
        · by_cases a1 : T / 8 ≤ l a
          · linarith [c2 a ha (by omega) (by linarith), but (a + 1) (by omega) (by omega)]
          · rw [not_le] at a1
            by_cases hab' : a = b
            · subst hab'
              have h3 : ∑ m ∈ (Finset.Ico (x + 1) n).erase a, l m = T - l a := by
                rw [hT, hS]; dsimp only
                rw [← Finset.add_sum_erase _ l (Finset.mem_Ico.2 hb)]; ring
              have := sub a a _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
              linarith
            · have h3 : ∑ m ∈ ((Finset.Ico (x + 1) n).erase a).erase b, l m = T - l a - l b := by
                rw [hT, hS]; dsimp only
                rw [← Finset.add_sum_erase _ l (Finset.mem_Ico.2 ⟨ha, by omega⟩ : a ∈ Finset.Ico (x + 1) n), ← Finset.add_sum_erase _ l (Finset.mem_erase.2 ⟨fun h => hab' h.symm, Finset.mem_Ico.2 hb⟩)]; ring
              have := sub a b _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
              linarith
        · linarith [but (x + 1) le_rfl (by omega)]
    · by_cases ha : x + 1 ≤ a ∧ a < n
      · by_cases a1 : T / 8 ≤ l a
        · have h3 : S (a + 1) ≤ R a b := sub a b _ (Finset.Ico_subset_Ico (by omega) le_rfl) (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)
          linarith [c2 a ha.1 ha.2 (by linarith)]
        · rw [not_le] at a1
          have h3 : ∑ m ∈ (Finset.Ico (x + 1) n).erase a, l m = T - l a := by
            rw [hT, hS]; dsimp only
            rw [← Finset.add_sum_erase _ l (Finset.mem_Ico.2 ha)]; ring
          have := sub a b _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _) (fun h => hb (Finset.mem_Ico.1 (Finset.mem_of_mem_erase h)))
          linarith
      · have := sub a b _ (Finset.Subset.refl _) (fun h => ha (Finset.mem_Ico.1 h)) (fun h => hb (Finset.mem_Ico.1 h))
        change T ≤ _ at this
        linarith
  rcases le_total a b with h | h
  · exact key a b h
  · refine (key b a h).trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)
    ext m; simp only [Finset.mem_filter]; tauto

/-- A step with a smaller gain. -/
theorem fanGroups_step_mono {F : Finset (Option Bool × ℕ)} {γ γ' : ℝ} (h : FanTiesStep G B c lo θ p e q n F γ) (hγ : γ' ≤ γ) : FanTiesStep G B c lo θ p e q n F γ' := fun Y π a1 a2 a3 Good hG =>
  h Y π a1 a2 a3 Good fun X ρ I b1 b2 b3 b4 b5 => hG X ρ I b1 b2 b3 b4 fun w hw hI Z hZ => by
    obtain ⟨Z', z1, z2, z3⟩ := b5 w hw hI Z hZ
    exact ⟨Z', z1, z2, by linarith⟩

/-- **A step at every group**, whatever its long links are, with changes from some column `y ≥ q` on. -/
theorem fanGroups_step_any (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (hκ : FanGroupsNear c lo q n κ) (hs : 10 ^ 19 * ∑ m ∈ Finset.Ico q n, rungsSide c lo false m ≤ κ) :
    ∃ y F, q ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ p e y n F (κ / 10 ^ 19) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := by
  have κ0 := hκ.pos
  have hq := hκ.le
  have sub : ∀ y, q ≤ y → 10 ^ 19 * ∑ m ∈ Finset.Ico y n, rungsSide c lo false m ≤ κ := fun y hy =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hy le_rfl) fun _ _ _ => l0 _) (by norm_num)).trans hs
  have sn : ∀ y, 0 ≤ ∑ m ∈ Finset.Ico y n, rungsSide c lo false m := fun y => Finset.sum_nonneg fun _ _ => l0 _
  have top : ∀ y, q ≤ y → ¬ fanGroupsTop c y n p := fun y hy ⟨m, m1, m2, m3⟩ => hpv ⟨m, hy.trans m1, m2, m3⟩
  rcases fanGroups_scale (l := rungsSide c lo true) hq (fun m _ m2 => hlo _ _ (H.side true (m2.trans hn))) κ0 with h | ⟨y, y1, y2, y3, y4, y5⟩ | ⟨y, y1, y2, y3, y4⟩
  · have at' : FanGroupsAt c lo q n κ := { hκ with light := Bool.rec (by linarith [sub q le_rfl, sn q]) h }
    exact ⟨q, _, le_rfl, hq, fanGroups_step_mono (fanGroups_step H h1 hlo l0 hn hp hpv he heB at') (by linarith), fun x hx => ⟨(hκ.links hx).1, (hκ.links hx).2.1, (hκ.links hx).2.2.1⟩⟩
  · have m1 : κ / 10 ^ 15 ≤ min (rungsSide c lo true y) κ := le_min y5 (by linarith)
    have at' : FanGroupsAt c lo (y + 1) n (min (rungsSide c lo true y) κ) :=
      { pos := lt_of_lt_of_le (by positivity) m1
        le := y2
        rung := fun j j1 j2 => (min_le_right _ _).trans (hκ.rung j (by omega) j2)
        side := fun a => (min_le_right _ _).trans (hκ.side a)
        long := fun m hm => by rw [show m = y by omega]; exact min_le_left _ _
        light := Bool.rec (by linarith [sub (y + 1) (by omega), sn (y + 1)]) (le_min y3 y4) }
    exact ⟨y + 1, _, by omega, y2, fanGroups_step_mono (fanGroups_step H h1 hlo l0 hn hp (top _ (by omega)) he heB at') (by linarith), fun x hx => ⟨(at'.links hx).1, (at'.links hx).2.1, (at'.links hx).2.2.1⟩⟩
  · refine ⟨y, _, y1, y2, fanGroups_step_long H h1 hlo l0 hn (top y y1) he (fun m m1 m2 => hκ.rung m (y1.trans m1) m2) (fun a => ?_) (by positivity) (by linarith) fun a b => (le_of_eq (by ring)).trans (y4 a b), fun x hx => ?_⟩
    · cases a
      exacts [by have := sub y y1; have := sn y; unfold fanGroupsSum; linarith, y3]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      have := Finset.mem_Ico.1 hm
      exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, by dsimp only; omega, by dsimp only; omega⟩

end Long

/-! ## Any number of groups -/

section Gain

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ κ : ℝ} {q n : ℕ}

/-- Lower ends that are positive on the links may be taken `≥ 0` everywhere. -/
theorem fanGroups_plus (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ lo' : Sym2 V → ℝ, (∀ E, 0 ≤ lo' E) ∧ ∀ a b, BranchLink G B a b → lo' s(a, b) = lo s(a, b) :=
  ⟨fun E => max (lo E) 0, fun _ => le_max_right _ _, fun a b h => max_eq_left (hlo a b h).le⟩

/-- Only the links of the ladder count. -/
theorem FanGroupsNear.congr (H : RungsLadder G B K c) (hn : n < K) {lo' : Sym2 V → ℝ} (h' : ∀ a b, BranchLink G B a b → lo' s(a, b) = lo s(a, b)) (h : FanGroupsNear c lo q n κ) : FanGroupsNear c lo' q n κ :=
  { pos := h.pos
    le := h.le
    rung := fun j j1 j2 => (h.rung j j1 j2).trans_eq (h' _ _ (H.rung false (j2.trans hn.le))).symm
    side := fun a => (h.side a).trans_eq (h' _ _ (H.side a hn)).symm
    long := fun m hm => (h.long m hm).trans_eq (h' _ _ (H.side true (by have := h.le; omega))).symm }

/-- The side links of a part of the ladder. -/
theorem fanGroups_sum_congr (H : RungsLadder G B K c) (hn : n ≤ K) {lo' : Sym2 V → ℝ} (h' : ∀ a b, BranchLink G B a b → lo' s(a, b) = lo s(a, b)) (a : Bool) (q : ℕ) : ∑ m ∈ Finset.Ico q n, rungsSide c lo' a m = ∑ m ∈ Finset.Ico q n, rungsSide c lo a m :=
  Finset.sum_congr rfl fun m hm => h' _ _ (H.side a (by have := Finset.mem_Ico.1 hm; omega))

/-- Two elements of a finite set whose ranks have the same parity have another one between them. -/
theorem fanGroups_between {S : Finset ℕ} {n n' : ℕ} (hn : n ∈ S) (h : n < n') (hr : (S.filter (· < n)).card % 2 = (S.filter (· < n')).card % 2) : ∃ x ∈ S, n < x ∧ x < n' := by
  by_contra h'
  push Not at h'
  have : S.filter (· < n') = insert n (S.filter (· < n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_trichotomy x n with h3 | h3 | h3
      exacts [Or.inr ⟨h1, h3⟩, Or.inl h3, absurd h2 (not_lt.2 (h' x h1 h3))]
    · rintro (rfl | ⟨h1, h2⟩)
      exacts [⟨hn, h⟩, ⟨h1, h2.trans h⟩]
  rw [this, Finset.card_insert_of_notMem (by simp)] at hr
  omega

variable [DecidableEq V]

/-- **The gain at any number of groups**, for any ladder.  Each `n ∈ S` is a gap between the two ends with a group `q n, …, n` before it; the groups lie in different parts of the ladder.  The short links below each group are light, the long links between its nodes are arbitrary.  A robot that starts on the long side starts before all groups. -/
theorem fanGroups_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (S : Finset ℕ) (q : ℕ → ℕ) (κ : ℕ → ℝ)
    (hS : ∀ n ∈ S, i ≤ n ∧ n < k ∧ (a = true → i < q n) ∧ FanGroupsNear c lo (q n) n (κ n) ∧ 10 ^ 19 * ∑ m ∈ Finset.Ico (q n) n, rungsSide c lo false m ≤ κ n) (hsep : ∀ n ∈ S, ∀ n' ∈ S, n < n' → n < q n') :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ S, κ n) / (2 * 10 ^ 19) ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨lo', l0, l1⟩ := fanGroups_plus hlo
  have hlo' : ∀ a b, BranchLink G B a b → 0 < lo' s(a, b) := fun a b h => by rw [l1 a b h]; exact hlo a b h
  have steps : ∀ n, ∃ y F, n ∈ S → q n ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo' θ (c a i) (c b k) y n F (κ n / 10 ^ 19) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := fun n => by
    by_cases hn : n ∈ S
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hS n hn
      have nK : n < K := a2.trans_le hk
      obtain ⟨y, F, h⟩ := fanGroups_step_any H h1 hlo' l0 nK ⟨a, i, a1, rfl⟩ (fun h => by
        rw [fanGroups_top H nK.le hi] at h
        have := a3 h.1; omega) (by rw [fanTies_left H nK.le hk]; omega) (H.node b hk) (a4.congr H nK l1) (by rw [fanGroups_sum_congr H nK.le l1]; exact a5)
      exact ⟨y, F, fun _ => h⟩
    · exact ⟨0, ∅, fun h => absurd h hn⟩
  choose y F hF using steps
  have half : ∀ r, ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo' θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z →
      walkWeight w (W w) + (∑ n ∈ S.filter fun n => (S.filter (· < n)).card % 2 = r, κ n) / 10 ^ 19 ≤ θ * walkWeight w Z := fun r => by
    obtain ⟨W, w1, w2, w3⟩ := fanTies_total H h1 h2 hlo' (H.node a hi) (H.node b hk) (q := y) (F := F) (γ := fun n => κ n / 10 ^ 19) (S.filter fun n => (S.filter (· < n)).card % 2 = r) (fun n hn => by
      have hn' := (Finset.mem_filter.1 hn).1
      obtain ⟨-, b2, b3, b4⟩ := hF n hn'
      exact ⟨b3, by omega, b4, by have := (hS n hn').2.2.2.1.pos; positivity⟩) fun n hn n' hn' h => by
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hn
      obtain ⟨c3, c4⟩ := Finset.mem_filter.1 hn'
      obtain ⟨x, x1, x2, x3⟩ := fanGroups_between c1 h (c2.trans c4.symm)
      have := hsep x x1 n' c3 x3
      have := (hF n' c3).1
      omega
    exact ⟨W, w1, w2, fun w hw Z hZ => by have := w3 w hw Z hZ; rwa [← Finset.sum_div] at this⟩
  have hsum : ∑ n ∈ S.filter (fun n => (S.filter (· < n)).card % 2 = 0), κ n + ∑ n ∈ S.filter (fun n => (S.filter (· < n)).card % 2 = 1), κ n = ∑ n ∈ S, κ n := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => (S.filter (· < n)).card % 2 = 0) κ]
    congr 2; ext n; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
  have ok : ∀ w, ChordsOk G B lo θ w → ChordsOk G B lo' θ w := fun w hw a b h => by rw [l1 a b h]; exact hw a b h
  rcases le_total (∑ n ∈ S.filter (fun n => (S.filter (· < n)).card % 2 = 0), κ n) (∑ n ∈ S.filter (fun n => (S.filter (· < n)).card % 2 = 1), κ n) with h | h
  · obtain ⟨W, w1, w2, w3⟩ := half 1
    exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w (ok w hw) Z hZ]⟩
  · obtain ⟨W, w1, w2, w3⟩ := half 0
    exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w (ok w hw) Z hZ]⟩

/-! ## One group with a light short side: any long links -/

/-- What the links pay together. -/
theorem fanGroups_account (H : RungsLadder G B K c) (w : Sym2 V → ℝ) {p e : V} {X Z : List V} (hX : ModesTour G B p e X) (hZ : ModesTour G B p e Z) :
    ∑ x ∈ oppositeLinks K, fanTiesTerm c lo w θ X Z x = θ * (walkWeight w Z - walkWeight lo Z) + (θ * walkWeight lo X - walkWeight w X) := by
  rw [fanUnevenGates_weight H w hZ, fanUnevenGates_weight H lo hZ, fanUnevenGates_weight H lo hX, fanUnevenGates_weight H w hX, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by unfold fanTiesTerm; ring

open Classical in
/-- The price for one group: `0` for a tour with a rung of the set `C`, `1` for any other tour with the long link before the group, `2` for the rest. -/
noncomputable def fanGroupsOnce (c : Bool → ℕ → V) (q n : ℕ) (C : Set ℕ) (T : List V) : ℝ :=
  if ∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c T (none, j) ≠ 0 then 0 else if ∃ m, m + 1 = q ∧ longRungsUse c T (some true, m) ≠ 0 then 1 else 2

/-- **The gain at one group whose long links are arbitrary.**  The robot starts on the short side; the short links between its start, the group and the gap are light.  It looks at all rungs of the group from below, comes back and follows one tour.  The gain depends neither on the number of nodes of the group nor on its long links. -/
theorem fanGroups_one [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {b : Bool} {i k : ℕ} (hi : i ≤ n) (hn : n < k) (hk : k ≤ K) (h : FanGroupsNear c lo q n κ)
    (hl : 1000 * ∑ m ∈ Finset.Ico (min i q) n, rungsSide c lo false m ≤ κ) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i) (c b k) Z → walkWeight w (W w) + κ / 50 ≤ θ * walkWeight w Z := by
  classical
  have nK : n < K := hn.trans_le hk
  have κ0 := h.pos
  have hq := h.le
  have hp : fanTiesLeft c n (c false i) := ⟨_, _, hi, rfl⟩
  have hpv : ¬ fanGroupsTop c q n (c false i) := by rw [fanGroups_top H nK.le (hi.trans nK.le)]; simp
  have he : ¬ fanTiesLeft c n (c b k) := by rw [fanTies_left H nK.le hk]; omega
  obtain ⟨lo', l0, l1⟩ := fanGroups_plus hlo
  obtain ⟨D, s1, s2, s3⟩ := fanGroups_sweep H nK.le false (q := min i q) (i := i) (j := i) ⟨min_le_left _ _, hi⟩ ⟨min_le_left _ _, hi⟩
  have loD : walkWeight lo D ≤ 3 / 1000 * κ := by
    have e1 : ∀ l : List V, l.IsChain (BranchLink G B) → walkWeight lo' l = walkWeight lo l := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons x l ih => cases l with
        | nil => intro _; rfl
        | cons y l =>
          intro hc
          obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 hc
          change lo' s(x, y) + walkWeight lo' (y :: l) = lo s(x, y) + walkWeight lo (y :: l)
          rw [ih c2, l1 x y c1]
    have := (s3 lo' l0).2
    rw [e1 D s1.chain] at this
    unfold fanGroupsSum at this
    rw [fanGroups_sum_congr H nK.le l1] at this
    linarith
  set Good : (Sym2 V → ℝ) → List V → Prop := fun w T => ModesTour G B (c false i) (c b k) T ∧ (ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i) (c b k) Z → walkWeight w T + κ / 50 ≤ θ * walkWeight w Z)
  obtain ⟨W, w1, -, w3⟩ := fanTies_look (I := fun _ => True) (Good := Good) (fun w => {j : ℕ | (q ≤ j ∧ j ≤ n) ∧ rungsRung c w j ≤ 5 / 4 * rungsRung c lo j}) (List.nil_prefix (l := D)) (fun w w' h' => by
    ext j
    refine and_congr_right fun hj => ?_
    rw [show rungsRung c w j = rungsRung c w' j from h' _ ⟨c false j, (s2 _).2 ⟨j, (min_le_right _ _).trans hj.1, hj.2, rfl⟩, Sym2.mem_mk_left _ _⟩]) fun C => by
    set φ := fanGroupsOnce c q n C with hφ
    have φ0 : ∀ T, 0 ≤ φ T ∧ φ T ≤ 2 := fun T => by simp only [hφ, fanGroupsOnce]; split_ifs <;> norm_num
    obtain ⟨Y, hY⟩ := fanGate_tour H false b (hi.trans nK.le) hk
    obtain ⟨X, x1, x2⟩ := fanTies_near (P := fun T => ModesTour G B (c false i) (c b k) T) (f := fun T => walkWeight lo T + κ / 20 * φ T) (fun T hT => add_nonneg (fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.chain) (mul_nonneg (by linarith) (φ0 T).1)) hY (show 0 < κ / 1000 by linarith)
    obtain ⟨X₃, y1, y2, y3, y4⟩ := fanGroups_glue s1 (looks_way x1)
    have t3 : ModesTour G B (c false i) (c b k) X₃ := y1.tour fun v hv => (y3 v).2 (Or.inr ((x1.mem v).2 hv))
    refine ⟨fun _ => X₃, modes_online_const X₃, fun _ => y4, fun w hI => ⟨t3, fun hw Z hZ => ?_⟩⟩
    have hC : ∀ j, q ≤ j → j ≤ n → (j ∈ C ↔ rungsRung c w j ≤ 5 / 4 * rungsRung c lo j) := fun j j1 j2 => by rw [← hI.2]; exact ⟨fun h => h.2, fun h => ⟨⟨j1, j2⟩, h⟩⟩
    have θ0 : 0 ≤ θ := by linarith
    have use : ∀ x, longRungsUse c X x ≠ 0 → longRungsUse c X₃ x ≠ 0 := fun x hx h0 => hx (by
      have a1 := y2 (fanTwoGatesMark (oppositeEdge c x))
      rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use, show modesUse (oppositeEdge c x) X₃ = 0 from h0, Nat.cast_zero] at a1
      have a2 := Nat.cast_nonneg (α := ℝ) (modesUse (oppositeEdge c x) D)
      have a3 : (modesUse (oppositeEdge c x) X : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm a3 (Nat.cast_nonneg _))
    have acc := fanGroups_account (lo := lo) (θ := θ) H w t3 hZ
    rw [y2 lo] at acc
    have loD0 : θ * walkWeight lo D ≤ 2 * (3 / 1000 * κ) := (mul_le_mul_of_nonneg_left loD θ0).trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    have hmin := x2 Z hZ
    have sum0 : 0 ≤ ∑ x ∈ oppositeLinks K, fanTiesTerm c lo w θ X₃ Z x := Finset.sum_nonneg fun x hx => fanTies_term H θ0 hw X₃ Z hx
    have F : ∀ x, (x.1 = none ∧ q ≤ x.2 ∧ x.2 ≤ n) ∨ (x.1 ≠ none ∧ x.2 = n) ∨ (x.1 = some true ∧ x.2 + 1 = q) → x ∈ oppositeLinks K ∧ κ ≤ lo (oppositeEdge c x) := fun x hx => by
      have : x ∈ fanGroupsLinks K q n := Finset.mem_filter.2 ⟨by
        obtain ⟨x, i⟩ := x
        refine opposite_links.2 ?_
        rcases hx with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> dsimp only at *
        exacts [⟨by omega, Or.inl a1⟩, ⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inr (by omega)⟩], hx⟩
      exact ⟨(h.links this).1, (h.links this).2.2.2⟩
    have mφ := mul_le_mul_of_nonneg_left (φ0 Z).2 (show 0 ≤ κ / 20 by linarith)
    have mφ' := mul_nonneg (show 0 ≤ κ / 20 by linarith) (φ0 X).1
    have pay : ∀ x, (x.1 = none ∧ q ≤ x.2 ∧ x.2 ≤ n) ∨ (x.1 ≠ none ∧ x.2 = n) ∨ (x.1 = some true ∧ x.2 + 1 = q) →
        ((longRungsUse c X x ≠ 0 ∧ longRungsUse c Z x ≠ 0) ∨ (longRungsUse c X x ≠ 0 ∧ w (oppositeEdge c x) ≤ 5 / 4 * lo (oppositeEdge c x)) ∨ (longRungsUse c Z x ≠ 0 ∧ 5 / 4 * lo (oppositeEdge c x) ≤ w (oppositeEdge c x))) → walkWeight w X₃ + κ / 50 ≤ θ * walkWeight w Z := fun x hx h' => by
      have a1 := fanTies_pay H h1 hlo hw (F := oppositeLinks K) (fun _ hy => hy) (W := X₃) (F x hx).1 (F x hx).2 (h'.imp (fun h => ⟨use x h.1, h.2⟩) fun h => h.imp (fun h => ⟨use x h.1, h.2⟩) id)
      have a2 := mul_le_mul_of_nonneg_left (show walkWeight lo X - walkWeight lo Z ≤ 101 / 1000 * κ by linarith) θ0
      have a3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 101 / 1000 * κ by linarith)
      linarith
    -- the offline walk is not of almost least weight
    have long : φ Z + 1 ≤ φ X → walkWeight w X₃ + κ / 50 ≤ θ * walkWeight w Z := fun h' => by
      have a1 := mul_le_mul_of_nonneg_left h' (show 0 ≤ κ / 20 by linarith)
      have a2 := mul_le_mul_of_nonneg_left (show 49 / 1000 * κ ≤ walkWeight lo Z - walkWeight lo X by linarith) θ0
      have a3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 49 / 1000 * κ by linarith)
      linarith
    by_cases sh : ∃ a, longRungsUse c X (some a, n) ≠ 0 ∧ longRungsUse c Z (some a, n) ≠ 0
    · obtain ⟨a, ha⟩ := sh
      exact pay (some a, n) (Or.inr (Or.inl ⟨by simp, rfl⟩)) (Or.inl ha)
    by_cases cX : ∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c X (none, j) ≠ 0
    · obtain ⟨j, hj, a1, a2⟩ := cX
      exact pay (none, j) (Or.inl ⟨rfl, hj⟩) (Or.inr (Or.inl ⟨a2, (hC j hj.1 hj.2).1 a1⟩))
    obtain ⟨a, xa⟩ := longRungs_gap H x1 nK
    have za : longRungsUse c Z (some a, n) = 0 := by_contra fun h' => sh ⟨a, xa, h'⟩
    rcases fanGroups_enter H hq nK hp hpv he (H.node b hk) hZ a za with ⟨j, hj, zj⟩ | ⟨m, hm, zl⟩
    · by_cases jC : j ∈ C
      · refine long ?_
        rw [show φ Z = 0 from ite_eq_left ⟨j, hj, jC, zj⟩, show φ X = _ from ite_eq_right cX]
        split_ifs <;> norm_num
      · exact pay (none, j) (Or.inl ⟨rfl, hj⟩) (Or.inr (Or.inr ⟨zj, (not_le.1 fun h' => jC ((hC j hj.1 hj.2).2 h')).le⟩))
    · by_cases xl : longRungsUse c X (some true, m) ≠ 0
      · exact pay (some true, m) (Or.inr (Or.inr ⟨rfl, hm⟩)) (Or.inl ⟨xl, zl⟩)
      · refine long ?_
        have a1 : φ X = 2 := (ite_eq_right cX).trans (ite_eq_right fun ⟨m', h3, h4⟩ => xl (by rwa [show m = m' by omega]))
        have a2 : φ Z ≤ 1 := by
          by_cases h' : ∃ j, (q ≤ j ∧ j ≤ n) ∧ j ∈ C ∧ longRungsUse c Z (none, j) ≠ 0
          · rw [show φ Z = 0 from ite_eq_left h']; norm_num
          · exact ((ite_eq_right h').trans (ite_eq_left ⟨m, hm, zl⟩)).le
        rw [a1]; linarith
  exact ⟨W, w1, fun w => (w3 w trivial).1, fun w hw Z hZ => (w3 w trivial).2 hw Z hZ⟩

end Gain

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- `η` is small enough. -/
theorem fanGroups_small {η M x : ℝ} (hη : η * M ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ M) : η * x ≤ 1 := by
  rcases le_total η 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h x0).trans zero_le_one
  · exact (mul_le_mul_of_nonneg_left x1 h).trans hη

/-- **One group with any long links: the ratio** is at most `min(ϑ, 2) - 1 / (10³³ C)`, where `C` compares the whole short side with `κ`.  Nothing is asked of the long links inside the group or of their number. -/
theorem fanGroups_ratio_one {I : Instance} {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {q n i k : ℕ} {b : Bool} {κ C : ℝ} (hi : i ≤ n) (hn : n < k) (hk : k ≤ K) (h : FanGroupsNear c I.known.lo q n κ)
    (hl : 1000 * ∑ m ∈ Finset.Ico (min i q) n, rungsSide c I.known.lo false m ≤ κ) (hC : 1 ≤ C) (hA : ∑ j ∈ Finset.range K, rungsSide c I.known.lo false j ≤ C * κ) (hs : I.known.s = c false i) (ht : I.known.t = c b k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 33 * C))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 33 * C) := by
  have C0 : 0 < C := by linarith
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; nlinarith
  · obtain ⟨W, w1, w2, w3⟩ := fanGroups_one H h1 h2 hlo (b := b) hi hn hk h hl
    rw [← hs, ← ht] at w2 w3
    refine fanThroughGates_finish H h1 h2 hlo (Finset.mem_univ _) (Finset.mem_univ _) (D := 50 * C) (by linarith) (by linarith) w1 w2 w3 ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith

/-- **A plan for many groups**: the short side is at most `D` times the shorter side links; its part between the ends is light, or at most `D` times what the groups give. -/
theorem fanGroups_plan [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K) (S : Finset ℕ) (q : ℕ → ℕ) (κ : ℕ → ℝ)
    (hS : ∀ n ∈ S, i ≤ n ∧ n < k ∧ FanGroupsNear c lo (q n) n (κ n) ∧ 10 ^ 19 * ∑ m ∈ Finset.Ico (q n) n, rungsSide c lo false m ≤ κ n) (hsep : ∀ n ∈ S, ∀ n' ∈ S, n < n' → n < q n') {D : ℝ} (hD : 1 ≤ D) (hs : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j)
    (hT : 200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∨ ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ D * ∑ n ∈ S, κ n) {η : ℝ} (hη : η * (10 ^ 53 * D ^ 2) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c false i) (c false k) (θ - η) W := by
  have D2 : D ≤ D ^ 2 := by nlinarith
  have hi := hik.trans hk
  by_cases hM : 200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j
  · obtain ⟨l, l1, -, l3, -⟩ := fanLadders_leg H false hik hk
    obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo l1 (by rw [l3]; exact hM)
    exact fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 24 * D) (by linarith) (by linarith) (modes_online_const Q) (fun _ => q1) q2 (fanGroups_small hη (by positivity) (by nlinarith))
  · have hT := hT.resolve_left hM
    push Not at hM
    obtain ⟨W, w1, w2, w3⟩ := fanGroups_gain H h1 h2 hlo (a := false) (b := false) hi hk S q κ (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1, fun h => absurd h (by simp), (hS n hn).2.2⟩) hsep
    refine fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 4 * 10 ^ 21 * D ^ 2) (by nlinarith) ?_ w1 w2 w3 (fanGroups_small hη (by positivity) (by nlinarith))
    have a1 := mul_le_mul_of_nonneg_left hM.le (show 0 ≤ D by linarith)
    have a2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 200 * D by linarith)
    linarith

/-- **`N + 1` blocks with `N` heavy gaps between them, a group before each gap.**  Block `b` has the columns `p b, …, r b`; its last group has the columns `g b, …, r b`, any number of them.  Heavy gap `b` has the short link `μ b` and a long link that is not shorter; `μ b` is at most `C` times each rung of the group before it and
at most `C` times the long link before this group.  The short links of a block are light against the gaps next to it.  Nothing is asked of the long links between the nodes of a group. -/
structure FanGroupsBlocks (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (N : ℕ) (p g r : ℕ → ℕ) (μ : ℕ → ℝ) (C : ℝ) : Prop where
  first : p 0 = 0
  le : ∀ b ≤ N, p b ≤ r b
  step : ∀ b < N, p (b + 1) = r b + 1
  last : r N = K
  group : ∀ b < N, p b ≤ g b ∧ g b ≤ r b
  gap : ∀ b < N, rungsSide c lo false (r b) = μ b
  gap_long : ∀ b < N, μ b ≤ rungsSide c lo true (r b)
  short : ∀ b < N, 10 ^ 19 * C * ∑ j ∈ Finset.Ico (p b) (r b), rungsSide c lo false j ≤ μ b ∧ 400 * ∑ j ∈ Finset.Ico (p (b + 1)) (r (b + 1)), rungsSide c lo false j ≤ μ b
  rung : ∀ b < N, ∀ j, g b ≤ j → j ≤ r b → μ b ≤ C * rungsRung c lo j
  long : ∀ b < N, ∀ m, m + 1 = g b → μ b ≤ C * rungsSide c lo true m

/-- **A plan for blocks with groups**, from left to right. -/
theorem fanGroups_blocks [Fintype V] [DecidableEq V] {N : ℕ} {p g r : ℕ → ℕ} {μ : ℕ → ℝ} {C : ℝ} (H : RungsLadder G B K c) (F : FanGroupsBlocks K c lo N p g r μ C) (hN : 0 < N) (hC : 1 ≤ C) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K) {η : ℝ} (hη : η * (10 ^ 54 * C ^ 2) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c false i) (c false k) (θ - η) W := by
  classical
  have C0 : 0 < C := by linarith
  have pos : ∀ a j, j < K → 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have ord : ∀ {b b'}, b' ≤ N → b < b' → r b < p b' := fun h h' => fanTies_order F.le F.step _ h h'
  have rK : ∀ b < N, r b < K := fun b hb => (ord le_rfl hb).trans_le ((F.le N le_rfl).trans F.last.le)
  have rb : ∀ b ≤ N, r b ≤ K := fun b hb => by
    rcases hb.lt_or_eq with h | rfl
    exacts [(rK b h).le, F.last.le]
  have rlt : ∀ {b b'}, b' ≤ N → b < b' → r b < r b' := fun h h' => (ord h h').trans_le (F.le _ h)
  have rinj : ∀ b < N, ∀ b' < N, r b = r b' → b = b' := fun b hb b' hb' h => by
    rcases Nat.lt_trichotomy b b' with h' | h' | h'
    exacts [absurd h (rlt hb'.le h').ne, h', absurd h (rlt hb.le h').ne']
  have μ0 : ∀ b < N, 0 < μ b := fun b hb => by rw [← F.gap b hb]; exact pos _ _ (rK b hb)
  set L : ℕ → ℕ → ℝ := fun x y => ∑ j ∈ Finset.Ico x y, rungsSide c lo false j with hL
  have L0 : ∀ x y, y ≤ K → 0 ≤ L x y := fun x y hy => Finset.sum_nonneg fun j hj => (pos _ _ ((Finset.mem_Ico.1 hj).2.trans_le hy)).le
  have add : ∀ {x y z}, x ≤ y → y ≤ z → L x z = L x y + L y z := fun h h' => (Finset.sum_Ico_consecutive _ h h').symm
  have one : ∀ b < N, L (r b) (p (b + 1)) = μ b := fun b hb => by rw [F.step b hb, ← F.gap b hb]; simp [hL]
  have left : ∀ b < N, 400 * L (p b) (r b) ≤ μ b := fun b hb => by
    have a1 := (F.short b hb).1
    have a2 := mul_le_mul_of_nonneg_right hC (L0 (p b) (r b) (rb b hb.le))
    have a3 := L0 (p b) (r b) (rb b hb.le)
    linarith
  have many : ∀ β γ, β ≤ γ → γ ≤ N → L (p β) (p γ) ≤ 401 / 400 * ∑ b ∈ Finset.Ico β γ, μ b := fun β γ h => by
    induction γ, h using Nat.le_induction with
    | base => intro _; simp [hL]
    | succ γ h ih =>
      intro hγ
      have a1 : p β ≤ p γ := by
        rcases h.lt_or_eq with h' | rfl
        exacts [(F.le β (by omega)).trans (ord (by omega) h').le, le_rfl]
      have a2 := F.step γ hγ
      have a3 := F.le γ (by omega)
      rw [add a1 (show p γ ≤ p (γ + 1) by omega), add a3 (show r γ ≤ p (γ + 1) by omega), one γ hγ, Finset.sum_Ico_succ_top h]
      linarith [ih (by omega), left γ hγ]
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have hMμ : ∑ b ∈ Finset.range N, μ b ≤ M := by
    have hmin : ∀ b ∈ Finset.range N, μ b = fanTwoGatesMin c lo (r b) := fun b hb => by
      unfold fanTwoGatesMin; rw [F.gap b (Finset.mem_range.1 hb)]; exact (min_eq_left (F.gap_long b (Finset.mem_range.1 hb))).symm
    rw [Finset.sum_congr rfl hmin, ← Finset.sum_image (f := fanTwoGatesMin c lo) (g := r) fun b hb b' hb' h => rinj b (Finset.mem_range.1 hb) b' (Finset.mem_range.1 hb') h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => le_min (pos _ _ (Finset.mem_range.1 hj)).le (pos _ _ (Finset.mem_range.1 hj)).le
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (rK b (Finset.mem_range.1 hb))
  have oneμ : ∀ b < N, μ b ≤ M := fun b hb => (Finset.single_le_sum (f := μ) (fun b' hb' => (μ0 b' (Finset.mem_range.1 hb')).le) (Finset.mem_range.2 hb)).trans hMμ
  have M0 : 0 ≤ M := (μ0 0 hN).le.trans (oneμ 0 hN)
  -- a block is light against a heavy gap next to it
  have light : ∀ b ≤ N, 400 * L (p b) (r b) ≤ M := fun b hb => by
    rcases hb.lt_or_eq with h | rfl
    · exact (left b h).trans (oneμ b h)
    · obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
      exact ((F.short n (by omega)).2).trans (oneμ n (by omega))
  have total : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 2 * C * M := by
    have a1 := many 0 N (Nat.zero_le _) le_rfl
    have a2 := light N le_rfl
    rw [F.last] at a2
    rw [F.first, ← Finset.range_eq_Ico N] at a1
    have a3 := add (x := 0) (Nat.zero_le (p N)) ((F.le N le_rfl).trans F.last.le)
    have a4 := mul_le_mul_of_nonneg_right hC M0
    rw [Finset.range_eq_Ico]
    change L 0 K ≤ _
    linarith
  obtain ⟨β, b1, b2, b3⟩ := fanTies_block (i := i) F.first F.step N le_rfl (by rw [F.last]; omega)
  obtain ⟨γ, c1, c2, c3⟩ := fanTies_block (i := k) F.first F.step N le_rfl (by rw [F.last]; omega)
  have hβγ : β ≤ γ := by
    by_contra h
    have := ord b1 (not_le.1 h); omega
  have hin : ∀ b ∈ Finset.Ico β γ, b < N := fun b hb => (Finset.mem_Ico.1 hb).2.trans_le c1
  -- the gap of a block, from its last column
  obtain ⟨ι, hι⟩ : ∃ ι : ℕ → ℕ, ∀ b < N, ι (r b) = b := ⟨fun n => if h : ∃ b < N, r b = n then h.choose else 0, fun b hb => by
    have h : ∃ b' < N, r b' = r b := ⟨b, hb, rfl⟩
    exact (dite_eq_left h).trans (rinj _ h.choose_spec.1 b hb h.choose_spec.2)⟩
  refine fanGroups_plan H h1 h2 hlo hik hk ((Finset.Ico β γ).image r) (fun n => g (ι n)) (fun n => μ (ι n) / C) (fun n hn => ?_) (fun n hn n' hn' h => ?_) (D := 2 * C) (by linarith) total ?_ (fanGroups_small hη (by positivity) (by nlinarith [sq_nonneg C]))
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
    have hbN := hin b hb
    obtain ⟨d1, d2⟩ := Finset.mem_Ico.1 hb
    rw [hι b hbN]
    have e2 : ∀ {x}, μ b ≤ C * x → μ b / C ≤ x := fun h => (div_le_iff₀' C0).2 h
    have e3 : ∀ {x}, 10 ^ 19 * C * x ≤ μ b → 10 ^ 19 * x ≤ μ b / C := fun h => (le_div_iff₀ C0).2 (by linarith)
    refine ⟨?_, (ord c1 d2).trans_le c2, { pos := div_pos (μ0 b hbN) C0, le := (F.group b hbN).2, rung := fun j j1 j2 => e2 (F.rung b hbN j j1 j2), side := fun a => ?_, long := fun m hm => e2 (F.long b hbN m hm) }, e3 ?_⟩
    · rcases d1.lt_or_eq with h | rfl
      exacts [b3.trans (rlt hbN.le h).le, b3]
    · refine (div_le_self (μ0 b hbN).le hC).trans ?_
      cases a
      exacts [(F.gap b hbN).ge, F.gap_long b hbN]
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (F.short b hbN).1
      have := add (F.group b hbN).1 (F.group b hbN).2
      have := L0 (p b) (g b) ((F.group b hbN).2.trans (rb b hbN.le))
      change L (g b) (r b) ≤ L (p b) (r b)
      linarith
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hn'
    rw [hι b' (hin b' hb')]
    have : b < b' := by
      by_contra h'
      rcases (not_lt.1 h').lt_or_eq with h3 | rfl
      · have := rlt (hin b hb).le h3; omega
      · exact lt_irrefl _ h
    exact (ord (hin b' hb').le this).trans_le (F.group b' (hin b' hb')).1
  · have a1 := add b2 hik
    have a2 := L0 (p β) i (hik.trans hk)
    have a3 := L0 k (r γ) (rb γ c1)
    change 200 * L i k ≤ M ∨ L i k ≤ _
    rcases hβγ.lt_or_eq with h | rfl
    · right
      rw [Finset.sum_image fun b hb b' hb' h => rinj b (hin b hb) b' (hin b' hb') h, Finset.sum_congr rfl fun b hb => by rw [hι b (hin b hb)], ← Finset.sum_div, show 2 * C * ((∑ b ∈ Finset.Ico β γ, μ b) / C) = 2 * ∑ b ∈ Finset.Ico β γ, μ b by field_simp]
      obtain ⟨n, rfl⟩ : ∃ n, γ = n + 1 := ⟨γ - 1, by omega⟩
      have a4 := add ((F.le β b1).trans (ord c1 h).le) c2
      have a5 := add c2 c3
      have a6 := many β (n + 1) h.le c1
      have a7 : 400 * L (p (n + 1)) (r (n + 1)) ≤ μ n := (F.short n (by omega)).2
      have a8 := Finset.single_le_sum (f := μ) (fun b' hb' => (μ0 b' (hin b' hb')).le) (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : n ∈ Finset.Ico β (n + 1))
      have a9 := μ0 n (by omega)
      linarith
    · left
      have a4 := add (b2.trans hik) c3
      have a5 := light β b1
      linarith

/-- **The ratio for blocks with groups**: at most `min(ϑ, 2) - 1 / (10⁵⁴ C²)`, whatever the number of the blocks, the number of the nodes in the groups and the long links between them are.  For `t` to the left of `s` the ladder is read from its other end (`RungsLadder.turn`). -/
theorem fanGroups_ratio_blocks {I : Instance} {N : ℕ} {c : Bool → ℕ → Fin I.known.n} {p g r : ℕ → ℕ} {μ : ℕ → ℝ} {C : ℝ} (H : RungsLadder I.known.G Finset.univ K c) (F : FanGroupsBlocks K c I.known.lo N p g r μ C) (hN : 0 < N) (hC : 1 ≤ C) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (10 ^ 54 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 54 * C ^ 2) := by
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; nlinarith
  · rw [hs, ht]
    exact fanGroups_blocks H F hN hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hik hk (by rw [one_div, inv_mul_cancel₀ (by positivity)])

/-- **The instances of the brief, items (1) and (2)**: one group of `n + 1` long-side nodes (`n = 1` for two nodes) with rungs `r j`, long links `l j` between them, **as short or as long as one likes**, a heavy gap `μ` that is at most `C` times each rung, and one column behind it.  The short links `ε j` are at most the
long ones, and together at most `μ / (1000 C)`.  The ratio is at most `min(ϑ, 2) - 1 / (2 · 10³³ C)`, whatever `n` and the `l j` are. -/
theorem fanGroups_example {n : ℕ} {r l ε : ℕ → ℝ} {μ C : ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (hμ : 0 < μ) (hC : 1 ≤ C) (a1 : ∀ j ≤ n, μ ≤ C * r j) (a2 : 1000 * C * ∑ j ∈ Finset.range n, ε j ≤ μ) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i : ℕ} (hi : i ≤ n) (b : Bool) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ j ≤ n + 1, rungsRung c I.lo j = r j) ∧ (∀ j < n, rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j) ∧ (∀ a, rungsSide c I.lo a n = μ) ∧ I.s = c false i ∧ I.t = c b (n + 1) ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 33 * (2 * C)))) J ≤ min θ 2 - 1 / (10 ^ 33 * (2 * C)) := by
  have C0 : 0 < C := by linarith
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := n + 1) (r := r) (α := fun j => if j = n then μ else ε j) (β := fun j => if j = n then μ else l j) hr (fun j => by split_ifs; exacts [hμ, hε j]) (fun j => by split_ifs; exacts [le_rfl, hl j]) (by linarith : 1 ≤ θ)
    (a := false) (b := b) (i := i) (k := n + 1) (by omega) le_rfl fun h => by have := (Prod.ext_iff.1 h).2; dsimp only at this; omega
  have f1 : ∀ j < n, rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j := fun j hj => by
    rw [e2 j (by omega), e3 j (by omega)]; exact ⟨ite_eq_right hj.ne, ite_eq_right hj.ne⟩
  have f2 : ∀ a, rungsSide c I.lo a n = μ := fun a => by
    cases a
    · rw [e3 n (by omega)]; exact ite_eq_left rfl
    · rw [e2 n (by omega)]; exact ite_eq_left rfl
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have s1 : ∑ j ∈ Finset.range n, rungsSide c I'.lo false j = ∑ j ∈ Finset.range n, ε j := Finset.sum_congr rfl fun j hj => (f1 j (Finset.mem_range.1 hj)).2
  have s0 : 0 ≤ ∑ j ∈ Finset.range n, ε j := Finset.sum_nonneg fun j _ => (hε j).le
  have key : C * (1000 * ∑ j ∈ Finset.range n, ε j) ≤ μ := by linarith
  have := fanGroups_ratio_one (I := ⟨_, w, h'⟩) (K := n + 1) H (q := 0) (n := n) (i := i) (k := n + 1) (b := b) (κ := μ / C) (C := 2 * C) hi (Nat.lt_succ_self n) le_rfl
    { pos := div_pos hμ C0
      le := Nat.zero_le _
      rung := fun j _ hj => by rw [e1 j (by omega)]; exact (div_le_iff₀' C0).2 (a1 j hj)
      side := fun a => by rw [f2 a]; exact div_le_self hμ.le hC
      long := fun m hm => absurd hm (Nat.succ_ne_zero m) } (by
        rw [Nat.min_zero, ← Finset.range_eq_Ico]
        exact (le_div_iff₀' C0).2 (by rw [s1]; exact key)) (by linarith) (by
        rw [Finset.sum_range_succ]
        change ∑ j ∈ Finset.range n, rungsSide c I'.lo false j + rungsSide c I'.lo false n ≤ _
        rw [s1, f2 false, show 2 * C * (μ / C) = 2 * μ by field_simp]
        have := mul_le_mul_of_nonneg_right hC s0
        linarith) g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **The instances of the brief, item (3)**: `N + 1` groups of `m + 1` long-side nodes each and `N ≥ 1` heavy gaps `μ` between them.  Rungs `r j` with `μ ≤ C r j`, long links `l j` inside the groups **as short or as long as one likes**, short links `ε j ≤ l j` that are together at most `μ / (10¹⁹ C)` in each block.
The ratio is at most `min(ϑ, 2) - 1 / (10⁵⁴ C²)`, whatever `N`, `m` and the `l j` are. -/
theorem fanGroups_example_many {N m : ℕ} (hN : 0 < N) {r l ε : ℕ → ℝ} {μ C : ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (hμ : 0 < μ) (hC : 1 ≤ C) (a1 : ∀ j, μ ≤ C * r j) (a2 : ∀ b ≤ N, 10 ^ 19 * C * ∑ j ∈ Finset.Ico (b * (m + 1)) (b * (m + 1) + m), ε j ≤ μ)
    {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hik : i < k) (hk : k ≤ N * (m + 1) + m) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (N * (m + 1) + m) c ∧ I.vartheta = θ ∧ (∀ j ≤ N * (m + 1) + m, rungsRung c I.lo j = r j) ∧
      (∀ b ≤ N, ∀ t < m, rungsSide c I.lo true (b * (m + 1) + t) = l (b * (m + 1) + t) ∧ rungsSide c I.lo false (b * (m + 1) + t) = ε (b * (m + 1) + t)) ∧ (∀ b < N, ∀ a, rungsSide c I.lo a (b * (m + 1) + m) = μ) ∧ I.s = c false i ∧ I.t = c false k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 54 * C ^ 2))) J ≤ min θ 2 - 1 / (10 ^ 54 * C ^ 2) := by
  have m1 : ∀ b, (b * (m + 1) + m + 1) % (m + 1) = 0 := fun b => by rw [show b * (m + 1) + m + 1 = (b + 1) * (m + 1) by ring]; exact Nat.mul_mod_left _ _
  have m2 : ∀ b t, t < m → (b * (m + 1) + t + 1) % (m + 1) ≠ 0 := fun b t ht => by rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  have m3 : ∀ {b b'}, b < b' → b * (m + 1) + m + 1 ≤ b' * (m + 1) := fun {b b'} h => by have := Nat.mul_le_mul_right (m + 1) (show b + 1 ≤ b' from h); rw [Nat.add_mul] at this; omega
  have m4 : ∀ {b}, b ≤ N → b * (m + 1) ≤ N * (m + 1) := fun h => Nat.mul_le_mul_right _ h
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := N * (m + 1) + m) (r := r) (α := fun j => if (j + 1) % (m + 1) = 0 then μ else ε j) (β := fun j => if (j + 1) % (m + 1) = 0 then μ else l j) hr (fun j => by split_ifs; exacts [hμ, hε j]) (fun j => by split_ifs; exacts [le_rfl, hl j])
    (by linarith : 1 ≤ θ) (a := false) (b := false) (i := i) (k := k) (hik.le.trans hk) hk fun h => hik.ne (Prod.ext_iff.1 h).2
  have f1 : ∀ b ≤ N, ∀ t < m, rungsSide c I.lo true (b * (m + 1) + t) = l (b * (m + 1) + t) ∧ rungsSide c I.lo false (b * (m + 1) + t) = ε (b * (m + 1) + t) := fun b hb t ht => by
    have := m4 hb
    rw [e2 _ (by omega), e3 _ (by omega)]; exact ⟨ite_eq_right (m2 b t ht), ite_eq_right (m2 b t ht)⟩
  have f2 : ∀ b < N, ∀ a, rungsSide c I.lo a (b * (m + 1) + m) = μ := fun b hb a => by
    have := m3 hb
    cases a
    · rw [e3 _ (by omega)]; exact ite_eq_left (m1 b)
    · rw [e2 _ (by omega)]; exact ite_eq_left (m1 b)
  have s1 : ∀ b ≤ N, ∑ j ∈ Finset.Ico (b * (m + 1)) (b * (m + 1) + m), rungsSide c I.lo false j = ∑ j ∈ Finset.Ico (b * (m + 1)) (b * (m + 1) + m), ε j := fun b hb => Finset.sum_congr rfl fun j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
    have := (f1 b hb (j - b * (m + 1)) (by omega)).2
    rwa [Nat.add_sub_cancel' j1] at this
  have F : FanGroupsBlocks (N * (m + 1) + m) c I.lo N (fun b => b * (m + 1)) (fun b => b * (m + 1)) (fun b => b * (m + 1) + m) (fun _ => μ) C :=
    { first := Nat.zero_mul _
      le := fun b _ => Nat.le_add_right _ _
      step := fun b _ => by ring
      last := rfl
      group := fun b _ => ⟨le_rfl, Nat.le_add_right _ _⟩
      gap := fun b hb => f2 b hb false
      gap_long := fun b hb => (f2 b hb true).ge
      short := fun b hb => by
        rw [s1 b hb.le, s1 (b + 1) hb]
        refine ⟨a2 b hb.le, ?_⟩
        have h3 := a2 (b + 1) hb
        have h4 : 0 ≤ ∑ j ∈ Finset.Ico ((b + 1) * (m + 1)) ((b + 1) * (m + 1) + m), ε j := Finset.sum_nonneg fun j _ => (hε j).le
        have h5 := mul_le_mul_of_nonneg_right hC h4
        linarith
      rung := fun b hb j _ hj => by have := m3 hb; rw [e1 j (by omega)]; exact a1 j
      long := fun b hb m' hm' => by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by rcases b with _ | b; exacts [absurd (hm'.trans (Nat.zero_mul _)) (Nat.succ_ne_zero _), rfl]⟩
        have h4 : (b' + 1) * (m + 1) = b' * (m + 1) + m + 1 := by ring
        have h3 : m' = b' * (m + 1) + m := by omega
        rw [h3, f2 b' (by omega) true]; nlinarith }
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanGroups_ratio_blocks (I := ⟨_, w, h'⟩) H F hN hC hik.le hk g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGroups
