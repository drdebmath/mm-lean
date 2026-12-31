module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanGate

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with any number of gaps that matter

Hub task #7632 (continues `EstimatesFanGate`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem
is Definition 2, p. 3).  The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, items (1), (2) and (3) are proved, for ends `s` and `t` on the short side as stated below.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `M` is the sum over all gaps of the lower weight of the shorter side link (`fanTwoGatesMin`).

1. **Round trips in any ladder** (`fanTwoGates_round`).  There is one fixed walk that costs at least `M / 12` less than `ϑ` times every offline round trip, for `5/3 ≤ ϑ ≤ 2`.  Nothing is asked of the rungs, of the side links, of the side that is short,
   or of `K`.  No online decision is needed.  The same holds with `M / 24` between two nodes with a way of at most `M / 200` between them (`fanTwoGates_gain`).
2. **Any number of gaps that matter** (class `FanTwoGates`; items (1) and (2) of the task).  The ratio is at most `min(ϑ, 2) - 10⁻³¹` (`FanTwoGates.plan`, `fanTwoGates_ratio`).  The class holds every ladder with a set `T` of gaps in which the same side
   is short, by any factors, if the other links of this side together have at most `10⁻³` of its links in `T`, and `s` and `t` lie on this side with no gap of `T` between them (`fanTwoGates_set`, with `T` nonempty and lower ends `> 0`).  Two gaps, with `s` and `t` on the left of both, are
   `fanTwoGates_two` (with lower ends `> 0`).  The gain is a number: it does not depend on the quotients of the side links, on the rungs, on the number of gaps in `T`, or on `K`.
3. **One gap that matters, `s` and `t` on different sides of it** (class `FanTwoGatesApart`; item (3)), both on the short side, in either order: the same ratio (`FanTwoGatesApart.plan`, `fanTwoGates_ratio`).
4. **Example** (`fanTwoGates_example`): any `K ≥ 2`, any rungs `r > 0`, any long links `β ≥ 1`, short links `1` (only the one between `s` and `t` is `1/1000`).

## Proof

*A round trip is opened* (`fanTwoGates_open`).  Take the last rung that a round trip `X` uses.  Behind it, `X` uses every side link at least twice.  Drop one use of the rung and all but one use of each side link behind it.  What is left is a walk `Y` through all nodes from one node
of the last column to the other one.  The dropped links hold a way `y` between these two nodes, so `Y` and `y` together cost at most as much as `X`.  `Y` uses the same side links as `X`.

*Both links of a gap* (`fanTwoGates_step`, `fanTwoGates_all`).  A round trip that uses only one side link of a gap uses it at least twice, and splits into a round trip on each side (`fanGate_parts`).  Open both at the gap and join them by the two
links.  The new round trip uses both links, and its cost changes by at most the new link less the old one.

*The mean of two walks* (`fanTwoGates_mix`).  Let `P` and `Z` be round trips that share no side link at the gaps in `O`.  At each of these gaps `P` uses only one link and `Z` only the other one.  Do the last step at all gaps of `O`, for `P` and for `Z`.  The
changes cancel in the sum.  So one of the two results costs at most the mean of `P` and `Z`, and it uses **both** links at every gap of `O`.

*The gain* (`fanTwoGates_round`).  Let `P` have the least lower weight.  If every offline walk with a lower weight of at most `lo(P) + M / 12` shares side links with `P` at gaps that hold half of `M`, then `P` gains, because a shared link gains (`fanTwoGates_share`).  If not, some `Z`
shares less; the mean of `P` and this `Z` costs at most `lo(P) + M / 24` and shares a side link with **every** offline walk at gaps that hold half of `M`.

*The ratio* (`fanTwoGates_finish`).  If the short side is light against the best walk, `FanLaddersAny.plan` is used.  If not, `M` is a fixed part of the cost.

*Ends on different sides of the gap* (`fanTwoGates_apart_ico`, and `fanTwoGates_apart` for all other short links light).  If the best walk shares a link of the gap with every good offline walk, it gains.  If not, there are two good walks, `P` over the short link only and `Q` over the long link only.  The robot
follows `Q` up to the gap and sees the long link.  If it is at most `4/3` of its lower end, the robot goes on with `Q`, and the link gains.  If not, the robot goes to the short side and follows `P` there.  The part of `Q` and this way cost no more than the part of `P`, by
`fanTwoGates_open`.  An offline walk over the long link then pays the high weight, and one over the short link shares it.

The *known difficulty* of the task (one plan for each case, and the cases ask for different plans) does not come up, because the walk is chosen from the lower ends of the whole ladder.  `fanGate_core`, `fanGate_excise`, `fanGate_cycle` and `FanGate.plan` are not needed;
`fanGate_split`, `fanGate_parts` and `fanGate_rotate` are used.

## Search (evidence only, less than one CPU-minute, not part of any proof)

Round trips, ladders with 3, 4 and 5 columns, two gaps that matter, the other short links `10⁻⁶`, rungs and side links random over up to six orders of magnitude, exact integers: 20000, 6000 and 500 instances for each `ϑ`.  Measured: the gain of the best **fixed** walk
(walks with at most two uses of a link), divided by `M`.  The least values found are `0.504` (`ϑ = 5/3`), `0.563` (`ϑ = 9/5`) and `0.720` (`ϑ = 2`); the proof gives `1/12`.  The exact online value was not computed, and `s`, `t` on different sides were not searched.

## Status

| source | Lean | status |
|---|---|---|
| (none) uses of links; walks in a part | `fanTwoGates_use`, `fanTwoGates_mark`, `fanTwoGates_nonneg`, `fanTwoGates_link`, `fanTwoGates_absent`, `fanTwoGates_inside` | PROVED (hypotheses: a walk; weights `≥ 0` for the third) |
| (none) a node with one used link is cut out | `fanTwoGates_strip`, `fanTwoGates_out` | PROVED (hypotheses: a walk that does not start or end at the node, and uses only one link of it) |
| (none) links of a ladder are different; a round trip is opened | `fanTwoGates_side_eq`, `fanTwoGates_rung_ne`, `fanTwoGates_open_rung`, `fanTwoGates_open` | PROVED (hypotheses: `RungsLadder`, a round trip through all nodes; for the third it uses the last rung; the price for the last for weights `≥ 0`) |
| (none) both links of a gap, of a set of gaps; the mean of two walks | `fanTwoGates_step`, `fanTwoGates_all`, `fanTwoGates_mix` | PROVED (hypotheses: `RungsLadder`, round trips that leave out one side link at each of the gaps, for the last that share none there; prices for weights `≥ 0`) |
| (none) shared side links gain | `fanTwoGates_min_le`, `fanTwoGates_share` | PROVED (hypotheses: `RungsLadder`, `1 ≤ θ`, true weights in the intervals, a shared side link at each of the gaps) |
| (none) gain `M / 12` for round trips, any ladder | `fanTwoGates_round` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`) |
| (none) gain `M / 24` between two nodes | `fanTwoGates_gain` | PROVED (hypotheses: the same, and a way between the ends of at most `M / 200`) |
| (none) a walk splits at a gap between its ends | `fanTwoGates_cross` | PROVED (hypotheses: `RungsLadder`, one end on each side, one link of the gap not used) |
| (none) the gain at one gap between the ends | `fanTwoGates_apart` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, the short link at most as long as the long one at the gap, the other short links at most `10⁻³` of it together, both ends on the short side, one on each side of the gap) |
| (none) from a gain to a ratio; a ladder read from right to left | `fanTwoGates_finish`, `fanTwoGates_turned` | PROVED (hypotheses: for the first `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, an online plan with a gain of at least `1/2400` of the short side; for the second `j < K`) |
| (none) ratio `min(ϑ, 2) - 10⁻³¹`, any number of gaps (items (1) and (2)) | `FanTwoGates.plan`, `fanTwoGates_set`, `fanTwoGates_two`, `fanTwoGates_ratio` | PROVED (hypotheses: `FanTwoGates`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0`; for `fanTwoGates_set`, which only shows membership in the class, `T.Nonempty`, lower ends `> 0`, and those named in Result 2; for `fanTwoGates_two`, which does the same, lower ends `> 0` and those named in Result 2) |
| (none) the same, one gap with `s` and `t` on different sides (item (3)) | `FanTwoGatesApart.plan`, `fanTwoGates_ratio` | PROVED (hypotheses: `FanTwoGatesApart`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0`) |
| (none) example | `fanTwoGates_example` | PROVED (hypotheses: `K ≥ 2`, `r > 0`, `β ≥ 1`, `θ ≥ 1`) |
| (none) several gaps that matter between `s` and `t` | none | NOT STATED: open |
| (none) the short side changes from gap to gap, and the shorter links are light together against the best walk | none | NOT STATED: open (`fanTwoGates_gain` holds there, but its gain is light too) |
| (none) one gap that matters between `s` and `t` together with another gap of comparable size outside them | none | NOT STATED: open (neither `FanTwoGates`, which asks for a way of at most `M / 200` between the ends, nor `FanTwoGatesApart`, which asks for other short links of at most `10⁻³` of the gap's short link) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Two or more gaps that matter between `s` and `t`.**  There a walk may cross each gap once, so no walk of about the least cost has to use both links.  The change from `Q` to `P` costs nothing at the first gap; after it, the change back to the long side may cost something.
* **`s` or `t` on the long side with every way to the short side dear**, if the gap that matters lies between them, or if there is no light way between `s` and `t`.
* **Light shorter links whose side changes** from gap to gap: `FanLaddersAny.plan` needs one light side.
* **One gap that matters between `s` and `t` together with another of comparable size outside them.**  `FanTwoGates` asks for a way of at most `M / 200` between the ends, and `FanTwoGatesApart` asks for the other short links to be at most `10⁻³` of the gap's short link; neither covers this mixed case, and it is open.
* Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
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

/-! ## Tools: uses of links, and nodes that are cut out of a walk -/

section Tools

variable {V : Type} {G : SimpleGraph V} {B : Finset V}

/-- The weight that counts the uses of the link `E`. -/
def fanTwoGatesMark [DecidableEq V] (E F : Sym2 V) : ℝ := if F = E then 1 else 0

/-- **The number of uses of a link is a weight of the walk.** -/
theorem fanTwoGates_use [DecidableEq V] (E : Sym2 V) : ∀ l : List V, walkWeight (fanTwoGatesMark E) l = modesUse E l
  | [] => by simp [modesUse, walkWeight]
  | [_] => by simp [modesUse, walkWeight]
  | a :: b :: l => by
    have ih := fanTwoGates_use E (b :: l)
    have e1 : walkWeight (fanTwoGatesMark E) (a :: b :: l) = fanTwoGatesMark E s(a, b) + walkWeight (fanTwoGatesMark E) (b :: l) := rfl
    rw [e1, ih, shortSides_use, fanTwoGatesMark]
    push_cast
    split_ifs <;> simp

/-- The mark is at least `0`. -/
theorem fanTwoGates_mark [DecidableEq V] (E F : Sym2 V) : 0 ≤ fanTwoGatesMark E F := by unfold fanTwoGatesMark; split_ifs <;> norm_num

/-- Walks have weight at least `0`. -/
theorem fanTwoGates_nonneg {ψ : Sym2 V → ℝ} (hψ : ∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) : ∀ l : List V, l.IsChain (BranchLink G B) → 0 ≤ walkWeight ψ l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    exact add_nonneg (hψ a b h.1) (fanTwoGates_nonneg hψ (b :: l) h.2)

/-- A link that a walk uses is a link of the graph. -/
theorem fanTwoGates_link [DecidableEq V] {x y : V} : ∀ l : List V, l.IsChain (BranchLink G B) → modesUse s(x, y) l ≠ 0 → BranchLink G B x y
  | [], _, h => absurd rfl h
  | [_], _, h => absurd rfl h
  | a :: b :: l, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rw [shortSides_use] at h
    by_cases hE : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc.1
      · exact looks_symm hc.1
    · rw [ite_eq_right hE, zero_add] at h
      exact fanTwoGates_link (b :: l) hc.2 h

/-- A link with an end that is not visited is not used. -/
theorem fanTwoGates_absent [DecidableEq V] {x y : V} : ∀ l : List V, x ∉ l → modesUse s(x, y) l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [shortSides_use, fanTwoGates_absent (b :: l) fun h' => h (List.mem_cons_of_mem _ h'), ite_eq_right fun hE => ?_]
    have : x ∈ s(a, b) := hE ▸ Sym2.mem_mk_left x y
    rcases Sym2.mem_iff.1 this with rfl | rfl <;> simp at h

/-- A walk whose nodes lie in a part is a walk in this part. -/
theorem fanTwoGates_inside {B' : Finset V} : ∀ l : List V, l.IsChain (BranchLink G B) → (∀ v ∈ l, v ∈ B') → l.IsChain (BranchLink G B')
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: l, h, hB => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨⟨h.1.1, hB a (by simp), hB b (by simp)⟩, fanTwoGates_inside (b :: l) h.2 fun v hv => hB v (List.mem_cons_of_mem _ hv)⟩

/-- **A node with one used link is cut out of a walk**, and all uses of its link are saved. -/
theorem fanTwoGates_strip [DecidableEq V] {x z q : V} (hq : q ≠ x) : ∀ (n : ℕ) (l : List V) (u : V), l.length ≤ n → LooksWay G B u q (u :: l) → u ≠ x → (∀ y, modesUse s(x, y) (u :: l) ≠ 0 → y = z) →
    ∃ l', LooksWay G B u q l' ∧ (∀ y, y ∈ l' ↔ y ∈ u :: l ∧ y ≠ x) ∧ ∃ m : ℕ, (x ∈ u :: l → 1 ≤ m) ∧ ∀ w, walkWeight w l' + 2 * (m : ℝ) * w s(x, z) = walkWeight w (u :: l) := by
  intro n
  induction n with
  | zero =>
    intro l u hn h hu _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    refine ⟨[u], h, fun y => ⟨fun hy => ⟨hy, ?_⟩, fun hy => hy.1⟩, 0, fun hx => absurd (List.mem_singleton.1 hx).symm hu, fun w => by simp⟩
    rw [List.mem_singleton.1 hy]; exact hu
  | succ n ih =>
    intro l u hn h hu hz
    cases l with
    | nil =>
      refine ⟨[u], h, fun y => ⟨fun hy => ⟨hy, ?_⟩, fun hy => hy.1⟩, 0, fun hx => absurd (List.mem_singleton.1 hx).symm hu, fun w => by simp⟩
      rw [List.mem_singleton.1 hy]; exact hu
    | cons v l =>
      obtain ⟨-, h2⟩ := fanGate_cut (A := [u]) (x := v) (R := l) h
      have hl : BranchLink G B u v := (List.isChain_cons_cons.1 h.chain).1
      by_cases hv : v = x
      · subst hv
        cases l with
        | nil => exact absurd (by simpa using h2.last) hq.symm
        | cons v' l =>
          obtain ⟨-, h3⟩ := fanGate_cut (A := [v]) (x := v') (R := l) h2
          have hl' : BranchLink G B v v' := (List.isChain_cons_cons.1 h2.chain).1
          have e1 : u = z := hz u (by rw [shortSides_use, ite_eq_left Sym2.eq_swap]; omega)
          have e2 : v' = z := hz v' (by rw [shortSides_use, shortSides_use, ite_eq_left rfl]; omega)
          subst e1
          subst e2
          obtain ⟨l', a1, a2, m, -, a4⟩ := ih l v' (by simp at hn; omega) h3 hu fun y hy => hz y (by rw [shortSides_use, shortSides_use]; omega)
          refine ⟨l', a1, fun y => ?_, m + 1, fun _ => by omega, fun w => ?_⟩
          · rw [a2]; simp only [List.mem_cons]; tauto
          · have e : walkWeight w (v' :: v :: v' :: l) = w s(v', v) + (w s(v, v') + walkWeight w (v' :: l)) := rfl
            rw [e, ← a4, Sym2.eq_swap (a := v')]; push_cast; ring
      · obtain ⟨l', a1, a2, m, a3, a4⟩ := ih l v (by simpa using hn) h2 hv fun y hy => hz y (by rw [shortSides_use]; omega)
        obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair hl) a1
        refine ⟨M, m1, fun y => ?_, m, fun hx => a3 ?_, fun w => ?_⟩
        · rw [m3, a2]
          have : y = u → y ≠ x := fun h => h ▸ hu
          have : y = v → y ≠ x := fun h => h ▸ hv
          simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
        · exact (List.mem_cons.1 hx).resolve_left hu.symm
        · have e : walkWeight w (u :: v :: l) = w s(u, v) + walkWeight w (v :: l) := rfl
          rw [m2, rungs_pair_weight, e, ← a4]; ring

/-- The same for a walk given by its ends. -/
theorem fanTwoGates_out [DecidableEq V] {p q x z : V} {l : List V} (h : LooksWay G B p q l) (hp : p ≠ x) (hq : q ≠ x) (hz : ∀ y, modesUse s(x, y) l ≠ 0 → y = z) :
    ∃ l', LooksWay G B p q l' ∧ (∀ y, y ∈ l' ↔ y ∈ l ∧ y ≠ x) ∧ ∃ m : ℕ, (x ∈ l → 1 ≤ m) ∧ ∀ w, walkWeight w l' + 2 * (m : ℝ) * w s(x, z) = walkWeight w l := by
  cases l with
  | nil => exact absurd h.head (by simp)
  | cons u l =>
    obtain rfl : u = p := by simpa using h.head
    exact fanTwoGates_strip hq l.length l u le_rfl h hp hz

end Tools

/-! ## A closed walk is opened at the last column -/

section Open

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- Two side links are equal only if their numbers are. -/
theorem fanTwoGates_side_eq (H : RungsLadder G B K c) {a a' : Bool} {i i' : ℕ} (hi : i < K) (hi' : i' < K) : s(c a i, c a (i + 1)) = s(c a' i', c a' (i' + 1)) ↔ a = a' ∧ i = i' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact H.inj _ _ _ _ hi.le hi'.le h1
  · have a1 := (H.inj _ _ _ _ hi.le (show i' + 1 ≤ K from hi') h1).2
    have a2 := (H.inj _ _ _ _ (show i + 1 ≤ K from hi) hi'.le h2).2
    omega

/-- A rung is not a side link. -/
theorem fanTwoGates_rung_ne (H : RungsLadder G B K c) {a : Bool} {i r : ℕ} (hi : i < K) (hr : r ≤ K) : s(c false r, c true r) ≠ s(c a i, c a (i + 1)) := fun h => by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 := (H.inj _ _ _ _ hr hi.le h1).2
    have a2 := (H.inj _ _ _ _ hr (show i + 1 ≤ K from hi) h2).2
    omega
  · have a1 := (H.inj _ _ _ _ hr (show i + 1 ≤ K from hi) h1).2
    have a2 := (H.inj _ _ _ _ hr hi.le h2).2
    omega

variable [DecidableEq V]

/-- The same if the walk uses the last rung: one use of it is dropped. -/
theorem fanTwoGates_open_rung (H : RungsLadder G B K c) {p : V} {X : List V} (hX : ModesTour G B p p X) (h : longRungsUse c X (none, K) ≠ 0) :
    ∃ Y y, LooksWay G B (c true K) (c false K) Y ∧ (∀ v ∈ B, v ∈ Y) ∧ LooksWay G B (c true K) (c false K) y ∧
      (∀ w, walkWeight w Y + walkWeight w y = walkWeight w X) ∧ ∀ i < K, ∀ a, longRungsUse c Y (some a, i) ≠ 0 ↔ longRungsUse c X (some a, i) ≠ 0 := by
  obtain ⟨A, x, b, R, rfl, hx, -⟩ := shortSides_last (fun E => E = s(c false K, c true K)) X ⟨_, rfl, h⟩
  obtain ⟨c1, c2⟩ := fanGate_cut (looks_way hX)
  obtain ⟨-, c3⟩ := fanGate_cut (A := [x]) c2
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue c3 c1
  have nw : ∀ w, walkWeight w N + w s(c false K, c true K) = walkWeight w (A ++ x :: b :: R) := fun w => by
    have e1 : walkWeight w (x :: b :: R) = w s(x, b) + walkWeight w (b :: R) := rfl
    rw [n2, modes_append_weight w A (b :: R) x, e1, hx]; ring
  have nm : ∀ v ∈ B, v ∈ N := fun v hv => by
    have := (hX.mem v).2 hv
    rw [n3]
    simp at this ⊢; tauto
  obtain ⟨Y, y1, y2, y3⟩ : ∃ Y, LooksWay G B (c true K) (c false K) Y ∧ (∀ v ∈ B, v ∈ Y) ∧ ∀ w, walkWeight w Y = walkWeight w N := by
    rcases Sym2.eq_iff.1 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨N, n1, nm, fun _ => rfl⟩
    · exact ⟨_, ladders_reverse n1, fun v hv => List.mem_reverse.2 (nm v hv), fun w => looks_reverse w N⟩
  have yw : ∀ w, walkWeight w Y + walkWeight w [c true K, c false K] = walkWeight w (A ++ x :: b :: R) := fun w => by rw [y3, rungs_pair_weight, Sym2.eq_swap, nw]
  refine ⟨Y, _, y1, y2, rungs_pair (H.rung true le_rfl), yw, fun i hi a => ?_⟩
  have u := yw (fanTwoGatesMark s(c a i, c a (i + 1)))
  rw [rungs_pair_weight, Sym2.eq_swap (a := c true K), fanTwoGates_use, fanTwoGates_use, fanTwoGatesMark, ite_eq_right (fanTwoGates_rung_ne H hi le_rfl), add_zero, Nat.cast_inj] at u
  change modesUse s(c a i, c a (i + 1)) Y ≠ 0 ↔ modesUse s(c a i, c a (i + 1)) (A ++ x :: b :: R) ≠ 0
  rw [u]

/-- **A closed walk is opened at the last column.**  From a round trip `X` through all nodes comes a walk `Y` through all nodes from one node of the last column to the other one, and a way `y` between them, that together cost at most as much as `X`.
`Y` uses the same side links as `X`.  (Drop one use of the last rung of `X` and one of two uses of every side link behind it.) -/
theorem fanTwoGates_open : ∀ (n : ℕ) {B : Finset V} (_ : RungsLadder G B n c) {p : V} {X : List V}, ModesTour G B p p X → ∃ Y y, LooksWay G B (c true n) (c false n) Y ∧ (∀ v ∈ B, v ∈ Y) ∧ LooksWay G B (c true n) (c false n) y ∧
    (∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w Y + walkWeight w y ≤ walkWeight w X) ∧ ∀ i < n, ∀ a, longRungsUse c Y (some a, i) ≠ 0 ↔ longRungsUse c X (some a, i) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro B H p X hX
    obtain ⟨r, hr, h, -⟩ := fanGate_last H hX
    obtain rfl : r = 0 := by omega
    obtain ⟨Y, y, a1, a2, a3, a4, a5⟩ := fanTwoGates_open_rung H hX h
    exact ⟨Y, y, a1, a2, a3, fun w _ => (a4 w).le, a5⟩
  | succ n ih =>
    intro B H p X hX
    by_cases h : longRungsUse c X (none, n + 1) = 0
    swap
    · obtain ⟨Y, y, a1, a2, a3, a4, a5⟩ := fanTwoGates_open_rung H hX h
      exact ⟨Y, y, a1, a2, a3, fun w _ => (a4 w).le, a5⟩
    obtain ⟨X', b1, b2⟩ := fanGate_rotate hX (H.node false n.le_succ)
    have use' : ∀ E, modesUse E X' = modesUse E X := fun E => by exact_mod_cast (fanTwoGates_use E X').symm.trans ((b2 _).trans (fanTwoGates_use E X))
    have ne : ∀ {a a' i i'}, i ≤ n + 1 → i' ≤ n + 1 → i ≠ i' → c a i ≠ c a' i' := fun h1 h2 h3 h4 => h3 (H.inj _ _ _ _ h1 h2 h4).2
    -- the only used link of a node of the last column
    have nb : ∀ a y, modesUse s(c a (n + 1), y) X' ≠ 0 → y = c a n := fun a y hy => by
      have hl := fanTwoGates_link X' b1.chain hy
      obtain ⟨b, i, hi, rfl⟩ := (H.mem y).1 hl.2.2
      rcases H.link_cases le_rfl hi hl with ⟨rfl, rfl⟩ | ⟨rfl, h' | h'⟩
      · refine absurd ?_ hy
        rw [use']
        cases a
        · exact h
        · rw [Sym2.eq_swap]; exact h
      · omega
      · rw [show i = n by omega]
    obtain ⟨X₁, d1, d2, m₁, d3, d4⟩ := fanTwoGates_out (looks_way b1) (ne (a := false) (a' := true) (by omega) le_rfl (by omega)) (ne (by omega) le_rfl (by omega)) (nb true)
    have use₁ : ∀ E, modesUse E X₁ ≤ modesUse E X' := fun E => by
      have := d4 (fanTwoGatesMark E)
      rw [fanTwoGates_use, fanTwoGates_use] at this
      have h0 := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) m₁)) (fanTwoGates_mark E s(c true (n + 1), c true n))
      exact_mod_cast (by linarith : (modesUse E X₁ : ℝ) ≤ modesUse E X')
    obtain ⟨X₂, e1, e2, m₂, e3, e4⟩ := fanTwoGates_out d1 (ne (a := false) (a' := false) (by omega) le_rfl (by omega)) (ne (by omega) le_rfl (by omega)) fun y hy => nb false y fun h0 => hy (Nat.le_zero.1 (h0 ▸ use₁ _))
    have m1 : 1 ≤ m₁ := d3 ((b1.mem _).2 (H.node true le_rfl))
    have m2 : 1 ≤ m₂ := e3 ((d2 _).2 ⟨(b1.mem _).2 (H.node false le_rfl), fun h => absurd (H.inj _ _ _ _ le_rfl le_rfl h).1 (by simp)⟩)
    have wX : ∀ w, walkWeight w X = walkWeight w X₂ + 2 * (m₂ : ℝ) * w s(c false n, c false (n + 1)) + 2 * (m₁ : ℝ) * w s(c true n, c true (n + 1)) := fun w => by
      rw [← b2, ← d4, ← e4, Sym2.eq_swap (a := c true n), Sym2.eq_swap (a := c false n)]
    have H' : RungsLadder G (fanGateBlock c 0 n) n c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := n) (by omega)
    have sub : fanGateBlock c 0 n ⊆ B := fanGate_sub H (by omega)
    have inB : ∀ v, v ∈ X₂ ↔ v ∈ fanGateBlock c 0 n := fun v => by
      rw [e2, d2, b1.mem, H.mem, H'.mem]
      constructor
      · rintro ⟨⟨⟨a, i, hi, rfl⟩, h1⟩, h2⟩
        refine ⟨a, i, ?_, rfl⟩
        by_contra h3
        obtain rfl : i = n + 1 := by omega
        cases a
        · exact h2 rfl
        · exact h1 rfl
      · rintro ⟨a, i, hi, rfl⟩
        exact ⟨⟨⟨a, i, by omega, rfl⟩, ne (by omega) le_rfl (by omega)⟩, ne (by omega) le_rfl (by omega)⟩
    obtain ⟨Y, y, f1, f2, f3, f4, f5⟩ := ih H' (p := c false n) (X := X₂) ⟨e1.head, e1.last, fanTwoGates_inside _ e1.chain fun v hv => (inB v).1 hv, inB⟩
    have around : ∀ {l}, LooksWay G (fanGateBlock c 0 n) (c true n) (c false n) l → ∃ M, LooksWay G B (c true (n + 1)) (c false (n + 1)) M ∧
        (∀ w, walkWeight w M = w s(c true n, c true (n + 1)) + walkWeight w l + w s(c false n, c false (n + 1))) ∧ ∀ v, v ∈ M ↔ (v = c true (n + 1) ∨ v = c true n) ∨ v ∈ l ∨ v = c false n ∨ v = c false (n + 1) := fun {l} hl => by
      obtain ⟨M₁, g1, g2, g3⟩ := longRungs_glue (rungs_pair (looks_symm (H.side true n.lt_succ_self))) (fanGate_lift sub hl)
      obtain ⟨M, k1, k2, k3⟩ := longRungs_glue g1 (rungs_pair (H.side false n.lt_succ_self))
      exact ⟨M, k1, fun w => by rw [k2, g2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c true (n + 1))], fun v => by rw [k3, g3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto⟩
    obtain ⟨M, g1, g2, g3⟩ := around f1
    obtain ⟨M', k1, k2, -⟩ := around f3
    refine ⟨M, M', g1, fun v hv => ?_, k1, fun w hw => ?_, fun i hi a => ?_⟩
    · rw [g3]
      obtain ⟨a, i, hi', rfl⟩ := (H.mem v).1 hv
      rcases Nat.lt_or_ge n i with h' | h'
      · obtain rfl : i = n + 1 := by omega
        cases a <;> simp
      · exact Or.inr (Or.inl (f2 _ ((H'.mem _).2 ⟨a, i, h', rfl⟩)))
    · have a1 := f4 w fun a b h => hw a b ⟨h.1, sub h.2.1, sub h.2.2⟩
      have a2 := hw _ _ (H.side false n.lt_succ_self)
      have a3 := hw _ _ (H.side true n.lt_succ_self)
      have a4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m₁ by exact_mod_cast m1) a3
      have a5 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m₂ by exact_mod_cast m2) a2
      rw [g2, k2, wX]; linarith
    · have u1 := g2 (fanTwoGatesMark s(c a i, c a (i + 1)))
      have u2 := wX (fanTwoGatesMark s(c a i, c a (i + 1)))
      simp only [fanTwoGates_use, fanTwoGatesMark, fanTwoGates_side_eq H n.lt_succ_self hi] at u1 u2
      change modesUse s(c a i, c a (i + 1)) M ≠ 0 ↔ modesUse s(c a i, c a (i + 1)) X ≠ 0
      rcases Nat.lt_or_ge i n with h' | h'
      · have f5 := f5 i h' a
        change modesUse s(c a i, c a (i + 1)) Y ≠ 0 ↔ modesUse s(c a i, c a (i + 1)) X₂ ≠ 0 at f5
        have h1 : ∀ b : Bool, ¬ (b = a ∧ n = i) := fun b h => by omega
        simp only [h1, ite_false, mul_zero, add_zero, zero_add] at u1 u2
        rw [Nat.cast_inj] at u1 u2
        rw [u1, u2, f5]
      · obtain rfl : i = n := by omega
        have y0 : (0 : ℝ) ≤ modesUse s(c a i, c a (i + 1)) Y := Nat.cast_nonneg _
        have x0 : (0 : ℝ) ≤ modesUse s(c a i, c a (i + 1)) X₂ := Nat.cast_nonneg _
        have m1' : (1 : ℝ) ≤ m₁ := by exact_mod_cast m1
        have m2' : (1 : ℝ) ≤ m₂ := by exact_mod_cast m2
        have h1 : (0 : ℝ) < modesUse s(c a i, c a (i + 1)) M := by rw [u1]; cases a <;> simp <;> linarith
        have h2 : (0 : ℝ) < modesUse s(c a i, c a (i + 1)) X := by rw [u2]; cases a <;> simp <;> linarith
        exact ⟨fun _ => (Nat.cast_pos.1 h2).ne', fun _ => (Nat.cast_pos.1 h1).ne'⟩

end Open

/-! ## Both links of a gap -/

section Both

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- **One gap.**  A round trip `P` that uses only one side link of the gap `j` becomes a round trip `Q` that uses both.  `Q` costs at most as much as `P` plus the new link less the old one, for all weights, and uses the same side links at all other gaps.
(`P` splits at the gap; both parts are opened there and joined by the two links.) -/
theorem fanTwoGates_step (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (f : Bool) {g : V} {P : List V} (hP : ModesTour G B g g P) (h0 : longRungsUse c P (some f, j) = 0) :
    ∃ Q, ModesTour G B g g Q ∧ (∀ a, longRungsUse c Q (some a, j) ≠ 0) ∧ (∀ i < K, i ≠ j → ∀ a, longRungsUse c Q (some a, i) ≠ 0 ↔ longRungsUse c P (some a, i) ≠ 0) ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w Q + rungsSide c w (!f) j ≤ walkWeight w P + rungsSide c w f j := by
  have hgB : g ∈ B := (hP.mem g).1 (List.mem_of_mem_head? hP.head)
  obtain ⟨P₀, p1, p2⟩ := fanGate_rotate hP (H.node false hj.le)
  have pu : ∀ E, modesUse E P₀ = modesUse E P := fun E => by exact_mod_cast (fanTwoGates_use E P₀).symm.trans ((p2 _).trans (fanTwoGates_use E P))
  set n := K - (j + 1) with hn
  have HL : RungsLadder G (fanGateBlock c 0 j) j c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := j) (by omega)
  have HR := (fanGate_block H (m := j + 1) (n := n) (by omega)).turn
  have subL : fanGateBlock c 0 j ⊆ B := fanGate_sub H (by omega)
  have subR : fanGateBlock c (j + 1) n ⊆ B := fanGate_sub H (by omega)
  have hg := HL.node false le_rfl
  obtain ⟨Z₁, Z₂, m, z1, z2, z3, z4⟩ := fanGate_parts H hj f hg hg p1 ((pu _).trans h0)
  obtain ⟨Y₁, y₁, a1, a2, a3, a4, a5⟩ := fanTwoGates_open j HL z1
  obtain ⟨Y₂, y₂, b1, b2, b3, b4, b5⟩ := fanTwoGates_open n HR z2
  have cr : ∀ a, c a (j + 1 + (n - n)) = c a (j + 1) := fun a => by simp
  change LooksWay G _ (c true (j + 1 + (n - n))) (c false (j + 1 + (n - n))) Y₂ at b1
  change LooksWay G _ (c true (j + 1 + (n - n))) (c false (j + 1 + (n - n))) y₂ at b3
  rw [cr, cr] at b1 b3
  obtain ⟨M₁, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.side false hj)) (ladders_reverse (fanGate_lift subR b1))
  obtain ⟨M₂, n1, n2, n3⟩ := longRungs_glue m1 (rungs_pair (looks_symm (H.side true hj)))
  obtain ⟨Q₀, q1, q2, q3⟩ := longRungs_glue n1 (fanGate_lift subL a1)
  have qw : ∀ w, walkWeight w Q₀ = w s(c false j, c false (j + 1)) + walkWeight w Y₂ + w s(c true j, c true (j + 1)) + walkWeight w Y₁ := fun w => by
    rw [q2, n2, m2, rungs_pair_weight, rungs_pair_weight, looks_reverse, Sym2.eq_swap (a := c true (j + 1))]
  have tour : ModesTour G B (c false j) (c false j) Q₀ := q1.tour fun v hv => by
    obtain ⟨a, i, hi, rfl⟩ := (H.mem v).1 hv
    rw [q3, n3, m3, List.mem_reverse]
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl (Or.inl (Or.inr (b2 _ (fanGate_mem.2 ⟨a, i - (j + 1), by omega, by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩))))
    · exact Or.inr (a2 _ (HL.node a h))
  obtain ⟨Q, r1, r2⟩ := fanGate_rotate tour hgB
  have ru : ∀ a i, (longRungsUse c Q (some a, i) : ℝ) = fanTwoGatesMark s(c a i, c a (i + 1)) s(c false j, c false (j + 1)) + modesUse s(c a i, c a (i + 1)) Y₂ + fanTwoGatesMark s(c a i, c a (i + 1)) s(c true j, c true (j + 1)) +
      modesUse s(c a i, c a (i + 1)) Y₁ := fun a i => by
    have := (r2 _).trans (qw (fanTwoGatesMark s(c a i, c a (i + 1))))
    rwa [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use] at this
  refine ⟨Q, r1, fun a => ?_, fun i hi hij a => ?_, fun w hw => ?_⟩
  · have h1 : (0 : ℝ) < longRungsUse c Q (some a, j) := by
      have x1 : (0 : ℝ) ≤ modesUse s(c a j, c a (j + 1)) Y₁ := Nat.cast_nonneg _
      have x2 : (0 : ℝ) ≤ modesUse s(c a j, c a (j + 1)) Y₂ := Nat.cast_nonneg _
      have x3 := fanTwoGates_mark s(c a j, c a (j + 1)) s(c false j, c false (j + 1))
      have x4 := fanTwoGates_mark s(c a j, c a (j + 1)) s(c true j, c true (j + 1))
      have x5 : fanTwoGatesMark s(c a j, c a (j + 1)) s(c a j, c a (j + 1)) = 1 := ite_eq_left rfl
      rw [ru]
      cases a <;> linarith
    exact (Nat.cast_pos.1 h1).ne'
  · have k0 : ∀ b, fanTwoGatesMark s(c a i, c a (i + 1)) s(c b j, c b (j + 1)) = 0 := fun b => ite_eq_right fun h => hij ((fanTwoGates_side_eq H hj hi).1 h).2.symm
    have e1 := ru a i
    have e2 := z4 (fanTwoGatesMark s(c a i, c a (i + 1)))
    rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use, pu, show rungsSide c (fanTwoGatesMark s(c a i, c a (i + 1))) (!f) j = 0 from k0 _, mul_zero, add_zero] at e2
    rw [k0, k0, zero_add, add_zero] at e1
    have e1 : longRungsUse c Q (some a, i) = modesUse s(c a i, c a (i + 1)) Y₂ + modesUse s(c a i, c a (i + 1)) Y₁ := by exact_mod_cast e1
    have e2 : modesUse s(c a i, c a (i + 1)) Z₁ + modesUse s(c a i, c a (i + 1)) Z₂ = longRungsUse c P (some a, i) := by exact_mod_cast e2
    rcases Nat.lt_or_ge i j with h | h
    · have out : ∀ l, (∀ v ∈ l, v ∈ fanGateBlock c (j + 1) n) → modesUse s(c a i, c a (i + 1)) l = 0 := fun l hl => fanTwoGates_absent l fun h' => by
        obtain ⟨b, k, hk, hb⟩ := fanGate_mem.1 (hl _ h')
        have := (H.inj _ _ _ _ (by omega) (by omega) hb).2
        omega
      have := a5 i h a
      change modesUse s(c a i, c a (i + 1)) Y₁ ≠ 0 ↔ modesUse s(c a i, c a (i + 1)) Z₁ ≠ 0 at this
      rw [e1, ← e2, out Y₂ b1.sub, out Z₂ fun v => (z2.mem v).1, zero_add, add_zero, this]
    · have out : ∀ l, (∀ v ∈ l, v ∈ fanGateBlock c 0 j) → modesUse s(c a i, c a (i + 1)) l = 0 := fun l hl => fanTwoGates_absent l fun h' => by
        obtain ⟨b, k, hk, hb⟩ := fanGate_mem.1 (hl _ h')
        have := (H.inj _ _ _ _ (by omega) (by omega) hb).2
        omega
      have := b5 (n - 1 - (i - (j + 1))) (by omega) a
      have e : oppositeEdge (fun a k => c a (j + 1 + (n - k))) (some a, n - 1 - (i - (j + 1))) = s(c a i, c a (i + 1)) := by
        show s(c a (j + 1 + (n - (n - 1 - (i - (j + 1))))), c a (j + 1 + (n - (n - 1 - (i - (j + 1)) + 1)))) = _
        rw [Sym2.eq_swap, show j + 1 + (n - (n - 1 - (i - (j + 1)))) = i + 1 by omega, show j + 1 + (n - (n - 1 - (i - (j + 1)) + 1)) = i by omega]
      unfold longRungsUse at this
      rw [e] at this
      rw [e1, ← e2, out Y₁ a1.sub, out Z₁ fun v => (z1.mem v).1, zero_add, add_zero, this]
  · have hL : ∀ a b, BranchLink G (fanGateBlock c 0 j) a b → 0 ≤ w s(a, b) := fun a b h => hw a b ⟨h.1, subL h.2.1, subL h.2.2⟩
    have hR : ∀ a b, BranchLink G (fanGateBlock c (j + 1) n) a b → 0 ≤ w s(a, b) := fun a b h => hw a b ⟨h.1, subR h.2.1, subR h.2.2⟩
    have k1 := a4 w hL
    have k2 := b4 w hR
    have k3 := fanTwoGates_nonneg hL y₁ a3.chain
    have k4 := fanTwoGates_nonneg hR y₂ b3.chain
    have k5 := z4 w
    have k6 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ m by exact_mod_cast z3) (hw _ _ (H.side (!f) hj))
    change 2 * rungsSide c w (!f) j ≤ (m : ℝ) * rungsSide c w (!f) j at k6
    have k7 : w s(c false j, c false (j + 1)) + w s(c true j, c true (j + 1)) = rungsSide c w f j + rungsSide c w (!f) j := by
      cases f
      · rfl
      · exact add_comm _ _
    rw [r2, qw, ← p2, ← k5]
    linarith

/-- **Any set of gaps.** -/
theorem fanTwoGates_all (H : RungsLadder G B K c) {g : V} (f : ℕ → Bool) (O : Finset ℕ) : O ⊆ Finset.range K → ∀ P : List V, ModesTour G B g g P → (∀ j ∈ O, longRungsUse c P (some (f j), j) = 0) →
    ∃ Q, ModesTour G B g g Q ∧ (∀ j ∈ O, ∀ a, longRungsUse c Q (some a, j) ≠ 0) ∧ (∀ i < K, i ∉ O → ∀ a, longRungsUse c Q (some a, i) ≠ 0 ↔ longRungsUse c P (some a, i) ≠ 0) ∧
      ∀ w : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w Q + ∑ j ∈ O, rungsSide c w (!(f j)) j ≤ walkWeight w P + ∑ j ∈ O, rungsSide c w (f j) j := by
  induction O using Finset.induction_on with
  | empty => exact fun _ P hP _ => ⟨P, hP, by simp, fun _ _ _ _ => Iff.rfl, fun w _ => by simp⟩
  | insert j O hjO ih =>
    intro hO P hP h
    have hj := Finset.mem_range.1 (hO (Finset.mem_insert_self j O))
    obtain ⟨P₁, a1, a2, a3, a4⟩ := fanTwoGates_step H hj (f j) hP (h j (Finset.mem_insert_self j O))
    obtain ⟨Q, b1, b2, b3, b4⟩ := ih (fun i hi => hO (Finset.mem_insert_of_mem hi)) P₁ a1 fun i hi => by
      by_contra h'
      exact (a3 i (Finset.mem_range.1 (hO (Finset.mem_insert_of_mem hi))) (fun e => hjO (e ▸ hi)) _).1 h' (h i (Finset.mem_insert_of_mem hi))
    refine ⟨Q, b1, fun i hi a => ?_, fun i hi hi' a => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact (b3 i hj hjO a).2 (a2 a)
      · exact b2 i hi a
    · rw [Finset.mem_insert, not_or] at hi'
      exact (b3 i hi hi'.2 a).trans (a3 i hi hi'.1 a)
    · rw [Finset.sum_insert hjO, Finset.sum_insert hjO]
      linarith [a4 w hw, b4 w hw]

/-- **Two round trips that share no side link at the gaps in `O`** give a round trip that uses both links at all these gaps and costs at most their mean. -/
theorem fanTwoGates_mix (H : RungsLadder G B K c) {g : V} {P Z : List V} (hP : ModesTour G B g g P) (hZ : ModesTour G B g g Z) {O : Finset ℕ} (hO : O ⊆ Finset.range K)
    (h : ∀ j ∈ O, ¬ ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c Z (some a, j) ≠ 0) {w : Sym2 V → ℝ} (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) :
    ∃ Q, ModesTour G B g g Q ∧ (∀ j ∈ O, ∀ a, longRungsUse c Q (some a, j) ≠ 0) ∧ 2 * walkWeight w Q ≤ walkWeight w P + walkWeight w Z := by
  classical
  let f : ℕ → Bool := fun j => if longRungsUse c P (some false, j) = 0 then false else true
  have hf : ∀ j ∈ O, longRungsUse c P (some (f j), j) = 0 ∧ longRungsUse c Z (some (!(f j)), j) = 0 := fun j hj => by
    have hjK := Finset.mem_range.1 (hO hj)
    have h := h j hj
    push Not at h
    obtain ⟨a, ha⟩ := longRungs_gap H hP hjK
    obtain ⟨b, hb⟩ := longRungs_gap H hZ hjK
    by_cases h0 : longRungsUse c P (some false, j) = 0
    · have e : f j = false := ite_eq_left h0
      rw [e]
      cases a
      · exact absurd h0 ha
      · exact ⟨h0, h true ha⟩
    · have e : f j = true := ite_eq_right h0
      rw [e]
      have h1 := h false h0
      cases b
      · exact absurd h1 hb
      · exact ⟨by_contra fun h' => hb (h true h'), h1⟩
  obtain ⟨Q₁, a1, a2, -, a3⟩ := fanTwoGates_all H f O hO P hP fun j hj => (hf j hj).1
  obtain ⟨Q₂, b1, b2, -, b3⟩ := fanTwoGates_all H (fun j => !(f j)) O hO Z hZ fun j hj => (hf j hj).2
  have a3 := a3 w hw
  have b3 := b3 w hw
  simp only [Bool.not_not] at b3
  rcases le_total (walkWeight w Q₁) (walkWeight w Q₂) with h' | h'
  · exact ⟨Q₁, a1, a2, by linarith⟩
  · exact ⟨Q₂, b1, b2, by linarith⟩

end Both

/-! ## The gain on round trips, for every ladder -/

section Round

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- The shorter side link of the gap `j`, by lower ends. -/
def fanTwoGatesMin (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (j : ℕ) : ℝ := min (rungsSide c lo false j) (rungsSide c lo true j)

omit [DecidableEq V] in
/-- It is at most each of the two. -/
theorem fanTwoGates_min_le (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (j : ℕ) : fanTwoGatesMin c lo j ≤ rungsSide c lo a j := by
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- **Gaps at which two walks share a side link gain**, on whichever side it lies. -/
theorem fanTwoGates_share (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hw : ChordsOk G B lo θ w) {P Z : List V} (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) {F : Finset ℕ} (hF : F ⊆ Finset.range K)
    (h : ∀ j ∈ F, ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c Z (some a, j) ≠ 0) :
    walkWeight w P + θ * walkWeight lo Z + (θ - 1) / 2 * ∑ j ∈ F, fanTwoGatesMin c lo j ≤ θ * walkWeight lo P + θ * walkWeight w Z := by
  classical
  set p : ℕ → Prop := fun j => longRungsUse c P (some false, j) ≠ 0 ∧ longRungsUse c Z (some false, j) ≠ 0 with hp
  have a1 := fanLadders_both H hθ hw hP hZ false (F := F.filter p) ((Finset.filter_subset _ _).trans hF) (fun j hj => (Finset.mem_filter.1 hj).2.1) fun j hj => (Finset.mem_filter.1 hj).2.2
  have key : ∀ j ∈ F.filter fun j => ¬ p j, longRungsUse c P (some true, j) ≠ 0 ∧ longRungsUse c Z (some true, j) ≠ 0 := fun j hj => by
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    obtain ⟨a, ha⟩ := h j hj1
    cases a
    · exact absurd ha hj2
    · exact ha
  have a2 := fanLadders_both H hθ hw hP hZ true (F := F.filter fun j => ¬ p j) ((Finset.filter_subset _ _).trans hF) (fun j hj => (key j hj).1) fun j hj => (key j hj).2
  have a3 := Finset.sum_filter_add_sum_filter_not F p fun j => fanTwoGatesMin c lo j
  have a4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ F.filter p) => fanTwoGates_min_le c lo false j) (sub_nonneg.2 hθ)
  have a5 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ F.filter fun j => ¬ p j) => fanTwoGates_min_le c lo true j) (sub_nonneg.2 hθ)
  rw [← a3]
  linarith

/-- **Round trips in any ladder: one fixed walk gains `1/12` of all shorter side links together.**  Nothing is asked of the rungs, of the side links, of the side that is short, or of the number of columns. -/
theorem fanTwoGates_round [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) :
    ∃ Q, ModesTour G B g g Q ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g g Z → walkWeight w Q + (∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) / 12 ≤ θ * walkWeight w Z := by
  classical
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have hmin0 : ∀ j ∈ Finset.range K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))).le (hlo _ _ (H.side true (Finset.mem_range.1 hj))).le
  have hM0 : 0 ≤ M := Finset.sum_nonneg hmin0
  have hT : ∃ l, ModesTour G B g g l := by
    obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
    exact fanGate_tour H a a hi hi
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  have low : ∀ {w Z}, ChordsOk G B lo θ w → ModesTour G B g g Z → walkWeight lo Z ≤ walkWeight w Z := fun hw hZ => by simpa using walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) _ hZ.chain
  have up : ∀ {w Z}, ChordsOk G B lo θ w → ModesTour G B g g Z → walkWeight w Z ≤ θ * walkWeight lo Z := fun hw hZ => walkWeight_le_mul (fun a b h => (hw a b h).2) _ hZ.chain
  let sh : List V → ℕ → Prop := fun Z j => ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c Z (some a, j) ≠ 0
  by_cases hex : ∃ Z, ModesTour G B g g Z ∧ walkWeight lo Z ≤ walkWeight lo P + M / 12 ∧ M / 2 ≤ ∑ j ∈ (Finset.range K).filter fun j => ¬ sh Z j, fanTwoGatesMin c lo j
  · obtain ⟨Z₀, hZ₀, z1, z2⟩ := hex
    obtain ⟨Q, q1, q2, q3⟩ := fanTwoGates_mix H hP hZ₀ (O := (Finset.range K).filter fun j => ¬ sh Z₀ j) (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2) fun a b h => (hlo a b h).le
    refine ⟨Q, q1, fun w hw Z hZ => ?_⟩
    have a1 := fanTwoGates_share H (by linarith) hw q1 hZ (F := (Finset.range K).filter fun j => ¬ sh Z₀ j) (Finset.filter_subset _ _) fun j hj => by
      obtain ⟨a, ha⟩ := longRungs_gap H hZ (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
      exact ⟨a, q2 j hj a, ha⟩
    have a2 := mul_le_mul (show (1 : ℝ) / 3 ≤ (θ - 1) / 2 by linarith) z2 (by linarith) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (show walkWeight lo Q ≤ walkWeight lo Z + M / 24 by linarith [hmin Z hZ]) (by linarith : 0 ≤ θ)
    have a4 := mul_le_mul_of_nonneg_right h2 hM0
    linarith
  · push Not at hex
    refine ⟨P, hP, fun w hw Z hZ => ?_⟩
    have b1 := mul_le_mul_of_nonneg_left (low hw hZ) (by linarith : 0 ≤ θ)
    rcases le_or_gt (walkWeight lo Z) (walkWeight lo P + M / 12) with h | h
    · have a0 := hex Z hZ h
      have a1 := fanTwoGates_share H (by linarith) hw hP hZ (F := (Finset.range K).filter fun j => sh Z j) (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2
      have a2 := Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun j => sh Z j) fun j => fanTwoGatesMin c lo j
      have a3 := mul_le_mul (show (1 : ℝ) / 3 ≤ (θ - 1) / 2 by linarith) (show M / 2 ≤ ∑ j ∈ (Finset.range K).filter fun j => sh Z j, fanTwoGatesMin c lo j by linarith) (by linarith) (by linarith)
      have a4 := mul_le_mul_of_nonneg_left (hmin Z hZ) (by linarith : 0 ≤ θ)
      linarith
    · have a1 := up hw hP
      have a2 := mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ θ)
      have a3 := mul_le_mul_of_nonneg_right h1 hM0
      linarith

/-- **Walks between two nodes with a light way between them**: one fixed walk gains `1/24` of all shorter side links together. -/
theorem fanTwoGates_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {l : List V} (hl : LooksWay G B g e l)
    (hl' : 200 * walkWeight lo l ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) :
    ∃ Q, ModesTour G B g e Q ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w Q + (∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) / 24 ≤ θ * walkWeight w Z := by
  obtain ⟨Q, q1, q2⟩ := fanTwoGates_round H h1 h2 hlo (hl.sub g (List.mem_of_mem_head? hl.head))
  obtain ⟨T, t1, t2, t3⟩ := longRungs_glue (looks_way q1) hl
  refine ⟨T, t1.tour fun v hv => (t3 v).2 (Or.inl ((q1.mem v).2 hv)), fun w hw Z hZ => ?_⟩
  obtain ⟨Z', z1, z2, z3⟩ := longRungs_glue (looks_way hZ) (ladders_reverse hl)
  have a1 := q2 w hw Z' (z1.tour fun v hv => (z3 v).2 (Or.inl ((hZ.mem v).2 hv)))
  have a2 : walkWeight w l ≤ θ * walkWeight lo l := walkWeight_le_mul (fun a b h => (hw a b h).2) _ hl.chain
  have a0 := fanLadders_nonneg hlo hl.chain
  have a3 := mul_le_mul_of_nonneg_right h2 a0
  have a4 := mul_le_mul_of_nonneg_right h2 (fanTwoGates_nonneg (fun a b h => (hlo a b h).le.trans (hw a b h).1) l hl.chain)
  rw [z2, looks_reverse, mul_add] at a1
  rw [t2]
  linarith

end Round

/-! ## One gap that matters, with the ends on different sides of it -/

section Apart

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- A walk between the two sides of a gap that uses only one link of it splits into a walk through each part. -/
theorem fanTwoGates_cross (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (f : Bool) {g e : V} (hg : g ∈ fanGateBlock c 0 j) (he : e ∈ fanGateBlock c (j + 1) (K - (j + 1))) {Z : List V} (hZ : ModesTour G B g e Z)
    (h0 : longRungsUse c Z (some f, j) = 0) :
    ∃ Z₁ Z₂, ∃ n : ℕ, ModesTour G (fanGateBlock c 0 j) g (c (!f) j) Z₁ ∧ ModesTour G (fanGateBlock c (j + 1) (K - (j + 1))) (c (!f) (j + 1)) e Z₂ ∧ 1 ≤ n ∧
      ∀ w, walkWeight w Z₁ + walkWeight w Z₂ + (n : ℝ) * rungsSide c w (!f) j = walkWeight w Z := by
  have disj : ∀ {y}, y ∈ fanGateBlock c 0 j → y ∈ fanGateBlock c (j + 1) (K - (j + 1)) → False := fun {y} h1 h2 => by
    obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 h1
    obtain ⟨b, k, hk, h⟩ := fanGate_mem.1 h2
    have := (H.inj _ _ _ _ (by omega) (by omega) h).2
    omega
  have hR := ladders_reverse (looks_way hZ)
  have wR : ∀ w, walkWeight w Z.reverse = walkWeight w Z := fun w => looks_reverse w Z
  have uR : modesUse s(c f j, c f (j + 1)) Z.reverse = 0 := by
    have : modesUse s(c f j, c f (j + 1)) Z.reverse = modesUse s(c f j, c f (j + 1)) Z := by exact_mod_cast (fanTwoGates_use _ Z.reverse).symm.trans ((wR _).trans (fanTwoGates_use _ Z))
    exact this.trans h0
  have mR : ∀ v ∈ B, v ∈ Z.reverse := fun v hv => List.mem_reverse.2 ((hZ.mem v).2 hv)
  generalize Z.reverse = L at hR wR uR mR
  cases L with
  | nil => exact absurd hR.head (by simp)
  | cons x l =>
    obtain rfl : x = e := by simpa using hR.head
    obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := (fanGate_split H hj f hg l x hR.chain hR.last uR).2 he
    refine ⟨_, _, _, (ladders_reverse a1).tour fun v hv => ?_, (ladders_reverse a2).tour fun v hv => ?_, a4, fun w => ?_⟩
    · exact List.mem_reverse.2 ((a3 v (mR v (fanGate_sub H (by omega) hv))).resolve_right fun h => disj hv (a2.sub v h))
    · exact List.mem_reverse.2 ((a3 v (mR v (fanGate_sub H (by omega) hv))).resolve_left fun h => disj (a1.sub v h) hv)
    · rw [looks_reverse, looks_reverse, ← wR]; exact a5 w

/-- **The gain at one gap with the ends on different sides of it.**  The other links of the short side are light.  The robot follows the walk that crosses on the long side.  At the gap it sees the long link: if it is cheap, it goes on; if not, it goes to
the short side and follows the walk that crosses there.  This change costs nothing against the second walk (`fanTwoGates_open`). -/
theorem fanTwoGates_apart_ico [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i₀ k₀ : ℕ} (hj : j < K) (hi : i₀ ≤ j) (hk : j < k₀) (hkK : k₀ ≤ K)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) (hA : 1000 * ∑ i ∈ Finset.Ico i₀ j, rungsSide c lo false i ≤ rungsSide c lo false j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w (W w) + rungsSide c lo false j / 100 ≤ θ * walkWeight w Z := by
  classical
  have hθ0 : 0 ≤ θ := by linarith
  set a := rungsSide c lo false j with ha
  set b := rungsSide c lo true j with hb
  have ha0 : 0 < a := hlo _ _ (H.side false hj)
  have low : ∀ {w Z}, ChordsOk G B lo θ w → ModesTour G B (c false i₀) (c false k₀) Z → walkWeight lo Z ≤ walkWeight w Z := fun hw hZ => by simpa using walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) _ hZ.chain
  have up : ∀ {w p q Z}, ChordsOk G B lo θ w → LooksWay G B p q Z → walkWeight w Z ≤ θ * walkWeight lo Z := fun hw hZ => walkWeight_le_mul (fun a b h => (hw a b h).2) _ hZ.chain
  obtain ⟨O, hO, hmin⟩ := chords_shortest (fanGate_tour H false false (hi.trans hj.le) hkK) hlo
  by_cases hex : ∃ Z, ModesTour G B (c false i₀) (c false k₀) Z ∧ walkWeight lo Z ≤ walkWeight lo O + a / 100 ∧ ∀ f, longRungsUse c O (some f, j) ≠ 0 → longRungsUse c Z (some f, j) = 0
  swap
  · -- every good offline walk shares a link of the gap with the best walk
    push Not at hex
    refine ⟨fun _ => O, modes_online_const _, fun _ => hO, fun w hw Z hZ => ?_⟩
    have b1 := mul_le_mul_of_nonneg_left (low hw hZ) hθ0
    rcases le_or_gt (walkWeight lo Z) (walkWeight lo O + a / 100) with h | h
    · obtain ⟨f, f1, f2⟩ := hex Z hZ h
      have a1 := fanLadders_both H (by linarith) hw hO hZ f (F := {j}) (by simpa using hj) (by simpa using f1) (by simpa using f2)
      rw [Finset.sum_singleton] at a1
      have a2 : a ≤ rungsSide c lo f j := by cases f; exacts [le_rfl, hab]
      have a3 := mul_le_mul (show (2 : ℝ) / 3 ≤ θ - 1 by linarith) a2 ha0.le (by linarith)
      have a4 := mul_le_mul_of_nonneg_left (hmin Z hZ) hθ0
      linarith
    · have a1 := up hw (looks_way hO)
      have a2 := mul_le_mul_of_nonneg_left h.le hθ0
      have a3 := mul_le_mul_of_nonneg_right h1 ha0.le
      linarith
  -- a walk `P` that crosses on the short side only, and a walk `Q` that crosses on the long side only
  obtain ⟨Z, hZ, z1, z2⟩ := hex
  obtain ⟨P, Q, hP, hQ, pO, qO, p0, q0⟩ : ∃ P Q, ModesTour G B (c false i₀) (c false k₀) P ∧ ModesTour G B (c false i₀) (c false k₀) Q ∧ walkWeight lo P ≤ walkWeight lo O + a / 100 ∧ walkWeight lo Q ≤ walkWeight lo O + a / 100 ∧
      longRungsUse c P (some true, j) = 0 ∧ longRungsUse c Q (some false, j) = 0 := by
    obtain ⟨f, hf⟩ := longRungs_gap H hZ hj
    have hf' : longRungsUse c O (some f, j) = 0 := by_contra fun h => hf (z2 f h)
    obtain ⟨f', hf''⟩ := longRungs_gap H hO hj
    cases f <;> cases f'
    · exact absurd hf' hf''
    · exact ⟨Z, O, hZ, hO, z1, by linarith, z2 true hf'', hf'⟩
    · exact ⟨O, Z, hO, hZ, by linarith, z1, hf', z2 false hf''⟩
    · exact absurd hf' hf''
  set n := K - (j + 1) with hn
  have HL : RungsLadder G (fanGateBlock c 0 j) j c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := j) (by omega)
  have subL : fanGateBlock c 0 j ⊆ B := fanGate_sub H (by omega)
  have subR : fanGateBlock c (j + 1) n ⊆ B := fanGate_sub H (by omega)
  have hg := HL.node false hi
  have he : c false k₀ ∈ fanGateBlock c (j + 1) n := fanGate_mem.2 ⟨false, k₀ - (j + 1), by omega, by rw [show j + 1 + (k₀ - (j + 1)) = k₀ by omega]⟩
  obtain ⟨P₁, P₂, m, r1, r2, r3, r4⟩ := fanTwoGates_cross H hj true hg he hP p0
  obtain ⟨Q₁, Q₂, m', s1, s2, s3, s4⟩ := fanTwoGates_cross H hj false hg he hQ q0
  simp only [Bool.not_true, Bool.not_false] at r1 r2 r4 s1 s2 s4
  have r5 := r4 lo
  have s5 := s4 lo
  have r6 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m by exact_mod_cast r3) ha0.le
  have s6 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m' by exact_mod_cast s3) (ha0.le.trans hab)
  set A := ∑ i ∈ Finset.Ico i₀ j, rungsSide c lo false i with hAdef
  obtain ⟨h, t1, -, t2, -⟩ := fanLadders_leg HL false hi le_rfl
  have hub : walkWeight lo h ≤ A := (t2 lo).le
  obtain ⟨X, x1, x2, x3⟩ := longRungs_glue (looks_way r1) (ladders_reverse t1)
  obtain ⟨Y, y, y1, y2, y3, y4, -⟩ := fanTwoGates_open j HL (x1.tour fun v hv => (x3 v).2 (Or.inl ((r1.mem v).2 hv)))
  have y5 := y4 lo fun x y h' => (hlo x y ⟨h'.1, subL h'.2.1, subL h'.2.2⟩).le
  rw [x2, looks_reverse] at y5
  have cov : ∀ v ∈ B, v ∈ fanGateBlock c 0 j ∨ v ∈ fanGateBlock c (j + 1) n := fun v hv => by
    obtain ⟨f, i, hi, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inr (fanGate_mem.2 ⟨f, i - (j + 1), by omega, by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩)
    · exact Or.inl (HL.node f h)
  -- the way of `Q` to the gap is about the best one, so going down after it is paid by `P`
  have key : walkWeight lo Q₁ + walkWeight lo y ≤ walkWeight lo P₁ + 2 * A + a / 100 := by
    obtain ⟨T₁, u1, u2, u3⟩ := longRungs_glue (fanGate_lift subL t1) (ladders_reverse (fanGate_lift subL y1))
    obtain ⟨T₂, u4, u5, u6⟩ := longRungs_glue u1 (rungs_pair (H.side true hj))
    obtain ⟨T₃, u7, u8, u9⟩ := longRungs_glue u4 (fanGate_lift subR (looks_way s2))
    have := hmin T₃ (u7.tour fun v hv => by
      rw [u9, u6, u3]
      rcases cov v hv with h' | h'
      · exact Or.inl (Or.inl (Or.inr (List.mem_reverse.2 (y2 v h'))))
      · exact Or.inr ((s2.mem v).2 h'))
    rw [u8, u5, u2, looks_reverse, rungs_pair_weight] at this
    change _ ≤ walkWeight lo h + walkWeight lo Y + b + walkWeight lo Q₂ at this
    linarith
  -- the two ways on
  have q1L := fanGate_lift subL (looks_way s1)
  obtain ⟨T, v1, v2, v3⟩ := longRungs_glue (rungs_pair (H.side true hj)) (fanGate_lift subR (looks_way s2))
  obtain ⟨S₁, w1, w2, w3⟩ := longRungs_glue (fanGate_lift subL y3) (rungs_pair (H.side false hj))
  obtain ⟨S, w4, w5, w6⟩ := longRungs_glue w1 (fanGate_lift subR (looks_way r2))
  obtain ⟨W, o1, o2, o3⟩ := looks_step (e := c false k₀) q1L (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ ((rungsSide c w true j ≤ 4 / 3 * b ∧ walkWeight w L = walkWeight w Q₁ + (rungsSide c w true j + walkWeight w Q₂)) ∨
      (4 / 3 * b < rungsSide c w true j ∧ walkWeight w L = walkWeight w Q₁ + (walkWeight w y + rungsSide c w false j + walkWeight w P₂)))) fun ν => by
    have seen : ∀ w, chordsSeen Q₁ (fun _ => 0) w = ν → ν s(c true j, c true (j + 1)) = rungsSide c w true j := fun w hw => by
      rw [← hw]; exact looks_seen (x := c true j) (List.mem_of_getLast? q1L.last) (by simp)
    by_cases hν : ν s(c true j, c true (j + 1)) ≤ 4 / 3 * b
    · refine ⟨fun _ => T, modes_online_const _, fun _ => v1, fun w hw => ⟨fun v hv => ?_, Or.inl ⟨seen w hw ▸ hν, ?_⟩⟩⟩
      · rw [looks_glue_mem q1L.last v1.head, v3]
        rcases cov v hv with h' | h'
        · exact Or.inl ((s1.mem v).2 h')
        · exact Or.inr (Or.inr ((s2.mem v).2 h'))
      · rw [looks_glue_weight w q1L.last v1.head, v2, rungs_pair_weight]; rfl
    · refine ⟨fun _ => S, modes_online_const _, fun _ => w4, fun w hw => ⟨fun v hv => ?_, Or.inr ⟨seen w hw ▸ not_le.1 hν, ?_⟩⟩⟩
      · rw [looks_glue_mem q1L.last w4.head, w6]
        rcases cov v hv with h' | h'
        · exact Or.inl ((s1.mem v).2 h')
        · exact Or.inr (Or.inr ((r2.mem v).2 h'))
      · rw [looks_glue_weight w q1L.last w4.head, w5, w2, rungs_pair_weight]; rfl
  refine ⟨W, o1, fun w => (o2 w).tour (o3 w).1, fun w hw Z hZ => ?_⟩
  have c1 := up hw q1L
  have c2 := up hw (fanGate_lift subR (looks_way s2))
  have c3 := up hw (fanGate_lift subL y3)
  have c4 := up hw (fanGate_lift subR (looks_way r2))
  have d0 := hmin Z hZ
  rcases (o3 w).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- the long link is cheap
    have f1 := mul_le_mul_of_nonneg_left (show walkWeight lo Q₁ + walkWeight lo Q₂ + b ≤ walkWeight w Z + a / 100 by linarith [low hw hZ]) hθ0
    have f2 := mul_le_mul_of_nonneg_right h1 (ha0.le.trans hab)
    have f3 := mul_le_mul_of_nonneg_right h2 ha0.le
    rw [e2]
    linarith
  · -- the long link is dear
    have pay : ∀ f, longRungsUse c Z (some f, j) ≠ 0 → walkWeight lo O + (rungsSide c w f j - rungsSide c lo f j) ≤ walkWeight w Z := fun f hf => by
      have g1 := fanGate_uses (ψ := fun E => 1 * w E + (-1) * lo E) (fun x y h => by linarith [(hw x y h).1]) (oppositeEdge c (some f, j)) Z hZ.chain
      rw [fanLadders_lin] at g1
      have g2 : (1 : ℝ) ≤ modesUse (oppositeEdge c (some f, j)) Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf
      have g3 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ 1 * w (oppositeEdge c (some f, j)) + (-1) * lo (oppositeEdge c (some f, j)) from by
        have := (hw _ _ (H.side f hj)).1
        change lo (oppositeEdge c (some f, j)) ≤ w (oppositeEdge c (some f, j)) at this
        linarith)
      have g4 : w (oppositeEdge c (some f, j)) = rungsSide c w f j := rfl
      have g5 : lo (oppositeEdge c (some f, j)) = rungsSide c lo f j := rfl
      rw [g4, g5] at g1 g3
      linarith
    obtain ⟨-, g1, g2⟩ := (H.ok hlo hw).1 false j hj
    have g1 : a ≤ rungsSide c w false j := g1
    have g2 : rungsSide c w false j ≤ θ * a := g2
    have f1 := mul_le_mul_of_nonneg_left (show walkWeight lo Q₁ + walkWeight lo y + walkWeight lo P₂ + a ≤ walkWeight lo O + (2 * A + a / 50) by linarith) hθ0
    have f2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * A + a / 50 from add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun i hi => (hlo _ _ (H.side false ((Finset.mem_Ico.1 hi).2.trans hj))).le)) (by linarith))
    have f3 := mul_le_mul_of_nonneg_right h1 ha0.le
    rw [e2]
    obtain ⟨f, hf⟩ := longRungs_gap H hZ hj
    have g3 := mul_le_mul_of_nonneg_left (pay f hf) hθ0
    cases f
    · have f4 := mul_le_mul_of_nonneg_right h1 (ha0.le.trans g1)
      change θ * (walkWeight lo O + (rungsSide c w false j - a)) ≤ _ at g3
      linarith
    · change θ * (walkWeight lo O + (rungsSide c w true j - b)) ≤ _ at g3
      have f4 := mul_le_mul_of_nonneg_left (show a / 3 ≤ rungsSide c w true j - b by linarith) hθ0
      linarith

/-- **The gain at one gap with the ends on different sides of it**: `fanTwoGates_apart_ico` for a hypothesis `hA` over all other short links; these include the links between the start and the gap. -/
theorem fanTwoGates_apart [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i₀ k₀ : ℕ} (hj : j < K) (hi : i₀ ≤ j) (hk : j < k₀) (hkK : k₀ ≤ K)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) (hA : 1000 * ∑ i ∈ (Finset.range K).erase j, rungsSide c lo false i ≤ rungsSide c lo false j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w (W w) + rungsSide c lo false j / 100 ≤ θ * walkWeight w Z :=
  fanTwoGates_apart_ico H h1 h2 hlo hj hi hk hkK hab ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi' => by rw [Finset.mem_Ico] at hi'; exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩)
    fun i hi' _ => (hlo _ _ (H.side false (Finset.mem_range.1 (Finset.mem_erase.1 hi').2))).le) (by norm_num : (0:ℝ) ≤ 1000)).trans hA)

end Apart

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **Ladders with any number of gaps that matter.**  The side `false` is together at most `100` times as long as the shorter side links of all gaps together, and there is a way from `g` to `e` of at most `1/200` of them.  Nothing is asked of the rungs,
of the long links, of the quotients in single gaps, or of the number of columns. -/
def FanTwoGates (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (l : List V), 0 < K ∧ RungsLadder G B K c ∧ ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 100 * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ∧
    LooksWay G B g e l ∧ 200 * walkWeight lo l ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j

/-- **Ladders with one gap that matters and the ends on different sides of it.**  At the gap `j` the link on the side `false` is at most as long as the other one, by any factor; the other links of the side `false` together have at most `1/1000` of its
lower weight; `g` and `e` lie on the side `false`, one on the left and one on the right of the gap. -/
def FanTwoGatesApart (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (j i k : ℕ), RungsLadder G B K c ∧ j < K ∧ i ≤ j ∧ j < k ∧ k ≤ K ∧ rungsSide c lo false j ≤ rungsSide c lo true j ∧
    1000 * ∑ i ∈ (Finset.range K).erase j, rungsSide c lo false i ≤ rungsSide c lo false j ∧ ((g = c false i ∧ e = c false k) ∨ (g = c false k ∧ e = c false i))

/-- **From a gain to a ratio.**  If the short side is light against the best walk, `FanLaddersAny.plan` is used; if not, the gain is a fixed part of the cost. -/
theorem fanTwoGates_finish [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 2400 * γ) {W : (Sym2 V → ℝ) → List V} (w1 : ModesOnline W) (w2 : ∀ w, ModesTour G B g e (W w))
    (w3 : ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + γ ≤ θ * walkWeight w Z) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 31) W := by
  by_cases hL : ∀ Q, ModesTour G B g e Q → 10000000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo Q
  · exact FanLaddersAny.plan ⟨K, c, Finset.range K, H, subset_rfl, fun j hj h => absurd (Finset.mem_range.2 hj) h, hL⟩ hg he h1 h2 hlo
  push Not at hL
  obtain ⟨Q, hQ, hL⟩ := hL
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  have a1 := w3 w hw Z hZ
  have a2 := w3 w hw Q hQ
  have a3 : walkWeight w Q ≤ θ * walkWeight lo Q := walkWeight_le_mul (fun u v h => (hw u v h).2) Q hQ.chain
  have q0 := fanLadders_nonneg hlo hQ.chain
  have z0 : 0 ≤ walkWeight w Z := fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain
  have hQa : walkWeight lo Q ≤ 24000000000000000 * γ := by linarith
  rcases le_total (walkWeight w Z) (4 * walkWeight lo Q) with h | h
  · linarith
  · have b3 := mul_le_mul_of_nonneg_right h1 z0
    have b4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ θ)
    have c1 := mul_le_mul_of_nonneg_right h2 q0
    have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ θ)
    linarith

/-- **A plan with ratio `θ - 10⁻³¹`** for any number of gaps that matter. -/
theorem FanTwoGates.plan [Fintype V] [DecidableEq V] (h : FanTwoGates G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 31) W := by
  obtain ⟨K, c, l, hK, H, hA, hl, hl'⟩ := h
  obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo hl hl'
  have hM : 0 < ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j :=
    Finset.sum_pos (fun j hj => lt_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))) (hlo _ _ (H.side true (Finset.mem_range.1 hj)))) ⟨0, Finset.mem_range.2 hK⟩
  exact fanTwoGates_finish H h1 h2 hlo (hl.sub g (List.mem_of_mem_head? hl.head)) (hl.sub e (List.mem_of_getLast? hl.last)) (by linarith : 0 < (∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) / 24) (by linarith)
    (modes_online_const Q) (fun _ => q1) q2

/-- A ladder that is read from right to left has the same side links. -/
theorem fanTwoGates_turned (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (a : Bool) {j : ℕ} (hj : j < K) : rungsSide (fun a i => c a (K - i)) w a (K - 1 - j) = rungsSide c w a j ∧
    ∑ i ∈ (Finset.range K).erase (K - 1 - j), rungsSide (fun a i => c a (K - i)) w a i = ∑ i ∈ (Finset.range K).erase j, rungsSide c w a i := by
  have e : ∀ i < K, rungsSide (fun a i => c a (K - i)) w a (K - 1 - i) = rungsSide c w a i := fun i hi => by
    simp only [rungsSide]
    rw [Sym2.eq_swap, show K - (K - 1 - i + 1) = i by omega, show K - (K - 1 - i) = i + 1 by omega]
  refine ⟨e j hj, ?_⟩
  have a1 := Finset.sum_erase_add (Finset.range K) (fun i => rungsSide c w a i) (Finset.mem_range.2 hj)
  have a2 := Finset.sum_erase_add (Finset.range K) (fun i => rungsSide (fun a i => c a (K - i)) w a i) (Finset.mem_range.2 (show K - 1 - j < K by omega))
  have a3 := Finset.sum_range_reflect (fun i => rungsSide (fun a i => c a (K - i)) w a i) K
  have a4 : ∑ i ∈ Finset.range K, rungsSide (fun a i => c a (K - i)) w a (K - 1 - i) = ∑ i ∈ Finset.range K, rungsSide c w a i := Finset.sum_congr rfl fun i hi => e i (Finset.mem_range.1 hi)
  have a5 := e j hj
  linarith

/-- **A plan with ratio `θ - 10⁻³¹`** for one gap that matters with the ends on different sides of it. -/
theorem FanTwoGatesApart.plan [Fintype V] [DecidableEq V] (h : FanTwoGatesApart G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 31) W := by
  have main : ∀ {K : ℕ} {c : Bool → ℕ → V} {j i k : ℕ}, RungsLadder G B K c → j < K → i ≤ j → j < k → k ≤ K → rungsSide c lo false j ≤ rungsSide c lo true j →
      1000 * ∑ i ∈ (Finset.range K).erase j, rungsSide c lo false i ≤ rungsSide c lo false j → ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c false i) (c false k) (θ - 1 / 10 ^ 31) W := fun {K c j i k} H hj hi hk hkK hab hA => by
    obtain ⟨W, w1, w2, w3⟩ := fanTwoGates_apart H h1 h2 hlo hj hi hk hkK hab hA
    have e2 := Finset.sum_erase_add (Finset.range K) (fun i => rungsSide c lo false i) (Finset.mem_range.2 hj)
    have ha0 : 0 < rungsSide c lo false j := hlo _ _ (H.side false hj)
    exact fanTwoGates_finish H h1 h2 hlo (H.node false (hi.trans hj.le)) (H.node false hkK) (by linarith : 0 < rungsSide c lo false j / 100) (by linarith) w1 w2 w3
  obtain ⟨K, c, j, i, k, H, hj, hi, hk, hkK, hab, hA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact main H hj hi hk hkK hab hA
  · have t1 := fun a => fanTwoGates_turned c lo a hj
    have := main H.turn (j := K - 1 - j) (i := K - k) (k := K - i) (by omega) (by omega) (by omega) (by omega) (by rw [(t1 false).1, (t1 true).1]; exact hab) (by rw [(t1 false).1, (t1 false).2]; exact hA)
    simp only [show K - (K - k) = k by omega, show K - (K - i) = i by omega] at this
    exact this

/-- **The ratio on both classes**, with one algorithm: at most `min(ϑ, 2) - 10⁻³¹` for `5/3 ≤ ϑ ≤ 2`. -/
theorem fanTwoGates_ratio {I : Instance} (h : FanTwoGates I.known.G Finset.univ I.known.lo I.known.s I.known.t ∨ FanTwoGatesApart I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta)
    (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 31)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 31 := by
  rw [min_eq_left h2]
  have pos : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  obtain ⟨W, hW⟩ := h.elim (fun h => h.plan h1 h2 pos) fun h => h.plan h1 h2 pos
  exact (fanLaddersRule_plan (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

/-- **Any set `T` of gaps that matter, the same side short in all of them** (item (2)): the other links of this side together have at most `1/1000` of the lower weight of its links in `T`; `g` and `e` lie on this side with no gap of `T` between
them, for example on the left of all of them. -/
theorem fanTwoGates_set [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {T : Finset ℕ} (hT : T ⊆ Finset.range K) (hT0 : T.Nonempty) (hab : ∀ j ∈ T, rungsSide c lo false j ≤ rungsSide c lo true j)
    (hA : 1000 * ∑ j ∈ Finset.range K \ T, rungsSide c lo false j ≤ ∑ j ∈ T, rungsSide c lo false j) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hik : ∀ j ∈ T, j < min i k ∨ max i k ≤ j) :
    FanTwoGates G B lo (c false i) (c false k) := by
  have pos : ∀ a, ∀ j ∈ Finset.range K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a (Finset.mem_range.1 hj))
  have s1 := Finset.sum_sdiff (f := fun j => rungsSide c lo false j) hT
  have s2 : ∑ j ∈ T, rungsSide c lo false j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j :=
    (Finset.sum_le_sum fun j hj => le_min le_rfl (hab j hj)).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => (lt_min (pos false j hj) (pos true j hj)).le)
  have s3 : 0 < ∑ j ∈ T, rungsSide c lo false j := Finset.sum_pos (fun j hj => pos false j (hT hj)) hT0
  obtain ⟨l, l1, l2⟩ : ∃ l, LooksWay G B (c false i) (c false k) l ∧ walkWeight lo l = ∑ m ∈ Finset.Ico (min i k) (max i k), rungsSide c lo false m := by
    rcases le_total i k with h | h
    · obtain ⟨l, l1, -, l3, -⟩ := fanLadders_leg H false h hk
      exact ⟨l, l1, by rw [l3, min_eq_left h, max_eq_right h]⟩
    · obtain ⟨l, -, l2, l3, -⟩ := fanLadders_leg H false h hi
      exact ⟨_, l2, by rw [looks_reverse, l3, min_eq_right h, max_eq_left h]⟩
  have s4 : ∑ m ∈ Finset.Ico (min i k) (max i k), rungsSide c lo false m ≤ ∑ j ∈ Finset.range K \ T, rungsSide c lo false j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
      rw [Finset.mem_Ico] at hm
      have := max_le hi hk
      exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), fun h => by rcases hik m h with h | h <;> omega⟩) fun j hj _ => (pos false j (Finset.mem_sdiff.1 hj).1).le
  refine ⟨K, c, l, ?_, H, by linarith, l1, by rw [l2]; linarith⟩
  obtain ⟨j, hj⟩ := hT0
  exact (Nat.zero_le j).trans_lt (Finset.mem_range.1 (hT hj))

/-- **Two gaps that matter** (item (1)): the same side is short in both, by any factors; the other links of this side together have at most `1/1000` of the lower weight of its two links there; `g` and `e` lie on it on the left of both gaps. -/
theorem fanTwoGates_two [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (hj : j₂ < K) (hab₁ : rungsSide c lo false j₁ ≤ rungsSide c lo true j₁)
    (hab₂ : rungsSide c lo false j₂ ≤ rungsSide c lo true j₂) (hA : 1000 * ∑ j ∈ Finset.range K \ {j₁, j₂}, rungsSide c lo false j ≤ rungsSide c lo false j₁ + rungsSide c lo false j₂) {i k : ℕ} (hi : i ≤ j₁) (hk : k ≤ j₁) :
    FanTwoGates G B lo (c false i) (c false k) := by
  have hm := max_le hi hk
  refine fanTwoGates_set H hlo (T := {j₁, j₂}) (fun j hj' => ?_) ⟨j₁, by simp⟩ (fun j hj' => ?_) (by rwa [Finset.sum_pair h12.ne]) (by omega) (by omega) fun j hj' => ?_
  all_goals rcases Finset.mem_insert.1 hj' with rfl | hj'
  · exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_singleton.1 hj']; exact Finset.mem_range.2 hj
  · exact hab₁
  · rw [Finset.mem_singleton.1 hj']; exact hab₂
  · exact Or.inr hm
  · rw [Finset.mem_singleton.1 hj']; exact Or.inr (hm.trans h12.le)

end Ratio

/-! ## Example: any rungs and any long links -/

section Example

/-- **An instance with any rungs `r > 0` and any long links `β ≥ 1`**, for every number of gaps `K ≥ 2`: the short links are `1`, only the one between `s` and `t` (the first two nodes of the short side) is `1/1000`; all intervals have the factor `θ`.
All gaps but the first matter.  For `5/3 ≤ θ ≤ 2` the ratio is at most `min(θ, 2) - 10⁻³¹`, whatever `K`, `r` and `β` are. -/
theorem fanTwoGates_example {K : ℕ} (hK : 2 ≤ K) {r β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hβ : ∀ j, 1 ≤ β j) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ K c ∧ I.vartheta = θ ∧ (∀ i ≤ K, rungsRung c I.lo i = r i) ∧ (∀ j < K, rungsSide c I.lo true j = β j) ∧
      (∀ j < K, rungsSide c I.lo false j = if j = 0 then 1 / 1000 else (1 : ℝ)) ∧ I.s = c false 0 ∧ I.t = c false 1 ∧ FanTwoGates I.G Finset.univ I.lo I.s I.t := by
  have H := rungsGraph_ladder K
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r (fun j => if j = 0 then 1 / 1000 else (1 : ℝ)) β
  have pos : ∀ a b, BranchLink (rungsGraph K) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; split_ifs <;> norm_num
    · rw [f3 i hi]; exact zero_lt_one.trans_le (hβ i)
  have pos' : ∀ E ∈ (rungsGraph K).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  refine ⟨{ n := 2 * (K + 1)
            G := rungsGraph K
            connected := rungsGraph_connected K
            lo := φ
            hi := fun E => θ * φ E
            lo_pos := pos'
            lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le hθ
            s := rungsNode K false 0
            t := rungsNode K false 1
            s_ne_t := fun h => by have := (rungsNode_inj (Nat.zero_le _) (by omega) h).2; omega }, rungsNode K, H, ?_, f1, f3, f2, rfl, rfl, ?_⟩
  · have : Nonempty (rungsGraph K).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph K).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  · have e0 : Finset.range K \ Finset.Ico 1 K = {0} := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, Finset.mem_singleton]; omega
    have e1 : ∑ j ∈ Finset.Ico 1 K, rungsSide (rungsNode K) φ false j = ((K - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj => (f2 j (Finset.mem_Ico.1 hj).2).trans (ite_eq_right (by have := (Finset.mem_Ico.1 hj).1; omega)), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    refine fanTwoGates_set H pos (T := Finset.Ico 1 K) (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩ (fun j hj => ?_) ?_ (Nat.zero_le _) (by omega) fun j hj => Or.inr ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
      rw [f2 j h2, f3 j h2, ite_eq_right (by omega)]
      exact hβ j
    · rw [e0, Finset.sum_singleton, e1, f2 0 (by omega), ite_eq_left rfl]
      have : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
      linarith
    · exact max_le (Nat.zero_le _) (Finset.mem_Ico.1 hj).1

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
