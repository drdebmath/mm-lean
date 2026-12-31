module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanLadders

@[expose] public section

/-!
# Online exploration, variant `estimates`: the online cycle saving, and ladders with one gap that matters

Hub task #7580 (continues `EstimatesFanLadders`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem
is Definition 2, p. 3).  The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, item (1) (one short side, any quotients, a gain that depends on `ϑ` only) is **not complete**; item (2) is open.

## Results

1. **The online cycle saving, in any graph** (`fanGate_cycle`).  A walk goes over a path `L`, makes a round trip at its end, and goes back over `L`; a link `uv` that it leaves out closes `L` to a cycle.  The robot goes round once if `uv` turns out to be
   cheaper than `L`.  This saves `ϑ · lo(L) - w(uv)`.  If the walk has the least lower weight, every offline walk that uses `uv` leaves a gain of `(ϑ - 1) · w(uv)`.  The length of `L` does not enter.
2. **One gap that matters, any rungs** (class `FanGate`).  At one gap `j` the short link is at most as long as the long one; the other short links together have at most `10⁻⁶` times its lower weight; `s` and `t` lie on the short side, on the left of the
   gap.  Nothing is asked of the rungs, of the other long links, or of the number of columns.  The ratio is at most `min(ϑ, 2) - 10⁻³¹` for `5/3 ≤ ϑ ≤ 2` (`FanGate.plan`, `fanGate_ratio`).  The gain is a number.
3. **Rungs that fall by the factor 2 per column on both sides of the gap** are in this class for all `1 ≤ j < K` (`fanGate_falling`).  There the gain `1/(10³¹ ρ)` of `fanLadders_mixed_ratio` goes to `0`, because `ρ ≥ 2 ^ min(j, K - j - 1)`.

## Proof of 2

*The best walk uses both links of the gap*: every offline walk shares one of them, and a shared link gains.

*Otherwise* every walk that uses one link of the gap splits into a walk through the left part and a round trip through the right part (`fanGate_parts`).  The robot crosses the gap, explores the right part, comes back, and explores the left part.  If there
are short ways across on both sides of the gap, it looks at both links and takes the cheaper one.  If not, one part has a last column that is far from the short side, at a distance `D` of at least `1/20` of the link, and the plan for this part
gains `D / 60` (`fanGate_fan`).

*A fan with a far last column* (`fanGate_core`).  The robot walks along the short side; now it knows all rungs.  It follows the best walk `P` for the true rungs and the upper ends of the long links.  So **all rungs of the offline walk gain**
(`ϑ - 1` times their weight), and so do all long links that both walks use.  The case that is left: the offline walk comes to the last columns only over a long link `uv` that `P` leaves out, and `P` comes to them over a rung, there and back.  The robot sees
`uv` first and visits these columns over the cheaper one of the two.  This is a relative of the cycle saving: the left-out link is taken twice instead of once.  The bound with `uv` in place of the rung (`fanGate_excise`) shows that the gain is a part of the
rung, whatever `uv` costs.

`fanGate_cycle` itself is **not used** in 2: after the walk along the short side a left-out rung that is cheap is already part of the plan.

## Status

| source | Lean | status |
|---|---|---|
| (none) tools for walks and plans | `fanGate_cut`, `fanGate_known`, `fanGate_uses`, `fanGate_then`, `fanGate_swap` | PROVED (hypotheses: ways or walks with the ends named; weights `≥ 0` for the third) |
| (none) the online cycle saving | `fanGate_cycle` | PROVED (hypotheses: `1 ≤ θ`; ways `A`, `L`, `M`, `C` as described, together through all nodes, that make a walk of least lower weight; `uv` a link; true weights in the intervals) |
| (none) links, walks and round trips in a ladder | `fanGate_links`, `fanGate_tour`, `fanGate_hub`, `fanGate_trip`, `fanGate_not_part`, `fanGate_last` | PROVED (hypotheses: `RungsLadder`, columns in range) |
| (none) the last columns are cut out of a walk | `fanGate_excise` | PROVED (hypotheses: `RungsLadder`, weights `> 0`, no rung of these columns used, the walk does not end there) |
| (none) a fan with a far last column | `fanGate_core`, `fanGate_fan` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, both ends on the short side, `0 ≤ D` at most the distance of the last column over the long side and a rung; the short side is an error term; for the first weights that agree with what was seen) |
| (none) a ladder is cut at a gap | `fanGate_mem`, `fanGate_sub`, `fanGate_block`, `fanGate_lift`, `fanGate_split`, `fanGate_rotate`, `fanGate_parts` | PROVED (hypotheses: `RungsLadder`; for the splits a walk that leaves out one link of the gap, with both ends on the left) |
| (none) the gain at one gap | `fanGate_near`, `fanGate_sum`, `fanGate_gain` | PROVED (hypotheses: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, the short link at most as long as the long one at the gap, the other short links at most `10⁻⁶` times it together, both ends on the short side on the left) |
| (none) ratio `min(ϑ, 2) - 10⁻³¹` (part of item (1)) | `FanGate.plan`, `fanGate_ratio` | PROVED (hypotheses: `FanGate`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0`) |
| (none) rungs that fall by the factor 2 | `fanGate_falling` | PROVED (hypotheses: `1 ≤ j < K`, `1 ≤ θ`) |
| (none) item (1) in full: several gaps whose short links are not light, rungs with peaks | none | NOT STATED: open |
| (none) one gap that matters, with `s` and `t` on different sides of it, or on the long side | none | NOT STATED: open |
| (none) item (2): the short side changes from gap to gap | none | NOT STATED: open beyond `EstimatesFanLadders` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **`s` and `t` on different sides of the gap.**  Then a walk may cross the gap once, and the offline walk may leave the left part at the far end of its last column.  The robot has to choose its exit; the plan here does not.
* **Two or more gaps that matter.**  The plan for one gap is not a plan for the next one: if the best walk uses both links of one gap and one link of another gap, the two cases of the proof ask for different walks.
* Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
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

/-! ## Tools for walks and plans -/

section Tools

variable {V : Type} {G : SimpleGraph V} {B : Finset V}

/-- A way is cut at one of its nodes. -/
theorem fanGate_cut {p q x : V} {A R : List V} (h : LooksWay G B p q (A ++ x :: R)) : LooksWay G B p x (A ++ [x]) ∧ LooksWay G B x q (x :: R) :=
  ⟨⟨by have := h.head; cases A <;> simpa using this, by simp, ((modes_chain_mid _ _ _).1 h.chain).1, fun v hv => h.sub v (by simp at hv ⊢; tauto)⟩,
    ⟨rfl, by rw [← h.last, modes_last_mid], ((modes_chain_mid _ _ _).1 h.chain).2, fun v hv => h.sub v (by simp at hv ⊢; tauto)⟩⟩

/-- Weights that have been seen are true, also along a walk. -/
theorem fanGate_known [DecidableEq V] {l : List V} {hi w : Sym2 V → ℝ} : ∀ L : List V, (∀ x ∈ L, x ∈ l) → walkWeight (chordsSeen l hi w) L = walkWeight w L
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: L, h => by
    have ih := fanGate_known (hi := hi) (w := w) (b :: L) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : walkWeight (chordsSeen l hi w) (a :: b :: L) = chordsSeen l hi w s(a, b) + walkWeight (chordsSeen l hi w) (b :: L) := rfl
    have e2 : walkWeight w (a :: b :: L) = w s(a, b) + walkWeight w (b :: L) := rfl
    rw [e1, e2, ih, looks_seen (h a (by simp)) (by simp)]

/-- A walk pays for every use of a link. -/
theorem fanGate_uses [DecidableEq V] {ψ : Sym2 V → ℝ} (hψ : ∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) (E : Sym2 V) : ∀ l : List V, l.IsChain (BranchLink G B) → (modesUse E l : ℝ) * ψ E ≤ walkWeight ψ l
  | [], _ => by simp [modesUse, walkWeight]
  | [_], _ => by simp [modesUse, walkWeight]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := fanGate_uses hψ E (b :: l) h.2
    have e1 : walkWeight ψ (a :: b :: l) = ψ s(a, b) + walkWeight ψ (b :: l) := rfl
    have h0 := hψ a b h.1
    rw [shortSides_use, e1]
    split_ifs with hE
    · rw [hE]; push_cast; linarith
    · push_cast; linarith

/-- **Two online plans one after the other.** -/
theorem fanGate_then [DecidableEq V] {p q r : V} {W₁ W₂ : (Sym2 V → ℝ) → List V} (h1 : ModesOnline W₁) (w1 : ∀ w, LooksWay G B p q (W₁ w)) (h2 : ModesOnline W₂) (w2 : ∀ w, LooksWay G B q r (W₂ w)) :
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B p r (W w)) ∧ (∀ w, walkWeight w (W w) = walkWeight w (W₁ w) + walkWeight w (W₂ w)) ∧ ∀ w v, v ∈ W w ↔ v ∈ W₁ w ∨ v ∈ W₂ w :=
  ⟨_, shortSides_then (A := []) (T := fun _ => W₂) h1 (fun _ => h2) (fun w => (w1 w).last) (fun _ w => (w2 w).head) (fun _ _ h => absurd h (by simp)), fun w => (w1 w).glue (w2 w),
    fun w => looks_glue_weight w (w1 w).last (w2 w).head, fun w v => looks_glue_mem (w1 w).last (w2 w).head v⟩

/-- One use of a link in a walk is replaced by a way with the same ends. -/
theorem fanGate_swap [DecidableEq V] {g e u v : V} {Z L : List V} (hZ : ModesTour G B g e Z) (hL : LooksWay G B u v L) (h : modesUse s(u, v) Z ≠ 0) :
    ∃ Z', ModesTour G B g e Z' ∧ ∀ w, walkWeight w Z' + w s(u, v) = walkWeight w Z + walkWeight w L := by
  obtain ⟨A, x, b, R, rfl, hx, -⟩ := shortSides_last (fun E => E = s(u, v)) Z ⟨_, rfl, h⟩
  obtain ⟨c1, c2⟩ := fanGate_cut (looks_way hZ)
  obtain ⟨-, c3⟩ := fanGate_cut (A := [x]) c2
  obtain ⟨M, m1, m2⟩ : ∃ M, LooksWay G B x b M ∧ ∀ w, walkWeight w M = walkWeight w L := by
    rcases Sym2.eq_iff.1 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨L, hL, fun _ => rfl⟩
    · exact ⟨_, ladders_reverse hL, fun w => looks_reverse w L⟩
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue c1 m1
  obtain ⟨T, t1, t2, t3⟩ := longRungs_glue n1 c3
  refine ⟨T, t1.tour fun y hy => ?_, fun w => ?_⟩
  · have := (hZ.mem y).2 hy
    rw [t3, n3]
    simp at this ⊢; tauto
  · have e1 : walkWeight w (x :: b :: R) = w s(x, b) + walkWeight w (b :: R) := rfl
    rw [t2, n2, m2, modes_append_weight w A (b :: R) x, e1, hx]; ring

end Tools

/-! ## The online cycle saving -/

section Cycle

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e u v : V} {A L M C : List V}

/-- **The online cycle saving, in any graph.**  A walk `P` goes from `g` to `u` (`A`), over the path `L` to `v`, makes a round trip there (`M`), goes back over `L`, and then on to `e` (`C`).  The link `uv` closes `L` to a cycle.  When the robot is
about to go back it knows `L` and `uv`, and takes the cheaper one: so it goes round the cycle once if `uv` is cheaper than `L`.  This saves at least `θ` times the lower weight of `L` less the true weight of `uv`.  If `P` has the least lower weight,
then **every offline walk that uses `uv` leaves a gain of `θ - 1` times its true weight**, however short `L` is. -/
theorem fanGate_cycle (hA : LooksWay G B g u A) (hL : LooksWay G B u v L) (hM : LooksWay G B v v M) (hC : LooksWay G B u e C) (huv : BranchLink G B u v) (hall : ∀ x ∈ B, x ∈ A ∨ x ∈ L ∨ x ∈ M ∨ x ∈ C) (h1 : 1 ≤ θ)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo A + walkWeight lo L + walkWeight lo M + walkWeight lo L + walkWeight lo C ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, walkWeight w (W w) = walkWeight w A + walkWeight w L + walkWeight w M + min (walkWeight w L) (w s(u, v)) + walkWeight w C ∧
      (ChordsOk G B lo θ w → walkWeight w (W w) + (θ * walkWeight lo L - w s(u, v)) ≤ θ * (walkWeight lo A + walkWeight lo L + walkWeight lo M + walkWeight lo L + walkWeight lo C) ∧
        ∀ Z, ModesTour G B g e Z → walkWeight w (W w) ≤ θ * walkWeight w Z ∧ (modesUse s(u, v) Z ≠ 0 → walkWeight w (W w) + (θ - 1) * w s(u, v) ≤ θ * walkWeight w Z)) := by
  obtain ⟨X₁, x1, x2, x3⟩ := longRungs_glue hA hL
  obtain ⟨X, y1, y2, y3⟩ := longRungs_glue x1 hM
  obtain ⟨T₁, t1, t2, t3⟩ := longRungs_glue (ladders_reverse hL) hC
  obtain ⟨T₂, s1, s2, s3⟩ := longRungs_glue (rungs_pair (looks_symm huv)) hC
  have hvX : v ∈ X := by have := y1.last; exact List.mem_of_getLast? this
  obtain ⟨W, w1, w2, w3⟩ := looks_step (e := e) y1 (fun _ => 0) (Good := fun w l => (∀ x ∈ B, x ∈ l) ∧
      walkWeight w l = walkWeight w A + walkWeight w L + walkWeight w M + min (walkWeight w L) (w s(u, v)) + walkWeight w C) fun ν => by
    have cov : ∀ {T : List V}, T.head? = some v → (∀ x ∈ C, x ∈ T) → ∀ x ∈ B, x ∈ X.dropLast ++ T := fun hT h x hx => by
      rw [looks_glue_mem y1.last hT, y3, x3]
      rcases hall x hx with h' | h' | h' | h'
      · tauto
      · tauto
      · tauto
      · exact Or.inr (h x h')
    have seen : ∀ w, chordsSeen X (fun _ => 0) w = ν → walkWeight ν L = walkWeight w L ∧ ν s(u, v) = w s(u, v) := fun w hw => by
      rw [← hw]
      exact ⟨fanGate_known L fun x hx => (y3 x).2 (Or.inl ((x3 x).2 (Or.inr hx))), looks_seen hvX (by simp)⟩
    by_cases h : walkWeight ν L ≤ ν s(u, v)
    · refine ⟨fun _ => T₁, modes_online_const _, fun _ => t1, fun w hw => ⟨cov t1.head fun x hx => (t3 x).2 (Or.inr hx), ?_⟩⟩
      obtain ⟨a1, a2⟩ := seen w hw
      rw [a1, a2] at h
      rw [looks_glue_weight w y1.last t1.head, y2, x2, t2, looks_reverse, min_eq_left h]; ring
    · refine ⟨fun _ => T₂, modes_online_const _, fun _ => s1, fun w hw => ⟨cov s1.head fun x hx => (s3 x).2 (Or.inr hx), ?_⟩⟩
      obtain ⟨a1, a2⟩ := seen w hw
      rw [a1, a2] at h
      rw [looks_glue_weight w y1.last s1.head, y2, x2, s2, rungs_pair_weight, Sym2.eq_swap, min_eq_right (not_le.1 h).le]; ring
  refine ⟨W, w1, fun w => (w2 w).tour (w3 w).1, fun w => ⟨(w3 w).2, fun hw => ?_⟩⟩
  have up : ∀ {p q : V} {l : List V}, LooksWay G B p q l → walkWeight w l ≤ θ * walkWeight lo l := fun hl => walkWeight_le_mul (fun a b h => (hw a b h).2) _ hl.chain
  have a1 := up hA
  have a2 := up hL
  have a3 := up hM
  have a4 := up hC
  have a5 := min_le_left (walkWeight w L) (w s(u, v))
  have a6 := min_le_right (walkWeight w L) (w s(u, v))
  rw [(w3 w).2]
  refine ⟨by linarith, fun Z hZ => ?_⟩
  have z0 := hmin Z hZ
  have z1 : walkWeight lo Z ≤ walkWeight w Z := by simpa using walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
  have z2 := mul_le_mul_of_nonneg_left (z0.trans z1) (by linarith : 0 ≤ θ)
  refine ⟨by linarith, fun hu => ?_⟩
  obtain ⟨Z', q1, q2⟩ := fanGate_swap hZ hL hu
  have b1 := hmin Z' q1
  have b2 := q2 lo
  have b3 := fanGate_uses (ψ := fun E => 1 * w E + (-1) * lo E) (fun a b h => by linarith [(hw a b h).1]) s(u, v) Z hZ.chain
  rw [fanLadders_lin] at b3
  have b4 : (1 : ℝ) ≤ modesUse s(u, v) Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu
  have b5 := mul_le_mul_of_nonneg_right b4 (by linarith [(hw u v huv).1] : 0 ≤ 1 * w s(u, v) + (-1) * lo s(u, v))
  have b6 := mul_le_mul_of_nonneg_left (show walkWeight lo A + walkWeight lo L + walkWeight lo M + walkWeight lo C + w s(u, v) ≤ walkWeight w Z by linarith) (by linarith : 0 ≤ θ)
  linarith

end Cycle

/-! ## Walks in a ladder: the last columns of the long side -/

section Last

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- A property of all rungs and side links holds for all links. -/
theorem fanGate_links (H : RungsLadder G B K c) {p : Sym2 V → Prop} (h1 : ∀ i ≤ K, p s(c false i, c true i)) (h2 : ∀ a, ∀ j < K, p s(c a j, c a (j + 1))) : ∀ x y, BranchLink G B x y → p s(x, y) := fun x y hxy => by
  rcases (H.link x y).1 hxy with ⟨f, j, hj, rfl, rfl⟩ | ⟨f, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases f
    · exact h1 j hj
    · rw [Sym2.eq_swap]; exact h1 j hj
  · exact h2 f j hj
  · rw [Sym2.eq_swap]; exact h2 f j hj

/-- There is a walk through all nodes between any two of them. -/
theorem fanGate_tour (H : RungsLadder G B K c) (a f : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) : ∃ l, ModesTour G B (c a i) (c f k) l := by
  obtain ⟨L, L1, L2, L3⟩ := longRungs_through H a f hi hk
  obtain ⟨M, M1, M2, -⟩ := L3 0 (Nat.zero_le K)
  refine ⟨_, (L1.glue M1).tour fun v hv => ?_⟩
  obtain ⟨b, m, hm, rfl⟩ := (H.mem v).1 hv
  rw [looks_glue_mem L1.last M1.head]
  by_cases hb : b = a
  · subst hb; exact Or.inl (L2 m hm)
  · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
    exact Or.inr (M2 m hm)

/-- A way along the short side, at most as long as the whole side for all weights. -/
theorem fanGate_hub (H : RungsLadder G B K c) {a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    ∃ l, LooksWay G B (c false a) (c false b) l ∧ ∀ ψ : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → 0 ≤ ψ s(x, y)) → walkWeight ψ l ≤ ∑ j ∈ Finset.range K, rungsSide c ψ false j :=
  fanLadders_hub_all H ha hb

/-- **A round trip from the short side to the columns `u, …, K` of the long side** over the rung `r`. -/
theorem fanGate_trip (H : RungsLadder G B K c) {k r u : ℕ} (hk : k ≤ K) (hur : u ≤ r) (hr : r ≤ K) :
    ∃ m, LooksWay G B (c false k) (c false k) m ∧ (∀ j, u ≤ j → j ≤ K → c true j ∈ m) ∧ ∀ ψ : Sym2 V → ℝ, (∀ x y, BranchLink G B x y → 0 ≤ ψ s(x, y)) →
      walkWeight ψ m ≤ 2 * rungsRung c ψ r + 2 * ∑ j ∈ Finset.Ico u K, rungsSide c ψ true j + 2 * ∑ j ∈ Finset.range K, rungsSide c ψ false j := by
  obtain ⟨h, h1, h2⟩ := fanGate_hub H hk hr
  obtain ⟨l1, a1, a2, a3, a4⟩ := fanLadders_leg H true hr le_rfl
  obtain ⟨l2, b1, b2, b3, b4⟩ := fanLadders_leg H true hur hr
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue h1 (rungs_pair (H.rung false hr))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 a1
  obtain ⟨M3, o1, o2, o3⟩ := longRungs_glue n1 a2
  obtain ⟨M4, p1, p2, p3⟩ := longRungs_glue o1 b2
  obtain ⟨M5, q1, q2, q3⟩ := longRungs_glue p1 b1
  obtain ⟨M6, r1, r2, r3⟩ := longRungs_glue q1 (rungs_pair (H.rung true hr))
  obtain ⟨M7, s1, s2, s3⟩ := longRungs_glue r1 (ladders_reverse h1)
  refine ⟨M7, s1, fun j j1 j2 => ?_, fun ψ hψ => ?_⟩
  · rcases le_total r j with h' | h'
    · have := a4 j h' j2
      rw [s3, r3, q3, p3, o3, n3]; tauto
    · have := b4 j j1 h'
      rw [s3, r3, q3]; tauto
  · rw [s2, r2, q2, p2, o2, n2, m2, looks_reverse, looks_reverse, looks_reverse, a3, b3, rungs_pair_weight, rungs_pair_weight, rungs_rung ψ false, rungs_rung ψ true, ← Finset.sum_Ico_consecutive _ hur hr]
    linarith [h2 ψ hψ]

/-- A node of the short side is not in a part of the long side. -/
theorem fanGate_not_part (H : RungsLadder G B K c) {g v k : ℕ} (hk : k ≤ K) (hv : v ≤ K) : ¬ FanLaddersPart c g v (c false k) := by
  rintro ⟨j, -, j2, h⟩
  exact absurd (H.inj _ _ _ _ hk (by omega) h).1 (by simp)

variable [DecidableEq V]

/-- **The last rung of a walk**: from there on it uses all long links. -/
theorem fanGate_last (H : RungsLadder G B K c) {g e : V} {Z : List V} (hZ : ModesTour G B g e Z) :
    ∃ r ≤ K, longRungsUse c Z (none, r) ≠ 0 ∧ (∀ i, r < i → i ≤ K → longRungsUse c Z (none, i) = 0) ∧ ∀ l, r ≤ l → l < K → longRungsUse c Z (some true, l) ≠ 0 := by
  obtain ⟨i, -, i2, i3⟩ := unevenSides_between H hZ (Nat.zero_le K) le_rfl (a := true) (b := true) (fun h => absurd h (lt_irrefl _)) fun i hi => by omega
  obtain ⟨r, r1, r2, r3⟩ := fanLadders_last (r := fun i => longRungsUse c Z (none, i)) ⟨i, i2, i3⟩
  refine ⟨r, r1, r2, r3, fun l l1 l2 h0 => ?_⟩
  obtain ⟨i, i1, i2, i3⟩ := unevenSides_between H hZ (show l + 1 ≤ K from l2) le_rfl (a := true) (b := true) (fun h => absurd h (lt_irrefl _)) fun i hi => by rw [show i = l by omega]; exact h0
  exact i3 (r3 i (by omega) i2)

/-- **The last columns of the long side are cut out of a walk that reaches them only over the long link at the gap `g`**: every use of this link is saved. -/
theorem fanGate_excise (H : RungsLadder G B K c) {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 < φ s(a, b)) {g : ℕ} (hg : g < K) {e : V} (heB : e ∈ B) (he : ¬ FanLaddersPart c g K e) :
    ∀ (l : List V) (x : V), (x :: l).IsChain (BranchLink G B) → (x :: l).getLast? = some e → (∀ j, g < j → j ≤ K → modesUse s(c false j, c true j) (x :: l) = 0) →
      (¬ FanLaddersPart c g K x → ∃ l', LooksWay G B x e l' ∧ (∀ y ∈ x :: l, ¬ FanLaddersPart c g K y → y ∈ l') ∧
        walkWeight φ l' + (modesUse s(c true g, c true (g + 1)) (x :: l) : ℝ) * φ s(c true g, c true (g + 1)) ≤ walkWeight φ (x :: l)) ∧
      (FanLaddersPart c g K x → ∃ l', LooksWay G B (c true g) e l' ∧ (∀ y ∈ x :: l, ¬ FanLaddersPart c g K y → y ∈ l') ∧
        walkWeight φ l' + (modesUse s(c true g, c true (g + 1)) (x :: l) : ℝ) * φ s(c true g, c true (g + 1)) ≤ walkWeight φ (x :: l))
  | [], x, _, h2, _ => by
    obtain rfl : x = e := by simpa using h2
    exact ⟨fun _ => ⟨[x], ⟨rfl, rfl, by simp, by simpa using heB⟩, fun y hy _ => hy, by simp [modesUse]⟩, fun h => absurd h he⟩
  | y :: l, x, h1, h2, h3 => by
    rw [List.isChain_cons_cons] at h1
    simp only [shortSides_use] at h3
    obtain ⟨ih1, ih2⟩ := fanGate_excise H hφ hg heB he l y h1.2 (by simpa using h2) fun j j1 j2 => by have := h3 j j1 j2; omega
    have w0 : walkWeight φ (x :: y :: l) = φ s(x, y) + walkWeight φ (y :: l) := rfl
    have p0 := hφ _ _ h1.1
    -- a link between the part and the rest is the link at the gap
    have key : ∀ {a b}, BranchLink G B a b → s(a, b) = s(x, y) → FanLaddersPart c g K a → ¬ FanLaddersPart c g K b → s(x, y) = s(c true g, c true (g + 1)) ∧ b = c true g := fun {a b} hab hE ha hb => by
      have hs : s(a, b) = s(c true g, c true (g + 1)) := by
        by_contra hne
        obtain ⟨j, j1, j2, rfl, rfl⟩ := fanLadders_part_link H le_rfl hab ha hb hne fun h => absurd h (lt_irrefl _)
        have := h3 j j1 j2
        rw [ite_eq_left (by rw [← hE, Sym2.eq_swap])] at this
        omega
      refine ⟨hE ▸ hs, ?_⟩
      rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨-, h⟩
      · obtain ⟨j, j1, j2, h⟩ := ha
        have := (H.inj _ _ _ _ hg.le j2 h).2
        omega
      · exact h
    have far : ∀ {a b}, s(a, b) = s(c true g, c true (g + 1)) → (FanLaddersPart c g K a ↔ FanLaddersPart c g K b) → False := fun {a b} hs h => by
      have n1 : ¬ FanLaddersPart c g K (c true g) := by
        rintro ⟨j, j1, j2, h⟩
        have := (H.inj _ _ _ _ hg.le j2 h).2
        omega
      have n2 : FanLaddersPart c g K (c true (g + 1)) := ⟨g + 1, by omega, hg, rfl⟩
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n1 (h.2 n2)
      · exact n1 (h.1 n2)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hy : FanLaddersPart c g K y
      · obtain ⟨l', a1, a2, a3⟩ := ih2 hy
        obtain ⟨k1, rfl⟩ := key (looks_symm h1.1) Sym2.eq_swap hy hx
        refine ⟨l', a1, fun z hz hzN => ?_, by rw [shortSides_use, ite_eq_left k1, w0, k1]; push_cast; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_of_mem_head? a1.head
        · exact a2 z hz hzN
      · obtain ⟨l', a1, a2, a3⟩ := ih1 hy
        obtain ⟨M, n1, n2, n3⟩ := longRungs_glue (rungs_pair h1.1) a1
        refine ⟨M, n1, fun z hz hzN => ?_, by
          rw [shortSides_use, ite_eq_right fun h => far h (by tauto), w0, n2, rungs_pair_weight]; push_cast; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_of_mem_head? n1.head
        · exact (n3 z).2 (Or.inr (a2 z hz hzN))
    · by_cases hy : FanLaddersPart c g K y
      · obtain ⟨l', a1, a2, a3⟩ := ih2 hy
        refine ⟨l', a1, fun z hz hzN => ?_, by rw [shortSides_use, ite_eq_right fun h => far h (by tauto), w0]; push_cast; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hx hzN
        · exact a2 z hz hzN
      · obtain ⟨l', a1, a2, a3⟩ := ih1 hy
        obtain ⟨k1, rfl⟩ := key h1.1 rfl hx hy
        refine ⟨l', a1, fun z hz hzN => ?_, by rw [shortSides_use, ite_eq_left k1, w0, k1]; push_cast; linarith⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hx hzN
        · exact a2 z hz hzN

end Last

/-! ## A fan: a gain that is a part of the distance of its last column -/

section Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D : ℝ} {i₀ k₀ : ℕ}

/-- **The plan when all rungs and the short side are known**, between two nodes of the short side.  `D` is at most the lower weight of every way along the long side from the last column to a rung and over it.  The plan costs `D / 60` less than `θ` times
every offline walk, and never much more than `θ` times the least lower weight; the short side is an error. -/
theorem fanGate_core [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hD0 : 0 ≤ D)
    (hD : ∀ i ≤ K, D ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i K, rungsSide c lo true j) {w₀ : Sym2 V → ℝ} (hw₀ : ChordsOk G B lo θ w₀) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → (∀ i ≤ K, rungsRung c w i = rungsRung c w₀ i) →
      (∀ j < K, rungsSide c w false j = rungsSide c w₀ false j) → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
        walkWeight w (W w) + D / 60 ≤ θ * walkWeight w Z + 10 * ∑ j ∈ Finset.range K, rungsSide c lo false j ∧
          walkWeight w (W w) ≤ θ * walkWeight lo Z + D / 10 + 10 * ∑ j ∈ Finset.range K, rungsSide c lo false j := by
  classical
  have hθ0 : 0 < θ := by linarith
  obtain ⟨os, or⟩ := H.ok hlo hw₀
  set A := ∑ j ∈ Finset.range K, rungsSide c lo false j with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j hj => (os false j (Finset.mem_range.1 hj)).1.le
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H (rungsRung c w₀) (rungsSide c w₀ false) fun j => θ * rungsSide c lo true j
  have hφ0 : ∀ a b, BranchLink G B a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact (or i hi).1.trans_le (or i hi).2.1) fun a j hj => by
    cases a
    · rw [f2 j hj]; exact (os false j hj).1.trans_le (os false j hj).2.1
    · rw [f3 j hj]; exact mul_pos hθ0 (os true j hj).1
  have hφlo : ∀ a b, BranchLink G B a b → φ s(a, b) ≤ θ * lo s(a, b) := fanGate_links (p := fun E => φ E ≤ θ * lo E) H (fun i hi => (f1 i hi).trans_le (or i hi).2.2) fun a j hj => by
    cases a
    · exact (f2 j hj).trans_le (os false j hj).2.2
    · exact (f3 j hj).le
  have hAφ : ∑ j ∈ Finset.range K, rungsSide c φ false j ≤ 2 * A := by
    rw [hAdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have a1 := os false j (Finset.mem_range.1 hj)
    rw [f2 j (Finset.mem_range.1 hj)]
    exact a1.2.2.trans (mul_le_mul_of_nonneg_right h2 a1.1.le)
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H false false hi hk) hφ0
  -- weights that agree with what was seen
  have ag : ∀ w, ChordsOk G B lo θ w → (∀ i ≤ K, rungsRung c w i = rungsRung c w₀ i) → (∀ j < K, rungsSide c w false j = rungsSide c w₀ false j) →
      (∀ a b, BranchLink G B a b → w s(a, b) ≤ φ s(a, b)) ∧ ∀ a b, BranchLink G B a b → 0 ≤ θ * w s(a, b) + (-1) * φ s(a, b) := fun w hw hr hs => by
    have pos : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1
    refine ⟨fanGate_links (p := fun E => w E ≤ φ E) H (fun i hi => ((hr i hi).trans (f1 i hi).symm).le) fun a j hj => ?_, fanGate_links (p := fun E => 0 ≤ θ * w E + (-1) * φ E) H (fun i hi => ?_) fun a j hj => ?_⟩
    · cases a
      · exact ((hs j hj).trans (f2 j hj).symm).le
      · exact ((hw _ _ (H.side true hj)).2).trans (f3 j hj).ge
    · have e : φ s(c false i, c true i) = w s(c false i, c true i) := (f1 i hi).trans (hr i hi).symm
      have := pos _ _ (H.rung false hi)
      have : 0 < w s(c false i, c true i) := this
      rw [e]; nlinarith
    · cases a
      · have e : φ s(c false j, c false (j + 1)) = w s(c false j, c false (j + 1)) := (f2 j hj).trans (hs j hj).symm
        have := pos _ _ (H.side false hj)
        rw [e]; nlinarith
      · have e : φ s(c true j, c true (j + 1)) = θ * lo s(c true j, c true (j + 1)) := f3 j hj
        have := mul_le_mul_of_nonneg_left (hw _ _ (H.side true hj)).1 hθ0.le
        rw [e]; linarith
  -- long links that both walks use gain
  have both : ∀ w, ChordsOk G B lo θ w → (∀ i ≤ K, rungsRung c w i = rungsRung c w₀ i) → (∀ j < K, rungsSide c w false j = rungsSide c w₀ false j) → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      ∀ F ⊆ Finset.range K, (∀ j ∈ F, longRungsUse c P (some true, j) ≠ 0) → (∀ j ∈ F, longRungsUse c Z (some true, j) ≠ 0) → walkWeight w P + 2 / 3 * ∑ j ∈ F, rungsSide c lo true j ≤ θ * walkWeight w Z :=
    fun w hw hr hs Z hZ F hF g1 g2 => by
      obtain ⟨a1, a2⟩ := ag w hw hr hs
      have b1 := fanLadders_used (φ := fun E => 1 * φ E + (-1) * w E) H (fun x y h => by linarith [a1 x y h]) hP true hF g1
      have b2 := fanLadders_used (φ := fun E => θ * w E + (-1) * φ E) H (fun x y h => a2 x y h) hZ true hF g2
      rw [fanLadders_lin] at b1 b2
      have b3 : 2 / 3 * ∑ j ∈ F, rungsSide c lo true j ≤ ∑ j ∈ F, rungsSide c (fun E => 1 * φ E + (-1) * w E) true j + ∑ j ∈ F, rungsSide c (fun E => θ * w E + (-1) * φ E) true j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have c1 := H.side true (Finset.mem_range.1 (hF hj))
        have c2 := (hw _ _ c1).1
        have c3 := hlo _ _ c1
        have c4 := mul_le_mul_of_nonneg_right h1 (c3.trans_le c2).le
        simp only [rungsSide]
        linarith
      linarith [hmin Z hZ]
  -- a rung of the offline walk gains
  have rung : ∀ w, ChordsOk G B lo θ w → (∀ i ≤ K, rungsRung c w i = rungsRung c w₀ i) → (∀ j < K, rungsSide c w false j = rungsSide c w₀ false j) → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      ∀ r ≤ K, longRungsUse c Z (none, r) ≠ 0 → walkWeight φ P + 2 / 3 * rungsRung c w₀ r ≤ θ * walkWeight w Z := fun w hw hr hs Z hZ r hrK hrZ => by
    obtain ⟨a1, a2⟩ := ag w hw hr hs
    have b1 := fanGate_uses (ψ := fun E => θ * w E + (-1) * φ E) (fun x y h => a2 x y h) (oppositeEdge c (none, r)) Z hZ.chain
    rw [fanLadders_lin] at b1
    have b2 : (1 : ℝ) ≤ modesUse (oppositeEdge c (none, r)) Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hrZ
    have b3 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ θ * w (oppositeEdge c (none, r)) + (-1) * φ (oppositeEdge c (none, r)) from a2 _ _ (H.rung false hrK))
    have e1 : w (oppositeEdge c (none, r)) = rungsRung c w₀ r := hr r hrK
    have e2 : φ (oppositeEdge c (none, r)) = rungsRung c w₀ r := f1 r hrK
    rw [e1, e2] at b1 b3
    have b4 := mul_le_mul_of_nonneg_right h1 ((or r hrK).1.trans_le (or r hrK).2.1).le
    linarith [hmin Z hZ]
  have lowP : ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z → walkWeight φ P ≤ θ * walkWeight lo Z := fun Z hZ => (hmin Z hZ).trans (walkWeight_le_mul hφlo Z hZ.chain)
  obtain ⟨u, -, hu, u1, u2⟩ := unevenSides_before (fun m => longRungsUse c P (some true, m) = 0) (Nat.zero_le K) (Or.inl rfl)
  have bpos : ∀ {a}, ∀ j ∈ Finset.Ico a K, 0 ≤ rungsSide c lo true j := fun j hj => (os true j (Finset.mem_Ico.1 hj).2).1.le
  set SB := ∑ j ∈ Finset.Ico u K, rungsSide c lo true j with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg bpos
  have Fsub : ∀ {a}, Finset.Ico a K ⊆ Finset.range K := by intro a j hj; exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  by_cases hst : u = 0 ∨ D / 40 < SB ∨ D ≤ 100 * A
  · -- the walk itself is good enough
    refine ⟨fun _ => P, modes_online_const _, fun _ => hP, fun w hw hr hs Z hZ => ?_⟩
    have wP : walkWeight w P ≤ walkWeight φ P := by simpa using walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (ag w hw hr hs).1 a b h) P hP.chain
    refine ⟨?_, by linarith [lowP Z hZ]⟩
    obtain ⟨r, r1, r2, -, r4⟩ := fanGate_last H hZ
    rcases le_or_gt u r with hur | hur
    · have g1 := both w hw hr hs Z hZ (Finset.Ico r K) Fsub (fun j hj => u2 j (hur.trans (Finset.mem_Ico.1 hj).1) (Finset.mem_Ico.1 hj).2) fun j hj => r4 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
      have g2 := rung w hw hr hs Z hZ r r1 r2
      have g3 := hD r r1
      have g4 := (or r r1).2.1
      linarith
    · have g1 := both w hw hr hs Z hZ (Finset.Ico u K) Fsub (fun j hj => u2 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2) fun j hj => r4 j (hur.le.trans (Finset.mem_Ico.1 hj).1) (Finset.mem_Ico.1 hj).2
      rcases hst with h | h | h
      · omega
      · linarith
      · linarith
  · -- the last columns are visited over the left-out link if it is cheap
    push Not at hst
    obtain ⟨u0, hS, hAD⟩ := hst
    obtain ⟨g, rfl, hgP⟩ := u1.resolve_left u0
    have hgK : g < K := hu
    obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image (Finset.Icc (g + 1) K) (rungsRung c w₀) ⟨K, Finset.mem_Icc.2 ⟨hu, le_rfl⟩⟩
    rw [Finset.mem_Icc] at hr
    set ρ := rungsRung c w₀ r with hρ
    have hρD : 39 / 40 * D ≤ ρ := by
      have a1 := hD r hr.2
      have a2 : ∑ j ∈ Finset.Ico r K, rungsSide c lo true j ≤ SB := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hr.1 le_rfl) fun j hj _ => bpos j hj
      linarith [(or r hr.2).2.1]
    have hend := fanGate_not_part H (g := g) hk le_rfl
    have hsta := fanGate_not_part H (g := g) hi le_rfl
    have hTg : ¬ FanLaddersPart c g K (c true g) := by
      rintro ⟨j, j1, j2, h⟩
      have := (H.inj _ _ _ _ hgK.le j2 h).2
      omega
    obtain ⟨P₀, p1, p2, p3⟩ : ∃ l', LooksWay G B (c false i₀) (c false k₀) l' ∧ (∀ y ∈ P, ¬ FanLaddersPart c g K y → y ∈ l') ∧ walkWeight φ l' + 2 * ρ ≤ walkWeight φ P + ∑ j ∈ Finset.range K, rungsSide c φ false j := by
      have hP' := hP
      obtain ⟨hh, hl, hc, hm⟩ := hP'
      cases P with
      | nil => simp at hh
      | cons x l =>
        obtain rfl : x = c false i₀ := by simpa using hh
        obtain ⟨l', a1, a2, -, a4⟩ := (fanLadders_skip H hφ0 le_rfl (R := ρ) (fun j j1 j2 => by rw [f1 j j2]; exact hrmin j (Finset.mem_Icc.2 ⟨j1, j2⟩)) (by linarith) (H.node false hk) hend l _ hc hl hgP
          fun h => absurd h (lt_irrefl _)).1 hsta
        exact ⟨l', a1, a2, a4 ⟨c true K, (hm _).2 (H.node true le_rfl), K, hgK, le_rfl, rfl⟩⟩
    obtain ⟨X, Y, hXY⟩ := List.append_of_mem (p2 _ ((hP.mem _).2 (H.node true hgK.le)) hTg)
    obtain ⟨x1, y1⟩ := fanGate_cut (hXY ▸ p1)
    have wXY : ∀ w, walkWeight w P₀ = walkWeight w (X ++ [c true g]) + walkWeight w (c true g :: Y) := fun w => by rw [hXY, modes_append_weight]
    obtain ⟨m, m1, m2, m3, m4⟩ := fanLadders_leg H true hgK.le le_rfl
    obtain ⟨M₁, n1, n2, n3⟩ := longRungs_glue m1 m2
    obtain ⟨M₂, o1, o2, o3⟩ := fanGate_trip H hk hr.1 hr.2
    obtain ⟨C₁, s1, s2, s3⟩ := longRungs_glue n1 y1
    obtain ⟨C₂, t1, t2, t3⟩ := longRungs_glue y1 o1
    have cov : ∀ {C : List V}, C.head? = some (c true g) → (∀ y ∈ c true g :: Y, y ∈ C) → (∀ j, g + 1 ≤ j → j ≤ K → c true j ∈ C) → ∀ v ∈ B, v ∈ (X ++ [c true g]).dropLast ++ C := fun hC k1 k2 v hv => by
      rw [looks_glue_mem x1.last hC]
      by_cases hN : FanLaddersPart c g K v
      · obtain ⟨j, j1, j2, rfl⟩ := hN
        exact Or.inr (k2 j j1 j2)
      · have := p2 v ((hP.mem v).2 hv) hN
        rw [hXY] at this
        rcases List.mem_append.1 this with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr (k1 v h)
    obtain ⟨W, w1, w2, w3⟩ := looks_step (e := c false k₀) x1 (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ ((w s(c true g, c true (g + 1)) ≤ ρ ∧ walkWeight w L = walkWeight w P₀ + walkWeight w M₁) ∨
        (ρ < w s(c true g, c true (g + 1)) ∧ walkWeight w L = walkWeight w P₀ + walkWeight w M₂))) fun ν => by
      have seen : ∀ w, chordsSeen (X ++ [c true g]) (fun _ => 0) w = ν → ν s(c true g, c true (g + 1)) = w s(c true g, c true (g + 1)) := fun w hw => by
        rw [← hw]; exact looks_seen (x := c true g) (by simp) (by simp)
      by_cases h : ν s(c true g, c true (g + 1)) ≤ ρ
      · refine ⟨fun _ => C₁, modes_online_const _, fun _ => s1, fun w hw => ⟨cov s1.head (fun y hy => (s3 y).2 (Or.inr hy)) fun j j1 j2 => (s3 _).2 (Or.inl ((n3 _).2 (Or.inl (m4 j (by omega) j2)))), Or.inl ⟨seen w hw ▸ h, ?_⟩⟩⟩
        rw [looks_glue_weight w x1.last s1.head, s2, wXY]; ring
      · refine ⟨fun _ => C₂, modes_online_const _, fun _ => t1, fun w hw => ⟨cov t1.head (fun y hy => (t3 y).2 (Or.inl hy)) fun j j1 j2 => (t3 _).2 (Or.inr (o2 j j1 j2)), Or.inr ⟨seen w hw ▸ not_le.1 h, ?_⟩⟩⟩
        rw [looks_glue_weight w x1.last t1.head, t2, wXY]; ring
    refine ⟨W, w1, fun w => (w2 w).tour (w3 w).1, fun w hw hrw hs Z hZ => ?_⟩
    obtain ⟨a1, a2⟩ := ag w hw hrw hs
    have wpos : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b) := fun a b h => ((hlo a b h).trans_le (hw a b h).1).le
    set ε := w s(c true g, c true (g + 1)) with hε
    have hε0 : 0 ≤ ε := wpos _ _ (H.side true hgK)
    have sB : ∑ j ∈ Finset.Ico (g + 1) K, rungsSide c w true j ≤ D / 20 := by
      have : ∑ j ∈ Finset.Ico (g + 1) K, rungsSide c w true j ≤ 2 * SB := by
        rw [hSB, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have b1 := H.side true (Finset.mem_Ico.1 hj).2
        exact (hw _ _ b1).2.trans (mul_le_mul_of_nonneg_right h2 (hlo _ _ b1).le)
      linarith
    have sA : ∑ j ∈ Finset.range K, rungsSide c w false j ≤ 2 * A := by
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) hAφ
      exact a1 _ _ (H.side false (Finset.mem_range.1 hj))
    have wP₀ : walkWeight w P₀ ≤ walkWeight φ P₀ := by simpa using walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact a1 a b h) P₀ p1.chain
    have c1 : walkWeight w M₁ ≤ 2 * ε + D / 10 := by
      rw [n2, looks_reverse, m3, Finset.sum_eq_sum_Ico_succ_bot hgK]
      have : rungsSide c w true g = ε := rfl
      linarith
    have c2 : walkWeight w M₂ ≤ 2 * ρ + D / 10 + 4 * A := by
      have := o3 w wpos
      rw [hrw r hr.2] at this
      linarith
    have cost : walkWeight w (W w) ≤ walkWeight φ P - 2 * ρ + 2 * min ε ρ + D / 10 + 6 * A := by
      rcases (w3 w).2 with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h', min_eq_left h]; linarith
      · rw [h', min_eq_right h.le]; linarith
    have mε := min_le_left ε ρ
    have mρ := min_le_right ε ρ
    refine ⟨?_, by linarith [lowP Z hZ]⟩
    obtain ⟨r', r1, r2, r3, r4⟩ := fanGate_last H hZ
    rcases le_or_gt (g + 1) r' with hur | hur
    · have g2 := rung w hw hrw hs Z hZ r' r1 r2
      have g3 := hrmin r' (Finset.mem_Icc.2 ⟨hur, r1⟩)
      linarith
    · -- the offline walk reaches the last columns only over the link
      have noR : ∀ j, g + 1 ≤ j → j ≤ K → longRungsUse c Z (none, j) = 0 := fun j j1 j2 => r3 j (by omega) j2
      have twice : 2 ≤ longRungsUse c Z (some true, g) := by
        obtain ⟨i, i1, i2⟩ := fanLadders_left H hi hk hZ (u := g + 1) (v := K) hu le_rfl (by simp) noR fun h => absurd h (lt_irrefl _)
        rwa [show i = g by omega] at i2
      have twice' : (2 : ℝ) ≤ modesUse s(c true g, c true (g + 1)) Z := by exact_mod_cast twice
      obtain ⟨Z₀, z1, z2, z3⟩ : ∃ l', LooksWay G B (c false i₀) (c false k₀) l' ∧ (∀ y ∈ Z, ¬ FanLaddersPart c g K y → y ∈ l') ∧
          walkWeight φ l' + (modesUse s(c true g, c true (g + 1)) Z : ℝ) * φ s(c true g, c true (g + 1)) ≤ walkWeight φ Z := by
        have hZ' := hZ
        obtain ⟨hh, hl, hc, hm⟩ := hZ'
        cases Z with
        | nil => simp at hh
        | cons x l =>
          obtain rfl : x = c false i₀ := by simpa using hh
          exact (fanGate_excise H hφ0 hgK (H.node false hk) hend l _ hc hl fun j j1 j2 => noR j j1 j2).1 hsta
      obtain ⟨T, q1, q2, q3⟩ := longRungs_glue z1 o1
      have hT := hmin T (q1.tour fun v hv => by
        rw [q3]
        by_cases hN : FanLaddersPart c g K v
        · obtain ⟨j, j1, j2, rfl⟩ := hN
          exact Or.inr (o2 j j1 j2)
        · exact Or.inl (z2 v ((hZ.mem v).2 hv) hN))
      have k1 := o3 φ fun a b h => (hφ0 a b h).le
      rw [f1 r hr.2] at k1
      have k2 : ∑ j ∈ Finset.Ico (g + 1) K, rungsSide c φ true j ≤ D / 20 := by
        have : ∑ j ∈ Finset.Ico (g + 1) K, rungsSide c φ true j ≤ 2 * SB := by
          rw [hSB, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [f3 j (Finset.mem_Ico.1 hj).2]
          exact mul_le_mul_of_nonneg_right h2 (bpos j hj)
        linarith
      have k3 := fanGate_uses (ψ := fun E => θ * w E + (-1) * φ E) (fun x y h => a2 x y h) s(c true g, c true (g + 1)) Z hZ.chain
      rw [fanLadders_lin] at k3
      have k4 := mul_le_mul_of_nonneg_right twice' (a2 _ _ (H.side true hgK))
      have k5 := mul_le_mul_of_nonneg_right twice' (hφ0 _ _ (H.side true hgK)).le
      have k6 := mul_le_mul_of_nonneg_right h1 hε0
      rw [q2] at hT
      rcases le_total (ρ / 2) ε with h | h
      · linarith
      · linarith [hmin Z hZ, a2 _ _ (H.side true hgK)]

/-- **The same without knowledge**: the robot first walks along the short side and back. -/
theorem fanGate_fan [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hi : i₀ ≤ K) (hk : k₀ ≤ K) (hD0 : 0 ≤ D)
    (hD : ∀ i ≤ K, D ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i K, rungsSide c lo true j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w (W w) + D / 60 ≤ θ * walkWeight w Z + 14 * ∑ j ∈ Finset.range K, rungsSide c lo false j ∧
        walkWeight w (W w) ≤ θ * walkWeight lo Z + D / 10 + 14 * ∑ j ∈ Finset.range K, rungsSide c lo false j := by
  classical
  obtain ⟨l, l1, l2, l3⟩ := fanLadders_scan H hi
  obtain ⟨W, w1, w2, w3⟩ := looks_step (e := c false k₀) l1 (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ (ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w L + D / 60 ≤ walkWeight w l + (θ * walkWeight w Z + 10 * ∑ j ∈ Finset.range K, rungsSide c lo false j) ∧
        walkWeight w L ≤ walkWeight w l + (θ * walkWeight lo Z + D / 10 + 10 * ∑ j ∈ Finset.range K, rungsSide c lo false j))) fun ν => by
    by_cases hν : ∃ w₀, ChordsOk G B lo θ w₀ ∧ chordsSeen l (fun _ => 0) w₀ = ν
    · obtain ⟨w₀, hw₀, rfl⟩ := hν
      obtain ⟨W, w1, w2, w3⟩ := fanGate_core H h1 h2 hlo hi hk hD0 hD hw₀
      refine ⟨W, w1, fun w => looks_way (w2 w), fun w hsw => ⟨fun v hv => (looks_glue_mem l1.last (w2 w).head v).2 (Or.inr (((w2 w).mem v).2 hv)), fun hw Z hZ => ?_⟩⟩
      have seen : ∀ m ≤ K, ∀ E, c false m ∈ E → w E = w₀ E := fun m hm E hE => by
        rw [← looks_seen (hi := fun _ => 0) (w := w) (l2 m hm) hE, hsw, looks_seen (l2 m hm) hE]
      have := w3 w hw (fun m hm => seen m hm _ (by simp)) (fun j hj => seen j hj.le _ (by simp)) Z hZ
      rw [looks_glue_weight w l1.last (w2 w).head]
      constructor <;> linarith [this.1, this.2]
    · obtain ⟨T, hT⟩ := fanGate_tour H false false hi hk
      exact ⟨fun _ => T, modes_online_const _, fun _ => looks_way hT, fun w hsw => ⟨fun v hv => (looks_glue_mem l1.last hT.head v).2 (Or.inr ((hT.mem v).2 hv)), fun hw => absurd ⟨w, hw, hsw⟩ hν⟩⟩
  refine ⟨W, w1, fun w => (w2 w).tour (w3 w).1, fun w hw Z hZ => ?_⟩
  have k1 := (w3 w).2 hw Z hZ
  have k2 : walkWeight w l ≤ 4 * ∑ j ∈ Finset.range K, rungsSide c lo false j := by
    rw [l3]
    have : ∑ j ∈ Finset.range K, rungsSide c w false j ≤ 2 * ∑ j ∈ Finset.range K, rungsSide c lo false j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨f0, -, f2⟩ := (H.ok hlo hw).1 false j (Finset.mem_range.1 hj)
      exact f2.trans (mul_le_mul_of_nonneg_right h2 f0.le)
    linarith
  constructor <;> linarith [k1.1, k1.2]

end Fan

/-! ## A ladder is cut at a gap -/

section Split

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The nodes of the columns `m, …, m + n`. -/
def fanGateBlock (c : Bool → ℕ → V) (m n : ℕ) : Finset V := (Finset.univ ×ˢ Finset.range (n + 1)).image fun p : Bool × ℕ => c p.1 (m + p.2)

/-- Membership. -/
theorem fanGate_mem {m n : ℕ} {x : V} : x ∈ fanGateBlock c m n ↔ ∃ a, ∃ i ≤ n, c a (m + i) = x := by
  simp only [fanGateBlock, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, Nat.lt_succ_iff, Prod.exists]

/-- The columns are part of the ladder. -/
theorem fanGate_sub (H : RungsLadder G B K c) {m n : ℕ} (h : m + n ≤ K) : fanGateBlock c m n ⊆ B := fun x hx => by
  obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hx
  exact H.node a (by omega)

/-- **They are a ladder.** -/
theorem fanGate_block (H : RungsLadder G B K c) {m n : ℕ} (h : m + n ≤ K) : RungsLadder G (fanGateBlock c m n) n fun a i => c a (m + i) := by
  refine ⟨fun a b i j hi hj hij => ?_, fun x => fanGate_mem, fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ (by omega) (by omega) hij
    exact ⟨h1, by omega⟩
  · obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hxy.2.1
    obtain ⟨b, j, hj, rfl⟩ := fanGate_mem.1 hxy.2.2
    rcases H.link_cases (by omega) (by omega) ⟨hxy.1, H.node a (by omega), H.node b (by omega)⟩ with ⟨rfl, h2⟩ | ⟨rfl, h2 | h2⟩
    · exact Or.inl ⟨a, i, hi, rfl, by rw [h2]⟩
    · exact Or.inr ⟨a, i, by omega, Or.inl ⟨rfl, by rw [h2]; rfl⟩⟩
    · exact Or.inr ⟨a, j, by omega, Or.inr ⟨by rw [h2]; rfl, rfl⟩⟩
  · rcases hxy with ⟨a, i, hi, rfl, rfl⟩ | ⟨a, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(H.rung a (by omega)).1, fanGate_mem.2 ⟨a, i, hi, rfl⟩, fanGate_mem.2 ⟨!a, i, hi, rfl⟩⟩
    · exact ⟨(H.side a (show m + i < K by omega)).1, fanGate_mem.2 ⟨a, i, hi.le, rfl⟩, fanGate_mem.2 ⟨a, i + 1, hi, rfl⟩⟩
    · exact ⟨(H.side a (show m + i < K by omega)).1.symm, fanGate_mem.2 ⟨a, i + 1, hi, rfl⟩, fanGate_mem.2 ⟨a, i, hi.le, rfl⟩⟩

omit [DecidableEq V] in
/-- A way in a part is a way in the whole. -/
theorem fanGate_lift {B' : Finset V} (h : B' ⊆ B) {p q : V} {l : List V} (hl : LooksWay G B' p q l) : LooksWay G B p q l :=
  ⟨hl.head, hl.last, hl.chain.imp fun _ _ h' => ⟨h'.1, h h'.2.1, h h'.2.2⟩, fun v hv => h (hl.sub v hv)⟩

/-- **A walk that uses only one of the two side links of a gap splits** into a walk through the left part and a round trip through the right part; the ends lie on the left.  `p` and `q` are the ends of the link that it uses. -/
theorem fanGate_split (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (f : Bool) {t : V} (ht : t ∈ fanGateBlock c 0 j) :
    ∀ (l : List V) (x : V), (x :: l).IsChain (BranchLink G B) → (x :: l).getLast? = some t → modesUse s(c f j, c f (j + 1)) (x :: l) = 0 →
      (x ∈ fanGateBlock c 0 j → ∃ l₁ l₂, LooksWay G (fanGateBlock c 0 j) x t l₁ ∧ LooksWay G (fanGateBlock c (j + 1) (K - (j + 1))) (c (!f) (j + 1)) (c (!f) (j + 1)) l₂ ∧ (∀ y ∈ x :: l, y ∈ l₁ ∨ y ∈ l₂) ∧
        ((∃ y ∈ x :: l, y ∉ fanGateBlock c 0 j) → 2 ≤ modesUse s(c (!f) j, c (!f) (j + 1)) (x :: l)) ∧
        ∀ w, walkWeight w l₁ + walkWeight w l₂ + (modesUse s(c (!f) j, c (!f) (j + 1)) (x :: l) : ℝ) * w s(c (!f) j, c (!f) (j + 1)) = walkWeight w (x :: l)) ∧
      (x ∈ fanGateBlock c (j + 1) (K - (j + 1)) → ∃ l₁ l₂, LooksWay G (fanGateBlock c 0 j) (c (!f) j) t l₁ ∧ LooksWay G (fanGateBlock c (j + 1) (K - (j + 1))) x (c (!f) (j + 1)) l₂ ∧ (∀ y ∈ x :: l, y ∈ l₁ ∨ y ∈ l₂) ∧
        1 ≤ modesUse s(c (!f) j, c (!f) (j + 1)) (x :: l) ∧
        ∀ w, walkWeight w l₁ + walkWeight w l₂ + (modesUse s(c (!f) j, c (!f) (j + 1)) (x :: l) : ℝ) * w s(c (!f) j, c (!f) (j + 1)) = walkWeight w (x :: l)) := by
  set BL := fanGateBlock c 0 j with hBL
  set BR := fanGateBlock c (j + 1) (K - (j + 1)) with hBR
  have disj : ∀ {y}, y ∈ BL → y ∈ BR → False := fun {y} h1 h2 => by
    obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 h1
    obtain ⟨b, k, hk, h⟩ := fanGate_mem.1 h2
    have := (H.inj _ _ _ _ (by omega) (by omega) h).2
    omega
  have cover : ∀ {y}, y ∈ B → y ∈ BL ∨ y ∈ BR := fun {y} hy => by
    obtain ⟨a, i, hi, rfl⟩ := (H.mem y).1 hy
    rcases Nat.lt_or_ge j i with h | h
    · exact Or.inr (fanGate_mem.2 ⟨a, i - (j + 1), by omega, by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩)
    · exact Or.inl (fanGate_mem.2 ⟨a, i, h, by rw [Nat.zero_add]⟩)
  have hp : ∀ a, c a j ∈ BL := fun a => fanGate_mem.2 ⟨a, j, le_rfl, by rw [Nat.zero_add]⟩
  have hq : ∀ a, c a (j + 1) ∈ BR := fun a => fanGate_mem.2 ⟨a, 0, Nat.zero_le _, rfl⟩
  -- a link between the two parts
  have link : ∀ {x y}, BranchLink G B x y → x ∈ BL → y ∈ BR → ∃ a, x = c a j ∧ y = c a (j + 1) := fun {x y} hxy h1 h2 => by
    obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 h1
    obtain ⟨b, k, hk, rfl⟩ := fanGate_mem.1 h2
    rcases H.link_cases (by omega) (by omega) hxy with ⟨-, h⟩ | ⟨rfl, h | h⟩
    · omega
    · exact ⟨a, by rw [show 0 + i = j by omega], by rw [show j + 1 + k = j + 1 by omega]⟩
    · omega
  have inside : ∀ {x y a}, (x ∈ BL ∧ y ∈ BL) ∨ (x ∈ BR ∧ y ∈ BR) → s(x, y) ≠ s(c a j, c a (j + 1)) := fun {x y a} h hE => by
    rcases Sym2.eq_iff.1 hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.elim (fun h => disj h.2 (hq a)) fun h => disj (hp a) h.1
    · exact h.elim (fun h => disj h.1 (hq a)) fun h => disj (hp a) h.2
  intro l
  induction l with
  | nil =>
    intro x _ h2 _
    obtain rfl : x = t := by simpa using h2
    refine ⟨fun hx => ⟨[x], [c (!f) (j + 1)], ⟨rfl, rfl, by simp, by simpa using hx⟩, ⟨rfl, rfl, by simp, by simpa using hq _⟩, fun y hy => Or.inl hy, ?_, fun w => by simp [walkWeight, modesUse]⟩, fun hx => (disj ht hx).elim⟩
    rintro ⟨y, hy, hy'⟩
    exact absurd hx (List.mem_singleton.1 hy ▸ hy')
  | cons y l ih =>
    intro x h1 h2 h3
    rw [List.isChain_cons_cons] at h1
    rw [shortSides_use] at h3
    obtain ⟨ih1, ih2⟩ := ih y h1.2 (by simpa using h2) (by omega)
    have w0 : ∀ w, walkWeight w (x :: y :: l) = w s(x, y) + walkWeight w (y :: l) := fun w => rfl
    have side : ∀ {a}, s(x, y) = s(c a j, c a (j + 1)) → a = !f := fun {a} h => by
      by_contra hne
      obtain rfl : a = f := by cases a <;> cases f <;> simp_all
      rw [ite_eq_left h] at h3
      omega
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases cover h1.1.2.2 with hy | hy
      · obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := ih1 hy
        obtain ⟨M, n1, n2, n3⟩ := longRungs_glue (rungs_pair (B := BL) ⟨h1.1.1, hx, hy⟩) a1
        refine ⟨M, l₂, n1, a2, fun z hz => ?_, ?_, fun w => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inl (List.mem_of_mem_head? n1.head)
          · exact (a3 z hz).imp_left fun h => (n3 z).2 (Or.inr h)
        · rintro ⟨z, hz, hz'⟩
          rw [shortSides_use]
          rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd hx hz'
          · have := a4 ⟨z, hz, hz'⟩; omega
        · rw [shortSides_use, ite_eq_right (inside (Or.inl ⟨hx, hy⟩)), zero_add, w0, ← a5, n2, rungs_pair_weight]; ring
      · obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := ih2 hy
        obtain ⟨a, rfl, rfl⟩ := link h1.1 hx hy
        obtain rfl := side rfl
        refine ⟨l₁, l₂, a1, a2, fun z hz => ?_, fun _ => by rw [shortSides_use, ite_eq_left rfl]; omega, fun w => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inl (List.mem_of_mem_head? a1.head)
          · exact a3 z hz
        · rw [shortSides_use, ite_eq_left rfl, w0, ← a5]; push_cast; ring
    · rcases cover h1.1.2.2 with hy | hy
      · obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := ih1 hy
        obtain ⟨a, rfl, rfl⟩ := link (looks_symm h1.1) hy hx
        obtain rfl := side Sym2.eq_swap
        refine ⟨l₁, l₂, a1, a2, fun z hz => ?_, by rw [shortSides_use, ite_eq_left Sym2.eq_swap]; omega, fun w => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inr (List.mem_of_mem_head? a2.head)
          · exact a3 z hz
        · rw [shortSides_use, ite_eq_left Sym2.eq_swap, w0, ← a5, Sym2.eq_swap (a := c (!f) (j + 1))]; push_cast; ring
      · obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := ih2 hy
        obtain ⟨M, n1, n2, n3⟩ := longRungs_glue (rungs_pair (B := BR) ⟨h1.1.1, hx, hy⟩) a2
        refine ⟨l₁, M, a1, n1, fun z hz => ?_, by rw [shortSides_use]; omega, fun w => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact Or.inr (List.mem_of_mem_head? n1.head)
          · exact (a3 z hz).imp_right fun h => (n3 z).2 (Or.inr h)
        · rw [shortSides_use, ite_eq_right (inside (Or.inr ⟨hx, hy⟩)), zero_add, w0, ← a5, n2, rungs_pair_weight]; ring

omit [DecidableEq V] in
/-- A round trip can start at any of its nodes. -/
theorem fanGate_rotate {p q : V} {l : List V} (h : ModesTour G B p p l) (hq : q ∈ B) : ∃ l', ModesTour G B q q l' ∧ ∀ w, walkWeight w l' = walkWeight w l := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem ((h.mem q).2 hq)
  obtain ⟨c1, c2⟩ := fanGate_cut (looks_way h)
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue c2 c1
  refine ⟨M, m1.tour fun v hv => ?_, fun w => (m2 w).trans (by rw [modes_append_weight w X Y q]; ring)⟩
  have := (h.mem v).2 hv
  rw [m3]; simp at this ⊢; tauto

/-- **The split for walks through all nodes**: a walk through the left part, a round trip from the short side through the right part, and at least two uses of the link. -/
theorem fanGate_parts (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (f : Bool) {g e : V} (hg : g ∈ fanGateBlock c 0 j) (he : e ∈ fanGateBlock c 0 j) {Z : List V} (hZ : ModesTour G B g e Z) (h0 : longRungsUse c Z (some f, j) = 0) :
    ∃ Z₁ Z₂, ∃ n : ℕ, ModesTour G (fanGateBlock c 0 j) g e Z₁ ∧ ModesTour G (fanGateBlock c (j + 1) (K - (j + 1))) (c false (j + 1)) (c false (j + 1)) Z₂ ∧ 2 ≤ n ∧
      ∀ w, walkWeight w Z₁ + walkWeight w Z₂ + (n : ℝ) * rungsSide c w (!f) j = walkWeight w Z := by
  have disj : ∀ {y}, y ∈ fanGateBlock c 0 j → y ∈ fanGateBlock c (j + 1) (K - (j + 1)) → False := fun {y} h1 h2 => by
    obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 h1
    obtain ⟨b, k, hk, h⟩ := fanGate_mem.1 h2
    have := (H.inj _ _ _ _ (by omega) (by omega) h).2
    omega
  have hq : ∀ a, c a (j + 1) ∈ fanGateBlock c (j + 1) (K - (j + 1)) := fun a => fanGate_mem.2 ⟨a, 0, Nat.zero_le _, rfl⟩
  have hZ' := hZ
  obtain ⟨hh, hl, hc, hm⟩ := hZ'
  cases Z with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = g := by simpa using hh
    obtain ⟨l₁, l₂, a1, a2, a3, a4, a5⟩ := (fanGate_split H hj f he l _ hc hl h0).1 hg
    have t1 : ModesTour G (fanGateBlock c 0 j) x e l₁ := a1.tour fun v hv => (a3 v ((hm v).2 (fanGate_sub H (by omega) hv))).resolve_right fun h => disj hv (a2.sub v h)
    have t2 : ModesTour G (fanGateBlock c (j + 1) (K - (j + 1))) (c (!f) (j + 1)) (c (!f) (j + 1)) l₂ := a2.tour fun v hv => (a3 v ((hm v).2 (fanGate_sub H (by omega) hv))).resolve_left fun h => disj (a1.sub v h) hv
    obtain ⟨l₃, b1, b2⟩ := fanGate_rotate t2 (hq false)
    exact ⟨l₁, l₃, _, t1, b1, a4 ⟨_, (hm _).2 (H.node false (show j + 1 ≤ K from hj)), fun h => disj h (hq false)⟩, fun w => by rw [b2]; exact a5 w⟩

end Split

/-! ## The gain at one gap -/

section Gate

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

omit [DecidableEq V] in
/-- A short way across from the last column. -/
theorem fanGate_near (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i : ℕ} {d : ℝ} (hi : i ≤ K) (h : rungsRung c lo i + ∑ j ∈ Finset.Ico i K, rungsSide c lo true j < d) :
    ∃ l, LooksWay G B (c true K) (c false K) l ∧ walkWeight lo l ≤ d + ∑ j ∈ Finset.range K, rungsSide c lo false j := by
  obtain ⟨l₁, a1, a2⟩ := fanLadders_exit H le_rfl hi
  obtain ⟨l₂, b1, b2⟩ := fanGate_hub H hi le_rfl
  obtain ⟨M, m1, m2, -⟩ := longRungs_glue a1 b1
  refine ⟨M, m1, ?_⟩
  rw [m2, a2, min_eq_right hi, max_eq_left hi]
  linarith [b2 lo fun x y h => (hlo x y h).le]

omit [DecidableEq V] in
/-- The short sides of the two parts and the link at the gap. -/
theorem fanGate_sum (c : Bool → ℕ → V) (w : Sym2 V → ℝ) {j : ℕ} (hj : j < K) :
    ∑ i ∈ Finset.range j, rungsSide c w false i + ∑ i ∈ Finset.range (K - (j + 1)), rungsSide (fun a i => c a (j + 1 + (K - (j + 1) - i))) w false i = ∑ i ∈ (Finset.range K).erase j, rungsSide c w false i := by
  have e1 : ∑ i ∈ Finset.range (K - (j + 1)), rungsSide (fun a i => c a (j + 1 + (K - (j + 1) - i))) w false i = ∑ i ∈ Finset.Ico (j + 1) K, rungsSide c w false i := by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [rungsSide]
    rw [Sym2.eq_swap, show j + 1 + (K - (j + 1) - (K - (j + 1) - 1 - i + 1)) = j + 1 + i by omega, show j + 1 + (K - (j + 1) - (K - (j + 1) - 1 - i)) = j + 1 + i + 1 by omega]
  have e2 := Finset.sum_erase_add (Finset.range K) (fun i => rungsSide c w false i) (Finset.mem_range.2 hj)
  have e3 := Finset.sum_Ico_consecutive (fun i => rungsSide c w false i) (Nat.zero_le j) hj.le
  rw [Finset.sum_eq_sum_Ico_succ_bot hj, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at e3
  rw [e1]
  linarith

/-- **The gain at one gap, whatever the rungs are.**  The short side is light outside the gap `j` (at most `10⁻⁶` times its link at the gap), and the walks start and end on the short side on the left of the gap.  Then a plan costs at least
`1/2400` times the shorter link of the gap less than `θ` times every offline walk.  Nothing is asked of the rungs, of the long side, or of the number of columns. -/
theorem fanGate_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {j i₀ k₀ : ℕ} (hj : j < K) (hi : i₀ ≤ j) (hk : k₀ ≤ j)
    (hab : rungsSide c lo false j ≤ rungsSide c lo true j) (hA : 1000000 * ∑ i ∈ (Finset.range K).erase j, rungsSide c lo false i ≤ rungsSide c lo false j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i₀) (c false k₀) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i₀) (c false k₀) Z →
      walkWeight w (W w) + rungsSide c lo false j / 2400 ≤ θ * walkWeight w Z := by
  classical
  have hθ0 : 0 < θ := by linarith
  set a := rungsSide c lo false j with ha
  have ha0 : 0 < a := hlo _ _ (H.side false hj)
  have sideA : ∀ f, a ≤ rungsSide c lo f j := fun f => by cases f; exacts [le_rfl, hab]
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H false false (hi.trans hj.le) (hk.trans hj.le)) hlo
  by_cases hb : ∀ f, longRungsUse c P (some f, j) ≠ 0
  · -- the best walk uses both links: every offline walk shares one
    refine ⟨fun _ => P, modes_online_const _, fun _ => hP, fun w hw Z hZ => ?_⟩
    obtain ⟨f, hf⟩ := longRungs_gap H hZ hj
    have b1 := fanLadders_both H (by linarith) hw hP hZ f (F := {j}) (by simpa using hj) (by simpa using hb f) (by simpa using hf)
    rw [Finset.sum_singleton] at b1
    have b2 := mul_le_mul (show (2 : ℝ) / 3 ≤ θ - 1 by linarith) (sideA f) ha0.le (by linarith)
    have b3 := mul_le_mul_of_nonneg_left (hmin Z hZ) hθ0.le
    linarith
  push Not at hb
  obtain ⟨f, hf⟩ := hb
  set n := K - (j + 1) with hn
  have hsum := fanGate_sum c lo hj
  have HL : RungsLadder G (fanGateBlock c 0 j) j c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := j) (by omega)
  have HR := (fanGate_block H (m := j + 1) (n := n) (by omega)).turn
  have subL : fanGateBlock c 0 j ⊆ B := fanGate_sub H (by omega)
  have subR : fanGateBlock c (j + 1) n ⊆ B := fanGate_sub H (by omega)
  set cr : Bool → ℕ → V := fun a i => c a (j + 1 + (n - i)) with hcr
  have crn : ∀ a, cr a n = c a (j + 1) := fun a => by simp [hcr]
  have mono : ∀ {B' : Finset V}, B' ⊆ B → ∀ {x y}, BranchLink G B' x y → BranchLink G B x y := fun h _ _ h' => ⟨h'.1, h h'.2.1, h h'.2.2⟩
  have hg := HL.node false hi
  have he := HL.node false hk
  set AL := ∑ i ∈ Finset.range j, rungsSide c lo false i with hAL
  set AR := ∑ i ∈ Finset.range n, rungsSide cr lo false i with hAR
  have hAL0 : 0 ≤ AL := Finset.sum_nonneg fun i hi => (hlo _ _ (mono subL (HL.side false (Finset.mem_range.1 hi)))).le
  have hAR0 : 0 ≤ AR := Finset.sum_nonneg fun i hi => (hlo _ _ (mono subR (HR.side false (Finset.mem_range.1 hi)))).le
  rw [← hsum] at hA
  -- the crossing, there and back
  obtain ⟨SX, SY, DL, DR, o1, o2, x1, x2, dL0, dR0, dLR, dL, dR, hc⟩ : ∃ SX SY, ∃ DL DR : ℝ, ModesOnline SX ∧ ModesOnline SY ∧ (∀ w, LooksWay G B (c false j) (c false (j + 1)) (SX w)) ∧ (∀ w, LooksWay G B (c false (j + 1)) (c false j) (SY w)) ∧
      0 ≤ DL ∧ 0 ≤ DR ∧ DL + DR ≤ a / 20 ∧ (∀ i ≤ j, DL ≤ rungsRung c lo i + ∑ m ∈ Finset.Ico i j, rungsSide c lo true m) ∧ (∀ i ≤ n, DR ≤ rungsRung cr lo i + ∑ m ∈ Finset.Ico i n, rungsSide cr lo true m) ∧
        ∀ w, ChordsOk G B lo θ w → walkWeight w (SX w) + walkWeight w (SY w) ≤ 2 * rungsSide c w false j + 2 / 5 * a + 8 * (AL + AR) ∧
          walkWeight w (SX w) + walkWeight w (SY w) + a / 4 ≤ θ * (2 * rungsSide c w false j) + 8 * (AL + AR) ∧
          walkWeight w (SX w) + walkWeight w (SY w) + a / 1200 ≤ θ * (2 * rungsSide c w true j) + (DL + DR) / 60 + 8 * (AL + AR) := by
    have posL : ∀ i ≤ j, 0 ≤ rungsRung c lo i + ∑ m ∈ Finset.Ico i j, rungsSide c lo true m := fun i hi => add_nonneg (hlo _ _ (mono subL (HL.rung false hi))).le
      (Finset.sum_nonneg fun m hm => (hlo _ _ (mono subL (HL.side true (Finset.mem_Ico.1 hm).2))).le)
    have posR : ∀ i ≤ n, 0 ≤ rungsRung cr lo i + ∑ m ∈ Finset.Ico i n, rungsSide cr lo true m := fun i hi => add_nonneg (hlo _ _ (mono subR (HR.rung false hi))).le
      (Finset.sum_nonneg fun m hm => (hlo _ _ (mono subR (HR.side true (Finset.mem_Ico.1 hm).2))).le)
    have far : ∀ DL DR : ℝ, DL + DR = a / 20 → ∀ w, ChordsOk G B lo θ w →
        walkWeight w [c false j, c false (j + 1)] + walkWeight w [c false (j + 1), c false j] ≤ 2 * rungsSide c w false j + 2 / 5 * a + 8 * (AL + AR) ∧
          walkWeight w [c false j, c false (j + 1)] + walkWeight w [c false (j + 1), c false j] + a / 4 ≤ θ * (2 * rungsSide c w false j) + 8 * (AL + AR) ∧
          walkWeight w [c false j, c false (j + 1)] + walkWeight w [c false (j + 1), c false j] + a / 1200 ≤ θ * (2 * rungsSide c w true j) + (DL + DR) / 60 + 8 * (AL + AR) := fun DL DR k3 w hw => by
      obtain ⟨-, a1, a2⟩ := (H.ok hlo hw).1 false j hj
      obtain ⟨-, b1, -⟩ := (H.ok hlo hw).1 true j hj
      have e1 : w s(c false j, c false (j + 1)) = rungsSide c w false j := rfl
      rw [rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c false (j + 1)), e1]
      have c1 := mul_le_mul_of_nonneg_right h1 (ha0.le.trans a1)
      have c2 := mul_le_mul_of_nonneg_left (hab.trans b1) hθ0.le
      have a1 : a ≤ rungsSide c w false j := a1
      have a2 : rungsSide c w false j ≤ θ * a := a2
      exact ⟨by linarith, by linarith, by linarith⟩
    have pair := fun _ : Sym2 V → ℝ => rungs_pair (H.side false hj)
    have pair' := fun _ : Sym2 V → ℝ => rungs_pair (looks_symm (H.side false hj))
    by_cases nL : ∃ i ≤ j, rungsRung c lo i + ∑ m ∈ Finset.Ico i j, rungsSide c lo true m < a / 20
    swap
    · push Not at nL
      exact ⟨_, _, a / 20, 0, modes_online_const _, modes_online_const _, pair, pair', by linarith, le_rfl, (add_zero _).le, nL, posR, far _ _ (add_zero _)⟩
    by_cases nR : ∃ i ≤ n, rungsRung cr lo i + ∑ m ∈ Finset.Ico i n, rungsSide cr lo true m < a / 20
    swap
    · push Not at nR
      exact ⟨_, _, 0, a / 20, modes_online_const _, modes_online_const _, pair, pair', le_rfl, by linarith, (zero_add _).le, posL, nR, far _ _ (zero_add _)⟩
    obtain ⟨i, i1, i2⟩ := nL
    obtain ⟨k, k1, k2⟩ := nR
    obtain ⟨lL, l1, l2⟩ := fanGate_near HL (fun x y h => hlo x y (mono subL h)) i1 i2
    obtain ⟨lR, r1, r2⟩ := fanGate_near HR (fun x y h => hlo x y (mono subR h)) k1 k2
    have l1 := fanGate_lift subL l1
    have r1 := fanGate_lift subR r1
    change LooksWay G B (cr true n) (cr false n) lR at r1
    rw [crn, crn] at r1
    have up : ∀ {p q : V} {l : List V}, LooksWay G B p q l → walkWeight lo l ≤ a / 20 + (AL + AR) → ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ 2 * (a / 20 + (AL + AR)) := fun hl h w hw => by
      have a1 : walkWeight w _ ≤ θ * walkWeight lo _ := walkWeight_le_mul (fun a b h => (hw a b h).2) _ hl.chain
      have a2 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hl.chain)
      linarith
    have uL := up l1 (by linarith)
    have uR := up r1 (by linarith)
    obtain ⟨SX, s1, s2, s3⟩ := shortSides_cross (Ok := ChordsOk G B lo θ) (H.side false hj) (ladders_reverse l1) (H.side true hj) r1 (fun w hw => by rw [looks_reverse]; exact uL w hw) uR
    obtain ⟨SY, t1, t2, t3⟩ := shortSides_cross (Ok := ChordsOk G B lo θ) (looks_symm (H.side false hj)) (ladders_reverse r1) (looks_symm (H.side true hj)) l1 (fun w hw => by rw [looks_reverse]; exact uR w hw) uL
    refine ⟨SX, SY, 0, 0, s1, t1, s2, t2, le_rfl, le_rfl, by linarith, posL, posR, fun w hw => ?_⟩
    have a1 := s3 w hw
    have a2 := t3 w hw
    rw [Sym2.eq_swap (a := c false (j + 1)), Sym2.eq_swap (a := c true (j + 1))] at a2
    have b1 := ((H.ok hlo hw).1 false j hj).2.1
    have b2 := ((H.ok hlo hw).1 true j hj).2.1
    have b1 : a ≤ rungsSide c w false j := b1
    have m1 : min (w s(c false j, c false (j + 1))) (w s(c true j, c true (j + 1))) ≤ rungsSide c w false j := min_le_left _ _
    have m2 : min (w s(c false j, c false (j + 1))) (w s(c true j, c true (j + 1))) ≤ rungsSide c w true j := min_le_right _ _
    have c1 := mul_le_mul_of_nonneg_right h1 (ha0.le.trans b1)
    have c2 := mul_le_mul_of_nonneg_right h1 (ha0.le.trans (hab.trans b2))
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the plans for the two parts
  obtain ⟨WL, l1, l2, l3⟩ := fanGate_fan HL h1 h2 (fun x y h => hlo x y (mono subL h)) hi hk dL0 dL
  obtain ⟨WR, r1, r2, r3⟩ := fanGate_fan HR h1 h2 (fun x y h => hlo x y (mono subR h)) (le_refl n) (le_refl n) dR0 dR
  change ∀ w, ModesTour G (fanGateBlock c (j + 1) n) (cr false n) (cr false n) (WR w) at r2
  change ∀ w, ChordsOk G (fanGateBlock c (j + 1) n) lo θ w → ∀ Z, ModesTour G (fanGateBlock c (j + 1) n) (cr false n) (cr false n) Z → _ at r3
  rw [crn] at r2 r3
  obtain ⟨h, q1, q2⟩ := fanGate_hub HL hi le_rfl
  have q1 := fanGate_lift subL q1
  obtain ⟨T1, u1, v1, w1, z1⟩ := fanGate_then (modes_online_const h) (fun _ => q1) o1 x1
  obtain ⟨T2, u2, v2, w2, z2⟩ := fanGate_then u1 v1 r1 fun w => fanGate_lift subR (looks_way (r2 w))
  obtain ⟨T3, u3, v3, w3, z3⟩ := fanGate_then u2 v2 o2 x2
  obtain ⟨T4, u4, v4, w4, z4⟩ := fanGate_then u3 v3 (modes_online_const h.reverse) fun _ => ladders_reverse q1
  obtain ⟨T5, u5, v5, w5, z5⟩ := fanGate_then u4 v4 l1 fun w => fanGate_lift subL (looks_way (l2 w))
  refine ⟨T5, u5, fun w => (v5 w).tour fun v hv => ?_, fun w hw Z hZ => ?_⟩
  · obtain ⟨b, i, hiK, rfl⟩ := (H.mem v).1 hv
    rw [z5, z4, z3, z2]
    rcases Nat.lt_or_ge j i with h' | h'
    · exact Or.inl (Or.inl (Or.inl (Or.inr (((r2 w).mem _).2 (fanGate_mem.2 ⟨b, i - (j + 1), by omega, by rw [show j + 1 + (i - (j + 1)) = i by omega]⟩)))))
    · exact Or.inr (((l2 w).mem _).2 (HL.node b h'))
  have okL : ChordsOk G (fanGateBlock c 0 j) lo θ w := fun x y h => hw x y (mono subL h)
  have okR : ChordsOk G (fanGateBlock c (j + 1) n) lo θ w := fun x y h => hw x y (mono subR h)
  have hub : walkWeight w h ≤ 2 * AL := by
    refine (q2 w fun x y h => ((hlo x y (mono subL h)).trans_le (okL x y h).1).le).trans ?_
    rw [hAL, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨f0, -, f2⟩ := (HL.ok (fun x y h => hlo x y (mono subL h)) okL).1 false i (Finset.mem_range.1 hi)
    exact f2.trans (mul_le_mul_of_nonneg_right h2 f0.le)
  have cost : walkWeight w (T5 w) ≤ 4 * AL + (walkWeight w (SX w) + walkWeight w (SY w)) + walkWeight w (WR w) + walkWeight w (WL w) := by
    rw [w5, w4, w3, w2, w1, looks_reverse]; linarith
  obtain ⟨g1, g2, g3⟩ := hc w hw
  obtain ⟨-, a1, a2⟩ := (H.ok hlo hw).1 false j hj
  have a1 : a ≤ rungsSide c w false j := a1
  have a2 : rungsSide c w false j ≤ θ * a := a2
  have wside : ∀ f, 0 ≤ rungsSide c w f j := fun f => ((H.ok hlo hw).1 f j hj).1.le.trans ((H.ok hlo hw).1 f j hj).2.1
  by_cases hz : ∃ f', longRungsUse c Z (some f', j) = 0
  · -- the offline walk uses one side
    obtain ⟨f', hf'⟩ := hz
    obtain ⟨Z₁, Z₂, m, y1, y2, y3, y4⟩ := fanGate_parts H hj f' hg he hZ hf'
    have b1 := (l3 w okL Z₁ y1).1
    have b2 := (r3 w okR Z₂ y2).1
    have b3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ m by exact_mod_cast y3) (wside (!f'))
    have b4 := mul_le_mul_of_nonneg_left (show walkWeight w Z₁ + walkWeight w Z₂ + 2 * rungsSide c w (!f') j ≤ walkWeight w Z by rw [← y4 w]; linarith) hθ0.le
    cases f'
    · simp only [Bool.not_false] at b4
      linarith
    · simp only [Bool.not_true] at b4
      linarith
  · -- it uses both sides, so it shares the link with the plan
    push Not at hz
    obtain ⟨P₁, P₂, m, y1, y2, y3, y4⟩ := fanGate_parts H hj f hg he hP hf
    have b1 := (l3 w okL P₁ y1).2
    have b2 := (r3 w okR P₂ y2).2
    have b3 := mul_le_mul (show (2 : ℝ) ≤ m by exact_mod_cast y3) (sideA (!f)) ha0.le (Nat.cast_nonneg _)
    have b4 := y4 lo
    have b5 := fanGate_uses (ψ := fun E => 1 * w E + (-1) * lo E) (fun x y h => by linarith [(hw x y h).1]) (oppositeEdge c (some false, j)) Z hZ.chain
    rw [fanLadders_lin] at b5
    have b6 : (1 : ℝ) ≤ modesUse (oppositeEdge c (some false, j)) Z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hz false)
    have e1 : w (oppositeEdge c (some false, j)) = rungsSide c w false j := rfl
    have e2 : lo (oppositeEdge c (some false, j)) = a := rfl
    rw [e1, e2] at b5
    have b7 := mul_le_mul_of_nonneg_right b6 (by linarith : 0 ≤ 1 * rungsSide c w false j + (-1) * a)
    have b8 := hmin Z hZ
    have b9 := mul_le_mul_of_nonneg_left (show walkWeight lo P₁ + walkWeight lo P₂ + 2 * a + (rungsSide c w false j - a) ≤ walkWeight w Z by linarith) hθ0.le
    have d1 := mul_nonneg (by linarith : 0 ≤ 2 - θ) (by linarith : 0 ≤ θ * a - rungsSide c w false j)
    have d2 := mul_nonneg hθ0.le (mul_nonneg (by linarith : 0 ≤ θ - 5 / 3) ha0.le)
    have d3 := mul_le_mul_of_nonneg_right h1 ha0.le
    linarith

end Gate

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **Ladders with one gap that matters.**  At the gap `j` the link on the side `false` is at most as long as the other one, by any factor; the other links of the side `false` together have at most `10⁻⁶` times its lower weight.  `g` and `e` lie on the
side `false`, on the left of the gap.  Nothing is asked of the rungs, of the other links of the side `true`, of the number of columns, or of the upper ends. -/
def FanGate (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (j : ℕ), RungsLadder G B K c ∧ j < K ∧ rungsSide c lo false j ≤ rungsSide c lo true j ∧
    1000000 * ∑ i ∈ (Finset.range K).erase j, rungsSide c lo false i ≤ rungsSide c lo false j ∧ ∃ i ≤ j, ∃ k ≤ j, g = c false i ∧ e = c false k

/-- **A plan with ratio `θ - 10⁻³¹`** on these ladders, for `5/3 ≤ θ ≤ 2`. -/
theorem FanGate.plan [Fintype V] [DecidableEq V] (h : FanGate G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 31) W := by
  obtain ⟨K, c, j, H, hj, hab, hA, i, hi, k, hk, rfl, rfl⟩ := h
  by_cases hL : ∀ Q, ModesTour G B (c false i) (c false k) Q → 10000000000000 * ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ walkWeight lo Q
  · exact FanLaddersAny.plan ⟨K, c, Finset.range K, H, subset_rfl, fun j hj h => absurd (Finset.mem_range.2 hj) h, hL⟩ (H.node false (hi.trans hj.le)) (H.node false (hk.trans hj.le)) h1 h2 hlo
  push Not at hL
  obtain ⟨Q, hQ, hL⟩ := hL
  obtain ⟨W, w1, w2, w3⟩ := fanGate_gain H h1 h2 hlo hj hi hk hab hA
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  have e2 := Finset.sum_erase_add (Finset.range K) (fun i => rungsSide c lo false i) (Finset.mem_range.2 hj)
  have ha0 : 0 < rungsSide c lo false j := hlo _ _ (H.side false hj)
  have a1 := w3 w hw Z hZ
  have a2 := w3 w hw Q hQ
  have a3 : walkWeight w Q ≤ θ * walkWeight lo Q := walkWeight_le_mul (fun u v h => (hw u v h).2) Q hQ.chain
  have q0 := fanLadders_nonneg hlo hQ.chain
  have z0 : 0 ≤ walkWeight w Z := fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain
  have hQa : walkWeight lo Q ≤ 20000000000000 * rungsSide c lo false j := by linarith
  rcases le_total (walkWeight w Z) (4 * walkWeight lo Q) with h | h
  · linarith
  · have b3 := mul_le_mul_of_nonneg_right h1 z0
    have b4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ θ)
    have c1 := mul_le_mul_of_nonneg_right h2 q0
    have c2 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ θ)
    linarith

/-- **The ratio on these ladders**: at most `min(ϑ, 2) - 10⁻³¹` for `5/3 ≤ ϑ ≤ 2`, whatever the rungs, the long side and the number of columns are. -/
theorem fanGate_ratio {I : Instance} (h : FanGate I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 31)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 31 := by
  rw [min_eq_left h2]
  obtain ⟨W, hW⟩ := h.plan h1 h2 fun a b hab => I.known.lo_pos _ hab.1
  exact (fanLaddersRule_plan (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩).2

end Ratio

/-! ## Example: rungs that fall by the factor 2 from column to column, away from the gap -/

section Example

/-- The distance of column `i` from the gap `j`. -/
def fanGateFar (j i : ℕ) : ℕ := if i ≤ j then j - i else i - (j + 1)

/-- **Rungs that fall by the factor `2` per column on both sides of the gap `j`**: the rung of column `i` has the lower end `2 ^ (-distance)`; both links of the gap and all other long links have `1`; the other short links have `1 / (10⁶ K)`.  All
intervals have the factor `θ`; `s` and `t` are the first node of the short side and the one at the gap.  Such an instance exists for all `1 ≤ j < K`; it lies in the class, and its rungs have a peak: they are without a peak of more than `ρ`
(`FanLaddersFlat`) only if `ρ ≥ 2 ^ min(j, K - j - 1)`. -/
theorem fanGate_falling {K j : ℕ} (hj0 : 1 ≤ j) (hj : j < K) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ K c ∧ I.vartheta = θ ∧ (∀ i ≤ K, rungsRung c I.lo i = (1 / 2) ^ fanGateFar j i) ∧ (∀ i < K, rungsSide c I.lo true i = 1) ∧
      (∀ i < K, rungsSide c I.lo false i = if i = j then (1 : ℝ) else 1 / (1000000 * K)) ∧ FanGate I.G Finset.univ I.lo I.s I.t ∧ ∀ ρ, FanLaddersFlat c I.lo K ρ → 2 ^ min j (K - (j + 1)) ≤ ρ := by
  have H := rungsGraph_ladder K
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H (fun i => (1 / 2 : ℝ) ^ fanGateFar j i) (fun i => if i = j then 1 else 1 / (1000000 * K)) fun _ => 1
  have pos : ∀ a b, BranchLink (rungsGraph K) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; positivity) fun a i hi => by
    cases a
    · rw [f2 i hi]; split_ifs <;> positivity
    · rw [f3 i hi]; exact one_pos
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
            t := rungsNode K false j
            s_ne_t := fun h => by have := (rungsNode_inj (Nat.zero_le _) hj.le h).2; omega }, rungsNode K, H, ?_, f1, f3, f2, ?_, fun ρ hρ => ?_⟩
  · have : Nonempty (rungsGraph K).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph K).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  · refine ⟨K, rungsNode K, j, H, hj, ?_, ?_, 0, Nat.zero_le _, j, le_rfl, rfl, rfl⟩
    · rw [f2 j hj, f3 j hj, ite_eq_left rfl]
    · show 1000000 * ∑ i ∈ (Finset.range K).erase j, rungsSide (rungsNode K) φ false i ≤ rungsSide (rungsNode K) φ false j
      rw [f2 j hj, ite_eq_left rfl]
      have a1 : ∑ i ∈ (Finset.range K).erase j, rungsSide (rungsNode K) φ false i = ∑ i ∈ (Finset.range K).erase j, 1 / (1000000 * (K : ℝ)) := Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_erase, Finset.mem_range] at hi
        rw [f2 i hi.2, ite_eq_right hi.1]
      have a2 : ∑ i ∈ (Finset.range K).erase j, 1 / (1000000 * (K : ℝ)) ≤ ∑ i ∈ Finset.range K, 1 / (1000000 * (K : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      have a4 : ∑ i ∈ Finset.range K, 1 / (1000000 * (K : ℝ)) = K * (1 / (1000000 * K)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have a3 : (K : ℝ) * (1 / (1000000 * K)) = 1 / 1000000 := by field_simp
      rw [a1]; linarith [a4 ▸ a3]
  · have hρ := hρ 0 j K (Nat.zero_le _) hj.le le_rfl
    change rungsRung (rungsNode K) φ j ≤ ρ * rungsRung (rungsNode K) φ 0 ∨ rungsRung (rungsNode K) φ j ≤ ρ * rungsRung (rungsNode K) φ K at hρ
    rw [f1 j hj.le, f1 0 (Nat.zero_le _), f1 K le_rfl, show fanGateFar j j = 0 by simp [fanGateFar], show fanGateFar j 0 = j by simp [fanGateFar],
      show fanGateFar j K = K - (j + 1) by unfold fanGateFar; exact ite_eq_right (by omega), pow_zero] at hρ
    have key : ∀ m, (1 : ℝ) ≤ ρ * (1 / 2) ^ m → (2 : ℝ) ^ m ≤ ρ := fun m h => by
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ m)
      rwa [one_mul, mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one] at this
    rcases hρ with h | h
    · exact (pow_le_pow_right₀ (by norm_num) (min_le_left _ _)).trans (key _ h)
    · exact (pow_le_pow_right₀ (by norm_num) (min_le_right _ _)).trans (key _ h)

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
