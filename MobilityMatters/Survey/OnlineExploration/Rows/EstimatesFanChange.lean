module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanHubs
@[expose] public section

/-!
# Online exploration, variant `estimates`: every ladder whose short side changes once, an absolute constant

Hub task #7684 (continues `EstimatesFanHubs`, #7681), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for a gain that is an absolute part of the rungs at the changes for **all** ladders, or a family that forces `min(ϑ, 2)`.  **Neither is reached.**  Proved is the case of **one** change of the short side, with a rung of
any weight there, any long links next to it and any two ends (case (b) of #7681).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `5/3 ≤ ϑ ≤ 2`.  The shorter link lies on the side `a` in the gaps before column `q`, and on the other side in the gaps behind it, by any factor.

1. **The ratio** (`fanChange_ratio`) is at most `min(ϑ, 2) - 10⁻⁴⁸¹`.  Nothing is asked of the rungs, the long links, the number of gaps, or `s` and `t`.  `fanChange_example` gives the instances.  For `q = K` there is no change, and this is `fanSides_ratio_short` up to the constant.
2. **The gain** (`fanChange_gain`): let `W` be at most the price of each way along the side `a` to some column, over the rung there, and along the other side.  Then an online plan gains `W / 10²⁶⁸`.  With the best column `i`, `W` is the rung `i` and the links on the way.
3. **A cut that is seen, up to one link** (`fanChange_cut`), in **any** graph: every walk through all nodes uses a link of the cut, these links are at least `μ` long, and a round trip of price at most `μ / 200` sees all of them but one.  Then there is a gain of `μ / 200`.

## Proof

*The cut* (`fanChange_cut`).  After the round trip the robot takes a nearly best walk (for the lower ends) over a seen link that is cheap, at most `4/3` of its lower end.  If there is none, it takes a nearly best walk over the unseen link `E₀`, if there is one, and otherwise a best walk.  In the first case it saves at the cheap link.
Otherwise an offline walk pays a dear link, or it uses `E₀` as the robot does, and a link that both use gains, or it is not nearly best.

*A chain* (`fanChange_omit`, `fanChange_four`, `fanChange_chain`).  If the links on one side are short in some columns and the rungs there long, a nearly best walk leaves out at most three of these links: with four there are two of them with neither end of the walk between them, and then visiting these nodes along the side is cheaper.
So the best walk and an offline walk both use all links in one of seven disjoint sets.

*A segment that grows* (`fanChange_stage`, `fanChange_grow`).  A segment of one side takes in the next link while it is at most `400` times what was passed.  It stops with long links at its ends, or after seven stages it is a chain.

*One change.*  Let the short links be light against `W`; otherwise `fanSides_gain` is enough.  Then the rungs near column `q` are long (`FanChange.rungs`).

* The robot reaches the side `a` before the change cheaply (`fanChange_near`).  The side `a` is prolonged behind `q`, and the other side to the left of `q`, each until it stops.  The cut between them consists of the rungs in the columns that both sides share, and one link at each end.  From the side `a` the robot sees all of it but one link.
* It starts on the long side before the change (`fanChange_long`).  A segment around the start grows.  If a rung there is cheap or the segment reaches column `q`, the first case applies, for the second one read from right to left (`FanChange.turn`).  If not, all links out of the segment are long, and they are seen.
* A start behind the change is the same, read from right to left (`fanChange_heavy`).

*The ratio.*  If the shortest way is light against every tour, `FanHubs.plan` (#7681) is used with this way; otherwise `W` is a fixed part of a best tour.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "One change" means `FanChange`: `q ≤ K`, the shorter links on the side `a` before column `q` and on the other side behind it, the short links together at most `D`, each way through the ladder at least `W`.

| source | Lean | status |
|---|---|---|
| (none) a link that a walk uses | `fanChange_used` | PROVED (hypotheses: weights between the lower ends and `θ` times these; the walk uses the link) |
| (none) a cut seen up to one link, any graph | `fanChange_cut` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, lower ends `> 0`, a tour exists, a round trip of price at most `μ / 200` with `μ > 0`, each tour uses a link of the cut, the links of the cut are at least `μ` and all but `E₀` are seen) |
| (none) a walk folded along a map | `fanChange_fold` | PROVED (hypotheses: each step is lost or becomes a link, and saves `ψ`; the image of the first node is in the block) |
| (none) the steps of a walk without a link | `fanChange_unused` | PROVED (hypothesis: the walk does not use the link) |
| (none) two links left out | `fanChange_omit` | PROVED (hypotheses: `RungsLadder`, a tour without the links `m < n` of a side, no end of the tour on this side between them, rungs there at least `ν ≥ 0`, links of this side there at least as long as those across) |
| (none) four links left out | `fanChange_four` | PROVED (hypotheses: ladder data, both ends in the ladder, a tour, `ν ≥ 0`, links of the side in the columns `i, …, k ≤ K` together at most `τ` and at least as long as those across, rungs there at least `ν`, four of the links left out) |
| (none) the gain at a chain | `fanChange_chain` | PROVED (hypotheses: ladder data, a tour exists, `5/3 ≤ θ`, `γ > 0`, as before with rungs at least `4 τ`, seven disjoint sets of the links, each at least `γ`) |
| (none) one stage, seven stages | `fanChange_stage`, `fanChange_grow` | PROVED (hypotheses: `C > 0`, a first segment; for the first its sum is at most `s + C` with `s ≥ 0`, for the second the numbers are `≥ 0` and the sum is at most `C`) |
| (none) smaller gain, larger bound | `FanChangeGain.mono`, `FanChange.mono` | PROVED (hypothesis: the inequality) |
| (none) read from right to left | `fanChange_turned`, `FanChange.turn` | PROVED (hypotheses: `i ≤ K`; one change) |
| (none) the rungs near the change | `FanChange.rungs` | PROVED (hypotheses: ladder data, one change) |
| (none) the start is near to the short side | `fanChange_near` | PROVED (hypotheses: ladder data, one change, a tour exists, `5/3 ≤ θ ≤ 2`, `D > 0`, `W ≥ 10⁶⁰ D`, a way of price at most `D` from the start to a node of the side `a` up to column `q`) |
| (none) the start on the long side | `fanChange_long` | PROVED (hypotheses: ladder data, one change, a tour exists, `5/3 ≤ θ ≤ 2`, `D > 0`, `W ≥ 10⁹² D`, the start on the side `!a` in a column up to `q`) |
| (none) any start | `fanChange_half`, `fanChange_heavy` | PROVED (hypotheses: as before; for the first the start in a column up to `q`, for the second in the ladder) |
| (none) the gain, one change | `fanChange_gain` | PROVED (hypotheses: ladder data, one change, `5/3 ≤ θ ≤ 2`, both ends in the ladder) |
| (none) the ratio, one change (case (b) of #7681, the partial result asked for in #7684) | `fanChange_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `q ≤ K`, link on the side `a` at most the other one in each gap before `q` and at least the other one in each gap behind it, `5/3 ≤ ϑ ≤ 2`) |
| (none) the instances | `fanChange_example` | PROVED (hypotheses: `q ≤ n`, rungs and short links `> 0`, `ε j ≤ l j`, `5/3 ≤ θ ≤ 2`, two different nodes of the ladder for the ends) |
| (none) a gain that is an absolute part of `S`, any number of changes; all ladders | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none with one change for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Two or more changes of the short side with heavy rungs at them.**  This is what is left for ladders and `5/3 ≤ ϑ ≤ 2`: for every choice `f` of sides with the shorter links, `f` changes at least twice, and the rungs at the changes are neither light together against every tour nor at most `10` times the short links (`EstimatesFanHubs`).
  The plans here make one decision, at a cut near `s`; with many changes the rung there can be a small part of a best tour, and a decision at many changes is needed.
* `ϑ > 2` and `ϑ < 5/3`.  Graphs that are not ladders (only `fanChange_cut` holds in any graph).  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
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

/-! ## A cut that the robot sees, up to one link -/

section Cut

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo w : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- A walk that uses the link `E`: what it saves against `θ` times its lower price, and what it pays above its lower price, is at least the part of this one link. -/
theorem fanChange_used (hw : ChordsOk G B lo θ w) {T : List V} (hT : T.IsChain (BranchLink G B)) {E : Sym2 V} (hE : modesUse E T ≠ 0) :
    walkWeight w T + (θ * lo E - w E) ≤ θ * walkWeight lo T ∧ walkWeight lo T + (w E - lo E) ≤ walkWeight w T := by
  have hl : lo E ≤ w E ∧ w E ≤ θ * lo E := by
    induction E with
    | _ x y => exact hw x y (fanTwoGates_link T hT hE)
  have h1 : (1 : ℝ) ≤ modesUse E T := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hE
  have a1 := fanGate_uses (ψ := fun E => θ * lo E + -1 * w E) (fun a b h => by linarith [(hw a b h).2]) E T hT
  have a2 := fanGate_uses (ψ := fun E => 1 * w E + -1 * lo E) (fun a b h => by linarith [(hw a b h).1]) E T hT
  rw [fanLadders_lin] at a1 a2
  have b1 := le_mul_of_one_le_left (show 0 ≤ θ * lo E + -1 * w E by linarith [hl.2]) h1
  have b2 := le_mul_of_one_le_left (show 0 ≤ 1 * w E + -1 * lo E by linarith [hl.1]) h1
  exact ⟨by linarith, by linarith⟩

/-- **A cut that is seen, up to one link, gives a gain.**  Every walk through all nodes uses one of the links `C`; these are at least `μ` long, and a round trip `l` of price at most `μ / 200` sees all of them but `E₀`.  Then there is an online plan with a gain of `μ / 200`.
(After the round trip the robot takes a nearly best walk over a seen link that is cheap; if there is none, a nearly best walk over `E₀`; if there is none, a best walk.  An offline walk then uses a dear link, or `E₀` as the robot does, or it is not nearly best.) -/
theorem fanChange_cut [Fintype V] {C : Sym2 V → Prop} {E₀ : Sym2 V} {l : List V} {μ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T)
    (hl : LooksWay G B g g l) (hμ : 0 < μ) (hδ : 200 * walkWeight lo l ≤ μ) (hC : ∀ Z, ModesTour G B g e Z → ∃ E, C E ∧ modesUse E Z ≠ 0) (hbig : ∀ x y, BranchLink G B x y → C s(x, y) → μ ≤ lo s(x, y))
    (hseen : ∀ E, C E → E ≠ E₀ → ∃ x ∈ l, x ∈ E) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + μ / 200 ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  obtain ⟨a, ha⟩ : ∃ a, a = μ / 100 := ⟨_, rfl⟩
  have pick : ∀ E, ∃ T, ModesTour G B g e T ∧ ((∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0) → modesUse E T ≠ 0 ∧ ∀ Z, ModesTour G B g e Z → modesUse E Z ≠ 0 → walkWeight lo T ≤ walkWeight lo Z + a) := fun E => by
    by_cases h : ∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0
    · have hne : {x | ∃ Z, (ModesTour G B g e Z ∧ modesUse E Z ≠ 0) ∧ walkWeight lo Z = x}.Nonempty := by
        obtain ⟨Z, hZ⟩ := h; exact ⟨_, Z, hZ, rfl⟩
      have hb : BddBelow {x | ∃ Z, (ModesTour G B g e Z ∧ modesUse E Z ≠ 0) ∧ walkWeight lo Z = x} := ⟨walkWeight lo P, by
        rintro x ⟨Z, hZ, rfl⟩; exact hmin Z hZ.1⟩
      obtain ⟨x, ⟨T, hT, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (show 0 < a by rw [ha]; positivity))
      exact ⟨T, hT.1, fun _ => ⟨hT.2, fun Z hZ hE => by linarith [csInf_le hb ⟨Z, ⟨hZ, hE⟩, rfl⟩]⟩⟩
    · exact ⟨P, hP, fun h' => absurd h' h⟩
  choose T t1 t2 using pick
  let good : Sym2 V → Prop := fun E => (∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0) ∧ walkWeight lo (T E) ≤ walkWeight lo P + 6 * a
  let F₀ : List V := if (∃ Z, ModesTour G B g e Z ∧ modesUse E₀ Z ≠ 0) ∧ walkWeight lo (T E₀) ≤ walkWeight lo P + 2 * a then T E₀ else P
  let F : (Sym2 V → ℝ) → List V := fun ν => if h : ∃ E, C E ∧ E ≠ E₀ ∧ good E ∧ ν E ≤ 4 / 3 * lo E then T h.choose else F₀
  have f0 : ModesTour G B g e F₀ := by dsimp only [F₀]; split_ifs; exacts [t1 _, hP]
  have f1 : ∀ ν, ModesTour G B g e (F ν) := fun ν => by dsimp only [F]; split_ifs; exacts [t1 _, f0]
  obtain ⟨W, o1, o2, o3⟩ := looks_step (e := e) hl (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ walkWeight w L = walkWeight w l + walkWeight w (F (chordsSeen l (fun _ => 0) w))) fun ν =>
    ⟨_, modes_online_const (F ν), fun _ => looks_way (f1 ν), fun w hw => ⟨fun v hv => (looks_glue_mem hl.last (f1 ν).head v).2 (Or.inr (((f1 ν).mem v).2 hv)), by rw [hw]; exact looks_glue_weight w hl.last (f1 ν).head⟩⟩
  refine ⟨W, o1, fun w => (o2 w).tour (o3 w).1, fun w hw Z hZ => ?_⟩
  rw [(o3 w).2]
  have hθ : 0 ≤ θ := by linarith
  have up : ∀ Q, ModesTour G B g e Q → walkWeight w Q ≤ θ * walkWeight lo Q := fun Q hQ => walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
  have dn : walkWeight lo Z ≤ walkWeight w Z := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    linarith
  have big : ∀ E, C E → ∀ Q, ModesTour G B g e Q → modesUse E Q ≠ 0 → μ ≤ lo E ∧ lo E ≤ w E := fun E hE Q hQ hu => by
    induction E with
    | _ x y => exact ⟨hbig x y (fanTwoGates_link Q hQ.chain hu) hE, (hw x y (fanTwoGates_link Q hQ.chain hu)).1⟩
  have lt : walkWeight w l ≤ a := by
    have a1 := walkWeight_le_mul (fun a b h => (hw a b h).2) l hl.chain
    have a2 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hl.chain)
    rw [ha]; linarith
  have mZ := hmin Z hZ
  have mul : ∀ x y : ℝ, x ≤ y → θ * x ≤ θ * y := fun x y h => mul_le_mul_of_nonneg_left h hθ
  have a0 : 0 < a := by rw [ha]; positivity
  have aμ : μ = 100 * a := by rw [ha]; ring
  have θa := mul_le_mul_of_nonneg_right h1 a0.le
  have θa' := mul_le_mul_of_nonneg_right h2 a0.le
  have θl : ∀ x : ℝ, 0 ≤ x → 5 / 3 * x ≤ θ * x := fun x hx => mul_le_mul_of_nonneg_right h1 hx
  set ν := chordsSeen l (fun _ => 0) w with hν
  by_cases h : ∃ E, C E ∧ E ≠ E₀ ∧ good E ∧ ν E ≤ 4 / 3 * lo E
  · obtain ⟨c1, c2, ⟨c3, c4⟩, c5⟩ := h.choose_spec
    have hF : F ν = T h.choose := dite_eq_left h
    rw [hF]
    set E := h.choose with hE
    obtain ⟨x, hx, hxE⟩ := hseen E c1 c2
    rw [hν, looks_seen hx hxE] at c5
    have d1 := (fanChange_used hw (t1 E).chain (t2 E c3).1).1
    have d2 := (big E c1 _ (t1 E) (t2 E c3).1).1
    have d3 := θl (lo E) (by linarith)
    have d4 := mul _ _ c4
    have d5 := mul _ _ (mZ.trans dn)
    linarith
  · have hF : F ν = F₀ := dite_eq_right h
    rw [hF]
    have e1 : walkWeight lo F₀ ≤ walkWeight lo P + 2 * a := by
      dsimp only [F₀]; split_ifs with h'
      exacts [h'.2, by linarith]
    have e2 := up _ f0
    have e3 := mul _ _ e1
    obtain ⟨E, hE, hZE⟩ := hC Z hZ
    obtain ⟨b1, b2⟩ := big E hE Z hZ hZE
    have b3 := (fanChange_used hw hZ.chain hZE).2
    have hex : ∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0 := ⟨Z, hZ, hZE⟩
    have b4 := (t2 E hex).2 Z hZ hZE
    by_cases h0 : E = E₀
    · subst h0
      by_cases hg : walkWeight lo (T E) ≤ walkWeight lo P + 2 * a
      · have hF0 : F₀ = T E := ite_eq_left ⟨hex, hg⟩
        rw [hF0] at e1 e2 e3 ⊢
        have d1 := (fanChange_used hw (t1 E).chain (t2 E hex).1).1
        have d2 := mul _ _ (show walkWeight lo P + (w E - lo E) ≤ walkWeight w Z by linarith)
        have d3 := θl (w E) (by linarith)
        linarith
      · have hF0 : F₀ = P := ite_eq_right fun h => hg h.2
        rw [hF0] at e2 ⊢
        have d2 := mul _ _ (show walkWeight lo P + a ≤ walkWeight w Z by linarith)
        linarith
    · by_cases hg : good E
      · have d1 : 4 / 3 * lo E < w E := by
          by_contra hc
          obtain ⟨x, hx, hxE⟩ := hseen E hE h0
          exact h ⟨E, hE, h0, hg, by rw [hν, looks_seen hx hxE]; exact not_lt.1 hc⟩
        have d2 := mul _ _ (show walkWeight lo P + 33 * a ≤ walkWeight w Z by linarith)
        linarith
      · have d1 : walkWeight lo P + 6 * a < walkWeight lo (T E) := not_le.1 fun hc => hg ⟨hex, hc⟩
        have d2 := mul _ _ (show walkWeight lo P + 5 * a ≤ walkWeight w Z by linarith)
        linarith

end Cut

/-! ## A chain of short links with long rungs -/

section Chain

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo ψ : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **A walk folded along a map `p` of the nodes**: a step is lost, or becomes a step of the block; `ψ` is what it saves. -/
theorem fanChange_fold {p : V → V} : ∀ (l : List V) (u : V), (u :: l).IsChain (fun u v => p v ∈ B ∧ ((p u = p v ∧ ψ s(u, v) ≤ lo s(u, v)) ∨ (BranchLink G B (p u) (p v) ∧ lo s(p u, p v) + ψ s(u, v) ≤ lo s(u, v)))) → (u :: l).getLast? = some e → p u ∈ B →
    ∃ l', LooksWay G B (p u) (p e) l' ∧ walkWeight lo l' + walkWeight ψ (u :: l) ≤ walkWeight lo (u :: l) ∧ ∀ v ∈ u :: l, p v ∈ l'
  | [], u, _, hl, hu => by
    obtain rfl : u = e := by simpa using hl
    exact ⟨[p u], ⟨rfl, rfl, List.isChain_singleton _, by simpa using hu⟩, by simp [walkWeight], by simp⟩
  | v :: l, u, hc, hl, hu => by
    obtain ⟨⟨hv, h⟩, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨l', a1, a2, a3⟩ := fanChange_fold l v hc (by simpa using hl) hv
    have e1 : walkWeight ψ (u :: v :: l) = ψ s(u, v) + walkWeight ψ (v :: l) := rfl
    have e2 : walkWeight lo (u :: v :: l) = lo s(u, v) + walkWeight lo (v :: l) := rfl
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
      refine ⟨l', a1, by linarith, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [h]; exact a3 v (by simp)
      · exact a3 x hx
    · obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair h) a1
      refine ⟨M, m1, by rw [m2, rungs_pair_weight]; linarith, fun x hx => (m3 _).2 ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl (by simp)
      · exact Or.inr (a3 x hx)

variable [DecidableEq V]

/-- The steps of a walk that leaves out a link. -/
theorem fanChange_unused {R : V → V → Prop} (E : Sym2 V) : ∀ l : List V, l.IsChain R → modesUse E l = 0 → l.IsChain fun x y => R x y ∧ s(x, y) ≠ E
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: l, hc, h => by
    rw [List.isChain_cons_cons] at hc ⊢
    rw [shortSides_use] at h
    refine ⟨⟨hc.1, fun hE => ?_⟩, fanChange_unused E (b :: l) hc.2 (by omega)⟩
    rw [ite_eq_left hE] at h; omega

/-- **Two links left out on the same side**, at the gaps `m < n`.  If the walk does not start or end on this side in the columns between them, the rungs there cost at least `ν`, and the links of this side there are the longer ones, then there is a walk that is cheaper by `ν`, up to twice the links between the two columns.
(The walk is folded to the other side, and visits these nodes from column `m`.  Unlike in `fanLadders_omit` nothing is asked of the other side elsewhere.) -/
theorem fanChange_omit (H : RungsLadder G B K c) {a : Bool} {m n : ℕ} (hmn : m < n) (hn : n < K) {Q : List V} (hQ : ModesTour G B g e Q) (h1 : longRungsUse c Q (some a, m) = 0) (h2 : longRungsUse c Q (some a, n) = 0)
    (hg : ∀ x, m < x → x ≤ n → g ≠ c a x) (he : ∀ x, m < x → x ≤ n → e ≠ c a x) {ν : ℝ} (hν : 0 ≤ ν) (hr : ∀ x, m < x → x ≤ n → ν ≤ rungsRung c lo x) (hs : ∀ j, m < j → j < n → rungsSide c lo (!a) j ≤ rungsSide c lo a j) :
    ∃ Q', ModesTour G B g e Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * ∑ j ∈ Finset.Ico m n, rungsSide c lo a j := by
  classical
  let p : V → V := fun v => if h : ∃ x, m < x ∧ x ≤ n ∧ v = c a x then c (!a) h.choose else v
  let ψ : Sym2 V → ℝ := fun E => if ∃ x, m < x ∧ x ≤ n ∧ E = s(c a x, c (!a) x) then ν else 0
  have na : (!a) ≠ a := by cases a <;> simp
  have pin : ∀ x, m < x → x ≤ n → p (c a x) = c (!a) x := fun x x1 x2 => by
    have h : ∃ y, m < y ∧ y ≤ n ∧ c a x = c a y := ⟨x, x1, x2, rfl⟩
    have e1 : p (c a x) = c (!a) h.choose := dite_eq_left h
    rw [e1, ← (H.inj _ _ _ _ (by omega) (by have := h.choose_spec; omega) h.choose_spec.2.2).2]
  have pout : ∀ v, (∀ x, m < x → x ≤ n → v ≠ c a x) → p v = v := fun v hv => dite_eq_right fun ⟨x, x1, x2, x3⟩ => hv x x1 x2 x3
  have pc : ∀ b j, j ≤ K → ¬ (b = a ∧ m < j ∧ j ≤ n) → p (c b j) = c b j := fun b j hj hn' => pout _ fun x x1 x2 h => by
    obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj (by omega) h
    exact hn' ⟨rfl, x1, x2⟩
  have ψle : ∀ E, ψ E ≤ ν := fun E => by dsimp only [ψ]; split_ifs; exacts [le_rfl, hν]
  have ψ0 : ∀ E, 0 ≤ ψ E := fun E => by dsimp only [ψ]; split_ifs; exacts [hν, le_rfl]
  have ψr : ∀ b j, j ≤ K → ¬ (m < j ∧ j ≤ n) → ψ s(c b j, c (!b) j) = 0 := fun b j hj h => ite_eq_right fun ⟨x, x1, x2, x3⟩ => by
    rcases Sym2.eq_iff.1 x3 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> · have := (H.inj _ _ _ _ hj (by omega) h3).2; omega
  have ψs : ∀ b j, j < K → ψ s(c b j, c b (j + 1)) = 0 := fun b j hj => ite_eq_right fun ⟨x, x1, x2, x3⟩ => by
    rcases Sym2.eq_iff.1 x3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    · have := (H.inj _ _ _ _ hj.le (by omega) h3).2
      have := (H.inj _ _ _ _ hj (by omega) h4).2
      omega
  let S : V → V → Prop := fun u v => (p u = p v ∧ ψ s(u, v) ≤ lo s(u, v)) ∨ (BranchLink G B (p u) (p v) ∧ lo s(p u, p v) + ψ s(u, v) ≤ lo s(u, v))
  have Ssymm : ∀ u v, S u v → S v u := fun u v h => by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h.symm, by rw [Sym2.eq_swap]; exact h'⟩
    · exact Or.inr ⟨looks_symm h, by rw [Sym2.eq_swap, Sym2.eq_swap (a := v)]; exact h'⟩
  have Srung : ∀ b j, j ≤ K → S (c b j) (c (!b) j) := fun b j hj => by
    by_cases h : m < j ∧ j ≤ n
    · refine Or.inl ⟨?_, (ψle _).trans (by rw [rungs_rung lo]; exact hr j h.1 h.2)⟩
      by_cases hb : b = a
      · subst hb
        rw [pin j h.1 h.2, pc _ j hj fun h => na h.1]
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        rw [pc _ j hj fun h => na h.1, Bool.not_not, pin j h.1 h.2]
    · refine Or.inr ?_
      rw [pc _ j hj fun h' => h h'.2, pc _ j hj fun h' => h h'.2, ψr b j hj h]
      exact ⟨H.rung b hj, by linarith⟩
  have Sside : ∀ b j, j < K → s(c b j, c b (j + 1)) ≠ oppositeEdge c (some a, m) → s(c b j, c b (j + 1)) ≠ oppositeEdge c (some a, n) → S (c b j) (c b (j + 1)) := fun b j hj n1 n2 => by
    refine Or.inr ?_
    rw [ψs b j hj]
    by_cases hb : b = a
    · subst hb
      have k1 : j ≠ m := fun h => n1 (by rw [h]; rfl)
      have k2 : j ≠ n := fun h => n2 (by rw [h]; rfl)
      by_cases h : m < j ∧ j < n
      · rw [pin j h.1 h.2.le, pin (j + 1) (by omega) (by omega)]
        exact ⟨H.side _ hj, by rw [add_zero]; exact hs j h.1 h.2⟩
      · rw [pc _ j hj.le (by omega), pc _ (j + 1) hj (by omega)]
        exact ⟨H.side _ hj, by linarith⟩
    · rw [pc _ j hj.le fun h => hb h.1, pc _ (j + 1) hj fun h => hb h.1]
      exact ⟨H.side _ hj, by linarith⟩
  have pB : ∀ v ∈ B, p v ∈ B := fun v hv => by
    obtain ⟨b, j, hj, rfl⟩ := (H.mem v).1 hv
    by_cases h : b = a ∧ m < j ∧ j ≤ n
    · obtain ⟨rfl, x1, x2⟩ := h
      rw [pin j x1 x2]; exact H.node _ hj
    · rw [pc _ _ hj h]; exact hv
  have hch : Q.IsChain fun u v => p v ∈ B ∧ S u v := by
    refine (fanChange_unused _ Q (fanChange_unused _ Q hQ.chain h1) h2).imp fun u v h => ⟨pB v h.1.1.2.2, ?_⟩
    obtain ⟨⟨h, n1⟩, n2⟩ := h
    rcases (H.link _ _).1 h with ⟨b, j, hj, rfl, rfl⟩ | ⟨b, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Srung b j hj
    · exact Sside b j hj n1 n2
    · rw [Sym2.eq_swap] at n1 n2
      exact Ssymm _ _ (Sside b j hj n1 n2)
  obtain ⟨l', a1, a2, a3⟩ : ∃ l', LooksWay G B g e l' ∧ walkWeight lo l' + walkWeight ψ Q ≤ walkWeight lo Q ∧ ∀ v ∈ Q, p v ∈ l' := by
    have hh := hQ.head
    have hl := hQ.last
    cases Q with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = g := by simpa using hh
      have := fanChange_fold (G := G) (lo := lo) (ψ := ψ) l x hch hl (pB _ ((hQ.mem x).1 (by simp)))
      rwa [pout x hg, pout e he] at this
  have hψ : ν ≤ walkWeight ψ Q := by
    obtain ⟨x, hx, hu⟩ : ∃ x ∈ oppositeCut K (fun b j => b = a ∧ m < j ∧ j ≤ n), longRungsUse c Q x ≠ 0 := by
      by_contra hc
      push Not at hc
      have := longRungs_cut H _ hQ hc (a := a) (b := a) (i := n) (k := m) hn.le (by omega)
      simp only [true_and] at this
      omega
    obtain ⟨x, j⟩ := x
    obtain ⟨x1, x2⟩ := opposite_mem_cut.1 hx
    rw [opposite_links] at x1
    rcases x with _ | b
    · have hj : m < j ∧ j ≤ n := by
        by_contra hc
        exact x2 (by simp only [oppositeTail, oppositeHead]; tauto)
      have f1 := fanGate_uses (G := G) (B := B) (ψ := ψ) (fun _ _ _ => ψ0 _) (oppositeEdge c (none, j)) Q hQ.chain
      have f2 : ψ (oppositeEdge c (none, j)) = ν := ite_eq_left ⟨j, hj.1, hj.2, by
        change s(c false j, c true j) = _
        cases a
        · rfl
        · exact Sym2.eq_swap⟩
      rw [f2] at f1
      have f3 : (1 : ℝ) ≤ modesUse (oppositeEdge c (none, j)) Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu
      exact (le_mul_of_one_le_left hν f3).trans f1
    · exfalso
      simp only [oppositeTail, oppositeHead] at x2
      by_cases hb : b = a
      · subst hb
        have : j = m ∨ j = n := by
          simp only [true_and] at x2; omega
        rcases this with rfl | rfl
        exacts [hu h1, hu h2]
      · exact x2 (by simp [hb])
  obtain ⟨m0, m1, m2, m3, m4⟩ := fanLadders_leg H a hmn.le hn.le
  obtain ⟨M, n1, n2, n3⟩ := longRungs_glue m1 m2
  have hm : c a m ∈ l' := by
    have := a3 _ ((hQ.mem _).2 (H.node a (by omega : m ≤ K)))
    rwa [pc a m (by omega) (by omega)] at this
  obtain ⟨T, t1, t2, t3⟩ := fanLadders_add (φ := lo) a1 hm n1
  refine ⟨T, t1.tour fun y hy => (t2 y).2 ?_, by rw [t3, n2, looks_reverse, m3]; linarith⟩
  obtain ⟨b, j, hj, rfl⟩ := (H.mem y).1 hy
  by_cases h : b = a ∧ m < j ∧ j ≤ n
  · obtain ⟨rfl, x1, x2⟩ := h
    exact Or.inr ((n3 _).2 (Or.inl (m4 j x1.le x2)))
  · have := a3 _ ((hQ.mem _).2 hy)
    rw [pc b j hj h] at this
    exact Or.inl this

/-- **A walk that leaves out four links of a chain** is not nearly best, if the rungs of the chain are long. -/
theorem fanChange_four (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {a : Bool} {i k : ℕ} (hk : k ≤ K) {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : ∑ j ∈ Finset.Ico i k, rungsSide c lo a j ≤ τ)
    (hr : ∀ x, i ≤ x → x ≤ k → ν ≤ rungsRung c lo x) (hs : ∀ j, i ≤ j → j < k → rungsSide c lo (!a) j ≤ rungsSide c lo a j) {Q : List V} (hQ : ModesTour G B g e Q)
    (h4 : 4 ≤ ((Finset.Ico i k).filter fun j => longRungsUse c Q (some a, j) = 0).card) : ∃ Q', ModesTour G B g e Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * τ := by
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq h4
  have o1 : ∀ x : Fin 4, (i ≤ t.orderEmbOfFin hc x ∧ t.orderEmbOfFin hc x < k) ∧ longRungsUse c Q (some a, t.orderEmbOfFin hc x) = 0 := fun x => by
    have := Finset.mem_filter.1 (ht (t.orderEmbOfFin_mem hc x))
    exact ⟨Finset.mem_Ico.1 this.1, this.2⟩
  have o2 : ∀ x y : Fin 4, x < y → t.orderEmbOfFin hc x < t.orderEmbOfFin hc y := fun x y h => (t.orderEmbOfFin hc).strictMono h
  obtain ⟨b, y, hy, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b', z, hz, rfl⟩ := (H.mem e).1 he
  have key : ∀ m n, i ≤ m → m < n → n < k → longRungsUse c Q (some a, m) = 0 → longRungsUse c Q (some a, n) = 0 → ¬ (m < y ∧ y ≤ n) → ¬ (m < z ∧ z ≤ n) → ∃ Q', ModesTour G B (c b y) (c b' z) Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * τ :=
    fun m n k1 k2 k3 u1 u2 k4 k5 => by
      obtain ⟨Q', q1, q2⟩ := fanChange_omit H k2 (by omega) hQ u1 u2 (fun x x1 x2 h => k4 (by have := (H.inj _ _ _ _ hy (by omega) h).2; omega)) (fun x x1 x2 h => k5 (by have := (H.inj _ _ _ _ hz (by omega) h).2; omega)) hν
        (fun x x1 x2 => hr x (by omega) (by omega)) fun j j1 j2 => hs j (by omega) (by omega)
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => rungsSide c lo a j) (Finset.Ico_subset_Ico k1 k3.le) fun j hj _ => (hlo _ _ (H.side a (show j < K by have := Finset.mem_Ico.1 hj; omega))).le
      exact ⟨Q', q1, by linarith⟩
  have s1 := o2 0 1 (by decide)
  have s2 := o2 1 2 (by decide)
  have s3 := o2 2 3 (by decide)
  obtain ⟨p0, u0⟩ := o1 0
  obtain ⟨p1, u1⟩ := o1 1
  obtain ⟨p2, u2⟩ := o1 2
  obtain ⟨p3, u3⟩ := o1 3
  by_cases c1 : ¬ (t.orderEmbOfFin hc 0 < y ∧ y ≤ t.orderEmbOfFin hc 1) ∧ ¬ (t.orderEmbOfFin hc 0 < z ∧ z ≤ t.orderEmbOfFin hc 1)
  · exact key _ _ p0.1 s1 p1.2 u0 u1 c1.1 c1.2
  by_cases c2 : ¬ (t.orderEmbOfFin hc 1 < y ∧ y ≤ t.orderEmbOfFin hc 2) ∧ ¬ (t.orderEmbOfFin hc 1 < z ∧ z ≤ t.orderEmbOfFin hc 2)
  · exact key _ _ p1.1 s2 p2.2 u1 u2 c2.1 c2.2
  exact key _ _ p2.1 s3 p3.2 u2 u3 (by omega) (by omega)

/-- **The gain at a chain.**  The links on the side `a` in the columns `i, …, k` are together at most `τ`, each rung there costs at least `4 τ`, and seven disjoint sets of these links are at least `γ` long each.  Then the best walk for the lower ends gains `γ / 2`: it leaves out at most three links, and so does a nearly best
offline walk, so both use all links of one of the sets. -/
theorem fanChange_chain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) {a : Bool} {i k : ℕ} (hk : k ≤ K) {τ γ : ℝ}
    (hγ : 0 < γ) (hτ : ∑ j ∈ Finset.Ico i k, rungsSide c lo a j ≤ τ) (hr : ∀ x, i ≤ x → x ≤ k → 4 * τ ≤ rungsRung c lo x) (hs : ∀ j, i ≤ j → j < k → rungsSide c lo (!a) j ≤ rungsSide c lo a j) {F : ℕ → Finset ℕ}
    (hF : ∀ l < 7, F l ⊆ Finset.Ico i k ∧ γ ≤ ∑ j ∈ F l, rungsSide c lo a j) (hd : ∀ l < 7, ∀ l' < l, Disjoint (F l') (F l)) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + γ / 2 ≤ θ * walkWeight w Z := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  refine ⟨_, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have hg : g ∈ B := (hP.mem g).1 (List.mem_of_mem_head? hP.head)
  have he : e ∈ B := (hP.mem e).1 (List.mem_of_getLast? hP.last)
  have pos : ∀ j ∈ Finset.Ico i k, 0 ≤ rungsSide c lo a j := fun j hj => (hlo _ _ (H.side a (show j < K by have := Finset.mem_Ico.1 hj; omega))).le
  have γτ : γ ≤ τ := ((hF 0 (by omega)).2.trans (Finset.sum_le_sum_of_subset_of_nonneg (hF 0 (by omega)).1 fun j hj _ => pos j hj)).trans hτ
  have hθ : 0 ≤ θ := by linarith
  have mul : ∀ x y : ℝ, x ≤ y → θ * x ≤ θ * y := fun x y h => mul_le_mul_of_nonneg_left h hθ
  have up := walkWeight_le_mul (fun a b h => (hw a b h).2) P hP.chain
  have dn : walkWeight lo Z ≤ walkWeight w Z := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    linarith
  have mZ := hmin Z hZ
  set MP := (Finset.Ico i k).filter fun j => longRungsUse c P (some a, j) = 0 with hMP
  set MZ := (Finset.Ico i k).filter fun j => longRungsUse c Z (some a, j) = 0 with hMZ
  have cP : MP.card ≤ 3 := by
    by_contra h
    obtain ⟨Q', q1, q2⟩ := fanChange_four H hlo hg he hk (by linarith) hτ hr hs hP (Nat.lt_of_not_le h)
    linarith [hmin Q' q1]
  by_cases cZ : 4 ≤ MZ.card
  · obtain ⟨Q', q1, q2⟩ := fanChange_four H hlo hg he hk (by linarith) hτ hr hs hZ cZ
    have b1 := mul _ _ (show walkWeight lo P + 2 * γ ≤ walkWeight w Z by linarith [hmin Q' q1])
    have b2 := mul_le_mul_of_nonneg_right h1 hγ.le
    linarith
  obtain ⟨l, hl, hdis⟩ : ∃ l < 7, ∀ j ∈ F l, j ∉ MP ∪ MZ := by
    by_contra hc
    push Not at hc
    choose! f f1 f2 using hc
    have b1 := Finset.card_le_card_of_injOn (s := Finset.range 7) (t := MP ∪ MZ) f (fun l hl => f2 l (Finset.mem_range.1 hl)) (by
      intro x hx y hy hxy
      have hx := Finset.mem_range.1 (Finset.mem_coe.1 hx)
      have hy := Finset.mem_range.1 (Finset.mem_coe.1 hy)
      rcases lt_trichotomy x y with h | h | h
      · exact absurd (hxy ▸ f1 y hy) (Finset.disjoint_left.1 (hd y hy x h) (f1 x hx))
      · exact h
      · exact absurd (hxy ▸ f1 x hx) (Finset.disjoint_left.1 (hd x hx y h) (f1 y hy)))
    have b2 := Finset.card_union_le MP MZ
    rw [Finset.card_range] at b1
    omega
  obtain ⟨f1, f2⟩ := hF l hl
  have sub : F l ⊆ Finset.range K := fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 (f1 hj); omega)
  have uP : ∀ j ∈ F l, longRungsUse c P (some a, j) ≠ 0 := fun j hj h => hdis j hj (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨f1 hj, h⟩))
  have uZ : ∀ j ∈ F l, longRungsUse c Z (some a, j) ≠ 0 := fun j hj h => hdis j hj (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨f1 hj, h⟩))
  have b1 := fanLadders_used (φ := fun E => θ * lo E + -1 * w E) H (fun a b h => by linarith [(hw a b h).2]) hP a sub uP
  have b2 := fanLadders_used (φ := fun E => 1 * w E + -1 * lo E) H (fun a b h => by linarith [(hw a b h).1]) hZ a sub uZ
  rw [fanLadders_lin] at b1 b2
  have e1 : ∑ j ∈ F l, rungsSide c (fun E => θ * lo E + -1 * w E) a j = θ * ∑ j ∈ F l, rungsSide c lo a j - ∑ j ∈ F l, rungsSide c w a j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [rungsSide]; ring
  have e2 : ∑ j ∈ F l, rungsSide c (fun E => 1 * w E + -1 * lo E) a j = ∑ j ∈ F l, rungsSide c w a j - ∑ j ∈ F l, rungsSide c lo a j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [rungsSide]; ring
  rw [e1] at b1
  rw [e2] at b2
  have b3 : ∑ j ∈ F l, rungsSide c lo a j ≤ ∑ j ∈ F l, rungsSide c w a j := Finset.sum_le_sum fun j hj => (hw _ _ (H.side a (Finset.mem_range.1 (sub hj)))).1
  have b4 := mul _ _ (show walkWeight lo P + (∑ j ∈ F l, rungsSide c w a j - ∑ j ∈ F l, rungsSide c lo a j) ≤ walkWeight w Z by linarith)
  have b5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ∑ j ∈ F l, rungsSide c w a j by linarith)
  linarith

end Chain

/-! ## A segment that grows over short links -/

section Grow

variable {u : ℕ → ℝ} {N : ℕ} {C : ℝ}

/-- One stage: the segment grows while a link next to it is at most `400` times what was passed (and `C`); it stops, or it is longer by `C`. -/
theorem fanChange_stage (hC : 0 < C) {s : ℝ} (hs : 0 ≤ s) : ∀ (d i k : ℕ), i + (N - k) = d → i ≤ k → k ≤ N → ∑ j ∈ Finset.Ico i k, u j ≤ s + C →
    ∃ i' k', i' ≤ i ∧ k ≤ k' ∧ k' ≤ N ∧ ∑ j ∈ Finset.Ico i' k', u j ≤ 401 * (s + 2 * C) ∧
      (((i' = 0 ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u (i' - 1)) ∧ (k' = N ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u k')) ∨ s + C ≤ ∑ j ∈ Finset.Ico i' k', u j) := by
  intro d
  induction d with
  | zero =>
    intro i k hd hik hk h
    exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inl ⟨Or.inl (by omega), Or.inl (by omega)⟩⟩
  | succ d ih =>
    intro i k hd hik hk h
    by_cases c0 : s + C ≤ ∑ j ∈ Finset.Ico i k, u j
    · exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inr c0⟩
    by_cases c1 : i = 0 ∨ 400 * (∑ j ∈ Finset.Ico i k, u j + C) < u (i - 1)
    · by_cases c2 : k = N ∨ 400 * (∑ j ∈ Finset.Ico i k, u j + C) < u k
      · exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inl ⟨c1, c2⟩⟩
      · push Not at c2
        have e1 := Finset.sum_Ico_succ_top hik u
        by_cases c3 : s + C ≤ ∑ j ∈ Finset.Ico i (k + 1), u j
        · exact ⟨i, k + 1, le_rfl, by omega, by omega, by linarith, Or.inr c3⟩
        · obtain ⟨i', k', r1, r2, r3, r4⟩ := ih i (k + 1) (by omega) (by omega) (by omega) (by linarith)
          exact ⟨i', k', r1, by omega, r3, r4⟩
    · push Not at c1
      have e1 := Finset.sum_eq_sum_Ico_succ_bot (show i - 1 < k by omega) u
      rw [show i - 1 + 1 = i by omega] at e1
      by_cases c3 : s + C ≤ ∑ j ∈ Finset.Ico (i - 1) k, u j
      · exact ⟨i - 1, k, by omega, le_rfl, hk, by linarith, Or.inr c3⟩
      · obtain ⟨i', k', r1, r2, r3, r4⟩ := ih (i - 1) k (by omega) (by omega) hk (by linarith)
        exact ⟨i', k', by omega, r2, r3, r4⟩

/-- **The segment stops, or it is a chain**: after `n` stages it has stopped, or it holds `n` disjoint sets of links that are at least `C` long each.  It has grown by the factor `10⁴ⁿ` at most. -/
theorem fanChange_grow (hC : 0 < C) (hu : ∀ j < N, 0 ≤ u j) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ N) (h0 : ∑ j ∈ Finset.Ico i k, u j ≤ C) : ∀ n : ℕ, ∃ i' k', i' ≤ i ∧ k ≤ k' ∧ k' ≤ N ∧ ∑ j ∈ Finset.Ico i' k', u j ≤ 10 ^ (4 * n) * C ∧
    (((i' = 0 ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u (i' - 1)) ∧ (k' = N ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u k')) ∨
      ∃ F : ℕ → Finset ℕ, (∀ l < n, F l ⊆ Finset.Ico i' k' \ Finset.Ico i k ∧ C ≤ ∑ j ∈ F l, u j) ∧ ∀ l < n, ∀ l' < l, Disjoint (F l') (F l))
  | 0 => ⟨i, k, le_rfl, le_rfl, hk, by simpa using h0, Or.inr ⟨fun _ => ∅, fun l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩⟩
  | n + 1 => by
    obtain ⟨i', k', r1, r2, r3, r4, r5⟩ := fanChange_grow hC hu hik hk h0 n
    have p1 : (1 : ℝ) ≤ 10 ^ (4 * n) := one_le_pow₀ (by norm_num)
    have p2 : (10 : ℝ) ^ (4 * (n + 1)) = 10 ^ (4 * n) * 10000 := by rw [show 4 * (n + 1) = 4 * n + 4 by ring, pow_add]; norm_num
    have p3 : C ≤ 10 ^ (4 * n) * C := le_mul_of_one_le_left hC.le p1
    have p4 : (10 : ℝ) ^ (4 * (n + 1)) * C = 10000 * (10 ^ (4 * n) * C) := by rw [p2]; ring
    rw [p4]
    rcases r5 with r5 | ⟨F, f1, f2⟩
    · exact ⟨i', k', r1, r2, r3, by linarith, Or.inl r5⟩
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico i' k', u j := Finset.sum_nonneg fun j hj => hu j (by have := Finset.mem_Ico.1 hj; omega)
    obtain ⟨i₁, k₁, q1, q2, q3, q4, q5⟩ := fanChange_stage hC s0 _ i' k' rfl (by omega) r3 (by linarith)
    refine ⟨i₁, k₁, by omega, by omega, q3, by linarith, ?_⟩
    rcases q5 with q5 | q5
    · exact Or.inl q5
    refine Or.inr ⟨fun l => if l < n then F l else Finset.Ico i₁ k₁ \ Finset.Ico i' k', fun l hl => ?_, fun l hl l' hl' => ?_⟩
    · have sub : Finset.Ico i' k' ⊆ Finset.Ico i₁ k₁ := Finset.Ico_subset_Ico q1 q2
      by_cases h : l < n
      · simp only [h, ite_true]
        exact ⟨(f1 l h).1.trans (Finset.sdiff_subset_sdiff sub subset_rfl), (f1 l h).2⟩
      · simp only [h, ite_false]
        refine ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.Ico_subset_Ico r1 r2), ?_⟩
        have := Finset.sum_sdiff (f := u) sub
        linarith
    · have h' : l' < n := by omega
      by_cases h : l < n
      · simp only [h, h', ite_true]; exact f2 l h l' hl'
      · simp only [h, h', ite_true, ite_false]
        exact Finset.disjoint_sdiff.mono_left ((f1 l' h').1.trans Finset.sdiff_subset)

end Grow

/-! ## One change of the short side -/

section Change

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K q : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ W D : ℝ} {g e : V} {a : Bool}

/-- **One change**, in column `q`: before it the shorter links are on the side `a`, behind it on the other side.  The short links are together at most `D`.  Each way that goes along the side `a` to some column `i`, over the rung there, and along the other side to the end costs at least `W`. -/
structure FanChange (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (q : ℕ) (W D : ℝ) : Prop where
  col : q ≤ K
  left : ∀ j < q, rungsSide c lo a j ≤ rungsSide c lo (!a) j
  right : ∀ j, q ≤ j → j < K → rungsSide c lo (!a) j ≤ rungsSide c lo a j
  light : ∑ j ∈ Finset.range q, rungsSide c lo a j + ∑ j ∈ Finset.Ico q K, rungsSide c lo (!a) j ≤ D
  way : ∀ i ≤ K, W ≤ ∑ j ∈ Finset.range i, rungsSide c lo a j + rungsRung c lo i + ∑ j ∈ Finset.Ico i K, rungsSide c lo (!a) j

/-- **An online plan with the gain `γ`** against `θ` times every offline walk. -/
def FanChangeGain (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (g e : V) (γ : ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + γ ≤ θ * walkWeight w Z

/-- A smaller gain. -/
theorem FanChangeGain.mono {γ γ' : ℝ} (h : FanChangeGain G B lo θ g e γ) (hγ : γ' ≤ γ) : FanChangeGain G B lo θ g e γ' := by
  obtain ⟨W, w1, w2, w3⟩ := h
  exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩

/-- A larger bound for the short links. -/
theorem FanChange.mono {D' : ℝ} (d : FanChange K c lo a q W D) (h : D ≤ D') : FanChange K c lo a q W D' := ⟨d.col, d.left, d.right, d.light.trans h, d.way⟩

/-- The links of one side behind a column, in the ladder read from right to left. -/
theorem fanChange_turned (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (b : Bool) {i : ℕ} (hi : i ≤ K) :
    ∑ j ∈ Finset.range (K - i), rungsSide (fun b j => c b (K - j)) lo b j = ∑ j ∈ Finset.Ico i K, rungsSide c lo b j ∧ ∑ j ∈ Finset.Ico (K - i) K, rungsSide (fun b j => c b (K - j)) lo b j = ∑ j ∈ Finset.range i, rungsSide c lo b j := by
  have t : ∀ j < K, rungsSide (fun b j => c b (K - j)) lo b (K - 1 - j) = rungsSide c lo b j := fun j hj => (fanTwoGates_turned c lo b hj).1
  constructor
  · rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    rw [← t (i + x) (by omega)]; congr 1; omega
  · rw [Finset.sum_Ico_eq_sum_range, show K - (K - i) = i by omega, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    rw [← t x (by omega)]; congr 1; omega

/-- **Read from right to left** it is one change again. -/
theorem FanChange.turn (d : FanChange K c lo a q W D) : FanChange K (fun b j => c b (K - j)) lo (!a) (K - q) W D := by
  have t : ∀ b, ∀ j < K, rungsSide (fun b j => c b (K - j)) lo b j = rungsSide c lo b (K - 1 - j) := fun b j hj => by
    have := (fanTwoGates_turned c lo b (show K - 1 - j < K by omega)).1
    rwa [show K - 1 - (K - 1 - j) = j by omega] at this
  have hq := d.col
  refine ⟨Nat.sub_le _ _, fun j hj => ?_, fun j h1 h2 => ?_, ?_, fun i hi => ?_⟩
  · rw [t _ j (by omega), t _ j (by omega), Bool.not_not]; exact d.right _ (by omega) (by omega)
  · rw [t _ j h2, t _ j h2, Bool.not_not]; exact d.left _ (by omega)
  · rw [Bool.not_not, (fanChange_turned c lo _ hq).1, (fanChange_turned c lo _ hq).2]; linarith [d.light]
  · have h1 := (fanChange_turned c lo (!a) (Nat.sub_le K i)).1
    have h2 := (fanChange_turned c lo a (Nat.sub_le K i)).2
    rw [show K - (K - i) = i by omega] at h1 h2
    rw [Bool.not_not, h1, h2]
    have := d.way (K - i) (Nat.sub_le _ _)
    change W ≤ _ + rungsRung c lo (K - i) + _
    linarith

/-- The rungs near the change are long, up to the long links between. -/
theorem FanChange.rungs (d : FanChange K c lo a q W D) (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    (∀ i ≤ q, W ≤ D + rungsRung c lo i + ∑ j ∈ Finset.Ico i q, rungsSide c lo (!a) j) ∧ ∀ i, q ≤ i → i ≤ K → W ≤ D + rungsRung c lo i + ∑ j ∈ Finset.Ico q i, rungsSide c lo a j := by
  have hq := d.col
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  constructor
  · intro i hi
    have b1 := d.way i (by omega)
    have b2 := Finset.sum_Ico_consecutive (fun j => rungsSide c lo (!a) j) hi hq
    have b3 : ∑ j ∈ Finset.range i, rungsSide c lo a j ≤ ∑ j ∈ Finset.range q, rungsSide c lo a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi) fun j hj _ => pos a j (by have := Finset.mem_range.1 hj; omega)
    linarith [d.light]
  · intro i hi hiK
    have b1 := d.way i hiK
    have b2 := Finset.sum_range_add_sum_Ico (fun j => rungsSide c lo a j) hi
    have b3 : ∑ j ∈ Finset.Ico i K, rungsSide c lo (!a) j ≤ ∑ j ∈ Finset.Ico q K, rungsSide c lo (!a) j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi le_rfl) fun j hj _ => pos _ j (Finset.mem_Ico.1 hj).2
    linarith [d.light]

variable [DecidableEq V] [Fintype V]

/-- **The robot reaches the short side near the change**: a way of price at most `D` from the start to a node of the side `a` in the columns up to `q`.  Then there is a gain of `D / 2`, if all ways through the ladder are long (`W ≥ 10⁶⁰ D`).
(The cut lies between the side `a` up to column `k₁` and the other side from column `i₁` on; the robot sees all of it but the link into `c (!a) i₁`.) -/
theorem fanChange_near (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (d : FanChange K c lo a q W D) (hD : 0 < D) (hW : 10 ^ 60 * D ≤ W)
    {x : ℕ} (hx : x ≤ q) {l : List V} (hl : LooksWay G B g (c a x) l) (hlD : walkWeight lo l ≤ D) : FanChangeGain G B lo θ g e (D / 2) := by
  have hq := d.col
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have sub : ∀ b {i k i' k' : ℕ}, i' ≤ i → k ≤ k' → k' ≤ K → ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico i' k', rungsSide c lo b j := fun b {i k i' k'} u1 u2 u3 =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico u1 u2) fun j hj _ => pos b j (by have := Finset.mem_Ico.1 hj; omega)
  obtain ⟨R1, R2⟩ := d.rungs H hlo
  have l1 := d.light
  have p1 : 0 ≤ ∑ j ∈ Finset.range q, rungsSide c lo a j := Finset.sum_nonneg fun j hj => pos a j (by have := Finset.mem_range.1 hj; omega)
  have p2 : 0 ≤ ∑ j ∈ Finset.Ico q K, rungsSide c lo (!a) j := Finset.sum_nonneg fun j hj => pos _ j (Finset.mem_Ico.1 hj).2
  -- the side `a`, to the right of the change
  obtain ⟨i₀, k₁, a1, a2, a3, a4, a5⟩ := fanChange_grow (u := fun j => rungsSide c lo a j) (N := K) hD (pos a) (Nat.zero_le q) hq (by rw [← Finset.range_eq_Ico]; linarith) 7
  obtain rfl : i₀ = 0 := by omega
  rw [show (10 : ℝ) ^ (4 * 7) = 10 ^ 28 by norm_num] at a4
  rcases a5 with ⟨-, a5⟩ | ⟨F, f1, f2⟩
  swap
  · refine fanChange_chain H h1 hlo hT (a := a) (i := q) (k := k₁) a3 (τ := 10 ^ 28 * D) hD (by have := sub a (Nat.zero_le q) (le_refl k₁) a3; norm_num; linarith) (fun y y1 y2 => ?_) (fun j j1 j2 => d.right j j1 (by omega)) (F := F) (fun m hm => ⟨fun j hj => ?_, (f1 m hm).2⟩) f2
    · have := R2 y y1 (by omega)
      have := sub a (Nat.zero_le q) y2 a3
      norm_num at hW ⊢; linarith
    · have := Finset.mem_sdiff.1 ((f1 m hm).1 hj)
      rw [Finset.mem_Ico, Finset.mem_Ico] at this
      exact Finset.mem_Ico.2 (by omega)
  -- the other side, to the left of the change
  obtain ⟨i₁, k₀, b1, b2, b3, b4, b5⟩ := fanChange_grow (u := fun j => rungsSide c lo (!a) j) (N := K) (C := 10 ^ 29 * D) (by positivity) (pos _) hq le_rfl (by norm_num; linarith) 7
  obtain rfl : K = k₀ := by omega
  rw [show (10 : ℝ) ^ (4 * 7) * (10 ^ 29 * D) = 10 ^ 57 * D by ring] at b4
  rcases b5 with ⟨b5, -⟩ | ⟨F, f1, f2⟩
  swap
  · refine FanChangeGain.mono (γ := 10 ^ 29 * D / 2) (fanChange_chain H h1 hlo hT (a := !a) (i := i₁) (k := q) hq (τ := 10 ^ 57 * D) (by positivity) (by have := sub (!a) (le_refl i₁) hq le_rfl; norm_num; linarith) (fun y y1 y2 => ?_)
      (fun j j1 j2 => by rw [Bool.not_not]; exact d.left j j2) (F := F) (fun m hm => ⟨fun j hj => ?_, (f1 m hm).2⟩) f2) (by norm_num; linarith)
    · have := R1 y y2
      have := sub (!a) y1 hq le_rfl
      norm_num at hW ⊢; linarith
    · have := Finset.mem_sdiff.1 ((f1 m hm).1 hj)
      rw [Finset.mem_Ico, Finset.mem_Ico] at this
      exact Finset.mem_Ico.2 (by omega)
  -- the cut
  set σ := ∑ j ∈ Finset.Ico 0 k₁, rungsSide c lo a j with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => pos a j (by have := Finset.mem_Ico.1 hj; omega)
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H a (Nat.zero_le x) (by omega)
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H a (Nat.zero_le k₁) a3
  obtain ⟨m3, t1, t2, t3, t4⟩ := fanLadders_leg H a (show x ≤ k₁ by omega) a3
  obtain ⟨n1, x1, x2, x3⟩ := longRungs_glue hl u2
  obtain ⟨n2, y1, y2, y3⟩ := longRungs_glue x1 v1
  obtain ⟨n3, z1, z2, z3⟩ := longRungs_glue y1 t2
  obtain ⟨n4, w1, w2, w3⟩ := longRungs_glue z1 (fanHubs_reverse hl)
  have wn : walkWeight lo n4 ≤ 2 * D + 2 * σ := by
    have := Finset.sum_Ico_consecutive (fun j => rungsSide c lo a j) (Nat.zero_le x) (show x ≤ k₁ by omega)
    rw [w2, z2, y2, x2, looks_reverse, looks_reverse, looks_reverse, u3, v3, t3]
    linarith
  have seen : ∀ j ≤ k₁, c a j ∈ n4 := fun j hj => (w3 _).2 (Or.inl ((z3 _).2 (Or.inl ((y3 _).2 (Or.inr (v4 j (Nat.zero_le _) hj))))))
  let Q : Bool → ℕ → Prop := fun b j => (b = a ∧ j ≤ k₁) ∨ (b = !a ∧ j < i₁)
  have cut : ∀ y ∈ oppositeCut K Q, (∃ j, i₁ ≤ j ∧ j ≤ k₁ ∧ oppositeEdge c y = s(c a j, c (!a) j)) ∨ (k₁ < K ∧ oppositeEdge c y = s(c a k₁, c a (k₁ + 1))) ∨ (i₁ ≠ 0 ∧ oppositeEdge c y = s(c (!a) (i₁ - 1), c (!a) (i₁ - 1 + 1))) := by
    rintro ⟨y, j⟩ hy
    obtain ⟨g1, g2⟩ := opposite_mem_cut.1 hy
    rw [opposite_links] at g1
    rcases y with _ | b
    · refine Or.inl ⟨j, ?_, ?_, ?_⟩
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · change s(c false j, c true j) = _
        cases a
        · rfl
        · exact Sym2.eq_swap
    · have hj : j < K := by simpa using g1.2
      by_cases hb : b = a
      · subst hb
        obtain rfl : j = k₁ := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases b <;> simp <;> omega)
        exact Or.inr (Or.inl ⟨hj, rfl⟩)
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        have hj' : j = i₁ - 1 ∧ i₁ ≠ 0 := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
        exact Or.inr (Or.inr ⟨hj'.2, by rw [← hj'.1]; rfl⟩)
  refine FanChangeGain.mono (γ := 400 * (σ + D) / 200) (fanChange_cut (l := n4) (E₀ := s(c (!a) (i₁ - 1), c (!a) (i₁ - 1 + 1))) (C := fun E => ∃ y ∈ oppositeCut K Q, E = oppositeEdge c y) h1 h2 hlo hT w1 (by linarith) (by linarith) (fun Z hZ => ?_) ?_ ?_) (by linarith)
  · by_contra hc
    push Not at hc
    have := longRungs_cut H Q hZ (fun y hy => hc _ ⟨y, hy, rfl⟩) (a := a) (b := !a) (i := 0) (k := K) (Nat.zero_le _) le_rfl
    have h3 : Q a 0 := Or.inl ⟨rfl, Nat.zero_le _⟩
    rcases this.1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
    · cases a <;> simp at h4
    · omega
  · rintro y z - ⟨m, hm, hE⟩
    rw [hE]
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩ <;> rw [h3]
    · rw [rungs_rung lo]
      rcases le_total j q with h | h
      · have := R1 j h
        have := sub (!a) j1 hq le_rfl
        norm_num at hW; linarith
      · have := R2 j h (by omega)
        have := sub a (Nat.zero_le q) j2 a3
        norm_num at hW; linarith
    · exact (a5.resolve_left h4.ne).le
    · have s0 : 0 ≤ ∑ j ∈ Finset.Ico i₁ K, rungsSide c lo (!a) j := Finset.sum_nonneg fun j hj => pos _ j (Finset.mem_Ico.1 hj).2
      have := b5.resolve_left h4
      change _ ≤ rungsSide c lo (!a) (i₁ - 1)
      norm_num at this; linarith
  · rintro E ⟨m, hm, rfl⟩ hE
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩
    · exact ⟨_, seen j j2, by rw [h3]; simp⟩
    · exact ⟨_, seen k₁ le_rfl, by rw [h3]; simp⟩
    · exact absurd h3 hE

/-- **The start lies on the long side, before the change.**  The robot looks at a segment of this side around the start.  Either a rung there is cheap, or the segment reaches the change; then the start is near to a short side.  Or the robot sees all links out of the segment, and they are long.  Or the segment is a chain. -/
theorem fanChange_long (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {y : ℕ} (hT : ∃ T, ModesTour G B (c (!a) y) e T) (d : FanChange K c lo a q W D) (hD : 0 < D) (hW : 10 ^ 92 * D ≤ W)
    (hy : y ≤ q) : FanChangeGain G B lo θ (c (!a) y) e (D / 2) := by
  have hq := d.col
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have sub : ∀ b {i k i' k' : ℕ}, i' ≤ i → k ≤ k' → k' ≤ K → ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico i' k', rungsSide c lo b j := fun b {i k i' k'} u1 u2 u3 =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico u1 u2) fun j hj _ => pos b j (by have := Finset.mem_Ico.1 hj; omega)
  obtain ⟨i₁, k₁, a1, a2, a3, a4, a5⟩ := fanChange_grow (u := fun j => rungsSide c lo (!a) j) (N := q) hD (fun j hj => pos _ j (by omega)) (le_refl y) hy (by simpa using hD.le) 7
  rw [show (10 : ℝ) ^ (4 * 7) = 10 ^ 28 by norm_num] at a4
  set σ := ∑ j ∈ Finset.Ico i₁ k₁, rungsSide c lo (!a) j with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => pos _ j (by have := Finset.mem_Ico.1 hj; omega)
  have dD := d.mono (show D ≤ 10 ^ 32 * D by norm_num; linarith)
  have hW' : 10 ^ 60 * (10 ^ 32 * D) ≤ W := by norm_num at hW ⊢; linarith
  have reach : ∀ x, i₁ ≤ x → x ≤ k₁ → ∃ l, LooksWay G B (c (!a) y) (c (!a) x) l ∧ walkWeight lo l ≤ σ := fun x x1 x2 => by
    rcases le_total x y with h | h
    · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H (!a) h (by omega)
      exact ⟨_, r2, by rw [looks_reverse, r3]; exact sub _ x1 a2 (by omega)⟩
    · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H (!a) h (by omega)
      exact ⟨_, r1, by rw [r3]; exact sub _ a1 x2 (by omega)⟩
  by_cases hr : ∃ x, i₁ ≤ x ∧ x ≤ k₁ ∧ rungsRung c lo x < 10 ^ 31 * D
  · obtain ⟨x, x1, x2, x3⟩ := hr
    obtain ⟨l, r1, r2⟩ := reach x x1 x2
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue r1 (rungs_pair (H.rung (!a) (show x ≤ K by omega)))
    have m3 := m2 lo
    rw [rungs_pair_weight, rungs_rung lo] at m3
    rw [Bool.not_not] at m1
    exact (fanChange_near H h1 h2 hlo hT dD (by positivity) hW' (show x ≤ q by omega) m1 (by norm_num at x3 ⊢; linarith)).mono (by norm_num; linarith)
  push Not at hr
  by_cases hk : k₁ = q
  · obtain ⟨l, r1, r2⟩ := reach q (by omega) hk.ge
    exact (fanChange_near H.turn h1 h2 hlo hT dD.turn (by positivity) hW' le_rfl (l := l) (by
      rwa [show K - (K - q) = q by omega]) (by norm_num; linarith)).mono (by norm_num; linarith)
  rcases a5 with ⟨a5, a6⟩ | ⟨F, f1, f2⟩
  swap
  · refine fanChange_chain H h1 hlo hT (a := !a) (i := i₁) (k := k₁) (by omega) (τ := 10 ^ 28 * D) hD (by norm_num; linarith) (fun x x1 x2 => by have := hr x x1 x2; norm_num at this ⊢; linarith)
      (fun j j1 j2 => by rw [Bool.not_not]; exact d.left j (by omega)) (F := F) (fun m hm => ⟨(f1 m hm).1.trans Finset.sdiff_subset, (f1 m hm).2⟩) f2
  have a6 := a6.resolve_left hk
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H (!a) a1 (by omega)
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H (!a) (show i₁ ≤ k₁ by omega) (by omega)
  obtain ⟨m3, t1, t2, t3, t4⟩ := fanLadders_leg H (!a) a2 (by omega)
  obtain ⟨n1, x1, x2, x3⟩ := longRungs_glue u2 v1
  obtain ⟨n2, y1, y2, y3⟩ := longRungs_glue x1 t2
  have wn : walkWeight lo n2 ≤ 2 * σ := by
    have := Finset.sum_Ico_consecutive (fun j => rungsSide c lo (!a) j) a1 a2
    rw [y2, x2, looks_reverse, looks_reverse, u3, v3, t3]
    linarith
  have seen : ∀ j, i₁ ≤ j → j ≤ k₁ → c (!a) j ∈ n2 := fun j j1 j2 => (y3 _).2 (Or.inl ((x3 _).2 (Or.inr (v4 j j1 j2))))
  let Q : Bool → ℕ → Prop := fun b j => b = !a ∧ i₁ ≤ j ∧ j ≤ k₁
  have cut : ∀ z ∈ oppositeCut K Q, (∃ j, i₁ ≤ j ∧ j ≤ k₁ ∧ oppositeEdge c z = s(c (!a) j, c (!(!a)) j)) ∨ oppositeEdge c z = s(c (!a) k₁, c (!a) (k₁ + 1)) ∨ (i₁ ≠ 0 ∧ oppositeEdge c z = s(c (!a) (i₁ - 1), c (!a) (i₁ - 1 + 1))) := by
    rintro ⟨z, j⟩ hz
    obtain ⟨g1, g2⟩ := opposite_mem_cut.1 hz
    rcases z with _ | b
    · refine Or.inl ⟨j, ?_, ?_, ?_⟩
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · change s(c false j, c true j) = _
        cases a
        · exact Sym2.eq_swap
        · rfl
    · by_cases hb : b = !a
      · subst hb
        have hj : j = k₁ ∨ (j = i₁ - 1 ∧ i₁ ≠ 0) := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q, true_and]; omega)
        rcases hj with rfl | ⟨rfl, hj⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hj, rfl⟩)
      · exact absurd (by simp [oppositeTail, oppositeHead, Q, hb]) g2
  refine FanChangeGain.mono (γ := 400 * (σ + D) / 200) (fanChange_cut (l := n2) (E₀ := s(c a 0, c a 0)) (C := fun E => ∃ z ∈ oppositeCut K Q, E = oppositeEdge c z) h1 h2 hlo hT y1 (by linarith) (by linarith) (fun Z hZ => ?_) ?_ ?_) (by linarith)
  · by_contra hc
    push Not at hc
    have := longRungs_cut H Q hZ (fun z hz => hc _ ⟨z, hz, rfl⟩) (a := !a) (b := a) (i := y) (k := y) (by omega) (by omega)
    have h4 := (this.1 ⟨rfl, a1, a2⟩).1
    cases a <;> simp at h4
  · rintro u v - ⟨m, hm, hE⟩
    rw [hE]
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | h3 | ⟨h4, h3⟩ <;> rw [h3]
    · rw [rungs_rung lo]
      have := hr j j1 j2
      norm_num at this; linarith
    · exact a6.le
    · exact (a5.resolve_left h4).le
  · rintro E ⟨m, hm, rfl⟩ -
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | h3 | ⟨h4, h3⟩
    · exact ⟨_, seen j j1 j2, by rw [h3]; simp⟩
    · exact ⟨_, seen k₁ (by omega) le_rfl, by rw [h3]; simp⟩
    · exact ⟨_, seen i₁ le_rfl (by omega), by rw [h3, show i₁ - 1 + 1 = i₁ by omega]; simp⟩

/-- Both cases before the change. -/
theorem fanChange_half (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {b : Bool} {y : ℕ} (hT : ∃ T, ModesTour G B (c b y) e T) (d : FanChange K c lo a q W D) (hD : 0 < D) (hW : 10 ^ 92 * D ≤ W)
    (hy : y ≤ q) : FanChangeGain G B lo θ (c b y) e (D / 2) := by
  by_cases hb : b = a
  · subst hb
    exact fanChange_near H h1 h2 hlo hT d hD (by norm_num at hW ⊢; linarith) hy (opposite_stay H b y (hy.trans d.col)) (by simpa [walkWeight] using hD.le)
  · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
    exact fanChange_long H h1 h2 hlo hT d hD hW hy

/-- **The gain at a heavy change**, for any two ends: the short links are together light against each way through the ladder. -/
theorem fanChange_heavy (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hg : g ∈ B) (d : FanChange K c lo a q W D) (hD : 0 < D) (hW : 10 ^ 92 * D ≤ W) :
    FanChangeGain G B lo θ g e (D / 2) := by
  obtain ⟨b, y, hy, rfl⟩ := (H.mem g).1 hg
  rcases le_total y q with h | h
  · exact fanChange_half H h1 h2 hlo hT d hD hW h
  · have e1 : c b (K - (K - y)) = c b y := by rw [show K - (K - y) = y by omega]
    have := fanChange_half H.turn h1 h2 hlo (b := b) (y := K - y) (e := e) (by simpa only [e1] using hT) d.turn hD hW (by omega)
    simpa only [e1] using this

/-- **The gain in every ladder with one change of the short side** is an absolute part of the shortest way through it: `W / 10²⁶⁸`, if each way along the side `a` to some column, over the rung there, and along the other side costs at least `W`.  Any two ends; nothing is asked of the rungs, of the long links or of the number of gaps. -/
theorem fanChange_gain (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (d : FanChange K c lo a q W D) : FanChangeGain G B lo θ g e (W / 10 ^ 268) := by
  have hq := d.col
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  obtain ⟨W₀, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo hg he
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => le_min (pos _ j (Finset.mem_range.1 hj)) (pos _ j (Finset.mem_range.1 hj))
  have mn : ∀ b j, rungsSide c lo b j ≤ rungsSide c lo (!b) j → rungsSide c lo b j = fanTwoGatesMin c lo j := fun b j h => by
    cases b
    · exact (min_eq_left h).symm
    · exact (min_eq_right h).symm
  have hM' : ∑ j ∈ Finset.range q, rungsSide c lo a j + ∑ j ∈ Finset.Ico q K, rungsSide c lo (!a) j = M := by
    rw [hM, ← Finset.sum_range_add_sum_Ico _ hq]
    exact congrArg₂ _ (Finset.sum_congr rfl fun j hj => mn _ _ (d.left j (Finset.mem_range.1 hj)))
      (Finset.sum_congr rfl fun j hj => mn _ _ (by rw [Bool.not_not]; exact d.right j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2))
  have big : (10 : ℝ) ^ 268 = 10 ^ 92 * 10 ^ 176 := by rw [← pow_add]
  by_cases c1 : 0 < W ∧ M ≤ W / 10 ^ 92
  · refine (fanChange_heavy H h1 h2 hlo ⟨_, w2 lo⟩ hg (D := W / 10 ^ 92) ⟨d.col, d.left, d.right, hM'.trans_le c1.2, d.way⟩ (div_pos c1.1 (by positivity)) (by rw [mul_div_cancel₀ _ (by positivity)])).mono ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left c1.1.le (by positivity) (by rw [big]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · refine FanChangeGain.mono (γ := M / (3 * 10 ^ 175)) ⟨W₀, w1, w2, w3⟩ ?_
    rcases le_or_gt W 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (div_nonneg M0 (by positivity))
    · have h3 : W / 10 ^ 92 < M := not_le.1 fun h' => c1 ⟨h, h'⟩
      refine le_trans ?_ (div_le_div_of_nonneg_right h3.le (by positivity))
      rw [div_div]
      exact div_le_div_of_nonneg_left h.le (by positivity) (by rw [big]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

end Change

/-! ## The ratio -/

section Ratio

variable {K q : ℕ} {I : Instance}

/-- **Every ladder with one change of the short side.**  In the gaps before column `q` the link on the side `a` is the shorter one, behind it the link on the other side, by any factor.  Nothing is asked of the rungs, so the rung at the change may be heavy; nothing of the long links next to it, of the number of gaps, or of the ends.
The constant is absolute. -/
theorem fanChange_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (a : Bool) (hq : q ≤ K) (hl : ∀ j < q, rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j)
    (hr : ∀ j, q ≤ j → j < K → rungsSide c I.known.lo (!a) j ≤ rungsSide c I.known.lo a j) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 481)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 481 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c I.known.lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  set θ := I.known.vartheta with hθ
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (K + 1)) (fun i => ∑ j ∈ Finset.range i, rungsSide c I.known.lo a j + rungsRung c I.known.lo i + ∑ j ∈ Finset.Ico i K, rungsSide c I.known.lo (!a) j) ⟨0, by simp⟩
  have hi : i ≤ K := by have := Finset.mem_range.1 hi; omega
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ Finset.range i, rungsSide c I.known.lo a j + rungsRung c I.known.lo i + ∑ j ∈ Finset.Ico i K, rungsSide c I.known.lo (!a) j := ⟨_, rfl⟩
  have s1 : 0 ≤ ∑ j ∈ Finset.range i, rungsSide c I.known.lo a j := Finset.sum_nonneg fun j hj => pos _ j (by have := Finset.mem_range.1 hj; omega)
  have s2 : 0 ≤ ∑ j ∈ Finset.Ico i K, rungsSide c I.known.lo (!a) j := Finset.sum_nonneg fun j hj => pos _ j (Finset.mem_Ico.1 hj).2
  have s3 : 0 ≤ rungsRung c I.known.lo i := (hlo _ _ (H.rung false hi)).le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 481 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 / (10 ^ 208 * 10) := by
    rw [hη, ← pow_succ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have η2 : η * (2 * 10 ^ 212 * 10 ^ 268) ≤ 1 := by
    rw [hη, one_div, inv_mul_le_iff₀ (by positivity), mul_one, show (10 : ℝ) ^ 481 = 10 ^ 213 * 10 ^ 268 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ 268 := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at η2
  rw [← hη]
  clear hη
  have η3 : 0 ≤ θ - η := by linarith only [h1, η1.trans (show (1 : ℝ) / (10 ^ 208 * 10) ≤ 1 by norm_num)]
  refine fanManyGates_rule h2 (η1.trans_lt (by norm_num)) ?_
  by_cases hL : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 212 * W ≤ walkWeight I.known.lo Q
  · have hF : FanHubs 10 I.known.G Finset.univ I.known.lo I.known.s I.known.t := ⟨K, c, fun j => if j < i then a else !a, H, fun Q hQ => by
      have b1 : ∑ j ∈ Finset.range K, rungsSide c I.known.lo (if j < i then a else !a) j = ∑ j ∈ Finset.range i, rungsSide c I.known.lo a j + ∑ j ∈ Finset.Ico i K, rungsSide c I.known.lo (!a) j := by
        rw [← Finset.sum_range_add_sum_Ico _ hi]
        exact congrArg₂ _ (Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]) (Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hj).1)])
      have b2 : 0 ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j := Finset.sum_nonneg fun j hj => le_min (pos _ j (Finset.mem_range.1 hj)) (pos _ j (Finset.mem_range.1 hj))
      have b3 := hL Q hQ
      rw [b1]
      norm_num at b3 ⊢; linarith, fun Q hQ => by
      have b1 : fanHubsRungs c I.known.lo K (fun j => if j < i then a else !a) ≤ rungsRung c I.known.lo i := by
        have b2 : fanHubsRungs c I.known.lo K (fun j => if j < i then a else !a) ≤ ∑ j ∈ Finset.range (K - 1), if j = i - 1 then rungsRung c I.known.lo i else 0 := Finset.sum_le_sum fun j _ => by
          by_cases h3 : j + 1 = i
          · subst h3
            rw [ite_eq_left (show j = j + 1 - 1 by omega)]; split_ifs
            exacts [le_rfl, s3]
          · rw [ite_eq_right (not_not.2 (by
              dsimp only
              by_cases h4 : j < i
              · rw [ite_eq_left h4, ite_eq_left (show j + 1 < i by omega)]
              · rw [ite_eq_right h4, ite_eq_right (show ¬ j + 1 < i by omega)]))]
            split_ifs
            exacts [s3, le_rfl]
        refine b2.trans ?_
        rw [Finset.sum_ite_eq']
        split_ifs
        exacts [le_rfl, s3]
      have b3 := hL Q hQ
      norm_num at b3 ⊢; linarith⟩
    obtain ⟨W', hW'⟩ := hF.plan (by norm_num) (Finset.mem_univ _) (Finset.mem_univ _) h1 h2 hlo
    refine ⟨W', hW'.online, hW'.tour, fun w hw Z hZ => (hW'.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right ?_ (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
    exact sub_le_sub_left η1 θ
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    have hG := fanChange_gain H h1 h2 hlo (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) (a := a) (q := q) (W := W) ⟨hq, hl, hr, le_rfl, fun j hj => hW ▸ hmin j (Finset.mem_range.2 (by omega))⟩
    rw [← hX] at hG
    obtain ⟨W', w1, w2, w3⟩ := hG
    refine ⟨W', w1, w2, fun w hw Z hZ => ?_⟩
    obtain ⟨P, hP, hPmin⟩ := chords_shortest ⟨Z, hZ⟩ fun a b h => (hlo a b h).trans_le (hw a b h).1
    have a1 := w3 w hw P hP
    have a2 := hPmin Q hQ
    have a3 := walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
    have a4 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hQ.chain)
    have a5 := mul_le_mul_of_nonneg_left (hPmin Z hZ) η3
    have b1 : walkWeight w P ≤ 2 * 10 ^ 212 * W := by linarith
    have a6 : η * walkWeight w P ≤ W / X := by
      rw [le_div_iff₀ X0]
      have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ η * X by positivity)
      have b3 := mul_le_mul_of_nonneg_right η2 (show 0 ≤ W by linarith)
      linarith
    linarith

/-- **The instances**: `n` gaps, any column `q ≤ n` for the change; short links `ε j > 0` on the side `false` before it and on the side `true` behind it, any long links `l j ≥ ε j` on the other sides, any rungs `r > 0`, so also a heavy rung `r q`; any two different nodes for `s` and `t`. -/
theorem fanChange_example {n : ℕ} (hq : q ≤ n) {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if j < q then l j else ε j) ∧ (∀ j < n, rungsSide c I.lo false j = if j < q then ε j else l j) ∧
      I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 481)) J ≤ min θ 2 - 1 / 10 ^ 481 := by
  have l0 : ∀ j, 0 < l j := fun j => (hε j).trans_le (hl j)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if j < q then ε j else l j) (β := fun j => if j < q then l j else ε j) hr (fun j => by split_ifs; exacts [hε j, l0 j])
    (fun j => by split_ifs; exacts [l0 j, hε j]) (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanChange_ratio (I := ⟨_, w, h'⟩) H false hq (fun j hj => by
    change rungsSide c I'.lo false j ≤ rungsSide c I'.lo true j
    rw [e2 j (by omega), e3 j (by omega), ite_eq_left hj, ite_eq_left hj]; exact hl j) (fun j h3 h4 => by
    change rungsSide c I'.lo true j ≤ rungsSide c I'.lo false j
    rw [e2 j h4, e3 j h4, ite_eq_right (not_lt.2 h3), ite_eq_right (not_lt.2 h3)]; exact hl j) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
