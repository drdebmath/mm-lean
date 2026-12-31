module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesMiddle
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesRatio

@[expose] public section

/-!
# Online exploration, variant `estimates`: all algorithms on the lane instance

Hub task #7433, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4`.

`EstimatesRatio.lean` (#7424) proves the bound for the rules whose plan minimises the worst ratio, on one instance: the
line graph of `EstimatesRule` times `J` lanes.  The question here is what ALL algorithms can do on that instance when the
adversary may fix the weights at a cluster as a function of the walk so far.

## Answer: the lane instance does not give the bound

For a deterministic algorithm an adaptive adversary is the same as the worst weights in the intervals.  So a ratio that
holds for all weights in the intervals (`I.known ∈ LaneFamily …`, `I.w` free) holds against the adaptive adversary.

*The strategy* (`strategy`).  The robot visits clusters `0` and `1` in all lanes.  Now it knows the weights of the edges
`1, t` in all lanes.  Let `n` be the least of them, and `ν` a threshold between `κ` and `1`.

* `n ≤ ν (2M + b)`: out over the even clusters, back over the odd ones, and over the cheapest edge `1, t`.  The robot pays
  about `4M + ν (2M + b)`, the optimum is at least the walk along the line at its lower ends (`base_le`).
* `n > ν (2M + b)`: along the line, and over the cheapest edge `2M+1, t`.  An offline walk that uses an edge `1, t` now pays
  `(ν - κ)(2M + b)` more than `base`; one that uses an edge `2M+1, t` pays for that edge what the robot pays
  (`opt_ge_exit`).

One early look at one edge per lane is enough.  None of the rules of #7402, #7416 and #7424 values such a
look: they compare fixed walks.  The ratio is below `θ` for every `1 < θ ≤ 2` with one bound for all `M` and `J`
(`beats_lanes`), at most `7/5 < 3/2` at `θ = 8/5` and at most `17/10` at `θ = 2`.

`Plan` is a plan with its later changes: a walk for all weights, whose next node depends on revealed weights only.  `steer`
is the algorithm that follows such a plan where there is one (`steer_ratio`) and explores every instance (`steer_solves`).

## Numerical values of the game (not used in the proofs)

Exact minimax over all orders of first visits, two weights (`lo`, `θ lo`) for each edge.  The columns `M = 1, 2, 3`
are the best values found by a local search over the lower ends for this graph, NOT upper limits; `M = 3` was hardly
searched.  The last column takes the lower ends of `EstimatesRatio`, with every interval widened to `[lo, θ lo]`.

| `θ` | `M = 1` | `M = 2` | `M = 3` | intervals of `EstimatesRatio`, `M = 1, 2, 3` |
|---|---|---|---|---|
| `8/5` | 1.395 | 1.369 | 1.276 | 1.011, 1.127, 1.148 |
| `2` | 1.503 | 1.503 | 1.406 | 1.008, 1.196, 1.262 |

These are for `J = 1`.  With `J = 2`, `M = 1` and the same intervals the values are 1.3949 and 1.5026 at `η = 1/1000`:
lanes do not help.  Reason (on paper, NOT FORMALISED): a robot that visits all lanes of each cluster it enters pays only
dust, sees the least weight of each pair of clusters, and so can play the game on the graph with one lane.

So at `θ = 8/5` nothing above `3/2` was found, and at `θ = 2` only `1.503`, less than the `21/13` of `EstimatesMiddle`.

## A better bound for all algorithms

Independent of the lanes: a game on seven nodes (found numerically in #7384, there not in Lean) gives ratio `199/100` for
every `ϑ ≥ 37/10`, where `EstimatesMiddle.needsAt_bound` has `49/25`.  The check is `Compact.check` of that file.

## Status

| source | Lean | status |
|---|---|---|
| (none) the strategy is a plan of ratio `ρ` on the lane instance | `exists_plan` | PROVED (hypotheses: `Fit`, `base ≤ κ (6M+1+b)`, `1 ≤ ρ`, and the three inequalities `hout`, `hnear`, `hfar`) |
| (none) one algorithm with ratio `ρ < θ` on the whole family | `beats_lanes` | PROVED (hypotheses: `1 < θ`, `θ ≤ 2`; for the instance: `I.known ∈ LaneFamily …`) |
| (none) ratio at most `7/5` at `θ = 8/5` | `lanes_eight_fifths` | PROVED (hypothesis: `I.known ∈ LaneFamily (8/5) (313/500) (1/1000) 1000`) |
| (none) ratio at most `17/10` at `θ = 2` | `lanes_two` | PROVED (hypothesis: `I.known ∈ LaneFamily 2 (501/1000) (1/1000) 1000`) |
| (none) the family contains instances that force the least-worst-ratio rules to `min(θ, 2) - δ` | `family_hard` | PROVED (hypotheses: `1 < θ`, `0 < δ`, `1/min(θ, 2) < κ₁`, `0 < ε₁`; for the rule: `LeastWorst A`) |
| (none) both on the same instance | `separation` | PROVED (hypotheses: `1 < θ`, `θ ≤ 2`) |
| [Gehnen2025Graph] Thm 3 p. 7, the smaller bound `199/100` for `ϑ ≥ 37/10` | `ratio_ge_thirty_seven_tenths` | PROVED (hypotheses: the algorithm explores every instance; `37/10 ≤ θ`) |
| (none) that bound on `model_estimates`, else the one of `EstimatesMiddle` | `needsAt_lanesBound`, `bound_le_lanesBound` | PROVED |
| lanes never help against all algorithms | none | NOT STATED (paper argument and one numerical test above) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm with ratio below `min(ϑ, 2)` on ALL instances for some `ϑ` | none | NOT STATED: neither found nor excluded |

## What is not covered

* `LaneFamily` has the intervals of `EstimatesRatio`.  Other intervals on the same graph are covered by the numbers only.
* `steer ρ` has ratio at most `ρ` only where a plan of ratio `ρ` exists; nothing is claimed on other graphs.
* Small sizes: the bounds are for `M ≥ M₁` (`M ≥ 1000` in the two explicit cases).
* `θ > 2` for the lanes, and randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesLanes

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesRule
open MobilityMatters.Survey.OnlineExploration.EstimatesRatio

/-! ## Plans that depend on the revealed weights -/

section plans

/-- **A plan with its later changes**: for all weights `w` the walk `P w` of the robot.  `causal`: the first `k + 2` nodes
depend only on the weights at the first `k + 1` nodes.  `ratio`: for weights in the announced intervals the walk
weighs at most `ρ` times the offline optimum. -/
structure Plan (ρ : ℝ) (K : Known) (P : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n)) : Prop where
  tour : ∀ w, IsTour K (P w)
  causal : ∀ w w' k, (∀ e, (∃ x ∈ (P w).take (k + 1), x ∈ e) → w e = w' e) →
    (P w').take (k + 2) = (P w).take (k + 2)
  ratio : ∀ w, (∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) → walkWeight w (P w) ≤ ρ * optW K w

open Classical in
/-- A plan of ratio `ρ` for the known data `K` if there is one, else a fixed covering walk. -/
noncomputable def planOf (ρ : ℝ) (K : Known) : (Sym2 (Fin K.n) → ℝ) → List (Fin K.n) :=
  if h : ∃ P, Plan ρ K P then h.choose else fun _ => K.tour

theorem planOf_plan {ρ : ℝ} {K : Known} (h : ∃ P, Plan ρ K P) : Plan ρ K (planOf ρ K) := by
  unfold planOf
  rw [dite_eq_left h]
  exact h.choose_spec

theorem planOf_tour (ρ : ℝ) (K : Known) (w : Sym2 (Fin K.n) → ℝ) : IsTour K (planOf ρ K w) := by
  by_cases h : ∃ P, Plan ρ K P
  · exact (planOf_plan h).tour w
  · unfold planOf
    rw [dite_eq_right h]
    exact K.tour_spec

theorem planOf_causal (ρ : ℝ) (K : Known) (w w' : Sym2 (Fin K.n) → ℝ) (k : ℕ)
    (hw : ∀ e, (∃ x ∈ (planOf ρ K w).take (k + 1), x ∈ e) → w e = w' e) :
    (planOf ρ K w').take (k + 2) = (planOf ρ K w).take (k + 2) := by
  by_cases h : ∃ P, Plan ρ K P
  · exact (planOf_plan h).causal w w' k hw
  · unfold planOf
    rw [dite_eq_right h]

/-- **The algorithm that follows the plan**: the next node of the plan for the revealed weights, the unrevealed ones set
to the lower ends.  By `Plan.causal` that choice does not matter. -/
noncomputable def steer (ρ : ℝ) : Algorithm where
  next K V := ((planOf ρ K fun e => (V.revealed e).getD (K.lo e))[V.walk.length]?).getD K.t

theorem run_steer (ρ : ℝ) (I : Instance) : ∀ k, k < (planOf ρ I.known I.w).length →
    run (steer ρ) I k = (planOf ρ I.known I.w).take (k + 1) := by
  obtain ⟨hs, -, hc, -⟩ := planOf_tour ρ I.known I.w
  have hcaus := planOf_causal ρ I.known I.w
  intro k
  induction k with
  | zero =>
    intro _
    simp [run, List.take_one, hs]
  | succ k ih =>
    intro hk
    have hk' : k < (planOf ρ I.known I.w).length := by omega
    have hrun := ih hk'
    have hlen : (run (steer ρ) I k).length = k + 1 := by
      rw [hrun, List.length_take]; omega
    have hnext : (steer ρ).next I.known (view I (run (steer ρ) I k)) = (planOf ρ I.known I.w)[k + 1] := by
      have h1 := hcaus (fun e => (revealed I (run (steer ρ) I k) e).getD (I.known.lo e)) k (fun e he => by
        rw [← hrun] at he
        show I.w e = (revealed I (run (steer ρ) I k) e).getD (I.known.lo e)
        unfold revealed
        rw [ite_eq_left he]
        rfl)
      have h2 := congrArg (fun l => l[k + 1]?) h1
      simp only [List.getElem?_take_of_lt (show k + 1 < k + 2 by omega)] at h2
      show ((planOf ρ I.known fun e => (revealed I (run (steer ρ) I k) e).getD (I.known.lo e))[
        (run (steer ρ) I k).length]?).getD I.known.t = _
      rw [hlen, h2, List.getElem?_eq_getElem hk]
      rfl
    have hlast : (run (steer ρ) I k).getLastD I.known.s = (planOf ρ I.known I.w)[k] := by
      rw [hrun, List.getLastD_eq_getLast?, List.getLast?_take]
      simp [hk']
    have hadj : I.known.G.Adj (planOf ρ I.known I.w)[k] (planOf ρ I.known I.w)[k + 1] :=
      List.IsChain.getElem hc k hk
    simp only [run]
    rw [hnext, hlast]
    simp only [hadj, ↓reduceIte]
    rw [hrun, List.take_add_one (i := k + 1), List.getElem?_eq_getElem hk]
    rfl

theorem steer_done (ρ : ℝ) (I : Instance) :
    Done I.known (run (steer ρ) I ((planOf ρ I.known I.w).length - 1)) := by
  obtain ⟨hs, ht, -, hall⟩ := planOf_tour ρ I.known I.w
  have hpos : 0 < (planOf ρ I.known I.w).length :=
    List.length_pos_of_ne_nil (by intro h; simp [h] at hs)
  rw [run_steer ρ I _ (by omega), Nat.sub_add_cancel hpos, List.take_length]
  refine ⟨?_, hall⟩
  rw [List.getLastD_eq_getLast?, ht]
  rfl

/-- **It explores every instance**, also when there is no plan of ratio `ρ`. -/
theorem steer_solves (ρ : ℝ) (I : Instance) : Solves (steer ρ) I := ⟨_, steer_done ρ I⟩

/-- The first part of a walk weighs at most the whole walk. -/
theorem take_weight {K : Known} {w : Sym2 (Fin K.n) → ℝ} (hw : ∀ e ∈ K.G.edgeSet, 0 ≤ w e) {l : List (Fin K.n)}
    (hl : l.IsChain K.G.Adj) (k : ℕ) : walkWeight w (l.take k) ≤ walkWeight w l := by
  have h0 := List.take_append_drop k l
  have h1 : (l.drop k).IsChain K.G.Adj := hl.drop k
  have h2 := walk_nonneg hw _ h1
  rcases hB : (l.drop k).head? with _ | y
  · rw [List.head?_eq_none_iff] at hB
    rw [hB, List.append_nil] at h0
    rw [h0]
  rcases hA : (l.take k).getLast? with _ | x
  · rw [List.getLast?_eq_none_iff] at hA
    rw [hA]
    exact walk_nonneg hw _ hl
  have h3 := stepSum_append (fun x y => w s(x, y)) hB _ hA
  rw [h0] at h3
  simp only [← walkWeight_eq] at h3
  have h4 : K.G.Adj x y := by
    rw [← h0, List.isChain_append] at hl
    exact hl.2.2 x hA y hB
  have := hw s(x, y) h4
  linarith

/-- **Its ratio is at most `ρ` wherever a plan of ratio `ρ` exists.** -/
theorem steer_ratio {ρ : ℝ} (I : Instance) (h : ∃ P, Plan ρ I.known P) : ratio (steer ρ) I ≤ ρ := by
  classical
  have hpos : ∀ e ∈ I.known.G.edgeSet, 0 < I.w e := fun e he => (I.known.lo_pos e he).trans_le (I.w_mem e he).1
  obtain ⟨δ, hδ, hδe⟩ := exists_least_edge I.known I.w hpos
  have hopt : 0 < optW I.known I.w := hδ.trans_le (optW_ge_edge hδ hδe)
  have hs : ∃ k, Done I.known (run (steer ρ) I k) := steer_solves ρ I
  obtain ⟨h0, -, hc, -⟩ := planOf_tour ρ I.known I.w
  have hlen : 0 < (planOf ρ I.known I.w).length :=
    List.length_pos_of_ne_nil (by intro h; simp [h] at h0)
  unfold ratio travelled
  rw [dite_eq_left hs, opt_eq, div_le_iff₀ hopt]
  have h1 : Nat.find hs ≤ (planOf ρ I.known I.w).length - 1 := Nat.find_min' hs (steer_done ρ I)
  rw [run_steer ρ I _ (by omega)]
  exact (take_weight (fun e he => (hpos e he).le) hc _).trans ((planOf_plan h).ratio I.w I.w_mem)

end plans

/-! ## The two walks and the decision -/

section strategy
variable {M b J : ℕ} {κ ε η θ ρ ν : ℝ}

theorem take_same {α : Type} (A X X' : List α) {k : ℕ} (h : k ≤ A.length) :
    (A ++ X').take k = (A ++ X).take k := by
  rw [List.take_append_of_le_length h, List.take_append_of_le_length h]

theorem mem_take {α : Type} (A X : List α) {k : ℕ} (h : A.length ≤ k) {x : α} (hx : x ∈ A) : x ∈ (A ++ X).take k := by
  rw [List.take_append, List.take_of_length_le h]
  exact List.mem_append_left _ hx

theorem exists_best {J : ℕ} (hJ : 0 < J) (g : ℕ → ℝ) : ∃ j, j < J ∧ ∀ i < J, g j ≤ g i := by
  obtain ⟨j, h1, h2⟩ := Finset.exists_min_image (Finset.range J) g ⟨0, Finset.mem_range.2 hJ⟩
  exact ⟨j, Finset.mem_range.1 h1, fun i hi => h2 i (Finset.mem_range.2 hi)⟩

open Classical in
/-- The lane with the least value of `g`. -/
noncomputable def best (J : ℕ) (g : ℕ → ℝ) : ℕ := if h : ∃ j, j < J ∧ ∀ i < J, g j ≤ g i then h.choose else 0

theorem best_spec {J : ℕ} (hJ : 0 < J) (g : ℕ → ℝ) : best J g < J ∧ ∀ i < J, g (best J g) ≤ g i := by
  have h := exists_best hJ g
  unfold best
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The weight of the edge from cluster `i` to `t`'s cluster in lane `j`. -/
noncomputable def exitW (hJ : 0 < J) (w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ) (i j : ℕ) : ℝ :=
  w s(nd hJ i j, nd hJ (2 * M + 2) j)

open Classical in
/-- **The strategy.**  First `A` (clusters `0` and `1`, all lanes).  Then the robot knows the edges `1, t` of all lanes.
If the cheapest weighs at most `T`, it goes out over the even clusters and back over the odd ones (`U`), and leaves over
that edge (`R`).  Otherwise it goes along the line (`S`) and leaves over the cheapest edge `2M+1, t` (`R'`). -/
noncomputable def strategy (hJ : 0 < J) (T : ℝ) (A U S : List (Fin ((2 * M + 3) * J)))
    (R R' : ℕ → List (Fin ((2 * M + 3) * J))) (w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ) :
    List (Fin ((2 * M + 3) * J)) :=
  if exitW hJ w 1 (best J (exitW hJ w 1)) ≤ T then A ++ (U ++ R (best J (exitW hJ w 1)))
  else (A ++ S) ++ R' (best J (exitW hJ w (2 * M + 1)))

theorem nd_mod (hJ : 0 < J) (i j : ℕ) : nd (M := M) hJ i (j % J) = nd hJ i j := by
  unfold nd; simp

theorem exitW_congr (hJ : 0 < J) {w w' : Sym2 (Fin ((2 * M + 3) * J)) → ℝ} {i : ℕ} {l : List (Fin ((2 * M + 3) * J))}
    (hl : ∀ x < J, nd hJ i x ∈ l) (h : ∀ e, (∃ x ∈ l, x ∈ e) → w e = w' e) : exitW hJ w i = exitW hJ w' i := by
  funext j
  refine h _ ⟨nd hJ i j, ?_, Sym2.mem_mk_left _ _⟩
  rw [← nd_mod]
  exact hl _ (Nat.mod_lt _ hJ)

/-- **The strategy uses only revealed weights.** -/
theorem strategy_causal (hJ : 0 < J) (T : ℝ) {A U S : List (Fin ((2 * M + 3) * J))}
    {R R' : ℕ → List (Fin ((2 * M + 3) * J))} (hA : ∀ x < J, nd hJ 1 x ∈ A) (hS : ∀ x < J, nd hJ (2 * M + 1) x ∈ A ++ S)
    (w w' : Sym2 (Fin ((2 * M + 3) * J)) → ℝ) (k : ℕ)
    (h : ∀ e, (∃ x ∈ (strategy hJ T A U S R R' w).take (k + 1), x ∈ e) → w e = w' e) :
    (strategy hJ T A U S R R' w').take (k + 2) = (strategy hJ T A U S R R' w).take (k + 2) := by
  have hform : ∀ v, ∃ X, strategy hJ T A U S R R' v = A ++ X := fun v => by
    unfold strategy
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, List.append_assoc _ _ _⟩
  by_cases hk : k + 2 ≤ A.length
  · obtain ⟨X, hX⟩ := hform w
    obtain ⟨X', hX'⟩ := hform w'
    rw [hX, hX']
    exact take_same _ _ _ hk
  · have h1 : exitW hJ w 1 = exitW hJ w' 1 := by
      refine exitW_congr hJ (fun x hx => ?_) h
      obtain ⟨X, hX⟩ := hform w
      rw [hX]
      exact mem_take _ _ (by omega) (hA x hx)
    unfold strategy at h ⊢
    rw [← h1]
    split_ifs with hc
    · rfl
    · rw [ite_eq_right hc] at h
      by_cases hk2 : k + 2 ≤ (A ++ S).length
      · exact take_same _ _ _ hk2
      · have h2 : exitW hJ w (2 * M + 1) = exitW hJ w' (2 * M + 1) :=
          exitW_congr hJ (fun x hx => mem_take _ _ (by omega) (hS x hx)) h
        rw [h2]

/-! ## The weights of the pieces -/

theorem w_dust (H : Fit M b J κ ε η θ) {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ}
    (hw : ∀ e ∈ (kn H).G.edgeSet, (kn H).lo e ≤ w e ∧ w e ≤ (kn H).hi e) (x y : Fin ((2 * M + 3) * J))
    (h : (prod M J).Adj x y) (hc : cl x = cl y) : w s(x, y) ≤ η := by
  have := (hw s(x, y) h).2
  rwa [hi_in H hc] at this

theorem lane_adj (hJ : 0 < J) {i i' : ℕ} (e : Edge M i i') (j : ℕ) : (prod M J).Adj (nd hJ i j) (nd hJ i' j) := by
  have h := edge_lt e
  exact Or.inr ⟨by rw [ln_nd, ln_nd], by rw [cl_nd' hJ h.1, cl_nd' hJ h.2]; exact e⟩

theorem w_cross (H : Fit M b J κ ε η θ) {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ}
    (hw : ∀ e ∈ (kn H).G.edgeSet, (kn H).lo e ≤ w e ∧ w e ≤ (kn H).hi e) {i i' : ℕ} (e : Edge M i i') (j : ℕ) :
    low M b κ ε i i' ≤ w s(nd H.J0 i j, nd H.J0 i' j) ∧ w s(nd H.J0 i j, nd H.J0 i' j) ≤ high M b ε θ i i' := by
  have h := edge_lt e
  have e1 := cl_nd' H.J0 h.1 j
  have e2 := cl_nd' H.J0 h.2 j
  have hne : cl (nd (M := M) H.J0 i j) ≠ cl (nd (M := M) H.J0 i' j) := by rw [e1, e2]; exact edge_ne e
  have := hw s(nd H.J0 i j, nd H.J0 i' j) (lane_adj H.J0 e j)
  rwa [lo_out H hne, hi_out H hne, e1, e2] at this

/-- One piece of the robot's walk, along the clusters `L` in lane `j`. -/
theorem piece (hJ : 0 < J) {j z : ℕ} (hj : j < J) (hz : z < J) (hη : 0 ≤ η) {L : List ℕ} {v e : ℕ}
    (h1 : L.head? = some v) (h2 : L.getLast? = some e) (h3 : L.IsChain (Edge M)) (h4 : ∀ i ∈ L, i < 2 * M + 3) :
    ∃ l : List (Fin ((2 * M + 3) * J)), l.head? = some (nd hJ v 0) ∧ l.getLast? = some (nd hJ e z) ∧
      l.IsChain (prod M J).Adj ∧ (∀ i ∈ L, ∀ x < J, nd hJ i x ∈ l) ∧
      ∀ w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ, (∀ x y, (prod M J).Adj x y → cl x = cl y → w s(x, y) ≤ η) →
        walkWeight w l ≤ stepSum (fun i i' => w s(nd hJ i j, nd hJ i' j)) L + L.length * ((J + 1) * η) := by
  cases L with
  | nil => simp at h1
  | cons a Q =>
    obtain rfl : a = v := by simpa using h1
    obtain ⟨l, g1, g2, g3, g4, g5⟩ := build hJ hj hz hη Q a 0 hJ h4 h3 h2
    refine ⟨l, g1, g2, g3, g4, fun w hw => ?_⟩
    have := g5 w hw
    rw [List.length_cons]
    push_cast
    exact this

theorem weight_join {α : Type} (w : Sym2 α → ℝ) {A B : List α} {x y : α} (hA : A.getLast? = some x)
    (hB : B.head? = some y) : walkWeight w (A ++ B) = walkWeight w A + (w s(x, y) + walkWeight w B) := by
  simp only [walkWeight_eq]
  exact stepSum_append _ hB A hA

theorem chain_join {α : Type} {r : α → α → Prop} {A B : List α} {x y : α} (hA : A.getLast? = some x)
    (hB : B.head? = some y) (h1 : A.IsChain r) (h2 : B.IsChain r) (h : r x y) : (A ++ B).IsChain r := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun a ha c hc => ?_⟩
  rw [hA] at ha; rw [hB] at hc
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hc
  exact h

theorem head_join {α : Type} {A B : List α} {x : α} (hA : A.head? = some x) : (A ++ B).head? = some x := by
  rw [List.head?_append, hA]; rfl

theorem last_join {α : Type} {A B : List α} {x : α} (hB : B.getLast? = some x) : (A ++ B).getLast? = some x := by
  rw [List.getLast?_append, hB]; rfl

/-- The steps of the walk over the even clusters and back, at their upper ends. -/
theorem high_p (hM : 1 ≤ M) {i : ℕ} (hi : i ≤ 2 * M + 1) :
    high M b ε θ (p M i) (p M (i + 1)) = left M b ε i - left M b ε (i + 1) := by
  obtain ⟨h1, h2, -⟩ := path_kind hM hi
  unfold high
  rw [h1, h2, ite_eq_right (by omega)]
  exact (step_p (κ := 1) hM hi).1

theorem high_out (hM : 1 ≤ M) : ∀ n i, i + n ≤ 2 * M + 1 →
    stepSum (high M b ε θ) ((List.range' i (n + 1)).map (p M)) = left M b ε i - left M b ε (i + n)
  | 0, i, _ => by simp [stepSum]
  | n + 1, i, hi => by
    have ih := high_out hM n (i + 1) (by omega)
    rw [List.range'_succ, List.map_cons]
    rw [List.range'_succ, List.map_cons] at ih ⊢
    simp only [stepSum]
    rw [ih, high_p hM (by omega), show i + 1 + n = i + (n + 1) by omega]
    ring

theorem high_step (hM : 1 ≤ M) {i : ℕ} (hi : i < 2 * M) : high M b ε θ i (i + 1) = θ * (1 + 2 * ε) := by
  rcases kinds (b := b) (κ := 1) (ε := ε) (θ := θ) hM (show Edge M i (i + 1) by unfold Edge; omega)
    with h | h | h | h | h
  · exact h.2.2.2.2.2.2.2
  all_goals (exfalso; omega)

theorem high_turn (hM : 1 ≤ M) : high M b ε θ (2 * M) (2 * M + 1) = 1 + ε := by
  rcases kinds (b := b) (κ := 1) (ε := ε) (θ := θ) hM (show Edge M (2 * M) (2 * M + 1) by unfold Edge; omega)
    with h | h | h | h | h
  · exfalso; omega
  · exact h.2.2.2.2.2.2.2
  all_goals (exfalso; omega)

/-- The steps along the line, at their upper ends. -/
theorem high_line (hM : 1 ≤ M) : ∀ n j, j + n = 2 * M →
    stepSum (high M b ε θ) (List.range' j (n + 2)) = n * (θ * (1 + 2 * ε)) + (1 + ε)
  | 0, j, hj => by
    obtain rfl : j = 2 * M := by omega
    simp only [List.range'_succ, List.range'_zero, stepSum]
    rw [high_turn hM]
    push_cast; ring
  | n + 1, j, hj => by
    have ih := high_line hM n (j + 1) (by omega)
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, List.range'_succ]
    rw [show n + 2 = (n + 1) + 1 by ring, List.range'_succ] at ih ⊢
    simp only [stepSum]
    rw [ih, high_step hM (by omega)]
    push_cast; ring

theorem range_chain {j n : ℕ} (h : j + n ≤ 2 * M + 2) : (List.range' j n).IsChain (Edge M) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_range'] at hi
  simp only [List.getElem_range']
  unfold Edge; omega

theorem p_chain {j n : ℕ} (h : j + n ≤ 2 * M + 3) : ((List.range' j n).map (p M)).IsChain (Edge M) := by
  rw [List.isChain_map, List.isChain_iff_getElem]
  intro i hi
  rw [List.length_range'] at hi
  simp only [List.getElem_range']
  have := p_edge (M := M) (k := j + i) (by omega)
  rwa [show j + 1 * i = j + i by omega, show j + 1 * (i + 1) = j + i + 1 by omega]

/-- The weight of the steps between the clusters `L` in one lane is at most their upper ends. -/
theorem cross_le (H : Fit M b J κ ε η θ) {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ}
    (hw : ∀ e ∈ (kn H).G.edgeSet, (kn H).lo e ≤ w e ∧ w e ≤ (kn H).hi e) (j : ℕ) {L : List ℕ}
    (hL : L.IsChain (Edge M)) :
    stepSum (fun i i' => w s(nd H.J0 i j, nd H.J0 i' j)) L ≤ stepSum (high M b ε θ) L :=
  stepSum_le L fun _ _ hs => (w_cross H hw (hs.rel hL) j).2

/-! ## The offline optimum -/

/-- A walk to `t` pays for its last step. -/
theorem pays_last {d : ℝ} (hd : 0 ≤ d) : ∀ (F : List ℕ) (v : ℕ), (v :: F).getLast? = some (2 * M + 2) →
    v ≠ 2 * M + 2 → d ≤ stepSum (fun x y => if x = 2 * M + 2 ∨ y = 2 * M + 2 then d else 0) (v :: F)
  | [], v, h, hv => absurd (by simpa using h) hv
  | u :: F, v, h, hv => by
    rw [List.getLast?_cons_cons] at h
    simp only [stepSum]
    have h0 : 0 ≤ stepSum (fun x y => if x = 2 * M + 2 ∨ y = 2 * M + 2 then d else 0) (u :: F) :=
      stepSum_nonneg (fun x y => by split_ifs <;> linarith) _
    by_cases hu : u = 2 * M + 2
    · rw [ite_eq_left (Or.inr hu)]
      linarith
    · have := pays_last hd F u h hu
      have h1 : (0 : ℝ) ≤ if v = 2 * M + 2 ∨ u = 2 * M + 2 then d else 0 := by split_ifs <;> linarith
      linarith

/-- **If in every lane both edges to `t` weigh `d` more than their lower ends, so does the optimum** more than the walk
along the line. -/
theorem opt_ge_exit (H : Fit M b J κ ε η θ) (hb : base M b ε ≤ κ * (6 * M + 1 + b))
    {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ}
    (hw : ∀ e ∈ (kn H).G.edgeSet, (kn H).lo e ≤ w e ∧ w e ≤ (kn H).hi e) {d : ℝ} (hd : 0 ≤ d)
    (h1 : ∀ j < J, κ * (2 * M + b) + d ≤ exitW H.J0 w 1 j)
    (h2 : ∀ j < J, (b + 4) + d ≤ exitW H.J0 w (2 * M + 1) j) : base M b ε + d ≤ optW (kn H) w := by
  refine le_optW (K := kn H) fun T hT => ?_
  obtain ⟨F, g1, g2, g3⟩ := tour_core H hT
  have k1 := base_le H.hM H.hε H.hκ hb g2 g3 H.hκ1
  have k2 := pays_last hd F 0 g2.2 (by omega)
  have k3 := stepSum_add (low M b κ ε) (fun x y => if x = 2 * M + 2 ∨ y = 2 * M + 2 then d else 0) (0 :: F)
  refine (add_le_add k1 k2).trans (k3.symm.le.trans ?_)
  rw [← g1]
  refine core_le (fun e he => ((kn H).lo_pos e he).le.trans (hw e he).1) (fun x y h h' => ?_) hT.2.2.1
  obtain ⟨hl, he⟩ := prod_edge h h'
  have hlow := (hw s(x, y) h).1
  rw [lo_out H h'] at hlow
  have at_node : ∀ (z : Fin ((2 * M + 3) * J)) (i : ℕ), cl z = i → z = nd H.J0 i (ln z) := fun z i hz => by
    rw [← hz, nd_cl]
  rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) H.hM he with k | k | k | k | k
  · rw [ite_eq_right (by omega)]; linarith
  · rw [ite_eq_right (by omega)]; linarith
  · rw [ite_eq_right (by omega)]; linarith
  · obtain ⟨k0, -, -, -, -, -, k6, -⟩ := k
    rw [ite_eq_left (by omega), k6]
    have := h1 (ln x) (ln_lt H.J0 x)
    unfold exitW at this
    rcases k0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [at_node x _ a1, at_node y _ a2, ← hl]
      exact this
    · rw [at_node x _ a1, at_node y _ a2, ← hl, Sym2.eq_swap]
      exact this
  · obtain ⟨k0, -, -, -, -, -, k6, -⟩ := k
    rw [ite_eq_left (by omega), k6]
    have := h2 (ln x) (ln_lt H.J0 x)
    unfold exitW at this
    rcases k0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [at_node x _ a1, at_node y _ a2, ← hl]
      exact this
    · rw [at_node x _ a1, at_node y _ a2, ← hl, Sym2.eq_swap]
      exact this

/-! ## The ratio of the strategy -/

/-- **The strategy with threshold `ν (2M + b)` is a plan of ratio `ρ`** on the lane instance, for all weights in the
intervals, if `ρ` satisfies one inequality for each of the three ways it can end. -/
theorem exists_plan (H : Fit M b J κ ε η θ) (hb : base M b ε ≤ κ * (6 * M + 1 + b)) (hρ : 1 ≤ ρ)
    (hout : 2 * (θ * (1 + 2 * ε)) + (4 * M - 1 + ε) + ν * (2 * M + b) + 2 * dust M J η ≤ ρ * base M b ε)
    (hnear : 2 * M * (θ * (1 + 2 * ε)) + (1 + ε) + θ * (b + 4) + 2 * dust M J η ≤
      ρ * (base M b ε + (ν - κ) * (2 * M + b)))
    (hfar : 2 * M * (θ * (1 + 2 * ε)) + (1 + ε) + (b + 4) + 2 * dust M J η ≤ ρ * base M b ε) :
    ∃ P, Plan ρ (kn H) P := by
  have hM := H.hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hJ1 : 1 < J := by have := H.hJ; omega
  have hη := H.hη
  have e01 : Edge M 0 1 := by unfold Edge; omega
  have e12 : Edge M 1 2 := by unfold Edge; omega
  have e31 : Edge M 3 1 := by unfold Edge; omega
  have e1t : Edge M 1 (2 * M + 2) := by unfold Edge; omega
  have eft : Edge M (2 * M + 1) (2 * M + 2) := by unfold Edge; omega
  have p1 : p M 1 = 2 := by unfold p; rw [ite_eq_left hM]
  have p2 : p M (2 * M) = 3 := by unfold p; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have p3 : p M (2 * M + 1) = 1 := by unfold p; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have hr1 : List.range' 1 (2 * M) = 1 :: List.range' 2 (2 * M - 1) := by
    rw [show 2 * M = (2 * M - 1) + 1 by omega, List.range'_succ]; simp
  have hr2 : List.range' 1 (2 * M) = List.range' 1 (2 * M - 1) ++ [2 * M] := by
    conv_lhs => rw [show 2 * M = (2 * M - 1) + 1 by omega, List.range'_concat]
    congr 2; omega
  have hs1 : List.range' 2 (2 * M) = 2 :: List.range' 3 (2 * M - 1) := by
    rw [show 2 * M = (2 * M - 1) + 1 by omega, List.range'_succ]; simp
  have hs2 : List.range' 2 (2 * M) = List.range' 2 (2 * M - 1) ++ [2 * M + 1] := by
    conv_lhs => rw [show 2 * M = (2 * M - 1) + 1 by omega, List.range'_concat]
    congr 2; omega
  have hpU : ((List.range' 1 (2 * M)).map (p M)).IsChain (Edge M) := p_chain (by omega)
  have hpS : (List.range' 2 (2 * M)).IsChain (Edge M) := range_chain (by omega)
  -- the pieces
  obtain ⟨A, A1, A2, A3, A4, A5⟩ := piece (M := M) H.J0 H.J0 H.J0 hη.le (L := [0, 1]) (v := 0) (e := 1) rfl rfl
    (by simpa using e01) (by intro i hi; simp at hi; omega)
  obtain ⟨U, U1, U2, U3, U4, U5⟩ := piece (M := M) H.J0 H.J0 H.J0 hη.le (L := (List.range' 1 (2 * M)).map (p M))
    (v := 2) (e := 3) (by rw [hr1, List.map_cons, p1]; rfl)
    (by rw [hr2, List.map_append, List.map_singleton, p2, List.getLast?_concat]) hpU
    (by intro i hi; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi; exact p_lt M k)
  obtain ⟨S, S1, S2, S3, S4, S5⟩ := piece (M := M) H.J0 H.J0 hJ1 hη.le (L := List.range' 2 (2 * M))
    (v := 2) (e := 2 * M + 1) (by rw [hs1]; rfl) (by rw [hs2, List.getLast?_concat]) hpS
    (by intro i hi; rw [List.mem_range'_1] at hi; omega)
  have hR : ∀ j, ∃ l, j < J → _ := fun j => by
    by_cases hj : j < J
    · obtain ⟨l, hl⟩ := piece (M := M) H.J0 hj H.J0 hη.le (L := [1, 2 * M + 2]) (v := 1) (e := 2 * M + 2) rfl rfl
        (by simpa using e1t) (by intro i hi; simp at hi; omega)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h => absurd h hj⟩
  have hR' : ∀ j, ∃ l, j < J → _ := fun j => by
    by_cases hj : j < J
    · obtain ⟨l, hl⟩ := piece (M := M) H.J0 hj H.J0 hη.le (L := [2 * M + 1, 2 * M + 2]) (v := 2 * M + 1)
        (e := 2 * M + 2) rfl rfl (by simpa using eft) (by intro i hi; simp at hi; omega)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose R hR using hR
  choose R' hR' using hR'
  have adjS : (prod M J).Adj (nd H.J0 (2 * M + 1) 1) (nd H.J0 (2 * M + 1) 0) := by
    refine Or.inl ⟨by rw [cl_nd, cl_nd], ?_⟩
    rw [ln_nd, ln_nd, Nat.mod_eq_of_lt hJ1, Nat.zero_mod]
    exact one_ne_zero
  have cover : ∀ l : List (Fin ((2 * M + 3) * J)), (∀ i < 2 * M + 3, ∀ x < J, nd H.J0 i x ∈ l) → ∀ v, v ∈ l :=
    fun l h v => by rw [← nd_cl H.J0 v]; exact h _ (cl_lt v) _ (ln_lt H.J0 v)
  refine ⟨strategy H.J0 (ν * (2 * M + b)) A U S R R', fun w => ?_, fun w w' k h => ?_, fun w hw => ?_⟩
  · -- it is a tour
    unfold strategy
    split_ifs with hc
    · obtain ⟨r1, r2, r3, r4, -⟩ := hR _ (best_spec H.J0 (exitW H.J0 w 1)).1
      generalize R (best J (exitW H.J0 w 1)) = Q at r1 r2 r3 r4 ⊢
      refine ⟨head_join A1, last_join (last_join r2), chain_join A2 (head_join U1) A3
        (chain_join U2 r1 U3 r3 (lane_adj H.J0 e31 0)) (lane_adj H.J0 e12 0), cover _ fun i hi x hx => ?_⟩
      by_cases h0 : i ≤ 1
      · exact List.mem_append_left _ (A4 i (by simp; omega) x hx)
      by_cases ht : i = 2 * M + 2
      · exact List.mem_append_right _ (List.mem_append_right _ (r4 i (by simp [ht]) x hx))
      · refine List.mem_append_right _ (List.mem_append_left _ (U4 i ?_ x hx))
        obtain ⟨k, hk, rfl⟩ := exists_p (M := M) (x := i) (by omega)
        refine List.mem_map_of_mem (List.mem_range'_1.2 ?_)
        have : k ≠ 0 := by rintro rfl; rw [p_zero] at h0; omega
        have : k ≠ 2 * M + 1 := by rintro rfl; rw [p3] at h0; omega
        have : k ≠ 2 * M + 2 := by
          rintro rfl
          refine ht ?_
          unfold p; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
    · obtain ⟨r1, r2, r3, r4, -⟩ := hR' _ (best_spec H.J0 (exitW H.J0 w (2 * M + 1))).1
      generalize R' (best J (exitW H.J0 w (2 * M + 1))) = Q at r1 r2 r3 r4 ⊢
      refine ⟨head_join (head_join A1), last_join r2, chain_join (last_join S2) r1
        (chain_join A2 S1 A3 S3 (lane_adj H.J0 e12 0)) r3 adjS, cover _ fun i hi x hx => ?_⟩
      by_cases h0 : i ≤ 1
      · exact List.mem_append_left _ (List.mem_append_left _ (A4 i (by simp; omega) x hx))
      by_cases ht : i = 2 * M + 2
      · exact List.mem_append_right _ (r4 i (by simp [ht]) x hx)
      · exact List.mem_append_left _ (List.mem_append_right _ (S4 i (List.mem_range'_1.2 (by omega)) x hx))
  · exact strategy_causal H.J0 _ (A4 1 (by simp))
      (fun x hx => List.mem_append_right _ (S4 _ (List.mem_range'_1.2 (by omega)) x hx)) w w' k h
  · -- its weight
    have hin := w_dust H hw
    obtain ⟨n1, n2⟩ := best_spec H.J0 (exitW H.J0 w 1)
    obtain ⟨f1, f2⟩ := best_spec H.J0 (exitW H.J0 w (2 * M + 1))
    have hnlow : ∀ j, κ * (2 * M + b) ≤ exitW H.J0 w 1 j := fun j => by
      have h1 := (w_cross H hw e1t j).1
      rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) hM e1t with k | k | k | k | k
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · rw [k.2.2.2.2.2.2.1] at h1; exact h1
      · exfalso; omega
    have hflow : ∀ j, (b : ℝ) + 4 ≤ exitW H.J0 w (2 * M + 1) j ∧ exitW H.J0 w (2 * M + 1) j ≤ θ * (b + 4) := fun j => by
      have h1 := w_cross H hw eft j
      rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) hM eft with k | k | k | k | k
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · rw [k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2] at h1; exact h1
    have hE : 0 ≤ ((J : ℝ) + 1) * η := by positivity
    have hηE : η ≤ ((J : ℝ) + 1) * η := by
      have : 0 ≤ (J : ℝ) * η := by positivity
      linarith
    have hD : (2 * M + 5) * (((J : ℝ) + 1) * η) ≤ 2 * dust M J η := by
      unfold dust
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * M + 1) hE
      linarith
    have a5 := A5 w hin
    have a6 := (w_cross H hw e01 0).2
    rw [high_step hM (i := 0) (by omega)] at a6
    have a7 := (w_cross H hw e12 0).2
    rw [high_step hM (i := 1) (by omega)] at a7
    simp only [stepSum, List.length_cons, List.length_nil] at a5
    push_cast at a5
    unfold strategy
    split_ifs with hc
    · -- out over the even clusters and back over the odd ones
      obtain ⟨r1, r2, r3, r4, r5⟩ := hR _ n1
      have r5 := r5 w hin
      simp only [stepSum, List.length_cons, List.length_nil] at r5
      push_cast at r5
      have u5 := U5 w hin
      have u6 := cross_le H hw 0 hpU
      have u7 := high_out (b := b) (ε := ε) (θ := θ) hM (2 * M - 1) 1 (by omega)
      rw [show 2 * M - 1 + 1 = 2 * M by omega, show 1 + (2 * M - 1) = 2 * M by omega] at u7
      have u8 := (w_cross H hw e31 0).2
      have u9 := high_p (b := b) (ε := ε) (θ := θ) hM (i := 2 * M) (by omega)
      rw [p2, p3] at u9
      have l1 : left M b ε 1 = 2 * ((M : ℝ) - 1) + (1 + ε) + 2 * M + (2 * M + b) := by
        unfold left; rw [ite_eq_left hM]; push_cast; ring
      have l2 : left M b ε (2 * M + 1) = 2 * M + b := by
        unfold left; rw [ite_eq_right (by omega), ite_eq_left le_rfl]; push_cast; ring
      rw [List.length_map, List.length_range'] at u5
      push_cast at u5
      rw [weight_join w A2 (head_join U1), weight_join w U2 r1]
      have hopt := opt_ge_exit H hb hw le_rfl (fun j _ => by rw [add_zero]; exact hnlow j)
        (fun j _ => by rw [add_zero]; exact (hflow j).1)
      rw [add_zero] at hopt
      have := mul_le_mul_of_nonneg_left hopt (by linarith : 0 ≤ ρ)
      have hc' : w s(nd H.J0 1 (best J (exitW H.J0 w 1)), nd H.J0 (2 * M + 2) (best J (exitW H.J0 w 1))) ≤
        ν * (2 * M + b) := hc
      linarith
    · -- along the line
      push Not at hc
      obtain ⟨r1, r2, r3, r4, r5⟩ := hR' _ f1
      have r5 := r5 w hin
      simp only [stepSum, List.length_cons, List.length_nil] at r5
      push_cast at r5
      have u5 := S5 w hin
      have u6 := cross_le H hw 0 hpS
      have u7 := high_line (b := b) (ε := ε) (θ := θ) hM (2 * M - 2) 2 (by omega)
      rw [show 2 * M - 2 + 2 = 2 * M by omega, Nat.cast_sub (by omega)] at u7
      push_cast at u7
      rw [List.length_range'] at u5
      push_cast at u5
      have u8 := hin _ _ adjS (by rw [cl_nd, cl_nd])
      rw [weight_join w (last_join S2) r1, weight_join w A2 S1]
      set f := exitW H.J0 w (2 * M + 1) (best J (exitW H.J0 w (2 * M + 1))) with hf
      have hfW : w s(nd H.J0 (2 * M + 1) (best J (exitW H.J0 w (2 * M + 1))),
        nd H.J0 (2 * M + 2) (best J (exitW H.J0 w (2 * M + 1)))) = f := rfl
      rw [hfW] at r5
      obtain ⟨hf1, hf2⟩ := hflow (best J (exitW H.J0 w (2 * M + 1)))
      rw [← hf] at hf1 hf2
      set n := exitW H.J0 w 1 (best J (exitW H.J0 w 1)) with hn
      have hn1 : κ * (2 * M + b) ≤ n := hnlow _
      have hopt := opt_ge_exit H hb hw (d := min (n - κ * (2 * M + b)) (f - (b + 4)))
        (le_min (by linarith) (by linarith))
        (fun j hj => by have := n2 j hj; have := min_le_left (n - κ * (2 * M + b)) (f - (b + 4)); linarith)
        (fun j hj => by have := f2 j hj; have := min_le_right (n - κ * (2 * M + b)) (f - (b + 4)); linarith)
      have hρ0 : 0 ≤ ρ := by linarith
      have hopt2 := mul_le_mul_of_nonneg_left hopt hρ0
      refine le_trans ?_ hopt2
      rcases min_cases (n - κ * (2 * M + b)) (f - (b + 4)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · have h3 := mul_le_mul_of_nonneg_left (by linarith : base M b ε + (ν - κ) * (2 * M + b) ≤
          base M b ε + (n - κ * (2 * M + b))) hρ0
        linarith
      · have h3 := mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ f - (b + 4))
        rw [mul_add]
        linarith

end strategy

/-! ## The family of lane instances -/

section family

/-- **The lane instances of `EstimatesRatio`** for the interval ratio `θ`: `κ ≤ κ₁` (always `κ ≥ 1/θ`), `ε ≤ ε₁`, `M ≥ M₁`,
total dust at most `1`, any number `J ≥ 6M + b + 3` of lanes, and `b` chosen as there: at the lower ends the walk out and
back costs as much as the walk along the line, up to `1`.  Only the known data are fixed, not the weights. -/
def LaneFamily (θ κ₁ ε₁ : ℝ) (M₁ : ℕ) : Set Known :=
  {K | ∃ (M b J : ℕ) (κ ε η : ℝ) (H : Fit M b J κ ε η θ), K = kn H ∧ base M b ε ≤ κ * (6 * M + 1 + b) ∧
    κ * (6 * M + 1 + b) ≤ base M b ε + 1 ∧ κ ≤ κ₁ ∧ ε ≤ ε₁ ∧ M₁ ≤ M ∧ dust M J η ≤ 1}

/-- The consequence of the choice of `b` that is used. -/
theorem tie {M b J : ℕ} {κ ε η θ : ℝ} (H : Fit M b J κ ε η θ) (h : κ * (6 * M + 1 + b) ≤ base M b ε + 1) :
    6 * M + 1 + (b : ℝ) ≤ θ * (base M b ε + 1) := by
  have h1 := mul_le_mul_of_nonneg_left h (by linarith [H.hθ] : 0 ≤ θ)
  have h2 := mul_le_mul_of_nonneg_right H.hκθ (by positivity : (0 : ℝ) ≤ 6 * M + 1 + b)
  linarith

/-- **At `θ = 8/5` a plan of ratio `7/5 < 3/2`.** -/
theorem plan_eight_fifths {K : Known} (hK : K ∈ LaneFamily (8 / 5) (313 / 500) (1 / 1000) 1000) :
    ∃ P, Plan (7 / 5) K P := by
  obtain ⟨M, b, J, κ, ε, η, H, rfl, hb, hb', hκ, hε, hM, hD⟩ := hK
  have t := tie H hb'
  have hM' : (1000 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hε0 := H.hε
  have e1 : (M : ℝ) * ε ≤ M * (1 / 1000) := mul_le_mul_of_nonneg_left hε (by linarith)
  have e2 : 0 ≤ (M : ℝ) * ε := by positivity
  have e3 := mul_le_mul_of_nonneg_right hκ (by linarith : (0 : ℝ) ≤ 2 * M + b)
  refine exists_plan (ν := 39 / 50) H hb (by norm_num) ?_ ?_ ?_ <;> unfold base at * <;> linarith

/-- **At `θ = 2` a plan of ratio `17/10`.** -/
theorem plan_two {K : Known} (hK : K ∈ LaneFamily 2 (501 / 1000) (1 / 1000) 1000) :
    ∃ P, Plan (17 / 10) K P := by
  obtain ⟨M, b, J, κ, ε, η, H, rfl, hb, hb', hκ, hε, hM, hD⟩ := hK
  have t := tie H hb'
  have hM' : (1000 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hε0 := H.hε
  have e1 : (M : ℝ) * ε ≤ M * (1 / 1000) := mul_le_mul_of_nonneg_left hε (by linarith)
  have e2 : 0 ≤ (M : ℝ) * ε := by positivity
  have e3 := mul_le_mul_of_nonneg_right hκ (by linarith : (0 : ℝ) ≤ 2 * M + b)
  refine exists_plan (ν := 687 / 1000) H hb (by norm_num) ?_ ?_ ?_ <;> unfold base at * <;> linarith

/-- **For every `1 < θ ≤ 2` a plan of ratio below `θ`**, with one bound for all sizes: with `u = (θ-1)/(2(θ+1))` the ratio
is `θ - u/2`. -/
theorem plan_general {θ u : ℝ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) (hu : u = (θ - 1) / (2 * (θ + 1))) {M₁ : ℕ}
    (hM₁ : 26 ≤ u * M₁) {K : Known} (hK : K ∈ LaneFamily θ (1 - 2 * u) (u / 8) M₁) : ∃ P, Plan (θ - u / 2) K P := by
  obtain ⟨M, b, J, κ, ε, η, H, rfl, hb, hb', hκ, hε, hM, hD⟩ := hK
  have t := tie H hb'
  have hu1 : u * (2 * (θ + 1)) = θ - 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by rw [hu]; exact div_pos (by linarith) (by linarith)
  have hu4 : 4 * u ≤ θ - 1 := by nlinarith
  have hu6 : u ≤ 1 / 6 := by nlinarith
  have hM' : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have hum : 26 ≤ u * M := hM₁.trans (mul_le_mul_of_nonneg_left hM' hu0.le)
  have hM0 : (156 : ℝ) ≤ M := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hε0 := H.hε
  have hε1 : ε ≤ 1 / 48 := by linarith
  have e1 : (M : ℝ) * ε ≤ M * (1 / 48) := mul_le_mul_of_nonneg_left hε1 (by linarith)
  have e2 : 0 ≤ (M : ℝ) * ε := by positivity
  have hL : base M b ε = 2 * M + 4 * (M * ε) + 5 + ε + b := by unfold base; ring
  set B : ℝ := 2 * M + b with hB
  have hB0 : 0 ≤ B := by linarith
  have hLB : base M b ε ≤ B + M / 12 + 6 := by linarith
  have hLB' : B + 5 ≤ base M b ε := by linarith
  have huL := mul_le_mul_of_nonneg_left hLB hu0.le
  have huB : u * (2 * M) ≤ u * B := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have hθε : θ * ε ≤ 2 * (1 / 48) := mul_le_mul hθ2 hε1 hε0.le (by norm_num)
  refine exists_plan (ν := 1 - u) H hb (by linarith) ?_ ?_ ?_
  · rw [← hB]
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (by linarith : u ≤ 1 - u - κ) hB0
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 (base M b ε)) (by linarith : 0 ≤ θ - u / 2)
    rw [← hB]
    refine le_trans ?_ h2
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 11 / 12 ≤ θ - u / 2) (mul_nonneg hu0.le hB0)
    have h4 : 2 * M * (θ * (1 + 2 * ε)) + (1 + ε) + θ * (b + 4) = θ * base M b ε - (θ - 1) * (1 + ε) := by
      unfold base; ring
    have h5 := mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ 1 + ε)
    linarith
  · have h1 : θ * (2 * M + 4 * (M * ε) + 6 + ε) ≤ 2 * (2 * M + 4 * (M * ε) + 6 + ε) :=
      mul_le_mul_of_nonneg_right hθ2 (by linarith)
    have h2 : 2 * (M : ℝ) - 8 * (M * ε) - 12 ≤ (θ - 1) * (b + 5 + ε) := by
      have h3 := mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ 5 + ε)
      rw [hL] at t
      linarith
    have h4 := mul_le_mul_of_nonneg_right (by linarith : u / 2 ≤ (θ - 1) / 8) (by linarith : (0 : ℝ) ≤ b + 5 + ε)
    have h5 := mul_le_mul_of_nonneg_right hu6 (by linarith : 0 ≤ (M : ℝ) + 2 * (M * ε))
    have h6 : (θ - u / 2) * base M b ε - (2 * M * (θ * (1 + 2 * ε)) + (1 + ε) + (b + 4)) =
        (θ - 1) * (b + 5 + ε) - u / 2 * (b + 5 + ε) - u * (M + 2 * (M * ε)) := by unfold base; ring
    linarith

/-- **An algorithm that beats the lane instance, for every `1 < θ ≤ 2`**: one bound `ρ < θ` and one algorithm for the
whole family (all sizes, all numbers of lanes) and for ALL weights in the intervals, so also against an adversary that
fixes the weights at a cluster when the robot enters it. -/
theorem beats_lanes {θ : ℝ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) : ∃ ρ < θ, ∃ κ₁ > 1 / θ, ∃ ε₁ > 0, ∃ M₁ : ℕ, ∃ A : Algorithm,
    (∀ I, Solves A I) ∧ ∀ I : Instance, I.known ∈ LaneFamily θ κ₁ ε₁ M₁ → ratio A I ≤ ρ := by
  set u := (θ - 1) / (2 * (θ + 1)) with hu
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (26 / u)
  rw [div_lt_iff₀ hu0] at hM₁
  refine ⟨θ - u / 2, by linarith, 1 - 2 * u, ?_, u / 8, by linarith, M₁, steer (θ - u / 2), steer_solves _,
    fun I hI => steer_ratio I (plan_general hθ hθ2 hu (by linarith) hI)⟩
  have h1 : 1 - 2 * u = 2 / (θ + 1) := by rw [hu]; field_simp; ring
  rw [h1, gt_iff_lt, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- **At `θ = 8/5` the value of the lane instance is at most `7/5`**, so below `3/2`. -/
theorem lanes_eight_fifths (I : Instance) (hI : I.known ∈ LaneFamily (8 / 5) (313 / 500) (1 / 1000) 1000) :
    ratio (steer (7 / 5)) I ≤ 7 / 5 := steer_ratio I (plan_eight_fifths hI)

/-- **At `θ = 2` the value of the lane instance is at most `17/10`.** -/
theorem lanes_two (I : Instance) (hI : I.known ∈ LaneFamily 2 (501 / 1000) (1 / 1000) 1000) :
    ratio (steer (17 / 10)) I ≤ 17 / 10 := steer_ratio I (plan_two hI)

/-- `1/q` is close to `1/m` if `q` is close to `m`. -/
theorem inv_near {m c q : ℝ} (hm : 1 < m) (hc : 0 ≤ c) (hq : q = m - c) (hq1 : 1 < q) : 1 / q ≤ 1 / m + c := by
  have h1 : 1 ≤ q * m := by nlinarith
  have h2 : 1 / q - 1 / m = c / (q * m) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    congr 1
    linarith
  have h3 : c / (q * m) ≤ c := div_le_self hc h1
  linarith

/-- The closing computation of `family_hard`. -/
theorem close_ratio {m δ q κ ε L D x : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hqκ : q * κ = 1) (hP : L ≤ κ * x)
    (hm : m - δ ≤ q - δ / 2) (hD : 0 < D) (hDδ : D ≤ δ / 8) (hL : 5 ≤ L) (hε : 0 < ε) :
    m - δ ≤ (x + ε) / (L + D) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : q * L ≤ x := by
    have h2 := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ q)
    rwa [← mul_assoc, hqκ, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ L + D)
  have h4 : q * D ≤ 2 * D := mul_le_mul_of_nonneg_right hq2.le hD.le
  have h5 : δ / 2 * 5 ≤ δ / 2 * (L + D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 800000 in
/-- **The family contains the hard instances of `EstimatesRatio`**: on some instance of it every least-worst-ratio rule has
ratio at least `min(θ, 2) - δ`.  (The parameters are those of `EstimatesRatio.exists_instance`, with `κ`, `ε`, `M` in the
prescribed range.) -/
theorem family_hard {θ δ κ₁ ε₁ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ) (hκ₁ : 1 / min θ 2 < κ₁) (hε₁ : 0 < ε₁) (M₁ : ℕ) :
    ∃ I : Instance, I.known ∈ LaneFamily θ κ₁ ε₁ M₁ ∧ I.known.vartheta = θ ∧
      ∀ A, LeastWorst A → Solves A I ∧ min θ 2 - δ ≤ ratio A I := by
  set m₀ := min θ 2 with hm₀
  have hm1 : 1 < m₀ := lt_min hθ one_lt_two
  have hm2 : m₀ ≤ 2 := min_le_right _ _
  have hmθ : m₀ ≤ θ := min_le_left _ _
  set a := κ₁ - 1 / m₀ with ha
  have ha0 : 0 < a := by linarith
  set c := min a (min (δ / 2) ((m₀ - 1) / 2)) with hc
  have hc0 : 0 < c := lt_min ha0 (lt_min (by linarith) (by linarith))
  have hca : c ≤ a := min_le_left _ _
  have hc1 : c ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ (m₀ - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set q := m₀ - c with hq
  have hq1 : 1 < q := by linarith
  have hq2 : q < 2 := by linarith
  set τ := θ - q with hτ
  have hτ0 : 0 < τ := by linarith
  set κ := 1 / q with hκ
  have hqκ : q * κ = 1 := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by nlinarith
  have hκ2 : 1 / 2 < κ := by nlinarith
  have hκa : κ ≤ κ₁ := by
    have := inv_near hm1 hc0.le hq hq1
    linarith
  set ε := min ε₁ (min ((2 * κ - 1) / 2) (min (τ / 32) (1 / 8))) with hε
  have hε0 : 0 < ε := lt_min hε₁ (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hεκ : ε ≤ (2 * κ - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε8 : ε ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M, hMgt⟩ := exists_nat_gt (40 / τ + 40 + M₁)
  have h40 : 0 < 40 / τ := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg M₁
  have hM20 : (40 : ℝ) < M := by linarith
  have hMM : M₁ ≤ M := by exact_mod_cast (by linarith : (M₁ : ℝ) ≤ M)
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith : (1 : ℝ) ≤ M)
  have hτM : 40 < τ * (M - 40) := by
    have h1 : 40 / τ < M - 40 := by linarith
    rw [div_lt_iff₀ hτ0] at h1
    linarith
  -- the length `b`
  set X := (6 * κ - 2 - 4 * ε) * M - 5 - ε + κ with hX
  have hX0 : 0 ≤ X := by
    have h1 : (1 / 2 : ℝ) * M ≤ (6 * κ - 2 - 4 * ε) * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  set b := ⌊X / (1 - κ)⌋₊ with hb
  have hκ0 : 0 < 1 - κ := by linarith
  have hb1 : (b : ℝ) * (1 - κ) ≤ X := by
    rw [← le_div_iff₀ hκ0]; exact Nat.floor_le (div_nonneg hX0 hκ0.le)
  have hb2 : X - (1 - κ) ≤ b * (1 - κ) := by
    have h1 : X / (1 - κ) < b + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hκ0] at h1
    linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hbase : base M b ε = 2 * M * (1 + 2 * ε) + (1 + ε) + (b + 4) := rfl
  have hεM : 0 ≤ ε * M := by positivity
  have hP3 : base M b ε ≤ κ * (6 * M + 1 + b) := by rw [hbase]; linarith
  have hP3' : κ * (6 * M + 1 + b) ≤ base M b ε + 1 := by rw [hbase]; linarith
  have hL : 2 * M + b + 5 ≤ base M b ε := by rw [hbase]; linarith
  set L := base M b ε with hLdef
  have hL0 : 0 < L := by linarith
  -- the lanes and the dust
  set J := 6 * M + b + 3 with hJ
  set D := min (ε / 8) (δ / 8) with hD
  have hD0 : 0 < D := lt_min (by linarith) (by linarith)
  have hDε : D ≤ ε / 8 := min_le_left _ _
  have hDδ : D ≤ δ / 8 := min_le_right _ _
  set η := D / ((2 * M + 3) * (J + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hdust : dust M J η = D := by
    unfold dust
    rw [hη]
    field_simp
  have H : Fit M b J κ ε η θ := ⟨hM1, le_rfl, by linarith, hκ1.le, hε0, by linarith, hη0, hθ.le, by nlinarith⟩
  -- the bound `ρ` on the worst ratio
  set ρ := (6 * M + b + 1 + ε + D) / L with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρL : ρ * L = 6 * M + b + 1 + ε + D := div_mul_cancel₀ _ hL0.ne'
  set s := 1 / L with hs
  have hs0 : 0 < s := by positivity
  have hsL : s * L = 1 := by rw [hs]; field_simp
  have hρκ : ρ * κ ≤ 1 + 2 * s := by
    have h1 : (ρ * κ) * L ≤ (1 + 2 * s) * L := by
      have h2 : (ρ * κ) * L = κ * (6 * M + 1 + b) + κ * (ε + D) := by
        rw [mul_right_comm, hρL]; ring
      have h3 : κ * (ε + D) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hκ1.le (by linarith : 0 ≤ ε + D)
        linarith
      have h4 : (1 + 2 * s) * L = L + 2 := by linarith
      rw [h2, h4]; linarith
    exact le_of_mul_le_mul_right h1 hL0
  have hs1 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρq : ρ = q * (ρ * κ) := by
    rw [mul_left_comm, hqκ, mul_one]
  have hρ3 : ρ ≤ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hρκ (by linarith : 0 ≤ q)
    have h2 := mul_le_mul_of_nonneg_right hq2.le (by linarith : 0 ≤ 1 + 2 * s)
    rw [← hρq] at h1
    linarith
  have hP1 : ρ * (L + dust M J η) < 6 * M + b + 1 + 2 * ε := by
    rw [hdust, mul_add, hρL]
    have := mul_le_mul_of_nonneg_right hρ3 hD0.le
    linarith
  have hP2 : ∀ k : ℕ, k ≤ M → ρ * (κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (k + 2) + dust M J η) <
      6 * k - 3 + q * (2 * M - 1 - 2 * k) + θ * (b + 4) := by
    intro k hk
    rw [hdust]
    exact slack hq1.le hq2.le hτ0 hqκ hκ2.le hε0.le hε8 hετ hτM hb2 hL hs0.le hsL hρκ hρ3 hD0.le (by linarith)
      hb0 (Nat.cast_nonneg k) (by exact_mod_cast hk)
  have hfin := fun A hA => ins_ratio (A := A) H hρ0 hq1.le hq2.le (by linarith) hP3
    (by rw [hdust, hρL]) hP1 hP2 hA
  refine ⟨ins H, ⟨M, b, J, κ, ε, η, H, rfl, hP3, hP3', hκa, min_le_left _ _, hMM, by rw [hdust]; linarith⟩,
    ins_vartheta H, fun A hA => ⟨(hfin A hA).1, le_trans ?_ (hfin A hA).2⟩⟩
  rw [hdust]
  have := close_ratio (x := 6 * M + 1 + b) hq1 hq2 hqκ hP3 (by linarith : m₀ - δ ≤ q - δ / 2) hD0 hDδ (by linarith) hε0
  rwa [show (6 * M + 1 + b + ε : ℝ) = 6 * M + b + 1 + ε by ring] at this

/-- **Separation.**  For every `1 < θ ≤ 2` there are `ρ < θ` and an algorithm `A` that explores every instance, such that for
every `δ > 0` some lane instance with `ϑ = θ` forces every least-worst-ratio rule to ratio at least `θ - δ`, while `A` has
ratio at most `ρ` on it, for all weights in its intervals. -/
theorem separation {θ : ℝ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) : ∃ ρ < θ, ∃ A : Algorithm, (∀ I, Solves A I) ∧
    ∀ δ > 0, ∃ I : Instance, I.known.vartheta = θ ∧ (∀ A', LeastWorst A' → θ - δ ≤ ratio A' I) ∧
      ∀ I' : Instance, I'.known = I.known → ratio A I' ≤ ρ := by
  obtain ⟨ρ, hρ, κ₁, hκ₁, ε₁, hε₁, M₁, A, hA, h⟩ := beats_lanes hθ hθ2
  refine ⟨ρ, hρ, A, hA, fun δ hδ => ?_⟩
  have hm : min θ 2 = θ := min_eq_left hθ2
  obtain ⟨I, h1, h2, h3⟩ := family_hard hθ hδ (by rw [hm]; exact hκ₁) hε₁ M₁
  exact ⟨I, h2, fun A' hA' => hm ▸ (h3 A' hA').2, fun I' hI' => h I' (hI' ▸ h1)⟩

/-- **The families at `θ = 8/5` and `θ = 2` are not empty.** -/
theorem family_nonempty : (LaneFamily (8 / 5) (313 / 500) (1 / 1000) 1000).Nonempty ∧
    (LaneFamily 2 (501 / 1000) (1 / 1000) 1000).Nonempty := by
  obtain ⟨I, h, -⟩ := family_hard (θ := 8 / 5) (δ := 1) (κ₁ := 313 / 500) (ε₁ := 1 / 1000) (by norm_num) one_pos
    (by rw [min_eq_left (by norm_num)]; norm_num) (by norm_num) 1000
  obtain ⟨I', h', -⟩ := family_hard (θ := 2) (δ := 1) (κ₁ := 501 / 1000) (ε₁ := 1 / 1000) (by norm_num) one_pos
    (by rw [min_self]; norm_num) (by norm_num) 1000
  exact ⟨⟨_, h⟩, ⟨_, h'⟩⟩

end family


/-! ## A bound for all algorithms, for `θ ≥ 37/10` -/

section game

open MobilityMatters.Survey.OnlineExploration.EstimatesMiddle

/-- **The game at `θ = 37/10`**, seven nodes, ratio `199/100`.  Found by the search of #7384, rounded here. -/
def gameThirtySeven : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 2090, 2060, 5000, 2179, 2086, 1950,
    2090, 0, 1430, 1530, 1360, 1400, 2070,
    2060, 1430, 0, 1500, 1380, 1430, 2050,
    5000, 1530, 1500, 0, 1350, 1530, 2080,
    2179, 1360, 1380, 1350, 0, 1360, 1910,
    2086, 1400, 1430, 1530, 1360, 0, 2070,
    1950, 2070, 2050, 2080, 1910, 2070, 0]
  hi := [0, 7733, 2060, 18500, 2179, 2086, 7215,
    7733, 0, 5291, 5661, 5032, 5180, 7659,
    2060, 5291, 0, 5550, 5106, 5291, 7585,
    18500, 5661, 5550, 0, 4995, 5661, 7696,
    2179, 5032, 5106, 4995, 0, 5032, 7067,
    2086, 5180, 5291, 5661, 5032, 0, 7659,
    7215, 7659, 7585, 7696, 7067, 7659, 0]
  tab := []
  tours := [[0, 5, 4, 1, 3, 2, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 2, 4, 3, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 4, 1, 2, 3, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 2, 5, 4, 1, 3, 1, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 5, 1, 2, 3, 6], [0, 4, 5, 2, 1, 3, 6], [0, 5, 1, 4, 1, 3, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 2, 3, 2, 1, 4, 5, 6], [0, 2, 3, 5, 4, 1, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 4, 3, 5, 2, 1, 6], [0, 4, 1, 5, 2, 3, 6], [0, 5, 3, 4, 3, 2, 1, 6],
    [0, 5, 2, 4, 2, 3, 1, 6], [0, 4, 3, 4, 5, 1, 2, 6], [0, 5, 1, 2, 4, 2, 3, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 1, 3, 1, 2, 6], [0, 5, 3, 1, 4, 2, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 3, 4, 5, 2, 1, 6],
    [0, 2, 5, 1, 4, 1, 3, 6], [0, 2, 5, 4, 1, 3, 6], [0, 4, 2, 5, 1, 3, 1, 6],
    [0, 1, 5, 4, 2, 3, 2, 6], [0, 4, 1, 2, 5, 3, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 5, 3, 2, 4, 2, 1, 6], [0, 5, 3, 5, 4, 1, 2, 6], [0, 2, 3, 2, 5, 4, 1, 6],
    [0, 4, 5, 3, 1, 2, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 5, 1, 4, 2, 3, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 2, 5, 1, 3, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 3, 5, 1, 2, 4, 6], [0, 2, 3, 2, 1, 5, 4, 6], [0, 2, 1, 5, 4, 3, 6],
    [0, 5, 1, 2, 3, 4, 3, 6], [0, 5, 3, 5, 2, 1, 4, 6], [0, 1, 3, 1, 2, 5, 4, 6],
    [0, 1, 2, 5, 4, 3, 6], [0, 2, 5, 1, 3, 4, 3, 6], [0, 1, 2, 3, 5, 4, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 2, 3, 1, 4, 5, 6], [0, 1, 3, 1, 4, 5, 2, 6],
    [0, 1, 4, 5, 2, 3, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 5, 2, 3, 4, 3, 1, 6], [0, 5, 3, 2, 1, 4, 1, 6],
    [0, 5, 1, 3, 4, 3, 2, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 1, 5, 4, 3, 2, 6], [0, 4, 3, 1, 2, 5, 6], [0, 2, 5, 4, 3, 1, 6], [0, 4, 1, 3, 2, 5, 6],
    [0, 4, 2, 3, 1, 5, 6], [0, 5, 4, 1, 2, 6, 3, 6], [0, 2, 1, 4, 5, 6, 3, 6],
    [0, 1, 4, 5, 3, 2, 6], [0, 2, 5, 4, 1, 6, 3, 6], [0, 1, 4, 5, 2, 6, 3, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311224a98a2560c1a1850c18303095830686133060d0e2c4ce162c48,
    0x8889301448c181489428248983030a183030a18301850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0d0a224848b028848b02,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080840808204041020104080840808204041020082040420404102020810082040402104011020208084,
    0x4021008408020410902204021004204022040410202081004204024080420402102004408024080820404102,
    0x210202080410202204009020088100410103020820108101040440802020880160401100840804021082060,
    0x200881008408041020240882010810104042040240084011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200040220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002000800000880820000000000000000000000,
    0x8088042000402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020208000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x0,
    0x0,
    0x880820000000000001040480220004012020800100880820000000000000000000000000000000000000000,
    0x48022000000000000000008000000400a02080000048082000000000000000028022000400200080000,
    0x1080000088042000000000000000000000000000000000100000000000000000000002028012000100a0088,
    0x480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008002000000a00080000048022000000000000002008012000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [0x181801080a0a0a0a0a0a0a0a0a0a0a0a1d1d0a0a03030303030303033232313103031d1d0303030303030303,
    0x343418180b0b0b0b0b0b0b0b33330b0b01080108131308130303031303030303030303031d46030301010101,
    0x2021e1e0202020202020202030303033535031903031919191919190b0b131313130b0b2323232318471818,
    0x20202021e48020202040404090901040505050505050505050505051e1e0505020202020202020236362424,
    0x14140c0c090909091f491f1f38381f1f0c0c0c0c0c0c0c0c37370c0c04040404141404140202021402020202,
    0x50500000000114a0000003a0011020e02023939022002022424202020200c0c1414,
    0x4000000000007001100000000001100000000000000000007050a000404070d4b0000003a0011,
    0x10100000004000000000009000500000001010500000000,
    0x606060606060606113c0606001a001a1a4e06063b3b27270206064d064c0606111106060000000000000000,
    0x2828000021213d3d0707070709090007000000000000000000000000113c0000000700071212071206061212,
    0x3f3f1515001b001b081a001b00000909291b1b1b292927121a1a121209090909512802212150214f09123e3e,
    0x222204220404042c41412c2c101010101010101040401010082b082b0808082a0e0e2a2a1515151515150e0e,
    0xf0f020e02020e0e040f0e0e0e0f01010e0e0101040402040404052d05052d2d010405050505010105050101,
    0x4172626171717070707161616162525012f0101085201010101222201012f2f01010f0f2e2e0f0f04040404,
    0x8000800000404040407070d0d000d4444000d000d43430d0d0d0000001616161625251717041742420417,
    0x1010f2e0f0f080f0d1c0d1c082b0d1c0d0d04041c451b451c1c30301a302626000000000707000000000000,
    0x1010101080801010101010101010101]

theorem gameThirtySeven_valid : gameThirtySeven.Valid 37 10 := by decide +kernel

theorem gameThirtySeven_check : gameThirtySeven.check 199 100 = true := by decide +kernel

/-- **Ratio `199/100` for every algorithm and every `θ ≥ 37/10`** (`49/25` in `EstimatesMiddle`). -/
theorem ratio_ge_thirty_seven_tenths (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 37 / 10 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (199 / 100 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameThirtySeven_valid (by norm_num) (by norm_num)
    gameThirtySeven_check A hsol θ (by linarith) (by norm_num; linarith)

/-- `EstimatesMiddle.bound`, raised to `199/100` for `37/10 ≤ θ < 15/4`. -/
noncomputable def lanesBound (θ : ℝ) : ℝ :=
  if 37 / 10 ≤ θ ∧ θ < 15 / 4 then 199 / 100 else EstimatesMiddle.bound θ

/-- `lanesBound` is nowhere below `EstimatesMiddle.bound`, and above it for `37/10 ≤ θ < 15/4`. -/
theorem bound_le_lanesBound (θ : ℝ) : EstimatesMiddle.bound θ ≤ lanesBound θ ∧
    (37 / 10 ≤ θ → θ < 15 / 4 → EstimatesMiddle.bound θ < lanesBound θ) := by
  have key : 37 / 10 ≤ θ → θ < 15 / 4 → EstimatesMiddle.bound θ < lanesBound θ := fun h1 h2 => by
    have e1 : lanesBound θ = 199 / 100 := ite_eq_left ⟨h1, h2⟩
    have e2 : EstimatesMiddle.bound θ = 49 / 25 := by
      unfold EstimatesMiddle.bound
      rw [ite_eq_right (not_le.2 h2), ite_eq_left (by linarith)]
    rw [e1, e2]; norm_num
  refine ⟨?_, key⟩
  by_cases h : 37 / 10 ≤ θ ∧ θ < 15 / 4
  · exact (key h.1 h.2).le
  · exact (ite_eq_right h : lanesBound θ = _).ge

/-- **The lower bound `lanesBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`3/2 < ϑ < 15/4`. -/
theorem needsAt_lanesBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => lanesBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : 37 / 10 ≤ model_estimates.q w₀ ∧ model_estimates.q w₀ < 15 / 4
  · obtain ⟨I, h1, h2⟩ := ratio_ge_thirty_seven_tenths alg (fun I => hsol I trivial) _ h.1
    have e : lanesBound (model_estimates.q w₀) = 199 / 100 := ite_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact (sub_le_self _ hε.le).trans h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := EstimatesMiddle.needsAt_bound alg hsol w₀ hw₀ hw ε hε
    have e : lanesBound (model_estimates.q w₀) = EstimatesMiddle.bound (model_estimates.q w₀) := ite_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end game

end MobilityMatters.Survey.OnlineExploration.EstimatesLanes
