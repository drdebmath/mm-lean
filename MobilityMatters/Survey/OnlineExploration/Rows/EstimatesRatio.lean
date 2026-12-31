module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesRule

@[expose] public section

/-!
# Online exploration, variant `estimates`: the least-worst-ratio rule has no ratio below `min(ϑ, 2)`

Hub task #7424, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4` (`EstimatesMiddle.lean`).  This file
proves its bound, for every `ϑ > 1`, for the rules whose plan minimises the worst ratio.  `EstimatesRule.lean` (#7402) and
`EstimatesPaid.lean` (#7416) covered only rules whose plans are cheapest completions.

## The class

`LeastWorst A`: as long as the exploration is not over, the robot takes the first step of a plan `F` (a walk from its node
through all unvisited nodes to `t`) with the least worst ratio

  (cost already paid + cost of `F`) / offline optimum,

the worst case being over all weights in the announced intervals that agree with the revealed weights (`Admits`,
`Within`, `IsLeastWorst`).  Ties are broken in any way.  The plan is evaluated as a fixed walk; that the robot may change
it later does not count in the evaluation.  `leastWorst` is such a rule (`exists_leastWorst`: a best plan exists).

## What such a rule achieves

The worst ratio of the best plan never increases (`follow`).  So the rule explores every instance, and its ratio is at
most that of every plan fixed at the start (`explores`), in particular at most `ϑ` (`ratio_le_vartheta`).  Together with
the lower bound, for `1 < ϑ ≤ 2` its worst ratio is exactly `ϑ` (`leastWorst_exact`).

## The instance of the lower bound

On the graph of `EstimatesRule` (a line `0, …, 2M+1` with edges of length one and two, `t = 2M+2` joined to `1` and to
`2M+1`) a plan can spoil the few cheap edges that the offline walk needs.  So the graph is taken `J` times: a node is a
pair (cluster, lane), nodes of the same lane are joined as in that graph, and nodes of the same cluster are joined by
edges of a tiny known weight `η`.  With `q` slightly below `min(ϑ, 2)` and `κ = 1/q`:

| edge between clusters | interval | weight |
|---|---|---|
| distance `2` | `[2κ, 2]` | `2` |
| distance `1`, except the next one | `[1 + 2ε, ϑ (1 + 2ε)]` | `1 + 2ε` |
| `2M, 2M+1` | `1 + ε` | `1 + ε` |
| `1, t` | `[κ (2M + b), 2M + b]` | `2M + b` |
| `2M+1, t` | `[b + 4, ϑ (b + 4)]` | `b + 4` |

The robot goes out over the even clusters, back over the odd ones, and over the edge `1, t`; it pays at least
`6M + b + 1 + ε`.  The offline walk goes once along the line and pays about `2M + b`.  The length `b` is chosen so that
the quotient is about `q`.

*Why the plan is forced* (`plan_forced`).  The robot's own walk has worst ratio at most a number `ρ ≈ q` at the start, so
every later plan has worst ratio at most `ρ`.  Let `T` be the walk so far followed by such a plan.

* `T` does not use the edge `2M+1, t`: at the true weights `T` is as cheap as the robot's own walk only if it is that walk,
  cluster by cluster (`path_of_cheap`).
* `T` uses it after a visit to `2M+1`: it is too dear at the true weights (`back_dear`).
* `T` uses it and the robot is still on its way out: `T` changes clusters fewer than `J` times, so it leaves some lane `j`
  unused.  The adversary (`adv`) makes the unrevealed edges cheap in lane `j` and dear in all other lanes.  `T` must go
  back to `1`, forward again, and pay `q` for each cluster ahead and `ϑ (b + 4)` for the last edge (`out_dear`); the
  offline walk goes out and back in lane `j` (`adv_opt`).  The ratio is above `ρ` (`slack`).

## Numerical test (not used in the proofs)

Worst ratio found for `leastWorst` on complete graphs with `n` nodes, by a local search over intervals and weights.  Plans
and offline walks are all walks, with revisits, that are not dominated edge by edge; ties are not resolved against the
robot.  These are values found, not upper limits.

| `ϑ` | `n = 4` | `n = 5` |
|---|---|---|
| `8/5` | 1.474 | 1.496 |
| `2` | 1.708 | 1.748 |

On the instance of `EstimatesRule` (with `ε = 1/100`, `M = 1` and `M = 2` only) the rule takes the same walk as the
replanning rules: out over the even nodes, back over the odd ones.

## Status

| source | Lean | status |
|---|---|---|
| (none) one instance against the whole class, ratio at least `min(θ, 2) - δ` | `exists_instance` | PROVED (hypotheses: `1 < θ`, `0 < δ`; for the rule: `LeastWorst A`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9, for the class only | `leastWorst_bound` | PROVED (hypotheses: `LeastWorst A`, `1 < θ`) |
| (none) for `1 < θ ≤ 2` the worst ratio of the class is exactly `θ` | `leastWorst_exact` | PROVED (hypotheses: `LeastWorst A`, `1 < θ`, `θ ≤ 2`) |
| (none) every instance is explored, with ratio at most `ϑ` | `ratio_le_vartheta` | PROVED (hypothesis: `LeastWorst A`) |
| (none) the rule is as good as every plan fixed at the start | `explores` | PROVED (hypotheses: `LeastWorst A`; a plan with worst ratio at most `ρ` at the start) |
| (none) the class is not empty | `leastWorst_leastWorst`, `exists_leastWorst` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all algorithms and all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm with ratio below `min(ϑ, 2)` for some `ϑ` | none | NOT STATED: neither found nor excluded |

## What is not covered

* Rules that evaluate a plan together with its later changes (the full minimax value of the game), and randomised rules.
* Rules that go back to the cheapest tour from `s`, unless they are least-worst-ratio rules.
* Complete graphs: the graph of the instance is not complete.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesRatio

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesRule

/-! ## Walks on the line graph of `EstimatesRule` -/

section line
variable {M b : ℕ} {κ ε θ : ℝ}

/-- The sum over a walk that is cut at one of its nodes. -/
theorem stepSum_split {α N : Type} [AddCommMonoid N] (f : α → α → N) (x : α) (B : List α) :
    ∀ A : List α, stepSum f (A ++ x :: B) = stepSum f (A ++ [x]) + stepSum f (x :: B)
  | [] => by simp [stepSum]
  | [a] => by simp [stepSum]
  | a :: a' :: A => by
    have := stepSum_split f x B (a' :: A)
    simp only [List.cons_append, stepSum] at this ⊢
    rw [this, add_assoc]

/-- The last node of a walk that is cut at one of its nodes. -/
theorem getLast?_split {α : Type} (x : α) (B : List α) :
    ∀ A : List α, (A ++ x :: B).getLast? = (x :: B).getLast?
  | [] => rfl
  | [a] => List.getLast?_cons_cons
  | a :: a' :: A => by
    have := getLast?_split x B (a' :: A)
    simp only [List.cons_append, List.getLast?_cons_cons] at this ⊢
    exact this

/-- **Counting** (`EstimatesRule.count` for a walk with any last node `z`): if every edge pays `c` for a target in `U` and
the drop of the potential `π`, the walk pays `c` for every node of `U` that it reaches, and the drop. -/
theorem countTo (U : Finset ℕ) (π : ℕ → ℝ) (d : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x y, Edge M x y → (if y ∈ U then c else 0) + π x - π y ≤ d x y) {z : ℕ} :
    ∀ (F : List ℕ) (v : ℕ), (v :: F).IsChain (Edge M) → (v :: F).getLast? = some z →
      c * (((F.toFinset ∩ U).erase v).card : ℝ) + π v ≤ stepSum d (v :: F) + π z
  | [], v, _, h => by
    have : v = z := by simpa using h
    subst this
    simp [stepSum]
  | u :: F, v, h, h' => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast?_cons_cons] at h'
    have ih := countTo U π d hc h1 F u h.2 h'
    have e1 := h1 v u h.1
    simp only [stepSum]
    have key : (((u :: F).toFinset ∩ U).erase v).card ≤
        ((F.toFinset ∩ U).erase u).card + (if u ∈ U then 1 else 0) := by
      by_cases hu : u ∈ U
      · rw [ite_eq_left hu]
        refine (Finset.card_le_card (t := insert u ((F.toFinset ∩ U).erase u)) ?_).trans
          (Finset.card_insert_le _ _)
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_cons,
          Finset.mem_insert] at hx ⊢
        tauto
      · rw [ite_eq_right hu, add_zero]
        refine Finset.card_le_card ?_
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with ⟨-, h3 | h3, h4⟩
        · exact absurd (h3 ▸ h4) hu
        · exact ⟨fun h5 => hu (h5 ▸ h4), h3, h4⟩
    have key2 := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 key) hc
    by_cases hu : u ∈ U
    · rw [ite_eq_left hu] at key2 e1
      push_cast at key2
      linarith
    · rw [ite_eq_right hu] at key2 e1
      push_cast at key2
      linarith

/-- The lower ends: the edges of length two and the edge `1, t` may cost only `κ` times their weight. -/
noncomputable def low (M b : ℕ) (κ ε : ℝ) (x y : ℕ) : ℝ :=
  if one M x y = 1 ∨ isB M x y = 1 then wt M b ε x y else κ * wt M b ε x y

/-- The upper ends: the edges of length one and the edge `2M+1, t` may cost `θ` times their weight. -/
noncomputable def high (M b : ℕ) (ε θ : ℝ) (x y : ℕ) : ℝ :=
  if nf M x y = 1 ∨ isB M x y = 1 then θ * wt M b ε x y else wt M b ε x y

/-- The five kinds of edges with everything that is needed about them. -/
theorem kinds {x y : ℕ} (hM : 1 ≤ M) (h : Edge M x y) :
    ((x + y < 4 * M + 1 ∧ (y = x + 1 ∨ x = y + 1)) ∧ len M b x y = 1 ∧ isB M x y = 0 ∧ one M x y = 1 ∧ nf M x y = 1 ∧
      wt M b ε x y = 1 + 2 * ε ∧ low M b κ ε x y = 1 + 2 * ε ∧ high M b ε θ x y = θ * (1 + 2 * ε)) ∨
    ((x + y = 4 * M + 1 ∧ (y = x + 1 ∨ x = y + 1)) ∧ len M b x y = 1 ∧ isB M x y = 0 ∧ one M x y = 1 ∧ nf M x y = 0 ∧
      wt M b ε x y = 1 + ε ∧ low M b κ ε x y = 1 + ε ∧ high M b ε θ x y = 1 + ε) ∨
    ((x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1 ∧ (y = x + 2 ∨ x = y + 2)) ∧ len M b x y = 2 ∧ isB M x y = 0 ∧ one M x y = 0 ∧
      nf M x y = 0 ∧ wt M b ε x y = 2 ∧ low M b κ ε x y = κ * 2 ∧ high M b ε θ x y = 2) ∨
    (((x = 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 1)) ∧ len M b x y = 2 * M + b ∧ isB M x y = 0 ∧ one M x y = 0 ∧
      nf M x y = 0 ∧ wt M b ε x y = 2 * M + b ∧ low M b κ ε x y = κ * (2 * M + b) ∧ high M b ε θ x y = 2 * M + b) ∨
    (((x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1)) ∧ len M b x y = b + 4 ∧ isB M x y = 1 ∧
      one M x y = 0 ∧ nf M x y = 0 ∧ wt M b ε x y = b + 4 ∧ low M b κ ε x y = b + 4 ∧
      high M b ε θ x y = θ * (b + 4)) := by
  rcases weight_cases (b := b) (κ := 1) (ε := ε) hM h with h | h | h | h | h
  · obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h
    exact Or.inl ⟨h1, h2, h3, h4, h5, h7, by simp [low, h4, h7], by simp [high, h5, h7]⟩
  · obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h
    exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5, h7, by simp [low, h4, h7], by simp [high, h3, h5, h7]⟩)
  · obtain ⟨h2, ⟨h3, h1⟩, h4, h5, -, h7⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5, h7, by simp [low, h3, h4, h7], by simp [high, h3, h5, h7]⟩))
  · obtain ⟨h2, ⟨h3, h1⟩, h4, h5, -, h7⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, h2, h3, h4, h5, h7, by simp [low, h3, h4, h7], by simp [high, h3, h5, h7]⟩)))
  · obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h7, by simp [low, h3, h7], by simp [high, h3, h7]⟩)))

theorem edge_symm {x y : ℕ} (h : Edge M x y) : Edge M y x := by unfold Edge at h ⊢; omega

theorem edge_ne {x y : ℕ} (h : Edge M x y) : x ≠ y := by unfold Edge at h; omega

theorem one_symm (x y : ℕ) : one M x y = one M y x := by
  unfold one; exact if_congr (by omega) rfl rfl

theorem nf_symm (x y : ℕ) : nf M x y = nf M y x := by
  unfold nf; exact if_congr (by omega) rfl rfl

theorem isB_symm (x y : ℕ) : isB M x y = isB M y x := by
  unfold isB; exact if_congr (by omega) rfl rfl

theorem low_symm (x y : ℕ) : low M b κ ε x y = low M b κ ε y x := by
  unfold low; rw [one_symm, isB_symm, wt_symm]

theorem high_symm (x y : ℕ) : high M b ε θ x y = high M b ε θ y x := by
  unfold high; rw [nf_symm, isB_symm, wt_symm]

/-- The length of the rest of the walk over the even nodes and back over the odd ones. -/
def restLen (M b k : ℕ) : ℕ :=
  if k ≤ M then 6 * M + b + 1 - 2 * k else if k ≤ 2 * M + 1 then 6 * M + b + 2 - 2 * k else 0

theorem step_len {k : ℕ} (hk : k ≤ 2 * M + 1) :
    len M b (p M k) (p M (k + 1)) + restLen M b (k + 1) = restLen M b k := by
  unfold len p restLen
  split_ifs <;> omega

/-- **The walk is determined by its length**: from its node after `k` steps, a completion with no more length than the
rest of the walk, without edges that change sides except the turning edge, is the rest of the walk. -/
theorem path_forced (hM : 1 ≤ M) : ∀ n k, k + n = 2 * M + 2 → ∀ F : List ℕ, Walk M (p M k) F →
    (∀ i, k < i → i ≤ 2 * M + 2 → p M i ∈ F) → (stepSum (isB M) (p M k :: F) = 0 ∨ M < k) →
    stepSum (nf M) (p M k :: F) = 0 → stepSum (len M b) (p M k :: F) ≤ restLen M b k →
    p M k :: F = rest M k
  | 0, k, hk, F, hF, _, _, _, hl => by
    obtain rfl : k = 2 * M + 2 := by omega
    match F, hF, hl with
    | [], _, _ => rw [rest_succ le_rfl, rest_end]
    | u :: F, hF, hl =>
      have he := edge_cases (b := b) hM (walk_cons hF).1
      have h0 : restLen M b (2 * M + 2) = 0 := by unfold restLen; split_ifs <;> omega
      simp only [stepSum] at hl
      omega
  | n + 1, k, hk, F, hF, hcov, hB', hN, hl => by
    match F, hF, hcov, hB', hN, hl with
    | [], hF, _, _, _, _ =>
      exfalso
      have := walk_nil hF
      unfold p at this
      split_ifs at this <;> omega
    | u :: F, hF, hcov, hB', hN, hl =>
      obtain ⟨e, hF'⟩ := walk_cons hF
      by_cases hu : u = p M (k + 1)
      · subst hu
        have hs := step_len (M := M) (b := b) (k := k) (by omega)
        simp only [stepSum] at hB' hN hl
        have ih := path_forced hM n (k + 1) (by omega) F hF' (fun i hi hi2 => by
          rcases List.mem_cons.1 (hcov i (by omega) hi2) with h | h
          · have := p_inj hi2 (by omega) h
            omega
          · exact h) (by omega) (by omega) (by omega)
        rw [rest_succ (by omega : k ≤ 2 * M + 2), ih]
      · exfalso
        have he := edge_cases (b := b) hM e
        rcases Nat.lt_or_ge M k with hkM | hkM
        · have pk : p M k + 2 * k = 4 * M + 3 := by unfold p; split_ifs <;> omega
          have pk1 : k ≤ 2 * M → p M (k + 1) + 2 = p M k := by intro h; unfold p; split_ifs <;> omega
          have pk2 : k = 2 * M + 1 → p M (k + 1) = 2 * M + 2 := by intro h; unfold p; split_ifs <;> omega
          have p1 : p M (2 * M + 1) = 1 := by unfold p; split_ifs <;> omega
          have hr : restLen M b k = 6 * M + b + 2 - 2 * k := by unfold restLen; split_ifs <;> omega
          by_cases hB : stepSum (isB M) (p M k :: u :: F) = 0
          · simp only [stepSum] at hB hN hl
            have h2 := len_home (b := b) hM F u hF' (by omega)
            have h3 := len_even (b := b) hM F u hF' (by omega) (by omega)
            omega
          · rcases Nat.lt_or_ge k (2 * M + 1) with h | h
            · have := len_round (b := b) hM (u :: F) (p M k) hF
                (List.mem_cons_of_mem _ (p1 ▸ hcov (2 * M + 1) (by omega) (by omega))) (by omega) (by omega)
              omega
            · have := (len_exit (b := b) hM (u :: F) _ hF (by omega)).1 (by omega)
              omega
        · have hB : stepSum (isB M) (p M k :: u :: F) = 0 := by omega
          have pk : p M k = 2 * k := by simp [p, hkM]
          have pk1 : k < M → p M (k + 1) = 2 * k + 2 := by
            intro h; unfold p; rw [ite_eq_left (by omega)]; ring
          have pN : p M (M + 1) = 2 * M + 1 := by unfold p; split_ifs <;> omega
          have pk2 : k = M → p M (k + 1) = 2 * M + 1 := by rintro rfl; exact pN
          have hr : restLen M b k = 6 * M + b + 1 - 2 * k := by unfold restLen; rw [ite_eq_left hkM]
          have h1 := (len_far (b := b) hM (u :: F) _ hF hB
            (List.mem_cons_of_mem _ (pN ▸ hcov (M + 1) (by omega) (by omega)))).1 (by omega)
          simp only [stepSum] at hB hN hl h1
          have h3 := len_even (b := b) hM F u hF' (by omega) (by omega)
          omega

theorem p_zero : p M 0 = 0 := by simp [p]

/-- The true weights against the lengths. -/
theorem wt_ge_len (hM : 1 ≤ M) (hε : 0 < ε) (x y : ℕ) (h : Edge M x y) :
    1 * (len M b x y : ℝ) + 2 * ε * (nf M x y : ℝ) ≤ wt M b ε x y := by
  rcases kinds (b := b) (κ := 1) (ε := ε) (θ := 1) hM h with h | h | h | h | h <;>
    obtain ⟨-, h2, -, -, h5, h6, -⟩ := h <;> rw [h2, h5, h6] <;> push_cast <;> linarith

/-- **A cheap covering walk without the edge `2M+1, t` is the walk over the even nodes and back over the odd ones.** -/
theorem path_of_cheap (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {F : List ℕ} (hF : Walk M 0 F)
    (hcov : ∀ x ≤ 2 * M + 2, x ∈ 0 :: F) (hw : stepSum (wt M b ε) (0 :: F) < 6 * M + b + 1 + 2 * ε)
    (hB : stepSum (isB M) (0 :: F) = 0) : 0 :: F = rest M 0 := by
  have h1 := sum_ge (wt_ge_len (b := b) hM hε) _ hF.1
  have h2 := (len_far (b := b) hM F 0 hF hB (hcov _ (by omega))).1 (by omega)
  have h2' : (6 * M + 1 + b : ℝ) ≤ (stepSum (len M b) (0 :: F) : ℕ) := by exact_mod_cast h2
  have hN : stepSum (nf M) (0 :: F) = 0 := by
    by_contra h
    have h3 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h :
      (1 : ℝ) ≤ (stepSum (nf M) (0 :: F) : ℕ)) (by linarith : 0 ≤ 2 * ε)
    linarith
  rw [hN] at h1
  have h4 : (stepSum (len M b) (0 :: F) : ℕ) < 6 * M + b + 2 := by
    have : ((stepSum (len M b) (0 :: F) : ℕ) : ℝ) < 6 * M + b + 2 := by push_cast at h1 ⊢; linarith
    exact_mod_cast this
  have h := path_forced (b := b) hM (2 * M + 2) 0 (by omega) F (by rw [p_zero]; exact hF) (fun i hi hi2 => by
    have h5 : p M i ≤ 2 * M + 2 := by unfold p; split_ifs <;> omega
    rcases List.mem_cons.1 (hcov _ h5) with h | h
    · have := p_inj hi2 (by omega : 0 ≤ 2 * M + 2) (h.trans p_zero.symm)
      omega
    · exact h) (by rw [p_zero]; exact Or.inl hB) (by rw [p_zero]; exact hN)
    (by rw [p_zero]; unfold restLen; rw [ite_eq_left (Nat.zero_le _)]; omega)
  rwa [p_zero] at h

/-- A walk that does not visit `t` does not use the edge `2M+1, t`. -/
theorem isB_zero : ∀ l : List ℕ, 2 * M + 2 ∉ l → stepSum (isB M) l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, h => by
    have h1 := isB_zero (y :: l) (fun h' => h (List.mem_cons_of_mem _ h'))
    simp only [List.mem_cons, not_or] at h
    simp only [stepSum, h1]
    unfold isB
    rw [ite_eq_right (by omega)]

/-- **After the turn the edge `2M+1, t` is too dear**: a walk over even nodes to `2M+1`, then to `1` and to `t` over that
edge, is longer than the walk over the odd nodes. -/
theorem back_dear (hM : 1 ≤ M) (hε : 0 < ε) {F A R : List ℕ} (hF : Walk M 0 F)
    (hW : 0 :: F = A ++ (2 * M + 1) :: R) (hA : ∀ x ∈ A, x % 2 = 0 ∧ x ≤ 2 * M)
    (hcov : 1 ∈ 0 :: F) (hB : stepSum (isB M) (0 :: F) ≠ 0) :
    (6 * M + b + 5 : ℝ) ≤ stepSum (wt M b ε) (0 :: F) := by
  obtain ⟨hc, hl⟩ := hF
  rw [hW] at hc hl hcov hB ⊢
  rw [getLast?_split] at hl
  have hc2 : ((2 * M + 1) :: R).IsChain (Edge M) := hc.infix (List.suffix_append _ _).isInfix
  have hc1 : (A ++ [2 * M + 1]).IsChain (Edge M) := hc.infix ⟨[], R, by simp⟩
  rw [stepSum_split] at hB ⊢
  have h0 : stepSum (isB M) (A ++ [2 * M + 1]) = 0 := isB_zero _ fun h => by
    rcases List.mem_append.1 h with h | h
    · have := hA _ h; omega
    · rw [List.mem_singleton] at h; omega
  have h1 : 1 ∈ (2 * M + 1) :: R := by
    rcases List.mem_append.1 hcov with h | h
    · have := hA _ h; omega
    · exact h
  have h2 := len_round (b := b) hM R _ ⟨hc2, hl⟩ h1 (by omega) le_rfl
  have h3 := sum_ge (wt_ge_len (b := b) hM hε) _ hc2
  have h4 : (4 * M + b + 4 : ℝ) ≤ (stepSum (len M b) ((2 * M + 1) :: R) : ℕ) := by
    exact_mod_cast (by omega : 4 * M + b + 4 ≤ stepSum (len M b) ((2 * M + 1) :: R))
  have h5 := mul_nonneg (by linarith : 0 ≤ 2 * ε) (Nat.cast_nonneg (α := ℝ) (stepSum (nf M) ((2 * M + 1) :: R)))
  -- the way to `2M+1`
  have h6 : (2 * M + 1 : ℝ) ≤ stepSum (wt M b ε) (A ++ [2 * M + 1]) := by
    have hh : ∃ F', A ++ [2 * M + 1] = 0 :: F' := by
      cases A with
      | nil => simp only [List.nil_append, List.cons.injEq] at hW; omega
      | cons a A => simp only [List.cons_append, List.cons.injEq] at hW; exact ⟨_, by rw [List.cons_append, ← hW.1]⟩
    obtain ⟨F', hF'⟩ := hh
    have hl' : (0 :: F').getLast? = some (2 * M + 1) := by rw [← hF', List.getLast?_concat]
    rw [hF'] at hc1 ⊢
    have := countTo (M := M) ∅ (fun x => -(min (x : ℝ) (2 * M + 1))) (wt M b ε) le_rfl (fun x y e => by
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hmx := min_le_left (y : ℝ) (2 * M + 1)
      have hmy := min_le_right (y : ℝ) (2 * M + 1)
      simp only [Finset.notMem_empty, ite_false]
      rcases kinds (b := b) (κ := 1) (ε := ε) (θ := 1) hM e with h | h | h | h | h
      · obtain ⟨⟨h0, h1⟩, -, -, -, -, h6, -⟩ := h
        rw [h6]
        rcases h1 with rfl | rfl <;> push_cast at * <;>
          simp only [min_def] at * <;> split_ifs at * <;> linarith
      · obtain ⟨⟨h0, h1⟩, -, -, -, -, h6, -⟩ := h
        rw [h6]
        rcases h1 with rfl | rfl <;> push_cast at * <;>
          simp only [min_def] at * <;> split_ifs at * <;> linarith
      · obtain ⟨⟨h0, h0', h1⟩, -, -, -, -, h6, -⟩ := h
        rw [h6]
        rcases h1 with rfl | rfl <;> push_cast at * <;>
          simp only [min_def] at * <;> split_ifs at * <;> linarith
      · obtain ⟨h1, -, -, -, -, h6, -⟩ := h
        rw [h6]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at * <;>
          simp only [min_def] at * <;> split_ifs at * <;> linarith
      · obtain ⟨h1, -, -, -, -, h6, -⟩ := h
        rw [h6]
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at * <;>
          simp only [min_def] at * <;> split_ifs at * <;> linarith) F' 0 hc1 hl'
    push_cast at this
    rw [min_self, min_eq_left (by positivity)] at this
    linarith
  linarith

/-- The weight of the offline walk along the line. -/
noncomputable def base (M b : ℕ) (ε : ℝ) : ℝ := 2 * M * (1 + 2 * ε) + (1 + ε) + (b + 4)

/-- **Even at the lower ends no covering walk is cheaper than the walk along the line.** -/
theorem base_le (hM : 1 ≤ M) (hε : 0 < ε) (hκ : 1 + 2 * ε ≤ 2 * κ)
    (hb : base M b ε ≤ κ * (6 * M + 1 + b)) {F : List ℕ} (hF : Walk M 0 F)
    (hcov : ∀ x ≤ 2 * M + 2, x ∈ 0 :: F) (hκ1 : κ ≤ 1) : base M b ε ≤ stepSum (low M b κ ε) (0 :: F) := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases hB : stepSum (isB M) (0 :: F) = 0
  · have h1 := sum_ge (R := Edge M) (f := low M b κ ε) (g := len M b) (h := fun _ _ => 0) (r := κ) (s := 0)
      (fun x y h => by
        rcases kinds (b := b) (κ := κ) (ε := ε) (θ := 1) hM h with h | h | h | h | h <;>
          obtain ⟨-, h2, -, -, -, -, h7, -⟩ := h <;> rw [h2, h7] <;> push_cast <;> nlinarith) _ hF.1
    have h2 := (len_far (b := b) hM F 0 hF hB (hcov _ (by omega))).1 (by omega)
    have h2' : (6 * M + 1 + b : ℝ) ≤ (stepSum (len M b) (0 :: F) : ℕ) := by exact_mod_cast h2
    have h3 := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ κ)
    linarith
  · set d : ℕ → ℕ → ℝ := fun x y => low M b κ ε x y - (b + 4) * isB M x y with hd
    have hA : 1 + ε ≤ κ * (2 * M + b) := by nlinarith
    have h1 := countTo (M := M) (Finset.Icc 1 (2 * M)) (fun x => if x ≤ 2 * M then 0 else -(1 + ε)) d
      (c := 1 + 2 * ε) (by linarith) (fun x y e => by
        simp only [hd, Finset.mem_Icc]
        rcases kinds (b := b) (κ := κ) (ε := ε) (θ := 1) hM e with h | h | h | h | h <;>
          obtain ⟨h1, -, h3, -, -, -, h7, -⟩ := h <;> rw [h3, h7] <;> push_cast <;> split_ifs <;>
          first | (exfalso; omega) | linarith) F 0 hF.1 hF.2
    have hset : (F.toFinset ∩ Finset.Icc 1 (2 * M)).erase 0 = Finset.Icc 1 (2 * M) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, Finset.mem_Icc]
      constructor
      · exact fun h => h.2.2
      · intro h
        refine ⟨by omega, ?_, h⟩
        rcases List.mem_cons.1 (hcov x (by omega)) with h' | h'
        · omega
        · exact h'
    rw [hset, Nat.card_Icc, ite_eq_left (Nat.zero_le _), ite_eq_right (by omega)] at h1
    have h3 := sum_ge (R := Edge M) (f := fun x y => low M b κ ε x y - d x y) (g := isB M)
      (h := fun _ _ => 0) (r := (b : ℝ) + 4) (s := 0) (fun x y _ => by simp only [hd]; linarith) _ hF.1
    have h4 : stepSum (low M b κ ε) (0 :: F) =
        stepSum (fun x y => low M b κ ε x y - d x y) (0 :: F) + stepSum d (0 :: F) := by
      rw [← stepSum_add]; congr 1; funext x y; ring
    have h5 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hB :
      (1 : ℝ) ≤ (stepSum (isB M) (0 :: F) : ℕ)) (by linarith : (0 : ℝ) ≤ b + 4)
    rw [h4]
    unfold base
    push_cast at h1
    linarith

/-- What a plan pays at least for an edge when the adversary makes all its unrevealed edges dear, after the robot has
visited the even nodes up to `2k`: `q` for an edge of length one beyond `2k`, and `B` for the edge `2M+1, t`. -/
noncomputable def dear (M b k : ℕ) (q B : ℝ) (x y : ℕ) : ℝ :=
  if isB M x y = 1 then B else if one M x y = 1 then (if nf M x y = 1 ∧ 2 * k < x ∧ 2 * k < y then q else 1)
  else len M b x y

/-- **On the way out a plan over the edge `2M+1, t` is dear**: it goes back to `1`, forward to `2k`, and pays `q` for each
node beyond, and `B`. -/
theorem out_dear (hM : 1 ≤ M) {k : ℕ} (hk : k ≤ M) {q B : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) (hB0 : 0 ≤ B)
    {F A R : List ℕ} (hF : Walk M 0 F) (hW : 0 :: F = A ++ 2 * k :: R) (h1R : 1 ∈ R)
    (hcov : ∀ x, 2 * k < x → x ≤ 2 * M - 1 → x ∈ R) (hB : stepSum (isB M) (0 :: F) ≠ 0) :
    6 * k - 3 + q * (2 * M - 1 - 2 * k) + B ≤ stepSum (dear M b k q B) (0 :: F) := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkM : (k : ℝ) ≤ M := by exact_mod_cast hk
  set d : ℕ → ℕ → ℝ := fun x y => dear M b k q B x y - B * isB M x y with hd
  have h3 := sum_ge (R := Edge M) (f := fun x y => dear M b k q B x y - d x y) (g := isB M)
    (h := fun _ _ => 0) (r := B) (s := 0) (fun x y _ => by simp only [hd]; linarith) _ hF.1
  have h4 : stepSum (dear M b k q B) (0 :: F) =
      stepSum (fun x y => dear M b k q B x y - d x y) (0 :: F) + stepSum d (0 :: F) := by
    rw [← stepSum_add]; congr 1; funext x y; ring
  have h5 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hB :
    (1 : ℝ) ≤ (stepSum (isB M) (0 :: F) : ℕ)) hB0
  -- the kinds of edges, with real coordinates
  have hdc : ∀ x y, Edge M x y →
      (((x + y < 4 * M + 1 ∧ x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1) ∧ ((y : ℝ) = x + 1 ∨ (x : ℝ) = y + 1) ∧
          (y = x + 1 ∨ x = y + 1)) ∧
        d x y = if 2 * k < x ∧ 2 * k < y then q else 1) ∨
      ((x + y = 4 * M + 1 ∧ ((y : ℝ) = x + 1 ∨ (x : ℝ) = y + 1) ∧ (y = x + 1 ∨ x = y + 1)) ∧ d x y = 1) ∨
      (((x ≤ 2 * M + 1 ∧ y ≤ 2 * M + 1) ∧ ((y : ℝ) = x + 2 ∨ (x : ℝ) = y + 2) ∧ (y = x + 2 ∨ x = y + 2)) ∧
        d x y = 2) ∨
      ((((x : ℝ) = 1 ∧ x = 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ (y : ℝ) = 1 ∧ y = 1)) ∧ d x y = 2 * M + b) ∨
      (((x = 2 * M + 1 ∧ y = 2 * M + 2) ∨ (x = 2 * M + 2 ∧ y = 2 * M + 1)) ∧ d x y = 0) := by
    intro x y e
    have cast1 : (y = x + 1 ∨ x = y + 1) → ((y : ℝ) = x + 1 ∨ (x : ℝ) = y + 1) := by
      rintro (rfl | rfl) <;> push_cast <;> simp
    have cast2 : (y = x + 2 ∨ x = y + 2) → ((y : ℝ) = x + 2 ∨ (x : ℝ) = y + 2) := by
      rintro (rfl | rfl) <;> push_cast <;> simp
    rcases kinds (b := b) (κ := 1) (ε := 1) (θ := 1) hM e with h | h | h | h | h
    · obtain ⟨h1, -, h3, h4, h5, -⟩ := h
      exact Or.inl ⟨⟨by omega, cast1 h1.2, h1.2⟩, by simp [hd, dear, h3, h4, h5]⟩
    · obtain ⟨h1, -, h3, h4, h5, -⟩ := h
      exact Or.inr (Or.inl ⟨⟨h1.1, cast1 h1.2, h1.2⟩, by simp [hd, dear, h3, h4, h5]⟩)
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, cast2 h1.2.2, h1.2.2⟩, by simp [hd, dear, h2, h3, h4]⟩))
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, by simp [hd, dear, h2, h3, h4]⟩)))
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by norm_num, rfl, rfl⟩
      · exact Or.inr ⟨rfl, by norm_num, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by simp [hd, dear, h3]⟩)))
  have side : ∀ x : ℕ, (x ≤ 2 * k ∧ (x : ℝ) ≤ 2 * k) ∨ (¬ x ≤ 2 * k ∧ (2 * k + 1 : ℝ) ≤ x) := by
    intro x
    rcases Nat.lt_or_ge (2 * k) x with h | h
    · exact Or.inr ⟨by omega, by exact_mod_cast h⟩
    · exact Or.inl ⟨h, by exact_mod_cast h⟩
  set U : Finset ℕ := Finset.Ioc (2 * k) (2 * M - 1) with hU
  -- three phases: to `2k`, to `1`, to `t`
  have ph0 : ∀ x y, Edge M x y → (if y ∈ U then (0 : ℝ) else 0) + (if x ≤ 2 * k then 2 * k - (x : ℝ) else 0) -
      (if y ≤ 2 * k then 2 * k - (y : ℝ) else 0) ≤ d x y := by
    intro x y e
    rw [ite_self]
    rcases hdc x y e with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;>
      rcases side x with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases side y with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp only [a1, b1, ite_true, ite_false] <;>
      first
        | (exfalso; omega)
        | (rcases h with ⟨-, h | h, -⟩ <;> (try split_ifs) <;> linarith)
  have ph1 : ∀ x y, Edge M x y → (if y ∈ U then q else 0) + (if x ≤ 2 * k then (x : ℝ) else 2 * k + 1) -
      (if y ≤ 2 * k then (y : ℝ) else 2 * k + 1) ≤ d x y := by
    intro x y e
    simp only [hU, Finset.mem_Ioc]
    rcases hdc x y e with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;>
      rcases side x with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases side y with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp only [a1, b1, ite_true, ite_false] <;>
      first
        | (exfalso; omega)
        | (rcases h with ⟨-, h | h, -⟩ <;> split_ifs <;> first | (exfalso; omega) | linarith)
        | (rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ <;> split_ifs <;> first | (exfalso; omega) | linarith)
        | (split_ifs <;> first | (exfalso; omega) | linarith)
  have ph2 : ∀ x y, Edge M x y → (if y ∈ U then q else 0) + (if x ≤ 2 * k then -(x : ℝ) else 1 - 2 * k) -
      (if y ≤ 2 * k then -(y : ℝ) else 1 - 2 * k) ≤ d x y := by
    intro x y e
    simp only [hU, Finset.mem_Ioc]
    rcases hdc x y e with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;>
      rcases side x with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases side y with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp only [a1, b1, ite_true, ite_false] <;>
      first
        | (exfalso; omega)
        | (rcases h with ⟨-, h | h, -⟩ <;> split_ifs <;> first | (exfalso; omega) | linarith)
        | (rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ <;> split_ifs <;> linarith)
        | (split_ifs <;> first | (exfalso; omega) | linarith)
  obtain ⟨R1, R2, rfl⟩ := List.append_of_mem h1R
  obtain ⟨hc, hl⟩ := hF
  have hW2 : 0 :: F = (A ++ 2 * k :: R1) ++ 1 :: R2 := by rw [hW]; simp
  have hl2 : (1 :: R2).getLast? = some (2 * M + 2) := by rw [← hl, hW2, getLast?_split]
  have hc0 : (A ++ [2 * k]).IsChain (Edge M) := by
    rw [hW] at hc; exact hc.infix ⟨[], R1 ++ 1 :: R2, by simp⟩
  have hc1 : (2 * k :: (R1 ++ [1])).IsChain (Edge M) := by
    rw [hW] at hc; exact hc.infix ⟨A, R2, by simp⟩
  have hc2 : (1 :: R2).IsChain (Edge M) := by
    rw [hW2] at hc; exact hc.infix (List.suffix_append _ _).isInfix
  have s1 : stepSum d (0 :: F) =
      stepSum d (A ++ [2 * k]) + (stepSum d (2 * k :: (R1 ++ [1])) + stepSum d (1 :: R2)) := by
    rw [hW, stepSum_split d (2 * k) _ A, ← List.cons_append, stepSum_split d 1 R2 (2 * k :: R1), List.cons_append]
  have p0 : (2 * k : ℝ) ≤ stepSum d (A ++ [2 * k]) := by
    have hh : ∃ F', A ++ [2 * k] = 0 :: F' := by
      cases A with
      | nil => simp only [List.nil_append, List.cons.injEq] at hW; exact ⟨[], by rw [← hW.1]; rfl⟩
      | cons a A => simp only [List.cons_append, List.cons.injEq] at hW; exact ⟨_, by rw [List.cons_append, ← hW.1]⟩
    obtain ⟨F', hF'⟩ := hh
    have hl' : (0 :: F').getLast? = some (2 * k) := by rw [← hF', List.getLast?_concat]
    rw [hF'] at hc0 ⊢
    have := countTo (M := M) U _ d le_rfl ph0 F' 0 hc0 hl'
    simp only [Nat.zero_le, le_refl, ite_true] at this
    push_cast at this
    linarith
  have p1 := countTo (M := M) U _ d (by linarith : 0 ≤ q) ph1 (R1 ++ [1]) (2 * k) hc1
    (by rw [← List.cons_append, List.getLast?_concat])
  have p2 := countTo (M := M) U _ d (by linarith : 0 ≤ q) ph2 R2 1 hc2 hl2
  simp only [le_refl, ite_true] at p1
  rw [ite_eq_right (by omega : ¬ 2 * M + 2 ≤ 2 * k)] at p2
  have hcard : 2 * M ≤ (((R1 ++ [1]).toFinset ∩ U).erase (2 * k)).card + ((R2.toFinset ∩ U).erase 1).card + 1 + 2 * k := by
    have h1 : U ⊆ ((R1 ++ [1]).toFinset ∩ U).erase (2 * k) ∪ (R2.toFinset ∩ U).erase 1 := by
      intro x hx
      have hx' := hx
      rw [hU, Finset.mem_Ioc] at hx'
      have h2 := hcov x hx'.1 hx'.2
      simp only [List.mem_append, List.mem_cons] at h2
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, List.mem_toFinset, List.mem_append,
        List.mem_singleton]
      by_cases h3 : x = 1
      · exact Or.inl ⟨by omega, Or.inr h3, hx⟩
      · rcases h2 with h2 | h2 | h2
        · exact Or.inl ⟨by omega, Or.inl h2, hx⟩
        · exact absurd h2 h3
        · exact Or.inr ⟨h3, h2, hx⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : U.card = 2 * M - 1 - 2 * k := by rw [hU, Nat.card_Ioc]
    rw [h3] at h2
    omega
  have hcard' : (2 * M - 1 - 2 * k : ℝ) ≤
      ((((R1 ++ [1]).toFinset ∩ U).erase (2 * k)).card : ℝ) + (((R2.toFinset ∩ U).erase 1).card : ℝ) := by
    have : (2 * M : ℝ) ≤ ((((R1 ++ [1]).toFinset ∩ U).erase (2 * k)).card : ℝ) +
      (((R2.toFinset ∩ U).erase 1).card : ℝ) + 1 + 2 * k := by exact_mod_cast hcard
    linarith
  have hq' := mul_le_mul_of_nonneg_left hcard' (by linarith : 0 ≤ q)
  rw [h4, s1]
  have p1' : (2 * k - 1 : ℝ) + q * (((R1 ++ [1]).toFinset ∩ U).erase (2 * k)).card ≤
      stepSum d (2 * k :: (R1 ++ [1])) := by
    split_ifs at p1 with h
    · push_cast at p1; linarith
    · have : k = 0 := by omega
      subst this
      push_cast at p1 ⊢; linarith
  have p2' : (2 * k - 2 : ℝ) + q * ((R2.toFinset ∩ U).erase 1).card ≤ stepSum d (1 :: R2) := by
    split_ifs at p2 with h
    · push_cast at p2; linarith
    · have : k = 0 := by omega
      subst this
      push_cast at p2 ⊢; linarith
  linarith

end line

/-! ## Lists: the walk over the clusters, and tours that visit clusters one by one -/

section lists

/-- The nodes `c v` along a walk, without repetitions of the same node one after the other. -/
def core {α : Type} (c : α → ℕ) : List α → List ℕ
  | [] => []
  | [a] => [c a]
  | a :: b :: l => if c a = c b then core c (b :: l) else c a :: core c (b :: l)

variable {α : Type} {c : α → ℕ}

theorem core_cons (a : α) : ∀ l : List α, ∃ r, core c (a :: l) = c a :: r
  | [] => ⟨[], rfl⟩
  | b :: l => by
    simp only [core]
    split_ifs with h
    · obtain ⟨r, hr⟩ := core_cons b l
      exact ⟨r, by rw [hr, h]⟩
    · exact ⟨_, rfl⟩

theorem core_mem {x : ℕ} : ∀ l : List α, x ∈ core c l ↔ ∃ v ∈ l, c v = x
  | [] => by simp [core]
  | [a] => by simp [core, eq_comm]
  | a :: b :: l => by
    have ih := core_mem (x := x) (b :: l)
    simp only [core]
    split_ifs with h
    · rw [ih]
      constructor
      · rintro ⟨v, hv, e⟩; exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
      · rintro ⟨v, hv, e⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨b, List.mem_cons_self, h ▸ e⟩
        · exact ⟨v, hv, e⟩
    · rw [List.mem_cons, ih]
      constructor
      · rintro (e | ⟨v, hv, e⟩)
        · exact ⟨a, List.mem_cons_self, e.symm⟩
        · exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
      · rintro ⟨v, hv, e⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inl e.symm
        · exact Or.inr ⟨v, hv, e⟩

theorem core_last : ∀ l : List α, (core c l).getLast? = l.getLast?.map c
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    have ih := core_last (b :: l)
    obtain ⟨r, hr⟩ := core_cons (c := c) b l
    simp only [core]
    rw [List.getLast?_cons_cons, ← ih]
    split_ifs
    · rfl
    · rw [hr, List.getLast?_cons_cons]

theorem core_chain {R : α → α → Prop} {S : ℕ → ℕ → Prop} (h : ∀ x y, R x y → c x ≠ c y → S (c x) (c y)) :
    ∀ l : List α, l.IsChain R → (core c l).IsChain S
  | [], _ => by simp [core]
  | [a], _ => by simp [core]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have ih := core_chain h (b :: l) hl.2
    simp only [core]
    split_ifs with e
    · exact ih
    · obtain ⟨r, hr⟩ := core_cons (c := c) b l
      rw [hr] at ih ⊢
      exact List.isChain_cons_cons.2 ⟨h a b hl.1 e, ih⟩

/-- The clusters of a part of a walk are the first clusters of the walk. -/
theorem core_append (F : List α) : ∀ H : List α, H ≠ [] → ∃ r, core c (H ++ F) = core c H ++ r
  | [], h => absurd rfl h
  | [a], _ => core_cons a F
  | a :: b :: l, _ => by
    obtain ⟨r, hr⟩ := core_append F (b :: l) (by simp)
    simp only [List.cons_append] at hr
    refine ⟨r, ?_⟩
    simp only [List.cons_append, core]
    split_ifs
    · exact hr
    · rw [hr, List.cons_append]

theorem walkWeight_eq (w : Sym2 α → ℝ) : ∀ l : List α, walkWeight w l = stepSum (fun x y => w s(x, y)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [walkWeight, stepSum, walkWeight_eq w (b :: l)]

/-- The weight of a walk is at least the weight of its steps between clusters. -/
theorem core_sum {R : α → α → Prop} {w : Sym2 α → ℝ} {f : ℕ → ℕ → ℝ} (h0 : ∀ x y, R x y → 0 ≤ w s(x, y))
    (h : ∀ x y, R x y → c x ≠ c y → f (c x) (c y) ≤ w s(x, y)) :
    ∀ l : List α, l.IsChain R → stepSum f (core c l) ≤ walkWeight w l
  | [], _ => by simp [core, stepSum, walkWeight]
  | [a], _ => by simp [core, stepSum, walkWeight]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have ih := core_sum h0 h (b :: l) hl.2
    have h1 := h0 a b hl.1
    simp only [core, walkWeight]
    split_ifs with e
    · linarith
    · have h2 := h a b hl.1 e
      obtain ⟨r, hr⟩ := core_cons (c := c) b l
      rw [hr] at ih ⊢
      simp only [stepSum]
      linarith

/-- The labels used by the steps between clusters are no more than these steps. -/
theorem core_labels {R : α → α → Prop} (g : α → ℕ) : ∀ l : List α, l ≠ [] → l.IsChain R →
    ∃ S : Finset ℕ, S.card + 1 ≤ (core c l).length ∧ l.IsChain fun x y => R x y ∧ (c x ≠ c y → g x ∈ S)
  | [], h, _ => absurd rfl h
  | [a], _, _ => ⟨∅, by simp [core], by simp⟩
  | a :: b :: l, _, hl => by
    rw [List.isChain_cons_cons] at hl
    obtain ⟨S, h1, h2⟩ := core_labels g (b :: l) (by simp) hl.2
    simp only [core]
    split_ifs with e
    · exact ⟨S, h1, List.isChain_cons_cons.2 ⟨⟨hl.1, fun h => absurd e h⟩, h2⟩⟩
    · refine ⟨insert (g a) S, ?_, List.isChain_cons_cons.2 ⟨⟨hl.1, fun _ => Finset.mem_insert_self _ _⟩, ?_⟩⟩
      · have := Finset.card_insert_le (g a) S
        rw [List.length_cons]; omega
      · exact h2.imp fun x y h => ⟨h.1, fun h' => Finset.mem_insert_of_mem (h.2 h')⟩

theorem length_le_sum {S : ℕ → ℕ → Prop} {f : ℕ → ℕ → ℝ} (h : ∀ x y, S x y → 1 ≤ f x y) :
    ∀ l : List ℕ, l.IsChain S → (l.length : ℝ) ≤ stepSum f l + 1
  | [], _ => by simp [stepSum]
  | [a], _ => by simp [stepSum]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have ih := length_le_sum h (b :: l) hl.2
    have := h a b hl.1
    simp only [stepSum, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    linarith

/-- A walk in a complete graph on `J` nodes from `a` to `z` through all nodes of `S`. -/
theorem loop {J z : ℕ} (hz : z < J) : ∀ (S : List ℕ) (a : ℕ), a < J → (∀ x ∈ S, x < J) →
    ∃ F : List ℕ, (a :: F).IsChain (fun x y => x ≠ y ∧ x < J ∧ y < J) ∧ (a :: F).getLast? = some z ∧
      (∀ x ∈ S, x ∈ a :: F) ∧ F.length ≤ S.length + 1
  | [], a, ha, _ => by
    by_cases h : a = z
    · exact ⟨[], by simp, by simp [h], by simp, by simp⟩
    · exact ⟨[z], by simp [h, ha, hz], by simp, by simp, by simp⟩
  | x :: S, a, ha, hS => by
    have hx := hS x List.mem_cons_self
    have hS' : ∀ y ∈ S, y < J := fun y hy => hS y (List.mem_cons_of_mem _ hy)
    by_cases h : a = x
    · obtain ⟨F, h1, h2, h3, h4⟩ := loop hz S a ha hS'
      refine ⟨F, h1, h2, fun y hy => ?_, by rw [List.length_cons]; omega⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [h]; exact List.mem_cons_self
      · exact h3 y hy
    · obtain ⟨F, h1, h2, h3, h4⟩ := loop hz S x hx hS'
      refine ⟨x :: F, List.isChain_cons_cons.2 ⟨⟨h, ha, hx⟩, h1⟩, by rw [List.getLast?_cons_cons]; exact h2,
        fun y hy => ?_, by rw [List.length_cons, List.length_cons]; omega⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h3 y hy)

theorem stepSum_const {β : Type} {R : β → β → Prop} {f : β → β → ℝ} {r : ℝ} (h : ∀ x y, R x y → f x y ≤ r) :
    ∀ (F : List β) (a : β), (a :: F).IsChain R → stepSum f (a :: F) ≤ F.length * r
  | [], a, _ => by simp [stepSum]
  | b :: F, a, hc => by
    rw [List.isChain_cons_cons] at hc
    have h1 := stepSum_const h F b hc.2
    have h2 := h a b hc.1
    simp only [stepSum, List.length_cons]
    push_cast
    linarith

end lists

/-! ## The graph: `J` copies of the line graph, and all copies of a node joined with each other -/

section product
variable {M J : ℕ}

/-- The cluster of a node: the node of the line graph of which it is a copy. -/
def cl (v : Fin ((2 * M + 3) * J)) : ℕ := v.1 / J

/-- The lane of a node: the number of the copy. -/
def ln (v : Fin ((2 * M + 3) * J)) : ℕ := v.1 % J

/-- The node with cluster `i` and lane `j`. -/
def nd (hJ : 0 < J) (i j : ℕ) : Fin ((2 * M + 3) * J) :=
  ⟨i % (2 * M + 3) * J + j % J, by
    have h1 : i % (2 * M + 3) + 1 ≤ 2 * M + 3 := Nat.mod_lt _ (by omega)
    have h2 := Nat.mod_lt j hJ
    have h3 := Nat.mul_le_mul_right J h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega⟩

theorem cl_nd (hJ : 0 < J) (i j : ℕ) : cl (nd (M := M) hJ i j) = i % (2 * M + 3) := by
  show (i % (2 * M + 3) * J + j % J) / J = _
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hJ, Nat.div_eq_of_lt (Nat.mod_lt j hJ), Nat.zero_add]

theorem ln_nd (hJ : 0 < J) (i j : ℕ) : ln (nd (M := M) hJ i j) = j % J := by
  show (i % (2 * M + 3) * J + j % J) % J = _
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem cl_lt (v : Fin ((2 * M + 3) * J)) : cl v < 2 * M + 3 :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.2 (Nat.mul_comm _ _))

theorem ln_lt (hJ : 0 < J) (v : Fin ((2 * M + 3) * J)) : ln v < J := Nat.mod_lt _ hJ

theorem nd_cl (hJ : 0 < J) (v : Fin ((2 * M + 3) * J)) : nd hJ (cl v) (ln v) = v := by
  apply Fin.ext
  show cl v % (2 * M + 3) * J + ln v % J = v.1
  rw [Nat.mod_eq_of_lt (cl_lt v), Nat.mod_eq_of_lt (ln_lt hJ v)]
  exact Nat.div_add_mod' v.1 J

/-- The graph: two nodes of one cluster are joined, and two nodes of one lane as in the line graph. -/
def prod (M J : ℕ) : SimpleGraph (Fin ((2 * M + 3) * J)) where
  Adj x y := (cl x = cl y ∧ ln x ≠ ln y) ∨ (ln x = ln y ∧ Edge M (cl x) (cl y))
  symm := ⟨fun x y h => by
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.1.symm, by have := h.2; unfold Edge at this ⊢; omega⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact h.2 rfl
    · have := h.2; unfold Edge at this; omega⟩

theorem prod_edge {x y : Fin ((2 * M + 3) * J)} (h : (prod M J).Adj x y) (hc : cl x ≠ cl y) :
    ln x = ln y ∧ Edge M (cl x) (cl y) := by
  rcases h with h | h
  · exact absurd h.1 hc
  · exact h

/-- **A tour from a walk on the line graph**: the robot walks in lane `j` and visits all nodes of a cluster when it comes
there. -/
theorem build (hJ : 0 < J) {j z e : ℕ} (hj : j < J) (hz : z < J) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (Q : List ℕ) (v a : ℕ), a < J → (∀ i ∈ v :: Q, i < 2 * M + 3) → (v :: Q).IsChain (Edge M) →
      (v :: Q).getLast? = some e →
      ∃ l : List (Fin ((2 * M + 3) * J)), l.head? = some (nd hJ v a) ∧ l.getLast? = some (nd hJ e z) ∧
        l.IsChain (prod M J).Adj ∧ (∀ i ∈ v :: Q, ∀ x < J, nd hJ i x ∈ l) ∧
        ∀ w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ, (∀ x y, (prod M J).Adj x y → cl x = cl y → w s(x, y) ≤ η) →
          walkWeight w l ≤ stepSum (fun i i' => w s(nd hJ i j, nd hJ i' j)) (v :: Q) +
            (Q.length + 1) * ((J + 1) * η) := by
  have dust : ∀ (v a z : ℕ), v < 2 * M + 3 → a < J → z < J →
      ∃ F : List ℕ, ((a :: F).map (nd (M := M) hJ v)).IsChain (prod M J).Adj ∧ (a :: F).getLast? = some z ∧
        (∀ x < J, nd (M := M) hJ v x ∈ (a :: F).map (nd hJ v)) ∧
        ∀ w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ, (∀ x y, (prod M J).Adj x y → cl x = cl y → w s(x, y) ≤ η) →
          stepSum (fun x y => w s(x, y)) ((a :: F).map (nd hJ v)) ≤ (J + 1) * η := by
    intro v a z hv ha hz
    obtain ⟨F, h1, h2, h3, h4⟩ := loop hz (List.range J) a ha (fun x hx => List.mem_range.1 hx)
    have hch : ((a :: F).map (nd (M := M) hJ v)).IsChain fun x y => (prod M J).Adj x y ∧ cl x = cl y := by
      rw [List.isChain_map]
      refine h1.imp fun x y h => ⟨Or.inl ⟨by rw [cl_nd, cl_nd], ?_⟩, by rw [cl_nd, cl_nd]⟩
      rw [ln_nd, ln_nd, Nat.mod_eq_of_lt h.2.1, Nat.mod_eq_of_lt h.2.2]
      exact h.1
    refine ⟨F, ?_, h2, fun x hx => List.mem_map_of_mem (h3 x (List.mem_range.2 hx)), fun w hw => ?_⟩
    · exact hch.imp fun x y h => h.1
    · rw [List.map_cons] at hch ⊢
      refine (stepSum_const (r := η) (fun x y h => hw x y h.1 h.2) _ _ hch).trans ?_
      rw [List.length_range] at h4
      rw [List.length_map]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hη
  intro Q
  induction Q with
  | nil =>
    intro v a ha hv _ hl
    obtain rfl : v = e := by simpa using hl
    obtain ⟨F, h1, h2, h3, h4⟩ := dust v a z (hv v List.mem_cons_self) ha hz
    refine ⟨(a :: F).map (nd hJ v), rfl, by rw [List.getLast?_map, h2]; rfl, h1, fun i hi x hx => ?_, fun w hw => ?_⟩
    · rw [List.mem_singleton] at hi; subst hi; exact h3 x hx
    · rw [walkWeight_eq]
      have := h4 w hw
      simpa [stepSum] using this
  | cons u Q ih =>
    intro v a ha hv hc hl
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨l, g1, g2, g3, g4, g5⟩ := ih u j hj (fun i hi => hv i (List.mem_cons_of_mem _ hi)) hc.2 hl
    obtain ⟨F, h1, h2, h3, h4⟩ := dust v a j (hv v List.mem_cons_self) ha hj
    have h2' : ((a :: F).map (nd (M := M) hJ v)).getLast? = some (nd hJ v j) := by rw [List.getLast?_map, h2]; rfl
    have hadj : (prod M J).Adj (nd hJ v j) (nd hJ u j) := by
      refine Or.inr ⟨by rw [ln_nd, ln_nd], ?_⟩
      rw [cl_nd, cl_nd, Nat.mod_eq_of_lt (hv v List.mem_cons_self),
        Nat.mod_eq_of_lt (hv u (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact hc.1
    refine ⟨(a :: F).map (nd hJ v) ++ l, rfl, ?_, ?_, ?_, fun w hw => ?_⟩
    · rw [List.getLast?_append, g2]; rfl
    · rw [List.isChain_append]
      refine ⟨h1, g3, fun x hx y hy => ?_⟩
      rw [h2'] at hx; rw [g1] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact hadj
    · intro i hi x hx
      rcases List.mem_cons.1 hi with rfl | hi
      · exact List.mem_append_left _ (h3 x hx)
      · exact List.mem_append_right _ (g4 i hi x hx)
    · have := g5 w hw
      rw [walkWeight_eq] at this
      rw [walkWeight_eq, stepSum_append _ g1 _ h2']
      have := h4 w hw
      simp only [stepSum, List.length_cons] at *
      push_cast at *
      linarith

end product

/-! ## The rule with the least worst ratio -/

section rule

/-- The offline optimum for the weights `w`. -/
noncomputable def optW (K : Known) (w : Sym2 (Fin K.n) → ℝ) : ℝ := sInf (walkWeight w '' {P | IsTour K P})

theorem opt_eq (I : Instance) : opt I = optW I.known I.w := rfl

/-- The weights that are possible for a robot with the view `V`: in the announced intervals, and equal to the revealed
weights. -/
def Admits (K : Known) (V : View K) (w : Sym2 (Fin K.n) → ℝ) : Prop :=
  ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e ∧ ∀ x, V.revealed e = some x → w e = x

/-- The plan `F` has **worst ratio at most `ρ`**: for all weights that are possible, the cost already paid plus the cost of
the plan is at most `ρ` times the offline optimum. -/
def Within (K : Known) (V : View K) (F : List (Fin K.n)) (ρ : ℝ) : Prop :=
  ∀ w, Admits K V w → walkWeight w V.walk + walkWeight w F ≤ ρ * optW K w

/-- `F` is a completion with the least worst ratio: each bound on the worst ratio of another completion holds for `F`. -/
def IsLeastWorst (K : Known) (V : View K) (F : List (Fin K.n)) : Prop :=
  Completes K V.walk F ∧ ∀ F', Completes K V.walk F' → ∀ ρ, Within K V F' ρ → Within K V F ρ

/-- **A least-worst-ratio rule**: as long as the exploration is not over, the robot takes the first step of a completion
with the least worst ratio (paid + plan) / optimum over all weights that are possible.  Ties are broken in any way. -/
def LeastWorst (A : Algorithm) : Prop :=
  ∀ (I : Instance) (k : ℕ), ¬ Done I.known (run A I k) →
    ∃ F, IsLeastWorst I.known (view I (run A I k)) F ∧ F[1]? = some (A.next I.known (view I (run A I k)))

/-- The true weights are possible. -/
theorem admits_true (I : Instance) (h : List (Fin I.known.n)) : Admits I.known (view I h) I.w := by
  intro e he
  refine ⟨(I.w_mem e he).1, (I.w_mem e he).2, fun x hx => ?_⟩
  unfold view revealed at hx
  dsimp only at hx
  split_ifs at hx
  exact Option.some.inj hx

/-- What is possible after a longer walk was possible before. -/
theorem admits_mono {I : Instance} {h h' : List (Fin I.known.n)} (hh : ∀ x ∈ h, x ∈ h')
    {w : Sym2 (Fin I.known.n) → ℝ} (hw : Admits I.known (view I h') w) : Admits I.known (view I h) w := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := hw e he
  refine ⟨h1, h2, fun x hx => h3 x ?_⟩
  unfold view revealed at hx ⊢
  dsimp only at hx ⊢
  split_ifs at hx with h4
  obtain ⟨y, hy, hye⟩ := h4
  rw [ite_eq_left ⟨y, hh y hy, hye⟩]
  exact hx

/-- The least weight of an edge. -/
theorem exists_least_edge (K : Known) (w : Sym2 (Fin K.n) → ℝ) (hw : ∀ e ∈ K.G.edgeSet, 0 < w e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ K.G.edgeSet, δ ≤ w e := by
  have : Nontrivial (Fin K.n) := ⟨K.s, K.t, K.s_ne_t⟩
  obtain ⟨y, hy⟩ := K.connected.preconnected.exists_adj_of_nontrivial K.s
  obtain ⟨e, he, hm⟩ := Set.exists_min_image K.G.edgeSet w (Set.toFinite _) ⟨s(K.s, y), hy⟩
  exact ⟨_, hw e he, hm⟩

theorem tour_length {K : Known} {P : List (Fin K.n)} (h : IsTour K P) : 2 ≤ P.length := by
  obtain ⟨h1, h2, -, -⟩ := h
  match P, h1, h2 with
  | [], h1, _ => simp at h1
  | [x], h1, h2 =>
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact absurd (h1.symm.trans h2) K.s_ne_t
  | _ :: _ :: _, _, _ => simp

/-- A lower bound on all tours is one on the optimum. -/
theorem le_optW {K : Known} {w : Sym2 (Fin K.n) → ℝ} {r : ℝ} (h : ∀ P, IsTour K P → r ≤ walkWeight w P) :
    r ≤ optW K w := by
  refine le_csInf ⟨_, _, K.tour_spec, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact h P hP

theorem walk_nonneg {K : Known} {w : Sym2 (Fin K.n) → ℝ} (hw : ∀ e ∈ K.G.edgeSet, 0 ≤ w e) :
    ∀ l : List (Fin K.n), l.IsChain K.G.Adj → 0 ≤ walkWeight w l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    exact add_nonneg (hw _ h.1) (walk_nonneg hw (b :: l) h.2)

/-- The optimum is at most the weight of each tour. -/
theorem optW_le {K : Known} {w : Sym2 (Fin K.n) → ℝ} (hw : ∀ e ∈ K.G.edgeSet, 0 ≤ w e) {P : List (Fin K.n)}
    (h : IsTour K P) : optW K w ≤ walkWeight w P :=
  csInf_le ⟨0, by rintro _ ⟨P, hP, rfl⟩; exact walk_nonneg hw P hP.2.2.1⟩ ⟨P, h, rfl⟩

theorem optW_ge_edge {K : Known} {w : Sym2 (Fin K.n) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ e ∈ K.G.edgeSet, δ ≤ w e) : δ ≤ optW K w := by
  refine le_optW fun P hP => ?_
  have h1 := weight_ge_length (fun x y hxy => hw s(x, y) hxy) P hP.2.2.1
    (by have := tour_length hP; rintro rfl; simp at this)
  have h2 : (2 : ℝ) ≤ P.length := by exact_mod_cast tour_length hP
  nlinarith

theorem admits_nonneg {K : Known} {V : View K} {w : Sym2 (Fin K.n) → ℝ} (h : Admits K V w) :
    ∀ e ∈ K.G.edgeSet, 0 ≤ w e := fun e he => (K.lo_pos e he).le.trans (h e he).1

theorem optW_nonneg {K : Known} {w : Sym2 (Fin K.n) → ℝ} (hw : ∀ e ∈ K.G.edgeSet, 0 ≤ w e) : 0 ≤ optW K w :=
  le_optW fun P hP => walk_nonneg hw P hP.2.2.1

theorem Within.mono {K : Known} {V : View K} {F : List (Fin K.n)} {ρ ρ' : ℝ} (h : Within K V F ρ) (hρ : ρ ≤ ρ') :
    Within K V F ρ' := fun w hw =>
  (h w hw).trans (mul_le_mul_of_nonneg_right hρ (optW_nonneg (admits_nonneg hw)))

/-- Every walk has a completion. -/
theorem exists_completes (K : Known) (h : List (Fin K.n)) (hne : h ≠ []) : ∃ F, Completes K h F := by
  obtain ⟨q, hq⟩ := exists_covering_walk K.connected (h.getLast hne) K.t
  refine ⟨q.support, ?_, ?_, q.isChain_adj_support, fun v => Or.inr (hq v)⟩
  · rw [← q.cons_tail_support, List.head?_cons, List.getLast?_eq_some_getLast hne]
  · rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]

/-- **A completion with the least worst ratio exists** at every moment of every walk. -/
theorem exists_leastWorst (I : Instance) (h : List (Fin I.known.n)) (hne : h ≠ []) :
    ∃ F, IsLeastWorst I.known (view I h) F := by
  by_cases hex : ∃ F ρ, Completes I.known h F ∧ Within I.known (view I h) F ρ
  swap
  · obtain ⟨F, hF⟩ := exists_completes I.known h hne
    exact ⟨F, hF, fun F' hF' ρ hρ => absurd ⟨F', ρ, hF', hρ⟩ hex⟩
  obtain ⟨F₀, ρ₀, hF₀, hρ₀⟩ := hex
  have hpos : ∀ e ∈ I.known.G.edgeSet, 0 < I.w e := fun e he => (I.known.lo_pos e he).trans_le (I.w_mem e he).1
  obtain ⟨δ, hδ, hδe⟩ := exists_least_edge I.known I.w hpos
  have hopt : 0 < optW I.known I.w := hδ.trans_le (optW_ge_edge hδ hδe)
  set T : Set (List (Fin I.known.n)) := {F | Completes I.known h F ∧ Within I.known (view I h) F ρ₀} with hT
  set C := ρ₀ * optW I.known I.w - walkWeight I.w h with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ + 1)
  have hfin : T.Finite := (List.finite_length_le _ N).subset fun F hF => by
    have h1 : walkWeight I.w h + walkWeight I.w F ≤ ρ₀ * optW I.known I.w := hF.2 I.w (admits_true I h)
    have hne' : F ≠ [] := by
      rintro rfl
      have := hF.1.last
      simp at this
    have h2 := weight_ge_length (fun x y hxy => hδe s(x, y) hxy) F hF.1.chain hne'
    have h3 : (F.length : ℝ) - 1 ≤ C / δ := by rw [le_div_iff₀ hδ]; linarith
    show F.length ≤ N
    exact_mod_cast (by linarith : (F.length : ℝ) ≤ N)
  set r : List (Fin I.known.n) → ℝ := fun F => sInf {ρ | Within I.known (view I h) F ρ} with hr
  have hbdd : ∀ F, BddBelow {ρ | Within I.known (view I h) F ρ} := fun F =>
    ⟨(walkWeight I.w h + walkWeight I.w F) / optW I.known I.w, fun ρ hρ => by
      rw [div_le_iff₀ hopt]; exact hρ I.w (admits_true I h)⟩
  obtain ⟨F, hF, hmin⟩ := Set.exists_min_image T r hfin ⟨F₀, hF₀, hρ₀⟩
  have hatt : Within I.known (view I h) F (r F) := by
    intro w hw
    have h0 := optW_nonneg (admits_nonneg hw)
    rcases h0.eq_or_lt with h0 | h0
    · have := hF.2 w hw
      rw [← h0, mul_zero] at this ⊢
      exact this
    · rw [← div_le_iff₀ h0]
      refine le_csInf ⟨ρ₀, hF.2⟩ fun ρ hρ => ?_
      rw [div_le_iff₀ h0]
      exact hρ w hw
  refine ⟨F, hF.1, fun F' hF' ρ hρ => ?_⟩
  rcases le_total ρ₀ ρ with h1 | h1
  · exact hF.2.mono h1
  · exact hatt.mono ((hmin F' ⟨hF', hρ.mono h1⟩).trans (csInf_le (hbdd F') hρ))

open Classical in
/-- **The least-worst-ratio rule.** -/
noncomputable def leastWorst : Algorithm where
  next K V := if h : ∃ F, IsLeastWorst K V F then (h.choose[1]?).getD K.s else K.s

/-- **The class is not empty**: `leastWorst` is a least-worst-ratio rule. -/
theorem leastWorst_leastWorst : LeastWorst leastWorst := by
  intro I k hk
  have hex := exists_leastWorst I _ (run_ne_nil leastWorst I k)
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  have hnext : leastWorst.next I.known (view I (run leastWorst I k)) = (hex.choose[1]?).getD I.known.s := by
    simp only [leastWorst]
    exact dite_eq_left hex
  rw [hnext]
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hex.choose_spec
  generalize hex.choose = F at h1 h2 h3 h4
  match F, h1, h2, h4 with
  | [], _, h2, _ => simp at h2
  | [x], h1, h2, h4 =>
    exfalso
    apply hk
    have h5 : (run leastWorst I k).getLast? = some x := h1.symm
    have h6 : x = I.known.t := by simpa using h2
    refine ⟨by rw [List.getLastD_eq_getLast?, h5, h6]; rfl, fun v => ?_⟩
    rcases h4 v with h | h
    · exact h
    · rw [List.mem_singleton] at h
      rw [h]
      exact List.mem_of_getLast? h5
  | x :: y :: l, _, _, _ => simp

/-- The weight of a walk with one more step. -/
theorem weight_concat {n : ℕ} (w : Sym2 (Fin n) → ℝ) {h : List (Fin n)} {x : Fin n} (hx : h.getLast? = some x)
    (u : Fin n) (F : List (Fin n)) :
    walkWeight w (h ++ [u]) + walkWeight w (u :: F) = walkWeight w h + walkWeight w (x :: u :: F) := by
  rw [walkWeight_eq w (h ++ [u]), stepSum_append _ (y := u) rfl _ hx, ← walkWeight_eq w h]
  simp only [walkWeight, stepSum]
  ring

/-- **One step of a least-worst-ratio rule.**  If some plan has worst ratio at most `ρ`, the robot follows such a plan for
one step, and the rest of the plan has worst ratio at most `ρ` again. -/
theorem follow {A : Algorithm} (hA : LeastWorst A) {I : Instance} {k : ℕ} {ρ : ℝ}
    (hk : ¬ Done I.known (run A I k))
    (hex : ∃ F, Completes I.known (run A I k) F ∧ Within I.known (view I (run A I k)) F ρ) :
    ∃ x u F, (run A I k).getLast? = some x ∧ run A I (k + 1) = run A I k ++ [u] ∧
      Completes I.known (run A I k) (x :: u :: F) ∧ Within I.known (view I (run A I k)) (x :: u :: F) ρ ∧
      Completes I.known (run A I (k + 1)) (u :: F) ∧ Within I.known (view I (run A I (k + 1))) (u :: F) ρ := by
  obtain ⟨F₀, hF₀, hρ₀⟩ := hex
  obtain ⟨F, ⟨hF, hmin⟩, hnext⟩ := hA I k hk
  have hw := hmin F₀ hF₀ ρ hρ₀
  match F, hF, hnext, hw with
  | [], _, h, _ => simp at h
  | [x], _, h, _ => simp at h
  | x :: u :: F, hF, hnext, hw =>
    have hu : A.next I.known (view I (run A I k)) = u := by simpa using hnext.symm
    have hx : (run A I k).getLast? = some x := hF.head.symm
    have hch := List.isChain_cons_cons.1 hF.chain
    have hrun : run A I (k + 1) = run A I k ++ [u] := by
      simp only [run]
      rw [hu, List.getLastD_eq_getLast?, hx]
      exact ite_eq_left hch.1
    refine ⟨x, u, F, hx, hrun, hF, hw, ⟨?_, ?_, hch.2, fun v => ?_⟩, ?_⟩
    · rw [hrun, List.getLast?_concat]; rfl
    · rw [← hF.last, List.getLast?_cons_cons]
    · rw [hrun]
      rcases hF.cover v with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (List.mem_append_left _ (List.mem_of_getLast? hx))
        · exact Or.inr h
    · intro w hw'
      have h1 := hw w (admits_mono (fun y hy => by rw [hrun]; exact List.mem_append_left _ hy) hw')
      show walkWeight w (run A I (k + 1)) + _ ≤ _
      rw [hrun, weight_concat w hx]
      exact h1

/-- As long as the exploration is not over, a plan with worst ratio at most `ρ` remains, and every step is a move. -/
theorem keeps_within {A : Algorithm} (hA : LeastWorst A) {I : Instance} {ρ : ℝ}
    (hex : ∃ F, Completes I.known [I.known.s] F ∧ Within I.known (view I [I.known.s]) F ρ) :
    ∀ k, (∀ i < k, ¬ Done I.known (run A I i)) → (run A I k).length = k + 1 ∧ (run A I k).IsChain I.known.G.Adj ∧
      ∃ F, Completes I.known (run A I k) F ∧ Within I.known (view I (run A I k)) F ρ
  | 0, _ => ⟨rfl, by simp [run], hex⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := keeps_within hA hex k (fun i hi => hk i (by omega))
    obtain ⟨x, u, F, g1, g2, g3, -, g5, g6⟩ := follow hA (hk k (by omega)) h3
    refine ⟨by rw [g2, List.length_append, h1]; rfl, ?_, _, g5, g6⟩
    rw [g2, List.isChain_append]
    refine ⟨h2, by simp, fun a ha c hc => ?_⟩
    rw [g1] at ha
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hc
    exact (List.isChain_cons_cons.1 g3.chain).1

/-- **A least-worst-ratio rule is as good as every plan that is fixed at the start**: if some tour has a ratio of at most
`ρ` for all weights that are possible at the start, the robot explores the instance with ratio at most `ρ`. -/
theorem explores {A : Algorithm} (hA : LeastWorst A) {I : Instance} {ρ : ℝ}
    (hex : ∃ F, Completes I.known [I.known.s] F ∧ Within I.known (view I [I.known.s]) F ρ) :
    Solves A I ∧ ratio A I ≤ ρ := by
  classical
  have hpos : ∀ e ∈ I.known.G.edgeSet, 0 < I.w e := fun e he => (I.known.lo_pos e he).trans_le (I.w_mem e he).1
  obtain ⟨δ, hδ, hδe⟩ := exists_least_edge I.known I.w hpos
  have hopt : 0 < optW I.known I.w := hδ.trans_le (optW_ge_edge hδ hδe)
  have key : ∀ k, (∀ i < k, ¬ Done I.known (run A I i)) →
      walkWeight I.w (run A I k) ≤ ρ * optW I.known I.w := by
    intro k hk
    obtain ⟨-, -, F, h3, h4⟩ := keeps_within hA hex k hk
    have h5 : walkWeight I.w (run A I k) + walkWeight I.w F ≤ _ := h4 I.w (admits_true I _)
    have h6 := walk_nonneg (fun e he => (hpos e he).le) F h3.chain
    linarith
  have hs : Solves A I := by
    by_contra hns
    have hall : ∀ k, ¬ Done I.known (run A I k) := fun k h => hns ⟨k, h⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ * optW I.known I.w / δ)
    obtain ⟨h1, h2, -⟩ := keeps_within hA hex N (fun i _ => hall i)
    have h3 := weight_ge_length (fun x y hxy => hδe s(x, y) hxy) _ h2 (run_ne_nil A I N)
    have h4 := key N (fun i _ => hall i)
    rw [div_lt_iff₀ hδ] at hN
    rw [h1] at h3
    push_cast at h3
    linarith
  refine ⟨hs, ?_⟩
  have hs' : ∃ k, Done I.known (run A I k) := hs
  unfold ratio travelled
  rw [dite_eq_left hs', opt_eq, div_le_iff₀ hopt]
  exact key _ fun i hi => Nat.find_min hs' hi

/-- **A least-worst-ratio rule explores every instance, with ratio at most `ϑ`.** -/
theorem ratio_le_vartheta {A : Algorithm} (hA : LeastWorst A) (I : Instance) :
    Solves A I ∧ ratio A I ≤ I.known.vartheta := by
  refine explores hA ?_
  set K := I.known with hK
  let I' : Instance := ⟨K, K.lo, fun e he => ⟨le_rfl, K.lo_le_hi e he⟩⟩
  obtain ⟨F, hF, hmin⟩ := exists_best I' le_rfl [K.s] (by simp)
  have hval : value (view I' [K.s]) 1 = K.lo := by
    funext e
    unfold value view revealed
    dsimp only
    split_ifs
    · rfl
    · exact one_mul _
  rw [hval] at hmin
  refine ⟨F, hF, fun w hw => ?_⟩
  have hϑ : ∀ e ∈ K.G.edgeSet, w e ≤ K.vartheta * K.lo e := fun e he => by
    have h1 : K.hi e / K.lo e ≤ K.vartheta :=
      le_ciSup (f := fun e : K.G.edgeSet => K.hi e / K.lo e) (Set.toFinite _).bddAbove ⟨e, he⟩
    rw [div_le_iff₀ (K.lo_pos e he)] at h1
    exact (hw e he).2.1.trans h1
  have hsum : ∀ (g g' : Sym2 (Fin K.n) → ℝ) (r : ℝ), (∀ e ∈ K.G.edgeSet, g e ≤ r * g' e) →
      ∀ l : List (Fin K.n), l.IsChain K.G.Adj → walkWeight g l ≤ r * walkWeight g' l := by
    intro g g' r h l
    induction l with
    | nil => intro _; simp [walkWeight]
    | cons a l ih =>
      intro hl
      cases l with
      | nil => simp [walkWeight]
      | cons b l =>
        rw [List.isChain_cons_cons] at hl
        have h1 := h s(a, b) hl.1
        have h2 := ih hl.2
        simp only [walkWeight] at h2 ⊢
        linarith
  have h1 := hsum w K.lo _ hϑ F hF.chain
  have h2 : walkWeight K.lo F ≤ optW K w := le_optW fun P hP => by
    have h3 := hmin P ⟨by rw [hP.1]; rfl, hP.2.1, hP.2.2.1, fun v => Or.inr (hP.2.2.2 v)⟩
    have h4 := hsum K.lo w 1 (fun e he => by rw [one_mul]; exact (hw e he).1) P hP.2.2.1
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (one_le_vartheta K))
  show walkWeight w [K.s] + _ ≤ _
  simp only [walkWeight]
  linarith

end rule

/-! ## The instance -/

section inst
variable {M b J : ℕ} {κ ε η θ ρ q : ℝ}

/-- The conditions on the parameters: `J` lanes, dust weight `η`. -/
structure Fit (M b J : ℕ) (κ ε η θ : ℝ) : Prop where
  hM : 1 ≤ M
  hJ : 6 * M + b + 3 ≤ J
  hκ : 1 + 2 * ε ≤ 2 * κ
  hκ1 : κ ≤ 1
  hε : 0 < ε
  hε1 : ε ≤ 1 / 2
  hη : 0 < η
  hθ : 1 ≤ θ
  hκθ : 1 ≤ θ * κ

theorem Fit.J0 (H : Fit M b J κ ε η θ) : 0 < J := by have := H.hJ; omega

theorem Fit.bounds (H : Fit M b J κ ε η θ) {x y : ℕ} (e : Edge M x y) :
    0 < low M b κ ε x y ∧ low M b κ ε x y ≤ wt M b ε x y ∧ wt M b ε x y ≤ high M b ε θ x y ∧
      high M b ε θ x y ≤ θ * low M b κ ε x y ∧ 1 ≤ wt M b ε x y := by
  obtain ⟨hM, -, hκ, hκ1, hε, hε1, -, hθ, hκθ⟩ := H
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 := mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ 1 + 2 * ε)
  have h2 := mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : (0 : ℝ) ≤ b + 4)
  have h3 := mul_nonneg (by linarith : 0 ≤ θ - 1) (by linarith : 0 ≤ 1 + ε)
  have h4 := mul_nonneg (by linarith : 0 ≤ θ * κ - 1) (by linarith : (0 : ℝ) ≤ 2 * M + b)
  have h5 := mul_nonneg (by linarith : 0 ≤ 1 - κ) (by linarith : (0 : ℝ) ≤ 2 * M + b)
  have h6 : 0 < κ * (2 * M + b) := mul_pos (by linarith) (by linarith)
  rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) hM e with h | h | h | h | h <;>
    obtain ⟨-, -, -, -, -, e1, e2, e3⟩ := h <;> rw [e1, e2, e3] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | positivity | nlinarith

/-- Weights on the product graph: `η` inside a cluster, `f` between clusters. -/
noncomputable def lift (M J : ℕ) (η : ℝ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    Sym2 (Fin ((2 * M + 3) * J)) → ℝ :=
  Sym2.lift ⟨fun x y => if cl x = cl y then η else f (cl x) (cl y), fun x y => by
    show (if cl x = cl y then η else f (cl x) (cl y)) = if cl y = cl x then η else f (cl y) (cl x)
    by_cases h : cl x = cl y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hf]⟩

theorem lift_eq {f : ℕ → ℕ → ℝ} {hf : ∀ x y, f x y = f y x} {x y : Fin ((2 * M + 3) * J)} (h : cl x = cl y) :
    lift M J η f hf s(x, y) = η := ite_eq_left h

theorem lift_ne {f : ℕ → ℕ → ℝ} {hf : ∀ x y, f x y = f y x} {x y : Fin ((2 * M + 3) * J)} (h : cl x ≠ cl y) :
    lift M J η f hf s(x, y) = f (cl x) (cl y) := ite_eq_right h

theorem edge_lt {x y : ℕ} (e : Edge M x y) : x < 2 * M + 3 ∧ y < 2 * M + 3 := by unfold Edge at e; omega

theorem cl_nd' (hJ : 0 < J) {i : ℕ} (hi : i < 2 * M + 3) (j : ℕ) : cl (nd (M := M) hJ i j) = i := by
  rw [cl_nd, Nat.mod_eq_of_lt hi]

theorem prod_connected (hJ : 0 < J) : (prod M J).Connected := by
  have h : ∀ i, i < 2 * M + 3 → ∀ j < J, (prod M J).Reachable (nd hJ 0 0) (nd hJ i j) := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      by_cases h : j = 0
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable (Or.inl ⟨by rw [cl_nd, cl_nd], ?_⟩)
        rw [ln_nd, ln_nd, Nat.mod_eq_of_lt hj, Nat.zero_mod]
        exact Ne.symm h
    | succ i ih =>
      intro hi j hj
      refine (ih (by omega) j hj).trans (SimpleGraph.Adj.reachable (Or.inr ⟨by rw [ln_nd, ln_nd], ?_⟩))
      rw [cl_nd' hJ (by omega), cl_nd' hJ hi]
      unfold Edge; omega
  have : Nonempty (Fin ((2 * M + 3) * J)) := ⟨nd hJ 0 0⟩
  have h' : ∀ v, (prod M J).Reachable (nd hJ 0 0) v := fun v => by
    rw [← nd_cl hJ v]; exact h _ (cl_lt v) _ (ln_lt hJ v)
  exact ⟨fun x y => (h' x).symm.trans (h' y)⟩

/-- What the robot knows: the product graph; an edge between clusters has the interval `[low, high]`, an edge inside a
cluster the weight `η`; start and end are in lane `0` of the clusters `0` and `2M+2`. -/
noncomputable abbrev kn (H : Fit M b J κ ε η θ) : Known where
  n := (2 * M + 3) * J
  G := prod M J
  connected := prod_connected H.J0
  lo := lift M J η (low M b κ ε) low_symm
  hi := lift M J η (high M b ε θ) high_symm
  lo_pos e he := by
    induction e with
    | h x y =>
      by_cases h : cl x = cl y
      · rw [lift_eq h]; exact H.hη
      · rw [lift_ne h]; exact (H.bounds (prod_edge he h).2).1
  lo_le_hi e he := by
    induction e with
    | h x y =>
      by_cases h : cl x = cl y
      · rw [lift_eq h, lift_eq h]
      · rw [lift_ne h, lift_ne h]
        have h1 := H.bounds (prod_edge he h).2
        exact h1.2.1.trans h1.2.2.1
  s := nd H.J0 0 0
  t := nd H.J0 (2 * M + 2) 0
  s_ne_t := fun h => by
    have := congrArg cl h
    rw [cl_nd' _ (by omega), cl_nd' _ (by omega)] at this
    omega

theorem lo_in (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x = cl y) : (kn H).lo s(x, y) = η :=
  ite_eq_left h

theorem lo_out (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x ≠ cl y) :
    (kn H).lo s(x, y) = low M b κ ε (cl x) (cl y) := ite_eq_right h

theorem hi_in (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x = cl y) : (kn H).hi s(x, y) = η :=
  ite_eq_left h

theorem hi_out (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x ≠ cl y) :
    (kn H).hi s(x, y) = high M b ε θ (cl x) (cl y) := ite_eq_right h

/-- The instance, with the true weights of `EstimatesRule`. -/
noncomputable abbrev ins (H : Fit M b J κ ε η θ) : Instance where
  known := kn H
  w := lift M J η (wt M b ε) wt_symm
  w_mem e he := by
    induction e with
    | h x y =>
      by_cases h : cl x = cl y
      · rw [lo_in H h, hi_in H h, lift_eq h]; exact ⟨le_rfl, le_rfl⟩
      · rw [lo_out H h, hi_out H h, lift_ne h]
        have h1 := H.bounds (prod_edge he h).2
        exact ⟨h1.2.1, h1.2.2.1⟩

theorem w_in (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x = cl y) : (ins H).w s(x, y) = η :=
  ite_eq_left h

theorem w_out (H : Fit M b J κ ε η θ) {x y : Fin ((2 * M + 3) * J)} (h : cl x ≠ cl y) :
    (ins H).w s(x, y) = wt M b ε (cl x) (cl y) := ite_eq_right h

theorem ins_vartheta (H : Fit M b J κ ε η θ) : (ins H).known.vartheta = θ := by
  have hle : ∀ e ∈ (kn H).G.edgeSet, (kn H).hi e / (kn H).lo e ≤ θ := by
    intro e he
    rw [div_le_iff₀ ((kn H).lo_pos e he)]
    induction e with
    | h x y =>
      by_cases h : cl x = cl y
      · rw [hi_in H h, lo_in H h]
        exact le_mul_of_one_le_left H.hη.le H.hθ
      · rw [hi_out H h, lo_out H h]
        exact (H.bounds (prod_edge he h).2).2.2.2.1
  have hM := H.hM
  have he01 : Edge M 0 1 := by unfold Edge; omega
  have c0 : cl (nd (M := M) H.J0 0 0) = 0 := cl_nd' _ (by omega) _
  have c1 : cl (nd (M := M) H.J0 1 0) = 1 := cl_nd' _ (by omega) _
  have hadj : s(nd (M := M) H.J0 0 0, nd H.J0 1 0) ∈ (kn H).G.edgeSet :=
    Or.inr ⟨by rw [ln_nd, ln_nd], by rw [c0, c1]; exact he01⟩
  have hne : cl (nd (M := M) H.J0 0 0) ≠ cl (nd (M := M) H.J0 1 0) := by rw [c0, c1]; omega
  have : Nonempty (kn H).G.edgeSet := ⟨⟨_, hadj⟩⟩
  refine le_antisymm (ciSup_le fun e => hle e e.2) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup (f := fun e : (kn H).G.edgeSet => (kn H).hi e / (kn H).lo e)
    (Set.toFinite _).bddAbove ⟨_, hadj⟩)
  show θ = (kn H).hi s(_, _) / (kn H).lo s(_, _)
  rw [hi_out H hne, lo_out H hne, c0, c1]
  have hε := H.hε
  rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) hM he01 with h | h | h | h | h
  · rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, mul_div_cancel_right₀]; linarith
  all_goals (exfalso; omega)

/-- A tour visits the clusters along a covering walk of the line graph. -/
theorem tour_core (H : Fit M b J κ ε η θ) {T : List (Fin ((2 * M + 3) * J))} (hT : IsTour (kn H) T) :
    ∃ F, core cl T = 0 :: F ∧ Walk M 0 F ∧ ∀ x ≤ 2 * M + 2, x ∈ 0 :: F := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  match T, h1, h2, h3, h4 with
  | [], h1, _, _, _ => simp at h1
  | v :: T, h1, h2, h3, h4 =>
    obtain rfl : v = nd H.J0 0 0 := by simpa using h1
    obtain ⟨F, hF⟩ := core_cons (c := cl) (nd (M := M) H.J0 0 0) T
    rw [cl_nd' _ (by omega)] at hF
    refine ⟨F, hF, ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [← hF]
      exact core_chain (R := (prod M J).Adj) (fun x y h h' => (prod_edge h h').2) _ h3
    · rw [← hF, core_last, h2]
      show some (cl (nd (M := M) H.J0 (2 * M + 2) 0)) = _
      rw [cl_nd' _ (by omega)]
    · rw [← hF, core_mem]
      exact ⟨nd H.J0 x 0, h4 _, cl_nd' _ (by omega) _⟩

/-- The total weight of the steps inside clusters of the tours that we build. -/
noncomputable def dust (M J : ℕ) (η : ℝ) : ℝ := (2 * M + 3) * ((J + 1) * η)

/-- A tour in lane `j` along a covering walk of the line graph with `2M+3` nodes. -/
theorem along (H : Fit M b J κ ε η θ) {j : ℕ} (hj : j < J) {Q : List ℕ} (hQ : Walk M 0 Q)
    (hcov : ∀ x ≤ 2 * M + 2, x ∈ 0 :: Q) (hlen : Q.length = 2 * M + 2) :
    ∃ T, IsTour (kn H) T ∧ ∀ w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ,
      (∀ x y, (prod M J).Adj x y → cl x = cl y → w s(x, y) ≤ η) →
        walkWeight w T ≤ stepSum (fun i i' => w s(nd H.J0 i j, nd H.J0 i' j)) (0 :: Q) + dust M J η := by
  have hlt : ∀ i ∈ 0 :: Q, i < 2 * M + 3 := by
    have : ∀ (l : List ℕ) (v : ℕ), v < 2 * M + 3 → (v :: l).IsChain (Edge M) → ∀ i ∈ v :: l, i < 2 * M + 3 := by
      intro l
      induction l with
      | nil => intro v hv _ i hi; rw [List.mem_singleton] at hi; omega
      | cons u l ih =>
        intro v hv hc i hi
        rw [List.isChain_cons_cons] at hc
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hv
        · exact ih u (edge_lt hc.1).2 hc.2 i hi
    exact this Q 0 (by omega) hQ.1
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := build H.J0 hj H.J0 H.hη.le Q 0 0 H.J0 hlt hQ.1 hQ.2
  refine ⟨T, ⟨h1, h2, h3, fun v => ?_⟩, fun w hw => ?_⟩
  · have := h4 (cl v) (hcov _ (by have := cl_lt v; omega)) (ln v) (ln_lt H.J0 v)
    rwa [nd_cl] at this
  · have := h5 w hw
    rw [hlen] at this
    unfold dust
    push_cast at this
    linarith

theorem rest_zero : rest M 0 = (List.range (2 * M + 3)).map (p M) := by
  unfold rest; rw [List.range_eq_range', Nat.sub_zero]

/-- The walk over the even nodes and back over the odd ones is a covering walk. -/
theorem rest_walk : ∃ Q, rest M 0 = 0 :: Q ∧ Walk M 0 Q ∧ (∀ x ≤ 2 * M + 2, x ∈ 0 :: Q) ∧ Q.length = 2 * M + 2 := by
  have h0 : rest M 0 = 0 :: rest M 1 := by rw [rest_succ (Nat.zero_le _), p_zero]
  refine ⟨rest M 1, h0, ⟨?_, ?_⟩, fun x hx => ?_, by simp [rest]⟩
  · rw [← h0, rest_zero, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    rw [List.length_range] at hi
    simp only [List.getElem_range]
    exact p_edge (by omega)
  · rw [← h0, rest_zero, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
    congr 1
    unfold p; split_ifs <;> omega
  · rw [← h0, rest_zero]
    obtain ⟨i, hi, rfl⟩ := exists_p hx
    exact List.mem_map_of_mem (List.mem_range.2 (by omega))

/-- A sum along that walk, step by step. -/
theorem telescope {f : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : ∀ i ≤ 2 * M + 1, f (p M i) (p M (i + 1)) ≤ B i - B (i + 1)) :
    ∀ n i, i + n = 2 * M + 2 → stepSum f (rest M i) ≤ B i - B (2 * M + 2)
  | 0, i, hi => by
    obtain rfl : i = 2 * M + 2 := by omega
    rw [rest_succ le_rfl, rest_end]
    simp [stepSum]
  | n + 1, i, hi => by
    have ih := telescope h n (i + 1) (by omega)
    have h1 := h i (by omega)
    rw [rest_succ (by omega : i ≤ 2 * M + 2)]
    rw [rest_succ (by omega : i + 1 ≤ 2 * M + 2)] at ih ⊢
    simp only [stepSum]
    linarith

/-- The edges of that walk. -/
theorem path_kind (hM : 1 ≤ M) {i : ℕ} (hi : i ≤ 2 * M + 1) : nf M (p M i) (p M (i + 1)) = 0 ∧ isB M (p M i) (p M (i + 1)) = 0 ∧
    one M (p M i) (p M (i + 1)) = if i = M then 1 else 0 := by
  have h1 : (i ≤ M ∧ p M i = 2 * i) ∨ (M < i ∧ p M i + 2 * i = 4 * M + 3) := by
    unfold p; split_ifs <;> omega
  have h2 : (i + 1 ≤ M ∧ p M (i + 1) = 2 * i + 2) ∨ (M < i + 1 ∧ i + 1 ≤ 2 * M + 1 ∧ p M (i + 1) + 2 * i = 4 * M + 1) ∨
      (i = 2 * M + 1 ∧ p M (i + 1) = 2 * M + 2) := by
    unfold p; split_ifs <;> omega
  generalize p M i = x at h1 h2 ⊢
  generalize p M (i + 1) = y at h1 h2 ⊢
  unfold nf isB one
  refine ⟨ite_eq_right (by omega), ite_eq_right (by omega), if_congr (by omega) rfl rfl⟩

theorem left_zero : left M b ε 0 = 6 * M + b + 1 + ε := by
  unfold left; rw [ite_eq_left (Nat.zero_le _)]; push_cast; ring

theorem left_end : left M b ε (2 * M + 2) = 0 := by
  unfold left; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem path_weight (hM : 1 ≤ M) : stepSum (wt M b ε) (rest M 0) = 6 * M + b + 1 + ε := by
  rw [sum_rest (M := M) (b := b) (ε := ε) (f := wt M b ε) (r := 1) (j₀ := 0)
    (fun j _ hj => by rw [(step_p (κ := 1) hM hj).1, one_mul]) (2 * M + 2) 0 le_rfl (by omega), one_mul, left_zero]

/-- The weight of a tour is at least the weight of its walk over the clusters. -/
theorem core_le {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ}
    (hw : ∀ e ∈ (prod M J).edgeSet, 0 ≤ w e) {f : ℕ → ℕ → ℝ}
    (hf : ∀ x y, (prod M J).Adj x y → cl x ≠ cl y → f (cl x) (cl y) ≤ w s(x, y))
    {T : List (Fin ((2 * M + 3) * J))} (hT : T.IsChain (prod M J).Adj) :
    stepSum f (core cl T) ≤ walkWeight w T :=
  core_sum (fun x y h => hw s(x, y) h) hf T hT

/-- **The optimum is at least the weight of the walk along the line**, for all weights in the intervals. -/
theorem opt_ge (H : Fit M b J κ ε η θ) (hb : base M b ε ≤ κ * (6 * M + 1 + b))
    {V : View (kn H)} {w : Sym2 (Fin ((2 * M + 3) * J)) → ℝ} (hw : Admits (kn H) V w) :
    base M b ε ≤ optW (kn H) w := by
  refine le_optW (K := kn H) fun T hT => ?_
  obtain ⟨F, h1, h2, h3⟩ := tour_core H hT
  refine (base_le H.hM H.hε H.hκ hb h2 h3 H.hκ1).trans ?_
  rw [← h1]
  refine core_le (admits_nonneg hw) (fun x y h h' => ?_) hT.2.2.1
  have := (hw s(x, y) h).1
  rwa [lo_out H h'] at this

/-- The optimum for the true weights. -/
theorem opt_true_le (H : Fit M b J κ ε η θ) : optW (kn H) (ins H).w ≤ base M b ε + dust M J η := by
  have hch : (List.range' 0 (2 * M + 3)).IsChain (Edge M) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_range'] at hi
    simp only [List.getElem_range']
    unfold Edge; omega
  have h0 : List.range' 0 (2 * M + 3) = 0 :: List.range' 1 (2 * M + 2) := List.range'_succ ..
  have hl : (List.range' 0 (2 * M + 3)).getLast? = some (2 * M + 2) := by
    rw [List.range'_concat, List.getLast?_concat]; simp
  obtain ⟨T, hT, h⟩ := along H H.J0 (Q := List.range' 1 (2 * M + 2)) ⟨h0 ▸ hch, h0 ▸ hl⟩
    (fun x hx => by rw [← h0, List.mem_range'_1]; omega) (by simp)
  have h1 := h (ins H).w (fun x y _ h' => (w_in H h').le)
  refine (optW_le (admits_nonneg (admits_true (ins H) [])) hT).trans (h1.trans ?_)
  rw [← h0]
  have h2 := line_sum (b := b) (ε := ε) H.hM (2 * M) 0 (by omega)
  have h3 : stepSum (fun i i' => (ins H).w s(nd H.J0 i 0, nd H.J0 i' 0)) (List.range' 0 (2 * M + 3)) =
      stepSum (wt M b ε) (List.range' 0 (2 * M + 3)) := by
    refine stepSum_congr _ fun x y hs => ?_
    have e := hs.rel hch
    have h4 := edge_lt e
    have e1 := cl_nd' H.J0 h4.1 0
    have e2 := cl_nd' H.J0 h4.2 0
    refine (w_out H (by rw [e1, e2]; exact edge_ne e)).trans ?_
    rw [e1, e2]
  rw [h3, h2]
  unfold base
  push_cast
  linarith

open Classical in
/-- **The weights of the adversary** against a plan that does not use lane `j`, after the walk `h`: revealed weights are
the true ones; of the others, lane `j` is cheap and all other lanes are dear. -/
noncomputable def adv (M b J : ℕ) (κ ε η θ : ℝ) (h : List (Fin ((2 * M + 3) * J))) (j : ℕ) :
    Sym2 (Fin ((2 * M + 3) * J)) → ℝ :=
  Sym2.lift ⟨fun x y => if cl x = cl y then η else if x ∈ h ∨ y ∈ h then wt M b ε (cl x) (cl y)
      else if ln x = j ∧ ln y = j then low M b κ ε (cl x) (cl y) else high M b ε θ (cl x) (cl y), fun x y => by
    dsimp only
    rw [wt_symm (cl y), low_symm (cl y), high_symm (cl y)]
    exact if_congr eq_comm rfl (if_congr or_comm rfl (if_congr and_comm rfl rfl))⟩

open Classical in
theorem adv_apply (h : List (Fin ((2 * M + 3) * J))) (j : ℕ) (x y : Fin ((2 * M + 3) * J)) :
    adv M b J κ ε η θ h j s(x, y) = if cl x = cl y then η else if x ∈ h ∨ y ∈ h then wt M b ε (cl x) (cl y)
      else if ln x = j ∧ ln y = j then low M b κ ε (cl x) (cl y) else high M b ε θ (cl x) (cl y) := rfl

theorem adv_admits (H : Fit M b J κ ε η θ) (h : List (Fin ((2 * M + 3) * J))) (j : ℕ) :
    Admits (kn H) (view (ins H) h) (adv M b J κ ε η θ h j) := by
  classical
  intro e he
  induction e with
  | h x y =>
    show (kn H).lo s(x, y) ≤ _ ∧ _ ≤ (kn H).hi s(x, y) ∧ _
    rw [adv_apply]
    have hrev : ∀ r, (view (ins H) h).revealed s(x, y) = some r →
        (x ∈ h ∨ y ∈ h) ∧ r = (ins H).w s(x, y) := by
      intro r hr
      unfold view revealed at hr
      dsimp only at hr
      split_ifs at hr with h1
      obtain ⟨z, hz, h2⟩ := h1
      refine ⟨?_, (Option.some.inj hr).symm⟩
      rcases Sym2.mem_iff.1 h2 with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    by_cases hc : cl x = cl y
    · rw [lo_in H hc, hi_in H hc, ite_eq_left hc]
      refine ⟨le_rfl, le_rfl, fun r hr => ?_⟩
      rw [(hrev r hr).2, w_in H hc]
    · have hB := H.bounds (prod_edge he hc).2
      rw [lo_out H hc, hi_out H hc, ite_eq_right hc]
      by_cases h1 : x ∈ h ∨ y ∈ h
      · rw [ite_eq_left h1]
        refine ⟨hB.2.1, hB.2.2.1, fun r hr => ?_⟩
        rw [(hrev r hr).2, w_out H hc]
      · rw [ite_eq_right h1]
        refine ⟨?_, ?_, fun r hr => absurd (hrev r hr).1 h1⟩ <;> split_ifs
        · exact le_rfl
        · exact hB.2.1.trans hB.2.2.1
        · exact hB.2.1.trans hB.2.2.1
        · exact le_rfl

/-- The offline walk against these weights: over the even nodes and back over the odd ones, in lane `j`. -/
theorem adv_opt (H : Fit M b J κ ε η θ) {h : List (Fin ((2 * M + 3) * J))} {m j : ℕ} (hm : m ≤ M) (hj : j < J)
    (hh : ∀ v ∈ h, ∃ i ≤ m, cl v = p M i) :
    optW (kn H) (adv M b J κ ε η θ h j) ≤
      κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (m + 2) + dust M J η := by
  classical
  obtain ⟨Q, hQ, h1, h2, h3⟩ := rest_walk (M := M)
  obtain ⟨T, hT, h4⟩ := along H hj h1 h2 h3
  have h5 := h4 (adv M b J κ ε η θ h j) (fun x y _ hc => by rw [adv_apply, ite_eq_left hc])
  refine (optW_le (admits_nonneg (adv_admits H h j)) hT).trans (h5.trans (add_le_add_left ?_ _))
  rw [← hQ]
  have hκ1 := H.hκ1
  have hε1 := H.hε1
  have hε := H.hε
  have hκ := H.hκ
  have key := telescope (M := M) (f := fun i i' => adv M b J κ ε η θ h j s(nd H.J0 i j, nd H.J0 i' j))
    (B := fun i => κ * left M b ε i + 2 * (1 - κ) * ((m + 1 - i : ℕ) : ℝ) + if i ≤ M then 2 * (1 - κ) else 0)
    (fun i hi => by
      have e := p_edge (M := M) hi
      have hlt := edge_lt e
      have e1 := cl_nd' H.J0 hlt.1 j
      have e2 := cl_nd' H.J0 hlt.2 j
      have hB := H.bounds e
      have hs := (step_p (b := b) (κ := κ) (ε := ε) H.hM hi).1
      obtain ⟨-, k2, k3⟩ := path_kind H.hM hi
      rw [adv_apply, e1, e2, ite_eq_right (edge_ne e)]
      have hstep2 : i ≤ M → wt M b ε (p M i) (p M (i + 1)) ≤ 2 := by
        intro hiM
        rw [hs]
        unfold left
        rcases Nat.lt_or_ge i M with h | h
        · rw [ite_eq_left hiM, ite_eq_left (by omega)]; push_cast; linarith
        · obtain rfl : i = M := by omega
          rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; linarith
      by_cases him : i ≤ m
      · have h6 : (if nd H.J0 (p M i) j ∈ h ∨ nd H.J0 (p M (i + 1)) j ∈ h then wt M b ε (p M i) (p M (i + 1))
            else if ln (nd (M := M) H.J0 (p M i) j) = j ∧ ln (nd (M := M) H.J0 (p M (i + 1)) j) = j then
              low M b κ ε (p M i) (p M (i + 1)) else high M b ε θ (p M i) (p M (i + 1))) ≤
              wt M b ε (p M i) (p M (i + 1)) := by
          rw [ln_nd, ln_nd, Nat.mod_eq_of_lt hj, ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ j = j)]
          split_ifs
          · exact le_rfl
          · exact hB.2.1
        refine h6.trans ?_
        have h7 := hstep2 (by omega)
        have h8 : ((m + 1 - i : ℕ) : ℝ) = ((m + 1 - (i + 1) : ℕ) : ℝ) + 1 := by
          rw [show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega]; push_cast; ring
        have h9 : (0 : ℝ) ≤ (if i ≤ M then 2 * (1 - κ) else 0) - (if i + 1 ≤ M then 2 * (1 - κ) else 0) := by
          rw [ite_eq_left (by omega)]; split_ifs <;> linarith
        have h10 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 - κ)
        rw [h8, hs] at *
        linarith
      · have hnot : ∀ i', m < i' → i' ≤ 2 * M + 2 → nd H.J0 (p M i') j ∉ h := by
          intro i' h6 h7 h8
          obtain ⟨i'', h9, h10⟩ := hh _ h8
          have h11 : p M i' < 2 * M + 3 := p_lt M i'
          rw [cl_nd' _ h11] at h10
          have := p_inj h7 (by omega) h10
          omega
        rw [ite_eq_right (not_or.2 ⟨hnot i (by omega) (by omega), hnot (i + 1) (by omega) (by omega)⟩),
          ln_nd, ln_nd, Nat.mod_eq_of_lt hj, ite_eq_left (⟨rfl, rfl⟩ : j = j ∧ j = j)]
        rw [show m + 1 - i = 0 by omega, show m + 1 - (i + 1) = 0 by omega]
        unfold low
        rw [k2, k3]
        by_cases hiM : i = M
        · subst hiM
          have h7 := hstep2 le_rfl
          have h10 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 - κ)
          rw [ite_eq_left (Or.inl (ite_eq_left rfl)), ite_eq_left le_rfl, ite_eq_right (by omega)]
          rw [hs] at *
          linarith
        · have h9 : (0 : ℝ) ≤ (if i ≤ M then 2 * (1 - κ) else 0) - (if i + 1 ≤ M then 2 * (1 - κ) else 0) := by
            split_ifs <;> first | (exfalso; omega) | linarith
          rw [ite_eq_right (by rw [ite_eq_right hiM]; omega), hs]
          linarith) (2 * M + 2) 0 (by omega)
  refine key.trans (le_of_eq ?_)
  rw [left_end, left_zero, ite_eq_left (Nat.zero_le _), ite_eq_right (by omega),
    show m + 1 - (2 * M + 2) = 0 by omega, Nat.sub_zero]
  push_cast
  ring

/-- **Plans are forced**: if the robot has followed the walk over the even nodes and back over the odd ones, cluster by
cluster, then every plan with worst ratio at most `ρ` is this walk as well. -/
theorem plan_forced (H : Fit M b J κ ε η θ) (hρ : 0 ≤ ρ) (hq : 1 ≤ q) (hq2 : q ≤ 2) (hqθ : q ≤ θ)
    (hP1 : ρ * (base M b ε + dust M J η) < 6 * M + b + 1 + 2 * ε)
    (hP2 : ∀ k : ℕ, k ≤ M → ρ * (κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (k + 2) + dust M J η) <
      6 * k - 3 + q * (2 * M - 1 - 2 * k) + θ * (b + 4))
    {h F' T : List (Fin ((2 * M + 3) * J))} (hT : IsTour (kn H) T) (hpre : T = h ++ F') (hne : h ≠ []) {m : ℕ}
    (hcore : core cl h = (List.range (m + 1)).map (p M))
    (hw : ∀ w, Admits (kn H) (view (ins H) h) w → walkWeight w T ≤ ρ * optW (kn H) w) :
    core cl T = rest M 0 := by
  classical
  have hM := H.hM
  have hε := H.hε
  have hε1 := H.hε1
  obtain ⟨F, h1, h2, h3⟩ := tour_core H hT
  obtain ⟨r, hr⟩ := core_append (c := cl) F' h hne
  rw [← hpre, hcore] at hr
  have htrue : stepSum (wt M b ε) (0 :: F) < 6 * M + b + 1 + 2 * ε := by
    have h4 := hw _ (admits_true (ins H) h)
    have h5 := mul_le_mul_of_nonneg_left (opt_true_le H) hρ
    have h6 := core_le (admits_nonneg (admits_true (ins H) h)) (f := wt M b ε)
      (fun x y _ h' => (w_out H h').ge) hT.2.2.1
    rw [h1] at h6
    linarith
  by_cases hB : stepSum (isB M) (0 :: F) = 0
  · rw [h1]; exact path_of_cheap hM hε hε1 h2 h3 htrue hB
  exfalso
  rw [h1] at hr
  have heven : ∀ n ≤ M, ∀ x ∈ (List.range (n + 1)).map (p M), x % 2 = 0 ∧ x ≤ 2 * n := by
    intro n hn x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    unfold p; rw [ite_eq_left (by omega)]; omega
  rcases Nat.lt_or_ge M m with hm | hm
  · -- the robot has been at `2M+1`
    have hsplit : ∀ n, ∃ r', (List.range (M + 1 + n + 1)).map (p M) =
        (List.range (M + 1)).map (p M) ++ (2 * M + 1) :: r' := by
      intro n
      induction n with
      | zero =>
        refine ⟨[], ?_⟩
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 2
        unfold p; split_ifs <;> omega
      | succ n ih =>
        obtain ⟨r', hr'⟩ := ih
        refine ⟨r' ++ [p M (M + 1 + (n + 1))], ?_⟩
        rw [show M + 1 + (n + 1) + 1 = (M + 1 + n + 1) + 1 by omega, List.range_succ, List.map_append, hr',
          List.map_singleton]
        simp [Nat.add_assoc]
    obtain ⟨r', hr'⟩ := hsplit (m - (M + 1))
    rw [show M + 1 + (m - (M + 1)) + 1 = m + 1 by omega] at hr'
    rw [hr', List.append_assoc, List.cons_append] at hr
    have := back_dear (b := b) hM hε h2 hr (heven M le_rfl) (h3 1 (by omega)) hB
    linarith
  · -- the robot is on its way out
    have hhV : ∀ v ∈ h, ∃ i ≤ m, cl v = p M i := by
      intro v hv
      have h4 : cl v ∈ core cl h := (core_mem h).2 ⟨v, hv, rfl⟩
      rw [hcore] at h4
      obtain ⟨i, hi, h5⟩ := List.mem_map.1 h4
      exact ⟨i, by rw [List.mem_range] at hi; omega, h5.symm⟩
    have hhV' : ∀ v ∈ h, cl v ≤ 2 * m := by
      intro v hv
      obtain ⟨i, hi, h4⟩ := hhV v hv
      rw [h4]; unfold p; rw [ite_eq_left (by omega)]; omega
    -- a lane that the plan does not use
    obtain ⟨S, hS, hch⟩ := core_labels (c := cl) ln T (by rw [hpre]; simp [hne]) hT.2.2.1
    have hlen := length_le_sum (fun x y e => (H.bounds e).2.2.2.2) _ h2.1
    rw [h1] at hS
    have hSJ : S.card < J := by
      have h4 : ((0 :: F).length : ℝ) < (6 * M + b + 3 : ℕ) := by push_cast; linarith
      have h5 : (0 :: F).length < 6 * M + b + 3 := by exact_mod_cast h4
      have := H.hJ
      omega
    obtain ⟨j, hj, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.range J)
      (by rwa [Finset.card_range])
    rw [Finset.mem_range] at hj
    have h4 := hw _ (adv_admits H h j)
    have h5 := mul_le_mul_of_nonneg_left (adv_opt H hm hj hhV) hρ
    have h6 := hP2 m hm
    have hr2 : 0 :: F = (List.range m).map (p M) ++ 2 * m :: r := by
      have hpm : p M m = 2 * m := by unfold p; rw [ite_eq_left hm]
      rw [hr, List.range_succ, List.map_append, List.map_singleton, List.append_assoc, hpm]
      rfl
    have hnot : ∀ x, (x % 2 = 1 ∨ 2 * m < x) → x ≤ 2 * M + 2 → x ∈ r := by
      intro x hx hx2
      have h7 := h3 x hx2
      rw [hr, List.mem_append] at h7
      rcases h7 with h7 | h7
      · have := heven m hm x h7; omega
      · exact h7
    have h7 := out_dear (b := b) hM hm hq hq2 (mul_nonneg (by linarith [H.hθ]) (by positivity) : 0 ≤ θ * ((b : ℝ) + 4))
      h2 hr2 (hnot 1 (by omega) (by omega)) (fun x hx hx2 => hnot x (by omega) (by omega)) hB
    have h8 : stepSum (dear M b m q (θ * (b + 4))) (core cl T) ≤ walkWeight (adv M b J κ ε η θ h j) T := by
      refine core_sum (R := fun x y => (prod M J).Adj x y ∧ (cl x ≠ cl y → ln x ∈ S))
        (fun x y hxy => admits_nonneg (adv_admits H h j) s(x, y) hxy.1) (fun x y hxy hc => ?_) T hch
      have e := (prod_edge hxy.1 hc).2
      have hl : ¬ (ln x = j ∧ ln y = j) := fun h' => hjS (h'.1 ▸ hxy.2 hc)
      rw [adv_apply, ite_eq_right hc, ite_eq_right hl]
      have hθ0 := H.hθ
      have hq3 : q ≤ θ * (1 + 2 * ε) := by nlinarith
      have hq4 : 1 ≤ θ * (1 + 2 * ε) := by linarith
      have hvis : (x ∈ h ∨ y ∈ h) → cl x ≤ 2 * m ∨ cl y ≤ 2 * m := by
        rintro (h' | h')
        · exact Or.inl (hhV' x h')
        · exact Or.inr (hhV' y h')
      unfold dear
      rcases kinds (b := b) (κ := κ) (ε := ε) (θ := θ) hM e with h | h | h | h | h
      · obtain ⟨-, -, g3, g4, g5, g6, -, g8⟩ := h
        rw [g3, g4, g5, g6, g8, ite_eq_right (by omega), ite_eq_left rfl]
        split_ifs with a1 a2 a2
        · have := hvis a2; omega
        · exact hq3
        · linarith
        · exact hq4
      · obtain ⟨-, -, g3, g4, g5, g6, -, g8⟩ := h
        rw [g3, g4, g5, g6, g8, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_self]
        linarith
      · obtain ⟨-, g2, g3, g4, -, g6, -, g8⟩ := h
        rw [g2, g3, g4, g6, g8, ite_eq_right (by omega), ite_eq_right (by omega), ite_self]
        norm_num
      · obtain ⟨-, g2, g3, g4, -, g6, -, g8⟩ := h
        rw [g2, g3, g4, g6, g8, ite_eq_right (by omega), ite_eq_right (by omega), ite_self]
        push_cast; linarith
      · obtain ⟨g1, -, g3, -, -, g6, -, g8⟩ := h
        rw [g3, g6, g8, ite_eq_left rfl, ite_eq_right (fun h' => by have := hvis h'; omega)]
    rw [h1] at h8
    linarith

theorem run_head (A : Algorithm) (I : Instance) : ∀ k, (run A I k).head? = some I.known.s
  | 0 => rfl
  | k + 1 => by
    have ih := run_head A I k
    simp only [run]
    split_ifs
    · rw [List.head?_append, ih]; rfl
    · exact ih

/-- **What every least-worst-ratio rule pays on the instance.** -/
theorem ins_ratio (H : Fit M b J κ ε η θ) (hρ : 0 ≤ ρ) (hq : 1 ≤ q) (hq2 : q ≤ 2) (hqθ : q ≤ θ)
    (hb : base M b ε ≤ κ * (6 * M + 1 + b)) (hP0 : 6 * M + b + 1 + ε + dust M J η ≤ ρ * base M b ε)
    (hP1 : ρ * (base M b ε + dust M J η) < 6 * M + b + 1 + 2 * ε)
    (hP2 : ∀ k : ℕ, k ≤ M → ρ * (κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (k + 2) + dust M J η) <
      6 * k - 3 + q * (2 * M - 1 - 2 * k) + θ * (b + 4))
    {A : Algorithm} (hA : LeastWorst A) :
    Solves A (ins H) ∧ (6 * M + b + 1 + ε) / (base M b ε + dust M J η) ≤ ratio A (ins H) := by
  classical
  have hM := H.hM
  have hbase : 0 < base M b ε := by
    have := H.hε
    unfold base; positivity
  -- the plan at the start
  have hex : ∃ F, Completes (ins H).known [(ins H).known.s] F ∧
      Within (ins H).known (view (ins H) [(ins H).known.s]) F ρ := by
    obtain ⟨Q, hQ, h1, h2, h3⟩ := rest_walk (M := M)
    obtain ⟨T, hT, h4⟩ := along H H.J0 h1 h2 h3
    refine ⟨T, ⟨by rw [hT.1]; rfl, hT.2.1, hT.2.2.1, fun v => Or.inr (hT.2.2.2 v)⟩, fun w hw => ?_⟩
    have h5 := h4 w (fun x y hxy hc => by
      have := (hw s(x, y) hxy).2.1
      rwa [hi_in H hc] at this)
    have h6 : stepSum (fun i i' => w s(nd H.J0 i 0, nd H.J0 i' 0)) (0 :: Q) ≤ stepSum (wt M b ε) (0 :: Q) := by
      rw [← hQ]
      have h7 := telescope (M := M) (f := fun i i' => w s(nd H.J0 i 0, nd H.J0 i' 0)) (B := left M b ε)
        (fun i hi => by
          have e := p_edge (M := M) hi
          have hlt := edge_lt e
          have e1 := cl_nd' H.J0 hlt.1 0
          have e2 := cl_nd' H.J0 hlt.2 0
          have hadj : (prod M J).Adj (nd H.J0 (p M i) 0) (nd H.J0 (p M (i + 1)) 0) :=
            Or.inr ⟨by rw [ln_nd, ln_nd], by rw [e1, e2]; exact e⟩
          have h8 := (hw s(nd H.J0 (p M i) 0, nd H.J0 (p M (i + 1)) 0) hadj).2.1
          obtain ⟨k1, k2, -⟩ := path_kind H.hM hi
          rw [hi_out H (by rw [e1, e2]; exact edge_ne e), e1, e2] at h8
          unfold high at h8
          rw [k1, k2, ite_eq_right (by omega), (step_p (κ := κ) hM hi).1] at h8
          exact h8) (2 * M + 2) 0 (by omega)
      rw [path_weight hM]
      rw [left_end, left_zero] at h7
      linarith
    rw [← hQ, path_weight hM] at h6
    have h9 := mul_le_mul_of_nonneg_left (opt_ge H hb hw) hρ
    show walkWeight w [(ins H).known.s] + _ ≤ _
    simp only [walkWeight]
    rw [← hQ] at h5
    linarith
  -- the walk over the clusters
  have key : ∀ k, (∀ i < k, ¬ Done (ins H).known (run A (ins H) i)) →
      ∃ m, core cl (run A (ins H) k) = (List.range (m + 1)).map (p M) ∧ m ≤ 2 * M + 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_, by omega⟩
      show [cl (nd (M := M) H.J0 0 0)] = _
      rw [cl_nd' _ (by omega)]
      simp [p]
    | succ k ih =>
      intro hk
      obtain ⟨m, hm, -⟩ := ih fun i hi => hk i (by omega)
      obtain ⟨-, hchain, hplan⟩ := keeps_within hA hex k fun i hi => hk i (by omega)
      obtain ⟨x, u, F, g1, g2, g3, g4, g5, -⟩ := follow hA (hk k (by omega)) hplan
      have hne := run_ne_nil A (ins H) k
      have hT : IsTour (kn H) (run A (ins H) k ++ u :: F) := by
        refine ⟨?_, ?_, ?_, fun v => ?_⟩
        · rw [List.head?_append, run_head]; rfl
        · rw [getLast?_split]; exact g5.last
        · rw [List.isChain_append]
          refine ⟨hchain, g5.chain, fun a ha c hc => ?_⟩
          rw [g1] at ha
          obtain rfl := Option.some.inj ha
          obtain rfl := Option.some.inj hc
          exact (List.isChain_cons_cons.1 g3.chain).1
        · rw [List.mem_append]
          rcases g3.cover v with h | h
          · exact Or.inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl (List.mem_of_getLast? g1)
            · exact Or.inr h
      have hforced := plan_forced H hρ hq hq2 hqθ hP1 hP2 hT rfl hne hm (fun w hw => by
        have h1 := g4 w hw
        refine le_trans (le_of_eq ?_) h1
        show _ = walkWeight w (run A (ins H) k) + _
        rw [walkWeight_eq, stepSum_append _ rfl _ g1, ← walkWeight_eq w (run A (ins H) k), ← walkWeight_eq w (u :: F)]
        rfl)
      have hsplit : run A (ins H) k ++ u :: F = run A (ins H) (k + 1) ++ F := by rw [g2]; simp
      rw [hsplit] at hforced
      obtain ⟨r, hr⟩ := core_append (c := cl) F (run A (ins H) (k + 1)) (run_ne_nil A (ins H) (k + 1))
      have hpre : core cl (run A (ins H) (k + 1)) <+: (List.range (2 * M + 3)).map (p M) := by
        rw [← rest_zero, ← hforced, hr]; exact List.prefix_append _ _
      have hpos : core cl (run A (ins H) (k + 1)) ≠ [] := by
        rw [g2]
        intro h0
        have h1 := (core_mem (c := cl) (x := cl u) (run A (ins H) k ++ [u])).2 ⟨u, by simp, rfl⟩
        rw [h0] at h1
        simp at h1
      have hlen := hpre.length_le
      rw [List.length_map, List.length_range] at hlen
      have hlen0 := List.length_pos_of_ne_nil hpos
      refine ⟨(core cl (run A (ins H) (k + 1))).length - 1, ?_, by omega⟩
      have h1 := List.prefix_iff_eq_take.1 hpre
      rw [← List.map_take, List.take_range] at h1
      rw [Nat.sub_add_cancel hlen0]
      rw [Nat.min_eq_left hlen] at h1
      exact h1
  have hs := (explores hA hex).1
  have hs' : ∃ k, Done (ins H).known (run A (ins H) k) := hs
  refine ⟨hs, ?_⟩
  have hopt : 0 < optW (kn H) (ins H).w := hbase.trans_le (opt_ge H hb (admits_true (ins H) []))
  have hD0 : base M b ε + dust M J η > 0 := hopt.trans_le (opt_true_le H)
  unfold ratio travelled
  rw [dite_eq_left hs', opt_eq]
  have hd := Nat.find_spec hs'
  have hmin : ∀ i < Nat.find hs', ¬ Done (ins H).known (run A (ins H) i) := fun i hi => Nat.find_min hs' hi
  obtain ⟨m, hm, hm2⟩ := key _ hmin
  obtain ⟨-, hchain, -⟩ := keeps_within hA hex _ hmin
  have hm3 : m = 2 * M + 2 := by
    have h1 : 2 * M + 2 ∈ core cl (run A (ins H) (Nat.find hs')) :=
      (core_mem _).2 ⟨nd H.J0 (2 * M + 2) 0, hd.2 _, cl_nd' _ (by omega) _⟩
    rw [hm] at h1
    obtain ⟨i, hi, h2⟩ := List.mem_map.1 h1
    rw [List.mem_range] at hi
    have h3 : i = 2 * M + 2 := p_inj (by omega) le_rfl (h2.trans (by unfold p; split_ifs <;> omega))
    omega
  subst hm3
  rw [← rest_zero] at hm
  have h1 := core_le (admits_nonneg (admits_true (ins H) [])) (f := wt M b ε)
    (fun x y _ h' => (w_out H h').ge) hchain
  rw [hm, path_weight hM] at h1
  have h0 : (0 : ℝ) ≤ 6 * M + b + 1 + ε := by have := H.hε; positivity
  exact div_le_div₀ (h0.trans h1) h1 hopt (opt_true_le H)

end inst

/-! ## The result -/

/-- The arithmetic of the way out: against the adversary a plan over the edge `2M+1, t` has a ratio above `ρ`. -/
theorem slack {θ q κ ε M b L s ρ D k : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hτ0 : 0 < θ - q) (hqκ : q * κ = 1)
    (hκ2 : 1 / 2 ≤ κ) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hετ : ε ≤ (θ - q) / 32) (hτM : 40 < (θ - q) * (M - 40))
    (hb2 : (6 * κ - 2 - 4 * ε) * M - 5 - ε + κ - (1 - κ) ≤ b * (1 - κ))
    (hL : 2 * M + b + 5 ≤ L) (hs0 : 0 ≤ s) (hsL : s * L = 1) (hρκ : ρ * κ ≤ 1 + 2 * s) (hρ3 : ρ ≤ 3) (hD0 : 0 ≤ D)
    (hD : D ≤ 1 / 8) (hb0 : 0 ≤ b) (hk0 : 0 ≤ k) (hkM : k ≤ M) :
    ρ * (κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (k + 2) + D) <
      6 * k - 3 + q * (2 * M - 1 - 2 * k) + θ * (b + 4) := by
  have hM0 : 0 ≤ M := hk0.trans hkM
  have hεM : 0 ≤ ε * M := mul_nonneg hε0 hM0
  -- the three parts of the left side
  have a1 : ρ * κ * (6 * M + b + 1 + ε) ≤ 6 * M + b + 1 + ε + 6 := by
    have h1 : 6 * M + b + 1 + ε ≤ 3 * L := by linarith
    have h2 := mul_le_mul_of_nonneg_right hρκ (by positivity : 0 ≤ 6 * M + b + 1 + ε)
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * s)
    linarith
  have a2 : ρ * (1 - κ) * (2 * (k + 2)) ≤ (q - 1) * (2 * (k + 2)) + 2 := by
    have h1 : ρ * (1 - κ) ≤ (q - 1) + 2 * s := by
      have h2 : ρ * (1 - κ) = (q - 1) * (ρ * κ) := by linear_combination (-ρ) * hqκ
      have h3 := mul_le_mul_of_nonneg_left hρκ (by linarith : 0 ≤ q - 1)
      have h4 := mul_nonneg (by linarith : 0 ≤ 2 - q) hs0
      rw [h2]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (k + 2))
    have h3 : 2 * (k + 2) ≤ L := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * s)
    linarith
  have a3 : ρ * D ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hρ3 hD0
    linarith
  -- the length `b` against `q` and `M`
  have c1 : (6 - 2 * q) * M - 8 * (ε * M) - 16 ≤ (q - 1) * b := by
    have h1 := mul_le_mul_of_nonneg_left hb2 (by linarith : 0 ≤ q)
    have h2 : q * (b * (1 - κ)) = (q - 1) * b := by linear_combination (-b) * hqκ
    have h3 : q * ((6 * κ - 2 - 4 * ε) * M - 5 - ε + κ - (1 - κ)) =
        (6 - 2 * q) * M - 4 * q * (ε * M) - q * (6 + ε) + 2 := by linear_combination (6 * M + 2) * hqκ
    have h5 := mul_nonneg (by linarith : 0 ≤ 2 - q) hεM
    have h6 : q * (6 + ε) ≤ 2 * (6 + ε) := mul_le_mul_of_nonneg_right hq2 (by linarith)
    rw [h2, h3] at h1
    linarith
  have c2 : M - 16 ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - κ ≤ 1 / 2) hb0
    have h2 : (1 - 4 * ε) * M ≤ (6 * κ - 2 - 4 * ε) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    have h3 : ε * M ≤ 1 / 8 * M := mul_le_mul_of_nonneg_right hε8 hM0
    linarith
  have c3 := mul_le_mul_of_nonneg_left c2 hτ0.le
  have c4 : ε * M ≤ (θ - q) / 32 * M := mul_le_mul_of_nonneg_right hετ hM0
  have c5 := mul_nonneg (by linarith : 0 ≤ 2 - q) hk0
  have e2 : ρ * (κ * (6 * M + b + 1 + ε) + 2 * (1 - κ) * (k + 2) + D) =
      ρ * κ * (6 * M + b + 1 + ε) + ρ * (1 - κ) * (2 * (k + 2)) + ρ * D := by ring
  rw [e2]
  linarith

/-- **One instance against all least-worst-ratio rules.**  For every `θ > 1` and `δ > 0` there is an instance with `ϑ = θ`
that every least-worst-ratio rule explores with ratio at least `min(θ, 2) - δ`. -/
theorem exists_instance {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ) :
    ∃ I : Instance, I.known.vartheta = θ ∧
      ∀ A, LeastWorst A → Solves A I ∧ min θ 2 - δ ≤ ratio A I := by
  set m₀ := min θ 2 with hm₀
  have hm1 : 1 < m₀ := lt_min hθ one_lt_two
  have hm2 : m₀ ≤ 2 := min_le_right _ _
  have hmθ : m₀ ≤ θ := min_le_left _ _
  set c := min (δ / 2) ((m₀ - 1) / 2) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hc1 : c ≤ δ / 2 := min_le_left _ _
  have hc2 : c ≤ (m₀ - 1) / 2 := min_le_right _ _
  set q := m₀ - c with hq
  have hq1 : 1 < q := by linarith
  have hq2 : q < 2 := by linarith
  set τ := θ - q with hτ
  have hτ0 : 0 < τ := by linarith
  set κ := 1 / q with hκ
  have hqκ : q * κ = 1 := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by nlinarith
  have hκ2 : 1 / 2 < κ := by nlinarith
  set ε := min ((2 * κ - 1) / 2) (min (τ / 32) (1 / 8)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hεκ : ε ≤ (2 * κ - 1) / 2 := min_le_left _ _
  have hετ : ε ≤ τ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hMgt⟩ := exists_nat_gt (40 / τ + 40)
  have h40 : 0 < 40 / τ := by positivity
  have hM20 : (40 : ℝ) < M := by linarith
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
  refine ⟨ins H, ins_vartheta H, fun A hA => ⟨(hfin A hA).1, le_trans ?_ (hfin A hA).2⟩⟩
  rw [hdust, le_div_iff₀ (by linarith)]
  have h1 : q * L ≤ 6 * M + b + 1 := by
    have h2 := mul_le_mul_of_nonneg_left hP3 (by linarith : 0 ≤ q)
    have h3 : q * (κ * (6 * M + 1 + b)) = 6 * M + 1 + b := by rw [← mul_assoc, hqκ, one_mul]
    linarith
  have h2 : m₀ - δ ≤ q - δ / 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ L + D)
  have h4 : q * D ≤ 2 * D := mul_le_mul_of_nonneg_right hq2.le hD0.le
  have h5 : δ / 2 * 5 ≤ δ / 2 * (L + D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **No least-worst-ratio rule has a ratio below `min(ϑ, 2)`**: if its ratio is at most `r` on all instances with
`ϑ = θ`, then `r ≥ min(θ, 2)`. -/
theorem leastWorst_bound {A : Algorithm} (hA : LeastWorst A) {θ r : ℝ} (hθ : 1 < θ)
    (h : ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ r) : min θ 2 ≤ r := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨I, h1, h2⟩ := exists_instance hθ hδ
  linarith [(h2 A hA).2, h I h1]

/-- **For `1 < θ ≤ 2` the worst ratio of a least-worst-ratio rule is exactly `θ`**: it never exceeds `θ`, and no smaller
bound holds. -/
theorem leastWorst_exact {A : Algorithm} (hA : LeastWorst A) {θ : ℝ} (hθ : 1 < θ) (hθ2 : θ ≤ 2) :
    IsLeast {r : ℝ | ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ r} θ :=
  ⟨fun I hI => hI ▸ (ratio_le_vartheta hA I).2, fun r hr => by
    have := leastWorst_bound hA hθ hr
    rwa [min_eq_left hθ2] at this⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesRatio
