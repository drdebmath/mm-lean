module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensSmallGraphs
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeGraphs

@[expose] public section

/-!
# Black hole search, `tokens`: the upper row of [Balamohan2016Tokens] over the generated model

Hub task 6146.  The variant `tokens` (asynchronous agents that know `n`, tokens instead of
whiteboards, simple 2-connected graphs, the covering goal, cost = moves), model
`Models.model_tokens`; readings and deviations are those of the accepted audit, hub task 840.

| source | Lean name | status |
|---|---|---|
| row `Balamohan2016Tokens_tokens_1` (from [Balamohan2016Tokens] Thm 4, p. 179): `Δ + 2` agents, `O(mn)` moves | `class_cost`, `obligation_Balamohan2016Tokens_tokens_1` | PROVED (by another protocol than the paper's) |
| [Balamohan2016Tokens] Thm 4 (p. 179) with its budget of 3 tokens, and its protocol | -- | NOT STATED (the row has no token budget) |
| (for [Balamohan2016Tokens] Thm 3, p. 175) the class of the time lower bound has a solver, `d ≥ 4` | `class_met` | PROVED (lemma, no row) |
| [Balamohan2016Tokens] Thm 3 (p. 175); row `lb_Balamohan2016Tokens_tokens_1` | -- | not in this file: `Rows/TokensLower.lean` (hub task 6194) |

**The upper bound.**  The printed protocol stops by counting the edges ("As both n and m are known",
p. 179), and `m` is not known to the agents of the model (audit of hub task 840), so another
protocol is used, with `d + 2` agents and a number of tokens per agent that depends on the class `d`,
not the paper's 3 tokens.  The agents know `n`: up to a size `F(d)` they play Ignorance-R with
tokens (`Lemmas/TokensSmallGraphs.lean`, hub task 6154), beyond it a token exploration led by a
secretary at the home base (`Lemmas/TokensLargeGraphs.lean`, hub task 6155).  This file proves the
reduction (`class_cost`), with `n ≤ m` on simple 2-connected graphs (`size_le_edges`).

**Declared deviations (audit of hub task 840).**  The goal is a covering walk, not a map; the
agents have identifiers and know `n` and the port bound; every agent carries the algorithm's
constant number of tokens, counted at the nodes.  The model's agents are at least as strong as the
paper's except that `m` is not known to them.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RowsTokens

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The upper bound -/

/-- Every node of a simple 2-connected graph has at least two ports. -/
private lemma two_le_degree (w : GraphInst) (x : Fin w.n) : 2 ≤ w.G.degree x := by
  have hcard : 3 ≤ w.n := by simpa using w.twoConnected.1
  -- away from any node `z ≠ x`, some port of `x` leads to a node other than `z`
  have hstep : ∀ z, x ≠ z → ∃ p : Fin w.D, p.val < w.G.degree x ∧ w.G.nbr x p ≠ z := by
    intro z hxz
    obtain ⟨y, hy⟩ : ∃ y : Fin w.n, y ∉ ({x, z} : Finset (Fin w.n)) := by
      by_contra hall
      push Not at hall
      have h1 : (Finset.univ : Finset (Fin w.n)) ⊆ {x, z} := fun y _ => hall y
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_le_two (a := x) (b := z)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rcases Relation.ReflTransGen.cases_head (w.twoConnected.2 z x y hxz hy.2) with h | ⟨c, hc, -⟩
    · exact absurd h.symm hy.1
    · obtain ⟨-, hcz, p, hp, hpc⟩ := hc
      exact ⟨p, hp, hpc ▸ hcz⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z : Fin w.n, x ≠ z :=
    have : Nontrivial (Fin w.n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    (exists_ne x).imp fun _ h => h.symm
  obtain ⟨p, hp, -⟩ := hstep z₀ hz₀
  obtain ⟨q, hq, hqz⟩ := hstep (w.G.nbr x p) (w.noLoops x p hp).symm
  have hpq : p.val ≠ q.val := fun h => hqz (by rw [Fin.ext h])
  omega

/-- A simple 2-connected graph has at least as many edges as nodes. -/
private lemma size_le_edges (w : GraphInst) : w.n ≤ edges .arbitrary w := by
  change w.n ≤ (∑ x, w.G.degree x) / 2
  have h : ∑ _x : Fin w.n, 2 ≤ ∑ x, w.G.degree x :=
    Finset.sum_le_sum fun x _ => two_le_degree w x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The cost of an algorithm on an instance reads its protocol only at the size and the port bound
of the instance, and a larger bound is a bound. -/
private lemma costBound_congr {P Q : ℕ → (D : ℕ) → ProtoT .async D} {k τ : ℕ} {w : GraphInst}
    {m m' : ℕ} (hPQ : P w.n w.D = Q w.n w.D) (hm : m ≤ m')
    (h : CostBound axes_tokens (⟨P, k, τ⟩ : KnownAlgo .async) w m) :
    CostBound axes_tokens (⟨Q, k, τ⟩ : KnownAlgo .async) w m' := by
  intro b hb σ hσ
  obtain ⟨T, hT, hmv⟩ := h b hb σ hσ
  change SolvedCover (net w.G) b (run (net w.G) b w.h (tokenize .async τ (P w.n w.D)) σ T) at hT
  change movesBefore (net w.G) b w.h (tokenize .async τ (P w.n w.D)) σ T ≤ m at hmv
  rw [hPQ] at hT hmv
  exact ⟨T, hT, hmv.trans hm⟩

/-- **One algorithm for every size**: one constant `C` and, for every degree class `d`, one token
algorithm of `d + 2` agents that meets the covering goal within `C m n + C` moves on every instance
of the class.  It plays the protocol of the small graphs up to the size `F d` and the one of the
large graphs beyond (the agents know `n`). -/
theorem class_cost : ∃ C : ℕ, ∀ d : ℕ, ∃ alg : KnownAlgo .async, alg.k = d + 2 ∧
    ∀ w : GraphInst, maxDegree .arbitrary w ≤ d →
      CostBound axes_tokens alg w (C * (edges .arbitrary w * w.n) + C) := by
  obtain ⟨C₁, h₁⟩ := TokensSmallGraphs.small_graphs
  obtain ⟨C₂, h₂⟩ := TokensLargeGraphs.large_graphs
  refine ⟨C₁ + C₂, fun d => ?_⟩
  obtain ⟨F, τ₂, h₂⟩ := h₂ d
  obtain ⟨τ₁, h₁⟩ := h₁ d F
  obtain ⟨P₁, h₁⟩ := h₁ (max τ₁ τ₂) (le_max_left _ _)
  obtain ⟨P₂, h₂⟩ := h₂ (max τ₁ τ₂) (le_max_right _ _)
  refine ⟨⟨fun n D => if n ≤ F then P₁ n D else P₂ n D, d + 2, max τ₁ τ₂⟩, rfl, fun w hw => ?_⟩
  have hn := size_le_edges w
  by_cases hF : w.n ≤ F
  · refine costBound_congr (by simp only [hF, ite_true]) ?_ (h₁ w hw hF)
    have : w.n ^ 2 ≤ edges .arbitrary w * w.n := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    nlinarith [Nat.mul_le_mul_left C₁ this, Nat.zero_le (C₂ * (edges .arbitrary w * w.n))]
  · refine costBound_congr (by simp only [hF, ite_false]) ?_ (h₂ w hw (by omega))
    nlinarith [Nat.zero_le (C₁ * (edges .arbitrary w * w.n))]

/-- A token algorithm of a positive team with a cost bound solves the instance. -/
private lemma solves_of_cost {alg : KnownAlgo .async} {w : GraphInst} {m : ℕ} (hk : 0 < alg.k)
    (h : CostBound axes_tokens alg w m) : model_tokens.Solves alg w := by
  intro b hb
  exact ⟨hk, fun σ hσ => let ⟨T, hT, _⟩ := h b hb σ hσ; ⟨T, hT⟩⟩

/-- **The row `Balamohan2016Tokens_tokens_1`** ([Balamohan2016Tokens] Theorem 4, p. 179) over the
generated model, with exactly the `d + 2` agents of the row. -/
theorem obligation_Balamohan2016Tokens_tokens_1 :
    Claims.black_hole_search.obligation_Balamohan2016Tokens_tokens_1_at_model := by
  obtain ⟨C, hC⟩ := class_cost
  refine ⟨C, fun d ⟨w₀, hw₀⟩ => ?_⟩
  obtain ⟨alg, hk, h⟩ := hC d
  refine ⟨alg, ?_, ⟨w₀, fun hs => (nomatch hs), hw₀⟩, fun w _ hw => ?_⟩
  · change alg.k ≤ d + 2
    omega
  · exact ⟨solves_of_cost (by omega) (h w hw), ⟨_, h w hw⟩, cost_le axes_tokens alg w _ (h w hw)⟩

/-- **The class of the time lower bound (row `lb_Balamohan2016Tokens_tokens_1`) has a
solver**: for `d ≥ 4`, some token algorithm of at most `(3 / 2) d` agents solves every instance of maximum degree at most `d`. -/
theorem class_met (d : ℕ) (hd : 4 ≤ d) : ∃ alg : model_tokens.Algo,
    2 * model_tokens.agents alg ≤ 3 * d ∧
      ∀ w, model_tokens.admits alg w → model_tokens.degree w ≤ d → model_tokens.Solves alg w := by
  obtain ⟨C, hC⟩ := class_cost
  obtain ⟨alg, hk, h⟩ := hC d
  refine ⟨alg, ?_, fun w _ hw => solves_of_cost (by omega) (h w hw)⟩
  change 2 * alg.k ≤ 3 * d
  omega

end MobilityMatters.Survey.BlackHoleSearch.RowsTokens
