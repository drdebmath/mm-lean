module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.Relabel
public import MobilityMatters.Papers.Dobrev2006TimeLower

@[expose] public section

/-!
# Black hole search, `tokens`: the time lower bound of [Balamohan2016Tokens] for teams below `2Δ`

Hub task 6194 (the lower-bound half of hub task 6146).  The variant `tokens` (asynchronous agents
that know `n`, tokens instead of whiteboards, simple 2-connected graphs, the covering goal,
cost = moves), model `Models.model_tokens`; readings and deviations are those of the accepted
audit, hub task 840.

| source | Lean name | status |
|---|---|---|
| [Balamohan2016Tokens] Thm 3 (p. 175): teams of `(2 - ε)Δ` agents make `Ω(n²/Δ)` moves | `time_lower_ratio` (every ratio `p / q < 2`) | PROVED (CONDITIONAL: non-vacuity of the class rests on #6146/#6155) |
| the row `lb_Balamohan2016Tokens_tokens_1` of that theorem | `obligation_lb_Balamohan2016Tokens_tokens_1` (at `p / q = 3 / 2`) | PROVED (CONDITIONAL: non-vacuity of the class rests on #6146/#6155) |

Both theorems are proved here without further hypotheses.  The condition is about their content:
that some token algorithm of at most `(3 / 2) d` agents solves every instance of maximum degree at
most `d` is NOT proved in this file.  It is `class_met` of hub task 6146, which waits for hub task
6155.

**The proof.**  A protocol played with tokens (`tokenize`) is a protocol of the whiteboard model, so
the adversary of [Dobrev2006Searching] Theorem 3.6 on the rings of fan cells applies to it.  The
paper (p. 175) obtains its Theorem 3 from "the same proof with a bit more careful analysis": at
least `d - 1` agents are blocked at every flip, so with fewer than `2 (d - 1)` agents one of them is
blocked at two consecutive flips and crosses the explored cells
(`Papers.Dobrev2006TimeLower.lower_bound_wide`).

**How to read the row.**
* The row asks for *some* ratio `p / q < 2`, so the row alone admits `p = 0`, the teams of no agent;
  every ratio at most `1` is empty too, since a team of at most `d` agents solves no class `d ≥ 3`
  ([Dobrev2006Searching], Theorem 3.4).  The content is `time_lower_ratio`, for every ratio below
  `2`.  The row is taken at `3 / 2`, whose teams include those of `d + 1` and `d + 2` agents from
  `d = 4` on.
* The constant of `NeedsOmegaTimeT` comes after the class `d` and may depend on it (here `64 d²`),
  so the factor `1 / Δ` has no uniform content: for a fixed class the row says `Ω(n²)`.  The
  dependence of the paper's constant on `ε` is not stated.

**Declared deviations (audit of hub task 840).**  The goal is a covering walk, not a map; the
agents have identifiers and know `n` and the port bound, but not `m`; every agent carries the
algorithm's constant number of tokens, counted at the nodes.  The lower bound is proved for this
model.

`cost_relabel` repeats `GeneratedWhiteboardsTime.cost_relabel`, which lives in a row-proof file and
is not imported (the import rule).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RowsTokensLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.Dobrev2006TimeLower
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.Relabel

open Classical in
/-- The cost of an instance relabelled from a graph, read back on the graph: an execution solved
at `T` with at most `m` moves. -/
private lemma cost_relabel {V V' : Type*} [DecidableEq V] [DecidableEq V'] {D : ℕ}
    (G : PortGraph V D) (e : V ≃ V') {S W : Type*} {k : ℕ} (P : Protocol S W D) (h b : V)
    (σ : ℕ → Fin k × Bool) (T m : ℕ)
    (hT : SolvedCover (net (relabel G e)) (e b) (run (net (relabel G e)) (e b) (e h) P σ T))
    (hm : movesBefore (net (relabel G e)) (e b) (e h) P σ T ≤ m) :
    SolvedCover (net G) b (run (net G) b h P σ T) ∧
      ((Finset.range T).filter (fun t => IsMove (run (net G) b h P σ t)
        (run (net G) b h P σ (t + 1)) (σ t).1)).card ≤ m := by
  have hsim : ∀ t, SimRel e e.symm (run (net G) b h P σ t)
      (run (net (relabel G e)) (e b) (e h) P σ t) := by
    intro t
    refine run_sim (net G) (net (relabel G e)) b h (e b) (e h) P σ e e.symm
      (fun y => e.apply_symm_apply y) rfl t ?_ ?_ t le_rfl
    · intro _ _ _ _; simp [net]
    · intro _ _ p _ _
      refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp [net]
  refine ⟨(solvedBy_relabel e b _ _
    (fun x out => coversSafe_relabel G e b x out) _ _ (hsim T)).mp hT, ?_⟩
  refine le_trans (le_of_eq ?_) hm
  unfold movesBefore
  congr 1
  apply Finset.filter_congr
  intro t _
  obtain ⟨-, hs1, -, -, -⟩ := hsim t
  obtain ⟨-, hs2, -, -, -⟩ := hsim (t + 1)
  simp only [IsMove, hs1, hs2]

/-- The ring of fan cells `G`, relabelled onto `Fin n`, as an instance of the model. -/
noncomputable def cellInst {M d : ℕ} (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) :
    GraphInst where
  n := Fintype.card (Nd M d)
  D := d
  G := relabel (ring c hub hc) (Fintype.equivFin (Nd M d))
  h := Fintype.equivFin (Nd M d) Nd.home
  noLoops := noLoops_relabel _ (ring_noLoops hc hub)
  twoConnected := twoConnected_relabel _ (ring_twoConnected hc hub)

private lemma cellInst_degree {M d : ℕ} (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) :
    model_tokens.degree (cellInst c hub hc) ≤ d := by
  change Finset.univ.sup (relabel (ring c hub hc) (Fintype.equivFin (Nd M d))).degree ≤ d
  exact Finset.sup_le fun y _ => (ring c hub hc).degree_le _

/-- **[Balamohan2016Tokens] Theorem 3 (p. 175), for every ratio below `2`**: for all large `d`,
every token algorithm of at most `(p / q) d` agents that solves every instance of maximum degree
at most `d` makes `Ω(n² / d)` moves on instances of that class. -/
theorem time_lower_ratio (p q : ℕ) (hpq : p < 2 * q) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      NeedsOmegaTimeT (model_tokens.onPrograms (fun alg => q * model_tokens.agents alg ≤ p * d))
        (fun w => (model_tokens.size w ^ 2) / d) (fun w => model_tokens.degree w ≤ d) := by
  classical
  refine ⟨3 * q + 4, fun d hd => ?_⟩
  rintro ⟨alg, hag⟩ hsol
  change q * (alg : KnownAlgo .async).k ≤ p * d at hag
  set k := (alg : KnownAlgo .async).k with hkdef
  have hq : 0 < q := by omega
  have hk3 : k + 3 ≤ 2 * d := by
    by_contra hlt
    have h1 : 2 * d ≤ k + 2 := by omega
    have h2 : q * (2 * d) ≤ q * (k + 2) := Nat.mul_le_mul_left q h1
    have h3 : (p + 1) * d ≤ 2 * q * d := Nat.mul_le_mul_right d hpq
    nlinarith
  have hd0 : 0 < d := by omega
  refine ⟨64 * d ^ 2, by positivity, fun Nn => ?_⟩
  set M := Nn + 3 with hMdef
  have hM : 3 ≤ M := by omega
  set n := Fintype.card (Nd M d) with hn
  have hncard : n = 2 * (M * d) + 2 := card_nd
  let e : Nd M d ≃ Fin n := Fintype.equivFin _
  let P : Protocol ℕ ℕ d :=
    tokenize .async (alg : KnownAlgo .async).tokens ((alg : KnownAlgo .async).P n d)
  -- the algorithm, played with tokens, solves every ring of fan cells
  have hsolve : ∀ (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) (b : Nd M d), b ≠ .home →
      SolvesCover (ring c hub hc) .home b P k := by
    intro c hub hc b hb
    have hs := hsol (cellInst c hub hc) (fun h => nomatch h) (cellInst_degree c hub hc)
    change ∀ b', b' ≠ e Nd.home → SolvesCover (relabel (ring c hub hc) e) (e Nd.home) b' P k at hs
    exact (solvesCover_relabel_iff _ e _ _ _ _).mp (hs (e b) (fun h => hb (e.injective h)))
  have hk : 0 < k := (hsolve (cF M d) (fun _ => false) (cF_ok (by omega) (by omega)) Nd.bh
    (by simp)).1
  obtain ⟨hub, σ, hσ, hlow⟩ := lower_bound_wide (by omega) hM P k hk hk3 hsolve
  set hcF : (cF M d).Ok := cF_ok (by omega) (by omega)
  -- every cost bound is at least the count
  have hcost : ∀ m, CostBound axes_tokens (alg : Algo axes_tokens) (cellInst (cF M d) hub hcF) m →
      (M - 2) * (2 * M - 5) ≤ m := by
    intro m hm
    change ∀ b, b ≠ e Nd.home → ∀ σ : ℕ → Fin k × Bool, Fair σ →
      ∃ T, SolvedCover (net (relabel (ring (cF M d) hub hcF) e)) b
        (run (net (relabel (ring (cF M d) hub hcF) e)) b (e Nd.home) P σ T) ∧
        movesBefore (net (relabel (ring (cF M d) hub hcF) e)) b (e Nd.home) P σ T ≤ m at hm
    obtain ⟨T, hT, hmT⟩ := hm (e Nd.bh) (fun h => by simpa using e.injective h) σ hσ
    obtain ⟨hT', hmv⟩ := cost_relabel _ e P .home .bh σ T m hT hmT
    refine le_trans (hlow T hT') (le_trans (le_of_eq ?_) hmv)
    congr 1
  refine ⟨cellInst (cF M d) hub hcF, (fun h => nomatch h), cellInst_degree _ _ _, ?_, ?_⟩
  · -- the measure grows
    change Nn ≤ n ^ 2 / d
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : Nn * d ≤ n := by
      rw [hncard]; have : Nn * d ≤ M * d := Nat.mul_le_mul_right d (by omega); omega
    exact le_trans h1 (Nat.le_self_pow (by norm_num) n)
  · by_cases hb : ∃ m, CostBound axes_tokens (alg : Algo axes_tokens) (cellInst (cF M d) hub hcF) m
    · right
      have htime : model_tokens.time alg (cellInst (cF M d) hub hcF) = Nat.find hb := by
        change cost axes_tokens alg _ = _
        unfold cost
        exact (ite_eq_left (show Admitted axes_tokens (cellInst (cF M d) hub hcF) from
          fun h => nomatch h)).trans (dite_eq_left hb)
      change n ^ 2 / d ≤ 64 * d ^ 2 * model_tokens.time alg (cellInst (cF M d) hub hcF) + 64 * d ^ 2
      refine le_trans (Nat.div_le_self _ _) ?_
      rw [htime]
      have hc := hcost _ (Nat.find_spec hb)
      rw [hncard]
      generalize Nat.find hb = X at hc ⊢
      rw [hMdef] at hc ⊢
      have hc2 : (Nn + 1) * (2 * Nn + 1) ≤ X := by
        have e1 : Nn + 3 - 2 = Nn + 1 := by omega
        have e2 : 2 * (Nn + 3) - 5 = 2 * Nn + 1 := by omega
        rw [e1, e2] at hc; exact hc
      have key : (2 * ((Nn + 3) * d) + 2) ^ 2 ≤ 4 * d ^ 2 * (Nn + 4) ^ 2 := by
        have : 2 * ((Nn + 3) * d) + 2 ≤ 2 * d * (Nn + 4) := by nlinarith
        calc (2 * ((Nn + 3) * d) + 2) ^ 2 ≤ (2 * d * (Nn + 4)) ^ 2 := Nat.pow_le_pow_left this 2
          _ = 4 * d ^ 2 * (Nn + 4) ^ 2 := by ring
      have key2 : 4 * d ^ 2 * (Nn + 4) ^ 2 ≤
          64 * d ^ 2 * ((Nn + 1) * (2 * Nn + 1)) + 64 * d ^ 2 := by
        have : 4 * (Nn + 4) ^ 2 ≤ 64 * ((Nn + 1) * (2 * Nn + 1)) + 64 := by nlinarith
        nlinarith [this, Nat.zero_le (d ^ 2)]
      have key3 : 64 * d ^ 2 * ((Nn + 1) * (2 * Nn + 1)) ≤ 64 * d ^ 2 * X :=
        Nat.mul_le_mul_left _ hc2
      omega
    · left; exact hb

/-- **The row `lb_Balamohan2016Tokens_tokens_1`** ([Balamohan2016Tokens] Theorem 3, p. 175) over
the generated model, at the ratio `3 / 2` of `time_lower_ratio`: a class that contains the teams
of `d + 1` and `d + 2` agents, not the empty class of the ratios at most `1`. -/
theorem obligation_lb_Balamohan2016Tokens_tokens_1 :
    Claims.black_hole_search.obligation_lb_Balamohan2016Tokens_tokens_1_at_model :=
  ⟨3, 2, by norm_num, time_lower_ratio 3 2 (by norm_num)⟩

end MobilityMatters.Survey.BlackHoleSearch.RowsTokensLower
