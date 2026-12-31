module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards

@[expose] public section

/-!
# Black hole search: why the `Δ`-indexed rows cannot be discharged in the generated models

**A diagnostic, not a result.**  In the generated models of `async-whiteboards` and `tokens`
(agents that know `n`, no map, simple 2-connected graphs, `Assemble/BlackHole.lean`) an
algorithm is **one** protocol family with **one** team `k` (`KnownAlgo.k`), and every
instance is admitted (`Model.admits` is the default `Admitted`, true without a sense of
direction).  Theorem 3.4 of [Dobrev2006Searching] (`Dobrev2006Searching.theorem3_4`) defeats
every team of at most `d` agents on some simple 2-connected graph of `d + 4` nodes and maximum
degree `d`, for every `d ≥ 3`, and it holds for **every** protocol -- in particular for a
protocol played with tokens (`Assemble.BlackHole.tokenize`).  So:

| statement | theorem |
|---|---|
| no algorithm of `model_async_whiteboards` solves every admitted instance | `no_solver_async_whiteboards` |
| no algorithm of `model_tokens` solves every admitted instance | `no_solver_tokens` |

and the survey's rows over these models are decided **by the shape of the model**, not by the
papers:

* the claims `Dobrev2006Searching_async_whiteboards_0` (`Δ+1` agents, `O(n²)` moves),
  `optimal_time_async_whiteboards` (its `Claim` half), `Dobrev2013Tokens_tokens_0` (`Δ+1`
  agents) and `Balamohan2016Tokens_tokens_1` (`Δ+2` agents, `O(mn)` moves) are **false** in the
  model (`not_claim_*`): the bound `agents ≤ Δ(w) + 1` is per instance while the team is one
  number, so it forces a team of at most `3` (the cycles have `Δ = 2`), and Theorem 3.4 defeats
  every finite team anyway;
* the time lower bounds `lb_Dobrev2006Searching_async_whiteboards_1` (`Ω(n²)`) and
  `lb_Balamohan2016Tokens_tokens_1` (`Ω(n²/Δ)`) are **vacuously true** (`*_vacuous`): their
  shape `NeedsOmegaTime` quantifies over the algorithms that solve every admitted instance,
  and there are none.

By the rules of the project neither is booked: the rows stay STATED ONLY.

**The goal of these two models is the covering walk since 10 Nov 2026**
(`Assemble.BlackHole.coverGoal`, `proof/bhs-goal-repair.md`): the diagnostics below read it
through `exists_failing_cover` (Theorem 3.4 for the covering goal, `theorem3_4_cover`); their
statements are unchanged.

**Repaired in the generator on 5 Nov 2026.**  `scripts/formalize.py` (`degree_class`) now
states the four claims per degree class -- `∃ C, ∀ d, ∃ alg, agents alg ≤ d + c ∧ ∀ w,
admits alg w → degree w ≤ d → Solves alg w ∧ timeBounded alg w ∧ time alg w ≤ C·f w + C`
(no `C` when the time is not recorded) -- so the refutations below are about the **legacy**
statements (`legacy_*`), kept to record why the change was needed; they say nothing about
the present obligations.  The time lower bounds (`NeedsOmegaTime`, also the lower half of
`optimal_time_async_whiteboards`) are unchanged and still vacuous in these models.  **A proposed
fix, checked and rejected on 5 Nov 2026** (see the last section: the claims' agent bound is
read on every instance, so no admission rule gives the papers' statement, and the team
admission would make the proved lower bound false; the repair is in the statement of the
claims, `scripts/formalize.py`).  It proposed, for the variants without a map on `arbitrary` graphs,
to let an algorithm be built **for a degree bound**, i.e. admit only the instances it was built for,
`admits alg w := maxDegree w + 1 ≤ team alg` (`Δ + 1` agents, [Dobrev2006Searching] Thm 3.7) --
or `+ 2` for the token variant of [Balamohan2016Tokens] -- as the framework does for the team
of the other families (`Model.admits`).  The claims were to ask for an algorithm solving every
graph of maximum degree below its team; the agent lower bound
`lb_Dobrev2006Searching_async_whiteboards_0` was to be restated with the class of the
algorithm's own degree bound (`QuestionOn` with `degree ≤ d` keeps its meaning only if `d`
does not exceed the team minus one), so the assembler change and the restatement go together.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedShape

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards

/-- **Theorem 3.4 on the instances of the generated models**: for `d ≥ 3`, every protocol on
ports `Fin d` with at most `d` agents fails on some simple 2-connected graph on
`Fin (d + 4)` (relabelled from the graph of `theorem3_4`). -/
theorem exists_failing (d : ℕ) (hd : 3 ≤ d) (P : Protocol ℕ ℕ d) (k : ℕ) (hk : k ≤ d) :
    ∃ (G : PortGraph (Fin (d + 4)) d) (h b : Fin (d + 4)) (_ : NoLoops G)
      (_ : TwoConnected G), b ≠ h ∧ ¬ Solves G h b P k := by
  obtain ⟨V, hV, G, h, b, hcard, h2c, -, -, hnl, hbh, hns⟩ :=
    Papers.Dobrev2006Searching.theorem3_4 (d + 4) d d hd le_rfl le_rfl P k hk
  let e : V ≃ Fin (d + 4) := (Fintype.equivFin V).trans (finCongr hcard)
  refine ⟨relabel G e, e h, e b, noLoops_relabel e hnl, twoConnected_relabel e h2c,
    fun hc => hbh (e.injective hc), fun hs => hns ((solves_relabel_iff G e h b _ _).mp hs)⟩

/-- **Theorem 3.4 on the instances of the generated models, for the covering goal** (the goal
of `model_async_whiteboards` and `model_tokens` since 10 Nov 2026, `Assemble.BlackHole.coverGoal`):
the same graphs, from `Dobrev2006Searching.theorem3_4_cover`. -/
theorem exists_failing_cover (d : ℕ) (hd : 3 ≤ d) (P : Protocol ℕ ℕ d) (k : ℕ) (hk : k ≤ d) :
    ∃ (G : PortGraph (Fin (d + 4)) d) (h b : Fin (d + 4)) (_ : NoLoops G)
      (_ : TwoConnected G), b ≠ h ∧ ¬ SolvesCover G h b P k := by
  obtain ⟨V, hV, G, h, b, hcard, h2c, -, -, hnl, hbh, hns⟩ :=
    Papers.Dobrev2006Searching.theorem3_4_cover (d + 4) d d hd le_rfl le_rfl P k hk
  let e : V ≃ Fin (d + 4) := (Fintype.equivFin V).trans (finCongr hcard)
  refine ⟨relabel G e, e h, e b, noLoops_relabel e hnl, twoConnected_relabel e h2c,
    fun hc => hbh (e.injective hc),
    fun hs => hns ((solvesCover_relabel_iff G e h b _ _).mp hs)⟩

/-- **No algorithm of `model_async_whiteboards` solves every admitted instance**: with a team
of `k` agents it fails on a graph of maximum degree `max k 3` (Theorem 3.4, for the model's
goal, the covering walk). -/
theorem no_solver_async_whiteboards (alg : model_async_whiteboards.Algo) :
    ∃ w, model_async_whiteboards.admits alg w ∧ ¬ model_async_whiteboards.Solves alg w := by
  set d := max (alg : KnownAlgo .async).k 3
  obtain ⟨G, h, b, hnl, h2, hbh, hns⟩ := exists_failing_cover d (le_max_right _ _)
    ((alg : KnownAlgo .async).P (d + 4) d) (alg : KnownAlgo .async).k (le_max_left _ _)
  let w : GraphInst := { n := d + 4, D := d, G := G, h := h, noLoops := hnl, twoConnected := h2 }
  refine ⟨w, ?_, fun hs => hns ?_⟩
  · intro hc; exact absurd hc (by decide)
  · exact hs b hbh

/-- **No algorithm of `model_tokens` solves every admitted instance**: a protocol played with
tokens is a protocol (`tokenize`), and Theorem 3.4 holds for every protocol. -/
theorem no_solver_tokens (alg : model_tokens.Algo) :
    ∃ w, model_tokens.admits alg w ∧ ¬ model_tokens.Solves alg w := by
  set d := max (alg : KnownAlgo .async).k 3
  obtain ⟨G, h, b, hnl, h2, hbh, hns⟩ := exists_failing_cover d (le_max_right _ _)
    (tokenize .async (alg : KnownAlgo .async).tokens ((alg : KnownAlgo .async).P (d + 4) d))
    (alg : KnownAlgo .async).k (le_max_left _ _)
  let w : GraphInst := { n := d + 4, D := d, G := G, h := h, noLoops := hnl, twoConnected := h2 }
  refine ⟨w, ?_, fun hs => hns ?_⟩
  · intro hc; exact absurd hc (by decide)
  · exact hs b hbh

/-! ### The legacy generated statements (before 5 Nov 2026)

`scripts/formalize.py` generated the four `Δ`-indexed claims with the agent bound read on every
instance.  They are now stated per degree class (`degree_class` of the generator); the
diagnostics of this file are about the **legacy** statements, written out here. -/

/-- The legacy statement of `Dobrev2006Searching_async_whiteboards_0`. -/
def legacy_async_whiteboards_0 (M : Model) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => (M.size w ^ 2)))

/-- The legacy statement of `optimal_time_async_whiteboards`. -/
def legacy_optimal_time_async_whiteboards (M : Model) : Prop :=
  ThetaBoundTime M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))

/-- The legacy statement of `Dobrev2013Tokens_tokens_0`. -/
def legacy_tokens_0 (M : Model) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- The legacy (6–10 Nov 2026) statement of `lb_Dobrev2006Searching_async_whiteboards_1`, before
the per-degree-class fix of 11 Nov 2026: the programs of at most `Δ + 1` agents on every admitted
instance that solve **every** admitted instance (an empty class here). -/
def legacy_lb_async_whiteboards_1 (M : Model) : Prop :=
  NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (fun w => (M.size w ^ 2))

/-- The legacy (6–10 Nov 2026) statement of `lb_Balamohan2016Tokens_tokens_1`, before the
per-degree-class fix of 11 Nov 2026. -/
def legacy_lb_tokens_1 (M : Model) : Prop :=
  NeedsOmegaTime (M.onPrograms (TeamBelowTwiceDegree M)) (fun w => ((M.size w ^ 2) / M.degree w))

/-- The legacy statement of `Balamohan2016Tokens_tokens_1`. -/
def legacy_tokens_1 (M : Model) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 2))) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => (M.edges w * M.size w)))

/-- A claim of a model with no solver is false. -/
theorem not_claim_of_no_solver {M : Model}
    (hns : ∀ alg : M.Algo, ∃ w, M.admits alg w ∧ ¬ M.Solves alg w) (a c b t : Bound M.World) :
    ¬ Claim M a c b t := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hw, hn⟩ := hns alg
  exact hn (hall w hw)

/-- A time lower bound of a model with no solver holds vacuously. -/
theorem needsOmegaTime_of_no_solver {M : Model}
    (hns : ∀ alg : M.Algo, ∃ w, M.admits alg w ∧ ¬ M.Solves alg w) (f : M.World → ℕ) :
    NeedsOmegaTime M f := by
  intro alg hall
  obtain ⟨w, hw, hn⟩ := hns alg
  exact absurd (hall w hw) hn

/-- **Shape refutation (not a result)**: the claim `Δ+1` agents, `O(n²)` moves is false in the
generated model of `async-whiteboards`, because no algorithm solves every admitted instance. -/
theorem not_claim_async_whiteboards_shape :
    ¬ legacy_async_whiteboards_0 model_async_whiteboards :=
  not_claim_of_no_solver no_solver_async_whiteboards _ _ _ _

/-- **Shape refutation (not a result)**: the `Claim` half of `optimal_time_async_whiteboards`
is false in the generated model, so the obligation is. -/
theorem not_optimal_time_async_whiteboards_shape :
    ¬ legacy_optimal_time_async_whiteboards model_async_whiteboards :=
  fun h => not_claim_of_no_solver no_solver_async_whiteboards _ _ _ _ h.1

/-- **Vacuous (not a result)**: `Ω(n²)` moves for `async-whiteboards` holds in the generated
model only because no algorithm solves every admitted instance.  The row is stated over the
size-optimal programs (`TeamAtMostDegreeSucc`, 6 Nov 2026); the vacuous proof of the
unrestricted bound restricts (`NeedsOmegaTime.onPrograms`). -/
theorem lb_async_whiteboards_time_vacuous :
    legacy_lb_async_whiteboards_1 model_async_whiteboards :=
  (needsOmegaTime_of_no_solver no_solver_async_whiteboards _).onPrograms _

/-- **Shape refutation (not a result)**: `Δ+1` agents with tokens ([Dobrev2013Tokens]). -/
theorem not_claim_tokens_0_shape :
    ¬ legacy_tokens_0 model_tokens :=
  not_claim_of_no_solver no_solver_tokens _ _ _ _

/-- **Shape refutation (not a result)**: `Δ+2` agents, `O(mn)` moves with tokens
([Balamohan2016Tokens]). -/
theorem not_claim_tokens_1_shape :
    ¬ legacy_tokens_1 model_tokens :=
  not_claim_of_no_solver no_solver_tokens _ _ _ _

/-- **Vacuous (not a result)**: `Ω(n²/Δ)` moves with tokens, stated over the teams of at most
`(2 − ε) Δ` agents (`TeamBelowTwiceDegree`, 6 Nov 2026). -/
theorem lb_tokens_time_vacuous :
    legacy_lb_tokens_1 model_tokens :=
  (needsOmegaTime_of_no_solver no_solver_tokens _).onPrograms _

#print axioms no_solver_async_whiteboards
#print axioms no_solver_tokens
#print axioms not_claim_async_whiteboards_shape
#print axioms not_optimal_time_async_whiteboards_shape
#print axioms lb_async_whiteboards_time_vacuous
#print axioms not_claim_tokens_0_shape
#print axioms not_claim_tokens_1_shape
#print axioms lb_tokens_time_vacuous

/-! ## Why admitting an instance by the team does not repair the rows (5 Nov 2026)

The fix proposed above -- `admits alg w := maxDegree w + 1 ≤ team alg` -- was checked before it
was applied, and it fails on both sides, so the assembler is **unchanged**:

* **the claims.**  The generated agent bound `Bound.atMost (fun w => M.degree w + 1)` is read
  by `Bound.holds` over **every** instance, not over the admitted ones; the triangle has
  maximum degree `2`, so a witness of the claim has at most `3` agents
  (`agents_le_of_degree_bound`), whatever the admission rule.  Theorem 3.4 then defeats it on
  a graph of maximum degree `3`, so **every** admission rule under which the claim holds
  refuses its witness a graph of maximum degree `3` (`claim_async_whiteboards_rejects`,
  `claim_tokens_0_rejects`; with `Δ + 2`, a graph of maximum degree `4`:
  `claim_tokens_1_rejects`).  Under the team admission the claim would be the statement
  "three agents locate the black hole on the cycles" -- true for a reason of shape, and not
  the papers' `Δ + 1` for every `Δ`.
* **the lower bound.**  Under the team admission the obligation
  `lb_Dobrev2006Searching_async_whiteboards_0` (proved over the generated model,
  `GeneratedWhiteboards.lb_async_whiteboards`) says that, for every large `d`, every
  algorithm of `d` agents fails on some graph of maximum degree **at most `d - 1`**
  (`lb_byTeam_denies_theorem3_7`): the negation of Theorem 3.7 of [Dobrev2006Searching]
  (Algorithm *Ignorance*: `Δ + 1` agents suffice).  The fix would turn a proved row false.

The repair is therefore in the **statement** of the `Δ`-indexed claims (`scripts/formalize.py`,
not in this assembler): a claim per degree class, e.g.
`∃ C, ∀ d, ∃ alg, agents alg ≤ d + 1 ∧ ∀ w, M.admits alg w → M.degree w ≤ d →
M.Solves alg w ∧ M.time alg w ≤ C * M.size w ^ 2 + C`, over the present model (every instance
admitted), in which the lower bound `QuestionOn (degree ≤ d) (agents ≤ d)` keeps its meaning.
-/

/-- The generated model of a variant with another admission rule (for the diagnostics below
only; the generated models are unchanged). -/
noncomputable def withAdmits (M : Model) (adm : M.Algo → M.World → Prop) : Model :=
  { M with admits := adm }

/-- The maximum degree of an instance is at most its bound on the ports. -/
theorem graphInst_degree_le (w : GraphInst) : maxDegree .arbitrary w ≤ w.D :=
  Finset.sup_le fun x _ => w.G.degree_le x

/-- The triangle has maximum degree at most `2`. -/
theorem triangle_degree_le : maxDegree .arbitrary Generated.triangleGraphInst ≤ 2 :=
  graphInst_degree_le _

/-- **The generated agent bound `Δ + c` caps the team at `2 + c`** (the bound is read on every
instance, the triangle among them), in `model_async_whiteboards`. -/
theorem agents_le_of_degree_bound (alg : model_async_whiteboards.Algo) (c : ℕ)
    (h : Bound.holds (Bound.atMost (fun w => model_async_whiteboards.degree w + c))
      (fun _ => model_async_whiteboards.agents alg)) :
    (alg : KnownAlgo .async).k ≤ 2 + c := by
  have h1 := h Generated.triangleGraphInst
  have h2 := triangle_degree_le
  change (alg : KnownAlgo .async).k ≤ maxDegree .arbitrary Generated.triangleGraphInst + c at h1
  omega

/-- The same in `model_tokens`. -/
theorem agents_le_of_degree_bound_tokens (alg : model_tokens.Algo) (c : ℕ)
    (h : Bound.holds (Bound.atMost (fun w => model_tokens.degree w + c))
      (fun _ => model_tokens.agents alg)) :
    (alg : KnownAlgo .async).k ≤ 2 + c := by
  have h1 := h Generated.triangleGraphInst
  have h2 := triangle_degree_le
  change (alg : KnownAlgo .async).k ≤ maxDegree .arbitrary Generated.triangleGraphInst + c at h1
  omega

/-- **Under every admission rule, the claim `Δ + 1` agents, `O(n²)` moves refuses its witness a
graph of maximum degree `3`**: the witness has at most `3` agents (the bound is read on the
triangle), and Theorem 3.4 defeats `3` agents on a graph of maximum degree `3`. -/
theorem claim_async_whiteboards_rejects
    (adm : model_async_whiteboards.Algo → model_async_whiteboards.World → Prop)
    (h : legacy_async_whiteboards_0 (withAdmits model_async_whiteboards adm)) :
    ∃ alg : model_async_whiteboards.Algo, (alg : KnownAlgo .async).k ≤ 3 ∧
      ∃ w : GraphInst, maxDegree .arbitrary w ≤ 3 ∧ ¬ adm alg w := by
  obtain ⟨alg, hag, -, -, -, -, hall⟩ := h
  have hk : (alg : KnownAlgo .async).k ≤ 3 := agents_le_of_degree_bound alg 1 hag
  refine ⟨alg, hk, ?_⟩
  obtain ⟨G, hh, b, hnl, h2, hbh, hns⟩ :=
    exists_failing_cover 3 le_rfl ((alg : KnownAlgo .async).P (3 + 4) 3) _ hk
  let w : GraphInst := { n := 3 + 4, D := 3, G := G, h := hh, noLoops := hnl, twoConnected := h2 }
  exact ⟨w, graphInst_degree_le w, fun hadm => hns (hall w hadm b hbh)⟩

/-- **The same for `Δ + 1` agents with tokens** ([Dobrev2013Tokens]). -/
theorem claim_tokens_0_rejects (adm : model_tokens.Algo → model_tokens.World → Prop)
    (h : legacy_tokens_0 (withAdmits model_tokens adm)) :
    ∃ alg : model_tokens.Algo, (alg : KnownAlgo .async).k ≤ 3 ∧
      ∃ w : GraphInst, maxDegree .arbitrary w ≤ 3 ∧ ¬ adm alg w := by
  obtain ⟨alg, hag, -, -, -, -, hall⟩ := h
  have hk : (alg : KnownAlgo .async).k ≤ 3 := agents_le_of_degree_bound_tokens alg 1 hag
  refine ⟨alg, hk, ?_⟩
  obtain ⟨G, hh, b, hnl, h2, hbh, hns⟩ := exists_failing_cover 3 le_rfl
    (tokenize .async (alg : KnownAlgo .async).tokens ((alg : KnownAlgo .async).P (3 + 4) 3)) _ hk
  let w : GraphInst := { n := 3 + 4, D := 3, G := G, h := hh, noLoops := hnl, twoConnected := h2 }
  exact ⟨w, graphInst_degree_le w, fun hadm => hns (hall w hadm b hbh)⟩

/-- **With `Δ + 2` agents** ([Balamohan2016Tokens]): the witness has at most `4` agents, and
Theorem 3.4 defeats it on a graph of maximum degree `4`. -/
theorem claim_tokens_1_rejects (adm : model_tokens.Algo → model_tokens.World → Prop)
    (h : legacy_tokens_1 (withAdmits model_tokens adm)) :
    ∃ alg : model_tokens.Algo, (alg : KnownAlgo .async).k ≤ 4 ∧
      ∃ w : GraphInst, maxDegree .arbitrary w ≤ 4 ∧ ¬ adm alg w := by
  obtain ⟨alg, hag, -, -, -, -, hall⟩ := h
  have hk : (alg : KnownAlgo .async).k ≤ 4 := agents_le_of_degree_bound_tokens alg 2 hag
  refine ⟨alg, hk, ?_⟩
  obtain ⟨G, hh, b, hnl, h2, hbh, hns⟩ := exists_failing_cover 4 (by norm_num)
    (tokenize .async (alg : KnownAlgo .async).tokens ((alg : KnownAlgo .async).P (4 + 4) 4)) _ hk
  let w : GraphInst := { n := 4 + 4, D := 4, G := G, h := hh, noLoops := hnl, twoConnected := h2 }
  exact ⟨w, graphInst_degree_le w, fun hadm => hns (hall w hadm b hbh)⟩

/-- The generated model of `async-whiteboards` with the **team admission** proposed above. -/
noncomputable def model_async_whiteboards_byTeam : Model :=
  withAdmits model_async_whiteboards (fun alg w =>
    Admitted axes_async_whiteboards w ∧
      maxDegree .arbitrary w + 1 ≤ team axes_async_whiteboards alg)

/-- **Under the team admission the proved lower bound would deny Theorem 3.7**: the obligation
`lb_Dobrev2006Searching_async_whiteboards_0` there says that, for every large `d`, every
algorithm of `d` agents fails on some graph of maximum degree at most `d - 1` -- while
Algorithm *Ignorance* of [Dobrev2006Searching] (Theorem 3.7) solves all of them with
`Δ + 1 ≤ d` agents.  So the admission change would make a proved row false. -/
theorem lb_byTeam_denies_theorem3_7
    (h : Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards_byTeam model_async_whiteboards_assumptions) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 3 ≤ d → ∀ alg : model_async_whiteboards.Algo,
      (alg : KnownAlgo .async).k = d →
      ∃ w : GraphInst, maxDegree .arbitrary w + 1 ≤ d ∧ ¬ model_async_whiteboards.Solves alg w := by
  obtain ⟨d₀, H⟩ := h
  refine ⟨d₀, fun d hd h3 alg hk => ?_⟩
  by_contra hall
  push Not at hall
  have ht := triangle_degree_le
  have hadm : model_async_whiteboards_byTeam.admits alg Generated.triangleGraphInst := by
    refine ⟨(fun h => nomatch h), ?_⟩
    change maxDegree .arbitrary _ + 1 ≤ (alg : KnownAlgo .async).k
    omega
  have hcl : model_async_whiteboards_byTeam.degree Generated.triangleGraphInst ≤ d := by
    change maxDegree .arbitrary _ ≤ d
    omega
  have hsol : ∀ w, model_async_whiteboards_byTeam.admits alg w →
      model_async_whiteboards_byTeam.degree w ≤ d → model_async_whiteboards_byTeam.Solves alg w := by
    rintro w ⟨-, hw⟩ -
    change maxDegree .arbitrary w + 1 ≤ (alg : KnownAlgo .async).k at hw
    exact hall w (by omega)
  exact H d hd ⟨alg, fun _ => hk.le, trivial, trivial, trivial,
    ⟨Generated.triangleGraphInst, hadm, hcl⟩, hsol⟩

#print axioms claim_async_whiteboards_rejects
#print axioms claim_tokens_0_rejects
#print axioms claim_tokens_1_rejects
#print axioms lb_byTeam_denies_theorem3_7

end MobilityMatters.Survey.BlackHoleSearch.GeneratedShape
