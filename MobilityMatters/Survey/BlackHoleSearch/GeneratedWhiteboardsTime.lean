module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR
public import MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards
public import MobilityMatters.Papers.Dobrev2006TimeLower

@[expose] public section

/-!
# `async-whiteboards`: what the time lower bound states, and the faithful statement

The model `Models.model_async_whiteboards` (agents that know `n` and the port bound, every simple
2-connected graph admitted, the covering goal since 10 Nov 2026).  Since 10 Nov 2026 the
repaired protocol Ignorance-R solves every degree class `d` with `d + 1` agents and at most
`8 n² + 8` moves (`GeneratedIgnoranceR.result_async_whiteboards`).

## The generated lower half is vacuous, and stays vacuous with Ignorance-R

The generated statements of `lb_Dobrev2006Searching_async_whiteboards_1` and of the lower half of
`optimal_time_async_whiteboards` are

  `NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (fun w => size w ^ 2)`:

for every program whose team is at most `Δ(w) + 1` on **every** admitted instance and that
solves **every** admitted instance, `Ω(n²)` moves.  Every instance is admitted, so the class
condition caps the team at `3` (the triangle has maximum degree `2`), and no program at all
solves every instance (Theorem 3.4 on a graph of maximum degree `max k 3`,
`GeneratedShape.no_solver_async_whiteboards`).  So the restricted model has **no solver**
(`not_programsMet`), whatever protocols are formalised: Ignorance-R is one algorithm *per degree
class*, never one for all instances.  The statement is true for an empty reason, and no solver
can ever make it non-vacuous.  This is a defect of the statement (the program class and the
admission are read over all instances), not a property of the problem.

## The faithful statement

Theorem 3.6 of [Dobrev2006Searching] (p. 13): every algorithm that locates the black hole in
all graphs of `G(Δ, n)` (2-connected, `n` nodes, maximum degree at most `Δ`) with `Δ + 1`
agents spends `Ω(n²)` moves on some graph of `G(Δ, n)`.  Per degree class, as the claims are
stated since 5 Nov 2026 (`degree_class` of `scripts/formalize.py`):

  `∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (agents ≤ d + 1)) (size²) (degree ≤ d)`

(`FaithfulLbTime`): for every large `d`, every program of at most `d + 1` agents that solves
every instance of maximum degree at most `d` has, for some `c > 0` and every `N`, an instance
of maximum degree at most `d` with `n² ≥ N` on which it has no uniform bound or makes at least
`n²/c − 1` moves.  It is **not vacuous**: for every `d` the class has a solver, Ignorance-R
with `d + 1` agents (`faithful_class_met`).  Its proof is Theorem 3.6 (open here: see
`proof/bhs-time-lower-bound.md`).

## The agent complexity per degree class (the row the generator does not state)

`agents_per_class`: for every `d ≥ 3`, `d + 1` agents solve every instance of maximum degree at
most `d` (Ignorance-R), and no algorithm of at most `d` agents does (Theorem 3.4).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboardsTime

open MobilityMatters.Formalization MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The generated lower half has no solver in its class -/

/-- **The program class of the generated time lower bound has no solver** in
`model_async_whiteboards`: no program (of any team) solves every admitted instance. -/
theorem not_programsMet :
    ¬ model_async_whiteboards.ProgramsMet (TeamAtMostDegreeSucc model_async_whiteboards) := by
  rintro ⟨alg, -, -, hall⟩
  obtain ⟨w, hw, hns⟩ := GeneratedShape.no_solver_async_whiteboards alg
  exact hns (hall w hw)

/-- Every 2-connected instance has maximum degree at least `2`: with all degrees at most `1`,
the one neighbour `c` of a node `b` would separate `b` from the rest. -/
theorem two_le_degree (w : GraphInst) : 2 ≤ maxDegree .arbitrary w := by
  classical
  obtain ⟨hcard, hc⟩ := w.twoConnected
  show 2 ≤ Finset.univ.sup w.G.degree
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hdeg : ∀ x, w.G.degree x ≤ 1 := fun x =>
    Nat.lt_succ_iff.mp (lt_of_le_of_lt (Finset.le_sup (f := w.G.degree) (Finset.mem_univ x)) hlt)
  rw [Fintype.card_fin] at hcard
  let a : Fin w.n := ⟨0, by omega⟩
  let b : Fin w.n := ⟨1, by omega⟩
  let z : Fin w.n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have haz : a ≠ z := by simp [a, z, Fin.ext_iff]
  have hbz : b ≠ z := by simp [b, z, Fin.ext_iff]
  -- the first step of a walk from `b` uses the one port of `b`
  have first : ∀ (u y : Fin w.n), b ≠ y →
      Relation.ReflTransGen (fun x x' => x ≠ u ∧ x' ≠ u ∧ Adj w.G x x') b y →
      ∃ p : Fin w.D, p.val < w.G.degree b ∧ w.G.nbr b p ≠ u ∧
        ∀ q : Fin w.D, q.val < w.G.degree b → q = p := by
    intro u y hby r
    rcases Relation.ReflTransGen.cases_head r with h | ⟨c, ⟨-, hcu, p, hp, hpc⟩, -⟩
    · exact absurd h hby
    · refine ⟨p, hp, by rw [hpc]; exact hcu, fun q hq => Fin.ext ?_⟩
      have := hdeg b
      omega
  obtain ⟨p, hp, hpz, hone⟩ := first z a hab.symm (hc z b a hbz haz)
  obtain ⟨q, hq, hqa, -⟩ := first a z hbz (hc a b z hab.symm haz.symm)
  have hqp : q = p := hone q hq
  subst hqp
  have hcb : w.G.nbr b q ≠ b := w.noLoops b q hq
  obtain ⟨r, hr, hrc, -⟩ := first (w.G.nbr b q) a hab.symm
    (hc (w.G.nbr b q) b a (Ne.symm hcb) (Ne.symm hqa))
  exact hrc (by rw [hone r hr])

/-- **Ignorance-R with `d + 1` agents solves every instance of maximum degree at most `d`.** -/
theorem ignoranceR_solves (d : ℕ) (w : GraphInst) (hw : maxDegree .arbitrary w ≤ d) :
    model_async_whiteboards.Solves
      (GeneratedIgnoranceR.ignoranceRAlgo d : Algo axes_async_whiteboards) w :=
  GeneratedIgnorance.solves_of_cost _ w _ (Nat.succ_pos d)
    (GeneratedIgnoranceR.ignoranceRAlgo_cost d w hw)

/-- The size-optimal class of the generated statement is inhabited (Ignorance-R with three
agents: every instance has maximum degree at least `2`), so the emptiness is that of its
solvers, not of the class. -/
theorem teamAtMostDegreeSucc_inhabited :
    TeamAtMostDegreeSucc model_async_whiteboards
      (GeneratedIgnoranceR.ignoranceRAlgo 2 : Algo axes_async_whiteboards) := by
  intro w _
  change 2 + 1 ≤ maxDegree .arbitrary w + 1
  have := two_le_degree w
  omega

/-! ## The faithful statement and its non-vacuity -/

/-- **The faithful time lower bound** of [Dobrev2006Searching] Theorem 3.6, per degree class:
for every large `d`, among the programs of at most `d + 1` agents, `Ω(n²)` moves on the
instances of maximum degree at most `d` (the program meets the goal on all of them). -/
def FaithfulLbTime (M : Model) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg ≤ d + 1)) (fun w => M.size w ^ 2)
      (fun w => M.degree w ≤ d)

/-- **The faithful optimality of the time**: the generated upper half (per degree class, one
constant) and the faithful lower half. -/
def FaithfulOptimalTime (M : Model) (h : M.assumptions =
    Claims.black_hole_search.assumptions_async_whiteboards) : Prop :=
  Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0 M h ∧
    FaithfulLbTime M

/-- **The faithful statement is not vacuous**: for every degree class `d ≥ 2`, the class is
inhabited and some program of at most `d + 1` agents (Ignorance-R) meets the goal on every
instance of the class. -/
theorem faithful_class_met (d : ℕ) (hd : 2 ≤ d) :
    ∃ alg : model_async_whiteboards.Algo, model_async_whiteboards.agents alg ≤ d + 1 ∧
      (∃ w, model_async_whiteboards.admits alg w ∧ model_async_whiteboards.degree w ≤ d) ∧
      ∀ w, model_async_whiteboards.admits alg w → model_async_whiteboards.degree w ≤ d →
        model_async_whiteboards.Solves alg w := by
  refine ⟨(GeneratedIgnoranceR.ignoranceRAlgo d : Algo axes_async_whiteboards), le_rfl,
    ⟨Generated.triangleGraphInst, ⟨(fun h => nomatch h),
      le_trans GeneratedShape.triangle_degree_le hd⟩⟩, fun w _ hw => ignoranceR_solves d w hw⟩

/-- The faithful optimality reduces to the faithful lower bound (the upper half is proved). -/
theorem faithfulOptimal_iff :
    FaithfulOptimalTime model_async_whiteboards model_async_whiteboards_assumptions ↔
      FaithfulLbTime model_async_whiteboards :=
  ⟨fun h => h.2, fun h => ⟨GeneratedIgnoranceR.result_async_whiteboards, h⟩⟩

/-! ## The agent complexity per degree class -/

/-- **Theorem 3.4 in every degree class `d ≥ 3`** (the body of
`GeneratedWhiteboards.lb_async_whiteboards`, for one class). -/
theorem lb_class (d : ℕ) (hd : 3 ≤ d) :
    QuestionOn model_async_whiteboards (fun w => model_async_whiteboards.degree w ≤ d)
      (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, hag, -, -, -, ⟨w₀, -, -⟩, hall⟩
  have hk : (alg : KnownAlgo .async).k ≤ d := hag w₀
  obtain ⟨V, hV, G, h, b, hcard, h2c, hdeg, -, hnl, hbh, hns⟩ :=
    Papers.Dobrev2006Searching.theorem3_4_cover (d + 4) d d hd le_rfl le_rfl
      ((alg : KnownAlgo .async).P (d + 4) d) (alg : KnownAlgo .async).k hk
  let e : V ≃ Fin (d + 4) := (Fintype.equivFin V).trans (finCongr hcard)
  let w : GraphInst :=
    { n := d + 4, D := d, G := GeneratedWhiteboards.relabel G e, h := e h,
      noLoops := GeneratedWhiteboards.noLoops_relabel e hnl,
      twoConnected := GeneratedWhiteboards.twoConnected_relabel e h2c }
  have hwdeg : model_async_whiteboards.degree w ≤ d := by
    change Finset.univ.sup (GeneratedWhiteboards.relabel G e).degree ≤ d
    exact Finset.sup_le fun y _ => GeneratedWhiteboards.maxDegreeLE_relabel e hdeg y
  have hsol := hall w (fun h => nomatch h) hwdeg
  change ∀ b', b' ≠ e h → SolvesCover (GeneratedWhiteboards.relabel G e) (e h) b'
    ((alg : KnownAlgo .async).P (d + 4) d) (alg : KnownAlgo .async).k at hsol
  exact hns ((GeneratedWhiteboards.solvesCover_relabel_iff G e h b _ _).mp
    (hsol (e b) (fun hc => hbh (e.injective hc))))

/-- **The agent complexity of `async-whiteboards`, per degree class: exactly `d + 1`** for every
`d ≥ 3`.  Upper: Ignorance-R with `d + 1` agents solves every instance of maximum degree at most
`d`.  Lower: no algorithm of at most `d` agents does (Theorem 3.4, `lb_class`). -/
theorem agents_per_class (d : ℕ) (hd : 3 ≤ d) :
    (∃ alg : model_async_whiteboards.Algo, model_async_whiteboards.agents alg = d + 1 ∧
      ∀ w, model_async_whiteboards.degree w ≤ d → model_async_whiteboards.Solves alg w) ∧
    QuestionOn model_async_whiteboards (fun w => model_async_whiteboards.degree w ≤ d)
      (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite :=
  ⟨⟨(GeneratedIgnoranceR.ignoranceRAlgo d : Algo axes_async_whiteboards), rfl,
    fun w hw => ignoranceR_solves d w hw⟩, lb_class d hd⟩

/-! ## The faithful lower bound, from Theorem 3.6 -/

section Faithful

open MobilityMatters.Papers.Dobrev2006TimeLower MobilityMatters.Graphs.AgentsRound

open Classical in
/-- The cost bound of an instance relabelled from a graph, read back on the graph: a fair
execution solved at `T` with at most `m` moves. -/
lemma cost_relabel {V : Type*} [DecidableEq V] [Fintype V] {D : ℕ} (G : PortGraph V D) (e : V ≃ Fin (Fintype.card V))
    {S W : Type*} {k : ℕ} (P : Protocol S W D) (h b : V) (σ : ℕ → Fin k × Bool) (T m : ℕ)
    (hT : SolvedCover (net (GeneratedWhiteboards.relabel G e)) (e b)
      (run (net (GeneratedWhiteboards.relabel G e)) (e b) (e h) P σ T))
    (hm : movesBefore (net (GeneratedWhiteboards.relabel G e)) (e b) (e h) P σ T ≤ m) :
    SolvedCover (net G) b (run (net G) b h P σ T) ∧
      ((Finset.range T).filter (fun t => IsMove (run (net G) b h P σ t)
        (run (net G) b h P σ (t + 1)) (σ t).1)).card ≤ m := by
  classical
  have hsim : ∀ t, SimRel e e.symm (run (net G) b h P σ t)
      (run (net (GeneratedWhiteboards.relabel G e)) (e b) (e h) P σ t) := by
    intro t
    refine run_sim (net G) (net (GeneratedWhiteboards.relabel G e)) b h (e b) (e h) P σ e e.symm
      (fun y => e.apply_symm_apply y) rfl t ?_ ?_ t le_rfl
    · intro _ _ _ _; simp [net]
    · intro _ _ p _ _
      refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp [net]
  refine ⟨(GeneratedWhiteboards.solvedBy_relabel e b _ _
    (fun x out => GeneratedWhiteboards.coversSafe_relabel G e b x out) _ _ (hsim T)).mp hT, ?_⟩
  refine le_trans (le_of_eq ?_) hm
  unfold movesBefore
  congr 1
  apply Finset.filter_congr
  intro t _
  obtain ⟨-, hs1, -, -, -⟩ := hsim t
  obtain ⟨-, hs2, -, -, -⟩ := hsim (t + 1)
  simp only [IsMove, hs1, hs2]

/-- **The faithful time lower bound for `async-whiteboards`: `Ω(n²)` moves for teams of at most
`d + 1` agents on the instances of maximum degree at most `d`, for every `d ≥ 4`**
([Dobrev2006Searching] Theorem 3.6, adapted: `Papers.Dobrev2006TimeLower.lower_bound`). -/
theorem faithful_lb_time : FaithfulLbTime model_async_whiteboards := by
  classical
  refine ⟨4, fun d hd => ?_⟩
  rintro ⟨alg, hag⟩ hsol
  change (alg : KnownAlgo .async).k ≤ d + 1 at hag
  set k := (alg : KnownAlgo .async).k
  refine ⟨64 * d ^ 2, by positivity, fun Nn => ?_⟩
  set M := Nn + 3 with hMdef
  have hM : 3 ≤ M := by omega
  set n := Fintype.card (Nd M d) with hn
  have hncard : n = 2 * (M * d) + 2 := card_nd
  let e : Nd M d ≃ Fin n := Fintype.equivFin _
  set P := (alg : KnownAlgo .async).P n d
  -- the protocol solves every ring of fan cells
  have hsolve : ∀ (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) (b : Nd M d), b ≠ .home →
      SolvesCover (ring c hub hc) .home b P k := by
    intro c hub hc b hb
    let G0 : PortGraph (Nd M d) d := Papers.Dobrev2006TimeLower.ring c hub hc
    let w : GraphInst :=
      { n := n
        D := d
        G := GeneratedWhiteboards.relabel G0 e
        h := e Nd.home
        noLoops := GeneratedWhiteboards.noLoops_relabel e (ring_noLoops hc hub)
        twoConnected := GeneratedWhiteboards.twoConnected_relabel e (ring_twoConnected hc hub) }
    have hw : model_async_whiteboards.degree w ≤ d := by
      change Finset.univ.sup (GeneratedWhiteboards.relabel (ring c hub hc) e).degree ≤ d
      exact Finset.sup_le fun y _ => (ring c hub hc).degree_le _
    have hs := hsol w (fun h => nomatch h) hw
    change ∀ b', b' ≠ e Nd.home → SolvesCover (GeneratedWhiteboards.relabel (ring c hub hc) e)
      (e Nd.home) b' P k at hs
    exact (GeneratedWhiteboards.solvesCover_relabel_iff _ e _ _ _ _).mp
      (hs (e b) (fun h => hb (e.injective h)))
  have hk : 0 < k := (hsolve (cF M d) (fun _ => false) (cF_ok (by omega) (by omega)) Nd.bh
    (by simp)).1
  obtain ⟨hub, σ, hσ, hlow⟩ := lower_bound (by omega) hM P k hk hag hsolve
  set hcF : (cF M d).Ok := cF_ok (by omega) (by omega)
  let GF : PortGraph (Nd M d) d := Papers.Dobrev2006TimeLower.ring (cF M d) hub hcF
  let w : GraphInst :=
    { n := n
      D := d
      G := GeneratedWhiteboards.relabel GF e
      h := e Nd.home
      noLoops := GeneratedWhiteboards.noLoops_relabel e (ring_noLoops hcF hub)
      twoConnected := GeneratedWhiteboards.twoConnected_relabel e (ring_twoConnected hcF hub) }
  have hw : model_async_whiteboards.degree w ≤ d := by
    change Finset.univ.sup (GeneratedWhiteboards.relabel (ring (cF M d) hub hcF) e).degree ≤ d
    exact Finset.sup_le fun y _ => (ring (cF M d) hub hcF).degree_le _
  -- every cost bound is at least the count
  have hcost : ∀ m, CostBound axes_async_whiteboards (alg : Algo axes_async_whiteboards) w m →
      (M - 2) * (2 * M - 5) ≤ m := by
    intro m hm
    change ∀ b, b ≠ e Nd.home → ∀ σ : ℕ → Fin k × Bool, Fair σ →
      ∃ T, SolvedCover (net (GeneratedWhiteboards.relabel (ring (cF M d) hub hcF) e)) b
        (run (net (GeneratedWhiteboards.relabel (ring (cF M d) hub hcF) e)) b (e Nd.home) P σ T) ∧
        movesBefore (net (GeneratedWhiteboards.relabel (ring (cF M d) hub hcF) e)) b (e Nd.home) P σ T
          ≤ m at hm
    obtain ⟨T, hT, hmT⟩ := hm (e Nd.bh) (fun h => by simpa using e.injective h) σ hσ
    obtain ⟨hT', hmv⟩ := cost_relabel _ e P .home .bh σ T m hT hmT
    have := hlow T hT'
    refine le_trans this (le_trans (le_of_eq ?_) hmv)
    congr 1
  refine ⟨w, (fun h => nomatch h), hw, ?_, ?_⟩
  · -- the size grows
    change Nn ≤ n ^ 2
    have h1 : Nn ≤ n := by
      rw [hncard]; have : M ≤ M * d := Nat.le_mul_of_pos_right _ (by omega); omega
    exact le_trans h1 (Nat.le_self_pow (by norm_num) n)
  · by_cases hb : model_async_whiteboards.timeBounded (⟨alg, hag⟩ : (model_async_whiteboards.onPrograms
        (fun alg => model_async_whiteboards.agents alg ≤ d + 1)).Algo) w
    · right
      change ∃ m, CostBound axes_async_whiteboards (alg : Algo axes_async_whiteboards) w m at hb
      have htime : model_async_whiteboards.time alg w = Nat.find hb := by
        change cost axes_async_whiteboards alg w = _
        unfold cost
        rw [if_pos (show Admitted axes_async_whiteboards w from fun h => nomatch h), dif_pos hb]
      change n ^ 2 ≤ 64 * d ^ 2 * model_async_whiteboards.time alg w + 64 * d ^ 2
      rw [htime]
      have hc := hcost _ (Nat.find_spec hb)
      rw [hncard]
      generalize Nat.find hb = X at hc ⊢
      obtain ⟨m', hm'⟩ : ∃ m', M = m' + 3 := ⟨M - 3, by omega⟩
      rw [hm'] at hc ⊢
      have hc2 : (m' + 1) * (2 * m' + 1) ≤ X := by
        have e1 : m' + 3 - 2 = m' + 1 := by omega
        have e2 : 2 * (m' + 3) - 5 = 2 * m' + 1 := by omega
        rw [e1, e2] at hc; exact hc
      have key : (2 * ((m' + 3) * d) + 2) ^ 2 ≤ 4 * d ^ 2 * (m' + 4) ^ 2 := by
        have : 2 * ((m' + 3) * d) + 2 ≤ 2 * d * (m' + 4) := by nlinarith
        calc (2 * ((m' + 3) * d) + 2) ^ 2 ≤ (2 * d * (m' + 4)) ^ 2 := Nat.pow_le_pow_left this 2
          _ = 4 * d ^ 2 * (m' + 4) ^ 2 := by ring
      have key2 : 4 * d ^ 2 * (m' + 4) ^ 2 ≤ 64 * d ^ 2 * ((m' + 1) * (2 * m' + 1)) + 64 * d ^ 2 := by
        have : 4 * (m' + 4) ^ 2 ≤ 64 * ((m' + 1) * (2 * m' + 1)) + 64 := by nlinarith
        nlinarith [this, Nat.zero_le (d ^ 2)]
      have key3 : 64 * d ^ 2 * ((m' + 1) * (2 * m' + 1)) ≤ 64 * d ^ 2 * X :=
        Nat.mul_le_mul_left _ hc2
      omega
    · left; exact hb

/-- **The faithful optimality of the time for `async-whiteboards`: `Θ(n²)` moves** — the
generated upper half (Ignorance-R, `d + 1` agents, at most `8n² + 8` moves) and the faithful
lower half (Theorem 3.6, `faithful_lb_time`). -/
theorem faithful_optimal_time :
    FaithfulOptimalTime model_async_whiteboards model_async_whiteboards_assumptions :=
  ⟨GeneratedIgnoranceR.result_async_whiteboards, faithful_lb_time⟩

/-- **The generated time lower bound of `async-whiteboards`** (generator fix of 11 Nov 2026: the
`Δ`-indexed lower bounds are stated per degree class, `PROGRAM_CLASS.per_degree` of
`scripts/formalize.py`): the generated statement is `FaithfulLbTime`, proved for `d ≥ 4`. -/
theorem row_lb_time :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_1
      model_async_whiteboards model_async_whiteboards_assumptions :=
  faithful_lb_time

/-- **The generated optimality of the time of `async-whiteboards`**: the per-class upper half
(Ignorance-R) and the per-class lower half, as generated since 11 Nov 2026. -/
theorem row_optimal_time :
    Claims.black_hole_search.obligation_optimal_time_async_whiteboards
      model_async_whiteboards model_async_whiteboards_assumptions :=
  faithful_optimal_time

end Faithful

#print axioms not_programsMet
#print axioms two_le_degree
#print axioms teamAtMostDegreeSucc_inhabited
#print axioms faithful_class_met
#print axioms faithfulOptimal_iff
#print axioms agents_per_class
#print axioms faithful_lb_time
#print axioms faithful_optimal_time
#print axioms row_lb_time
#print axioms row_optimal_time

end MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboardsTime
