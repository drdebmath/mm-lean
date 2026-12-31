module

public import MobilityMatters.Survey.KGrouping.FormedFrom
public import MobilityMatters.Survey.KGrouping.RandomizedSsyncRows
public import MobilityMatters.Formalization.Claims.KGrouping.RandomizedSsync
public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The model of `k-grouping/randomized-ssync` and its two rows (hub task #6830)

HAND-WRITTEN leaf model over the coin runs (`Assemble/Plane/ProbabilisticGoal.lean`,
`ProbabilisticGoalChoices.lean`). The generated plane models have no coins, so the variant has no
generated model.

**Source.** [Efrima2009Partition] Prop. 2.18 (p. 1365): "The randomized Algorithm Part_Expand solves
the Partition(n, k) problem in the SSYNC model with probability 1 and is n-fault-tolerant in the
crash-fault model." §2.3 (p. 1363): no-compass, adaptive adversary. The model and the problem:
pp. 1356-1357.

## The model `model_randomized_ssync`

* `Algo = PartitionAlgo`: one oblivious program `CoinProgram .strong` for each number `K` of groups.
  The robots are given `K` (p. 1357: "Input: ... and an integer k"), not `n`; they can count it.
* `World = PartitionWorld`: `n`, `K` and the start. Admitted: `1 ≤ n`, distinct positions
  (Non-overlap, p. 1357), `K ∣ n` (p. 1357). `K = 0` is excluded by `1 ≤ n` and `K ∣ n`. The source's nearly-balanced case, `K ∤ n`, is NOT
  FORMALISED.
* `Solves` (= `goal`): against every allowed adversary (`Allowed`: fair SSYNC, at most `n` crashes,
  decisions from the choices made, p. 1356), with probability 1 the correct robots partition into
  `K` groups (`GoalPartitionFaulty K (n / K)`, p. 1357). Moves are non-rigid with minimal step 1; the
  adversary picks every robot's frame, unit included, in every round.
* `team = teamAt = n`. `agents = 0`, as in `Survey/Dispersion/RandomizedModel.lean`, is not a cost: no program is built for a team, and the shapes
  that read the team of a run read `teamAt`. `size` is the number of occupied points of the start, `n`
  on admitted worlds (`size_eq`). `edges = degree = 0`: there is no graph.
* `colours = 0` **by type**: a `CoinProgram` maps a view and the fresh coins of the round to a
  destination. It has no light to set, and a view shows none. So every algorithm of the
  type uses 0 colours, and the constant hides nothing.
* `bits = 0` by type, for the same reason: nothing is kept between cycles (oblivious, p. 1356).
  **Not counted:** the coins. A program may read any number of coins in a round.
* `time`: the least `m` such that against every allowed adversary the expected number of epochs until
  the groups are formed is at most `m` (`ExpTimeLe`). "Formed" is the source's time `t_ε` (p. 1357)
  with `ε` the smaller of `η` and half the least initial distance (`FormedFrom`, in `FormedFrom.lean`). Without such an `m`,
  `timeBounded` fails and `time` (an `sInf`) is the junk value 0, so read `time` only together with
  `timeBounded`. The expectation is a lower integral. The source proves no time bound; no bound is
  known here for the solver, and whether its `timeBounded` holds is open here.

## Rows

| Source | Lean name | Status |
|---|---|---|
| row `obligation_Efrima2009Partition_randomized_ssync_0`, Prop. 2.18 (p. 1365) | `Efrima2009Partition_randomized_ssync_0_at_model` | PROVED, from `randomized_partition` (#6826), by a variant of Part_Expand |
| row `obligation_optimal_colours_randomized_ssync` | `optimal_colours_randomized_ssync_at_model` | PROVED; the row has the statement of row 0 |
| row 0 read through the model | `solves_all_worlds` | PROVED |
| the generated row is equivalent to that reading | `row_iff_model` | PROVED |
| the claim with 0 colours and 0 bits, for every team | `claimT_at_model` | PROVED |
| the colour complexity is 0 (the lower half is empty at 0) | `colourComplexity_at_model` | PROVED |
| a time bound | none | NOT STATED: the source gives none |
| Part_Expand as printed | none | NOT FORMALISED |

Sanity: admitted instances `pair_admitted`, an allowed adversary `fsync_allowed`, a solver with time 0
`idle_solves_pair_two`, a failing algorithm `idle_fails_at_model` without a time bound
`idle_unbounded_pair_one`; a run that meets the goal has a round `t_ε` (`exists_formedFrom`).

## Deviations and source findings

* The solver is the variant of Part_Expand of `RandomizedSsyncRows.lean`, which lists its changes. The
  printed algorithm is not proved correct.
* `K = 1`: Part_Expand does not converge for Partition(n, 1), `n ≥ 2` (ARGUED in
  `RandomizedSsyncRows.lean`); the solver uses Go_to_COG (§2.1) there.
* The adversary sees the choices made, not unused coins (`SeesChoices`; ruling on #6826).
-/

namespace MobilityMatters.Survey.KGrouping.RandomizedSsyncModel

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-! ## Algorithms, worlds, adversaries -/

/-- An algorithm: one oblivious coin program for each number `K` of groups. -/
abbrev PartitionAlgo := ℕ → CoinProgram .strong

/-- A world: `n` robots, the number `K` of groups, and the start. -/
structure PartitionWorld where
  /-- the number of robots -/
  n : ℕ
  /-- the number of groups, given to the robots -/
  K : ℕ
  /-- the initial positions -/
  start : Config n

/-- The admitted worlds: a nonempty team, distinct initial positions, `K` divides `n`. -/
def PartitionWorld.Admitted (w : PartitionWorld) : Prop :=
  1 ≤ w.n ∧ Function.Injective w.start ∧ w.K ∣ w.n

/-- The adversaries of the variant: fair SSYNC, at most `n` crashes, decisions from the choices. -/
def Allowed (A : CoinProgram .strong) (w : PartitionWorld) (adv : AdaptAdv w.n) : Prop :=
  adv.Fair ∧ CrashBound (fun n => n) adv ∧ SeesChoices .unlimited (.nonRigid 1) A w.start adv

/-- The run of the program for `w.K`. -/
abbrev runOf (alg : PartitionAlgo) (w : PartitionWorld) (adv : AdaptAdv w.n)
    (ω : CoinOutcome w.n) : ℕ → Config w.n :=
  adaptRun .unlimited (.nonRigid 1) (alg w.K) w.start adv ω

/-- The robots that never crash. -/
abbrev correctOf (w : PartitionWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n) :
    Finset (Fin w.n) := (Set.toFinite (correct adv ω)).toFinset

/-- **Solving**: against every allowed adversary, with probability 1 the correct robots partition
into `K` groups. -/
def SolvesPartition (alg : PartitionAlgo) (w : PartitionWorld) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed (alg w.K) w adv →
    ProbOne (coinLaw w.n) fun ω =>
      GoalPartitionFaulty w.K (w.n / w.K) (correctOf w adv ω) (runOf alg w adv ω)

/-! ## The time -/

/-- The epochs completed when the groups are formed; `⊤` if they never are. -/
def formEpochs (alg : PartitionAlgo) (w : PartitionWorld) (adv : AdaptAdv w.n)
    (ω : CoinOutcome w.n) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : FormedFrom w.K (w.n / w.K) (correctOf w adv ω) w.start (runOf alg w adv ω) T),
    ((epochsUpTo (adv.sched ω) T : ℕ) : ℕ∞)

/-- `m` bounds the expected epochs until the groups are formed, for every allowed adversary. -/
def ExpTimeLe (alg : PartitionAlgo) (w : PartitionWorld) (m : ℕ) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed (alg w.K) w adv →
    ∫⁻ ω, ((formEpochs alg w adv ω : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n) ≤ (m : ℝ≥0∞)

/-! ## The model -/

/-- **The model of `k-grouping/randomized-ssync`** (module docstring). -/
def model_randomized_ssync : Model where
  assumptions := [("algorithm", "randomized"), ("body", "point"), ("faults", "crash"),
    ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]
  World := PartitionWorld
  Algo := PartitionAlgo
  goal := SolvesPartition
  Solves := SolvesPartition
  team w := w.n
  size w := (occupied w.start).card
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := sInf {m | ExpTimeLe alg w m}
  admits _ w := w.Admitted
  timeBounded alg w := ∃ m, ExpTimeLe alg w m
  teamAt _ w := w.n

/-- The model has the assumptions the survey records for the variant. -/
theorem model_randomized_ssync_assumptions : model_randomized_ssync.assumptions = Claims.k_grouping.assumptions_randomized_ssync := rfl

/-- On an admitted world the size is the number of robots. -/
theorem size_eq (alg : PartitionAlgo) (w : PartitionWorld)
    (h : model_randomized_ssync.admits alg w) : model_randomized_ssync.size w = w.n := by
  show (occupied w.start).card = w.n
  have hi : Function.Injective w.start := h.2.1
  classical
  unfold occupied
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- With distinct starts, a run that meets the goal has formed its groups from some round on. -/
theorem exists_formedFrom {n k m : ℕ} {C : Finset (Fin n)} {s : Config n} {c : ℕ → Config n}
    (hs : Function.Injective s) (h : GoalPartitionFaulty k m C c) : ∃ T, FormedFrom k m C s c T := by
  obtain ⟨η, hη, g, hsz, hp, T₂, h2⟩ := h
  have hδ : ∃ δ > 0, ∀ a b, a ≠ b → 2 * δ ≤ dist (s a) (s b) := by
    rcases isEmpty_or_nonempty {q : Fin n × Fin n // q.1 ≠ q.2} with he | hne
    · exact ⟨1, one_pos, fun a b hab => (he.false ⟨(a, b), hab⟩).elim⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min fun q : {q : Fin n × Fin n // q.1 ≠ q.2} =>
        dist (s q.1.1) (s q.1.2)
      refine ⟨dist (s q.1.1) (s q.1.2) / 2, half_pos (dist_pos.2 (hs.ne q.2)), fun a b hab => ?_⟩
      have := hq ⟨(a, b), hab⟩
      simp only at this
      linarith
  obtain ⟨δ, hδ, hsep⟩ := hδ
  obtain ⟨T₁, h1⟩ := hp (min η δ) (lt_min hη hδ)
  refine ⟨max T₁ T₂, η, hη, g, hsz, fun t ht i hi i' hi' => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have := h1 t (le_trans (le_max_left _ _) ht) i hi i' hi' hg
    refine ⟨this.trans_le (min_le_left _ _), fun a b hab => ?_⟩
    have h3 := this.trans_le (min_le_right _ _)
    linarith [hsep a b hab]
  · exact h2 t (le_trans (le_max_right _ _) ht) (g i) (g i') hg i (by simp [group, hi]) i'
      (by simp [group, hi'])

/-! ## The rows -/

/-- **The generated row says that one algorithm of the model solves every admitted world.** -/
theorem row_iff_model (M : Model)
    (hM : M.assumptions = Claims.k_grouping.assumptions_randomized_ssync) :
    Claims.k_grouping.obligation_Efrima2009Partition_randomized_ssync_0 M hM ↔
      ∃ alg : model_randomized_ssync.Algo, ∀ w, model_randomized_ssync.admits alg w →
        model_randomized_ssync.Solves alg w := by
  constructor
  · intro h
    choose A hA using h
    exact ⟨A, fun w hw adv hadv => hA w.K w.n w.start hw.2 adv hadv.1 hadv.2.1 hadv.2.2⟩
  · rintro ⟨alg, h⟩ K
    refine ⟨alg K, fun n s hs adv hf hc hv => ?_⟩
    have hn : 1 ≤ n := by
      obtain ⟨i, -⟩ := (hf fun _ => false).2 0
      exact i.pos
    exact h ⟨n, K, s⟩ ⟨hn, hs⟩ adv ⟨hf, hc, hv⟩

/-- **Result row 0 at the model** ([Efrima2009Partition] Prop. 2.18, p. 1365). -/
theorem Efrima2009Partition_randomized_ssync_0_at_model :
    Claims.k_grouping.obligation_Efrima2009Partition_randomized_ssync_0
      model_randomized_ssync model_randomized_ssync_assumptions :=
  RandomizedSsyncRows.randomized_partition

/-- **The optimality row `colours` at the model** (its statement is that of row 0). -/
theorem optimal_colours_randomized_ssync_at_model :
    Claims.k_grouping.obligation_optimal_colours_randomized_ssync
      model_randomized_ssync model_randomized_ssync_assumptions :=
  RandomizedSsyncRows.randomized_partition

/-- **Row 0 read through the model**: one algorithm solves every admitted world. -/
theorem solves_all_worlds : ∃ alg : model_randomized_ssync.Algo,
    ∀ w, model_randomized_ssync.admits alg w → model_randomized_ssync.Solves alg w :=
  (row_iff_model _ model_randomized_ssync_assumptions).1
    Efrima2009Partition_randomized_ssync_0_at_model

/-! ## Sanity: admitted instances, a solver, a failing algorithm -/

/-- Two robots at distance 1 that must form `K` groups. -/
def pair (K : ℕ) : PartitionWorld := ⟨2, K, fun i => EuclideanSpace.single 0 (i : ℝ)⟩

theorem pair_injective (K : ℕ) : Function.Injective (pair K).start := fun i l h => by
  have := congrArg (fun p : P => p 0) h
  exact Fin.ext (by simpa [pair] using this)

theorem pair_admitted {K : ℕ} (hK : K ∣ 2) (alg : PartitionAlgo) :
    model_randomized_ssync.admits alg (pair K) := ⟨one_le_two, pair_injective K, hK⟩

/-- The fully synchronous adversary is allowed in every admitted world, for every program. -/
theorem fsync_allowed (A : CoinProgram .strong) {w : PartitionWorld} (hw : w.Admitted) :
    Allowed A w (fsyncAdv w.n) :=
  ⟨fsyncAdv_fair hw.1, fsyncAdv_crashBound _ _, fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- **The claim shape at the model**: 0 colours, no memory between cycles, every team. -/
theorem claimT_at_model : ClaimT model_randomized_ssync .finite (.atMost fun _ => 0)
    (.atMost fun _ => 0) .finite := by
  obtain ⟨alg, h⟩ := solves_all_worlds
  exact ⟨alg, 0, ⟨pair 1, pair_admitted (one_dvd _) alg, trivial⟩, fun _ _ => le_rfl,
    fun _ _ => le_rfl, trivial, fun w hw => h w hw.1⟩

/-- **The colour complexity at the model is 0**; the lower half is empty at 0. -/
theorem colourComplexity_at_model : ColourComplexityIsT model_randomized_ssync 0 := by
  obtain ⟨alg, C, h1, h2, -, h4, h5⟩ := claimT_at_model
  exact ⟨⟨alg, C, h1, h2, trivial, h4, h5⟩, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

/-- The idle algorithm. -/
def idleAlgo : PartitionAlgo := fun _ => idle .strong

/-- **A failing algorithm**: the idle algorithm does not bring two robots together. -/
theorem idle_fails_at_model : ¬ model_randomized_ssync.Solves idleAlgo (pair 1) := fun h =>
  RandomizedSsyncRows.idle_fails (pair 1).start (pair_injective 1) (fsyncAdv 2) (fun _ _ => rfl)
    (h (fsyncAdv 2) (fsync_allowed _ (pair_admitted (one_dvd _) idleAlgo)))

theorem pair_dist {K : ℕ} {a b : Fin 2} (h : a ≠ b) :
    dist ((pair K).start a) ((pair K).start b) = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [pair]

/-- Two robots at distance 1 that never move are two groups of one robot from round 0 on. -/
theorem formed_of_still {C : Finset (Fin 2)} {s : Config 2} {c : ℕ → Config 2}
    (hc : ∀ t, c t = s) (hs : ∀ a b, a ≠ b → dist (s a) (s b) = 1) : FormedFrom 2 1 C s c 0 := by
  refine ⟨1 / 4, by norm_num, id, fun j => ?_, fun t _ i _ i' _ => ?_⟩
  · have hg : group (id : Fin 2 → Fin 2) j = {j} := by ext i; simp [group]
    rw [hg]
    refine ⟨?_, (Finset.card_le_card Finset.inter_subset_left).trans (by simp)⟩
    by_cases hj : j ∈ C
    · rw [Finset.singleton_inter_of_mem hj]; simp
    · have : C.card < 2 := by simpa using Finset.card_lt_univ_of_notMem hj
      omega
  · rw [hc]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : i = i' := h
      rw [dist_self]
      exact ⟨by norm_num, fun a b hab => by rw [hs a b hab]; norm_num⟩
    · rw [hs i i' h]; norm_num

/-- Two correct robots that never move are never one group. -/
theorem not_formed_of_still {m T : ℕ} {s : Config 2} {c : ℕ → Config 2} (hc : ∀ t, c t = s) :
    ¬ FormedFrom 1 m Finset.univ s c T := by
  rintro ⟨η, -, g, -, hT⟩
  have h := ((hT T le_rfl 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)).1
    (Subsingleton.elim _ _)).2 0 1 (by decide)
  rw [hc] at h
  linarith [dist_nonneg (x := s 0) (y := s 1)]

/-- The idle algorithm has formed two groups of one robot at round 0. -/
theorem idle_formed (adv : AdaptAdv (pair 2).n) (ω : CoinOutcome (pair 2).n) :
    FormedFrom (pair 2).K ((pair 2).n / (pair 2).K) (correctOf (pair 2) adv ω) (pair 2).start
      (runOf idleAlgo (pair 2) adv ω) 0 :=
  formed_of_still (fun t => adaptRun_idle _ _ _ _ _ t) fun _ _ h => pair_dist h

/-- **A second solver and a time of 0**: two robots, two groups, the idle algorithm. -/
theorem idle_solves_pair_two : model_randomized_ssync.Solves idleAlgo (pair 2) ∧
    model_randomized_ssync.timeBounded idleAlgo (pair 2) ∧
    model_randomized_ssync.time idleAlgo (pair 2) = 0 := by
  have h0 : ExpTimeLe idleAlgo (pair 2) 0 := by
    intro adv _
    have : ∀ ω, formEpochs idleAlgo (pair 2) adv ω = 0 := fun ω =>
      le_antisymm ((iInf₂_le 0 (idle_formed adv ω)).trans (by simp)) (zero_le)
    simp [this]
  refine ⟨fun adv _ => ⟨Set.univ, MeasurableSet.univ, measure_univ, fun ω _ => ?_⟩, ⟨0, h0⟩,
    Nat.le_zero.1 (Nat.sInf_le h0)⟩
  obtain ⟨η, hη, g, hsz, h⟩ := idle_formed adv ω
  refine ⟨η, hη, g, hsz, fun ε hε => ⟨0, fun t _ i hi i' hi' hg => ?_⟩, 0,
    fun t ht j j' hj i hi i' hi' => ?_⟩
  · have hr : runOf idleAlgo (pair 2) adv ω t = (pair 2).start := adaptRun_idle _ _ _ _ _ t
    by_cases hii : i = i'
    · rw [hii, dist_self]; exact hε
    · have h3 := ((h t (Nat.zero_le _) i hi i' hi').1 hg).2 i i' hii
      have h4 : dist (runOf idleAlgo (pair 2) adv ω t i) (runOf idleAlgo (pair 2) adv ω t i') = 1 := by
        rw [hr]; exact pair_dist hii
      rw [h4, pair_dist hii] at h3
      norm_num at h3
  · simp only [group, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact (h t ht i hi.2 i' hi'.2).2 (by rw [hi.1, hi'.1]; exact hj)

/-- **The time tells the failing run apart**: the idle algorithm has no bound on `pair 1`. -/
theorem idle_unbounded_pair_one : ¬ model_randomized_ssync.timeBounded idleAlgo (pair 1) := by
  rintro ⟨m, hm⟩
  have h := hm (fsyncAdv 2) (fsync_allowed _ (pair_admitted (one_dvd _) idleAlgo))
  have : ∀ ω, formEpochs idleAlgo (pair 1) (fsyncAdv 2) ω = ⊤ := fun ω => by
    refine iInf₂_eq_top.2 fun T hT => absurd hT ?_
    have hC : correctOf (pair 1) (fsyncAdv 2) ω = Finset.univ := by
      ext i
      simp only [correctOf, Set.Finite.mem_toFinset, Finset.mem_univ, iff_true]
      intro t
      exact Set.notMem_empty i
    rw [hC]
    exact not_formed_of_still fun t => adaptRun_idle _ _ _ _ _ t
  simp [this] at h

end

end MobilityMatters.Survey.KGrouping.RandomizedSsyncModel
