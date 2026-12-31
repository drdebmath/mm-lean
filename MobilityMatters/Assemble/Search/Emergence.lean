module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The emerging target in the geometric-search engine (hub task #349)

Eventually Emerging Linear Search [Georgiou2026Emerging] (arXiv v1, §1 p. 3 and §2): "The target
has an unknown location x and an unknown emergence time T, and a visit to x before time T reveals
nothing."  The robots start at the origin, move at unit speed and communicate wirelessly; "Once the
target is detected, its location is communicated instantaneously, and the search is completed only
when all agents have reached it" (p. 3).  Two offline benchmarks: "In the emergence-aware model ...
offline cost of T + |x|.  In the fully-informed model ... offline cost of max{T, |x|}" (p. 3).

This module is the approved Step-1 contract of #349 (route A, coordinator ruling of 6 Dec 2026),
revised after the review of 6 Dec 2026 (coordinator ruling 6 Dec 14:2x): a **leaf** module over its
own instance type `EmergingInstance` and its own strategy type `EStrategy`; `Core.lean` is not
edited.

* `EmergingInstance`: a search instance `w`, the emergence time `tau ≥ 0` and the paper's
  normalisation `1 ≤ |x|` (the field `far`).
* `EStrategy`: a search strategy (`base`: team, coins, claimed ratio, ...) together with a
  trajectory `γE tau w` **indexed by the emerging instance** (its emergence time and its search
  instance).  The trajectory may thus depend on the target and on `tau`, but only as causality
  allows: a strategy can react to a detection (walk to the detected target), which is what the
  evacuation variants need.  `slice tau` is the ordinary search strategy of the emergence time
  `tau`; the engine's physical constraints (`Compose.Admissible`: start, speeds, domain,
  communication, faults, coins) are required of every slice.
* `DetectsAt`, `Detected`: a visit to the target counts only at a time `≥ tau`; `Detected` ranges
  over the robots that are not faulty, as the goal `EmergingGoal.By` does; with wireless robots the
  first detection informs every robot.
* `CausalE`: two instances of the same shape (the target **and** `tau` may differ) give the same
  trajectories at the time `s` unless some (non-faulty) robot has detected the target, in one of
  the two instances, at a time **strictly before** `s`.  Strict, because a robot's position at `s`
  may depend only on what was known before `s` (the wireless broadcast is instantaneous, so any
  time after the detection suffices; trajectories are continuous, so nothing is lost).  So `tau`
  and the target are hidden exactly until the first detection.  It is part of what an admissible
  strategy is (`AdmissibleE`).
* Sanity: oblivious strategies are causal (`causalE_of_oblivious`), and a **non-oblivious** causal
  strategy exists (`witness`, `witness_causalE`, `witness_not_oblivious`): one robot that walks
  out along a ray and stops at the target once it has detected it.  Hence causality does not
  collapse to obliviousness (`not_causalE_imp_oblivious`).
* `EmergingGoal.By`: the goal `search` (a reliable robot detects the target) or `evacuation`
  (every reliable robot reaches the target after it emerged: the paper's termination, p. 3; the
  survey records `goal = evacuation` for `line-two-emerging`, `line-three-emerging` and
  `goal = search` for the one-robot `line-emerging`, where the two coincide).
* `withinInformed` (the **booked** measure, the survey's ratio): done by `T · max{d, tau}`;
  `withinAware` (auxiliary): done by `T · (tau + d)`.
* `emergingModel asm P g` (fully-informed) and `emergingModelAware asm P g` over the variant's
  `Compose.Parts` `P`: worlds are the emerging instances whose search instance is well formed for
  `P`, algorithms the emerging strategies admissible for `P` (every slice) and `CausalE`; the real
  measure `cost` is the claimed ratio `base.T`.

**Randomised strategies are not modelled** (the paper's algorithms and lower bounds are
deterministic; the variants record no randomness).  The models read `base.coins` only.

## Table: source → Lean → status

| source | Lean | status |
|---|---|---|
| §1 p. 3, §2: instance (x, T), |x| ≥ 1 | `EmergingInstance` | DEFINED |
| strategies that react to a detection | `EStrategy`, `EStrategy.traj`, `EStrategy.slice` | DEFINED |
| a visit before T reveals nothing | `DetectsAt`, `not_detectsAt_of_lt`, `CausalE`, `CausalE.agree` | DEFINED / PROVED |
| wireless: the first detection informs all; termination | `Detected`, `EmergingGoal.By` | DEFINED |
| causality is not obliviousness | `causalE_of_oblivious`, `witness_causalE`, `witness_not_oblivious`, `not_causalE_imp_oblivious` | PROVED |
| fully-informed ratio, max{T, |x|} | `informedDeadline`, `withinInformed`, `emergingModel` | DEFINED |
| emergence-aware ratio, T + |x| | `awareDeadline`, `withinAware`, `emergingModelAware`, `withinInformed.aware` | DEFINED / PROVED |
| T = 0 is the classical problem | `withinInformed_zero_iff`, `presentWithin_search_iff`, `presentWithin_evacuation_iff` | PROVED |
| lower bounds transfer (adversary takes T = 0) | `rneeds_of_present` | PROVED (CONDITIONAL: the reading hypotheses `hfar`, `hS`, `hM` of the variant's parts, discharged at 2b) |
| upper bounds from strategies that revisit every point | `Revisits`, `withinInformed_of_revisits`, `rclaim_of_revisits` | PROVED (hypothesis-carrying transfer) |
| non-vacuity | `not_within_of_stays`, `withinInformed_search_T_nonneg` | PROVED |
| Thm 1 (9), Thms 3-5, 7, 9, 10 | — | NOT STATED here (follow-up row tasks) |
-/

namespace MobilityMatters.Assemble.Search.Emergence

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-! ## Instances and strategies -/

/-- An **instance with an emerging target** [Georgiou2026Emerging]: a search instance, the
emergence time `tau ≥ 0` the adversary chooses with the target, and the paper's normalisation
`|x| ≥ 1` (`far`). -/
structure EmergingInstance where
  /-- the underlying search instance (the target is `w.hidden`) -/
  w : SearchInstance
  /-- the emergence time -/
  tau : ℝ
  /-- the emergence time is non-negative -/
  tau_nonneg : 0 ≤ tau
  /-- the target is at distance at least `1` from the start (the paper's normalisation) -/
  far : 1 ≤ dist w.start w.hidden

/-- A **strategy for an emerging target**: a search strategy `base` (the team, the coins, the
claimed ratio `base.T`, ...) and a trajectory `γE tau w` for every emergence time `tau` and search
instance `w`.  What the trajectory may read of `tau` and of the target is restricted by `CausalE`
(nothing before the first detection). -/
structure EStrategy where
  /-- the team, the coins and the claimed bound -/
  base : SearchStrategy
  /-- the trajectory of every robot, for every emergence time, instance and coins -/
  γE : ℝ → SearchInstance → (Fin base.k → ℝ) → Fin base.k → ℝ → EuclideanSpace ℝ (Fin 2)

namespace EStrategy

/-- The **trajectories on an emerging instance** (with the strategy's coins). -/
def traj (a : EStrategy) (e : EmergingInstance) : Fin a.base.k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  a.γE e.tau e.w a.base.coins

/-- The **slice at the emergence time `tau`**: the ordinary search strategy that runs the
trajectories of the emergence time `tau`. -/
def slice (a : EStrategy) (tau : ℝ) : SearchStrategy :=
  { a.base with γ := a.γE tau }

/-- A search strategy **used for an emerging target**, whatever the emergence time. -/
def ofStrategy (b : SearchStrategy) : EStrategy := ⟨b, fun _ => b.γ⟩

/-- **The slice of a lifted strategy is the strategy.** -/
theorem slice_ofStrategy (b : SearchStrategy) (tau : ℝ) : (ofStrategy b).slice tau = b := rfl

/-- **The trajectory on an instance is the slice's trajectory.** -/
theorem traj_eq (a : EStrategy) (e : EmergingInstance) :
    a.traj e = (a.slice e.tau).γ e.w (a.slice e.tau).coins := rfl

end EStrategy

/-! ## Detection and causality -/

/-- Robot `i` **detects** the target of `e` at the time `u`: it is at the target, and the target
has emerged.  A visit before the emergence time is not a detection. -/
def DetectsAt (a : EStrategy) (e : EmergingInstance) (i : Fin a.base.k) (u : ℝ) : Prop :=
  e.tau ≤ u ∧ a.traj e i u = e.w.hidden

/-- **Some robot that is not faulty has detected the target by the time `t`** (wireless robots:
the first detection informs every robot). -/
def Detected (a : EStrategy) (e : EmergingInstance) (t : ℝ) : Prop :=
  ∃ (j : Fin a.base.k) (u : ℝ), j.val ∉ e.w.faulty ∧ u ≤ t ∧ DetectsAt a e j u

/-- **Detection is monotone in time.** -/
theorem Detected.mono {a : EStrategy} {e : EmergingInstance} {t t' : ℝ} (h : Detected a e t)
    (ht : t ≤ t') : Detected a e t' := by
  obtain ⟨j, u, hj, hu, hd⟩ := h
  exact ⟨j, u, hj, hu.trans ht, hd⟩

/-- **A visit before the emergence time detects nothing.** -/
theorem not_detectsAt_of_lt {a : EStrategy} {e : EmergingInstance} {i : Fin a.base.k}
    {u : ℝ} (hu : u < e.tau) : ¬ DetectsAt a e i u :=
  fun h => absurd h.1 (not_le.mpr hu)

/-- **Nothing is detected before the emergence time.** -/
theorem not_detected_of_lt {a : EStrategy} {e : EmergingInstance} {t : ℝ} (ht : t < e.tau) :
    ¬ Detected a e t := by
  rintro ⟨j, u, -, hu, hd⟩
  exact not_detectsAt_of_lt (lt_of_le_of_lt hu ht) hd

/-- **Causality with an emerging target**: the trajectories of two instances of the same shape
(the targets and the emergence times may differ) differ at the time `s` only once some robot that
is not faulty has detected the target, in one of the two instances, at a time strictly before
`s`. -/
def CausalE (a : EStrategy) : Prop :=
  ∀ e e' : EmergingInstance, SameShape e.w e'.w →
    ∀ (i : Fin a.base.k) (s : ℝ), a.traj e i s ≠ a.traj e' i s →
      ∃ s' < s, Detected a e s' ∨ Detected a e' s'

/-- **Before any detection, the trajectories agree**: the robots learn nothing from a visit to a
target that has not emerged, nor from the emergence time. -/
theorem CausalE.agree {a : EStrategy} (h : CausalE a) {e e' : EmergingInstance}
    (hs : SameShape e.w e'.w) {t : ℝ} (hn : ¬ Detected a e t) (hn' : ¬ Detected a e' t) :
    ∀ (i : Fin a.base.k) (s : ℝ), s ≤ t → a.traj e i s = a.traj e' i s := by
  intro i s hst
  by_contra hne
  obtain ⟨s', hs', hd | hd⟩ := h e e' hs i s hne
  · exact hn (hd.mono (hs'.le.trans hst))
  · exact hn' (hd.mono (hs'.le.trans hst))

/-- A strategy is **oblivious**: its trajectories depend neither on the emergence time nor on the
target (only on the shape). -/
def Oblivious (a : EStrategy) : Prop :=
  ∀ (tau tau' : ℝ) (w w' : SearchInstance), SameShape w w' →
    a.γE tau w a.base.coins = a.γE tau' w' a.base.coins

/-- **An oblivious strategy is causal** (the doubling zig-zag and every other oblivious trajectory
qualify). -/
theorem causalE_of_oblivious {a : EStrategy} (h : Oblivious a) : CausalE a := by
  intro e e' hs i s hne
  exact absurd (congrFun (congrFun (h e.tau e'.tau e.w e'.w hs) i) s) hne

/-- **A search strategy that ignores the target is oblivious** as an emerging strategy. -/
theorem oblivious_ofStrategy {b : SearchStrategy}
    (h : ∀ w w' : SearchInstance, SameShape w w' → b.γ w b.coins = b.γ w' b.coins) :
    Oblivious (EStrategy.ofStrategy b) :=
  fun _ _ w w' hs => h w w' hs

/-! ### A causal strategy that is not oblivious -/

/-- The unit vector of the first axis. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The base of the witness: one robot walking out along the first axis at unit speed. -/
noncomputable def witnessBase : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ _ _ s => s • e₁
  T := 9
  reports := fun _ _ _ => none

/-- The witness **reacts to a detection**: robot `i` walks out along the first axis, and once it
(not faulty) has detected the target at a time before `s`, it stays at the target. -/
noncomputable def witness : EStrategy where
  base := witnessBase
  γE := fun tau w _ i s => by
    classical
    exact if i.val ∉ w.faulty ∧ ∃ u < s, tau ≤ u ∧ u • e₁ = w.hidden then w.hidden else s • e₁

/-- **The witness is causal.** -/
theorem witness_causalE : CausalE witness := by
  classical
  -- at any time, a robot whose condition holds is at the target; otherwise it is on the ray
  have hpos : ∀ (e : EmergingInstance) (i : Fin witness.base.k) (s : ℝ),
      witness.traj e i s = e.w.hidden ∨ witness.traj e i s = s • e₁ := by
    intro e i s
    show (if i.val ∉ e.w.faulty ∧ ∃ u < s, e.tau ≤ u ∧ u • e₁ = e.w.hidden then e.w.hidden
      else s • e₁) = e.w.hidden ∨ (if i.val ∉ e.w.faulty ∧ ∃ u < s, e.tau ≤ u ∧ u • e₁ = e.w.hidden
        then e.w.hidden else s • e₁) = s • e₁
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdet : ∀ (e : EmergingInstance) (i : Fin witness.base.k) (s : ℝ),
      (i.val ∉ e.w.faulty ∧ ∃ u < s, e.tau ≤ u ∧ u • e₁ = e.w.hidden) →
      ∃ s' < s, Detected witness e s' := by
    rintro e i s ⟨hf, u, hus, htu, hu⟩
    refine ⟨u, hus, i, u, hf, le_rfl, htu, ?_⟩
    rcases hpos e i u with h | h
    · exact h
    · rw [h, hu]
  intro e e' _ i s hne
  by_cases hc : i.val ∉ e.w.faulty ∧ ∃ u < s, e.tau ≤ u ∧ u • e₁ = e.w.hidden
  · obtain ⟨s', hs', hd⟩ := hdet e i s hc
    exact ⟨s', hs', Or.inl hd⟩
  by_cases hc' : i.val ∉ e'.w.faulty ∧ ∃ u < s, e'.tau ≤ u ∧ u • e₁ = e'.w.hidden
  · obtain ⟨s', hs', hd⟩ := hdet e' i s hc'
    exact ⟨s', hs', Or.inr hd⟩
  exfalso
  apply hne
  show (if i.val ∉ e.w.faulty ∧ ∃ u < s, e.tau ≤ u ∧ u • e₁ = e.w.hidden then e.w.hidden
      else s • e₁) =
    (if i.val ∉ e'.w.faulty ∧ ∃ u < s, e'.tau ≤ u ∧ u • e₁ = e'.w.hidden then e'.w.hidden
      else s • e₁)
  split_ifs
  rfl

/-- An instance with the target at `e₁` and no faulty robot. -/
noncomputable def witnessInstance : SearchInstance where
  k := 1
  carrySpeed := 1
  hidden := e₁
  exits := ∅
  domain := Set.univ
  start := 0
  fence := ∅
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

/-- **The witness is not oblivious**: on the same instance, with the emergence times `0` and `5`,
the robot is at the target at the time `2` (it detected it at the time `1`) in the first case and
still walking in the second. -/
theorem witness_not_oblivious : ¬ Oblivious witness := by
  classical
  intro h
  have hs : SameShape witnessInstance witnessInstance :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h2 := congrFun (congrFun (h 0 5 witnessInstance witnessInstance hs) (0 : Fin 1)) 2
  have hl : witness.γE 0 witnessInstance witness.base.coins (0 : Fin 1) 2 = e₁ := by
    show (if (0 : ℕ) ∉ (∅ : Finset ℕ) ∧ ∃ u < (2 : ℝ), (0 : ℝ) ≤ u ∧ u • e₁ = e₁ then e₁
      else (2 : ℝ) • e₁) = e₁
    split_ifs with hc
    · rfl
    · exact absurd ⟨Finset.notMem_empty 0, 1, by norm_num, by norm_num, one_smul ℝ e₁⟩ hc
  have hr : witness.γE 5 witnessInstance witness.base.coins (0 : Fin 1) 2 = (2 : ℝ) • e₁ := by
    show (if (0 : ℕ) ∉ (∅ : Finset ℕ) ∧ ∃ u < (2 : ℝ), (5 : ℝ) ≤ u ∧ u • e₁ = e₁ then e₁
      else (2 : ℝ) • e₁) = (2 : ℝ) • e₁
    split_ifs with hc
    · obtain ⟨-, u, hu, h5, -⟩ := hc
      linarith
    · rfl
  rw [hl, hr] at h2
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h2
  simp [e₁] at h0

/-- **Causality does not collapse to obliviousness**: some causal strategy reacts to what it
detects. -/
theorem not_causalE_imp_oblivious : ¬ ∀ a : EStrategy, CausalE a → Oblivious a :=
  fun h => witness_not_oblivious (h witness witness_causalE)

/-! ## Goals and the two ratios -/

/-- The **goal** of an emerging-target variant: `search` (a reliable robot detects the target) or
`evacuation` (every reliable robot reaches the target after it emerged, [Georgiou2026Emerging]
p. 3). -/
inductive EmergingGoal where
  | search
  | evacuation
  deriving DecidableEq

/-- The goal **done in the window `[lo, D]`** on the search instance `w`: for `search`, a robot
that is not faulty is at the target at a time in the window; for `evacuation`, every robot that
is not faulty is. -/
def EmergingGoal.By : EmergingGoal → (alg : SearchStrategy) → SearchInstance → ℝ → ℝ → Prop
  | .search, alg, w, lo, D => ∃ (i : Fin alg.k) (t : ℝ), i.val ∉ w.faulty ∧ lo ≤ t ∧ t ≤ D ∧
      alg.γ w alg.coins i t = w.hidden
  | .evacuation, alg, w, lo, D => ∀ i : Fin alg.k, i.val ∉ w.faulty → ∃ t : ℝ, lo ≤ t ∧ t ≤ D ∧
      alg.γ w alg.coins i t = w.hidden

/-- **A wider window keeps the goal done.** -/
theorem EmergingGoal.By.mono {g : EmergingGoal} {alg : SearchStrategy} {w : SearchInstance}
    {lo lo' D D' : ℝ} (h : g.By alg w lo D) (hlo : lo' ≤ lo) (hD : D ≤ D') :
    g.By alg w lo' D' := by
  cases g
  · obtain ⟨i, t, hf, h1, h2, h3⟩ := h
    exact ⟨i, t, hf, hlo.trans h1, h2.trans hD, h3⟩
  · intro i hi
    obtain ⟨t, h1, h2, h3⟩ := h i hi
    exact ⟨t, hlo.trans h1, h2.trans hD, h3⟩

/-- The **fully-informed deadline**: the claimed ratio times `max{d, tau}`. -/
noncomputable def informedDeadline (a : EStrategy) (e : EmergingInstance) : ℝ :=
  a.base.T * max (dist e.w.start e.w.hidden) e.tau

/-- The **emergence-aware deadline**: the claimed ratio times `tau + d`. -/
noncomputable def awareDeadline (a : EStrategy) (e : EmergingInstance) : ℝ :=
  a.base.T * (e.tau + dist e.w.start e.w.hidden)

/-- The goal is done on the trajectories of `e`, after the emergence, by the **fully-informed**
deadline (the booked measure, the survey's ratio).  A goal visit at a time `≥ tau` by a robot that
is not faulty is a detection (`DetectsAt`). -/
def withinInformed (g : EmergingGoal) (a : EStrategy) (e : EmergingInstance) : Prop :=
  g.By (a.slice e.tau) e.w e.tau (informedDeadline a e)

/-- The goal is done, after the emergence, by the **emergence-aware** deadline (auxiliary). -/
def withinAware (g : EmergingGoal) (a : EStrategy) (e : EmergingInstance) : Prop :=
  g.By (a.slice e.tau) e.w e.tau (awareDeadline a e)

/-- **The search goal within the fully-informed deadline is a detection.** -/
theorem withinInformed_search_detected {a : EStrategy} {e : EmergingInstance}
    (h : withinInformed .search a e) : Detected a e (informedDeadline a e) := by
  obtain ⟨i, t, hf, h1, h2, h3⟩ := h
  exact ⟨i, t, hf, h2, h1, h3⟩

/-- **The search goal within the fully-informed deadline forces a non-negative ratio.** -/
theorem withinInformed_search_T_nonneg {a : EStrategy} {e : EmergingInstance}
    (h : withinInformed .search a e) : 0 ≤ a.base.T := by
  obtain ⟨i, t, -, h1, h2, -⟩ := h
  have h2' : t ≤ a.base.T * max (dist e.w.start e.w.hidden) e.tau := h2
  have hm : 0 < max (dist e.w.start e.w.hidden) e.tau :=
    lt_of_lt_of_le one_pos (le_trans e.far (le_max_left _ _))
  have htau := e.tau_nonneg
  rcases le_or_gt 0 a.base.T with hT | hT
  · exact hT
  · have := mul_neg_of_neg_of_pos hT hm
    linarith

/-- **Fully-informed implies emergence-aware** (for a non-negative ratio): `max{d, tau} ≤ tau + d`. -/
theorem withinInformed.aware {g : EmergingGoal} {a : EStrategy} {e : EmergingInstance}
    (hT : 0 ≤ a.base.T) (h : withinInformed g a e) : withinAware g a e := by
  refine EmergingGoal.By.mono h le_rfl ?_
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_left e.tau_nonneg) (le_add_of_nonneg_right dist_nonneg)) hT

/-- **A team that never leaves the start does not solve** (non-vacuity of the goal): the target is
at distance at least `1` from the start. -/
theorem not_within_of_stays (g : EmergingGoal) {a : EStrategy} {e : EmergingInstance}
    (hne : ∃ i : Fin a.base.k, i.val ∉ e.w.faulty)
    (h : ∀ (i : Fin a.base.k) (t : ℝ), a.traj e i t = e.w.start) :
    ¬ withinInformed g a e := by
  have key : ∀ (i : Fin a.base.k) (t : ℝ), a.traj e i t ≠ e.w.hidden := by
    intro i t hγ
    have hfar := e.far
    rw [h i t] at hγ
    rw [hγ, dist_self] at hfar
    linarith
  cases g
  · rintro ⟨i, t, -, -, -, hγ⟩
    exact key i t hγ
  · intro hw
    obtain ⟨i, hi⟩ := hne
    obtain ⟨t, -, -, hγ⟩ := hw i hi
    exact key i t hγ

/-! ## The target present from the start -/

/-- The **classical reading** (target present, `tau = 0`): the goal done from time `0` by the claimed
ratio times the distance. -/
def PresentWithin (g : EmergingGoal) (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  g.By alg w 0 (alg.T * dist w.start w.hidden)

/-- `PresentWithin .search` is the engine's `within` of the goal `search` for a deterministic
strategy (`Assumptions/Family/LinearSearch/Goal/Search.lean`). -/
theorem presentWithin_search_iff (alg : SearchStrategy) (w : SearchInstance) :
    PresentWithin .search alg w ↔
      Assumptions.Family.LinearSearch.Goal.Search.meaning.within
        Assumptions.Model.Algorithm.Deterministic.meaning alg w :=
  Iff.rfl

/-- `PresentWithin .evacuation` is the engine's `within` of the goal `evacuation` for a
deterministic strategy (`Assumptions/Family/LinearSearch/Goal/Evacuation.lean`). -/
theorem presentWithin_evacuation_iff (alg : SearchStrategy) (w : SearchInstance) :
    PresentWithin .evacuation alg w ↔
      Assumptions.Family.LinearSearch.Goal.Evacuation.meaning.within
        Assumptions.Model.Algorithm.Deterministic.meaning alg w :=
  Iff.rfl

/-- **At `tau = 0` the emerging target is the classical one**: `max{d, 0} = d`, and the strategy
runs its slice at `0`. -/
theorem withinInformed_zero_iff (g : EmergingGoal) (a : EStrategy) (w : SearchInstance)
    (far : 1 ≤ dist w.start w.hidden) :
    withinInformed g a ⟨w, 0, le_refl 0, far⟩ ↔ PresentWithin g (a.slice 0) w := by
  show g.By (a.slice 0) w 0 (a.base.T * max (dist w.start w.hidden) 0) ↔
    g.By (a.slice 0) w 0 (a.base.T * dist w.start w.hidden)
  rw [max_eq_left dist_nonneg]

/-! ## The models -/

/-- An emerging strategy is **admissible** for the variant's parts: every slice is admissible for
the parts (team, start, speeds, domain, communication, faults, coins), and the strategy is causal
with respect to detections (`CausalE`: it reads neither the target nor `tau` before the first
detection). -/
def AdmissibleE (P : Compose.Parts) (a : EStrategy) : Prop :=
  (∀ tau : ℝ, 0 ≤ tau → Compose.Admissible P (a.slice tau)) ∧ CausalE a

/-- **An admissible search strategy that ignores the target is an admissible emerging
strategy.** -/
theorem admissibleE_ofStrategy {P : Compose.Parts} {b : SearchStrategy}
    (hb : Compose.Admissible P b)
    (h : ∀ w w' : SearchInstance, SameShape w w' → b.γ w b.coins = b.γ w' b.coins) :
    AdmissibleE P (EStrategy.ofStrategy b) :=
  ⟨fun _ _ => hb, causalE_of_oblivious (oblivious_ofStrategy h)⟩

/-- The **model with an emerging target**, for the variant's parts `P`, the goal `g` and a deadline
(the fully-informed or the emergence-aware one).  Worlds: emerging instances whose search instance
is well formed for `P`; algorithms: emerging strategies admissible for `P` (`AdmissibleE`); the real
measure is the claimed ratio. -/
noncomputable def emergingModelWith (asm : Assumptions) (P : Compose.Parts) (g : EmergingGoal)
    (deadline : EStrategy → EmergingInstance → ℝ) : Model where
  assumptions := asm
  World := { e : EmergingInstance // Compose.WellFormed P e.w }
  Algo := { a : EStrategy // AdmissibleE P a }
  goal a e := a.1.base.k = e.1.w.k ∧ ∃ D, g.By (a.1.slice e.1.tau) e.1.w e.1.tau D
  Solves a e := g.By (a.1.slice e.1.tau) e.1.w e.1.tau (deadline a.1 e.1)
  team e := e.1.w.k
  size e := e.1.w.exits.card
  edges _ := 0
  degree _ := 2
  agents a := a.1.base.k
  colours _ := 0
  bits _ _ := 0
  time a _ := Nat.ceil a.1.base.T
  cost a _ := a.1.base.T
  admits a e := e.1.w.k = a.1.base.k
  realParam p e := searchParam p e.1.w

/-- The **fully-informed model** (the booked measure, the survey's ratio). -/
noncomputable def emergingModel (asm : Assumptions) (P : Compose.Parts) (g : EmergingGoal) :
    Model :=
  emergingModelWith asm P g informedDeadline

/-- The **emergence-aware model** (auxiliary). -/
noncomputable def emergingModelAware (asm : Assumptions) (P : Compose.Parts) (g : EmergingGoal) :
    Model :=
  emergingModelWith asm P g awareDeadline

/-- The model **carries the assumptions it is given**. -/
theorem emergingModel_assumptions (asm : Assumptions) (P : Compose.Parts) (g : EmergingGoal) :
    (emergingModel asm P g).assumptions = asm := rfl

/-- **Solving in the fully-informed model is `withinInformed`.** -/
theorem emergingModel_solves_iff {asm : Assumptions} {P : Compose.Parts} {g : EmergingGoal}
    (a : (emergingModel asm P g).Algo) (e : (emergingModel asm P g).World) :
    (emergingModel asm P g).Solves a e ↔ withinInformed g a.1 e.1 :=
  Iff.rfl

/-! ## Transfers -/

/-- **Classical lower bounds transfer** (the adversary takes `tau = 0`): a lower bound `r` on the
classical model of the same parts is a lower bound on the fully-informed emerging model.  The
strategy's slice at `0` is admissible for the classical model (`AdmissibleE`).  The hypotheses
are the readings of the parts:

* `hfar`: well-formed instances have `|x| ≥ 1`.  The classical line parts do **not** admit
  `|x| < 1`: the domain `line` (`Assumptions/Family/Domain/Line.lean`) requires `start = 0`,
  `hidden 1 = 0` and `LineExit (hidden 0)`, i.e. `1 ≤ |hidden 0|`; so at 2b `hfar` follows from
  `P.domain.ok` (a conjunct of `Compose.WellFormed`) and `dist 0 x = |x 0|` for a point of the axis.
* `hS`: the classical goal is `PresentWithin g` (for the line-search goals with a deterministic
  strategy this is `presentWithin_search_iff`, `presentWithin_evacuation_iff`, under the
  deadline of the parts);
* `hM`: the classical measure is the claimed ratio. -/
theorem rneeds_of_present {asm asm' : Assumptions} {P : Compose.Parts} {g : EmergingGoal} {r : ℝ}
    (hfar : ∀ w : SearchInstance, Compose.WellFormed P w → 1 ≤ dist w.start w.hidden)
    (hS : ∀ (alg : SearchStrategy) (w : SearchInstance),
      P.readings.solves alg w ↔ PresentWithin g alg w)
    (hM : ∀ (alg : SearchStrategy) (w : SearchInstance), P.readings.measure alg w = alg.T)
    (h : RNeeds (Compose.modelOf asm P.readings) r) :
    RNeeds (emergingModel asm' P g) r := by
  intro a hsolve ε hε
  let b : (Compose.modelOf asm P.readings).Algo :=
    (⟨a.1.slice 0, a.2.1 0 le_rfl⟩ : { b : SearchStrategy // Compose.Admissible P b })
  have hsolve' : ∀ w : (Compose.modelOf asm P.readings).World,
      (Compose.modelOf asm P.readings).admits b w →
      (Compose.modelOf asm P.readings).Solves b w := by
    intro w hk
    have hw : Compose.WellFormed P w.1 := w.2
    have hE := hsolve
      (⟨⟨w.1, 0, le_refl 0, hfar w.1 hw⟩, hw⟩ : { e : EmergingInstance // Compose.WellFormed P e.w })
      hk
    exact (hS (a.1.slice 0) w.1).2 ((withinInformed_zero_iff g a.1 w.1 (hfar w.1 hw)).1 hE)
  obtain ⟨w, hw⟩ := h b hsolve' ε hε
  have hwf : Compose.WellFormed P w.1 := w.2
  refine ⟨(⟨⟨w.1, 0, le_refl 0, hfar w.1 hwf⟩, hwf⟩ :
    { e : EmergingInstance // Compose.WellFormed P e.w }), ?_⟩
  have hc : (Compose.modelOf asm P.readings).cost b w = a.1.base.T := by
    show (a.1.slice 0).dist.expect (fun _ => P.readings.measure (a.1.slice 0) w.1) = a.1.base.T
    rw [SearchDistribution.expect_const, hM]
    rfl
  rw [hc] at hw
  exact hw

/-- A search strategy **revisits every point in time**: on every well-formed instance of its team
with `|x| ≥ 1`, and for every time `s ≥ 0`, the goal is done in the window `[s, T · max{d, s}]`.
This is a property of the (oblivious) trajectories alone (no `tau` in it). -/
def Revisits (g : EmergingGoal) (P : Compose.Parts) (alg : SearchStrategy) : Prop :=
  ∀ w : SearchInstance, Compose.WellFormed P w → w.k = alg.k → 1 ≤ dist w.start w.hidden →
    ∀ s : ℝ, 0 ≤ s → g.By alg w s (alg.T * max (dist w.start w.hidden) s)

/-- **A strategy that revisits every point solves every emerging instance** within the
fully-informed deadline. -/
theorem withinInformed_of_revisits {g : EmergingGoal} {P : Compose.Parts} {alg : SearchStrategy}
    (h : Revisits g P alg) (e : EmergingInstance) (he : Compose.WellFormed P e.w)
    (hk : e.w.k = alg.k) : withinInformed g (EStrategy.ofStrategy alg) e :=
  h e.w he hk e.far e.tau e.tau_nonneg

/-- **Upper bounds from revisiting strategies**: an admissible search strategy that ignores the
target and revisits every point, on a model with an admitted instance, meets the claim
`cost ≤ T`. -/
theorem rclaim_of_revisits {asm : Assumptions} {P : Compose.Parts} {g : EmergingGoal}
    (alg : SearchStrategy) (hadm : Compose.Admissible P alg)
    (hobl : ∀ w w' : SearchInstance, SameShape w w' → alg.γ w alg.coins = alg.γ w' alg.coins)
    (hrev : Revisits g P alg)
    (hne : ∃ e : EmergingInstance, Compose.WellFormed P e.w ∧ e.w.k = alg.k) :
    RClaim (emergingModel asm P g) Bound.finite Bound.finite Bound.finite
      (RBound.atMost alg.T) := by
  obtain ⟨e, he, hk⟩ := hne
  refine ⟨(⟨EStrategy.ofStrategy alg, admissibleE_ofStrategy hadm hobl⟩ :
      { a : EStrategy // AdmissibleE P a }), trivial, trivial, trivial,
    fun _ => le_refl _,
    ⟨(⟨e, he⟩ : { e : EmergingInstance // Compose.WellFormed P e.w }), hk⟩, ?_⟩
  intro w hk'
  exact withinInformed_of_revisits hrev w.1 w.2 hk'

end MobilityMatters.Assemble.Search.Emergence
