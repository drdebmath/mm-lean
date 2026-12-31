module

public import MobilityMatters.Assemble.Plane.ExpectedTime
public import MobilityMatters.Common.Schedule
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Probabilistic goals of coin-driven runs in the plane (task #392, Step 2)

ADDITIVE MODULE: no existing declaration is changed.  It reads the coin-driven runs of task #66
(`Assemble/Plane/RandomizedRuns.lean`, `Assemble/Plane/ExpectedTime.lean`: fresh fair coins every
round, the law `coinLaw`) against an **adaptive** adversary, and gives the two probabilistic claim
shapes of the approved Step-1 contract (coordinator ruling 6 Dec 2026): "with probability 1 the goal
is reached" and "the expected time is at most `B`".  Generic in the goal: no family is imported.

* **D1 timing.** `Past t ω ω'`: the coins of the rounds `< t` agree; `UpTo t := Past (t + 1)`.
  A decision `f : CoinOutcome k → ℕ → α` is `BeforeCoins` if `f ω t` reads only the coins of the
  rounds before `t`, `AfterDest` if it reads only those of the rounds `≤ t` (it is taken after the
  destinations of round `t`).  Coins of later rounds are never visible.
* **D2 adversary** `AdaptAdv k`: the schedule and the frames are `BeforeCoins` (fixed before the
  *Look*/*Compute* of round `t`); the non-rigid travel is `AfterDest` (chosen after the destination,
  [Efrima2009Partition] p.1356); the crashed robots are `AfterDest` and monotone in `t` (a crashed
  robot stays visible and never moves again, [Efrima2009Partition] p.1357).  `AdaptAdv.Fair`: every
  schedule is fair and activates a nonempty set in every round; `CrashBound f`: at most `f k`
  crashed robots.  `ofOblivious` embeds the coin-independent adversary `CoinAdv` of #66.
* **D3 run** `adaptRun`: round `t` is #66's `coinStep` with the active set `sched ω t \ crashed ω t`,
  the frames centred at the robots and the fresh tapes `ω.tape t`.
* **D4 probability 1** without assuming the program measurable: `ProbOne μ G` (a measurable set of
  measure `1` on which `G` holds), `FailsPos μ G` (a measurable set of positive measure on which `G`
  fails); `ProbOne` is `∀ᵐ` whenever `{G}` is measurable (`probOne_iff_ae`).
* **D5 time.** `hitEpochs σ Q run` (epochs, `epochsUpTo` of #66) and `hitRounds Q run` (raw rounds) of
  the first round whose configuration satisfies `Q`, `⊤` if there is none; `expHitEpochs`,
  `expHitRounds`: their lower integrals under `coinLaw k`, so a run that never hits on a set of
  positive measure gives `⊤`.  Units: an epoch is the "round" of [Clement2010Cost] fn.4 p.6; raw
  rounds are the "cycles" of [Efrima2009Partition] p.1365.
* **D6 claim shapes.** `SolvesAS d vis mv f Start G` and `ExpEpochsLe d vis mv f Start Q B`.
  Clarification of the contract's `ExpEpochsLe`: it carries the same crash bound `f` as `SolvesAS`
  (the contract's shape had no crash clause; without one an adversary crashing every robot defeats
  every program, and the scattering variants have `f = 0`).  0 colours: a `CoinProgram` has a
  trivial light.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| contract D1 | `Past`, `UpTo`, `BeforeCoins`, `AfterDest`, `BeforeCoins.afterDest` | DEFINED / PROVED |
| contract D2 | `AdaptAdv`, `AdaptAdv.Fair`, `CrashBound`, `ofOblivious` | DEFINED |
| contract D3 | `adaptRun`; later coins invisible: `adaptRun_past` | DEFINED / PROVED |
| contract D4 | `ProbOne`, `FailsPos`, `probOne_iff_ae` | DEFINED / PROVED |
| contract D5 | `hitEpochs`, `hitRounds`, `expHitEpochs`, `expHitRounds` | DEFINED |
| contract D6 | `correct`, `SolvesAS`, `ExpEpochsLe` | DEFINED |
| sanity (a) | `adaptRun_ofOblivious` (and `fair_ofOblivious_iff`, `crashBound_ofOblivious`) | PROVED |
| sanity (b) | `hitEpochs_isScattered`, `expHitEpochs_ofOblivious` (= #66 `expRounds`) | PROVED |
| sanity (c) | `ProbOne.not_failsPos` | PROVED |
| sanity (d) | `idle_failsPos_scatter` (idle program, gathered start, `k ≥ 2`, every adversary) | PROVED |
| sanity (e) | `fsyncAdv`, `fsyncAdv_fair` (`k ≥ 1`), `fsyncAdv_crashBound` | PROVED |
| sanity (f) | `hitEpochs_eq_zero`, `hitRounds_eq_zero`, `expHitEpochs_eq_zero`, `expHitRounds_eq_zero` | PROVED |
| [Efrima2009Partition] Prop 2.18 p.1365 (R5), R6 | `obligation_Efrima2009Partition_randomized_ssync_0`, `obligation_optimal_colours_randomized_ssync` | NOT STATED here (coordinator 2b routing) |
| [Dieudonne2009Scatter] Thm 5 p.5; [Clement2010Cost] Lemma 4 p.10 | scattering `ssync_randomized` rows | NOT STATED here (coordinator 2b; Clement bound awaits the survey-data decision) |
-/

namespace MobilityMatters.Assemble.Plane.CoinRuns

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering

noncomputable section

/-! ## D1: timing of the adversary's decisions -/

/-- The coins of the rounds before `t` agree. -/
def Past {k : ℕ} (t : ℕ) (ω ω' : CoinOutcome k) : Prop :=
  ∀ r < t, ∀ (i : Fin k) (b : ℕ), ω (r, i, b) = ω' (r, i, b)

/-- The coins of the rounds up to and including `t` agree. -/
def UpTo {k : ℕ} (t : ℕ) (ω ω' : CoinOutcome k) : Prop := Past (t + 1) ω ω'

/-- A decision of round `t` taken **before the coins of round `t`**: it reads only the coins of the
earlier rounds. -/
def BeforeCoins {k : ℕ} {α : Type*} (f : CoinOutcome k → ℕ → α) : Prop :=
  ∀ t ω ω', Past t ω ω' → f ω t = f ω' t

/-- A decision of round `t` taken **after the destinations of round `t`**: it reads the coins of
the rounds `≤ t`, never later ones. -/
def AfterDest {k : ℕ} {α : Type*} (f : CoinOutcome k → ℕ → α) : Prop :=
  ∀ t ω ω', UpTo t ω ω' → f ω t = f ω' t

theorem BeforeCoins.afterDest {k : ℕ} {α : Type*} {f : CoinOutcome k → ℕ → α}
    (h : BeforeCoins f) : AfterDest f :=
  fun t ω ω' hp => h t ω ω' (fun r hr => hp r (Nat.lt_succ_of_lt hr))

/-! ## D2: the adaptive adversary -/

/-- The **adaptive adversary** of a coin-driven run: schedule and frames fixed before the coins of
the round, travel and crashes chosen after the destinations, crashes permanent. -/
structure AdaptAdv (k : ℕ) where
  /-- the robots activated in each round -/
  sched : CoinOutcome k → RoundSchedule (Fin k)
  /-- the orientation and unit of each robot's frame in each round (origin ignored) -/
  frames : CoinOutcome k → ℕ → Fin k → Frame
  /-- the non-rigid stop of each robot in each round -/
  travel : CoinOutcome k → ℕ → Fin k → ℝ
  /-- the robots crashed by round `t` -/
  crashed : CoinOutcome k → ℕ → Set (Fin k)
  sched_before : BeforeCoins (fun ω t => sched ω t)
  frames_before : BeforeCoins frames
  travel_after : AfterDest travel
  crashed_after : AfterDest crashed
  crashed_mono : ∀ ω, Monotone (crashed ω)

/-- Fairness: for every coin outcome the schedule is fair and activates a nonempty set in every
round (SSYNC). -/
def AdaptAdv.Fair {k : ℕ} (adv : AdaptAdv k) : Prop :=
  ∀ ω, (adv.sched ω).Fair ∧ ∀ t, (adv.sched ω t).Nonempty

/-- At most `f k` robots are ever crashed. -/
def CrashBound (f : ℕ → ℕ) {k : ℕ} (adv : AdaptAdv k) : Prop :=
  ∀ ω t, (adv.crashed ω t).ncard ≤ f k

/-- The coin-independent adversary of #66, with no crash. -/
def ofOblivious {k : ℕ} (a : CoinAdv k) : AdaptAdv k where
  sched := fun _ => a.sched
  frames := fun _ => a.frames
  travel := fun _ => a.travel
  crashed := fun _ _ => ∅
  sched_before := fun _ _ _ _ => rfl
  frames_before := fun _ _ _ _ => rfl
  travel_after := fun _ _ _ _ => rfl
  crashed_after := fun _ _ _ _ => rfl
  crashed_mono := fun _ => monotone_const

theorem fair_ofOblivious_iff {k : ℕ} (a : CoinAdv k) :
    (ofOblivious a).Fair ↔ IsSSync a.sched := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h (fun _ => false)
    exact ⟨h2, h1⟩
  · intro h _
    exact ⟨h.2, h.1⟩

theorem crashBound_ofOblivious (f : ℕ → ℕ) {k : ℕ} (a : CoinAdv k) :
    CrashBound f (ofOblivious a) := by
  intro ω t
  simp [ofOblivious]

/-! ## D3: the run against an adaptive adversary -/

/-- The robots that execute a cycle in round `t`: activated and not crashed. -/
def AdaptAdv.active {k : ℕ} (adv : AdaptAdv k) (ω : CoinOutcome k) (t : ℕ) : Set (Fin k) :=
  adv.sched ω t \ adv.crashed ω t

/-- The engine's per-round adversary choice of round `t`: frames centred at the robots. -/
def AdaptAdv.planeAdv {k : ℕ} (adv : AdaptAdv k) (ω : CoinOutcome k) (t : ℕ) (c : Config k) :
    PlaneAdv k where
  frames := fun i => { adv.frames ω t i with origin := c i }
  travel := adv.travel ω t

/-- The **coin-driven run against an adaptive adversary**. -/
def adaptRun {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (s : Config k) (adv : AdaptAdv k) (ω : CoinOutcome k) : ℕ → Config k
  | 0 => s
  | t + 1 => coinStep vis mv A (adv.active ω t) (adv.planeAdv ω t (adaptRun vis mv A s adv ω t))
      (ω.tape t) (adaptRun vis mv A s adv ω t)

@[simp] theorem adaptRun_zero {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : AdaptAdv k) (ω : CoinOutcome k) :
    adaptRun vis mv A s adv ω 0 = s := rfl

theorem adaptRun_succ {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : AdaptAdv k) (ω : CoinOutcome k) (t : ℕ) :
    adaptRun vis mv A s adv ω (t + 1) =
      coinStep vis mv A (adv.active ω t) (adv.planeAdv ω t (adaptRun vis mv A s adv ω t))
        (ω.tape t) (adaptRun vis mv A s adv ω t) := rfl

/-- **Coins of later rounds are never visible**: the configuration at round `t` depends only on
the coins of the rounds before `t`. -/
theorem adaptRun_past {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : AdaptAdv k) :
    ∀ t (ω ω' : CoinOutcome k), Past t ω ω' →
      adaptRun vis mv A s adv ω t = adaptRun vis mv A s adv ω' t
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
    have h' : Past t ω ω' := fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hc := adaptRun_past vis mv A s adv t ω ω' h'
    have hs : adv.sched ω t = adv.sched ω' t := adv.sched_before t ω ω' h'
    have hf : adv.frames ω t = adv.frames ω' t := adv.frames_before t ω ω' h'
    have htr : adv.travel ω t = adv.travel ω' t := adv.travel_after t ω ω' h
    have hcr : adv.crashed ω t = adv.crashed ω' t := adv.crashed_after t ω ω' h
    have htape : ω.tape t = ω'.tape t := by
      funext i b
      exact h t (Nat.lt_succ_self t) i b
    have hact : adv.active ω t = adv.active ω' t := by
      unfold AdaptAdv.active
      rw [hs, hcr]
    have hpa : ∀ c, adv.planeAdv ω t c = adv.planeAdv ω' t c := by
      intro c
      unfold AdaptAdv.planeAdv
      rw [hf, htr]
    rw [adaptRun_succ, adaptRun_succ, hc, htape, hact, hpa]

/-- **Sanity (a)**: against a coin-independent adversary the run is #66's `coinRun`. -/
theorem adaptRun_ofOblivious {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (a : CoinAdv k) (ω : CoinOutcome k) :
    adaptRun vis mv A s (ofOblivious a) ω = coinRun vis mv A s a ω := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : (ofOblivious a).active ω t = a.sched t := Set.sdiff_empty
    have h2 : ∀ c, (ofOblivious a).planeAdv ω t c = a.planeAdv t c := fun _ => rfl
    rw [adaptRun_succ, coinRun_succ, ih, h1, h2]

/-- The idle program never moves a robot, against any adaptive adversary. -/
theorem adaptRun_idle {d : Multiplicity} (vis : Visibility) (mv : Movement) {k : ℕ}
    (s : Config k) (adv : AdaptAdv k) (ω : CoinOutcome k) :
    ∀ t, adaptRun vis mv (idle d) s adv ω t = s
  | 0 => rfl
  | t + 1 => by
    rw [adaptRun_succ, adaptRun_idle vis mv s adv ω t]
    funext i
    by_cases hi : i ∈ adv.active ω t
    · rw [coinStep_active vis mv _ _ _ _ hi]
      cases mv with
      | rigid => simp [planeMove, idle, Frame.toGlobal_toLocal]
      | nonRigid δ => simp [planeMove, idle, Frame.toGlobal_toLocal, stopPoint_self]
    · exact coinStep_inactive vis mv _ _ _ _ hi

/-! ## D4: probability one -/

/-- **With probability 1**: `G` holds on a measurable set of measure `1`.  No measurability of
`{ω | G ω}` (hence of the program) is assumed. -/
def ProbOne {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Ω → Prop) : Prop :=
  ∃ S, MeasurableSet S ∧ μ S = 1 ∧ ∀ ω ∈ S, G ω

/-- **Fails with positive probability**: `G` fails on a measurable set of positive measure. -/
def FailsPos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Ω → Prop) : Prop :=
  ∃ S, MeasurableSet S ∧ 0 < μ S ∧ ∀ ω ∈ S, ¬ G ω

/-- `ProbOne` is "almost surely" when the event is measurable. -/
theorem probOne_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → Prop} (hG : MeasurableSet {ω | G ω}) : ProbOne μ G ↔ ∀ᵐ ω ∂μ, G ω := by
  constructor
  · rintro ⟨S, hS, h1, hGS⟩
    have h0 : μ Sᶜ = 0 := by
      rw [measure_compl hS (measure_ne_top μ S), measure_univ, h1, tsub_self]
    rw [ae_iff]
    exact measure_mono_null (fun ω hω hωS => hω (hGS ω hωS)) h0
  · intro h
    exact ⟨{ω | G ω}, hG, (prob_compl_eq_zero_iff hG).1 (ae_iff.1 h), fun ω hω => hω⟩

/-- **Sanity (c)**: probability 1 excludes failure with positive probability. -/
theorem ProbOne.not_failsPos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → Prop} (h : ProbOne μ G) : ¬ FailsPos μ G := by
  rintro ⟨T, hT, hpos, hnG⟩
  obtain ⟨S, hS, h1, hGS⟩ := h
  have hsub : T ⊆ Sᶜ := fun ω hω hωS => hnG ω hω (hGS ω hωS)
  have h0 : μ Sᶜ = 0 := by
    rw [measure_compl hS (measure_ne_top μ S), measure_univ, h1, tsub_self]
  exact lt_irrefl (0 : ℝ≥0∞) (hpos.trans_le ((measure_mono hsub).trans h0.le))

/-! ## D5: hitting times -/

/-- The **epochs until the run first satisfies `Q`**; `⊤` if it never does. -/
def hitEpochs {k : ℕ} (σ : RoundSchedule (Fin k)) (Q : Config k → Prop) (run : ℕ → Config k) :
    ℕ∞ :=
  ⨅ (t : ℕ) (_ : Q (run t)), ((epochsUpTo σ t : ℕ) : ℕ∞)

/-- The **rounds until the run first satisfies `Q`**; `⊤` if it never does. -/
def hitRounds {k : ℕ} (Q : Config k → Prop) (run : ℕ → Config k) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : Q (run t)), ((t : ℕ) : ℕ∞)

/-- The **expected epochs** until `Q` (lower integral under `coinLaw`). -/
def expHitEpochs {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d)
    {k : ℕ} (s : Config k) (adv : AdaptAdv k) (Q : Config k → Prop) : ℝ≥0∞ :=
  ∫⁻ ω, ((hitEpochs (adv.sched ω) Q (adaptRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) ∂(coinLaw k)

/-- The **expected rounds** until `Q` (lower integral under `coinLaw`). -/
def expHitRounds {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d)
    {k : ℕ} (s : Config k) (adv : AdaptAdv k) (Q : Config k → Prop) : ℝ≥0∞ :=
  ∫⁻ ω, ((hitRounds Q (adaptRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) ∂(coinLaw k)

/-- **Sanity (b)**: the hitting time of "scattered" is #66's `scatterEpochs`. -/
theorem hitEpochs_isScattered {k : ℕ} (σ : RoundSchedule (Fin k)) (run : ℕ → Config k) :
    hitEpochs σ IsScattered run = scatterEpochs σ run := rfl

/-- **Sanity (b)**: against a coin-independent adversary the expected epochs to scatter are
#66's `expRounds`. -/
theorem expHitEpochs_ofOblivious {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (a : CoinAdv k) :
    expHitEpochs vis mv A s (ofOblivious a) IsScattered = expRounds vis mv A s a := by
  unfold expHitEpochs expRounds
  simp only [adaptRun_ofOblivious]
  rfl

theorem hitEpochs_eq_zero {k : ℕ} (σ : RoundSchedule (Fin k)) {Q : Config k → Prop}
    {run : ℕ → Config k} (h : Q (run 0)) : hitEpochs σ Q run = 0 := by
  apply le_antisymm _ (zero_le)
  exact (iInf₂_le 0 h).trans (by simp)

theorem hitRounds_eq_zero {k : ℕ} {Q : Config k → Prop} {run : ℕ → Config k}
    (h : Q (run 0)) : hitRounds Q run = 0 := by
  apply le_antisymm _ (zero_le)
  exact (iInf₂_le 0 h).trans (by simp)

/-- **Sanity (f)**: a start that already satisfies the goal takes `0` expected epochs. -/
theorem expHitEpochs_eq_zero {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} {s : Config k} (adv : AdaptAdv k) {Q : Config k → Prop}
    (hs : Q s) : expHitEpochs vis mv A s adv Q = 0 := by
  unfold expHitEpochs
  have h : ∀ ω, ((hitEpochs (adv.sched ω) Q (adaptRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) = 0 := by
    intro ω
    rw [hitEpochs_eq_zero (adv.sched ω) (run := adaptRun vis mv A s adv ω) hs]
    simp
  simp [h]

/-- **Sanity (f)**, raw rounds. -/
theorem expHitRounds_eq_zero {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} {s : Config k} (adv : AdaptAdv k) {Q : Config k → Prop}
    (hs : Q s) : expHitRounds vis mv A s adv Q = 0 := by
  unfold expHitRounds
  have h : ∀ ω, ((hitRounds Q (adaptRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) = 0 := by
    intro ω
    rw [hitRounds_eq_zero (run := adaptRun vis mv A s adv ω) hs]
    simp
  simp [h]

/-! ## D6: claim shapes -/

/-- The robots never crashed. -/
def correct {k : ℕ} (adv : AdaptAdv k) (ω : CoinOutcome k) : Set (Fin k) :=
  {i | ∀ t, i ∉ adv.crashed ω t}

/-- **Solves with probability 1**: one coin program such that, for every team size, admitted start,
fair adversary with at most `f k` crashes, the goal `G` (which reads the correct robots and the run)
holds with probability 1. -/
def SolvesAS (d : Multiplicity) (vis : Visibility) (mv : Movement) (f : ℕ → ℕ)
    (Start : (k : ℕ) → Config k → Prop)
    (G : (k : ℕ) → Set (Fin k) → (ℕ → Config k) → Prop) : Prop :=
  ∃ A : CoinProgram d, ∀ k (s : Config k), Start k s → ∀ adv : AdaptAdv k, adv.Fair →
    CrashBound f adv →
      ProbOne (coinLaw k) (fun ω => G k (correct adv ω) (adaptRun vis mv A s adv ω))

/-- **Expected epochs at most `B`**: one coin program whose expected epochs until `Q` are at most
`B k` from every admitted start against every fair adversary with at most `f k` crashes. -/
def ExpEpochsLe (d : Multiplicity) (vis : Visibility) (mv : Movement) (f : ℕ → ℕ)
    (Start : (k : ℕ) → Config k → Prop) (Q : (k : ℕ) → Config k → Prop) (B : ℕ → ℝ≥0∞) : Prop :=
  ∃ A : CoinProgram d, ∀ k (s : Config k) (adv : AdaptAdv k), Start k s → adv.Fair →
    CrashBound f adv → expHitEpochs vis mv A s adv (Q k) ≤ B k

/-! ## Sanity (d), (e) -/

/-- **Sanity (d)**: positive-probability failure.  The idle program on a gathered start with at
least two robots is never scattered, so it fails "eventually always scattered" on the whole space,
against every adversary. -/
theorem idle_failsPos_scatter (d : Multiplicity) (vis : Visibility) (mv : Movement) {k : ℕ}
    (hk : 2 ≤ k) (p : P) (adv : AdaptAdv k) :
    FailsPos (coinLaw k) (fun ω => ∃ T, ∀ t ≥ T,
      IsScattered (adaptRun vis mv (idle d) (fun _ => p) adv ω t)) := by
  refine ⟨Set.univ, MeasurableSet.univ, by simp, ?_⟩
  rintro ω - ⟨T, hT⟩
  have h := hT T le_rfl
  rw [adaptRun_idle] at h
  have hinj : Function.Injective (fun _ : Fin k => p) := h
  have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := hinj rfl
  simp [Fin.ext_iff] at h01

/-- An FSYNC adaptive adversary: every robot active, fixed compass frames, full travel, no crash. -/
def fsyncAdv (k : ℕ) : AdaptAdv k where
  sched := fun _ _ => Set.univ
  frames := fun _ _ _ => compassFrame
  travel := fun _ _ _ => 1
  crashed := fun _ _ => ∅
  sched_before := fun _ _ _ _ => rfl
  frames_before := fun _ _ _ _ => rfl
  travel_after := fun _ _ _ _ => rfl
  crashed_after := fun _ _ _ _ => rfl
  crashed_mono := fun _ => monotone_const

/-- **Sanity (e)**: an admitted adversary: `fsyncAdv k` is fair for every `k ≥ 1`. -/
theorem fsyncAdv_fair {k : ℕ} (hk : 1 ≤ k) : (fsyncAdv k).Fair := by
  intro ω
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨fun a t => ⟨t, le_rfl, Set.mem_univ a⟩, fun _ => Set.univ_nonempty⟩

theorem fsyncAdv_crashBound (f : ℕ → ℕ) (k : ℕ) : CrashBound f (fsyncAdv k) := by
  intro ω t
  simp [fsyncAdv]

end

end MobilityMatters.Assemble.Plane.CoinRuns
