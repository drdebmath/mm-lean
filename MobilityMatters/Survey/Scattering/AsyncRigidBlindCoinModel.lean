module

public import MobilityMatters.Assemble.Plane.AsyncCoinRuns
public import MobilityMatters.Survey.Scattering.Goal
public import MobilityMatters.Formalization.Claims.Scattering.AsyncRigidBlind
public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The model of `scattering/async-rigid-blind` with coins (hub task #7065)

HAND-WRITTEN leaf model over the ASYNC coin runs (`Assemble/Plane/AsyncCoinRuns.lean`). The generated
model of the variant has no coins, which makes its rows false (`Rows/AsyncRigidBlindRemaining.lean`).
The proofs are in `AsyncRigidBlindCoins.lean`. Contract approved on #7065, 24 Dec 2026.

**Source.** [Lechine2019Asynchronous], arXiv 1905.09177: the model pp. 2-4, Algorithm 1 p. 7,
Theorem 2 p. 9, rounds and Theorem 5 p. 16.

## The model `model_async_rigid_blind_coins`

* `Algo = BlindAlgo`: from the bit "another robot is on my point" (local weak multiplicity, p. 2) and
  the fresh tape of the cycle, a destination in local coordinates, reached by a straight move (p. 2).
  Blind by type: no other position reaches the program. The robots are not given `n`.
* `World = BlindWorld`: `n` and the start; all are admitted, shared points included (p. 2).
* `Solves` (= `goal`): against every allowed scheduler, with probability 1 the positions become
  distinct and stay so (`Specs.Scatters`; the source's APART reached and kept, p. 5).
* `Allowed`: rigid moves; with probability 1 every robot is activated infinitely often (p. 4); and
  `SeesConfigurations`: the scheduler decides from the history without the raw tapes, as the source's
  `σ : C* → C` does, whose configurations hold no coins (pp. 3-4). Without this premise a scheduler
  that is not measurable could encode later coins (argued on #7065, not in Lean). The scheduler picks
  the frame of every cycle, reflections and unit included (p. 4).
* `team = teamAt = size = n`, the source's `n`; not the number of occupied points.
* `colours = 0`, `bits = 0` **by type**: no light, nothing kept between cycles. **Not counted:** the
  coins (Theorem 6 is not a row). `edges = degree = agents = 0` are not costs: there is no graph, and
  the shapes read `teamAt`.
* `time`: the least `m` such that against every allowed scheduler the expected number of rounds
  completed when the robots are apart for good is at most `m` (`ExpRoundsLe`, a lower integral). A
  round (p. 16) is a smallest fragment in which every robot does a whole Look-Compute-Move cycle.
  An unfinished round is not counted: at most 1 less than the source. Without such an `m`,
  `timeBounded` fails and `time` is the junk value 0, so read `time` only with `timeBounded`.

**Deviations.** Runs start with all robots at rest (Theorem 1, p. 5, also allows moving robots).
*Look* and *Compute* are separate events, so there are more schedulers than in the source.

## Status

| Source | Lean name | Status |
|---|---|---|
| the variant's assumptions | `model_async_rigid_blind_coins_assumptions` | PROVED |
| Algorithm 1 (p. 7) | `algorithm1`, `Dests` | DEFINED |
| "such a sequence does exist" (p. 7), rational points | `circleDests` | DEFINED, its properties PROVED |
| an allowed scheduler exists, for every algorithm and `n ≥ 1` | `serialAdv_allowed` | PROVED |
| a failing algorithm, two robots on one point | `stay_fails`, `stay_unbounded` | PROVED |
| Theorems 2 and 5, the rows | see `AsyncRigidBlindCoins.lean` | |
-/

namespace MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)

open Classical

noncomputable section

/-! ## Algorithms, instances, scheduler -/

/-- A **blind** randomized algorithm: from the bit "another robot is on my point" (local weak
multiplicity, p. 2) and the fresh tape of this cycle, the destination in local coordinates. -/
abbrev BlindAlgo := Bool → Coin → P

/-- The bit "another robot is on my point", read off the view. -/
def crowded (v : Plane.View .weak) : Bool := decide ((v.own, Occupancy.multiple) ∈ v.seen)

/-- The program of the coin runs: the straight move to the chosen destination (p. 2). -/
def BlindAlgo.program (A : BlindAlgo) : CurveProgram .weak := fun v τ => segCurve (A (crowded v) τ)

/-- The phase without the raw tape: the destination (the curve) stays visible. -/
def hidePhase {k : ℕ} : CPhase k → CPhase k
  | .moving st fr γ s _ => .moving st fr γ s fun _ => false
  | φ => φ

/-- The state without the raw tapes. -/
def hideTape {k : ℕ} (S : CState k) : CState k := { S with phase := fun i => hidePhase (S.phase i) }

/-- **The scheduler sees configurations** (pp. 3-4, `σ : C* → C`): its decision depends on the
history of positions, phases, frames and destinations, not on the raw coins. -/
def SeesConfigurations {k : ℕ} (adv : CAdv k) : Prop :=
  ∀ t h h', h.map hideTape = h'.map hideTape → adv t h = adv t h'

/-- An instance: `n` robots and their start; several robots may share a point (p. 2). -/
structure BlindWorld where
  /-- the number of robots -/
  n : ℕ
  /-- the initial positions -/
  start : Config n

/-- Along the outcome `ω` every robot completes infinitely many cycles (p. 4). -/
def FairAt (A : CurveProgram .weak) {k : ℕ} (s : Config k) (adv : CAdv k) (ω : CoinOutcome k) :
    Prop :=
  ∀ i T, ∃ t ≥ T, evAt A adv s ω t = .arrive i ∧ ((crun A adv s ω t).phase i).IsMoving

/-- **The allowed schedulers**: they see configurations, moves are rigid, and with probability 1
every robot is activated infinitely often (p. 4). The frame of every cycle is the scheduler's. -/
def Allowed (A : BlindAlgo) (w : BlindWorld) (adv : CAdv w.n) : Prop :=
  SeesConfigurations adv ∧ Rigid A.program w.start adv ∧
    ProbOne (coinLaw w.n) (FairAt A.program w.start adv)

/-- **Scattering with probability 1** against every allowed scheduler. -/
def SolvesBlind (A : BlindAlgo) (w : BlindWorld) : Prop :=
  ∀ adv : CAdv w.n, Allowed A w adv →
    ProbOne (coinLaw w.n) fun ω => Scatters (posRun A.program adv w.start ω)

/-! ## Rounds (p. 16) -/

/-- Robot `i` performs a whole Look-Compute-Move cycle inside the events `[s, u)`. -/
def FullCycle (A : CurveProgram .weak) {k : ℕ} (s₀ : Config k) (adv : CAdv k) (ω : CoinOutcome k)
    (s u : ℕ) (i : Fin k) : Prop :=
  ∃ t₁ t₂ fr, s ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < u ∧ evAt A adv s₀ ω t₁ = .look i fr ∧
    (crun A adv s₀ ω t₁).phase i = .idle ∧ evAt A adv s₀ ω t₂ = .arrive i ∧
    ((crun A adv s₀ ω t₂).phase i).IsMoving

/-- `m` consecutive fragments, each holding a whole cycle of every robot, fit in `[s, u)`. -/
def RoundsFit (A : CurveProgram .weak) {k : ℕ} (s₀ : Config k) (adv : CAdv k) (ω : CoinOutcome k) :
    ℕ → ℕ → ℕ → Prop
  | 0, s, u => s ≤ u
  | m + 1, s, u => ∃ v, s ≤ v ∧ v ≤ u ∧ (∀ i, FullCycle A s₀ adv ω s v i) ∧
      RoundsFit A s₀ adv ω m v u

/-- From time `T` on the robots are apart and stay where they are. -/
def ApartFrom {k : ℕ} (c : ℕ → Config k) (T : ℕ) : Prop :=
  Function.Injective (c T) ∧ ∀ t ≥ T, c t = c T

/-- The rounds completed when the robots are apart for good; `⊤` if that never happens. -/
def scatterRounds (A : BlindAlgo) (w : BlindWorld) (adv : CAdv w.n) (ω : CoinOutcome w.n) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ApartFrom (posRun A.program adv w.start ω) T),
    ((Nat.findGreatest (fun m => RoundsFit A.program w.start adv ω m 0 T) T : ℕ) : ℕ∞)

/-- Against every allowed scheduler the expected number of rounds is at most `m`. -/
def ExpRoundsLe (A : BlindAlgo) (w : BlindWorld) (m : ℕ) : Prop :=
  ∀ adv : CAdv w.n, Allowed A w adv →
    ∫⁻ ω, ((scatterRounds A w adv ω : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n) ≤ (m : ℝ≥0∞)

/-! ## The model -/

/-- **The model of `scattering/async-rigid-blind` with coins.** -/
def model_async_rigid_blind_coins : Model where
  assumptions := [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
    ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent")]
  World := BlindWorld
  Algo := BlindAlgo
  goal := SolvesBlind
  Solves := SolvesBlind
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time A w := sInf {m | ExpRoundsLe A w m}
  admits _ _ := True
  timeBounded A w := ∃ m, ExpRoundsLe A w m
  teamAt _ w := w.n

theorem model_async_rigid_blind_coins_assumptions : model_async_rigid_blind_coins.assumptions = Claims.scattering.assumptions_async_rigid_blind := rfl

/-! ## Algorithm 1 (p. 7) -/

/-- The destinations of Algorithm 1 (p. 7): pairwise distinct points of one circle. The source also
takes them in `ℚ²`, so that they are computable; the theorems do not use it (`circleDests` below is
rational). -/
structure Dests where
  /-- the sequence `u` -/
  u : ℕ → P
  /-- the points are pairwise distinct -/
  inj : Function.Injective u
  /-- the centre of the circle -/
  c : P
  /-- the radius of the circle -/
  r : ℝ
  /-- all points lie on the circle -/
  on_circle : ∀ i, dist (u i) c = r

/-- The circle encloses the robot (local origin); the count of p. 8 needs it (gap G2). -/
def Dests.Encloses (D : Dests) : Prop := dist (0 : P) D.c ≤ D.r

/-- **Algorithm 1** (p. 7): alone, stay; otherwise move to `u i`, where `i` is the number of zeros
drawn before the first one. A tape without a one has probability 0; the robot then stays. -/
def algorithm1 (D : Dests) : BlindAlgo := fun b τ =>
  if b then (if h : ∃ i, τ i = true then D.u (Nat.find h) else 0) else 0

/-- Rational points `((1-t²)/(1+t²), 2t/(1+t²))`, `t ∈ ℕ`, of the unit circle about the robot. -/
def circlePt (t : ℕ) : P :=
  !₂[(1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2), 2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)]

/-- **A sequence as on p. 7 exists** ("such a sequence does exist"). -/
def circleDests : Dests where
  u := circlePt
  inj := fun a b h => by
    have h0 := congrArg (fun p : P => p 0) h
    simp only [circlePt] at h0
    have h0' : (1 - (a : ℝ) ^ 2) / (1 + (a : ℝ) ^ 2) = (1 - (b : ℝ) ^ 2) / (1 + (b : ℝ) ^ 2) := by
      simpa using h0
    rw [div_eq_div_iff (by positivity) (by positivity)] at h0'
    have h2 : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by linarith
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).1 h2
  c := 0
  r := 1
  on_circle := fun t => by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [circlePt, Real.norm_eq_abs, sq_abs]
    have : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

theorem circleDests_encloses : circleDests.Encloses := by
  simp [Dests.Encloses, circleDests]

/-! ## Sanity: an allowed scheduler, a failing algorithm -/

/-- **The class of allowed schedulers is not empty**: the serial scheduler, for every algorithm. -/
theorem serialAdv_allowed (A : BlindAlgo) {k : ℕ} (s : Config (k + 1)) :
    Allowed A ⟨k + 1, s⟩ (serialAdv k) :=
  ⟨fun _ _ _ _ => rfl, serialAdv_rigid _ _, Set.univ, MeasurableSet.univ, measure_univ,
    fun ω _ => serialAdv_fair _ _ ω⟩

/-- The algorithm that never moves. -/
def stayAlgo : BlindAlgo := fun _ _ => 0

/-- Two robots on one point. -/
def twinWorld : BlindWorld := ⟨2, fun _ => 0⟩

theorem stay_not_apart (adv : CAdv twinWorld.n) (ω : CoinOutcome twinWorld.n) (T : ℕ) :
    ¬ ApartFrom (posRun stayAlgo.program adv twinWorld.start ω) T := by
  rintro ⟨h, -⟩
  rw [show posRun stayAlgo.program adv twinWorld.start ω T = twinWorld.start from
    posRun_idle adv twinWorld.start ω T] at h
  exact absurd (congrArg Fin.val (h (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl)) Nat.zero_ne_one

/-- **A failing algorithm**: staying does not separate two robots on one point. -/
theorem stay_fails : ¬ model_async_rigid_blind_coins.Solves stayAlgo twinWorld := fun h => by
  obtain ⟨S, -, h1, hS⟩ := h (serialAdv 1) (serialAdv_allowed _ _)
  obtain ⟨ω, hω⟩ : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; simp at h1
  obtain ⟨T, hT⟩ := hS ω hω
  exact stay_not_apart _ ω T hT

/-- **The time tells the failing run apart**: staying has no bound on the expected rounds. -/
theorem stay_unbounded : ¬ model_async_rigid_blind_coins.timeBounded stayAlgo twinWorld := by
  rintro ⟨m, hm⟩
  have h := hm (serialAdv 1) (serialAdv_allowed _ _)
  have : ∀ ω, scatterRounds stayAlgo twinWorld (serialAdv 1) ω = ⊤ := fun ω =>
    iInf₂_eq_top.2 fun T hT => absurd hT (stay_not_apart _ ω T)
  simp [this] at h

end

end MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel
