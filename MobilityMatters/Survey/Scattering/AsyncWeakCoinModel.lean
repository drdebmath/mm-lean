module

public import MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel
public import MobilityMatters.Formalization.Claims.Scattering.AsyncWeak
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# The model of `scattering/async-weak` with coins, and Algorithm 3 (hub task #7066)

HAND-WRITTEN leaf model over the ASYNC coin runs (`Assemble/Plane/AsyncCoinRuns.lean`). The generated
model of the variant has no coins, which makes its rows false (`Rows/AsyncWeakRemaining.lean`). The
results are in `AsyncWeakCoins.lean`. Contract approved on #7066, 25 Dec 2026.

**Source.** [Lechine2019Asynchronous], arXiv 1905.09177: the model pp. 2-5, flexible moves p. 11,
Algorithm 3 and Theorem 4 p. 13, rounds p. 16.

## The model `model_async_weak_coins`

* `Algo = VisionAlgo`: from the occupied points in local coordinates (the robot is at 0), the bit
  "another robot is on my point" and the fresh tape of the cycle, a destination in local coordinates,
  reached by a straight move. The multiplicity detection is **local** weak by type (p. 4): nothing is
  said about the other points. The robots are not given `n`.
* `World = BlindWorld` (the instances of #7065, reused): `n` and the start; all are admitted, shared
  points included.
* `Solves` (= `goal`): against every allowed scheduler, with probability 1 the positions become
  distinct and stay so (`Specs.Scatters`; the source's APART reached and kept, p. 5).
* `Allowed`:
  * `SeesConfigurations`: the scheduler decides from the history without the raw tapes (pp. 3-4);
  * `InstantCompute`: a *Look* is followed at once by the *Compute* of that robot. In the source the
    choice of a frame activates a robot, its computation inactivates it, and at most one robot is
    activated (pp. 3-4). Moves stay asynchronous;
  * `Flexible`: some `δ > 0` such that no move is stopped before the distance `δ`, or before its end
    if that is nearer (Section 5, p. 11);
  * with probability 1 every robot is activated infinitely often (p. 4).

  The scheduler picks the frame of every cycle, reflections and unit included (p. 4).
* `team = teamAt = size = n`, the source's `n`; not the number of occupied points.
* `colours = 0`, `bits = 0` **by type**: no light, nothing kept between cycles. **Not counted:** the
  coins. `edges = degree = agents = 0` are not costs: there is no graph, and the shapes read `teamAt`.
* `time`: as in #7065, the least `m` such that against every allowed scheduler the expected number of
  rounds (p. 16) completed when the robots are apart for good is at most `m`. Without such an `m`,
  `timeBounded` fails and `time` is the junk value 0, so read `time` only with `timeBounded`. The
  source gives no time bound for Algorithm 3.

`SeesConfigurations`, `FairAt`, `FullCycle`, `RoundsFit`, `ApartFrom` and `crowded` are those of
`AsyncRigidBlindCoinModel.lean`. `Allowed`, `SolvesWeak`, `scatterRounds` and `ExpRoundsLe` are
restated, because there they take a `BlindAlgo`, which cannot see the other points.

**Deviations.** Runs start with all robots at rest (Theorem 1, p. 5, also allows moving robots).
**Remark.** The transitions of p. 4 let a move stop at any point other than its origin
(`FlexibleAny`), a stronger scheduler than Section 5. The model takes Section 5, where Theorem 4 stands.

## Readings of Algorithm 3 (p. 13)

* The barycenter `G` is the mean of the vertices of the smallest enclosing polygon (`bary`).
* For collinear robots the polygon is a segment. Its border is read as the relative border, the two
  ends (`shell`); with the whole segment as border all `H_r` meet and `u = 0`.
* Line 12, `u`, "smallest distance between H_i and another polygon or G": `reachPrinted` as printed;
  `reachRepaired` counts `G` only when the robot is not at `G`. **The second is our repair, not the
  paper's.**
* Line 13, the angle of `GA`, is undefined at `G`; `theta` is 0 there. Also our choice.
* Line 15 uses `-θ`, kept as printed.

## Status

| Source | Lean name | Status |
|---|---|---|
| the variant's assumptions | `model_async_weak_coins_assumptions` | PROVED |
| Algorithm 3 (p. 13), for a reading of line 12 | `algorithm3` | DEFINED |
| Theorem 4 (p. 13), for a reading of line 12 | `Theorem4` | DEFINED; results in `AsyncWeakCoins.lean` |
| an allowed scheduler exists, for every algorithm and `n ≥ 1` | `serial_allowed` | PROVED |
| an instance solved (one robot, the idle algorithm) | `idle_solves_one` | PROVED |
| a failing algorithm, two robots on one point | `idle_fails`, `idle_unbounded` | PROVED |
-/

namespace MobilityMatters.Survey.Scattering.AsyncWeakCoinModel

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open AsyncRigidBlindCoinModel (SeesConfigurations FairAt FullCycle RoundsFit ApartFrom crowded
  BlindWorld twinWorld)

open Classical

noncomputable section

/-! ## Algorithms -/

/-- A randomized algorithm with unlimited visibility and local weak multiplicity detection: from the
occupied points in local coordinates (the robot is at 0), the bit "another robot is on my point" and
the fresh tape, the local destination. -/
abbrev VisionAlgo := Finset P → Bool → Coin → P

/-- The occupied points of a view, without the multiplicities. -/
def points (v : Plane.View .weak) : Finset P :=
  Finset.image Prod.fst (show Finset (P × Occupancy) from v.seen)

/-- The program of the coin runs: the straight move to the chosen destination (p. 2). -/
def VisionAlgo.program (A : VisionAlgo) : CurveProgram .weak :=
  fun v τ => segCurve (A (points v) (crowded v) τ)

/-! ## Scheduler -/

/-- **Flexible moves** (Section 5, p. 11): for some `δ > 0` no move is stopped before the distance `δ`,
or before its end if that is nearer. -/
def Flexible (A : CurveProgram .weak) {k : ℕ} (s : Config k) (adv : CAdv k) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ NonRigid A s δ adv

/-- Remark only, not used in the model. Section 2.2 (p. 4): a move ends at any point other than its
origin (curve parameter `> 0`). -/
def FlexibleAny (A : CurveProgram .weak) {k : ℕ} (s : Config k) (adv : CAdv k) : Prop :=
  ∀ ω t i, evAt A adv s ω t = .arrive i → ∀ st fr γ s₀ τ,
    (crun A adv s ω t).phase i = .moving st fr γ s₀ τ → 0 < s₀

/-- **The choice of a frame is followed at once by the computation** (pp. 3-4: at most one robot is
activated at a time). -/
def InstantCompute (A : CurveProgram .weak) {k : ℕ} (s : Config k) (adv : CAdv k) : Prop :=
  ∀ ω t i fr, evAt A adv s ω t = .look i fr → (crun A adv s ω t).phase i = .idle →
    evAt A adv s ω (t + 1) = .compute i

/-- **The allowed schedulers**: they see configurations, *Look* and *Compute* are not separated, moves
are flexible, and with probability 1 every robot is activated infinitely often. -/
def Allowed (A : VisionAlgo) (w : BlindWorld) (adv : CAdv w.n) : Prop :=
  SeesConfigurations adv ∧ InstantCompute A.program w.start adv ∧
    Flexible A.program w.start adv ∧ ProbOne (coinLaw w.n) (FairAt A.program w.start adv)

/-- **Scattering with probability 1** against every allowed scheduler. -/
def SolvesWeak (A : VisionAlgo) (w : BlindWorld) : Prop :=
  ∀ adv : CAdv w.n, Allowed A w adv →
    ProbOne (coinLaw w.n) fun ω => Scatters (posRun A.program adv w.start ω)

/-! ## Rounds (p. 16) -/

/-- The rounds completed when the robots are apart for good; `⊤` if that never happens. -/
def scatterRounds (A : VisionAlgo) (w : BlindWorld) (adv : CAdv w.n) (ω : CoinOutcome w.n) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ApartFrom (posRun A.program adv w.start ω) T),
    ((Nat.findGreatest (fun m => RoundsFit A.program w.start adv ω m 0 T) T : ℕ) : ℕ∞)

/-- Against every allowed scheduler the expected number of rounds is at most `m`. -/
def ExpRoundsLe (A : VisionAlgo) (w : BlindWorld) (m : ℕ) : Prop :=
  ∀ adv : CAdv w.n, Allowed A w adv →
    ∫⁻ ω, ((scatterRounds A w adv ω : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n) ≤ (m : ℝ≥0∞)

/-! ## The model -/

/-- **The model of `scattering/async-weak` with coins.** -/
def model_async_weak_coins : Model where
  assumptions := [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
    ("multiplicity", "weak"), ("opacity", "transparent"), ("visibility", "unlimited")]
  World := BlindWorld
  Algo := VisionAlgo
  goal := SolvesWeak
  Solves := SolvesWeak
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

theorem model_async_weak_coins_assumptions : model_async_weak_coins.assumptions = Claims.scattering.assumptions_async_weak := rfl

/-! ## Algorithm 3 (p. 13) -/

/-- The smallest enclosing polygon, with its inside. -/
def hull (S : Finset P) : Set P := convexHull ℝ (S : Set P)

/-- The vertices of the smallest enclosing polygon. -/
def verts (S : Finset P) : Finset P := S.filter fun x => x ∈ (hull S).extremePoints ℝ

/-- The barycenter of the vertices. -/
def bary (S : Finset P) : P := ((verts S).card : ℝ)⁻¹ • ∑ v ∈ verts S, v

/-- The ratio of the homothetic polygon through `r`. -/
def ratio (S : Finset P) (r : P) : ℝ :=
  sInf {l | 0 ≤ l ∧ ∃ x ∈ hull S, r = bary S + l • (x - bary S)}

/-- `H_r`: the (relative) border of the polygon, scaled about the barycenter to pass through `r`. -/
def shell (S : Finset P) (r : P) : Set P :=
  (fun x => bary S + ratio S r • (x - bary S)) '' intrinsicFrontier ℝ (hull S)

/-- The smallest distance between two sets. -/
def setDist (X Y : Set P) : ℝ := sInf {d | ∃ x ∈ X, ∃ y ∈ Y, d = dist x y}

/-- Line 12 as printed: "smallest distance between H_i and another polygon or G". -/
def reachPrinted (S : Finset P) : ℝ :=
  sInf ({d | ∃ r ∈ S, shell S r ≠ shell S 0 ∧ d = setDist (shell S 0) (shell S r)} ∪
    {setDist (shell S 0) {bary S}})

/-- Line 12, **our repair, not the paper's**: `G` counts only when the robot is not at `G`. -/
def reachRepaired (S : Finset P) : ℝ :=
  sInf ({d | ∃ r ∈ S, shell S r ≠ shell S 0 ∧ d = setDist (shell S 0) (shell S r)} ∪
    {d | bary S ≠ 0 ∧ d = setDist (shell S 0) {bary S}})

/-- The unit vector of angle `φ`. -/
def heading (φ : ℝ) : P := !₂[Real.cos φ, Real.sin φ]

/-- Line 13: the angle from the first axis to `GA`; the robot `A` is at 0. The printed angle is
undefined for `A = G`; `Complex.arg 0 = 0` is used there. -/
def theta (S : Finset P) : ℝ := Complex.arg ⟨(-bary S) 0, (-bary S) 1⟩

/-- **Algorithm 3** (p. 13), for a reading `reach` of line 12. Alone on its point, a robot stays. If all
robots share one point, it moves by one unit along a random half-axis. Otherwise it moves the distance
`u / 3` in one of the directions `θ ± π/10`, `-θ ± π/10`, drawn with two coins. -/
def algorithm3 (reach : Finset P → ℝ) : VisionAlgo := fun S b τ =>
  if b then
    if S.card ≤ 1 then
      (match τ 0, τ 1 with
        | false, false => !₂[1, 0]
        | false, true => !₂[0, 1]
        | true, true => !₂[0, -1]
        | true, false => !₂[-1, 0])
    else (reach S / 3) • heading (match τ 0, τ 1 with
        | false, false => theta S + Real.pi / 10
        | false, true => theta S - Real.pi / 10
        | true, false => -theta S + Real.pi / 10
        | true, true => -theta S - Real.pi / 10)
  else 0

/-- **Theorem 4** (p. 13), for a reading of line 12: Algorithm 3 scatters every start of every team. -/
def Theorem4 (reach : Finset P → ℝ) : Prop := ∀ w, model_async_weak_coins.Solves (algorithm3 reach) w

/-! ## Sanity: an allowed scheduler, a solved instance, a failing algorithm -/

theorem serial_instant (A : CurveProgram .weak) {k : ℕ} (s : Config (k + 1)) :
    InstantCompute A s (serialAdv k) := by
  intro ω t i fr h _
  change serialEv k t = _ at h
  change serialEv k (t + 1) = _
  rcases serialEv_cases k t with ⟨q, rfl, h'⟩ | ⟨j, h'⟩ | ⟨j, h'⟩ | ⟨q, -, h'⟩ <;> rw [h'] at h <;>
    cases h
  exact (serialEv_block k q).2.1

/-- **The class of allowed schedulers is not empty**: the serial scheduler, for every algorithm. -/
theorem serial_allowed (A : VisionAlgo) {k : ℕ} (s : Config (k + 1)) :
    Allowed A ⟨k + 1, s⟩ (serialAdv k) :=
  ⟨fun _ _ _ _ => rfl, serial_instant _ s, ⟨1, one_pos, serialAdv_nonRigid _ s 1⟩,
    ⟨Set.univ, MeasurableSet.univ, by simp, fun ω _ => serialAdv_fair _ s ω⟩⟩

/-- The algorithm that never moves. -/
def idleAlgo : VisionAlgo := fun _ _ _ => 0

theorem idle_pos {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) (t : ℕ) :
    posRun idleAlgo.program adv s ω t = s :=
  posRun_idle adv s ω t

/-- An event of probability 1 has an outcome. -/
theorem probOne_nonempty {k : ℕ} {E : CoinOutcome k → Prop} (h : ProbOne (coinLaw k) E) :
    ∃ ω, E ω := by
  obtain ⟨S, -, h1, hS⟩ := h
  obtain ⟨ω, hω⟩ : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; simp at h1
  exact ⟨ω, hS ω hω⟩

/-- **A solved instance**: one robot, which stays. -/
theorem idle_solves_one : model_async_weak_coins.Solves idleAlgo ⟨1, fun _ => 0⟩ := by
  intro adv _
  refine ⟨Set.univ, MeasurableSet.univ, by simp, fun ω _ => ⟨0, ?_, fun t _ => ?_⟩⟩
  · exact fun a b _ => Subsingleton.elim a b
  · exact (idle_pos adv _ ω t).trans (idle_pos adv _ ω 0).symm

theorem idle_not_apart (adv : CAdv twinWorld.n) (ω : CoinOutcome twinWorld.n) (T : ℕ) :
    ¬ ApartFrom (posRun idleAlgo.program adv twinWorld.start ω) T := by
  rintro ⟨h, -⟩
  rw [idle_pos] at h
  exact absurd (congrArg Fin.val (h (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl)) Nat.zero_ne_one

/-- **A failing algorithm**: staying does not separate two robots on one point. -/
theorem idle_fails : ¬ model_async_weak_coins.Solves idleAlgo twinWorld := fun h => by
  obtain ⟨ω, T, hT⟩ := probOne_nonempty (h (serialAdv 1) (serial_allowed _ _))
  exact idle_not_apart _ ω T hT

/-- **The time tells the failing run apart**: staying has no bound on the expected rounds. -/
theorem idle_unbounded : ¬ model_async_weak_coins.timeBounded idleAlgo twinWorld := by
  rintro ⟨m, hm⟩
  have h := hm (serialAdv 1) (serial_allowed _ _)
  have : ∀ ω, scatterRounds idleAlgo twinWorld (serialAdv 1) ω = ⊤ := fun ω =>
    iInf₂_eq_top.2 fun T hT => absurd hT (idle_not_apart _ ω T)
  simp [this] at h

end

end MobilityMatters.Survey.Scattering.AsyncWeakCoinModel
