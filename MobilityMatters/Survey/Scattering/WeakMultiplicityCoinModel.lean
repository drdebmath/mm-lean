module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoalChoices
public import MobilityMatters.Formalization.Claims.Scattering.WeakMultiplicity
public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# Scattering with weak multiplicity detection on the coin runs: the model (hub task #7061)

The hand-written leaf model of the variant `weak_multiplicity` of the family `scattering`. The
generated model of the variant has no coins, and its rows are false for that reason only
(`Rows/WeakMultiplicityRemaining.lean`, #956). Here a robot draws fair random bits in each
activation, on the coin runs of `Assemble/Plane/RandomizedRuns.lean` and
`ProbabilisticGoalChoices.lean`. Source: [Bramas2017RandomBit], arXiv version, printed pages.

## The model

* **Algorithm** (`BitProgram`): one oblivious program for every team size (it does not see `n`),
  and for each view the number of random bits it draws there. On that view it reads no other bit
  (p. 5: no infinite number of random bits). A program that reads the whole tape could choose among
  a continuum of points and scatter in `O(1)`, against Theorems 4.1 and 4.5.
* **World**: `n` robots and any start, common points allowed; admitted for `1 ≤ n`.
* **Adversary** (`Allowed`): fair SSYNC, no crash, non-rigid moves with `δ = 1`, frames re-chosen in
  every round, also for robots on one point (stronger than p. 6, where these are equal). Its
  decisions depend on the choices of the robots, not on unused coins (`SeesChoices`): a schedule
  that is not a measurable function of the coins used could foresee later coins
  (`lottery_not_probOne`, #6826). FSYNC is a special case.
* **Goal**: with probability 1 the robots reach distinct points and stay there.
* **Time**: the least `m` that bounds the EXPECTED number of epochs (the asynchronous rounds of p. 4)
  to the first scattered configuration, against every allowed adversary. `timeBounded` says that
  such an `m` exists; without one the `sInf` is the junk value 0, so the two are read together.
  The paper analyses FSYNC, where an epoch is a round (p. 4); the bound here is asked in SSYNC.
* **Size and team** are both `n`, the survey's `n` (a gathered start has one occupied point, and the
  number of points is not the size the source means). `agents = 0`: no program is built for a team.
* **Colours and memory** are 0 by type: the robots have no light and no state. The random bits are
  NOT the field `bits`; they are counted by `expBits`.

`BitOptimal` is the class of programs with `O(n log n)` expected random bits in the FSYNC runs. It
counts the bits of the active robots on multiplicity points (a robot alone on its point is not
counted, p. 5), in FSYNC, where the paper analyses them (p. 4). This class is larger than the paper's,
so a lower bound on the time over it is stronger.

| Source | Lean name | Status |
|---|---|---|
| model, pp. 3-6 | `model_weak_multiplicity_coins` | DEFINED |
| assumptions of the variant | `model_weak_multiplicity_coins_assumptions` | PROVED |
| random bits, p. 5 | `expBits`, `BitOptimal` | DEFINED |
| `f⁻¹ y = max {x : f x = y}`, p. 16, for `f = log log` | `phiInv`, `phiInv_isGreatest` | PROVED |
| `k` of Algorithm 2 is large enough | `four_mul_le` | PROVED |
| a failing algorithm, without a time bound | `idle_fails`, `idle_unbounded` | PROVED |
| Theorem 3.1 (`n log n` random bits are necessary) | - | NOT STATED (not needed) |
| survey rows of the variant, a solver | `WeakMultiplicityCoins.lean`, `WeakMultiplicityCoinBits.lean` | see there |
-/

namespace MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-- A program that reads finitely many fair bits in each activation (p. 5). -/
structure BitProgram where
  /-- the oblivious program -/
  prog : CoinProgram .weak
  /-- the number of random bits it draws on a view -/
  bits : Plane.View .weak → ℕ
  /-- it reads no other bit -/
  reads : ∀ v x y, (∀ b < bits v, x b = y b) → prog v x = prog v y

/-- A world: `n` robots and their start. -/
structure ScatterWorld where
  /-- the number of robots -/
  n : ℕ
  /-- the initial positions, common points allowed -/
  start : Config n

/-- Fair SSYNC, no crash, decisions from the choices made. -/
def Allowed (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) : Prop :=
  adv.Fair ∧ CrashBound (fun _ => 0) adv ∧
    SeesChoices .unlimited (.nonRigid 1) A.prog w.start adv

/-- The run. -/
abbrev runOf (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n) :
    ℕ → Config w.n := adaptRun .unlimited (.nonRigid 1) A.prog w.start adv ω

/-- With probability 1 the robots reach distinct points and stay there. -/
def SolvesScatter (A : BitProgram) (w : ScatterWorld) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed A w adv →
    ProbOne (coinLaw w.n) fun ω => Survey.Scattering.Scatters (runOf A w adv ω)

/-- `m` bounds the expected epochs to the first scattered configuration. -/
def ExpTimeLe (A : BitProgram) (w : ScatterWorld) (m : ℕ) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed A w adv →
    expHitEpochs .unlimited (.nonRigid 1) A.prog w.start adv IsScattered ≤ (m : ℝ≥0∞)

/-- The model. -/
def model_weak_multiplicity_coins : Model where
  assumptions := [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
    ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "ssync"),
    ("visibility", "unlimited")]
  World := ScatterWorld
  Algo := BitProgram
  goal := SolvesScatter
  Solves := SolvesScatter
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time A w := sInf {m | ExpTimeLe A w m}
  admits _ w := 1 ≤ w.n
  timeBounded A w := ∃ m, ExpTimeLe A w m
  teamAt _ w := w.n

/-- The model has the assumptions the survey records for the variant. -/
theorem model_weak_multiplicity_coins_assumptions : model_weak_multiplicity_coins.assumptions = Claims.scattering.assumptions_weak_multiplicity := rfl

/-! ## Random bits (p. 5) and the bit-optimal class -/

/-- The view of robot `i` in round `t`. -/
def viewAt (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n)
    (t : ℕ) (i : Fin w.n) : Plane.View .weak :=
  let c := runOf A w adv ω t
  let F := (adv.planeAdv ω t c).frames i
  ⟨F.toLocal (c i), Multiplicity.observe .weak (visiblePositions .unlimited F c i)⟩

open Classical in
/-- The bits drawn in round `t` by the active robots that stand on a multiplicity point. -/
def roundBits (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n)
    (t : ℕ) : ℕ :=
  ∑ i, if i ∈ adv.active ω t ∧ ∃ j ≠ i, runOf A w adv ω t j = runOf A w adv ω t i
    then A.bits (viewAt A w adv ω t i) else 0

/-- The expected number of random bits of the run. -/
def expBits (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t, (roundBits A w adv ω t : ℝ≥0∞) ∂(coinLaw w.n)

/-- **Random bit optimal**: `O(n log n)` expected bits in the FSYNC runs. The class is larger than
the paper's, so a lower bound over it is stronger. -/
def BitOptimal (A : BitProgram) : Prop :=
  ∃ C : ℕ, ∀ w : ScatterWorld, 1 ≤ w.n → ∀ adv : AdaptAdv w.n, Allowed A w adv →
    (∀ ω, IsFSync (adv.sched ω)) → expBits A w adv ≤ ((C * (w.n * Nat.log2 w.n) + C : ℕ) : ℝ≥0∞)

/-! ## The program `SA_f`, `f = log ∘ log` (Algorithm 2, p. 16) -/

/-- `f = log ∘ log`. -/
def phi (u : ℕ) : ℕ := Nat.log2 (Nat.log2 u)

/-- `f⁻¹ y = max {x | f x = y}` (p. 16). -/
def phiInv (y : ℕ) : ℕ := 2 ^ 2 ^ (y + 1) - 1

/-- The closed form is the paper's maximum of the preimage. -/
theorem phiInv_isGreatest (y : ℕ) : IsGreatest {x | phi x = y} (phiInv y) := by
  have h1 : 1 ≤ 2 ^ 2 ^ (y + 1) := Nat.one_le_two_pow
  have h2 : 1 < 2 ^ (y + 1) := Nat.one_lt_two_pow (by omega)
  have h3 : 2 ^ (2 ^ (y + 1) - 1) * 2 = 2 ^ 2 ^ (y + 1) := by
    rw [← pow_succ]; congr 1; omega
  have h4 : 1 ≤ 2 ^ (2 ^ (y + 1) - 1) := Nat.one_le_two_pow
  have h5 : 2 ^ y * 2 = 2 ^ (y + 1) := (pow_succ 2 y).symm
  have h6 : 1 ≤ 2 ^ y := Nat.one_le_two_pow
  constructor
  · show Nat.log2 (Nat.log2 (2 ^ 2 ^ (y + 1) - 1)) = y
    have e : Nat.log2 (2 ^ 2 ^ (y + 1) - 1) = 2 ^ (y + 1) - 1 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor
      · omega
      · rw [Nat.sub_add_cancel (by omega)]; omega
    rw [e, Nat.log2_eq_iff (by omega)]
    omega
  · intro x hx
    change Nat.log2 (Nat.log2 x) = y at hx
    have a : Nat.log2 x < 2 ^ (y + 1) := by rw [← hx]; exact Nat.lt_log2_self
    have b : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    have c : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ 2 ^ (y + 1) := Nat.pow_le_pow_right (by norm_num) a
    show x ≤ 2 ^ 2 ^ (y + 1) - 1
    omega

/-- Line 2: `x = f⁻¹ (f u + 1)`. -/
def target (u : ℕ) : ℕ := phiInv (phi u + 1)

/-- Line 3: `max (8 N³, 16 x⁴, u³)`; the program rounds it up to a power of two. -/
def dests (N u : ℕ) : ℕ := max (8 * N ^ 3) (max (16 * target u ^ 4) (u ^ 3))

/-- The bits of one activation. -/
def bitsFor (N u : ℕ) : ℕ := Nat.clog 2 (dests N u)

/-- The rounded number of destinations is large enough. -/
theorem dests_le_two_pow (N u : ℕ) : dests N u ≤ 2 ^ bitsFor N u :=
  Nat.le_pow_clog (by norm_num) _

/-- **Lemma 4.3 needs no lower bound on `m`**: the collision count is enough, `4 x² u ≤ k`. -/
theorem four_mul_le {k x u : ℕ} (hx : 16 * x ^ 4 ≤ k) (hu : u ^ 3 ≤ k) :
    4 * x ^ 2 * u ≤ k := by
  rcases Nat.eq_zero_or_pos u with rfl | h0
  · simp
  by_contra h
  push Not at h
  have h1 : k ^ 2 < (4 * x ^ 2 * u) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : (4 * x ^ 2 * u) ^ 2 = 16 * x ^ 4 * u ^ 2 := by ring
  have h3 : 16 * x ^ 4 * u ^ 2 ≤ k * u ^ 2 := Nat.mul_le_mul_right _ hx
  have h4 : k * k < k * u ^ 2 := by nlinarith
  have h5 : k < u ^ 2 := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  have h6 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right h0 (by norm_num)
  omega

/-! ## Sanity -/

/-- The idle program draws no bit. -/
def idleBits : BitProgram := ⟨idle .weak, fun _ => 0, fun _ _ _ _ => rfl⟩

/-- `n` robots on one point. -/
def gathered (n : ℕ) : ScatterWorld := ⟨n, fun _ => 0⟩

/-- The FSYNC adversary with compass frames is allowed. -/
theorem fsync_allowed (A : BitProgram) {w : ScatterWorld} (hw : 1 ≤ w.n) :
    Allowed A w (fsyncAdv w.n) :=
  ⟨fsyncAdv_fair hw, fsyncAdv_crashBound _ _, fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- An admitted instance. -/
theorem gathered_admitted (A : BitProgram) {n : ℕ} (hn : 1 ≤ n) :
    model_weak_multiplicity_coins.admits A (gathered n) := hn

/-- Two robots on one point are not scattered. -/
theorem not_scattered_two : ¬ IsScattered (fun _ : Fin 2 => (0 : P)) := fun h =>
  absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- The idle robots of a gathered pair never scatter: the expected time is infinite. -/
theorem idle_exp : expHitEpochs .unlimited (.nonRigid 1) (idle .weak) (fun _ : Fin 2 => (0 : P))
    (fsyncAdv 2) IsScattered = ⊤ := by
  have e : ∀ ω, hitEpochs ((fsyncAdv 2).sched ω) IsScattered
      (adaptRun .unlimited (.nonRigid 1) (idle .weak) (fun _ : Fin 2 => (0 : P))
        (fsyncAdv 2) ω) = ⊤ := by
    intro ω
    refine iInf₂_eq_top.2 fun T hT => absurd hT ?_
    rw [adaptRun_idle]
    exact not_scattered_two
  unfold expHitEpochs
  simp only [e]
  simp

/-- A failing algorithm. -/
theorem idle_fails : ¬ model_weak_multiplicity_coins.Solves idleBits (gathered 2) := by
  intro h
  refine (h (fsyncAdv 2) (fsync_allowed _ one_le_two)).not_failsPos
    ⟨Set.univ, MeasurableSet.univ, by simp, ?_⟩
  rintro ω - ⟨T, hT, -⟩
  have e : runOf idleBits (gathered 2) (fsyncAdv 2) ω T = (gathered 2).start :=
    adaptRun_idle _ _ _ _ _ T
  rw [e] at hT
  exact not_scattered_two hT

/-- The failing run has no time bound, so the junk `sInf` is never read as a time. -/
theorem idle_unbounded : ¬ model_weak_multiplicity_coins.timeBounded idleBits (gathered 2) := by
  rintro ⟨m, hm⟩
  have h : (⊤ : ℝ≥0∞) ≤ (m : ℝ≥0∞) :=
    idle_exp.symm.le.trans (hm (fsyncAdv 2) (fsync_allowed _ one_le_two))
  exact absurd (top_le_iff.1 h) (ENNReal.natCast_ne_top m)

end

end MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel
