module

public import MobilityMatters.Assemble.Plane.AsyncCoinRuns
public import MobilityMatters.Survey.PatternFormation.Goal

@[expose] public section

/-!
# Pattern formation with probability one under adaptive ASYNC coins (hub task #1415, Step 2)

The source-faithful restatements of the four `pattern-formation` rows that hub task #308 left
NOT STATED (no coins in the engine), on the adaptive ASYNC coin runs of
`Assemble/Plane/AsyncCoinRuns.lean`, as approved by the coordinator on 8 Dec 2026 (D1–D5).
The rows are **STATED ONLY**: nothing here books them as proved.

* **[Bramas2016Probabilistic] Thm 1 (§3 p.4).**  `bramas_thm1_statement`: some one-bit curve
  program (`OneBit`: "a single random bit per robot is used per use of the random source", §1
  p.2) without multiplicity detection (`.none`, #308 (c)) forms, with probability one, every
  pattern `F` that is not a point, from every start of `n ≥ 5` distinct positions (`StartB`;
  F is a multiset, p.3 "the robots receives a multiset"; multiplicity points allowed, gathering
  excluded), and stops (`GoalTerminating`: similarity with reflection, p.3 "translation, scaling,
  rotation, or symmetry"; "P(t') = P(t) for all t' ≥ t"), against **every adaptive**
  nonanticipating adversary that is fair and `δ`-non-rigid (`AdmBramas`, p.3), frames chosen
  per cycle with reflections allowed (D5).  D2: the adaptive reading is the stronger claim of a
  disputed theorem; the oblivious subclass (`AdmBramasOblivious`) is the documented weaker
  variant, implied by it (`bramas_thm1_oblivious_of`).
  Dispute kept: [Cicerone2019Asynchronous] p.1 reports the proof of Thm 1 not correct (#308).
* **Zero colours for Bramas** (`optimal_colours_randomized`): `bramas_zero_colours_statement`
  is the same statement, since a `CurveProgram` carries no light (0 colours), over the same team
  `n ≥ 5` and the same target class.
* **[Yamauchi2014Randomized] Thm 5 (§4 p.151).**  `yamauchi_thm5_statement`: some curve program
  (the "random rational number" of §2 p.140 is realised by fair bits: the program may read the
  whole tape; the source gives no distribution for it) forms with probability one every set
  pattern from every start (`StartY`: `n ≥ 5`, p.138; "both I and F do not contain
  multiplicities"; `|F| = n`, p.141), against every adaptive nonanticipating adversary that is
  fair, `δ`-non-rigid, right-handed (common chirality, p.140) and **strictly progressing**
  (p.140) (`AdmYamauchi`).  The goal is `GoalDirect` (direct similarity, p.141 "P(t') ≃ F for
  all t' ≥ t"), read **at every event time** (D3; stronger than at *Look* instants only).
  Dispute kept: the second phase uses [Fujinaga2015Pattern], whose proof
  [Cicerone2019Asynchronous] p.1 and §1.1 dispute (#308 row 4).
* **Zero colours for Yamauchi** (`optimal_colours_randomized_chirality`):
  `yamauchi_zero_colours_statement`, the same statement, same team and targets.
* **[Alsaedi2025Pattern] fat FSYNC w.h.p.** (#306 C6): NOT STATED here (D4).  FSYNC is
  round-based and the row needs lights and fat bodies; it becomes a separate follow-up task.
  Only the generic interface `ProbAtLeast` is provided (in `AsyncCoinRuns`).

## Table (source → Lean name → status)

| source | Lean | status |
|---|---|---|
| Bramas2016 Thm 1 (`obligation_Bramas2016Probabilistic_randomized_0`) | `bramas_thm1_statement` | STATED ONLY (disputed: Cicerone2019 p.1) |
| Bramas2016, zero colours (`randomized` optimality colours) | `bramas_zero_colours_statement` | STATED ONLY |
| Bramas2016 Thm 1, oblivious adversary (D2 weaker variant) | `bramas_thm1_oblivious_statement`, `bramas_thm1_oblivious_of` | STATED ONLY; implication PROVED |
| Yamauchi2014 Thm 5 (`obligation_Yamauchi2014Randomized_randomized_chirality_0`) | `yamauchi_thm5_statement` | STATED ONLY (depends on Fujinaga2015, disputed) |
| Yamauchi2014, zero colours (`randomized-chirality` optimality colours) | `yamauchi_zero_colours_statement` | STATED ONLY |
| Alsaedi2025 fat FSYNC w.h.p. | — | NOT STATED (D4, follow-up task) |
| nonvacuity: admitted adversaries exist in both classes | `admBramas_serial`, `admBramasOblivious_serial`, `admYamauchi_serial` | PROVED |
| nonvacuity: admitted starts and targets exist (n = 5) | `startB_five`, `startY_five` | PROVED |
| separation: Bramas's class is strictly larger (strict progress) | `sep_admBramas_not_admYamauchi` | PROVED |
| A7(c): idle program fails with positive probability off the pattern | `idle_failsPos_terminating`, `idle_failsPos_direct` | PROVED |
| A7(d): idle program succeeds with probability one on the pattern | `idle_probOne_terminating`, `idle_probOne_direct` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.ProbabilisticRows

open MeasureTheory
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (coinLaw ProbOne FailsPos)

noncomputable section

/-! ## Instances, admissible adversaries, goals -/

/-- [Bramas2016Probabilistic] Thm 1 (p.4): `n ≥ 5` robots at distinct positions, a target
multiset of `n` points that is not a gathering point. -/
def StartB (k : ℕ) (s : Config k) (F : Multiset P) : Prop :=
  5 ≤ k ∧ Function.Injective s ∧ F.card = k ∧ ¬ IsGathering k F

/-- [Yamauchi2014Randomized] (p.138, p.141): `n ≥ 5`, distinct starts, a target set of `n`
points. -/
def StartY (k : ℕ) (s : Config k) (F : Multiset P) : Prop :=
  5 ≤ k ∧ Function.Injective s ∧ F.Nodup ∧ F.card = k

/-- Bramas's adversaries: fair and `δ`-non-rigid (`δ > 0`), any frames per cycle, adaptive. -/
def AdmBramas (k : ℕ) (A : CurveProgram .none) (s : Config k) (δ : ℝ) (adv : CAdv k) : Prop :=
  0 < δ ∧ Fair A s adv ∧ NonRigid A s δ adv

/-- D2 weaker variant: Bramas's adversaries that ignore the history. -/
def AdmBramasOblivious (k : ℕ) (A : CurveProgram .none) (s : Config k) (δ : ℝ)
    (adv : CAdv k) : Prop :=
  AdmBramas k A s δ adv ∧ adv.Oblivious

/-- Yamauchi's adversaries: fair, `δ`-non-rigid, right-handed frames, strict progress. -/
def AdmYamauchi (k : ℕ) (A : CurveProgram .none) (s : Config k) (δ : ℝ) (adv : CAdv k) : Prop :=
  0 < δ ∧ Fair A s adv ∧ NonRigid A s δ adv ∧ RightHanded A s adv ∧ StrictProgress A s adv

/-- The terminating goal (similarity with reflection, then no robot moves). -/
def GoalTerm (k : ℕ) (c : ℕ → Config k) (F : Multiset P) : Prop := GoalTerminating c F

/-- The direct-similarity goal, at every event time (D3). -/
def GoalDir (k : ℕ) (c : ℕ → Config k) (F : Multiset P) : Prop := GoalDirect c F

/-! ## The rows (STATED ONLY) -/

/-- **[Bramas2016Probabilistic] Theorem 1** (STATED ONLY; disputed by
[Cicerone2019Asynchronous] p.1). -/
def bramas_thm1_statement : Prop :=
  ∃ A : CurveProgram .none, OneBit A ∧ AsyncSolvesAS AdmBramas A StartB GoalTerm

/-- **Bramas, zero colours** (`optimal_colours_randomized`): the same statement; a curve program
has no light, so it is a zero-colour solution over the same team and target class. -/
def bramas_zero_colours_statement : Prop := bramas_thm1_statement

/-- D2 weaker variant of Bramas Theorem 1, against oblivious adversaries only. -/
def bramas_thm1_oblivious_statement : Prop :=
  ∃ A : CurveProgram .none, OneBit A ∧ AsyncSolvesAS AdmBramasOblivious A StartB GoalTerm

/-- The adaptive reading implies the oblivious one. -/
theorem bramas_thm1_oblivious_of (h : bramas_thm1_statement) : bramas_thm1_oblivious_statement := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, fun k s F δ hS adv hadv => h2 k s F δ hS adv hadv.1⟩

/-- **[Yamauchi2014Randomized] Theorem 5** (STATED ONLY; its second phase relies on
[Fujinaga2015Pattern], disputed by [Cicerone2019Asynchronous]). -/
def yamauchi_thm5_statement : Prop :=
  ∃ A : CurveProgram .none, AsyncSolvesAS AdmYamauchi A StartY GoalDir

/-- **Yamauchi, zero colours** (`optimal_colours_randomized_chirality`): the same statement. -/
def yamauchi_zero_colours_statement : Prop := yamauchi_thm5_statement

/-! ## Nonvacuity -/

/-- The serial adversary is admitted in Bramas's class, for every program, start and `δ > 0`. -/
theorem admBramas_serial {k : ℕ} (A : CurveProgram .none) (s : Config (k + 1)) {δ : ℝ}
    (hδ : 0 < δ) : AdmBramas (k + 1) A s δ (serialAdv k) :=
  ⟨hδ, serialAdv_fair A s, serialAdv_nonRigid A s δ⟩

/-- The serial adversary is admitted in the oblivious class `AdmBramasOblivious`: for every curve program, start and `δ > 0`, `serialAdv` is fair, `δ`-non-rigid and ignores the history. It is the nonvacuity witness for the D2 weaker variant `bramas_thm1_oblivious_statement`. -/
theorem admBramasOblivious_serial {k : ℕ} (A : CurveProgram .none) (s : Config (k + 1)) {δ : ℝ}
    (hδ : 0 < δ) : AdmBramasOblivious (k + 1) A s δ (serialAdv k) :=
  ⟨admBramas_serial A s hδ, serialAdv_oblivious k⟩

/-- The serial adversary is admitted in Yamauchi's class. -/
theorem admYamauchi_serial {k : ℕ} (A : CurveProgram .none) (s : Config (k + 1)) {δ : ℝ}
    (hδ : 0 < δ) : AdmYamauchi (k + 1) A s δ (serialAdv k) :=
  ⟨hδ, serialAdv_fair A s, serialAdv_nonRigid A s δ, serialAdv_rightHanded A s,
    serialAdv_strictProgress A s⟩

/-- **Separation**: the separating adversary is admitted for Bramas (and is right-handed) but
not for Yamauchi, because strict progress fails. -/
theorem sep_admBramas_not_admYamauchi (A : CurveProgram .none) (s : Config 2) {δ : ℝ}
    (hδ : 0 < δ) :
    AdmBramas 2 A s δ sepAdv ∧ RightHanded A s sepAdv ∧ ¬ AdmYamauchi 2 A s δ sepAdv := by
  obtain ⟨hf, hr, hh, hnsp⟩ := strictProgress_independent A s
  exact ⟨⟨hδ, hf, hr.nonRigid δ⟩, hh, fun h => hnsp h.2.2.2.2⟩

/-- Five distinct points on a line. -/
def fivePts : Config 5 := fun i => ((i : ℕ) : ℝ) • EuclideanSpace.single 0 1

/-- `fivePts` puts robot `i` at `i • e₀`, so the five robots of `startB_five` and `startY_five` occupy distinct points on a line; a start without multiplicities, as both `StartB` and `StartY` require. -/
theorem fivePts_injective : Function.Injective fivePts := by
  intro i j h
  have hne : (EuclideanSpace.single 0 1 : P) ≠ 0 := by
    intro h0
    have := congrArg (fun v : P => v 0) h0
    simp at this
  have := smul_left_injective ℝ hne h
  exact Fin.ext (by exact_mod_cast this)

/-- The target: the five points as a multiset. -/
def fiveTarget : Multiset P := Finset.univ.val.map fivePts

/-- The five target points of `fiveTarget` are all different: the target is a set and not a multiset with multiplicities, the `F.Nodup` part of `StartY`. -/
theorem fiveTarget_nodup : fiveTarget.Nodup :=
  Multiset.Nodup.map fivePts_injective Finset.univ.nodup

/-- `fiveTarget` holds five points, the team size `k = 5` of `StartB` and `StartY`; `startB_five` also uses it to rule out the gathering target. -/
theorem fiveTarget_card : fiveTarget.card = 5 := by
  simp [fiveTarget]

/-- Bramas's instances exist (`n = 5`). -/
theorem startB_five : StartB 5 fivePts fiveTarget := by
  refine ⟨le_rfl, fivePts_injective, fiveTarget_card, fun h => ?_⟩
  have := h.2
  rw [Multiset.toFinset_card_of_nodup fiveTarget_nodup, fiveTarget_card] at this
  norm_num at this

/-- Yamauchi's instances exist (`n = 5`). -/
theorem startY_five : StartY 5 fivePts fiveTarget :=
  ⟨le_rfl, fivePts_injective, fiveTarget_nodup, fiveTarget_card⟩

/-! ## A7(c)/(d): the idle program -/

theorem coinLaw_univ_pos (k : ℕ) : 0 < coinLaw k Set.univ := by
  rw [measure_univ]; exact one_pos

/-- **A7(c)**: off the pattern, the idle program fails the terminating goal on a set of
positive (full) measure, against every adversary. -/
theorem idle_failsPos_terminating {d : Multiplicity} {k : ℕ} (adv : CAdv k) (s : Config k)
    (F : Multiset P) (h : ¬ SimilarTo s F) :
    FailsPos (coinLaw k) (fun ω => GoalTerminating (posRun (idleCurve d) adv s ω) F) := by
  refine ⟨Set.univ, MeasurableSet.univ, coinLaw_univ_pos k, fun ω _ hG => h ?_⟩
  obtain ⟨T, -, hT⟩ := hG
  rwa [posRun_idle] at hT

theorem idle_failsPos_direct {d : Multiplicity} {k : ℕ} (adv : CAdv k) (s : Config k)
    (F : Multiset P) (h : ¬ SimilarToDirect s F) :
    FailsPos (coinLaw k) (fun ω => GoalDirect (posRun (idleCurve d) adv s ω) F) := by
  refine ⟨Set.univ, MeasurableSet.univ, coinLaw_univ_pos k, fun ω _ hG => h ?_⟩
  obtain ⟨T, hT⟩ := hG
  have := hT T le_rfl
  rwa [posRun_idle] at this

/-- **A7(d)**: on the pattern, the idle program reaches both goals with probability one. -/
theorem idle_probOne_terminating {d : Multiplicity} {k : ℕ} (adv : CAdv k) (s : Config k)
    (F : Multiset P) (h : SimilarTo s F) :
    ProbOne (coinLaw k) (fun ω => GoalTerminating (posRun (idleCurve d) adv s ω) F) := by
  refine ⟨Set.univ, MeasurableSet.univ, measure_univ, fun ω _ => ⟨0, fun i t' _ => ?_, ?_⟩⟩
  · rw [posRun_idle, posRun_idle]
  · rw [posRun_idle]; exact h

theorem idle_probOne_direct {d : Multiplicity} {k : ℕ} (adv : CAdv k) (s : Config k)
    (F : Multiset P) (h : SimilarToDirect s F) :
    ProbOne (coinLaw k) (fun ω => GoalDirect (posRun (idleCurve d) adv s ω) F) := by
  refine ⟨Set.univ, MeasurableSet.univ, measure_univ, fun ω _ => ⟨0, fun t _ => ?_⟩⟩
  rw [posRun_idle]; exact h

end

end MobilityMatters.Survey.PatternFormation.ProbabilisticRows
