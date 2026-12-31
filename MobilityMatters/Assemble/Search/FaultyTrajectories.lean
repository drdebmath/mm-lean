module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch

@[expose] public section

/-!
# Faulty trajectories: the source adversary of the fault-tolerant disk search and evacuation

**Finding SE-fault-motion** (hub tasks #219 D1, #220 D1c; contract of #791, approved 8 Dec 2026).
In the generated models a faulty robot follows the strategy's own trajectory `alg.γ`: a Byzantine
robot deviates only in its messages (`Model.Faults.Byzantine.message`, the claims `w.lies`), and a
crash-faulty robot never reports, from time `0`, while it keeps moving (`Model.Faults.Crash`).
The sources give the adversary more:

* [Leonardos2023Symmetric] §1.1 p.2: the adversary may alter the trajectory of a Byzantine robot,
  and may stop a crash-faulty robot at any time, after which it stays idle and silent.
* [Behrouz2025Byzantine] p.2: the adversary chooses both the trajectories and the broadcasts of
  the Byzantine robots.
* [Georgiou2023OptimalCircle] §§1.1.3–1.1.4 p.2: faulty robots may alter their paths; certified
  Byzantine search (the other non-faulty robots can be convinced of the exit).

This file defines that adversary over the existing `SearchInstance` and `SearchStrategy`, without
changing the generated models (`Compose.lean`, `Faults/Byzantine.lean`, `Faults/Crash.lean`, the
certified-search goal files and the model files are untouched).

## The source executions

The **adversary-owned data** of a run is quantified outside the protocol: the strategy `alg` is
fixed first, and only then the adversary chooses the faulty indices `w.faulty`, the claims `w.lies`
and, here, the faulty paths `P` (Byzantine) or the crash times `τ` (crash).  The honest robots follow
the strategy, `alg.γ w r`; `actualPaths w γ P` is the run's actual positions.  The strategy reads the
instance `w` only, so honest paths can react to the claims (part of `w`) but not to the faulty
robots' motion at all, even when it is observed (e.g. on meeting a detouring Byzantine robot): this
honest-reaction class is narrower than the source's ([Leonardos2023Symmetric] §1.1 p.2), which is why
the lower-bound transfer stays CONDITIONAL; the causality conditions (`ByzCommOk`) read the channel on the
**actual** positions.

* **Byzantine** (`pos`, `byzMessage`, `byzNewsReaches`, `ByzCommOk`): every faulty robot follows its
  own path `P i`, which starts at `w.start`, stays in `w.domain` and moves at most at the speed
  `w.speeds i` (`FaultyPathsOk`), and sends the adversary's claims `w.lies` (`none` is silence).
* **Crash, stop and idle** (`crashPaths`, `crashPos`, `crashMessage`, `CrashNews`,
  `crashNewsReaches`): every faulty robot `i` has a crash time `τ i ≥ 0` (`CrashTimesOk`).
  **τ-boundary convention**: its position is the protocol path through `τ i` and its value at `τ i`
  afterwards (`alg.γ w r i (min t (τ i))`); its messages are truthful for `u < τ i` and there is no
  transmission for `u ≥ τ i`.  The silent-from-start subcase is `τ i = 0`.

## Results

| source / item | Lean name | status |
|---|---|---|
| D1: Byzantine message of the source run equals the current one (any faulty paths) | `byzMessage_eq` | PROVED |
| D1: Byzantine channel recovery, actual paths = strategy paths | `pos_self`, `byzNewsReaches_fixed` | PROVED |
| D1: causality recovery, the current `Compose.CommOk` at Byzantine faults | `byzCommOk_fixed` | PROVED |
| D1: transcript recovery, `CertifiedSearch.Consistent true` (Evacuation, l.64–78) | `srcConsistent_fixed` | PROVED |
| D1: certificate bridge with actual sender positions: source certificate ⇒ fixed-path one | `certified_of_srcCertified` | PROVED (CONDITIONAL: the fixed paths are legal faulty paths, `hadm`) |
| silent Byzantine slice ([Georgiou2023OptimalCircle] Cor. 1 p.3): `msg true = msg false` | `msg_true_eq_false_of_silent` | PROVED |
| D1c: τ-boundary convention | `crashPaths_before`, `crashPaths_after`, `crashMessage_before`, `crashMessage_after`, `crashMessage_truthful` | PROVED |
| D1c: silent-from-start (`τ = 0`) news = `Crash.meaning`, common honest receivers, local channels | `crashNews_silent`, `crashNewsReaches_silent` | PROVED |
| local channels (f2f, sr, wireless) | `local_f2f`, `local_sr`, `local_wireless` | PROVED |
| goal readings (`LinearSearch`, `LinearEvacuation`) unchanged by faulty motion (any `P`, any `τ`) | `honestReaches_pos`, `honestAllReach_pos`, `honestReaches_crash`, `honestAllReach_crash` | PROVED |
| separating execution, F2F Byzantine (k = 2, f = 1, unit disk): a claim delivered face to face in the source run, impossible on the fixed path | `byzantine_separation` | PROVED |
| separating execution, crash with τ = 1/2: actual path ≠ fixed path | `crash_separation` | PROVED (refutes equality of physical paths) |

## Row statuses (contract #791, ruling 8 Dec 2026)

* Tracker rows 12 and 13: PROVED for the fixed-path / initial-silence adversary of the generated
  models, WITHHELD for source motion until replayed on these executions (coordinator batch / 2b).
* [Georgiou2023OptimalCircle] Thm 1 and Cor. 1 p.3 (lower bounds): the transfer is limited to the
  silent slice (`crashNewsReaches_silent`, `msg_true_eq_false_of_silent`) and is CONDITIONAL on the
  strategy/observation projection; no transfer theorem is stated here.
* [Leonardos2023Symmetric] Thms 4 p.7 and 7 p.14 (f = 2), [Behrouz2025Byzantine] general-f rows and
  every source-motion upper bound: WITHHELD (NOT STATED).
* Fixed-path variants (`DiskThreeCrash`, `DiskThreeByzantine`, the LineCrash notes) keep their
  readings; LinearSearch `LineByzantine` is a downstream candidate only.
* The witnesses separate observations and paths; they do not refute any time bound.
-/

namespace MobilityMatters.Assemble.Search.FaultyTrajectories

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-! ## Actual paths -/

/-- The **actual paths** of a run: a robot the adversary made faulty follows the adversary's path
`P i`, the others their strategy path `γ i`. -/
noncomputable def actualPaths {k : ℕ} (w : SearchInstance)
    (γ P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i t => if i.val ∈ w.faulty then P i t else γ i t

theorem actualPaths_honest {k : ℕ} (w : SearchInstance)
    (γ P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) {i : Fin k} (hi : i.val ∉ w.faulty) :
    actualPaths w γ P i = γ i := by
  funext t; simp [actualPaths, hi]

theorem actualPaths_faulty {k : ℕ} (w : SearchInstance)
    (γ P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) {i : Fin k} (hi : i.val ∈ w.faulty) :
    actualPaths w γ P i = P i := by
  funext t; simp [actualPaths, hi]

/-- When the adversary's paths are the strategy paths, the actual paths are the strategy paths. -/
theorem actualPaths_self {k : ℕ} (w : SearchInstance)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) : actualPaths w γ γ = γ := by
  funext i t; unfold actualPaths; split_ifs <;> rfl

/-- The **legal faulty paths** of the instance `w`: every faulty robot starts at the start, stays in
the domain and moves at most at its speed. -/
def FaultyPathsOk {k : ℕ} (w : SearchInstance) (P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  ∀ i : Fin k, i.val ∈ w.faulty →
    P i 0 = w.start ∧ (∀ t, 0 ≤ t → P i t ∈ w.domain) ∧
      ∀ s t, 0 ≤ s → s ≤ t → dist (P i s) (P i t) ≤ w.speeds i.val * (t - s)

/-! ## Byzantine robots that may alter their paths -/

/-- The positions of the run of `w` at the outcome `r` when the faulty robots follow `P`. -/
noncomputable def pos (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  actualPaths w (alg.γ w r) P

theorem pos_self (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ) :
    pos alg w r (alg.γ w r) = alg.γ w r :=
  actualPaths_self w (alg.γ w r)

/-- The **message** of robot `j` at the time `u` in the source run: a faulty robot sends the
adversary's claim (`none` is silence); a reliable one announces the hidden point when it stands
on it, at its actual position. -/
noncomputable def byzMessage (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) (j : Fin alg.k) (u : ℝ) :
    Option (EuclideanSpace ℝ (Fin 2)) :=
  if j.val ∈ w.faulty then w.lies j.val u
  else if pos alg w r P j u = w.hidden then some w.hidden else none

/-- **Message recovery**: the message of the source run is the message of the current Byzantine
reading, whatever the faulty paths. -/
theorem byzMessage_eq (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    byzMessage alg w r P = Model.Faults.Byzantine.message alg w r := by
  funext j u
  by_cases h : j.val ∈ w.faulty
  · simp [byzMessage, Model.Faults.Byzantine.message, h]
  · simp [byzMessage, Model.Faults.Byzantine.message, h, pos, actualPaths]

/-- The **news** of robot `j` at the time `u` reaches robot `i` by the time `s` in the source run:
a channel on the actual positions, and a message that differs between the two runs. -/
def byzNewsReaches (L : Model.Communication.LearnsRel) (alg : SearchStrategy)
    (w w' : SearchInstance) (r : Fin alg.k → ℝ)
    (P P' : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) (j i : Fin alg.k) (u s : ℝ) : Prop :=
  L alg.senders (pos alg w r P) j i u s ∧ byzMessage alg w r P j u ≠ byzMessage alg w' r P' j u

/-- **Channel recovery**: with the strategy paths as actual paths, the news of the source run is
the news of the current Byzantine reading. -/
theorem byzNewsReaches_fixed (L : Model.Communication.LearnsRel) (alg : SearchStrategy)
    (w w' : SearchInstance) (r : Fin alg.k → ℝ) (j i : Fin alg.k) (u s : ℝ) :
    byzNewsReaches L alg w w' r (alg.γ w r) (alg.γ w' r) j i u s ↔
      Model.Faults.Byzantine.meaning.newsReaches L alg w w' r j i u s := by
  unfold byzNewsReaches
  rw [pos_self, byzMessage_eq, byzMessage_eq]
  exact Iff.rfl

/-- The **causality condition of the source runs**: between two instances of the same shape up to
the faults, with the faulty paths `P r`, `P' r` at the outcome `r`, the strategy paths differ only
after news has reached the robot through a channel on the actual positions. -/
def ByzCommOk (L : Model.Communication.LearnsRel) (alg : SearchStrategy) (w w' : SearchInstance)
    (P P' : (Fin alg.k → ℝ) → Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  SameShapeUpToFaults w w' →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ), alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ byzNewsReaches L alg w w' r (P r) (P' r) j i u s

/-- **Causality recovery**: with the strategy paths as actual paths, the source condition is the
current `Compose.CommOk` of a model with Byzantine faults. -/
theorem byzCommOk_fixed (Q : Compose.Parts)
    (hF : Q.faults = Model.Faults.Byzantine.meaning) (alg : SearchStrategy)
    (w w' : SearchInstance) :
    ByzCommOk Q.communication.learns alg w w' (alg.γ w) (alg.γ w') ↔ Compose.CommOk Q alg w w' := by
  unfold ByzCommOk Compose.CommOk
  rw [hF]
  simp only [byzNewsReaches_fixed]
  exact Iff.rfl

/-! ### The certificate with actual sender positions -/

/-- **`w'` with the faulty paths `P'` explains the transcript of `w` with `P` up to `t`**: the same
shape up to the faults, the same messages, and every non-silent broadcast at the same **actual**
sender position. -/
def SrcConsistent (alg : SearchStrategy) (w : SearchInstance)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) (w' : SearchInstance)
    (P' : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  SameShapeUpToFaults w w' ∧
    (∀ (j : Fin alg.k) (u : ℝ), 0 ≤ u → u ≤ t →
      byzMessage alg w' alg.coins P' j u = byzMessage alg w alg.coins P j u) ∧
    ∀ (j : Fin alg.k) (u : ℝ), 0 ≤ u → u ≤ t → byzMessage alg w alg.coins P j u ≠ none →
      pos alg w' alg.coins P' j u = pos alg w alg.coins P j u

/-- **The source certificate**: every instance of the domain with at most `f` faulty indices and
legal faulty paths that explains the transcript up to `t` places the hidden point at the same
point. -/
def SrcCertified (D : Family.Domain.Meaning) (f : ℕ) (alg : SearchStrategy) (w : SearchInstance)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  ∀ (w' : SearchInstance) (P' : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)), D.ok w' →
    w'.faulty.card ≤ f → FaultyPathsOk w' P' → SrcConsistent alg w P w' P' t → w'.hidden = w.hidden

/-- **Transcript recovery**: on the strategy paths, the source transcript is the transcript of the
certified-search goal (`CertifiedSearch.Consistent true`, Evacuation). -/
theorem srcConsistent_fixed (alg : SearchStrategy) (w w' : SearchInstance) (t : ℝ) :
    SrcConsistent alg w (alg.γ w alg.coins) w' (alg.γ w' alg.coins) t ↔
      Family.Evacuation.Goal.CertifiedSearch.Consistent true alg w w' t := by
  unfold SrcConsistent Family.Evacuation.Goal.CertifiedSearch.Consistent
  simp only [pos_self, byzMessage_eq, Family.Evacuation.Goal.CertifiedSearch.msg_true]

/-- **Certificate bridge**: a source certificate on the strategy paths gives the certificate of the
current goal, when the strategy paths of the domain's instances are legal faulty paths. -/
theorem certified_of_srcCertified (D : Family.Domain.Meaning) (f : ℕ) (alg : SearchStrategy)
    (w : SearchInstance) (t : ℝ)
    (hadm : ∀ w' : SearchInstance, D.ok w' → FaultyPathsOk w' (alg.γ w' alg.coins))
    (h : SrcCertified D f alg w (alg.γ w alg.coins) t) :
    Family.Evacuation.Goal.CertifiedSearch.Certified D f true alg w t :=
  fun w' hD hc hcons =>
    h w' (alg.γ w' alg.coins) hD hc (hadm w' hD) ((srcConsistent_fixed alg w w' t).2 hcons)

/-- **The silent Byzantine slice**: when every faulty robot stays silent, the Byzantine transcript
is the silent-fault one ([Georgiou2023OptimalCircle] Cor. 1 p.3 uses this adversary). -/
theorem msg_true_eq_false_of_silent (alg : SearchStrategy) (w : SearchInstance)
    (h : ∀ j : Fin alg.k, j.val ∈ w.faulty → ∀ u, w.lies j.val u = none) :
    Family.Evacuation.Goal.CertifiedSearch.msg true alg w =
      Family.Evacuation.Goal.CertifiedSearch.msg false alg w := by
  funext j u
  by_cases hj : j.val ∈ w.faulty
  · simp [Family.Evacuation.Goal.CertifiedSearch.msg, hj, h j hj]
  · simp [Family.Evacuation.Goal.CertifiedSearch.msg, hj]

/-! ## Crash-faulty robots that stop and stay idle -/

/-- **Crash paths**, τ-boundary convention: a faulty robot `i` follows the protocol path through
its crash time `τ i` and stays at its value at `τ i` afterwards. -/
noncomputable def crashPaths {k : ℕ} (w : SearchInstance)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Fin k → ℝ) :
    Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  actualPaths w γ (fun i t => γ i (min t (τ i)))

/-- The crash times are non-negative. -/
def CrashTimesOk {k : ℕ} (w : SearchInstance) (τ : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, i.val ∈ w.faulty → 0 ≤ τ i

/-- The positions of the crash run of `w` at the outcome `r`. -/
noncomputable def crashPos (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  crashPaths w (alg.γ w r) τ

/-- **Crash messages**, τ-boundary convention: none from a faulty robot at or after its crash time
(`τ j ≤ u`); otherwise the truthful announcement of the hidden point at the actual position. -/
noncomputable def crashMessage (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) (j : Fin alg.k) (u : ℝ) : Option (EuclideanSpace ℝ (Fin 2)) :=
  if j.val ∈ w.faulty ∧ τ j ≤ u then none
  else if crashPos alg w r τ j u = w.hidden then some w.hidden else none

theorem crashPaths_before {k : ℕ} (w : SearchInstance)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Fin k → ℝ) {i : Fin k} {t : ℝ}
    (h : t ≤ τ i) : crashPaths w γ τ i t = γ i t := by
  unfold crashPaths actualPaths
  split_ifs
  · simp [min_eq_left h]
  · rfl

theorem crashPaths_after {k : ℕ} (w : SearchInstance)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Fin k → ℝ) {i : Fin k} {t : ℝ}
    (hi : i.val ∈ w.faulty) (h : τ i ≤ t) : crashPaths w γ τ i t = γ i (τ i) := by
  simp [crashPaths, actualPaths, hi, min_eq_right h]

theorem crashPos_honest (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) {i : Fin alg.k} (hi : i.val ∉ w.faulty) :
    crashPos alg w r τ i = alg.γ w r i :=
  by unfold crashPos crashPaths; exact actualPaths_honest w _ _ hi

theorem crashMessage_after (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) {j : Fin alg.k} {u : ℝ} (hj : j.val ∈ w.faulty) (h : τ j ≤ u) :
    crashMessage alg w r τ j u = none := by
  simp [crashMessage, hj, h]

theorem crashMessage_before (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) {j : Fin alg.k} {u : ℝ} (h : u < τ j) :
    crashMessage alg w r τ j u = if alg.γ w r j u = w.hidden then some w.hidden else none := by
  have hn : ¬ (j.val ∈ w.faulty ∧ τ j ≤ u) := fun h' => absurd h'.2 (not_le.2 h)
  unfold crashMessage
  rw [ite_eq_right hn, crashPos, crashPaths_before w _ τ (le_of_lt h)]

theorem crashMessage_truthful (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (τ : Fin alg.k → ℝ) {j : Fin alg.k} {u : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (h : crashMessage alg w r τ j u = some y) :
    y = w.hidden ∧ crashPos alg w r τ j u = w.hidden := by
  unfold crashMessage at h
  split_ifs at h with h1 h2
  · exact ⟨(Option.some.inj h).symm, h2⟩

/-- Robot `j` has news by the time `u` in the crash run: it has sent a message. -/
def CrashNews (alg : SearchStrategy) (w : SearchInstance) (τ : Fin alg.k → ℝ) (j : Fin alg.k)
    (u : ℝ) : Prop :=
  ∃ v, 0 ≤ v ∧ v ≤ u ∧ crashMessage alg w alg.coins τ j v ≠ none

/-- The news of robot `j` at `u` reaches robot `i` by `s` in one of the two crash runs, through a
channel on the actual positions of that run. -/
def crashNewsReaches (L : Model.Communication.LearnsRel) (alg : SearchStrategy)
    (w w' : SearchInstance) (r : Fin alg.k → ℝ) (τ τ' : Fin alg.k → ℝ) (j i : Fin alg.k)
    (u s : ℝ) : Prop :=
  (L alg.senders (crashPos alg w r τ) j i u s ∧ CrashNews alg w τ j u) ∨
    (L alg.senders (crashPos alg w' r τ') j i u s ∧ CrashNews alg w' τ' j u)

/-- **Silent from the start** (`τ = 0`): the news of the crash run is the news of the current
crash reading. -/
theorem crashNews_silent (alg : SearchStrategy) (w : SearchInstance) (τ : Fin alg.k → ℝ)
    (hτ : ∀ j : Fin alg.k, j.val ∈ w.faulty → τ j = 0) (j : Fin alg.k) (u : ℝ) :
    CrashNews alg w τ j u ↔ j.val ∉ w.faulty ∧ Found alg w j u := by
  constructor
  · rintro ⟨v, hv0, hvu, hm⟩
    by_cases hj : j.val ∈ w.faulty
    · exact absurd (crashMessage_after alg w alg.coins τ hj (by rw [hτ j hj]; exact hv0)) hm
    · refine ⟨hj, v, hv0, hvu, ?_⟩
      by_contra hne
      apply hm
      simp [crashMessage, hj, crashPos_honest alg w alg.coins τ hj, hne]
  · rintro ⟨hj, v, hv0, hvu, hγ⟩
    refine ⟨v, hv0, hvu, ?_⟩
    simp [crashMessage, hj, crashPos_honest alg w alg.coins τ hj, hγ]

/-- A learning relation is **local** when it reads only the paths of the two robots. -/
def Local (L : Model.Communication.LearnsRel) : Prop :=
  ∀ {k : ℕ} (S : Set (Fin k)) (γ γ' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (j i : Fin k)
    (u s : ℝ), γ j = γ' j → γ i = γ' i → (L S γ j i u s ↔ L S γ' j i u s)

theorem local_f2f : Local Model.Communication.F2f.meaning.learns := by
  intro k S γ γ' j i u s hj hi
  show FaceToFace γ j i u s ↔ FaceToFace γ' j i u s
  simp only [FaceToFace, hj, hi]

theorem local_sr : Local Model.Communication.Sr.meaning.learns := by
  intro k S γ γ' j i u s hj hi
  show SenderReceiver S γ j i u s ↔ SenderReceiver S γ' j i u s
  simp only [SenderReceiver, FaceToFace, hj, hi]

theorem local_wireless : Local Model.Communication.Wireless.meaning.learns :=
  fun _ _ _ _ _ _ _ _ _ => Iff.rfl

/-- **Crash recovery on honest receivers**: silent from the start (`τ = 0`) and a local channel,
the news reaching a robot that is honest in both runs is the news of `Crash.meaning`. -/
theorem crashNewsReaches_silent (L : Model.Communication.LearnsRel) (hL : Local L)
    (alg : SearchStrategy) (w w' : SearchInstance) (r : Fin alg.k → ℝ) (τ τ' : Fin alg.k → ℝ)
    (hτ : ∀ j : Fin alg.k, j.val ∈ w.faulty → τ j = 0)
    (hτ' : ∀ j : Fin alg.k, j.val ∈ w'.faulty → τ' j = 0) (j i : Fin alg.k)
    (hi : i.val ∉ w.faulty) (hi' : i.val ∉ w'.faulty) (u s : ℝ) :
    crashNewsReaches L alg w w' r τ τ' j i u s ↔
      Model.Faults.Crash.meaning.newsReaches L alg w w' r j i u s := by
  have key : ∀ (v : SearchInstance) (σ : Fin alg.k → ℝ),
      (∀ j : Fin alg.k, j.val ∈ v.faulty → σ j = 0) → i.val ∉ v.faulty →
      ((L alg.senders (crashPos alg v r σ) j i u s ∧ CrashNews alg v σ j u) ↔
        (L alg.senders (alg.γ v r) j i u s ∧ (j.val ∉ v.faulty ∧ Found alg v j u))) := by
    intro v σ hσ hiv
    rw [crashNews_silent alg v σ hσ]
    constructor
    · rintro ⟨hL1, hj, hf⟩
      exact ⟨(hL alg.senders _ _ j i u s (crashPos_honest alg v r σ hj)
        (crashPos_honest alg v r σ hiv)).1 hL1, hj, hf⟩
    · rintro ⟨hL1, hj, hf⟩
      exact ⟨(hL alg.senders _ _ j i u s (crashPos_honest alg v r σ hj)
        (crashPos_honest alg v r σ hiv)).2 hL1, hj, hf⟩
  show _ ↔ ((L alg.senders (alg.γ w r) j i u s ∧ (j.val ∉ w.faulty ∧ Found alg w j u)) ∨
      (L alg.senders (alg.γ w' r) j i u s ∧ (j.val ∉ w'.faulty ∧ Found alg w' j u)))
  unfold crashNewsReaches
  rw [key w τ hτ hi, key w' τ' hτ' hi']

/-! ## Goal readings -/

/-- A robot that is not faulty reaches the hidden point on the paths `Q`. -/
def HonestReaches (alg : SearchStrategy) (w : SearchInstance)
    (Q : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (i : Fin alg.k) (t : ℝ), i.val ∉ w.faulty ∧ 0 ≤ t ∧ Q i t = w.hidden

/-- Every robot that is not faulty reaches the hidden point on the paths `Q`. -/
def HonestAllReach (alg : SearchStrategy) (w : SearchInstance)
    (Q : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin alg.k, i.val ∉ w.faulty → ∃ t, 0 ≤ t ∧ Q i t = w.hidden

theorem honestReaches_iff (alg : SearchStrategy) (w : SearchInstance)
    (Q : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2))
    (hQ : ∀ i : Fin alg.k, i.val ∉ w.faulty → Q i = alg.γ w alg.coins i) :
    HonestReaches alg w Q ↔ LinearSearch alg w := by
  constructor
  · rintro ⟨i, t, hi, ht, h⟩
    exact ⟨i, t, hi, ht, by rw [← hQ i hi]; exact h⟩
  · rintro ⟨i, t, hi, ht, h⟩
    exact ⟨i, t, hi, ht, by rw [hQ i hi]; exact h⟩

theorem honestAllReach_iff (alg : SearchStrategy) (w : SearchInstance)
    (Q : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2))
    (hQ : ∀ i : Fin alg.k, i.val ∉ w.faulty → Q i = alg.γ w alg.coins i) :
    HonestAllReach alg w Q ↔ LinearEvacuation alg w := by
  constructor
  · intro h i hi
    obtain ⟨t, ht, h'⟩ := h i hi
    exact ⟨t, ht, by rw [← hQ i hi]; exact h'⟩
  · intro h i hi
    obtain ⟨t, ht, h'⟩ := h i hi
    exact ⟨t, ht, by rw [hQ i hi]; exact h'⟩

theorem honestReaches_pos (alg : SearchStrategy) (w : SearchInstance)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    HonestReaches alg w (pos alg w alg.coins P) ↔ LinearSearch alg w :=
  honestReaches_iff alg w _ fun _ hi => actualPaths_honest w _ _ hi

theorem honestAllReach_pos (alg : SearchStrategy) (w : SearchInstance)
    (P : Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    HonestAllReach alg w (pos alg w alg.coins P) ↔ LinearEvacuation alg w :=
  honestAllReach_iff alg w _ fun _ hi => actualPaths_honest w _ _ hi

theorem honestReaches_crash (alg : SearchStrategy) (w : SearchInstance) (τ : Fin alg.k → ℝ) :
    HonestReaches alg w (crashPos alg w alg.coins τ) ↔ LinearSearch alg w :=
  honestReaches_iff alg w _ fun _ hi => crashPos_honest alg w _ τ hi

theorem honestAllReach_crash (alg : SearchStrategy) (w : SearchInstance) (τ : Fin alg.k → ℝ) :
    HonestAllReach alg w (crashPos alg w alg.coins τ) ↔ LinearEvacuation alg w :=
  honestAllReach_iff alg w _ fun _ hi => crashPos_honest alg w _ τ hi

/-! ## Separating executions (unit disk, k = 2, f = 1) -/

/-- The unit vector `e`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := norm_e1
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The assigned paths: robot `0` waits at the centre, robot `1` walks to `e` and stays. -/
noncomputable def fixedPaths : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i t => if i = 0 then 0 else min t 1 • e1

/-- The tent: `0` at `0`, `1/2` at `1/2`, `0` from `1` on. -/
noncomputable def tri (t : ℝ) : ℝ := max 0 (min t (1 - t))

/-- The Byzantine detour: to `e/2` at time `1/2` and back to the centre at time `1`. -/
noncomputable def detourPaths : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ t => tri t • e1

/-- The instance: the unit disk, start at the centre, exit at `-e`, robot `1` faulty, claiming
the exit at `e` at the time `1`. -/
noncomputable def sepInstance : SearchInstance where
  k := 2
  carrySpeed := 1
  hidden := -e1
  exits := {-e1}
  domain := Metric.closedBall 0 1
  start := 0
  fence := ∅
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := {1}
  crashed := 0
  lies := fun j t => if j = 1 ∧ t = 1 then some e1 else none

theorem tri_lip (a b : ℝ) : |tri a - tri b| ≤ |a - b| := by
  unfold tri
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have : |1 - a - (1 - b)| = |a - b| := by
    rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  rw [this, max_self]

theorem tri_nonneg (t : ℝ) : 0 ≤ tri t := le_max_left _ _

theorem tri_le (t : ℝ) : tri t ≤ 1 / 2 := by
  unfold tri
  refine max_le (by norm_num) ?_
  rcases le_total t (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The detour is a legal faulty path: start, unit disk, unit speed. -/
theorem detour_ok : FaultyPathsOk (k := 2) sepInstance detourPaths := by
  intro i _
  refine ⟨?_, ?_, ?_⟩
  · simp [detourPaths, tri, sepInstance]
  · intro t _
    show tri t • e1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [mem_closedBall_zero_iff, norm_smul, norm_e1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (tri_nonneg t)]
    linarith [tri_le t]
  · intro s t _ hst
    show dist (tri s • e1) (tri t • e1) ≤ 1 * (t - s)
    rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, one_mul]
    calc |tri s - tri t| ≤ |s - t| := tri_lip s t
      _ = t - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]

/-- **Byzantine separating execution** (F2F). In the source run the faulty robot `1` takes the
legal detour, is back at the centre at the time `1` and hands its false claim `e` (the exit is at
`-e`) to the honest robot `0` face to face; on the assigned path it is at `e` at the time `1` and
cannot. -/
theorem byzantine_separation :
    FaultyPathsOk (k := 2) sepInstance detourPaths ∧
      sepInstance.lies 1 1 = some e1 ∧ e1 ≠ sepInstance.hidden ∧
      FaceToFace (actualPaths sepInstance fixedPaths detourPaths) 1 0 1 1 ∧
      ¬ FaceToFace fixedPaths 1 0 1 1 := by
  refine ⟨detour_ok, by simp [sepInstance], ?_, ?_, ?_⟩
  · show e1 ≠ -e1
    intro h
    have h2 : (2 : ℝ) • e1 = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel e1
    have := congrArg norm h2
    rw [norm_smul, norm_e1, norm_zero] at this
    norm_num at this
  · refine Or.inr ⟨1, le_refl _, le_refl _, ?_⟩
    have h1 : (1 : Fin 2).val ∈ sepInstance.faulty := by simp [sepInstance]
    have h0 : (0 : Fin 2).val ∉ sepInstance.faulty := by simp [sepInstance]
    rw [actualPaths, ite_eq_left h1, actualPaths, ite_eq_right h0]
    simp [detourPaths, fixedPaths, tri]
  · rintro (h | ⟨u, h1, h2, h⟩)
    · exact absurd h (by decide)
    · have hu : u = 1 := le_antisymm h2 h1
      subst hu
      simp [fixedPaths, e1_ne_zero] at h

/-- **Crash separating execution**: robot `1` crashes at `τ = 1/2` and stays at `e/2`; on the
assigned path it is at `e` at the time `1`.  This refutes equality of physical paths. -/
theorem crash_separation :
    crashPaths sepInstance fixedPaths (fun _ => (1 / 2 : ℝ)) 1 1 ≠ fixedPaths 1 1 := by
  have h1 : (1 : Fin 2).val ∈ sepInstance.faulty := by simp [sepInstance]
  rw [crashPaths_after sepInstance fixedPaths _ h1 (by norm_num)]
  have ha : fixedPaths 1 (1 / 2) = (1 / 2 : ℝ) • e1 := by
    simp only [fixedPaths, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hb : fixedPaths 1 1 = e1 := by
    simp only [fixedPaths, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), min_self, one_smul]
  rw [ha, hb]
  intro h
  have := congrArg norm h
  rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs] at this
  norm_num at this

end MobilityMatters.Assemble.Search.FaultyTrajectories

