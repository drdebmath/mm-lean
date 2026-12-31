module

public import MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
public import MobilityMatters.Survey.PatternSequences.GoalBridge
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# `pattern-sequences/ssync-chirality`, step S1: one engine round is an abstract step

Hub task #6845 (plan G of #6841).  The proofs of [Das2015Sequences] Theorem 1 (p. 138) speak of
global points: "the robots that are active move to ...".  A robot of the engine reads a view in its
own frame.  This file connects the two, at the engine of `model_ssync_chirality`
(`SsyncChiralityModel.lean`), in both directions, so later steps need no frames, views or units.

**A rule is a relation.**  `Rule` gives, for the series `S`, the multiset `C` of robot positions
(strong multiplicity, p. 133) and the own position `x`, the **set of allowed global targets**.  It
is a set and not one point because of remark G4 of #6841: a robot on the centre of a symmetric
configuration has `ρ = 1` (Def. 2, p. 135; Fig. 1b) and must choose a direction from its own frame.
A rule with one target cannot say this, since its target there is fixed by the symmetry
(`IsRule.symm_mem` is the relational form: the allowed targets are closed under the symmetry).

| Source | Lean name | Status |
|---|---|---|
| the active robots move to allowed targets, the others stay (SSYNC, rigid moves, p. 133) | `AbsStep`, `AbsRun` | DEFINED |
| the targets a program can reach, over all frames of the common chirality (p. 133) | `ruleOf` | DEFINED |
| this set is not empty and commutes with direct similarities | `ruleOf_isRule` | PROVED |
| one round of any program is an abstract step | `engine_round` | PROVED |
| every abstract run of `ruleOf prog` is a run of the engine | `exists_engine_run` | PROVED |
| `SeqSolves` is: every fair abstract run from the start forms the series | `solves_iff_abs` | PROVED |
| a rule gives one program for all teams, whose targets the rule allows | `progOf`, `ruleOf_progOf`, `progU` | PROVED |
| that program solves every instance that the rule solves | `solves_of_rule` | PROVED |
| the "if" half of Theorem 1, p. 138, in terms of rules | `theorem1If_iff_rule` | PROVED (an equivalence) |
| Theorem 1, p. 138 | `SsyncChiralityModel.Theorem1If`, `Theorem1OnlyIf` | STATED ONLY (not proved here) |

**How to use it.**  "If" (S2 to S6): define a `Rule`, prove `Equivariant`, make it total with
`orStay` where it names no target, prove `SolvesAbs` on the class, and apply `theorem1If_of_rule`.
"Only if" (S7): `solves_iff_abs` turns a solver into the statement that every fair abstract run of
`ruleOf prog` forms the series, where the prover chooses the schedule and, at each activation, any
target in the set.

No gap of the source is used or repaired here.

`toLocal_isDirect` and `visiblePositions_all` restate `ChiralityRule.toLocal_isDirect` and
`ChiralityRule.visiblePositions_unlimited` (`PatternFormation/ChiralityGlobalRule.lean`).  Importing
that file would bring the import closure to 65 files, above the budget of 60.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.EngineStep

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternFormation
open MobilityMatters.Survey.PatternSequences.SsyncChiralityModel

noncomputable section

/-! ## Frames of the common chirality are the direct similarities -/

/-- A frame of determinant one reads the plane by a direct similarity. -/
theorem toLocal_isDirect (F : Frame) (h : F.R.det = 1) : IsDirectSimilarity F.toLocal := by
  refine ⟨F.scale, F.scale_pos, PatternFormation.Shared.frame_dist_toLocal F, fun x y z => ?_⟩
  rw [Matrix.det_fin_two] at h
  simp only [signedArea, NonVacuity.toLocal_0, NonVacuity.toLocal_1]
  linear_combination (F.scale ^ 2 * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0))) * h

/-- The local-to-global map of a frame of determinant one is a direct similarity. -/
theorem toGlobal_isDirect (F : Frame) (h : F.R.det = 1) : IsDirectSimilarity F.toGlobal := by
  obtain ⟨r, hr, hd, ha⟩ := toLocal_isDirect F h
  refine ⟨r⁻¹, inv_pos.2 hr, fun x y => ?_, fun x y z => ?_⟩
  · have := hd (F.toGlobal x) (F.toGlobal y)
    simp only [Frame.toLocal_toGlobal] at this
    rw [this, inv_mul_cancel_left₀ hr.ne']
  · have := ha (F.toGlobal x) (F.toGlobal y) (F.toGlobal z)
    simp only [Frame.toLocal_toGlobal] at this
    rw [this, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]

/-- Direct similarities compose. -/
theorem isDirect_comp {f g : P → P} (hf : IsDirectSimilarity f) (hg : IsDirectSimilarity g) :
    IsDirectSimilarity (f ∘ g) := by
  obtain ⟨r, hr, hd, ha⟩ := hf
  obtain ⟨s, hs, hd', ha'⟩ := hg
  refine ⟨r * s, mul_pos hr hs, fun x y => ?_, fun x y z => ?_⟩
  · simp only [Function.comp_apply, hd, hd', mul_assoc]
  · simp only [Function.comp_apply, ha, ha', mul_pow, mul_assoc]

/-- The frame that reads the plane by `x ↦ b + r R_θ x`. -/
def simFrame (r θ : ℝ) (hr : 0 < r) (b : P) : Frame where
  origin := !₂[-(r⁻¹ * (Real.cos θ * b 0 + Real.sin θ * b 1)),
    -(r⁻¹ * (-Real.sin θ * b 0 + Real.cos θ * b 1))]
  scale := r
  scale_pos := hr
  R := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  orthogonal := by
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- The frame `simFrame` has determinant one. -/
theorem simFrame_det (r θ : ℝ) (hr : 0 < r) (b : P) : (simFrame r θ hr b).R.det = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [simFrame, Matrix.det_fin_two_of]
  nlinarith

/-- The frame `simFrame` reads the plane by `dirSim`. -/
theorem simFrame_toLocal (r θ : ℝ) (hr : 0 < r) (b : P) :
    (simFrame r θ hr b).toLocal = dirSim r θ b := by
  have h := Real.sin_sq_add_cos_sq θ
  have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  funext x
  ext i
  fin_cases i
  · show (simFrame r θ hr b).toLocal x 0 = _
    rw [NonVacuity.toLocal_0]
    simp [simFrame, dirSim]
    linear_combination (b 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * hr' + b 0 * h
  · show (simFrame r θ hr b).toLocal x 1 = _
    rw [NonVacuity.toLocal_1]
    simp [simFrame, dirSim]
    linear_combination (b 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * hr' + b 1 * h

/-- **Every direct similarity is read by some frame of the common chirality.** -/
theorem exists_frame {σ : P → P} (h : IsDirectSimilarity σ) :
    ∃ F : Frame, F.R.det = 1 ∧ F.toLocal = σ := by
  obtain ⟨r, hr, θ, b, rfl⟩ := eq_dirSim_of_isDirectSimilarity h
  exact ⟨simFrame r θ hr b, simFrame_det r θ hr b, simFrame_toLocal r θ hr b⟩

/-! ## Rules and abstract steps -/

/-- A **rule**: the series, the multiset of the positions of all robots and the own position give
the set of allowed targets, all in global coordinates. -/
abbrev Rule : Type := SeqData → Multiset P → P → Set P

/-- The rule commutes with every direct similarity `x ↦ b + r R_θ x`, `r > 0`.  One inclusion is
enough, because the direct similarities are a group (`Equivariant.mem_iff`). -/
def Equivariant (D : Rule) : Prop :=
  ∀ r > 0, ∀ (θ : ℝ) (b : P) (S : SeqData) (C : Multiset P) (x y : P), y ∈ D S C x →
    dirSim r θ b y ∈ D S (C.map (dirSim r θ b)) (dirSim r θ b x)

/-- A rule that robots with a common chirality can follow: equivariant, and with a target for
every robot. -/
structure IsRule (D : Rule) : Prop where
  equivariant : Equivariant D
  total : ∀ S C x, (D S C x).Nonempty

/-- An equivariant rule commutes with every direct similarity in the metric sense. -/
theorem Equivariant.map {D : Rule} (hD : Equivariant D) {σ : P → P} (hσ : IsDirectSimilarity σ)
    {S : SeqData} {C : Multiset P} {x y : P} (h : y ∈ D S C x) : σ y ∈ D S (C.map σ) (σ x) := by
  obtain ⟨r, hr, θ, b, rfl⟩ := eq_dirSim_of_isDirectSimilarity hσ
  exact hD r hr θ b S C x y h

/-- Equivariance in both directions. -/
theorem Equivariant.mem_iff {D : Rule} (hD : Equivariant D) {σ : P → P}
    (hσ : IsDirectSimilarity σ) {S : SeqData} {C : Multiset P} {x y : P} :
    σ y ∈ D S (C.map σ) (σ x) ↔ y ∈ D S C x := by
  refine ⟨fun h => ?_, hD.map hσ⟩
  obtain ⟨F, hF, rfl⟩ := exists_frame hσ
  have := hD.map (toGlobal_isDirect F hF) h
  simpa only [Multiset.map_map, Function.comp_def, Frame.toGlobal_toLocal, Multiset.map_id']
    using this

/-- **Remark G4**: if a direct similarity keeps the configuration and the robot's own position (a
robot on the centre), then the set of its allowed targets is closed under it. -/
theorem IsRule.symm_mem {D : Rule} (hD : IsRule D) {σ : P → P} (hσ : IsDirectSimilarity σ)
    {S : SeqData} {C : Multiset P} {x y : P} (hC : C.map σ = C) (hx : σ x = x)
    (h : y ∈ D S C x) : σ y ∈ D S C x := by
  have := hD.equivariant.map hσ h
  rwa [hC, hx] at this

open Classical in
/-- The rule `D`, where a robot without a target stays. -/
def orStay (D : Rule) : Rule := fun S C x => if (D S C x).Nonempty then D S C x else {x}

/-- `orStay` agrees with the rule where the rule names a target. -/
theorem orStay_of_nonempty {D : Rule} {S : SeqData} {C : Multiset P} {x : P}
    (h : (D S C x).Nonempty) : orStay D S C x = D S C x := ite_eq_left h

/-- `orStay` lets a robot without a target stay. -/
theorem orStay_of_empty {D : Rule} {S : SeqData} {C : Multiset P} {x : P}
    (h : ¬ (D S C x).Nonempty) : orStay D S C x = {x} := ite_eq_right h

/-- An equivariant rule becomes total if robots without a target stay. -/
theorem orStay_isRule {D : Rule} (hD : Equivariant D) : IsRule (orStay D) := by
  refine ⟨fun r hr θ b S C x y h => ?_, fun S C x => ?_⟩
  · have hσ : IsDirectSimilarity (dirSim r θ b) := by
      rw [← simFrame_toLocal r θ hr b]
      exact toLocal_isDirect _ (simFrame_det r θ hr b)
    by_cases hne : (D S C x).Nonempty
    · rw [orStay_of_nonempty hne] at h
      have := hD.map hσ h
      rwa [orStay_of_nonempty ⟨_, this⟩]
    · have hne' : ¬ (D S (C.map (dirSim r θ b)) (dirSim r θ b x)).Nonempty := by
        rintro ⟨z, hz⟩
        obtain ⟨F, -, hFσ⟩ := exists_frame hσ
        have hz' : dirSim r θ b (F.toGlobal z) = z := by rw [← hFσ, Frame.toLocal_toGlobal]
        rw [← hz'] at hz
        exact hne ⟨_, (hD.mem_iff hσ).1 hz⟩
      rw [orStay_of_empty hne] at h
      rw [orStay_of_empty hne', Set.mem_singleton_iff.1 h]
      exact Set.mem_singleton _
  · by_cases hne : (D S C x).Nonempty
    · rwa [orStay_of_nonempty hne]
    · rw [orStay_of_empty hne]
      exact Set.singleton_nonempty x

variable {n : ℕ}

/-- **The abstract step**: every robot of the active set `A` moves to an allowed target for the
configuration at the beginning of the round, and every other robot stays. -/
def AbsStep (R : Multiset P → P → Set P) (A : Set (Fin n)) (c c' : Config n) : Prop :=
  ∀ i, (i ∈ A → c' i ∈ R (strongSnapshot c) (c i)) ∧ (i ∉ A → c' i = c i)

/-- An abstract run with the active sets `act`. -/
def AbsRun (R : Multiset P → P → Set P) (act : ℕ → Set (Fin n)) (c : ℕ → Config n) : Prop :=
  ∀ t, AbsStep R (act t) (c t) (c (t + 1))

/-- The fair SSYNC schedules: some robot is active in each round, and each robot is active
infinitely often. -/
def Fair (act : ℕ → Set (Fin n)) : Prop :=
  (∀ t, (act t).Nonempty) ∧ ∀ i T, ∃ t, T ≤ t ∧ i ∈ act t

/-- A step of a smaller relation is a step of a larger one. -/
theorem AbsStep.mono {R R' : Multiset P → P → Set P} (h : ∀ C x, R C x ⊆ R' C x)
    {A : Set (Fin n)} {c c' : Config n} (hs : AbsStep R A c c') : AbsStep R' A c c' :=
  fun i => ⟨fun hi => h _ _ ((hs i).1 hi), (hs i).2⟩

/-- **The rule solves the instance**: every fair abstract run from the start forms the series. -/
def SolvesAbs (R : Multiset P → P → Set P) (w : SeqWorld) : Prop :=
  ∀ (act : ℕ → Set (Fin w.1)) (c : ℕ → Config w.1), Fair act → c 0 = w.2.2.start →
    AbsRun R act c → GoalSetDirect w.2.2.length c w.2.2.seq

/-! ## From a program to its rule -/

/-- The view of a robot at `x` in the frame `F` when the robots stand at `C`. -/
def viewOf (F : Frame) (C : Multiset P) (x : P) : View .strong :=
  ⟨F.toLocal x, Multiset.toFinsupp (C.map F.toLocal)⟩

/-- The global point that the program sends a robot at `x` with the frame `F` to. -/
def dest {k : ℕ} (prog : SeqProgram axes k) (S : SeqData) (F : Frame) (C : Multiset P) (x : P) :
    P :=
  F.toGlobal (prog.compute S (viewOf F C x)).2.2

/-- **The rule of a program**: the targets it reaches over all frames of the common chirality. -/
def ruleOf {k : ℕ} (prog : SeqProgram axes k) : Rule :=
  fun S C x => {y | ∃ F : Frame, F.R.det = 1 ∧ y = dest prog S F C x}

/-- The rule of a team-free program does not depend on the team that runs it. -/
theorem ruleOf_run (u : SeqProgram axes 0) (k : ℕ) : ruleOf (run u k) = ruleOf u := rfl

/-- The rule of a program is equivariant and total. -/
theorem ruleOf_isRule {k : ℕ} (prog : SeqProgram axes k) : IsRule (ruleOf prog) := by
  refine ⟨?_, fun S C x => ⟨_, compassFrame, by simp [compassFrame], rfl⟩⟩
  rintro r hr θ b S C x y ⟨F, hF, rfl⟩
  have hG := simFrame_det r θ hr b
  rw [← simFrame_toLocal r θ hr b]
  generalize simFrame r θ hr b = G at hG
  obtain ⟨F', hF', he⟩ := exists_frame
    (isDirect_comp (toLocal_isDirect F hF) (toGlobal_isDirect G hG))
  have h1 : ∀ z, F'.toLocal (G.toLocal z) = F.toLocal z := fun z => by
    rw [he, Function.comp_apply, Frame.toGlobal_toLocal]
  have h2 : ∀ z, F'.toGlobal z = G.toLocal (F.toGlobal z) := fun z => by
    have := h1 (F.toGlobal z)
    rw [Frame.toLocal_toGlobal] at this
    rw [← Frame.toGlobal_toLocal F' (G.toLocal (F.toGlobal z)), this]
  have hv : viewOf F' (C.map G.toLocal) (G.toLocal x) = viewOf F C x := by
    simp only [viewOf, Multiset.map_map, Function.comp_def, h1]
  exact ⟨F', hF', by unfold dest; rw [hv, h2]⟩

/-- With unlimited visibility a robot sees the positions of all robots, in its frame. -/
theorem visiblePositions_all {k : ℕ} (F : Frame) (c : Config k) (i : Fin k) :
    visiblePositions .unlimited F c i = (strongSnapshot c).map F.toLocal := by
  have hf : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [visiblePositions, hf, strongSnapshot, Multiset.map_map, Finset.erase_val,
    ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons,
    Multiset.erase_cons_head]
  rfl

/-- An active robot reaches the point `dest` of its frame. -/
theorem engine_move {k : ℕ} (prog : SeqProgram axes k) (S : SeqData) (A : Set (Fin k))
    (a : PlaneAdv k)
    (c : Configuration (PlaneAlgo.system axes (prog.at S)) (planeState axes.memory)) (i : Fin k)
    (hi : i ∈ A) :
    (step (PlaneAlgo.system axes (prog.at S)) (PlaneAlgo.algorithm axes (prog.at S)) A a c i).1.1 =
      dest prog S (a.frames i) (strongSnapshot fun j => (c j).1.1) (c i).1.1 := by
  refine (step_active_position (PlaneAlgo.system axes (prog.at S))
    (PlaneAlgo.algorithm axes (prog.at S)) A a c hi).trans ?_
  have hs := visiblePositions_all (a.frames i) (fun j => (c j).1.1) i
  exact congrArg (fun M => (a.frames i).toGlobal
    (prog.compute S (⟨(a.frames i).toLocal (c i).1.1, Multiset.toFinsupp M⟩ : View .strong)).2.2) hs

/-- The positions of a run. -/
def pos {k : ℕ} {prog : SeqProgram axes k} {S : SeqData} (e : PlaneRun axes (prog.at S)) :
    ℕ → Config k := fun t i => (e.conf t i).1.1

/-- **One engine round is an abstract step** of the rule of the program: the active robots move to
allowed targets and the others stay. -/
theorem engine_round {k : ℕ} (prog : SeqProgram axes k) (S : SeqData)
    (e : PlaneRun axes (prog.at S)) (h : NoFaults e) (t : ℕ)
    (hf : ∀ i, ((show PlaneAdv k from e.adv t).frames i).R.det = 1) :
    AbsStep (ruleOf prog S) (e.sched t) (pos e t) (pos e (t + 1)) := by
  refine fun i => ⟨fun hi => ⟨_, hf i, ?_⟩, fun hi => ?_⟩
  · show (e.conf (t + 1) i).1.1 = _
    rw [h t i]
    exact engine_move prog S _ _ _ i hi
  · show (e.conf (t + 1) i).1.1 = _
    rw [e.inactive_unchanged (h t i) hi]
    rfl

/-- The frames of an admitted run have determinant one. -/
theorem frames_det {k : ℕ} {prog : SeqProgram axes k} {S : SeqData}
    {e : PlaneRun axes (prog.at S)} (h : (parts.readings axes goalRecord).frames k _ e) (t : ℕ)
    (i : Fin k) : ((show PlaneAdv k from e.adv t).frames i).R.det = 1 :=
  mem_chiralityFrames_similarity.1 (parts.frames_allowed h t i)

/-- **Every abstract run of the rule of a program is a run of the engine**, with frames of
determinant one, from any initial configuration at the same positions. -/
theorem exists_engine_run {k : ℕ} (prog : SeqProgram axes k) (S : SeqData)
    (c₀ : Configuration (PlaneAlgo.system axes (prog.at S)) (planeState axes.memory))
    (act : ℕ → Set (Fin k)) (c : ℕ → Config k) (h0 : c 0 = fun i => (c₀ i).1.1)
    (h : AbsRun (ruleOf prog S) act c) :
    ∃ e : PlaneRun axes (prog.at S), e.conf 0 = c₀ ∧ e.sched = act ∧ NoFaults e ∧
      (∀ t i, ((show PlaneAdv k from e.adv t).frames i).R.det = 1) ∧ pos e = c := by
  classical
  have hF : ∀ t i, ∃ F : Frame, F.R.det = 1 ∧
      (i ∈ act t → c (t + 1) i = dest prog S F (strongSnapshot (c t)) (c t i)) := by
    intro t i
    by_cases hi : i ∈ act t
    · obtain ⟨F, hF, hy⟩ := (h t i).1 hi
      exact ⟨F, hF, fun _ => hy⟩
    · exact ⟨compassFrame, by simp [compassFrame], fun h' => absurd h' hi⟩
  choose fr hdet hfr using hF
  let adv : ℕ → PlaneAdv k := fun t => ⟨fr t, fun _ => 1⟩
  let e : PlaneRun axes (prog.at S) :=
    { conf := fun t => Nat.rec c₀ (fun t c => step (PlaneAlgo.system axes (prog.at S))
        (PlaneAlgo.algorithm axes (prog.at S)) (act t) (adv t) c) t
      sched := act
      adv := adv }
  have hn : NoFaults e := fun _ _ => rfl
  refine ⟨e, rfl, rfl, hn, hdet, funext fun t => ?_⟩
  induction t with
  | zero => exact h0.symm
  | succ t ih =>
    funext i
    by_cases hi : i ∈ act t
    · rw [hfr t i hi, ← ih]
      exact engine_move prog S (act t) (adv t) (e.conf t) i hi
    · rw [(h t i).2 hi, ← ih]
      exact congrArg (fun z => z.1.1) (e.inactive_unchanged (hn t i) hi)

/-- **`SeqSolves` in abstract terms**: a program solves an instance exactly when its rule does. -/
theorem solves_iff_abs (w : SeqWorld) (prog : SeqProgram axes w.1) :
    SeqSolves axes goalRecord parts .direct prog w ↔
      SolvesAbs (ruleOf prog w.2.2.data) w := by
  constructor
  · intro h act c hact h0 hc
    have h' := h rfl
    rw [ite_eq_right no_events] at h'
    obtain ⟨e, he0, hs, hn, hd, hp⟩ := exists_engine_run prog w.2.2.data
      (PlaneInstance.initialConf axes (prog.at w.2.2.data) rfl w.2.2.planeInstance) act c h0 hc
    have := h' e he0 (by subst hs; exact hact)
      (fun t i => mem_chiralityFrames_similarity.2 (hd t i)) hn
    rw [← hp]
    exact this
  · intro h hk
    rw [ite_eq_right no_events]
    intro e h0 hs hf hn
    exact h e.sched (pos e) hs (by funext i; show (e.conf 0 i).1.1 = _; rw [h0]; rfl)
      fun t => engine_round prog _ e hn t (frames_det hf t)

/-! ## From a rule to a program -/

/-- A target of the rule, chosen in the coordinates in which the arguments are given. -/
def pick (D : Rule) (hD : IsRule D) (S : SeqData) (C : Multiset P) (x : P) : P :=
  (hD.total S C x).some

/-- **The program of a rule**, for every team: the robot reads its view as `C` and `x`, in its own
coordinates, and goes to an allowed target. -/
def progOf (D : Rule) (hD : IsRule D) : SeqProgram axes 0 where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun S v => (idleState axes.memory, idleLight axes.memory,
    pick D hD S (Finsupp.toMultiset (show View .strong from v).seen) (show View .strong from v).own)

/-- **The program of a rule reaches only targets that the rule allows**, in every frame. -/
theorem ruleOf_progOf (D : Rule) (hD : IsRule D) (S : SeqData) (C : Multiset P) (x : P) :
    ruleOf (progOf D hD) S C x ⊆ D S C x := by
  rintro y ⟨F, hF, rfl⟩
  have hd : dest (progOf D hD) S F C x =
      F.toGlobal (pick D hD S (C.map F.toLocal) (F.toLocal x)) := by
    show F.toGlobal (pick D hD S (Finsupp.toMultiset (Multiset.toFinsupp (C.map F.toLocal)))
      (F.toLocal x)) = _
    rw [Multiset.toFinsupp_toMultiset]
  rw [hd, ← hD.equivariant.mem_iff (toLocal_isDirect F hF), Frame.toLocal_toGlobal]
  exact (hD.total S _ _).some_mem

/-- The program of a rule is admitted for every team. -/
theorem progOf_admissible (D : Rule) (hD : IsRule D) (k : ℕ) :
    SeqAdmissible axes parts k (run (progOf D hD) k) :=
  ⟨idlePlaneAlgo_lightConstraint axes k,
    fun _ => parts.algorithm.holds_of_stateBlind _ (by intro s s' v; rfl)⟩

/-- The program of a rule as an algorithm of `model_ssync_chirality`. -/
def progU (D : Rule) (hD : IsRule D) : Uniform := ⟨progOf D hD, progOf_admissible D hD⟩

/-- **A rule that solves an instance gives a program that solves it.** -/
theorem solves_of_rule (D : Rule) (hD : IsRule D) (w : SeqWorld)
    (h : SolvesAbs (D w.2.2.data) w) :
    SeqSolves axes goalRecord parts .direct (run (progU D hD).1 w.1) w :=
  (solves_iff_abs w _).2 fun act c hact h0 hc =>
    h act c hact h0 fun t => (hc t).mono (ruleOf_progOf D hD w.2.2.data)

/-- The "if" half of Theorem 1 follows from one rule that solves the class. -/
theorem theorem1If_of_rule (D : Rule) (hD : IsRule D)
    (h : ∀ w, Class1 w → SolvesAbs (D w.2.2.data) w) : Theorem1If :=
  ⟨progU D hD, fun w hw => solves_of_rule D hD w (h w hw)⟩

/-- **The "if" half of Theorem 1 is a statement about rules**: nothing is lost by working with
abstract steps. -/
theorem theorem1If_iff_rule :
    Theorem1If ↔ ∃ D : Rule, IsRule D ∧ ∀ w, Class1 w → SolvesAbs (D w.2.2.data) w := by
  constructor
  · rintro ⟨u, h⟩
    exact ⟨ruleOf u.1, ruleOf_isRule u.1, fun w hw => (solves_iff_abs w (run u.1 w.1)).1 (h w hw)⟩
  · rintro ⟨D, hD, h⟩
    exact theorem1If_of_rule D hD h

end

end MobilityMatters.Survey.PatternSequences.Das2015.EngineStep
