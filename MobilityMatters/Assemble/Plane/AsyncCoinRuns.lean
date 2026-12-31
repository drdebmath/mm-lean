module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoal
public import MobilityMatters.Assemble.PlaneEventModel
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

/-!
# Adaptive ASYNC coin runs in the plane (hub task #1415, Step 2)

ADDITIVE MODULE: no existing declaration is changed.  `PlaneEventModel`, `EventCore`, `Compose`,
`RandomizedRuns` (#66) and `ProbabilisticGoal` (#392) are untouched and the deterministic event
readings stay as they are.  This file gives the **fault-free ASYNC event runs of oblivious robots
that draw fresh private coins at every *Compute***, against a **nonanticipating adversary that
adapts after the draws**, following the Step-1 contract posted on #1415 and approved by the
coordinator on 8 Dec 2026 (decisions D1–D5 as recommended).

Why a new run type: the engine's `PlaneEvents.ERun` fixes its event sequence and adversary
choices up front, its *Compute* is deterministic and its paths are segments; #392's `AdaptAdv` is
round-based.  Neither expresses a scheduler reacting to a coin after it is drawn, nor
[Yamauchi2014Randomized]'s moves along arcs (p.144: "moves v(1/4)(2πγ_i/n_i) along C_i").

* **A1 coins.**  The outcome space and law are #66's `CoinOutcome k = ℕ × Fin k × ℕ → Bool` and
  `coinLaw k` (independent fair bits).  The draw at the `c`-th *Compute* of robot `i` is the tape
  `fun b => ω (c, i, b)`: it is indexed by the robot's own *Compute* count, so different draws are
  independent and private.  [Bramas2016Probabilistic] (one bit per cycle, §1 p.2, §3 p.4) is
  realised by `OneBit` programs that read bit `0`; [Yamauchi2014Randomized]'s "random rational
  number" (§2 p.140, distribution unspecified) by programs that may read the whole tape.
* **A2 programs and curves (D1).**  `Curve`: a path `γ : ℝ → P` continuous on `[0,1]`, with
  `γ 0 = 0` (the robot's own position in its local frame, which is centred at it) and finite
  length `eVariationOn γ (Icc 0 1) ≠ ⊤`.  `CurveProgram d := Plane.View d → Coin → Curve`
  (oblivious, no light: zero colours).  A segment program (#66's `CoinProgram`) embeds as
  `ofCoinProgram` (`γ s = s • target`).
* **A3 states and events.**  `CState k` (positions, phases, *Compute* counts), `CPhase`
  (`idle`, `looked fr seen`, `moving start fr γ s tape`: the parameter `s` reached and the drawn
  tape, visible to the adversary), events `CEv k` (`look i fr`, `compute i`, `progress i s`,
  `arrive i`); `cstep`.  A `look` centres the adversary's frame at the robot (Yamauchi fn.3
  p.140; #66 `CoinAdv.frameAt`).  A `progress` is accepted iff the parameter does not decrease
  and is at most `1`; an `arrive` stops the robot where it is.
* **A4 adversary.**  `CAdv k := ℕ → List (CState k) → CEv k`: the event at time `t` is a function
  of the history of the states `0, …, t` (newest first, `chist`), which contains every tape drawn
  so far but no undrawn coin (`crun_past`).  `CAdv.Oblivious`: the history is ignored (D2: the
  documented weaker variant).
* **A5 admissibility** (for every coin outcome, surely): `Fair`, `NonRigid δ`, `RightHanded`
  (common chirality: `0 < det` at every effective *Look*), `StrictProgress` (Yamauchi p.140: at
  any two *Look* instants during one move the parameter strictly increased), `Rigid`.
  Frames are chosen **per cycle** (D5), not fixed per robot.
* **A6 probability one.**  `AsyncSolvesAS Adm A Start G`: for every admitted instance and
  every admitted adversary, #392's `ProbOne (coinLaw k)` of the goal on the positions
  `posRun` (event time).  `ProbAtLeast` is the quantitative form (generic, D4).

## Table (contract item → Lean name → status)

| item | Lean | status |
|---|---|---|
| A2 curves have finite length | `segFun_isCurve`, `segCurve` | PROVED |
| A4 run equations | `crun_zero`, `crun_succ` | PROVED |
| A7(a) inhabitation: serial adversary admitted in both classes | `serialAdv_fair`, `serialAdv_nonRigid`, `serialAdv_rigid`, `serialAdv_rightHanded`, `serialAdv_strictProgress`, `serialAdv_oblivious` | PROVED |
| A7(b) bridge to `PlaneEvents.ERun` of `planeSystem` (rigid, segment paths) | `bridge_pos` | PROVED |
| A7(c)/(d) idle program never moves (rows file reads the goals) | `posRun_idle` | PROVED |
| A7(e) undrawn coins are invisible | `chist_past`, `crun_past` | PROVED |
| A7(f) strict progress is not implied (separation) | `strictProgress_independent` | PROVED |
| ProbOne ⇒ ProbAtLeast 1 | `ProbOne.probAtLeast_one` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.AsyncCoinRuns

open MeasureTheory
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome CoinProgram coinLaw ProbOne)

open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## A2: curves and curve programs -/

/-- A **curve** in local coordinates: continuous on `[0,1]`, starting at the robot (`γ 0 = 0`, the
local frame is centred at the robot) and of finite length on `[0,1]`. -/
def IsCurve (γ : ℝ → P) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧ eVariationOn γ (Set.Icc 0 1) ≠ ⊤

/-- The curves. -/
abbrev Curve := {γ : ℝ → P // IsCurve γ}

/-- The segment from the robot (local `0`) to `b`. -/
def segFun (b : P) : ℝ → P := fun s => s • b

theorem segFun_isCurve (b : P) : IsCurve (segFun b) := by
  refine ⟨(continuous_id.smul continuous_const).continuousOn, by simp [segFun], ?_⟩
  have hL : LipschitzWith ‖b‖₊ (segFun b) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [segFun, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnnorm]
    rw [mul_comm]
  have h := (hL.lipschitzOnWith (s := Set.Icc (0 : ℝ) 1)).locallyBoundedVariationOn 0 1
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  rw [Set.inter_self] at h
  exact h

/-- The segment curve towards `b`. -/
def segCurve (b : P) : Curve := ⟨segFun b, segFun_isCurve b⟩

/-- A **randomized oblivious curve program**: from the view and a fresh coin tape, a curve in
local coordinates.  One program for every team size; no light (zero colours). -/
abbrev CurveProgram (d : Multiplicity) := Plane.View d → Coin → Curve

/-- The idle program: the constant curve. -/
def idleCurve (d : Multiplicity) : CurveProgram d := fun _ _ => segCurve 0

/-- #66's segment programs embed: the straight move towards the destination. -/
def ofCoinProgram {d : Multiplicity} (A : CoinProgram d) : CurveProgram d :=
  fun v τ => segCurve (A v τ)

/-- A coin-free segment program. -/
def segProgram {d : Multiplicity} (B : Plane.View d → P) : CurveProgram d :=
  fun v _ => segCurve (B v)

/-- [Bramas2016Probabilistic] §1 p.2: "a single random bit per robot is used per use of the
random source": the curve depends on bit `0` of the tape only. -/
def OneBit {d : Multiplicity} (A : CurveProgram d) : Prop :=
  ∀ v (τ τ' : Coin), τ 0 = τ' 0 → A v τ = A v τ'

theorem idleCurve_oneBit (d : Multiplicity) : OneBit (idleCurve d) := fun _ _ _ _ => rfl

/-! ## A3: states, events, one step -/

/-- The phase of a robot. -/
inductive CPhase (k : ℕ) where
  /-- waiting -/
  | idle : CPhase k
  /-- looked: the frame of this cycle (centred at the robot) and the positions seen -/
  | looked (fr : Frame) (seen : Config k) : CPhase k
  /-- moving along `γ` (local), parameter `s` reached, with the drawn tape -/
  | moving (start : P) (fr : Frame) (γ : Curve) (s : ℝ) (tape : Coin) : CPhase k

/-- The robot is moving. -/
def CPhase.IsMoving {k : ℕ} : CPhase k → Prop
  | .moving .. => True
  | _ => False

/-- The state of a run. -/
structure CState (k : ℕ) where
  /-- the positions -/
  pos : Config k
  /-- the phases -/
  phase : Fin k → CPhase k
  /-- the number of *Computes* each robot has done -/
  cnt : Fin k → ℕ

/-- The events. -/
inductive CEv (k : ℕ) where
  | idle : CEv k
  | look (i : Fin k) (fr : Frame) : CEv k
  | compute (i : Fin k) : CEv k
  | progress (i : Fin k) (s : ℝ) : CEv k
  | arrive (i : Fin k) : CEv k

/-- The view of robot `i` in the frame `fr` of the positions `seen` (unlimited visibility, both
sources), as the *Look* of `planeSystem` computes it. -/
def cview (d : Multiplicity) {k : ℕ} (fr : Frame) (seen : Config k) (i : Fin k) : Plane.View d :=
  ⟨fr.toLocal (seen i), Multiplicity.observe d (visiblePositions .unlimited fr seen i)⟩

/-- **One event.** -/
def cstep {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (ω : CoinOutcome k) (S : CState k) :
    CEv k → CState k
  | .idle => S
  | .look i fr =>
    match S.phase i with
    | .idle => { S with phase := Function.update S.phase i (.looked { fr with origin := S.pos i } S.pos) }
    | _ => S
  | .compute i =>
    match S.phase i with
    | .looked fr seen =>
      { pos := S.pos
        phase := Function.update S.phase i
          (.moving (S.pos i) fr (A (cview d fr seen i) (fun b => ω (S.cnt i, i, b))) 0
            (fun b => ω (S.cnt i, i, b)))
        cnt := Function.update S.cnt i (S.cnt i + 1) }
    | _ => S
  | .progress i s' =>
    match S.phase i with
    | .moving st fr γ s₀ τ =>
      if s₀ ≤ s' ∧ s' ≤ 1 then
        { S with pos := Function.update S.pos i (fr.toGlobal (γ.1 s'))
                 phase := Function.update S.phase i (.moving st fr γ s' τ) }
      else S
    | _ => S
  | .arrive i =>
    match S.phase i with
    | .moving .. => { S with phase := Function.update S.phase i .idle }
    | _ => S

section steps

variable {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (ω : CoinOutcome k) (S : CState k)

theorem cstep_look_idle {i : Fin k} (fr : Frame) (h : S.phase i = .idle) :
    cstep A ω S (.look i fr) =
      { S with phase := Function.update S.phase i (.looked { fr with origin := S.pos i } S.pos) } := by
  simp only [cstep, h]

theorem cstep_compute_looked {i : Fin k} {fr : Frame} {seen : Config k}
    (h : S.phase i = .looked fr seen) :
    cstep A ω S (.compute i) =
      { pos := S.pos
        phase := Function.update S.phase i
          (.moving (S.pos i) fr (A (cview d fr seen i) (fun b => ω (S.cnt i, i, b))) 0
            (fun b => ω (S.cnt i, i, b)))
        cnt := Function.update S.cnt i (S.cnt i + 1) } := by
  simp only [cstep, h]

theorem cstep_progress_moving {i : Fin k} {st : P} {fr : Frame} {γ : Curve} {s₀ : ℝ} {τ : Coin}
    (s' : ℝ) (h : S.phase i = .moving st fr γ s₀ τ) (h₀ : s₀ ≤ s') (h₁ : s' ≤ 1) :
    cstep A ω S (.progress i s') =
      { S with pos := Function.update S.pos i (fr.toGlobal (γ.1 s'))
               phase := Function.update S.phase i (.moving st fr γ s' τ) } := by
  simp only [cstep, h, h₀, h₁, and_self, ite_true]

theorem cstep_arrive_moving {i : Fin k} {st : P} {fr : Frame} {γ : Curve} {s₀ : ℝ} {τ : Coin}
    (h : S.phase i = .moving st fr γ s₀ τ) :
    cstep A ω S (.arrive i) = { S with phase := Function.update S.phase i .idle } := by
  simp only [cstep, h]

/-- The *Compute* counts never decrease. -/
theorem cnt_le_cstep (e : CEv k) (i : Fin k) : S.cnt i ≤ (cstep A ω S e).cnt i := by
  cases e with
  | idle => exact le_rfl
  | look j fr =>
    simp only [cstep]
    split <;> exact le_rfl
  | compute j =>
    simp only [cstep]
    split
    · simp only [Function.update_apply]
      split_ifs with h
      · subst h; omega
      · exact le_rfl
    · exact le_rfl
  | progress j s' =>
    simp only [cstep]
    split
    · split <;> exact le_rfl
    · exact le_rfl
  | arrive j =>
    simp only [cstep]
    split <;> exact le_rfl

/-- The step reads only the coins of the draw it makes. -/
theorem cstep_coins (ω' : CoinOutcome k) (e : CEv k)
    (h : ∀ c i b, c < (cstep A ω S e).cnt i → ω (c, i, b) = ω' (c, i, b)) :
    cstep A ω S e = cstep A ω' S e := by
  cases e with
  | compute i =>
    cases hph : S.phase i with
    | looked fr seen =>
      have ht : (fun b => ω (S.cnt i, i, b)) = (fun b => ω' (S.cnt i, i, b)) := by
        funext b
        apply h
        rw [cstep_compute_looked A ω S hph]
        simp
      rw [cstep_compute_looked A ω S hph, cstep_compute_looked A ω' S hph, ht]
    | idle => simp only [cstep, hph]
    | moving st fr γ s τ => simp only [cstep, hph]
  | idle => rfl
  | look i fr => rfl
  | progress i s' => rfl
  | arrive i => rfl

end steps

/-! ## A4: nonanticipating adaptive adversary and runs -/

/-- The initial state: every robot waiting, no *Compute* done. -/
def cstart {k : ℕ} (s : Config k) : CState k := ⟨s, fun _ => .idle, fun _ => 0⟩

/-- An **adaptive nonanticipating adversary**: the event at time `t` from the history of the
states `0, …, t` (newest first).  The history holds every drawn tape, no undrawn coin. -/
abbrev CAdv (k : ℕ) := ℕ → List (CState k) → CEv k

/-- The adversary ignores the history (D2: the weaker, oblivious variant). -/
def CAdv.Oblivious {k : ℕ} (adv : CAdv k) : Prop := ∀ t h h', adv t h = adv t h'

section runs

variable {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (adv : CAdv k) (s : Config k)
  (ω : CoinOutcome k)

/-- The **history** of the run after `t` events: the states `t, t-1, …, 0`. -/
def chist : ℕ → List (CState k)
  | 0 => [cstart s]
  | t + 1 => cstep A ω ((chist t).headD (cstart s)) (adv t (chist t)) :: chist t

/-- The state at time `t`. -/
def crun (t : ℕ) : CState k := (chist A adv s ω t).headD (cstart s)

/-- The event at time `t`. -/
def evAt (t : ℕ) : CEv k := adv t (chist A adv s ω t)

/-- The positions at every event time. -/
def posRun : ℕ → Config k := fun t => (crun A adv s ω t).pos

@[simp] theorem crun_zero : crun A adv s ω 0 = cstart s := rfl

theorem crun_succ (t : ℕ) :
    crun A adv s ω (t + 1) = cstep A ω (crun A adv s ω t) (evAt A adv s ω t) := rfl

theorem evAt_oblivious (h : adv.Oblivious) (t : ℕ) : evAt A adv s ω t = adv t [] := h _ _ _

theorem crun_cnt_mono {t t' : ℕ} (htt : t ≤ t') (i : Fin k) :
    (crun A adv s ω t).cnt i ≤ (crun A adv s ω t').cnt i := by
  induction htt with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [crun_succ]; exact cnt_le_cstep _ _ _ _ _)

/-- **A7(e): undrawn coins are invisible.**  If two coin outcomes agree on every draw made up to
time `t`, the histories (hence the runs and the adversary's decisions) agree up to `t`
([Yamauchi2014Randomized] p.141: the adversary "does not know any random number … before it is
generated"). -/
theorem chist_past (ω' : CoinOutcome k) (t : ℕ)
    (h : ∀ c i b, c < (crun A adv s ω t).cnt i → ω (c, i, b) = ω' (c, i, b)) :
    chist A adv s ω t = chist A adv s ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun c i b hc =>
      h c i b (lt_of_lt_of_le hc (crun_cnt_mono A adv s ω (Nat.le_succ t) i))
    have hs := cstep_coins A ω (crun A adv s ω t) ω' (evAt A adv s ω t) (by
      intro c i b hc; exact h c i b hc)
    show cstep A ω ((chist A adv s ω t).headD (cstart s)) (adv t (chist A adv s ω t)) ::
        chist A adv s ω t =
      cstep A ω' ((chist A adv s ω' t).headD (cstart s)) (adv t (chist A adv s ω' t)) ::
        chist A adv s ω' t
    rw [← ih']
    exact congrArg (· :: chist A adv s ω t) hs

theorem crun_past (ω' : CoinOutcome k) (t : ℕ)
    (h : ∀ c i b, c < (crun A adv s ω t).cnt i → ω (c, i, b) = ω' (c, i, b)) {t' : ℕ}
    (ht : t' ≤ t) : crun A adv s ω t' = crun A adv s ω' t' ∧ evAt A adv s ω t' = evAt A adv s ω' t' := by
  have hc := chist_past A adv s ω ω' t' fun c i b hc =>
    h c i b (lt_of_lt_of_le hc (crun_cnt_mono A adv s ω ht i))
  exact ⟨by simp only [crun, hc], by simp only [evAt, hc]⟩

end runs

/-! ## A5: admissibility (surely, for every coin outcome) -/

section adm

variable {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (s : Config k)

/-- **Fair**: every robot completes infinitely many cycles ([Bramas2016Probabilistic] p.3). -/
def Fair (adv : CAdv k) : Prop :=
  ∀ ω i T, ∃ t ≥ T, evAt A adv s ω t = .arrive i ∧ ((crun A adv s ω t).phase i).IsMoving

/-- **δ-non-rigid**: a move ends at the end of the curve or after a global length `≥ δ`
([Bramas2016Probabilistic] p.3; [Yamauchi2014Randomized] p.140). -/
def NonRigid (δ : ℝ) (adv : CAdv k) : Prop :=
  ∀ ω t i, evAt A adv s ω t = .arrive i → ∀ st fr γ s₀ τ,
    (crun A adv s ω t).phase i = .moving st fr γ s₀ τ →
      s₀ = 1 ∨ ENNReal.ofReal δ ≤ eVariationOn (fun x => fr.toGlobal (γ.1 x)) (Set.Icc 0 s₀)

/-- **Rigid**: every move ends at the end of the curve. -/
def Rigid (adv : CAdv k) : Prop :=
  ∀ ω t i, evAt A adv s ω t = .arrive i → ∀ st fr γ s₀ τ,
    (crun A adv s ω t).phase i = .moving st fr γ s₀ τ → s₀ = 1

/-- **Common chirality**: every effective *Look* uses a right-handed frame
([Yamauchi2014Randomized] p.140). -/
def RightHanded (adv : CAdv k) : Prop :=
  ∀ ω t i fr, evAt A adv s ω t = .look i fr → (crun A adv s ω t).phase i = .idle → 0 < fr.R.det

/-- Some robot executes a *Look* at time `t`. -/
def Looks (adv : CAdv k) (ω : CoinOutcome k) (t : ℕ) : Prop :=
  ∃ j fr, evAt A adv s ω t = .look j fr ∧ (crun A adv s ω t).phase j = .idle

/-- **Strict progress** ([Yamauchi2014Randomized] p.140: "a robot always proceeds along the
computed curve without stopping temporarily"): at two *Look* instants `t₁ < t₂` of one move
of robot `i` (same *Compute* count, moving at both) its parameter strictly increased. -/
def StrictProgress (adv : CAdv k) : Prop :=
  ∀ ω i t₁ t₂, t₁ < t₂ → Looks A s adv ω t₁ → Looks A s adv ω t₂ →
    (crun A adv s ω t₁).cnt i = (crun A adv s ω t₂).cnt i →
    ∀ st fr γ s₁ τ st' fr' γ' s₂ τ',
      (crun A adv s ω t₁).phase i = .moving st fr γ s₁ τ →
      (crun A adv s ω t₂).phase i = .moving st' fr' γ' s₂ τ' → s₁ < s₂

end adm

/-! ## A6: probability one -/

/-- With probability at least `p`: `G` holds on a measurable set of measure `≥ p`. -/
def ProbAtLeast {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Ω → Prop)
    (p : ENNReal) : Prop :=
  ∃ S, MeasurableSet S ∧ p ≤ μ S ∧ ∀ ω ∈ S, G ω

theorem _root_.MobilityMatters.Assemble.Plane.CoinRuns.ProbOne.probAtLeast_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → Prop} (h : ProbOne μ G) :
    ProbAtLeast μ G 1 := by
  obtain ⟨S, hS, h1, hG⟩ := h
  exact ⟨S, hS, h1.ge, hG⟩

/-- **Probability one against every admitted adversary**: for every admitted instance and
every adversary admitted for some `δ`, the goal holds on the positions with probability one. -/
def AsyncSolvesAS {d : Multiplicity}
    (Adm : (k : ℕ) → CurveProgram d → Config k → ℝ → CAdv k → Prop) (A : CurveProgram d)
    (Start : (k : ℕ) → Config k → Multiset P → Prop)
    (G : (k : ℕ) → (ℕ → Config k) → Multiset P → Prop) : Prop :=
  ∀ (k : ℕ) (s : Config k) (F : Multiset P) (δ : ℝ), Start k s F →
    ∀ adv : CAdv k, Adm k A s δ adv → ProbOne (coinLaw k) (fun ω => G k (posRun A adv s ω) F)

/-! ## A7(a): the serial adversary -/

/-- The robot served in block `q`. -/
def serialJ (k q : ℕ) : Fin (k + 1) := ⟨q % (k + 1), Nat.mod_lt _ k.succ_pos⟩

/-- The `m`-th event of a block of robot `j`. -/
def serialEvAt {k : ℕ} (j : Fin k) : ℕ → CEv k
  | 0 => .look j compassFrame
  | 1 => .compute j
  | 2 => .progress j 1
  | _ => .arrive j

/-- The serial schedule: robots in turn, each a full rigid cycle. -/
def serialEv (k u : ℕ) : CEv (k + 1) := serialEvAt (serialJ k (u / 4)) (u % 4)

/-- **The serial adversary** (it ignores the history). -/
def serialAdv (k : ℕ) : CAdv (k + 1) := fun t _ => serialEv k t

theorem serialAdv_oblivious (k : ℕ) : (serialAdv k).Oblivious := fun _ _ _ => rfl

theorem serialEv_block (k q : ℕ) :
    serialEv k (4 * q) = .look (serialJ k q) compassFrame ∧
    serialEv k (4 * q + 1) = .compute (serialJ k q) ∧
    serialEv k (4 * q + 2) = .progress (serialJ k q) 1 ∧
    serialEv k (4 * q + 3) = .arrive (serialJ k q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [serialEv]
  · rw [show 4 * q / 4 = q by omega, show 4 * q % 4 = 0 by omega]; rfl
  · rw [show (4 * q + 1) / 4 = q by omega, show (4 * q + 1) % 4 = 1 by omega]; rfl
  · rw [show (4 * q + 2) / 4 = q by omega, show (4 * q + 2) % 4 = 2 by omega]; rfl
  · rw [show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega]; rfl

/-- Which event a time carries. -/
theorem serialEv_cases (k u : ℕ) :
    (∃ q, u = 4 * q ∧ serialEv k u = .look (serialJ k q) compassFrame) ∨
    (∃ j, serialEv k u = .compute j) ∨ (∃ j, serialEv k u = .progress j 1) ∨
    (∃ q, u = 4 * q + 3 ∧ serialEv k u = .arrive (serialJ k q)) := by
  obtain ⟨q, m, hm, rfl⟩ : ∃ q m, m < 4 ∧ u = 4 * q + m :=
    ⟨u / 4, u % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod u 4).symm⟩
  have hb := serialEv_block k q
  interval_cases m
  · exact Or.inl ⟨q, rfl, hb.1⟩
  · exact Or.inr (Or.inl ⟨_, hb.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, hb.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨q, rfl, hb.2.2.2⟩))

section block

variable {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (ω : CoinOutcome k)

/-- **One full cycle of robot `j`** from a state where `j` waits: after the *Look*, *Compute*
and `progress j 1` the robot moves with parameter `1`; after `arrive j` it waits again; the
other robots' phases and counts are untouched throughout. -/
theorem cycle_block (S : CState k) (j : Fin k) (fr : Frame) (hS : S.phase j = .idle) :
    let S1 := cstep A ω S (.look j fr)
    let S2 := cstep A ω S1 (.compute j)
    let S3 := cstep A ω S2 (.progress j 1)
    let S4 := cstep A ω S3 (.arrive j)
    (∃ st fr' γ τ, S3.phase j = .moving st fr' γ 1 τ) ∧ S4.phase j = .idle ∧
    (∀ i, i ≠ j → S1.phase i = S.phase i ∧ S2.phase i = S.phase i ∧ S3.phase i = S.phase i ∧
      S4.phase i = S.phase i) ∧
    (∀ i, i ≠ j → S1.cnt i = S.cnt i ∧ S2.cnt i = S.cnt i ∧ S3.cnt i = S.cnt i ∧
      S4.cnt i = S.cnt i) := by
  intro S1 S2 S3 S4
  have e1 : S1 = { S with
      phase := Function.update S.phase j (.looked { fr with origin := S.pos j } S.pos) } :=
    cstep_look_idle A ω S fr hS
  have h1 : S1.phase j = .looked { fr with origin := S.pos j } S.pos := by rw [e1]; simp
  have e2 := cstep_compute_looked A ω S1 h1
  set τ : Coin := fun b => ω (S1.cnt j, j, b) with hτ
  set γ := A (cview d { fr with origin := S.pos j } S.pos j) τ with hγ
  have h2 : S2.phase j = .moving (S1.pos j) { fr with origin := S.pos j } γ 0 τ := by
    show (cstep A ω S1 (.compute j)).phase j = _
    rw [e2]; simp [hγ, hτ, e1]
  have e3 := cstep_progress_moving A ω S2 1 h2 zero_le_one le_rfl
  have h3 : S3.phase j = .moving (S1.pos j) { fr with origin := S.pos j } γ 1 τ := by
    show (cstep A ω S2 (.progress j 1)).phase j = _
    rw [e3]; simp
  have e4 := cstep_arrive_moving A ω S3 h3
  refine ⟨⟨_, _, _, _, h3⟩, ?_, ?_, ?_⟩
  · show (cstep A ω S3 (.arrive j)).phase j = _
    rw [e4]; simp
  · intro i hij
    have p1 : S1.phase i = S.phase i := by rw [e1]; simp [Function.update_of_ne hij]
    have p2 : S2.phase i = S.phase i := by
      show (cstep A ω S1 (.compute j)).phase i = _
      rw [e2]; simp [Function.update_of_ne hij, p1]
    have p3 : S3.phase i = S.phase i := by
      show (cstep A ω S2 (.progress j 1)).phase i = _
      rw [e3]; simp [Function.update_of_ne hij, p2]
    have p4 : S4.phase i = S.phase i := by
      show (cstep A ω S3 (.arrive j)).phase i = _
      rw [e4]; simp [Function.update_of_ne hij, p3]
    exact ⟨p1, p2, p3, p4⟩
  · intro i hij
    have c1 : S1.cnt i = S.cnt i := by rw [e1]
    have c2 : S2.cnt i = S.cnt i := by
      show (cstep A ω S1 (.compute j)).cnt i = _
      rw [e2]; simp [Function.update_of_ne hij, c1]
    have c3 : S3.cnt i = S.cnt i := by
      show (cstep A ω S2 (.progress j 1)).cnt i = _
      rw [e3]; exact c2
    have c4 : S4.cnt i = S.cnt i := by
      show (cstep A ω S3 (.arrive j)).cnt i = _
      rw [e4]; exact c3
    exact ⟨c1, c2, c3, c4⟩

/-- A run that follows the serial schedule from time `t₀`, where every robot waits. -/
theorem serial_tail {k : ℕ} (ω : CoinOutcome (k + 1)) (r : ℕ → CState (k + 1))
    (e : ℕ → CEv (k + 1)) (t₀ : ℕ) (hstep : ∀ t, r (t + 1) = cstep A ω (r t) (e t))
    (he : ∀ u, e (t₀ + u) = serialEv k u) (h0 : ∀ i, (r t₀).phase i = .idle) (q : ℕ) :
    (∀ i, (r (t₀ + 4 * q)).phase i = .idle) ∧
      ∃ st fr γ τ, (r (t₀ + 4 * q + 3)).phase (serialJ k q) = .moving st fr γ 1 τ := by
  have hblock : ∀ q, (∀ i, (r (t₀ + 4 * q)).phase i = .idle) →
      (∃ st fr γ τ, (r (t₀ + 4 * q + 3)).phase (serialJ k q) = .moving st fr γ 1 τ) ∧
      ∀ i, (r (t₀ + 4 * (q + 1))).phase i = .idle := by
    intro q hq
    obtain ⟨b1, b2, b3, b4⟩ := serialEv_block k q
    have r1 : r (t₀ + 4 * q + 1) = cstep A ω (r (t₀ + 4 * q)) (.look (serialJ k q) compassFrame) := by
      rw [hstep, he, b1]
    have r2 : r (t₀ + 4 * q + 2) = cstep A ω (r (t₀ + 4 * q + 1)) (.compute (serialJ k q)) := by
      rw [hstep, show t₀ + 4 * q + 1 = t₀ + (4 * q + 1) by omega, he, b2]
    have r3 : r (t₀ + 4 * q + 3) = cstep A ω (r (t₀ + 4 * q + 2)) (.progress (serialJ k q) 1) := by
      rw [hstep, show t₀ + 4 * q + 2 = t₀ + (4 * q + 2) by omega, he, b3]
    have r4 : r (t₀ + 4 * (q + 1)) = cstep A ω (r (t₀ + 4 * q + 3)) (.arrive (serialJ k q)) := by
      rw [show t₀ + 4 * (q + 1) = t₀ + 4 * q + 3 + 1 by omega, hstep,
        show t₀ + 4 * q + 3 = t₀ + (4 * q + 3) by omega, he, b4]
    obtain ⟨m3, m4, others, -⟩ :=
      cycle_block A ω (r (t₀ + 4 * q)) (serialJ k q) compassFrame (hq _)
    rw [← r1, ← r2, ← r3] at m3
    refine ⟨m3, fun i => ?_⟩
    rw [r4, r3, r2, r1]
    by_cases hij : i = serialJ k q
    · subst hij; exact m4
    · rw [(others i hij).2.2.2]; exact hq i
  have hidle : ∀ q, ∀ i, (r (t₀ + 4 * q)).phase i = .idle := by
    intro q
    induction q with
    | zero => simpa using h0
    | succ q ih => exact (hblock q ih).2
  exact ⟨hidle q, (hblock q (hidle q)).1⟩

/-- Every robot is served in some block `q ≥ T`. -/
theorem serialJ_surj (k : ℕ) (i : Fin (k + 1)) (T : ℕ) :
    ∃ q ≥ T, serialJ k q = i := by
  refine ⟨i.val + T * (k + 1), ?_, ?_⟩
  · have : T ≤ T * (k + 1) := Nat.le_mul_of_pos_right T k.succ_pos
    omega
  · apply Fin.ext
    simp only [serialJ]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- **The facts of a serial tail**: fairness, rigidity (hence non-rigidity for every `δ`),
right-handed *Looks*, and every *Look* at a time where all robots wait. -/
theorem serial_tail_facts {k : ℕ} (ω : CoinOutcome (k + 1)) (r : ℕ → CState (k + 1))
    (e : ℕ → CEv (k + 1)) (t₀ : ℕ) (hstep : ∀ t, r (t + 1) = cstep A ω (r t) (e t))
    (he : ∀ u, e (t₀ + u) = serialEv k u) (h0 : ∀ i, (r t₀).phase i = .idle) :
    (∀ i T, ∃ t ≥ T, e t = .arrive i ∧ ((r t).phase i).IsMoving) ∧
    (∀ u i, e (t₀ + u) = .arrive i → ∀ st fr γ s₀ τ,
      (r (t₀ + u)).phase i = .moving st fr γ s₀ τ → s₀ = 1) ∧
    (∀ u i fr, e (t₀ + u) = .look i fr → fr = compassFrame ∧ ∀ j, (r (t₀ + u)).phase j = .idle) := by
  have ht := serial_tail A ω r e t₀ hstep he h0
  refine ⟨fun i T => ?_, fun u i hu st fr γ s₀ τ hph => ?_, fun u i fr hu => ?_⟩
  · obtain ⟨q, hqT, hq⟩ := serialJ_surj k i T
    refine ⟨t₀ + 4 * q + 3, by omega, ?_, ?_⟩
    · rw [show t₀ + 4 * q + 3 = t₀ + (4 * q + 3) by omega, he, (serialEv_block k q).2.2.2, hq]
    · obtain ⟨st, fr, γ, τ, hm⟩ := (ht q).2
      rw [hq] at hm
      rw [hm]; trivial
  · rw [he] at hu
    rcases serialEv_cases k u with ⟨q, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨q, rfl, h⟩ <;> rw [h] at hu <;>
      try cases hu
    obtain ⟨st', fr', γ', τ', hm⟩ := (ht q).2
    rw [show t₀ + (4 * q + 3) = t₀ + 4 * q + 3 by omega] at hph
    rw [hph] at hm
    cases hm
    rfl
  · rw [he] at hu
    rcases serialEv_cases k u with ⟨q, rfl, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨q, -, h⟩ <;> rw [h] at hu <;>
      try cases hu
    exact ⟨rfl, (ht q).1⟩

end block

section serial

variable {d : Multiplicity} (A : CurveProgram d) {k : ℕ} (s : Config (k + 1))

theorem serialAdv_tail (ω : CoinOutcome (k + 1)) :
    (∀ i T, ∃ t ≥ T, evAt A (serialAdv k) s ω t = .arrive i ∧
      ((crun A (serialAdv k) s ω t).phase i).IsMoving) ∧
    (∀ u i, evAt A (serialAdv k) s ω (0 + u) = .arrive i → ∀ st fr γ s₀ τ,
      (crun A (serialAdv k) s ω (0 + u)).phase i = .moving st fr γ s₀ τ → s₀ = 1) ∧
    (∀ u i fr, evAt A (serialAdv k) s ω (0 + u) = .look i fr → fr = compassFrame ∧
      ∀ j, (crun A (serialAdv k) s ω (0 + u)).phase j = .idle) :=
  serial_tail_facts A ω (crun A (serialAdv k) s ω) (evAt A (serialAdv k) s ω) 0
    (crun_succ A (serialAdv k) s ω) (fun u => by simp [evAt, serialAdv]) (fun _ => rfl)

/-- **A7(a)**: the serial adversary is fair. -/
theorem serialAdv_fair : Fair A s (serialAdv k) := fun ω => (serialAdv_tail A s ω).1

/-- The serial adversary is rigid. -/
theorem serialAdv_rigid : Rigid A s (serialAdv k) := fun ω t i h st fr γ s₀ τ hph =>
  (serialAdv_tail A s ω).2.1 t i (by simpa using h) st fr γ s₀ τ (by simpa using hph)

/-- A rigid adversary is `δ`-non-rigid for every `δ`. -/
theorem Rigid.nonRigid {d : Multiplicity} {A : CurveProgram d} {k : ℕ} {s : Config k}
    {adv : CAdv k} (h : Rigid A s adv) (δ : ℝ) : NonRigid A s δ adv :=
  fun ω t i he st fr γ s₀ τ hph => Or.inl (h ω t i he st fr γ s₀ τ hph)

theorem serialAdv_nonRigid (δ : ℝ) : NonRigid A s δ (serialAdv k) :=
  (serialAdv_rigid A s).nonRigid δ

theorem compassFrame_det : (compassFrame.R).det = 1 := by
  simp [compassFrame]

/-- The serial adversary's frames are right-handed. -/
theorem serialAdv_rightHanded : RightHanded A s (serialAdv k) := by
  intro ω t i fr h _
  obtain ⟨rfl, -⟩ := (serialAdv_tail A s ω).2.2 t i fr (by simpa using h)
  rw [compassFrame_det]; exact one_pos

/-- Strict progress holds vacuously: every *Look* happens when all robots wait. -/
theorem serialAdv_strictProgress : StrictProgress A s (serialAdv k) := by
  intro ω i t₁ t₂ _ hl₁ _ _ st fr γ s₁ τ _ _ _ _ _ h₁ _
  obtain ⟨j, fr₀, hj, -⟩ := hl₁
  have := ((serialAdv_tail A s ω).2.2 t₁ j fr₀ (by simpa using hj)).2 i
  rw [zero_add] at this
  rw [this] at h₁
  cases h₁

end serial

/-! ## A7(f): strict progress is not implied -/

/-- The separating schedule on two robots: robot `0` computes and pauses; robot `1` makes two
full cycles (two *Looks* while robot `0` has not progressed); then robot `0` finishes, and the
serial schedule follows. -/
def sepEv (t : ℕ) : CEv 2 :=
  if t < 12 then
    match t with
    | 0 => .look 0 compassFrame
    | 1 => .compute 0
    | 2 => .look 1 compassFrame
    | 3 => .compute 1
    | 4 => .progress 1 1
    | 5 => .arrive 1
    | 6 => .look 1 compassFrame
    | 7 => .compute 1
    | 8 => .progress 1 1
    | 9 => .arrive 1
    | 10 => .progress 0 1
    | _ => .arrive 0
  else serialEv 1 (t - 12)

/-- The separating adversary (oblivious). -/
def sepAdv : CAdv 2 := fun t _ => sepEv t

section sep

variable {d : Multiplicity} (A : CurveProgram d) (s : Config 2) (ω : CoinOutcome 2)

theorem sep_states :
    let r := crun A sepAdv s ω
    (r 2).phase 0 = .moving (s 0) { compassFrame with origin := s 0 }
        (A (cview d { compassFrame with origin := s 0 } s 0) (fun b => ω (0, 0, b))) 0
        (fun b => ω (0, 0, b)) ∧ (r 2).phase 1 = .idle ∧ (r 2).cnt 0 = 1 ∧
    (∃ st fr γ τ, (r 5).phase 1 = .moving st fr γ 1 τ) ∧
    (r 6).phase 0 = (r 2).phase 0 ∧ (r 6).phase 1 = .idle ∧ (r 6).cnt 0 = 1 ∧
    (∃ st fr γ τ, (r 9).phase 1 = .moving st fr γ 1 τ) ∧
    (r 10).phase 0 = (r 2).phase 0 ∧ (r 10).phase 1 = .idle ∧
    (∃ st fr γ τ, (r 11).phase 0 = .moving st fr γ 1 τ) ∧
    ∀ i, (r 12).phase i = .idle := by
  intro r
  have e2 : r 2 = cstep A ω (cstep A ω (cstart s) (.look 0 compassFrame)) (.compute 0) := rfl
  have h1 : (cstep A ω (cstart s) (.look 0 compassFrame)).phase 0 =
      .looked { compassFrame with origin := s 0 } s := by
    rw [cstep_look_idle A ω _ _ rfl]; simp [cstart]
  have e1 := cstep_look_idle A ω (cstart s) (i := 0) compassFrame rfl
  have p20 : (r 2).phase 0 = .moving (s 0) { compassFrame with origin := s 0 }
      (A (cview d { compassFrame with origin := s 0 } s 0) (fun b => ω (0, 0, b))) 0
      (fun b => ω (0, 0, b)) := by
    rw [e2, cstep_compute_looked A ω _ h1, e1]
    simp [cstart]
  have p21 : (r 2).phase 1 = .idle := by
    rw [e2, cstep_compute_looked A ω _ h1, e1]
    simp [cstart]
  have c20 : (r 2).cnt 0 = 1 := by
    rw [e2, cstep_compute_looked A ω _ h1, e1]
    simp [cstart]
  have e6 : r 6 = cstep A ω (cstep A ω (cstep A ω (cstep A ω (r 2) (.look 1 compassFrame))
      (.compute 1)) (.progress 1 1)) (.arrive 1) := rfl
  have e5 : r 5 = cstep A ω (cstep A ω (cstep A ω (r 2) (.look 1 compassFrame))
      (.compute 1)) (.progress 1 1) := rfl
  obtain ⟨m5, i6, o6, n6⟩ := cycle_block A ω (r 2) 1 compassFrame p21
  have e10 : r 10 = cstep A ω (cstep A ω (cstep A ω (cstep A ω (r 6) (.look 1 compassFrame))
      (.compute 1)) (.progress 1 1)) (.arrive 1) := rfl
  have e9 : r 9 = cstep A ω (cstep A ω (cstep A ω (r 6) (.look 1 compassFrame))
      (.compute 1)) (.progress 1 1) := rfl
  have p60 : (r 6).phase 0 = (r 2).phase 0 := by rw [e6]; exact (o6 0 (by decide)).2.2.2
  have p61 : (r 6).phase 1 = .idle := by rw [e6]; exact i6
  have c60 : (r 6).cnt 0 = 1 := by rw [e6, (n6 0 (by decide)).2.2.2, c20]
  obtain ⟨m9, i10, o10, -⟩ := cycle_block A ω (r 6) 1 compassFrame p61
  have p100 : (r 10).phase 0 = (r 2).phase 0 := by
    rw [e10, (o10 0 (by decide)).2.2.2, p60]
  have p101 : (r 10).phase 1 = .idle := by rw [e10]; exact i10
  have e11 : r 11 = cstep A ω (r 10) (.progress 0 1) := rfl
  have e12 : r 12 = cstep A ω (r 11) (.arrive 0) := rfl
  have hm10 : (r 10).phase 0 = .moving (s 0) { compassFrame with origin := s 0 }
      (A (cview d { compassFrame with origin := s 0 } s 0) (fun b => ω (0, 0, b))) 0
      (fun b => ω (0, 0, b)) := p100.trans p20
  have p110 : (r 11).phase 0 = .moving (s 0) { compassFrame with origin := s 0 }
      (A (cview d { compassFrame with origin := s 0 } s 0) (fun b => ω (0, 0, b))) 1
      (fun b => ω (0, 0, b)) := by
    rw [e11, cstep_progress_moving A ω _ 1 hm10 zero_le_one le_rfl]; simp
  have p111 : (r 11).phase 1 = .idle := by
    rw [e11, cstep_progress_moving A ω _ 1 hm10 zero_le_one le_rfl]
    simp [p101]
  refine ⟨p20, p21, c20, by rw [e5]; exact m5, p60, p61, c60, by rw [e9]; exact m9, p100, p101,
    ⟨_, _, _, _, p110⟩, fun i => ?_⟩
  rw [e12, cstep_arrive_moving A ω _ p110]
  fin_cases i
  · simp
  · simp [p111]

theorem sep_tail :
    (∀ i T, ∃ t ≥ T, evAt A sepAdv s ω t = .arrive i ∧
      ((crun A sepAdv s ω t).phase i).IsMoving) ∧
    (∀ u i, evAt A sepAdv s ω (12 + u) = .arrive i → ∀ st fr γ s₀ τ,
      (crun A sepAdv s ω (12 + u)).phase i = .moving st fr γ s₀ τ → s₀ = 1) ∧
    (∀ u i fr, evAt A sepAdv s ω (12 + u) = .look i fr → fr = compassFrame ∧
      ∀ j, (crun A sepAdv s ω (12 + u)).phase j = .idle) :=
  serial_tail_facts A ω (crun A sepAdv s ω) (evAt A sepAdv s ω) 12
    (crun_succ A sepAdv s ω) (fun u => by simp [evAt, sepAdv, sepEv])
    (sep_states A s ω).2.2.2.2.2.2.2.2.2.2.2

/-- **A7(f): strict progress is independent.**  For every program and start of two robots, the
separating adversary is fair, rigid (so `δ`-non-rigid for every `δ`) and right-handed, but not
strictly progressing: robot `0` is seen at the same parameter at two *Looks* of robot `1`
during one move ([Bramas2016Probabilistic] p.2 (ii) removes this hypothesis of
[Yamauchi2014Randomized], which uses it in Lemma 1, pp.149–150). -/
theorem strictProgress_independent :
    Fair A s sepAdv ∧ Rigid A s sepAdv ∧ RightHanded A s sepAdv ∧ ¬ StrictProgress A s sepAdv := by
  refine ⟨fun ω i T => ?_, fun ω t i h st fr γ s₀ τ hph => ?_, fun ω t i fr h _ => ?_, fun hsp => ?_⟩
  · obtain ⟨t, ht, h1, h2⟩ := (sep_tail A s ω).1 i T
    exact ⟨t, ht, h1, h2⟩
  · obtain ⟨-, -, -, ⟨st5, fr5, γ5, τ5, m5⟩, -, -, -, ⟨st9, fr9, γ9, τ9, m9⟩, -, -,
      ⟨st11, fr11, γ11, τ11, m11⟩, -⟩ := sep_states A s ω
    by_cases ht : t < 12
    · have hev : evAt A sepAdv s ω t = sepEv t := rfl
      rw [hev] at h
      interval_cases t <;> simp [sepEv] at h
      · subst h; rw [m5] at hph; cases hph; rfl
      · subst h; rw [m9] at hph; cases hph; rfl
      · subst h; rw [m11] at hph; cases hph; rfl
    · obtain ⟨u, rfl⟩ : ∃ u, t = 12 + u := ⟨t - 12, by omega⟩
      exact (sep_tail A s ω).2.1 u i h st fr γ s₀ τ hph
  · by_cases ht : t < 12
    · have hev : evAt A sepAdv s ω t = sepEv t := rfl
      rw [hev] at h
      interval_cases t <;> simp [sepEv] at h <;> (obtain ⟨-, rfl⟩ := h; rw [compassFrame_det]; exact one_pos)
    · obtain ⟨u, rfl⟩ : ∃ u, t = 12 + u := ⟨t - 12, by omega⟩
      obtain ⟨rfl, -⟩ := (sep_tail A s ω).2.2 u i fr h
      rw [compassFrame_det]; exact one_pos
  · let ω : CoinOutcome 2 := fun _ => false
    obtain ⟨p20, p21, c20, -, p60, p61, c60, -⟩ := sep_states A s ω
    have l2 : Looks A s sepAdv ω 2 := ⟨1, compassFrame, rfl, p21⟩
    have l6 : Looks A s sepAdv ω 6 := ⟨1, compassFrame, rfl, p61⟩
    have := hsp ω 0 2 6 (by norm_num) l2 l6 (c20.trans c60.symm) _ _ _ _ _ _ _ _ _ _ p20
      (p60.trans p20)
    exact lt_irrefl _ this

end sep

/-! ## A7(c)/(d) support: the idle program never moves -/

/-- The invariant of the idle program: positions fixed, frames centred at the robots, curves
constant. -/
def IdleOK {k : ℕ} (p : P) : CPhase k → Prop
  | .idle => True
  | .looked fr _ => fr.origin = p
  | .moving _ fr γ _ _ => fr.origin = p ∧ γ = segCurve 0

theorem Frame.toGlobal_zero (fr : Frame) : fr.toGlobal 0 = fr.origin := by
  apply WithLp.ofLp_injective
  simp [Frame.toGlobal]

theorem cstep_idle_inv {d : Multiplicity} {k : ℕ} (ω : CoinOutcome k) (s₀ : Config k)
    (S : CState k) (hp : S.pos = s₀) (hph : ∀ i, IdleOK (s₀ i) (S.phase i)) (e : CEv k) :
    (cstep (idleCurve d) ω S e).pos = s₀ ∧
      ∀ i, IdleOK (s₀ i) ((cstep (idleCurve d) ω S e).phase i) := by
  subst hp
  cases e with
  | idle => exact ⟨rfl, hph⟩
  | look j fr =>
    cases h : S.phase j with
    | idle =>
      rw [cstep_look_idle _ ω S fr h]
      refine ⟨rfl, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [IdleOK]
      · simpa [Function.update_of_ne hij] using hph i
    | looked fr' seen => simp only [cstep, h]; exact ⟨trivial, hph⟩
    | moving st fr' γ s' τ => simp only [cstep, h]; exact ⟨trivial, hph⟩
  | compute j =>
    cases h : S.phase j with
    | looked fr seen =>
      rw [cstep_compute_looked _ ω S h]
      refine ⟨rfl, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        have := hph i
        rw [h] at this
        simp only [IdleOK] at this
        simp [IdleOK, this, idleCurve]
      · simpa [Function.update_of_ne hij] using hph i
    | idle => simp only [cstep, h]; exact ⟨trivial, hph⟩
    | moving st fr' γ s' τ => simp only [cstep, h]; exact ⟨trivial, hph⟩
  | progress j s' =>
    cases h : S.phase j with
    | moving st fr γ s₁ τ =>
      have hj := hph j
      rw [h] at hj
      obtain ⟨ho, hγ⟩ := hj
      by_cases hc : s₁ ≤ s' ∧ s' ≤ 1
      · rw [cstep_progress_moving _ ω S s' h hc.1 hc.2]
        have hpt : fr.toGlobal (γ.1 s') = S.pos j := by
          rw [hγ]; simp [segCurve, segFun, Frame.toGlobal_zero, ho]
        refine ⟨by simp [hpt], fun i => ?_⟩
        by_cases hij : i = j
        · subst hij; simp [IdleOK, ho, hγ]
        · simpa [Function.update_of_ne hij] using hph i
      · simp only [cstep, h, hc, ite_false]; exact ⟨trivial, hph⟩
    | idle => simp only [cstep, h]; exact ⟨trivial, hph⟩
    | looked fr seen => simp only [cstep, h]; exact ⟨trivial, hph⟩
  | arrive j =>
    cases h : S.phase j with
    | moving st fr γ s₁ τ =>
      rw [cstep_arrive_moving _ ω S h]
      refine ⟨rfl, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [IdleOK]
      · simpa [Function.update_of_ne hij] using hph i
    | idle => simp only [cstep, h]; exact ⟨trivial, hph⟩
    | looked fr seen => simp only [cstep, h]; exact ⟨trivial, hph⟩

/-- **The idle program never moves a robot**, against every adversary and every coin outcome. -/
theorem posRun_idle {d : Multiplicity} {k : ℕ} (adv : CAdv k) (s : Config k) (ω : CoinOutcome k)
    (t : ℕ) : posRun (idleCurve d) adv s ω t = s := by
  have : ∀ t, (crun (idleCurve d) adv s ω t).pos = s ∧
      ∀ i, IdleOK (s i) ((crun (idleCurve d) adv s ω t).phase i) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun i => trivial⟩
    | succ t ih =>
      rw [crun_succ]
      exact cstep_idle_inv ω s _ ih.1 ih.2 _
  exact (this t).1

/-! ## A7(b): the bridge to the engine's event runs (rigid, coin-free segment programs) -/

section bridge

open MobilityMatters.Assemble.PlaneEvents

variable {d : Multiplicity} (B : Plane.View d → P) {k : ℕ}

/-- The coin-free segment program as an algorithm of `planeSystem` (rigid, unlimited
visibility): the destination `B` of the view. -/
def segAlg (k : ℕ) : Algorithm (planeSystem k d .unlimited .rigid) Unit where
  init := ()
  initLight := ()
  compute := fun _ snap => ((), (), B ⟨snap.own, snap.seen⟩)

/-- The segment paths of the plane. -/
def segPaths (k : ℕ) (d : Multiplicity) : Paths (planeSystem k d .unlimited .rigid) where
  on := fun (x y z : P) => z ∈ segment ℝ x y

/-- The engine's adversary choice at a *Look* with the frame `fr`. -/
def lookAdv (k : ℕ) (d : Multiplicity) (fr : Frame) : (planeSystem k d .unlimited .rigid).Adv :=
  (⟨fun _ => fr, fun _ => 1⟩ : PlaneAdv k)

/-- A point of the plane as a position of `planeSystem`. -/
def toPos (k : ℕ) (d : Multiplicity) (x : P) : (planeSystem k d .unlimited .rigid).Pos := x

/-- A default adversary choice. -/
def dfltAdv (k : ℕ) (d : Multiplicity) : (planeSystem k d .unlimited .rigid).Adv :=
  lookAdv k d compassFrame

/-- The engine's event and adversary choice that a curve-run event corresponds to. -/
def bridgeEv (S : CState k) :
    CEv k → Ev k (planeSystem k d .unlimited .rigid).Pos × (planeSystem k d .unlimited .rigid).Adv
  | .idle => (.idle, dfltAdv k d)
  | .look i fr => (.look i, lookAdv k d { fr with origin := S.pos i })
  | .compute i => (.compute i, dfltAdv k d)
  | .progress i s' =>
    match S.phase i with
    | .moving _ fr γ s₀ _ =>
      if s₀ ≤ s' ∧ s' ≤ 1 then (.progress i (toPos k d (fr.toGlobal (γ.1 s'))), dfltAdv k d)
      else (.idle, dfltAdv k d)
    | _ => (.idle, dfltAdv k d)
  | .arrive i => (.arrive i, dfltAdv k d)

/-- The engine's event run that a curve run of a segment program corresponds to. -/
def bridgeRun (adv : CAdv k) (s : Config k) (ω : CoinOutcome k) :
    ERun (planeSystem k d .unlimited .rigid) (segAlg B k) (segPaths k d) where
  c₀ := fun j => ((s j, ()), ())
  ev := fun t => (bridgeEv (d := d) (crun (segProgram B) adv s ω t) (evAt (segProgram B) adv s ω t)).1
  adv := fun t => (bridgeEv (d := d) (crun (segProgram B) adv s ω t) (evAt (segProgram B) adv s ω t)).2

/-- The phase correspondence. -/
def PhRel (i : Fin k) (p : P) : CPhase k → Phase (planeSystem k d .unlimited .rigid) → Prop
  | .idle, .idle => True
  | .looked fr seen, .looked a cf => a.frames i = fr ∧ (∀ j, (cf j).1 = seen j) ∧ fr.origin = p
  | .moving _ fr γ s₀ _, .moving y => ∃ b, γ.1 = segFun b ∧ y = fr.toGlobal b ∧
      p = fr.toGlobal (s₀ • b)
  | _, _ => False

/-- The state correspondence. -/
def SRel (S : CState k) (E : EState (planeSystem k d .unlimited .rigid) Unit) : Prop :=
  (∀ i, (E.conf i).1.1 = S.pos i) ∧ ∀ i, PhRel (d := d) i (S.pos i) (S.phase i) (E.phase i)

theorem conf_upd {sys : System (Fin k)} {T : Type*} (c : Configuration sys T) (i j : Fin k)
    (x : (sys.Pos × sys.Light) × T) :
    (Function.update c i x j).1.1 = if j = i then x.1.1 else (c j).1.1 := by
  unfold Function.update
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem Frame.toGlobal_smul (fr : Frame) (r : ℝ) (b : P) :
    fr.toGlobal (r • b) = fr.origin + r • (fr.toGlobal b - fr.origin) := by
  apply WithLp.ofLp_injective
  simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub]
  rw [Matrix.mulVec_smul]
  module

theorem mem_segment_param (o w : P) {s₀ s' : ℝ} (h₀ : s₀ ≤ s') (h₁ : s' ≤ 1) :
    o + s' • w ∈ segment ℝ (o + s₀ • w) (o + (1 : ℝ) • w) := by
  rcases eq_or_lt_of_le (h₀.trans h₁) with h | h
  · have : s' = 1 := le_antisymm h₁ (h ▸ h₀)
    subst this; rw [h]; exact right_mem_segment _ _ _
  · set β := (s' - s₀) / (1 - s₀) with hβ
    have hpos : 0 < 1 - s₀ := by linarith
    have hβm : β * (1 - s₀) = s' - s₀ := div_mul_cancel₀ _ hpos.ne'
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hpos.le
    have hβ1 : β ≤ 1 := (div_le_one hpos).2 (by linarith)
    refine ⟨1 - β, β, by linarith, hβ0, by ring, ?_⟩
    have : (1 - β) • (o + s₀ • w) + β • (o + (1 : ℝ) • w) = o + (s₀ + β * (1 - s₀)) • w := by
      module
    rw [this, hβm]
    congr 2
    ring

theorem bridge_step (ω : CoinOutcome k) (S : CState k)
    (E : EState (planeSystem k d .unlimited .rigid) Unit) (e : CEv k) (hR : SRel S E)
    (hrig : ∀ i, e = .arrive i → ∀ st fr γ s₀ τ, S.phase i = .moving st fr γ s₀ τ → s₀ = 1) :
    SRel (cstep (segProgram B) ω S e)
      (E.run (segAlg B k) (segPaths k d) (bridgeEv (d := d) S e).2 (bridgeEv (d := d) S e).1) := by
  obtain ⟨hc, hp⟩ := hR
  cases e with
  | idle => exact ⟨hc, hp⟩
  | look i fr =>
    have hi := hp i
    cases hS : S.phase i <;> cases hE : E.phase i <;> rw [hS, hE] at hi <;>
      simp only [PhRel] at hi <;>
      simp only [cstep, hS, bridgeEv, EState.run, hE] <;> try exact ⟨hc, hp⟩
    refine ⟨hc, fun j => ?_⟩
    by_cases hij : j = i
    · subst hij
      simp only [Function.update_self]
      exact ⟨rfl, fun l => hc l, rfl⟩
    · simpa [Function.update_of_ne hij] using hp j
  | compute i =>
    have hi := hp i
    cases hS : S.phase i <;> cases hE : E.phase i <;> rw [hS, hE] at hi <;>
      simp only [PhRel] at hi <;>
      simp only [cstep, hS, bridgeEv, EState.run, hE] <;> try exact ⟨hc, hp⟩
    rename_i fr seen a cf
    obtain ⟨ha, hcf, ho⟩ := hi
    have hseen : (fun l => (cf l).1) = seen := funext hcf
    subst ha hseen
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [conf_upd]
      by_cases hij : j = i
      · subst hij; rw [ite_eq_left_of_eq_true _ _ (eq_self _)]; exact hc j
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]; exact hc j
    · by_cases hij : j = i
      · subst hij
        simp only [Function.update_self]
        refine ⟨B (cview d (a.frames j) (fun l => (cf l).1) j), rfl, rfl, ?_⟩
        show S.pos j = (a.frames j).toGlobal ((0 : ℝ) • B (cview d (a.frames j) (fun l => (cf l).1) j))
        rw [zero_smul, Frame.toGlobal_zero, ho]
      · simpa [Function.update_of_ne hij] using hp j
  | progress i s' =>
    have hi := hp i
    cases hS : S.phase i <;> cases hE : E.phase i <;> rw [hS, hE] at hi <;>
      simp only [PhRel] at hi <;>
      simp only [cstep, hS, bridgeEv, EState.run] <;> try exact ⟨hc, hp⟩
    rename_i st fr γ s₀ τ y
    obtain ⟨b, hγ, hy, hpos⟩ := hi
    subst hy
    by_cases hcnd : s₀ ≤ s' ∧ s' ≤ 1
    · simp only [hcnd, and_self, ite_true, hE]
      have hon : (segPaths k d).on (E.conf i).1.1 (fr.toGlobal b) (toPos k d (fr.toGlobal (γ.1 s'))) := by
        rw [hc i]
        show fr.toGlobal (γ.1 s') ∈ segment ℝ (S.pos i) (fr.toGlobal b)
        rw [hpos, hγ]
        simp only [segFun]
        rw [Frame.toGlobal_smul fr s', Frame.toGlobal_smul fr s₀]
        have h := mem_segment_param fr.origin (fr.toGlobal b - fr.origin) hcnd.1 hcnd.2
        rwa [one_smul, add_sub_cancel] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hon)]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [conf_upd]
        by_cases hij : j = i
        · subst hij; rw [ite_eq_left_of_eq_true _ _ (eq_self _)]; exact (Function.update_self j (fr.toGlobal (γ.1 s')) S.pos).symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]; exact (hc j).trans (Function.update_of_ne hij _ _).symm
      · by_cases hij : j = i
        · subst hij
          simp only [Function.update_self, hE]
          refine ⟨b, hγ, rfl, ?_⟩
          show fr.toGlobal (γ.1 s') = fr.toGlobal (s' • b)
          rw [hγ]; rfl
        · simpa [Function.update_of_ne hij] using hp j
    · simp only [hcnd, ite_false]
      exact ⟨hc, hp⟩
  | arrive i =>
    have hi := hp i
    cases hS : S.phase i <;> cases hE : E.phase i <;> rw [hS, hE] at hi <;>
      simp only [PhRel] at hi <;>
      simp only [cstep, hS, bridgeEv, EState.run, hE] <;> try exact ⟨hc, hp⟩
    rename_i st fr γ s₀ τ y
    obtain ⟨b, -, hy, hpos⟩ := hi
    have h1 := hrig i rfl st fr γ s₀ τ hS
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [conf_upd]
      by_cases hij : j = i
      · subst hij; rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
        show (y : P) = S.pos j
        rw [hy, hpos, h1, one_smul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]; exact hc j
    · by_cases hij : j = i
      · subst hij; simp only [Function.update_self]; trivial
      · simpa [Function.update_of_ne hij] using hp j

/-- **A7(b): the bridge.**  For a coin-free segment program, every rigid curve run (any
adaptive adversary) has the positions of an event run `PlaneEvents.ERun` of the engine's
`planeSystem` (rigid, unlimited visibility, segment paths) with the corresponding events. -/
theorem bridge_pos (adv : CAdv k) (s : Config k) (ω : CoinOutcome k)
    (hrig : Rigid (segProgram B) s adv) (t : ℕ) :
    (bridgeRun B adv s ω).pos t = posRun (segProgram B) adv s ω t := by
  have : ∀ t, SRel (d := d) (crun (segProgram B) adv s ω t) ((bridgeRun B adv s ω).state t) := by
    intro t
    induction t with
    | zero => exact ⟨fun i => rfl, fun i => trivial⟩
    | succ t ih =>
      rw [crun_succ]
      exact bridge_step B ω _ _ _ ih fun i he st fr γ s₀ τ hph =>
        hrig ω t i he st fr γ s₀ τ hph
  funext i
  exact (this t).1 i

end bridge

end

end MobilityMatters.Assemble.Plane.AsyncCoinRuns
