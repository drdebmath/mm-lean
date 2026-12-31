module

public import MobilityMatters.Survey.MutualVisibility.Models.Fat
public import MobilityMatters.Assemble.Plane.Fat

@[expose] public section

/-!
# Mutual visibility, fat robots, ASYNC, rigid, one axis: the per-run statements ([Bhagat2024Fat])

Stub of hub task #924 (split, 11 Dec 2026).  The per-run statements from which the rows
`obligation_Bhagat2024Fat_fat_0` and `obligation_optimal_colours_fat` of the variant
`mutual-visibility/fat` are assembled, for **any** team-free program `p` of the variant's axes
`axes_fat` (model `model_fat`, contact rule `.touchAtRest`, boundary sight).

| source | Lean name | status |
|---|---|---|
| engine: admitted event runs of `model_fat` | `Run`, `RunAdmitted` | DEFINED |
| [Bhagat2024Fat] Thm 1 "no collision" (§2 p. 86) | `SafetyStmt` | DEFINED |
| [Bhagat2024Fat] Thm 1, Lemma 3.17 p. 93 (mutual visibility in O(n) rounds) | `ProgressStmt` | DEFINED |
| engine: epochs exist in admitted event runs (as hub task #1726) | `EpochsStmt`, `epochs_exist` | PROVED |

Status (hub task #3393): `epochs_exist` PROVED, by the argument of hub task #1726 at `axes_fat`
(helpers `ep_phase_idle_succ`, `ep_looks_of_idle`, `ep_idle_of_completes`, `ep_cycle`,
`ep_epoch`, copied since that proof file is not imported).  Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

noncomputable section

/-- The event runs of the team-free program `p` run by `k` robots on the instance `inst`. -/
abbrev Run (p : PlaneUniformProgram axes_fat) (k : ℕ) (inst : PlaneInstance k) :=
  PlaneEventRun axes_fat ((p.run k).at inst.pattern)

/-- An event run of `p` is **admitted** on the instance `inst` by the variant's parts: it starts
in the initial configuration of `inst`, its frames are in the one-axis group, no robot is
faulty, it is fair, and a halted robot has no later event. -/
def RunAdmitted (p : PlaneUniformProgram axes_fat) {k : ℕ} (inst : PlaneInstance k)
    (r : Run p k inst) (d : PlaneEventCrash r) : Prop :=
  parts_fat.eventAdmitted axes_fat
    (PlaneInstance.initialConf axes_fat ((p.run k).at inst.pattern) rfl inst) r d

/-- **Engine statement**: every admitted event run of any program of the variant has `m`
consecutive epochs of its correct robots from time `0`, for every `m`. -/
def EpochsStmt : Prop :=
  ∀ (k : ℕ) (alg : PlaneAlgo axes_fat k)
    (c₀ : Configuration (PlaneAlgo.system axes_fat alg) (planeState axes_fat.memory))
    (r : PlaneEventRun axes_fat alg) (d : PlaneEventCrash r),
    parts_fat.eventAdmitted axes_fat c₀ r d → ∀ m, ∃ T, r.EpochsOn d.crashedᶜ m 0 T

/-- **Safety** of `p` ([Bhagat2024Fat] §2 p. 86, "no collision"): on every admitted event run
from a start of at least three robots on distinct points whose unit discs do not overlap (they
may touch), every step is collision-free under the variant's contact rule `.touchAtRest`. -/
def SafetyStmt (p : PlaneUniformProgram axes_fat) : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    FatConfig inst.start →
    ∀ (r : Run p k inst) (d : PlaneEventCrash r), RunAdmitted p inst r d →
      CollisionFreeRun .touchAtRest r.posAt

/-- **Progress of `p` within `A k + B` epochs** ([Bhagat2024Fat] Thm 1, Lemma 3.17 p. 93): on
every admitted event run from such a start, by the end of any `A k + B` consecutive epochs of
the robots there is a time at which every two robots see each other (boundary sight,
`SeesFatBoundary`). -/
def ProgressStmt (p : PlaneUniformProgram axes_fat) (A B : ℕ) : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    FatConfig inst.start →
    ∀ (r : Run p k inst) (d : PlaneEventCrash r), RunAdmitted p inst r d →
      ∀ T, r.EpochsOn d.crashedᶜ (A * k + B) 0 T →
        ∃ t ≤ T, ∀ i j, i ≠ j → SeesFatBoundary (r.posAt t) i j

/-- An event of another robot, or an event of robot `i` other than its *Look*, leaves an idle
robot `i` idle. -/
theorem ep_phase_idle_succ {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {t : ℕ} {i : Fin n}
    (hi : (r.state t).phase i = .idle) (hev : r.ev t ≠ .look i) :
    (r.state (t + 1)).phase i = .idle := by
  show ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .idle
  generalize r.state t = s at hi
  generalize r.ev t = e at hev
  cases e with
  | idle => exact hi
  | look j =>
    have hji : j ≠ i := fun h => hev (h ▸ rfl)
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | compute j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | progress j q =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact hi
      · exact hi
    · exact hi
  | arrive j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi

/-- A robot that is idle at time `s` and not idle at time `b` looks at some time of
`s, …, b - 1`. -/
theorem ep_looks_of_idle {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {s : ℕ} {i : Fin n}
    (hs : (r.state s).phase i = .idle) :
    ∀ b, s ≤ b → (r.state b).phase i ≠ .idle → ∃ a, s ≤ a ∧ a < b ∧ r.Looks a i := by
  intro b hsb
  induction b, hsb using Nat.le_induction with
  | base => exact fun h => absurd hs h
  | succ b hsb ih =>
    intro hb
    by_cases hb' : (r.state b).phase i = .idle
    · by_cases hev : r.ev b = .look i
      · exact ⟨b, hsb, Nat.lt_succ_self b, hev, hb'⟩
      · exact absurd (ep_phase_idle_succ r hb' hev) hb
    · obtain ⟨a, h1, h2, h3⟩ := ih hb'
      exact ⟨a, h1, Nat.lt_succ_of_lt h2, h3⟩

/-- After it completes a cycle, a robot is idle. -/
theorem ep_idle_of_completes {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {b : ℕ} {i : Fin n}
    (h : r.Completes b i) : (r.state (b + 1)).phase i = .idle := by
  obtain ⟨hev, y, hy⟩ := h
  show ((r.state b).run alg paths (r.adv b) (r.ev b)).phase i = .idle
  rw [hev]
  simp only [Assemble.PlaneEvents.EState.run, hy]
  simp

/-- A robot that completes cycles at arbitrarily late times has a full cycle (a *Look*, then a
completion) after every time. -/
theorem ep_cycle {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {i : Fin n}
    (hfair : ∀ T, ∃ t ≥ T, r.Completes t i) (s : ℕ) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i := by
  obtain ⟨b₁, hb₁, hc₁⟩ := hfair s
  obtain ⟨b₂, hb₂, hc₂⟩ := hfair (b₁ + 1)
  have hidle := ep_idle_of_completes r hc₁
  have hmov : (r.state b₂).phase i ≠ .idle := by
    obtain ⟨-, y, hy⟩ := hc₂
    rw [hy]; exact fun h => by cases h
  obtain ⟨a, ha₁, ha₂, ha⟩ := ep_looks_of_idle r hidle b₂ hb₂ hmov
  exact ⟨a, b₂, by omega, ha₂.le, ha, hc₂⟩

/-- An admitted run has an epoch of its correct robots from every time. -/
theorem ep_epoch {k : ℕ} {alg : PlaneAlgo axes_fat k}
    (r : PlaneEventRun axes_fat alg) (d : PlaneEventCrash r)
    (hfair : ∀ i, i ∉ d.crashed → ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) (s : ℕ) :
    ∃ u, r.EpochOn d.crashedᶜ s u := by
  classical
  have hN : ∀ i, ∃ N : ℕ, i ∈ d.crashedᶜ → (∃ t < N, r.HaltsAt t i) ∨
      ∃ a b, s ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i := by
    intro i
    by_cases hi : i ∈ d.crashedᶜ
    · by_cases hh : r.Halts i
      · obtain ⟨t, ht⟩ := hh
        exact ⟨t + 1, fun _ => Or.inl ⟨t, by omega, ht⟩⟩
      · obtain ⟨a, b, hsa, hab, ha, hb⟩ := ep_cycle r (hfair i hi hh) s
        exact ⟨b + 1, fun _ => Or.inr ⟨a, b, hsa, hab, by omega, ha, hb⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using hN
  refine ⟨s + Finset.univ.sup N, Nat.le_add_right _ _, fun i hi => ?_⟩
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  rcases hN i hi with ⟨t, ht, h⟩ | ⟨a, b, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨t, by omega, h⟩
  · exact Or.inr ⟨a, b, h1, h2, by omega, h4, h5⟩

/-- **Epochs exist** in the admitted event runs of the variant (the argument of hub task #1726,
`Rows/LightsAsyncOneAxis/Poudel2021FaultTolerant/Epochs.lean`, at the axes `axes_fat`). -/
theorem epochs_exist : EpochsStmt := by
  intro k alg c₀ r d hadm m
  obtain ⟨-, -, -, hfair, -⟩ := hadm
  have key : ∀ m s, ∃ T, r.EpochsOn d.crashedᶜ m s T := by
    intro m
    induction m with
    | zero => exact fun s => ⟨s, le_rfl⟩
    | succ m ih =>
      intro s
      obtain ⟨u, hu⟩ := ep_epoch r d hfair s
      obtain ⟨T, hT⟩ := ih u
      exact ⟨T, u, hu, hT⟩
  exact key m 0

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
