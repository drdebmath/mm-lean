module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Canonical-model rounds against `MatterEpoch` (matter engine finding E5, hub task 790)

The matter engine counts time in `MatterEpoch`s (`Assemble/Matter/Amoebot/Base.lean`): a block
of engine steps in which **every** particle is activated at least once.  This is the classic
amoebot round ([Gastineau2019Leader] p. 5, "each particle does at least one local computation";
Derakhshandeh).  The **canonical amoebot model** ([Daymude2023Canonical];
[Briones2023Asynchronous] p. 4) counts rounds differently:

> Let `t_i` denote the time at which round `i` starts, where `t_0 = 0`, and let `E_i` denote
> the set of amoebots that are enabled or already executing an action at time `t_i`. Round `i`
> completes at the earliest time `t_{i+1} > t_i` by which every amoebot in `E_i` either
> completed an action execution or became disabled at some time in `(t_i, t_{i+1}]`.

and "an amoebot is enabled if it has at least one enabled action" (p. 4).

**Lean reading.**  The engine's actions are atomic (`Common/Round.lean`, `step`), so no action
is still executing at a round boundary and `E_i` is the set of particles enabled at `t_i`.  The
enabledness of the particles is a parameter `En : ℕ → ι → Prop`; for an engine execution it is
`EngineEnabled e`: an activation of the particle (alone, under some adversary choice) would
change its position, colour or state.  A particle that is not `EngineEnabled` is unchanged by the
next step whatever the schedule (`conf_succ_of_not_engineEnabled`), which is the reading of
"disabled".

| source | Lean name | status |
|---|---|---|
| Briones p. 4: round `i` completes at `t_{i+1}` (one round) | `CanonicalEpoch`, `CanonicalRoundEnd` | DEFINED (earliest time) |
| Briones p. 4: the start times `t_0 = 0, t_1, …` | `CanonicalRoundStart`, `CanonicalRoundsBy` | DEFINED |
| "enabled" / "disabled" in the engine (modelling choice: an activation that could change the particle; not the source's guard reading) | `EngineEnabled` | DEFINED |
| a disabled particle does not change (one direction) | `conf_succ_of_not_engineEnabled` | PROVED |
| `m` matter epochs by `T` ⇒ `m` canonical rounds by `T` (any enabledness) | `canonicalRoundsBy_of_matterEpochs` | PROVED |
| classic subcase (every particle always enabled): the two readings agree | `matterEpochs_iff_canonicalRoundsBy` | PROVED |
| separating execution in the engine | `separation_canonicalRoundsBy`, `separation_not_matterEpochs`, `separation_engineEnabled_iff` | PROVED |

**Separating execution.**  Two particles run the algorithm `switchOff` (state `Bool`; an
activation sets the state to `false` and stays); particle `0` starts with `true`, particle `1`
with `false`, and the schedule activates `{0}` at every step.  Only particle `0` at time `0` is
enabled; the canonical rounds end at `1, 2, 3, …`, so `m` rounds are complete at time `m`, while
no `MatterEpoch` ever ends (particle `1` is never activated).  The clause
`∀ T, MatterEpochs e.sched m 0 T → DoneBy` of `R.TimeBound` (`Assemble/Matter/Amoebot.lean`) is
therefore vacuous on this execution for `m ≥ 1`, whereas the canonical bound is not.  The schedule
is unfair, which the canonical model allows ([Briones2023Asynchronous] p. 4, "unfair, in which the
adversary may activate any enabled amoebot").

**Affected builders.**  `R.TimeBound` (`Assemble/Matter/Amoebot.lean`) on the rows of
canonical-model papers: [Briones2023Asynchronous] (LeaderElectionAmoebots `asynchronous`,
`sequential-stationary`; their time slot is `.finite`, so no row changes) and
[Daymude2023Canonical] (EnergyDistributionAmoebots; for its family audit).  WITHHELD: wiring
`CanonicalRoundsBy` into a generated model, which needs coordinated generator scope.  No row
status is changed by this file.
-/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Schedule

section Rounds

variable {ι : Type*}

/-- One **canonical round** from `s` to `u` ([Briones2023Asynchronous] p. 4), as a block: `u > s`
and every particle enabled at `s` either is activated (completes an atomic action) at some step
`r ∈ [s, u)` or is disabled at some time `r ∈ (s, u]`. -/
def CanonicalEpoch (En : ℕ → ι → Prop) (σ : RoundSchedule ι) (s u : ℕ) : Prop :=
  s < u ∧ ∀ i, En s i →
    (∃ r, s ≤ r ∧ r < u ∧ i ∈ σ r) ∨ (∃ r, s < r ∧ r ≤ u ∧ ¬ En r i)

/-- The round started at `s` **completes at** `u`: `u` is the earliest time ending a canonical
round from `s`. -/
def CanonicalRoundEnd (En : ℕ → ι → Prop) (σ : RoundSchedule ι) (s u : ℕ) : Prop :=
  CanonicalEpoch En σ s u ∧ ∀ v, v < u → ¬ CanonicalEpoch En σ s v

/-- `CanonicalRoundStart En σ m s t`: starting at `s`, the `m`-th canonical round starts at `t`
(the times `t_0 = s, t_1, …` of [Briones2023Asynchronous] p. 4). -/
def CanonicalRoundStart (En : ℕ → ι → Prop) (σ : RoundSchedule ι) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => t = s
  | m + 1, s, t => ∃ u, CanonicalRoundEnd En σ s u ∧ CanonicalRoundStart En σ m u t

/-- `m` canonical rounds are complete by time `T`. -/
def CanonicalRoundsBy (En : ℕ → ι → Prop) (σ : RoundSchedule ι) (m T : ℕ) : Prop :=
  ∃ t, t ≤ T ∧ CanonicalRoundStart En σ m 0 t

/-- A canonical round that has completed by `u` has an earliest end, at most `u`. -/
theorem exists_canonicalRoundEnd {En : ℕ → ι → Prop} {σ : RoundSchedule ι} {s u : ℕ}
    (h : CanonicalEpoch En σ s u) : ∃ u', u' ≤ u ∧ CanonicalRoundEnd En σ s u' := by
  classical
  have hex : ∃ v, CanonicalEpoch En σ s v := ⟨u, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun v hv => ?_⟩
  exact Nat.find_min hex hv

/-- The round starts are unique: the canonical rounds are determined by `En` and `σ`. -/
theorem canonicalRoundStart_unique {En : ℕ → ι → Prop} {σ : RoundSchedule ι} :
    ∀ (m s t t' : ℕ), CanonicalRoundStart En σ m s t → CanonicalRoundStart En σ m s t' → t = t'
  | 0, s, t, t', h, h' => by
      simp only [CanonicalRoundStart] at h h'
      rw [h, h']
  | m + 1, s, t, t', h, h' => by
      simp only [CanonicalRoundStart] at h h'
      obtain ⟨u, hu, hr⟩ := h
      obtain ⟨u', hu', hr'⟩ := h'
      have huu : u = u' := by
        rcases lt_trichotomy u u' with hlt | heq | hgt
        · exact absurd hu.1 (hu'.2 u hlt)
        · exact heq
        · exact absurd hu'.1 (hu.2 u' hgt)
      subst huu
      exact canonicalRoundStart_unique m u t t' hr hr'

end Rounds

section Comparison

variable {n : ℕ}

/-- A `MatterEpoch` from `s` to `u` is a canonical round from any earlier `s'` to `u`, whatever
the enabledness: every particle (enabled or not) is activated in `[s, u) ⊆ [s', u)`. -/
theorem canonicalEpoch_of_matterEpoch (hn : 0 < n) (En : ℕ → Fin n → Prop)
    {σ : RoundSchedule (Fin n)} {s s' u : ℕ} (h : MatterEpoch σ s u) (hs : s' ≤ s) :
    CanonicalEpoch En σ s' u := by
  obtain ⟨r0, hr0s, hr0u, -⟩ := h.2 ⟨0, hn⟩
  refine ⟨lt_of_le_of_lt (le_trans hs hr0s) hr0u, fun i _ => Or.inl ?_⟩
  obtain ⟨r, hrs, hru, hri⟩ := h.2 i
  exact ⟨r, le_trans hs hrs, hru, hri⟩

/-- Greedy form of `canonicalRoundsBy_of_matterEpochs`. -/
theorem canonicalRoundStart_of_matterEpochs (hn : 0 < n) (En : ℕ → Fin n → Prop)
    (σ : RoundSchedule (Fin n)) :
    ∀ (m s s' T : ℕ), MatterEpochs σ m s T → s' ≤ s →
      ∃ t, t ≤ T ∧ CanonicalRoundStart En σ m s' t
  | 0, s, s', T, h, hs => by
      simp only [MatterEpochs] at h
      exact ⟨s', le_trans hs h, by simp only [CanonicalRoundStart]⟩
  | m + 1, s, s', T, h, hs => by
      simp only [MatterEpochs] at h
      obtain ⟨u, hu, hrest⟩ := h
      obtain ⟨u', hu'u, hend⟩ :=
        exists_canonicalRoundEnd (canonicalEpoch_of_matterEpoch hn En hu hs)
      obtain ⟨t, htT, ht⟩ :=
        canonicalRoundStart_of_matterEpochs hn En σ m u u' T hrest hu'u
      refine ⟨t, htT, ?_⟩
      simp only [CanonicalRoundStart]
      exact ⟨u', hend, ht⟩

/-- **Canonical rounds are never longer than matter epochs**: whatever the enabledness, if `m`
`MatterEpoch`s are complete by `T`, then `m` canonical rounds are complete by `T`. -/
theorem canonicalRoundsBy_of_matterEpochs (hn : 0 < n) (En : ℕ → Fin n → Prop)
    {σ : RoundSchedule (Fin n)} {m T : ℕ} (h : MatterEpochs σ m 0 T) :
    CanonicalRoundsBy En σ m T :=
  canonicalRoundStart_of_matterEpochs hn En σ m 0 0 T h le_rfl

/-- On the classic subcase (every particle enabled at every time) a canonical round is a
`MatterEpoch`. -/
theorem matterEpoch_of_canonicalEpoch {En : ℕ → Fin n → Prop} (hEn : ∀ r i, En r i)
    {σ : RoundSchedule (Fin n)} {s u : ℕ} (h : CanonicalEpoch En σ s u) : MatterEpoch σ s u := by
  refine ⟨h.1.le, fun i => ?_⟩
  rcases h.2 i (hEn s i) with h1 | ⟨r, -, -, hr⟩
  · exact h1
  · exact absurd (hEn r i) hr

/-- On the classic subcase (`hEn`: every particle enabled at every time), if the `m`-th canonical round starting from `s` starts at `t`, then `m` `MatterEpoch`s lead from `s` to `t`. Proved by induction on `m`, using `matterEpoch_of_canonicalEpoch` for each round. -/
theorem matterEpochs_of_canonicalRoundStart {En : ℕ → Fin n → Prop} (hEn : ∀ r i, En r i)
    {σ : RoundSchedule (Fin n)} :
    ∀ (m s t : ℕ), CanonicalRoundStart En σ m s t → MatterEpochs σ m s t
  | 0, s, t, h => by
      simp only [CanonicalRoundStart] at h
      simp only [MatterEpochs]
      exact le_of_eq h.symm
  | m + 1, s, t, h => by
      simp only [CanonicalRoundStart] at h
      obtain ⟨u, hu, hr⟩ := h
      simp only [MatterEpochs]
      exact ⟨u, matterEpoch_of_canonicalEpoch hEn hu.1,
        matterEpochs_of_canonicalRoundStart hEn m u t hr⟩

/-- `m` epochs ending by `t` are `m` epochs ending by any later `T` (the last one is extended). -/
theorem matterEpochs_mono {σ : RoundSchedule (Fin n)} :
    ∀ (m s t T : ℕ), MatterEpochs σ m s t → t ≤ T → MatterEpochs σ m s T
  | 0, s, t, T, h, hT => by
      simp only [MatterEpochs] at h ⊢
      exact le_trans h hT
  | m + 1, s, t, T, h, hT => by
      simp only [MatterEpochs] at h ⊢
      obtain ⟨u, hu, hr⟩ := h
      exact ⟨u, hu, matterEpochs_mono m u t T hr hT⟩

/-- **The older reading is recovered on its subcase**: when every particle is enabled at every
time (the classic amoebot model, [Gastineau2019Leader] p. 5), `m` `MatterEpoch`s are complete by
`T` exactly when `m` canonical rounds are. -/
theorem matterEpochs_iff_canonicalRoundsBy (hn : 0 < n) {En : ℕ → Fin n → Prop}
    (hEn : ∀ r i, En r i) {σ : RoundSchedule (Fin n)} {m T : ℕ} :
    MatterEpochs σ m 0 T ↔ CanonicalRoundsBy En σ m T := by
  refine ⟨canonicalRoundsBy_of_matterEpochs hn En, ?_⟩
  rintro ⟨t, htT, ht⟩
  exact matterEpochs_mono m 0 t T (matterEpochs_of_canonicalRoundStart hEn m 0 t ht) htT

end Comparison

section Engine

variable {ι : Type*} {S : Type*} {sys : System ι} {alg : Algorithm sys S}

/-- A particle is **enabled** at step `t` of an engine execution when an activation of it (under
some choice of the adversary) would change its position, colour or internal state. -/
def EngineEnabled (e : Execution sys alg) (t : ℕ) (i : ι) : Prop :=
  ∃ a : sys.Adv, step sys alg {i} a (e.conf t) i ≠ e.conf t i

/-- A **disabled** particle is unchanged by the next step, whether it is activated or not. -/
theorem conf_succ_of_not_engineEnabled (e : Execution sys alg) {t : ℕ} {i : ι}
    (h : ¬ EngineEnabled e t i) : e.conf (t + 1) i = e.conf t i := by
  rw [e.step_eq t]
  by_cases hi : i ∈ e.sched t
  · have h1 : step sys alg (e.sched t) (e.adv t) (e.conf t) i =
        step sys alg {i} (e.adv t) (e.conf t) i := by
      simp only [step, hi, Set.mem_singleton_iff, ite_true]
    rw [h1]
    by_contra hne
    exact h ⟨e.adv t, hne⟩
  · exact step_inactive sys alg (e.sched t) (e.adv t) (e.conf t) hi

end Engine

section Separation

/-- The algorithm of the separating execution: an activation sets the state to `false` and the
particle stays. -/
def switchOff : Algorithm (amoebaSystem (Fin 2)) Bool where
  init := false
  initLight := ()
  compute := fun _ _ => (false, (), AmpAction.stay)

/-- The initial configuration: particle `0` in state `true`, particle `1` in state `false`. -/
def separationConf (pos : Fin 2 → Amp) : Configuration (amoebaSystem (Fin 2)) Bool :=
  fun i => ((pos i, ()), decide (i = 0))

/-- The schedule: particle `0` alone at every step. -/
def separationSched : RoundSchedule (Fin 2) := fun _ => {0}

/-- The separating execution, from any positions and any adversary choices. -/
noncomputable def separationExec (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation) :
    Execution (amoebaSystem (Fin 2)) switchOff :=
  execOf switchOff separationSched adv (separationConf pos)

/-- Closed form of the separating execution: at every time `t` particle `i` sits at `pos i` with trivial colour, and its state is `true` exactly when `i = 0` and `t = 0` (a single activation of particle `0` switches it off, and particle `1` starts at `false`). -/
theorem separationExec_conf (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation) :
    ∀ t, (separationExec pos adv).conf t = fun i => ((pos i, ()), decide (i = 0 ∧ t = 0))
  | 0 => by
      funext i
      simp [separationExec, execOf, execConf, separationConf]
  | t + 1 => by
      rw [(separationExec pos adv).step_eq t, separationExec_conf pos adv t]
      funext i
      fin_cases i <;> simp [step, separationExec, execOf, separationSched, switchOff, moveFrom]

/-- In the separating execution, activating the single particle `i` alone under any adversary choice `a` at any time `t` yields the configuration entry `((pos i, ()), false)`: the particle stays at `pos i` and its state becomes `false`. -/
theorem separation_step (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation)
    (a : Fin 2 → LocalOrientation) (t : ℕ) (i : Fin 2) :
    step (amoebaSystem (Fin 2)) switchOff {i} a ((separationExec pos adv).conf t) i =
      ((pos i, ()), false) := by
  rw [separationExec_conf]
  simp [step, switchOff, moveFrom]

/-- In the separating execution only particle `0`, at time `0`, is enabled. -/
theorem separation_engineEnabled_iff (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation)
    (t : ℕ) (i : Fin 2) : EngineEnabled (separationExec pos adv) t i ↔ (i = 0 ∧ t = 0) := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra h
    apply ha
    rw [separation_step, separationExec_conf]
    simp only [h, decide_false]
  · rintro ⟨rfl, rfl⟩
    refine ⟨adv 0, ?_⟩
    rw [separation_step, separationExec_conf]
    simp

/-- In the separating execution, for every start time `s` the canonical round starting at `s` completes at `s + 1` (with respect to `EngineEnabled`): the only possibly enabled particle, `0`, is activated at step `s`, and no earlier time ends a round. -/
theorem separation_roundEnd (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation) (s : ℕ) :
    CanonicalRoundEnd (EngineEnabled (separationExec pos adv)) separationSched s (s + 1) := by
  refine ⟨⟨Nat.lt_succ_self s, fun i hi => Or.inl ⟨s, le_rfl, Nat.lt_succ_self s, ?_⟩⟩,
    fun v hv hc => ?_⟩
  · rw [separation_engineEnabled_iff] at hi
    rw [hi.1]
    exact Set.mem_singleton 0
  · exact absurd hc.1 (by omega)

/-- In the separating execution, the `m`-th canonical round starting from any time `s` starts at `s + m`: each round lasts exactly one step. Proved by induction on `m` using `separation_roundEnd`. -/
theorem separation_roundStart (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation) :
    ∀ m s, CanonicalRoundStart (EngineEnabled (separationExec pos adv)) separationSched m s (s + m)
  | 0, s => by simp only [CanonicalRoundStart, Nat.add_zero]
  | m + 1, s => by
      simp only [CanonicalRoundStart]
      have h := separation_roundStart pos adv m (s + 1)
      rw [show s + 1 + m = s + (m + 1) by omega] at h
      exact ⟨s + 1, separation_roundEnd pos adv s, h⟩

/-- **Separation, canonical side**: in the separating execution `m` canonical rounds are complete
at time `m`. -/
theorem separation_canonicalRoundsBy (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation)
    (m : ℕ) :
    CanonicalRoundsBy (EngineEnabled (separationExec pos adv))
      (separationExec pos adv).sched m m := by
  refine ⟨m, le_rfl, ?_⟩
  have h := separation_roundStart pos adv m 0
  rwa [Nat.zero_add] at h

/-- **Separation, matter side**: in the separating execution no `MatterEpoch` from `0` ever ends,
so no positive number of `MatterEpochs` is complete at any time. -/
theorem separation_not_matterEpochs (pos : Fin 2 → Amp) (adv : ℕ → Fin 2 → LocalOrientation)
    (m T : ℕ) : ¬ MatterEpochs (separationExec pos adv).sched (m + 1) 0 T := by
  intro h
  simp only [MatterEpochs] at h
  obtain ⟨u, hu, -⟩ := h
  obtain ⟨r, -, -, hr⟩ := hu.2 1
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hr
  rw [Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

end Separation

end MobilityMatters.Assemble.Matter
