module

public import MobilityMatters.Theorems.RendezvousSSync

@[expose] public section

/-!
# Two robots under SSYNC

Survey variant `gathering/two-ssync`: point robots, deterministic and oblivious, anonymous,
transparent with unlimited visibility, no multiplicity detection, no common frame, no faults,
non-rigid movement, and a fair SSYNC scheduler. Gathering means that the robots meet and stay
together. The generated model is `Survey.Gathering.Models.model_two_ssync`
(`Compose.compose axes_two_ssync goal_two_ssync parts_two_ssync`).

The local source `Flocchini2016Constant.pdf` is the arXiv:1306.1956v1 version of
8 June 2013. Its background (§1.1, p. 2) recalls that oblivious robots cannot rendezvous
in SSYNC and cites Suzuki–Yamashita (1999). Their theorem is formalised in
`MobilityMatters.Theorems.RendezvousSSync`; the generated-model bridge in
`MobilityMatters.Survey.Gathering.Bridge.not_solves` proves the lower bound in the survey's
more general model (unlimited visibility, no multiplicity detection, non-rigid movement).

| Source (statement, paper, page) | Lean name | Status |
|---|---|---|
| SSYNC impossibility for two oblivious robots; Suzuki–Yamashita 1999, Thm. 3.1 | `Theorems.no_gathering_ssync` | Existing PROVED result in its fixed-frame, rigid submodel; the survey's generated-model bridge is in `Survey.Gathering.Bridge.not_solves` |
| Elementary midpoint derivation (background: Flocchini et al., §1.1, p. 2) | `midpoint_fsync_gathers_permanently` | PROVED in the existing point-motion model, for every start and fixed linear-isometry frames (common unit, rigid moves) |
| Elementary alternating-scheduler derivation | `midpoint_alternating_never_gathers` | PROVED in the existing point-motion model, for every distinct start and fixed linear-isometry frames (common unit, rigid moves) |

The midpoint protocol is a real solvability witness under the FSYNC scheduler restriction,
not a solution of the generated `model_two_ssync`: that model quantifies over all fair SSYNC schedules, and
the alternating-singleton theorem below proves that midpoint moves need not meet in finite time.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (c), a result in its own model. The theorems here are about `Theorems.RendezvousSSync` (two robots, fixed linear-isometry frames, rigid moves, a given schedule), not about the generated `model_two_ssync`. Record `gathering/two-ssync/lower_bound/Flocchini2016Constant` (`Claims.gathering.obligation_lb_Flocchini2016Constant_two_ssync_0`) is proved independently of this file, by `Survey.Gathering.Proofs.obligation_lb_Flocchini2016Constant_two_ssync_0_discharged` through `Survey.Gathering.Bridge.not_solves`. No generated row states the FSYNC midpoint result, so no bridge is needed. This module is reached only through `MidpointSchedules` and `MidpointLimits`, which the library root does not import; it is allowlisted in `scripts/unreachable_allowlist.txt`.
-/

namespace MobilityMatters.Variants.Gathering.TwoSsync

open MobilityMatters.Schedule Classical

/-! ## Midpoint protocol in the existing point-motion model -/

/-- The oblivious midpoint rule, expressed in the robot's local coordinates. -/
noncomputable def midpointAlgo : Theorems.Algorithm := fun v => (1 / 2 : ℝ) • v

/-- The point halfway from `p` to `q`. -/
noncomputable def midpoint (p q : Theorems.P) : Theorems.P := p + (1 / 2 : ℝ) • (q - p)

/-- A fixed linear isometry and its inverse preserve the relative move prescribed by
`midpointAlgo`. -/
theorem midpoint_move (L : Theorems.Frames) (i : Fin 2) (v : Theorems.P) :
    (L i).symm (midpointAlgo (L i v)) = (1 / 2 : ℝ) • v := by
  simp [midpointAlgo, map_smul]

/-- One midpoint step sends an active robot to the midpoint of the two current positions. -/
theorem midpoint_step_position (L : Theorems.Frames) (act : Set (Fin 2))
    (c : Fin 2 → Theorems.P) (i : Fin 2) :
    Theorems.step midpointAlgo L act c i =
      if i ∈ act then midpoint (c i) (c (Theorems.other i)) else c i := by
  classical
  unfold Theorems.step
  by_cases hi : i ∈ act
  · simp only [hi, ↓reduceIte, midpoint_move, midpoint]
  · simp [hi]

/-- With FSYNC, the first midpoint round gathers the robots, irrespective of their fixed
linear isometry frames. -/
theorem midpoint_fsync_first_round (L : Theorems.Frames) (c : Fin 2 → Theorems.P) :
    Theorems.step midpointAlgo L Set.univ c 0 =
      Theorems.step midpointAlgo L Set.univ c 1 := by
  rw [midpoint_step_position, midpoint_step_position]
  simp only [Set.mem_univ, ↓reduceIte, midpoint, Theorems.other]
  norm_num
  module

/-- A gathered configuration is fixed by every midpoint step, even if only one robot is
active. -/
theorem midpoint_stays (L : Theorems.Frames) (act : Set (Fin 2))
    (c : Fin 2 → Theorems.P) (h : c 0 = c 1) (i : Fin 2) :
    Theorems.step midpointAlgo L act c i = c i := by
  classical
  rw [midpoint_step_position]
  by_cases hi : i ∈ act
  · have hother : c (Theorems.other i) = c i := by
      fin_cases i <;> simp [Theorems.other, h]
    simp [hi, midpoint, hother]
  · simp [hi]

/-- Every FSYNC execution of the midpoint algorithm gathers at round one and stays gathered
forever. This is a scheduler-restricted positive result, not a result for SSYNC. -/
theorem midpoint_fsync_gathers_permanently (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (hσ : IsFSync σ) (c₀ : Fin 2 → Theorems.P) :
    ∀ t, 1 ≤ t →
      Theorems.run midpointAlgo L σ c₀ t 0 = Theorems.run midpointAlgo L σ c₀ t 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst t
        simpa [Theorems.run, hσ 0] using midpoint_fsync_first_round L c₀
      · have htpos : 1 ≤ t := by omega
        have hprev := ih htpos
        exact (midpoint_stays L (σ t) (Theorems.run midpointAlgo L σ c₀ t) hprev 0).trans
          (hprev.trans
            (midpoint_stays L (σ t) (Theorems.run midpointAlgo L σ c₀ t) hprev 1).symm)

/-- From round one onward, each robot remains at its round-one position. -/
theorem midpoint_fsync_position_fixed (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (hσ : IsFSync σ) (c₀ : Fin 2 → Theorems.P)
    (t : ℕ) (i : Fin 2) :
    Theorems.run midpointAlgo L σ c₀ (t + 1) i =
      Theorems.run midpointAlgo L σ c₀ 1 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hg := midpoint_fsync_gathers_permanently L σ hσ c₀ (t + 1) (by omega)
      exact (midpoint_stays L (σ (t + 1))
        (Theorems.run midpointAlgo L σ c₀ (t + 1)) hg i).trans ih

/-- The fair alternating-singleton SSYNC schedule. -/
def alternatingSingleton : RoundSchedule (Fin 2) :=
  fun t => if Even t then {0} else {1}

/-- The alternating-singleton schedule activates exactly one robot each round and is fair. -/
theorem alternatingSingleton_isSequential : IsSequential alternatingSingleton := by
  classical
  refine ⟨?_, ?_⟩
  · intro t
    by_cases h : Even t <;> simp [alternatingSingleton, h]
  · intro a t
    fin_cases a
    · exact ⟨2 * t, by omega, by simp [alternatingSingleton]⟩
    · exact ⟨2 * t + 1, by omega, by simp [alternatingSingleton]⟩

/-- Under either singleton activation, the gap between the two robots is halved. -/
theorem midpoint_gap_half (L : Theorems.Frames) (c : Fin 2 → Theorems.P)
    (a : Fin 2) :
    Theorems.gap (Theorems.step midpointAlgo L {a} c) =
      (1 / 2 : ℝ) • Theorems.gap c := by
  classical
  fin_cases a
  · unfold Theorems.gap
    rw [midpoint_step_position, midpoint_step_position]
    norm_num [midpoint, Theorems.other]
    module
  · unfold Theorems.gap
    rw [midpoint_step_position, midpoint_step_position]
    norm_num [midpoint, Theorems.other]
    module

/-- Under the fair alternating-singleton SSYNC schedule, the gap after `t` rounds is
`(1/2)^t` times the initial gap. -/
theorem midpoint_alternating_gap (L : Theorems.Frames) (c₀ : Fin 2 → Theorems.P) (t : ℕ) :
    Theorems.gap (Theorems.run midpointAlgo L alternatingSingleton c₀ t) =
      (1 / 2 : ℝ) ^ t • Theorems.gap c₀ := by
  induction t with
  | zero => simp [Theorems.run, Theorems.gap]
  | succ t ih =>
      rw [Theorems.run]
      classical
      by_cases he : Even t
      · simp only [alternatingSingleton, he, ↓reduceIte]
        rw [midpoint_gap_half L _ 0]
        rw [ih, smul_smul, pow_succ]
        congr 1
        ring
      · simp only [alternatingSingleton, he, ↓reduceIte]
        rw [midpoint_gap_half L _ 1]
        rw [ih, smul_smul, pow_succ]
        congr 1
        ring

/-- For every distinct start and every fixed pair of linear isometry frames, the midpoint
algorithm never gathers under the fair alternating-singleton SSYNC schedule. -/
theorem midpoint_alternating_never_gathers (L : Theorems.Frames)
    (c₀ : Fin 2 → Theorems.P) (h₀ : c₀ 0 ≠ c₀ 1) :
    ∀ t, Theorems.run midpointAlgo L alternatingSingleton c₀ t 0 ≠
      Theorems.run midpointAlgo L alternatingSingleton c₀ t 1 := by
  intro t heq
  have hgap := midpoint_alternating_gap L c₀ t
  have hzero : Theorems.gap (Theorems.run midpointAlgo L alternatingSingleton c₀ t) = 0 := by
    simp [Theorems.gap, heq]
  rw [hgap] at hzero
  have hscalar : (1 / 2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  have hstart : Theorems.gap c₀ ≠ 0 := by
    intro h
    apply h₀
    have h' := sub_eq_zero.mp h
    exact h'.symm
  rcases smul_eq_zero.mp hzero with hs | hg
  · exact hscalar hs
  · exact hstart hg

end MobilityMatters.Variants.Gathering.TwoSsync
