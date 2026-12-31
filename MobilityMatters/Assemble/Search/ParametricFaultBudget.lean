module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Survey.Evacuation.Models.DiskByzantineWireless
public import MobilityMatters.Survey.Evacuation.Models.DiskByzantineF2f

@[expose] public section

/-!
# Search: the fault budget as an instance parameter (hub task 792, engine finding SE-budget)

**Deviation declared** (hub task 219 D2, ruling 19 Nov 2026; approved contract of task 792,
ruling 8 Dec 2026). In the generated models the fault budget is a per-variant constant
(`Parts.budget`, `SearchAxes.faultsBudget := 1` for `disk_byzantine_wireless` and
`disk_byzantine_f2f`, `Compose.WellFormed` conjunct `w.faulty.card ≤ P.budget`,
`Compose.lean` l. 85-87). The sources quantify over the budget: [Behrouz2025Byzantine] §1.1 p. 2
and §2 p. 4: `n > 1`, `2f < n`, `n` and `f` known, exactly `f` faulty robots, any boundary exit.
This leaf module gives the source reading without touching `Compose.lean` or a generated model:

* `withBudget P f`: the parts with the budget set to `f`; `withBudget_self` (the update at the
  variant's own budget is the identity) and `assemble_withBudget_self`;
* `packedModel asm P`: worlds and algorithms tagged with the public budget `f`
  (`Σ f, {w // WellFormed (withBudget P f) w}`, `Σ f, {alg // Admissible (withBudget P f) alg}`);
  an algorithm is chosen for its tag before the hidden exit and the faulty set; `admits`, `goal`
  and `Solves` require equal tags (and equal teams); every communication comparison
  (`Compose.CommOk`) stays inside one fiber and is the old one;
* the **legacy at-most fiber** `withBudget P f` (inclusive of every old world: empty and
  out-of-range fault sets) and the **exact-count source fiber** `sourceParts P f`, whose domain
  condition adds `SourceWorld f w`: `w.faulty.card = f`, every faulty index `< w.k`, `1 < w.k` and
  `2 * f < w.k`. Only `Domain.Meaning.ok` changes (`sourceDomain_exitOn`,
  `sourceDomain_speedRange`, `sourceDomain_flags`); task, `solves` (goal with its deadline) and
  measure of both disk variants are unchanged (`wireless_source_*`, `f2f_source_*`, `rfl`).

The configured budget and the actual faulty count have distinct roles
(`faultFree_legacy_not_source`). The f = 0 reading of [Behrouz2025Byzantine] Thm 1: the
disputed-count range `2 ≤ j ≤ f + 1` is empty, so the `max` term needs its own (no-dispute) reading;
no row at f = 0 is stated here.

| item | Lean name | status |
|---|---|---|
| f-recovery at the variant budget | `withBudget_self`, `assemble_withBudget_self` | PROVED |
| generated f = 1 models recovered (World, Algo, admits, goal, score) | `wireless_fiber_one`, `f2f_fiber_one` | PROVED (`rfl`) |
| source fiber ⊆ legacy fiber; legacy-admissible ⇒ source-admissible | `wellFormed_source_iff`, `wellFormed_legacy_of_source`, `admissible_source_of_legacy`, `source_one_to_legacy` | PROVED |
| separating execution (k = 5, exit `(1,0)`, faulty `{0,1}` silent, paths `clamp(t)·e`): admitted at f = 2 (source fiber, both communications), honest robots at the exit by `T = 1` | `wellFormed_wireless_two`, `wellFormed_f2f_two`, `admissible_wireless_two`, `admissible_f2f_two`, `solves_wireless_two`, `solves_f2f_two`, `packedWireless_solves` | PROVED |
| same world rejected by both generated f = 1 models (`2 ≤ 1` false) | `not_wellFormed_wireless_one`, `not_wellFormed_f2f_one` | PROVED |

The witness tests model admission only; it does not claim a strategy solving every exit.

**Rows (unchanged, none booked or restated here).** [Behrouz2025Byzantine] Thm 1 pp. 8-9
(wireless, `1 + (f+1)·2π/n + max(G_e(k*), H_e(k*))`, row 9) and Thm 2 pp. 10-12 (F2F,
`3 + (f+1)·2π/n + max_{2≤j≤n} 2(j−1) sin(((f−j+2)/(j−1))·π/n)`, row 11): WITHHELD
(NOT STATED). [Leonardos2023Symmetric] Thm 4 p. 7 and Thm 7 p. 14 (f = 2): WITHHELD.
Row 10 ([Leonardos2023Symmetric] Thm 3 p. 4) stays STATED ONLY; row 12 (Thm 6 p. 12) stays
PROVED for the existing message-only adversary (SE-fault-motion). The `CertifiedSearch` adapter
of `disk_search_byzantine` (budget captured as 1) is a separate follow-up; SE-fault-motion and
SE-f2f-hop remain separate deviations. Wiring into a generated model is 2b scope (patch text only).
-/

namespace MobilityMatters.Assemble.Search.ParametricFaultBudget

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Survey.Evacuation.Models
open Classical

/-! ## The budget as an instance parameter -/

/-- The parts of a variant with the fault budget set to `f`. -/
def withBudget (P : Parts) (f : ℕ) : Parts := { P with budget := f }

/-- **Legacy fiber identity**: setting the budget to the variant's own budget is the identity. -/
theorem withBudget_self (P : Parts) : withBudget P P.budget = P := by
  cases P; rfl

/-- The **source class** of worlds at the public budget `f` ([Behrouz2025Byzantine] §1.1 p. 2,
§2 p. 4): exactly `f` faulty robots, every faulty index a robot of the team, `n > 1` and
`2f < n` (`n = w.k`). -/
def SourceWorld (f : ℕ) (w : SearchInstance) : Prop :=
  w.faulty.card = f ∧ (∀ i ∈ w.faulty, i < w.k) ∧ 1 < w.k ∧ 2 * f < w.k

/-- The domain with the source class added to its domain condition. -/
def sourceDomain (D : Family.Domain.Meaning) (f : ℕ) : Family.Domain.Meaning :=
  { D with ok := fun w => D.ok w ∧ SourceWorld f w }

/-- The parts of the **exact-count source fiber** at the budget `f`. -/
def sourceParts (P : Parts) (f : ℕ) : Parts :=
  { withBudget P f with domain := sourceDomain P.domain f }

theorem sourceDomain_exitOn (D : Family.Domain.Meaning) (f : ℕ) :
    (sourceDomain D f).exitOn = D.exitOn := rfl
theorem sourceDomain_speedRange (D : Family.Domain.Meaning) (f : ℕ) :
    (sourceDomain D f).speedRange = D.speedRange := rfl
theorem sourceDomain_flags (D : Family.Domain.Meaning) (f : ℕ) :
    (sourceDomain D f).line = D.line ∧ (sourceDomain D f).rays = D.rays ∧
      (sourceDomain D f).boundaryStart = D.boundaryStart ∧
      (sourceDomain D f).closedFence = D.closedFence := ⟨rfl, rfl, rfl, rfl⟩

/-- The well-formed worlds of the source fiber are the legacy ones of the source class. -/
theorem wellFormed_source_iff (P : Parts) (f : ℕ) (w : SearchInstance) :
    WellFormed (sourceParts P f) w ↔ WellFormed (withBudget P f) w ∧ SourceWorld f w := by
  constructor
  · rintro ⟨h1, h2, ⟨h3, hs⟩, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hs⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hs⟩
    exact ⟨h1, h2, (show P.domain.ok w ∧ SourceWorld f w from ⟨h3, hs⟩), h4, h5, h6, h7, h8⟩

theorem wellFormed_legacy_of_source {P : Parts} {f : ℕ} {w : SearchInstance}
    (h : WellFormed (sourceParts P f) w) : WellFormed (withBudget P f) w :=
  ((wellFormed_source_iff P f w).mp h).1

theorem admissible_source_of_legacy {P : Parts} {f : ℕ} {alg : SearchStrategy}
    (h : Admissible (withBudget P f) alg) : Admissible (sourceParts P f) alg := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, fun w hw => h2 w (wellFormed_legacy_of_source hw),
    fun w hw => h3 w (wellFormed_legacy_of_source hw),
    fun w hw => h4 w (wellFormed_legacy_of_source hw),
    fun w w' hw hw' => h5 w w' (wellFormed_legacy_of_source hw) (wellFormed_legacy_of_source hw'),
    fun w hw => h6 w (wellFormed_legacy_of_source hw), h7, h8⟩

/-! ## The packed model -/

/-- The **packed model**: worlds and algorithms tagged with the public budget `f`; an algorithm
is admitted, solves and meets the goal only on worlds of its own tag. -/
noncomputable def packedModel (asm : Assumptions) (P : Parts) : Model where
  assumptions := asm
  World := Σ f : ℕ, { w : SearchInstance // WellFormed (withBudget P f) w }
  Algo := Σ f : ℕ, { alg : SearchStrategy // Admissible (withBudget P f) alg }
  goal alg w := alg.1 = w.1 ∧ alg.2.1.k = w.2.1.k ∧ (withBudget P w.1).readings.task alg.2.1 w.2.1
  Solves alg w := alg.1 = w.1 ∧ (withBudget P w.1).readings.solves alg.2.1 w.2.1
  team w := w.2.1.k
  size w := w.2.1.exits.card
  edges _ := 0
  degree _ := 2
  agents alg := alg.2.1.k
  colours _ := 0
  bits _ _ := 0
  time alg w := Nat.ceil ((withBudget P w.1).readings.measure alg.2.1 w.2.1)
  cost alg w := alg.2.1.dist.expect fun _ => (withBudget P w.1).readings.measure alg.2.1 w.2.1
  admits alg w := alg.1 = w.1 ∧ w.2.1.k = alg.2.1.k
  realParam p w := searchParam p w.2.1

theorem assemble_withBudget_self (axes : SearchAxes) (goal : SearchGoal) (P : Parts) :
    assemble axes goal (withBudget P P.budget) = assemble axes goal P := by
  rw [withBudget_self]

theorem wireless_fiber_one :
    assemble axes_disk_byzantine_wireless familyGoal (withBudget parts_disk_byzantine_wireless 1) =
      model_disk_byzantine_wireless := rfl

theorem f2f_fiber_one :
    assemble axes_disk_byzantine_f2f familyGoal (withBudget parts_disk_byzantine_f2f 1) =
      model_disk_byzantine_f2f := rfl

theorem wireless_source_measure (f : ℕ) :
    (sourceParts parts_disk_byzantine_wireless f).readings.measure =
      (withBudget parts_disk_byzantine_wireless f).readings.measure := rfl
theorem wireless_source_task (f : ℕ) :
    (sourceParts parts_disk_byzantine_wireless f).readings.task =
      (withBudget parts_disk_byzantine_wireless f).readings.task := rfl
theorem wireless_source_solves (f : ℕ) :
    (sourceParts parts_disk_byzantine_wireless f).readings.solves =
      (withBudget parts_disk_byzantine_wireless f).readings.solves := rfl
theorem f2f_source_measure (f : ℕ) :
    (sourceParts parts_disk_byzantine_f2f f).readings.measure =
      (withBudget parts_disk_byzantine_f2f f).readings.measure := rfl
theorem f2f_source_task (f : ℕ) :
    (sourceParts parts_disk_byzantine_f2f f).readings.task =
      (withBudget parts_disk_byzantine_f2f f).readings.task := rfl
theorem f2f_source_solves (f : ℕ) :
    (sourceParts parts_disk_byzantine_f2f f).readings.solves =
      (withBudget parts_disk_byzantine_f2f f).readings.solves := rfl

/-! ## The witness -/

noncomputable def eastExit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem norm_eastExit : ‖eastExit‖ = 1 := by
  simp [eastExit]

noncomputable def clampUnit (t : ℝ) : ℝ := max (min t 1) 0

noncomputable def silentPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) := clampUnit t • eastExit

noncomputable def twoFaultWorld : SearchInstance where
  k := 5
  carrySpeed := 1
  hidden := eastExit
  exits := {eastExit}
  domain := unitDisk
  start := 0
  fence := unitDisk
  queen := 0
  active := 0
  rays := 2
  ray := 0
  radius := 1
  len := 2 * Real.pi
  faulty := {0, 1}
  crashed := 0

noncomputable def silentStrategy : SearchStrategy where
  k := 5
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ _ _ t => silentPath t
  T := 1
  reports := fun w _ t => if silentPath t = w.hidden then some w.hidden else none

theorem card_twoFaultWorld : twoFaultWorld.faulty.card = 2 := by
  simp [twoFaultWorld]

theorem sourceWorld_two : SourceWorld 2 twoFaultWorld := by
  refine ⟨card_twoFaultWorld, ?_, ?_, ?_⟩
  · intro i hi
    simp [twoFaultWorld] at hi
    show i < 5
    omega
  · show 1 < 5; omega
  · show 2 * 2 < 5; omega

theorem wellFormed_two (P : Parts) (hrob : P.robots = Family.Robots.Any.meaning)
    (hex : P.exits = Family.Exits.One.meaning) (hdom : P.domain = Family.Domain.Disk.meaning)
    (hsp : P.speeds = Model.Speeds.Equal.meaning)
    (hgoal : P.goal = Family.Evacuation.Goal.All.meaning) :
    WellFormed (withBudget P 2) twoFaultWorld := by
  obtain ⟨c, fa, sp, al, d, ex, ro, mo, g, b⟩ := P
  simp only at hrob hex hdom hsp hgoal
  subst hrob hex hdom hsp hgoal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · show 1 ≤ 5; omega
  · show ({eastExit} : Finset (EuclideanSpace ℝ (Fin 2))).card = 1
    simp
  · refine ⟨?_, rfl, rfl, ?_⟩
    · show eastExit ∈ Metric.sphere 0 1
      simp [norm_eastExit]
    · show eastExit ∈ ({eastExit} : Finset (EuclideanSpace ℝ (Fin 2)))
      simp
  · show 0 < 5; omega
  · show 0 < 5; omega
  · show twoFaultWorld.faulty.card ≤ 2
    rw [card_twoFaultWorld]
  · intro h; cases h

theorem abs_clampUnit_sub_le {s t : ℝ} (hst : s ≤ t) : |clampUnit s - clampUnit t| ≤ t - s := by
  unfold clampUnit
  calc |max (min s 1) 0 - max (min t 1) 0| ≤ |min s 1 - min t 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |s - t| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = t - s := by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hst)]

theorem clampUnit_mem (t : ℝ) : 0 ≤ clampUnit t ∧ clampUnit t ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

theorem silentPath_zero : silentPath 0 = 0 := by
  simp [silentPath, clampUnit]

theorem silentPath_one : silentPath 1 = eastExit := by
  simp [silentPath, clampUnit]

theorem dist_silentPath (s t : ℝ) :
    dist (silentPath s) (silentPath t) = |clampUnit s - clampUnit t| := by
  rw [dist_eq_norm, silentPath, silentPath, ← sub_smul, norm_smul, Real.norm_eq_abs,
    norm_eastExit, mul_one]

theorem silentPath_mem (t : ℝ) : silentPath t ∈ unitDisk := by
  show silentPath t ∈ Metric.closedBall 0 1
  rw [mem_closedBall_zero_iff, silentPath, norm_smul, Real.norm_eq_abs, norm_eastExit, mul_one,
    abs_of_nonneg (clampUnit_mem t).1]
  exact (clampUnit_mem t).2

/-- **The silent strategy is admissible at the budget `2`** in every disk Byzantine part with the
generated axes (any communication). -/
theorem admissible_two (P : Parts) (hrob : P.robots = Family.Robots.Any.meaning)
    (hdom : P.domain = Family.Domain.Disk.meaning)
    (hsp : P.speeds = Model.Speeds.Equal.meaning)
    (hfa : P.faults = Model.Faults.Byzantine.meaning)
    (hal : P.algorithm = Model.Algorithm.Deterministic.meaning)
    (hgoal : P.goal = Family.Evacuation.Goal.All.meaning) :
    Admissible (withBudget P 2) silentStrategy := by
  obtain ⟨c, fa, sp, al, d, ex, ro, mo, g, b⟩ := P
  simp only at hrob hdom hsp hfa hal hgoal
  subst hrob hdom hsp hfa hal hgoal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ 5; omega
  · intro w hw r i
    show silentPath 0 = w.start
    rw [silentPath_zero, hw.2.2.1.2.2.1]
  · intro w _ i s t hs hst
    show dist (silentPath s) (silentPath t) ≤ 1 * (t - s)
    rw [dist_silentPath, one_mul]
    exact abs_clampUnit_sub_le hst
  · intro w hw r i t _
    show silentPath t ∈ w.domain
    rw [hw.2.2.1.2.1]
    exact silentPath_mem t
  · intro w w' _ _ _ r i s hne
    exact absurd rfl hne
  · intro w _ i _
    exact reports_reliable (γ := fun _ t => silentPath t) (fun _ _ => rfl) i
  · intro _ _ _ _ _ _
    rfl
  · intro _ _
    rfl

/-- **The separating execution**: in the world with five robots, the east exit and the two
faulty robots `{0, 1}`, every robot that is not faulty is at the exit by the claimed bound `1`. -/
theorem silent_reaches :
    ∀ i : Fin silentStrategy.k, i.val ∉ twoFaultWorld.faulty → ∃ t, 0 ≤ t ∧ t ≤ silentStrategy.T ∧
      ∃ e ∈ twoFaultWorld.exits, silentStrategy.γ twoFaultWorld silentStrategy.coins i t = e :=
  fun _ _ => ⟨1, zero_le_one, le_rfl, eastExit, Finset.mem_singleton_self _, silentPath_one⟩

theorem solves_wireless_two :
    (withBudget parts_disk_byzantine_wireless 2).readings.solves silentStrategy twoFaultWorld :=
  silent_reaches

theorem solves_f2f_two :
    (withBudget parts_disk_byzantine_f2f 2).readings.solves silentStrategy twoFaultWorld :=
  silent_reaches

theorem wellFormed_wireless_two :
    WellFormed (sourceParts parts_disk_byzantine_wireless 2) twoFaultWorld :=
  (wellFormed_source_iff _ _ _).mpr
    ⟨wellFormed_two _ rfl rfl rfl rfl rfl, sourceWorld_two⟩

theorem wellFormed_f2f_two :
    WellFormed (sourceParts parts_disk_byzantine_f2f 2) twoFaultWorld :=
  (wellFormed_source_iff _ _ _).mpr
    ⟨wellFormed_two _ rfl rfl rfl rfl rfl, sourceWorld_two⟩

theorem admissible_wireless_two : Admissible (withBudget parts_disk_byzantine_wireless 2) silentStrategy :=
  admissible_two _ rfl rfl rfl rfl rfl rfl

theorem admissible_f2f_two : Admissible (withBudget parts_disk_byzantine_f2f 2) silentStrategy :=
  admissible_two _ rfl rfl rfl rfl rfl rfl

theorem not_wellFormed_wireless_one : ¬ WellFormed parts_disk_byzantine_wireless twoFaultWorld := by
  intro h
  have h6 : twoFaultWorld.faulty.card ≤ 1 := h.2.2.2.2.2.1
  rw [card_twoFaultWorld] at h6
  omega

theorem not_wellFormed_f2f_one : ¬ WellFormed parts_disk_byzantine_f2f twoFaultWorld := by
  intro h
  have h6 : twoFaultWorld.faulty.card ≤ 1 := h.2.2.2.2.2.1
  rw [card_twoFaultWorld] at h6
  omega

/-- The world with the same data and no faulty robot: in the legacy fiber at `2`, not in the
source fiber at `2` (the configured budget and the actual faulty count differ). -/
noncomputable def faultFreeWorld : SearchInstance := { twoFaultWorld with faulty := ∅ }

theorem faultFree_legacy_not_source :
    WellFormed (withBudget parts_disk_byzantine_wireless 2) faultFreeWorld ∧
      ¬ WellFormed (sourceParts parts_disk_byzantine_wireless 2) faultFreeWorld := by
  have h := wellFormed_two parts_disk_byzantine_wireless rfl rfl rfl rfl rfl
  refine ⟨?_, fun hs => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := h
    exact ⟨h1, h2, h3, h4, h5, (show (∅ : Finset ℕ).card ≤ 2 by simp), h7, h8⟩
  · have h0 := ((wellFormed_source_iff _ _ _).mp hs).2.1
    simp [faultFreeWorld] at h0

theorem source_one_to_legacy {P : Parts} {w : SearchInstance}
    (h : WellFormed (sourceParts P P.budget) w) : WellFormed P w := by
  have h' := wellFormed_legacy_of_source h
  rwa [withBudget_self] at h'

/-- The separating pair is a world and an algorithm of the packed model at the budget `2`. -/
noncomputable def packedWirelessWorld :
    (packedModel (axesToAssumptions axes_disk_byzantine_wireless familyGoal)
      parts_disk_byzantine_wireless).World :=
  ⟨2, twoFaultWorld, wellFormed_legacy_of_source wellFormed_wireless_two⟩

noncomputable def packedWirelessAlgo :
    (packedModel (axesToAssumptions axes_disk_byzantine_wireless familyGoal)
      parts_disk_byzantine_wireless).Algo :=
  ⟨2, silentStrategy, admissible_wireless_two⟩

theorem packedWireless_solves :
    (packedModel (axesToAssumptions axes_disk_byzantine_wireless familyGoal)
      parts_disk_byzantine_wireless).Solves packedWirelessAlgo packedWirelessWorld ∧
    (packedModel (axesToAssumptions axes_disk_byzantine_wireless familyGoal)
      parts_disk_byzantine_wireless).admits packedWirelessAlgo packedWirelessWorld :=
  ⟨⟨rfl, solves_wireless_two⟩, rfl, rfl⟩

end MobilityMatters.Assemble.Search.ParametricFaultBudget
