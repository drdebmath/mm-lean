module

public import MobilityMatters.Survey.KGrouping.Models.NoCompass
public import MobilityMatters.Survey.KGrouping.Models.Assumptions.NoCompass
public import MobilityMatters.Formalization.Claims.KGrouping.NoCompass
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Variants.KGrouping.NoCompass

@[expose] public section

/-!
# k-grouping, `no-compass`: [Efrima2009Partition] Proposition 3.3 as its generated rows (hub task 135)

[Efrima2009Partition] Proposition 3.3 (p. 1366): `Partition(n, k)` is not solvable by a
deterministic algorithm in the no-compass FSYNC model for `k > 1`; the proof starts the robots at
the vertices of a regular `n`-gon, with frames such that every robot makes the same move, so the
configuration stays a regular `n`-gon (or a point) and never splits into groups.

The rows are stated over the generated model `model_no_compass`
(`Survey/KGrouping/Models/NoCompass.lean`), with the class `instances` bound as the reviewed
table `INSTANCE_CLASS` of `scripts/formalize.py` says and as the approved contract C1 of hub task
122 writes it: the start is injective and the instance, with `k` the number of points of its
pattern, is in `Survey.KGrouping.Instance.ManyGroups` (`1 < k < n`, `k ∣ n`).  With `k = n` the
statement is false (the start is already a partition: `Variants/KGrouping/NoCompass.lean`).

| source | Lean name | status |
|---|---|---|
| [Efrima2009Partition] Prop. 3.3, p. 1366, the lower bound row | `obligation_lb_Efrima2009Partition_no_compass_0_proved` (`Claims.k_grouping.obligation_lb_Efrima2009Partition_no_compass_0 model_no_compass model_no_compass_assumptions instances`) | PROVED |
| the same, the optimality row "impossible" (the same statement) | `obligation_optimal_time_no_compass_proved` (`Claims.k_grouping.obligation_optimal_time_no_compass model_no_compass model_no_compass_assumptions instances`) | PROVED |
| the class is inhabited | `instances_inhabited` (`QuestionOn.Inhabited`: the idle program, four robots on the square, two groups) | PROVED |
| the bridge to the variant engine `Variants.KGrouping.NoCompass` | `bExec_positions` (with `bridge_step`, `bExec_admitted`) | PROVED |

**The bridge** (`bExec_positions`).  For every program of the model, every frame family `F` of
the variant engine (`z ↦ P i + u i * z`, `u i ≠ 0`) and every start `Q0`, the model's FSYNC run
`bExec` -- all robots active, robot `i` given in every round the frame `cFrame` at its position
with rotation and unit those of `u i`, every move reaching its destination -- has the positions
`eC ∘ exec (inducedAlgo alg) F Q0` of the variant engine, where `eC : ℂ ≃ₗᵢ[ℝ] P` is the standard
isometry and `inducedAlgo alg` is the variant-engine algorithm that runs the model's program on
the view `own = 0`, `seen = ` the strong multiplicity view of the snapshot.  The run is admitted
by the model's readings (`bExec_admitted`).  The differences of the two engines it covers:

* **frames**: the variant engine's frames are fixed for the run and have their origin at the
  robot; the model's adversary picks a similarity at every *Look* (`frames = none`, variable
  unit), reflections included; the run uses, in every round, the frame with origin at the robot's
  current position, rotation `u i / ‖u i‖` and unit `‖u i‖` (`cFrame_toLocal`,
  `cFrame_toGlobal`), a choice of the model's adversary;
* **moves**: the variant engine's moves are rigid; the model's are non-rigid (`.nonRigid 1`), and
  the adversary may let every move reach its destination (`travel = 1`, `stopPoint_one`);
* **view**: the model's snapshot is the robot's own local position and the strong multiplicity
  view of the positions it sees (itself included), with unlimited visibility and transparent
  robots; the variant engine's view is the multiset of the local positions of all robots.  With
  the frame at the robot the own position is `0` and the seen multiset is the variant view carried
  by `eC` (`visiblePositions_unlimited`), so the model's program reads a function of the variant
  view (`inducedAlgo`); the model's program also reads the pattern (`k` copies of the origin),
  fixed in the instance;
* **state, lights**: the model is oblivious with no light (`memory = oblivious`), as the variant
  engine.

**The proof of the rows.**  `no_compass_unsolvable` is not applied verbatim: its `Solves` fixes
one `η` for every start and every frame family, while the model's goal `GoalPartition` chooses
`η` per run, and the model's `Solves` is a statement about one instance.  The rows are proved from
the two lemmas that prove it (the proof of `no_compass_unsolvable_every_eta`): `exec_sym` (with
the frames `u i = ω ^ i` every round keeps the regular `n`-gon symmetric) applied to the bridged
run, and `no_partition_sym` (a regular `n`-gon or a point has no balanced partition with proximity
`< η` and separation `> 2η`, for `1 < k < n`, `k ∣ n`), applied at a time after both thresholds
of `GoalConverging` (`not_goalPartition_sym`).  For every uniform program that admits an instance
of the class with `n` robots and `k` groups, the regular `n`-gon with the pattern of `k` points
(`ngonWorld`) is an admitted instance of the class that the program does not solve
(`not_solves_ngon`).

**Engine findings** (cited, not re-reported): frames are similarities (hub task 123); the
impossibility here needs only rotations, so it is not weakened by that reading.  Non-degeneracy
of the model (some program meets the goal on an admitted instance, outside the class: two robots,
two groups) is hub task 122's sanity fact (i)/(ii); `QuestionOn.Met` on the class itself is not
claimed.

Depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.KGrouping.NoCompassRows

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization MobilityMatters.Survey.KGrouping.Models
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Variants.KGrouping.NoCompass (Frames view exec sym ω ω_ne_zero exec_sym
  no_partition_sym sym_one_injective)

/-- The standard isometry of the complex line onto the plane of the model. -/
noncomputable def eC : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr

@[simp] theorem eC_zero_apply (z : ℂ) : eC z 0 = z.re := by simp [eC]
@[simp] theorem eC_one_apply (z : ℂ) : eC z 1 = z.im := by simp [eC]

/-- Two plane points `x` and `y` are equal when their `0`-coordinates agree (`h0`) and their `1`-coordinates agree (`h1`). -/
theorem eC_ext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- The frame at the point `eC p` that reads the global point `eC z` as `eC ((z - p) / u)`. -/
noncomputable def cFrame (p u : ℂ) (hu : u ≠ 0) : Frame where
  origin := eC p
  scale := ‖u‖⁻¹
  scale_pos := inv_pos.mpr (norm_pos_iff.mpr hu)
  R := !![u.re / ‖u‖, u.im / ‖u‖; -(u.im / ‖u‖), u.re / ‖u‖]
  orthogonal := by
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hsq]

/-- The frame `cFrame p u hu`, with `u ≠ 0`, reads the global point `eC z` as `eC ((z - p) / u)`: it subtracts the origin `p` and divides by the similarity factor `u`, whose argument is the rotation and whose modulus is the inverse scale. -/
theorem cFrame_toLocal (p u : ℂ) (hu : u ≠ 0) (z : ℂ) :
    (cFrame p u hu).toLocal (eC z) = eC ((z - p) / u) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : Complex.normSq u = ‖u‖ ^ 2 := by rw [Complex.sq_norm]
  apply eC_ext <;>
    simp [Frame.toLocal, cFrame, dotProduct, Fin.sum_univ_two, Complex.div_re,
      Complex.div_im, hsq] <;> (field_simp; try ring)

/-- The frame `cFrame p u hu`, with `u ≠ 0`, sends the local point `eC y` to the global point `eC (p + u * y)`: it multiplies by the similarity factor `u` and adds the origin `p`, inverting `cFrame_toLocal`. -/
theorem cFrame_toGlobal (p u : ℂ) (hu : u ≠ 0) (y : ℂ) :
    (cFrame p u hu).toGlobal (eC y) = eC (p + u * y) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply eC_ext <;>
    simp [Frame.toGlobal, cFrame] <;>
    field_simp <;> ring


variable {n : ℕ}

/-- The algorithm of the variant engine induced by a program of the model. -/
noncomputable def inducedAlgo (alg : PlaneAlgo axes_no_compass n) :
    MobilityMatters.Variants.KGrouping.NoCompass.Algo :=
  fun ms => eC.symm
    (alg.compute (⟨0, Multiplicity.observe .strong (ms.map eC)⟩ : View .strong)).2.2

/-- The adversary's choice in a round: frames of the variant engine at the robots, full moves. -/
noncomputable def advOf (F : Frames n) (pos : Fin n → P) : PlaneAdv n :=
  ⟨fun i => cFrame (eC.symm (pos i)) (F.u i) (F.u_ne i), fun _ => 1⟩

/-- With unlimited visibility, robot `i` in configuration `c` sees every other robot, and its visible positions are the local positions `Fr.toLocal (c j)` of all robots `j`, including `i` itself, enumerated by `Finset.univ`. -/
theorem visiblePositions_unlimited (Fr : Frame) (c : Config n) (i : Fin n) :
    visiblePositions .unlimited Fr c i = Finset.univ.val.map (fun j => Fr.toLocal (c j)) := by
  have hv : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j; simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [visiblePositions, hv, Finset.erase_val]
  conv_rhs => rw [← Multiset.cons_erase (Finset.mem_univ_val i)]
  rw [Multiset.map_cons]

/-- The *Look* and *Compute* of the model, read on its axes. -/
theorem compute_look (alg : PlaneAlgo axes_no_compass n) (st : planeState axes_no_compass.memory)
    (adv : PlaneAdv n)
    (cfg : Fin n → (PlaneAlgo.system axes_no_compass alg).Pos ×
      (PlaneAlgo.system axes_no_compass alg).Light) (i : Fin n) :
    (PlaneAlgo.algorithm axes_no_compass alg).compute st
      ((PlaneAlgo.system axes_no_compass alg).look adv cfg i) =
    alg.compute (⟨(adv.frames i).toLocal (cfg i).1, Multiplicity.observe .strong
      (visiblePositions .unlimited (adv.frames i) (fun j => (cfg j).1) i)⟩ : View .strong) := rfl

/-- The *Move* of the model, read on its axes. -/
theorem move_eq (alg : PlaneAlgo axes_no_compass n) (adv : PlaneAdv n)
    (cfg : Fin n → (PlaneAlgo.system axes_no_compass alg).Pos ×
      (PlaneAlgo.system axes_no_compass alg).Light) (i : Fin n) (a : P) :
    (PlaneAlgo.system axes_no_compass alg).move adv cfg i a =
      stopPoint (cfg i).1 ((adv.frames i).toGlobal a) (adv.travel i) 1 := rfl

/-- A move with travel fraction `1` reaches its destination `D` from `p`, whatever the bound `δ` is: `stopPoint p D 1 δ = D`. -/
theorem stopPoint_one (p D : P) (δ : ℝ) : stopPoint p D 1 δ = D := by
  unfold stopPoint; rw [dite_eq_left_iff.mpr (fun h => absurd le_rfl h)]

/-- **The bridge, one round**, on the positions: robot `i`, at `eC (Q i)`, with the frame of the
variant engine at its position, reaches `eC` of its position after one round of the variant
engine. -/
theorem bridge_core (alg : PlaneAlgo axes_no_compass n) (F : Frames n) (pos : Fin n → P)
    (Q : Fin n → ℂ) (hc : ∀ i, pos i = eC (Q i)) (i : Fin n) :
    stopPoint (pos i) (((advOf F pos).frames i).toGlobal (alg.compute
      (⟨((advOf F pos).frames i).toLocal (pos i), Multiplicity.observe .strong
        (visiblePositions .unlimited ((advOf F pos).frames i) pos i)⟩ : View .strong)).2.2) 1 1 =
      eC (MobilityMatters.Variants.KGrouping.NoCompass.step (inducedAlgo alg) F Q i) := by
  have hQ : eC.symm (pos i) = Q i := by rw [hc i]; simp
  have hfr : (advOf F pos).frames i = cFrame (Q i) (F.u i) (F.u_ne i) := by
    simp only [advOf, hQ]
  have hloc : ∀ j, (cFrame (Q i) (F.u i) (F.u_ne i)).toLocal (pos j) =
      eC ((Q j - Q i) / F.u i) := by
    intro j; rw [hc j]; exact cFrame_toLocal _ _ _ _
  have hseen : visiblePositions .unlimited (cFrame (Q i) (F.u i) (F.u_ne i)) pos i =
      (view F Q i).map eC := by
    rw [visiblePositions_unlimited]
    simp only [view, Multiset.map_map, Function.comp_def, hloc]
  have hown : (cFrame (Q i) (F.u i) (F.u_ne i)).toLocal (pos i) = 0 := by
    rw [hloc i]; simp
  have hd : eC (inducedAlgo alg (view F Q i)) = (alg.compute (⟨0, Multiplicity.observe .strong
      ((view F Q i).map eC)⟩ : View .strong)).2.2 := eC.apply_symm_apply _
  rw [stopPoint_one, hfr, hown, hseen, ← hd, cFrame_toGlobal]
  rfl

/-- One round of the bridge: if the configuration `c` has robot `i` at `eC (Q i)` for every `i` (`hc`), then one `FSYNC` step with the adversary `advOf F` (the variant engine frames at the robots and full moves) puts robot `i` at `eC` of its position after one step of the variant engine with `inducedAlgo alg`, `F` and `Q`. -/
theorem bridge_step (alg : PlaneAlgo axes_no_compass n) (F : Frames n)
    (c : Configuration (PlaneAlgo.system axes_no_compass alg) (planeState axes_no_compass.memory))
    (Q : Fin n → ℂ) (hc : ∀ i, (c i).1.1 = eC (Q i)) (i : Fin n) :
    (step (PlaneAlgo.system axes_no_compass alg) (PlaneAlgo.algorithm axes_no_compass alg)
      Set.univ (advOf F (fun j => (c j).1.1)) c i).1.1 =
      eC (MobilityMatters.Variants.KGrouping.NoCompass.step (inducedAlgo alg) F Q i) := by
  simp only [step, Set.mem_univ, ite_true]
  rw [compute_look]
  refine Eq.trans (move_eq alg _ _ i _) ?_
  exact bridge_core alg F (fun j => (c j).1.1) Q hc i

/-! ## The run of the model with the frames of the variant engine -/


/-- The configurations of the FSYNC run, with the frames `F` of the variant engine at the robots
and full moves. -/
noncomputable def bConf (alg : PlaneAlgo axes_no_compass n) (F : Frames n)
    (c0 : Configuration (PlaneAlgo.system axes_no_compass alg)
      (planeState axes_no_compass.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_no_compass alg) (planeState axes_no_compass.memory)
  | 0 => c0
  | t + 1 => step (PlaneAlgo.system axes_no_compass alg) (PlaneAlgo.algorithm axes_no_compass alg)
      Set.univ (advOf F (fun j => (bConf alg F c0 t j).1.1)) (bConf alg F c0 t)

/-- The FSYNC execution of the model with the frames `F` of the variant engine. -/
noncomputable def bExec (alg : PlaneAlgo axes_no_compass n) (F : Frames n)
    (c0 : Configuration (PlaneAlgo.system axes_no_compass alg)
      (planeState axes_no_compass.memory)) :
    Execution (PlaneAlgo.system axes_no_compass alg) (PlaneAlgo.algorithm axes_no_compass alg) where
  conf := bConf alg F c0
  sched := fun _ => Set.univ
  adv := fun t => advOf F (fun j => (bConf alg F c0 t j).1.1)
  step_eq := fun _ => rfl

/-- **The bridge lemma**: the positions of the run `bExec` are those of the variant engine's
execution `exec (inducedAlgo alg) F Q0`, carried to the plane by `eC`. -/
theorem bExec_positions (alg : PlaneAlgo axes_no_compass n) (F : Frames n)
    (c0 : Configuration (PlaneAlgo.system axes_no_compass alg) (planeState axes_no_compass.memory))
    (Q0 : Fin n → ℂ) (h0 : ∀ i, (c0 i).1.1 = eC (Q0 i)) :
    ∀ t i, ((bExec alg F c0).conf t i).1.1 = eC (exec (inducedAlgo alg) F Q0 t i) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact bridge_step alg F _ _ ih

/-- The run `bExec` is admitted by the readings of the model: FSYNC, frames in the group of
`frames = none` (with the variable unit), no faults. -/
theorem bExec_admitted (alg : PlaneAlgo axes_no_compass n) (F : Frames n)
    (c0 : Configuration (PlaneAlgo.system axes_no_compass alg)
      (planeState axes_no_compass.memory)) :
    (parts_no_compass.readings axes_no_compass goal_no_compass).sched n alg
      (bExec alg F c0).toRun ∧
    (parts_no_compass.readings axes_no_compass goal_no_compass).frames n alg
      (bExec alg F c0).toRun ∧
    (parts_no_compass.readings axes_no_compass goal_no_compass).faults n alg
      (bExec alg F c0).toRun :=
  ⟨fun _ => rfl, fun _ _ => Subgroup.mem_top _,
    Execution.noFaults _⟩

/-! ## The regular polygon never splits into groups -/

/-- A trajectory `pos` that stays a regular `n`-gon, or a point, at every time `t` (`hpos`: for some centre-radius parameter `q`, `pos t i = eC (sym n q i)` for all `i`) never satisfies `GoalPartition k (n / k)`: for `1 < k < n` with `k ∣ n` (and `n ≠ 0`), no grouping of size `n / k` can be both proximal and separated, by `no_partition_sym`. -/
theorem not_goalPartition_sym [NeZero n] {k : ℕ} (hk : 1 < k) (hkn : k < n) (hdiv : k ∣ n)
    (pos : ℕ → Config n) (hpos : ∀ t, ∃ q : ℂ, ∀ i, pos t i = eC (sym n q i)) :
    ¬ Survey.KGrouping.GoalPartition k (n / k) pos := by
  rintro ⟨η, hη, g, ⟨hsize, -⟩, hprox, T2, hsep⟩
  obtain ⟨T1, hT1⟩ := hprox η hη
  obtain ⟨q, hq⟩ := hpos (T1 + T2)
  refine no_partition_sym hk hkn hdiv hη q g
    hsize ?_ ?_
  · intro i j hij
    have := hT1 (T1 + T2) (by omega) i j hij
    rwa [hq, hq, LinearIsometryEquiv.dist_map] at this
  · intro i j hij
    have := hsep (T1 + T2) (by omega) (g i) (g j) hij i (by simp [Survey.KGrouping.group])
      j (by simp [Survey.KGrouping.group])
    rwa [hq, hq, LinearIsometryEquiv.dist_map] at this

/-! ## The instance of the adversary: the regular `n`-gon -/

/-- The regular `n`-gon, in the plane of the model. -/
noncomputable def ngonStart (n : ℕ) : Config n := fun i => eC (sym n 1 i)

/-- For `n ≠ 0`, the starting configuration `ngonStart n` is injective: the vertices `sym n 1 i` of the regular `n`-gon are distinct and `eC` is injective. -/
theorem ngonStart_injective (hn : n ≠ 0) : Function.Injective (ngonStart n) :=
  eC.injective.comp (sym_one_injective hn)

/-- Any team `Team.any` is admissible for `n` robots as soon as `2 ≤ n`. -/
theorem teamOk_any {n : ℕ} (hn : 2 ≤ n) : TeamOk Team.any n := by
  simpa [TeamOk, MobilityMatters.Problems.GatherAny] using hn

/-- The world of the adversary: `n` robots on the regular `n`-gon, `k` groups. -/
noncomputable def ngonWorld (n k : ℕ) (hn : 2 ≤ n) : model_no_compass.World :=
  ⟨⟨n, ⟨ngonStart n, Multiset.replicate k 0⟩⟩,
    ⟨teamOk_any hn, trivial, ngonStart_injective (n := n) (by omega), by simp⟩⟩

/-- The class of the rows (contract C1 of hub task 122): the start is injective and the
instance, with `k` the number of points of the pattern, has more than one group, each of at least
two robots (`Survey.KGrouping.Instance.ManyGroups`). -/
def instances (w : model_no_compass.World) : Prop :=
  ∃ h : Function.Injective w.1.2.start,
    (Survey.KGrouping.Instance.mk w.1.2.start (Multiset.card w.1.2.pattern) h).ManyGroups

/-- The frames of the adversary: robot `i` turned by `ω ^ i`. -/
noncomputable def Fω (n : ℕ) : Frames n :=
  ⟨fun i => ω n ^ (i : ℕ),
    fun _ => pow_ne_zero _ (ω_ne_zero n)⟩

/-- The uniform program `u` does not solve the adversary instance `ngonWorld n k hn2`: for `1 < k < n` with `k ∣ n` and `2 ≤ n`, the regular `n`-gon with `k` groups stays symmetric under the bridged run with frames `Fω`, so `not_goalPartition_sym` rules out the goal. -/
theorem not_solves_ngon (u : model_no_compass.Algo) [NeZero n] {k : ℕ} (hk : 1 < k) (hkn : k < n)
    (hdiv : k ∣ n) (hn2 : 2 ≤ n) : ¬ model_no_compass.Solves u (ngonWorld n k hn2) := by
  intro hS
  have hT : TeamOk goal_no_compass.team n := teamOk_any hn2
  have heq : uniformRun axes_no_compass goal_no_compass _
      (parts_no_compass.admitsIdle axes_no_compass goal_no_compass rfl) u () n =
      ⟨n, u.1.run n, u.2 n hT⟩ := by
    unfold uniformRun; exact dite_eq_left hT
  have hS' : (modelOf axes_no_compass goal_no_compass
      (parts_no_compass.readings axes_no_compass goal_no_compass)).Solves
        ⟨n, u.1.run n, u.2 n hT⟩
      (ngonWorld n k hn2) := heq ▸ hS
  have hev : ¬ (parts_no_compass.readings axes_no_compass goal_no_compass).events := by
    rintro ⟨h, -⟩
    exact MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.eventGuard_iff.mp h
  have h2 := hS'.2
  rw [ite_eq_right_of_eq_false _ _ (eq_false hev)] at h2
  let alg := (u.1.run n).at (Multiset.replicate k 0)
  let c0 := PlaneInstance.initialConf axes_no_compass alg rfl (ngonWorld n k hn2).1.2
  obtain ⟨hs, hf, hfl⟩ := bExec_admitted alg (Fω n) c0
  have hg := h2 rfl (bExec alg (Fω n) c0).toRun rfl hs hf hfl
  have hg' : Survey.KGrouping.GoalPartition k (n / k)
      (fun t i => ((bExec alg (Fω n) c0).conf t i).1.1 : ℕ → Config n) := by
    have hg1 : Survey.KGrouping.GoalPartition (Multiset.card (Multiset.replicate k (0 : P)))
        (n / Multiset.card (Multiset.replicate k (0 : P)))
        (fun t i => ((bExec alg (Fω n) c0).conf t i).1.1 : ℕ → Config n) := hg
    rwa [Multiset.card_replicate] at hg1
  refine not_goalPartition_sym hk hkn hdiv _ (fun t => ?_) hg'
  obtain ⟨q, hq⟩ := exec_sym (inducedAlgo alg) (Fω n)
    (fun _ => rfl) 1 t
  refine ⟨q, fun i => ?_⟩
  rw [bExec_positions alg (Fω n) c0 (sym n 1) (fun _ => rfl), hq]

/-- The adversary instance `ngonWorld n k hn2` belongs to the class `instances` when `1 < k < n` and `k ∣ n`: its start `ngonStart n` is injective, and its pattern has `k` points, so the instance has more than one group, each of at least two robots. -/
theorem ngonWorld_mem {k : ℕ} (hk : 1 < k) (hkn : k < n) (hdiv : k ∣ n) (hn2 : 2 ≤ n) :
    instances (ngonWorld n k hn2) :=
  ⟨ngonStart_injective (n := n) (by omega), by
    show 1 < Multiset.card (Multiset.replicate k (0 : P)) ∧
      Multiset.card (Multiset.replicate k (0 : P)) < n ∧
      Multiset.card (Multiset.replicate k (0 : P)) ∣ n
    rw [Multiset.card_replicate]; exact ⟨hk, hkn, hdiv⟩⟩

/-- The question over the class `instances` holds for arbitrary bounds `a`, `c`, `b`, `t`: any program admitting an instance of the class is defeated by the regular `n`-gon instance `ngonWorld` built from that instance's number of robots and pattern size, by `not_solves_ngon`. -/
theorem questionOn_instances {a c b t : Bound model_no_compass.World} :
    QuestionOn model_no_compass instances a c b t := by
  refine QuestionOn.of_forall fun u ⟨w, _, hw⟩ => ?_
  obtain ⟨_, hk, hkn, hdiv⟩ := hw
  have hn2 : 2 ≤ w.1.1 := by
    have h1 : 1 < Multiset.card w.1.2.pattern := hk
    have h2 : Multiset.card w.1.2.pattern < w.1.1 := hkn
    omega
  have : NeZero w.1.1 := ⟨by omega⟩
  exact ⟨ngonWorld w.1.1 _ hn2, composeT_admits parts_no_compass rfl u _,
    ngonWorld_mem hk hkn hdiv hn2, not_solves_ngon u hk hkn hdiv hn2⟩

/-- **[Efrima2009Partition] Proposition 3.3, the lower-bound row**, over the generated model and
the reviewed class. -/
theorem obligation_lb_Efrima2009Partition_no_compass_0_proved :
    Claims.k_grouping.obligation_lb_Efrima2009Partition_no_compass_0
    model_no_compass model_no_compass_assumptions instances := questionOn_instances

/-- **The optimality row "impossible"**: the same statement. -/
theorem obligation_optimal_time_no_compass_proved :
    Claims.k_grouping.obligation_optimal_time_no_compass
    model_no_compass model_no_compass_assumptions instances := questionOn_instances

/-- The idle program of `k` robots in the per-team model. -/
noncomputable def idleAlg (k : ℕ) (hk : 2 ≤ k) :
    (compose axes_no_compass goal_no_compass parts_no_compass).Algo :=
  ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_no_compass k),
    parts_no_compass.admitsIdle axes_no_compass goal_no_compass rfl k (teamOk_any hk)⟩

/-- The idle program, uniform across teams. -/
noncomputable def idleU : model_no_compass.Algo :=
  parts_no_compass.uniformOf rfl (idleAlg 4 (by norm_num))

theorem instances_inhabited : QuestionOn.Inhabited model_no_compass instances :=
  ⟨idleU, ngonWorld 4 2 (by norm_num), composeT_admits parts_no_compass rfl _ _,
    ngonWorld_mem (by norm_num) (by norm_num) (by norm_num) _⟩


end MobilityMatters.Survey.KGrouping.NoCompassRows
