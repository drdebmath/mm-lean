module

public import MobilityMatters.Survey.HybridShapeFormation.Models.Planar
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# hybrid-shape-formation/planar: engine finding TB1 (target-blind programs), sanity facts

Hub task 1416 (check filed at the 2b of audit task 317).  Sanity facts only; no survey row is
stated or proved here.

`model_planar` (`Survey/HybridShapeFormation/Models/Planar.lean`) is the amoebot engine
`Assemble.Matter.Amoebot.assembleT`, the engine of TB1: a `MatterProgram` has no target field,
`MatterProgram.toAlgorithm` reads only the program and the team size, and `runAdmissible` reads
only `w.init` and the environment, while the family goal
(`Assemble/Matter/Assumptions/Goal/HybridShapeFormation.lean`, `task`) reads `w.target`
(`FormsShape … w.target`).  So TB1 applies: the horizontal start of two particles with target
its own line (`wH`) and the same start with the vertical pair as target (`wV`) share every
admitted run, and no algorithm solves both (`target_blind`).

Both instances are in the class of [Friemel2026Tile] §2.1 (pp. 4-5): the target is finite with
`|T| = n`, simply connected, and meets the start in a non-empty connected set
(`FriemelClass`, `friemel_wH`, `friemel_wV`).  So, unlike the empty-target defect of task 133
(scratch `planar_claimT_false`), TB1 is not removed by restricting the target to that class.

| source | Lean name | status |
|---|---|---|
| TB1 on `model_planar`: one start, two targets, no common solver | `target_blind` | PROVED |
| [Friemel2026Tile] Thm 5 class (exact target) is inhabited by `wH`, `wV` | `friemel_wH`, `friemel_wV` | PROVED |
| upper rows (`ClaimT`, team class `finite`) false over the model, every bound | `claimT_false` | PROVED |
| same on the [Friemel2026Tile] class (`ClaimTOn`) | `claimTOn_friemel_false` | PROVED |
| `NeedsOmegaTimeT` rows vacuous on every class containing `wH`, `wV` | `needsOmega_vacuous` | PROVED |
| `QuestionT` rows hold vacuously (no algorithm solves the model) | `questionT_vacuous` | PROVED |

These are facts about the generated model, not about the papers.
-/

namespace MobilityMatters.Survey.HybridShapeFormation.TargetBlindCheck

open MobilityMatters MobilityMatters.Common MobilityMatters.Matter MobilityMatters.Assemble.Matter
open MobilityMatters.Formalization MobilityMatters.Schedule MobilityMatters.Specs
open MobilityMatters.Survey.HybridShapeFormation.Models

/-! ## The two instances -/

/-- The vertical pair of nodes. -/
def vert2 : Set Node := {x | x = (0, 0) ∨ x = (0, 1)}

/-- The horizontal start of two particles, its target its own line. -/
def wH : MatterInstance := lineInstance 2

/-- The same start with the vertical pair as target. -/
def wV : MatterInstance := {lineInstance 2 with target := vert2}

/-- The two-particle line is the pair of nodes `(0,0)` and `(1,0)`. -/
theorem lineNodes_two : lineNodes 2 = {((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))} := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

/-- The vertical pair `vert2` is the two-element set `{(0,0), (0,1)}`. -/
theorem vert2_eq : vert2 = {((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))} := by
  ext x; simp [vert2]

/-- The vertical pair is a connected shape: its two nodes are lattice-adjacent. -/
theorem vert2_connected : ConnectedShape vert2 := by
  have hadj : (induced vert2).Adj ⟨((0 : ℤ), (0 : ℤ)), Or.inl rfl⟩
      ⟨((0 : ℤ), (1 : ℤ)), Or.inr rfl⟩ := by
    show lattice.Adj ((0 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))
    exact ⟨1, by simp [dirVec]⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨⟨(0, 0), Or.inl rfl⟩⟩)
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact hadj.reachable
  · exact hadj.reachable.symm
  · rfl

/-! ## No holes in a set inside the unit box -/

/-- If `r` is an injective path of lattice-adjacent nodes, all outside `S`, then its first node `r 0` is not a hole node of `S`: the complement component of `r 0` is infinite. -/
theorem not_hole_of_ray {S : Set Node} (r : ℕ → Node) (hadj : ∀ j, lattice.Adj (r j) (r (j + 1)))
    (hS : ∀ j, r j ∉ S) (hinj : Function.Injective r) : ¬ IsHoleNode S (r 0) := by
  rintro ⟨-, hfin⟩
  have hreach : ∀ j, (lattice.induce Sᶜ).Reachable ⟨r 0, hS 0⟩ ⟨r j, hS j⟩ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (G := lattice.induce Sᶜ)
        (u := ⟨r j, hS j⟩) (v := ⟨r (j + 1), hS (j + 1)⟩) (hadj j))
  refine Set.infinite_of_injective_forall_mem hinj (fun j => ?_) hfin
  exact ⟨hS 0, hS j, hreach j⟩

/-- A set of nodes inside the box `[0,1] × [0,1]` has no hole node: from every empty node a ray
of empty nodes (east, north or west) leaves the box. -/
theorem noHoles_of_box {S : Set Node}
    (hS : ∀ x ∈ S, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) (x : Node) : ¬ IsHoleNode S x := by
  obtain ⟨a, b⟩ := x
  intro hx
  have hxS := hx.1
  by_cases h1 : b = 1
  · let r : ℕ → Node := fun j => (a, b + (j : ℤ))
    refine not_hole_of_ray (S := S) r
      (fun j => ⟨1, Prod.ext (by simp [r, dirVec]) (by simp [r, dirVec]; ring)⟩)
      (fun j hj => ?_) (fun i j hij => ?_) (by simpa [r] using hx)
    · rcases j with _ | j
      · exact hxS (by simpa [r] using hj)
      · have := hS _ hj
        simp only [r] at this
        omega
    · simp only [r, Prod.mk.injEq] at hij
      omega
  · by_cases h2 : b = 0 ∧ a ≤ 0
    · let r : ℕ → Node := fun j => (a - (j : ℤ), b)
      refine not_hole_of_ray (S := S) r
        (fun j => ⟨3, Prod.ext (by simp [r, dirVec]; ring) (by simp [r, dirVec])⟩)
        (fun j hj => ?_) (fun i j hij => ?_) (by simpa [r] using hx)
      · rcases j with _ | j
        · exact hxS (by simpa [r] using hj)
        · have := hS _ hj
          simp only [r] at this
          omega
      · simp only [r, Prod.mk.injEq] at hij
        omega
    · let r : ℕ → Node := fun j => (a + (j : ℤ), b)
      refine not_hole_of_ray (S := S) r
        (fun j => ⟨0, Prod.ext (by simp [r, dirVec]; ring) (by simp [r, dirVec])⟩)
        (fun j hj => ?_) (fun i j hij => ?_) (by simpa [r] using hx)
      · rcases j with _ | j
        · exact hxS (by simpa [r] using hj)
        · have := hS _ hj
          simp only [r] at this
          omega
      · simp only [r, Prod.mk.injEq] at hij
        omega

/-! ## The class of [Friemel2026Tile] and its two members -/

/-- The instances of [Friemel2026Tile] §2.1 (pp. 4-5): the target `T` is finite with `|T| = n`,
simply connected, and meets the start `I` in a non-empty connected set. -/
def FriemelClass (w : MatterInstance) : Prop :=
  w.target.Finite ∧ w.target.ncard = w.n ∧ SimplyConnectedShape w.target ∧
    (w.occupied ∩ w.target).Nonempty ∧ ConnectedShape (w.occupied ∩ w.target)

/-- The horizontal start `wH` (target its own line) lies in the [Friemel2026Tile] class. -/
theorem friemel_wH : FriemelClass wH := by
  have hT : wH.target = lineNodes 2 := rfl
  have hI : wH.occupied ∩ wH.target = lineNodes 2 := by
    rw [show wH.occupied = lineNodes 2 from lineInstance_occupied 2, hT]
    exact Set.inter_self _
  refine ⟨?_, ?_, ⟨?_, noHoles_of_box ?_⟩, ?_, ?_⟩
  · rw [hT, lineNodes_two]; exact Set.toFinite _
  · rw [hT, lineNodes_two, Set.ncard_pair (by decide)]; rfl
  · rw [hT]; exact lineNodes_connected 2 (by decide)
  · rw [hT]
    rintro x ⟨i, hi, rfl⟩
    show 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1
    omega
  · rw [hI]; exact ⟨(0, 0), 0, by decide, rfl⟩
  · rw [hI]; exact lineNodes_connected 2 (by decide)

/-- The start `wV` with the vertical pair as target lies in the [Friemel2026Tile] class: the target meets the start in the single node `(0,0)`. -/
theorem friemel_wV : FriemelClass wV := by
  have hT : wV.target = vert2 := rfl
  have hI : wV.occupied ∩ wV.target = lineNodes 1 := by
    rw [show wV.occupied = lineNodes 2 from lineInstance_occupied 2, hT]
    ext x
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hv⟩
      refine ⟨0, by decide, ?_⟩
      rcases hv with rfl | rfl
      · rfl
      · exact absurd (congrArg Prod.snd hx) (by simp)
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := by omega
      exact ⟨⟨0, by decide, rfl⟩, Or.inl rfl⟩
  refine ⟨?_, ?_, ⟨?_, noHoles_of_box ?_⟩, ?_, ?_⟩
  · rw [hT, vert2_eq]; exact Set.toFinite _
  · rw [hT, vert2_eq, Set.ncard_pair (by decide)]; rfl
  · rw [hT]; exact vert2_connected
  · rw [hT]
    rintro x (rfl | rfl) <;> decide
  · rw [hI]; exact ⟨(0, 0), 0, by decide, rfl⟩
  · rw [hI]; exact lineNodes_connected 1 le_rfl

/-! ## Admission and the shared run -/

/-- Every algorithm of `model_planar` admits the instance `wH` (two particles in a connected, physically valid line). -/
theorem admits_wH (u : model_planar.Algo) : model_planar.admits u wH :=
  (Amoebot.assembleT_admits axes_planar familyGoal parts_planar u wH).2
    ⟨⟨by decide, show ConnectedShape (lineInstance 2).occupied by
        rw [lineInstance_occupied]; exact lineNodes_connected 2 (by decide),
      lineInstance_physicallyValid 2⟩, trivial⟩

/-- Every algorithm of `model_planar` admits the instance `wV`; admission reads only the common start, not the target. -/
theorem admits_wV (u : model_planar.Algo) : model_planar.admits u wV :=
  (Amoebot.assembleT_admits axes_planar familyGoal parts_planar u wV).2
    ⟨⟨by decide, show ConnectedShape (lineInstance 2).occupied by
        rw [lineInstance_occupied]; exact lineNodes_connected 2 (by decide),
      lineInstance_physicallyValid 2⟩, trivial⟩

/-- The synchronous run of a program from the horizontal start of two particles. -/
noncomputable def runOf {k q : ℕ} (p : MatterProgram k q) :
    Execution (amoebaSystem (Fin 2)) (p.toAlgorithm 2) :=
  execOf (p.toAlgorithm 2) (fun _ => Set.univ) (fun _ _ => ⟨0, false⟩)
    (initialConfiguration (amoebaSystem (Fin 2)) (p.toAlgorithm 2)
      (fun i => (lineInstance 2).init i))

/-- The run is admitted from the common start (it serves `wH` and `wV` alike: the run does not
depend on the target). -/
theorem runOf_admissible {k q : ℕ} (p : MatterProgram k q) :
    parts_planar.readings.runAdmissible p wH (runOf p) :=
  ⟨rfl, Assemble.Matter.Assumptions.Model.Scheduler.Weak.of_fair (by decide) _
    (fun _ t => ⟨t, le_rfl, trivial⟩), rfl, fun _ => trivial⟩

/-! ## TB1 and its consequences for the rows -/

/-- **TB1 on `model_planar`**: no algorithm solves both `wH` and `wV`; the same admitted run
would have to end on a translate of both the horizontal and the vertical pair. -/
theorem target_blind (u : model_planar.Algo) :
    ¬ (model_planar.Solves u wH ∧ model_planar.Solves u wV) := by
  rintro ⟨h1, h2⟩
  have h1' : parts_planar.readings.solves u.2.2.1 wH := h1
  have h2' : parts_planar.readings.solves u.2.2.1 wV := h2
  have he := runOf_admissible u.2.2.1
  obtain ⟨-, -, ht1⟩ := h1'.2 _ he
  obtain ⟨-, -, ht2⟩ := h2'.2 _ he
  simp only [Assemble.Matter.Amoebot.Parts.readings] at ht1 ht2
  obtain ⟨T1, ⟨v1, hv1⟩, hs1⟩ := ht1
  obtain ⟨T2, ⟨v2, hv2⟩, hs2⟩ := ht2
  have hT := (hs1 (max T1 T2) (le_max_left _ _)).symm.trans (hs2 (max T1 T2) (le_max_right _ _))
  rw [hv1, hv2] at hT
  have htgt : wH.target = lineNodes 2 := rfl
  rw [htgt] at hT
  have h0 : (((0 : ℕ) : ℤ), (0 : ℤ)) + v1 ∈ (· + v2) '' vert2 :=
    hT ▸ ⟨_, ⟨0, by decide, rfl⟩, rfl⟩
  have h1 : (((1 : ℕ) : ℤ), (0 : ℤ)) + v1 ∈ (· + v2) '' vert2 :=
    hT ▸ ⟨_, ⟨1, by decide, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyv⟩ := h1
  obtain ⟨z, hz, hzv⟩ := h0
  have a := congrArg Prod.fst hyv
  have b := congrArg Prod.fst hzv
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at a b <;> omega

/-- Every upper row of the variant (`ClaimT` with the team class `finite`) is false over the
model, whatever its other bounds. -/
theorem claimT_false (c b t : Bound model_planar.World) :
    ¬ ClaimT model_planar Bound.finite c b t := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact target_blind u ⟨hall _ ⟨admits_wH u, trivial⟩, hall _ ⟨admits_wV u, trivial⟩⟩

/-- The upper row stays false on the class of [Friemel2026Tile] (non-empty exact targets with
`|T| = n`): TB1 is not the empty-target defect of task 133. -/
theorem claimTOn_friemel_false (c b t : Bound model_planar.World) :
    ¬ ClaimTOn model_planar FriemelClass Bound.finite c b t := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact target_blind u ⟨hall _ ⟨⟨admits_wH u, trivial⟩, friemel_wH⟩,
    hall _ ⟨⟨admits_wV u, trivial⟩, friemel_wV⟩⟩

/-- Every lower row (`NeedsOmegaTimeT`) on a class containing `wH` and `wV` (the whole model, or
the [Friemel2026Tile] class) is vacuous: its premise is never met. -/
theorem needsOmega_vacuous (f : model_planar.World → ℕ) (P : model_planar.World → Prop)
    (hH : P wH) (hV : P wV) : NeedsOmegaTimeT model_planar f P := by
  intro u hall
  exact absurd ⟨hall _ (admits_wH u) hH, hall _ (admits_wV u) hV⟩ (target_blind u)

/-- Every impossibility row (`QuestionT`) holds vacuously over the model. -/
theorem questionT_vacuous (c b t : Bound model_planar.World) :
    QuestionT model_planar Bound.finite c b t :=
  claimT_false c b t

end MobilityMatters.Survey.HybridShapeFormation.TargetBlindCheck

