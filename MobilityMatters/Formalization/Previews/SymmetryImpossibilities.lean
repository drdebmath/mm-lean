module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OneAxis
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.SilbotHoles
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.SilbotChirality
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.Symmetry
public import MobilityMatters.Assemble.Matter.Symmetry

@[expose] public section

/-!
# Statement preview: four scoped symmetry impossibilities (task #46, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator)
for the entries the coordinator approved (APPROVAL #46, notes of 15 Nov 2026), into
`Formalization/Claims/PatternFormation/{AsyncDisoriented,OneAxis}.lean`,
`Formalization/Claims/LeaderElectionAmoebots/SilbotHoles.lean` and
`Formalization/Claims/ShapeFormationAmoebots/SilbotChirality.lean`.  They are written here in the
namespaces `Previews.<family>` so that they do not clash with the generated names.

**Shape** (approved): the existing `INSTANCE_CLASS` form, `(instances : M.World → Prop)` with
`QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite`: among the algorithms
that admit an instance of the class, none meets the goal in every admitted instance of the class.
No Framework shape, no `Model` field and no existing statement changes.  For each entry the file
also gives (change C1 of the approval):
(i) the native predicate (`Assemble/Plane/Symmetry.lean`, `Assemble/Matter/Symmetry.lean`);
(ii) the **bound form** at the concrete model (`bound_lb_…`), the obligation with `instances`
supplied by that predicate;
(iii) a **proved** `QuestionOn.Inhabited` for the class at that model (`inhabited_lb_…`).
For `silbot-holes` both witness configurations are admitted (`admitted_fig6`, `admitted_fig7b`).

The impossibilities themselves are **not proved** (status STATED ONLY); no proof is asked by the
task.  Frames, orientations and activations are the adversary's in both engines (the obligation
quantifies over the admitted runs), so the scheduler and frame preconditions of the sources are
the adversary's choices and only the class of the starts is a parameter.

| entry | source | Lean | status |
|---|---|---|---|
| pattern-formation/async-disoriented, lower bound 0 | [Flocchini2008Arbitrary] Thm 7.1, PDF p.29 (printed 440) | `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0`, `bound_lb_…`, `inhabited_lb_…` | STATED ONLY; inhabitation PROVED |
| pattern-formation/one-axis, lower bound 0 | [Flocchini2008Arbitrary] Cor 2.1 PDF p.6 (printed 417), Thm 2.2 PDF p.5–6, pattern of Thm 2.1 PDF p.5 | `obligation_lb_Flocchini2008Arbitrary_one_axis_0`, `bound_lb_…`, `inhabited_lb_…` | STATED ONLY; inhabitation PROVED |
| leader-election-amoebots/silbot-holes, lower bound 0 | [DAngelo2020Silent] Thm 2, PDF p.10, Figs. 6 and 7(b) | `obligation_lb_DAngelo2020Silent_silbot_holes_0`, `bound_lb_…`, `inhabited_lb_…`, `admitted_fig6`, `admitted_fig7b` | STATED ONLY; inhabitation and admission PROVED |
| shape-formation-amoebots/silbot-chirality, lower bound 0 | [Navarra2023Line] Thm 1, PDF p.5, Fig. 2(b) PDF p.4 | `obligation_lb_Navarra2023Line_silbot_chirality_0`, `bound_lb_…`, `inhabited_lb_…` | STATED ONLY; inhabitation PROVED |
| leader-election-plane/fat-transparent, lower bound 0 | [GanChaudhuri2015Leader] Thm 6 p.27, Obs. 14 p.30 | none | NOT STATED (report-only, APPROVAL #46: Thm 6 shows that symmetric sets are not orderable, not that leader election is impossible; Obs. 14 elects a leader in some symmetric configurations) |
| separation/async, lower bound 0 | [Flocchini2025Separation] Thm 1 p.3 | none | NOT STATED (report-only, APPROVAL #46: the variant has frames = one-axis while Thm 1 assumes no axis agreement and `n ≥ 6`; the unique colour is an assumption of the algorithm, abstract p.1, not a proved impossibility) |

**Scope notes** (second-pass reading against the PDFs, 16 Nov 2026).
* async-disoriented: the class asks the pattern to be a set of `n` points (`Multiset.Nodup`),
  as the paper's patterns are (§2.3, PDF p.5, "a pattern P is a set of points"), neither a
  regular `n`-gon nor a single point (Thm 7.1, PDF p.29).  The witness of inhabitation is a set
  pattern: three collinear points.
* one-axis: the agreed axis of the model is North (`Plane/Frames.lean`), the mirror line is
  vertical; Theorem 2.2 uses a semi-synchronous scheduler, admitted by the variant's ASYNC.  The
  pattern is that of Theorem 2.1 for any line and spacing.
* silbot-holes: the class is the two configurations of the proof, transcribed from the figures
  (`Assemble/Matter/Symmetry.lean`); the survey's "groups of particles have identical 2-hop
  views" is not stated beyond them.  The model asks every admitted run to stay connected
  (`Connectivity/Connected`), which is the theorem's condition "without disconnecting".  The
  theorem's strengthening "even if the particles are endowed with unlimited memory and
  chirality" is NOT STATED: the model of the variant is oblivious.
* silbot-chirality: the survey's "a symmetric initial configuration" is NOT stated: only the
  configuration of Fig. 2(b).  The model's goal forms a translate of the given line of three,
  which is no easier than the paper's Line formation (any line), so the statement is implied by
  the paper's.
-/

namespace Previews

open MobilityMatters MobilityMatters.Formalization

/-- The idle program of a particle (one state, one orientation): it never moves.  It witnesses
that the amoebot models have an algorithm. -/
def idleMatterProgram : Assemble.Matter.MatterProgram 1 1 where
  init := 0
  compute _ s _ := (Matter.AmpAction.stay, s, fun _ => none)
  leader _ := False
  battery _ := 0
  harvest _ := 0
  spin _ := 0
  particles := 1
  bound := 0

namespace pattern_formation

open MobilityMatters.Plane MobilityMatters.Specs MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Symmetry MobilityMatters.Survey.PatternFormation.Models

/-- **Survey lower bound [Flocchini2008Arbitrary]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: symmetry.
Source: [Flocchini2008Arbitrary] Theorem 7.1, PDF p.29 (printed p.440): "Without a total
agreement on the coordinate system, a set of autonomous, anonymous, oblivious, mobile robots
cannot form an arbitrary given pattern."  Proof: "Consider any pattern different from a regular
n-gon or a single point, and let the initial positions be such that the robots form a regular
n-gon. … let the local coordinate system of each robot be rotated by α with respect to its
neighbor on the polygon (see Fig. 13) … by letting all the robots move at the same time in the
same way, we always proceed from one regular n-gon or single point to the next."
The class (`INSTANCE_CLASS`): `n ≥ 3` robots on the vertices of a regular `n`-gon, a pattern of
`n` points, a set (§2.3, PDF p.5), neither a regular `n`-gon nor a single point
(`Assemble.Plane.Symmetry.RegularPolygonStartNonPolygonPattern`); the rotated frames and the
synchronous schedule are the adversary's.  A proof counts only bound to that class
(`bound_lb_Flocchini2008Arbitrary_async_disoriented_0`), with the witness that it is inhabited
(`inhabited_lb_Flocchini2008Arbitrary_async_disoriented_0`). -/
def obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 (M : Model)
    (hassumptions : M.assumptions = Claims.pattern_formation.assumptions_async_disoriented)
    (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Bound form** at the model of the variant: the class of Theorem 7.1. -/
def bound_lb_Flocchini2008Arbitrary_async_disoriented_0 : Prop :=
  obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 model_async_disoriented
    model_async_disoriented_assumptions (fun w => RegularPolygonStartNonPolygonPattern w.1.2)

/-- The witness of the class of Theorem 7.1: three robots on an equilateral triangle, the pattern
the set of the three collinear points `0`, `(1, 0)`, `(2, 0)` (not a regular triangle: three
collinear points lie on no circle; not a single point). -/
noncomputable def asyncDisorientedWitness : PlaneInstance 3 where
  start := ngonVertex 0 1 0
  pattern := (0 : P) ::ₘ (!₂[1, 0] : P) ::ₘ {!₂[2, 0]}

/-- The point `(1, 0)` of the plane is not the origin.  Used to show that the pattern points of
the witnesses are distinct: in `asyncDisorientedWitness_mem` (the pattern is not a single point),
in `oneAxisWitness_mem` and in the inhabitation of the one-axis class (the leader pattern has
distinct points). -/
theorem e1_ne_zero : (!₂[1, 0] : P) ≠ 0 := by
  intro h
  have := congrArg (fun x : P => x 0) h
  simp at this

/-- The witness `asyncDisorientedWitness` lies in the class of Theorem 7.1 of
[Flocchini2008Arbitrary]: three robots on the vertices of a regular triangle, a pattern of three
distinct points that is neither a regular polygon pattern (the points `0`, `(1, 0)`, `(2, 0)` are
collinear, hence not concyclic) nor a single point.  Used by
`inhabited_lb_Flocchini2008Arbitrary_async_disoriented_0`. -/
theorem asyncDisorientedWitness_mem :
    RegularPolygonStartNonPolygonPattern asyncDisorientedWitness := by
  refine ⟨le_refl _, ⟨0, 1, 0, Equiv.refl _, one_pos, fun _ => rfl⟩, rfl, ?_, ?_, ?_⟩
  · simp only [asyncDisorientedWitness, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h
    · have := congrArg (fun x : P => x 0) h; norm_num at this
    · have := congrArg (fun x : P => x 0) h; norm_num at this
    · have := congrArg (fun x : P => x 0) h; norm_num at this
  · intro h
    obtain ⟨o, r, hc⟩ := IsRegularPolygonPattern.concyclic h
    have h0 := hc 0 (by simp [asyncDisorientedWitness])
    have h1 := hc !₂[1, 0] (by simp [asyncDisorientedWitness])
    have h2 := hc !₂[2, 0] (by simp [asyncDisorientedWitness])
    norm_num at h0 h1 h2
    nlinarith
  · rintro ⟨p, hp⟩
    have h1 : (!₂[1, 0] : P) ∈ asyncDisorientedWitness.pattern := by
      simp [asyncDisorientedWitness]
    have h0 : (0 : P) ∈ asyncDisorientedWitness.pattern := by simp [asyncDisorientedWitness]
    rw [hp] at h1 h0
    exact e1_ne_zero
      ((Multiset.eq_of_mem_replicate h1).trans (Multiset.eq_of_mem_replicate h0).symm)

/-- **The class of Theorem 7.1 is inhabited** in `model_async_disoriented` (PROVED). -/
theorem inhabited_lb_Flocchini2008Arbitrary_async_disoriented_0 :
    QuestionOn.Inhabited model_async_disoriented
      (fun w => RegularPolygonStartNonPolygonPattern w.1.2) := by
  have hp := asyncDisorientedWitness_mem
  let w : model_async_disoriented.World :=
    ⟨⟨3, asyncDisorientedWitness⟩, ⟨show 2 ≤ 3 by omega, trivial, rfl, hp.2.1.injective,
      fun h => by simp [goal_async_disoriented] at h⟩⟩
  let alg : model_async_disoriented.Algo :=
    ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_async_disoriented 3)),
      Compose.Parts.uniform_admissible parts_async_disoriented _ _ rfl _⟩
  exact ⟨alg, w, Compose.composeT_admits _ _ alg w, hp⟩

/-- **Survey lower bound [Flocchini2008Arbitrary]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: symmetry.
Source: [Flocchini2008Arbitrary] Corollary 2.1, PDF p.6 (printed p.417): "In a system with
`n > 2` anonymous robots that agree only on one axis direction and orientation, the pattern
formation problem is unsolvable when `n` is even.  Proof. It follows from Theorems 2.1 and 2.2."
Theorem 2.2 (PDF p.5–6, Fig. 2): a start "symmetric with respect to a vertical axis; i.e., each
robot `r` has a specular partner `r̂`", specular local coordinate systems, and a semi-synchronous
scheduler that activates `r̂` with `r`.  Theorem 2.1 (PDF p.5): the pattern "All the robots but
one are evenly placed on the same line `l`; the distance between two adjacent robots is `d`; and
the last robot is on `l`, but the distance from its unique adjacent robot is `2d`".
The class (`INSTANCE_CLASS`): `n` even, `n > 2`, a start specular about a line parallel to the
agreed axis with a pairing without fixed points, and the pattern of Theorem 2.1
(`Assemble.Plane.Symmetry.EvenMirrorStartLeaderPattern`); frames and scheduler are the
adversary's.  A proof counts only bound to that class
(`bound_lb_Flocchini2008Arbitrary_one_axis_0`), with the witness that it is inhabited
(`inhabited_lb_Flocchini2008Arbitrary_one_axis_0`). -/
def obligation_lb_Flocchini2008Arbitrary_one_axis_0 (M : Model)
    (hassumptions : M.assumptions = Claims.pattern_formation.assumptions_one_axis)
    (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Bound form** at the model of the variant: the class of Corollary 2.1. -/
def bound_lb_Flocchini2008Arbitrary_one_axis_0 : Prop :=
  obligation_lb_Flocchini2008Arbitrary_one_axis_0 model_one_axis model_one_axis_assumptions
    (fun w => EvenMirrorStartLeaderPattern w.1.2)

/-- The witness of the class of Corollary 2.1: four robots at `(±1, 0)` and `(±1, 1)`, specular
about the line `x = 0`, and the pattern of Theorem 2.1 at `0, 1, 2, 4` on the first axis. -/
noncomputable def oneAxisWitness : PlaneInstance 4 where
  start := ![!₂[1, 0], !₂[-1, 0], !₂[1, 1], !₂[-1, 1]]
  pattern := leaderPattern 4 0 !₂[1, 0]

/-- The specular pairing of the witness. -/
def oneAxisPairing : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The start of `oneAxisWitness` (the four robots at `(±1, 0)` and `(±1, 1)`) is injective: the
robots occupy pairwise distinct nodes, as the model requires of a start.  Used by
`inhabited_lb_Flocchini2008Arbitrary_one_axis_0`. -/
theorem oneAxisWitness_start_injective : Function.Injective oneAxisWitness.start := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [oneAxisWitness])

/-- The witness `oneAxisWitness` lies in the class of Corollary 2.1 of [Flocchini2008Arbitrary]:
`n = 4` is even and greater than 2, the start is specular about a vertical line (the pairing
`oneAxisPairing` has no fixed point and mirrors each robot to its partner), and the pattern is
that of Theorem 2.1 (`leaderPattern`).  Used by `inhabited_lb_Flocchini2008Arbitrary_one_axis_0`.
-/
theorem oneAxisWitness_mem : EvenMirrorStartLeaderPattern oneAxisWitness := by
  refine ⟨⟨2, rfl⟩, by norm_num, ⟨0, oneAxisPairing, by decide, by decide, ?_, ?_⟩, 0, _,
    e1_ne_zero, rfl⟩
  · intro i; fin_cases i <;> norm_num [oneAxisWitness]
  · intro i
    ext m
    fin_cases i <;> fin_cases m <;>
      simp [oneAxisWitness, oneAxisPairing, northMirror, Equiv.swap_apply_of_ne_of_ne]

/-- **The class of Corollary 2.1 is inhabited** in `model_one_axis` (PROVED). -/
theorem inhabited_lb_Flocchini2008Arbitrary_one_axis_0 :
    QuestionOn.Inhabited model_one_axis (fun w => EvenMirrorStartLeaderPattern w.1.2) := by
  have hp := oneAxisWitness_mem
  let w : model_one_axis.World :=
    ⟨⟨4, oneAxisWitness⟩, ⟨show 2 ≤ 4 by omega, trivial, leaderPattern_card (by norm_num) _ _,
      oneAxisWitness_start_injective, fun _ => leaderPattern_nodup _ _ e1_ne_zero⟩⟩
  let alg : model_one_axis.Algo :=
    ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_one_axis 4)),
      Compose.Parts.uniform_admissible parts_one_axis _ _ rfl _⟩
  exact ⟨alg, w, Compose.composeT_admits _ _ alg w, hp⟩

end pattern_formation

namespace leader_election_amoebots

open MobilityMatters.Matter MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Symmetry MobilityMatters.Survey.LeaderElectionAmoebots.Models

/-- **Survey lower bound [DAngelo2020Silent]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: symmetry breaking.
Source: [DAngelo2020Silent] Theorem 2, PDF p.10 (printed p.207628): "Starting from an
arbritrarily connected configuration, PLE cannot be solved without disconnecting the set of
particles.  This holds even if the particles are endowed with unlimited memory and chirality."
Proof: the configuration of Fig. 6 (with a hole; particles of a colour have the same 2-hop
view), each particle activated twice in a row, the particles of a colour together (for the blue
group, one particle per group of consecutive blue particles); every move but that of the red
particles into the hole disconnects the system; from Fig. 7(b) (no hole), where the red
particles have the same view, that move disconnects it (Fig. 7(c)).
The class (`INSTANCE_CLASS`): the two starts Fig. 6 and Fig. 7(b), contracted
(`Assemble.Matter.Symmetry.SilbotHolesWitness`, nodes transcribed in that file); the schedule is
the adversary's, and the model asks every admitted run to stay connected.  A proof counts only
bound to that class (`bound_lb_DAngelo2020Silent_silbot_holes_0`), with the witness that it is
inhabited (`inhabited_lb_DAngelo2020Silent_silbot_holes_0`); both configurations are admitted
(`admitted_fig6`, `admitted_fig7b`).  The theorem's "even if the particles are endowed with
unlimited memory and chirality" is NOT STATED: the model of the variant is oblivious. -/
def obligation_lb_DAngelo2020Silent_silbot_holes_0 (M : Model)
    (hassumptions : M.assumptions = Claims.leader_election_amoebots.assumptions_silbot_holes)
    (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Bound form** at the model of the variant: the class of Theorem 2. -/
def bound_lb_DAngelo2020Silent_silbot_holes_0 : Prop :=
  obligation_lb_DAngelo2020Silent_silbot_holes_0 model_silbot_holes
    model_silbot_holes_assumptions (fun w => SilbotHolesWitness w)

/-- The idle algorithm of `model_silbot_holes`. -/
def idleHoles : model_silbot_holes.Algo :=
  ⟨1, 1, idleMatterProgram, ⟨⟨Nat.one_pos, le_refl _, fun _ _ _ => rfl⟩, rfl⟩⟩

/-- **Fig. 6 is admitted** by every algorithm of `model_silbot_holes` (PROVED). -/
theorem admitted_fig6 (alg : model_silbot_holes.Algo) (T : Set Node) :
    model_silbot_holes.admits alg (listInstance fig6Nodes T) := by
  refine (Amoebot.assembleT_admits _ _ _ alg _).2 ⟨⟨?_, ?_, ?_⟩, trivial⟩
  · show 0 < fig6Nodes.length; decide
  · show ConnectedShape _; rw [listInstance_occupied]; exact connectedShape_fig6
  · exact listInstance_physicallyValid _ _ fig6Nodes_nodup

/-- **Fig. 7(b) is admitted** by every algorithm of `model_silbot_holes` (PROVED): the shape
`holes` admits every connected start, with or without a hole. -/
theorem admitted_fig7b (alg : model_silbot_holes.Algo) (T : Set Node) :
    model_silbot_holes.admits alg (listInstance fig7bNodes T) := by
  refine (Amoebot.assembleT_admits _ _ _ alg _).2 ⟨⟨?_, ?_, ?_⟩, trivial⟩
  · show 0 < fig7bNodes.length; decide
  · show ConnectedShape _; rw [listInstance_occupied]; exact connectedShape_fig7b
  · exact listInstance_physicallyValid _ _ fig7bNodes_nodup

/-- **The class of Theorem 2 is inhabited** in `model_silbot_holes` (PROVED). -/
theorem inhabited_lb_DAngelo2020Silent_silbot_holes_0 :
    QuestionOn.Inhabited model_silbot_holes (fun w => SilbotHolesWitness w) :=
  ⟨idleHoles, listInstance fig6Nodes ∅, admitted_fig6 _ _,
    Or.inl (listInstance_contractedOn _ _)⟩

end leader_election_amoebots

namespace shape_formation_amoebots

open MobilityMatters.Matter MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Symmetry MobilityMatters.Survey.ShapeFormationAmoebots.Models

/-- **Survey lower bound [Navarra2023Line]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: symmetry breaking.
Source: [Navarra2023Line] Theorem 1, PDF p.5: "Line formation is unsolvable within SILBOT, even
though particles share a common chirality."  Proof: "By referring to Figure 2.b, we note that even
if particles share chirality, they are all indistinguishable. … an adversary may activate all
particles synchronously so that they all behave symmetrically to each other. … Since a
configuration solving Line formation for the provided instance requires to distinguish a
particle which lies between the other two, we conclude that such a solution cannot be
achieved."  Fig. 2(b), PDF p.4: three pairwise adjacent particles.
The class (`INSTANCE_CLASS`): three contracted, pairwise adjacent particles, the target a line of
three nodes (`Assemble.Matter.Symmetry.TriangleStartLineTarget`); the survey's "a symmetric
initial configuration" is NOT stated.  The synchronous activation is the adversary's.  A proof
counts only bound to that class (`bound_lb_Navarra2023Line_silbot_chirality_0`), with the witness
that it is inhabited (`inhabited_lb_Navarra2023Line_silbot_chirality_0`). -/
def obligation_lb_Navarra2023Line_silbot_chirality_0 (M : Model)
    (hassumptions : M.assumptions = Claims.shape_formation_amoebots.assumptions_silbot_chirality)
    (instances : M.World → Prop) : Prop :=
  QuestionOn M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Bound form** at the model of the variant: the class of Theorem 1. -/
def bound_lb_Navarra2023Line_silbot_chirality_0 : Prop :=
  obligation_lb_Navarra2023Line_silbot_chirality_0 model_silbot_chirality
    model_silbot_chirality_assumptions (fun w => TriangleStartLineTarget w)

/-- The triangle of Fig. 2(b) of [Navarra2023Line]. -/
def triangleNodes : List Node := [(0, 0), (1, 0), (0, 1)]

/-- The line of three nodes `(0,0), (1,0), (2,0)`. -/
def lineTarget : Set Node := {(0, 0), (0, 0) + dirVec 0, (0, 0) + dirVec 0 + dirVec 0}

/-- The target `lineTarget`, written with direction vectors, is the set of the three listed
nodes `(0, 0)`, `(1, 0)`, `(2, 0)`. -/
theorem lineTarget_eq : lineTarget = {z | z ∈ ([(0, 0), (1, 0), (2, 0)] : List Node)} := by
  ext x; simp [lineTarget, dirVec]

/-- **The class of Theorem 1 is inhabited** in `model_silbot_chirality` (PROVED). -/
theorem inhabited_lb_Navarra2023Line_silbot_chirality_0 :
    QuestionOn.Inhabited model_silbot_chirality (fun w => TriangleStartLineTarget w) := by
  refine ⟨Silbot.stayProgram, listInstance triangleNodes lineTarget, ?_, rfl, fun _ => rfl, ?_,
    ⟨(0, 0), 0, rfl⟩⟩
  · refine ⟨?_, ?_, ⟨fun _ => trivial, ?_⟩, fun _ => rfl⟩
    · show 0 < triangleNodes.length; decide
    · show ConnectedShape (listInstance triangleNodes lineTarget).occupied
      rw [listInstance_occupied]
      exact connectedShape_of_chainB _ _ (by decide)
    · intro i j hij
      have hn : triangleNodes.Nodup := by decide
      refine ⟨fun he => hij (hn.get_inj_iff.1 he), ?_⟩
      intro x y
      simp [Silbot.Uses, listInstance]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact adjB_spec (by decide)

end shape_formation_amoebots

end Previews
