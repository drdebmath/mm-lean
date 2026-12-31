module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Shared.StoppointEqAdd

@[expose] public section

/-!
# Mutual visibility, Lights SSYNC non-rigid: a two-colour program (`hullProg`)

Hub task #1844.  Status: the program is DEFINED; its rule lemmas, the run-independent facts,
the model-level assembly `solver_of_stmts` and the reduction of safety to one abstract round
(`safety_of_stmts`) are PROVED here, and its frame invariance in
`Rows/LightsSsyncNonrigid/Hull/Frame.lean` (`Frame.allowed_sim`).  The statements `StepStmt`,
`RoundInvStmt` and `LivenessStmt`, and the lemma statements `SeenFirstStmt`, `ViewExtStmt`,
`ViewSideStmt`, `ExtCountStmt`, `EligibleStmt` they are to be proved from, are STATED ONLY: they
are the pieces of the solver `Solver.two_colour_solver_exists` (hub task #1723), which is
`solver_of_pieces` once `StepStmt`, `RoundInvStmt` and `LivenessStmt` are proved.  The proof plan
of each piece is in the notes of hub task #1844 (28 Nov 2026).

**Which algorithm.**  The rows of the variant `lights-ssync-nonrigid` that ask for two colours
([Sharma2015Optimal] Theorem 3(a) p. 198 and Theorem 6 p. 207; the upper half of the colour
optimality) say that *some* program with at most two colours meets the goal of
`model_lights_ssync_nonrigid`, whose termination is positional (`StoppedFrom`).  The program below
is **not** the program of [Sharma2015Optimal] (Algorithms 1-4 pp. 202-203): its Lemmas 8-9
pp. 205-206 on demoted robots have no proof in the source and none was found (notes of hub task
#1844, 28 Nov 2026), and they are **not formalised**.  It is not a program of [DiLuna2017Mutual]
either: Theorem 1.2(b) p. 6 gives two colours in non-rigid SSYNC only to robots that know `δ`
(sect. 6.4 pp. 51-52; sect. 7 p. 56 leaves the case without `δ` as a conjecture), and the model
hides `δ` (the unit of the frames changes at every *Look*); Algorithm 2 (Contain, sect. 4) uses
three colours and stops only by `Terminate`, which the round runs do not have.

The program is a new one, written for this model.  It reuses [DiLuna2017Mutual] Lemmas 4.1-4.2
pp. 29-30 (two robots that both move away from each other do not meet: `no_meet`), the interior
depletion of [DiLuna2017Mutual] sect. 4.1 and [Sharma2015Optimal] Algorithm 3 (an interior robot
goes to a hull edge it sees completely, between two `External` robots), and the outward side moves
of [Sharma2015Optimal] Algorithm 4.  The change is the meaning of the colour: `Ext` marks an
**extreme point** of the convex hull (a corner), not a robot on its boundary.  A corner never moves
and stays a corner, so no `Ext` robot is ever demoted.

**The program** (two colours, `Off` initial; local coordinates; `V` the seen points, own point `p`
included).
* R1 (`IsExt`): `p` is an extreme point of the hull of `V`: turn `Ext`, stay.
* R2 (`Bdry`): else, `p` is strictly between two seen robots `a`, `b` and `V` lies in one closed
  half-plane of the line `ab` (unit normal `n` pointing away from `V`): turn `Off` and move to
  `outDest`, at distance `stepLen = min (|pa|, |pb|) / 4 * ∏ sin` from `p` along `n`, the product
  over the seen robots off the line of the sine of their direction against the line.
* R3 (`Cand`, `Target`): else, among the pairs `c`, `d` of seen `Ext` robots with the foot `f` of
  `p` on the line `cd` strictly between them, `f ≠ p`, no seen robot beyond the line and no seen
  `Off` robot strictly nearer to the line than `p`, take one with the nearest foot and move to it,
  colour `Off`; with no such pair, stay.
The choices R2 and R3 leave open (the side when all seen robots are collinear, the nearest foot
among equals) are made by a fixed choice function on the local view: the program is a function of
the snapshot, and the frame the adversary gives decides which choice is taken.  The proofs use only
`Allowed`, the relation between a view and the outputs these rules permit (`rule_allowed`).

**Weak termination only**: the goal of the model is positional stopping; no robot halts.

| source | Lean name | status |
|---|---|---|
| the two-colour program (new; see above) | `rule`, `hullProg`, `hullAlgo` | DEFINED |
| at most two colours | `hullProg_c` | PROVED |
| the rule follows R1-R3 on every view (well-defined, total) | `rule_allowed`, `rule_ext`, `rule_colour` | PROVED |
| [DiLuna2017Mutual] Lemma 4.2 p. 29 (algebra) | `no_meet` | PROVED |
| a non-rigid stop is `p + θ (D - p)`, `0 < θ ≤ 1` | `stopPoint_eq_add` | PROVED |
| the outward step is positive and below every sine; a boundary robot leaves its point | `stepLen_pos`, `stepLen_le`, `not_isExt_of_bdry`, `allowed_bdry_ne` | PROVED |
| one round of an admitted run in global coordinates | `StepStmt` | STATED ONLY (piece of #1844) |
| one abstract round keeps the invariant; corners stay corners | `RoundInvStmt` | STATED ONLY (piece of #1844) |
| the invariant along a run; corners never move; no collision | `inv_of_stmts`, `ext_stays`, `safety_of_stmts` | PROVED (CONDITIONAL: `StepStmt`, `RoundInvStmt`) |
| all robots stop, mutually visible | `LivenessStmt` | STATED ONLY (piece of #1844) |
| a robot's status in its view is its status in the hull ([DiLuna2017Mutual] sect. 2.3 p. 10) | `SeenFirstStmt`, `ViewExtStmt`, `ViewSideStmt` | STATED ONLY |
| an outward move adds an extreme point; some interior robot has a candidate edge | `ExtCountStmt`, `EligibleStmt` | STATED ONLY |
| the rules are invariant under similarities (frames) | `Frame.allowed_sim` (`Hull/Frame.lean`) | PROVED |
| the model-level solver from the per-run statements | `solver_of_stmts`, `solver_of_pieces` | PROVED (CONDITIONAL: the statements in their hypotheses) |
| [Sharma2015Optimal] Algorithms 1-4, Lemmas 5-10 | — | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- The colour `Off` (the initial colour). -/
def cOff : Fin 2 := 0
/-- The colour `Ext`: an extreme point of the hull. -/
def cExt : Fin 2 := 1

/-- The seen points of a coloured view. -/
noncomputable def pts (O : Finset (P × Fin 2)) : Finset P := O.image Prod.fst

/-- `p` is an **extreme point** of the hull of `V`: it is not in the hull of the other points. -/
def IsExt (p : P) (V : Finset P) : Prop := p ∉ convexHull ℝ ((V.erase p : Finset P) : Set P)

/-- `p` is on the **boundary** of the hull of `V`, not at a corner: strictly between `a` and `b`
of `V`, with `V` in the closed half-plane of the line `ab` opposite to the unit normal `n`. -/
def Bdry (p : P) (V : Finset P) (a b n : P) : Prop :=
  a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ p ∈ openSegment ℝ a b ∧ ‖n‖ = 1 ∧ inner ℝ (b - a) n = 0 ∧
    ∀ x ∈ V, inner ℝ (x - p) n ≤ 0

/-- The sine of the direction from `p` to `x` against the line through `p` with normal `n`
(`1` for a point of the line). -/
noncomputable def sineTo (p n x : P) : ℝ :=
  if inner ℝ (x - p) n = 0 then 1 else |inner ℝ (x - p) n| / ‖x - p‖

/-- The length of an outward move (R2). -/
noncomputable def stepLen (p a b n : P) (V : Finset P) : ℝ :=
  min (dist p a) (dist p b) / 4 * ∏ x ∈ V, sineTo p n x

/-- The destination of an outward move (R2). -/
noncomputable def outDest (p a b n : P) (V : Finset P) : P := p + stepLen p a b n V • n

/-- The foot of `p` on the line `cd`. -/
noncomputable def foot (p c d : P) : P :=
  c + (inner ℝ (p - c) (d - c) / inner ℝ (d - c) (d - c)) • (d - c)

/-- `c`, `d` is a **candidate edge** of the interior robot at `p` (R3). -/
def Cand (p : P) (O : Finset (P × Fin 2)) (c d : P) : Prop :=
  (c, cExt) ∈ O ∧ (d, cExt) ∈ O ∧ c ≠ d ∧ foot p c d ∈ openSegment ℝ c d ∧ foot p c d ≠ p ∧
    (∀ x ∈ pts O, inner ℝ (x - foot p c d) (foot p c d - p) ≤ 0) ∧
    (∀ x ∈ O, x.2 = cOff → inner ℝ (x.1 - p) (foot p c d - p) ≤ 0)

/-- `f` is the foot of a **nearest candidate edge** of `p` (R3). -/
def Target (p : P) (O : Finset (P × Fin 2)) (f : P) : Prop :=
  ∃ c d, Cand p O c d ∧ f = foot p c d ∧
    ∀ c' d', Cand p O c' d' → dist p f ≤ dist p (foot p c' d')

open Classical in
/-- **The rule** on the own point `p` and the seen robots `O` (own robot included): the new
colour and the destination. -/
noncomputable def rule (p : P) (O : Finset (P × Fin 2)) : Fin 2 × P :=
  if IsExt p (pts O) then (cExt, p)
  else if h : ∃ a b n, Bdry p (pts O) a b n then
    (cOff, outDest p h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose (pts O))
  else if h : ∃ f, Target p O f then (cOff, h.choose)
  else (cOff, p)

/-- **The outputs the rules R1-R3 permit** on a view. -/
def Allowed (p : P) (O : Finset (P × Fin 2)) (out : Fin 2 × P) : Prop :=
  (IsExt p (pts O) ∧ out = (cExt, p)) ∨
  (¬ IsExt p (pts O) ∧ ∃ a b n, Bdry p (pts O) a b n ∧ out = (cOff, outDest p a b n (pts O))) ∨
  (¬ IsExt p (pts O) ∧ (¬ ∃ a b n, Bdry p (pts O) a b n) ∧ Target p O out.2 ∧ out.1 = cOff) ∨
  (¬ IsExt p (pts O) ∧ (¬ ∃ a b n, Bdry p (pts O) a b n) ∧ (¬ ∃ f, Target p O f) ∧
    out = (cOff, p))

/-- **The rule follows R1-R3** on every view. -/
theorem rule_allowed (p : P) (O : Finset (P × Fin 2)) : Allowed p O (rule p O) := by
  unfold rule
  by_cases h1 : IsExt p (pts O)
  · rw [ite_eq_left h1]
    exact Or.inl ⟨h1, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ a b n, Bdry p (pts O) a b n
    · rw [dite_eq_left h2]
      exact Or.inr (Or.inl ⟨h1, _, _, _, h2.choose_spec.choose_spec.choose_spec, rfl⟩)
    · rw [dite_eq_right h2]
      by_cases h3 : ∃ f, Target p O f
      · rw [dite_eq_left h3]
        exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.choose_spec, rfl⟩))
      · rw [dite_eq_right h3]
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, rfl⟩))

/-- **R1**: an extreme robot turns `Ext` and stays. -/
theorem rule_ext {p : P} {O : Finset (P × Fin 2)} (h : IsExt p (pts O)) :
    rule p O = (cExt, p) := by
  unfold rule
  rw [ite_eq_left h]

/-- **The colour says whether the robot is extreme in its view.** -/
theorem rule_colour (p : P) (O : Finset (P × Fin 2)) :
    (rule p O).1 = cExt ↔ IsExt p (pts O) := by
  have hne : cOff ≠ cExt := by decide
  rcases rule_allowed p O with h | h | h | h
  · rw [h.2]
    exact ⟨fun _ => h.1, fun _ => rfl⟩
  · obtain ⟨h1, a, b, n, -, h2⟩ := h
    rw [h2]
    exact ⟨fun hc => absurd hc hne, fun hc => absurd hc h1⟩
  · obtain ⟨h1, -, -, h2⟩ := h
    rw [h2]
    exact ⟨fun hc => absurd hc hne, fun hc => absurd hc h1⟩
  · obtain ⟨h1, -, -, h2⟩ := h
    rw [h2]
    exact ⟨fun hc => absurd hc hne, fun hc => absurd hc h1⟩

/-- **A robot that is not extreme in its view and leaves its point** makes an outward move (R2)
or goes to the foot of a nearest candidate edge (R3). -/
theorem rule_moves {p : P} {O : Finset (P × Fin 2)} (h : (rule p O).2 ≠ p) :
    (∃ a b n, Bdry p (pts O) a b n ∧ (rule p O).2 = outDest p a b n (pts O)) ∨
      Target p O (rule p O).2 := by
  rcases rule_allowed p O with h1 | h1 | h1 | h1
  · exact absurd (by rw [h1.2]) h
  · obtain ⟨-, a, b, n, hb, h2⟩ := h1
    exact Or.inl ⟨a, b, n, hb, by rw [h2]⟩
  · exact Or.inr h1.2.2.1
  · exact absurd (by rw [h1.2.2.2]) h

/-- A robot of the boundary case R2 is not extreme. -/
theorem not_isExt_of_bdry {p a b n : P} {V : Finset P} (h : Bdry p V a b n) : ¬ IsExt p V := by
  obtain ⟨ha, hb, hab, hp, -⟩ := h
  have hpa : a ≠ p := fun h0 => by
    subst h0
    exact hab (left_mem_openSegment_iff.1 hp)
  have hpb : b ≠ p := fun h0 => by
    subst h0
    exact hab (right_mem_openSegment_iff.1 hp)
  intro hE
  apply hE
  exact segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hpa, ha⟩))
    (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hpb, hb⟩)) (openSegment_subset_segment ℝ a b hp)

/-- The sine is positive. -/
theorem sineTo_pos (p n x : P) : 0 < sineTo p n x := by
  unfold sineTo
  split_ifs with h
  · exact one_pos
  · have hx : x - p ≠ 0 := by
      intro h0
      apply h
      rw [h0, inner_zero_left]
    exact div_pos (abs_pos.2 h) (norm_pos_iff.2 hx)

/-- The sine is at most one (unit normal). -/
theorem sineTo_le_one {p n x : P} (hn : ‖n‖ = 1) : sineTo p n x ≤ 1 := by
  unfold sineTo
  split_ifs with h
  · exact le_rfl
  · have hx : 0 < ‖x - p‖ := by
      refine norm_pos_iff.2 fun h0 => h ?_
      rw [h0, inner_zero_left]
    rw [div_le_one hx]
    have h1 := abs_real_inner_le_norm (x - p) n
    rw [hn, mul_one] at h1
    exact h1

/-- **The outward step is positive.** -/
theorem stepLen_pos {p a b n : P} {V : Finset P} (h : Bdry p V a b n) :
    0 < stepLen p a b n V := by
  obtain ⟨-, -, hab, hp, -⟩ := h
  have hpa : p ≠ a := fun h0 => by
    subst h0
    exact hab (left_mem_openSegment_iff.1 hp)
  have hpb : p ≠ b := fun h0 => by
    subst h0
    exact hab (right_mem_openSegment_iff.1 hp)
  exact mul_pos (div_pos (lt_min (dist_pos.2 hpa) (dist_pos.2 hpb)) (by norm_num))
    (Finset.prod_pos fun x _ => sineTo_pos p n x)

/-- **The outward step is at most a quarter of the gap to the line neighbours times the sine of
every seen robot.** -/
theorem stepLen_le {p a b n : P} {V : Finset P} (hn : ‖n‖ = 1) {x : P} (hx : x ∈ V) :
    stepLen p a b n V ≤ min (dist p a) (dist p b) / 4 * sineTo p n x := by
  unfold stepLen
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (le_min dist_nonneg dist_nonneg) (by norm_num))
  calc ∏ y ∈ V, sineTo p n y = sineTo p n x * ∏ y ∈ V.erase x, sineTo p n y :=
        (Finset.mul_prod_erase V _ hx).symm
    _ ≤ sineTo p n x * 1 :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun y _ => (sineTo_pos p n y).le) (fun y _ => sineTo_le_one hn))
          (sineTo_pos p n x).le
    _ = sineTo p n x := mul_one _

/-- **A robot of the boundary case leaves its point**: every destination the rules permit on a
view with a boundary witness is another point. -/
theorem allowed_bdry_ne {p : P} {O : Finset (P × Fin 2)} {out : Fin 2 × P}
    (h : Allowed p O out) (hb : ∃ a b n, Bdry p (pts O) a b n) : out.2 ≠ p := by
  rcases h with h | h | h | h
  · obtain ⟨a, b, n, hb⟩ := hb
    exact absurd h.1 (not_isExt_of_bdry hb)
  · obtain ⟨-, a, b, n, hb', h2⟩ := h
    rw [h2]
    show outDest p a b n (pts O) ≠ p
    unfold outDest
    intro h0
    have h3 : stepLen p a b n (pts O) • n = 0 := by
      have h5 := congrArg (fun z => z - p) h0
      simpa using h5
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact (stepLen_pos hb').ne' h4
    · have hn := hb'.2.2.2.2.1
      rw [h4, norm_zero] at hn
      exact zero_ne_one hn
  · exact absurd hb h.2.1
  · exact absurd hb h.2.1

/-- **The program**: two colours, `Off` at the start. -/
noncomputable def hullProg : PlaneUniformProgram axes_lights_ssync_nonrigid where
  c := 2
  init := fun _ => false
  initLight := cOff
  compute := fun _ v =>
    (fun _ => false, (rule v.own v.othersLights).1, (rule v.own v.othersLights).2)

/-- The program as an algorithm of the generated model. -/
noncomputable def hullAlgo : model_lights_ssync_nonrigid.Algo :=
  ⟨hullProg, Compose.Parts.uniform_admissible parts_lights_ssync_nonrigid
    axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid rfl hullProg⟩

/-- The program uses two colours. -/
theorem hullProg_c : hullProg.c = 2 := rfl

/-! ## Two run-independent facts -/

/-- **Two robots that move away from each other do not meet** ([DiLuna2017Mutual] Lemma 4.2
p. 29): if `r` and `s` both end at `p`, and neither displacement has a positive inner product
with the direction to the other robot, then `r = s`. -/
theorem no_meet {r s p : P} (h1 : inner ℝ (p - r) (s - r) ≤ 0)
    (h2 : inner ℝ (p - s) (r - s) ≤ 0) : r = s := by
  have e : inner ℝ (s - r) (s - r) = inner ℝ (p - r) (s - r) + inner ℝ (p - s) (r - s) := by
    have e1 : r - s = -(s - r) := by abel
    have e2 : s - r = (p - r) - (p - s) := by abel
    rw [e1, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, ← e2]
  have h : inner ℝ (s - r) (s - r) ≤ 0 := by
    rw [e]
    linarith
  have h0 : s - r = 0 := inner_self_eq_zero.1 (le_antisymm h real_inner_self_nonneg)
  exact (sub_eq_zero.1 h0).symm

/-- **A non-rigid stop** is the point `p + θ (D - p)` for some `0 < θ ≤ 1` (`δ > 0`).  Thin application of `Shared.stopPoint_eq_add_of_pos`. -/
theorem stopPoint_eq_add (p D : P) (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ stopPoint p D τ δ = p + θ • (D - p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.stopPoint_eq_add_of_pos p D τ δ hδ

/-! ## The per-run statements the solver is assembled from -/

/-- The round runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (k : ℕ) (inst : PlaneInstance k) :=
  PlaneRun axes_lights_ssync_nonrigid ((hullProg.run k).at inst.pattern)

/-- A round run is **admitted** on the instance `inst`: it starts in the instance, the schedule
is SSYNC (nonempty rounds, fair), the frames are similarities, no robot is faulty. -/
def RunAdmitted {k : ℕ} (inst : PlaneInstance k) (e : Run k inst) : Prop :=
  Compose.Admitted (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
    goal_lights_ssync_nonrigid) (hullProg.run k) rfl inst e

/-- The positions at round `t`. -/
def pos {k : ℕ} {inst : PlaneInstance k} (e : Run k inst) (t : ℕ) : Config k :=
  fun i => (e.conf t i).1.1

/-- The colours at round `t`. -/
def col {k : ℕ} {inst : PlaneInstance k} (e : Run k inst) (t : ℕ) : Fin k → Fin 2 :=
  fun i => (e.conf t i).1.2

open Classical in
/-- **The view of robot `i` in global coordinates**: the robots it sees (itself included) with
their colours. -/
noncomputable def gview {k : ℕ} (c : Config k) (l : Fin k → Fin 2) (i : Fin k) :
    Finset (P × Fin 2) :=
  (Finset.univ.filter (fun j => j = i ∨ SeesOpaque c i j)).image (fun j => (c j, l j))

/-- **One round in global coordinates** (engine bridge): every robot starts `Off` at its start
point; a robot that is not activated keeps its point and its colour; an activated robot takes a
colour and a destination `D` that the rules permit on its global view, and ends at
`p + θ (D - p)` with `0 < θ ≤ 1`, at `D` itself unless it travelled at least `δ = 1`. -/
def StepStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 2 ≤ k → ∀ e : Run k inst, RunAdmitted inst e →
    (∀ i, pos e 0 i = inst.start i ∧ col e 0 i = cOff) ∧
    ∀ t, Function.Injective (pos e t) → ∀ i,
      (i ∉ e.sched t → pos e (t + 1) i = pos e t i ∧ col e (t + 1) i = col e t i) ∧
      (i ∈ e.sched t → ∃ (D : P) (θ : ℝ),
        Allowed (pos e t i) (gview (pos e t) (col e t) i) (col e (t + 1) i, D) ∧
        0 < θ ∧ θ ≤ 1 ∧ pos e (t + 1) i = pos e t i + θ • (D - pos e t i) ∧
        (pos e (t + 1) i = D ∨ 1 ≤ dist (pos e t i) (pos e (t + 1) i)))

/-- **No collision**: in every admitted run from distinct points the robots are at distinct
points at every round. -/
def SafetyStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 2 ≤ k → Function.Injective inst.start →
    ∀ e : Run k inst, RunAdmitted inst e → ∀ t, Function.Injective (pos e t)

/-- **The robots stop in mutual visibility**: in every admitted run from distinct points there is
a round from which no robot moves and at which every robot sees every other one. -/
def LivenessStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 2 ≤ k → Function.Injective inst.start →
    ∀ e : Run k inst, RunAdmitted inst e →
      ∃ T, (∀ i, Survey.MutualVisibility.StoppedFrom (pos e) i T) ∧
        ∀ i j, i ≠ j → SeesOpaque (pos e T) i j

/-! ## One abstract round, the invariant, and safety -/

/-- Robot `i` is at an **extreme point** of the hull of the configuration `c`. -/
def ExtIn {k : ℕ} (c : Config k) (i : Fin k) : Prop :=
  c i ∉ convexHull ℝ (c '' {j | j ≠ i})

/-- **The invariant**: distinct points, and every `Ext` robot is at an extreme point. -/
def Inv {k : ℕ} (c : Config k) (l : Fin k → Fin 2) : Prop :=
  Function.Injective c ∧ ∀ i, l i = cExt → ExtIn c i

/-- **One round, abstractly**: every robot keeps its point and colour, or takes a colour and a
destination `D` the rules permit on its global view and ends at `p + θ (D - p)`, `0 < θ ≤ 1`, at
`D` itself unless it travelled at least `1`. -/
def RoundRel {k : ℕ} (c : Config k) (l : Fin k → Fin 2) (c' : Config k) (l' : Fin k → Fin 2) :
    Prop :=
  ∀ i, (c' i = c i ∧ l' i = l i) ∨
    ∃ (D : P) (θ : ℝ), Allowed (c i) (gview c l i) (l' i, D) ∧ 0 < θ ∧ θ ≤ 1 ∧
      c' i = c i + θ • (D - c i) ∧ (c' i = D ∨ 1 ≤ dist (c i) (c' i))

/-- **One round keeps the invariant, and a corner stays a corner**: after a round from a
configuration with the invariant, the points are distinct, every `Ext` robot is extreme, and
every robot that was extreme has not moved and is still extreme. -/
def RoundInvStmt : Prop :=
  ∀ (k : ℕ) (c c' : Config k) (l l' : Fin k → Fin 2), RoundRel c l c' l' → Inv c l →
    Inv c' l' ∧ ∀ i, ExtIn c i → c' i = c i ∧ ExtIn c' i

/-- A round of an admitted run is an abstract round. -/
theorem round_of_step (hStep : StepStmt) {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (e : Run k inst) (he : RunAdmitted inst e) (t : ℕ) (hinj : Function.Injective (pos e t)) :
    RoundRel (pos e t) (col e t) (pos e (t + 1)) (col e (t + 1)) := by
  intro i
  have h := (hStep k inst hk e he).2 t hinj i
  by_cases hi : i ∈ e.sched t
  · exact Or.inr (h.2 hi)
  · exact Or.inl (h.1 hi)

/-- **The invariant holds at every round** of an admitted run from distinct points. -/
theorem inv_of_stmts (hR : RoundInvStmt) (hStep : StepStmt) {k : ℕ} {inst : PlaneInstance k}
    (hk : 2 ≤ k) (hinj : Function.Injective inst.start) (e : Run k inst)
    (he : RunAdmitted inst e) : ∀ t, Inv (pos e t) (col e t) := by
  intro t
  induction t with
  | zero =>
      have h0 := (hStep k inst hk e he).1
      refine ⟨fun i j hij => hinj ?_, fun i hi => ?_⟩
      · rw [← (h0 i).1, ← (h0 j).1]
        exact hij
      · rw [(h0 i).2] at hi
        exact absurd hi (by decide)
  | succ t ih =>
      exact (hR k _ _ _ _ (round_of_step hStep hk e he t ih.1) ih).1

/-- **A corner never moves and stays a corner.** -/
theorem ext_stays (hR : RoundInvStmt) (hStep : StepStmt) {k : ℕ} {inst : PlaneInstance k}
    (hk : 2 ≤ k) (hinj : Function.Injective inst.start) (e : Run k inst)
    (he : RunAdmitted inst e) {t : ℕ} {i : Fin k} (hi : ExtIn (pos e t) i) :
    ∀ m, pos e (t + m) i = pos e t i ∧ ExtIn (pos e (t + m)) i := by
  intro m
  induction m with
  | zero => exact ⟨rfl, hi⟩
  | succ m ih =>
      have hinv := inv_of_stmts hR hStep hk hinj e he (t + m)
      have h := (hR k _ _ _ _ (round_of_step hStep hk e he (t + m) hinv.1) hinv).2 i ih.2
      exact ⟨h.1.trans ih.1, h.2⟩

/-- **No collision**, from the engine bridge and the invariance of one round. -/
theorem safety_of_stmts (hR : RoundInvStmt) (hStep : StepStmt) : SafetyStmt :=
  fun _ _ hk hinj e he t => (inv_of_stmts hR hStep hk hinj e he t).1

/-- **The model-level solver from the per-run statements**: the program uses at most two colours
and meets the goal of `model_lights_ssync_nonrigid` on every admitted instance.  With
`u := hullAlgo` this is the body of `Solver.two_colour_solver_exists` (hub task #1723). -/
theorem solver_of_stmts (hS : SafetyStmt) (hL : LivenessStmt) :
    ∀ w : model_lights_ssync_nonrigid.World, model_lights_ssync_nonrigid.admits hullAlgo w →
      model_lights_ssync_nonrigid.coloursAt hullAlgo w ≤ 2 ∧
        model_lights_ssync_nonrigid.Solves hullAlgo w := by
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights_ssync_nonrigid.team k := hwf.1
  have hk : 2 ≤ k := hT
  have hinj : Function.Injective inst.start := hwf.2.2
  have hne : ¬ (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
      goal_lights_ssync_nonrigid).events :=
    fun h => Assumptions.Model.Scheduler.Ssync.eventGuard_iff.1 h.1
  have hrun : Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
      (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid rfl) hullAlgo () k =
      ⟨k, hullProg.run k, hullAlgo.2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  refine ⟨?_, ?_⟩
  · show (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid).colours
      (Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
        (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
        (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
          goal_lights_ssync_nonrigid rfl) hullAlgo () k).2.1.c ≤ 2
    rw [hrun]
    show hullProg.c ≤ 2
    exact le_of_eq hullProg_c
  · show (Compose.modelOf axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
        (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
          goal_lights_ssync_nonrigid)).Solves
      (Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
        (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
        (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
          goal_lights_ssync_nonrigid rfl) hullAlgo () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right hne]
    intro h e he0 hs hf hfa
    have hadm : RunAdmitted inst e := ⟨he0, hs, hf, hfa⟩
    show mutualVisibilityHolds .terminating (pos e)
    exact ⟨hS k inst hk hinj e hadm, hL k inst hk hinj e hadm⟩

/-- The solver from the three pieces: the engine bridge, the invariance of one round, and
liveness. -/
theorem solver_of_pieces (hStep : StepStmt) (hR : RoundInvStmt) (hL : LivenessStmt) :
    ∀ w : model_lights_ssync_nonrigid.World, model_lights_ssync_nonrigid.admits hullAlgo w →
      model_lights_ssync_nonrigid.coloursAt hullAlgo w ≤ 2 ∧
        model_lights_ssync_nonrigid.Solves hullAlgo w :=
  solver_of_stmts (safety_of_stmts hR hStep) hL

/-! ## The statements of the lemmas the pieces are proved from

Stated here so that every piece is a theorem `x : Program.XStmt` over this file. -/

/-- **Every robot is seen, or hidden behind a seen robot in the same direction.** -/
def SeenFirstStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ i j : Fin k, j ≠ i →
    ∃ j', j' ≠ i ∧ SeesOpaque c i j' ∧ ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ c j' - c i = μ • (c j - c i)

/-- **Extreme in the view iff extreme in the hull** ([DiLuna2017Mutual] sect. 2.3 p. 10). -/
def ViewExtStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ (l : Fin k → Fin 2) (i : Fin k),
    IsExt (c i) (pts (gview c l i)) ↔ ExtIn c i

/-- **A closed half-plane through the robot holds its view iff it holds all robots.** -/
def ViewSideStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ (l : Fin k → Fin 2) (i : Fin k) (n : P),
    (∀ x ∈ pts (gview c l i), inner ℝ (x - c i) n ≤ 0) ↔ ∀ j, inner ℝ (c j - c i) n ≤ 0

open Classical in
/-- The robots at extreme points of the hull of `c`. -/
noncomputable def extSet {k : ℕ} (c : Config k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ExtIn c i)

/-- **An outward move adds an extreme point**: in a round from a configuration with the
invariant, if a robot whose view has a boundary witness has moved, there are strictly more
extreme robots. -/
def ExtCountStmt : Prop :=
  ∀ (k : ℕ) (c c' : Config k) (l l' : Fin k → Fin 2), RoundRel c l c' l' → Inv c l →
    ∀ i, (∃ a b n, Bdry (c i) (pts (gview c l i)) a b n) → c' i ≠ c i →
      (extSet c).card < (extSet c').card

/-- **Some interior robot has a candidate edge**: when every extreme robot is `Ext`, no robot is
on the boundary of the hull without being extreme, and some robot is not extreme. -/
def EligibleStmt : Prop :=
  ∀ (k : ℕ) (c : Config k) (l : Fin k → Fin 2), Inv c l →
    (∀ i, ExtIn c i → l i = cExt) →
    (∀ i, ¬ ∃ a b n, Bdry (c i) (pts (gview c l i)) a b n) →
    (∃ i, ¬ ExtIn c i) → ∃ i, ¬ ExtIn c i ∧ ∃ f, Target (c i) (gview c l i) f

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program
