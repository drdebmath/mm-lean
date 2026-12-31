module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedStop
public import MobilityMatters.Survey.PatternFormation.Shared.CompletesNextCommon
public import MobilityMatters.Survey.PatternFormation.Goal
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Pattern formation without agreement: frame-dependent targets and a choice certificate (split of hub task 1732)

The engine for the restubbed `leader_rule` (`AsyncDisorientedAlgorithm.lean`).  A rule `D` need
not commute with reflections: a robot that reads the configuration `S` in the frame `Fr` moves to
`readAt D F S x Fr = Fr.toGlobal (D F (S.map Fr.toLocal) (Fr.toLocal x))`.  The **targets**
`Tgt D F c i` of robot `i` in `c` are these destinations over all frames (`frames = none`: any
similarity, reflections included, re-chosen at every *Look*).  For a rule that commutes with the
orientation-preserving similarities there are at most two (`tgt_orient`): `D` itself and its mirror.

`ChoiceCert` is `BatchCert` (`AsyncDisorientedBatch.lean`) with the adversary choosing among the
targets: in a good configuration a robot either has its own position as only target (it stays) or
does not have it at all (it must move); a robot that has left its position is committed to the
target it moves to (`keepMoved`), one that has not moved keeps its targets (`keepStill`); when
every robot stands at one of its targets, the configuration is good again with a smaller measure
(`next`).  This is what [Cicerone2019Asynchronous] needs when one robot leaves a line of symmetry
and the adversary picks the side (§4, Def. 6; collinear leader starts, hub task 1732 notes).

| Statement | Lean name | Status |
| --- | --- | --- |
| an orientation-equivariant rule has at most two targets: `D` and its mirror | `tgt_orient` | PROVED |
| a choice certificate solves pattern formation in every admitted ASYNC event run of `model_async_disoriented` | `choice_solves` | PROVED (any rule `D` with a `ChoiceCert`; every admitted ASYNC event run of `model_async_disoriented`) |

Suggested proof of `choice_solves`: port `batch_solves` (`AsyncDisorientedBatch.lean`) with the
per-robot invariant read against the targets: a robot at its position in `c` holds readings
between that position and some target in `Tgt D F c j`; a robot that has moved holds readings
between its position and its committed target.  The *Compute* destination in the stored frame is
`stopPoint (cf i).1 (readAt D F (strongSnapshot _) (cf i).1 (a.frames i)) (a.travel i) 1` (the
proof of `move_compute` without the equivariance rewrite).  A robot that has not moved and has
no stay option leaves its position at its next fresh cycle (non-rigid progress `≥ min(1, ·)`);
then it is committed and approaches its target by `≥ min(1, ·)` per cycle.  The final stop is
`stopped_of_stationary` with `readAt` in place of the equivariance (every reading is the robot's
own position when all target sets are `{c i}`).
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- The destination, in global coordinates, of a robot at `x` that reads the configuration `S`
in the frame `Fr`. -/
noncomputable def readAt (D : GlobalRule) (F S : Multiset P) (x : P) (Fr : Frame) : P :=
  Fr.toGlobal (D F (S.map Fr.toLocal) (Fr.toLocal x))

/-- The **targets** of robot `i` in the configuration `c`: its destinations over all frames. -/
def Tgt {k : ℕ} (D : GlobalRule) (F : Multiset P) (c : Config k) (i : Fin k) : Set P :=
  {y | ∃ Fr : Frame, y = readAt D F (strongSnapshot c) (c i) Fr}

/-- The rule commutes with every orientation-preserving similarity of the plane (every frame
without reflection). -/
def IsOrientEquivariant (D : GlobalRule) : Prop :=
  ∀ Fr : Frame, Fr.R.det = 1 → ∀ (F S : Multiset P) (x : P),
    D F (S.map Fr.toLocal) (Fr.toLocal x) = Fr.toLocal (D F S x)

/-- `c'` is an **unfinished intermediate configuration of the move batch from `c`** with the
chosen targets `g`: every robot stands on the segment from its position in `c` to its chosen
target, and some robot has not reached it. -/
def ChoiceIntermediate {k : ℕ} (D : GlobalRule) (F : Multiset P) (c g c' : Config k) : Prop :=
  (∀ i, g i ∈ Tgt D F c i) ∧ (∀ i, c' i ∈ segment ℝ (c i) (g i)) ∧ ∃ i, c' i ≠ g i

/-- A **choice certificate** for the rule `D`, the pattern `F` and `k` robots: `BatchCert` with
the adversary choosing each robot's target among `Tgt`. -/
structure ChoiceCert (D : GlobalRule) (F : Multiset P) (k : ℕ) where
  Good : Config k → Prop
  measure : Config k → ℕ
  start : ∀ c : Config k, Function.Injective c → IsLeaderConfig c → Good c
  stay : ∀ c, Good c → ∀ i, c i ∈ Tgt D F c i → Tgt D F c i = {c i}
  final : ∀ c, Good c → (∀ i, Tgt D F c i = {c i}) → MobilityMatters.Specs.SimilarTo c F
  keepStill : ∀ c, Good c → ∀ g c', ChoiceIntermediate D F c g c' →
    ∀ i, c' i = c i → Tgt D F c' i = Tgt D F c i
  keepMoved : ∀ c, Good c → ∀ g c', ChoiceIntermediate D F c g c' →
    ∀ i, c' i ≠ c i → Tgt D F c' i = {g i}
  next : ∀ c, Good c → ∀ g : Config k, (∀ i, g i ∈ Tgt D F c i) → (∃ i, g i ≠ c i) →
    Good g ∧ measure g < measure c

/-- The frame of the reading in `Fr` relative to the reading in `Fr0`: `Fr.toLocal` is this
frame's `toLocal` after `Fr0.toLocal` (`relFrame_toLocal`). -/
noncomputable def relFrame (Fr Fr0 : Frame) : Frame where
  origin := Fr0.toLocal Fr.origin
  scale := Fr.scale / Fr0.scale
  scale_pos := div_pos Fr.scale_pos Fr0.scale_pos
  R := Fr.R * Fr0.R.transpose
  orthogonal := by
    have h0 : Fr0.R * Fr0.R.transpose = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2)) (A := Fr0.R.transpose)
        (B := Fr0.R)).1 Fr0.orthogonal
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fr.R.transpose, Fr.orthogonal, Matrix.one_mul, h0]

/-- Reading in `Fr` is reading in `Fr0`, then in `relFrame Fr Fr0`. -/
theorem relFrame_toLocal (Fr Fr0 : Frame) (x : P) :
    (relFrame Fr Fr0).toLocal (Fr0.toLocal x) = Fr.toLocal x := by
  have hs : Fr.scale / Fr0.scale * Fr0.scale = Fr.scale := by
    field_simp [Fr0.scale_pos.ne']
  have h : ((relFrame Fr Fr0).toLocal (Fr0.toLocal x)).ofLp = (Fr.toLocal x).ofLp := by
    simp only [relFrame, Frame.toLocal, WithLp.ofLp_toLp, WithLp.ofLp_sub]
    rw [← smul_sub, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, Frame.rot_rot_transpose, smul_smul, hs]
  exact (WithLp.equiv (2 : ENNReal) (Fin 2 → ℝ)).injective h

/-- The global point of a `relFrame` reading. -/
theorem relFrame_toGlobal (Fr Fr0 : Frame) (w : P) :
    Fr.toGlobal ((relFrame Fr Fr0).toLocal w) = Fr0.toGlobal w := by
  have hw : (relFrame Fr Fr0).toLocal w = Fr.toLocal (Fr0.toGlobal w) := by
    rw [← relFrame_toLocal Fr Fr0, Frame.toLocal_toGlobal]
  rw [hw, Frame.toGlobal_toLocal]

/-- A fixed frame (the global one), used to pick some target. -/
noncomputable def choiceFrame0 : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- Every reading is a target. -/
theorem readAt_mem_tgt {k : ℕ} (D : GlobalRule) (F : Multiset P) (c : Config k) (i : Fin k)
    (Fr : Frame) : readAt D F (strongSnapshot c) (c i) Fr ∈ Tgt D F c i := ⟨Fr, rfl⟩

/-- **An orientation-equivariant rule has at most two targets**: `D` itself, and its reading in
any one reflecting frame `Fr0`. -/
theorem tgt_orient (D : GlobalRule) (hD : IsOrientEquivariant D) (F : Multiset P) {k : ℕ}
    (c : Config k) (i : Fin k) (Fr0 : Frame) (h0 : Fr0.R.det = -1) :
    Tgt D F c i ⊆
      {D F (strongSnapshot c) (c i), readAt D F (strongSnapshot c) (c i) Fr0} := by
  rintro y ⟨Fr, rfl⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsq : Fr.R.det * Fr.R.det = 1 := by
    have := congrArg Matrix.det Fr.orthogonal
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.1 hsq with h1 | h1
  · left
    unfold readAt
    rw [hD Fr h1, Frame.toGlobal_toLocal]
  · right
    have hE : (relFrame Fr Fr0).R.det = 1 := by
      show (Fr.R * Fr0.R.transpose).det = 1
      rw [Matrix.det_mul, Matrix.det_transpose, h1, h0]
      norm_num
    have hloc : Fr.toLocal = (relFrame Fr Fr0).toLocal ∘ Fr0.toLocal :=
      funext fun x => (relFrame_toLocal Fr Fr0 x).symm
    unfold readAt
    rw [hloc, ← Multiset.map_map, Function.comp_apply, hD _ hE, relFrame_toGlobal]

/-- **The destination of a *Compute* in the stored frame**: the rule read in that frame,
stopped non-rigidly (`move_compute` without the equivariance). -/
theorem move_computeR {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (a : PlaneAdv k) (i : Fin k) (cf : Fin k → P × Unit)
    (st : planeState axes_async_disoriented.memory) :
    (PlaneAlgo.system axes_async_disoriented (globalAlgo k D F)).move a cf i
      ((PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F)).compute st
        ((PlaneAlgo.system axes_async_disoriented (globalAlgo k D F)).look a cf i)).2.2 =
      stopPoint (cf i).1 (readAt D F (strongSnapshot (fun j => (cf j).1)) (cf i).1 (a.frames i))
        (a.travel i) 1 := by
  show stopPoint (cf i).1 ((a.frames i).toGlobal (D F (Finsupp.toMultiset (Multiset.toFinsupp
    (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i)))
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1 = _
  rw [Multiset.toFinsupp_toMultiset, visiblePositions_unlimited]
  rfl

/-- **A pending move goes to the reading, in the frame of the robot's last *Look*, of the
configuration at that Look**, stopped non-rigidly (`moving_target` for any rule). -/
theorem moving_targetR {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (t : ℕ) (i : Fin k) (y : P) (h : (r.state t).phase i = .moving y) :
    ∃ s < t, r.Looks s i ∧
      y = stopPoint (r.posAt s i) (readAt D F (strongSnapshot (r.posAt s)) (r.posAt s i)
        ((r.adv s).frames i)) ((r.adv s).travel i) 1 ∧
      ∀ u, s < u → u ≤ t → (r.state u).phase i ≠ .idle ∧
        r.posAt u i ∈ segment ℝ (r.posAt s i) y := by
  induction t with
  | zero =>
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase i = .moving y := h
    have hposr := Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm
      axes_async_disoriented (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths
      axes_async_disoriented (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i
    change r.posAt (t + 1) i = r.posAt t i ∨ ∃ y', (r.state t).phase i = .moving y' ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y' ∨ r.posAt (t + 1) i = y') at hposr
    rcases Assemble.PlaneEvents.EState.phase_run (alg := PlaneAlgo.algorithm
      axes_async_disoriented (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths
      axes_async_disoriented (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i
      with h3 | h3 | h3 | ⟨a, cf, h4, h3⟩
    · rw [h2] at h3
      obtain ⟨s, hs, hl, hy, hu⟩ := ih h3.symm
      refine ⟨s, by omega, hl, hy, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · exact hu u hsu (by omega)
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        have hmt := (hu t (by omega) le_rfl).2
        rcases hposr with hp | ⟨y', hy', hp | hp⟩
        · rw [hp]; exact hmt
        · rw [← h3] at hy'
          cases hy'
          exact (convex_segment _ _).segment_subset hmt (right_mem_segment ℝ _ _) hp
        · rw [← h3] at hy'
          cases hy'
          rw [hp]; exact right_mem_segment ℝ _ _
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3
    · rw [h2] at h3
      injection h3 with h3
      obtain ⟨s, hs, hl, ha, hc, hu⟩ := looked_snapshot D F r t i a cf h4
      rw [move_computeR D F a i cf, hc, congrFun hc i, ha] at h3
      have hpos : r.posAt (t + 1) i = r.posAt t i := by
        rcases hposr with hp | ⟨y', hy', -⟩
        · exact hp
        · rw [h4] at hy'; cases hy'
      refine ⟨s, by omega, hl, h3, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · obtain ⟨hph, hp⟩ := hu u hsu (by omega)
        refine ⟨(by rw [hph]; exact fun h' => by cases h'), ?_⟩
        rw [hp]; exact left_mem_segment ℝ _ _
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        rw [hpos, (hu t (by omega) le_rfl).2]; exact left_mem_segment ℝ _ _

/-- A robot that completes a cycle at `b` is idle at `b + 1`, at the end of its move. -/
theorem completes_nextC {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (b : ℕ) (j : Fin k) (y : P)
    (hev : r.ev b = .arrive j) (hph : (r.state b).phase j = .moving y) :
    (r.state (b + 1)).phase j = .idle ∧ r.posAt (b + 1) j = y :=
  completes_next_common r b j y hev hph

open MobilityMatters.Assemble.PlaneEvents in
/-- The **per-robot invariant of the batch from `c` with the choice `g`** at time `t`: robot `j`
stands between its position in `c` and its chosen target `g j`; a held snapshot was taken where
the robot stands and its reading (in the stored frame) lies between the robot and `g j`; a pending
move goes to a point between the robot and `g j`. -/
def ChoiceInvAt {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g : Config k) (t : ℕ)
    (j : Fin k) : Prop :=
  Wbtw ℝ (c j) (r.posAt t j) (g j) ∧
  (∀ (a : PlaneAdv k) (cf : Fin k → P × Unit), (r.state t).phase j = .looked a cf →
    (cf j).1 = r.posAt t j ∧
    Wbtw ℝ (c j) (r.posAt t j)
      (readAt D F (strongSnapshot fun l => (cf l).1) (cf j).1 (a.frames j)) ∧
    Wbtw ℝ (c j) (readAt D F (strongSnapshot fun l => (cf l).1) (cf j).1 (a.frames j)) (g j)) ∧
  (∀ y : P, (r.state t).phase j = .moving y →
    Wbtw ℝ (c j) (r.posAt t j) y ∧ Wbtw ℝ (c j) y (g j))

open Classical in
/-- The choice after the event at `t`: a robot that looks from its position in `c` is now
committed to its reading; every other robot keeps its choice. -/
noncomputable def nextChoice {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g : Config k) (t : ℕ)
    (j : Fin k) : P :=
  if r.Looks t j ∧ r.posAt t j = c j then
    readAt D F (strongSnapshot (r.posAt t)) (r.posAt t j) ((r.adv t).frames j)
  else g j

theorem nextChoice_mem {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g : Config k) (t : ℕ)
    (hg : ∀ i, g i ∈ Tgt D F c i)
    (hat : ∀ i Fr, r.posAt t i = c i →
      readAt D F (strongSnapshot (r.posAt t)) (r.posAt t i) Fr ∈ Tgt D F c i)
    (i : Fin k) : nextChoice D F r c g t i ∈ Tgt D F c i := by
  unfold nextChoice
  split_ifs with h
  · exact hat i _ h.2
  · exact hg i

theorem nextChoice_eq_of_ne {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g : Config k) (t : ℕ)
    (j : Fin k) (h : r.posAt t j ≠ c j) : nextChoice D F r c g t j = g j := by
  unfold nextChoice
  split_ifs with hc; exacts [absurd hc.2 h, rfl]

/-- **One event keeps the invariant** (with the updated choice), and no robot moves away from
its chosen target, provided a robot at its position in `c` reads a target of `c` and a robot that
has left reads its choice. -/
theorem choice_step {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g : Config k) (t : ℕ)
    (hI : ∀ j, ChoiceInvAt D F r c g t j)
    (_hat : ∀ i Fr, r.posAt t i = c i →
      readAt D F (strongSnapshot (r.posAt t)) (r.posAt t i) Fr ∈ Tgt D F c i)
    (haway : ∀ i Fr, r.posAt t i ≠ c i →
      readAt D F (strongSnapshot (r.posAt t)) (r.posAt t i) Fr = g i)
    (j : Fin k) :
    ChoiceInvAt D F r c (nextChoice D F r c g t) (t + 1) j ∧
      dist (r.posAt (t + 1) j) (nextChoice D F r c g t j) ≤
        dist (r.posAt t j) (nextChoice D F r c g t j) := by
  obtain ⟨ha, hb, hc⟩ := hI j
  have hposr := Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes_async_disoriented
    (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths axes_async_disoriented
    (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) j
  change r.posAt (t + 1) j = r.posAt t j ∨ ∃ y', (r.state t).phase j = .moving y' ∧
    (r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y' ∨ r.posAt (t + 1) j = y') at hposr
  have hpos : r.posAt (t + 1) j = r.posAt t j ∨ ∃ y', (r.state t).phase j = .moving y' ∧
      Wbtw ℝ (r.posAt t j) (r.posAt (t + 1) j) y' := by
    rcases hposr with h | ⟨y', hy', h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y', hy', mem_segment_iff_wbtw.1 h⟩
    · refine Or.inr ⟨y', hy', ?_⟩
      rw [h]; exact wbtw_self_right ℝ _ _
  have hnotmov : (∀ y, (r.state t).phase j ≠ .moving y) → r.posAt (t + 1) j = r.posAt t j := by
    intro hn
    rcases hpos with h | ⟨y', hy', -⟩
    · exact h
    · exact absurd hy' (hn y')
  by_cases hL : r.Looks t j ∧ r.posAt t j = c j
  · have hg' : nextChoice D F r c g t j =
        readAt D F (strongSnapshot (r.posAt t)) (r.posAt t j) ((r.adv t).frames j) := by
      unfold nextChoice
      split_ifs; rfl
    obtain ⟨⟨hev, hidle⟩, hcj⟩ := hL
    have hq : r.posAt (t + 1) j = r.posAt t j :=
      hnotmov (fun y hy => by rw [hidle] at hy; cases hy)
    have hs : r.state (t + 1) = (r.state t).run
        (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async_disoriented
          (globalAlgo k D F)) (r.adv t) (r.ev t) := rfl
    have hph1 : (r.state (t + 1)).phase j = .looked (r.adv t) (r.state t).seen := by
      rw [hs, hev]; simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hidle]
    unfold ChoiceInvAt
    rw [hg', hq]
    refine ⟨⟨?_, ?_, ?_⟩, le_rfl⟩
    · rw [hcj]; exact wbtw_self_left ℝ _ _
    · intro a cf hph
      rw [hph1] at hph
      cases hph
      refine ⟨rfl, ?_, wbtw_self_right ℝ _ _⟩
      rw [hcj]; exact wbtw_self_left ℝ _ _
    · intro y hy
      rw [hph1] at hy; cases hy
  · have hg' : nextChoice D F r c g t j = g j := by
      unfold nextChoice
      split_ifs; rfl
    unfold ChoiceInvAt
    rw [hg']
    have hA : Wbtw ℝ (c j) (r.posAt (t + 1) j) (g j) ∧
        dist (r.posAt (t + 1) j) (g j) ≤ dist (r.posAt t j) (g j) := by
      rcases hpos with h | ⟨y', hy', hw⟩
      · rw [h]; exact ⟨ha, le_rfl⟩
      · obtain ⟨h1, h2⟩ := hc y' hy'
        have hpyg := h2.trans_left_right h1
        have hpqg := hpyg.trans_left hw
        have hcqy := h1.trans_right hw
        refine ⟨h2.trans_left hcqy, ?_⟩
        have := hpqg.dist_add_dist
        linarith [dist_nonneg (x := r.posAt t j) (y := r.posAt (t + 1) j)]
    refine ⟨⟨hA.1, ?_, ?_⟩, hA.2⟩
    · intro a cf hph
      have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
          (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
          (r.ev t)).phase j = .looked a cf := hph
      rcases looked_step (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
          (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
          (r.state t) (r.ev t) j a cf h2 with h | ⟨hev, hidle, rfl, rfl⟩
      · have hq := hnotmov (fun y hy => by rw [h] at hy; cases hy)
        rw [hq]; exact hb a cf h
      · have hq := hnotmov (fun y hy => by rw [hidle] at hy; cases hy)
        have hne : r.posAt t j ≠ c j := fun h => hL ⟨⟨hev, hidle⟩, h⟩
        have hx := haway j ((r.adv t).frames j) hne
        rw [hq]
        refine ⟨rfl, ?_, ?_⟩
        · show Wbtw ℝ (c j) (r.posAt t j)
            (readAt D F (strongSnapshot (r.posAt t)) (r.posAt t j) ((r.adv t).frames j))
          rw [hx]; exact ha
        · show Wbtw ℝ (c j)
            (readAt D F (strongSnapshot (r.posAt t)) (r.posAt t j) ((r.adv t).frames j)) (g j)
          rw [hx]; exact wbtw_self_right ℝ _ _
    · intro y' hph
      have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
          (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
          (r.ev t)).phase j = .moving y' := hph
      rcases Assemble.PlaneEvents.EState.phase_run (alg := PlaneAlgo.algorithm
        axes_async_disoriented (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths
        axes_async_disoriented (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) j
        with h3 | h3 | h3 | ⟨a, cf, h4, h3⟩
      · rw [h2] at h3
        have hmov := hc y' h3.symm
        rcases hpos with h | ⟨y'', hy'', hw⟩
        · rw [h]; exact hmov
        · rw [← h3] at hy''
          cases hy''
          exact ⟨hmov.1.trans_right hw, hmov.2⟩
      · rw [h2] at h3; cases h3
      · rw [h2] at h3; cases h3
      · rw [h2] at h3
        injection h3 with h3
        rw [move_computeR D F a j cf] at h3
        have hq := hnotmov (fun y hy => by rw [h4] at hy; cases hy)
        obtain ⟨hcf1, hb1, hb2⟩ := hb a cf h4
        rw [hq, h3]
        have hw : Wbtw ℝ (r.posAt t j)
            (stopPoint (cf j).1 (readAt D F (strongSnapshot fun l => (cf l).1) (cf j).1
              (a.frames j)) (a.travel j) 1)
            (readAt D F (strongSnapshot fun l => (cf l).1) (cf j).1 (a.frames j)) := by
          rw [← hcf1]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
        exact ⟨hb1.trans_right_left hw, hb2.trans_left (hb1.trans_right hw)⟩

/-- In an unfinished batch of a good configuration, a robot at its position in `c` reads a
target of `c` (`keepStill`) and a robot that has left reads its choice (`keepMoved`). -/
theorem choice_hyps {k : ℕ} (D : GlobalRule) (F : Multiset P) (cert : ChoiceCert D F k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c : Config k)
    (hG : cert.Good c) (g : Config k) (hg : ∀ i, g i ∈ Tgt D F c i) (t : ℕ)
    (hI : ∀ j, ChoiceInvAt D F r c g t j) (hun : ∃ i, r.posAt t i ≠ g i) :
    (∀ i Fr, r.posAt t i = c i →
      readAt D F (strongSnapshot (r.posAt t)) (r.posAt t i) Fr ∈ Tgt D F c i) ∧
    (∀ i Fr, r.posAt t i ≠ c i →
      readAt D F (strongSnapshot (r.posAt t)) (r.posAt t i) Fr = g i) := by
  have CI : ChoiceIntermediate D F c g (r.posAt t) :=
    ⟨hg, fun i => mem_segment_iff_wbtw.2 (hI i).1, hun⟩
  refine ⟨fun i Fr h => ?_, fun i Fr h => ?_⟩
  · rw [← cert.keepStill c hG g _ CI i h]
    exact readAt_mem_tgt D F (r.posAt t) i Fr
  · have hm := readAt_mem_tgt D F (r.posAt t) i Fr
    rw [cert.keepMoved c hG g _ CI i h] at hm
    exact Set.mem_singleton_iff.1 hm

/-- **When every robot stands at its choice, the invariant holds for the next batch** (from the
choice, with any new choice): a stale reading or move leads to the robot's own position. -/
theorem choice_rebase {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (c g g2 : Config k) (t : ℕ)
    (hI : ∀ j, ChoiceInvAt D F r c g t j) (hdone : ∀ j, r.posAt t j = g j) (j : Fin k) :
    ChoiceInvAt D F r g g2 t j := by
  obtain ⟨-, hb, hc⟩ := hI j
  refine ⟨?_, ?_, ?_⟩
  · rw [hdone j]; exact wbtw_self_left ℝ _ _
  · intro a cf hph
    obtain ⟨h0, h1, h2⟩ := hb a cf hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    rw [hdone j, ← hx]
    exact ⟨h0.trans (hdone j), wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩
  · intro y hph
    obtain ⟨h1, h2⟩ := hc y hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    rw [hdone j, ← hx]
    exact ⟨wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩

/-- **Every batch ends**: from an invariant time of the batch from a good `c`, some later time
has every robot at its choice, with the invariant holding. -/
theorem choice_ends {k : ℕ} (D : GlobalRule) (F : Multiset P) (cert : ChoiceCert D F k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i)
    (c : Config k) (hG : cert.Good c) (t0 : ℕ) (g0 : Config k)
    (hg0 : ∀ i, g0 i ∈ Tgt D F c i) (hI0 : ∀ j, ChoiceInvAt D F r c g0 t0 j) :
    ∃ T ≥ t0, ∃ g : Config k, (∀ i, g i ∈ Tgt D F c i) ∧ (∀ j, ChoiceInvAt D F r c g T j) ∧
      ∀ j, r.posAt T j = g j := by
  by_contra hne
  push Not at hne
  have hstep1 : ∀ T ≥ t0, ∀ g : Config k, (∀ i, g i ∈ Tgt D F c i) →
      (∀ j, ChoiceInvAt D F r c g T j) →
      (∀ i, nextChoice D F r c g T i ∈ Tgt D F c i) ∧
      (∀ j, ChoiceInvAt D F r c (nextChoice D F r c g T) (T + 1) j) ∧
      (∀ j, dist (r.posAt (T + 1) j) (nextChoice D F r c g T j) ≤
        dist (r.posAt T j) (nextChoice D F r c g T j)) ∧
      ∀ j, r.posAt T j ≠ c j → nextChoice D F r c g T j = g j := by
    intro T hT g hg hI
    obtain ⟨hat, haway⟩ := choice_hyps D F cert r c hG g hg T hI (hne T hT g hg hI)
    exact ⟨nextChoice_mem D F r c g T hg hat,
      fun j => (choice_step D F r c g T hI hat haway j).1,
      fun j => (choice_step D F r c g T hI hat haway j).2,
      fun j hj => nextChoice_eq_of_ne D F r c g T j hj⟩
  have hex : ∀ m, ∃ g : Config k, (∀ i, g i ∈ Tgt D F c i) ∧
      ∀ j, ChoiceInvAt D F r c g (t0 + m) j := by
    intro m
    induction m with
    | zero => exact ⟨g0, hg0, hI0⟩
    | succ m ih =>
      obtain ⟨g, hg, hI⟩ := ih
      obtain ⟨h1, h2, -, -⟩ := hstep1 (t0 + m) (by omega) g hg hI
      exact ⟨_, h1, h2⟩
  have hexT : ∀ T ≥ t0, ∃ g : Config k, (∀ i, g i ∈ Tgt D F c i) ∧
      ∀ j, ChoiceInvAt D F r c g T j := by
    intro T hT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    exact hex m
  -- a robot that has left its position in `c` never comes back
  have hperm : ∀ T ≥ t0, ∀ j, r.posAt T j ≠ c j → r.posAt (T + 1) j ≠ c j := by
    intro T hT j hj hc'
    obtain ⟨g, hg, hI⟩ := hexT T hT
    obtain ⟨-, -, hd, heq⟩ := hstep1 T hT g hg hI
    have hd' := hd j
    rw [heq j hj, hc'] at hd'
    have h1 := (hI j).1.dist_add_dist
    have h2 : 0 < dist (c j) (r.posAt T j) := dist_pos.2 (Ne.symm hj)
    linarith
  have hpermLe : ∀ T T', t0 ≤ T → T ≤ T' → ∀ j, r.posAt T j ≠ c j → r.posAt T' j ≠ c j := by
    intro T T' hT hTT' j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hTT'
    induction m with
    | zero => exact hj
    | succ m ih => exact hperm (T + m) (by omega) j (ih (by omega))
  -- a robot without its own position among its targets leaves it after one fresh cycle
  have hlate : ∀ j, ∃ T ≥ t0, c j ∉ Tgt D F c j → r.posAt T j ≠ c j := by
    intro j
    by_cases hj : c j ∈ Tgt D F c j
    · exact ⟨t0, le_rfl, fun h => absurd hj h⟩
    · obtain ⟨b1, hb1, hev1, y1, hph1⟩ := hfair j t0
      obtain ⟨b2, hb2, hev2, y2, hph2⟩ := hfair j (b1 + 1)
      have hidle1 := (completes_nextC D F r b1 j y1 hev1 hph1).1
      obtain ⟨s, hs, hl, hy, hu⟩ := moving_targetR D F r b2 j y2 hph2
      have hsb : b1 + 1 ≤ s := by
        by_contra hlt
        exact (hu (b1 + 1) (by omega) hb2).1 hidle1
      have harr := (completes_nextC D F r b2 j y2 hev2 hph2).2
      refine ⟨b2 + 1, by omega, fun _ => ?_⟩
      by_cases hps : r.posAt s j = c j
      · obtain ⟨g, hg, hI⟩ := hexT s (by omega)
        have hmem := (choice_hyps D F cert r c hG g hg s hI (hne s (by omega) g hg hI)).1 j
          ((r.adv s).frames j) hps
        have hRc : readAt D F (strongSnapshot (r.posAt s)) (r.posAt s j) ((r.adv s).frames j)
            ≠ c j := by
          intro h; rw [h] at hmem; exact hj hmem
        rw [harr, hy]
        rcases stopPoint_reaches_or_far (r.posAt s j)
            (readAt D F (strongSnapshot (r.posAt s)) (r.posAt s j) ((r.adv s).frames j))
            ((r.adv s).travel j) 1 with h | h
        · rw [h]; exact hRc
        · intro h'
          rw [h', hps, dist_self] at h
          linarith
      · exact hpermLe s (b2 + 1) (by omega) (by omega) j hps
  choose Tj hTj using hlate
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = t0 + Finset.univ.sup Tj := ⟨_, rfl⟩
  have haway : ∀ T ≥ T1, ∀ j, c j ∉ Tgt D F c j → r.posAt T j ≠ c j := by
    intro T hT j hj
    have hle : Tj j ≤ T := le_trans (Finset.le_sup (Finset.mem_univ j)) (by omega)
    exact hpermLe (Tj j) T (hTj j).1 hle j ((hTj j).2 hj)
  -- from `T1` on, the choice is fixed
  obtain ⟨gs, hgs, hIs⟩ := hexT T1 (by omega)
  have hnext : ∀ T ≥ T1, (∀ j, ChoiceInvAt D F r c gs T j) → nextChoice D F r c gs T = gs := by
    intro T hT hI
    obtain ⟨hv, -, -, heq⟩ := hstep1 T (by omega) gs hgs hI
    funext j
    by_cases hj : c j ∈ Tgt D F c j
    · have hst := cert.stay c hG j hj
      have h1 := hv j
      have h2 := hgs j
      rw [hst] at h1 h2
      exact (Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm
    · exact heq j (haway T hT j hj)
  have hfixI : ∀ m, ∀ j, ChoiceInvAt D F r c gs (T1 + m) j := by
    intro m
    induction m with
    | zero => exact hIs
    | succ m ih =>
      have h := (hstep1 (T1 + m) (by omega) gs hgs ih).2.1
      rw [hnext (T1 + m) (by omega) ih] at h
      exact h
  have hfixT : ∀ T ≥ T1, ∀ j, ChoiceInvAt D F r c gs T j := by
    intro T hT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    exact hfixI m
  have hmono1 : ∀ T ≥ T1, ∀ j, dist (r.posAt (T + 1) j) (gs j) ≤ dist (r.posAt T j) (gs j) := by
    intro T hT j
    have h := (hstep1 T (by omega) gs hgs (hfixT T hT)).2.2.1 j
    rw [hnext T hT (hfixT T hT)] at h
    exact h
  have hmono : ∀ j a b, T1 ≤ a → a ≤ b → dist (r.posAt b j) (gs j) ≤ dist (r.posAt a j) (gs j) := by
    intro j a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hmono1 (a + m) (by omega) j).trans (ih (by omega))
  -- some robot never reaches its choice
  obtain ⟨j, hj⟩ : ∃ j, ∀ T ≥ T1, r.posAt T j ≠ gs j := by
    by_contra h
    push Not at h
    choose tj htj using h
    obtain ⟨T, hT⟩ : ∃ T, T = T1 + Finset.univ.sup tj := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := hne T (by omega) gs hgs (hfixT T (by omega))
    apply hi
    have hle : tj i ≤ T := le_trans (Finset.le_sup (Finset.mem_univ i)) (by omega)
    have := hmono i (tj i) T (htj i).1 hle
    rw [(htj i).2, dist_self] at this
    exact dist_le_zero.1 this
  -- that robot must move: its own position is not a target
  have hjm : c j ∉ Tgt D F c j := by
    intro hjt
    have h1 := hgs j
    rw [cert.stay c hG j hjt] at h1
    have h1' : gs j = c j := Set.mem_singleton_iff.1 h1
    have hw := (hfixT T1 le_rfl j).1
    rw [h1'] at hw
    exact hj T1 le_rfl (by rw [h1']; exact (wbtw_self_iff ℝ).1 hw)
  -- every fresh cycle brings it at least `1` closer
  have hstep : ∀ T ≥ T1, ∃ T' ≥ T1,
      dist (r.posAt T' j) (gs j) ≤ dist (r.posAt T j) (gs j) - 1 := by
    intro T hT
    obtain ⟨b1, hb1, hev1, y1, hph1⟩ := hfair j T
    obtain ⟨b2, hb2, hev2, y2, hph2⟩ := hfair j (b1 + 1)
    have hidle1 := (completes_nextC D F r b1 j y1 hev1 hph1).1
    obtain ⟨s, hs, hl, hy, hu⟩ := moving_targetR D F r b2 j y2 hph2
    have hsb : b1 + 1 ≤ s := by
      by_contra hlt
      exact (hu (b1 + 1) (by omega) hb2).1 hidle1
    have hsI := hfixT s (by omega)
    have hx : readAt D F (strongSnapshot (r.posAt s)) (r.posAt s j) ((r.adv s).frames j) = gs j :=
      (choice_hyps D F cert r c hG gs hgs s hsI (hne s (by omega) gs hgs hsI)).2 j _
        (haway s (by omega) j hjm)
    have hy' : y2 = stopPoint (r.posAt s j) (gs j) ((r.adv s).travel j) 1 := by
      rw [hy, hx]
    have harr := (completes_nextC D F r b2 j y2 hev2 hph2).2
    refine ⟨b2 + 1, by omega, ?_⟩
    rw [harr]
    rcases stopPoint_reaches_or_far (r.posAt s j) (gs j) ((r.adv s).travel j) 1 with h | h
    · exact absurd (harr.trans (hy'.trans h)) (hj (b2 + 1) (by omega))
    · rw [← hy'] at h
      have hw : Wbtw ℝ (r.posAt s j) y2 (gs j) := by
        rw [hy']; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      have := hw.dist_add_dist
      have := hmono j T s hT (by omega)
      linarith
  have hiter : ∀ n : ℕ, ∃ T ≥ T1,
      dist (r.posAt T j) (gs j) ≤ dist (r.posAt T1 j) (gs j) - n := by
    intro n
    induction n with
    | zero => exact ⟨T1, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨T, hT, hd⟩ := ih
      obtain ⟨T', hT', hd'⟩ := hstep T hT
      exact ⟨T', hT', by push_cast; linarith⟩
  obtain ⟨T, -, hd⟩ := hiter (⌊dist (r.posAt T1 j) (gs j)⌋₊ + 1)
  have := Nat.lt_floor_add_one (dist (r.posAt T1 j) (gs j))
  push_cast at hd
  linarith [dist_nonneg (x := r.posAt T j) (y := gs j)]

/-- **The batches of a choice certificate end in the pattern**: from an invariant time of the
batch from a good configuration, the run forms the pattern and stops. -/
theorem choice_goal {k : ℕ} (D : GlobalRule) (F : Multiset P) (cert : ChoiceCert D F k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) :
    ∀ m, ∀ (c g : Config k) (t : ℕ), cert.measure c = m → cert.Good c →
      (∀ i, g i ∈ Tgt D F c i) → (∀ j, ChoiceInvAt D F r c g t j) →
      GoalTerminating r.posAt F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c g t hm hG hg hI
  by_cases hfin : ∀ i, c i ∈ Tgt D F c i
  · have hT : ∀ i, Tgt D F c i = {c i} := fun i => cert.stay c hG i (hfin i)
    have hgc : ∀ g' : Config k, (∀ i, g' i ∈ Tgt D F c i) → g' = c := by
      intro g' hg'
      funext i
      have h := hg' i
      rw [hT i] at h
      exact Set.mem_singleton_iff.1 h
    rw [hgc g hg] at hI
    have hall : ∀ m' : ℕ, ∀ j, ChoiceInvAt D F r c c (t + m') j := by
      intro m'
      induction m' with
      | zero => exact hI
      | succ m' ih' =>
        have hpc : r.posAt (t + m') = c := funext fun j => (wbtw_self_iff ℝ).1 (ih' j).1
        have hat : ∀ i Fr, r.posAt (t + m') i = c i →
            readAt D F (strongSnapshot (r.posAt (t + m'))) (r.posAt (t + m') i) Fr
              ∈ Tgt D F c i := by
          intro i Fr _
          rw [hpc]; exact readAt_mem_tgt D F c i Fr
        have haw : ∀ i Fr, r.posAt (t + m') i ≠ c i →
            readAt D F (strongSnapshot (r.posAt (t + m'))) (r.posAt (t + m') i) Fr = c i := by
          intro i Fr h
          exact absurd (congrFun hpc i) h
        have hn := hgc _ (nextChoice_mem D F r c c (t + m') hfin hat)
        intro j
        have h := (choice_step D F r c c (t + m') ih' hat haw j).1
        rw [hn] at h
        exact h
    have hpos : ∀ t' ≥ t, r.posAt t' = c := by
      intro t' ht'
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le ht'
      exact funext fun j => (wbtw_self_iff ℝ).1 (hall m' j).1
    refine ⟨t, fun i t' ht' => ?_, ?_⟩
    · rw [hpos t' ht', hpos t le_rfl]
    · rw [hpos t le_rfl]
      exact cert.final c hG hT
  · push Not at hfin
    obtain ⟨i0, hi0⟩ := hfin
    obtain ⟨T, -, g', hg', hIT, hdone⟩ := choice_ends D F cert r hfair c hG t g hg hI
    have hmv : ∃ i, g' i ≠ c i := ⟨i0, fun h => hi0 (by rw [← h]; exact hg' i0)⟩
    obtain ⟨hG', hlt⟩ := cert.next c hG g' hg' hmv
    exact ih _ (hm ▸ hlt) g' (fun i => readAt D F (strongSnapshot g') (g' i) choiceFrame0) T rfl
      hG' (fun i => readAt_mem_tgt D F g' i choiceFrame0)
      (choice_rebase D F r c g' _ T hIT hdone)

/-- **A choice certificate solves pattern formation in every admitted ASYNC event run of
`model_async_disoriented`** (terminating reading, reflections allowed), for any rule `D`. -/
theorem choice_solves {k : ℕ} (D : GlobalRule) (w : PlaneWorld)
    (h : w.1 = k) (cert : ChoiceCert D w.2.pattern k)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D w.2.pattern)) (d : PlaneEventCrash r)
    (hinj : Function.Injective w.2.start) (hlead : IsLeaderConfig w.2.start)
    (hadm : parts_async_disoriented.eventAdmitted axes_async_disoriented
      (PlaneInstance.initialConf axes_async_disoriented (globalAlgo k D w.2.pattern) h w.2) r d) :
    GoalTerminating r.posAt w.2.pattern := by
  obtain ⟨k', inst⟩ := w
  dsimp only at h
  subst h
  have hcr : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hadm.2.2.1
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hfair : ∀ i T, ∃ t ≥ T, r.Completes t i := fun i =>
    hadm.2.2.2.1 i (by rw [hcr]; exact Set.notMem_empty i)
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i)
  have hc0 : r.posAt 0 = inst.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hadm.1]
    rfl
  have hG : cert.Good (r.posAt 0) := by
    rw [hc0]; exact cert.start _ hinj hlead
  refine choice_goal D _ cert r hfair _ (r.posAt 0)
    (fun i => readAt D _ (strongSnapshot (r.posAt 0)) (r.posAt 0 i) choiceFrame0) 0 rfl hG
    (fun i => readAt_mem_tgt D _ (r.posAt 0) i choiceFrame0) fun j => ⟨?_, ?_, ?_⟩
  · exact wbtw_self_left ℝ _ _
  · intro a cf hph
    exact absurd hph (by simp [Assemble.PlaneEvents.ERun.state])
  · intro y hph
    exact absurd hph (by simp [Assemble.PlaneEvents.ERun.state])

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
