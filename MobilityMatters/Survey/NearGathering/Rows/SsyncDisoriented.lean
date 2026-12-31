module

public import MobilityMatters.Survey.NearGathering.SsyncDisorientedModel
public import MobilityMatters.Plane.GoToCentre
public import MobilityMatters.Survey.NearGathering.Contracting.PTau
public import MobilityMatters.Survey.NearGathering.Contracting.CollisionFree
public import MobilityMatters.Survey.NearGathering.Contracting.Epochs

@[expose] public section

/-!
# Near-gathering, SSYNC, disoriented robots: [Castenow2022Unifying] Theorem 18 and the two rows

Hub task 6835 (S5 of the plan in `Survey/NearGathering/SsyncDisorientedModel.lean`): the assembly of
S1 (`Plane/GoToCentre.lean`), S2 (`Contracting/PTau.lean`), S3 (`Contracting/CollisionFree.lean`) and
S4 (`Contracting/Epochs.lean`) over the plane engine.  Scale: `V = 1`.

[Castenow2022Unifying] Theorem 18, p. 23:42: "Let `2/3 V ≥ τ > 0` and `0.5 > ε > 0`.  For every
λ-contracting gathering protocol `P` there exists the protocol `P^cl(P, τ, ε)`", collisionless,
λ'-contracting, with viewing range `V + τ`, which "results in a near-gathering with diameter `≤ τ` of
all robots in `32 π Δ² / (λ'² τ) ∈ O(Δ²)` epochs, if `UBG_V(0)` is connected".

| source | Lean name | status |
|---|---|---|
| Theorem 18, pp. 23:13, 23:42, as `Theorem18At τ`, every `0 < τ ≤ 2/3` | `theorem18` | PROVED (own constant in `O(Δ₀²)`) |
| row `Castenow2022Unifying_ssync_disoriented_0` | `obligation_Castenow2022Unifying_ssync_disoriented_0` | PROVED |
| survey optimality, colours | `obligation_optimal_colours_ssync_disoriented` | PROVED (the lower half `0 ≤ colours` is trivial) |
| Theorem 18 for a class of protocols, final diameter `≤ τ` | `theorem18_runs`, `theorem18_class` | PROVED (CONDITIONAL: the class has two edge bounds more than the paper's, see below) |
| Theorem 18 for every λ-contracting gathering protocol | none | NOT STATED |
| the constant `32 π / (λ'² τ)` | none | NOT STATED (see below) |
| Theorems 13 and 14, p. 23:12, GtC is in the class | `gtc_class`, `gtc_invariant` | PROVED with `λ = 1/4` |
| invariance, p. 23:8, of `P^cl` | `target_frame` | PROVED |
| Lemma 19, p. 23:16, as used by the stop test | `stop_iff` | PROVED |
| Lemma 35, p. 23:38, a robot computes its end point from its view | `target_eq` | PROVED |
| Lemma 40, p. 23:38, over a whole run | `Round.injective`, `run_invariant` | PROVED |
| Lemma 42, p. 23:42, with the paper's `λ' = λ · τ / (4 (1 + τ)) · (1 - ε)` | `target_centred` | PROVED for the class, while the diameter exceeds `τ` |
| Lemma 43, p. 23:42, over a whole run | `Round.connected`, `run_invariant` | PROVED for the class |

**Program** (`prog`, `target`).  A robot whose view (range `1 + τ`) has diameter at most `τ` stays.
Every other robot computes the potential targets of `P_τ` (Algorithm 3) for the robots it sees and
goes to the end point of Algorithm 1.  For the rows `P` is GtC, `ε = 1/4` and `τ = 1/2`.  No colour,
no memory.

**Proof.**
* `target_frame`, `step_position`: the program gives the same point in every frame of unit scale
  (rotations and reflections may change at every activation), so a round of the engine is a `Round`
  in the plane.  The unit of distance is known in the model (`V` and `τ` are constants).
* `stop_iff`: while `UBG_1` is connected, a robot stops exactly when the whole team has diameter at
  most `τ`, so all robots have the same answer.
* `Round.on_vector`, `Round.connected`: every robot stays on its collision vector.  The four ends of
  the vectors of an edge are pairwise within `1`, hence all points of the two vectors are.
* `Round.contracting`: the end point is the midpoint of a segment of length at least
  `reach = (1 - ε) λ τ / 2` in the hull of the team, so S4 applies.

**Declared deviations** (approved in the contract of hub task 6827).
* `EdgeSafeContracting` asks for the two edge bounds that the proof of Lemma 43 uses and Definition 2
  (p. 23:8) does not state.  GtC satisfies them, so the rows are not affected.
* The stop test is not in Algorithms 1 to 3; it is described on pp. 23:5-6.  For this reason
  `target_centred` is stated while the diameter exceeds `τ`.
* Time: `epochs = (⌊4 / reach²⌋ + 1) (⌈Δ₀⌉² + 1)`, by the midpoint inequality of S4 instead of
  Lemmas 20, 22 and 41.  It is `O(Δ₀²)`, with another constant than the paper's.
* The survey's lower bound `Ω(Δ₀²)` is not treated here.
* Rigid moves, teams of at least two robots: see the model file.
-/

namespace MobilityMatters.Survey.NearGathering.RowsSsyncDisoriented

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane hiding midpoint
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.NearGathering.SsyncDisorientedModel
open MobilityMatters.Survey.NearGathering.Contracting
open MobilityMatters.Survey.NearGathering.Contracting.PTau
open MobilityMatters.Survey.NearGathering.Contracting.CollisionFree
open MobilityMatters.Survey.NearGathering.Contracting.Epochs
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (affF affF_apply frame_dist)
open AffineMap (lineMap)

noncomputable section

/-! ## The protocol `P^cl` with the stop test -/

open scoped Classical in
/-- **Invariance** of a protocol (p. 23:8): in every frame of unit scale (rotated, reflected,
translated) its target is the same point of the plane. -/
def Invariant (T : Protocol) : Prop :=
  ∀ F : Frame, F.scale = 1 → ∀ (S : Finset P) (p : P), p ∈ S →
    T (S.image F.toLocal) (F.toLocal p) = F.toLocal (T S p)

open scoped Classical in
/-- **The target of `P^cl(P, τ, ε)`** of a robot at `p` that sees the points `S` (Algorithms 1 to 3):
a robot whose view has diameter at most `τ` stays (pp. 23:5-6), every other robot goes to the end
point `dest` of Algorithm 1, for the potential targets of `P_τ`. -/
def target (τ ε : ℝ) (T : Protocol) : Protocol := fun S p =>
  if ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ τ then p else dest τ ε (S : Set P) (pTau τ T S) p

/-! ## GtC is in the class -/

/-- GtC is `1/4`-contracting and keeps the edges of `UBG_1` (Theorems 13 and 14, p. 23:12). -/
theorem gtc_class : EdgeSafeContracting (1 / 4) (gtc 1) where
  pos := by norm_num
  le_one := by norm_num
  centred S p hp hS := by
    obtain ⟨a, b, hab, hx, hd⟩ := gtc_isCentered hp hS
    rw [convexHull_diam] at hd
    exact ⟨a, hab (left_mem_segment ℝ a b), b, hab (right_mem_segment ℝ a b), hx, hd⟩
  edge_both C p q hp hq h :=
    gtc_edge_both (self_mem_view zero_le_one hp) (fun _ hr => (mem_view.1 hr).2)
      (self_mem_view zero_le_one hq) (fun _ hr => (mem_view.1 hr).2)
      (mem_view.2 ⟨hq, h⟩) (mem_view.2 ⟨hp, by rwa [dist_comm]⟩)
  edge_one C p q hp hq h :=
    gtc_edge_one (self_mem_view zero_le_one hp) (fun _ hr => (mem_view.1 hr).2)
      (mem_view.2 ⟨hq, h⟩)

/-- GtC is invariant (Definition 2, p. 23:8). -/
theorem gtc_invariant : Invariant (gtc 1) := by
  classical
  intro F hF S p hp
  have h := gtc_frame F 1 ⟨p, hp⟩ p
  rw [hF, one_mul] at h
  convert h

/-! ## Frames -/

/-- A frame of unit scale is an isometry of the plane. -/
def isoF (F : Frame) (h : F.scale = 1) : P →ᵃⁱ[ℝ] P where
  toAffineMap := affF F
  norm_map v := by
    have h1 := (affF F).linear_apply_vsub v 0
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at h1
    rw [h1, ← dist_eq_norm, affF_apply, affF_apply, frame_dist, h, one_mul, dist_zero_right]

open scoped Classical in
/-- **Equivariance**: the target of `P^cl` is the same point of the plane in every frame of unit
scale. -/
theorem target_frame {T : Protocol} (hinv : Invariant T) {τ ε : ℝ} (hτ : 0 < τ) (F : Frame)
    (hF : F.scale = 1) {S : Finset P} {p : P} (hp : p ∈ S) :
    target τ ε T (S.image F.toLocal) (F.toLocal p) = F.toLocal (target τ ε T S p) := by
  have hc : (∀ a ∈ S.image F.toLocal, ∀ b ∈ S.image F.toLocal, dist a b ≤ τ) ↔
      ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ τ := by
    simp only [Finset.forall_mem_image, frame_dist, hF, one_mul]
  unfold target
  by_cases h : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ τ
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h, Finset.coe_image]
    exact dest_map (isoF F hF) hτ (Finset.mem_coe.2 hp) fun q hq _ =>
      pTau_map (isoF F hF) (fun S p hp => hinv F hF S p hp) hτ.le (Finset.mem_coe.1 hq)

/-! ## One round -/

variable {k : ℕ}

/-- One SSYNC round of `P^cl` with the active robots `A`, in global coordinates. -/
structure Round (τ ε : ℝ) (T : Protocol) (A : Set (Fin k)) (x y : Config k) : Prop where
  idle : ∀ i, i ∉ A → y i = x i
  move : ∀ i ∈ A, y i = target τ ε T (view (1 + τ) (plainSnapshot x) (x i)) (x i)

/-- The points of the team are the positions of its robots. -/
theorem mem_snap {x : Config k} {a : P} : a ∈ plainSnapshot x ↔ ∃ j, x j = a := by
  simp [plainSnapshot]

/-- The team as a set of points. -/
theorem coe_snap (x : Config k) : (plainSnapshot x : Set P) = Set.range x := by
  ext a
  exact mem_snap

section OneRound

variable {τ ε μ : ℝ} {T : Protocol} {A : Set (Fin k)} {x y : Config k}

/-- **The stop test is global** (Lemma 19, p. 23:16): the view of a robot has diameter at most `τ`
exactly when the team has. -/
theorem stop_iff (hτ : 0 ≤ τ) (hx : (VisibilityGraph 1 x).Connected) (i : Fin k) :
    (∀ a ∈ view (1 + τ) (plainSnapshot x) (x i), ∀ b ∈ view (1 + τ) (plainSnapshot x) (x i),
      dist a b ≤ τ) ↔ ∀ j l, dist (x j) (x l) ≤ τ := by
  constructor
  · intro h
    exact local_diameter hx hτ i fun j l hj hl =>
      h _ (mem_view.2 ⟨mem_plainSnapshot x j, hj⟩) _ (mem_view.2 ⟨mem_plainSnapshot x l, hl⟩)
  · intro h a ha b hb
    obtain ⟨j, rfl⟩ := mem_snap.1 (mem_view.1 ha).1
    obtain ⟨l, rfl⟩ := mem_snap.1 (mem_view.1 hb).1
    exact h j l

/-- A robot computes from its own view the end point of Algorithm 1 for the whole team (Lemma 35:
it knows the potential targets of all robots within `τ`). -/
theorem target_eq (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hx : (VisibilityGraph 1 x).Connected)
    (hs : ∃ j l, τ < dist (x j) (x l)) (i : Fin k) :
    target τ ε T (view (1 + τ) (plainSnapshot x) (x i)) (x i) =
      dest τ ε (Set.range x) (pTau τ T (plainSnapshot x)) (x i) := by
  have hn : ¬ ∀ j l, dist (x j) (x l) ≤ τ := by
    push Not
    exact hs
  have hi := mem_plainSnapshot x i
  unfold target
  rw [ite_eq_right (mt (stop_iff hτ.le hx i).1 hn), ← coe_snap]
  refine (dest_congr hτ (Finset.mem_coe.2 hi) (fun q hq => ?_) fun q hq hqp => ?_).symm
  · rw [Finset.mem_coe, Finset.mem_coe, mem_view]
    exact ⟨fun h => ⟨h, by rw [dist_comm]; linarith⟩, fun h => h.1⟩
  · exact (pTau_view hτ1 T hi (Finset.mem_coe.1 hq) (by rwa [dist_comm])).symm

/-- Once the team has diameter at most `τ`, nobody moves. -/
theorem Round.stay (h : Round τ ε T A x y) (hd : ∀ j l, dist (x j) (x l) ≤ τ)
    (i : Fin k) : y i = x i := by
  by_cases hi : i ∈ A
  · rw [h.move i hi, target, ite_eq_left]
    intro a ha b hb
    obtain ⟨j, rfl⟩ := mem_snap.1 (mem_view.1 ha).1
    obtain ⟨l, rfl⟩ := mem_snap.1 (mem_view.1 hb).1
    exact hd j l
  · exact h.idle i hi

/-- A potential move of `P_τ` has length at most `τ/2`. -/
theorem move_short {τ : ℝ} (hτ : 0 < τ) (T : Protocol) (x : Config k) (p : P) :
    dist p (pTau τ T (plainSnapshot x) p) ≤ τ / 2 := dist_pTau_le hτ.le T _ p

/-- The end point is a shortening of the potential move by a factor at least `1 - ε`. -/
theorem dest_shortened (hτ : 0 < τ) (hε : 0 < ε) (hε' : ε < 1 / 2) (i : Fin k) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, 1 - ε ≤ s ∧
      dest τ ε (Set.range x) (pTau τ T (plainSnapshot x)) (x i) =
        lineMap (x i) (pTau τ T (plainSnapshot x) (x i)) s := by
  have hm := dest_mem_collvec (S := Set.range x) hτ hε hε' ⟨i, rfl⟩ (move_short hτ T x (x i))
  have hl := le_dist_dest (S := Set.range x) hτ hε hε' ⟨i, rfl⟩ (move_short hτ T x (x i))
  rw [collvec, segment_eq_image_lineMap] at hm
  obtain ⟨s, hs, he⟩ := hm
  rcases eq_or_ne (x i) (pTau τ T (plainSnapshot x) (x i)) with h0 | h0
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith, ?_⟩
    rw [dest_of_static h0.symm, AffineMap.lineMap_apply_one, ← h0]
  · refine ⟨s, hs, ?_, he.symm⟩
    rw [← he, dist_left_lineMap, Real.norm_of_nonneg hs.1] at hl
    exact le_of_mul_le_mul_right hl (dist_pos.2 h0)

/-- After a round every robot is on its collision vector. -/
theorem Round.on_vector (h : Round τ ε T A x y) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hx : (VisibilityGraph 1 x).Connected) (i : Fin k) :
    y i ∈ segment ℝ (x i) (pTau τ T (plainSnapshot x) (x i)) := by
  by_cases hd : ∀ j l, dist (x j) (x l) ≤ τ
  · rw [h.stay hd i]
    exact left_mem_segment ℝ _ _
  · by_cases hi : i ∈ A
    · push Not at hd
      rw [h.move i hi, target_eq hτ hτ1 hx hd i]
      exact dest_mem_collvec hτ hε hε' ⟨i, rfl⟩ (move_short hτ T x (x i))
    · rw [h.idle i hi]
      exact left_mem_segment ℝ _ _

/-- **Lemma 40** (p. 23:38) for the round: no two robots meet. -/
theorem Round.injective (h : Round τ ε T A x y) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hx : (VisibilityGraph 1 x).Connected) (hinj : Function.Injective x) :
    Function.Injective y := by
  classical
  by_cases hd : ∀ j l, dist (x j) (x l) ≤ τ
  · rwa [show y = x from funext (h.stay hd)]
  · push Not at hd
    have hr := round_injective hτ hε hε' hinj (fun i => move_short hτ T x (x i)) A
    convert hr using 1
    funext i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, h.move i hi, target_eq hτ hτ1 hx hd i]
    · rw [ite_eq_right hi, h.idle i hi]

/-- If both ends of a segment are within `1` of `z`, so is every point of it. -/
theorem near_of_segment {p p' z a : P} (hp : dist p z ≤ 1) (hp' : dist p' z ≤ 1)
    (ha : a ∈ segment ℝ p p') : dist a z ≤ 1 :=
  Metric.mem_closedBall.1 ((convex_closedBall z 1).segment_subset
    (Metric.mem_closedBall.2 hp) (Metric.mem_closedBall.2 hp') ha)

/-- **Lemma 43** (p. 23:42) for the round: every edge of `UBG_1` is kept, so the graph stays
connected. -/
theorem Round.connected (hT : EdgeSafeContracting μ T) (h : Round τ ε T A x y) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) (hx : (VisibilityGraph 1 x).Connected) :
    (VisibilityGraph 1 y).Connected := by
  refine hx.mono fun i j hij => ?_
  obtain ⟨hne, hd⟩ := (visibilityGraph_adj (c := x) 1 i j).1 hij
  refine (visibilityGraph_adj (c := y) 1 i j).2 ⟨hne, ?_⟩
  have hi := mem_plainSnapshot x i
  have hj := mem_plainSnapshot x j
  have hd' : dist (x j) (x i) ≤ 1 := by rwa [dist_comm]
  have hyi := h.on_vector hτ (by linarith) hε hε' hx i
  have hyj := h.on_vector hτ (by linarith) hε hε' hx j
  refine near_of_segment ?_ ?_ hyi
  · rw [dist_comm]
    exact near_of_segment hd' (pTau_edge_one hT hτ.le hτ1 hj hi hd') hyj
  · rw [dist_comm]
    refine near_of_segment ?_ (pTau_edge_both hT hτ.le hτ1 hj hi hd') hyj
    rw [dist_comm]
    exact pTau_edge_one hT hτ.le hτ1 hi hj hd

/-- **Lemma 42** (p. 23:42): while the diameter of the team exceeds `τ`, `P^cl` is λ'-contracting
with the paper's `λ' = λ · τ / (4 (1 + τ)) · (1 - ε)`. -/
theorem target_centred (hT : EdgeSafeContracting μ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hx : (VisibilityGraph 1 x).Connected)
    (hs : ∃ j l, τ < dist (x j) (x l)) (i : Fin k) :
    Centred (μ * (τ / (4 * (1 + τ))) * (1 - ε)) (view (1 + τ) (plainSnapshot x) (x i))
      (target τ ε T (view (1 + τ) (plainSnapshot x) (x i)) (x i)) := by
  obtain ⟨a, ha, b, hb, hab, hd⟩ := pTau_centred hT hτ.le hx i
  obtain ⟨s, hs1, hs2, he⟩ := dest_shortened (T := T) (x := x) hτ hε hε' i
  have hp : x i ∈ convexHull ℝ (view (1 + τ) (plainSnapshot x) (x i) : Set P) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2
      (self_mem_view (by linarith) (mem_plainSnapshot x i)))
  have hc := convex_convexHull ℝ (view (1 + τ) (plainSnapshot x) (x i) : Set P)
  have hm : 0 ≤ μ * (τ / (4 * (1 + τ))) := mul_nonneg hT.pos.le (by positivity)
  rw [target_eq hτ hτ1 hx hs i, he, hab, shrink_midpoint]
  refine centred_of_le (mul_nonneg hm (by linarith)) (hc.lineMap_mem hp ha hs1)
    (hc.lineMap_mem hp hb hs1) ?_
  rw [dist_shrink _ _ _ hs1.1, hd]
  have h0 := mul_nonneg hm (Metric.diam_nonneg
    (s := (view (1 + τ) (plainSnapshot x) (x i) : Set P)))
  nlinarith [mul_le_mul_of_nonneg_right hs2 h0]

/-- The length of S4 for `P^cl`: `(1 - ε) λ τ / 2`. -/
def reach (μ τ ε : ℝ) : ℝ := (1 - ε) * (μ * (τ / 2))

/-- A round of `P^cl` is a contracting round of S4. -/
theorem Round.contracting (hT : EdgeSafeContracting μ T) (h : Round τ ε T A x y) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hε : 0 < ε) (hε' : ε < 1 / 2) (hx : (VisibilityGraph 1 x).Connected) :
    ContractingRound (reach μ τ ε) τ A x y where
  idle := h.idle
  stop := h.stay
  move hs i hi := by
    obtain ⟨a, ha, b, hb, hab, hd⟩ := pTau_segment hT hτ.le hx i
    obtain ⟨s, hs1, hs2, he⟩ := dest_shortened (T := T) (x := x) hτ hε hε' i
    have hsub : (view (1 + τ) (plainSnapshot x) (x i) : Set P) ⊆ Set.range x := by
      intro q hq
      exact mem_snap.1 (mem_view.1 (Finset.mem_coe.1 hq)).1
    have hp : x i ∈ convexHull ℝ (Set.range x) := subset_convexHull ℝ _ ⟨i, rfl⟩
    have hc := convex_convexHull ℝ (Set.range x)
    refine ⟨lineMap (x i) a s, hc.lineMap_mem hp (convexHull_mono hsub ha) hs1,
      lineMap (x i) b s, hc.lineMap_mem hp (convexHull_mono hsub hb) hs1, ?_, ?_⟩
    · obtain ⟨j, l, hjl⟩ := hs
      have hdm := dist_le_diam (mem_plainSnapshot x j) (mem_plainSnapshot x l)
      rw [min_eq_left (by linarith)] at hd
      rw [dist_shrink _ _ _ hs1.1, reach]
      exact mul_le_mul hs2 hd (mul_nonneg hT.pos.le (by linarith)) hs1.1
    · rw [h.move i hi, target_eq hτ hτ1 hx hs i, he, hab, shrink_midpoint]

end OneRound

/-- `reach` is positive. -/
theorem reach_pos {μ τ ε : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hε' : ε < 1 / 2) : 0 < reach μ τ ε :=
  mul_pos (by linarith) (mul_pos hμ (by linarith))

/-! ## The runs of the plane -/

/-- Along a run no two robots meet and `UBG_1` stays connected. -/
theorem run_invariant {τ ε μ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) {A : ℕ → Set (Fin k)} {x : ℕ → Config k}
    (h : ∀ t, Round τ ε T (A t) (x t) (x (t + 1))) (h0 : Function.Injective (x 0))
    (hc : (VisibilityGraph 1 (x 0)).Connected) (t : ℕ) :
    Function.Injective (x t) ∧ (VisibilityGraph 1 (x t)).Connected := by
  induction t with
  | zero => exact ⟨h0, hc⟩
  | succ t ih =>
      exact ⟨(h t).injective hτ (by linarith) hε hε' ih.2 ih.1,
        (h t).connected hT hτ hτ1 hε hε' ih.2⟩

/-- The number of epochs that suffices for a start of diameter at most `D`: `O(D²)`. -/
def epochs (μ τ ε : ℝ) (D : ℕ) : ℕ :=
  epochConst (reach μ τ ε) * D ^ 2 + epochConst (reach μ τ ε)

/-- After `epochs μ τ ε D` epochs the team has diameter at most `τ` and nobody moves. -/
theorem run_gathers {τ ε μ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) {σ : Schedule.RoundSchedule (Fin k)}
    {x : ℕ → Config k} (h : ∀ t, Round τ ε T (σ t) (x t) (x (t + 1)))
    (h0 : Function.Injective (x 0)) (hc : (VisibilityGraph 1 (x 0)).Connected) {D U : ℕ}
    (hD : ∀ i j, dist (x 0 i) (x 0 j) ≤ D) (hE : EpochsBetween σ (epochs μ τ ε D) 0 U) :
    ∀ t, U ≤ t → (∀ i j, dist (x t i) (x t j) ≤ τ) ∧ x t = x U :=
  near_gathered_after_bigO (Ep := EpochsBetween σ) (A := σ)
    (fun t => (h t).contracting hT hτ (by linarith) hε hε'
      (run_invariant hT hτ hτ1 hε hε' h h0 hc t).2)
    (reach_pos hT.pos hτ hε') (fun _ _ h => h) (fun _ _ _ h => h) hD hE

/-! ## The bridge to the model -/

variable (τ ε : ℝ) (T : Protocol)

/-- **The program**, one for every team, without colours and without memory. -/
def prog : PlaneUniformProgram (axesAt τ) where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), target τ ε T v.seen v.own)

/-- The readings of the model. -/
abbrev Rd : Readings (axesAt τ) := (partsAt τ).readings (axesAt τ) goalRecord

/-- The program as an algorithm of the model. -/
def algo : (modelAt τ).Algo :=
  (⟨prog τ ε T, Parts.uniform_admissible (partsAt τ) (axesAt τ) goalRecord rfl _⟩ :
    UniformAlgo (Rd τ) goalRecord)

/-- The program on a team the goal allows. -/
theorem algo_uniformRun (k : ℕ) (hk : TeamOk goalRecord.team k) :
    uniformRun (axesAt τ) goalRecord (Rd τ) ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl)
      (algo τ ε T) () k = ⟨k, (prog τ ε T).run k, (algo τ ε T).2 k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

variable {τ ε : ℝ} {T : Protocol}

open scoped Classical in
/-- What robot `i` observes in the frame `F` is its view of range `1 + τ` in the coordinates of
`F`. -/
theorem observe_eq (hτ : 0 ≤ τ) (F : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited (1 + τ)) F c i) =
      (view (1 + τ) (plainSnapshot c) (c i)).image F.toLocal := by
  apply Finset.ext
  intro v
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_view, mem_snap]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨c i, ⟨⟨i, rfl⟩, by rw [dist_self]; linarith⟩, rfl⟩
    · exact ⟨c j, ⟨⟨j, rfl⟩, hj⟩, rfl⟩
  · rintro ⟨_, ⟨⟨j, rfl⟩, hj⟩, rfl⟩
    by_cases h : j = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨h, hj⟩, rfl⟩

/-- One step of the program: an active robot goes to the target of `P^cl`, whatever its frame of
unit scale. -/
theorem step_position (hinv : Invariant T) (hτ : 0 < τ) {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system (axesAt τ) (((prog τ ε T).run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system (axesAt τ) (((prog τ ε T).run k).at pat))
      (planeState (axesAt τ).memory)) (i : Fin k) (hi : i ∈ A)
    (hs : ((show PlaneAdv k from adv).frames i).scale = 1) :
    (step _ (PlaneAlgo.algorithm (axesAt τ) (((prog τ ε T).run k).at pat)) A adv c i).1.1 =
      target τ ε T (view (1 + τ) (plainSnapshot fun j => ((c j).1.1 : P)) (c i).1.1)
        (c i).1.1 := by
  classical
  rw [step_active_position _ _ A adv c hi]
  change (adv.frames i).toGlobal (target τ ε T
    (Common.Multiplicity.observe .none (visiblePositions (.limited (1 + τ)) (adv.frames i)
      (fun j => ((c j).1.1 : P)) i)) ((adv.frames i).toLocal (c i).1.1)) = _
  have hp : ((c i).1.1 : P) ∈ view (1 + τ) (plainSnapshot fun j => ((c j).1.1 : P)) (c i).1.1 :=
    self_mem_view (by linarith) (mem_plainSnapshot (fun j => ((c j).1.1 : P)) i)
  have ho := observe_eq hτ.le (adv.frames i) (fun j => ((c j).1.1 : P)) i
  refine (congrArg (fun S => (adv.frames i).toGlobal (target τ ε T S
    ((adv.frames i).toLocal (c i).1.1))) ho).trans ?_
  exact (congrArg (adv.frames i).toGlobal (target_frame hinv hτ (adv.frames i) hs hp)).trans
    (Frame.toGlobal_toLocal _ _)

/-- **[Castenow2022Unifying] Theorem 18** (pp. 23:13, 23:42) on the runs of the model, for every
protocol `P = T` of the class.  In every admitted run from distinct points with a connected `UBG_1`:
no two robots ever meet, `UBG_1` stays connected, and once `epochs μ τ ε ⌈Δ₀⌉ = O(Δ₀²)` epochs are
over, the team has diameter at most `τ` and nobody moves. -/
theorem theorem18_runs {μ : ℝ} (hT : EdgeSafeContracting μ T) (hinv : Invariant T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) (w : PlaneInstance k)
    (hw : Function.Injective w.start) (hc : (VisibilityGraph 1 w.start).Connected)
    (e : PlaneRun (axesAt τ) (((prog τ ε T).run k).at w.pattern))
    (he : Admitted (Rd τ) ((prog τ ε T).run k) rfl w e) :
    let x : ℕ → Config k := fun t i => (e.conf t i).1.1
    (∀ t, Function.Injective (x t) ∧ (VisibilityGraph 1 (x t)).Connected) ∧
      ∀ U, EpochsBetween e.sched (epochs μ τ ε ⌈configDelta0 w.start⌉₊) 0 U →
        ∀ t, U ≤ t → (∀ i j, dist (x t i) (x t j) ≤ τ) ∧ x t = x U := by
  intro x
  obtain ⟨h0, -, hf, hnf⟩ := he
  have hsc : ∀ t i, ((show PlaneAdv k from e.adv t).frames i).scale = 1 :=
    PlaneUnit.withUnit.holds (u := .known) hf
  have hr : ∀ t, Round τ ε T (e.sched t) (x t) (x (t + 1)) := by
    refine fun t => ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exact congrArg (fun c => c.1.1) (e.inactive_unchanged (hnf t i) hi)
    · exact (congrArg (fun c => c.1.1) (hnf t i)).trans
        (step_position hinv hτ (e.sched t) (e.adv t) (e.conf t) i hi (hsc t i))
  have hx0 : x 0 = w.start := funext fun i => congrArg (fun c => (c i).1.1) h0
  rw [← hx0] at hw hc
  refine ⟨run_invariant hT hτ hτ1 hε hε' hr hw hc, fun U hU => ?_⟩
  refine run_gathers hT hτ hτ1 hε hε' hr hw hc (fun i j => ?_) hU
  rw [hx0]
  exact (dist_le_configDelta0 w.start i j).trans (Nat.le_ceil _)

/-- The number of epochs of `theorem18_runs` is a uniform time bound of the model. -/
theorem algo_timeBound {μ : ℝ} (hT : EdgeSafeContracting μ T) (hinv : Invariant T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) (w : (modelAt τ).World) :
    TimeBound (Rd τ) ((prog τ ε T).run w.1.1) w.1 (epochs μ τ ε ((modelDelta0 τ).D w)) := by
  intro h e he U hU
  have hr := theorem18_runs hT hinv hτ hτ1 hε hε' w.1.2 w.2.2.2.1 w.2.2.2.2 e he
  change Family.NearGathering.Goal.AtFrom 1
    (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1) U
  exact ⟨fun t => (hr.1 t).1, fun i j => ((hr.2 U hU U le_rfl).1 i j).trans (by linarith),
    fun t ht => (hr.2 U hU t ht).2⟩

/-- The model uses the round runs of the engine. -/
theorem not_events : ¬ (Rd τ).events :=
  fun h => Model.Scheduler.Ssync.eventGuard_iff.mp h.1

/-- The program solves every instance of the model. -/
theorem algo_solves {μ : ℝ} (hT : EdgeSafeContracting μ T) (hinv : Invariant T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) (w : (modelAt τ).World) :
    (modelAt τ).Solves (algo τ ε T) w := by
  change (compose (axesAt τ) goalRecord (partsAt τ)).Solves
    (uniformRun (axesAt τ) goalRecord (Rd τ)
      ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) (algo τ ε T) () w.1.1) w
  rw [algo_uniformRun _ _ _ _ w.2.1]
  refine (solves_iff_runs _ not_events _ w).2 ⟨rfl, fun h e he => ?_⟩
  obtain ⟨U, hU⟩ := exists_epochsBetween he.2.1.2 (epochs μ τ ε ((modelDelta0 τ).D w)) 0
  exact (Family.NearGathering.Goal.exists_atFrom_iff 1 _).1
    ⟨U, algo_timeBound hT hinv hτ hτ1 hε hε' w h e he U hU⟩

/-- In the round branch a uniform time bound bounds the time of the model. -/
theorem time_le_of_timeBound {axes : PlaneAxes} {goal : PlaneGoal} (R : Readings axes)
    (hne : ¬ R.events) (a : (modelOf axes goal R).Algo) (w : (modelOf axes goal R).World) {m : ℕ}
    (hb : TimeBound R a.2.1 w.1 m) :
    (modelOf axes goal R).timeBounded a w ∧ (modelOf axes goal R).time a w ≤ m := by
  classical
  change (if R.events then _ else ∃ m, TimeBound R a.2.1 w.1 m) ∧
    (if R.events then _ else leastBound (TimeBound R a.2.1 w.1)) ≤ m
  rw [ite_eq_right hne, ite_eq_right hne]
  have h : ∃ m, TimeBound R a.2.1 w.1 m := ⟨m, hb⟩
  refine ⟨h, ?_⟩
  unfold leastBound
  rw [dite_eq_left h]
  exact Nat.find_min' h hb

/-- The time of the program: at most `epochs μ τ ε ⌈Δ₀⌉` epochs. -/
theorem algo_time {μ : ℝ} (hT : EdgeSafeContracting μ T) (hinv : Invariant T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) (w : (modelAt τ).World) :
    (modelAt τ).timeBounded (algo τ ε T) w ∧
      (modelAt τ).time (algo τ ε T) w ≤ epochs μ τ ε ((modelDelta0 τ).D w) := by
  have hb := algo_timeBound hT hinv hτ hτ1 hε hε' w
  change (compose (axesAt τ) goalRecord (partsAt τ)).timeBounded
    (uniformRun (axesAt τ) goalRecord (Rd τ)
      ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) (algo τ ε T) () w.1.1) w ∧
    (compose (axesAt τ) goalRecord (partsAt τ)).time
    (uniformRun (axesAt τ) goalRecord (Rd τ)
      ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) (algo τ ε T) () w.1.1) w ≤ _
  rw [algo_uniformRun _ _ _ _ w.2.1]
  exact time_le_of_timeBound (Rd τ) not_events _ w hb

/-- **Theorem 18 for a class of protocols**: for every invariant λ-contracting protocol that keeps
the edges of `UBG_1`, `P^cl(P, τ, ε)` witnesses the claim with the time `O(Δ₀²)`. -/
theorem theorem18_class {μ : ℝ} (hT : EdgeSafeContracting μ T) (hinv : Invariant T) (hτ : 0 < τ)
    (hτ1 : τ ≤ 2 / 3) (hε : 0 < ε) (hε' : ε < 1 / 2) : Theorem18At τ :=
  ⟨algo τ ε T, trivial, fun _ => le_of_eq rfl, trivial,
    ⟨⟨epochConst (reach μ τ ε), fun w => (algo_time hT hinv hτ hτ1 hε hε' w).2⟩,
      fun w _ => (algo_time hT hinv hτ hτ1 hε hε' w).1⟩,
    ⟨pairWorld τ, admits_all τ _ _⟩, fun w _ => algo_solves hT hinv hτ hτ1 hε hε' w⟩

/-! ## Theorem 18 and the rows -/

/-- **[Castenow2022Unifying] Theorem 18 with its time bound, for every `0 < τ ≤ 2/3`**, through GtC
and `ε = 1/4`. -/
theorem theorem18 {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 2 / 3) : Theorem18At τ :=
  theorem18_class (ε := 1 / 4) gtc_class gtc_invariant hτ hτ1 (by norm_num) (by norm_num)

/-- **Row `Castenow2022Unifying_ssync_disoriented_0`** (Theorem 18, p. 23:13), at the model with
`τ = 1/2`, in `O(Δ₀²)` epochs. -/
theorem obligation_Castenow2022Unifying_ssync_disoriented_0 :
    Claims.near_gathering.obligation_Castenow2022Unifying_ssync_disoriented_0
      model_ssync_disoriented model_ssync_disoriented_assumptions (modelDelta0 (1 / 2)).D :=
  row_of_theorem18 (theorem18 (by norm_num) (by norm_num))

/-- **The survey's optimality row for the colours**: `0` colours suffice; the lower half
`0 ≤ colours` is trivial. -/
theorem obligation_optimal_colours_ssync_disoriented :
    Claims.near_gathering.obligation_optimal_colours_ssync_disoriented
      model_ssync_disoriented model_ssync_disoriented_assumptions :=
  colours_of_row obligation_Castenow2022Unifying_ssync_disoriented_0

end

end MobilityMatters.Survey.NearGathering.RowsSsyncDisoriented
