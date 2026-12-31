module

public import MobilityMatters.Assemble.Plane.Sight
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): clocked algorithms

Stub. A clocked algorithm (colours, rounds, one rule per round on the engine's opaque view), its runs
under adversarial frames (any similarity, re-chosen every round), correctness between position
predicates, sequential composition `append`, and the phase predicates StartOk/Spread/OnBoundary/Done.
Source: design note of #1886; [Sharma2016Complete] FSYNC phases.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- The view a program of the variant reads with `c` colours (no multiplicity detection,
both lights). -/
abbrev CView (c : ℕ) := LightView Common.Multiplicity.none (Fin c) 0

/-- A **clocked algorithm**: `c` colours, `T` rounds, the colour every robot starts with, and
the rule of each round `t < T` (destination in local coordinates, new colour). -/
structure ClockedAlgo where
  c : ℕ
  T : ℕ
  init : Fin c
  step : ℕ → CView c → P × Fin c

/-- The view of robot `i` of the coloured configuration `x` in the frame `F`: exactly the
engine's opaque *Look* (`sightLook`, access `both`) of the variant, with the frame forgotten. -/
noncomputable def viewOf {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k) : CView c where
  own := F.toLocal (x i).1
  seen := Common.Multiplicity.observe .none
    (sightPositions Visibility.unlimited
      (fun c i j => SeesOpaque c i j) F (fun j => (x j).1) i)
  ownLight := some (x i).2
  othersLights := Common.Multiplicity.observe .none
    ((F.toLocal (x i).1, (x i).2) ::ₘ
      sightColoredRobots Visibility.unlimited
        (fun c i j => SeesOpaque c i j) F (fun j => (x j).1)
        (fun j => (x j).2) i)

/-- A **run of a clocked algorithm** with `k` robots: in each round `t < T` every robot looks in
a frame the adversary picks (any similarity, reflections included, re-chosen every round) and
moves rigidly to its destination with its new colour. -/
structure ClockedRun (A : ClockedAlgo) (k : ℕ) where
  conf : ℕ → Fin k → P × Fin A.c
  frames : ℕ → Fin k → Frame
  follows : ∀ t < A.T, ∀ i, conf (t + 1) i =
    ((frames t i).toGlobal (A.step t (viewOf (frames t i) (conf t) i)).1,
      (A.step t (viewOf (frames t i) (conf t) i)).2)

/-- `A` takes every configuration of positions meeting `Pre`, all robots with colour `A.init`,
to positions meeting `Post` after its `T` rounds, whatever the frames. -/
def ClockedAlgo.Correct (A : ClockedAlgo) (Pre Post : ∀ k : ℕ, (Fin k → P) → Prop) : Prop :=
  ∀ (k : ℕ) (r : ClockedRun A k), (∀ i, (r.conf 0 i).2 = A.init) →
    Pre k (fun i => (r.conf 0 i).1) → Post k (fun i => (r.conf A.T i).1)

/-- Recolour a view. -/
noncomputable def CView.mapColour {c c' : ℕ} (f : Fin c → Fin c') (v : CView c) : CView c' where
  own := v.own
  seen := v.seen
  ownLight := v.ownLight.map f
  othersLights := v.othersLights.image fun q => (q.1, f q.2)

/-- The colours of `A` inside `A.append B`. -/
def ClockedAlgo.toLeft (A B : ClockedAlgo) (l : Fin (A.c + B.c)) : Fin A.c :=
  if h : l.val < A.c then ⟨l.val, h⟩ else A.init

/-- The colours of `B` inside `A.append B`. -/
def ClockedAlgo.toRight (A B : ClockedAlgo) (l : Fin (A.c + B.c)) : Fin B.c :=
  if h : A.c ≤ l.val then ⟨l.val - A.c, by have := l.isLt; omega⟩ else B.init

/-- **`A` then `B`**: the colours of `A` followed by those of `B`; the last round of `A` hands
over the colour `B.init`. -/
noncomputable def ClockedAlgo.append (A B : ClockedAlgo) : ClockedAlgo where
  c := A.c + B.c
  T := A.T + B.T
  init := if 0 < A.T then Fin.castAdd B.c A.init else Fin.natAdd A.c B.init
  step t v :=
    if t < A.T then
      ((A.step t (v.mapColour (A.toLeft B))).1,
        if t + 1 < A.T then Fin.castAdd B.c (A.step t (v.mapColour (A.toLeft B))).2
        else Fin.natAdd A.c B.init)
    else
      ((B.step (t - A.T) (v.mapColour (A.toRight B))).1,
        Fin.natAdd A.c (B.step (t - A.T) (v.mapColour (A.toRight B))).2)

/-- The start: pairwise distinct positions, at least three robots. -/
def StartOk (k : ℕ) (p : Fin k → P) : Prop := Function.Injective p ∧ 3 ≤ k

/-- After Phase 0: a start that is not collinear. -/
def Spread (k : ℕ) (p : Fin k → P) : Prop := StartOk k p ∧ ¬ Collinear ℝ (Set.range p)

/-- After Phase 1: no robot in the interior of the convex hull. -/
def OnBoundary (k : ℕ) (p : Fin k → P) : Prop :=
  Spread k p ∧ ∀ i, p i ∉ interior (convexHull ℝ (Set.range p))

/-- After Phase 2: distinct positions in strictly convex position. -/
def Done (k : ℕ) (p : Fin k → P) : Prop := Function.Injective p ∧ ConvexIndependent ℝ p

/-- Recolouring commutes with the observation without multiplicity detection. -/
theorem observe_image_map {c c' : ℕ} (f : Fin c → Fin c') (m : Multiset (P × Fin c)) :
    Finset.image (fun q : P × Fin c => (q.1, f q.2)) (Common.Multiplicity.observe .none m) =
      Common.Multiplicity.observe .none (m.map fun q : P × Fin c => (q.1, f q.2)) :=
  (Multiset.toFinset_map _ _).symm

/-- Recolouring a view commutes with taking it: applying CView.mapColour f to viewOf F x i gives the view of robot i in the configuration with the same positions and frame F but every colour replaced by f of the original colour. -/
theorem viewOf_mapColour {c c' k : ℕ} (f : Fin c → Fin c') (F : Frame)
    (x : Fin k → P × Fin c) (i : Fin k) :
    (viewOf F x i).mapColour f = viewOf F (fun j => ((x j).1, f (x j).2)) i := by
  have h2 : ((viewOf F x i).mapColour f).othersLights =
      (viewOf F (fun j => ((x j).1, f (x j).2)) i).othersLights := by
    show Finset.image (fun q : P × Fin c => (q.1, f q.2)) (Common.Multiplicity.observe .none _) =
      Common.Multiplicity.observe .none _
    rw [observe_image_map, Multiset.map_cons]
    exact congrArg (fun m => Common.Multiplicity.observe .none ((F.toLocal (x i).1, f (x i).2) ::ₘ m))
      (Multiset.map_map _ _ _)
  exact congrArg
    (fun o => (⟨F.toLocal (x i).1, (viewOf F x i).seen, some (f (x i).2), o⟩ : CView c')) h2

/-- One round of `A.append B` inside `A`. -/
theorem append_step_lt (A B : ClockedAlgo) {t : ℕ} (ht : t < A.T) (v : CView (A.append B).c) :
    (A.append B).step t v =
      ((A.step t (CView.mapColour (c := (A.append B).c) (A.toLeft B) v)).1,
        if t + 1 < A.T then
          Fin.castAdd B.c (A.step t (CView.mapColour (c := (A.append B).c) (A.toLeft B) v)).2
        else Fin.natAdd A.c B.init) :=
  ite_eq_left_of_eq_true _ _ (eq_true ht)

/-- One round of `A.append B` inside `B`. -/
theorem append_step_ge (A B : ClockedAlgo) {t : ℕ} (ht : A.T ≤ t) (v : CView (A.append B).c) :
    (A.append B).step t v =
      ((B.step (t - A.T) (CView.mapColour (c := (A.append B).c) (A.toRight B) v)).1,
        Fin.natAdd A.c
          (B.step (t - A.T) (CView.mapColour (c := (A.append B).c) (A.toRight B) v)).2) :=
  ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr ht))

/-- `viewOf_mapColour` for the left decoding (colour types as in a run of `A.append B`). -/
theorem viewOf_mapColour_left (A B : ClockedAlgo) {k : ℕ} (F : Frame)
    (x : Fin k → P × Fin (A.append B).c) (i : Fin k) :
    CView.mapColour (c := (A.append B).c) (A.toLeft B) (viewOf F x i) =
      viewOf F (fun j => ((x j).1, A.toLeft B (x j).2)) i :=
  viewOf_mapColour (A.toLeft B) F x i

/-- `viewOf_mapColour` for the right decoding. -/
theorem viewOf_mapColour_right (A B : ClockedAlgo) {k : ℕ} (F : Frame)
    (x : Fin k → P × Fin (A.append B).c) (i : Fin k) :
    CView.mapColour (c := (A.append B).c) (A.toRight B) (viewOf F x i) =
      viewOf F (fun j => ((x j).1, A.toRight B (x j).2)) i :=
  viewOf_mapColour (A.toRight B) F x i

/-- Decoding a left-block colour recovers it: Fin.castAdd B.c embeds a colour of A as the first block of Fin (A.c + B.c), and A.toLeft B maps it back to the original colour. -/
theorem toLeft_castAdd (A B : ClockedAlgo) (w : Fin A.c) : A.toLeft B (Fin.castAdd B.c w) = w := by
  have hv : (Fin.castAdd B.c w).val = w.val := rfl
  have hw := w.isLt
  unfold ClockedAlgo.toLeft
  split
  · exact Fin.ext hv
  · rename_i h
    exact absurd (by omega) h

/-- Decoding a right-block colour falls back to A.init: Fin.natAdd A.c embeds a colour of B at offset A.c, outside the range A.toLeft B recognises, so it returns A.init. -/
theorem toLeft_natAdd (A B : ClockedAlgo) (w : Fin B.c) : A.toLeft B (Fin.natAdd A.c w) = A.init := by
  have hv : (Fin.natAdd A.c w).val = A.c + w.val := rfl
  unfold ClockedAlgo.toLeft
  split
  · rename_i h
    exact absurd h (by omega)
  · rfl

/-- Decoding a right-block colour recovers it: Fin.natAdd A.c embeds a colour of B at offset A.c, and A.toRight B subtracts the offset and returns the original colour. -/
theorem toRight_natAdd (A B : ClockedAlgo) (w : Fin B.c) : A.toRight B (Fin.natAdd A.c w) = w := by
  have hv : (Fin.natAdd A.c w).val = A.c + w.val := rfl
  unfold ClockedAlgo.toRight
  split
  · exact Fin.ext (show (Fin.natAdd A.c w).val - A.c = w.val by omega)
  · rename_i h
    exact absurd (by omega) h

/-- The starting colour of A.append B decodes to A.init under A.toLeft B: if A.T > 0 it is Fin.castAdd B.c A.init, and otherwise it is Fin.natAdd A.c B.init, which decodes by the fallback case. -/
theorem toLeft_init (A B : ClockedAlgo) : A.toLeft B (A.append B).init = A.init := by
  show A.toLeft B (if 0 < A.T then Fin.castAdd B.c A.init else Fin.natAdd A.c B.init) = A.init
  split
  · exact toLeft_castAdd A B A.init
  · exact toLeft_natAdd A B B.init

/-- The colours of the `A`-run read off a run of `A.append B`: decoded with `toLeft` before
`A.T`, and `A`'s own output colour from round `A.T` on. -/
noncomputable def leftColour (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k) :
    ℕ → Fin k → Fin A.c
  | 0, i => A.toLeft B (r.conf 0 i).2
  | t + 1, i =>
    if t + 1 < A.T then A.toLeft B (r.conf (t + 1) i).2
    else (A.step t (viewOf (r.frames t i)
      (fun j => ((r.conf t j).1, A.toLeft B (r.conf t j).2)) i)).2

/-- The configurations of the `A`-run read off a run of `A.append B`. -/
noncomputable def leftConf (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (t : ℕ) (i : Fin k) : P × Fin A.c :=
  ((r.conf t i).1, leftColour A B r t i)

/-- Before round A.T, the A-configuration read off a run of A.append B is just the run's own positions with colours decoded by A.toLeft B; no step-derived colour is involved. -/
theorem leftConf_of_lt (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (t : ℕ) (ht : t < A.T) :
    leftConf A B r t = fun j => ((r.conf t j).1, A.toLeft B (r.conf t j).2) := by
  funext j
  cases t with
  | zero => rfl
  | succ s => simp only [leftConf, leftColour, ht, ↓reduceIte]

/-- For t < A.T, the next leftConf is obtained from the current one by one round of A, using the frame r.frames t i of the underlying A.append B run, exactly as ClockedRun.follows requires for A. -/
theorem leftConf_follows (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (t : ℕ) (ht : t < A.T) (i : Fin k) :
    leftConf A B r (t + 1) i =
      ((r.frames t i).toGlobal (A.step t (viewOf (r.frames t i) (leftConf A B r t) i)).1,
        (A.step t (viewOf (r.frames t i) (leftConf A B r t) i)).2) := by
  have hf := r.follows t (by show t < A.T + B.T; omega) i
  rw [append_step_lt A B ht, viewOf_mapColour_left] at hf
  rw [leftConf_of_lt A B r t ht]
  by_cases h1 : t + 1 < A.T
  · simp only [h1, ↓reduceIte] at hf
    simp only [leftConf, leftColour, h1, ↓reduceIte, hf, toLeft_castAdd]
  · simp only [h1, ↓reduceIte] at hf
    simp only [leftConf, leftColour, h1, ↓reduceIte, hf]

/-- The `A`-run inside a run of `A.append B`. -/
noncomputable def leftRun (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k) :
    ClockedRun A k where
  conf := leftConf A B r
  frames := r.frames
  follows := fun t ht i => leftConf_follows A B r t ht i

/-- If a run of A.append B starts with every robot at (A.append B).init, then the extracted A-run leftRun starts with every robot at A.init. -/
theorem leftRun_init (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (h0 : ∀ i, (r.conf 0 i).2 = (A.append B).init) (i : Fin k) :
    ((leftRun A B r).conf 0 i).2 = A.init := by
  show A.toLeft B (r.conf 0 i).2 = A.init
  rw [h0 i]
  exact toLeft_init A B

/-- The configurations of the `B`-run read off a run of `A.append B`, shifted by `A.T`. -/
noncomputable def rightConf (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (t : ℕ) (i : Fin k) : P × Fin B.c :=
  ((r.conf (A.T + t) i).1, A.toRight B (r.conf (A.T + t) i).2)

/-- The shifted B-configuration read off a run of A.append B follows B's rounds: for t < B.T, rightConf (t + 1) is obtained from rightConf t by one round of B, using the frame r.frames (A.T + t) i of the underlying run. -/
theorem rightConf_follows (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (t : ℕ) (ht : t < B.T) (i : Fin k) :
    rightConf A B r (t + 1) i =
      ((r.frames (A.T + t) i).toGlobal
          (B.step t (viewOf (r.frames (A.T + t) i) (rightConf A B r t) i)).1,
        (B.step t (viewOf (r.frames (A.T + t) i) (rightConf A B r t) i)).2) := by
  have hf := r.follows (A.T + t) (by show A.T + t < A.T + B.T; omega) i
  rw [append_step_ge A B (Nat.le_add_right A.T t), Nat.add_sub_cancel_left, viewOf_mapColour_right]
    at hf
  have hR : rightConf A B r t =
      fun j => ((r.conf (A.T + t) j).1, A.toRight B (r.conf (A.T + t) j).2) := rfl
  rw [hR]
  show ((r.conf (A.T + t + 1) i).1, A.toRight B (r.conf (A.T + t + 1) i).2) = _
  simp only [hf, toRight_natAdd]

/-- The `B`-run inside a run of `A.append B`. -/
noncomputable def rightRun (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k) :
    ClockedRun B k where
  conf := rightConf A B r
  frames t := r.frames (A.T + t)
  follows := fun t ht i => rightConf_follows A B r t ht i

/-- At round `A.T` every robot of a run of `A.append B` started in `init` shows `B.init`. -/
theorem toRight_conf_T (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (h0 : ∀ i, (r.conf 0 i).2 = (A.append B).init) (i : Fin k) :
    A.toRight B (r.conf A.T i).2 = B.init := by
  rcases Nat.eq_zero_or_pos A.T with hT | hT
  · have e : (r.conf A.T i).2 = Fin.natAdd A.c B.init := by
      rw [hT, h0 i]
      show (if 0 < A.T then Fin.castAdd B.c A.init else Fin.natAdd A.c B.init) = _
      split
      · rename_i h
        exact absurd hT (by omega)
      · rfl
    rw [e, toRight_natAdd]
  · obtain ⟨s, hs⟩ : ∃ s, A.T = s + 1 := ⟨A.T - 1, by omega⟩
    have hf := r.follows s (by show s < A.T + B.T; omega) i
    rw [append_step_lt A B (by omega : s < A.T)] at hf
    have h1 : ¬ (s + 1 < A.T) := by omega
    simp only [h1, ↓reduceIte] at hf
    rw [hs, hf]
    exact toRight_natAdd A B B.init

/-- If a run of A.append B starts with every robot at (A.append B).init, then the extracted B-run rightRun starts with every robot at B.init (its round 0 is the underlying run's round A.T). -/
theorem rightRun_init (A B : ClockedAlgo) {k : ℕ} (r : ClockedRun (A.append B) k)
    (h0 : ∀ i, (r.conf 0 i).2 = (A.append B).init) (i : Fin k) :
    ((rightRun A B r).conf 0 i).2 = B.init :=
  toRight_conf_T A B r h0 i

/-- Sequential composition preserves correctness: if A takes Pre to Mid and B takes Mid to Post, then A.append B takes Pre to Post, via the extracted runs leftRun and rightRun and the intermediate predicate Mid at round A.T. -/
theorem append_correct {A B : ClockedAlgo} {Pre Mid Post : ∀ k : ℕ, (Fin k → P) → Prop}
    (hA : A.Correct Pre Mid) (hB : B.Correct Mid Post) : (A.append B).Correct Pre Post := by
  intro k r h0 hpre
  have hMid : Mid k (fun i => (r.conf A.T i).1) :=
    hA k (leftRun A B r) (fun i => leftRun_init A B r h0 i) hpre
  exact hB k (rightRun A B r) (fun i => rightRun_init A B r h0 i) hMid

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
