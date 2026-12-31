module

public import MobilityMatters.Survey.MutualVisibility.Models.FstaSsync

@[expose] public section

/-!
# Mutual visibility SSYNC: the deterministic rule of hub task #1860 and pair separation

Shared definitions of the deterministic two-state (in fact one-state) solver of hub task #1860
(design approved by the coordinator, 28 Nov 2026): a robot that lies strictly inside a segment
between two robots it sees moves a small positive distance perpendicular to that segment
(`LocalMove`); otherwise it stays.  Not in [Bhagat2019Visibility] (whose type-1 move is
randomized, p. 6); its eligibility test and small displacements follow pp. 4-9 there.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `pair_displacement_bound` | PROVED |
| Deterministic design for #1860 based on [Bhagat2019Visibility] pp. 4–9 | `injective_of_pair_displacement_bound` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models


/-- The signed area of the parallelogram of two vectors. -/
def moveCross (x y : P) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The Euclidean scalar product in the two plane coordinates. -/
def moveDot (x y : P) : ℝ := x 0 * y 0 + x 1 * y 1

/-- The robot can see a point on each side of itself on some line. -/
def CanMove (V : Set P) (p : P) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ p ∈ openSegment ℝ a b

/-- **The local rule** for a robot at `p` that sees the points `V` (its own point may be in `V`):
it moves (`q ≠ p`) exactly when it lies strictly inside a segment between two points it sees; a
move is perpendicular to such a segment; its length is at most `1/32` of the distance to every
other point it sees, and at most `|cross(a - p, b - p)| / (32 max(|a - p|, |b - p|))` for every
pair of nonparallel rays it sees.  Every positive truncation of a rule move is a rule move. -/
def LocalMove (V : Set P) (p q : P) : Prop :=
  (q ≠ p ↔ CanMove V p) ∧
  (q ≠ p → ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ p ∈ openSegment ℝ a b ∧
    moveDot (q - p) (b - a) = 0) ∧
  (∀ a ∈ V, a ≠ p → dist q p ≤ dist a p / 32) ∧
  (∀ a ∈ V, ∀ b ∈ V, moveCross (a - p) (b - p) ≠ 0 →
    dist q p * (32 * max (dist a p) (dist b p)) ≤ |moveCross (a - p) (b - p)|)

/-- The globally written points seen by a robot by unlimited opaque sight. -/
def opaqueViewPoints {n : ℕ} (c : Config n) (i : Fin n) : Set P :=
  {p | ∃ j, SeesOpaque c i j ∧ p = c j}

/-- A nearest visible representative is available on each occupied ray. -/
def RaysRepresented {n : ℕ} (c : Config n) : Prop :=
  ∀ i j, i ≠ j → ∃ a ∈ opaqueViewPoints c i, ∃ s : ℝ,
    0 < s ∧ s ≤ 1 ∧ a = c i + s • (c j - c i)

/-- The displacement of each robot is small relative to every original pair involving it. -/
def PairDisplacementBound {n : ℕ} (c d : Config n) : Prop :=
  ∀ i j, i ≠ j → dist (d i) (c i) ≤ dist (c j) (c i) / 32

/-- The ordered, distinct robot triples that are collinear. -/
def CollinearTriples {n : ℕ} (c : Config n) : Set (Fin n × Fin n × Fin n) :=
  {x | x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
    moveCross (c x.2.1 - c x.1) (c x.2.2 - c x.1) = 0}

/-- The global geometric specification of one simultaneous round. -/
def PerpendicularRound {n : ℕ} (A : Set (Fin n)) (c d : Config n) : Prop :=
  (∀ i ∈ A, LocalMove (opaqueViewPoints c i) (c i) (d i)) ∧
  (∀ i ∉ A, d i = c i)

/-- The uniform program with a fixed state and a destination computed only from its local view. -/
noncomputable def perpendicularProgram (move : Set P → P → P) :
    PlaneUniformProgram axes_fsta_ssync where
  c := 1
  init := fun _ => false
  initLight := ⟨0, by decide⟩
  compute := fun _ snap =>
    let v : LightView .none (Fin 1) 0 := snap
    (fun _ => false, ⟨0, by decide⟩, move (v.seen : Set P) v.own)

/-- The round's visible distance caps imply the global pair displacement bound. -/
theorem pair_displacement_bound {n : ℕ} {A : Set (Fin n)} {c d : Config n}
    (hc : Function.Injective c) (hrays : RaysRepresented c) (hr : PerpendicularRound A c d) :
    PairDisplacementBound c d := by
  intro i j hij
  by_cases hi : i ∈ A
  · obtain ⟨a, ha, s, hs, hs', h⟩ := hrays i j hij
    have hd : dist a (c i) = s * dist (c j) (c i) := by
      rw [h, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        dist_eq_norm]
    have ha' : a ≠ c i := by
      intro he
      rw [he, dist_self] at hd
      exact (mul_pos hs (dist_pos.mpr (hc.ne hij.symm))).ne' hd.symm
    refine ((hr.1 i hi).2.2.1 a ha ha').trans ?_
    rw [hd]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left dist_nonneg hs') (by norm_num)
  · rw [hr.2 i hi, dist_self]
    positivity

/-- The disjoint displacement balls preserve injectivity. -/
theorem injective_of_pair_displacement_bound {n : ℕ} {c d : Config n}
    (hc : Function.Injective c) (hb : PairDisplacementBound c d) :
    Function.Injective d := by
  intro i j h
  by_contra hn
  have hij := hb i j hn
  have hji := hb j i (Ne.symm hn)
  have htri : dist (c i) (c j) ≤ dist (c i) (d i) + dist (d j) (c j) := by
    simpa [← h] using dist_triangle (c i) (d i) (c j)
  rw [dist_comm (c i) (d i)] at htri
  rw [dist_comm (c j) (c i)] at hij
  have hp : 0 < dist (c i) (c j) := dist_pos.mpr (hc.ne hn)
  linarith

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
